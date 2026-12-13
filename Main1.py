import os
import re
import shutil
import asyncio
import json
import base64
import zipfile
import requests
import time
import uuid
import urllib.parse
import io
import tempfile
import random
import html
from collections import Counter
from urllib.parse import urlparse, quote, unquote
from datetime import datetime
import redis.asyncio as redis
from concurrent.futures import ThreadPoolExecutor
from aiohttp import web
from telegram import Update, InlineKeyboardMarkup, InlineKeyboardButton
from telegram.ext import (
    Application,
    CommandHandler,
    MessageHandler,
    filters,
    ContextTypes,
    ConversationHandler,
    CallbackQueryHandler,
)
import logging
import warnings
import hmac
warnings.filterwarnings("ignore", message=".*per_message.*", category=UserWarning)

logging.basicConfig(format='%(asctime)s - %(name)s - %(levelname)s - %(message)s', level=logging.INFO)

REDIS_URL = os.environ.get("REDIS_URL", "redis://localhost:6379")
redis_client = redis.Redis.from_url(REDIS_URL, decode_responses=True, max_connections=50)

WEB_DOMAIN = os.environ.get("WEB_DOMAIN", "http://localhost:8080").rstrip('/')
ADMIN_IDS = [int(aid.strip()) for aid in os.environ.get("ADMIN_ID", "0").split(",") if aid.strip().isdigit()]

PHONE, OTP, ASK_TAG, ASK_SEARCH = range(4)

executor = ThreadPoolExecutor(max_workers=40)

# قفل‌های سراسری برای جلوگیری از تداخل عملیات‌های سنگین و صف‌بندی چند فایل زیپ
zip_queue_lock = asyncio.Lock()
refresh_task_lock = asyncio.Lock()
heavy_task_lock = asyncio.Lock()
quota_lock = asyncio.Lock()

# متغیرهای مدیریت دریافت دسته‌ای (Batch) صدها تا هزاران فایل زیپ / لینک
batch_collection_lock = asyncio.Lock()
batch_ui_update_tasks = {}

USER_AGENTS = [
    "Mozilla/5.0 (Linux; Android 13; SM-S918B) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/114.0.0.0 Mobile Safari/537.36",
    "Mozilla/5.0 (Linux; Android 12; Pixel 6 Pro) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/112.0.0.0 Mobile Safari/537.36",
    "Mozilla/5.0 (Linux; Android 11; SM-G991B) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/111.0.0.0 Mobile Safari/537.36",
    "Mozilla/5.0 (Linux; Android 10; K) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/110.0.0.0 Mobile Safari/537.36"
]

MALE_FIRST_NAMES = ["علی", "محمد", "امیر", "حسین", "رضا", "مهدی", "سجاد", "نیما", "عرفان", "پوریا", "کیان", "آرش", "پارسا", "سینا", "شایان", "بهنام", "فرهاد", "احسان"]
FEMALE_FIRST_NAMES = ["سارا", "مریم", "فاطمه", "زهرا", "الهام", "نرگس", "یلدا", "نگار", "مهسا", "نازنین", "شیما", "پریسا", "غزل", "باران", "هلیا", "ریحانه"]
FIRST_NAMES = MALE_FIRST_NAMES + FEMALE_FIRST_NAMES
LAST_NAMES = ["محمدی", "حسینی", "احمدی", "رضایی", "کریمی", "موسوی", "جعفری", "قاسمی", "حیدری", "صادقی", "مرادی", "رحیمی", "اکبری", "طاهری", "رستمی", "زارع", "کاظمی", "ابراهیمی", "هاشمی", "سلیمانی"]

# عمر پیش‌فرض رفرش‌توکن در سرویس Identity اکالا (۳۰ روز بر حسب ثانیه)
REFRESH_TOKEN_ESTIMATED_TTL_SECONDS = 30 * 86400

# آدرس پیش‌فرض تهران (مطابق با استاندارد نقشه ParsiMap در Main 9)
DEFAULT_TEHRAN_ADDRESS = {
    'lat': 35.69975,
    'lng': 51.33551,
    'address': 'تهران، خیابان آزادی، پلاک ۱',
    'plaque': '1',
    'unit': '1',
    'cityId': 129
}


def clean_digits(text: str) -> str:
    """تبدیل خودکار ارقام فارسی و عربی به انگلیسی"""
    if not text:
        return ""
    return text.translate(str.maketrans('۰۱۲۳۴۵۶۷۸۹٠١٢٣٤٥٦٧٨٩', '01234567890123456789')).strip()


def format_bytes(size_bytes: int) -> str:
    """تبدیل بایت به فرمت خوانا (KB, MB, GB)"""
    if not size_bytes or size_bytes <= 0:
        return "0 B"
    for unit in ['B', 'KB', 'MB', 'GB', 'TB']:
        if size_bytes < 1024.0:
            return f"{size_bytes:.2f} {unit}"
        size_bytes /= 1024.0
    return f"{size_bytes:.2f} PB"


# ==========================================
# موتور هوشمند پردازش و نرمال‌سازی پروکسی (ادغام‌شده از Main 9)
# ==========================================
def _score_host_port(host_candidate: str, port_candidate: str) -> int:
    try:
        if not port_candidate or not port_candidate.isdigit():
            return 0
        port_num = int(port_candidate)
        if not (1 <= port_num <= 65535):
            return 0
        if not host_candidate or any(c in host_candidate for c in (' ', '@', '/', '\\', ':')):
            return 0
        if re.match(r'^\d{1,3}(\.\d{1,3}){3}$', host_candidate):
            return 3
        if '.' in host_candidate and re.match(r'^[a-zA-Z0-9._-]+$', host_candidate):
            return 2
        if re.match(r'^[a-zA-Z0-9._-]+$', host_candidate):
            return 1
        return 0
    except Exception:
        return 0


def normalize_proxy(raw_proxy: str):
    try:
        if not raw_proxy or not isinstance(raw_proxy, str):
            return None
        line = raw_proxy.strip().strip('"').strip("'").strip(',').strip()
        if not line or line.startswith('#'):
            return None

        scheme = "http"
        rest = line
        scheme_match = re.match(r'^(https?|socks5h?|socks4a?)://(.*)$', line, re.IGNORECASE)
        if scheme_match:
            scheme = scheme_match.group(1).lower()
            rest = scheme_match.group(2)

        rest = rest.strip().rstrip('/')
        if not rest or '/' in rest or '?' in rest:
            return None

        host, port, user, password = None, None, None, None

        if '@' in rest:
            left_a, right_a = rest.rsplit('@', 1)
            left_b, right_b = rest.split('@', 1)

            score_right = 0
            if ':' in right_a:
                r_h, r_p = right_a.rsplit(':', 1)
                score_right = _score_host_port(r_h, r_p)

            score_left = 0
            if ':' in left_b:
                l_h, l_p = left_b.rsplit(':', 1)
                score_left = _score_host_port(l_h, l_p)

            if score_right >= score_left and score_right > 0 and ':' in left_a:
                host, port = right_a.rsplit(':', 1)
                user, password = left_a.split(':', 1)
            elif score_left > score_right and score_left > 0 and ':' in right_b:
                host, port = left_b.rsplit(':', 1)
                user, password = right_b.split(':', 1)
            else:
                return None
        else:
            parts = rest.split(':')
            if len(parts) == 2:
                if _score_host_port(parts[0], parts[1]) > 0:
                    host, port = parts[0], parts[1]
                else:
                    return None
            elif len(parts) >= 4:
                score_first = _score_host_port(parts[0], parts[1])
                score_last = _score_host_port(parts[-2], parts[-1])

                if score_first >= score_last and score_first > 0:
                    host, port = parts[0], parts[1]
                    user = parts[2]
                    password = ':'.join(parts[3:])
                elif score_last > score_first and score_last > 0:
                    host, port = parts[-2], parts[-1]
                    user = parts[0]
                    password = ':'.join(parts[1:-2])
                else:
                    return None
            else:
                return None

        if not host or not port:
            return None

        if user is not None and password is not None:
            safe_user = quote(unquote(user.strip()), safe='')
            safe_pass = quote(unquote(password.strip()), safe='')
            return f"{scheme}://{safe_user}:{safe_pass}@{host.strip()}:{port.strip()}"
        else:
            return f"{scheme}://{host.strip()}:{port.strip()}"
    except Exception:
        return None


def is_proxy_source_url(text_line: str) -> bool:
    try:
        line = text_line.strip()
        if not line.lower().startswith(('http://', 'https://')):
            return False
        parsed = urlparse(line)
        if (parsed.path and parsed.path != '/') or parsed.query or not parsed.port:
            return True
        return False
    except Exception:
        return False


def parse_proxies_from_any_content(content: str) -> list:
    valid_proxies = []
    if not content:
        return valid_proxies

    try:
        json_data = json.loads(content)
        items = []
        if isinstance(json_data, list):
            items = json_data
        elif isinstance(json_data, dict):
            for key in ('proxies', 'data', 'result', 'list', 'items'):
                if isinstance(json_data.get(key), list):
                    items = json_data[key]
                    break

        for item in items:
            if isinstance(item, str):
                norm = normalize_proxy(item)
                if norm:
                    valid_proxies.append(norm)
            elif isinstance(item, dict):
                h = item.get('ip') or item.get('host') or item.get('server')
                p = item.get('port')
                u = item.get('username') or item.get('user')
                pw = item.get('password') or item.get('pass')
                sc = item.get('protocol') or item.get('type') or item.get('scheme') or 'http'
                if isinstance(sc, list) and sc:
                    sc = sc[0]
                if h and p:
                    raw = f"{sc}://{u}:{pw}@{h}:{p}" if (u and pw) else f"{sc}://{h}:{p}"
                    norm = normalize_proxy(raw)
                    if norm:
                        valid_proxies.append(norm)
        if valid_proxies:
            return list(dict.fromkeys(valid_proxies))
    except Exception:
        pass

    for token in re.split(r'[\r\n\s,;]+', content):
        token = token.strip()
        if not token:
            continue
        norm = normalize_proxy(token)
        if norm:
            valid_proxies.append(norm)

    return list(dict.fromkeys(valid_proxies))


def load_proxies_from_input(raw_text: str) -> list:
    extracted_proxies = []
    tokens = re.split(r'[\r\n\s]+', raw_text.strip())
    for token in tokens:
        if not token:
            continue
        if is_proxy_source_url(token):
            try:
                res = requests.get(token, timeout=15)
                if res.status_code == 200:
                    from_url = parse_proxies_from_any_content(res.text)
                    if from_url:
                        extracted_proxies.extend(from_url)
            except Exception:
                pass
        else:
            norm = normalize_proxy(token)
            if norm:
                extracted_proxies.append(norm)
    return list(dict.fromkeys(extracted_proxies))


async def get_all_existing_phones_in_db() -> set:
    """دریافت سریع تمامی شماره‌های موجود در دیتابیس برای جلوگیری از ساخت لینک تکراری"""
    existing = set()
    try:
        acc_keys = await redis_client.keys("account:*")
        for k in acc_keys:
            p = clean_digits(k.replace("account:", ""))
            if p:
                existing.add(p)

        active_keys = await redis_client.keys("phone_active_link:*")
        for k in active_keys:
            p = clean_digits(k.replace("phone_active_link:", ""))
            if p:
                existing.add(p)
    except Exception as e:
        logging.error(f"Error fetching existing phones from DB: {e}")
    return existing


def get_random_persian_name():
    return random.choice(FIRST_NAMES), random.choice(LAST_NAMES)


def get_random_persian_profile():
    """تولید نام، نام خانوادگی، جنسیت و تاریخ تولد تصادفی استاندارد برای پروفایل اکالا"""
    is_male = random.choice([True, False])
    if is_male:
        first_name = random.choice(MALE_FIRST_NAMES)
        gender_code = 1
        gender_title = "مذکر"
        gender_str = "male"
    else:
        first_name = random.choice(FEMALE_FIRST_NAMES)
        gender_code = 2
        gender_title = "مونث"
        gender_str = "female"
    last_name = random.choice(LAST_NAMES)
    # تاریخ تولد تصادفی بین سال‌های 1982 تا 2004 (تنظیم شده روی ساعت 00:00:00+03:30 مشابه 1005683400)
    base_epoch = 1005683400  # 2001-11-14T00:00:00+03:30
    random_days_offset = random.randint(-6500, 900)
    birth_epoch = base_epoch + (random_days_offset * 86400)
    birth_dt_str = datetime.fromtimestamp(birth_epoch).strftime("%Y-%m-%dT00:00:00+03:30")
    return {
        "firstName": first_name,
        "lastName": last_name,
        "genderCode": gender_code,
        "genderTitle": gender_title,
        "gender": gender_str,
        "birthDateEpoch": birth_epoch,
        "birthDate": birth_dt_str
    }


def mask_proxy(proxy_dict) -> str:
    if not proxy_dict or 'http' not in proxy_dict:
        return "بدون پروکسی (Direct)"
    return proxy_dict['http'].split('@')[-1]


def init_device_session(context: ContextTypes.DEFAULT_TYPE):
    """ساخت هویت دستگاه اختصاصی برای هر شماره"""
    context.user_data['device_id'] = str(uuid.uuid4())
    context.user_data['session_id'] = str(uuid.uuid4())
    context.user_data['correlation_id'] = str(uuid.uuid4())
    context.user_data['user_agent'] = random.choice(USER_AGENTS)


def get_user_headers(context: ContextTypes.DEFAULT_TYPE):
    if 'device_id' not in context.user_data or 'user_agent' not in context.user_data:
        init_device_session(context)
    return {
        'accept': 'application/json, text/plain, */*',
        'source': 'okala',
        'ui-version': '2.0',
        'origin': 'https://www.okala.com',
        'User-Agent': context.user_data['user_agent'],
        'X-User-Unique-Id': context.user_data['device_id'],
        'X-Correlation-Id': context.user_data.get('correlation_id', str(uuid.uuid4())),
        'session-id': context.user_data['session_id']
    }


def is_admin(user_id):
    return user_id in ADMIN_IDS


async def is_user_blocked(user_id: int) -> bool:
    """بررسی مسدود (بلاک) بودن کاربر توسط مدیریت"""
    if is_admin(user_id):
        return False
    return bool(await redis_client.sismember("blocked_users", str(user_id)))


async def set_user_blocked(user_id: int, blocked: bool):
    """مسدود یا رفع مسدودیت کردن کاربر"""
    if is_admin(user_id):
        return
    if blocked:
        await redis_client.sadd("blocked_users", str(user_id))
    else:
        await redis_client.srem("blocked_users", str(user_id))


async def is_user_authorized(user_id: int) -> bool:
    """بررسی مجوز استفاده از ربات (الزام تایید توسط ادمین و عدم مسدودیت)"""
    if is_admin(user_id):
        return True
    if await is_user_blocked(user_id):
        return False
    return bool(await redis_client.sismember("authorized_users", str(user_id)))


async def save_user_profile(tg_user) -> None:
    """ذخیره مشخصات کاربر در دیتابیس برای نمایش در پنل مدیریت سهمیه"""
    if not tg_user:
        return
    try:
        uid = tg_user.id
        await redis_client.hset(
            f"user_profile:{uid}",
            mapping={
                "name": (tg_user.full_name or "بدون نام").strip(),
                "username": (tg_user.username or "").strip(),
                "last_seen": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
            },
        )
    except Exception as e:
        logging.error(f"Error saving user profile: {e}")


async def get_user_profile(user_id: int) -> dict:
    """دریافت مشخصات ذخیره‌شده کاربر"""
    try:
        data = await redis_client.hgetall(f"user_profile:{user_id}")
        return {
            "name": data.get("name") or f"کاربر {user_id}",
            "username": data.get("username") or "",
            "last_seen": data.get("last_seen") or "-",
        }
    except Exception:
        return {"name": f"کاربر {user_id}", "username": "", "last_seen": "-"}


async def get_max_link_creators() -> int:
    """سقف کل تعداد نفراتی که مجاز به ساخت لینک هستند (0 یعنی نامحدود)"""
    raw = await redis_client.get("settings:max_link_creators")
    if raw is None:
        return 0
    try:
        val = int(clean_digits(str(raw)))
        return val if val >= 0 else 0
    except Exception:
        return 0


async def set_max_link_creators(limit: int) -> int:
    val = max(0, int(limit))
    await redis_client.set("settings:max_link_creators", str(val))
    return val


async def get_default_user_quota() -> int:
    """سهمیه پیش‌فرض ساخت لینک برای هر کاربر (-1 یعنی نامحدود، 0 یعنی بدون سهمیه)"""
    raw = await redis_client.get("settings:default_user_link_quota")
    if raw is None:
        return -1
    try:
        val = int(clean_digits(str(raw)))
        return val if val >= -1 else -1
    except Exception:
        return -1


async def set_default_user_quota(limit: int) -> int:
    val = max(-1, int(limit))
    await redis_client.set("settings:default_user_link_quota", str(val))
    return val


async def set_user_custom_quota(user_id: int, limit: int) -> int:
    """تنظیم سهمیه اختصاصی برای یک کاربر (-1 = نامحدود، 0 = غیرمجاز، >0 = سقف دقیق)"""
    val = max(-1, int(limit))
    await redis_client.hset(
        f"user_quota:{user_id}",
        mapping={
            "limit": str(val),
            "updated_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
        },
    )
    return val


async def clear_user_custom_quota(user_id: int) -> None:
    """حذف سهمیه اختصاصی کاربر و بازگشت به سهمیه پیش‌فرض سامانه"""
    await redis_client.hdel(f"user_quota:{user_id}", "limit")


async def reset_user_quota_used(user_id: int) -> None:
    """صفر کردن شمارنده مصرف‌شده سهمیه کاربر"""
    await redis_client.hset(
        f"user_quota:{user_id}",
        mapping={
            "used": "0",
            "updated_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
        },
    )


def format_quota_label(limit: int) -> str:
    if limit < 0:
        return "نامحدود ♾"
    return f"{limit} لینک"


async def get_user_quota_info(user_id: int) -> dict:
    """دریافت اطلاعات کامل سهمیه، وضعیت مسدودیت، تعداد لینک‌های اختصاصی و ظرفیت کل"""
    q_data = await redis_client.hgetall(f"user_quota:{user_id}")
    default_limit = await get_default_user_quota()
    raw_custom = q_data.get("limit")
    if raw_custom is not None and str(raw_custom).strip() != "":
        try:
            limit_val = int(clean_digits(str(raw_custom)))
            is_custom = True
        except Exception:
            limit_val = default_limit
            is_custom = False
    else:
        limit_val = default_limit
        is_custom = False

    try:
        used_val = int(clean_digits(str(q_data.get("used", "0"))))
        if used_val < 0:
            used_val = 0
    except Exception:
        used_val = 0

    isolated_count = await redis_client.hlen(f"user_db:{user_id}:links")
    blocked = await is_user_blocked(user_id)
    authorized = await is_user_authorized(user_id)
    is_creator = bool(await redis_client.sismember("quota:active_creators", str(user_id)))
    active_creators_count = await redis_client.scard("quota:active_creators")
    max_creators = await get_max_link_creators()

    if limit_val < 0:
        remaining = -1
    else:
        remaining = max(0, limit_val - used_val)

    return {
        "user_id": user_id,
        "limit": limit_val,
        "is_custom": is_custom,
        "default_limit": default_limit,
        "used": used_val,
        "remaining": remaining,
        "isolated_count": isolated_count,
        "blocked": blocked,
        "authorized": authorized,
        "is_creator": is_creator,
        "active_creators_count": active_creators_count,
        "max_creators": max_creators,
    }


async def check_user_link_quota(user_id: int) -> tuple:
    """
    بررسی کامل مجوز ساخت لینک برای کاربر:
    ۱. بررسی مسدود نبودن (Block)
    ۲. بررسی سقف کل تعداد نفرات سازنده لینک (مثلاً حداکثر ۱۰۰ نفر)
    ۳. بررسی سهمیه شخصی کاربر (تعداد لینک مجاز)
    خروجی: (allowed: bool, reason_html: str)
    """
    if is_admin(user_id):
        return True, ""

    if await is_user_blocked(user_id):
        return False, (
            "🚫 <b>حساب شما مسدود شده است!</b>\n"
            "شما توسط مدیریت مسدود شده‌اید و اجازه ساخت لینک ندارید."
        )

    if not await is_user_authorized(user_id):
        return False, "🔒 حساب کاربری شما هنوز توسط مدیریت تایید نشده است."

    info = await get_user_quota_info(user_id)

    # بررسی سقف کل نفرات مجاز به ساخت لینک
    if info["max_creators"] > 0 and not info["is_creator"]:
        if info["active_creators_count"] >= info["max_creators"]:
            return False, (
                "⛔️ <b>ظرفیت کل کاربران سازنده لینک تکمیل شده است!</b>\n"
                "━━━━━━━━━━━━━━━━━━━━\n"
                f"👥 تعداد فعلی سازندگان لینک: <code>{info['active_creators_count']}</code> از <code>{info['max_creators']}</code> نفر\n"
                "در حال حاضر امکان اضافه شدن کاربر جدید برای ساخت لینک وجود ندارد."
            )

    # بررسی سهمیه تعداد لینک کاربر
    if info["limit"] == 0:
        return False, (
            "⛔️ <b>سهمیه ساخت لینک شما صفر است!</b>\n"
            "برای دریافت یا افزایش سهمیه ساخت لینک، با مدیریت تماس بگیرید."
        )

    if info["limit"] > 0 and info["used"] >= info["limit"]:
        return False, (
            "⛔️ <b>سهمیه ساخت لینک شما به پایان رسیده است!</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n"
            f"📊 مصرف‌شده: <code>{info['used']}</code> از <code>{info['limit']}</code> لینک\n"
            "برای افزایش سقف ساخت لینک، با مدیریت تماس بگیرید."
        )

    return True, ""


async def generate_unique_link_id(user_id: int = 0) -> str:
    """تولید شناسه لینک کاملاً یکتا در سطح کل دیتابیس و هر کاربر"""
    for _ in range(25):
        candidate = uuid.uuid4().hex[:16]
        already_used = await redis_client.sismember("global_used_link_ids", candidate)
        if not already_used and not await redis_client.exists(f"acc_link:{candidate}"):
            await redis_client.sadd("global_used_link_ids", candidate)
            return candidate
    fallback = f"{uuid.uuid4().hex[:16]}{int(time.time() * 1000) % 10000:04d}"
    await redis_client.sadd("global_used_link_ids", fallback)
    return fallback


async def get_user_phone_link(user_id: int, phone: str):
    """بررسی اینکه آیا این کاربر قبلاً برای این شماره لینک یکتا ساخته است یا خیر"""
    clean_p = clean_digits(str(phone or ""))
    if not clean_p:
        return None
    existing_url = await redis_client.get(f"user_db:{user_id}:phone_link:{clean_p}")
    if existing_url:
        return existing_url
    if await redis_client.sismember(f"user_db:{user_id}:phones", clean_p):
        raw_links = await redis_client.hgetall(f"user_db:{user_id}:links")
        for _, v in raw_links.items():
            try:
                rec = json.loads(v)
                if clean_digits(str(rec.get("phone", ""))) == clean_p and rec.get("link"):
                    return rec["link"]
            except Exception:
                pass
    return None


async def get_user_isolated_links(user_id: int) -> list:
    """دریافت لینک‌های ذخیره‌شده منحصراً در دیتابیس اختصاصی همین کاربر (کاملاً مجزا از سایر کاربران)"""
    records = []
    try:
        raw_map = await redis_client.hgetall(f"user_db:{user_id}:links")
        for lid, raw_val in raw_map.items():
            try:
                rec = json.loads(raw_val)
                if not isinstance(rec, dict) or not rec.get("link"):
                    continue
                c_at = rec.get("created_at") or ""
                rec.setdefault("date", c_at[:10] if len(c_at) >= 10 else "نامشخص")
                rec.setdefault("link_id", lid)
                rec.setdefault("tg_id", user_id)
                records.append(rec)
            except Exception:
                pass
    except Exception as e:
        logging.error(f"Error reading isolated links for user {user_id}: {e}")
    records.sort(key=lambda x: x.get("created_at") or "", reverse=True)
    return records


async def save_user_isolated_link(
    user_id: int,
    phone: str,
    injection_json: dict,
    access_token: str = "",
    refresh_token: str = "",
    source: str = "otp_login",
    tg_name: str = "نامشخص",
    tg_user: str = "",
) -> tuple:
    """
    ذخیره اتمیک، یکتا و کاملاً مجزای لینک کاربر در دیتابیس اختصاصی او (user_db:{user_id}:*)
    همراه با کنترل همزمان سهمیه، سقف کل نفرات و جلوگیری از لینک تکراری برای کاربر.
    خروجی: (ok: bool, final_url_or_existing: str, error_code_or_msg: str)
    """
    clean_p = clean_digits(str(phone or ""))
    now_str = datetime.now().strftime("%Y-%m-%d %H:%M:%S")

    async with quota_lock:
        # ۱. بررسی مجوز و سهمیه (اتمیک زیر قفل)
        allowed, reason = await check_user_link_quota(user_id)
        if not allowed:
            return False, "", reason

        # ۲. بررسی یکتا بودن شماره در دیتابیس اختصاصی همین کاربر
        if clean_p:
            existing_url = await get_user_phone_link(user_id, clean_p)
            if existing_url:
                return False, existing_url, "duplicate_phone"

        # ۳. تولید شناسه کاملاً یکتا
        link_id = await generate_unique_link_id(user_id)
        final_url = f"{WEB_DOMAIN}/acc/{link_id}"

        # ۴. ذخیره دیتای تزریق وب (کلید یکتای لینک)
        await redis_client.set(f"acc_link:{link_id}", json.dumps(injection_json, ensure_ascii=False))
        if clean_p:
            await redis_client.set(f"phone_active_link:{clean_p}", final_url)

        # ۵. ذخیره کاملاً مجزا در فضای دیتابیس اختصاصی همین کاربر
        user_record = {
            "link_id": link_id,
            "phone": clean_p or "نامشخص",
            "link": final_url,
            "created_at": now_str,
            "date": now_str[:10],
            "source": source,
            "tg_id": user_id,
            "tg_name": tg_name or "نامشخص",
            "tg_user": tg_user or "",
        }
        await redis_client.hset(f"user_db:{user_id}:links", link_id, json.dumps(user_record, ensure_ascii=False))
        await redis_client.sadd(f"user_db:{user_id}:link_ids", link_id)
        if clean_p:
            await redis_client.sadd(f"user_db:{user_id}:phones", clean_p)
            await redis_client.set(f"user_db:{user_id}:phone_link:{clean_p}", final_url)
            await redis_client.hset(
                f"user_db:{user_id}:account:{clean_p}",
                mapping={
                    "access_token": access_token or "",
                    "refresh_token": refresh_token or "",
                    "link_id": link_id,
                    "link": final_url,
                    "created_at": now_str,
                },
            )

        # ۶. افزایش شمارنده سهمیه و ثبت کاربر در لیست سازندگان فعال
        await redis_client.hincrby(f"user_quota:{user_id}", "used", 1)
        await redis_client.hset(f"user_quota:{user_id}", "updated_at", now_str)
        if not is_admin(user_id):
            await redis_client.sadd("quota:active_creators", str(user_id))

    await register_link_metadata(
        phone=clean_p or "نامشخص",
        link=final_url,
        source=source,
        tg_id=user_id,
        tg_name=tg_name or "نامشخص",
        tg_user=tg_user or "",
        force_new_timestamp=True,
    )
    return True, final_url, ""


async def get_all_known_user_ids() -> list:
    """جمع‌آوری لیست همه کاربران شناخته‌شده برای پنل مدیریت سهمیه"""
    uid_set = set()
    try:
        for s_key in ("authorized_users", "blocked_users", "quota:active_creators"):
            members = await redis_client.smembers(s_key)
            for m in members:
                if str(m).isdigit():
                    uid_set.add(int(m))
        for pattern, prefix in (("user_quota:*", "user_quota:"), ("user_profile:*", "user_profile:")):
            keys = await redis_client.keys(pattern)
            for k in keys:
                tail = k.replace(prefix, "").strip()
                if tail.isdigit():
                    uid_set.add(int(tail))
    except Exception as e:
        logging.error(f"Error gathering known user IDs: {e}")
    return sorted(uid_set)


async def migrate_legacy_links_to_user_dbs(force: bool = False) -> dict:
    """
    انتقال خودکار و بدون تکرار (Idempotent) لینک‌های قبلی کاربران از دیتابیس قدیمی
    (global_link_logs / link_meta:* / acc_link:*) به دیتابیس مجزای هر کاربر (user_db:{user_id}:*)
    و لحاظ کردن آن‌ها در شمارنده سهمیه و سقف کل نفرات سازنده.
    """
    stats = {
        "already_done": False,
        "migrated_links": 0,
        "skipped_existing": 0,
        "skipped_no_owner": 0,
        "users_updated": 0,
    }
    try:
        if not force and await redis_client.get("settings:user_db_migration_v1_done") == "1":
            stats["already_done"] = True
            return stats

        # ثبت تمامی شناسه‌های لینک فعلی در global_used_link_ids برای تضمین یکتایی کامل لینک‌های آینده
        try:
            active_acc_keys = await redis_client.keys("acc_link:*")
            for ak in active_acc_keys:
                a_lid = ak.replace("acc_link:", "").strip()
                if a_lid:
                    await redis_client.sadd("global_used_link_ids", a_lid)
        except Exception:
            pass

        all_legacy_records = await collect_all_links_unified()
        updated_users = set()
        now_str = datetime.now().strftime("%Y-%m-%d %H:%M:%S")

        async with quota_lock:
            for rec in all_legacy_records:
                try:
                    raw_uid = rec.get("tg_id", 0)
                    uid = int(raw_uid) if str(raw_uid).isdigit() else 0
                except Exception:
                    uid = 0

                if uid <= 0:
                    stats["skipped_no_owner"] += 1
                    continue

                lnk = (rec.get("link") or "").strip()
                if not lnk or "/acc/" not in lnk:
                    continue
                lid = lnk.split("/acc/")[-1].strip()
                if not lid:
                    continue

                await redis_client.sadd("global_used_link_ids", lid)

                # جلوگیری از ثبت تکراری و شمارش مجدد در اجراهای بعدی
                if await redis_client.sismember(f"user_db:{uid}:link_ids", lid):
                    stats["skipped_existing"] += 1
                    continue

                clean_p = clean_digits(str(rec.get("phone") or ""))
                c_at = rec.get("created_at") or now_str
                user_record = {
                    "link_id": lid,
                    "phone": clean_p or "نامشخص",
                    "link": lnk,
                    "created_at": c_at,
                    "date": c_at[:10] if len(c_at) >= 10 else "نامشخص",
                    "source": rec.get("source") or "legacy_migrated",
                    "tg_id": uid,
                    "tg_name": rec.get("tg_name") or f"کاربر {uid}",
                    "tg_user": rec.get("tg_user") or "",
                }

                await redis_client.hset(f"user_db:{uid}:links", lid, json.dumps(user_record, ensure_ascii=False))
                await redis_client.sadd(f"user_db:{uid}:link_ids", lid)

                if clean_p:
                    await redis_client.sadd(f"user_db:{uid}:phones", clean_p)
                    if not await redis_client.exists(f"user_db:{uid}:phone_link:{clean_p}"):
                        await redis_client.set(f"user_db:{uid}:phone_link:{clean_p}", lnk)
                    acc_tok_data = await redis_client.hgetall(f"account:{clean_p}")
                    await redis_client.hset(
                        f"user_db:{uid}:account:{clean_p}",
                        mapping={
                            "access_token": acc_tok_data.get("access_token", ""),
                            "refresh_token": acc_tok_data.get("refresh_token", ""),
                            "link_id": lid,
                            "link": lnk,
                            "created_at": c_at,
                        },
                    )

                await redis_client.hincrby(f"user_quota:{uid}", "used", 1)
                await redis_client.hset(f"user_quota:{uid}", "updated_at", now_str)

                if not is_admin(uid):
                    await redis_client.sadd("quota:active_creators", str(uid))

                if not await redis_client.exists(f"user_profile:{uid}"):
                    await redis_client.hset(
                        f"user_profile:{uid}",
                        mapping={
                            "name": (rec.get("tg_name") or f"کاربر {uid}").strip(),
                            "username": (rec.get("tg_user") or "").strip(),
                            "last_seen": c_at,
                        },
                    )

                updated_users.add(uid)
                stats["migrated_links"] += 1

        stats["users_updated"] = len(updated_users)
        await redis_client.set("settings:user_db_migration_v1_done", "1")
        logging.info(
            f"Legacy link migration finished: migrated={stats['migrated_links']}, "
            f"users={stats['users_updated']}, skipped_existing={stats['skipped_existing']}, "
            f"skipped_no_owner={stats['skipped_no_owner']}"
        )
    except Exception as e:
        logging.error(f"Error during legacy links migration: {e}")
    return stats


async def build_quota_panel_view():
    """ساخت متن و کیبورد داشبورد مدیریت سهمیه، سقف نفرات و مسدودسازی"""
    max_creators = await get_max_link_creators()
    active_creators = await redis_client.scard("quota:active_creators")
    default_quota = await get_default_user_quota()
    auth_count = await redis_client.scard("authorized_users")
    blocked_count = await redis_client.scard("blocked_users")

    max_creators_str = f"{active_creators} / {max_creators} نفر" if max_creators > 0 else f"{active_creators} نفر (نامحدود ♾)"
    default_quota_str = format_quota_label(default_quota)

    text = (
        "👥 <b>مدیریت سهمیه ساخت لینک، سقف نفرات و مسدودسازی</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        f"🌍 <b>سقف کل نفرات سازنده لینک:</b> <code>{max_creators_str}</code>\n"
        f"🔢 <b>سهمیه پیش‌فرض هر کاربر:</b> <code>{default_quota_str}</code>\n"
        f"✅ <b>کل کاربران تاییدشده:</b> <code>{auth_count}</code> نفر\n"
        f"🚫 <b>کاربران مسدودشده (بلاک):</b> <code>{blocked_count}</code> نفر\n\n"
        "🗄 <i>لینک‌های هر کاربر به صورت یکتا و کاملاً مجزا در دیتابیس اختصاصی خودش ذخیره می‌شود.</i>"
    )

    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("🌍 تنظیم سقف کل نفرات (مثلاً ۱۰۰ نفر)", callback_data="quota_set_max_creators")],
        [InlineKeyboardButton("🔢 تنظیم سهمیه پیش‌فرض هر کاربر", callback_data="quota_set_default_limit")],
        [InlineKeyboardButton("🔎 مدیریت سریع کاربر با آیدی عددی", callback_data="quota_manage_user_input")],
        [
            InlineKeyboardButton("📋 لیست کاربران و ویرایش", callback_data="quota_users_list_0"),
            InlineKeyboardButton("🚫 کاربران مسدودشده", callback_data="quota_blocked_list"),
        ],
        [InlineKeyboardButton("🔄 همگام‌سازی لینک‌های قبلی کاربران (Migration)", callback_data="quota_migrate_legacy")],
        [InlineKeyboardButton("📜 تاریخچه لاگ‌های بررسی تخفیف", callback_data="quota_discount_logs")],
        [InlineKeyboardButton("🔙 بازگشت به داشبورد مدیریت", callback_data="admin_panel")],
    ])
    return text, kb


async def build_user_quota_card(target_uid: int):
    """ساخت کارت مدیریتی اختصاصی یک کاربر برای ویرایش سهمیه، بلاک و مشاهده لینک‌های اختصاصی"""
    prof = await get_user_profile(target_uid)
    info = await get_user_quota_info(target_uid)

    uname_str = f" (@{html.escape(prof['username'])})" if prof.get("username") else ""
    if is_admin(target_uid):
        status_str = "👑 مدیر سامانه (معاف از محدودیت)"
    elif info["blocked"]:
        status_str = "🚫 مسدود شده (بلاک)"
    elif info["authorized"]:
        status_str = "✅ فعال و مجاز"
    else:
        status_str = "⏳ فاقد مجوز تاییدشده"

    if info["is_custom"]:
        limit_desc = f"{format_quota_label(info['limit'])} (اختصاصی)"
    else:
        limit_desc = f"{format_quota_label(info['limit'])} (پیش‌فرض سامانه)"

    rem_desc = "نامحدود ♾" if info["remaining"] < 0 else f"{info['remaining']} لینک"
    creator_slot = "✅ جزو سازندگان فعال" if info["is_creator"] else "➖ هنوز لینکی نساخته"

    text = (
        "👤 <b>کارت مدیریت سهمیه و دسترسی کاربر</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        f"🏷 <b>نام:</b> <b>{html.escape(prof['name'])}</b>{uname_str}\n"
        f"🆔 <b>آیدی عددی:</b> <code>{target_uid}</code>\n"
        f"📌 <b>وضعیت حساب:</b> {status_str}\n"
        f"🎯 <b>سقف سهمیه لینک:</b> <code>{limit_desc}</code>\n"
        f"📊 <b>مصرف‌شده سهمیه:</b> <code>{info['used']}</code> لینک | <b>باقی‌مانده:</b> <code>{rem_desc}</code>\n"
        f"🗄 <b>لینک‌های اختصاصی در دیتابیس این کاربر:</b> <code>{info['isolated_count']}</code> لینک یکتا\n"
        f"🌍 <b>جایگاه در سقف کل نفرات:</b> {creator_slot}\n"
        f"🕒 <b>آخرین فعالیت:</b> <code>{html.escape(str(prof['last_seen']))}</code>"
    )

    block_btn = (
        InlineKeyboardButton("✅ رفع مسدودیت (آنبلاک)", callback_data=f"quota_unblock_{target_uid}")
        if info["blocked"]
        else InlineKeyboardButton("🚫 مسدود کردن کاربر (بلاک)", callback_data=f"quota_block_{target_uid}")
    )

    kb_rows = [
        [InlineKeyboardButton("✏️ تعیین عدد جدید سهمیه لینک", callback_data=f"quota_edit_limit_{target_uid}")],
        [
            InlineKeyboardButton("➕ +5", callback_data=f"quota_adj_{target_uid}_5"),
            InlineKeyboardButton("➕ +20", callback_data=f"quota_adj_{target_uid}_20"),
            InlineKeyboardButton("➖ -5", callback_data=f"quota_adj_{target_uid}_-5"),
        ],
        [
            InlineKeyboardButton("♾ نامحدود کردن", callback_data=f"quota_set_unlim_{target_uid}"),
            InlineKeyboardButton("🔄 سهمیه پیش‌فرض", callback_data=f"quota_set_def_{target_uid}"),
        ],
        [
            InlineKeyboardButton("♻️ ریست مصرف (0)", callback_data=f"quota_reset_used_{target_uid}"),
            block_btn,
        ],
        [InlineKeyboardButton("📂 دریافت لینک‌های اختصاصی این کاربر", callback_data=f"quota_user_links_{target_uid}")],
        [InlineKeyboardButton("🗑 لغو کامل دسترسی کاربر", callback_data=f"quota_revoke_{target_uid}")],
        [
            InlineKeyboardButton("📋 لیست کاربران", callback_data="quota_users_list_0"),
            InlineKeyboardButton("🔙 پنل سهمیه", callback_data="quota_panel"),
        ],
    ]
    return text, InlineKeyboardMarkup(kb_rows)


async def send_discount_check_log_report(
    bot,
    chat_id: int,
    source_title: str,
    total_checked: int,
    with_discount: int,
    without_discount: int,
    total_vouchers: int,
    multi_discount: int,
    refreshed_ok: int,
    refresh_failed: int,
    expired_401: int,
    api_errors: int,
    no_token_or_uuid: int,
    status_counter: Counter,
    amount_counter: Counter,
    proxies_count: int,
    elapsed_sec: float,
    detail_logs: list,
    http_logs: list,
    ts: int = None,
):
    """
    ارسال گزارش لاگ جامع و ساختاریافته برای عملیات بررسی تخفیف‌ها:
    ۱. ارسال پیام گزارش لاگ خلاصه و تحلیلی (HTML) در چت
    ۲. ارسال فایل متنی کامل لاگ (جزئیات اکانت‌به‌اکانت + لاگ خام HTTP)
    ۳. ثبت خلاصه گزارش در تاریخچه Redis (logs:discount_checks)
    """
    ts = ts or int(time.time())
    now_str = time.strftime("%Y-%m-%d %H:%M:%S")
    elapsed_int = max(0, int(elapsed_sec))
    mins, secs = divmod(elapsed_int, 60)
    duration_str = f"{mins} دقیقه و {secs} ثانیه" if mins > 0 else f"{secs} ثانیه"

    status_parts = [f"{code}: {cnt}" for code, cnt in status_counter.most_common()]
    status_summary = " | ".join(status_parts) if status_parts else "ثبت نشده"

    amount_parts = [f"{lbl}: {cnt}" for lbl, cnt in amount_counter.most_common()]
    amount_summary = " | ".join(amount_parts) if amount_parts else "بدون تخفیف"

    error_preview_lines = [
        ln.strip()
        for ln in detail_logs
        if any(mark in ln for mark in ("❌", "🔒", "⚠️"))
    ][:10]

    # ۱. ذخیره خلاصه لاگ در Redis
    try:
        log_record = {
            "timestamp": now_str,
            "source_title": source_title,
            "total_checked": total_checked,
            "with_discount": with_discount,
            "without_discount": without_discount,
            "total_vouchers": total_vouchers,
            "multi_discount": multi_discount,
            "refreshed_ok": refreshed_ok,
            "refresh_failed": refresh_failed,
            "expired_401": expired_401,
            "api_errors": api_errors,
            "no_token_or_uuid": no_token_or_uuid,
            "proxies_count": proxies_count,
            "duration": duration_str,
            "status_summary": status_summary,
        }
        await redis_client.lpush("logs:discount_checks", json.dumps(log_record, ensure_ascii=False))
        await redis_client.ltrim("logs:discount_checks", 0, 49)
    except Exception as e:
        logging.error(f"Error persisting discount check log record: {e}")

    # ۲. ارسال پیام گزارش لاگ در تلگرام
    chat_log_msg = (
        f"📋 <b>گزارش لاگ بررسی تخفیف‌ها | {html.escape(source_title)}</b>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"🕒 <b>زمان اجرا:</b> <code>{now_str}</code> | ⏱ <b>مدت:</b> <code>{duration_str}</code>\n"
        f"🛡 <b>تعداد پروکسی استفاده‌شده:</b> <code>{proxies_count}</code>\n"
        f"👥 <b>کل اکانت‌های بررسی‌شده:</b> <code>{total_checked}</code>\n"
        f"🎁 <b>دارای تخفیف:</b> <code>{with_discount}</code> اکانت (<code>{total_vouchers}</code> کد فعال | چندکدی: <code>{multi_discount}</code>)\n"
        f"➖ <b>بدون تخفیف (پاسخ 200):</b> <code>{without_discount}</code>\n"
        f"♻️ <b>رفرش توکن موفق:</b> <code>{refreshed_ok}</code> | ❌ <b>رفرش ناموفق:</b> <code>{refresh_failed}</code>\n"
        f"🔒 <b>منقضی‌شده (401):</b> <code>{expired_401}</code>\n"
        f"⚠️ <b>خطای API/شبکه:</b> <code>{api_errors}</code> | <b>فاقد توکن/UUID:</b> <code>{no_token_or_uuid}</code>\n"
        f"📶 <b>تفکیک کدهای HTTP:</b> <code>{html.escape(status_summary[:300])}</code>"
    )
    if error_preview_lines:
        preview_txt = "\n".join(error_preview_lines)[:900]
        chat_log_msg += f"\n\n🧾 <b>نمونه خطاهای ثبت‌شده:</b>\n<pre>{html.escape(preview_txt)}</pre>"

    try:
        await bot.send_message(chat_id=chat_id, text=chat_log_msg[:4050], parse_mode='HTML')
    except Exception as e:
        logging.error(f"Error sending discount log summary message: {e}")

    # ۳. ارسال فایل متنی کامل لاگ
    try:
        full_log = (
            f"============================================================\n"
            f"گزارش لاگ جامع بررسی تخفیف‌ها | {source_title}\n"
            f"تاریخ و ساعت: {now_str} | مدت اجرا: {duration_str}\n"
            f"============================================================\n"
            f"کل اکانت‌های بررسی‌شده : {total_checked}\n"
            f"اکانت‌های دارای تخفیف  : {with_discount} (مجموع کدها: {total_vouchers} | چندکدی: {multi_discount})\n"
            f"بدون تخفیف (HTTP 200)  : {without_discount}\n"
            f"رفرش توکن موفق         : {refreshed_ok}\n"
            f"رفرش توکن ناموفق       : {refresh_failed}\n"
            f"توکن کاملاً منقضی (401) : {expired_401}\n"
            f"خطای API / شبکه        : {api_errors}\n"
            f"فاقد توکن یا UUID      : {no_token_or_uuid}\n"
            f"تعداد پروکسی در استخر  : {proxies_count}\n"
            f"تفکیک کدهای HTTP       : {status_summary}\n"
            f"تفکیک مبالغ تخفیف      : {amount_summary}\n"
            f"============================================================\n\n"
            f"=== ریز لاگ اکانت به اکانت ===\n"
            + "".join(detail_logs)
            + "\n\n=== لاگ کامل درخواست‌های HTTP سرور ===\n"
            + "".join(http_logs)
        )
        log_out = io.BytesIO(full_log.encode('utf-8'))
        await bot.send_document(
            chat_id=chat_id,
            document=log_out,
            filename=f"Discount_Check_Log_Report_{ts}.txt",
            caption=(
                f"📄 <b>فایل گزارش لاگ بررسی تخفیف‌ها</b> ({html.escape(source_title)})\n"
                f"👥 کل: <code>{total_checked}</code> | 🎁 تخفیف‌دار: <code>{with_discount}</code> | ⚠️ خطا/منقضی: <code>{expired_401 + api_errors}</code>"
            ),
            parse_mode='HTML',
        )
    except Exception as e:
        logging.error(f"Error sending discount log file: {e}")


# ==========================================
# استخراج تمام کدهای تخفیف یک اکانت و تفکیک هوشمند آن‌ها
# ==========================================
def extract_all_valid_discounts(res: dict) -> list:
    """
    استخراج تمامی کدهای تخفیف فعال یک اکانت (چه ۱ کد، چه ۲ کد یا بیشتر).
    هیچ کد تخفیف فعالی نادیده گرفته نمی‌شود.
    """
    if not isinstance(res, dict):
        return []
    raw_vouchers = res.get('data') or []
    if not isinstance(raw_vouchers, list):
        return []

    valid_list = []
    for v in raw_vouchers:
        if not isinstance(v, dict):
            continue
        if v.get('isUsed') is True or v.get('isActive') is False:
            continue

        amt = v.get('discountAmount') or 0
        pct = v.get('discountPercentage') or 0
        code_str = v.get('code') or v.get('discountCode') or 'بدون کد'
        min_order = v.get('minimumFactoreAmount') or v.get('minOrderAmount') or 0
        exp_date = str(v.get('expirationDate') or v.get('expireDate') or '-').replace('T', ' ')
        title = v.get('name') or v.get('discountName') or v.get('title') or ''

        amt_num = int(amt) if isinstance(amt, (int, float)) and amt > 0 else 0
        pct_num = int(pct) if isinstance(pct, (int, float)) and pct > 0 else 0
        min_num = int(min_order) if isinstance(min_order, (int, float)) and min_order > 0 else 0

        # اگر کد تخفیف مبلغ، درصد یا کد معتبر دارد ثبت شود
        if amt_num > 0 or pct_num > 0 or (code_str and code_str != 'بدون کد'):
            amount_toman_k = amt_num // 10000 if amt_num >= 10000 else (amt_num // 1000 if amt_num > 0 else 0)
            if amt_num > 0:
                label = f"{amount_toman_k} هزار تومانی"
                detail_val = f"{amount_toman_k} هزار تومان ({amt_num // 10:,} تومان)"
            elif pct_num > 0:
                label = f"{pct_num} درصدی"
                detail_val = f"{pct_num}% تخفیف"
            else:
                label = "سایر کدهای تخفیف"
                detail_val = "کد تخفیف فعال"

            valid_list.append({
                "code": code_str,
                "amount": amt_num,
                "amount_k": amount_toman_k,
                "percentage": pct_num,
                "min_order": min_num,
                "min_order_toman": min_num // 10 if min_num > 0 else 0,
                "expiration": exp_date,
                "title": title,
                "label": label,
                "detail_val": detail_val
            })

    valid_list.sort(key=lambda x: (x['amount'], x['percentage']), reverse=True)
    return valid_list


def parse_and_split_discounts(text_content: str):
    """
    تحلیل متن یا فایل گزارش تخفیف (پشتیبانی از اکانت‌های دارای ۱، ۲ یا چند کد تخفیف همزمان)
    و دسته‌بندی لینک‌ها بر اساس تک‌تک مبالغ تخفیف موجود در هر اکانت.
    """
    clean_text = re.sub(r'<[^>]+>', '', text_content)
    clean_text = clean_digits(clean_text)
    grouped = {}
    total_links_added = 0
    current_amounts = set()

    for line in clean_text.splitlines():
        line = line.strip()
        if not line:
            continue

        # شناسایی تمامی مبالغ ذکر شده در خطوط کد تخفیف (مثلاً: 100 هزار تومان، 150 هزار تومانی یا بیشترین مبلغ: 100)
        for m in re.finditer(r'(\d+)\s*هزار\s*تومان', line):
            val = int(m.group(1))
            if val > 0:
                current_amounts.add(val)

        amt_match = re.search(r'بیشترین مبلغ\s*:\s*(\d+)', line)
        if amt_match:
            val = int(amt_match.group(1))
            if val > 0:
                current_amounts.add(val)

        all_amts_match = re.search(r'مبالغ تخفیف\s*:\s*([\d\s,+،]+)', line)
        if all_amts_match:
            for num_s in re.findall(r'\d+', all_amts_match.group(1)):
                val = int(num_s)
                if val > 0:
                    current_amounts.add(val)

        link_match = re.search(r'(https?://[^\s]+)', line)
        if link_match and current_amounts:
            link = link_match.group(1).strip()
            for amt in sorted(current_amounts, reverse=True):
                if link not in grouped.setdefault(amt, []):
                    grouped[amt].append(link)
                    total_links_added += 1
            current_amounts.clear()

    return grouped, total_links_added


# ==========================================
# سیستم مدیریت پروکسی و API
# ==========================================
async def get_all_proxies_from_db():
    proxies_json = await redis_client.get("settings:proxies")
    if proxies_json:
        try:
            proxies = json.loads(proxies_json)
            if isinstance(proxies, list) and len(proxies) > 0:
                return proxies
        except Exception:
            pass
    return []


async def get_random_proxy_from_db():
    proxies = await get_all_proxies_from_db()
    if proxies:
        p = random.choice(proxies)
        return {"http": p, "https": p}
    return None


def get_proxy_by_index(proxies_list, idx: int):
    if proxies_list:
        p = proxies_list[idx % len(proxies_list)]
        return {"http": p, "https": p}
    return None


def decode_jwt_payload(token: str) -> dict:
    if not token or not isinstance(token, str) or '.' not in token:
        return {}
    try:
        payload = token.split('.')[1]
        payload += '=' * (-len(payload) % 4)
        decoded_bytes = base64.urlsafe_b64decode(payload)
        return json.loads(decoded_bytes)
    except Exception:
        return {}


def get_user_id_from_token(token):
    """استخراج Cerberus ID (UUID) برای API تخفیف‌ها"""
    data = decode_jwt_payload(token)
    raw_sub = data.get('sub')
    return (
        data.get('cerberusId')
        or data.get('CerberusId')
        or data.get('cerberus_id')
        or (raw_sub if isinstance(raw_sub, str) and '-' in raw_sub else None)
        or data.get('alternativeCustomerId')
        or data.get('userId')
    )


def get_numeric_customer_id_from_token(token, data_dict=None) -> int:
    """استخراج شناسه عددی مشتری (customerId / uid) برای ثبت آدرس و سبد خرید (مطابق Main 9)"""
    jwt_data = decode_jwt_payload(token)
    raw_uid = jwt_data.get('userId') or jwt_data.get('alternativeCustomerId') or jwt_data.get('sub')
    if raw_uid is not None:
        try:
            val = int(raw_uid)
            if val > 0:
                return val
        except (ValueError, TypeError):
            pass

    if isinstance(data_dict, dict):
        for origin in data_dict.get('origins', []):
            for item in origin.get('localStorage', []):
                if item.get('name') == 'user' and item.get('value'):
                    try:
                        u_obj = json.loads(urllib.parse.unquote(item['value']))
                        cid = u_obj.get('id') or u_obj.get('alternativeCustomerId')
                        if cid and int(cid) > 0:
                            return int(cid)
                    except Exception:
                        pass
                elif item.get('name') == 'persist:root' and item.get('value'):
                    try:
                        p_root = json.loads(item['value'])
                        u_outer = json.loads(p_root.get('user', '{}'))
                        u_inner = u_outer.get('user', {})
                        if isinstance(u_inner, dict):
                            cid = u_inner.get('id') or u_inner.get('alternativeCustomerId')
                            if cid and int(cid) > 0:
                                return int(cid)
                    except Exception:
                        pass
    return 0


def extract_tokens_from_json_data(data: dict):
    """استخراج دقیق access_token، refresh_token و شماره موبایل از ساختار JSON فایل زیپ یا لینک"""
    if not isinstance(data, dict):
        return None, None, None
    access_token, refresh_token, mobile = None, None, None

    for cookie in data.get('cookies', []):
        if not isinstance(cookie, dict):
            continue
        c_name = cookie.get('name')
        c_val = cookie.get('value')
        if c_name in ['tokenMS', 'token'] and c_val and not access_token:
            access_token = c_val
        elif c_name == 'refresh_token' and c_val and not refresh_token:
            refresh_token = c_val

    for origin in data.get('origins', []):
        if not isinstance(origin, dict):
            continue
        for item in origin.get('localStorage', []):
            if not isinstance(item, dict):
                continue
            i_name = item.get('name')
            i_val = item.get('value')
            if i_name == 'tokenMS' and i_val and not access_token:
                access_token = i_val
            elif i_name == 'refresh_token' and i_val and not refresh_token:
                refresh_token = i_val
            elif i_name == 'user' and i_val and not mobile:
                try:
                    u_obj = json.loads(urllib.parse.unquote(i_val))
                    mobile = u_obj.get('mobilePhone') or u_obj.get('userName')
                except Exception:
                    pass
            elif i_name == 'persist:root' and i_val and not access_token:
                try:
                    p_root = json.loads(i_val)
                    u_outer = json.loads(p_root.get('user', '{}'))
                    u_inner = u_outer.get('user', {})
                    if isinstance(u_inner, dict):
                        access_token = access_token or u_inner.get('token')
                        mobile = mobile or u_inner.get('mobilePhone')
                except Exception:
                    pass

    if not mobile and access_token:
        jwt_d = decode_jwt_payload(access_token)
        mobile = jwt_d.get('mobilePhone') or jwt_d.get('userName')

    return access_token, refresh_token, clean_digits(str(mobile)) if mobile else None


def update_tokens_in_data(data, old_acc, new_acc, old_ref, new_ref):
    """بروزرسانی کامل توکن‌ها در تمامی بخش‌های JSON لینک (کوکی‌ها، localStorage و persist:root)"""
    try:
        if isinstance(data, str):
            data = json.loads(data)
        content = json.dumps(data, ensure_ascii=False)
        if old_acc and new_acc:
            content = content.replace(old_acc, new_acc)
        if old_ref and new_ref:
            content = content.replace(old_ref, new_ref)
        updated = json.loads(content)

        if "cookies" in updated and isinstance(updated["cookies"], list):
            found_acc = False
            found_ref = False
            for c in updated["cookies"]:
                if c.get("name") in ["tokenMS", "token"] and new_acc:
                    c["value"] = new_acc
                    found_acc = True
                elif c.get("name") == "refresh_token" and new_ref:
                    c["value"] = new_ref
                    found_ref = True
            if new_acc and not found_acc:
                updated["cookies"].append({"name": "tokenMS", "value": new_acc, "domain": ".okala.com", "path": "/", "secure": True, "sameSite": "None"})
                updated["cookies"].append({"name": "token", "value": new_acc, "domain": ".okala.com", "path": "/", "secure": True, "sameSite": "None"})
            if new_ref and not found_ref:
                updated["cookies"].append({"name": "refresh_token", "value": new_ref, "domain": ".okala.com", "path": "/", "secure": True, "sameSite": "None"})

        for origin in updated.get("origins", []):
            for item in origin.get("localStorage", []):
                if item.get("name") == "tokenMS" and new_acc:
                    item["value"] = new_acc
                elif item.get("name") == "persist:root" and new_acc:
                    try:
                        p_root = json.loads(item["value"])
                        if "user" in p_root:
                            u_outer = json.loads(p_root["user"])
                            if "user" in u_outer and isinstance(u_outer["user"], dict):
                                u_outer["user"]["token"] = new_acc
                                p_root["user"] = json.dumps(u_outer, ensure_ascii=False)
                                item["value"] = json.dumps(p_root, ensure_ascii=False)
                    except Exception:
                        pass
        return updated
    except Exception:
        return data


PLACEHOLDER_NAMES = {"", "کاربر", "اکالا", "نامشخص", "بدون نام", "null", "none", "user", "okala", "unknown"}


def _is_missing_name(val) -> bool:
    if not val or not isinstance(val, str):
        return True
    cleaned = val.strip().lower()
    return cleaned in PLACEHOLDER_NAMES or len(cleaned) < 2


def extract_profile_from_json_data(data: dict) -> dict:
    """استخراج اطلاعات پروفایل (نام، نام خانوادگی، تاریخ تولد و جنسیت) از ساختار JSON اکانت"""
    info = {
        "firstName": "",
        "lastName": "",
        "birthDate": "",
        "birthDateEpoch": 0,
        "genderCode": 1,
        "emailAddress": ""
    }
    if not isinstance(data, dict):
        return info

    for origin in data.get("origins", []):
        if not isinstance(origin, dict):
            continue
        for item in origin.get("localStorage", []):
            if not isinstance(item, dict):
                continue
            i_name = item.get("name")
            i_val = item.get("value")
            if i_name == "user" and i_val:
                try:
                    u_obj = json.loads(urllib.parse.unquote(i_val))
                    if isinstance(u_obj, dict):
                        info["firstName"] = u_obj.get("firstName") or info["firstName"]
                        info["lastName"] = u_obj.get("lastName") or info["lastName"]
                        info["birthDate"] = u_obj.get("birthDate") or info["birthDate"]
                        info["birthDateEpoch"] = u_obj.get("birthDateEpoch") or info["birthDateEpoch"]
                        info["genderCode"] = u_obj.get("genderCode") or info["genderCode"]
                        info["emailAddress"] = u_obj.get("emailAddress") or info["emailAddress"]
                except Exception:
                    pass
            elif i_name == "persist:root" and i_val:
                try:
                    p_root = json.loads(i_val)
                    u_outer = json.loads(p_root.get("user", "{}"))
                    u_inner = u_outer.get("user", {})
                    if isinstance(u_inner, dict):
                        if _is_missing_name(info["firstName"]) and u_inner.get("firstName"):
                            info["firstName"] = u_inner.get("firstName")
                        if _is_missing_name(info["lastName"]) and u_inner.get("lastName"):
                            info["lastName"] = u_inner.get("lastName")
                        if not info["birthDate"] and u_inner.get("birthDate"):
                            info["birthDate"] = u_inner.get("birthDate")
                        if not info["birthDateEpoch"] and u_inner.get("birthDateEpoch"):
                            info["birthDateEpoch"] = u_inner.get("birthDateEpoch")
                except Exception:
                    pass
    return info


def prepare_profile_update_payload(existing_info: dict) -> tuple:
    """
    بررسی نام و تاریخ تولد اکانت:
    اگر نام یا نام خانوادگی نداشت (یا پیش‌فرض بود)، یک نام تصادفی می‌گذارد.
    اگر تاریخ تولد نداشت، یک تاریخ تولد تصادفی تنظیم می‌کند.
    خروجی: (payload_dict, was_name_generated, was_birth_generated)
    """
    rand_prof = get_random_persian_profile()
    cur_first = (existing_info or {}).get("firstName", "")
    cur_last = (existing_info or {}).get("lastName", "")
    cur_epoch = (existing_info or {}).get("birthDateEpoch") or 0
    cur_email = (existing_info or {}).get("emailAddress") or ""

    name_generated = False
    birth_generated = False

    if _is_missing_name(cur_first) or _is_missing_name(cur_last):
        first_name = rand_prof["firstName"] if _is_missing_name(cur_first) else cur_first.strip()
        last_name = rand_prof["lastName"] if _is_missing_name(cur_last) else cur_last.strip()
        gender_code = rand_prof["genderCode"]
        gender_title = rand_prof["genderTitle"]
        gender_str = rand_prof["gender"]
        name_generated = True
    else:
        first_name = cur_first.strip()
        last_name = cur_last.strip()
        if first_name in FEMALE_FIRST_NAMES:
            gender_code, gender_title, gender_str = 2, "مونث", "female"
        else:
            gender_code, gender_title, gender_str = 1, "مذکر", "male"

    try:
        cur_epoch_int = int(cur_epoch)
    except (ValueError, TypeError):
        cur_epoch_int = 0

    if cur_epoch_int <= 0:
        birth_epoch = rand_prof["birthDateEpoch"]
        birth_generated = True
    else:
        birth_epoch = cur_epoch_int

    payload = {
        "birthDate": "",
        "birthDateEpoch": birth_epoch,
        "customerType": 0,
        "emailAddress": str(cur_email or ""),
        "firstName": first_name,
        "genderCode": gender_code,
        "genderTitle": gender_title,
        "lastName": last_name,
        "gender": gender_str
    }
    return payload, name_generated, birth_generated


def update_profile_in_json_data(data: dict, first_name: str, last_name: str, birth_date_str: str, birth_epoch: int, gender_code: int = 1, customer_id: int = None) -> dict:
    """بروزرسانی نام، نام خانوادگی و تاریخ تولد در ساختار JSON لینک/فایل (localStorage -> user و persist:root)"""
    try:
        if isinstance(data, str):
            data = json.loads(data)
        updated = json.loads(json.dumps(data, ensure_ascii=False))

        for origin in updated.get("origins", []):
            if not isinstance(origin, dict):
                continue
            for item in origin.get("localStorage", []):
                if not isinstance(item, dict):
                    continue
                if item.get("name") == "user" and item.get("value"):
                    try:
                        u_obj = json.loads(urllib.parse.unquote(item["value"]))
                        if isinstance(u_obj, dict):
                            u_obj["firstName"] = first_name
                            u_obj["lastName"] = last_name
                            u_obj["birthDate"] = birth_date_str
                            u_obj["birthDateEpoch"] = birth_epoch
                            u_obj["genderCode"] = gender_code
                            if customer_id and int(customer_id) > 0:
                                u_obj["id"] = int(customer_id)
                            item["value"] = urllib.parse.quote(json.dumps(u_obj, ensure_ascii=False))
                    except Exception:
                        pass
                elif item.get("name") == "persist:root" and item.get("value"):
                    try:
                        p_root = json.loads(item["value"])
                        if "user" in p_root:
                            u_outer = json.loads(p_root["user"])
                            if "user" in u_outer and isinstance(u_outer["user"], dict):
                                u_outer["user"]["firstName"] = first_name
                                u_outer["user"]["lastName"] = last_name
                                u_outer["user"]["birthDate"] = birth_date_str
                                u_outer["user"]["birthDateEpoch"] = birth_epoch
                                u_outer["user"]["genderCode"] = gender_code
                                if customer_id and int(customer_id) > 0:
                                    u_outer["user"]["id"] = int(customer_id)
                                p_root["user"] = json.dumps(u_outer, ensure_ascii=False)
                                item["value"] = json.dumps(p_root, ensure_ascii=False)
                    except Exception:
                        pass
        return updated
    except Exception:
        return data


def format_duration_persian(seconds: int) -> str:
    """تبدیل ثانیه به فرمت خوانای فارسی (روز، ساعت، دقیقه)"""
    neg = seconds < 0
    sec = abs(int(seconds))
    days, rem = divmod(sec, 86400)
    hours, rem = divmod(rem, 3600)
    mins, _ = divmod(rem, 60)

    parts = []
    if days > 0:
        parts.append(f"{days} روز")
    if hours > 0:
        parts.append(f"{hours} ساعت")
    if mins > 0 or not parts:
        parts.append(f"{mins} دقیقه")
    res = " و ".join(parts)
    return f"{res} پیش" if neg else res


def analyze_token_and_refresh_expiration(access_token: str, refresh_token: str, now_ts: int = None) -> dict:
    """
    محاسبه دقیق زمان صدور و انقضای Access Token (از روی فیلدهای JWT: exp, iat, auth_time)
    و بررسی وضعیت و تخمین انقضای Refresh Token (بر اساس زمان صدور توکن / ورود اولیه و عمر ۳۰ روزه offline_access).
    """
    if now_ts is None:
        now_ts = int(time.time())

    jwt_data = decode_jwt_payload(access_token) if access_token else {}
    exp_ts = int(jwt_data.get("exp") or 0)
    iat_ts = int(jwt_data.get("iat") or jwt_data.get("nbf") or 0)
    auth_ts = int(jwt_data.get("auth_time") or iat_ts or 0)

    # ۱. تحلیل Access Token
    if exp_ts > 0:
        acc_rem = exp_ts - now_ts
        acc_exp_date = datetime.fromtimestamp(exp_ts).strftime("%Y-%m-%d %H:%M:%S")
        acc_iat_date = datetime.fromtimestamp(iat_ts).strftime("%Y-%m-%d %H:%M:%S") if iat_ts > 0 else "نامشخص"
        acc_is_valid = acc_rem > 0
        acc_rem_str = format_duration_persian(acc_rem)
        if acc_is_valid:
            acc_status_text = f"🟢 فعال (تا {acc_exp_date} — {acc_rem_str} مانده)"
        else:
            acc_status_text = f"🔴 منقضی شده (در {acc_exp_date} — {acc_rem_str})"
    else:
        acc_rem = -999999
        acc_exp_date = "نامشخص"
        acc_iat_date = "نامشخص"
        acc_is_valid = False
        acc_rem_str = "نامشخص"
        acc_status_text = "❌ فاقد Access Token معتبر" if not access_token else "⚠️ ساختار JWT نامعتبر"

    # ۲. تحلیل Refresh Token
    has_refresh = bool(refresh_token and str(refresh_token).strip())
    auth_date_str = datetime.fromtimestamp(auth_ts).strftime("%Y-%m-%d %H:%M:%S") if auth_ts > 0 else "نامشخص"
    base_ref_ts = iat_ts if iat_ts > 0 else auth_ts

    if has_refresh:
        if base_ref_ts > 0:
            est_ref_exp_ts = base_ref_ts + REFRESH_TOKEN_ESTIMATED_TTL_SECONDS
            ref_rem = est_ref_exp_ts - now_ts
            ref_exp_date = datetime.fromtimestamp(est_ref_exp_ts).strftime("%Y-%m-%d %H:%M:%S")
            ref_rem_str = format_duration_persian(ref_rem)
            session_age_str = format_duration_persian(now_ts - auth_ts) if auth_ts > 0 else "نامشخص"
            if ref_rem > 0:
                ref_status_text = f"🟢 موجود — تخمین انقضا: {ref_exp_date} ({ref_rem_str} مانده | عمر نشست: {session_age_str})"
                ref_est_valid = True
            else:
                ref_status_text = f"🟠 احتمالاً منقضی (گذشته از بازه ۳۰ روزه: {ref_exp_date} — {ref_rem_str})"
                ref_est_valid = False
        else:
            est_ref_exp_ts = 0
            ref_rem = 0
            ref_exp_date = "نیازمند تست آنلاین"
            ref_rem_str = "نامشخص"
            ref_status_text = "🟡 موجود (زمان صدور در JWT یافت نشد — قابل بررسی با تست آنلاین)"
            ref_est_valid = True
    else:
        est_ref_exp_ts = 0
        ref_rem = -999999
        ref_exp_date = "ندارد"
        ref_rem_str = "ندارد"
        ref_status_text = "❌ فاقد Refresh Token"
        ref_est_valid = False

    return {
        "has_access": bool(access_token),
        "acc_is_valid": acc_is_valid,
        "acc_exp_ts": exp_ts,
        "acc_iat_ts": iat_ts,
        "auth_time_ts": auth_ts,
        "acc_exp_date": acc_exp_date,
        "acc_iat_date": acc_iat_date,
        "auth_date": auth_date_str,
        "acc_remaining_sec": acc_rem,
        "acc_remaining_str": acc_rem_str,
        "acc_status_text": acc_status_text,
        "has_refresh": has_refresh,
        "ref_est_valid": ref_est_valid,
        "ref_est_exp_ts": est_ref_exp_ts,
        "ref_est_exp_date": ref_exp_date,
        "ref_remaining_sec": ref_rem,
        "ref_remaining_str": ref_rem_str,
        "ref_status_text": ref_status_text,
    }


class OkalaAPI:
    def __init__(self, custom_headers=None, proxies_list=None):
        self.request_logs = []
        self.proxies_list = proxies_list or []
        if custom_headers:
            self.base_headers = custom_headers.copy()
        else:
            self.base_headers = {
                'accept': 'application/json, text/plain, */*',
                'source': 'okala',
                'ui-version': '2.0',
                'origin': 'https://www.okala.com',
                'User-Agent': random.choice(USER_AGENTS),
                'sec-ch-ua': '"Chromium";v="137", "Not/A)Brand";v="24"',
                'sec-ch-ua-mobile': '?1',
                'sec-ch-ua-platform': '"Android"',
            }

    def log_request(self, method, url, status_code, response_text, proxy_used=None):
        timestamp = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        p_str = mask_proxy(proxy_used)
        self.request_logs.append(
            f"[{timestamp}] {method} {url} | Proxy: {p_str}\n"
            f"Status: {status_code}\n"
            f"Response: {response_text}\n"
            f"{'-'*50}\n"
        )
        if len(self.request_logs) > 4000:
            self.request_logs = self.request_logs[-3000:]

    def make_request(self, method, url, access_token=None, proxy_dict=None, keep_session_ids=False, fast_mode=False, **kwargs):
        headers = self.base_headers.copy()
        if not keep_session_ids:
            headers['X-Correlation-Id'] = str(uuid.uuid4())
            headers['X-User-Unique-Id'] = str(uuid.uuid4())
            headers['session-id'] = str(uuid.uuid4())
        if access_token:
            headers['Authorization'] = f'Bearer {access_token}'
        if 'headers' in kwargs:
            headers.update(kwargs.pop('headers'))

        if not self.proxies_list and (not proxy_dict or 'http' not in proxy_dict):
            self.log_request(method, url, "NO_PROXY_BLOCKED", "Blocked: Proxy is strictly required for all operations.", None)
            return 0, "⛔️ انجام عملیات بدون پروکسی مجاز نیست (هیچ پروکسی فعالی ثبت نشده است)"

        timeout_val = 12 if fast_mode else 18
        start_idx = random.randint(0, max(len(self.proxies_list) - 1, 0))
        max_attempts = max(min(len(self.proxies_list), 5), 3)

        for attempt in range(max_attempts):
            if attempt == 0 and proxy_dict and 'http' in proxy_dict:
                current_proxy = proxy_dict
            else:
                current_proxy = get_proxy_by_index(self.proxies_list, start_idx + attempt) or proxy_dict

            if not current_proxy or 'http' not in current_proxy:
                continue

            try:
                if not fast_mode:
                    time.sleep(random.uniform(0.1, 0.3))
                res = requests.request(method, url, headers=headers, proxies=current_proxy, timeout=timeout_val, **kwargs)
                self.log_request(method, f"{url} (Attempt {attempt+1})", res.status_code, res.text[:500], current_proxy)
                if res.status_code == 200:
                    try:
                        return 200, res.json()
                    except Exception:
                        return 200, {}
                elif res.status_code in [400, 401]:
                    return res.status_code, res.text
                elif res.status_code in [403, 407, 429, 500, 502, 503, 504]:
                    continue
                else:
                    return res.status_code, res.text
            except Exception as e:
                self.log_request(method, f"{url} (Attempt {attempt+1})", "PROXY_OR_NET_ERROR", str(e), current_proxy)
                continue
        return 0, "Network/Proxy Error (All attempts failed)"

    def refresh_token_sequential_proxy(self, refresh_token, start_proxy_idx=0):
        """
        دریافت توکن جدید با چرخش ترتیبی روی پروکسی‌های بعدی در صورت بروز خطای پروکسی.
        خروجی: (state, new_access_token, new_refresh_token, status_code, raw_response)
        """
        if not refresh_token:
            return "unrecoverable", None, None, "NO_TOKEN", "Refresh token is empty"

        url = "https://apigateway.okala.com/api/v1/accounts/tokens"
        data = {
            "grant_type": "refresh_token",
            "client_id": "customer_client_id",
            "client_secret": "u_M{'57j!%LI21#",
            "scope": "offline_access",
            "refresh_token": refresh_token
        }
        total_proxies = len(self.proxies_list)
        if total_proxies == 0:
            self.log_request('POST', url, "NO_PROXY_BLOCKED", "Blocked: Refresh token requires an active proxy.", None)
            return "proxy_error", None, None, "NO_PROXY", "⛔️ نوسازی توکن بدون پروکسی مجاز نیست"

        max_tries = max(min(total_proxies, 6), 3)
        last_status = 0
        last_resp = "No response"

        for step in range(max_tries):
            current_proxy = get_proxy_by_index(self.proxies_list, start_proxy_idx + step)
            if not current_proxy or 'http' not in current_proxy:
                continue
            headers = self.base_headers.copy()
            headers["content-type"] = "application/x-www-form-urlencoded"
            headers['X-Correlation-Id'] = str(uuid.uuid4())
            headers['X-User-Unique-Id'] = str(uuid.uuid4())
            headers['session-id'] = str(uuid.uuid4())

            try:
                res = requests.post(url, headers=headers, data=data, proxies=current_proxy, timeout=12)
                self.log_request('POST', f"{url} (ProxyStep {step+1})", res.status_code, res.text[:500], current_proxy)
                last_status = res.status_code
                last_resp = res.text

                if res.status_code == 200:
                    resp_json = res.json()
                    new_acc = resp_json.get('access_token')
                    new_ref = resp_json.get('refresh_token')
                    if new_acc:
                        return "success", new_acc, new_ref, 200, resp_json
                    return "unrecoverable", None, None, 200, res.text
                elif res.status_code in [400, 401]:
                    return "unrecoverable", None, None, res.status_code, res.text
                else:
                    continue
            except Exception as e:
                self.log_request('POST', f"{url} (ProxyStep {step+1})", "PROXY_ERROR", str(e), current_proxy)
                last_status = "PROXY_ERROR"
                last_resp = str(e)
                continue

        return "proxy_error", None, None, last_status, last_resp

    def check_access_token_alive(self, access_token, start_proxy_idx=0):
        """تست مستقیم سلامت Access Token از طریق سرور اکالا"""
        if not access_token:
            return "dead", 401, "No access token"
        proxy_dict = get_proxy_by_index(self.proxies_list, start_proxy_idx)
        status, resp = self.get_addresses_api(access_token, proxy_dict=proxy_dict, fast_mode=True)
        if status == 200:
            return "alive", 200, resp
        elif status in [400, 401]:
            return "dead", status, resp
        return "proxy_error", status, resp

    def verify_and_renew_account(self, access_token, refresh_token, start_proxy_idx=0):
        """بررسی همزمان Refresh و Access"""
        last_status, last_resp = 0, "Empty tokens"

        if refresh_token:
            r_state, new_acc, new_ref, r_status, r_resp = self.refresh_token_sequential_proxy(refresh_token, start_proxy_idx)
            last_status, last_resp = r_status, r_resp
            if r_state == "success" and new_acc:
                return "refreshed", new_acc, (new_ref or refresh_token), 200, r_resp
            elif r_state == "proxy_error" and not access_token:
                return "proxy_error", None, None, r_status, r_resp

        if access_token:
            a_state, a_status, a_resp = self.check_access_token_alive(access_token, start_proxy_idx)
            if a_state == "alive":
                return "access_only", access_token, (refresh_token or ""), 200, a_resp
            elif a_state == "proxy_error":
                return "proxy_error", None, None, a_status, a_resp

        return "unrecoverable", None, None, last_status, last_resp

    def check_discount_api(self, token, uid, proxy_dict=None, fast_mode=True):
        url = f"https://apigateway.okala.com/api/discount/v1/discounts/customer/{uid}"
        return self.make_request('GET', url, access_token=token, proxy_dict=proxy_dict, fast_mode=fast_mode)

    def get_addresses_api(self, token, proxy_dict=None, fast_mode=True):
        url = "https://apigateway.okala.com/api/v1/accounts/userprofile/getcustomeraddresseswithpaging?pageIndex=1&pageSize=15"
        return self.make_request('GET', url, access_token=token, proxy_dict=proxy_dict, fast_mode=fast_mode)

    def get_address_react_api(self, token, customer_id, proxy_dict=None, fast_mode=True):
        url = 'https://apigateway.okala.com/api/voyager/CustomerAddress/CustomerAddressForReact'
        return self.make_request('GET', url, access_token=token, proxy_dict=proxy_dict, fast_mode=fast_mode, params={'customerId': customer_id})

    def add_address_api(self, token, customer_id, addr_data: dict, proxy_dict=None, fast_mode=True):
        """
        ساخت و ثبت آدرس در اکانت دقیقاً بر اساس اطلاعات فایل Main (9).py
        """
        url = 'https://apigateway.okala.com/api/voyager/C/CustomerAccount/AddAddress/'
        plaque_val = addr_data.get('plaque') or '1'
        unit_val = addr_data.get('unit') or '1'
        address_text = addr_data.get('address')
        if not address_text or not str(address_text).strip():
            address_text = 'آدرس ثبت شده از نقشه'

        payload = {
            'id': 0,
            'customerId': customer_id,
            'mobilePhone': '',
            'ShoppingSectorPartId': '0',
            'shoppingSectorId': '0',
            'plaque': str(plaque_val),
            'unit': str(unit_val),
            'lat': float(addr_data.get('lat', 35.69975)),
            'lng': float(addr_data.get('lng', 51.33551)),
            'title': None,
            'addressTypeId': 3,
            'oprationDuration': random.randint(10000, 20000),
            'address': str(address_text),
            'mapPlatform': 'ParsiMap'
        }
        if addr_data.get('cityId'):
            payload['cityId'] = int(addr_data['cityId'])

        status, res = self.make_request('POST', url, access_token=token, proxy_dict=proxy_dict, fast_mode=fast_mode, json=payload)
        if status not in (200, 401) and 'cityId' not in payload:
            payload['cityId'] = 129
            status, res = self.make_request('POST', url, access_token=token, proxy_dict=proxy_dict, fast_mode=fast_mode, json=payload)
        return status, res

    def delete_address_api(self, token, address_id, proxy_dict=None, fast_mode=True):
        url = f'https://apigateway.okala.com/api/voyager/C/CustomerAccount/DeleteAddress/{address_id}/'
        return self.make_request('DELETE', url, access_token=token, proxy_dict=proxy_dict, fast_mode=fast_mode)

    def update_customer_profile_api(self, token, payload: dict, proxy_dict=None, fast_mode=True):
        """
        بروزرسانی پروفایل مشتری (نام، نام خانوادگی، تاریخ تولد و جنسیت)
        دقیقاً مطابق ساختار شبکه اکالا:
        POST https://apigateway.okala.com/api/voyager/C/CustomerAccount/UpdateCustomer
        """
        url = "https://apigateway.okala.com/api/voyager/C/CustomerAccount/UpdateCustomer"
        extra_headers = {
            "Content-Type": "application/json",
            "X-Skip-Authorization": "false",
            "advertising_id": "null",
            "idfa": "null",
            "metrix_user_id": "null"
        }
        return self.make_request(
            'POST',
            url,
            access_token=token,
            proxy_dict=proxy_dict,
            fast_mode=fast_mode,
            json=payload,
            headers=extra_headers
        )

    def get_orders_api(self, token, proxy_dict=None, keep_session_ids=False, fast_mode=True, customer_id=None, data_dict=None):
        uid = customer_id or get_numeric_customer_id_from_token(token, data_dict)
        url = "https://apigateway.okala.com/api/v1/customerorders/list"
        params = {"PageNumber": "1", "PageSize": "50"}
        if uid and int(uid) > 0:
            params["customerId"] = str(uid)
        extra_headers = {
            "X-Skip-Authorization": "false",
            "advertising_id": "null",
            "idfa": "null",
            "metrix_user_id": "null"
        }
        return self.make_request(
            'GET',
            url,
            access_token=token,
            proxy_dict=proxy_dict,
            keep_session_ids=keep_session_ids,
            fast_mode=fast_mode,
            params=params,
            headers=extra_headers
        )


def extract_orders_signature(status, response_data) -> tuple:
    """
    استخراج دقیق تعداد کل سفارشات + شناسه آخرین سفارش (latest_order_id)
    برای تشخیص ۱۰۰٪ دقیق خریدهای چندباره (خرید اول، دوم، سوم، دهم و...) روی یک خط.
    خروجی: (ok: bool, has_orders: bool, total_count: int, latest_order_id: str)
    """
    if status != 200 or not isinstance(response_data, dict):
        return False, False, 0, ""
    if response_data.get("hasValidationError") is True or response_data.get("success") is False:
        return False, False, 0, ""

    data = response_data.get("data")
    if data is None:
        return True, False, 0, ""

    orders_list = []
    explicit_total = None

    if isinstance(data, list):
        orders_list = data
    elif isinstance(data, dict):
        for k in ("totalRecords", "totalCount", "count"):
            val = data.get(k)
            if val is not None:
                try:
                    v_int = int(val)
                    if v_int >= 0:
                        explicit_total = v_int
                        break
                except (ValueError, TypeError):
                    pass
        items_field = data.get("items")
        if isinstance(items_field, dict):
            orders_list = items_field.get("orders") or items_field.get("items") or []
            if explicit_total is None:
                for k in ("totalRecords", "totalCount"):
                    if items_field.get(k) is not None:
                        try:
                            explicit_total = int(items_field.get(k))
                            break
                        except Exception:
                            pass
        elif isinstance(items_field, list):
            orders_list = items_field
        elif isinstance(data.get("orders"), list):
            orders_list = data.get("orders")

    if not isinstance(orders_list, list):
        orders_list = []

    total_count = explicit_total if (explicit_total is not None and explicit_total >= len(orders_list)) else len(orders_list)
    latest_order_id = ""
    if orders_list and isinstance(orders_list[0], dict):
        first_ord = orders_list[0]
        raw_id = (
            first_ord.get("id")
            or first_ord.get("orderId")
            or first_ord.get("factorId")
            or first_ord.get("orderNumber")
            or first_ord.get("trackingCode")
            or first_ord.get("createDate")
            or first_ord.get("orderDate")
            or ""
        )
        latest_order_id = str(raw_id).strip()

    return True, (total_count > 0), total_count, latest_order_id


def parse_orders_response(status, response_data):
    if status == 200 and isinstance(response_data, dict):
        if response_data.get("hasValidationError") is True or response_data.get("success") is False:
            return False, False, 0
        data = response_data.get('data')
        if data is None:
            return True, False, 0
        if isinstance(data, list):
            return True, len(data) > 0, len(data)
        elif isinstance(data, dict):
            total_records = data.get('totalRecords')
            if total_records is not None:
                try:
                    tr_int = int(total_records)
                    if tr_int > 0:
                        return True, True, tr_int
                except (ValueError, TypeError):
                    pass
            total_count = data.get('totalCount')
            if total_count is not None:
                try:
                    tc_int = int(total_count)
                    if tc_int > 0:
                        return True, True, tc_int
                except (ValueError, TypeError):
                    pass
            items_field = data.get('items')
            if isinstance(items_field, dict):
                orders_list = items_field.get('orders') or items_field.get('items') or []
                if isinstance(orders_list, list):
                    return True, len(orders_list) > 0, len(orders_list)
            elif isinstance(items_field, list):
                return True, len(items_field) > 0, len(items_field)
            orders = data.get('orders') or []
            if isinstance(orders, list):
                return True, len(orders) > 0, len(orders)
        return True, False, 0
    return False, False, 0


def parse_addresses_response(status, response_data):
    if status == 200 and isinstance(response_data, dict):
        addresses = response_data.get('data', {}).get('customerAddressResponseItems', [])
        if isinstance(addresses, list):
            return True, len(addresses) > 0, len(addresses)
        return True, False, 0
    return False, False, 0


def check_order_history_sync(api_instance, token, proxy_dict):
    status, response_data = api_instance.get_orders_api(token, proxy_dict=proxy_dict, keep_session_ids=True, fast_mode=False)
    ok, has_orders, count = parse_orders_response(status, response_data)
    return ok, has_orders, count, status, response_data


async def send_step_log(bot, chat_id, title: str, status_code, raw_response, proxy_dict=None, extra_logs=None):
    """ارسال ایمن گزارش و پاسخ سرور پس از هر عملیات"""
    p_str = html.escape(mask_proxy(proxy_dict))
    raw_str = json.dumps(raw_response, ensure_ascii=False) if isinstance(raw_response, (dict, list)) else str(raw_response)
    escaped_resp = html.escape(raw_str[:700])

    log_text = (
        f"🛰 <b>گزارش تراکنش | {html.escape(title)}</b>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"🛡 <b>مسیر ارتباطی:</b> <code>{p_str}</code>\n"
        f"📶 <b>کد پاسخ HTTP:</b> <code>{html.escape(str(status_code))}</code>\n"
        f"🗂 <b>خروجی دریافتی سرور:</b>\n<pre>{escaped_resp}</pre>"
    )
    if extra_logs:
        escaped_extra = html.escape("".join(extra_logs)[-800:])
        log_text += f"\n🧭 <b>ریز لاگ شبکه:</b>\n<pre>{escaped_extra}</pre>"

    try:
        await bot.send_message(chat_id=chat_id, text=log_text, parse_mode='HTML')
    except Exception as e:
        logging.error(f"Error sending step log: {e}")


# ==========================================
# تبدیل دیتا برای وب
# ==========================================
def format_for_injector(auth_data):
    access_token = auth_data.get("access_token", "")
    refresh_token = auth_data.get("refresh_token", "")
    user_info = auth_data.get("UserInfo", {})
    jwt_data = decode_jwt_payload(access_token)

    uid_val = user_info.get("Id") or jwt_data.get("userId") or 0
    alt_id = user_info.get("AlternativeId") or jwt_data.get("cerberusId") or ""
    alt_cust_id = user_info.get("AlternativeCustomerId") or jwt_data.get("alternativeCustomerId") or 0
    mobile = clean_digits(str(user_info.get("MobilePhone") or jwt_data.get("mobilePhone") or ""))

    user_dict = {
        "id": uid_val,
        "alternativeId": alt_id,
        "alternativeCustomerId": alt_cust_id,
        "firstName": user_info.get("FirstName", "کاربر"),
        "lastName": user_info.get("LastName", "اکالا"),
        "birthDate": "",
        "genderCode": user_info.get("GenderCode", 1),
        "emailAddress": user_info.get("EmailAddress", ""),
        "userName": user_info.get("UserName", mobile),
        "mobilePhone": mobile,
        "stateCode": user_info.get("StateCode", 1),
        "customerIsLoggedInForFirstTime": user_info.get("CustomerIsLoggedInForFirstTime", False),
        "firstLoginDateTime": user_info.get("FirstLoginDateTime", ""),
        "state": user_info.get("State", False),
        "hasAddress": user_info.get("HasAddress", False),
        "birthDateEpoch": user_info.get("BirthDateEpoch", 0)
    }

    user_url_encoded = urllib.parse.quote(json.dumps(user_dict, ensure_ascii=False))
    persist_user_inner = user_dict.copy()
    persist_user_inner["token"] = access_token

    persist_root_dict = {
        "user": json.dumps({"user": persist_user_inner, "discountCode": None}, ensure_ascii=False),
        "cart": json.dumps({"cartData": [], "totalCartsCount": 0, "showDrawer": False, "cartTotalPrice": 0}),
        "mapInfo": json.dumps({"defaultViewPort": {"latitude": 35.69976, "longitude": 51.33808, "id": 129, "name": "تهران"}, "viewport": {"latitude": 35.69976, "longitude": 51.33808}, "selectedCity": {"id": 129, "name": "تهران", "lat": 35.69975, "lng": 51.33551}, "mapCityName": "تهران"}, ensure_ascii=False),
        "eventData": json.dumps({"isLoggedIn": True, "platform": "web", "viewedLayersCount": 0, "activeDiscountCodesCount": 0, "sessionLayersViewedCount": 0}),
        "_persist": json.dumps({"version": -1, "rehydrated": True})
    }

    persist_root_str = json.dumps(persist_root_dict, ensure_ascii=False)

    return {
        "cookies": [
            {"name": "tokenMS", "value": access_token, "domain": ".okala.com", "path": "/", "secure": True, "sameSite": "None"},
            {"name": "token", "value": access_token, "domain": ".okala.com", "path": "/", "secure": True, "sameSite": "None"},
            {"name": "refresh_token", "value": refresh_token, "domain": ".okala.com", "path": "/", "secure": True, "sameSite": "None"}
        ],
        "origins": [{
            "origin": "https://www.okala.com",
            "localStorage": [
                {"name": "tokenMS", "value": access_token}, {"name": "user", "value": user_url_encoded},
                {"name": "city_name", "value": "تهران"}, {"name": "city_id", "value": "129"},
                {"name": "persist:root", "value": persist_root_str}
            ]
        }]
    }


async def ensure_proxies_available(bot, chat_id: int, query=None) -> list:
    """الزام وجود پروکسی قبل از اجرای هرگونه عملیات حساس (نوسازی توکن، بررسی تخفیف، استعلام خرید، تبدیل زیپ و...)"""
    proxies_list = await get_all_proxies_from_db()
    if proxies_list:
        return proxies_list

    if query:
        try:
            await query.answer("⛔️ اجرای این عملیات بدون پروکسی مجاز نیست! ابتدا پروکسی ثبت کنید.", show_alert=True)
        except Exception:
            pass

    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("🛡 ثبت و تنظیم پروکسی‌ها", callback_data="admin_set_proxy")],
        [InlineKeyboardButton("🔙 بازگشت به داشبورد مدیریت", callback_data="admin_panel")]
    ])
    err_text = (
        "⛔️ <b>توقف عملیات | عدم وجود پروکسی فعال</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        "🛡 برای حفظ امنیت اکانت‌ها و جلوگیری از مسدود شدن آی‌پی سرور، اجرای هرگونه عملیات "
        "(نوسازی توکن‌ها، بررسی تخفیف، استعلام خرید، غربالگری خام، بروزرسانی پروفایل و تبدیل فایل زیپ) <b>بدون پروکسی مطلقاً غیرمجاز است</b>.\n\n"
        "👇 لطفاً ابتدا از طریق دکمه زیر لیست پروکسی‌های خود را ثبت نمایید:"
    )
    if query and query.message:
        try:
            await query.edit_message_text(err_text, reply_markup=kb, parse_mode='HTML')
            return []
        except Exception:
            pass
    try:
        await bot.send_message(chat_id=chat_id, text=err_text, reply_markup=kb, parse_mode='HTML')
    except Exception:
        pass
    return []


async def register_link_metadata(phone: str, link: str, source: str = "system", tg_id: int = 0, tg_name: str = "سیستم", tg_user: str = "", force_new_timestamp: bool = False):
    """ثبت دقیق تاریخ و متادیتای ساخت لینک برای گزارش‌گیری و خروجی‌های تاریخ‌محور"""
    try:
        now_str = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        clean_p = clean_digits(str(phone or ""))
        lid = link.split('/acc/')[-1].strip() if (link and '/acc/' in link) else ""
        meta_obj = {
            "tg_id": tg_id,
            "tg_name": tg_name or "سیستم",
            "tg_user": tg_user or "",
            "phone": clean_p or "نامشخص",
            "link": link,
            "source": source,
            "created_at": now_str
        }
        if lid:
            if not force_new_timestamp:
                existing_meta = await redis_client.get(f"link_meta:{lid}")
                if existing_meta:
                    try:
                        old_m = json.loads(existing_meta)
                        if old_m.get("created_at"):
                            meta_obj["created_at"] = old_m["created_at"]
                        if old_m.get("tg_id") and not tg_id:
                            meta_obj["tg_id"] = old_m["tg_id"]
                            meta_obj["tg_name"] = old_m.get("tg_name", meta_obj["tg_name"])
                            meta_obj["tg_user"] = old_m.get("tg_user", meta_obj["tg_user"])
                    except Exception:
                        pass
            await redis_client.set(f"link_meta:{lid}", json.dumps(meta_obj, ensure_ascii=False))
        if source in ("otp_login", "zip_batch", "revive_new", "post_order_relink"):
            await redis_client.rpush("global_link_logs", json.dumps(meta_obj, ensure_ascii=False))
    except Exception as e:
        logging.error(f"Error registering link metadata: {e}")


def apply_cart_template_to_account_json(account_data: dict, cart_template: dict = None) -> dict:
    """
    تعریف مجدد سبد خرید روی دیتای اکانت پس از ثبت سفارش:
    - اگر ادمین «الگوی سبد خرید» (Cart Template) تنظیم کرده باشد، سبد خرید (cart) و شهر/نقشه (mapInfo)
      دقیقاً از روی الگو روی لینک جدیدِ اکانت تعریف می‌شود.
    - در غیر این صورت، سبد خرید قبلی کاملاً پاکسازی شده و یک سبد خرید نو و آماده سفارش تعریف می‌گردد.
    """
    try:
        if isinstance(account_data, str):
            account_data = json.loads(account_data)
        updated = json.loads(json.dumps(account_data, ensure_ascii=False))

        default_cart_str = json.dumps({"cartData": [], "totalCartsCount": 0, "showDrawer": False, "cartTotalPrice": 0}, ensure_ascii=False)
        template_cart_str = default_cart_str
        template_map_str = None
        template_city_name = None
        template_city_id = None

        if isinstance(cart_template, dict):
            if cart_template.get("cart_json"):
                template_cart_str = cart_template["cart_json"]
            if cart_template.get("map_json"):
                template_map_str = cart_template["map_json"]
            if cart_template.get("city_name"):
                template_city_name = cart_template["city_name"]
            if cart_template.get("city_id"):
                template_city_id = cart_template["city_id"]

        for origin in updated.get("origins", []):
            if not isinstance(origin, dict):
                continue
            ls_list = origin.get("localStorage", [])
            if not isinstance(ls_list, list):
                continue

            for item in ls_list:
                if not isinstance(item, dict):
                    continue
                if item.get("name") == "city_name" and template_city_name:
                    item["value"] = str(template_city_name)
                elif item.get("name") == "city_id" and template_city_id:
                    item["value"] = str(template_city_id)
                elif item.get("name") == "persist:root" and item.get("value"):
                    try:
                        p_root = json.loads(item["value"])
                        p_root["cart"] = template_cart_str
                        if template_map_str:
                            p_root["mapInfo"] = template_map_str
                        if "user" in p_root:
                            u_outer = json.loads(p_root["user"])
                            u_outer["discountCode"] = None
                            p_root["user"] = json.dumps(u_outer, ensure_ascii=False)
                        item["value"] = json.dumps(p_root, ensure_ascii=False)
                    except Exception:
                        pass

        return updated
    except Exception as e:
        logging.error(f"Error applying cart template: {e}")
        return account_data


async def extract_cart_template_from_input(raw_text: str, loop) -> tuple:
    """
    استخراج الگوی سبد خرید (cart + mapInfo + شهر) از لینک اکانت الگو یا فایل JSON ارسالی ادمین.
    خروجی: (template_dict, summary_description, error_message)
    """
    text = (raw_text or "").strip()
    if not text:
        return None, None, "❌ ورودی خالی است."

    data = None
    url_match = re.search(r'(https?://[^\s]+)', text)
    if url_match:
        target_url = url_match.group(1).strip()
        data, _ = await resolve_account_data_from_url(target_url, loop)
    else:
        try:
            data = json.loads(text)
        except Exception:
            pass

    if not isinstance(data, dict):
        return None, None, "❌ لینک یا ساختار JSON ارسالی معتبر نیست."

    cart_json_str = None
    map_json_str = None
    city_name = "تهران"
    city_id = "129"
    items_count = 0
    total_price = 0

    for origin in data.get("origins", []):
        if not isinstance(origin, dict):
            continue
        for item in origin.get("localStorage", []):
            if not isinstance(item, dict):
                continue
            name = item.get("name")
            val = item.get("value")
            if name == "city_name" and val:
                city_name = val
            elif name == "city_id" and val:
                city_id = val
            elif name == "persist:root" and val:
                try:
                    p_root = json.loads(val)
                    if "cart" in p_root:
                        cart_json_str = p_root["cart"]
                        c_obj = json.loads(cart_json_str) if isinstance(cart_json_str, str) else cart_json_str
                        if isinstance(c_obj, dict):
                            cart_data = c_obj.get("cartData") or []
                            items_count = c_obj.get("totalCartsCount") or len(cart_data)
                            total_price = c_obj.get("cartTotalPrice") or 0
                    if "mapInfo" in p_root:
                        map_json_str = p_root["mapInfo"]
                except Exception:
                    pass

    if not cart_json_str:
        cart_json_str = json.dumps({"cartData": [], "totalCartsCount": 0, "showDrawer": False, "cartTotalPrice": 0}, ensure_ascii=False)

    template_obj = {
        "cart_json": cart_json_str if isinstance(cart_json_str, str) else json.dumps(cart_json_str, ensure_ascii=False),
        "map_json": map_json_str if isinstance(map_json_str, str) else (json.dumps(map_json_str, ensure_ascii=False) if map_json_str else None),
        "city_name": city_name,
        "city_id": city_id,
        "items_count": items_count,
        "total_price": total_price,
        "updated_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    }
    desc = f"شهر: {city_name} | آیتم‌های سبد: {items_count} | مبلغ سبد: {total_price:,} ریال"
    return template_obj, desc, None


async def collect_all_links_unified() -> list:
    """
    جمع‌آوری یکپارچه و بدون تکرار تمامی لینک‌های فعال موجود در سیستم به همراه:
    شماره تلفن، لینک، تاریخ و ساعت ساخت (YYYY-MM-DD HH:MM:SS)، نام سازنده و منبع.
    لینک‌های منقضی‌شده (حذف‌شده از acc_link:*) به صورت خودکار فیلتر می‌شوند تا فقط لینک‌های معتبر خروجی گرفته شوند.
    """
    by_link = {}
    phone_to_meta = {}

    # ۰. دریافت لیست کلیدهای واقعاً فعال در دیتابیس
    active_lids = set()
    try:
        link_keys = await redis_client.keys("acc_link:*")
        for lk in link_keys:
            active_lids.add(lk.replace("acc_link:", "").strip())
    except Exception:
        pass

    # ۱. خواندن تاریخچه global_link_logs
    try:
        raw_logs = await redis_client.lrange("global_link_logs", 0, -1)
        for item in raw_logs:
            try:
                entry = json.loads(item)
                lnk = (entry.get("link") or "").strip()
                if not lnk:
                    continue
                lid = lnk.split("/acc/")[-1].strip() if "/acc/" in lnk else ""
                if active_lids and lid and lid not in active_lids:
                    continue
                ph = clean_digits(str(entry.get("phone") or "")) or "نامشخص"
                c_at = entry.get("created_at") or ""
                rec = {
                    "phone": ph,
                    "link": lnk,
                    "created_at": c_at,
                    "date": c_at[:10] if len(c_at) >= 10 else "نامشخص",
                    "tg_id": entry.get("tg_id", 0),
                    "tg_name": entry.get("tg_name") or "کاربر/سیستم",
                    "tg_user": entry.get("tg_user") or "",
                    "source": entry.get("source") or "login"
                }
                by_link[lnk] = rec
                if ph and ph != "نامشخص":
                    phone_to_meta[ph] = rec
            except Exception:
                pass
    except Exception:
        pass

    # ۲. خواندن متادیتای اختصاصی link_meta:*
    try:
        meta_keys = await redis_client.keys("link_meta:*")
        for mk in meta_keys:
            try:
                lid = mk.replace("link_meta:", "").strip()
                if active_lids and lid not in active_lids:
                    continue
                raw_m = await redis_client.get(mk)
                if not raw_m:
                    continue
                entry = json.loads(raw_m)
                lnk = (entry.get("link") or "").strip()
                if not lnk:
                    continue
                ph = clean_digits(str(entry.get("phone") or "")) or "نامشخص"
                c_at = entry.get("created_at") or ""
                if lnk not in by_link or (c_at and by_link[lnk].get("date") == "نامشخص") or entry.get("source") == "post_order_relink":
                    rec = {
                        "phone": ph,
                        "link": lnk,
                        "created_at": c_at,
                        "date": c_at[:10] if len(c_at) >= 10 else "نامشخص",
                        "tg_id": entry.get("tg_id", 0),
                        "tg_name": entry.get("tg_name") or "سیستم",
                        "tg_user": entry.get("tg_user") or "",
                        "source": entry.get("source") or "system"
                    }
                    by_link[lnk] = rec
                    if ph and ph != "نامشخص":
                        phone_to_meta[ph] = rec
            except Exception:
                pass
    except Exception:
        pass

    # ۳. بررسی تمامی کلیدهای فعال acc_link:* در دیتابیس تا هیچ لینکی جا نماند
    try:
        for lid in active_lids:
            final_url = f"{WEB_DOMAIN}/acc/{lid}"
            if final_url in by_link and by_link[final_url].get("phone") != "نامشخص":
                continue

            phone = "نامشخص"
            try:
                link_data = await redis_client.get(f"acc_link:{lid}")
                if link_data:
                    data_json = json.loads(link_data)
                    _, _, extr_p = extract_tokens_from_json_data(data_json)
                    if extr_p:
                        phone = clean_digits(str(extr_p))
            except Exception:
                pass

            if final_url in by_link:
                if phone != "نامشخص":
                    by_link[final_url]["phone"] = phone
            else:
                prev_m = phone_to_meta.get(phone, {})
                c_at = prev_m.get("created_at", "")
                by_link[final_url] = {
                    "phone": phone,
                    "link": final_url,
                    "created_at": c_at,
                    "date": c_at[:10] if len(c_at) >= 10 else "بدون تاریخ",
                    "tg_id": prev_m.get("tg_id", 0),
                    "tg_name": prev_m.get("tg_name", "سیستم/زیپ"),
                    "tg_user": prev_m.get("tg_user", ""),
                    "source": prev_m.get("source", "db")
                }
    except Exception as e:
        logging.error(f"Error scanning acc_link keys: {e}")

    records = list(by_link.values())
    records.sort(key=lambda x: x.get("created_at") or "", reverse=True)
    return records


async def build_phone_to_link_map() -> dict:
    """ساخت نقشه سریع از شماره تلفن به آخرین لینک فعال در دیتابیس"""
    phone_to_latest_link = {}
    try:
        raw_logs = await redis_client.lrange("global_link_logs", 0, -1)
        for item in raw_logs:
            try:
                entry = json.loads(item)
                p = clean_digits(str(entry.get('phone', '')))
                if p and entry.get('link'):
                    phone_to_latest_link[p] = entry['link']
            except Exception:
                pass
    except Exception:
        pass
    return phone_to_latest_link


async def ensure_permanent_link_for_db_account(phone: str, old_acc: str, access_token: str, old_ref: str, refresh_token: str, phone_to_latest_link: dict) -> str:
    """اطمینان از وجود و بروز بودن لینک دائمی برای اکانت دیتابیس"""
    link = phone_to_latest_link.get(phone) or await redis_client.get(f"phone_active_link:{phone}")
    link_id = link.split('/acc/')[-1].strip() if (link and '/acc/' in link) else None

    if link_id and await redis_client.exists(f"acc_link:{link_id}"):
        if access_token != old_acc:
            old_l_data = await redis_client.get(f"acc_link:{link_id}")
            updated_l = update_tokens_in_data(old_l_data, old_acc, access_token, old_ref, refresh_token)
            await redis_client.set(f"acc_link:{link_id}", json.dumps(updated_l, ensure_ascii=False))
        final_url = f"{WEB_DOMAIN}/acc/{link_id}"
        await redis_client.set(f"phone_active_link:{phone}", final_url)
        return final_url
    else:
        if not link_id:
            link_id = str(uuid.uuid4())[:12]
        auth_data = {"access_token": access_token, "refresh_token": refresh_token or "", "UserInfo": {"MobilePhone": phone}}
        injection_json = format_for_injector(auth_data)
        await redis_client.set(f"acc_link:{link_id}", json.dumps(injection_json, ensure_ascii=False))
        final_url = f"{WEB_DOMAIN}/acc/{link_id}"
        await redis_client.set(f"phone_active_link:{phone}", final_url)
        await register_link_metadata(phone, final_url, source="db_auto")
        return final_url


# ==========================================
# استخراج آدرس از لینک الگو، متن دلخواه یا پیش‌فرض (بر اساس Main 9)
# ==========================================
async def resolve_address_config_from_input(raw_text: str, proxies_list: list) -> tuple:
    """
    تشخیص هوشمند آدرس ورودی برای ساخت آدرس:
    ۱. اگر کاربر «پیشفرض» یا «default» بفرستد -> آدرس پیش‌فرض تهران.
    ۲. اگر کاربر لینک اکانت بفرستد -> استخراج اولین آدرس ثبت‌شده در آن اکانت (یا mapInfo آن مطابق Main 9).
    ۳. اگر کاربر متن آدرس یا فرمت lat,lng,address بفرستد -> ساخت آدرس با همان مشخصات.
    خروجی: (addr_dict, description_str, error_str)
    """
    text = (raw_text or "").strip()
    if not text or text in ["پیشفرض", "پیش‌فرض", "default", "Default", "تهران", "1"]:
        return DEFAULT_TEHRAN_ADDRESS.copy(), "آدرس پیش‌فرض تهران (خیابان آزادی)", None

    # بررسی اینکه آیا ورودی یک لینک اکانت است
    url_match = re.search(r'(https?://[^\s]+)', text)
    if url_match:
        target_url = url_match.group(1).strip()
        data = None
        if '/acc/' in target_url:
            lid = target_url.split('/acc/')[-1].strip()
            raw_redis = await redis_client.get(f"acc_link:{lid}")
            if raw_redis:
                try:
                    data = json.loads(raw_redis)
                except Exception:
                    pass
        if not data:
            try:
                loop = asyncio.get_running_loop()
                res = await loop.run_in_executor(executor, lambda: requests.get(target_url, timeout=15))
                if res.status_code == 200:
                    data = res.json()
            except Exception as e:
                return None, None, f"❌ خطا در دریافت اطلاعات از لینک الگو: {e}"

        if not isinstance(data, dict):
            return None, None, "❌ لینک ارسالی معتبر نیست یا اطلاعات اکانت در آن یافت نشد."

        api = OkalaAPI(proxies_list=proxies_list)
        t_acc, t_ref, _ = extract_tokens_from_json_data(data)
        loop = asyncio.get_running_loop()

        if not t_acc and t_ref:
            st, new_acc, new_ref, _, _ = await loop.run_in_executor(executor, api.refresh_token_sequential_proxy, t_ref, 0)
            if st == "success" and new_acc:
                t_acc = new_acc
                t_ref = new_ref or t_ref

        if not t_acc:
            return None, None, "❌ توکن معتبری در لینک الگو یافت نشد."

        t_uid = get_numeric_customer_id_from_token(t_acc, data)
        proxy_dict = get_proxy_by_index(proxies_list, 0)

        status, addr_res = await loop.run_in_executor(executor, api.get_address_react_api, t_acc, t_uid, proxy_dict, True)
        if status == 401 and t_ref:
            st, new_acc, new_ref, _, _ = await loop.run_in_executor(executor, api.refresh_token_sequential_proxy, t_ref, 0)
            if st == "success" and new_acc:
                t_acc = new_acc
                t_uid = get_numeric_customer_id_from_token(t_acc, data)
                status, addr_res = await loop.run_in_executor(executor, api.get_address_react_api, t_acc, t_uid, proxy_dict, True)

        template_addr = None
        if status == 200 and isinstance(addr_res, dict) and isinstance(addr_res.get('data'), list) and len(addr_res['data']) > 0:
            template_addr = addr_res['data'][0]
        else:
            status_p, addr_p = await loop.run_in_executor(executor, api.get_addresses_api, t_acc, proxy_dict, True)
            paged_items = (addr_p.get('data') or {}).get('customerAddressResponseItems') if isinstance(addr_p, dict) else None
            if status_p == 200 and isinstance(paged_items, list) and len(paged_items) > 0:
                template_addr = paged_items[0]

        if template_addr and isinstance(template_addr, dict):
            final_addr = {
                'lat': float(template_addr.get('lat', 35.69975)),
                'lng': float(template_addr.get('lng', 51.33551)),
                'address': template_addr.get('address') or 'آدرس ثبت شده از نقشه',
                'plaque': str(template_addr.get('plaque') or '1'),
                'unit': str(template_addr.get('unit') or '1'),
                'cityId': template_addr.get('cityId') or 129
            }
            return final_addr, f"استخراج‌شده از اکانت الگو ({final_addr['address'][:40]})", None

        # Fallback به mapInfo داخل localStorage اکانت الگو (مطابق Main 9)
        lat, lng = 35.69975, 51.33551
        addr_text = "تهران، آدرس استخراج شده از نقشه"
        city_id = 129
        try:
            for origin in (data.get('origins') or []):
                if isinstance(origin, dict):
                    for item in (origin.get('localStorage') or []):
                        if isinstance(item, dict) and item.get('name') == 'mapInfo':
                            map_info = json.loads(item.get('value') or '{}')
                            if isinstance(map_info, dict) and isinstance(map_info.get('selectedCity'), dict):
                                lat = float(map_info['selectedCity'].get('lat', lat))
                                lng = float(map_info['selectedCity'].get('lng', lng))
                                addr_text = map_info['selectedCity'].get('name', addr_text) + "، خیابان اصلی"
                                city_id = map_info['selectedCity'].get('id') or 129
        except Exception:
            pass

        final_addr = {
            'lat': lat,
            'lng': lng,
            'address': addr_text,
            'plaque': '1',
            'unit': '1',
            'cityId': city_id
        }
        return final_addr, f"استخراج‌شده از نقشه اکانت الگو ({addr_text})", None

    # بررسی فرمت مختصات سفارشی: lat,lng,address,plaque,unit
    parts = [p.strip() for p in re.split(r'[,،|]+', clean_digits(text)) if p.strip()]
    if len(parts) >= 2:
        try:
            lat_v = float(parts[0])
            lng_v = float(parts[1])
            addr_str = parts[2] if len(parts) >= 3 else 'تهران، خیابان آزادی، پلاک ۱'
            plaque_str = parts[3] if len(parts) >= 4 else '1'
            unit_str = parts[4] if len(parts) >= 5 else '1'
            return {
                'lat': lat_v,
                'lng': lng_v,
                'address': addr_str,
                'plaque': str(plaque_str),
                'unit': str(unit_str),
                'cityId': 129
            }, f"مختصات سفارشی ({lat_v}, {lng_v}) - {addr_str[:30]}", None
        except ValueError:
            pass

    # اگر کاربر فقط متن آدرس فرستاده باشد
    custom_addr = DEFAULT_TEHRAN_ADDRESS.copy()
    custom_addr['address'] = text
    return custom_addr, f"آدرس متنی سفارشی ({text[:40]})", None


# ==========================================
# نوسازی تمام توکن‌ها، احیای دائمی لینک‌ها و چرخش خودکار پس‌زمینه
# ==========================================
async def process_refresh_and_revive_all(bot, chat_id, acc_keys, is_auto_cycle=False):
    if refresh_task_lock.locked():
        if not is_auto_cycle:
            await bot.send_message(chat_id=chat_id, text="⚠️ یک عملیات نوسازی هم‌اکنون در حال اجراست. لطفاً تا پایان آن صبر کنید.")
        return

    async with refresh_task_lock:
        loop = asyncio.get_running_loop()
        proxies_list = await get_all_proxies_from_db()
        if not proxies_list:
            try:
                await live_msg.delete()
            except Exception:
                pass
            await ensure_proxies_available(bot, chat_id)
            return
        api = OkalaAPI(proxies_list=proxies_list)
        ts = int(time.time())

        if not proxies_list:
            if not is_auto_cycle:
                await ensure_proxies_available(bot, chat_id)
            return

        phone_to_link_id = {}
        raw_logs = await redis_client.lrange("global_link_logs", 0, -1)
        for item in raw_logs:
            try:
                entry = json.loads(item)
                p = clean_digits(str(entry.get('phone', '')))
                l_url = entry.get('link', '')
                if p and '/acc/' in l_url:
                    phone_to_link_id[p] = l_url.split('/acc/')[-1].strip()
            except Exception:
                pass

        existing_link_keys = await redis_client.keys("acc_link:*")
        for l_key in existing_link_keys:
            try:
                lid = l_key.replace("acc_link:", "")
                l_data = await redis_client.get(l_key)
                if l_data:
                    d_json = json.loads(l_data)
                    origins = d_json.get("origins", [])
                    if origins:
                        for item in origins[0].get("localStorage", []):
                            if item.get("name") == "user":
                                u_obj = json.loads(urllib.parse.unquote(item.get("value")))
                                p = clean_digits(str(u_obj.get("mobilePhone", "")))
                                if p:
                                    phone_to_link_id[p] = lid
                                break
            except Exception:
                pass

        total = len(acc_keys)
        title_prefix = "⏱ [چرخش خودکار دوره‌ای]" if is_auto_cycle else "♻️"
        progress_msg = await bot.send_message(
            chat_id=chat_id,
            text=f"{title_prefix} شروع نوسازی توکن‌ها و ذخیره آخرین Access/Refresh برای <b>{total}</b> اکانت...\n⏳ لطفاً منتظر بمانید.",
            parse_mode='HTML'
        )

        detail_logs = []
        active_links_list = []
        unrecoverable_phones = []
        stats = {"updated": 0, "recreated": 0, "access_only": 0, "unrecoverable": 0, "proxy_error": 0}
        done = 0
        last_edit_time = 0
        lock = asyncio.Lock()
        sem = asyncio.Semaphore(20)

        async def _worker(idx, key):
            nonlocal done, last_edit_time
            raw_phone = key.replace("account:", "")
            phone = clean_digits(raw_phone)

            async with sem:
                try:
                    token_data = await redis_client.hgetall(key)
                    old_acc = token_data.get("access_token", "")
                    old_ref = token_data.get("refresh_token", "")

                    if raw_phone != phone and phone:
                        await redis_client.hset(f"account:{phone}", mapping={"access_token": old_acc, "refresh_token": old_ref})
                        await redis_client.delete(key)
                        key = f"account:{phone}"

                    if not old_ref and not old_acc:
                        async with lock:
                            detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ {phone} | فاقد هرگونه توکن (غیرقابل بازگشت)\n")
                            stats["unrecoverable"] += 1
                            unrecoverable_phones.append(raw_phone)
                            done += 1
                        return

                    res_type, final_acc, final_ref, status_code, raw_resp = await loop.run_in_executor(
                        executor, api.verify_and_renew_account, old_acc, old_ref, idx
                    )

                    if res_type in ["refreshed", "access_only"] and final_acc:
                        await redis_client.hset(key, mapping={"access_token": final_acc, "refresh_token": final_ref or ""})

                        link_id = phone_to_link_id.get(phone)
                        if not link_id:
                            active_url = await redis_client.get(f"phone_active_link:{phone}") or await redis_client.get(f"phone_active_link:{raw_phone}")
                            if active_url and '/acc/' in active_url:
                                link_id = active_url.split('/acc/')[-1].strip()

                        link_recreated = False
                        if link_id and await redis_client.exists(f"acc_link:{link_id}"):
                            old_link_str = await redis_client.get(f"acc_link:{link_id}")
                            updated_data = update_tokens_in_data(old_link_str, old_acc, final_acc, old_ref, final_ref)
                            await redis_client.set(f"acc_link:{link_id}", json.dumps(updated_data, ensure_ascii=False))
                        else:
                            if not link_id:
                                link_id = str(uuid.uuid4())[:12]
                            auth_data = {
                                "access_token": final_acc,
                                "refresh_token": final_ref or "",
                                "UserInfo": {"MobilePhone": phone, "HasName": True}
                            }
                            injection_json = format_for_injector(auth_data)
                            await redis_client.set(f"acc_link:{link_id}", json.dumps(injection_json, ensure_ascii=False))
                            link_recreated = True

                        final_url = f"{WEB_DOMAIN}/acc/{link_id}"
                        await redis_client.set(f"phone_active_link:{phone}", final_url)

                        async with lock:
                            if res_type == "access_only":
                                stats["access_only"] += 1
                                detail_logs.append(f"[{time.strftime('%H:%M:%S')}] 🟢 {phone} | رفرش‌توکن نامعتبر بود اما Access Token فعال است: {final_url}\n")
                            elif link_recreated:
                                stats["recreated"] += 1
                                detail_logs.append(f"[{time.strftime('%H:%M:%S')}] 🆕 {phone} | توکن چرخش یافت + لینک دائمی مجدداً تولید شد: {final_url}\n")
                            else:
                                stats["updated"] += 1
                                detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ✅ {phone} | آخرین Access و Refresh ذخیره و لینک آپدیت شد: {final_url}\n")
                            active_links_list.append({"phone": phone, "link": final_url})

                    elif res_type == "unrecoverable":
                        async with lock:
                            stats["unrecoverable"] += 1
                            unrecoverable_phones.append(phone)
                            if raw_phone != phone:
                                unrecoverable_phones.append(raw_phone)
                            detail_logs.append(f"[{time.strftime('%H:%M:%S')}] 💀 {phone} | غیرقابل بازگشت (کد: {status_code}) | پاسخ: {str(raw_resp)[:200]}\n")

                    else:
                        async with lock:
                            stats["proxy_error"] += 1
                            detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ⚠️ {phone} | خطای شبکه/پروکسی پس از چرخش پروکسی‌ها (کد: {status_code})\n")

                    async with lock:
                        done += 1
                        now = time.time()
                        if (now - last_edit_time >= 2.5) or (done == total):
                            last_edit_time = now
                            try:
                                await progress_msg.edit_text(
                                    f"{title_prefix} <b>در حال چرخش توکن‌ها و احیای دائمی لینک‌ها...</b>\n"
                                    f"📊 پیشرفت: <b>{done}/{total}</b>\n"
                                    f"✅ رفرش و آپدیت کامل (Access+Refresh): <b>{stats['updated']}</b>\n"
                                    f"🆕 تولید مجدد لینک حذف‌شده: <b>{stats['recreated']}</b>\n"
                                    f"🟢 فعال فقط با Access Token: <b>{stats['access_only']}</b>\n"
                                    f"💀 غیرقابل بازگشت (هر دو باطل): <b>{stats['unrecoverable']}</b>\n"
                                    f"⚠️ خطای پروکسی/شبکه: <b>{stats['proxy_error']}</b>",
                                    parse_mode='HTML'
                                )
                            except Exception:
                                pass

                except Exception as e:
                    async with lock:
                        stats["proxy_error"] += 1
                        done += 1
                        detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ خطای غیرمنتظره برای {phone}: {e}\n")

        await asyncio.gather(*[_worker(i, k) for i, k in enumerate(acc_keys)])

        await redis_client.set("settings:last_auto_refresh", datetime.now().strftime("%Y-%m-%d %H:%M:%S"))

        try:
            await progress_msg.delete()
        except Exception:
            pass

        await redis_client.delete("temp:unrecoverable_accounts")
        if unrecoverable_phones:
            await redis_client.sadd("temp:unrecoverable_accounts", *unrecoverable_phones)

        if active_links_list:
            links_txt = f"🔗 لیست لینک‌های دائمی با توکن نوسازی‌شده (تعداد: {len(active_links_list)})\n" + "=" * 50 + "\n\n"
            for idx, item in enumerate(active_links_list, 1):
                links_txt += f"{idx}. 📱 شماره: {item['phone']}\n🔗 {item['link']}\n\n"
            links_io = io.BytesIO(links_txt.encode('utf-8'))
            await bot.send_document(
                chat_id=chat_id,
                document=links_io,
                filename=f"Permanent_Refreshed_Links_{ts}.txt",
                caption=f"✅ فایل لینک‌های دائمی و نوسازی‌شده ({len(active_links_list)} اکانت فعال)"
            )

        try:
            full_log = f"=== گزارش کامل نوسازی توکن‌ها و احیای لینک‌ها | {time.strftime('%Y-%m-%d %H:%M:%S')} ===\n"
            full_log += (
                f"کل اکانت‌ها: {total} | آپدیت‌شده: {stats['updated']} | لینک مجدد: {stats['recreated']} | "
                f"فعال با Access: {stats['access_only']} | غیرقابل بازگشت: {stats['unrecoverable']} | خطای پروکسی: {stats['proxy_error']}\n"
            )
            full_log += "=" * 60 + "\n\n"
            full_log += "=== خلاصه وضعیت تک‌تک شماره‌ها ===\n"
            full_log += "".join(detail_logs)
            full_log += "\n\n=== لاگ کامل درخواست‌ها و پاسخ‌های سرور (HTTP Requests) ===\n"
            full_log += "".join(api.request_logs)

            log_io = io.BytesIO(full_log.encode('utf-8'))
            await bot.send_document(
                chat_id=chat_id,
                document=log_io,
                filename=f"Refresh_All_Requests_Log_{ts}.txt",
                caption="📄 گزارش کامل تمامی درخواست‌ها و پاسخ‌های دریافتی از سرور"
            )
        except Exception as e:
            logging.error(f"Error sending refresh full log: {e}")

        summary_text = (
            f"✅ <b>عملیات چرخش توکن‌ها و ذخیره آخرین Access/Refresh پایان یافت.</b>\n\n"
            f"👥 <b>کل اکانت‌های بررسی شده:</b> <code>{total}</code>\n"
            f"♻️ <b>نوسازی کامل (Access + Refresh جدید):</b> <code>{stats['updated']}</code>\n"
            f"🆕 <b>تولید مجدد لینک دائمی حذف‌شده:</b> <code>{stats['recreated']}</code>\n"
            f"🟢 <b>سالم فقط با Access Token فعلی:</b> <code>{stats['access_only']}</code>\n"
            f"⚠️ <b>خطای شبکه/پروکسی (بدون تغییر):</b> <code>{stats['proxy_error']}</code>\n"
            f"💀 <b>اکانت‌های غیرقابل بازگشت (هر دو توکن باطل):</b> <code>{stats['unrecoverable']}</code>\n"
        )

        if unrecoverable_phones:
            unique_dead_count = len(set(clean_digits(p) for p in unrecoverable_phones))
            summary_text += (
                f"\n❓ <b>آیا مایلید <code>{unique_dead_count}</code> اکانت غیرقابل بازگشت به طور کامل از دیتابیس حذف شوند؟</b>"
            )
            kb = InlineKeyboardMarkup([
                [InlineKeyboardButton(f"🗑 بله، حذف {unique_dead_count} اکانت سوخته", callback_data="admin_confirm_delete_dead")],
                [InlineKeyboardButton("❌ خیر، نادیده بگیر", callback_data="admin_cancel_delete_dead")],
                [InlineKeyboardButton("🔙 بازگشت به داشبورد مدیریت", callback_data="admin_panel")]
            ])
        else:
            kb = InlineKeyboardMarkup([[InlineKeyboardButton("🔙 بازگشت به داشبورد مدیریت", callback_data="admin_panel")]])

        await bot.send_message(chat_id=chat_id, text=summary_text, reply_markup=kb, parse_mode='HTML')


async def auto_refresh_background_task(bot):
    """وظیفه پس‌زمینه برای چرخش خودکار رفرش‌توکن‌ها جهت جلوگیری از انقضای اکانت‌ها"""
    await asyncio.sleep(15)
    while True:
        try:
            interval_str = await redis_client.get("settings:auto_refresh_interval")
            interval = int(interval_str) if (interval_str and interval_str.isdigit()) else 43200

            if interval <= 0:
                await asyncio.sleep(60)
                continue

            last_ts_str = await redis_client.get("settings:last_auto_refresh_ts")
            last_ts = int(last_ts_str) if (last_ts_str and last_ts_str.isdigit()) else 0
            now = int(time.time())

            if now - last_ts >= interval:
                await redis_client.set("settings:last_auto_refresh_ts", str(now))
                acc_keys = await redis_client.keys("account:*")
                if acc_keys and ADMIN_IDS:
                    target_admin = ADMIN_IDS[0]
                    await process_refresh_and_revive_all(bot, target_admin, acc_keys, is_auto_cycle=True)

            await asyncio.sleep(60)
        except Exception as e:
            logging.error(f"Auto refresh loop error: {e}")
            await asyncio.sleep(60)


# ==========================================
# استخراج پرسرعت اکانت‌های خام (بدون خرید و بدون آدرس)
# ==========================================
async def process_raw_accounts_and_send_report(bot, chat_id, acc_keys):
    loop = asyncio.get_running_loop()
    proxies_list = await get_all_proxies_from_db()
    api = OkalaAPI(proxies_list=proxies_list)
    ts = int(time.time())

    if not proxies_list:
        await ensure_proxies_available(bot, chat_id)
        return

    phone_to_latest_link = await build_phone_to_link_map()

    total = len(acc_keys)
    progress_msg = await bot.send_message(
        chat_id=chat_id,
        text=f"⚡ شروع اسکن موازی و پرسرعت <b>{total}</b> اکانت (۲۰ اکانت همزمان)...\n⏳ لطفاً منتظر بمانید.",
        parse_mode='HTML'
    )

    detail_logs = []
    raw_results = []
    stats = {"raw": 0, "has_address": 0, "has_orders": 0, "failed": 0}
    done = 0
    last_edit_time = 0
    lock = asyncio.Lock()
    sem = asyncio.Semaphore(20)

    def _check_raw_sync(acc_token, ref_token, p_dict, phone, idx):
        proxy_ip = mask_proxy(p_dict)
        log_line = f"[{time.strftime('%H:%M:%S')}] 📱 {phone} | پروکسی اولیه: {proxy_ip}\n"
        new_acc, new_ref = None, None

        addr_status, addr_res = api.get_addresses_api(acc_token, proxy_dict=p_dict, fast_mode=True)
        if addr_status == 401 and ref_token:
            log_line += "  ♻️ توکن منقضی — در حال رفرش با چرخش پروکسی...\n"
            st, new_acc, new_ref, _, _ = api.refresh_token_sequential_proxy(ref_token, start_proxy_idx=idx)
            if st == "success" and new_acc:
                acc_token = new_acc
                log_line += "  ✅ رفرش موفق.\n"
                addr_status, addr_res = api.get_addresses_api(acc_token, proxy_dict=p_dict, fast_mode=True)
            else:
                log_line += "  ❌ رفرش ناموفق.\n"
                return "failed", None, None, log_line

        addr_ok, has_addr, addr_count = parse_addresses_response(addr_status, addr_res)
        if not addr_ok:
            log_line += f"  ❌ خطا در استعلام آدرس (کد: {addr_status})\n"
            return "failed", new_acc, new_ref, log_line

        if has_addr:
            log_line += f"  🏠 دارای {addr_count} آدرس ثبت‌شده (رد شد)\n"
            return "has_address", new_acc, new_ref, log_line

        ord_status, ord_res = api.get_orders_api(acc_token, proxy_dict=p_dict, fast_mode=True)
        ord_ok, has_ord, ord_count = parse_orders_response(ord_status, ord_res)
        if not ord_ok:
            log_line += f"  ❌ خطا در استعلام سفارشات (کد: {ord_status})\n"
            return "failed", new_acc, new_ref, log_line

        if has_ord:
            log_line += f"  🛍 دارای {ord_count} سابقه خرید (رد شد)\n"
            return "has_orders", new_acc, new_ref, log_line

        log_line += "  ✨ اکانت کاملاً خام (بدون آدرس و بدون خرید)\n"
        return "raw", new_acc, new_ref, log_line

    async def _worker(idx, key):
        nonlocal done, last_edit_time
        phone = clean_digits(key.replace("account:", ""))
        async with sem:
            try:
                token_data = await redis_client.hgetall(key)
                access_token = token_data.get("access_token")
                refresh_token = token_data.get("refresh_token")

                if not access_token:
                    async with lock:
                        detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ⚠️ {phone} — توکن موجود نیست.\n")
                        stats["failed"] += 1
                        done += 1
                    return

                proxy_dict = get_proxy_by_index(proxies_list, idx)
                result_state, new_acc, new_ref, log_line = await loop.run_in_executor(
                    executor, _check_raw_sync, access_token, refresh_token, proxy_dict, phone, idx
                )

                old_acc = access_token
                old_ref = refresh_token
                if new_acc:
                    access_token = new_acc
                    refresh_token = new_ref or refresh_token
                    await redis_client.hset(f"account:{phone}", mapping={"access_token": access_token, "refresh_token": refresh_token or ""})

                link = None
                if result_state == "raw":
                    link = await ensure_permanent_link_for_db_account(phone, old_acc, access_token, old_ref, refresh_token, phone_to_latest_link)

                async with lock:
                    detail_logs.append(log_line)
                    if result_state == "raw":
                        stats["raw"] += 1
                        raw_results.append({"phone": phone, "link": link})
                    elif result_state in stats:
                        stats[result_state] += 1
                    else:
                        stats["failed"] += 1

                    done += 1
                    now = time.time()
                    if (now - last_edit_time >= 2.0) or (done == total):
                        last_edit_time = now
                        try:
                            await progress_msg.edit_text(
                                f"⚡ اسکن موازی اکانت‌های خام...\n"
                                f"✅ بررسی شده: <b>{done}/{total}</b>\n"
                                f"✨ خام (بدون خرید و آدرس): <b>{stats['raw']}</b>\n"
                                f"🏠 دارای آدرس: <b>{stats['has_address']}</b> | 🛍 دارای خرید: <b>{stats['has_orders']}</b>\n"
                                f"❌ خطا/منقضی: <b>{stats['failed']}</b>",
                                parse_mode='HTML'
                            )
                        except Exception:
                            pass
            except Exception as e:
                async with lock:
                    detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ خطای کلی برای {key}: {e}\n")
                    stats["failed"] += 1
                    done += 1

    await asyncio.gather(*[_worker(i, k) for i, k in enumerate(acc_keys)])

    try:
        await progress_msg.delete()
    except Exception:
        pass

    summary_caption = (
        f"📊 <b>نتیجه اسکن اکانت‌های خام:</b>\n"
        f"🔢 کل بررسی‌شده: <b>{total}</b>\n"
        f"✨ خام (بدون خرید و آدرس): <b>{stats['raw']}</b>\n"
        f"🏠 رد شده به دلیل داشتن آدرس: <b>{stats['has_address']}</b>\n"
        f"🛍 رد شده به دلیل داشتن خرید: <b>{stats['has_orders']}</b>\n"
        f"❌ خطا یا توکن سوخته: <b>{stats['failed']}</b>"
    )

    if raw_results:
        report_text = f"✨ لیست اکانت‌های خام (بدون سابقه خرید و بدون آدرس) — تعداد: {len(raw_results)}\n" + "=" * 50 + "\n\n"
        for idx, r in enumerate(raw_results, 1):
            report_text += f"{idx}. 📱 شماره: {r['phone']}\n🔗 {r['link']}\n\n"

        file_out = io.BytesIO(report_text.encode('utf-8'))
        await bot.send_document(
            chat_id=chat_id,
            document=file_out,
            filename=f"Raw_Accounts_Links_{ts}.txt",
            caption=summary_caption,
            parse_mode='HTML'
        )
    else:
        await bot.send_message(chat_id=chat_id, text=summary_caption + "\n\n➖ هیچ اکانت خامی یافت نشد.", parse_mode='HTML')

    try:
        full_log = f"=== لاگ بررسی اکانت‌های خام | {time.strftime('%Y-%m-%d %H:%M:%S')} ===\n"
        full_log += "".join(detail_logs)
        full_log += "\n\n=== لاگ کامل درخواست‌ها و پاسخ‌های سرور (HTTP) ===\n"
        full_log += "".join(api.request_logs)

        log_out = io.BytesIO(full_log.encode('utf-8'))
        await bot.send_document(
            chat_id=chat_id,
            document=log_out,
            filename=f"Raw_Scan_Server_Log_{ts}.txt",
            caption="📄 لاگ کامل سرور و پاسخ‌های دریافتی (بررسی آدرس و خرید)"
        )
    except Exception as e:
        logging.error(f"Error sending raw scan log: {e}")


# ==========================================
# بررسی کامل تمامی کدهای تخفیف اکانت‌های دیتابیس (پشتیبانی از چند کد همزمان در هر اکانت)
# ==========================================
async def process_discounts_and_send_report(bot, chat_id, acc_keys):
    loop = asyncio.get_running_loop()
    proxies_list = await get_all_proxies_from_db()
    api = OkalaAPI(proxies_list=proxies_list)
    ts = int(time.time())

    if not proxies_list:
        await ensure_proxies_available(bot, chat_id)
        return

    phone_to_latest_link = await build_phone_to_link_map()

    total = len(acc_keys)
    progress_msg = await bot.send_message(
        chat_id=chat_id,
        text=f"⚡ شروع بررسی موازی تمامی کدهای تخفیف برای <b>{total}</b> اکانت دیتابیس (۲۰ اکانت همزمان)...\n⏳ لطفاً منتظر بمانید.",
        parse_mode='HTML'
    )

    check_start_time = time.time()
    detail_logs = []
    discount_results = []
    amount_counter = Counter()
    status_counter = Counter()
    total_vouchers_found = 0
    multi_discount_accounts = 0
    without_discount_cnt = 0
    refreshed_ok_cnt = 0
    refresh_failed_cnt = 0
    expired_401_cnt = 0
    api_errors_cnt = 0
    no_token_or_uuid_cnt = 0
    done = 0
    last_edit_time = 0
    lock = asyncio.Lock()
    sem = asyncio.Semaphore(20)

    def _check_sync(acc_token, ref_token, uid, p_dict, phone, idx):
        proxy_ip = mask_proxy(p_dict)
        log_line = f"[{time.strftime('%H:%M:%S')}] 📱 {phone} | UUID: {uid} | پروکسی: {proxy_ip}\n"

        status, res = api.check_discount_api(acc_token, uid, proxy_dict=p_dict, fast_mode=True)
        new_acc, new_ref = None, None
        ref_outcome = None

        if status == 401 and ref_token:
            log_line += "  ♻️ توکن منقضی — در حال رفرش با چرخش پروکسی...\n"
            st, new_acc, new_ref, _, _ = api.refresh_token_sequential_proxy(ref_token, start_proxy_idx=idx)
            if st == "success" and new_acc:
                ref_outcome = "ok"
                new_uid = get_user_id_from_token(new_acc) or uid
                status, res = api.check_discount_api(new_acc, new_uid, proxy_dict=p_dict, fast_mode=True)
                log_line += f"  ✅ رفرش موفق — بررسی مجدد انجام شد (HTTP {status}).\n"
            else:
                ref_outcome = "fail"
                log_line += "  ❌ رفرش ناموفق.\n"

        valid_vouchers = []
        if status == 200 and isinstance(res, dict):
            valid_vouchers = extract_all_valid_discounts(res)
            if valid_vouchers:
                summary_str = " + ".join([f"{v['label']} ({v['code']})" for v in valid_vouchers])
                log_line += f"  🎁 تخفیف یافت شد ({len(valid_vouchers)} کد فعال): {summary_str}\n"
            else:
                log_line += "  ➖ بدون کد تخفیف فعال (پاسخ 200)\n"
        elif status == 401:
            log_line += "  🔒 توکن کاملاً منقضی شده (401).\n"
        else:
            err_preview = str(res)[:160].replace("\n", " ")
            log_line += f"  ❌ خطا — کد پاسخ: {status} | پاسخ: {err_preview}\n"

        return status, valid_vouchers, new_acc, new_ref, ref_outcome, log_line

    async def _worker(idx, key):
        nonlocal done, last_edit_time, total_vouchers_found, multi_discount_accounts
        nonlocal without_discount_cnt, refreshed_ok_cnt, refresh_failed_cnt, expired_401_cnt, api_errors_cnt, no_token_or_uuid_cnt
        phone = clean_digits(key.replace("account:", ""))
        async with sem:
            try:
                token_data = await redis_client.hgetall(key)
                access_token = token_data.get("access_token")
                refresh_token = token_data.get("refresh_token")

                if not access_token and not refresh_token:
                    async with lock:
                        no_token_or_uuid_cnt += 1
                        status_counter["NO_TOKEN"] += 1
                        detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ⚠️ {phone} — توکن موجود نیست، رد شد.\n")
                        done += 1
                    return

                user_uuid = get_user_id_from_token(access_token) if access_token else None
                proxy_dict = get_proxy_by_index(proxies_list, idx)

                if not user_uuid and refresh_token:
                    st, r_acc, r_ref, _, _ = await loop.run_in_executor(
                        executor, api.refresh_token_sequential_proxy, refresh_token, idx
                    )
                    if st == "success" and r_acc:
                        access_token = r_acc
                        refresh_token = r_ref or refresh_token
                        await redis_client.hset(f"account:{phone}", mapping={"access_token": access_token, "refresh_token": refresh_token or ""})
                        user_uuid = get_user_id_from_token(access_token)
                        async with lock:
                            refreshed_ok_cnt += 1
                    else:
                        async with lock:
                            refresh_failed_cnt += 1

                if not user_uuid:
                    async with lock:
                        no_token_or_uuid_cnt += 1
                        status_counter["NO_UUID"] += 1
                        detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ⚠️ {phone} — UUID قابل استخراج نیست، رد شد.\n")
                        done += 1
                    return

                status, valid_vouchers, new_acc, new_ref, ref_outcome, log_line = await loop.run_in_executor(
                    executor, _check_sync, access_token, refresh_token, user_uuid, proxy_dict, phone, idx
                )

                async with lock:
                    status_counter[str(status)] += 1
                    if ref_outcome == "ok":
                        refreshed_ok_cnt += 1
                    elif ref_outcome == "fail":
                        refresh_failed_cnt += 1
                    if status == 200 and not valid_vouchers:
                        without_discount_cnt += 1
                    elif status == 401:
                        expired_401_cnt += 1
                    elif status != 200:
                        api_errors_cnt += 1

                old_acc = access_token
                old_ref = refresh_token
                if new_acc:
                    access_token = new_acc
                    refresh_token = new_ref or refresh_token
                    await redis_client.hset(f"account:{phone}", mapping={"access_token": access_token, "refresh_token": refresh_token or ""})

                if status == 200 and valid_vouchers:
                    old_link = await ensure_permanent_link_for_db_account(phone, old_acc, access_token, old_ref, refresh_token, phone_to_latest_link)
                    max_amount_k = max((v['amount_k'] for v in valid_vouchers), default=0)
                    all_amounts_k = [v['amount_k'] for v in valid_vouchers if v['amount_k'] > 0]

                    async with lock:
                        total_vouchers_found += len(valid_vouchers)
                        if len(valid_vouchers) >= 2:
                            multi_discount_accounts += 1
                        for v in valid_vouchers:
                            amount_counter[v['label']] += 1
                        discount_results.append({
                            "phone": phone,
                            "count": len(valid_vouchers),
                            "max_amount": max_amount_k,
                            "all_amounts": all_amounts_k,
                            "vouchers": valid_vouchers,
                            "link": old_link
                        })

                async with lock:
                    detail_logs.append(log_line)
                    done += 1
                    now = time.time()
                    if (now - last_edit_time >= 2.0) or (done == total):
                        last_edit_time = now
                        try:
                            await progress_msg.edit_text(
                                f"⚡ بررسی موازی تخفیف‌های دیتابیس...\n"
                                f"✅ انجام شده: <b>{done}/{total}</b>\n"
                                f"🎁 اکانت دارای تخفیف: <b>{len(discount_results)}</b> (دارای چند کد همزمان: <b>{multi_discount_accounts}</b>)\n"
                                f"🎟 مجموع کل کدهای تخفیف یافت‌شده: <b>{total_vouchers_found}</b>",
                                parse_mode='HTML'
                            )
                        except Exception:
                            pass
            except Exception as e:
                async with lock:
                    detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ خطای کلی برای {key}: {e}\n")
                    done += 1

    await asyncio.gather(*[_worker(i, k) for i, k in enumerate(acc_keys)])

    discount_results.sort(key=lambda x: (x['max_amount'], x['count']), reverse=True)

    breakdown_lines = [f"▫️ تخفیف <b>{lbl}</b>: <code>{cnt}</code> کد" for lbl, cnt in amount_counter.most_common()]
    breakdown_str = ("\n📋 <b>تفکیک کل کدهای تخفیف یافت‌شده:</b>\n" + "\n".join(breakdown_lines) + "\n") if breakdown_lines else ""

    if discount_results:
        report_text = (
            f"🎁 <b>گزارش کامل بررسی تخفیف‌ها ({len(discount_results)} اکانت دارای تخفیف از {total}):</b>\n"
            f"🎟 مجموع کل کدهای تخفیف فعال: <b>{total_vouchers_found} کد</b>\n"
            f"✨ اکانت‌های دارای ۲ یا چند کد تخفیف همزمان: <b>{multi_discount_accounts} اکانت</b>\n"
            f"{breakdown_str}\n"
        )
        for r in discount_results:
            link_line = f"🔗 {r['link']}" if r['link'] else "⚠️ لینک ثبت‌شده‌ای در دیتابیس یافت نشد"
            amounts_str = " + ".join(str(a) for a in r['all_amounts']) if r['all_amounts'] else str(r['max_amount'])
            report_text += (
                f"📱 شماره: <code>{r['phone']}</code>\n"
                f"🎟 تعداد کد تخفیف: <b>{r['count']}</b> | بیشترین مبلغ: <b>{r['max_amount']} هزار تومان</b> | مبالغ تخفیف: <b>{amounts_str}</b>\n"
            )
            for idx_v, v in enumerate(r['vouchers'], 1):
                min_txt = f" | حداقل خرید: {v['min_order_toman']:,} تومان" if v['min_order_toman'] > 0 else ""
                report_text += f"   {idx_v}. 🎁 <b>{v['detail_val']}</b> | کد: <code>{html.escape(str(v['code']))}</code>{min_txt} | انقضا: <code>{html.escape(str(v['expiration']))}</code>\n"
            report_text += f"{link_line}\n{'─'*32}\n"
    else:
        report_text = f"➖ <b>هیچ تخفیفی یافت نشد.</b>\nتعداد کل اکانت‌های بررسی‌شده: {total}"

    try:
        await progress_msg.delete()
    except Exception:
        pass

    try:
        if len(report_text) > 4000:
            clean_file_text = re.sub(r'<[^>]+>', '', report_text)
            file_out = io.BytesIO(clean_file_text.encode('utf-8'))
            summary_msg = (
                f"✅ <b>بررسی تخفیف دیتابیس به پایان رسید.</b>\n\n"
                f"👥 کل اکانت‌ها: <code>{total}</code>\n"
                f"🎁 اکانت‌های دارای تخفیف: <code>{len(discount_results)}</code>\n"
                f"✨ اکانت‌های دارای چند کد تخفیف همزمان: <code>{multi_discount_accounts}</code>\n"
                f"🎟 مجموع کل کدهای تخفیف: <code>{total_vouchers_found}</code>\n"
                f"{breakdown_str}"
            )
            await bot.send_document(
                chat_id=chat_id,
                document=file_out,
                filename=f"Discounts_Report_{ts}.txt",
                caption=summary_msg[:1020],
                parse_mode='HTML'
            )
        else:
            await bot.send_message(chat_id=chat_id, text=report_text, parse_mode='HTML', disable_web_page_preview=True)

        # ارسال خودکار فایل دسته‌بندی شده بر اساس هر کد تخفیف (اگر اکانتی ۲ کد داشته باشد در هر دو دسته قرار می‌گیرد)
        if discount_results:
            grouped_by_amt = {}
            for r in discount_results:
                if not r.get('link'):
                    continue
                for v in r['vouchers']:
                    lbl = v['label']
                    entry_line = f"{r['link']}  # کد: {v['code']} ({v['detail_val']})"
                    grouped_by_amt.setdefault(lbl, []).append(entry_line)

            if grouped_by_amt:
                cat_lines = [
                    f"📂 لیست تفکیک‌شده لینک‌های تخفیف بر اساس تمامی کدهای هر اکانت (تعداد کل کدها: {total_vouchers_found})\n"
                    f"💡 اکانت‌هایی که ۲ یا چند کد تخفیف همزمان دارند در دسته مربوط به هر کد درج شده‌اند.\n"
                    + "=" * 65 + "\n"
                ]
                for lbl, links_list in grouped_by_amt.items():
                    cat_lines.append(f"🎁 دسته تخفیف {lbl} (تعداد: {len(links_list)}):")
                    cat_lines.append("-" * 45)
                    for l_item in links_list:
                        cat_lines.append(l_item.split("  #")[0])
                    cat_lines.append("\n" + "=" * 65 + "\n")

                cat_io = io.BytesIO("\n".join(cat_lines).encode('utf-8'))
                await bot.send_document(
                    chat_id=chat_id,
                    document=cat_io,
                    filename=f"Categorized_All_Discounts_{ts}.txt",
                    caption="📂 فایل تفکیک خودکار لینک‌ها بر اساس تمامی کدهای تخفیف (بدون افتادن کد دوم)"
                )
    except Exception as e:
        logging.error(f"Error sending discount report: {e}")

    await send_discount_check_log_report(
        bot=bot,
        chat_id=chat_id,
        source_title="چکر تخفیف دیتابیس",
        total_checked=total,
        with_discount=len(discount_results),
        without_discount=without_discount_cnt,
        total_vouchers=total_vouchers_found,
        multi_discount=multi_discount_accounts,
        refreshed_ok=refreshed_ok_cnt,
        refresh_failed=refresh_failed_cnt,
        expired_401=expired_401_cnt,
        api_errors=api_errors_cnt,
        no_token_or_uuid=no_token_or_uuid_cnt,
        status_counter=status_counter,
        amount_counter=amount_counter,
        proxies_count=len(proxies_list),
        elapsed_sec=time.time() - check_start_time,
        detail_logs=detail_logs,
        http_logs=api.request_logs,
        ts=ts,
    )


# ==========================================
# ۱. ساخت آدرس برای تمامی اکانت‌های دیتابیس (بر اساس اطلاعات Main 9)
# ==========================================
async def process_create_address_for_db(bot, chat_id: int, acc_keys: list, addr_config: dict, addr_desc: str):
    if heavy_task_lock.locked():
        await bot.send_message(chat_id=chat_id, text="⚠️ یک عملیات سنگین هم‌اکنون در حال اجراست. لطفاً تا پایان آن صبر کنید.")
        return

    async with heavy_task_lock:
        loop = asyncio.get_running_loop()
        proxies_list = await get_all_proxies_from_db()
        if not proxies_list:
            await ensure_proxies_available(bot, chat_id)
            return
        api = OkalaAPI(proxies_list=proxies_list)
        ts = int(time.time())
        phone_to_latest_link = await build_phone_to_link_map()

        total = len(acc_keys)
        progress_msg = await bot.send_message(
            chat_id=chat_id,
            text=(
                f"📍 <b>شروع ساخت آدرس برای {total} اکانت دیتابیس...</b>\n"
                f"🗺 <b>آدرس انتخابی:</b> <code>{html.escape(addr_desc)}</code>\n"
                f"⏳ لطفاً منتظر بمانید..."
            ),
            parse_mode='HTML'
        )

        stats = {"success": 0, "failed": 0, "expired": 0}
        success_links = []
        detail_logs = []
        done = 0
        last_edit_time = 0.0
        lock = asyncio.Lock()
        sem = asyncio.Semaphore(20)

        def _add_addr_sync(acc_token, ref_token, uid, p_dict, phone, idx):
            proxy_ip = mask_proxy(p_dict)
            log_line = f"[{time.strftime('%H:%M:%S')}] 📱 {phone} | UID: {uid} | پروکسی: {proxy_ip}\n"
            new_acc, new_ref = None, None

            status, res = api.add_address_api(acc_token, uid, addr_config, proxy_dict=p_dict, fast_mode=True)
            if status == 401 and ref_token:
                log_line += "  ♻️ توکن منقضی — در حال رفرش...\n"
                st, new_acc, new_ref, _, _ = api.refresh_token_sequential_proxy(ref_token, start_proxy_idx=idx)
                if st == "success" and new_acc:
                    acc_token = new_acc
                    uid = get_numeric_customer_id_from_token(acc_token) or uid
                    status, res = api.add_address_api(acc_token, uid, addr_config, proxy_dict=p_dict, fast_mode=True)
                    log_line += f"  ✅ رفرش موفق — وضعیت ثبت آدرس: {status}\n"
                else:
                    log_line += "  ❌ رفرش ناموفق.\n"
                    return "expired", None, None, log_line

            if status == 200:
                log_line += "  ✅ آدرس با موفقیت ثبت شد.\n"
                return "success", new_acc, new_ref, log_line
            elif status == 401:
                log_line += "  🔒 توکن منقضی شده است.\n"
                return "expired", new_acc, new_ref, log_line
            else:
                log_line += f"  ❌ خطا در ثبت آدرس (HTTP {status}): {str(res)[:200]}\n"
                return "failed", new_acc, new_ref, log_line

        async def _worker(idx, key):
            nonlocal done, last_edit_time
            phone = clean_digits(key.replace("account:", ""))
            async with sem:
                try:
                    token_data = await redis_client.hgetall(key)
                    access_token = token_data.get("access_token", "")
                    refresh_token = token_data.get("refresh_token", "")

                    if not access_token and not refresh_token:
                        async with lock:
                            stats["expired"] += 1
                            done += 1
                            detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ {phone} | فاقد توکن\n")
                        return

                    if not access_token and refresh_token:
                        st, r_acc, r_ref, _, _ = await loop.run_in_executor(
                            executor, api.refresh_token_sequential_proxy, refresh_token, idx
                        )
                        if st == "success" and r_acc:
                            access_token = r_acc
                            refresh_token = r_ref or refresh_token
                            await redis_client.hset(f"account:{phone}", mapping={"access_token": access_token, "refresh_token": refresh_token or ""})

                    uid = get_numeric_customer_id_from_token(access_token)
                    proxy_dict = get_proxy_by_index(proxies_list, idx)

                    res_state, new_acc, new_ref, log_line = await loop.run_in_executor(
                        executor, _add_addr_sync, access_token, refresh_token, uid, proxy_dict, phone, idx
                    )

                    old_acc = access_token
                    old_ref = refresh_token
                    if new_acc:
                        access_token = new_acc
                        refresh_token = new_ref or refresh_token
                        await redis_client.hset(f"account:{phone}", mapping={"access_token": access_token, "refresh_token": refresh_token or ""})

                    link = await ensure_permanent_link_for_db_account(phone, old_acc, access_token, old_ref, refresh_token, phone_to_latest_link)

                    async with lock:
                        detail_logs.append(log_line)
                        stats[res_state] = stats.get(res_state, 0) + 1
                        if res_state == "success":
                            success_links.append({"phone": phone, "link": link})
                        done += 1
                        now = time.time()
                        if (now - last_edit_time >= 2.0) or (done == total):
                            last_edit_time = now
                            try:
                                await progress_msg.edit_text(
                                    f"📍 <b>در حال ساخت آدرس برای اکانت‌های دیتابیس...</b>\n"
                                    f"🗺 آدرس: <code>{html.escape(addr_desc)}</code>\n"
                                    f"📊 پیشرفت: <b>{done}/{total}</b>\n"
                                    f"✅ ثبت موفق: <b>{stats['success']}</b>\n"
                                    f"🔒 توکن منقضی: <b>{stats['expired']}</b> | ❌ خطا: <b>{stats['failed']}</b>",
                                    parse_mode='HTML'
                                )
                            except Exception:
                                pass
                except Exception as e:
                    async with lock:
                        stats["failed"] += 1
                        done += 1
                        detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ خطای سیستم برای {phone}: {e}\n")

        await asyncio.gather(*[_worker(i, k) for i, k in enumerate(acc_keys)])

        try:
            await progress_msg.delete()
        except Exception:
            pass

        summary_caption = (
            f"✅ <b>عملیات ساخت آدرس برای اکانت‌های دیتابیس پایان یافت.</b>\n\n"
            f"🗺 <b>آدرس ثبت‌شده:</b> <code>{html.escape(addr_desc)}</code>\n"
            f"👥 <b>کل اکانت‌ها:</b> <code>{total}</code>\n"
            f"🟢 <b>ثبت آدرس موفق:</b> <code>{stats['success']}</code>\n"
            f"🔒 <b>توکن منقضی:</b> <code>{stats['expired']}</code>\n"
            f"🔴 <b>خطا:</b> <code>{stats['failed']}</code>"
        )

        if success_links:
            out_txt = f"📍 لیست اکانت‌های دیتابیس که آدرس برای آن‌ها ثبت شد (تعداد: {len(success_links)})\nآدرس: {addr_desc}\n" + "=" * 55 + "\n\n"
            for idx, item in enumerate(success_links, 1):
                out_txt += f"{idx}. 📱 شماره: {item['phone']}\n🔗 {item['link']}\n\n"
            file_io = io.BytesIO(out_txt.encode('utf-8'))
            await bot.send_document(
                chat_id=chat_id,
                document=file_io,
                filename=f"DB_Address_Created_{ts}.txt",
                caption=summary_caption,
                parse_mode='HTML'
            )
        else:
            await bot.send_message(chat_id=chat_id, text=summary_caption, parse_mode='HTML')

        try:
            full_log = f"=== گزارش ساخت آدرس دیتابیس | {time.strftime('%Y-%m-%d %H:%M:%S')} ===\n"
            full_log += "".join(detail_logs) + "\n\n=== HTTP Logs ===\n" + "".join(api.request_logs)
            log_io = io.BytesIO(full_log.encode('utf-8'))
            await bot.send_document(chat_id=chat_id, document=log_io, filename=f"DB_Add_Address_Log_{ts}.txt", caption="📄 لاگ کامل سرور (ساخت آدرس دیتابیس)")
        except Exception:
            pass

        await bot.send_message(chat_id=chat_id, text="🎛 بازگشت به داشبورد مدیریت:", reply_markup=get_admin_keyboard())


# ==========================================
# ۲. بررسی سابقه خرید اکانت‌های دیتابیس (تفکیک بدون خرید و دارای خرید)
# ==========================================
async def process_db_orders_history_and_send_report(bot, chat_id: int, acc_keys: list):
    if heavy_task_lock.locked():
        await bot.send_message(chat_id=chat_id, text="⚠️ یک عملیات سنگین هم‌اکنون در حال اجراست. لطفاً تا پایان آن صبر کنید.")
        return

    async with heavy_task_lock:
        loop = asyncio.get_running_loop()
        proxies_list = await get_all_proxies_from_db()
        if not proxies_list:
            await ensure_proxies_available(bot, chat_id)
            return
        api = OkalaAPI(proxies_list=proxies_list)
        ts = int(time.time())
        phone_to_latest_link = await build_phone_to_link_map()

        total = len(acc_keys)
        progress_msg = await bot.send_message(
            chat_id=chat_id,
            text=f"🛍 <b>شروع بررسی موازی سابقه خرید برای {total} اکانت دیتابیس...</b>\n⏳ لطفاً منتظر بمانید.",
            parse_mode='HTML'
        )

        stats = {"has_orders": 0, "no_orders": 0, "failed": 0, "total_orders_count": 0}
        with_orders_list = []
        no_orders_list = []
        detail_logs = []
        done = 0
        last_edit_time = 0.0
        lock = asyncio.Lock()
        sem = asyncio.Semaphore(20)

        def _check_ord_sync(acc_token, ref_token, p_dict, phone, idx):
            proxy_ip = mask_proxy(p_dict)
            log_line = f"[{time.strftime('%H:%M:%S')}] 📱 {phone} | پروکسی: {proxy_ip}\n"
            new_acc, new_ref = None, None

            ord_status, ord_res = api.get_orders_api(acc_token, proxy_dict=p_dict, fast_mode=True)
            if ord_status == 401 and ref_token:
                log_line += "  ♻️ توکن منقضی — در حال رفرش...\n"
                st, new_acc, new_ref, _, _ = api.refresh_token_sequential_proxy(ref_token, start_proxy_idx=idx)
                if st == "success" and new_acc:
                    acc_token = new_acc
                    ord_status, ord_res = api.get_orders_api(acc_token, proxy_dict=p_dict, fast_mode=True)
                    log_line += "  ✅ رفرش موفق.\n"
                else:
                    log_line += "  ❌ رفرش ناموفق.\n"
                    return "failed", 0, None, None, log_line

            ord_ok, has_ord, ord_count = parse_orders_response(ord_status, ord_res)
            if not ord_ok:
                log_line += f"  ❌ خطا در استعلام سفارشات (کد: {ord_status})\n"
                return "failed", 0, new_acc, new_ref, log_line

            if has_ord:
                log_line += f"  🛍 دارای {ord_count} سفارش ثبت‌شده\n"
                return "has_orders", ord_count, new_acc, new_ref, log_line
            else:
                log_line += "  ✨ بدون سابقه خرید (۰ سفارش)\n"
                return "no_orders", 0, new_acc, new_ref, log_line

        async def _worker(idx, key):
            nonlocal done, last_edit_time
            phone = clean_digits(key.replace("account:", ""))
            async with sem:
                try:
                    token_data = await redis_client.hgetall(key)
                    access_token = token_data.get("access_token", "")
                    refresh_token = token_data.get("refresh_token", "")

                    if not access_token and not refresh_token:
                        async with lock:
                            stats["failed"] += 1
                            done += 1
                            detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ {phone} — فاقد توکن\n")
                        return

                    if not access_token and refresh_token:
                        st, r_acc, r_ref, _, _ = await loop.run_in_executor(
                            executor, api.refresh_token_sequential_proxy, refresh_token, idx
                        )
                        if st == "success" and r_acc:
                            access_token = r_acc
                            refresh_token = r_ref or refresh_token
                            await redis_client.hset(f"account:{phone}", mapping={"access_token": access_token, "refresh_token": refresh_token or ""})

                    proxy_dict = get_proxy_by_index(proxies_list, idx)
                    state_res, ord_cnt, new_acc, new_ref, log_line = await loop.run_in_executor(
                        executor, _check_ord_sync, access_token, refresh_token, proxy_dict, phone, idx
                    )

                    old_acc = access_token
                    old_ref = refresh_token
                    if new_acc:
                        access_token = new_acc
                        refresh_token = new_ref or refresh_token
                        await redis_client.hset(f"account:{phone}", mapping={"access_token": access_token, "refresh_token": refresh_token or ""})

                    link = await ensure_permanent_link_for_db_account(phone, old_acc, access_token, old_ref, refresh_token, phone_to_latest_link)

                    async with lock:
                        detail_logs.append(log_line)
                        if state_res == "has_orders":
                            stats["has_orders"] += 1
                            stats["total_orders_count"] += ord_cnt
                            with_orders_list.append({"phone": phone, "count": ord_cnt, "link": link})
                        elif state_res == "no_orders":
                            stats["no_orders"] += 1
                            no_orders_list.append({"phone": phone, "link": link})
                        else:
                            stats["failed"] += 1

                        done += 1
                        now = time.time()
                        if (now - last_edit_time >= 2.0) or (done == total):
                            last_edit_time = now
                            try:
                                await progress_msg.edit_text(
                                    f"🛍 <b>بررسی موازی سابقه خرید دیتابیس...</b>\n"
                                    f"📊 پیشرفت: <b>{done}/{total}</b>\n"
                                    f"✨ بدون خرید (خام از نظر سفارش): <b>{stats['no_orders']}</b>\n"
                                    f"🛍 دارای سابقه خرید: <b>{stats['has_orders']}</b> (مجموع سفارش‌ها: <b>{stats['total_orders_count']}</b>)\n"
                                    f"❌ خطا/منقضی: <b>{stats['failed']}</b>",
                                    parse_mode='HTML'
                                )
                            except Exception:
                                pass
                except Exception as e:
                    async with lock:
                        stats["failed"] += 1
                        done += 1
                        detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ خطای کلی برای {phone}: {e}\n")

        await asyncio.gather(*[_worker(i, k) for i, k in enumerate(acc_keys)])

        try:
            await progress_msg.delete()
        except Exception:
            pass

        summary_text = (
            f"📊 <b>گزارش بررسی سابقه خرید اکانت‌های دیتابیس:</b>\n\n"
            f"👥 <b>کل اکانت‌های بررسی‌شده:</b> <code>{total}</code>\n"
            f"✨ <b>بدون سابقه خرید (۰ سفارش):</b> <code>{stats['no_orders']}</code>\n"
            f"🛍 <b>دارای سابقه خرید:</b> <code>{stats['has_orders']}</code> (مجموع <code>{stats['total_orders_count']}</code> سفارش)\n"
            f"❌ <b>خطا یا توکن سوخته:</b> <code>{stats['failed']}</code>"
        )
        await bot.send_message(chat_id=chat_id, text=summary_text, parse_mode='HTML')

        if no_orders_list:
            no_ord_txt = f"✨ لیست اکانت‌های بدون سابقه خرید دیتابیس (تعداد: {len(no_orders_list)})\n" + "=" * 55 + "\n\n"
            for idx, r in enumerate(no_orders_list, 1):
                no_ord_txt += f"{idx}. 📱 شماره: {r['phone']}\n🔗 {r['link']}\n\n"
            await bot.send_document(
                chat_id=chat_id,
                document=io.BytesIO(no_ord_txt.encode('utf-8')),
                filename=f"DB_No_Orders_Accounts_{ts}.txt",
                caption=f"✨ اکانت‌های بدون سابقه خرید دیتابیس ({len(no_orders_list)} اکانت)"
            )

        if with_orders_list:
            with_orders_list.sort(key=lambda x: x['count'], reverse=True)
            has_ord_txt = f"🛍 لیست اکانت‌های دارای سابقه خرید دیتابیس (تعداد: {len(with_orders_list)})\n" + "=" * 55 + "\n\n"
            for idx, r in enumerate(with_orders_list, 1):
                has_ord_txt += f"{idx}. 📱 شماره: {r['phone']} | 🛍 تعداد سفارش: {r['count']}\n🔗 {r['link']}\n\n"
            await bot.send_document(
                chat_id=chat_id,
                document=io.BytesIO(has_ord_txt.encode('utf-8')),
                filename=f"DB_Has_Orders_Accounts_{ts}.txt",
                caption=f"🛍 اکانت‌های دارای سابقه خرید دیتابیس ({len(with_orders_list)} اکانت)"
            )

        try:
            full_log = f"=== لاگ بررسی سابقه خرید دیتابیس | {time.strftime('%Y-%m-%d %H:%M:%S')} ===\n"
            full_log += "".join(detail_logs) + "\n\n=== HTTP Logs ===\n" + "".join(api.request_logs)
            await bot.send_document(
                chat_id=chat_id,
                document=io.BytesIO(full_log.encode('utf-8')),
                filename=f"DB_Orders_History_Log_{ts}.txt",
                caption="📄 لاگ کامل سرور (بررسی سابقه خرید دیتابیس)"
            )
        except Exception:
            pass

        await bot.send_message(chat_id=chat_id, text="🎛 بازگشت به داشبورد مدیریت:", reply_markup=get_admin_keyboard())


# ==========================================
# ۳. حذف آدرس‌های اکانت‌های دیتابیس (قابلیت تکمیلی از Main 9)
# ==========================================
async def process_delete_addresses_for_db(bot, chat_id: int, acc_keys: list):
    if heavy_task_lock.locked():
        await bot.send_message(chat_id=chat_id, text="⚠️ یک عملیات سنگین هم‌اکنون در حال اجراست. لطفاً تا پایان آن صبر کنید.")
        return

    async with heavy_task_lock:
        loop = asyncio.get_running_loop()
        proxies_list = await get_all_proxies_from_db()
        if not proxies_list:
            await ensure_proxies_available(bot, chat_id)
            return
        api = OkalaAPI(proxies_list=proxies_list)
        ts = int(time.time())

        total = len(acc_keys)
        progress_msg = await bot.send_message(
            chat_id=chat_id,
            text=f"🗑 <b>شروع پاکسازی تمامی آدرس‌های {total} اکانت دیتابیس...</b>\n⏳ لطفاً منتظر بمانید.",
            parse_mode='HTML'
        )

        stats = {"success_accounts": 0, "total_deleted": 0, "failed": 0}
        detail_logs = []
        done = 0
        last_edit_time = 0.0
        lock = asyncio.Lock()
        sem = asyncio.Semaphore(20)

        def _del_addr_sync(acc_token, ref_token, p_dict, phone, idx):
            new_acc, new_ref = None, None
            deleted_count = 0
            uid = get_numeric_customer_id_from_token(acc_token)

            for attempt in range(6):
                status, addr_res = api.get_addresses_api(acc_token, proxy_dict=p_dict, fast_mode=True)
                if status == 401 and ref_token:
                    st, new_acc, new_ref, _, _ = api.refresh_token_sequential_proxy(ref_token, start_proxy_idx=idx)
                    if st == "success" and new_acc:
                        acc_token = new_acc
                        uid = get_numeric_customer_id_from_token(acc_token)
                        status, addr_res = api.get_addresses_api(acc_token, proxy_dict=p_dict, fast_mode=True)
                    else:
                        return "failed", 0, None, None

                addresses = []
                if status == 200 and isinstance(addr_res, dict):
                    addresses = (addr_res.get('data') or {}).get('customerAddressResponseItems') or []

                if not addresses and uid:
                    r_st, r_res = api.get_address_react_api(acc_token, uid, proxy_dict=p_dict, fast_mode=True)
                    if r_st == 200 and isinstance(r_res, dict) and isinstance(r_res.get('data'), list):
                        addresses = r_res['data']
                    elif status != 200 and attempt == 0:
                        return "failed", 0, new_acc, new_ref

                if not addresses:
                    break

                del_round = 0
                for addr in addresses:
                    addr_id = addr.get('id') if isinstance(addr, dict) else None
                    if addr_id:
                        d_st, _ = api.delete_address_api(acc_token, addr_id, proxy_dict=p_dict, fast_mode=True)
                        if d_st == 200:
                            deleted_count += 1
                            del_round += 1
                if del_round == 0:
                    break

            return "success", deleted_count, new_acc, new_ref

        async def _worker(idx, key):
            nonlocal done, last_edit_time
            phone = clean_digits(key.replace("account:", ""))
            async with sem:
                try:
                    token_data = await redis_client.hgetall(key)
                    access_token = token_data.get("access_token", "")
                    refresh_token = token_data.get("refresh_token", "")
                    if not access_token and not refresh_token:
                        async with lock:
                            stats["failed"] += 1
                            done += 1
                        return

                    proxy_dict = get_proxy_by_index(proxies_list, idx)
                    st_res, del_cnt, new_acc, new_ref = await loop.run_in_executor(
                        executor, _del_addr_sync, access_token, refresh_token, proxy_dict, phone, idx
                    )
                    if new_acc:
                        await redis_client.hset(f"account:{phone}", mapping={"access_token": new_acc, "refresh_token": new_ref or refresh_token or ""})

                    async with lock:
                        if st_res == "success":
                            stats["success_accounts"] += 1
                            stats["total_deleted"] += del_cnt
                            detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ✅ {phone} | حذف شد: {del_cnt} آدرس\n")
                        else:
                            stats["failed"] += 1
                            detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ {phone} | خطا در حذف آدرس\n")
                        done += 1
                        now = time.time()
                        if (now - last_edit_time >= 2.0) or (done == total):
                            last_edit_time = now
                            try:
                                await progress_msg.edit_text(
                                    f"🗑 <b>در حال پاکسازی آدرس‌های دیتابیس...</b>\n"
                                    f"📊 پیشرفت: <b>{done}/{total}</b>\n"
                                    f"✅ اکانت‌های بررسی‌شده: <b>{stats['success_accounts']}</b>\n"
                                    f"🗑 مجموع آدرس‌های حذف‌شده: <b>{stats['total_deleted']}</b>\n"
                                    f"❌ خطا: <b>{stats['failed']}</b>",
                                    parse_mode='HTML'
                                )
                            except Exception:
                                pass
                except Exception:
                    async with lock:
                        stats["failed"] += 1
                        done += 1

        await asyncio.gather(*[_worker(i, k) for i, k in enumerate(acc_keys)])
        try:
            await progress_msg.delete()
        except Exception:
            pass

        await bot.send_message(
            chat_id=chat_id,
            text=(
                f"✅ <b>پاکسازی آدرس‌های دیتابیس به پایان رسید.</b>\n\n"
                f"👥 کل اکانت‌ها: <code>{total}</code>\n"
                f"🟢 موفق: <code>{stats['success_accounts']}</code>\n"
                f"🗑 مجموع آدرس‌های حذف‌شده: <code>{stats['total_deleted']}</code>\n"
                f"🔴 خطا: <code>{stats['failed']}</code>"
            ),
            reply_markup=get_admin_keyboard(),
            parse_mode='HTML'
        )


# ==========================================
# ۴. بروزرسانی پروفایل (نام تصادفی و تاریخ تولد) برای اکانت‌های دیتابیس
# ==========================================
async def process_update_profile_for_db(bot, chat_id: int, acc_keys: list):
    if heavy_task_lock.locked():
        await bot.send_message(chat_id=chat_id, text="⚠️ یک عملیات سنگین هم‌اکنون در حال اجراست. لطفاً تا پایان آن صبر کنید.")
        return

    async with heavy_task_lock:
        loop = asyncio.get_running_loop()
        proxies_list = await get_all_proxies_from_db()
        if not proxies_list:
            await ensure_proxies_available(bot, chat_id)
            return
        api = OkalaAPI(proxies_list=proxies_list)
        ts = int(time.time())
        phone_to_latest_link = await build_phone_to_link_map()

        total = len(acc_keys)
        progress_msg = await bot.send_message(
            chat_id=chat_id,
            text=f"👤 <b>شروع بروزرسانی پروفایل (نام و تاریخ تولد) برای {total} اکانت دیتابیس...</b>\n⏳ لطفاً منتظر بمانید.",
            parse_mode='HTML'
        )

        stats = {"updated": 0, "random_named": 0, "failed": 0, "expired": 0}
        updated_links = []
        detail_logs = []
        done = 0
        last_edit_time = 0.0
        lock = asyncio.Lock()
        sem = asyncio.Semaphore(20)

        def _update_prof_sync(acc_token, ref_token, payload, p_dict, phone, idx):
            new_acc, new_ref = None, None
            status, res = api.update_customer_profile_api(acc_token, payload, proxy_dict=p_dict, fast_mode=True)
            if status == 401 and ref_token:
                st, new_acc, new_ref, _, _ = api.refresh_token_sequential_proxy(ref_token, start_proxy_idx=idx)
                if st == "success" and new_acc:
                    acc_token = new_acc
                    status, res = api.update_customer_profile_api(acc_token, payload, proxy_dict=p_dict, fast_mode=True)
                else:
                    return "expired", None, None, status, res

            if status == 200 and isinstance(res, dict) and res.get("success") is not False:
                return "updated", new_acc, new_ref, status, res
            elif status == 401:
                return "expired", new_acc, new_ref, status, res
            return "failed", new_acc, new_ref, status, res

        async def _worker(idx, key):
            nonlocal done, last_edit_time
            phone = clean_digits(key.replace("account:", ""))
            async with sem:
                try:
                    token_data = await redis_client.hgetall(key)
                    access_token = token_data.get("access_token", "")
                    refresh_token = token_data.get("refresh_token", "")

                    if not access_token and not refresh_token:
                        async with lock:
                            stats["expired"] += 1
                            done += 1
                            detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ {phone} — فاقد توکن\n")
                        return

                    if not access_token and refresh_token:
                        st, r_acc, r_ref, _, _ = await loop.run_in_executor(
                            executor, api.refresh_token_sequential_proxy, refresh_token, idx
                        )
                        if st == "success" and r_acc:
                            access_token = r_acc
                            refresh_token = r_ref or refresh_token
                            await redis_client.hset(f"account:{phone}", mapping={"access_token": access_token, "refresh_token": refresh_token or ""})

                    link = phone_to_latest_link.get(phone) or await redis_client.get(f"phone_active_link:{phone}")
                    lid = link.split('/acc/')[-1].strip() if (link and '/acc/' in link) else None
                    link_data = None
                    if lid:
                        raw_l = await redis_client.get(f"acc_link:{lid}")
                        if raw_l:
                            try:
                                link_data = json.loads(raw_l)
                            except Exception:
                                pass

                    existing_prof = extract_profile_from_json_data(link_data) if isinstance(link_data, dict) else {}
                    payload, name_gen, birth_gen = prepare_profile_update_payload(existing_prof)
                    proxy_dict = get_proxy_by_index(proxies_list, idx)

                    res_state, new_acc, new_ref, st_code, resp_obj = await loop.run_in_executor(
                        executor, _update_prof_sync, access_token, refresh_token, payload, proxy_dict, phone, idx
                    )

                    old_acc, old_ref = access_token, refresh_token
                    if new_acc:
                        access_token = new_acc
                        refresh_token = new_ref or refresh_token
                        await redis_client.hset(f"account:{phone}", mapping={"access_token": access_token, "refresh_token": refresh_token or ""})

                    final_url = await ensure_permanent_link_for_db_account(phone, old_acc, access_token, old_ref, refresh_token, phone_to_latest_link)
                    final_lid = final_url.split('/acc/')[-1].strip() if '/acc/' in final_url else None

                    if res_state == "updated":
                        resp_data = (resp_obj.get("data") or {}) if isinstance(resp_obj, dict) else {}
                        f_name = resp_data.get("firstName") or payload["firstName"]
                        l_name = resp_data.get("lastName") or payload["lastName"]
                        b_str = resp_data.get("birthDate") or ""
                        b_ep = resp_data.get("birthDateEpoch") or payload["birthDateEpoch"]
                        g_code = resp_data.get("genderCode") or payload["genderCode"]
                        c_id = resp_data.get("id")

                        if final_lid:
                            cur_l_str = await redis_client.get(f"acc_link:{final_lid}")
                            if cur_l_str:
                                updated_l_json = update_profile_in_json_data(cur_l_str, f_name, l_name, b_str, b_ep, g_code, c_id)
                                await redis_client.set(f"acc_link:{final_lid}", json.dumps(updated_l_json, ensure_ascii=False))

                        b_readable = b_str.split("T")[0] if "T" in str(b_str) else datetime.fromtimestamp(b_ep).strftime("%Y-%m-%d")
                        async with lock:
                            stats["updated"] += 1
                            if name_gen:
                                stats["random_named"] += 1
                            updated_links.append({
                                "phone": phone,
                                "name": f"{f_name} {l_name}",
                                "birth": b_readable,
                                "link": final_url
                            })
                            detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ✅ {phone} | نام: {f_name} {l_name} | تولد: {b_readable} | {final_url}\n")
                    elif res_state == "expired":
                        async with lock:
                            stats["expired"] += 1
                            detail_logs.append(f"[{time.strftime('%H:%M:%S')}] 🔒 {phone} | توکن منقضی شده است.\n")
                    else:
                        async with lock:
                            stats["failed"] += 1
                            detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ {phone} | خطا در بروزرسانی پروفایل ({st_code}): {str(resp_obj)[:180]}\n")

                    async with lock:
                        done += 1
                        now = time.time()
                        if (now - last_edit_time >= 2.0) or (done == total):
                            last_edit_time = now
                            try:
                                await progress_msg.edit_text(
                                    f"👤 <b>در حال بروزرسانی پروفایل اکانت‌های دیتابیس...</b>\n"
                                    f"📊 پیشرفت: <b>{done}/{total}</b>\n"
                                    f"✅ پروفایل بروزشده: <b>{stats['updated']}</b> (نام تصادفی جدید: <b>{stats['random_named']}</b>)\n"
                                    f"🔒 منقضی: <b>{stats['expired']}</b> | ❌ خطا: <b>{stats['failed']}</b>",
                                    parse_mode='HTML'
                                )
                            except Exception:
                                pass
                except Exception as e:
                    async with lock:
                        stats["failed"] += 1
                        done += 1
                        detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ خطای سیستم برای {phone}: {e}\n")

        await asyncio.gather(*[_worker(i, k) for i, k in enumerate(acc_keys)])
        try:
            await progress_msg.delete()
        except Exception:
            pass

        summary_caption = (
            f"✅ <b>بروزرسانی پروفایل اکانت‌های دیتابیس به پایان رسید.</b>\n\n"
            f"👥 <b>کل اکانت‌ها:</b> <code>{total}</code>\n"
            f"🟢 <b>پروفایل بروزشده:</b> <code>{stats['updated']}</code>\n"
            f"🎲 <b>نام و تاریخ تولد تصادفی ثبت‌شده:</b> <code>{stats['random_named']}</code>\n"
            f"🔒 <b>توکن منقضی:</b> <code>{stats['expired']}</code>\n"
            f"🔴 <b>خطا:</b> <code>{stats['failed']}</code>"
        )

        if updated_links:
            out_txt = f"👤 لیست اکانت‌های دیتابیس با پروفایل بروزشده (تعداد: {len(updated_links)})\n" + "=" * 60 + "\n\n"
            for idx, item in enumerate(updated_links, 1):
                out_txt += f"{idx}. 📱 شماره: {item['phone']} | 👤 نام: {item['name']} | 🎂 تولد: {item['birth']}\n🔗 {item['link']}\n\n"
            await bot.send_document(
                chat_id=chat_id,
                document=io.BytesIO(out_txt.encode('utf-8')),
                filename=f"DB_Profile_Updated_{ts}.txt",
                caption=summary_caption,
                parse_mode='HTML'
            )
        else:
            await bot.send_message(chat_id=chat_id, text=summary_caption, parse_mode='HTML')

        try:
            full_log = f"=== لاگ بروزرسانی پروفایل دیتابیس | {time.strftime('%Y-%m-%d %H:%M:%S')} ===\n"
            full_log += "".join(detail_logs) + "\n\n=== HTTP Logs ===\n" + "".join(api.request_logs)
            await bot.send_document(
                chat_id=chat_id,
                document=io.BytesIO(full_log.encode('utf-8')),
                filename=f"DB_Profile_Update_Log_{ts}.txt",
                caption="📄 لاگ کامل سرور (بروزرسانی پروفایل دیتابیس)"
            )
        except Exception:
            pass

        await bot.send_message(chat_id=chat_id, text="🎛 بازگشت به داشبورد مدیریت:", reply_markup=get_admin_keyboard())


# ==========================================
# ۵. بررسی زمان انقضای Access Token و Refresh Token برای اکانت‌های دیتابیس
# ==========================================
async def process_db_token_expiration_report(bot, chat_id: int, acc_keys: list, online_verify: bool = False):
    if heavy_task_lock.locked():
        await bot.send_message(chat_id=chat_id, text="⚠️ یک عملیات سنگین هم‌اکنون در حال اجراست. لطفاً تا پایان آن صبر کنید.")
        return

    async with heavy_task_lock:
        loop = asyncio.get_running_loop()
        proxies_list = await get_all_proxies_from_db()
        if not proxies_list:
            await ensure_proxies_available(bot, chat_id)
            return
        api = OkalaAPI(proxies_list=proxies_list)
        ts = int(time.time())
        phone_to_latest_link = await build_phone_to_link_map()

        total = len(acc_keys)
        mode_str = "🌐 تست آنلاین با سرور + بررسی زمان انقضا" if online_verify else "⚡ بررسی سریع آفلاین (بدون تغییر توکن از روی JWT)"
        progress_msg = await bot.send_message(
            chat_id=chat_id,
            text=f"⏳ <b>شروع بررسی انقضای توکن و رفرش‌توکن برای {total} اکانت دیتابیس...</b>\nحالت: <b>{mode_str}</b>",
            parse_mode='HTML'
        )

        stats = {
            "acc_valid": 0,
            "acc_expired_ref_valid": 0,
            "both_expired": 0,
            "refreshed_online": 0,
            "proxy_error": 0
        }
        results_list = []
        detail_logs = []
        done = 0
        last_edit_time = 0.0
        lock = asyncio.Lock()
        sem = asyncio.Semaphore(25 if not online_verify else 20)

        async def _worker(idx, key):
            nonlocal done, last_edit_time
            phone = clean_digits(key.replace("account:", ""))
            async with sem:
                try:
                    token_data = await redis_client.hgetall(key)
                    access_token = token_data.get("access_token", "")
                    refresh_token = token_data.get("refresh_token", "")
                    old_acc, old_ref = access_token, refresh_token

                    now_ts = int(time.time())
                    info = analyze_token_and_refresh_expiration(access_token, refresh_token, now_ts)
                    server_ref_note = ""

                    if online_verify:
                        # اگر کاربر حالت آنلاین را انتخاب کرده باشد، اعتبار واقعی در سرور هم چک می‌شود
                        if info["acc_is_valid"]:
                            a_state, a_code, _ = await loop.run_in_executor(
                                executor, api.check_access_token_alive, access_token, idx
                            )
                            if a_state == "alive":
                                server_ref_note = " | 🌐 تست سرور: Access فعال ✅"
                            elif a_state == "dead" and refresh_token:
                                r_state, n_acc, n_ref, _, _ = await loop.run_in_executor(
                                    executor, api.refresh_token_sequential_proxy, refresh_token, idx
                                )
                                if r_state == "success" and n_acc:
                                    access_token = n_acc
                                    refresh_token = n_ref or refresh_token
                                    await redis_client.hset(f"account:{phone}", mapping={"access_token": access_token, "refresh_token": refresh_token or ""})
                                    info = analyze_token_and_refresh_expiration(access_token, refresh_token, int(time.time()))
                                    server_ref_note = " | 🌐 تست سرور: رفرش‌توکن سالم و نوسازی شد ♻️✅"
                                    async with lock:
                                        stats["refreshed_online"] += 1
                                elif r_state == "unrecoverable":
                                    info["acc_is_valid"] = False
                                    info["ref_est_valid"] = False
                                    server_ref_note = " | 🌐 تست سرور: هر دو توکن باطل ❌"
                                else:
                                    server_ref_note = " | ⚠️ خطای پروکسی در تست سرور"
                                    async with lock:
                                        stats["proxy_error"] += 1
                        elif refresh_token:
                            r_state, n_acc, n_ref, _, _ = await loop.run_in_executor(
                                executor, api.refresh_token_sequential_proxy, refresh_token, idx
                            )
                            if r_state == "success" and n_acc:
                                access_token = n_acc
                                refresh_token = n_ref or refresh_token
                                await redis_client.hset(f"account:{phone}", mapping={"access_token": access_token, "refresh_token": refresh_token or ""})
                                info = analyze_token_and_refresh_expiration(access_token, refresh_token, int(time.time()))
                                server_ref_note = " | 🌐 تست سرور: رفرش‌توکن فعال و توکن جدید دریافت شد ♻️✅"
                                async with lock:
                                    stats["refreshed_online"] += 1
                            elif r_state == "unrecoverable":
                                info["ref_est_valid"] = False
                                info["ref_status_text"] = "❌ باطل شده در سرور (Unrecoverable)"
                                server_ref_note = " | 🌐 تست سرور: رفرش‌توکن منقضی/باطل ❌"
                            else:
                                server_ref_note = " | ⚠️ خطای پروکسی در تست سرور"
                                async with lock:
                                    stats["proxy_error"] += 1

                    link = phone_to_latest_link.get(phone) or await redis_client.get(f"phone_active_link:{phone}") or ""
                    if access_token != old_acc and link:
                        link = await ensure_permanent_link_for_db_account(phone, old_acc, access_token, old_ref, refresh_token, phone_to_latest_link)

                    async with lock:
                        if info["acc_is_valid"]:
                            stats["acc_valid"] += 1
                            cat = "acc_valid"
                        elif info["has_refresh"] and info["ref_est_valid"]:
                            stats["acc_expired_ref_valid"] += 1
                            cat = "ref_only"
                        else:
                            stats["both_expired"] += 1
                            cat = "dead"

                        results_list.append({
                            "phone": phone,
                            "link": link,
                            "cat": cat,
                            "info": info,
                            "server_note": server_ref_note
                        })
                        detail_logs.append(
                            f"[{time.strftime('%H:%M:%S')}] 📱 {phone} | Access: {info['acc_status_text']} | Refresh: {info['ref_status_text']}{server_ref_note}\n"
                        )
                        done += 1
                        now = time.time()
                        if (now - last_edit_time >= 2.0) or (done == total):
                            last_edit_time = now
                            try:
                                await progress_msg.edit_text(
                                    f"⏳ <b>بررسی انقضای توکن‌های دیتابیس...</b>\n"
                                    f"📊 پیشرفت: <b>{done}/{total}</b>\n"
                                    f"🟢 دارای Access Token معتبر: <b>{stats['acc_valid']}</b>\n"
                                    f"🟡 منقضی در Access ولی دارای Refresh معتبر: <b>{stats['acc_expired_ref_valid']}</b>\n"
                                    f"🔴 کاملاً منقضی / فاقد توکن معتبر: <b>{stats['both_expired']}</b>"
                                    + (f"\n♻️ نوسازی شده در تست آنلاین: <b>{stats['refreshed_online']}</b>" if online_verify else ""),
                                    parse_mode='HTML'
                                )
                            except Exception:
                                pass
                except Exception as e:
                    async with lock:
                        stats["both_expired"] += 1
                        done += 1
                        detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ خطا برای {phone}: {e}\n")

        await asyncio.gather(*[_worker(i, k) for i, k in enumerate(acc_keys)])
        try:
            await progress_msg.delete()
        except Exception:
            pass

        results_list.sort(key=lambda x: x["info"]["acc_remaining_sec"], reverse=True)

        summary_text = (
            f"⏳ <b>گزارش وضعیت و زمان انقضای توکن‌های دیتابیس:</b>\n"
            f"🔹 <b>حالت بررسی:</b> {mode_str}\n\n"
            f"👥 <b>کل اکانت‌های بررسی‌شده:</b> <code>{total}</code>\n"
            f"🟢 <b>دارای Access Token فعال:</b> <code>{stats['acc_valid']}</code>\n"
            f"🟡 <b>Access منقضی ولی دارای Refresh Token معتبر:</b> <code>{stats['acc_expired_ref_valid']}</code>\n"
            f"🔴 <b>کاملاً منقضی / فاقد توکن:</b> <code>{stats['both_expired']}</code>\n"
        )
        if online_verify:
            summary_text += (
                f"♻️ <b>نوسازی‌شده با رفرش‌توکن در تست آنلاین:</b> <code>{stats['refreshed_online']}</code>\n"
                f"⚠️ <b>خطای شبکه/پروکسی:</b> <code>{stats['proxy_error']}</code>\n"
            )

        report_lines = [
            f"⏳ گزارش کامل انقضای Access Token و Refresh Token دیتابیس ({total} اکانت)",
            f"حالت بررسی: {mode_str} | تاریخ گزارش: {time.strftime('%Y-%m-%d %H:%M:%S')}",
            "=" * 75,
            ""
        ]
        for idx, item in enumerate(results_list, 1):
            inf = item["info"]
            report_lines.append(f"{idx}. 📱 شماره: {item['phone']}{item['server_note']}")
            report_lines.append(f"   🔑 وضعیت Access Token : {inf['acc_status_text']}")
            report_lines.append(f"   🕒 زمان صدور Access   : {inf['acc_iat_date']} | زمان ورود اولیه (OTP): {inf['auth_date']}")
            report_lines.append(f"   ♻️ وضعیت Refresh Token: {inf['ref_status_text']}")
            if item["link"]:
                report_lines.append(f"   🔗 لینک: {item['link']}")
            report_lines.append("-" * 65)

        await bot.send_document(
            chat_id=chat_id,
            document=io.BytesIO("\n".join(report_lines).encode('utf-8')),
            filename=f"DB_Token_Expiration_Report_{ts}.txt",
            caption=summary_text[:1020],
            parse_mode='HTML'
        )
        await bot.send_message(chat_id=chat_id, text="🎛 بازگشت به داشبورد مدیریت:", reply_markup=get_admin_keyboard())


# ==========================================
# ۶. موتور هوشمند اتوماسیون پس از خرید (پشتیبانی کامل از چند بار خرید روی هر خط):
#    - استعلام تعداد کل سفارشات و شناسه آخرین سفارش از سرور اکالا با پروکسی
#    - مقایسه با آخرین وضعیت ثبت‌شده خط در دیتابیس (پشتیبانی از خرید ۱، خرید ۲، خرید ۳ تا بی‌نهایت)
#    - منقضی کردن فوری لینک قبلی، نوسازی توکن، تعریف مجدد سبد خرید و تولید لینک جدید در دیتابیس
# ==========================================
async def process_post_order_cart_and_link_rotation(bot, chat_id: int, acc_keys: list, is_auto_cycle: bool = False, baseline_only: bool = False):
    if heavy_task_lock.locked() or refresh_task_lock.locked():
        if not is_auto_cycle:
            await bot.send_message(chat_id=chat_id, text="⚠️ یک عملیات سنگین هم‌اکنون در حال اجراست. لطفاً تا پایان آن صبر کنید.")
        return

    async with heavy_task_lock:
        proxies_list = await get_all_proxies_from_db()
        if not proxies_list:
            if not is_auto_cycle:
                await ensure_proxies_available(bot, chat_id)
            return

        loop = asyncio.get_running_loop()
        api = OkalaAPI(proxies_list=proxies_list)
        ts = int(time.time())
        phone_to_latest_link = await build_phone_to_link_map()

        raw_cart_tpl = await redis_client.get("settings:post_order_cart_template")
        cart_template = None
        if raw_cart_tpl:
            try:
                cart_template = json.loads(raw_cart_tpl)
            except Exception:
                pass

        tpl_status_str = (
            f"الگوی سبد سفارشی ({cart_template.get('items_count', 0)} کالا)"
            if isinstance(cart_template, dict)
            else "سبد خرید جدید و آماده (پاکسازی کامل سبد قبلی)"
        )

        # آیا خطوطی که برای اولین بار اسکن می‌شوند و از قبل خرید دارند، ابتدا مبناگذاری شوند یا بلافاصله لینکشان عوض شود؟
        first_seen_mode = await redis_client.get("settings:post_order_first_seen_mode") or "rotate"

        total = len(acc_keys)
        progress_msg = None
        if not is_auto_cycle:
            if baseline_only:
                init_text = (
                    f"📌 <b>شروع اسکن و ثبت سوابق خرید فعلی خطوط (مبناگذاری اولیه)...</b>\n"
                    f"━━━━━━━━━━━━━━━━━━━━\n"
                    f"👥 کل حساب‌ها: <b>{total}</b>\n"
                    f"💡 در این حالت، تعداد خریدهای فعلی هر خط (۰، ۱، ۲، ۳ و...) به عنوان <b>مبنا</b> ذخیره می‌شود تا از این لحظه به بعد، با هر خرید جدید (مثلاً تبدیل ۱ به ۲ یا ۲ به ۳) لینک قبلی باطل و لینک جدید ساخته شود."
                )
            else:
                init_text = (
                    f"🤖 <b>شروع پایش هوشمند خریدهای جدید، ابطال لینک قبلی و تعریف مجدد سبد...</b>\n"
                    f"━━━━━━━━━━━━━━━━━━━━\n"
                    f"👥 کل حساب‌ها: <b>{total}</b>\n"
                    f"🛒 وضعیت تعریف سبد: <code>{html.escape(tpl_status_str)}</code>\n"
                    f"⏳ در حال بررسی موازی سفارشات (پشتیبانی از چند بار خرید روی هر خط)..."
                )
            progress_msg = await bot.send_message(chat_id=chat_id, text=init_text, parse_mode='HTML')

        stats = {
            "checked": 0,
            "rotated_after_order": 0,
            "baselined": 0,
            "no_new_order": 0,
            "failed": 0
        }
        rotated_accounts = []
        detail_logs = []
        done = 0
        last_edit_time = 0.0
        lock = asyncio.Lock()
        sem = asyncio.Semaphore(20)

        def _check_orders_sig_sync(acc_token, ref_token, p_dict, phone, idx):
            new_acc, new_ref = None, None
            ord_status, ord_res = api.get_orders_api(acc_token, proxy_dict=p_dict, fast_mode=True)
            if ord_status == 401 and ref_token:
                st, new_acc, new_ref, _, _ = api.refresh_token_sequential_proxy(ref_token, start_proxy_idx=idx)
                if st == "success" and new_acc:
                    acc_token = new_acc
                    ref_token = new_ref or ref_token
                    ord_status, ord_res = api.get_orders_api(acc_token, proxy_dict=p_dict, fast_mode=True)
                else:
                    return "failed", 0, "", None, None

            ord_ok, has_ord, ord_count, latest_oid = extract_orders_signature(ord_status, ord_res)
            if not ord_ok:
                return "failed", 0, "", new_acc, new_ref

            if has_ord and ord_count > 0:
                return "has_orders", ord_count, latest_oid, new_acc, new_ref
            return "no_orders", 0, "", new_acc, new_ref

        async def _worker(idx, key):
            nonlocal done, last_edit_time
            phone = clean_digits(key.replace("account:", ""))
            async with sem:
                try:
                    token_data = await redis_client.hgetall(key)
                    access_token = token_data.get("access_token", "")
                    refresh_token = token_data.get("refresh_token", "")

                    if not access_token and not refresh_token:
                        async with lock:
                            stats["failed"] += 1
                            done += 1
                        return

                    if not access_token and refresh_token:
                        st, r_acc, r_ref, _, _ = await loop.run_in_executor(
                            executor, api.refresh_token_sequential_proxy, refresh_token, idx
                        )
                        if st == "success" and r_acc:
                            access_token = r_acc
                            refresh_token = r_ref or refresh_token
                            await redis_client.hset(f"account:{phone}", mapping={"access_token": access_token, "refresh_token": refresh_token or ""})

                    proxy_dict = get_proxy_by_index(proxies_list, idx)
                    state_res, ord_cnt, latest_oid, new_acc, new_ref = await loop.run_in_executor(
                        executor, _check_orders_sig_sync, access_token, refresh_token, proxy_dict, phone, idx
                    )

                    old_acc, old_ref = access_token, refresh_token
                    if new_acc:
                        access_token = new_acc
                        refresh_token = new_ref or refresh_token
                        await redis_client.hset(f"account:{phone}", mapping={"access_token": access_token, "refresh_token": refresh_token or ""})

                    if state_res == "failed":
                        async with lock:
                            stats["failed"] += 1
                            done += 1
                        return

                    # اگر فقط در حالت ثبت مبنای اولیه (Baseline Sync) هستیم:
                    if baseline_only:
                        snap_obj = {"count": ord_cnt, "latest_order_id": latest_oid, "updated_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S")}
                        await redis_client.set(f"order_snapshot:{phone}", json.dumps(snap_obj, ensure_ascii=False))
                        await redis_client.set(f"order_rotated_count:{phone}", str(ord_cnt))
                        async with lock:
                            stats["baselined"] += 1
                            done += 1
                            detail_logs.append(f"[{time.strftime('%H:%M:%S')}] 📌 {phone} | سابقه فعلی ثبت شد: {ord_cnt} سفارش (آخرین شناسه: {latest_oid or '-'})\n")
                            if progress_msg:
                                now = time.time()
                                if (now - last_edit_time >= 2.2) or (done == total):
                                    last_edit_time = now
                                    pct = int((done / max(total, 1)) * 100)
                                    filled = int(12 * pct / 100)
                                    bar = "▰" * filled + "▱" * (12 - filled)
                                    try:
                                        await progress_msg.edit_text(
                                            f"📌 <b>در حال ثبت مبنای اولیه سوابق خرید...</b>\n"
                                            f"<code>[{bar}] {pct}%</code> — <b>{done}/{total}</b>\n\n"
                                            f"✅ ثبت‌شده به عنوان مبنا: <b><code>{stats['baselined']}</code></b> | ❌ خطا: <b><code>{stats['failed']}</code></b>",
                                            parse_mode='HTML'
                                        )
                                    except Exception:
                                        pass
                        return

                    # خواندن وضعیت قبلی سفارشات این خط از دیتابیس
                    raw_snap = await redis_client.get(f"order_snapshot:{phone}")
                    last_cnt_str = await redis_client.get(f"order_rotated_count:{phone}")

                    has_previous_snapshot = bool(raw_snap or (last_cnt_str is not None))
                    prev_cnt = 0
                    prev_latest_oid = ""

                    if raw_snap:
                        try:
                            s_data = json.loads(raw_snap)
                            prev_cnt = int(s_data.get("count", 0))
                            prev_latest_oid = str(s_data.get("latest_order_id") or "")
                        except Exception:
                            pass
                    elif last_cnt_str and last_cnt_str.isdigit():
                        prev_cnt = int(last_cnt_str)

                    # اگر خط ۰ سفارش دارد، مبنای آن ۰ ثبت شود
                    if ord_cnt == 0:
                        if not has_previous_snapshot:
                            snap_obj = {"count": 0, "latest_order_id": "", "updated_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S")}
                            await redis_client.set(f"order_snapshot:{phone}", json.dumps(snap_obj, ensure_ascii=False))
                            await redis_client.set(f"order_rotated_count:{phone}", "0")
                        async with lock:
                            stats["no_new_order"] += 1
                            done += 1
                    else:
                        # خط دارای حداقل ۱ سفارش است (ord_cnt > 0)
                        # اگر اولین بار است که ربات این خط را می‌بیند و حالت first_seen_mode روی baseline_first است:
                        if not has_previous_snapshot and first_seen_mode == "baseline_first":
                            snap_obj = {"count": ord_cnt, "latest_order_id": latest_oid, "updated_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S")}
                            await redis_client.set(f"order_snapshot:{phone}", json.dumps(snap_obj, ensure_ascii=False))
                            await redis_client.set(f"order_rotated_count:{phone}", str(ord_cnt))
                            async with lock:
                                stats["baselined"] += 1
                                stats["no_new_order"] += 1
                                done += 1
                                detail_logs.append(f"[{time.strftime('%H:%M:%S')}] 📌 {phone} | مبنای اولیه خودکار ثبت شد: {ord_cnt} سفارش\n")
                        else:
                            # بررسی دقیق اینکه آیا خرید جدیدی نسبت به آخرین بار رخ داده است؟
                            # ۱. یا تعداد کل سفارشات افزایش یافته (مثلاً 0->1 یا 1->2 یا 2->3 و...)
                            # ۲. یا شناسه آخرین سفارش (latest_oid) تغییر کرده است (برای خطوط بالای ۵۰ سفارش)
                            is_new_purchase = (ord_cnt > prev_cnt) or (
                                has_previous_snapshot and latest_oid and prev_latest_oid and latest_oid != prev_latest_oid
                            )

                            if is_new_purchase:
                                old_link = await redis_client.get(f"phone_active_link:{phone}") or phone_to_latest_link.get(phone) or ""
                                old_lid = old_link.split("/acc/")[-1].strip() if (old_link and "/acc/" in old_link) else ""
                                old_link_data = None

                                if old_lid:
                                    raw_old = await redis_client.get(f"acc_link:{old_lid}")
                                    if raw_old:
                                        try:
                                            old_link_data = json.loads(raw_old)
                                        except Exception:
                                            pass
                                    await redis_client.delete(f"acc_link:{old_lid}")
                                    await redis_client.delete(f"link_meta:{old_lid}")
                                    await redis_client.setex(
                                        f"expired_link:{old_lid}",
                                        30 * 86400,
                                        json.dumps({
                                            "phone": phone,
                                            "expired_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                                            "reason": "order_placed",
                                            "order_count": ord_cnt
                                        }, ensure_ascii=False)
                                    )

                                if refresh_token:
                                    st_rot, rot_acc, rot_ref, _, _ = await loop.run_in_executor(
                                        executor, api.refresh_token_sequential_proxy, refresh_token, idx + 1
                                    )
                                    if st_rot == "success" and rot_acc:
                                        access_token = rot_acc
                                        refresh_token = rot_ref or refresh_token
                                        await redis_client.hset(f"account:{phone}", mapping={"access_token": access_token, "refresh_token": refresh_token or ""})

                                if isinstance(old_link_data, dict):
                                    new_json_data = update_tokens_in_data(old_link_data, old_acc, access_token, old_ref, refresh_token)
                                else:
                                    auth_data = {"access_token": access_token, "refresh_token": refresh_token or "", "UserInfo": {"MobilePhone": phone, "HasName": True}}
                                    new_json_data = format_for_injector(auth_data)

                                new_json_data = apply_cart_template_to_account_json(new_json_data, cart_template)

                                new_lid = str(uuid.uuid4())[:12]
                                while new_lid == old_lid:
                                    new_lid = str(uuid.uuid4())[:12]

                                await redis_client.set(f"acc_link:{new_lid}", json.dumps(new_json_data, ensure_ascii=False))
                                new_url = f"{WEB_DOMAIN}/acc/{new_lid}"
                                await redis_client.set(f"phone_active_link:{phone}", new_url)

                                snap_obj = {
                                    "count": ord_cnt,
                                    "latest_order_id": latest_oid,
                                    "updated_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S")
                                }
                                await redis_client.set(f"order_snapshot:{phone}", json.dumps(snap_obj, ensure_ascii=False))
                                await redis_client.set(f"order_rotated_count:{phone}", str(ord_cnt))

                                await register_link_metadata(
                                    phone=phone,
                                    link=new_url,
                                    source="post_order_relink",
                                    tg_id=0,
                                    tg_name="اتوماسیون پس از خرید",
                                    force_new_timestamp=True
                                )

                                async with lock:
                                    stats["rotated_after_order"] += 1
                                    done += 1
                                    rotated_accounts.append({
                                        "phone": phone,
                                        "orders": ord_cnt,
                                        "prev_orders": prev_cnt,
                                        "latest_oid": latest_oid,
                                        "old_link": old_link or "نداشت",
                                        "new_link": new_url
                                    })
                                    detail_logs.append(
                                        f"[{time.strftime('%H:%M:%S')}] 🔄 {phone} | خرید جدید ثبت شد (تعداد خرید: {prev_cnt} ➔ {ord_cnt} | کد سفارش: {latest_oid or '-'}) | "
                                        f"لینک قبلی باطل شد ({old_lid or '-'}) | سبد مجدداً تعریف شد | لینک جدید: {new_url}\n"
                                    )
                            else:
                                async with lock:
                                    stats["no_new_order"] += 1
                                    done += 1
                                    detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ➖ {phone} | بدون خرید جدید (ثابت روی {ord_cnt} سفارش)\n")

                    if progress_msg:
                        async with lock:
                            now = time.time()
                            if (now - last_edit_time >= 2.2) or (done == total):
                                last_edit_time = now
                                pct = int((done / max(total, 1)) * 100)
                                filled = int(12 * pct / 100)
                                bar = "▰" * filled + "▱" * (12 - filled)
                                try:
                                    await progress_msg.edit_text(
                                        f"🤖 <b>پایش هوشمند خریدهای چندباره و تعویض لینک/سبد</b>\n"
                                        f"<code>[{bar}] {pct}%</code> — <b>{done}/{total}</b>\n\n"
                                        f"🔄 <b>خطوط دارای خرید جدید (تعویض لینک + تعریف سبد):</b> <b><code>{stats['rotated_after_order']}</code></b>\n"
                                        f"➖ بدون خرید جدید: <b><code>{stats['no_new_order']}</code></b> | ❌ خطا: <b><code>{stats['failed']}</code></b>",
                                        parse_mode='HTML'
                                    )
                                except Exception:
                                    pass
                except Exception as e:
                    async with lock:
                        stats["failed"] += 1
                        done += 1
                        detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ خطا برای {phone}: {e}\n")

        await asyncio.gather(*[_worker(i, k) for i, k in enumerate(acc_keys)])
        await redis_client.set("settings:last_post_order_run", datetime.now().strftime("%Y-%m-%d %H:%M:%S"))

        if progress_msg:
            try:
                await progress_msg.delete()
            except Exception:
                pass

        if baseline_only:
            await bot.send_message(
                chat_id=chat_id,
                text=(
                    f"✅ <b>ثبت مبنای اولیه سوابق خرید برای کل دیتابیس انجام شد!</b>\n"
                    f"━━━━━━━━━━━━━━━━━━━━\n"
                    f"👥 <b>کل خطوط بررسی‌شده:</b> <code>{total}</code>\n"
                    f"📌 <b>ثبت مبنای موفق:</b> <code>{stats['baselined']}</code>\n"
                    f"❌ <b>خطا یا توکن سوخته:</b> <code>{stats['failed']}</code>\n\n"
                    f"💡 اکنون تعداد سفارش‌های فعلی هر خط (۰، ۱، ۲ و...) به عنوان مبنا ذخیره شد. از این لحظه به بعد، هر خطی که <b>خرید بعدی</b> خود را انجام دهد (مثلاً ۰ شود ۱، یا ۱ شود ۲، یا ۲ شود ۳)، لینک قبلی‌اش باطل شده و لینک و سبد جدید دریافت خواهد کرد."
                ),
                parse_mode='HTML'
            )
            await show_post_order_automation_menu(bot, chat_id)
            return

        if is_auto_cycle and not rotated_accounts:
            return

        prefix_tag = "🤖 [اتوماسیون خودکار پس‌زمینه]" if is_auto_cycle else "✅"
        summary_text = (
            f"{prefix_tag} <b>گزارش پایش خرید، ابطال لینک قبلی و تعریف مجدد سبد</b>\n"
            f"━━━━━━━━━━━━━━━━━━━━\n"
            f"👥 <b>کل حساب‌های بررسی‌شده:</b> <code>{total}</code>\n"
            f"🔄 <b>اکانت‌های دارای خرید جدید (بازتولیدشده):</b> <b><code>{stats['rotated_after_order']}</code></b>\n"
            f"🛒 <b>وضعیت سبد تعریف‌شده:</b> <code>{html.escape(tpl_status_str)}</code>\n"
            f"➖ <b>بدون خرید جدید نسبت به قبل:</b> <code>{stats['no_new_order']}</code>\n"
            f"❌ <b>خطا یا توکن منقضی:</b> <code>{stats['failed']}</code>"
        )

        if rotated_accounts:
            pure_new_links = "\n".join([item["new_link"] for item in rotated_accounts])
            await bot.send_document(
                chat_id=chat_id,
                document=io.BytesIO(pure_new_links.encode('utf-8')),
                filename=f"PostOrder_New_Pure_Links_{ts}.txt",
                caption=(
                    f"🔗 <b>فایل خالص لینک‌های جدید (تولیدشده پس از خرید جدید)</b>\n"
                    f"📊 تعداد: <b><code>{len(rotated_accounts)}</code> لینک جدید</b>\n"
                    f"✨ <i>لینک قبلی این خطوط باطل شده و سبد خرید مجدداً برای خرید بعدی تعریف گردیده است.</i>"
                ),
                parse_mode='HTML'
            )

            det_lines = [
                f"🔄 گزارش کامل خطوط دارای خرید جدید، لینک‌های باطل‌شده و لینک‌های جدید جایگزین ({len(rotated_accounts)} اکانت)\n"
                f"وضعیت سبد: {tpl_status_str} | زمان: {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}\n"
                + "=" * 65 + "\n"
            ]
            for idx, item in enumerate(rotated_accounts, 1):
                det_lines.append(
                    f"{idx}. 📱 شماره: {item['phone']} | 🛍 تغییر تعداد خرید: از {item['prev_orders']} به {item['orders']} سفارش (کد آخرین سفارش: {item['latest_oid'] or '-'})\n"
                    f"   ❌ لینک منقضی‌شده قبلی: {item['old_link']}\n"
                    f"   ✅ لینک جدید (آماده خرید بعدی با سبد جدید): {item['new_link']}\n"
                    + "-" * 50
                )
            await bot.send_document(
                chat_id=chat_id,
                document=io.BytesIO("\n".join(det_lines).encode('utf-8')),
                filename=f"PostOrder_Rotated_Details_{ts}.txt",
                caption=summary_text[:1020],
                parse_mode='HTML'
            )
        else:
            await bot.send_message(
                chat_id=chat_id,
                text=summary_text + "\n\n✨ هیچ خرید جدیدی (نسبت به آخرین وضعیت ثبت‌شده خطوط) مشاهده نشد.",
                parse_mode='HTML'
            )

        if not is_auto_cycle:
            await bot.send_message(chat_id=chat_id, text="🎛 بازگشت به داشبورد مدیریت:", reply_markup=get_admin_keyboard())


async def auto_post_order_monitor_task(bot):
    """سرویس پس‌زمینه خودکار برای بررسی مستمر خطوط خریدخورده، ابطال لینک قبلی، تعریف مجدد سبد و ساخت لینک جدید"""
    await asyncio.sleep(25)
    while True:
        try:
            interval_str = await redis_client.get("settings:post_order_auto_interval")
            interval = int(interval_str) if (interval_str and interval_str.lstrip('-').isdigit()) else 0

            if interval <= 0:
                await asyncio.sleep(60)
                continue

            proxies_list = await get_all_proxies_from_db()
            if not proxies_list:
                await asyncio.sleep(60)
                continue

            last_ts_str = await redis_client.get("settings:last_post_order_ts")
            last_ts = int(last_ts_str) if (last_ts_str and last_ts_str.isdigit()) else 0
            now = int(time.time())

            if now - last_ts >= interval:
                await redis_client.set("settings:last_post_order_ts", str(now))
                acc_keys = await redis_client.keys("account:*")
                if acc_keys and ADMIN_IDS:
                    target_admin = ADMIN_IDS[0]
                    await process_post_order_cart_and_link_rotation(bot, target_admin, acc_keys, is_auto_cycle=True)

            await asyncio.sleep(45)
        except Exception as e:
            logging.error(f"Auto post-order monitor error: {e}")
            await asyncio.sleep(60)


# ==========================================
# سیستم جامع دریافت دسته‌ای (Batch Collector) برای ۱۰۰ تا ۱۰۰۰+ فایل زیپ، لینک یا فایل متنی
# پشتیبانی از:
#   1. تبدیل فایل زیپ به لینک دائمی (zip_to_link)
#   2. بررسی تخفیف همه کدهای زیپ/لینک (user_discount_check)
#   3. ساخت آدرس برای لینک/زیپ ارسالی کاربر (user_create_address)
#   4. بررسی سابقه خرید لینک/زیپ ارسالی کاربر (user_check_orders)
#   5. حذف آدرس‌های لینک/زیپ ارسالی کاربر (user_delete_addresses)
# ==========================================
BATCH_MODE_TITLES = {
    'zip_to_link': '📦 مبدل انبوه آرشیو ZIP به لینک اختصاصی',
    'user_discount_check': '🎫 اسکنر هوشمند کدهای تخفیف (فایل / لینک)',
    'user_check_orders': '🛒 استعلام وضعیت سفارشات حساب‌های ارسالی',
    'user_post_order_relink': '⚡ بررسی فوری خرید، ابطال لینک قبلی و ساخت لینک/سبد جدید (فایل / لینک)',
    'user_update_profile': '👤 تکمیل و بروزرسانی پروفایل (نام و تاریخ تولد)',
    'user_check_token_exp_fast': '⏳ بررسی سریع زمان انقضای توکن و رفرش‌توکن (آفلاین)',
    'user_check_token_exp_online': '🌐 بررسی آنلاین اعتبار و انقضای توکن و رفرش‌توکن',
    'admin_zip_delete_db': '🗑 حذف شماره‌های فایل ZIP/لینک از دیتابیس',
}


def get_batch_collector_keyboard(mode: str, zip_count: int, doc_count: int, url_count: int, phone_count: int = 0):
    total_inputs = zip_count + doc_count + url_count + phone_count
    kb = []
    if total_inputs > 0:
        parts = []
        if zip_count > 0:
            parts.append(f"{zip_count} زیپ")
        if url_count > 0:
            parts.append(f"{url_count} لینک")
        if doc_count > 0:
            parts.append(f"{doc_count} سند")
        if phone_count > 0:
            parts.append(f"{phone_count} شماره")
        summary_label = " + ".join(parts) if parts else f"{total_inputs} مورد"
        confirm_btn_text = (
            f"🗑 تایید و حذف از دیتابیس ({summary_label})"
            if mode == 'admin_zip_delete_db'
            else f"🚀 آغاز پردازش نهایی ({summary_label})"
        )
        kb.append([InlineKeyboardButton(confirm_btn_text, callback_data="batch_confirm_start")])
        kb.append([InlineKeyboardButton("🧹 خالی کردن صف انتظار", callback_data="batch_clear_queue")])
    kb.append([InlineKeyboardButton("🔙 انصراف و بازگشت", callback_data="batch_cancel_collect")])
    return InlineKeyboardMarkup(kb)


def get_batch_collector_status_text(mode: str, user_data: dict) -> str:
    title = BATCH_MODE_TITLES.get(mode, "🗂 دریافت گروهی فایل‌ها و لینک‌ها")
    queue = user_data.get('batch_items_queue', [])
    zip_cnt = sum(1 for x in queue if x['kind'] == 'zip')
    doc_cnt = sum(1 for x in queue if x['kind'] in ('txt', 'json'))
    url_cnt = sum(len(x.get('urls', [])) for x in queue if x['kind'] == 'urls')
    phone_cnt = sum(len(x.get('phones', [])) for x in queue if x['kind'] == 'phones')
    total_size = sum(x.get('file_size', 0) for x in queue)

    if not queue:
        if mode == 'zip_to_link':
            return (
                f"💎 <b>{title}</b>\n"
                "━━━━━━━━━━━━━━━━━━━━\n"
                "📤 لطفاً فایل‌های <code>.zip</code> مورد نظر خود را ارسال یا فوروارد نمایید.\n\n"
                "🔸 <b>ظرفیت صف نامحدود:</b> امکان دریافت همزمان صدها فایل زیپ بدون تداخل.\n"
                "🔸 <b>الزام پروکسی فعال:</b> تمامی مراحل اعتبارسنجی صرفاً از طریق پروکسی انجام می‌شود.\n"
                "🔸 <b>فیلتر ضدتکرار:</b> حساب‌های موجود در دیتابیس به‌طور خودکار شناسایی و رد می‌شوند.\n\n"
                "⚡️ پس از اتمام ارسال فایل‌ها، دکمه <b>«🚀 آغاز پردازش نهایی»</b> را لمس کنید:"
            )
        elif mode == 'admin_zip_delete_db':
            return (
                f"🗑 <b>{title}</b>\n"
                "━━━━━━━━━━━━━━━━━━━━\n"
                "📤 فایل‌ها یا لیست مورد نظر خود را (مشابه چکر تخفیف) ارسال یا فوروارد نمایید:\n"
                "▫️ آرشیوهای <code>.zip</code> (حساب‌های JSON، لیست لینک یا لیست شماره)\n"
                "▫️ اسناد متنی <code>.txt</code> یا <code>.json</code>\n"
                "▫️ ارسال مستقیم لینک‌ها یا شماره‌های موبایل در پیام متنی\n\n"
                "⚠️ <b>توجه:</b> هر شماره‌ای که در دیتابیس وجود داشته باشد (اکانت، لینک فعال، متادیتا، سوابق خرید و دیتابیس اختصاصی کاربران) به‌صورت کامل پاک خواهد شد.\n\n"
                "⚡️ پس از ارسال تمام موارد، روی <b>«🗑 تایید و حذف از دیتابیس»</b> کلیک کنید:"
            )
        else:
            return (
                f"💎 <b>{title}</b>\n"
                "━━━━━━━━━━━━━━━━━━━━\n"
                "📤 ورودی‌های خود را در یکی از قالب‌های زیر ارسال نمایید:\n"
                "▫️ آرشیوهای <code>.zip</code> (حساب‌های JSON یا لیست لینک)\n"
                "▫️ اسناد متنی <code>.txt</code> یا <code>.json</code>\n"
                "▫️ ارسال مستقیم لینک‌ها در قالب پیام متنی\n\n"
                "⚡️ پس از ارسال تمام موارد، روی <b>«🚀 آغاز پردازش نهایی»</b> کلیک کنید:"
            )

    phone_line = f"▫️ شماره‌های متنی: <b><code>{phone_cnt}</code> مورد</b>\n" if phone_cnt > 0 else ""
    action_hint = (
        "✨ در صورت تمایل فایل‌های بیشتری بفرستید یا جهت شروع روی <b>«🗑 تایید و حذف از دیتابیس»</b> بزنید:"
        if mode == 'admin_zip_delete_db'
        else "✨ در صورت تمایل فایل‌های بیشتری بفرستید یا جهت شروع روی <b>«🚀 آغاز پردازش نهایی»</b> بزنید:"
    )
    return (
        f"📥 <b>{title}</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        f"🗂 <b>وضعیت صف انتظار فعلی:</b>\n"
        f"▫️ بسته‌های ZIP: <b><code>{zip_cnt}</code> عدد</b>\n"
        f"▫️ اسناد TXT/JSON: <b><code>{doc_cnt}</code> عدد</b>\n"
        f"▫️ لینک‌های متنی: <b><code>{url_cnt}</code> مورد</b>\n"
        f"{phone_line}"
        f"▫️ حجم کل داده‌ها: <code>{format_bytes(total_size)}</code>\n\n"
        f"{action_hint}"
    )


async def _delayed_update_collector_ui(bot, chat_id: int, user_data: dict):
    """بروزرسانی هوشمند و ضد-فلود (Debounce) پیام وضعیت هنگام دریافت ۱۰۰ تا ۱۰۰۰ فایل زیپ"""
    await asyncio.sleep(1.3)
    mode = user_data.get('batch_collect_mode')
    if not mode:
        return
    queue = user_data.get('batch_items_queue', [])
    zip_cnt = sum(1 for x in queue if x['kind'] == 'zip')
    doc_cnt = sum(1 for x in queue if x['kind'] in ('txt', 'json'))
    url_cnt = sum(len(x.get('urls', [])) for x in queue if x['kind'] == 'urls')
    phone_cnt = sum(len(x.get('phones', [])) for x in queue if x['kind'] == 'phones')

    text = get_batch_collector_status_text(mode, user_data)
    kb = get_batch_collector_keyboard(mode, zip_cnt, doc_cnt, url_cnt, phone_cnt)
    msg_id = user_data.get('batch_status_msg_id')

    if msg_id:
        try:
            await bot.edit_message_text(chat_id=chat_id, message_id=msg_id, text=text, reply_markup=kb, parse_mode='HTML')
            return
        except Exception as e:
            if "Message is not modified" in str(e):
                return
    try:
        new_msg = await bot.send_message(chat_id=chat_id, text=text, reply_markup=kb, parse_mode='HTML')
        user_data['batch_status_msg_id'] = new_msg.message_id
    except Exception as e:
        logging.error(f"Error updating collector UI: {e}")


async def enqueue_batch_input_message(update: Update, context: ContextTypes.DEFAULT_TYPE) -> bool:
    """افزودن فایل زیپ، فایل متنی/JSON یا لینک به صف جمع‌آوری دسته‌ای"""
    mode = context.user_data.get('batch_collect_mode')
    if not mode:
        return False

    msg = update.message
    if not msg:
        return False

    added = False
    async with batch_collection_lock:
        if 'batch_items_queue' not in context.user_data:
            context.user_data['batch_items_queue'] = []
        queue = context.user_data['batch_items_queue']

        if msg.document:
            fname = msg.document.file_name or "file"
            lower_name = fname.lower()
            if lower_name.endswith('.zip'):
                queue.append({
                    "kind": "zip",
                    "file_id": msg.document.file_id,
                    "file_name": fname,
                    "file_size": msg.document.file_size or 0
                })
                added = True
            elif lower_name.endswith('.txt') or lower_name.endswith('.csv') or lower_name.endswith('.log'):
                queue.append({
                    "kind": "txt",
                    "file_id": msg.document.file_id,
                    "file_name": fname,
                    "file_size": msg.document.file_size or 0
                })
                added = True
            elif lower_name.endswith('.json'):
                queue.append({
                    "kind": "json",
                    "file_id": msg.document.file_id,
                    "file_name": fname,
                    "file_size": msg.document.file_size or 0
                })
                added = True
            else:
                await msg.reply_text("❌ فرمت فایل پشتیبانی نمی‌شود. لطفاً فایل `.zip`، `.txt` یا `.json` ارسال کنید.")
                return True

        elif msg.text:
            txt = msg.text.strip()
            if txt in ["شروع", "تایید", "start", "Start", "شروع پردازش", "/start_zip", "/start_batch"]:
                await trigger_batch_processing(update, context)
                return True

            urls = re.findall(r'(https?://[^\s]+)', txt)
            if urls:
                queue.append({
                    "kind": "urls",
                    "urls": urls,
                    "file_size": len(txt)
                })
                added = True
            elif mode == 'admin_zip_delete_db':
                phones_in_text = extract_phones_from_text(txt)
                if phones_in_text:
                    queue.append({
                        "kind": "phones",
                        "phones": phones_in_text,
                        "file_size": len(txt)
                    })
                    added = True
                else:
                    await msg.reply_text("⚠️ هیچ فایل، لینک یا شماره معتبری یافت نشد. لطفاً فایل `.zip` / `.txt` / `.json`، لینک یا شماره موبایل بفرستید.")
                    return True
            else:
                await msg.reply_text("⚠️ هیچ لینک معتبری در متن یافت نشد. لطفاً فایل `.zip` / `.txt` بفرستید یا روی دکمه «✅ تایید و شروع عملیات» بزنید.")
                return True

    if added:
        uid = update.effective_user.id
        old_task = batch_ui_update_tasks.get(uid)
        if old_task and not old_task.done():
            old_task.cancel()
        batch_ui_update_tasks[uid] = asyncio.create_task(
            _delayed_update_collector_ui(context.bot, update.effective_chat.id, context.user_data)
        )
    return True


async def resolve_account_data_from_url(url: str, loop) -> tuple:
    """دریافت دیتای JSON اکانت از لینک (ابتدا بررسی سریع در Redis محلی، سپس درخواست وب)"""
    if '/acc/' in url:
        lid = url.split('/acc/')[-1].strip()
        raw_redis = await redis_client.get(f"acc_link:{lid}")
        if raw_redis:
            try:
                return json.loads(raw_redis), lid
            except Exception:
                pass
    try:
        res = await loop.run_in_executor(executor, lambda: requests.get(url, timeout=15))
        if res.status_code == 200:
            return res.json(), None
    except Exception:
        pass
    return None, None


async def iterate_targets_from_batch_item(bot, item: dict):
    """
    باز کردن یک آیتم از صف (فایل زیپ، فایل متنی، فایل JSON یا لیست لینک‌ها)
    و برگرداندن لیست اکانت‌های داخل آن به صورت:
    [{"type": "json"|"url", "source": str, "zip_name": str, "data": dict|None, "url": str|None}]
    """
    kind = item.get("kind")
    targets = []

    if kind == "urls":
        for u in item.get("urls", []):
            targets.append({"type": "url", "source": u, "zip_name": "لینک مستقیم", "data": None, "url": u})
        return targets

    file_id = item.get("file_id")
    fname = item.get("file_name", "file")
    if not file_id:
        return targets

    with tempfile.TemporaryDirectory() as temp_dir:
        local_path = os.path.join(temp_dir, fname)
        tg_file = await bot.get_file(file_id)
        await tg_file.download_to_drive(local_path)

        if kind == "zip":
            try:
                with zipfile.ZipFile(local_path, 'r') as zf:
                    for info in zf.infolist():
                        if info.is_dir() or '__MACOSX' in info.filename:
                            continue
                        base_name = os.path.basename(info.filename)
                        if not base_name or base_name.startswith('.'):
                            continue
                        raw_bytes = zf.read(info.filename)
                        raw_text = raw_bytes.decode('utf-8', errors='ignore')
                        if base_name.lower().endswith('.json'):
                            try:
                                parsed = json.loads(raw_text)
                                if isinstance(parsed, dict) and ('cookies' in parsed or 'origins' in parsed or 'access_token' in parsed):
                                    targets.append({
                                        "type": "json",
                                        "source": base_name,
                                        "zip_name": fname,
                                        "data": parsed,
                                        "url": None
                                    })
                                else:
                                    for u in re.findall(r'(https?://[^\s"\'>]+)', raw_text):
                                        targets.append({"type": "url", "source": u, "zip_name": fname, "data": None, "url": u})
                            except Exception:
                                pass
                        elif base_name.lower().endswith(('.txt', '.csv', '.log')):
                            for u in re.findall(r'(https?://[^\s]+)', raw_text):
                                targets.append({"type": "url", "source": u, "zip_name": fname, "data": None, "url": u})
            except Exception as e:
                logging.error(f"Error unpacking zip {fname}: {e}")

        elif kind == "json":
            try:
                with open(local_path, 'r', encoding='utf-8', errors='ignore') as f:
                    raw_text = f.read()
                parsed = json.loads(raw_text)
                if isinstance(parsed, dict) and ('cookies' in parsed or 'origins' in parsed or 'access_token' in parsed):
                    targets.append({"type": "json", "source": fname, "zip_name": fname, "data": parsed, "url": None})
                elif isinstance(parsed, dict):
                    # پشتیبانی از فایل JSON شامل دیکشنری شماره‌ها و توکن‌ها
                    for ph, tok_obj in parsed.items():
                        if isinstance(tok_obj, dict) and (tok_obj.get("access_token") or tok_obj.get("refresh_token")):
                            inj = format_for_injector({
                                "access_token": tok_obj.get("access_token", ""),
                                "refresh_token": tok_obj.get("refresh_token", ""),
                                "UserInfo": {"MobilePhone": clean_digits(str(ph))}
                            })
                            targets.append({"type": "json", "source": f"{ph}.json", "zip_name": fname, "data": inj, "url": None})
            except Exception:
                pass

        elif kind == "txt":
            try:
                with open(local_path, 'r', encoding='utf-8', errors='ignore') as f:
                    raw_text = f.read()
                for u in re.findall(r'(https?://[^\s]+)', raw_text):
                    targets.append({"type": "url", "source": u, "zip_name": fname, "data": None, "url": u})
            except Exception:
                pass

    return targets


# ==========================================
# اجرای عملیات ۱: تبدیل ۱۰۰ تا ۱۰۰۰+ فایل زیپ به لینک دائمی (پس از تایید کاربر)
# ==========================================
async def process_batch_zips_to_links(bot, chat_id: int, batch_items: list):
    total_batches = len(batch_items)
    ts = int(time.time())

    live_msg = await bot.send_message(
        chat_id=chat_id,
        text=f"⏳ <b>عملیات پردازش دسته‌ای {total_batches} بسته ورودی در صف قرار گرفت...</b>\nلطفاً منتظر بمانید.",
        parse_mode='HTML'
    )

    async with zip_queue_lock:
        try:
            await live_msg.edit_text(
                "🔍 <b>در حال استخراج اولیه شماره‌های موجود در دیتابیس برای جلوگیری از ساخت لینک تکراری...</b>",
                parse_mode='HTML'
            )
        except Exception:
            pass

        existing_phones = await get_all_existing_phones_in_db()
        initial_db_count = len(existing_phones)

        proxies_list = await get_all_proxies_from_db()
        api = OkalaAPI(proxies_list=proxies_list)
        loop = asyncio.get_running_loop()
        sem = asyncio.Semaphore(30)
        lock = asyncio.Lock()

        overall_stats = {
            "zips_done": 0,
            "total_zips": total_batches,
            "total_accounts_found": 0,
            "processed_accounts": 0,
            "refreshed": 0,
            "access_only": 0,
            "skipped_duplicate": 0,
            "dead": 0,
            "proxy_error": 0,
            "zip_errors": 0
        }

        healthy_links = []
        detail_logs = []
        last_edit_time = [0.0]
        start_time = time.time()

        async def update_live_progress(current_zip_name: str, current_zip_idx: int, zip_acc_done: int, zip_acc_total: int, force: bool = False):
            now = time.time()
            if not force and (now - last_edit_time[0] < 2.5):
                return
            last_edit_time[0] = now

            elapsed = int(now - start_time)
            mins, secs = divmod(elapsed, 60)
            time_str = f"{mins}:{secs:02d}"

            zip_pct = int((current_zip_idx / max(total_batches, 1)) * 100)
            bar_len = 12
            filled = int(bar_len * zip_pct / 100)
            bar = "▰" * filled + "▱" * (bar_len - filled)

            status_text = (
                f"⚡ <b>پردازش زنده تبدیل دسته‌ای ZIP به لینک دائمی</b>\n"
                f"<code>[{bar}] {zip_pct}%</code> | ⏱ زمان: <code>{time_str}</code>\n\n"
                f"📦 <b>فایل‌های زیپ پردازش‌شده:</b> <code>{current_zip_idx}/{total_batches}</code>\n"
                f"📂 <b>فایل فعلی:</b> <code>{html.escape(current_zip_name[:35])}</code> (<code>{zip_acc_done}/{zip_acc_total}</code>)\n"
                f"👥 <b>کل اکانت‌های بررسی‌شده:</b> <code>{overall_stats['processed_accounts']}</code> از <code>{overall_stats['total_accounts_found']}</code>\n"
                f"────────────────────\n"
                f"🔗 <b>لینک‌های جدید ساخته‌شده:</b> <b><code>{len(healthy_links)}</code></b>\n"
                f"  ├─ ♻️ نوسازی کامل (Refresh+Access): <code>{overall_stats['refreshed']}</code>\n"
                f"  └─ 🟢 سالم با Access فعلی: <code>{overall_stats['access_only']}</code>\n"
                f"⏭ <b>رد شده (تکراری و موجود در دیتابیس):</b> <code>{overall_stats['skipped_duplicate']}</code>\n"
                f"💀 <b>رد شده (توکن باطل/منقضی):</b> <code>{overall_stats['dead']}</code>\n"
                f"⚠️ <b>خطای شبکه/پروکسی:</b> <code>{overall_stats['proxy_error']}</code>"
            )
            try:
                await live_msg.edit_text(status_text, parse_mode='HTML')
            except Exception:
                pass

        for z_idx, b_item in enumerate(batch_items, 1):
            orig_zip_name = b_item.get("file_name", f"Batch_{z_idx}.zip")
            await update_live_progress(orig_zip_name, z_idx - 1, 0, 0, force=(z_idx == 1))

            try:
                targets = await iterate_targets_from_batch_item(bot, b_item)
                json_targets = [t for t in targets if t["type"] == "json" and isinstance(t.get("data"), dict)]

                if not json_targets:
                    async with lock:
                        detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ⚠️ فایل {orig_zip_name} فاقد فایل JSON معتبر بود.\n")
                        overall_stats["zips_done"] = z_idx
                    continue

                zip_total_files = len(json_targets)
                overall_stats["total_accounts_found"] += zip_total_files
                zip_done_files = 0

                await update_live_progress(orig_zip_name, z_idx - 1, 0, zip_total_files)

                async def _zip_acc_worker(acc_idx, target_obj):
                    nonlocal zip_done_files
                    filename = target_obj["source"]
                    data = target_obj["data"]
                    async with sem:
                        try:
                            acc_tok, ref_tok, extracted_phone = extract_tokens_from_json_data(data)
                            phone = extracted_phone or clean_digits(filename.replace('.json', ''))

                            async with lock:
                                if phone and phone in existing_phones:
                                    overall_stats["skipped_duplicate"] += 1
                                    overall_stats["processed_accounts"] += 1
                                    zip_done_files += 1
                                    if len(detail_logs) < 10000:
                                        detail_logs.append(
                                            f"[{time.strftime('%H:%M:%S')}] ⏭ {phone} ({orig_zip_name}) | از قبل در دیتابیس وجود دارد (لینک تکراری ساخته نشد)\n"
                                        )
                                    await update_live_progress(orig_zip_name, z_idx - 1, zip_done_files, zip_total_files)
                                    return
                                if phone:
                                    existing_phones.add(phone)

                            if not acc_tok and not ref_tok:
                                async with lock:
                                    if phone:
                                        existing_phones.discard(phone)
                                    overall_stats["dead"] += 1
                                    overall_stats["processed_accounts"] += 1
                                    zip_done_files += 1
                                    if len(detail_logs) < 10000:
                                        detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ {phone} ({orig_zip_name}/{filename}) | فاقد توکن معتبر\n")
                                    await update_live_progress(orig_zip_name, z_idx - 1, zip_done_files, zip_total_files)
                                return

                            res_type, final_acc, final_ref, st_code, _ = await loop.run_in_executor(
                                executor, api.verify_and_renew_account, acc_tok, ref_tok, acc_idx
                            )

                            if res_type in ["refreshed", "access_only"] and final_acc:
                                await redis_client.hset(f"account:{phone}", mapping={
                                    "access_token": final_acc,
                                    "refresh_token": final_ref or ""
                                })

                                updated_json_data = update_tokens_in_data(data, acc_tok, final_acc, ref_tok, final_ref)
                                updated_content_str = json.dumps(updated_json_data, ensure_ascii=False)

                                link_id = str(uuid.uuid4())[:12]
                                await redis_client.set(f"acc_link:{link_id}", updated_content_str)
                                final_url = f"{WEB_DOMAIN}/acc/{link_id}"
                                await redis_client.set(f"phone_active_link:{phone}", final_url)
                                await register_link_metadata(phone, final_url, source="zip_batch")

                                async with lock:
                                    if res_type == "refreshed":
                                        overall_stats["refreshed"] += 1
                                        if len(detail_logs) < 10000:
                                            detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ✅ {phone} ({orig_zip_name}) | نوسازی موفق و ساخت لینک: {final_url}\n")
                                    else:
                                        overall_stats["access_only"] += 1
                                        if len(detail_logs) < 10000:
                                            detail_logs.append(f"[{time.strftime('%H:%M:%S')}] 🟢 {phone} ({orig_zip_name}) | Access سالم و ساخت لینک: {final_url}\n")
                                    healthy_links.append({"phone": phone, "link": final_url, "zip": orig_zip_name})
                            else:
                                async with lock:
                                    if phone:
                                        existing_phones.discard(phone)
                                    if res_type == "unrecoverable":
                                        overall_stats["dead"] += 1
                                        if len(detail_logs) < 10000:
                                            detail_logs.append(f"[{time.strftime('%H:%M:%S')}] 💀 {phone} ({orig_zip_name}) | توکن باطل (کد: {st_code}) — لینک ساخته نشد\n")
                                    else:
                                        overall_stats["proxy_error"] += 1
                                        if len(detail_logs) < 10000:
                                            detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ⚠️ {phone} ({orig_zip_name}) | خطای شبکه/پروکسی (کد: {st_code})\n")

                            async with lock:
                                overall_stats["processed_accounts"] += 1
                                zip_done_files += 1
                                await update_live_progress(orig_zip_name, z_idx - 1, zip_done_files, zip_total_files)

                        except Exception as e:
                            async with lock:
                                overall_stats["dead"] += 1
                                overall_stats["processed_accounts"] += 1
                                zip_done_files += 1
                                if len(detail_logs) < 10000:
                                    detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ خطا در خواندن {orig_zip_name}/{filename}: {e}\n")
                                await update_live_progress(orig_zip_name, z_idx - 1, zip_done_files, zip_total_files)

                await asyncio.gather(*[_zip_acc_worker(i, t) for i, t in enumerate(json_targets)])
                overall_stats["zips_done"] = z_idx
                await update_live_progress(orig_zip_name, z_idx, zip_total_files, zip_total_files)

            except Exception as e:
                overall_stats["zip_errors"] += 1
                overall_stats["zips_done"] = z_idx
                detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ خطا در باز کردن فایل زیپ {orig_zip_name}: {e}\n")

        await update_live_progress("اتمام تمامی فایل‌ها", total_batches, 0, 0, force=True)
        try:
            await live_msg.delete()
        except Exception:
            pass

        elapsed_total = int(time.time() - start_time)
        mins, secs = divmod(elapsed_total, 60)

        summary_cap = (
            f"✅ <b>عملیات پردازش دسته‌ای فایل‌های ZIP به پایان رسید.</b>\n\n"
            f"📦 <b>تعداد فایل‌های زیپ پردازش‌شده:</b> <code>{total_batches}</code>\n"
            f"👥 <b>کل اکانت‌های داخل زیپ‌ها:</b> <code>{overall_stats['total_accounts_found']}</code>\n"
            f"🔗 <b>مجموع لینک‌های جدید ساخته‌شده:</b> <b><code>{len(healthy_links)}</code></b>\n"
            f"  ├─ ♻️ نوسازی کامل (Refresh+Access): <code>{overall_stats['refreshed']}</code>\n"
            f"  └─ 🟢 سالم با Access فعلی: <code>{overall_stats['access_only']}</code>\n"
            f"⏭ <b>رد شده (تکراری — موجود در دیتابیس):</b> <code>{overall_stats['skipped_duplicate']}</code>\n"
            f"💀 <b>رد شده (توکن باطل/سوخته):</b> <code>{overall_stats['dead']}</code>\n"
            f"⚠️ <b>خطای شبکه/پروکسی:</b> <code>{overall_stats['proxy_error']}</code>\n"
            f"⏱ <b>زمان کل پردازش:</b> <code>{mins} دقیقه و {secs} ثانیه</code>"
        )

        if healthy_links:
            links_out_txt = (
                f"🔗 لیست لینک‌های دائمی جدید استخراج‌شده از {total_batches} فایل زیپ (تعداد: {len(healthy_links)})\n"
                f"شماره‌های تکراری موجود در دیتابیس ({overall_stats['skipped_duplicate']} مورد) نادیده گرفته شدند.\n"
                + "=" * 60 + "\n\n"
            )
            for idx, item in enumerate(healthy_links, 1):
                links_out_txt += f"{idx}. 📱 شماره: {item['phone']} | 📦 [{item['zip']}]\n🔗 {item['link']}\n\n"
            file_out = io.BytesIO(links_out_txt.encode('utf-8'))
            await bot.send_document(
                chat_id=chat_id,
                document=file_out,
                filename=f"Batch_Valid_Zip_Links_{ts}.txt",
                caption=summary_cap,
                parse_mode='HTML'
            )
        else:
            await bot.send_message(
                chat_id=chat_id,
                text=summary_cap + "\n\n⚠️ هیچ لینک جدیدی ساخته نشد (اکانت‌ها یا تکراری بودند یا منقضی).",
                parse_mode='HTML'
            )

        try:
            full_zip_log = (
                f"=== گزارش کامل پردازش دسته‌ای {total_batches} فایل زیپ | {time.strftime('%Y-%m-%d %H:%M:%S')} ===\n"
                f"اکانت‌های اولیه دیتابیس: {initial_db_count} | کل اکانت‌های زیپ: {overall_stats['total_accounts_found']} | "
                f"لینک جدید: {len(healthy_links)} | تکراری رد شده: {overall_stats['skipped_duplicate']} | باطل: {overall_stats['dead']}\n"
                + "=" * 65 + "\n\n"
            )
            full_zip_log += "".join(detail_logs)
            full_zip_log += "\n\n=== لاگ درخواست‌های سرور (HTTP) ===\n"
            full_zip_log += "".join(api.request_logs)
            log_io = io.BytesIO(full_zip_log.encode('utf-8'))
            await bot.send_document(
                chat_id=chat_id,
                document=log_io,
                filename=f"Batch_Zip_Validation_Log_{ts}.txt",
                caption=f"📄 لاگ کامل بررسی {total_batches} فایل زیپ"
            )
        except Exception as e:
            logging.error(f"Error sending batch zip log: {e}")

        await bot.send_message(
            chat_id=chat_id,
            text="🎛 بازگشت به داشبورد مدیریت:",
            reply_markup=get_admin_keyboard()
        )


# ==========================================
# اجرای عملیات ۲، ۳، ۴ و ۵ روی لینک‌ها یا فایل‌های زیپ ارسالی کاربر
# (بررسی همه کدهای تخفیف، ساخت آدرس، بررسی سابقه خرید، حذف آدرس)
# ==========================================
async def process_user_submitted_targets_batch(bot, chat_id: int, mode: str, batch_items: list, addr_config: dict = None, addr_desc: str = ""):
    ts = int(time.time())
    title = BATCH_MODE_TITLES.get(mode, "پردازش دسته‌ای اکانت‌های ارسالی")

    live_msg = await bot.send_message(
        chat_id=chat_id,
        text=f"⏳ <b>{title}</b>\nدر حال استخراج اکانت‌ها از {len(batch_items)} ورودی ارسالی...",
        parse_mode='HTML'
    )

    async with zip_queue_lock:
        all_targets = []
        for b_item in batch_items:
            extracted = await iterate_targets_from_batch_item(bot, b_item)
            all_targets.extend(extracted)

        if not all_targets:
            try:
                await live_msg.edit_text("❌ هیچ لینک یا فایل اکانت معتبری در ورودی‌های ارسالی یافت نشد.")
            except Exception:
                pass
            await bot.send_message(chat_id=chat_id, text="🎛 بازگشت به داشبورد مدیریت:", reply_markup=get_admin_keyboard())
            return

        total_targets = len(all_targets)
        proxies_list = await get_all_proxies_from_db()
        if not proxies_list and mode != 'user_check_token_exp_fast':
            try:
                await live_msg.delete()
            except Exception:
                pass
            await ensure_proxies_available(bot, chat_id)
            return
        api = OkalaAPI(proxies_list=proxies_list)
        loop = asyncio.get_running_loop()
        phone_to_latest_link = await build_phone_to_link_map()
        sem = asyncio.Semaphore(25)
        lock = asyncio.Lock()

        done = 0
        last_edit_time = [0.0]
        start_time = time.time()

        # متغیرهای خروجی مشترک و اختصاصی هر حالت
        batch_start_ts = start_time
        detail_logs = []
        amount_counter = Counter()
        discount_results = []
        disc_status_counter = Counter()
        disc_log_stats = {
            "without_discount": 0,
            "refreshed_ok": 0,
            "refresh_failed": 0,
            "expired_401": 0,
            "api_errors": 0,
            "no_token_or_uuid": 0,
        }
        total_vouchers_found = 0
        multi_discount_accounts = 0

        addr_success_list = []
        addr_stats = {"success": 0, "failed": 0, "expired": 0, "total_deleted": 0}

        orders_with_list = []
        orders_no_list = []
        orders_stats = {"has_orders": 0, "no_orders": 0, "failed": 0, "total_orders": 0}

        profile_updated_list = []
        profile_stats = {"updated": 0, "random_named": 0, "failed": 0, "expired": 0}

        token_exp_results = []
        token_exp_stats = {"acc_valid": 0, "acc_expired_ref_valid": 0, "both_expired": 0, "refreshed_online": 0, "proxy_error": 0}

        temp_out_dir = tempfile.mkdtemp()
        discounted_json_dir = os.path.join(temp_out_dir, "Discounted_Accounts", "accounts")
        updated_addr_json_dir = os.path.join(temp_out_dir, "Address_Updated_Accounts", "accounts")
        updated_prof_json_dir = os.path.join(temp_out_dir, "Profile_Updated_Accounts", "accounts")
        has_discounted_json = False
        has_updated_addr_json = False
        has_updated_prof_json = False

        async def _update_progress(force=False):
            now = time.time()
            if not force and (now - last_edit_time[0] < 2.2):
                return
            last_edit_time[0] = now
            pct = int((done / max(total_targets, 1)) * 100)
            filled = int(12 * pct / 100)
            bar = "▰" * filled + "▱" * (12 - filled)

            if mode == 'user_discount_check':
                body = (
                    f"🎁 اکانت دارای تخفیف: <b>{len(discount_results)}</b> (چندکدی: <b>{multi_discount_accounts}</b>)\n"
                    f"🎟 کل کدهای تخفیف یافت‌شده: <b>{total_vouchers_found}</b>"
                )
            elif mode == 'user_create_address':
                body = (
                    f"🗺 آدرس: <code>{html.escape(addr_desc[:35])}</code>\n"
                    f"✅ ثبت موفق: <b>{addr_stats['success']}</b> | 🔒 منقضی: <b>{addr_stats['expired']}</b> | ❌ خطا: <b>{addr_stats['failed']}</b>"
                )
            elif mode == 'user_post_order_relink':
                body = (
                    f"🔄 دارای خرید جدید (تعویض لینک + سبد جدید): <b>{orders_stats['has_orders']}</b>\n"
                    f"✨ بدون خرید جدید: <b>{orders_stats['no_orders']}</b>\n"
                    f"❌ خطا/منقضی: <b>{orders_stats['failed']}</b>"
                )
            elif mode == 'user_check_orders':
                body = (
                    f"✨ بدون خرید (۰ سفارش): <b>{orders_stats['no_orders']}</b>\n"
                    f"🛍 دارای خرید: <b>{orders_stats['has_orders']}</b> (مجموع سفارش: <b>{orders_stats['total_orders']}</b>)\n"
                    f"❌ خطا/منقضی: <b>{orders_stats['failed']}</b>"
                )
            elif mode == 'user_update_profile':
                body = (
                    f"✅ پروفایل بروزشده: <b>{profile_stats['updated']}</b> (نام تصادفی جدید: <b>{profile_stats['random_named']}</b>)\n"
                    f"🔒 منقضی: <b>{profile_stats['expired']}</b> | ❌ خطا: <b>{profile_stats['failed']}</b>"
                )
            elif mode in ('user_check_token_exp_fast', 'user_check_token_exp_online'):
                body = (
                    f"🟢 دارای Access فعال: <b>{token_exp_stats['acc_valid']}</b>\n"
                    f"🟡 فقط Refresh معتبر: <b>{token_exp_stats['acc_expired_ref_valid']}</b> | 🔴 منقضی کامل: <b>{token_exp_stats['both_expired']}</b>"
                )
            else:
                body = (
                    f"✅ اکانت موفق: <b>{addr_stats['success']}</b>\n"
                    f"🗑 آدرس‌های حذف‌شده: <b>{addr_stats['total_deleted']}</b> | ❌ خطا: <b>{addr_stats['failed']}</b>"
                )

            try:
                await live_msg.edit_text(
                    f"⚡ <b>{title}</b>\n"
                    f"<code>[{bar}] {pct}%</code> — <b>{done}/{total_targets}</b>\n\n"
                    f"{body}",
                    parse_mode='HTML'
                )
            except Exception:
                pass

        async def _worker(idx, target):
            nonlocal done, total_vouchers_found, multi_discount_accounts, has_discounted_json, has_updated_addr_json, has_updated_prof_json
            async with sem:
                try:
                    t_type = target["type"]
                    source_label = target["source"]
                    zip_name = target.get("zip_name", "")
                    data = target.get("data")
                    orig_url = target.get("url")
                    local_lid = None

                    if t_type == "url" and orig_url:
                        data, local_lid = await resolve_account_data_from_url(orig_url, loop)

                    if not isinstance(data, dict):
                        async with lock:
                            done += 1
                            addr_stats["failed"] += 1
                            orders_stats["failed"] += 1
                            detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ {source_label} | دریافت اطلاعات اکانت ناموفق بود.\n")
                            await _update_progress()
                        return

                    acc_tok, ref_tok, extr_phone = extract_tokens_from_json_data(data)
                    phone = extr_phone or clean_digits(os.path.basename(source_label).replace('.json', '')) or f"acc_{idx+1}"
                    proxy_dict = get_proxy_by_index(proxies_list, idx)

                    # برای بررسی انقضای توکن (حالت سریع یا آنلاین)، مستقیماً به بخش مربوطه برویم تا حتی اگر فقط refresh_token دارد بررسی شود
                    if mode in ('user_check_token_exp_fast', 'user_check_token_exp_online'):
                        online_verify = (mode == 'user_check_token_exp_online')
                        old_acc, old_ref = acc_tok, ref_tok
                        info = analyze_token_and_refresh_expiration(acc_tok, ref_tok, int(time.time()))
                        server_ref_note = ""

                        if online_verify:
                            if info["acc_is_valid"] and acc_tok:
                                a_state, _, _ = await loop.run_in_executor(
                                    executor, api.check_access_token_alive, acc_tok, idx
                                )
                                if a_state == "alive":
                                    server_ref_note = " | 🌐 تست سرور: Access فعال ✅"
                                elif a_state == "dead" and ref_tok:
                                    r_state, n_acc, n_ref, _, _ = await loop.run_in_executor(
                                        executor, api.refresh_token_sequential_proxy, ref_tok, idx
                                    )
                                    if r_state == "success" and n_acc:
                                        acc_tok = n_acc
                                        ref_tok = n_ref or ref_tok
                                        data = update_tokens_in_data(data, old_acc, acc_tok, old_ref, ref_tok)
                                        info = analyze_token_and_refresh_expiration(acc_tok, ref_tok, int(time.time()))
                                        server_ref_note = " | 🌐 تست سرور: رفرش‌توکن سالم و نوسازی شد ♻️✅"
                                        async with lock:
                                            token_exp_stats["refreshed_online"] += 1
                                    elif r_state == "unrecoverable":
                                        info["acc_is_valid"] = False
                                        info["ref_est_valid"] = False
                                        server_ref_note = " | 🌐 تست سرور: هر دو توکن باطل ❌"
                                    else:
                                        server_ref_note = " | ⚠️ خطای پروکسی در تست سرور"
                                        async with lock:
                                            token_exp_stats["proxy_error"] += 1
                            elif ref_tok:
                                r_state, n_acc, n_ref, _, _ = await loop.run_in_executor(
                                    executor, api.refresh_token_sequential_proxy, ref_tok, idx
                                )
                                if r_state == "success" and n_acc:
                                    acc_tok = n_acc
                                    ref_tok = n_ref or ref_tok
                                    data = update_tokens_in_data(data, old_acc, acc_tok, old_ref, ref_tok)
                                    info = analyze_token_and_refresh_expiration(acc_tok, ref_tok, int(time.time()))
                                    server_ref_note = " | 🌐 تست سرور: رفرش‌توکن فعال و توکن جدید دریافت شد ♻️✅"
                                    async with lock:
                                        token_exp_stats["refreshed_online"] += 1
                                elif r_state == "unrecoverable":
                                    info["ref_est_valid"] = False
                                    info["ref_status_text"] = "❌ باطل شده در سرور (Unrecoverable)"
                                    server_ref_note = " | 🌐 تست سرور: رفرش‌توکن منقضی/باطل ❌"
                                else:
                                    server_ref_note = " | ⚠️ خطای پروکسی در تست سرور"
                                    async with lock:
                                        token_exp_stats["proxy_error"] += 1

                            if acc_tok and acc_tok != old_acc and phone:
                                await redis_client.hset(f"account:{phone}", mapping={"access_token": acc_tok, "refresh_token": ref_tok or ""})
                                if local_lid:
                                    await redis_client.set(f"acc_link:{local_lid}", json.dumps(data, ensure_ascii=False))

                        link_out = orig_url or phone_to_latest_link.get(phone) or (await redis_client.get(f"phone_active_link:{phone}") if phone else "") or ""

                        async with lock:
                            if info["acc_is_valid"]:
                                token_exp_stats["acc_valid"] += 1
                                cat = "acc_valid"
                            elif info["has_refresh"] and info["ref_est_valid"]:
                                token_exp_stats["acc_expired_ref_valid"] += 1
                                cat = "ref_only"
                            else:
                                token_exp_stats["both_expired"] += 1
                                cat = "dead"

                            token_exp_results.append({
                                "phone": phone,
                                "source": source_label,
                                "link": link_out,
                                "cat": cat,
                                "info": info,
                                "server_note": server_ref_note
                            })
                            detail_logs.append(
                                f"[{time.strftime('%H:%M:%S')}] 📱 {phone} ({source_label}) | Access: {info['acc_status_text']} | Refresh: {info['ref_status_text']}{server_ref_note}\n"
                            )
                            done += 1
                            await _update_progress()
                        return

                    if not acc_tok and ref_tok:
                        st, r_acc, r_ref, _, _ = await loop.run_in_executor(
                            executor, api.refresh_token_sequential_proxy, ref_tok, idx
                        )
                        if st == "success" and r_acc:
                            data = update_tokens_in_data(data, acc_tok, r_acc, ref_tok, r_ref or ref_tok)
                            acc_tok = r_acc
                            ref_tok = r_ref or ref_tok

                    if not acc_tok:
                        async with lock:
                            done += 1
                            addr_stats["expired"] += 1
                            orders_stats["failed"] += 1
                            profile_stats["expired"] += 1
                            detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ {phone} ({source_label}) | فاقد توکن معتبر\n")
                            await _update_progress()
                        return

                    old_acc, old_ref = acc_tok, ref_tok

                    # --- حالت ۱: بررسی تمامی کدهای تخفیف زیپ/لینک ---
                    if mode == 'user_discount_check':
                        uid = get_user_id_from_token(acc_tok)
                        p_ip = mask_proxy(proxy_dict)
                        ref_note = ""
                        if not uid:
                            async with lock:
                                disc_log_stats["no_token_or_uuid"] += 1
                                disc_status_counter["NO_UUID"] += 1
                                detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ⚠️ {phone} ({source_label}) | UUID قابل استخراج نیست | پروکسی: {p_ip}\n")
                        else:
                            status, res = await loop.run_in_executor(
                                executor, api.check_discount_api, acc_tok, uid, proxy_dict, True
                            )
                            if status == 401 and ref_tok:
                                st, n_acc, n_ref, _, _ = await loop.run_in_executor(
                                    executor, api.refresh_token_sequential_proxy, ref_tok, idx
                                )
                                if st == "success" and n_acc:
                                    acc_tok = n_acc
                                    ref_tok = n_ref or ref_tok
                                    data = update_tokens_in_data(data, old_acc, acc_tok, old_ref, ref_tok)
                                    uid = get_user_id_from_token(acc_tok) or uid
                                    status, res = await loop.run_in_executor(
                                        executor, api.check_discount_api, acc_tok, uid, proxy_dict, True
                                    )
                                    ref_note = " | ♻️ رفرش موفق"
                                    async with lock:
                                        disc_log_stats["refreshed_ok"] += 1
                                else:
                                    ref_note = " | ❌ رفرش ناموفق"
                                    async with lock:
                                        disc_log_stats["refresh_failed"] += 1

                            valid_vouchers = extract_all_valid_discounts(res) if (status == 200 and isinstance(res, dict)) else []

                            if acc_tok != old_acc and phone:
                                await redis_client.hset(f"account:{phone}", mapping={"access_token": acc_tok, "refresh_token": ref_tok or ""})
                                if local_lid:
                                    await redis_client.set(f"acc_link:{local_lid}", json.dumps(data, ensure_ascii=False))

                            async with lock:
                                disc_status_counter[str(status)] += 1

                            if valid_vouchers:
                                link_out = orig_url or phone_to_latest_link.get(phone) or await redis_client.get(f"phone_active_link:{phone}")
                                if not link_out:
                                    lid = await generate_unique_link_id(0)
                                    await redis_client.set(f"acc_link:{lid}", json.dumps(data, ensure_ascii=False))
                                    link_out = f"{WEB_DOMAIN}/acc/{lid}"
                                    if phone:
                                        await redis_client.set(f"phone_active_link:{phone}", link_out)

                                max_amt_k = max((v['amount_k'] for v in valid_vouchers), default=0)
                                all_amts_k = [v['amount_k'] for v in valid_vouchers if v['amount_k'] > 0]

                                async with lock:
                                    total_vouchers_found += len(valid_vouchers)
                                    if len(valid_vouchers) >= 2:
                                        multi_discount_accounts += 1
                                    for v in valid_vouchers:
                                        amount_counter[v['label']] += 1

                                    discount_results.append({
                                        "phone": phone,
                                        "source": source_label,
                                        "zip_name": zip_name,
                                        "count": len(valid_vouchers),
                                        "max_amount": max_amt_k,
                                        "all_amounts": all_amts_k,
                                        "vouchers": valid_vouchers,
                                        "link": link_out
                                    })

                                    if t_type == "json":
                                        os.makedirs(discounted_json_dir, exist_ok=True)
                                        has_discounted_json = True
                                        safe_fn = os.path.basename(source_label)
                                        if not safe_fn.lower().endswith('.json'):
                                            safe_fn += '.json'
                                        out_fp = os.path.join(discounted_json_dir, f"{idx+1}_{safe_fn}")
                                        with open(out_fp, 'w', encoding='utf-8') as fw:
                                            json.dump(data, fw, ensure_ascii=False)

                                    summary_v = " + ".join([f"{v['label']}({v['code']})" for v in valid_vouchers])
                                    detail_logs.append(f"[{time.strftime('%H:%M:%S')}] 🎁 {phone} | HTTP {status} | پروکسی: {p_ip}{ref_note} | {len(valid_vouchers)} کد: {summary_v} | {link_out}\n")
                            else:
                                async with lock:
                                    if status == 200:
                                        disc_log_stats["without_discount"] += 1
                                        detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ➖ {phone} | HTTP 200 | پروکسی: {p_ip}{ref_note} | بدون تخفیف\n")
                                    elif status == 401:
                                        disc_log_stats["expired_401"] += 1
                                        detail_logs.append(f"[{time.strftime('%H:%M:%S')}] 🔒 {phone} | HTTP 401 | پروکسی: {p_ip}{ref_note} | توکن منقضی\n")
                                    else:
                                        disc_log_stats["api_errors"] += 1
                                        err_snip = str(res)[:140].replace("\n", " ")
                                        detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ {phone} | HTTP {status} | پروکسی: {p_ip}{ref_note} | خطا: {err_snip}\n")

                    # --- حالت ۲: ساخت آدرس برای لینک/زیپ ارسالی کاربر (بر اساس Main 9) ---
                    elif mode == 'user_create_address':
                        uid = get_numeric_customer_id_from_token(acc_tok, data)
                        status, res = await loop.run_in_executor(
                            executor, api.add_address_api, acc_tok, uid, addr_config, proxy_dict, True
                        )
                        if status == 401 and ref_tok:
                            st, n_acc, n_ref, _, _ = await loop.run_in_executor(
                                executor, api.refresh_token_sequential_proxy, ref_tok, idx
                            )
                            if st == "success" and n_acc:
                                acc_tok = n_acc
                                ref_tok = n_ref or ref_tok
                                data = update_tokens_in_data(data, old_acc, acc_tok, old_ref, ref_tok)
                                uid = get_numeric_customer_id_from_token(acc_tok, data) or uid
                                status, res = await loop.run_in_executor(
                                    executor, api.add_address_api, acc_tok, uid, addr_config, proxy_dict, True
                                )

                        if acc_tok != old_acc and phone:
                            await redis_client.hset(f"account:{phone}", mapping={"access_token": acc_tok, "refresh_token": ref_tok or ""})
                            if local_lid:
                                await redis_client.set(f"acc_link:{local_lid}", json.dumps(data, ensure_ascii=False))

                        link_out = orig_url or phone_to_latest_link.get(phone) or await redis_client.get(f"phone_active_link:{phone}")
                        if not link_out:
                            lid = str(uuid.uuid4())[:12]
                            await redis_client.set(f"acc_link:{lid}", json.dumps(data, ensure_ascii=False))
                            link_out = f"{WEB_DOMAIN}/acc/{lid}"
                            if phone:
                                await redis_client.set(f"phone_active_link:{phone}", link_out)

                        async with lock:
                            if status == 200:
                                addr_stats["success"] += 1
                                addr_success_list.append({"phone": phone, "link": link_out, "source": source_label})
                                detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ✅ {phone} | آدرس با موفقیت ثبت شد: {link_out}\n")
                                if t_type == "json":
                                    os.makedirs(updated_addr_json_dir, exist_ok=True)
                                    has_updated_addr_json = True
                                    safe_fn = os.path.basename(source_label)
                                    if not safe_fn.lower().endswith('.json'):
                                        safe_fn += '.json'
                                    out_fp = os.path.join(updated_addr_json_dir, f"{idx+1}_{safe_fn}")
                                    with open(out_fp, 'w', encoding='utf-8') as fw:
                                        json.dump(data, fw, ensure_ascii=False)
                            elif status == 401:
                                addr_stats["expired"] += 1
                                detail_logs.append(f"[{time.strftime('%H:%M:%S')}] 🔒 {phone} | توکن منقضی شده است.\n")
                            else:
                                addr_stats["failed"] += 1
                                detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ {phone} | خطا در ثبت آدرس ({status}): {str(res)[:180]}\n")

                    # --- حالت ۳-الف: بررسی فوری خرید، ابطال لینک قبلی و ساخت لینک/سبد جدید برای لینک/زیپ ارسالی ---
                    elif mode == 'user_post_order_relink':
                        cust_uid = get_numeric_customer_id_from_token(acc_tok, data)
                        ord_status, ord_res = await loop.run_in_executor(
                            executor, api.get_orders_api, acc_tok, proxy_dict, False, True, cust_uid, data
                        )
                        if ord_status == 401 and ref_tok:
                            st, n_acc, n_ref, _, _ = await loop.run_in_executor(
                                executor, api.refresh_token_sequential_proxy, ref_tok, idx
                            )
                            if st == "success" and n_acc:
                                acc_tok = n_acc
                                ref_tok = n_ref or ref_tok
                                data = update_tokens_in_data(data, old_acc, acc_tok, old_ref, ref_tok)
                                cust_uid = get_numeric_customer_id_from_token(acc_tok, data) or cust_uid
                                ord_status, ord_res = await loop.run_in_executor(
                                    executor, api.get_orders_api, acc_tok, proxy_dict, False, True, cust_uid, data
                                )

                        ord_ok, has_ord, ord_cnt, latest_oid = extract_orders_signature(ord_status, ord_res)
                        raw_snap = await redis_client.get(f"order_snapshot:{phone}") if phone else None
                        prev_cnt = 0
                        prev_oid = ""
                        has_snap = False
                        if raw_snap:
                            try:
                                s_d = json.loads(raw_snap)
                                prev_cnt = int(s_d.get("count", 0))
                                prev_oid = str(s_d.get("latest_order_id") or "")
                                has_snap = True
                            except Exception:
                                pass
                        is_new_ord = (has_ord and ord_cnt > 0) and (
                            (not has_snap) or (ord_cnt > prev_cnt) or (latest_oid and prev_oid and latest_oid != prev_oid)
                        )
                        if not ord_ok:
                            async with lock:
                                orders_stats["failed"] += 1
                                detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ {phone} | خطا در استعلام خرید ({ord_status})\n")
                        elif is_new_ord:
                            old_link = orig_url or phone_to_latest_link.get(phone) or (await redis_client.get(f"phone_active_link:{phone}") if phone else "") or ""
                            old_lid = old_link.split("/acc/")[-1].strip() if (old_link and "/acc/" in old_link) else (local_lid or "")
                            if old_lid:
                                await redis_client.delete(f"acc_link:{old_lid}")
                                await redis_client.delete(f"link_meta:{old_lid}")
                                await redis_client.setex(
                                    f"expired_link:{old_lid}",
                                    30 * 86400,
                                    json.dumps({"phone": phone, "expired_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"), "reason": "order_placed", "order_count": ord_cnt}, ensure_ascii=False)
                                )

                            if ref_tok:
                                st_rot, rot_acc, rot_ref, _, _ = await loop.run_in_executor(
                                    executor, api.refresh_token_sequential_proxy, ref_tok, idx + 1
                                )
                                if st_rot == "success" and rot_acc:
                                    acc_tok = rot_acc
                                    ref_tok = rot_ref or ref_tok
                                    data = update_tokens_in_data(data, old_acc, acc_tok, old_ref, ref_tok)

                            raw_cart_tpl = await redis_client.get("settings:post_order_cart_template")
                            cart_tpl = json.loads(raw_cart_tpl) if raw_cart_tpl else None
                            data = apply_cart_template_to_account_json(data, cart_tpl)

                            new_lid = str(uuid.uuid4())[:12]
                            while new_lid == old_lid:
                                new_lid = str(uuid.uuid4())[:12]

                            await redis_client.set(f"acc_link:{new_lid}", json.dumps(data, ensure_ascii=False))
                            new_url = f"{WEB_DOMAIN}/acc/{new_lid}"
                            if phone:
                                await redis_client.hset(f"account:{phone}", mapping={"access_token": acc_tok, "refresh_token": ref_tok or ""})
                                await redis_client.set(f"phone_active_link:{phone}", new_url)
                                await redis_client.set(f"order_snapshot:{phone}", json.dumps({"count": ord_cnt, "latest_order_id": latest_oid, "updated_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S")}, ensure_ascii=False))
                                await redis_client.set(f"order_rotated_count:{phone}", str(ord_cnt))

                            await register_link_metadata(phone=phone, link=new_url, source="post_order_relink", tg_id=0, tg_name="تعویض فوری پس از خرید", force_new_timestamp=True)

                            async with lock:
                                orders_stats["has_orders"] += 1
                                orders_stats["total_orders"] += ord_cnt
                                orders_with_list.append({"phone": phone, "count": ord_cnt, "old_link": old_link or "نداشت", "link": new_url})
                                detail_logs.append(f"[{time.strftime('%H:%M:%S')}] 🔄 {phone} | دارای {ord_cnt} خرید | لینک قبلی باطل و لینک جدید ساخته شد: {new_url}\n")
                        else:
                            link_out = orig_url or phone_to_latest_link.get(phone) or (await redis_client.get(f"phone_active_link:{phone}") if phone else "") or ""
                            async with lock:
                                orders_stats["no_orders"] += 1
                                orders_no_list.append({"phone": phone, "link": link_out})
                                detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ✨ {phone} | بدون خرید (لینک قبلی بدون تغییر ماند): {link_out}\n")

                    # --- حالت ۳: بررسی سابقه خرید لینک/زیپ ارسالی کاربر ---
                    elif mode == 'user_check_orders':
                        cust_uid = get_numeric_customer_id_from_token(acc_tok, data)
                        ord_status, ord_res = await loop.run_in_executor(
                            executor, api.get_orders_api, acc_tok, proxy_dict, False, True, cust_uid, data
                        )
                        if ord_status == 401 and ref_tok:
                            st, n_acc, n_ref, _, _ = await loop.run_in_executor(
                                executor, api.refresh_token_sequential_proxy, ref_tok, idx
                            )
                            if st == "success" and n_acc:
                                acc_tok = n_acc
                                ref_tok = n_ref or ref_tok
                                data = update_tokens_in_data(data, old_acc, acc_tok, old_ref, ref_tok)
                                cust_uid = get_numeric_customer_id_from_token(acc_tok, data) or cust_uid
                                ord_status, ord_res = await loop.run_in_executor(
                                    executor, api.get_orders_api, acc_tok, proxy_dict, False, True, cust_uid, data
                                )

                        if acc_tok != old_acc and phone:
                            await redis_client.hset(f"account:{phone}", mapping={"access_token": acc_tok, "refresh_token": ref_tok or ""})
                            if local_lid:
                                await redis_client.set(f"acc_link:{local_lid}", json.dumps(data, ensure_ascii=False))

                        link_out = orig_url or phone_to_latest_link.get(phone) or await redis_client.get(f"phone_active_link:{phone}")
                        if not link_out:
                            lid = str(uuid.uuid4())[:12]
                            await redis_client.set(f"acc_link:{lid}", json.dumps(data, ensure_ascii=False))
                            link_out = f"{WEB_DOMAIN}/acc/{lid}"
                            if phone:
                                await redis_client.set(f"phone_active_link:{phone}", link_out)

                        ord_ok, has_ord, ord_cnt = parse_orders_response(ord_status, ord_res)
                        async with lock:
                            if not ord_ok:
                                orders_stats["failed"] += 1
                                detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ {phone} | خطا در استعلام خرید (کد: {ord_status})\n")
                            elif has_ord:
                                orders_stats["has_orders"] += 1
                                orders_stats["total_orders"] += ord_cnt
                                orders_with_list.append({"phone": phone, "count": ord_cnt, "link": link_out})
                                detail_logs.append(f"[{time.strftime('%H:%M:%S')}] 🛍 {phone} | دارای {ord_cnt} سفارش | {link_out}\n")
                            else:
                                orders_stats["no_orders"] += 1
                                orders_no_list.append({"phone": phone, "link": link_out})
                                detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ✨ {phone} | بدون سابقه خرید (۰ سفارش) | {link_out}\n")

                    # --- حالت ۴: حذف آدرس‌های لینک/زیپ ارسالی کاربر ---
                    elif mode == 'user_delete_addresses':
                        uid = get_numeric_customer_id_from_token(acc_tok, data)
                        deleted_cnt = 0
                        ok_flag = True
                        for attempt in range(5):
                            st_a, res_a = await loop.run_in_executor(executor, api.get_addresses_api, acc_tok, proxy_dict, True)
                            if st_a == 401 and ref_tok:
                                st_r, n_acc, n_ref, _, _ = await loop.run_in_executor(executor, api.refresh_token_sequential_proxy, ref_tok, idx)
                                if st_r == "success" and n_acc:
                                    acc_tok = n_acc
                                    ref_tok = n_ref or ref_tok
                                    st_a, res_a = await loop.run_in_executor(executor, api.get_addresses_api, acc_tok, proxy_dict, True)
                                else:
                                    ok_flag = False
                                    break
                            addrs = (res_a.get('data') or {}).get('customerAddressResponseItems') if (st_a == 200 and isinstance(res_a, dict)) else []
                            if not addrs and uid:
                                st_r2, res_r2 = await loop.run_in_executor(executor, api.get_address_react_api, acc_tok, uid, proxy_dict, True)
                                if st_r2 == 200 and isinstance(res_r2, dict) and isinstance(res_r2.get('data'), list):
                                    addrs = res_r2['data']
                            if not addrs:
                                break
                            round_del = 0
                            for ad in addrs:
                                aid = ad.get('id') if isinstance(ad, dict) else None
                                if aid:
                                    d_st, _ = await loop.run_in_executor(executor, api.delete_address_api, acc_tok, aid, proxy_dict, True)
                                    if d_st == 200:
                                        deleted_cnt += 1
                                        round_del += 1
                            if round_del == 0:
                                break

                        async with lock:
                            if ok_flag:
                                addr_stats["success"] += 1
                                addr_stats["total_deleted"] += deleted_cnt
                                detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ✅ {phone} | حذف شد: {deleted_cnt} آدرس\n")
                            else:
                                addr_stats["failed"] += 1
                                detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ {phone} | خطا در حذف آدرس\n")

                    # --- حالت ۵: بروزرسانی پروفایل (نام تصادفی و تاریخ تولد) برای لینک/زیپ ارسالی کاربر ---
                    elif mode == 'user_update_profile':
                        existing_prof = extract_profile_from_json_data(data)
                        payload, name_gen, birth_gen = prepare_profile_update_payload(existing_prof)

                        status, res = await loop.run_in_executor(
                            executor, api.update_customer_profile_api, acc_tok, payload, proxy_dict, True
                        )
                        if status == 401 and ref_tok:
                            st, n_acc, n_ref, _, _ = await loop.run_in_executor(
                                executor, api.refresh_token_sequential_proxy, ref_tok, idx
                            )
                            if st == "success" and n_acc:
                                acc_tok = n_acc
                                ref_tok = n_ref or ref_tok
                                data = update_tokens_in_data(data, old_acc, acc_tok, old_ref, ref_tok)
                                status, res = await loop.run_in_executor(
                                    executor, api.update_customer_profile_api, acc_tok, payload, proxy_dict, True
                                )

                        if status == 200 and isinstance(res, dict) and res.get("success") is not False:
                            resp_data = res.get("data") if isinstance(res.get("data"), dict) else {}
                            f_name = resp_data.get("firstName") or payload["firstName"]
                            l_name = resp_data.get("lastName") or payload["lastName"]
                            b_str = resp_data.get("birthDate") or ""
                            b_ep = resp_data.get("birthDateEpoch") or payload["birthDateEpoch"]
                            g_code = resp_data.get("genderCode") or payload["genderCode"]
                            c_id = resp_data.get("id")

                            data = update_profile_in_json_data(data, f_name, l_name, b_str, b_ep, g_code, c_id)

                            if phone:
                                await redis_client.hset(f"account:{phone}", mapping={"access_token": acc_tok, "refresh_token": ref_tok or ""})

                            if local_lid:
                                await redis_client.set(f"acc_link:{local_lid}", json.dumps(data, ensure_ascii=False))
                                link_out = orig_url
                            else:
                                link_out = orig_url or phone_to_latest_link.get(phone) or (await redis_client.get(f"phone_active_link:{phone}") if phone else None)
                                if link_out and '/acc/' in link_out:
                                    ex_lid = link_out.split('/acc/')[-1].strip()
                                    await redis_client.set(f"acc_link:{ex_lid}", json.dumps(data, ensure_ascii=False))
                                else:
                                    lid = str(uuid.uuid4())[:12]
                                    await redis_client.set(f"acc_link:{lid}", json.dumps(data, ensure_ascii=False))
                                    link_out = f"{WEB_DOMAIN}/acc/{lid}"
                                    if phone:
                                        await redis_client.set(f"phone_active_link:{phone}", link_out)

                            b_readable = b_str.split("T")[0] if "T" in str(b_str) else datetime.fromtimestamp(b_ep).strftime("%Y-%m-%d")
                            async with lock:
                                profile_stats["updated"] += 1
                                if name_gen:
                                    profile_stats["random_named"] += 1
                                profile_updated_list.append({
                                    "phone": phone,
                                    "name": f"{f_name} {l_name}",
                                    "birth": b_readable,
                                    "link": link_out,
                                    "source": source_label
                                })
                                detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ✅ {phone} | نام: {f_name} {l_name} | تولد: {b_readable} | {link_out}\n")
                                if t_type == "json":
                                    os.makedirs(updated_prof_json_dir, exist_ok=True)
                                    has_updated_prof_json = True
                                    safe_fn = os.path.basename(source_label)
                                    if not safe_fn.lower().endswith('.json'):
                                        safe_fn += '.json'
                                    out_fp = os.path.join(updated_prof_json_dir, f"{idx+1}_{safe_fn}")
                                    with open(out_fp, 'w', encoding='utf-8') as fw:
                                        json.dump(data, fw, ensure_ascii=False)
                        elif status == 401:
                            async with lock:
                                profile_stats["expired"] += 1
                                detail_logs.append(f"[{time.strftime('%H:%M:%S')}] 🔒 {phone} | توکن منقضی شده است.\n")
                        else:
                            async with lock:
                                profile_stats["failed"] += 1
                                detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ {phone} | خطا در بروزرسانی پروفایل ({status}): {str(res)[:180]}\n")

                    async with lock:
                        done += 1
                        await _update_progress()

                except Exception as e:
                    async with lock:
                        done += 1
                        addr_stats["failed"] += 1
                        orders_stats["failed"] += 1
                        detail_logs.append(f"[{time.strftime('%H:%M:%S')}] ❌ خطای پردازش اکانت #{idx+1}: {e}\n")
                        await _update_progress()

        await asyncio.gather(*[_worker(i, t) for i, t in enumerate(all_targets)])
        await _update_progress(force=True)

        try:
            await live_msg.delete()
        except Exception:
            pass

        # --- ارسال خروجی‌ها بر اساس حالت ---
        if mode == 'user_discount_check':
            discount_results.sort(key=lambda x: (x['max_amount'], x['count']), reverse=True)
            breakdown_lines = [f"▫️ تخفیف <b>{lbl}</b>: <code>{cnt}</code> کد" for lbl, cnt in amount_counter.most_common()]
            breakdown_str = ("\n📋 <b>تفکیک کل کدهای تخفیف:</b>\n" + "\n".join(breakdown_lines) + "\n") if breakdown_lines else ""

            summary_text = (
                f"🎁 <b>گزارش بررسی تخفیف لینک/زیپ ارسالی:</b>\n\n"
                f"👥 <b>کل اکانت‌های بررسی‌شده:</b> <code>{total_targets}</code>\n"
                f"🎁 <b>اکانت‌های دارای تخفیف:</b> <code>{len(discount_results)}</code>\n"
                f"✨ <b>اکانت‌های دارای ۲ یا چند کد تخفیف همزمان:</b> <code>{multi_discount_accounts}</code>\n"
                f"🎟 <b>مجموع کل کدهای تخفیف یافت‌شده:</b> <code>{total_vouchers_found}</code>\n"
                f"{breakdown_str}"
            )
            await bot.send_message(chat_id=chat_id, text=summary_text, parse_mode='HTML')

            if discount_results:
                rep_lines = [
                    f"🎁 گزارش کامل اکانت‌های دارای تخفیف ({len(discount_results)} اکانت — مجموع {total_vouchers_found} کد فعال)\n"
                    + "=" * 65 + "\n"
                ]
                grouped_by_lbl = {}
                for r in discount_results:
                    amts_s = " + ".join(str(a) for a in r['all_amounts']) if r['all_amounts'] else str(r['max_amount'])
                    rep_lines.append(
                        f"📱 شماره: {r['phone']} | تعداد کد: {r['count']} | بیشترین مبلغ: {r['max_amount']} هزار تومان | مبالغ تخفیف: {amts_s}"
                    )
                    for idx_v, v in enumerate(r['vouchers'], 1):
                        min_s = f" | حداقل خرید: {v['min_order_toman']:,} تومان" if v['min_order_toman'] > 0 else ""
                        rep_lines.append(f"   {idx_v}. 🎁 {v['detail_val']} | کد: {v['code']}{min_s} | انقضا: {v['expiration']}")
                        if r.get('link'):
                            grouped_by_lbl.setdefault(v['label'], []).append(r['link'])
                    rep_lines.append(f"🔗 {r['link']}\n" + "-" * 45 + "\n")

                await bot.send_document(
                    chat_id=chat_id,
                    document=io.BytesIO("\n".join(rep_lines).encode('utf-8')),
                    filename=f"User_Discounts_Full_Report_{ts}.txt",
                    caption=f"🎁 گزارش کامل تمامی کدهای تخفیف ({len(discount_results)} اکانت)"
                )

                if grouped_by_lbl:
                    cat_lines = [f"📂 تفکیک لینک‌های تخفیف بر اساس تمامی کدهای فعال هر اکانت\n" + "=" * 60 + "\n"]
                    for lbl, l_list in grouped_by_lbl.items():
                        unique_l = list(dict.fromkeys(l_list))
                        cat_lines.append(f"🎁 دسته تخفیف {lbl} (تعداد: {len(unique_l)}):\n" + "-" * 40)
                        cat_lines.extend(unique_l)
                        cat_lines.append("\n" + "=" * 60 + "\n")
                    await bot.send_document(
                        chat_id=chat_id,
                        document=io.BytesIO("\n".join(cat_lines).encode('utf-8')),
                        filename=f"User_Categorized_Discounts_{ts}.txt",
                        caption="📂 لینک‌های تفکیک‌شده بر اساس هر کد تخفیف"
                    )

                if has_discounted_json:
                    zip_base = os.path.join(temp_out_dir, "Discounted_Accounts_Output")
                    zip_file_path = await asyncio.to_thread(shutil.make_archive, zip_base, 'zip', os.path.join(temp_out_dir, "Discounted_Accounts"))
                    with open(zip_file_path, 'rb') as zf:
                        await bot.send_document(
                            chat_id=chat_id,
                            document=zf,
                            filename=f"Discounted_Accounts_{ts}.zip",
                            caption=f"📦 فایل ZIP اکانت‌های دارای تخفیف ({len(discount_results)} اکانت)"
                        )

        elif mode == 'user_create_address':
            summary_text = (
                f"✅ <b>عملیات ساخت آدرس برای لینک/زیپ ارسالی پایان یافت.</b>\n\n"
                f"🗺 <b>آدرس ثبت‌شده:</b> <code>{html.escape(addr_desc)}</code>\n"
                f"👥 <b>کل اکانت‌های بررسی‌شده:</b> <code>{total_targets}</code>\n"
                f"🟢 <b>ثبت آدرس موفق:</b> <code>{addr_stats['success']}</code>\n"
                f"🔒 <b>توکن منقضی:</b> <code>{addr_stats['expired']}</code>\n"
                f"🔴 <b>خطا:</b> <code>{addr_stats['failed']}</code>"
            )
            if addr_success_list:
                out_txt = f"📍 لیست اکانت‌هایی که آدرس با موفقیت برای آن‌ها ثبت شد ({len(addr_success_list)} اکانت)\nآدرس: {addr_desc}\n" + "=" * 55 + "\n\n"
                for idx, item in enumerate(addr_success_list, 1):
                    out_txt += f"{idx}. 📱 شماره: {item['phone']}\n🔗 {item['link']}\n\n"
                await bot.send_document(
                    chat_id=chat_id,
                    document=io.BytesIO(out_txt.encode('utf-8')),
                    filename=f"User_Address_Created_Links_{ts}.txt",
                    caption=summary_text,
                    parse_mode='HTML'
                )
            else:
                await bot.send_message(chat_id=chat_id, text=summary_text, parse_mode='HTML')

            if has_updated_addr_json:
                zip_base = os.path.join(temp_out_dir, "Address_Updated_Output")
                zip_file_path = await asyncio.to_thread(shutil.make_archive, zip_base, 'zip', os.path.join(temp_out_dir, "Address_Updated_Accounts"))
                with open(zip_file_path, 'rb') as zf:
                    await bot.send_document(
                        chat_id=chat_id,
                        document=zf,
                        filename=f"Address_Created_Accounts_{ts}.zip",
                        caption=f"📦 فایل ZIP اکانت‌های دارای آدرس جدید ({addr_stats['success']} اکانت)"
                    )

        elif mode == 'user_post_order_relink':
            summary_text = (
                f"✅ <b>نتیجه بررسی فوری خرید، ابطال لینک قبلی و ساخت لینک/سبد جدید:</b>\n\n"
                f"👥 <b>کل اکانت‌های بررسی‌شده:</b> <code>{total_targets}</code>\n"
                f"🔄 <b>دارای خرید (لینک قبلی باطل + سبد و لینک جدید ساخته شد):</b> <code>{orders_stats['has_orders']}</code>\n"
                f"✨ <b>بدون خرید (لینک قبلی فعال ماند):</b> <code>{orders_stats['no_orders']}</code>\n"
                f"❌ <b>خطا یا توکن سوخته:</b> <code>{orders_stats['failed']}</code>"
            )
            await bot.send_message(chat_id=chat_id, text=summary_text, parse_mode='HTML')

            if orders_with_list:
                pure_new = "\n".join([r['link'] for r in orders_with_list if r.get('link')])
                await bot.send_document(
                    chat_id=chat_id,
                    document=io.BytesIO(pure_new.encode('utf-8')),
                    filename=f"Instant_PostOrder_Pure_New_Links_{ts}.txt",
                    caption=f"🔗 فایل خالص لینک‌های جدید جایگزین‌شده ({len(orders_with_list)} لینک — بدون متن و شماره)"
                )
                det_txt = f"🔄 لیست کامل اکانت‌های خریدخورده و لینک‌های جدید جایگزین ({len(orders_with_list)} اکانت)\n" + "=" * 60 + "\n\n"
                for idx, r in enumerate(orders_with_list, 1):
                    det_txt += f"{idx}. 📱 شماره: {r['phone']} | 🛍 تعداد خرید: {r['count']}\n   ❌ لینک باطل‌شده: {r.get('old_link', '-')}\n   ✅ لینک جدید: {r['link']}\n\n"
                await bot.send_document(
                    chat_id=chat_id,
                    document=io.BytesIO(det_txt.encode('utf-8')),
                    filename=f"Instant_PostOrder_Detailed_{ts}.txt",
                    caption=f"📱 جزئیات کامل لینک‌های باطل‌شده و لینک‌های جدید ({len(orders_with_list)} اکانت)"
                )

        elif mode == 'user_check_orders':
            summary_text = (
                f"📊 <b>گزارش بررسی سابقه خرید لینک/زیپ ارسالی:</b>\n\n"
                f"👥 <b>کل اکانت‌های بررسی‌شده:</b> <code>{total_targets}</code>\n"
                f"✨ <b>بدون سابقه خرید (۰ سفارش):</b> <code>{orders_stats['no_orders']}</code>\n"
                f"🛍 <b>دارای سابقه خرید:</b> <code>{orders_stats['has_orders']}</code> (مجموع <code>{orders_stats['total_orders']}</code> سفارش)\n"
                f"❌ <b>خطا یا توکن سوخته:</b> <code>{orders_stats['failed']}</code>"
            )
            await bot.send_message(chat_id=chat_id, text=summary_text, parse_mode='HTML')

            if orders_no_list:
                no_txt = f"✨ لیست اکانت‌های بدون سابقه خرید (تعداد: {len(orders_no_list)})\n" + "=" * 55 + "\n\n"
                for idx, r in enumerate(orders_no_list, 1):
                    no_txt += f"{idx}. 📱 شماره: {r['phone']}\n🔗 {r['link']}\n\n"
                await bot.send_document(
                    chat_id=chat_id,
                    document=io.BytesIO(no_txt.encode('utf-8')),
                    filename=f"User_No_Orders_Links_{ts}.txt",
                    caption=f"✨ اکانت‌های بدون سابقه خرید ({len(orders_no_list)} اکانت)"
                )

            if orders_with_list:
                orders_with_list.sort(key=lambda x: x['count'], reverse=True)
                yes_txt = f"🛍 لیست اکانت‌های دارای سابقه خرید (تعداد: {len(orders_with_list)})\n" + "=" * 55 + "\n\n"
                for idx, r in enumerate(orders_with_list, 1):
                    yes_txt += f"{idx}. 📱 شماره: {r['phone']} | 🛍 تعداد سفارش: {r['count']}\n🔗 {r['link']}\n\n"
                await bot.send_document(
                    chat_id=chat_id,
                    document=io.BytesIO(yes_txt.encode('utf-8')),
                    filename=f"User_Has_Orders_Links_{ts}.txt",
                    caption=f"🛍 اکانت‌های دارای سابقه خرید ({len(orders_with_list)} اکانت)"
                )

        elif mode == 'user_delete_addresses':
            await bot.send_message(
                chat_id=chat_id,
                text=(
                    f"✅ <b>حذف آدرس‌های لینک/زیپ ارسالی به پایان رسید.</b>\n\n"
                    f"👥 کل اکانت‌ها: <code>{total_targets}</code>\n"
                    f"🟢 موفق: <code>{addr_stats['success']}</code>\n"
                    f"🗑 مجموع آدرس‌های حذف‌شده: <code>{addr_stats['total_deleted']}</code>\n"
                    f"🔴 خطا: <code>{addr_stats['failed']}</code>"
                ),
                parse_mode='HTML'
            )

        elif mode == 'user_update_profile':
            summary_text = (
                f"✅ <b>عملیات بروزرسانی پروفایل (نام و تاریخ تولد) به پایان رسید.</b>\n\n"
                f"👥 <b>کل اکانت‌های بررسی‌شده:</b> <code>{total_targets}</code>\n"
                f"🟢 <b>پروفایل بروزشده:</b> <code>{profile_stats['updated']}</code>\n"
                f"🎲 <b>نام و تاریخ تولد تصادفی ثبت‌شده:</b> <code>{profile_stats['random_named']}</code>\n"
                f"🔒 <b>توکن منقضی:</b> <code>{profile_stats['expired']}</code>\n"
                f"🔴 <b>خطا:</b> <code>{profile_stats['failed']}</code>"
            )
            if profile_updated_list:
                out_txt = f"👤 لیست اکانت‌های با پروفایل بروزشده ({len(profile_updated_list)} اکانت)\n" + "=" * 60 + "\n\n"
                for idx, item in enumerate(profile_updated_list, 1):
                    out_txt += f"{idx}. 📱 شماره: {item['phone']} | 👤 نام: {item['name']} | 🎂 تاریخ تولد: {item['birth']}\n🔗 {item['link']}\n\n"
                await bot.send_document(
                    chat_id=chat_id,
                    document=io.BytesIO(out_txt.encode('utf-8')),
                    filename=f"User_Profile_Updated_Links_{ts}.txt",
                    caption=summary_text,
                    parse_mode='HTML'
                )
            else:
                await bot.send_message(chat_id=chat_id, text=summary_text, parse_mode='HTML')

            if has_updated_prof_json:
                zip_base = os.path.join(temp_out_dir, "Profile_Updated_Output")
                zip_file_path = await asyncio.to_thread(shutil.make_archive, zip_base, 'zip', os.path.join(temp_out_dir, "Profile_Updated_Accounts"))
                with open(zip_file_path, 'rb') as zf:
                    await bot.send_document(
                        chat_id=chat_id,
                        document=zf,
                        filename=f"Profile_Updated_Accounts_{ts}.zip",
                        caption=f"📦 فایل ZIP اکانت‌های با پروفایل بروزشده ({profile_stats['updated']} اکانت)"
                    )

        elif mode in ('user_check_token_exp_fast', 'user_check_token_exp_online'):
            online_verify = (mode == 'user_check_token_exp_online')
            mode_label = "🌐 تست آنلاین با سرور + بررسی زمان انقضا" if online_verify else "⚡ بررسی سریع آفلاین (از روی JWT)"
            token_exp_results.sort(key=lambda x: x["info"]["acc_remaining_sec"], reverse=True)

            summary_text = (
                f"⏳ <b>گزارش زمان انقضای توکن و رفرش‌توکن (لینک/زیپ ارسالی):</b>\n"
                f"🔹 <b>حالت بررسی:</b> {mode_label}\n\n"
                f"👥 <b>کل اکانت‌های بررسی‌شده:</b> <code>{total_targets}</code>\n"
                f"🟢 <b>دارای Access Token فعال:</b> <code>{token_exp_stats['acc_valid']}</code>\n"
                f"🟡 <b>Access منقضی ولی دارای Refresh Token معتبر:</b> <code>{token_exp_stats['acc_expired_ref_valid']}</code>\n"
                f"🔴 <b>کاملاً منقضی / فاقد توکن:</b> <code>{token_exp_stats['both_expired']}</code>\n"
            )
            if online_verify:
                summary_text += (
                    f"♻️ <b>نوسازی‌شده با رفرش‌توکن در تست آنلاین:</b> <code>{token_exp_stats['refreshed_online']}</code>\n"
                    f"⚠️ <b>خطای شبکه/پروکسی:</b> <code>{token_exp_stats['proxy_error']}</code>\n"
                )

            rep_lines = [
                f"⏳ گزارش کامل انقضای Access Token و Refresh Token ({total_targets} اکانت ارسالی)",
                f"حالت بررسی: {mode_label} | تاریخ گزارش: {time.strftime('%Y-%m-%d %H:%M:%S')}",
                "=" * 75,
                ""
            ]
            for idx, item in enumerate(token_exp_results, 1):
                inf = item["info"]
                rep_lines.append(f"{idx}. 📱 شماره: {item['phone']} ({item['source']}){item['server_note']}")
                rep_lines.append(f"   🔑 وضعیت Access Token : {inf['acc_status_text']}")
                rep_lines.append(f"   🕒 زمان صدور Access   : {inf['acc_iat_date']} | زمان ورود اولیه (OTP): {inf['auth_date']}")
                rep_lines.append(f"   ♻️ وضعیت Refresh Token: {inf['ref_status_text']}")
                if item.get("link"):
                    rep_lines.append(f"   🔗 لینک: {item['link']}")
                rep_lines.append("-" * 65)

            await bot.send_document(
                chat_id=chat_id,
                document=io.BytesIO("\n".join(rep_lines).encode('utf-8')),
                filename=f"User_Token_Expiration_Report_{ts}.txt",
                caption=summary_text[:1020],
                parse_mode='HTML'
            )

        if mode == 'user_discount_check':
            await send_discount_check_log_report(
                bot=bot,
                chat_id=chat_id,
                source_title="چکر تخفیف فایل/لینک ارسالی",
                total_checked=total_targets,
                with_discount=len(discount_results),
                without_discount=disc_log_stats["without_discount"],
                total_vouchers=total_vouchers_found,
                multi_discount=multi_discount_accounts,
                refreshed_ok=disc_log_stats["refreshed_ok"],
                refresh_failed=disc_log_stats["refresh_failed"],
                expired_401=disc_log_stats["expired_401"],
                api_errors=disc_log_stats["api_errors"],
                no_token_or_uuid=disc_log_stats["no_token_or_uuid"],
                status_counter=disc_status_counter,
                amount_counter=amount_counter,
                proxies_count=len(proxies_list),
                elapsed_sec=time.time() - batch_start_ts,
                detail_logs=detail_logs,
                http_logs=api.request_logs,
                ts=ts,
            )
        else:
            try:
                full_log = f"=== لاگ عملیات {title} | {time.strftime('%Y-%m-%d %H:%M:%S')} ===\n"
                full_log += "".join(detail_logs) + "\n\n=== HTTP Logs ===\n" + "".join(api.request_logs)
                await bot.send_document(
                    chat_id=chat_id,
                    document=io.BytesIO(full_log.encode('utf-8')),
                    filename=f"Batch_Operation_Log_{ts}.txt",
                    caption="📄 لاگ کامل سرور و جزئیات پاسخ‌ها"
                )
            except Exception as e:
                logging.error(f"Error sending batch operation log: {e}")

        shutil.rmtree(temp_out_dir, ignore_errors=True)
        await bot.send_message(chat_id=chat_id, text="🎛 بازگشت به داشبورد مدیریت:", reply_markup=get_admin_keyboard())



def normalize_iran_phone(raw_val: str) -> str:
    """نرمال‌سازی شماره موبایل به فرمت استاندارد 09xxxxxxxxx"""
    if not raw_val:
        return ""
    cleaned = clean_digits(str(raw_val))
    digits_only = re.sub(r'\D+', '', cleaned)
    if not digits_only:
        return ""
    if digits_only.startswith('0098') and len(digits_only) == 14:
        digits_only = '0' + digits_only[4:]
    elif digits_only.startswith('98') and len(digits_only) == 12:
        digits_only = '0' + digits_only[2:]
    elif digits_only.startswith('9') and len(digits_only) == 10:
        digits_only = '0' + digits_only
    return digits_only


def extract_phones_from_text(text: str) -> list:
    """استخراج تمامی شماره‌های موبایل ایران از متن خام و تبدیل به فرمت 09xxxxxxxxx"""
    if not text:
        return []
    cleaned = clean_digits(text)
    found = []
    for m in re.finditer(r'(?<!\d)(?:\+?98|0098|0)?(9\d{9})(?!\d)', cleaned):
        found.append('0' + m.group(1))
    return list(dict.fromkeys(found))


def _extract_phone_from_json_entry(parsed, fallback_name: str = "") -> list:
    """استخراج یک یا چند شماره از فایل JSON اکانت (تکی یا دیکشنری توکن‌ها)"""
    phones = []
    if isinstance(parsed, dict):
        if 'cookies' in parsed or 'origins' in parsed or 'access_token' in parsed:
            _, _, extr_p = extract_tokens_from_json_data(parsed)
            norm = normalize_iran_phone(extr_p) if extr_p else ""
            if norm:
                phones.append(norm)
            else:
                from_name = extract_phones_from_text(fallback_name)
                if from_name:
                    phones.extend(from_name)
                else:
                    stem = normalize_iran_phone(os.path.splitext(os.path.basename(fallback_name))[0])
                    if len(stem) >= 10:
                        phones.append(stem)
        else:
            for k, v in parsed.items():
                if isinstance(v, dict) and (v.get('access_token') or v.get('refresh_token') or v.get('mobilePhone')):
                    norm_k = normalize_iran_phone(v.get('mobilePhone') or k)
                    if norm_k:
                        phones.append(norm_k)
    return list(dict.fromkeys(phones))


async def extract_phones_from_batch_item_for_delete(bot, item: dict, loop) -> tuple:
    """
    استخراج شماره‌های موبایل از هر آیتم صف دسته‌ای (ZIP، JSON، TXT، لینک یا متن شماره)
    مشابه سازوکار چکر تخفیف فایل/لینک.
    خروجی: (phones_with_source: list[tuple[str, str]], invalid_count: int, logs: list[str])
    """
    kind = item.get("kind")
    results = []
    invalid_count = 0
    logs = []

    async def _resolve_url_to_phone(u: str, src_label: str):
        nonlocal invalid_count
        lid = u.split('/acc/')[-1].strip() if '/acc/' in u else None
        if lid:
            raw_meta = await redis_client.get(f"link_meta:{lid}")
            if raw_meta:
                try:
                    m_obj = json.loads(raw_meta)
                    p = normalize_iran_phone(m_obj.get("phone", ""))
                    if p:
                        results.append((p, src_label))
                        return
                except Exception:
                    pass
        data, _ = await resolve_account_data_from_url(u, loop)
        if isinstance(data, dict):
            _, _, extr_p = extract_tokens_from_json_data(data)
            p = normalize_iran_phone(extr_p) if extr_p else ""
            if p:
                results.append((p, src_label))
                return
        invalid_count += 1
        logs.append(f"⚠️ عدم امکان استخراج شماره از لینک: {u[:80]}\n")

    if kind == "phones":
        for p in item.get("phones", []):
            norm = normalize_iran_phone(p)
            if norm:
                results.append((norm, "متن ارسالی"))
        return results, invalid_count, logs

    if kind == "urls":
        for u in item.get("urls", []):
            await _resolve_url_to_phone(u, "لینک مستقیم")
        return results, invalid_count, logs

    file_id = item.get("file_id")
    fname = item.get("file_name", "file")
    if not file_id:
        return results, invalid_count, logs

    with tempfile.TemporaryDirectory() as temp_dir:
        local_path = os.path.join(temp_dir, fname)
        tg_file = await bot.get_file(file_id)
        await tg_file.download_to_drive(local_path)

        if kind == "zip":
            try:
                with zipfile.ZipFile(local_path, 'r') as zf:
                    for info in zf.infolist():
                        if info.is_dir() or '__MACOSX' in info.filename:
                            continue
                        base_name = os.path.basename(info.filename)
                        if not base_name or base_name.startswith('.'):
                            continue
                        raw_bytes = zf.read(info.filename)
                        raw_text = raw_bytes.decode('utf-8', errors='ignore')
                        lower_b = base_name.lower()

                        if lower_b.endswith('.json'):
                            matched_any = False
                            try:
                                parsed = json.loads(raw_text)
                                found_ps = _extract_phone_from_json_entry(parsed, base_name)
                                if found_ps:
                                    for p in found_ps:
                                        results.append((p, f"{fname}/{base_name}"))
                                    matched_any = True
                            except Exception:
                                pass
                            if not matched_any:
                                urls_in = re.findall(r'(https?://[^\s"<>]+)', raw_text)
                                for u in urls_in:
                                    await _resolve_url_to_phone(u, f"{fname}/{base_name}")
                                    matched_any = True
                                if not matched_any:
                                    raw_ps = extract_phones_from_text(base_name) or extract_phones_from_text(raw_text)
                                    if raw_ps:
                                        for p in raw_ps:
                                            results.append((p, f"{fname}/{base_name}"))
                                    else:
                                        invalid_count += 1
                                        logs.append(f"⚠️ شماره‌ای در فایل {fname}/{base_name} یافت نشد.\n")

                        elif lower_b.endswith(('.txt', '.csv', '.log')):
                            urls_in = re.findall(r'(https?://[^\s]+)', raw_text)
                            for u in urls_in:
                                await _resolve_url_to_phone(u, f"{fname}/{base_name}")
                            for p in extract_phones_from_text(raw_text):
                                results.append((p, f"{fname}/{base_name}"))
            except Exception as e:
                invalid_count += 1
                logs.append(f"❌ خطا در باز کردن فایل ZIP ({fname}): {e}\n")

        elif kind == "json":
            try:
                with open(local_path, 'r', encoding='utf-8', errors='ignore') as f:
                    raw_text = f.read()
                parsed = json.loads(raw_text)
                found_ps = _extract_phone_from_json_entry(parsed, fname)
                if found_ps:
                    for p in found_ps:
                        results.append((p, fname))
                else:
                    invalid_count += 1
                    logs.append(f"⚠️ شماره‌ای در فایل JSON ({fname}) یافت نشد.\n")
            except Exception as e:
                invalid_count += 1
                logs.append(f"❌ خطا در خواندن فایل JSON ({fname}): {e}\n")

        elif kind == "txt":
            try:
                with open(local_path, 'r', encoding='utf-8', errors='ignore') as f:
                    raw_text = f.read()
                urls_in = re.findall(r'(https?://[^\s]+)', raw_text)
                for u in urls_in:
                    await _resolve_url_to_phone(u, fname)
                for p in extract_phones_from_text(raw_text):
                    results.append((p, fname))
            except Exception as e:
                invalid_count += 1
                logs.append(f"❌ خطا در خواندن فایل متنی ({fname}): {e}\n")

    return results, invalid_count, logs


async def process_batch_delete_from_db(bot, chat_id: int, batch_items: list):
    """
    دریافت دسته‌ای فایل‌های ZIP/JSON/TXT/لینک/شماره (مشابه چکر تخفیف)
    و حذف کامل شماره‌هایی که در دیتابیس وجود دارند به همراه لینک‌های فعال، متادیتا و سوابق.
    """
    ts = int(time.time())
    start_time = time.time()
    total_batches = len(batch_items)

    live_msg = await bot.send_message(
        chat_id=chat_id,
        text=(
            f"🗑 <b>شروع استخراج شماره‌ها از {total_batches} ورودی ارسالی...</b>\n"
            "⏳ لطفاً منتظر بمانید."
        ),
        parse_mode='HTML'
    )

    async with zip_queue_lock:
        loop = asyncio.get_running_loop()
        extracted_map = {}  # phone -> first_source
        total_raw_entries = 0
        invalid_entries = 0
        detail_logs = []

        for idx_b, b_item in enumerate(batch_items, 1):
            src_name = b_item.get("file_name") or b_item.get("kind", "item")
            try:
                pairs, inv_cnt, item_logs = await extract_phones_from_batch_item_for_delete(bot, b_item, loop)
                total_raw_entries += len(pairs)
                invalid_entries += inv_cnt
                detail_logs.extend(item_logs)
                for p, p_src in pairs:
                    if p and p not in extracted_map:
                        extracted_map[p] = p_src
            except Exception as e:
                invalid_entries += 1
                detail_logs.append(f"❌ خطا در پردازش ورودی {src_name}: {e}\n")

            if idx_b % 5 == 0 or idx_b == total_batches:
                try:
                    await live_msg.edit_text(
                        f"🔍 <b>در حال استخراج شماره‌ها از بسته‌های ارسالی...</b>\n"
                        f"📦 ورودی‌های بررسی‌شده: <code>{idx_b}/{total_batches}</code>\n"
                        f"📱 شماره‌های یکتای استخراج‌شده: <b><code>{len(extracted_map)}</code></b>",
                        parse_mode='HTML'
                    )
                except Exception:
                    pass

        unique_phones = list(extracted_map.keys())
        if not unique_phones:
            try:
                await live_msg.edit_text(
                    "⚠️ <b>هیچ شماره معتبری در فایل‌ها یا ورودی‌های ارسالی یافت نشد.</b>",
                    parse_mode='HTML'
                )
            except Exception:
                pass
            await bot.send_message(chat_id=chat_id, text="🎛 بازگشت به داشبورد مدیریت:", reply_markup=get_admin_keyboard())
            return

        try:
            await live_msg.edit_text(
                f"🗄 <b>در حال ایندکس‌گذاری دیتابیس و حذف شماره‌های منطبق ({len(unique_phones)} شماره یکتا)...</b>",
                parse_mode='HTML'
            )
        except Exception:
            pass

        # ساخت ایندکس سریع از کلیدهای دیتابیس
        acc_map = {}
        for k in await redis_client.keys("account:*"):
            np = normalize_iran_phone(k.replace("account:", ""))
            if np:
                acc_map.setdefault(np, []).append(k)

        active_link_map = {}
        for k in await redis_client.keys("phone_active_link:*"):
            np = normalize_iran_phone(k.replace("phone_active_link:", ""))
            if np:
                active_link_map.setdefault(np, []).append(k)

        meta_lids_map = {}
        meta_keys = await redis_client.keys("link_meta:*")
        for chunk_start in range(0, len(meta_keys), 200):
            chunk = meta_keys[chunk_start:chunk_start + 200]
            vals = await redis_client.mget(chunk)
            for mk, raw_m in zip(chunk, vals):
                if not raw_m:
                    continue
                try:
                    m_obj = json.loads(raw_m)
                    np = normalize_iran_phone(m_obj.get("phone", ""))
                    if np:
                        lid = mk.replace("link_meta:", "").strip()
                        if lid:
                            meta_lids_map.setdefault(np, set()).add(lid)
                except Exception:
                    pass

        user_db_map = {}
        for u_key in await redis_client.keys("user_db:*:phones"):
            parts = u_key.split(":")
            if len(parts) == 3 and parts[1].isdigit():
                uid_str = parts[1]
                members = await redis_client.smembers(u_key)
                for m_p in members:
                    np = normalize_iran_phone(m_p)
                    if np:
                        user_db_map.setdefault(np, set()).add((uid_str, m_p))

        deleted_phones = []
        not_found_phones = []
        deleted_links_count = 0
        total_unique = len(unique_phones)
        last_edit_time = 0.0

        for idx_p, phone in enumerate(unique_phones, 1):
            src_lbl = extracted_map[phone]
            in_acc = phone in acc_map
            in_active = phone in active_link_map
            in_meta = phone in meta_lids_map
            in_user_db = phone in user_db_map

            if in_acc or in_active or in_meta or in_user_db:
                keys_to_delete = set()
                lids_to_delete = set(meta_lids_map.get(phone, set()))

                for ak in acc_map.get(phone, []):
                    keys_to_delete.add(ak)

                for alk in active_link_map.get(phone, []):
                    keys_to_delete.add(alk)
                    active_url = await redis_client.get(alk)
                    if active_url and "/acc/" in active_url:
                        lid = active_url.split("/acc/")[-1].strip()
                        if lid:
                            lids_to_delete.add(lid)

                keys_to_delete.add(f"order_snapshot:{phone}")
                keys_to_delete.add(f"order_rotated_count:{phone}")

                for uid_str, raw_member in user_db_map.get(phone, set()):
                    u_plink_key = f"user_db:{uid_str}:phone_link:{raw_member}"
                    u_acc_key = f"user_db:{uid_str}:account:{raw_member}"
                    u_url = await redis_client.get(u_plink_key)
                    if u_url and "/acc/" in u_url:
                        lid = u_url.split("/acc/")[-1].strip()
                        if lid:
                            lids_to_delete.add(lid)
                    u_acc_data = await redis_client.hgetall(u_acc_key)
                    if u_acc_data.get("link_id"):
                        lids_to_delete.add(u_acc_data["link_id"].strip())

                    keys_to_delete.add(u_plink_key)
                    keys_to_delete.add(u_acc_key)
                    await redis_client.srem(f"user_db:{uid_str}:phones", raw_member)
                    for lid in lids_to_delete:
                        await redis_client.hdel(f"user_db:{uid_str}:links", lid)
                        await redis_client.srem(f"user_db:{uid_str}:link_ids", lid)

                for lid in lids_to_delete:
                    keys_to_delete.add(f"acc_link:{lid}")
                    keys_to_delete.add(f"link_meta:{lid}")
                    keys_to_delete.add(f"expired_link:{lid}")

                if keys_to_delete:
                    await redis_client.delete(*list(keys_to_delete))

                deleted_links_count += len(lids_to_delete)
                deleted_phones.append(phone)
                detail_logs.append(
                    f"[{time.strftime('%H:%M:%S')}] 🗑 حذف شد: {phone} | منبع: {src_lbl} | لینک‌های پاک‌شده: {len(lids_to_delete)}\n"
                )
            else:
                not_found_phones.append(phone)
                detail_logs.append(
                    f"[{time.strftime('%H:%M:%S')}] ➖ در دیتابیس وجود نداشت: {phone} | منبع: {src_lbl}\n"
                )

            now = time.time()
            if (now - last_edit_time >= 2.0) or (idx_p == total_unique):
                last_edit_time = now
                pct = int((idx_p / max(total_unique, 1)) * 100)
                filled = int(12 * pct / 100)
                bar = "▰" * filled + "▱" * (12 - filled)
                try:
                    await live_msg.edit_text(
                        f"🗑 <b>در حال بررسی و حذف شماره‌ها از دیتابیس...</b>\n"
                        f"<code>[{bar}] {pct}%</code> — <b>{idx_p}/{total_unique}</b>\n\n"
                        f"✅ <b>حذف‌شده از دیتابیس:</b> <code>{len(deleted_phones)}</code>\n"
                        f"➖ <b>موجود نبود (رد شد):</b> <code>{len(not_found_phones)}</code>",
                        parse_mode='HTML'
                    )
                except Exception:
                    pass

        try:
            await live_msg.delete()
        except Exception:
            pass

        elapsed_sec = max(0, int(time.time() - start_time))
        mins, secs = divmod(elapsed_sec, 60)
        dur_str = f"{mins} دقیقه و {secs} ثانیه" if mins > 0 else f"{secs} ثانیه"

        summary_text = (
            "🗑 <b>عملیات بررسی و حذف شماره‌های فایل‌های ارسالی از دیتابیس پایان یافت.</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n"
            f"📦 <b>تعداد بسته‌های ارسالی:</b> <code>{total_batches}</code>\n"
            f"📱 <b>کل شماره‌های یکتای استخراج‌شده:</b> <code>{total_unique}</code> (از <code>{total_raw_entries}</code> رکورد)\n"
            f"✅ <b>حذف‌شده از دیتابیس:</b> <b><code>{len(deleted_phones)}</code></b> شماره (<code>{deleted_links_count}</code> لینک مرتبط پاک شد)\n"
            f"➖ <b>در دیتابیس وجود نداشت:</b> <code>{len(not_found_phones)}</code> شماره\n"
            f"⚠️ <b>موارد نامعتبر / فاقد شماره:</b> <code>{invalid_entries}</code>\n"
            f"⏱ <b>مدت اجرا:</b> <code>{dur_str}</code>"
        )
        await bot.send_message(chat_id=chat_id, text=summary_text, parse_mode='HTML')

        if deleted_phones:
            del_txt = "\n".join(deleted_phones)
            await bot.send_document(
                chat_id=chat_id,
                document=io.BytesIO(del_txt.encode('utf-8')),
                filename=f"Deleted_From_DB_Phones_{ts}.txt",
                caption=f"🗑 لیست شماره‌های حذف‌شده از دیتابیس ({len(deleted_phones)} شماره)"
            )

        try:
            full_log = (
                f"=== گزارش حذف دسته‌ای شماره‌ها از دیتابیس | {time.strftime('%Y-%m-%d %H:%M:%S')} ===\n"
                f"کل شماره‌های یکتا: {total_unique} | حذف‌شده: {len(deleted_phones)} | "
                f"موجود نبود: {len(not_found_phones)} | نامعتبر: {invalid_entries}\n"
                + "=" * 65 + "\n\n"
                + "".join(detail_logs)
            )
            await bot.send_document(
                chat_id=chat_id,
                document=io.BytesIO(full_log.encode('utf-8')),
                filename=f"Delete_From_DB_Log_{ts}.txt",
                caption="📄 لاگ کامل عملیات حذف شماره‌ها از دیتابیس"
            )
        except Exception as e:
            logging.error(f"Error sending delete batch log: {e}")

        await bot.send_message(chat_id=chat_id, text="🎛 بازگشت به داشبورد مدیریت:", reply_markup=get_admin_keyboard())


async def trigger_batch_processing(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """آغاز عملیات پس از تایید نهایی کاربر روی فایل‌های زیپ / لینک‌های جمع‌آوری شده"""
    user_id = update.effective_user.id
    if not await is_user_authorized(user_id):
        return

    mode = context.user_data.get('batch_collect_mode')
    queue = list(context.user_data.get('batch_items_queue', []))

    if not mode:
        if update.message:
            await update.message.reply_text("⚠️ شما در حالت جمع‌آوری فایل نیستید.")
        elif update.callback_query:
            await update.callback_query.answer("⚠️ شما در حالت جمع‌آوری فایل نیستید.", show_alert=True)
        return

    if not queue:
        if update.message:
            await update.message.reply_text("⚠️ هنوز هیچ فایل یا لینکی ارسال نکرده‌اید! ابتدا فایل‌ها یا لینک‌ها را بفرستید.")
        elif update.callback_query:
            await update.callback_query.answer("⚠️ هنوز هیچ فایل یا لینکی ارسال نکرده‌اید!", show_alert=True)
        return

    addr_config = context.user_data.get('batch_address_config') or DEFAULT_TEHRAN_ADDRESS.copy()
    addr_desc = context.user_data.get('batch_address_desc') or "آدرس پیش‌فرض تهران"

    # پاکسازی وضعیت جمع‌آوری
    context.user_data['batch_collect_mode'] = None
    context.user_data['admin_state'] = None
    context.user_data['admin_zip_action'] = None
    context.user_data['batch_items_queue'] = []
    status_msg_id = context.user_data.pop('batch_status_msg_id', None)

    if status_msg_id:
        try:
            await context.bot.delete_message(chat_id=user_id, message_id=status_msg_id)
        except Exception:
            pass

    if mode == 'zip_to_link':
        asyncio.create_task(process_batch_zips_to_links(context.bot, user_id, queue))
    elif mode == 'admin_zip_delete_db':
        if not is_admin(user_id):
            await context.bot.send_message(chat_id=user_id, text="⛔️ فقط مدیر سامانه مجاز به اجرای این عملیات است.")
            return
        asyncio.create_task(process_batch_delete_from_db(context.bot, user_id, queue))
    else:
        asyncio.create_task(process_user_submitted_targets_batch(context.bot, user_id, mode, queue, addr_config, addr_desc))


async def handle_zip_upload(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user_id = update.effective_user.id
    if not await is_user_authorized(user_id):
        return

    orig_zip_name = update.message.document.file_name or "file.zip"
    if not orig_zip_name.lower().endswith('.zip'):
        await update.message.reply_text("❌ فایل ارسالی نامعتبر است. لطفاً فایل زیپ (.zip) ارسال کنید.")
        return

    # اگر در هیچ حالتی نبود، به صورت پیش‌فرض وارد حالت جمع‌آوری دسته‌ای تبدیل زیپ به لینک شود (نیازمند تایید کاربر)
    if not context.user_data.get('batch_collect_mode'):
        action = context.user_data.get('admin_zip_action', 'zip_to_link')
        if action == 'zip_discount_check':
            context.user_data['batch_collect_mode'] = 'user_discount_check'
        else:
            context.user_data['batch_collect_mode'] = 'zip_to_link'

    await enqueue_batch_input_message(update, context)


# ==========================================
# مینی‌سرور وب
# ==========================================
async def web_handler_get_account(request):
    link_id = request.match_info.get('link_id', '')
    data = await redis_client.get(f"acc_link:{link_id}")
    if data:
        return web.json_response(json.loads(data))
    exp_info = await redis_client.get(f"expired_link:{link_id}")
    if exp_info:
        return web.json_response(
            {"error": "⛔️ این لینک به دلیل ثبت سفارش (خرید) منقضی شده و لینک جدیدی در سیستم جایگزین آن گردیده است."},
            status=410
        )
    return web.json_response({"error": "لینک نامعتبر است یا منقضی شده است."}, status=404)


def _web_admin_authorized(request):
    password = os.environ.get("WEB_ADMIN_PASSWORD", "").strip()
    if not password:
        return False
    username = os.environ.get("WEB_ADMIN_USER", "admin").strip()
    auth = request.headers.get("Authorization", "")
    if not auth.startswith("Basic "):
        return False
    try:
        raw = base64.b64decode(auth.split(" ", 1)[1]).decode("utf-8")
        supplied_user, supplied_password = raw.split(":", 1)
    except Exception:
        return False
    return (
        hmac.compare_digest(supplied_user, username)
        and hmac.compare_digest(supplied_password, password)
    )


@web.middleware
async def web_admin_middleware(request, handler):
    if request.path == "/acc" or request.path.startswith("/acc/"):
        return await handler(request)
    if not _web_admin_authorized(request):
        if request.headers.get("Accept", "").startswith("application/json"):
            return web.json_response({"error": "احراز هویت مدیر الزامی است."}, status=401)
        return web.Response(
            text="WEB_ADMIN_PASSWORD تنظیم نشده یا اطلاعات ورود معتبر نیست.",
            status=401,
            headers={"WWW-Authenticate": 'Basic realm="Okala Admin Panel"', "Content-Type": "text/plain; charset=utf-8"},
        )
    return await handler(request)


async def web_panel_handler(request):
    users = await get_all_known_user_ids()
    cards = []
    for uid in users:
        if is_admin(uid):
            continue
        prof = await get_user_profile(uid)
        info = await get_user_quota_info(uid)
        status = "مسدود" if info["blocked"] else ("فعال" if info["authorized"] else "در انتظار تایید")
        cards.append({
            "id": uid,
            "name": prof["name"],
            "username": prof["username"],
            "last_seen": prof["last_seen"],
            "status": status,
            "blocked": info["blocked"],
            "authorized": info["authorized"],
            "used": info["used"],
            "limit": info["limit"],
            "links": info["isolated_count"],
        })

    cards.sort(key=lambda item: (item["status"] != "در انتظار تایید", item["status"] != "فعال", item["name"]))
    rows = []
    for item in cards:
        limit_label = "نامحدود" if item["limit"] < 0 else str(item["limit"])
        status_class = "blocked" if item["blocked"] else ("active" if item["authorized"] else "pending")
        username = f'<span class="muted">@{html.escape(item["username"])}</span>' if item["username"] else ""
        rows.append(
            "<tr>"
            f'<td><strong>{html.escape(item["name"])}</strong><br>{username}</td>'
            f'<td><code>{item["id"]}</code></td>'
            f'<td><span class="status {status_class}">{item["status"]}</span></td>'
            f'<td>{item["used"]} / {limit_label}</td>'
            f'<td>{item["links"]}</td>'
            f'<td>{html.escape(item["last_seen"])}</td>'
            '<td class="actions">'
            f'<button onclick="setQuota({item["id"]}, prompt(\'سهمیه جدید (-1 نامحدود، 0 بدون سهمیه):\', \'{item["limit"]}\'))">سهمیه</button>'
            + (f'<button class="danger" onclick="setState({item["id"]}, \'unblock\')">رفع بلاک</button>' if item["blocked"] else f'<button class="danger" onclick="setState({item["id"]}, \'block\')">بلاک</button>')
            + (f'<button onclick="setState({item["id"]}, \'revoke\')">لغو دسترسی</button>' if item["authorized"] else f'<button onclick="setState({item["id"]}, \'authorize\')">تایید</button>')
            + f'<button onclick="runDiscount({item["id"]})">تخفیف‌ها</button>'
            "</td></tr>"
        )

    max_creators = await get_max_link_creators()
    default_quota = await get_default_user_quota()
    authorized_count = await redis_client.scard("authorized_users")
    blocked_count = await redis_client.scard("blocked_users")
    active_count = await redis_client.scard("quota:active_creators")
    discount_logs = await redis_client.lrange("logs:discount_checks", 0, 19)
    discount_rows = []
    for raw in discount_logs:
        try:
            record = json.loads(raw)
            discount_rows.append(
                "<tr>"
                f'<td>{html.escape(record.get("timestamp", "-"))}</td>'
                f'<td>{html.escape(record.get("source_title", "-"))}</td>'
                f'<td>{record.get("total_checked", 0)}</td>'
                f'<td>{record.get("with_discount", 0)}</td>'
                f'<td>{record.get("total_vouchers", 0)}</td>'
                f'<td>{html.escape(record.get("duration", "-"))}</td>'
                "</tr>"
            )
        except Exception:
            continue

    table_rows = "".join(rows) or '<tr><td colspan="7" class="empty">کاربری یافت نشد</td></tr>'
    log_rows = "".join(discount_rows) or '<tr><td colspan="6" class="empty">هنوز بررسی تخفیفی ثبت نشده است</td></tr>'
    default_label = "نامحدود" if default_quota < 0 else str(default_quota)
    html_text = f"""<!doctype html>
<html lang="fa" dir="rtl"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>پنل مدیریت اکالا</title><style>
*{{box-sizing:border-box}}body{{margin:0;background:#0b1020;color:#e8edf7;font-family:Tahoma,sans-serif}}header{{padding:22px 28px;background:#111936;border-bottom:1px solid #263151}}
h1{{margin:0;font-size:22px}}main{{padding:24px;max-width:1500px;margin:auto}}.stats{{display:grid;grid-template-columns:repeat(4,minmax(160px,1fr));gap:12px;margin-bottom:18px}}
.card{{background:#151d35;border:1px solid #29365b;border-radius:14px;padding:16px}}.card b{{display:block;font-size:24px;margin-top:7px;color:#7dd3fc}}
.toolbar{{display:flex;gap:8px;align-items:center;margin:12px 0;flex-wrap:wrap}}input,button{{font-family:inherit}}input{{background:#0b1020;border:1px solid #34446d;color:#fff;border-radius:8px;padding:9px}}
button{{border:0;border-radius:8px;padding:8px 10px;background:#2563eb;color:white;cursor:pointer}}button.danger{{background:#be123c}}
table{{width:100%;border-collapse:collapse;background:#151d35;border-radius:12px;overflow:hidden}}th,td{{padding:11px;border-bottom:1px solid #263151;text-align:right}}th{{color:#a5b4fc;font-size:13px}}.muted{{color:#94a3b8}}
.status{{padding:4px 8px;border-radius:999px;font-size:12px}}.active{{background:#14532d;color:#86efac}}.blocked{{background:#881337;color:#fecdd3}}.pending{{background:#713f12;color:#fde68a}}
.actions{{display:flex;gap:5px;flex-wrap:wrap}}.empty{{text-align:center;color:#94a3b8}}@media(max-width:900px){{.stats{{grid-template-columns:repeat(2,1fr)}}table{{font-size:12px}}}}
</style></head><body><header><h1>🎛 پنل مدیریت اکالا</h1></header><main>
<section class="stats"><div class="card">کاربران فعال<b>{authorized_count}</b></div><div class="card">کاربران مسدود<b>{blocked_count}</b></div><div class="card">سازندگان لینک<b>{active_count}</b></div><div class="card">سقف سازنده<b>{max_creators if max_creators > 0 else "نامحدود"}</b></div></section>
<section class="card"><div class="toolbar"><strong>تنظیمات:</strong><label>سهمیه پیش‌فرض</label><input id="defaultQuota" type="number" value="{default_quota}"><button onclick="setDefaultQuota()">ذخیره</button><label>سقف کل سازندگان</label><input id="maxCreators" type="number" value="{max_creators}"><button onclick="setMaxCreators()">ذخیره</button><input id="search" placeholder="جستجوی نام، آیدی یا یوزرنیم" oninput="filterUsers()"></div></section>
<div style="overflow:auto;margin-top:14px"><table id="users"><thead><tr><th>کاربر</th><th>آیدی</th><th>وضعیت</th><th>مصرف/سهمیه</th><th>لینک‌ها</th><th>آخرین فعالیت</th><th>عملیات</th></tr></thead><tbody>{table_rows}</tbody></table></div>
<h2>📋 بررسی‌های تخفیف اخیر</h2><div style="overflow:auto"><table><thead><tr><th>زمان</th><th>منبع</th><th>کل اکانت</th><th>تخفیف‌دار</th><th>کدها</th><th>مدت</th></tr></thead><tbody>{log_rows}</tbody></table></div>
</main><script>
async function api(path,body={{}}){{const r=await fetch(path,{{method:"POST",headers:{{"Content-Type":"application/json"}},body:JSON.stringify(body)}});const d=await r.json();if(!r.ok)throw new Error(d.error||"خطا");return d}}
async function setState(id,state){{try{{await api('/api/users/'+id+'/state',{{state}});location.reload()}}catch(e){{alert(e.message)}}}}
async function setQuota(id,value){{if(value===null||value==='')return;try{{await api('/api/users/'+id+'/quota',{{limit:Number(value)}});location.reload()}}catch(e){{alert(e.message)}}}}
async function setDefaultQuota(){{try{{await api('/api/settings/default-quota',{{limit:Number(document.getElementById('defaultQuota').value)}});location.reload()}}catch(e){{alert(e.message)}}}}
async function setMaxCreators(){{try{{await api('/api/settings/max-creators',{{limit:Number(document.getElementById('maxCreators').value)}});location.reload()}}catch(e){{alert(e.message)}}}}
async function runDiscount(id){{try{{await api('/api/discount/run',{{user_id:id}});alert('بررسی تخفیف برای کاربر شروع شد')}}catch(e){{alert(e.message)}}}}
function filterUsers(){{const q=document.getElementById('search').value.toLowerCase();document.querySelectorAll('#users tbody tr').forEach(tr=>tr.style.display=tr.textContent.toLowerCase().includes(q)?'':'none')}}
</script></body></html>"""
    return web.Response(text=html_text, content_type="text/html")


async def web_user_state_handler(request):
    uid = int(request.match_info["user_id"])
    body = await request.json()
    state = str(body.get("state", "")).strip()
    if state == "block":
        await set_user_blocked(uid, True)
    elif state == "unblock":
        await set_user_blocked(uid, False)
    elif state == "authorize":
        await redis_client.sadd("authorized_users", str(uid))
        await redis_client.srem("blocked_users", str(uid))
    elif state == "revoke":
        await redis_client.srem("authorized_users", str(uid))
        await redis_client.sadd("blocked_users", str(uid))
    else:
        return web.json_response({"error": "وضعیت نامعتبر است."}, status=400)
    return web.json_response({"ok": True})


async def web_user_quota_handler(request):
    uid = int(request.match_info["user_id"])
    body = await request.json()
    try:
        limit = int(body["limit"])
    except Exception:
        return web.json_response({"error": "سهمیه معتبر نیست."}, status=400)
    await set_user_custom_quota(uid, limit)
    return web.json_response({"ok": True, "limit": max(-1, limit)})


async def web_default_quota_handler(request):
    body = await request.json()
    try:
        limit = int(body["limit"])
    except Exception:
        return web.json_response({"error": "سهمیه معتبر نیست."}, status=400)
    limit = await set_default_user_quota(limit)
    return web.json_response({"ok": True, "limit": limit})


async def web_max_creators_handler(request):
    body = await request.json()
    try:
        limit = int(body["limit"])
    except Exception:
        return web.json_response({"error": "عدد معتبر نیست."}, status=400)
    limit = await set_max_link_creators(limit)
    return web.json_response({"ok": True, "limit": limit})


async def web_discount_run_handler(request):
    bot = request.app["telegram_bot"]
    body = await request.json() if request.can_read_body else {}
    uid = body.get("user_id")
    if uid:
        try:
            uid = int(uid)
        except Exception:
            return web.json_response({"error": "آیدی کاربر معتبر نیست."}, status=400)
        links = await get_user_isolated_links(uid)
        acc_keys = []
        seen = set()
        for record in links:
            phone = clean_digits(str(record.get("phone", "")))
            key = f"account:{phone}"
            if phone and key not in seen and await redis_client.exists(key):
                seen.add(key)
                acc_keys.append(key)
        if not acc_keys:
            return web.json_response({"error": "برای این کاربر حسابی در دیتابیس یافت نشد."}, status=404)
        chat_id = uid
    else:
        acc_keys = await redis_client.keys("account:*")
        if not ADMIN_IDS or ADMIN_IDS[0] == 0:
            return web.json_response({"error": "ADMIN_ID برای ارسال گزارش تنظیم نشده است."}, status=409)
        chat_id = ADMIN_IDS[0]
    if not acc_keys:
        return web.json_response({"error": "دیتابیس حساب خالی است."}, status=404)
    proxies = await get_all_proxies_from_db()
    if not proxies:
        return web.json_response({"error": "پراکسی فعال تنظیم نشده است."}, status=409)
    asyncio.create_task(process_discounts_and_send_report(bot, chat_id, acc_keys))
    return web.json_response({"ok": True, "accounts": len(acc_keys)})


async def start_web_server(bot):
    app = web.Application()
    app["telegram_bot"] = bot
    app.middlewares.append(web_admin_middleware)
    app.router.add_get('/acc/{link_id}', web_handler_get_account)
    app.router.add_get('/', web_panel_handler)
    app.router.add_get('/panel', web_panel_handler)
    app.router.add_post('/api/users/{user_id}/state', web_user_state_handler)
    app.router.add_post('/api/users/{user_id}/quota', web_user_quota_handler)
    app.router.add_post('/api/settings/default-quota', web_default_quota_handler)
    app.router.add_post('/api/settings/max-creators', web_max_creators_handler)
    app.router.add_post('/api/discount/run', web_discount_run_handler)
    runner = web.AppRunner(app)
    await runner.setup()
    port = int(os.environ.get("PORT", 8080))
    site = web.TCPSite(runner, '0.0.0.0', port)
    await site.start()


# ==========================================
# رابط کاربری، صفحه اول، داشبورد منظم ادمین، اتوماسیون پس از خرید و مرکز پیشرفته خروجی لینک‌ها
# ==========================================
def get_main_keyboard(is_admin_user, active_tag_name=None):
    keyboard = [
        [InlineKeyboardButton("🔐 ورود به حساب کاربری و ساخت لینک", callback_data="user_login")],
        [InlineKeyboardButton("📂 لینک‌های اختصاصی من", callback_data="my_isolated_links")],
        [InlineKeyboardButton("🎁 بررسی تخفیف‌های حساب‌های من", callback_data="my_discounts")],
    ]
    if is_admin_user:
        keyboard.append([InlineKeyboardButton("🎛 داشبورد مدیریت و اتوماسیون", callback_data="admin_panel")])
    return InlineKeyboardMarkup(keyboard)


def get_admin_keyboard(active_tag_name=None):
    tag_label = f"🏷 برچسب: {active_tag_name}" if active_tag_name else "🏷 تنظیم برچسب نشست"
    keyboard = [
        # ۰. مدیریت سهمیه ساخت لینک، سقف کل نفرات و مسدودسازی
        [
            InlineKeyboardButton("👥 مدیریت سهمیه، سقف نفرات و مسدودسازی (بلاک)", callback_data="quota_panel")
        ],
        # ۱. اجرای فوری دستی + تنظیمات اتوماسیون پس از خرید (ابطال لینک قبلی + تعریف سبد مجدد + لینک جدید)
        [
            InlineKeyboardButton("⚡ بررسی فوری خرید و ساخت لینک جدید", callback_data="post_order_run_now"),
            InlineKeyboardButton("🤖 تنظیمات اتوماسیون پس از خرید", callback_data="admin_post_order_menu")
        ],
        [
            InlineKeyboardButton("📤 مرکز پیشرفته استخراج و خروجی لینک‌ها (امروز / تاریخ / خالص)", callback_data="admin_export_center")
        ],
        # ۲. بخش وضعیت و مانیتورینگ
        [
            InlineKeyboardButton("📈 آمار و وضعیت سامانه", callback_data="admin_stats"),
            InlineKeyboardButton("🧠 وضعیت حافظه Redis", callback_data="admin_redis_memory")
        ],
        # ۳. بخش نوسازی و نگهداری توکن‌ها (الزام پروکسی)
        [
            InlineKeyboardButton("🔄 نوسازی سراسری توکن‌ها", callback_data="admin_refresh_and_revive"),
            InlineKeyboardButton("⏰ نوسازی خودکار توکن", callback_data="admin_auto_refresh_menu")
        ],
        # ۴. بخش چکر تخفیف (الزام پروکسی)
        [
            InlineKeyboardButton("🎫 چکر تخفیف دیتابیس", callback_data="admin_check_discounts"),
            InlineKeyboardButton("🎟 چکر تخفیف فایل/لینک", callback_data="admin_zip_discount")
        ],
        # ۵. بخش استعلام خرید (الزام پروکسی)
        [
            InlineKeyboardButton("🛒 سابقه خرید دیتابیس", callback_data="admin_orders_db"),
            InlineKeyboardButton("🛍 سابقه خرید فایل/لینک", callback_data="admin_orders_user")
        ],
        # ۶. بخش پروفایل (نام و تاریخ تولد) و بررسی انقضای توکن
        [
            InlineKeyboardButton("👤 پروفایل دیتابیس", callback_data="admin_profile_db"),
            InlineKeyboardButton("👤 پروفایل فایل/لینک", callback_data="admin_profile_user")
        ],
        [
            InlineKeyboardButton("⏳ انقضای توکن دیتابیس", callback_data="admin_token_exp_db"),
            InlineKeyboardButton("⏳ انقضای توکن فایل/لینک", callback_data="admin_token_exp_user")
        ],
        # ۷. بخش اکانت خام و تبدیل زیپ (الزام پروکسی)
        [
            InlineKeyboardButton("✨ غربالگری حساب‌های خام", callback_data="admin_extract_raw"),
            InlineKeyboardButton("📦 تبدیل انبوه ZIP به لینک", callback_data="admin_zip_to_link")
        ],
        # ۸. بخش تفکیک تخفیف و جستجو
        [
            InlineKeyboardButton("🗂 تفکیک فایل گزارش تخفیف", callback_data="admin_split_discount_file"),
            InlineKeyboardButton("🔎 جستجوی سریع شماره/لینک", callback_data="search_links")
        ],
        # ۹. بخش مدیریت برچسب‌ها
        [
            InlineKeyboardButton(tag_label, callback_data="set_tag"),
            InlineKeyboardButton("📁 آرشیو برچسب‌های من", callback_data="my_tags")
        ],
        # ۱۰. بخش پروکسی و گزارش کاربران
        [
            InlineKeyboardButton("🛡 مدیریت پروکسی‌ها", callback_data="admin_set_proxy"),
            InlineKeyboardButton("👥 گزارش کارکرد کاربران", callback_data="admin_users_report")
        ],
        # ۱۱. بخش کنترل ربات و پاکسازی دیتابیس
        [
            InlineKeyboardButton("🗑 حذف شماره‌های ZIP/فایل از دیتابیس", callback_data="admin_zip_delete_db")
        ],
        [
            InlineKeyboardButton("⚡ روشن/خاموش کردن ربات", callback_data="admin_toggle"),
            InlineKeyboardButton("🔥 تخلیه کامل دیتابیس", callback_data="admin_clear")
        ],
        # ۱۲. بازگشت به صفحه اول
        [
            InlineKeyboardButton("🏠 بازگشت به صفحه اصلی", callback_data="main_menu")
        ]
    ]
    return InlineKeyboardMarkup(keyboard)


def get_export_center_keyboard():
    """منوی اختصاصی و پیشرفته استخراج لینک‌ها با پشتیبانی از انواع فیلترهای زمانی و فرمت‌های خالص/کامل"""
    kb = [
        [
            InlineKeyboardButton("📅 لینک‌های امروز (خالص + کامل)", callback_data="exp_today"),
            InlineKeyboardButton("📆 لینک‌های دیروز (خالص + کامل)", callback_data="exp_yesterday")
        ],
        [
            InlineKeyboardButton("🎯 انتخاب تاریخ خاص / بازه زمانی", callback_data="exp_custom_date"),
            InlineKeyboardButton("🗓 لینک‌های ۷ روز اخیر", callback_data="exp_last7days")
        ],
        [
            InlineKeyboardButton("🔄 لینک‌های جدیدِ پس از خرید (با سبد مجدد)", callback_data="exp_post_order_links")
        ],
        [
            InlineKeyboardButton("🔢 آخرین N لینک ساخته‌شده", callback_data="exp_last_n"),
            InlineKeyboardButton("👤 تفکیک بر اساس کاربر سازنده", callback_data="exp_by_user")
        ],
        [
            InlineKeyboardButton("🔗 کل لینک‌ها (فقط لینک خالی بدون متن)", callback_data="exp_all_pure"),
            InlineKeyboardButton("📱 کل لینک‌ها (همراه با شماره و تاریخ)", callback_data="exp_all_detailed")
        ],
        [
            InlineKeyboardButton("📋 کل لینک‌ها (فرمت شماره:لینک)", callback_data="exp_all_pair"),
            InlineKeyboardButton("📊 فایل اکسل / CSV کل لینک‌ها", callback_data="exp_all_csv")
        ],
        [
            InlineKeyboardButton("📞 لیست خالص شماره‌ها (.txt)", callback_data="admin_export"),
            InlineKeyboardButton("🔐 خروجی کامل توکن‌ها (.json)", callback_data="admin_export_tokens")
        ],
        [
            InlineKeyboardButton("🔙 بازگشت به داشبورد مدیریت", callback_data="admin_panel")
        ]
    ]
    return InlineKeyboardMarkup(kb)


async def send_filtered_links_bundle(bot, chat_id: int, records: list, title_fa: str, file_prefix: str):
    ts = int(time.time())
    if not records:
        await bot.send_message(
            chat_id=chat_id,
            text=f"⚠️ <b>هیچ لینکی برای «{html.escape(title_fa)}» یافت نشد.</b>",
            reply_markup=get_export_center_keyboard(),
            parse_mode='HTML'
        )
        return

    count = len(records)
    pure_links_list = [r["link"] for r in records if r.get("link")]
    pure_txt = "\n".join(pure_links_list)

    detailed_lines = [
        f"📂 فهرست لینک‌ها — {title_fa} (تعداد کل: {count})\n"
        f"🕒 زمان استخراج: {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}\n"
        + "=" * 55 + "\n"
    ]
    for idx, r in enumerate(records, 1):
        c_str = f" | 🕒 {r['created_at']}" if r.get("created_at") else ""
        u_str = f" | 👤 {r['tg_name']}" if r.get("tg_name") else ""
        detailed_lines.append(f"{idx}. 📱 شماره: {r.get('phone', 'نامشخص')}{c_str}{u_str}\n🔗 {r['link']}\n")
    detailed_txt = "\n".join(detailed_lines)

    pure_io = io.BytesIO(pure_txt.encode('utf-8'))
    await bot.send_document(
        chat_id=chat_id,
        document=pure_io,
        filename=f"{file_prefix}_Pure_Links_Only_{ts}.txt",
        caption=(
            f"🔗 <b>فایل لینک‌های خالص ({html.escape(title_fa)})</b>\n"
            f"📊 تعداد: <b><code>{count}</code> لینک</b>\n"
            f"✨ <i>بدون شماره تلفن و بدون هیچ‌گونه متن اضافی (هر خط فقط یک لینک)</i>"
        ),
        parse_mode='HTML'
    )

    det_io = io.BytesIO(detailed_txt.encode('utf-8'))
    await bot.send_document(
        chat_id=chat_id,
        document=det_io,
        filename=f"{file_prefix}_With_Phone_Details_{ts}.txt",
        caption=(
            f"📱 <b>فایل کامل لینک‌ها به همراه شماره ({html.escape(title_fa)})</b>\n"
            f"📊 تعداد: <b><code>{count}</code> لینک</b>"
        ),
        parse_mode='HTML'
    )

    if count <= 30:
        inline_copy = "\n".join(pure_links_list)
        await bot.send_message(
            chat_id=chat_id,
            text=(
                f"📋 <b>کپی سریع لینک‌های خالص ({html.escape(title_fa)} — {count} مورد):</b>\n\n"
                f"<pre>{html.escape(inline_copy)}</pre>"
            ),
            parse_mode='HTML',
            disable_web_page_preview=True
        )

    await bot.send_message(
        chat_id=chat_id,
        text="📤 <b>مرکز پیشرفته استخراج و خروجی لینک‌ها:</b>",
        reply_markup=get_export_center_keyboard(),
        parse_mode='HTML'
    )


async def show_post_order_automation_menu(bot, chat_id: int, query=None):
    """نمایش منوی کامل مدیریت اتوماسیون پس از خرید (پشتیبانی از چند بار خرید روی هر خط)"""
    interval_str = await redis_client.get("settings:post_order_auto_interval")
    interval = int(interval_str) if (interval_str and interval_str.lstrip('-').isdigit()) else 0
    last_run = await redis_client.get("settings:last_post_order_run") or "هنوز اجرا نشده"
    first_seen_mode = await redis_client.get("settings:post_order_first_seen_mode") or "rotate"

    if interval <= 0:
        status_str = "خاموش 🔴 (فقط بررسی دستی با زدن دکمه توسط مدیر)"
    elif interval < 3600:
        status_str = f"فعال 🟢 (هر {interval // 60} دقیقه یک‌بار)"
    else:
        status_str = f"فعال 🟢 (هر {interval // 3600} ساعت یک‌بار)"

    first_seen_str = (
        "📌 ابتدا ثبت سابقه فعلی به عنوان مبنا (پیشنهادی برای خطوط چندبار خرید)"
        if first_seen_mode == "baseline_first"
        else "🔄 تعویض لینک در اولین مشاهده خرید"
    )

    raw_tpl = await redis_client.get("settings:post_order_cart_template")
    if raw_tpl:
        try:
            tpl = json.loads(raw_tpl)
            tpl_desc = f"🛒 الگوی سبد اختصاصی فعال (شهر: {tpl.get('city_name', 'تهران')} | کالاها: {tpl.get('items_count', 0)})"
        except Exception:
            tpl_desc = "🛒 الگوی سبد اختصاصی فعال"
    else:
        tpl_desc = "✨ ریست کامل و تعریف سبد خرید خام آماده سفارش (پیش‌فرض)"

    text = (
        "🤖 <b>اتوماسیون هوشمند پس از خرید (پشتیبانی از چند بار خرید روی هر خط)</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        "⚙️ <b>چطور متوجه خرید جدید (خرید ۱، ۲، ۳ و...) می‌شود؟</b>\n"
        "ربات برای هر شماره، <b>آخرین تعداد سفارش و شناسه آخرین سفارش</b> را در حافظه نگه می‌دارد:\n"
        "▫️ اگر خطی ۰ خرید داشته و ۱ خرید بزند (<code>0 ➔ 1</code>)، لینک اول باطل و لینک دوم با سبد جدید ساخته می‌شود.\n"
        "▫️ وقتی با همان خط بار دوم خرید بزنید (<code>1 ➔ 2</code>)، ربات افزایش تعداد خرید را تشخیص داده، لینک دوم را باطل و لینک سوم را با سبد جدید می‌سازد (و به همین ترتیب برای خریدهای ۳، ۴، ۱۰ و...).\n\n"
        f"📡 <b>وضعیت پایش خودکار پس‌زمینه:</b> {status_str}\n"
        f"🕒 <b>آخرین بررسی خودکار:</b> <code>{last_run}</code>\n"
        f"🛍 <b>حالت تعریف مجدد سبد:</b> <code>{html.escape(tpl_desc)}</code>\n"
        f"🧭 <b>رفتار با خطوط جدیدِ دارای سابقه قبلی:</b> <code>{first_seen_str}</code>"
    )

    toggle_fs_label = (
        "🧭 تغییر به: تعویض فوری برای خطوط بدون مبنا"
        if first_seen_mode == "baseline_first"
        else "🧭 تغییر به: ثبت خودکار سابقه قبلی به عنوان مبنا"
    )

    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("⚡ بررسی فوری کل دیتابیس و ساخت لینک جدید (همین لحظه)", callback_data="post_order_run_now")],
        [InlineKeyboardButton("📤 بررسی فوری و ساخت لینک جدید برای لینک/فایل ارسالی", callback_data="post_order_user_batch")],
        [InlineKeyboardButton("📌 ثبت وضعیت فعلی خرید همه خطوط به عنوان مبنا (Baseline)", callback_data="post_order_init_baseline")],
        [InlineKeyboardButton(toggle_fs_label, callback_data="post_order_toggle_first_seen")],
        [
            InlineKeyboardButton("🛒 تنظیم الگوی سبد خرید از روی لینک", callback_data="post_order_set_cart_tpl"),
            InlineKeyboardButton("🧹 بازگشت به سبد خام پیش‌فرض", callback_data="post_order_clear_cart_tpl")
        ],
        [
            InlineKeyboardButton("هر ۱۵ دقیقه ⏱", callback_data="post_order_interval_900"),
            InlineKeyboardButton("هر ۳۰ دقیقه 🕧", callback_data="post_order_interval_1800"),
            InlineKeyboardButton("هر ۱ ساعت 🕐", callback_data="post_order_interval_3600")
        ],
        [
            InlineKeyboardButton("هر ۳ ساعت 🕒", callback_data="post_order_interval_10800"),
            InlineKeyboardButton("🔴 خاموش کردن پایش خودکار (فقط دستی با دکمه)", callback_data="post_order_interval_0")
        ],
        [InlineKeyboardButton("📥 دریافت لینک‌های جدیدِ تولیدشده پس از خرید", callback_data="exp_post_order_links")],
        [InlineKeyboardButton("🔙 بازگشت به داشبورد مدیریت", callback_data="admin_panel")]
    ])

    if query and query.message:
        try:
            await query.edit_message_text(text, reply_markup=kb, parse_mode='HTML')
            return
        except Exception:
            pass
    await bot.send_message(chat_id=chat_id, text=text, reply_markup=kb, parse_mode='HTML')


async def show_main_menu(update: Update, context: ContextTypes.DEFAULT_TYPE) -> int:
    user = update.effective_user
    user_id = user.id
    context.user_data['admin_state'] = None
    context.user_data['batch_collect_mode'] = None
    await save_user_profile(user)

    if await is_user_blocked(user_id):
        blocked_text = (
            "🚫 <b>حساب کاربری شما مسدود شده است</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n"
            f"🆔 شناسه کاربری شما: <code>{user_id}</code>\n"
            "دسترسی شما به این ربات توسط مدیریت مسدود شده است."
        )
        if update.message:
            await update.message.reply_text(blocked_text, parse_mode='HTML')
        elif update.callback_query:
            try:
                await update.callback_query.edit_message_text(blocked_text, parse_mode='HTML')
            except Exception:
                pass
        return ConversationHandler.END

    if not await is_user_authorized(user_id):
        kb = InlineKeyboardMarkup([[InlineKeyboardButton("📩 ثبت درخواست فعال‌سازی حساب", callback_data="request_bot_access")]])
        unauth_text = (
            "🔒 <b>حساب کاربری نیازمند تایید است</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n"
            f"👤 کاربر گرامی، دسترسی شما به این سامانه هنوز فعال نشده است.\n"
            f"🆔 شناسه کاربری شما: <code>{user_id}</code>\n\n"
            "👇 جهت ارسال درخواست تایید به مدیریت، دکمه زیر را لمس نمایید:"
        )
        if update.message:
            await update.message.reply_text(unauth_text, reply_markup=kb, parse_mode='HTML')
        elif update.callback_query:
            try:
                await update.callback_query.edit_message_text(unauth_text, reply_markup=kb, parse_mode='HTML')
            except Exception:
                pass
        return ConversationHandler.END

    admin_status = is_admin(user_id)
    active_tag = context.user_data.get('active_tag_name')
    tag_line = f"\n🏷 <b>برچسب فعال نشست:</b> <code>{html.escape(active_tag)}</code>" if active_tag else ""
    q_info = await get_user_quota_info(user_id)
    if admin_status:
        quota_line = f"\n👑 <b>وضعیت سهمیه:</b> <code>نامحدود (مدیر)</code> | 🗄 <b>لینک‌های شما:</b> <code>{q_info['isolated_count']}</code>"
    else:
        lim_lbl = format_quota_label(q_info["limit"])
        rem_lbl = "نامحدود ♾" if q_info["remaining"] < 0 else f"{q_info['remaining']} لینک"
        quota_line = (
            f"\n📊 <b>سهمیه ساخت لینک شما:</b> <code>{q_info['used']}</code> از <code>{lim_lbl}</code> "
            f"(باقی‌مانده: <code>{rem_lbl}</code>)"
        )
    text = (
        "💎 <b>سامانه هوشمند اتصال و مدیریت حساب</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        "✨ برای ورود به حساب کاربری و دریافت لینک اختصاصی یکتا، روی دکمه زیر کلیک کنید:"
        f"{quota_line}"
        f"{tag_line}"
    )

    if update.message:
        await update.message.reply_text(text, reply_markup=get_main_keyboard(admin_status, active_tag), parse_mode='HTML')
    else:
        try:
            await update.callback_query.edit_message_text(text, reply_markup=get_main_keyboard(admin_status, active_tag), parse_mode='HTML')
        except Exception:
            pass
    return ConversationHandler.END


async def admin_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> int:
    if not is_admin(update.effective_user.id):
        return ConversationHandler.END
    context.user_data['admin_state'] = None
    context.user_data['admin_zip_action'] = None
    context.user_data['batch_collect_mode'] = None
    active_tag = context.user_data.get('active_tag_name')
    await update.message.reply_text(
        "🎛 <b>داشبورد مدیریت پیشرفته سامانه</b>\n━━━━━━━━━━━━━━━━━━━━\nیکی از ابزارهای مدیریتی زیر را انتخاب نمایید:",
        reply_markup=get_admin_keyboard(active_tag),
        parse_mode='HTML'
    )
    return ConversationHandler.END


# ==========================================
# توابع مربوط به برچسب‌گذاری و جستجو
# ==========================================
async def ask_tag_name(update: Update, context: ContextTypes.DEFAULT_TYPE) -> int:
    if not await is_user_authorized(update.effective_user.id):
        await show_main_menu(update, context)
        return ConversationHandler.END
    await update.callback_query.answer()
    context.user_data['admin_state'] = None
    kb = [[InlineKeyboardButton("🔙 انصراف و بازگشت", callback_data="cancel_action")]]
    if context.user_data.get('active_tag_name'):
        kb.insert(0, [InlineKeyboardButton("🧹 حذف برچسب فعال", callback_data="clear_active_tag")])

    text = (
        "🏷 <b>دسته‌بندی و برچسب‌گذاری نشست</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        "لطفاً عنوان دلخواه خود را برای این دسته وارد نمایید (مانند: <code>پارت اول</code> یا <code>سفارش ویژه</code>).\n"
        "لینک‌های تولیدی جدید در این دسته آرشیو خواهند شد."
    )
    await update.callback_query.edit_message_text(text, reply_markup=InlineKeyboardMarkup(kb), parse_mode='HTML')
    return ASK_TAG


async def receive_tag_name(update: Update, context: ContextTypes.DEFAULT_TYPE) -> int:
    tag_name = update.message.text.strip()
    tag_id = uuid.uuid4().hex[:8]
    context.user_data['active_tag_id'] = tag_id
    context.user_data['active_tag_name'] = tag_name
    uid = update.effective_user.id

    await update.message.reply_text(
        f"✅ برچسب <b>«{html.escape(tag_name)}»</b> فعال گردید.\nهم‌اکنون می‌توانید وارد بخش ورود به حساب شوید.",
        parse_mode='HTML',
        reply_markup=get_admin_keyboard(tag_name) if is_admin(uid) else get_main_keyboard(False, tag_name)
    )
    return ConversationHandler.END


async def clear_active_tag_callback(update: Update, context: ContextTypes.DEFAULT_TYPE) -> int:
    context.user_data.pop('active_tag_id', None)
    context.user_data.pop('active_tag_name', None)
    await update.callback_query.answer("برچسب فعال حذف شد 🧹")
    await show_main_menu(update, context)
    return ConversationHandler.END


async def ask_search_query(update: Update, context: ContextTypes.DEFAULT_TYPE) -> int:
    if not await is_user_authorized(update.effective_user.id):
        await show_main_menu(update, context)
        return ConversationHandler.END
    await update.callback_query.answer()
    context.user_data['admin_state'] = None
    kb = InlineKeyboardMarkup([[InlineKeyboardButton("🔙 انصراف و بازگشت", callback_data="cancel_action")]])
    text = (
        "🔎 <b>جستجوی هوشمند لینک و شماره</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        "شماره موبایل کامل یا <b>۴ رقم پایانی</b> مورد نظر را ارسال نمایید.\n"
        "💡 امکان ارسال چندین شماره در خطوط مجزا وجود دارد."
    )
    await update.callback_query.edit_message_text(text, reply_markup=kb, parse_mode='HTML')
    return ASK_SEARCH


async def receive_search_query(update: Update, context: ContextTypes.DEFAULT_TYPE) -> int:
    queries = update.message.text.strip().split('\n')
    queries = [clean_digits(q.strip()) for q in queries if q.strip()]

    msg = await update.message.reply_text("⏳ در حال جستجو در دیتابیس...")
    phone_to_latest_link = await build_phone_to_link_map()

    active_keys = await redis_client.keys("phone_active_link:*")
    for ak in active_keys:
        p = clean_digits(ak.replace("phone_active_link:", ""))
        val = await redis_client.get(ak)
        if p and val:
            phone_to_latest_link[p] = val

    report_text = "🔍 <b>نتایج جستجوی شما:</b>\n\n"
    found_count = 0

    for q in queries:
        found_for_q = False
        for phone, link in phone_to_latest_link.items():
            if q == phone or (len(q) >= 4 and phone.endswith(q)):
                report_text += f"✅ <code>{html.escape(phone)}</code>\n🔗 {html.escape(link)}\n\n"
                found_for_q = True
                found_count += 1
        if not found_for_q:
            report_text += f"❌ <code>{html.escape(q)}</code> ➔ یافت نشد\n\n"

    if len(report_text) > 4000:
        clean_rep = re.sub(r'<[^>]+>', '', report_text)
        file_out = io.BytesIO(clean_rep.encode('utf-8'))
        await context.bot.send_document(chat_id=update.effective_user.id, document=file_out, filename=f"Search_Results_{int(time.time())}.txt", caption=f"✅ جستجو پایان یافت. پیدا شده: {found_count}")
        await msg.delete()
    else:
        await msg.edit_text(report_text, parse_mode='HTML', disable_web_page_preview=True)

    await show_main_menu(update, context)
    return ConversationHandler.END


# ==========================================
# مدیریت دکمه‌های اصلی، درخواست دسترسی و پنل ادمین
# ==========================================
async def core_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    user = query.from_user
    user_id = user.id
    data = query.data
    await save_user_profile(user)

    # ۱. پردازش درخواست دسترسی کاربر
    if data == "request_bot_access":
        if await is_user_blocked(user_id):
            await query.answer("🚫 حساب شما توسط مدیریت مسدود شده است.", show_alert=True)
            return
        if await is_user_authorized(user_id):
            await query.answer("شما از قبل دسترسی دارید ✅", show_alert=True)
            await show_main_menu(update, context)
            return

        already_req = await redis_client.get(f"pending_access_req:{user_id}")
        if already_req:
            await query.answer("⏳ درخواست شما قبلاً ارسال شده و در انتظار تایید مدیر است.", show_alert=True)
            return

        await redis_client.setex(f"pending_access_req:{user_id}", 3600, "1")
        uname = f"@{html.escape(user.username)}" if user.username else "ندارد"
        full_name = html.escape(user.full_name or "بدون نام")

        admin_kb = InlineKeyboardMarkup([
            [
                InlineKeyboardButton("✅ تایید دسترسی", callback_data=f"auth_approve_{user_id}"),
                InlineKeyboardButton("❌ رد درخواست", callback_data=f"auth_reject_{user_id}")
            ]
        ])
        req_text = (
            f"🔔 <b>درخواست جدید برای استفاده از ربات:</b>\n\n"
            f"👤 نام: <b>{full_name}</b>\n"
            f"🆔 آیدی عددی: <code>{user_id}</code>\n"
            f"🔗 یوزرنیم: {uname}\n\n"
            f"آیا اجازه استفاده از ربات را به این کاربر می‌دهید؟"
        )
        for aid in ADMIN_IDS:
            try:
                await context.bot.send_message(chat_id=aid, text=req_text, reply_markup=admin_kb, parse_mode='HTML')
            except Exception as e:
                logging.error(f"Could not send access request to admin {aid}: {e}")

        await query.answer("درخواست شما برای مدیریت ارسال شد ✅", show_alert=True)
        await query.edit_message_text(
            "✅ <b>درخواست دسترسی شما با موفقیت برای مدیر ارسال شد.</b>\n"
            "لطفاً منتظر بمانید؛ به محض تایید مدیر، پیام فعال‌سازی برای شما ارسال خواهد شد.",
            parse_mode='HTML'
        )
        return

    # ۲. تایید یا رد دسترسی توسط ادمین
    if data.startswith("auth_approve_") or data.startswith("auth_reject_"):
        if not is_admin(user_id):
            await query.answer("⛔️ فقط ادمین مجاز است.", show_alert=True)
            return
        target_uid = int(data.split("_")[2])
        await redis_client.delete(f"pending_access_req:{target_uid}")
        safe_orig_text = html.escape(query.message.text or "")

        if data.startswith("auth_approve_"):
            await redis_client.sadd("authorized_users", str(target_uid))
            await redis_client.srem("blocked_users", str(target_uid))
            await query.answer("دسترسی کاربر تایید شد ✅")
            approve_kb = InlineKeyboardMarkup([
                [InlineKeyboardButton("⚙️ تنظیم سهمیه و مدیریت این کاربر", callback_data=f"quota_user_{target_uid}")]
            ])
            await query.edit_message_text(
                safe_orig_text + "\n\n✅ <b>توسط ادمین تایید شد.</b>",
                reply_markup=approve_kb,
                parse_mode='HTML',
            )
            try:
                await context.bot.send_message(
                    chat_id=target_uid,
                    text="🎉 <b>دسترسی شما توسط مدیریت تایید شد!</b>\nهم‌اکنون می‌توانید از امکانات ربات استفاده کنید:",
                    reply_markup=get_main_keyboard(is_admin(target_uid)),
                    parse_mode='HTML'
                )
            except Exception:
                pass
        else:
            await redis_client.srem("authorized_users", str(target_uid))
            await query.answer("درخواست کاربر رد شد ❌")
            await query.edit_message_text(safe_orig_text + "\n\n❌ <b>توسط ادمین رد شد.</b>", parse_mode='HTML')
            try:
                await context.bot.send_message(chat_id=target_uid, text="⛔️ متاسفانه درخواست دسترسی شما به ربات توسط مدیریت رد شد.")
            except Exception:
                pass
        return

    # بررسی مجوز برای سایر دکمه‌ها
    if not await is_user_authorized(user_id):
        await query.answer("⛔️ شما مجوز استفاده از ربات را ندارید.", show_alert=True)
        await show_main_menu(update, context)
        return

    if data == "main_menu":
        await query.answer()
        context.user_data['admin_state'] = None
        context.user_data['batch_collect_mode'] = None
        await show_main_menu(update, context)
        return

    if data == "my_discounts":
        await query.answer()
        user_links = await get_user_isolated_links(user_id)
        acc_keys = []
        seen_phones = set()
        for record in user_links:
            phone = clean_digits(str(record.get("phone", "")))
            key = f"account:{phone}"
            if phone and phone not in seen_phones and await redis_client.exists(key):
                seen_phones.add(phone)
                acc_keys.append(key)
        if not acc_keys:
            await query.edit_message_text(
                "🎁 <b>بررسی تخفیف</b>\n━━━━━━━━━━━━━━━━━━━━\n"
                "برای حساب‌های اختصاصی شما اکانتی در دیتابیس یافت نشد.",
                reply_markup=get_main_keyboard(is_admin(user_id), context.user_data.get('active_tag_name')),
                parse_mode='HTML',
            )
            return
        if not await ensure_proxies_available(context.bot, user_id, query):
            return
        await query.edit_message_text(
            f"⚡ بررسی تخفیف‌های <b>{len(acc_keys)}</b> حساب اختصاصی شما شروع شد.",
            reply_markup=get_main_keyboard(is_admin(user_id), context.user_data.get('active_tag_name')),
            parse_mode='HTML',
        )
        asyncio.create_task(process_discounts_and_send_report(context.bot, user_id, acc_keys))
        return

    if data == "my_isolated_links":
        await query.answer()
        user_links = await get_user_isolated_links(user_id)
        q_info = await get_user_quota_info(user_id)
        if not user_links:
            await query.edit_message_text(
                "📂 <b>لینک‌های اختصاصی شما</b>\n"
                "━━━━━━━━━━━━━━━━━━━━\n"
                "شما هنوز هیچ لینکی در دیتابیس اختصاصی خود ثبت نکرده‌اید.",
                reply_markup=get_main_keyboard(is_admin(user_id), context.user_data.get('active_tag_name')),
                parse_mode='HTML',
            )
            return

        lim_lbl = "نامحدود ♾" if is_admin(user_id) else format_quota_label(q_info["limit"])
        lines = [
            f"📂 لیست لینک‌های اختصاصی کاربر {user_id} (تعداد: {len(user_links)} لینک یکتا)",
            f"سهمیه مصرف‌شده: {q_info['used']} / {lim_lbl}",
            "=" * 55,
            "",
        ]
        for idx_l, rec in enumerate(user_links, 1):
            lines.append(f"{idx_l}. 📱 شماره: {rec.get('phone', 'نامشخص')} | 🕒 {rec.get('created_at', '-')}")
            lines.append(f"🔗 {rec.get('link', '')}")
            lines.append("-" * 40)

        pure_links = "\n".join([r["link"] for r in user_links if r.get("link")])
        ts_now = int(time.time())
        await context.bot.send_document(
            chat_id=user_id,
            document=io.BytesIO(pure_links.encode('utf-8')),
            filename=f"My_Unique_Links_{user_id}_{ts_now}.txt",
            caption=f"🔗 <b>فایل خالص لینک‌های اختصاصی شما</b> (<code>{len(user_links)}</code> لینک یکتا)",
            parse_mode='HTML',
        )
        await context.bot.send_document(
            chat_id=user_id,
            document=io.BytesIO("\n".join(lines).encode('utf-8')),
            filename=f"My_Links_Detailed_{user_id}_{ts_now}.txt",
            caption=f"📱 <b>فایل کامل لینک‌های اختصاصی شما همراه با شماره و تاریخ</b>",
            parse_mode='HTML',
        )
        await context.bot.send_message(
            chat_id=user_id,
            text="✅ فایل لینک‌های اختصاصی شما (کاملاً مجزا از سایر کاربران) ارسال شد.",
            reply_markup=get_main_keyboard(is_admin(user_id), context.user_data.get('active_tag_name')),
        )
        return

    if data == "finish_link_creation":
        await query.answer("در حال آماده‌سازی لینک‌های شما... ⏳")
        session_links = context.user_data.get('session_links', [])
        active_tag_name = context.user_data.get('active_tag_name')
        active_tag_id = context.user_data.get('active_tag_id')

        if not session_links:
            await query.edit_message_text("⚠️ هیچ لینکی در این نوبت ساخته نشده است.", reply_markup=get_main_keyboard(is_admin(user_id), active_tag_name))
            return

        report_text = f"🎉 <b>لینک‌های دائمی تولید شده شما (تعداد: {len(session_links)}):</b>\n"

        if active_tag_name and active_tag_id:
            report_text += f"🏷 <b>ذخیره شده در برچسب:</b> {html.escape(active_tag_name)}\n\n"
            tag_meta_key = f"user_tag_meta:{user_id}:{active_tag_id}"
            await redis_client.set(tag_meta_key, active_tag_name)
            await redis_client.sadd(f"user_tags_set:{user_id}", active_tag_id)

            tag_links_key = f"user_tag_links:{active_tag_id}"
            for item in session_links:
                await redis_client.rpush(tag_links_key, json.dumps(item, ensure_ascii=False))
        else:
            report_text += "\n"

        for idx, item in enumerate(session_links, 1):
            report_text += f"{idx}. 📱 <b>شماره:</b> <code>{item['phone']}</code>\n🔗 {item['link']}\n\n"

        context.user_data['session_links'] = []

        if len(report_text) > 4000:
            clean_rep = re.sub(r'<[^>]+>', '', report_text)
            file_out = io.BytesIO(clean_rep.encode('utf-8'))
            await context.bot.send_document(chat_id=user_id, document=file_out, filename=f"My_Links_{int(time.time())}.txt", caption="✅ لینک‌های دائمی ساخته شده شما")
            await query.message.delete()
            await context.bot.send_message(chat_id=user_id, text="بازگشت به منوی اصلی:", reply_markup=get_main_keyboard(is_admin(user_id), active_tag_name))
        else:
            await query.edit_message_text(report_text, disable_web_page_preview=True, parse_mode='HTML')
            await context.bot.send_message(chat_id=user_id, text="بازگشت به منوی اصلی:", reply_markup=get_main_keyboard(is_admin(user_id), active_tag_name))
        return

    if data == "my_tags":
        await query.answer()
        tag_ids = await redis_client.smembers(f"user_tags_set:{user_id}")
        active_tag_name = context.user_data.get('active_tag_name')

        if not tag_ids:
            await query.edit_message_text("⚠️ شما هنوز هیچ برچسبی ایجاد نکرده‌اید.", reply_markup=get_main_keyboard(is_admin(user_id), active_tag_name))
            return

        kb = []
        for tid in list(tag_ids)[:40]:
            t_name = await redis_client.get(f"user_tag_meta:{user_id}:{tid}")
            if t_name:
                kb.append([InlineKeyboardButton(f"🏷 {t_name}", callback_data=f"show_tag_{tid}")])

        kb.append([InlineKeyboardButton("🏠 بازگشت به صفحه اصلی", callback_data="main_menu")])
        await query.edit_message_text("📂 <b>برچسب‌های ذخیره‌شده شما:</b>\nبرای مشاهده و دریافت لینک‌ها روی برچسب مورد نظر کلیک کنید:", reply_markup=InlineKeyboardMarkup(kb), parse_mode='HTML')
        return

    if data.startswith("show_tag_"):
        await query.answer()
        tid = data.split("show_tag_")[1]
        t_name = await redis_client.get(f"user_tag_meta:{user_id}:{tid}") or "نامشخص"
        raw_links = await redis_client.lrange(f"user_tag_links:{tid}", 0, -1)

        if not raw_links:
            await query.edit_message_text("⚠️ این برچسب خالی است.", reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 بازگشت", callback_data="my_tags")]]))
            return

        report_text = f"📂 <b>لینک‌های برچسب «{html.escape(t_name)}» (تعداد: {len(raw_links)}):</b>\n\n"
        for idx, l in enumerate(raw_links, 1):
            try:
                ld = json.loads(l)
                report_text += f"{idx}. 📱 <code>{ld['phone']}</code>\n🔗 {ld['link']}\n\n"
            except Exception:
                pass

        if len(report_text) > 4000:
            clean_rep = re.sub(r'<[^>]+>', '', report_text)
            file_out = io.BytesIO(clean_rep.encode('utf-8'))
            await context.bot.send_document(chat_id=user_id, document=file_out, filename=f"Tag_{t_name}.txt", caption=f"📂 تمامی لینک‌های مربوط به برچسب: {t_name}")
            await context.bot.send_message(chat_id=user_id, text="بازگشت به لیست برچسب‌ها:", reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 بازگشت", callback_data="my_tags")]]))
        else:
            await query.edit_message_text(report_text, disable_web_page_preview=True, parse_mode='HTML', reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 بازگشت", callback_data="my_tags")]]))
        return

    # === دکمه‌های کنترل صف دسته‌ای (Batch Collector) برای کاربران مجاز و ادمین ===
    if data in ["batch_confirm_start", "admin_start_zip_batch"]:
        await query.answer("🚀 عملیات آغاز شد!")
        await trigger_batch_processing(update, context)
        return

    if data in ["batch_clear_queue", "admin_clear_zip_batch"]:
        await query.answer("لیست فایل‌ها پاک شد 🗑")
        context.user_data['batch_items_queue'] = []
        mode = context.user_data.get('batch_collect_mode', 'zip_to_link')
        await query.edit_message_text(
            text=get_batch_collector_status_text(mode, context.user_data),
            reply_markup=get_batch_collector_keyboard(mode, 0, 0, 0),
            parse_mode='HTML'
        )
        return

    if data in ["batch_cancel_collect", "admin_cancel_zip_batch"]:
        await query.answer("عملیات لغو شد ❌")
        context.user_data['batch_collect_mode'] = None
        context.user_data['admin_state'] = None
        context.user_data['admin_zip_action'] = None
        context.user_data['batch_items_queue'] = []
        context.user_data.pop('batch_status_msg_id', None)
        if is_admin(user_id):
            await query.edit_message_text("🎛 <b>داشبورد مدیریت پیشرفته سامانه:</b>", reply_markup=get_admin_keyboard(), parse_mode='HTML')
        else:
            await show_main_menu(update, context)
        return

    # === دکمه‌های مشترک کاربر مجاز و ادمین (ساخت آدرس لینک/زیپ، سابقه خرید لینک/زیپ، تبدیل زیپ به لینک، تخفیف زیپ) ===
    if data == "admin_zip_to_link":
        if not await ensure_proxies_available(context.bot, user_id, query):
            return
        await query.answer()
        context.user_data['batch_collect_mode'] = 'zip_to_link'
        context.user_data['admin_state'] = None
        context.user_data['batch_items_queue'] = []
        status_msg = await query.edit_message_text(
            text=get_batch_collector_status_text('zip_to_link', context.user_data),
            reply_markup=get_batch_collector_keyboard('zip_to_link', 0, 0, 0),
            parse_mode='HTML'
        )
        context.user_data['batch_status_msg_id'] = status_msg.message_id
        return

    if data == "admin_zip_discount":
        if not await ensure_proxies_available(context.bot, user_id, query):
            return
        await query.answer()
        context.user_data['batch_collect_mode'] = 'user_discount_check'
        context.user_data['admin_state'] = None
        context.user_data['batch_items_queue'] = []
        status_msg = await query.edit_message_text(
            text=get_batch_collector_status_text('user_discount_check', context.user_data),
            reply_markup=get_batch_collector_keyboard('user_discount_check', 0, 0, 0),
            parse_mode='HTML'
        )
        context.user_data['batch_status_msg_id'] = status_msg.message_id
        return

    if data == "admin_orders_user":
        if not await ensure_proxies_available(context.bot, user_id, query):
            return
        await query.answer()
        context.user_data['batch_collect_mode'] = 'user_check_orders'
        context.user_data['admin_state'] = None
        context.user_data['batch_items_queue'] = []
        status_msg = await query.edit_message_text(
            text=get_batch_collector_status_text('user_check_orders', context.user_data),
            reply_markup=get_batch_collector_keyboard('user_check_orders', 0, 0, 0),
            parse_mode='HTML'
        )
        context.user_data['batch_status_msg_id'] = status_msg.message_id
        return

    if data == "admin_profile_user":
        if not await ensure_proxies_available(context.bot, user_id, query):
            return
        await query.answer()
        context.user_data['batch_collect_mode'] = 'user_update_profile'
        context.user_data['admin_state'] = None
        context.user_data['batch_items_queue'] = []
        status_msg = await query.edit_message_text(
            text=get_batch_collector_status_text('user_update_profile', context.user_data),
            reply_markup=get_batch_collector_keyboard('user_update_profile', 0, 0, 0),
            parse_mode='HTML'
        )
        context.user_data['batch_status_msg_id'] = status_msg.message_id
        return

    if data == "admin_token_exp_user":
        await query.answer()
        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("⚡ بررسی سریع (از روی JWT — بدون تغییر توکن)", callback_data="token_exp_user_mode_fast")],
            [InlineKeyboardButton("🌐 بررسی آنلاین با سرور (تست زنده Access و Refresh)", callback_data="token_exp_user_mode_online")],
            [InlineKeyboardButton("❌ انصراف و بازگشت", callback_data="admin_panel" if is_admin(user_id) else "main_menu")]
        ])
        await query.edit_message_text(
            "⏳ <b>بررسی زمان انقضای توکن و رفرش‌توکن (لینک / فایل ZIP)</b>\n\n"
            "لطفاً روش بررسی را انتخاب کنید:\n"
            "1️⃣ <b>⚡ بررسی سریع (آفلاین):</b> استخراج زمان دقیق صدور و انقضای <code>Access Token</code> و تخمین انقضای ۳۰ روزه <code>Refresh Token</code> از روی اطلاعات JWT بدون مصرف یا تغییر توکن‌ها.\n"
            "2️⃣ <b>🌐 بررسی آنلاین با سرور:</b> علاوه بر زمان‌بندی JWT، سلامت زنده <code>Access Token</code> و <code>Refresh Token</code> را مستقیماً از سرور اکالا تست می‌کند.",
            reply_markup=kb,
            parse_mode='HTML'
        )
        return

    if data in ("token_exp_user_mode_fast", "token_exp_user_mode_online"):
        if data == "token_exp_user_mode_online" and not await ensure_proxies_available(context.bot, user_id, query):
            return
        await query.answer()
        mode_key = 'user_check_token_exp_fast' if data == "token_exp_user_mode_fast" else 'user_check_token_exp_online'
        context.user_data['batch_collect_mode'] = mode_key
        context.user_data['admin_state'] = None
        context.user_data['batch_items_queue'] = []
        status_msg = await query.edit_message_text(
            text=get_batch_collector_status_text(mode_key, context.user_data),
            reply_markup=get_batch_collector_keyboard(mode_key, 0, 0, 0),
            parse_mode='HTML'
        )
        context.user_data['batch_status_msg_id'] = status_msg.message_id
        return

    if data == "admin_addr_user":
        await query.answer()
        context.user_data['admin_state'] = 'waiting_addr_config_for_user'
        context.user_data['batch_collect_mode'] = None
        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("📍 استفاده از آدرس پیش‌فرض تهران (فوری)", callback_data="addr_preset_user_default")],
            [InlineKeyboardButton("❌ انصراف و بازگشت", callback_data="admin_panel" if is_admin(user_id) else "main_menu")]
        ])
        await query.edit_message_text(
            "📍 <b>ساخت آدرس برای اکانت‌های ارسالی (لینک یا فایل ZIP)</b>\n"
            "<i>(بر اساس ساختار ثبت آدرس Main 9)</i>\n\n"
            "لطفاً مشخص کنید چه آدرسی روی اکانت‌ها ثبت شود:\n"
            "1️⃣ روی دکمه <b>«📍 استفاده از آدرس پیش‌فرض تهران»</b> بزنید.\n"
            "2️⃣ یا <b>لینک یک اکانت الگو</b> را بفرستید تا آدرس همان اکانت کپی شود.\n"
            "3️⃣ یا مختصات و آدرس دلخواه را به فرمت زیر ارسال کنید:\n"
            "<code>35.69975, 51.33551, تهران خیابان آزادی پلاک ۱۰</code>",
            reply_markup=kb,
            parse_mode='HTML'
        )
        return

    if data == "addr_preset_user_default":
        await query.answer("آدرس پیش‌فرض تهران انتخاب شد ✅")
        context.user_data['admin_state'] = None
        context.user_data['batch_address_config'] = DEFAULT_TEHRAN_ADDRESS.copy()
        context.user_data['batch_address_desc'] = "آدرس پیش‌فرض تهران (خیابان آزادی)"
        context.user_data['batch_collect_mode'] = 'user_create_address'
        context.user_data['batch_items_queue'] = []
        status_msg = await query.edit_message_text(
            text=get_batch_collector_status_text('user_create_address', context.user_data),
            reply_markup=get_batch_collector_keyboard('user_create_address', 0, 0, 0),
            parse_mode='HTML'
        )
        context.user_data['batch_status_msg_id'] = status_msg.message_id
        return

    # === بخش مربوط به مدیریت ادمین ===
    if not is_admin(user_id):
        return
    await query.answer()

    if data == "admin_panel":
        context.user_data['admin_state'] = None
        context.user_data['admin_zip_action'] = None
        context.user_data['batch_collect_mode'] = None
        await query.edit_message_text("🎛 <b>داشبورد مدیریت پیشرفته سامانه:</b>", reply_markup=get_admin_keyboard(), parse_mode='HTML')

    # ==========================================
    # مدیریت سهمیه ساخت لینک، سقف نفرات و مسدودسازی (بلاک)
    # ==========================================
    elif data == "quota_panel":
        context.user_data['admin_state'] = None
        text, kb = await build_quota_panel_view()
        await query.edit_message_text(text, reply_markup=kb, parse_mode='HTML')

    elif data == "quota_set_max_creators":
        cur_max = await get_max_link_creators()
        cur_active = await redis_client.scard("quota:active_creators")
        context.user_data['admin_state'] = 'waiting_for_max_creators'
        await query.edit_message_text(
            "🌍 <b>تنظیم سقف کل نفرات مجاز به ساخت لینک</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n"
            f"📌 وضعیت فعلی: <code>{cur_active}</code> نفر فعال / سقف: <code>{cur_max if cur_max > 0 else 'نامحدود'}</code>\n\n"
            "👇 لطفاً عدد جدید حداکثر تعداد نفرات را ارسال کنید:\n"
            "▫️ مثال: <code>100</code> (حداکثر ۱۰۰ نفر بتوانند لینک بسازند)\n"
            "▫️ عدد <code>0</code> برای برداشتن محدودیت (نامحدود)",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 انصراف و بازگشت", callback_data="quota_panel")]]),
            parse_mode='HTML',
        )

    elif data == "quota_set_default_limit":
        cur_def = await get_default_user_quota()
        context.user_data['admin_state'] = 'waiting_for_default_quota'
        await query.edit_message_text(
            "🔢 <b>تنظیم سهمیه پیش‌فرض ساخت لینک برای هر کاربر</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n"
            f"📌 سهمیه پیش‌فرض فعلی: <code>{format_quota_label(cur_def)}</code>\n\n"
            "👇 لطفاً عدد جدید سهمیه پیش‌فرض را ارسال کنید:\n"
            "▫️ مثال: <code>10</code> (هر کاربر حداکثر ۱۰ لینک)\n"
            "▫️ عدد <code>0</code> (هیچ کاربری بدون سهمیه اختصاصی نتواند لینک بسازد)\n"
            "▫️ عدد <code>-1</code> (نامحدود)",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 انصراف و بازگشت", callback_data="quota_panel")]]),
            parse_mode='HTML',
        )

    elif data == "quota_manage_user_input":
        context.user_data['admin_state'] = 'waiting_for_quota_user_lookup'
        await query.edit_message_text(
            "🔎 <b>مدیریت و ویرایش سهمیه کاربر با آیدی عددی</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n"
            "لطفاً یکی از فرمت‌های زیر را ارسال کنید:\n"
            "▫️ فقط آیدی عددی برای باز کردن کارت مدیریت کاربر: <code>123456789</code>\n"
            "▫️ یا آیدی عددی + عدد سهمیه برای تنظیم فوری: <code>123456789 25</code>\n"
            "▫️ برای نامحدود کردن فوری: <code>123456789 -1</code>",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 انصراف و بازگشت", callback_data="quota_panel")]]),
            parse_mode='HTML',
        )

    elif data.startswith("quota_users_list_"):
        page_str = data.replace("quota_users_list_", "").strip()
        page = int(page_str) if page_str.isdigit() else 0
        all_uids = await get_all_known_user_ids()
        per_page = 10
        total_u = len(all_uids)
        max_page = max(0, (total_u - 1) // per_page)
        page = min(max(0, page), max_page)
        slice_uids = all_uids[page * per_page : (page + 1) * per_page]

        kb_rows = []
        for uid_item in slice_uids:
            prof = await get_user_profile(uid_item)
            q_inf = await get_user_quota_info(uid_item)
            icon = "🚫" if q_inf["blocked"] else ("👑" if is_admin(uid_item) else "✅")
            lim_s = "♾" if q_inf["limit"] < 0 else str(q_inf["limit"])
            btn_lbl = f"{icon} {prof['name'][:18]} ({uid_item}) | {q_inf['used']}/{lim_s}"
            kb_rows.append([InlineKeyboardButton(btn_lbl, callback_data=f"quota_user_{uid_item}")])

        nav_row = []
        if page > 0:
            nav_row.append(InlineKeyboardButton("⬅️ صفحه قبل", callback_data=f"quota_users_list_{page - 1}"))
        if page < max_page:
            nav_row.append(InlineKeyboardButton("صفحه بعد ➡️", callback_data=f"quota_users_list_{page + 1}"))
        if nav_row:
            kb_rows.append(nav_row)
        kb_rows.append([InlineKeyboardButton("🔙 بازگشت به پنل سهمیه", callback_data="quota_panel")])

        header_txt = (
            f"📋 <b>لیست کاربران سامانه (کل: {total_u} نفر — صفحه {page + 1} از {max_page + 1})</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n"
            "روی هر کاربر کلیک کنید تا سهمیه او را ویرایش کنید، مسدود/رفع مسدودیت کنید یا لینک‌های اختصاصی او را ببینید:"
        )
        await query.edit_message_text(header_txt, reply_markup=InlineKeyboardMarkup(kb_rows), parse_mode='HTML')

    elif data == "quota_blocked_list":
        blocked_raw = await redis_client.smembers("blocked_users")
        blocked_uids = sorted([int(x) for x in blocked_raw if str(x).isdigit()])
        kb_rows = []
        for uid_item in blocked_uids[:25]:
            prof = await get_user_profile(uid_item)
            kb_rows.append([InlineKeyboardButton(f"🚫 {prof['name'][:20]} ({uid_item})", callback_data=f"quota_user_{uid_item}")])
        kb_rows.append([InlineKeyboardButton("🔙 بازگشت به پنل سهمیه", callback_data="quota_panel")])
        msg_txt = (
            f"🚫 <b>لیست کاربران مسدودشده ({len(blocked_uids)} نفر):</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n"
            + ("برای رفع مسدودیت یا مشاهده جزئیات روی کاربر کلیک کنید:" if blocked_uids else "✅ هیچ کاربر مسدودشده‌ای وجود ندارد.")
        )
        await query.edit_message_text(msg_txt, reply_markup=InlineKeyboardMarkup(kb_rows), parse_mode='HTML')

    elif data == "quota_migrate_legacy":
        m_stats = await migrate_legacy_links_to_user_dbs(force=True)
        panel_text, panel_kb = await build_quota_panel_view()
        sync_banner = (
            "✅ <b>همگام‌سازی لینک‌های قبلی کاربران انجام شد:</b>\n"
            f"▫️ لینک‌های منتقل‌شده جدید: <code>{m_stats['migrated_links']}</code>\n"
            f"▫️ کاربران بروزرسانی‌شده: <code>{m_stats['users_updated']}</code> نفر\n"
            f"▫️ لینک‌های از قبل همگام‌شده: <code>{m_stats['skipped_existing']}</code>\n"
            f"▫️ لینک‌های سیستمی بدون شناسه کاربر: <code>{m_stats['skipped_no_owner']}</code>\n\n"
        )
        await query.edit_message_text(sync_banner + panel_text, reply_markup=panel_kb, parse_mode='HTML')

    elif data == "quota_discount_logs":
        raw_dlogs = await redis_client.lrange("logs:discount_checks", 0, 9)
        if not raw_dlogs:
            txt = "📜 <b>تاریخچه لاگ‌های بررسی تخفیف</b>\n━━━━━━━━━━━━━━━━━━━━\nهنوز هیچ لاگی از بررسی تخفیف ثبت نشده است."
        else:
            lines_d = ["📜 <b>۱۰ گزارش لاگ اخیر بررسی تخفیف‌ها:</b>", "━━━━━━━━━━━━━━━━━━━━"]
            for i_d, item_d in enumerate(raw_dlogs, 1):
                try:
                    rec_d = json.loads(item_d)
                    lines_d.append(
                        f"{i_d}. 🕒 <code>{html.escape(str(rec_d.get('timestamp', '-')))}</code> | <b>{html.escape(str(rec_d.get('source_title', '-')))}</b>\n"
                        f"   👥 کل: <code>{rec_d.get('total_checked', 0)}</code> | 🎁 تخفیف‌دار: <code>{rec_d.get('with_discount', 0)}</code> ({rec_d.get('total_vouchers', 0)} کد) | "
                        f"🔒 منقضی: <code>{rec_d.get('expired_401', 0)}</code> | ⚠️ خطا: <code>{rec_d.get('api_errors', 0)}</code>"
                    )
                except Exception:
                    pass
            txt = "\n".join(lines_d)
        await query.edit_message_text(
            txt[:4000],
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 بازگشت به پنل سهمیه", callback_data="quota_panel")]]),
            parse_mode='HTML',
        )

    elif data.startswith("quota_user_links_"):
        t_uid_s = data.replace("quota_user_links_", "").strip()
        if t_uid_s.isdigit():
            t_uid = int(t_uid_s)
            prof = await get_user_profile(t_uid)
            isolated = await get_user_isolated_links(t_uid)
            await send_filtered_links_bundle(
                context.bot,
                user_id,
                isolated,
                f"لینک‌های اختصاصی کاربر {prof['name']} ({t_uid})",
                f"Isolated_User_{t_uid}",
            )

    elif data.startswith("quota_user_"):
        t_uid_s = data.replace("quota_user_", "").strip()
        if t_uid_s.isdigit():
            context.user_data['admin_state'] = None
            text, kb = await build_user_quota_card(int(t_uid_s))
            await query.edit_message_text(text, reply_markup=kb, parse_mode='HTML')

    elif data.startswith("quota_edit_limit_"):
        t_uid_s = data.replace("quota_edit_limit_", "").strip()
        if t_uid_s.isdigit():
            t_uid = int(t_uid_s)
            context.user_data['admin_state'] = 'waiting_for_user_quota_value'
            context.user_data['quota_target_uid'] = t_uid
            await query.edit_message_text(
                f"✏️ <b>تعیین سقف جدید ساخت لینک برای کاربر <code>{t_uid}</code></b>\n"
                "━━━━━━━━━━━━━━━━━━━━\n"
                "لطفاً عدد جدید را ارسال کنید:\n"
                "▫️ عدد مثبت (مثلاً <code>50</code>): حداکثر ۵۰ لینک\n"
                "▫️ عدد <code>0</code>: عدم اجازه ساخت لینک\n"
                "▫️ عدد <code>-1</code>: نامحدود",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 بازگشت به کارت کاربر", callback_data=f"quota_user_{t_uid}")]]),
                parse_mode='HTML',
            )

    elif data.startswith("quota_adj_"):
        parts = data.split("_")
        if len(parts) == 4 and parts[2].isdigit():
            t_uid = int(parts[2])
            try:
                delta = int(parts[3])
            except Exception:
                delta = 0
            q_inf = await get_user_quota_info(t_uid)
            base_lim = q_inf["limit"] if q_inf["limit"] >= 0 else q_inf["used"]
            new_lim = max(0, base_lim + delta)
            await set_user_custom_quota(t_uid, new_lim)
            text, kb = await build_user_quota_card(t_uid)
            await query.edit_message_text(text, reply_markup=kb, parse_mode='HTML')

    elif data.startswith("quota_set_unlim_"):
        t_uid_s = data.replace("quota_set_unlim_", "").strip()
        if t_uid_s.isdigit():
            t_uid = int(t_uid_s)
            await set_user_custom_quota(t_uid, -1)
            text, kb = await build_user_quota_card(t_uid)
            await query.edit_message_text(text, reply_markup=kb, parse_mode='HTML')

    elif data.startswith("quota_set_def_"):
        t_uid_s = data.replace("quota_set_def_", "").strip()
        if t_uid_s.isdigit():
            t_uid = int(t_uid_s)
            await clear_user_custom_quota(t_uid)
            text, kb = await build_user_quota_card(t_uid)
            await query.edit_message_text(text, reply_markup=kb, parse_mode='HTML')

    elif data.startswith("quota_reset_used_"):
        t_uid_s = data.replace("quota_reset_used_", "").strip()
        if t_uid_s.isdigit():
            t_uid = int(t_uid_s)
            await reset_user_quota_used(t_uid)
            text, kb = await build_user_quota_card(t_uid)
            await query.edit_message_text(text, reply_markup=kb, parse_mode='HTML')

    elif data.startswith("quota_block_"):
        t_uid_s = data.replace("quota_block_", "").strip()
        if t_uid_s.isdigit():
            t_uid = int(t_uid_s)
            await set_user_blocked(t_uid, True)
            try:
                await context.bot.send_message(chat_id=t_uid, text="🚫 دسترسی شما به ربات توسط مدیریت مسدود شد.")
            except Exception:
                pass
            text, kb = await build_user_quota_card(t_uid)
            await query.edit_message_text(text, reply_markup=kb, parse_mode='HTML')

    elif data.startswith("quota_unblock_"):
        t_uid_s = data.replace("quota_unblock_", "").strip()
        if t_uid_s.isdigit():
            t_uid = int(t_uid_s)
            await set_user_blocked(t_uid, False)
            try:
                await context.bot.send_message(chat_id=t_uid, text="✅ مسدودیت حساب شما توسط مدیریت برطرف شد.")
            except Exception:
                pass
            text, kb = await build_user_quota_card(t_uid)
            await query.edit_message_text(text, reply_markup=kb, parse_mode='HTML')

    elif data.startswith("quota_revoke_"):
        t_uid_s = data.replace("quota_revoke_", "").strip()
        if t_uid_s.isdigit():
            t_uid = int(t_uid_s)
            if not is_admin(t_uid):
                await redis_client.srem("authorized_users", str(t_uid))
                await redis_client.srem("quota:active_creators", str(t_uid))
            text, kb = await build_user_quota_card(t_uid)
            await query.edit_message_text(text, reply_markup=kb, parse_mode='HTML')

    elif data == "admin_addr_db":
        context.user_data['admin_state'] = 'waiting_addr_config_for_db'
        context.user_data['batch_collect_mode'] = None
        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("📍 ثبت آدرس پیش‌فرض تهران روی کل دیتابیس", callback_data="addr_preset_db_default")],
            [InlineKeyboardButton("🔙 بازگشت به داشبورد مدیریت", callback_data="admin_panel")]
        ])
        await query.edit_message_text(
            "📍 <b>ساخت آدرس برای تمامی اکانت‌های دیتابیس</b>\n"
            "<i>(بر اساس ساختار ثبت آدرس Main 9)</i>\n\n"
            "لطفاً مشخص کنید چه آدرسی روی اکانت‌های دیتابیس ثبت شود:\n"
            "1️⃣ روی دکمه <b>«📍 ثبت آدرس پیش‌فرض تهران روی کل دیتابیس»</b> کلیک کنید.\n"
            "2️⃣ یا <b>لینک یک اکانت الگو</b> را ارسال کنید تا آدرس آن استخراج و روی کل دیتابیس ثبت شود.\n"
            "3️⃣ یا مختصات دلخواه را به فرمت زیر ارسال کنید:\n"
            "<code>35.69975, 51.33551, تهران خیابان آزادی پلاک ۱۰</code>",
            reply_markup=kb,
            parse_mode='HTML'
        )

    elif data == "addr_preset_db_default":
        context.user_data['admin_state'] = None
        acc_keys = await redis_client.keys("account:*")
        if not acc_keys:
            await context.bot.send_message(chat_id=user_id, text="⚠️ دیتابیس سیستم خالی است.")
            return
        asyncio.create_task(
            process_create_address_for_db(
                context.bot, user_id, acc_keys, DEFAULT_TEHRAN_ADDRESS.copy(), "آدرس پیش‌فرض تهران (خیابان آزادی)"
            )
        )

    elif data == "admin_orders_db":
        if not await ensure_proxies_available(context.bot, user_id, query):
            return
        acc_keys = await redis_client.keys("account:*")
        if not acc_keys:
            await context.bot.send_message(chat_id=user_id, text="⚠️ دیتابیس سیستم خالی است.")
            return
        asyncio.create_task(process_db_orders_history_and_send_report(context.bot, user_id, acc_keys))

    elif data == "admin_del_addr_db":
        acc_keys = await redis_client.keys("account:*")
        if not acc_keys:
            await context.bot.send_message(chat_id=user_id, text="⚠️ دیتابیس سیستم خالی است.")
            return
        asyncio.create_task(process_delete_addresses_for_db(context.bot, user_id, acc_keys))

    elif data == "admin_profile_db":
        if not await ensure_proxies_available(context.bot, user_id, query):
            return
        acc_keys = await redis_client.keys("account:*")
        if not acc_keys:
            await context.bot.send_message(chat_id=user_id, text="⚠️ دیتابیس سیستم خالی است.")
            return
        asyncio.create_task(process_update_profile_for_db(context.bot, user_id, acc_keys))

    elif data == "admin_token_exp_db":
        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("⚡ بررسی سریع دیتابیس (از روی JWT — بدون تغییر توکن)", callback_data="token_exp_db_mode_fast")],
            [InlineKeyboardButton("🌐 بررسی آنلاین دیتابیس با سرور (تست زنده توکن‌ها)", callback_data="token_exp_db_mode_online")],
            [InlineKeyboardButton("🔙 بازگشت به داشبورد مدیریت", callback_data="admin_panel")]
        ])
        await query.edit_message_text(
            "⏳ <b>بررسی زمان انقضای توکن و رفرش‌توکن اکانت‌های دیتابیس</b>\n\n"
            "لطفاً روش بررسی را انتخاب کنید:\n"
            "1️⃣ <b>⚡ بررسی سریع (آفلاین):</b> محاسبه دقیق زمان انقضای <code>Access Token</code> و تخمین انقضای ۳۰ روزه <code>Refresh Token</code> برای کل دیتابیس در چند ثانیه (بدون تغییر توکن‌ها).\n"
            "2️⃣ <b>🌐 بررسی آنلاین با سرور:</b> تست زنده اعتبار <code>Access Token</code> و <code>Refresh Token</code> در سرور اکالا به همراه گزارش کامل زمان انقضا.",
            reply_markup=kb,
            parse_mode='HTML'
        )

    elif data in ("token_exp_db_mode_fast", "token_exp_db_mode_online"):
        if data == "token_exp_db_mode_online" and not await ensure_proxies_available(context.bot, user_id, query):
            return
        acc_keys = await redis_client.keys("account:*")
        if not acc_keys:
            await context.bot.send_message(chat_id=user_id, text="⚠️ دیتابیس سیستم خالی است.")
            return
        online_flag = (data == "token_exp_db_mode_online")
        asyncio.create_task(process_db_token_expiration_report(context.bot, user_id, acc_keys, online_verify=online_flag))

    elif data == "admin_del_addr_user":
        context.user_data['batch_collect_mode'] = 'user_delete_addresses'
        context.user_data['admin_state'] = None
        context.user_data['batch_items_queue'] = []
        status_msg = await query.edit_message_text(
            text=get_batch_collector_status_text('user_delete_addresses', context.user_data),
            reply_markup=get_batch_collector_keyboard('user_delete_addresses', 0, 0, 0),
            parse_mode='HTML'
        )
        context.user_data['batch_status_msg_id'] = status_msg.message_id

    elif data == "admin_auto_refresh_menu":
        interval_str = await redis_client.get("settings:auto_refresh_interval")
        interval = int(interval_str) if (interval_str and interval_str.isdigit()) else 43200
        last_run = await redis_client.get("settings:last_auto_refresh") or "هنوز اجرا نشده"

        if interval <= 0:
            status_str = "غیرفعال 🔴"
        else:
            status_str = f"فعال 🟢 (هر {interval // 3600} ساعت یک‌بار)"

        kb = InlineKeyboardMarkup([
            [
                InlineKeyboardButton("هر ۶ ساعت ⏱", callback_data="admin_set_autoref_21600"),
                InlineKeyboardButton("هر ۱۲ ساعت 🕧", callback_data="admin_set_autoref_43200")
            ],
            [
                InlineKeyboardButton("هر ۲۴ ساعت 📅", callback_data="admin_set_autoref_86400"),
                InlineKeyboardButton("غیرفعال کردن 🔴", callback_data="admin_set_autoref_0")
            ],
            [InlineKeyboardButton("🔙 بازگشت به داشبورد مدیریت", callback_data="admin_panel")]
        ])
        text = (
            "⏱ <b>تنظیم چرخش خودکار رفرش‌توکن‌ها (Auto-Rotation):</b>\n\n"
            f"📡 <b>وضعیت فعلی:</b> {status_str}\n"
            f"🕒 <b>آخرین اجرای موفق:</b> <code>{last_run}</code>\n\n"
            "💡 با فعال بودن این گزینه، ربات به صورت خودکار در پس‌زمینه تمام اکانت‌ها را نوسازی کرده و آخرین <code>Access</code> و <code>Refresh</code> را ذخیره می‌کند تا هرگز منقضی نشوند."
        )
        await query.edit_message_text(text, reply_markup=kb, parse_mode='HTML')

    elif data.startswith("admin_set_autoref_"):
        new_int = int(data.split("admin_set_autoref_")[1])
        await redis_client.set("settings:auto_refresh_interval", str(new_int))
        if new_int > 0:
            await redis_client.set("settings:last_auto_refresh_ts", str(int(time.time())))
            msg_txt = f"✅ چرخش خودکار توکن‌ها روی <b>هر {new_int // 3600} ساعت یک‌بار</b> تنظیم شد."
        else:
            msg_txt = "🔴 چرخش خودکار توکن‌ها غیرفعال شد."
        await query.edit_message_text(msg_txt, reply_markup=get_admin_keyboard(), parse_mode='HTML')

    elif data == "admin_set_proxy":
        context.user_data['admin_state'] = 'waiting_for_proxy'
        kb = InlineKeyboardMarkup([[InlineKeyboardButton("🔙 بازگشت به داشبورد مدیریت", callback_data="admin_panel")]])
        await query.edit_message_text(
            "🌐 <b>تنظیم هوشمند پروکسی‌ها:</b>\n\n"
            "لطفاً لیست پروکسی‌ها را (به صورت متن، لینک سابسکریپشن یا فایل <code>.txt</code>) ارسال کنید.\n\n"
            "✅ پشتیبانی خودکار از تمام فرمت‌ها:\n"
            "• <code>user:pass@host:port</code> یا <code>host:port@user:pass</code>\n"
            "• <code>host:port:user:pass</code> یا <code>ip:port</code>",
            reply_markup=kb,
            parse_mode='HTML'
        )

    elif data == "admin_split_discount_file":
        context.user_data['admin_state'] = 'waiting_for_discount_split'
        kb = InlineKeyboardMarkup([[InlineKeyboardButton("🔙 بازگشت به داشبورد مدیریت", callback_data="admin_panel")]])
        await query.edit_message_text(
            "📂 <b>تفکیک و دسته‌بندی فایل تخفیف بر اساس تمامی مبالغ:</b>\n\n"
            "لطفاً فایل متنی گزارش تخفیف‌ها (<code>Discounts_Report_...txt</code>) یا متن پیام گزارش را ارسال کنید.\n\n"
            "🔹 اگر اکانتی ۲ کد تخفیف همزمان داشته باشد، در دسته هر دو مبلغ قرار می‌گیرد تا هیچ کدی از دست نرود.",
            reply_markup=kb,
            parse_mode='HTML'
        )

    elif data == "admin_stats":
        acc_keys = await redis_client.keys("account:*")
        link_keys = await redis_client.keys("acc_link:*")
        auth_users = await redis_client.scard("authorized_users")
        proxies = await get_all_proxies_from_db()
        proxy_count = len(proxies)

        interval_str = await redis_client.get("settings:auto_refresh_interval")
        interval = int(interval_str) if (interval_str and interval_str.isdigit()) else 43200
        auto_ref_str = f"هر {interval // 3600} ساعت 🟢" if interval > 0 else "غیرفعال 🔴"
        last_run = await redis_client.get("settings:last_auto_refresh") or "ثبت نشده"

        maint = await redis_client.get("settings:maintenance")
        status = "غیرفعال 🔴" if maint == "1" else "فعال 🟢"

        po_int_str = await redis_client.get("settings:post_order_auto_interval")
        po_int = int(po_int_str) if (po_int_str and po_int_str.lstrip('-').isdigit()) else 0
        po_str = f"فعال (هر {po_int // 60} دقیقه) 🟢" if po_int > 0 else "خاموش (فقط دستی با دکمه) 🔴"
        last_po = await redis_client.get("settings:last_post_order_run") or "ثبت نشده"

        text = (
            "📈 <b>گزارش وضعیت کلی سامانه</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n"
            f"👥 <b>حساب‌های ثبت‌شده در دیتابیس:</b> <code>{len(acc_keys)}</code>\n"
            f"🔗 <b>لینک‌های اختصاصی فعال:</b> <code>{len(link_keys)}</code>\n"
            f"🛡 <b>کاربران دارای مجوز:</b> <code>{auth_users}</code>\n"
            f"🌍 <b>پروکسی‌های فعال:</b> <code>{proxy_count}</code>\n"
            f"🔄 <b>سرویس نوسازی خودکار توکن:</b> {auto_ref_str} (آخرین: <code>{last_run}</code>)\n"
            f"🤖 <b>اتوماسیون پس از خرید (تعویض لینک/سبد):</b> {po_str} (آخرین: <code>{last_po}</code>)\n"
            f"♾ <b>اعتبار لینک‌ها:</b> دائمی (تا زمان ثبت خرید)\n"
            f"⚡ <b>وضعیت فعالیت ربات:</b> {status}"
        )
        await query.edit_message_text(text, reply_markup=get_admin_keyboard(), parse_mode='HTML')

    elif data == "admin_redis_memory":
        try:
            mem_info = await redis_client.info("memory")
            db_size = await redis_client.dbsize()

            used_memory = int(mem_info.get("used_memory", 0))
            used_memory_rss = int(mem_info.get("used_memory_rss", 0))
            used_memory_peak = int(mem_info.get("used_memory_peak", 0))
            maxmemory = int(mem_info.get("maxmemory", 0))
            total_system_mem = int(mem_info.get("total_system_memory", 0))

            env_limit_mb = int(os.environ.get("REDIS_MAX_MEMORY_MB", "512"))
            effective_limit = maxmemory if maxmemory > 0 else (env_limit_mb * 1024 * 1024)
            limit_source = "تنظیمات Redis (maxmemory)" if maxmemory > 0 else f"پلن Railway ({env_limit_mb} MB)"

            remaining_bytes = max(effective_limit - used_memory, 0)
            usage_pct = min((used_memory / effective_limit) * 100, 100.0) if effective_limit > 0 else 0.0

            bar_len = 14
            filled = int(bar_len * usage_pct / 100)
            bar = "▰" * filled + "▱" * (bar_len - filled)

            mem_text = (
                "💾 <b>وضعیت حافظه دیتابیس Redis (Railway):</b>\n\n"
                f"📊 <b>درصد مصرف:</b> <code>[{bar}] {usage_pct:.1f}%</code>\n\n"
                f"🟢 <b>حافظه باقی‌مانده (آزاد):</b> <b><code>{format_bytes(remaining_bytes)}</code></b>\n"
                f"🔴 <b>حافظه مصرف‌شده فعلی:</b> <code>{format_bytes(used_memory)}</code>\n"
                f"📦 <b>کل ظرفیت مبنا:</b> <code>{format_bytes(effective_limit)}</code> ({limit_source})\n"
                f"────────────────────\n"
                f"📈 <b>بیشترین مصرف ثبت‌شده (Peak):</b> <code>{format_bytes(used_memory_peak)}</code>\n"
                f"🖥 <b>مصرف واقعی رم (RSS):</b> <code>{format_bytes(used_memory_rss)}</code>\n"
                f"🔑 <b>تعداد کل کلیدهای دیتابیس:</b> <code>{db_size:,}</code> کلید\n"
            )
            if total_system_mem > 0:
                mem_text += f"🌐 <b>کل رم سرور میزبان:</b> <code>{format_bytes(total_system_mem)}</code>\n"

            kb = InlineKeyboardMarkup([
                [InlineKeyboardButton("🔄 بروزرسانی وضعیت حافظه", callback_data="admin_redis_memory")],
                [InlineKeyboardButton("🔙 بازگشت به داشبورد مدیریت", callback_data="admin_panel")]
            ])
            await query.edit_message_text(mem_text, reply_markup=kb, parse_mode='HTML')
        except Exception as e:
            logging.error(f"Error fetching redis memory info: {e}")
            await context.bot.send_message(chat_id=user_id, text=f"❌ خطا در دریافت اطلاعات حافظه Redis:\n<code>{html.escape(str(e))}</code>", parse_mode='HTML')

    elif data == "admin_users_report":
        raw_logs = await redis_client.lrange("global_link_logs", 0, -1)
        if not raw_logs:
            await context.bot.send_message(chat_id=user_id, text="⚠️ هیچ گزارشی از ساخت لینک توسط کاربران ثبت نشده است.")
            return

        users_data = {}
        for item in raw_logs:
            try:
                entry = json.loads(item)
                uid = entry.get("tg_id")
                if uid not in users_data:
                    users_data[uid] = {
                        "name": entry.get("tg_name", "نامشخص"),
                        "username": entry.get("tg_user", ""),
                        "links": []
                    }
                users_data[uid]["links"].append(entry)
            except Exception:
                pass

        report_text = "📊 گزارش جامع ساخت لینک کاربران:\n\n"
        for uid, udata in users_data.items():
            uname_str = f" (@{udata['username']})" if udata['username'] else ""
            report_text += f"👤 کاربر: {udata['name']}{uname_str}\n🆔 آیدی: {uid}\n🔢 تعداد کل لینک‌ها: {len(udata['links'])}\n------------------------------------\n"

        file_out = io.BytesIO(report_text.encode('utf-8'))
        await context.bot.send_document(chat_id=user_id, document=file_out, filename=f"Users_Summary_{int(time.time())}.txt", caption="📊 گزارش خلاصه کارکرد کاربران")

    elif data == "admin_refresh_and_revive":
        if not await ensure_proxies_available(context.bot, user_id, query):
            return
        acc_keys = await redis_client.keys("account:*")
        if not acc_keys:
            await context.bot.send_message(chat_id=user_id, text="⚠️ دیتابیس سیستم خالی است.")
            return
        asyncio.create_task(process_refresh_and_revive_all(context.bot, user_id, acc_keys, is_auto_cycle=False))

    elif data == "admin_confirm_delete_dead":
        dead_phones = await redis_client.smembers("temp:unrecoverable_accounts")
        if not dead_phones:
            await query.edit_message_text("⚠️ لیست اکانت‌های غیرقابل بازگشت خالی است یا قبلاً حذف شده‌اند.", reply_markup=get_admin_keyboard())
            return

        deleted_count = 0
        for phone in dead_phones:
            existed = await redis_client.delete(f"account:{phone}")
            active_url = await redis_client.get(f"phone_active_link:{phone}")
            if active_url and "/acc/" in active_url:
                lid = active_url.split("/acc/")[-1].strip()
                await redis_client.delete(f"acc_link:{lid}")
                await redis_client.delete(f"link_meta:{lid}")
            await redis_client.delete(f"phone_active_link:{phone}")
            await redis_client.delete(f"order_snapshot:{phone}")
            await redis_client.delete(f"order_rotated_count:{phone}")
            if existed:
                deleted_count += 1

        await redis_client.delete("temp:unrecoverable_accounts")
        await query.edit_message_text(
            f"🗑 <b>پاکسازی اکانت‌های سوخته انجام شد.</b>\n"
            f"تعداد <b>{deleted_count}</b> اکانت غیرقابل بازگشت با موفقیت از دیتابیس حذف شدند.",
            reply_markup=get_admin_keyboard(),
            parse_mode='HTML'
        )

    elif data == "admin_cancel_delete_dead":
        await redis_client.delete("temp:unrecoverable_accounts")
        await query.edit_message_text(
            "✅ عملیات حذف لغو شد و تمامی اکانت‌ها در دیتابیس باقی ماندند.",
            reply_markup=get_admin_keyboard()
        )

    elif data == "admin_check_discounts":
        if not await ensure_proxies_available(context.bot, user_id, query):
            return
        acc_keys = await redis_client.keys("account:*")
        if not acc_keys:
            await context.bot.send_message(chat_id=user_id, text="⚠️ دیتابیس سیستم خالی است.")
            return
        asyncio.create_task(process_discounts_and_send_report(context.bot, user_id, acc_keys))

    elif data == "admin_extract_raw":
        if not await ensure_proxies_available(context.bot, user_id, query):
            return
        acc_keys = await redis_client.keys("account:*")
        if not acc_keys:
            await context.bot.send_message(chat_id=user_id, text="⚠️ دیتابیس سیستم خالی است.")
            return
        asyncio.create_task(process_raw_accounts_and_send_report(context.bot, user_id, acc_keys))

    # ==========================================
    # مدیریت اتوماسیون پس از خرید (تعریف مجدد سبد + انقضای لینک قبلی + ساخت لینک جدید)
    # ==========================================
    elif data == "admin_post_order_menu":
        context.user_data['admin_state'] = None
        await show_post_order_automation_menu(context.bot, user_id, query)

    elif data == "post_order_user_batch":
        if not await ensure_proxies_available(context.bot, user_id, query):
            return
        context.user_data['batch_collect_mode'] = 'user_post_order_relink'
        context.user_data['admin_state'] = None
        context.user_data['batch_items_queue'] = []
        status_msg = await query.edit_message_text(
            text=get_batch_collector_status_text('user_post_order_relink', context.user_data),
            reply_markup=get_batch_collector_keyboard('user_post_order_relink', 0, 0, 0),
            parse_mode='HTML'
        )
        context.user_data['batch_status_msg_id'] = status_msg.message_id

    elif data == "post_order_run_now":
        if not await ensure_proxies_available(context.bot, user_id, query):
            return
        acc_keys = await redis_client.keys("account:*")
        if not acc_keys:
            await context.bot.send_message(chat_id=user_id, text="⚠️ دیتابیس سیستم خالی است.")
            return
        asyncio.create_task(process_post_order_cart_and_link_rotation(context.bot, user_id, acc_keys, is_auto_cycle=False, baseline_only=False))

    elif data == "post_order_init_baseline":
        if not await ensure_proxies_available(context.bot, user_id, query):
            return
        acc_keys = await redis_client.keys("account:*")
        if not acc_keys:
            await context.bot.send_message(chat_id=user_id, text="⚠️ دیتابیس سیستم خالی است.")
            return
        asyncio.create_task(process_post_order_cart_and_link_rotation(context.bot, user_id, acc_keys, is_auto_cycle=False, baseline_only=True))

    elif data == "post_order_toggle_first_seen":
        cur_fs = await redis_client.get("settings:post_order_first_seen_mode") or "rotate"
        new_fs = "baseline_first" if cur_fs == "rotate" else "rotate"
        await redis_client.set("settings:post_order_first_seen_mode", new_fs)
        await show_post_order_automation_menu(context.bot, user_id, query)

    elif data.startswith("post_order_interval_"):
        new_int = int(data.replace("post_order_interval_", "").strip())
        await redis_client.set("settings:post_order_auto_interval", str(new_int))
        if new_int > 0:
            await redis_client.set("settings:last_post_order_ts", str(int(time.time())))
        await show_post_order_automation_menu(context.bot, user_id, query)

    elif data == "post_order_set_cart_tpl":
        context.user_data['admin_state'] = 'waiting_for_cart_template'
        kb = InlineKeyboardMarkup([[InlineKeyboardButton("🔙 انصراف و بازگشت", callback_data="admin_post_order_menu")]])
        await query.edit_message_text(
            "🛒 <b>تنظیم الگوی سبد خرید برای خطوط خریدخورده</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n"
            "لطفاً <b>لینک یک اکانت الگو</b> (که داخل آن کالاهای مورد نظر را به سبد خرید اضافه کرده‌اید) یا فایل/متن JSON آن را ارسال نمایید.\n\n"
            "💡 از این پس، هر خطی که خرید بخورد، لینک قبلی‌اش باطل شده و دقیقاً همین سبد خرید روی لینک جدیدش تعریف خواهد شد.",
            reply_markup=kb,
            parse_mode='HTML'
        )

    elif data == "post_order_clear_cart_tpl":
        await redis_client.delete("settings:post_order_cart_template")
        await show_post_order_automation_menu(context.bot, user_id, query)

    # ==========================================
    # مرکز پیشرفته استخراج و خروجی لینک‌ها
    # ==========================================
    elif data == "admin_export_center":
        context.user_data['admin_state'] = None
        all_recs = await collect_all_links_unified()
        today_str = datetime.now().strftime("%Y-%m-%d")
        from datetime import timedelta
        yesterday_str = (datetime.now() - timedelta(days=1)).strftime("%Y-%m-%d")
        today_cnt = sum(1 for r in all_recs if r.get("date") == today_str)
        yest_cnt = sum(1 for r in all_recs if r.get("date") == yesterday_str)
        post_ord_cnt = sum(1 for r in all_recs if r.get("source") == "post_order_relink")

        center_text = (
            "📤 <b>مرکز پیشرفته استخراج و خروجی لینک‌ها</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n"
            f"🔗 <b>کل لینک‌های فعال موجود:</b> <code>{len(all_recs)}</code> لینک\n"
            f"📅 <b>لینک‌های ساخته‌شده امروز ({today_str}):</b> <code>{today_cnt}</code> لینک\n"
            f"📆 <b>لینک‌های ساخته‌شده دیروز ({yesterday_str}):</b> <code>{yest_cnt}</code> لینک\n"
            f"🔄 <b>لینک‌های جدیدِ پس از خرید (با سبد مجدد):</b> <code>{post_ord_cnt}</code> لینک\n\n"
            "💡 <b>راهنمای خروجی‌ها:</b>\n"
            "▫️ <b>فقط لینک خالی (خالص):</b> بدون شماره تلفن، بدون هدر و بدون هیچ متن اضافی (در هر خط فقط یک لینک).\n"
            "▫️ <b>خروجی‌های زمانی و پس از خرید:</b> به صورت خودکار هر ۲ فایل (فقط لینک خالی + لینک همراه با شماره و ساعت) را برای شما ارسال می‌کنند.\n\n"
            "👇 لطفاً نوع خروجی مورد نظر خود را انتخاب کنید:"
        )
        await query.edit_message_text(center_text, reply_markup=get_export_center_keyboard(), parse_mode='HTML')

    elif data == "exp_post_order_links":
        all_recs = await collect_all_links_unified()
        filtered = [r for r in all_recs if r.get("source") == "post_order_relink"]
        await send_filtered_links_bundle(context.bot, user_id, filtered, "لینک‌های جدیدِ تولیدشده پس از خرید (سبد مجدد)", "PostOrder_New_Links")

    elif data == "exp_all_pure":
        all_recs = await collect_all_links_unified()
        if not all_recs:
            await context.bot.send_message(chat_id=user_id, text="⚠️ هیچ لینکی در دیتابیس موجود نیست.")
            return
        pure_txt = "\n".join([r["link"] for r in all_recs if r.get("link")])
        file_out = io.BytesIO(pure_txt.encode('utf-8'))
        await context.bot.send_document(
            chat_id=user_id,
            document=file_out,
            filename=f"All_Pure_Links_Only_{int(time.time())}.txt",
            caption=(
                f"🔗 <b>فایل خالص کل لینک‌های دیتابیس</b>\n"
                f"📊 تعداد: <b><code>{len(all_recs)}</code> لینک</b>\n"
                f"✨ <i>فقط لینک خالی بدون شماره تلفن و بدون متن اضافی</i>"
            ),
            parse_mode='HTML'
        )

    elif data in ("exp_all_detailed", "admin_export_links"):
        all_recs = await collect_all_links_unified()
        if not all_recs:
            await context.bot.send_message(chat_id=user_id, text="⚠️ هیچ لینکی در دیتابیس موجود نیست.")
            return
        lines = [f"📱 فهرست کامل لینک‌های دائمی به همراه شماره و تاریخ (تعداد: {len(all_recs)})\n" + "=" * 55 + "\n"]
        for idx, r in enumerate(all_recs, 1):
            c_str = f" | 🕒 {r['created_at']}" if r.get("created_at") else ""
            lines.append(f"{idx}. 📱 شماره: {r.get('phone', 'نامشخص')}{c_str}\n🔗 {r['link']}\n")
        file_out = io.BytesIO("\n".join(lines).encode('utf-8'))
        await context.bot.send_document(
            chat_id=user_id,
            document=file_out,
            filename=f"All_Detailed_Links_{int(time.time())}.txt",
            caption=f"📱 فایل کامل کل لینک‌ها به همراه شماره موبایل و تاریخ ({len(all_recs)} مورد)"
        )

    elif data == "exp_all_pair":
        all_recs = await collect_all_links_unified()
        if not all_recs:
            await context.bot.send_message(chat_id=user_id, text="⚠️ هیچ لینکی در دیتابیس موجود نیست.")
            return
        pair_txt = "\n".join([f"{r.get('phone', 'نامشخص')}:{r['link']}" for r in all_recs if r.get("link")])
        file_out = io.BytesIO(pair_txt.encode('utf-8'))
        await context.bot.send_document(
            chat_id=user_id,
            document=file_out,
            filename=f"All_Phone_Link_Pairs_{int(time.time())}.txt",
            caption=f"📋 فایل خطی شماره:لینک ({len(all_recs)} مورد — بدون متن اضافه)"
        )

    elif data == "exp_all_csv":
        all_recs = await collect_all_links_unified()
        if not all_recs:
            await context.bot.send_message(chat_id=user_id, text="⚠️ هیچ لینکی در دیتابیس موجود نیست.")
            return
        csv_lines = ["Row,Phone,Link,Created_At,Creator,Source"]
        for idx, r in enumerate(all_recs, 1):
            ph = str(r.get("phone", "")).replace(",", " ")
            lnk = str(r.get("link", "")).replace(",", "")
            cat = str(r.get("created_at", "")).replace(",", " ")
            cr = str(r.get("tg_name", "")).replace(",", " ")
            src = str(r.get("source", "")).replace(",", " ")
            csv_lines.append(f"{idx},{ph},{lnk},{cat},{cr},{src}")
        csv_bytes = ("\ufeff" + "\n".join(csv_lines)).encode('utf-8')
        await context.bot.send_document(
            chat_id=user_id,
            document=io.BytesIO(csv_bytes),
            filename=f"All_Links_Excel_{int(time.time())}.csv",
            caption=f"📊 فایل اکسل (CSV) کل لینک‌های سیستم ({len(all_recs)} رکورد)"
        )

    elif data == "exp_today":
        all_recs = await collect_all_links_unified()
        today_str = datetime.now().strftime("%Y-%m-%d")
        filtered = [r for r in all_recs if r.get("date") == today_str]
        await send_filtered_links_bundle(context.bot, user_id, filtered, f"لینک‌های امروز ({today_str})", f"Today_{today_str}")

    elif data == "exp_yesterday":
        from datetime import timedelta
        yest_str = (datetime.now() - timedelta(days=1)).strftime("%Y-%m-%d")
        all_recs = await collect_all_links_unified()
        filtered = [r for r in all_recs if r.get("date") == yest_str]
        await send_filtered_links_bundle(context.bot, user_id, filtered, f"لینک‌های دیروز ({yest_str})", f"Yesterday_{yest_str}")

    elif data == "exp_last7days":
        from datetime import timedelta
        cutoff = (datetime.now() - timedelta(days=7)).strftime("%Y-%m-%d")
        all_recs = await collect_all_links_unified()
        filtered = [r for r in all_recs if r.get("date") and r["date"][0].isdigit() and r["date"] >= cutoff]
        await send_filtered_links_bundle(context.bot, user_id, filtered, f"لینک‌های ۷ روز اخیر (از {cutoff})", "Last_7_Days")

    elif data == "exp_custom_date":
        context.user_data['admin_state'] = 'waiting_for_export_date'
        all_recs = await collect_all_links_unified()
        date_counts = Counter(r.get("date") for r in all_recs if r.get("date") and r["date"][0].isdigit())
        kb_rows = []
        sorted_dates = sorted(date_counts.keys(), reverse=True)[:10]
        row = []
        for d_str in sorted_dates:
            row.append(InlineKeyboardButton(f"📅 {d_str} ({date_counts[d_str]})", callback_data=f"exp_date_{d_str}"))
            if len(row) == 2:
                kb_rows.append(row)
                row = []
        if row:
            kb_rows.append(row)
        kb_rows.append([InlineKeyboardButton("🔙 بازگشت به مرکز خروجی‌ها", callback_data="admin_export_center")])

        prompt_txt = (
            "🎯 <b>استخراج لینک‌های یک تاریخ خاص یا بازه زمانی</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n"
            "۱. می‌توانید یکی از <b>تاریخ‌های دارای لینک</b> را از دکمه‌های زیر انتخاب کنید:\n\n"
            "۲. یا تاریخ دلخواه خود را به صورت متن ارسال نمایید:\n"
            "▫️ یک تاریخ مشخص: <code>2026-11-07</code>\n"
            "▫️ بازه بین دو تاریخ: <code>2026-11-01 تا 2026-11-07</code>"
        )
        await query.edit_message_text(prompt_txt, reply_markup=InlineKeyboardMarkup(kb_rows), parse_mode='HTML')

    elif data.startswith("exp_date_"):
        target_date = data.replace("exp_date_", "").strip()
        context.user_data['admin_state'] = None
        all_recs = await collect_all_links_unified()
        filtered = [r for r in all_recs if r.get("date") == target_date]
        await send_filtered_links_bundle(context.bot, user_id, filtered, f"تاریخ {target_date}", f"Date_{target_date}")

    elif data == "exp_last_n":
        context.user_data['admin_state'] = 'waiting_for_export_last_n'
        kb = InlineKeyboardMarkup([
            [
                InlineKeyboardButton("آخرین ۲۰ لینک", callback_data="exp_lastn_20"),
                InlineKeyboardButton("آخرین ۵۰ لینک", callback_data="exp_lastn_50"),
                InlineKeyboardButton("آخرین ۱۰۰ لینک", callback_data="exp_lastn_100")
            ],
            [
                InlineKeyboardButton("آخرین ۲۰۰ لینک", callback_data="exp_lastn_200"),
                InlineKeyboardButton("آخرین ۵۰۰ لینک", callback_data="exp_lastn_500")
            ],
            [InlineKeyboardButton("🔙 بازگشت به مرکز خروجی‌ها", callback_data="admin_export_center")]
        ])
        await query.edit_message_text(
            "🔢 <b>استخراج آخرین N لینک ساخته‌شده</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n"
            "تعداد مورد نظر را از دکمه‌های زیر انتخاب کنید یا هر عدد دلخواهی (مثلاً <code>35</code> یا <code>150</code>) را تایپ و ارسال نمایید:",
            reply_markup=kb,
            parse_mode='HTML'
        )

    elif data.startswith("exp_lastn_"):
        n_val = int(data.replace("exp_lastn_", "").strip())
        context.user_data['admin_state'] = None
        all_recs = await collect_all_links_unified()
        filtered = all_recs[:n_val]
        await send_filtered_links_bundle(context.bot, user_id, filtered, f"آخرین {len(filtered)} لینک ساخته‌شده", f"Last_{len(filtered)}_Links")

    elif data == "exp_by_user":
        all_recs = await collect_all_links_unified()
        user_map = {}
        for r in all_recs:
            uid_k = str(r.get("tg_id") or 0)
            if uid_k not in user_map:
                user_map[uid_k] = {"name": r.get("tg_name") or "سیستم", "count": 0}
            user_map[uid_k]["count"] += 1

        kb_rows = []
        for uid_k, u_info in list(user_map.items())[:20]:
            kb_rows.append([InlineKeyboardButton(f"👤 {u_info['name']} ({u_info['count']} لینک)", callback_data=f"exp_user_{uid_k}")])
        kb_rows.append([InlineKeyboardButton("🔙 بازگشت به مرکز خروجی‌ها", callback_data="admin_export_center")])
        await query.edit_message_text(
            "👤 <b>استخراج لینک‌ها به تفکیک کاربر سازنده:</b>\n"
            "روی نام کاربر مورد نظر کلیک کنید تا فایل لینک‌های خالص و فایل کامل او ارسال شود:",
            reply_markup=InlineKeyboardMarkup(kb_rows),
            parse_mode='HTML'
        )

    elif data.startswith("exp_user_"):
        target_uid = data.replace("exp_user_", "").strip()
        isolated_recs = await get_user_isolated_links(int(target_uid)) if target_uid.isdigit() else []
        if isolated_recs:
            filtered = isolated_recs
        else:
            all_recs = await collect_all_links_unified()
            filtered = [r for r in all_recs if str(r.get("tg_id") or 0) == target_uid]
        u_name = filtered[0].get("tg_name", target_uid) if filtered else target_uid
        await send_filtered_links_bundle(context.bot, user_id, filtered, f"لینک‌های اختصاصی کاربر {u_name}", f"User_{target_uid}")

    elif data == "admin_export":
        acc_keys = await redis_client.keys("account:*")
        if not acc_keys:
            await context.bot.send_message(chat_id=user_id, text="⚠️ دیتابیس سیستم خالی است.")
            return
        phones_pure = [clean_digits(key.replace('account:', '')) for key in acc_keys if clean_digits(key.replace('account:', ''))]
        export_text = "\n".join(phones_pure)
        file_out = io.BytesIO(export_text.encode('utf-8'))
        await context.bot.send_document(
            chat_id=user_id,
            document=file_out,
            filename=f"Pure_Phones_{int(time.time())}.txt",
            caption=f"📞 لیست خالص شماره‌های دیتابیس ({len(phones_pure)} شماره — بدون متن اضافی)"
        )

    elif data == "admin_export_tokens":
        acc_keys = await redis_client.keys("account:*")
        if not acc_keys:
            await context.bot.send_message(chat_id=user_id, text="⚠️ دیتابیس سیستم خالی است.")
            return
        await context.bot.send_message(chat_id=user_id, text="⏳ در حال استخراج آخرین توکن‌ها...")
        exported_data = {}
        for key in acc_keys:
            phone = clean_digits(key.replace('account:', ''))
            tokens = await redis_client.hgetall(key)
            exported_data[phone] = {
                "access_token": tokens.get("access_token", ""),
                "refresh_token": tokens.get("refresh_token", "")
            }
        json_data = json.dumps(exported_data, indent=4, ensure_ascii=False)
        file_out = io.BytesIO(json_data.encode('utf-8'))
        await context.bot.send_document(chat_id=user_id, document=file_out, filename=f"Tokens_DB_{int(time.time())}.json", caption=f"🔑 فایل آخرین توکن‌های استخراج شده ({len(exported_data)} شماره)")

    elif data == "admin_zip_delete_db":
        context.user_data['batch_collect_mode'] = 'admin_zip_delete_db'
        context.user_data['admin_state'] = None
        context.user_data['batch_items_queue'] = []
        status_msg = await query.edit_message_text(
            text=get_batch_collector_status_text('admin_zip_delete_db', context.user_data),
            reply_markup=get_batch_collector_keyboard('admin_zip_delete_db', 0, 0, 0),
            parse_mode='HTML'
        )
        context.user_data['batch_status_msg_id'] = status_msg.message_id

    elif data == "admin_clear":
        kb = [[InlineKeyboardButton("✅ تایید عملیات حذف کل دیتابیس", callback_data="admin_clear_confirm"), InlineKeyboardButton("❌ انصراف", callback_data="admin_panel")]]
        await query.edit_message_text("⚠️ <b>اخطار:</b> این عملیات تمامی اکانت‌ها و لینک‌های ثبت شده را حذف خواهد کرد.\nآیا تایید می‌کنید؟", reply_markup=InlineKeyboardMarkup(kb), parse_mode='HTML')

    elif data == "admin_clear_confirm":
        for pattern in [
            "account:*", "acc_link:*", "phone_active_link:*", "link_meta:*",
            "order_snapshot:*", "order_rotated_count:*", "expired_link:*",
            "user_db:*"
        ]:
            keys = await redis_client.keys(pattern)
            if keys:
                await redis_client.delete(*keys)
        await redis_client.delete("global_link_logs")
        await redis_client.delete("global_used_link_ids")
        await redis_client.delete("quota:active_creators")
        q_keys = await redis_client.keys("user_quota:*")
        for qk in q_keys:
            await redis_client.hset(qk, "used", "0")
        await query.edit_message_text("🗑 عملیات پاکسازی کامل اکانت‌ها، لینک‌های کاربران و سوابق با موفقیت انجام شد.", reply_markup=get_admin_keyboard())

    elif data == "admin_toggle":
        current = await redis_client.get("settings:maintenance")
        new_val = "0" if current == "1" else "1"
        await redis_client.set("settings:maintenance", new_val)
        status = "غیرفعال (تعمیرات) 🔴" if new_val == "1" else "فعال 🟢"
        await query.edit_message_text(f"⚙️ <b>تغییر وضعیت سیستم:</b>\nوضعیت کنونی: {status}", reply_markup=get_admin_keyboard(), parse_mode='HTML')


# ==========================================
# سیستم هندل کردن ورودی متنی / فایلی (آدرس، صف زیپ/لینک، پروکسی و تفکیک تخفیف)
# ==========================================
async def handle_admin_text_document(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user_id = update.effective_user.id
    if not await is_user_authorized(user_id):
        return

    # ۱. اگر کاربر در حالت جمع‌آوری دسته‌ای (Batch Collector) است
    if context.user_data.get('batch_collect_mode'):
        await enqueue_batch_input_message(update, context)
        return

    state = context.user_data.get('admin_state')
    if not state:
        return

    # ۲. دریافت آدرس برای ساخت آدرس روی لینک/زیپ ارسالی کاربر
    if state == 'waiting_addr_config_for_user':
        raw_input = update.message.text if update.message.text else ""
        if not raw_input:
            await update.message.reply_text("⚠️ لطفاً لینک اکانت الگو، مختصات یا کلمه «پیشفرض» را به صورت متن ارسال کنید.")
            return
        wait_m = await update.message.reply_text("⏳ در حال بررسی و استخراج اطلاعات آدرس...")
        proxies_list = await get_all_proxies_from_db()
        addr_cfg, addr_desc, err_msg = await resolve_address_config_from_input(raw_input, proxies_list)
        if err_msg or not addr_cfg:
            await wait_m.edit_text(err_msg or "❌ خطا در استخراج آدرس.")
            return

        context.user_data['admin_state'] = None
        context.user_data['batch_address_config'] = addr_cfg
        context.user_data['batch_address_desc'] = addr_desc
        context.user_data['batch_collect_mode'] = 'user_create_address'
        context.user_data['batch_items_queue'] = []

        status_msg = await wait_m.edit_text(
            text=get_batch_collector_status_text('user_create_address', context.user_data),
            reply_markup=get_batch_collector_keyboard('user_create_address', 0, 0, 0),
            parse_mode='HTML'
        )
        context.user_data['batch_status_msg_id'] = status_msg.message_id
        return

    # ۳. دریافت آدرس برای ساخت آدرس روی کل اکانت‌های دیتابیس
    if state == 'waiting_addr_config_for_db':
        if not is_admin(user_id):
            return
        raw_input = update.message.text if update.message.text else ""
        if not raw_input:
            await update.message.reply_text("⚠️ لطفاً لینک اکانت الگو، مختصات یا کلمه «پیشفرض» را به صورت متن ارسال کنید.")
            return
        wait_m = await update.message.reply_text("⏳ در حال بررسی و استخراج اطلاعات آدرس...")
        proxies_list = await get_all_proxies_from_db()
        addr_cfg, addr_desc, err_msg = await resolve_address_config_from_input(raw_input, proxies_list)
        if err_msg or not addr_cfg:
            await wait_m.edit_text(err_msg or "❌ خطا در استخراج آدرس.")
            return

        context.user_data['admin_state'] = None
        await wait_m.delete()
        acc_keys = await redis_client.keys("account:*")
        if not acc_keys:
            await update.message.reply_text("⚠️ دیتابیس سیستم خالی است.")
            return
        asyncio.create_task(process_create_address_for_db(context.bot, user_id, acc_keys, addr_cfg, addr_desc))
        return

    if not is_admin(user_id):
        return

    # دریافت لینک یا JSON برای الگوی سبد خرید پس از سفارش
    if state == 'waiting_for_cart_template':
        raw_tpl_in = ""
        if update.message.document:
            f_obj = await update.message.document.get_file()
            f_bytes = await f_obj.download_as_bytearray()
            raw_tpl_in = f_bytes.decode('utf-8', errors='ignore')
        else:
            raw_tpl_in = update.message.text or ""

        wait_m = await update.message.reply_text("⏳ در حال استخراج اطلاعات سبد خرید از لینک/فایل الگو...")
        loop = asyncio.get_running_loop()
        tpl_obj, desc, err = await extract_cart_template_from_input(raw_tpl_in, loop)
        if err or not tpl_obj:
            await wait_m.edit_text(err or "❌ خطا در استخراج الگوی سبد خرید.")
            return

        await redis_client.set("settings:post_order_cart_template", json.dumps(tpl_obj, ensure_ascii=False))
        context.user_data['admin_state'] = None
        await wait_m.delete()
        await update.message.reply_text(
            f"✅ <b>الگوی سبد خرید با موفقیت ذخیره شد!</b>\n"
            f"🛒 مشخصات الگو: <code>{html.escape(desc)}</code>\n\n"
            "از این پس هر خطی که خرید بخورد، لینک قبلی‌اش باطل شده و این سبد روی لینک جدیدش تعریف می‌شود.",
            parse_mode='HTML'
        )
        await show_post_order_automation_menu(context.bot, user_id)
        return

    # دریافت تاریخ خاص یا بازه زمانی برای استخراج لینک‌ها
    if state == 'waiting_for_export_date':
        raw_date_in = clean_digits(update.message.text or "").strip()
        if not raw_date_in:
            await update.message.reply_text("⚠️ لطفاً تاریخ را به فرمت `2026-11-07` یا بازه `2026-11-01 تا 2026-11-07` ارسال کنید.", parse_mode='Markdown')
            return
        dates_found = re.findall(r'\d{4}-\d{2}-\d{2}', raw_date_in)
        all_recs = await collect_all_links_unified()
        context.user_data['admin_state'] = None

        if len(dates_found) >= 2:
            d_start, d_end = sorted([dates_found[0], dates_found[1]])
            filtered = [r for r in all_recs if r.get("date") and d_start <= r["date"] <= d_end]
            await send_filtered_links_bundle(context.bot, user_id, filtered, f"بازه {d_start} تا {d_end}", f"Range_{d_start}_to_{d_end}")
        elif len(dates_found) == 1:
            d_target = dates_found[0]
            filtered = [r for r in all_recs if r.get("date") == d_target]
            await send_filtered_links_bundle(context.bot, user_id, filtered, f"تاریخ {d_target}", f"Date_{d_target}")
        else:
            short_match = re.search(r'(\d{2}-\d{2})', raw_date_in)
            if short_match:
                sub_d = short_match.group(1)
                filtered = [r for r in all_recs if r.get("date") and r["date"].endswith(sub_d)]
                await send_filtered_links_bundle(context.bot, user_id, filtered, f"تاریخ *{sub_d}", f"Date_{sub_d}")
            else:
                await update.message.reply_text(
                    "❌ فرمت تاریخ نامعتبر است. لطفاً به صورت <code>2026-11-07</code> ارسال کنید.",
                    reply_markup=get_export_center_keyboard(),
                    parse_mode='HTML'
                )
        return

    # دریافت عدد N برای استخراج آخرین N لینک
    if state == 'waiting_for_export_last_n':
        raw_num = clean_digits(update.message.text or "").strip()
        if not raw_num.isdigit() or int(raw_num) <= 0:
            await update.message.reply_text("⚠️ لطفاً یک عدد صحیح بزرگ‌تر از صفر ارسال کنید (مثلاً `50`).", parse_mode='Markdown')
            return
        n_val = int(raw_num)
        context.user_data['admin_state'] = None
        all_recs = await collect_all_links_unified()
        filtered = all_recs[:n_val]
        await send_filtered_links_bundle(context.bot, user_id, filtered, f"آخرین {len(filtered)} لینک ساخته‌شده", f"Last_{len(filtered)}_Links")
        return

    # ۳.۵. تنظیمات سهمیه ساخت لینک، سقف نفرات و مدیریت کاربران
    if state == 'waiting_for_max_creators':
        raw_val = clean_digits(update.message.text or "")
        if not raw_val.isdigit():
            await update.message.reply_text("❌ لطفاً فقط یک عدد صحیح غیرمنفی ارسال کنید (مثلاً <code>100</code> یا <code>0</code> برای نامحدود).", parse_mode='HTML')
            return
        new_max = await set_max_link_creators(int(raw_val))
        context.user_data['admin_state'] = None
        text, kb = await build_quota_panel_view()
        lbl = f"{new_max} نفر" if new_max > 0 else "نامحدود ♾"
        await update.message.reply_text(f"✅ سقف کل نفرات سازنده لینک روی <b>{lbl}</b> تنظیم شد.\n\n" + text, reply_markup=kb, parse_mode='HTML')
        return

    if state == 'waiting_for_default_quota':
        raw_val = clean_digits(update.message.text or "")
        try:
            num_val = int(raw_val)
            if num_val < -1:
                raise ValueError()
        except Exception:
            await update.message.reply_text("❌ لطفاً یک عدد معتبر ارسال کنید (<code>-1</code> برای نامحدود، <code>0</code> یا عدد مثبت).", parse_mode='HTML')
            return
        new_def = await set_default_user_quota(num_val)
        context.user_data['admin_state'] = None
        text, kb = await build_quota_panel_view()
        await update.message.reply_text(f"✅ سهمیه پیش‌فرض هر کاربر روی <b>{format_quota_label(new_def)}</b> تنظیم شد.\n\n" + text, reply_markup=kb, parse_mode='HTML')
        return

    if state == 'waiting_for_quota_user_lookup':
        parts = clean_digits(update.message.text or "").split()
        if not parts or not parts[0].isdigit():
            await update.message.reply_text("❌ لطفاً آیدی عددی معتبر ارسال کنید (مثال: <code>123456789</code> یا <code>123456789 20</code>).", parse_mode='HTML')
            return
        t_uid = int(parts[0])
        notice = ""
        if len(parts) >= 2:
            try:
                q_num = int(parts[1])
                if q_num < -1:
                    raise ValueError()
                await set_user_custom_quota(t_uid, q_num)
                notice = f"✅ سهمیه کاربر <code>{t_uid}</code> به <b>{format_quota_label(q_num)}</b> تغییر یافت.\n\n"
            except Exception:
                await update.message.reply_text("❌ عدد سهمیه دوم نامعتبر است (از <code>-1</code>، <code>0</code> یا عدد مثبت استفاده کنید).", parse_mode='HTML')
                return
        context.user_data['admin_state'] = None
        text, kb = await build_user_quota_card(t_uid)
        await update.message.reply_text(notice + text, reply_markup=kb, parse_mode='HTML')
        return

    if state == 'waiting_for_user_quota_value':
        t_uid = context.user_data.get('quota_target_uid')
        raw_val = clean_digits(update.message.text or "")
        try:
            q_num = int(raw_val)
            if q_num < -1:
                raise ValueError()
        except Exception:
            await update.message.reply_text("❌ لطفاً عدد معتبر ارسال کنید (<code>-1</code> برای نامحدود، <code>0</code> یا عدد مثبت).", parse_mode='HTML')
            return
        if t_uid:
            await set_user_custom_quota(int(t_uid), q_num)
            context.user_data['admin_state'] = None
            context.user_data['quota_target_uid'] = None
            text, kb = await build_user_quota_card(int(t_uid))
            await update.message.reply_text(f"✅ سهمیه کاربر <code>{t_uid}</code> به <b>{format_quota_label(q_num)}</b> بروزرسانی شد.\n\n" + text, reply_markup=kb, parse_mode='HTML')
        else:
            context.user_data['admin_state'] = None
        return

    # ۴. دریافت و ذخیره هوشمند پروکسی‌ها (با نرمال‌ساز Main 9)
    if state == 'waiting_for_proxy':
        msg = await update.message.reply_text("⏳ در حال خواندن و استانداردسازی پروکسی‌ها...")
        try:
            if update.message.document:
                file_name = update.message.document.file_name.lower()
                if not file_name.endswith('.txt'):
                    await msg.edit_text("❌ فرمت فایل پروکسی باید `.txt` باشد.")
                    return
                file = await update.message.document.get_file()
                file_bytes = await file.download_as_bytearray()
                text_content = file_bytes.decode('utf-8', errors='ignore')
            else:
                text_content = update.message.text or ""

            proxies = await asyncio.to_thread(load_proxies_from_input, text_content)

            if proxies:
                await redis_client.set("settings:proxies", json.dumps(proxies))
                context.user_data['admin_state'] = None
                sample = html.escape(proxies[0])
                await msg.edit_text(
                    f"✅ تعداد <b>{len(proxies)}</b> پروکسی معتبر با موفقیت استانداردسازی و ذخیره شد.\n"
                    f"🔹 نمونه: <code>{sample}</code>",
                    reply_markup=get_admin_keyboard(),
                    parse_mode='HTML'
                )
            else:
                await msg.edit_text("⚠️ هیچ پروکسی معتبری در ورودی یافت نشد. لطفاً مجدداً امتحان کنید.")
        except Exception as e:
            logging.error(f"Error reading proxies: {e}")
            await msg.edit_text("❌ خطا در پردازش فایل یا متن پروکسی.")

    # ۵. تفکیک فایل گزارش تخفیف بر اساس تمامی مبالغ (پشتیبانی از اکانت‌های چندکدی)
    elif state == 'waiting_for_discount_split':
        msg = await update.message.reply_text("⏳ در حال پردازش و تفکیک لینک‌ها بر اساس تمامی کدهای تخفیف...")
        try:
            if update.message.document:
                file_name = update.message.document.file_name.lower()
                if not file_name.endswith('.txt'):
                    await msg.edit_text("❌ لطفاً یک فایل متنی با پسوند `.txt` ارسال کنید.")
                    return
                file = await update.message.document.get_file()
                file_bytes = await file.download_as_bytearray()
                text_content = file_bytes.decode('utf-8', errors='ignore')
            else:
                text_content = update.message.text or ""

            grouped, total_links = parse_and_split_discounts(text_content)

            if not grouped or total_links == 0:
                await msg.edit_text(
                    "⚠️ هیچ لینک یا مبلغ تخفیفی در متن/فایل ارسالی پیدا نشد.\n"
                    "مطمئن شوید که فایل گزارش تخفیف (<code>Discounts_Report_...txt</code>) را ارسال کرده‌اید.",
                    reply_markup=get_admin_keyboard(),
                    parse_mode='HTML'
                )
                context.user_data['admin_state'] = None
                return

            output_lines = [f"📂 لیست تفکیک‌شده لینک‌های تخفیف (مجموع رکوردها: {total_links})\n" + "=" * 50 + "\n"]
            summary_lines = []

            for amount in sorted(grouped.keys(), reverse=True):
                links = grouped[amount]
                output_lines.append(f"🎁 دسته تخفیف {amount} هزار تومانی (تعداد: {len(links)}):")
                output_lines.append("-" * 40)
                for l in links:
                    output_lines.append(l)
                output_lines.append("\n" + "=" * 50 + "\n")
                summary_lines.append(f"▫️ <b>دسته {amount} هزار تومانی:</b> <code>{len(links)}</code> لینک")

            final_text = "\n".join(output_lines)
            file_out = io.BytesIO(final_text.encode('utf-8'))
            ts = int(time.time())

            caption_text = (
                f"✅ <b>تفکیک فایل تخفیف با موفقیت انجام شد.</b>\n\n"
                f"🔢 <b>مجموع لینک‌ها در دسته‌ها:</b> <code>{total_links}</code>\n"
                + "\n".join(summary_lines)
            )

            context.user_data['admin_state'] = None
            await msg.delete()
            await context.bot.send_document(
                chat_id=user_id,
                document=file_out,
                filename=f"Categorized_Discounts_{ts}.txt",
                caption=caption_text[:1020],
                parse_mode='HTML'
            )
            await context.bot.send_message(
                chat_id=user_id,
                text="🎛 بازگشت به داشبورد مدیریت:",
                reply_markup=get_admin_keyboard()
            )
        except Exception as e:
            logging.error(f"Error splitting discount file: {e}")
            await msg.edit_text(f"❌ خطا در تفکیک فایل تخفیف: {e}")


# ==========================================
# توابع اصلی ورود با هویت یکتا، بررسی خرید و تولید لینک دائمی
# ==========================================
async def check_maintenance(update: Update) -> bool:
    maint = await redis_client.get("settings:maintenance")
    user_id = update.effective_user.id if update.effective_user else 0
    if maint == "1" and not is_admin(user_id):
        text = "⛔️ سیستم در حال حاضر موقتاً غیرفعال است."
        if update.message:
            await update.message.reply_text(text)
        else:
            await update.callback_query.message.reply_text(text)
        return True
    return False


async def start_login_process(update: Update, context: ContextTypes.DEFAULT_TYPE) -> int:
    user = update.effective_user
    await save_user_profile(user)
    if not await is_user_authorized(user.id):
        await show_main_menu(update, context)
        return ConversationHandler.END
    if await check_maintenance(update):
        return ConversationHandler.END
    allowed, quota_reason = await check_user_link_quota(user.id)
    if not allowed:
        await update.callback_query.answer("⛔️ محدودیت سهمیه یا دسترسی", show_alert=True)
        await update.callback_query.edit_message_text(
            quota_reason,
            reply_markup=get_main_keyboard(is_admin(user.id), context.user_data.get('active_tag_name')),
            parse_mode='HTML',
        )
        return ConversationHandler.END
    if not await ensure_proxies_available(context.bot, user.id, update.callback_query):
        return ConversationHandler.END
    await update.callback_query.answer()

    keys_to_clear = ['device_id', 'session_id', 'correlation_id', 'user_agent', 'session_proxy', 'phone', 'auth_data', 'admin_state', 'admin_zip_action', 'batch_collect_mode']
    for k in keys_to_clear:
        context.user_data.pop(k, None)

    kb = InlineKeyboardMarkup([[InlineKeyboardButton("🔙 انصراف و بازگشت", callback_data="cancel_action")]])
    await update.callback_query.edit_message_text(
        "📲 <b>ورود به حساب کاربری</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        "لطفاً شماره تلفن همراه مورد نظر را ارسال نمایید (مثال: <code>09123456789</code>):",
        reply_markup=kb,
        parse_mode='HTML'
    )
    return PHONE


async def request_otp(update: Update, context: ContextTypes.DEFAULT_TYPE) -> int:
    user = update.effective_user
    await save_user_profile(user)
    if not await is_user_authorized(user.id):
        await show_main_menu(update, context)
        return ConversationHandler.END
    if await check_maintenance(update):
        return ConversationHandler.END
    allowed, quota_reason = await check_user_link_quota(user.id)
    if not allowed:
        await update.message.reply_text(
            quota_reason,
            reply_markup=get_main_keyboard(is_admin(user.id), context.user_data.get('active_tag_name')),
            parse_mode='HTML',
        )
        return ConversationHandler.END
    phone = clean_digits(update.message.text)
    existing_user_link = await get_user_phone_link(user.id, phone)
    if existing_user_link:
        kb_dup = InlineKeyboardMarkup([
            [InlineKeyboardButton("➕ ثبت شماره جدید دیگر", callback_data="user_login")],
            [InlineKeyboardButton("🏠 بازگشت به صفحه اصلی", callback_data="main_menu")],
        ])
        await update.message.reply_text(
            f"⚠️ <b>لینک یکتا برای شماره <code>{html.escape(phone)}</code> قبلاً در دیتابیس اختصاصی شما ثبت شده است!</b>\n"
            f"━━━━━━━━━━━━━━━━━━━━\n"
            f"🔗 لینک اختصاصی فعلی شما:\n<code>{html.escape(existing_user_link)}</code>\n\n"
            "✨ برای حفظ یکتا بودن لینک‌های هر کاربر، از ساخت لینک تکراری برای همین شماره جلوگیری شد.",
            reply_markup=kb_dup,
            parse_mode='HTML',
            disable_web_page_preview=True,
        )
        return ConversationHandler.END

    ttl = await redis_client.ttl(f"otp_cooldown:{phone}")
    if ttl > 0:
        minutes, seconds = divmod(ttl, 60)
        time_str = f"{minutes} دقیقه و {seconds} ثانیه" if minutes > 0 else f"{seconds} ثانیه"
        await update.message.reply_text(f"⏳ پیامک به تازگی ارسال شده است.\nلطفاً <b>{time_str}</b> صبر کنید.", parse_mode='HTML')
        return PHONE

    context.user_data['phone'] = phone
    msg = await update.message.reply_text("⏳ در حال ارتباط با سرور و ارسال پیامک...")

    url = "https://apigateway.okala.com/api/voyager/C/CustomerAccount/OTPRegister"
    payload = {"mobile": phone, "deviceTypeCode": 7, "confirmTerms": True, "notRobot": False, "otpType": 0, "ValidationCodeCreateReason": 5, "OtpApp": 0, "IsAppOnly": False}

    init_device_session(context)
    context.user_data['session_proxy'] = await get_random_proxy_from_db()
    proxy_dict = context.user_data['session_proxy']
    if not proxy_dict:
        await msg.edit_text("⛔️ <b>امکان ارسال پیامک وجود ندارد!</b>\nهیچ پروکسی فعالی در سیستم ثبت نشده است. انجام عملیات بدون پروکسی مجاز نیست.", parse_mode='HTML')
        return ConversationHandler.END
    headers = get_user_headers(context)

    try:
        loop = asyncio.get_running_loop()
        response = await loop.run_in_executor(
            executor,
            lambda: requests.post(url, json=payload, headers=headers, proxies=proxy_dict, timeout=15)
        )

        await send_step_log(context.bot, update.effective_chat.id, f"گزارش ارسال پیامک ({phone})", response.status_code, response.text, proxy_dict)

        if response.status_code == 200:
            await redis_client.setex(f"otp_cooldown:{phone}", 120, "1")
            kb = InlineKeyboardMarkup([
                [InlineKeyboardButton("🔁 تغییر آی‌پی و ارسال مجدد کد", callback_data="resend_otp")],
                [InlineKeyboardButton("🔙 انصراف و بازگشت", callback_data="cancel_action")]
            ])
            await msg.edit_text("✉️ <b>کد تایید ارسال شد.</b>\nلطفاً آن را وارد کنید:", reply_markup=kb, parse_mode='HTML')
            return OTP
        else:
            await msg.edit_text("❌ خطا در ارسال پیامک. جزئیات پاسخ سرور در پیام بالا ارسال شد.", parse_mode='HTML')
            return ConversationHandler.END

    except Exception as e:
        await send_step_log(context.bot, update.effective_chat.id, f"خطای شبکه در ارسال پیامک ({phone})", "EXCEPTION", str(e), proxy_dict)
        await msg.edit_text("❌ خطا در برقراری ارتباط با سرور. لطفاً مجدداً تلاش کنید.")
        return ConversationHandler.END


async def resend_otp_callback(update: Update, context: ContextTypes.DEFAULT_TYPE) -> int:
    query = update.callback_query
    phone = context.user_data.get('phone')

    ttl = await redis_client.ttl(f"otp_cooldown:{phone}")
    if ttl > 0:
        minutes, seconds = divmod(ttl, 60)
        time_str = f"{minutes} دقیقه و {seconds} ثانیه" if minutes > 0 else f"{seconds} ثانیه"
        await query.answer(f"⏳ لطفاً {time_str} دیگر صبر کنید.", show_alert=True)
        return OTP

    await query.answer("در حال تغییر مسیر و ارسال مجدد... ⏳")

    url = "https://apigateway.okala.com/api/voyager/C/CustomerAccount/OTPRegister"
    payload = {"mobile": phone, "deviceTypeCode": 7, "confirmTerms": True, "notRobot": False, "otpType": 0, "ValidationCodeCreateReason": 5, "OtpApp": 0, "IsAppOnly": False}

    init_device_session(context)
    context.user_data['session_proxy'] = await get_random_proxy_from_db()
    proxy_dict = context.user_data['session_proxy']
    if not proxy_dict:
        await query.edit_message_text("⛔️ <b>امکان ارسال پیامک وجود ندارد!</b>\nهیچ پروکسی فعالی در سیستم ثبت نشده است. انجام عملیات بدون پروکسی مجاز نیست.", parse_mode='HTML')
        return ConversationHandler.END
    headers = get_user_headers(context)

    try:
        loop = asyncio.get_running_loop()
        response = await loop.run_in_executor(
            executor,
            lambda: requests.post(url, json=payload, headers=headers, proxies=proxy_dict, timeout=15)
        )

        await send_step_log(context.bot, query.message.chat_id, f"گزارش ارسال مجدد پیامک ({phone})", response.status_code, response.text, proxy_dict)

        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("🔁 تغییر آی‌پی و ارسال مجدد کد", callback_data="resend_otp")],
            [InlineKeyboardButton("🔙 انصراف و بازگشت", callback_data="cancel_action")]
        ])

        if response.status_code == 200:
            await redis_client.setex(f"otp_cooldown:{phone}", 60, "1")
            await query.edit_message_text("✉️ <b>کد تایید با مسیر جدید مجدداً ارسال شد.</b>\nکد را وارد کنید:", reply_markup=kb, parse_mode='HTML')
        else:
            await query.edit_message_text("❌ خطا در ارسال مجدد. گزارش سرور در پیام بالا ارسال شد.", reply_markup=kb, parse_mode='HTML')
    except Exception as e:
        await send_step_log(context.bot, query.message.chat_id, f"خطای شبکه در ارسال مجدد ({phone})", "EXCEPTION", str(e), proxy_dict)
        await query.edit_message_text("❌ خطا در اتصال به سرور هنگام ارسال مجدد.", reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ کنسل", callback_data="cancel_action")]]))

    return OTP


async def verify_otp_and_check_name(update: Update, context: ContextTypes.DEFAULT_TYPE) -> int:
    otp_code = clean_digits(update.message.text)
    phone = clean_digits(context.user_data.get('phone', ''))
    chat_id = update.effective_chat.id
    msg = await update.message.reply_text("⏳ در حال بررسی کد تایید...")

    token_url = "https://apigateway.okala.com/api/v1/accounts/tokens"
    payload = {
        "mobile_number": phone, "otp_code": otp_code, "grant_type": "customer_grant_type",
        "client_id": "customer_client_id", "client_secret": "u_M{'57j!%LI21#",
        "client_name": "customer_client_name", "device_type_code": 7,
        "scope": "offline_access", "loginDuration": 4815
    }

    headers = get_user_headers(context)
    headers["Content-Type"] = "application/x-www-form-urlencoded"
    proxy_dict = context.user_data.get('session_proxy')

    try:
        loop = asyncio.get_running_loop()
        response = await loop.run_in_executor(
            executor,
            lambda: requests.post(token_url, data=payload, headers=headers, proxies=proxy_dict, timeout=15)
        )

        if response.status_code == 200:
            auth_data = response.json()
            context.user_data['auth_data'] = auth_data
            access_token = auth_data.get("access_token")
            refresh_token = auth_data.get("refresh_token")
            user_info_summary = auth_data.get("UserInfo", {})

            await send_step_log(context.bot, chat_id, f"گزارش تایید کد و دریافت توکن ({phone})", response.status_code, user_info_summary, proxy_dict)

            if access_token:
                await redis_client.hset(f"account:{phone}", mapping={"access_token": access_token, "refresh_token": refresh_token or ""})

            has_name = user_info_summary.get("HasName", False)

            if not has_name:
                await msg.edit_text("⚙️ اکانت خام شناسایی شد. در حال ثبت نام تصادفی...")
                rand_prof = get_random_persian_profile()
                first_name, last_name = rand_prof["firstName"], rand_prof["lastName"]
                update_name_url = "https://apigateway.okala.com/api/voyager/C/CustomerAccount/UpdateCustomer"
                req_headers = get_user_headers(context)
                req_headers["Authorization"] = f"Bearer {access_token}"
                update_payload = {
                    "birthDate": "",
                    "birthDateEpoch": rand_prof["birthDateEpoch"],
                    "customerType": 0,
                    "emailAddress": "",
                    "firstName": first_name,
                    "genderCode": rand_prof["genderCode"],
                    "genderTitle": rand_prof["genderTitle"],
                    "lastName": last_name,
                    "gender": rand_prof["gender"]
                }

                try:
                    name_res = await loop.run_in_executor(
                        executor,
                        lambda: requests.post(update_name_url, json=update_payload, headers=req_headers, proxies=proxy_dict, timeout=15)
                    )
                    await send_step_log(context.bot, chat_id, f"گزارش ثبت نام خودکار ({first_name} {last_name})", name_res.status_code, name_res.text, proxy_dict)
                except Exception as ex:
                    await send_step_log(context.bot, chat_id, f"خطا در ثبت نام خودکار ({phone})", "EXCEPTION", str(ex), proxy_dict)

                if "UserInfo" in auth_data:
                    auth_data["UserInfo"]["FirstName"] = first_name
                    auth_data["UserInfo"]["LastName"] = last_name
                    auth_data["UserInfo"]["HasName"] = True
                context.user_data['auth_data'] = auth_data
                await redis_client.set(f"order_snapshot:{phone}", json.dumps({"count": 0, "latest_order_id": "", "updated_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S")}, ensure_ascii=False))
                await redis_client.set(f"order_rotated_count:{phone}", "0")

                return await generate_and_send_link(update, context, msg)

            else:
                await msg.edit_text("🔍 اکانت از قبل نام دارد. در حال بررسی دقیق سوابق خرید...")

                proxies_list = await get_all_proxies_from_db()
                api = OkalaAPI(custom_headers=get_user_headers(context), proxies_list=proxies_list)
                success, has_orders, order_count, ord_status, raw_resp = await loop.run_in_executor(
                    executor,
                    check_order_history_sync, api, access_token, proxy_dict
                )

                await send_step_log(
                    context.bot, chat_id,
                    f"گزارش بررسی سابقه خرید ({phone}) | تعداد سفارش: {order_count}",
                    ord_status, raw_resp, proxy_dict, extra_logs=api.request_logs
                )

                if not success:
                    kb = InlineKeyboardMarkup([[InlineKeyboardButton("🔙 انصراف و بازگشت", callback_data="cancel_action")]])
                    await msg.edit_text("❌ خطا در استعلام سابقه خرید از سرور اکالا.\nلطفاً گزارش بالا را بررسی کرده و مجدداً تلاش کنید.", reply_markup=kb)
                    return OTP

                # ذخیره تعداد سفارش‌های فعلی خط به عنوان مبنا تا در خریدهای بعدی (چندباره) به درستی تشخیص داده شود
                _, _, _, latest_oid_login = extract_orders_signature(ord_status, raw_resp)
                snap_login = {
                    "count": order_count if has_orders else 0,
                    "latest_order_id": latest_oid_login,
                    "updated_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S")
                }
                await redis_client.set(f"order_snapshot:{phone}", json.dumps(snap_login, ensure_ascii=False))
                await redis_client.set(f"order_rotated_count:{phone}", str(order_count if has_orders else 0))

                return await generate_and_send_link(update, context, msg)

        else:
            await send_step_log(context.bot, chat_id, f"گزارش خطای تایید کد ({phone})", response.status_code, response.text, proxy_dict)

            kb = InlineKeyboardMarkup([
                [InlineKeyboardButton("🔁 تغییر آی‌پی و ارسال مجدد کد", callback_data="resend_otp")],
                [InlineKeyboardButton("🔙 انصراف و بازگشت", callback_data="cancel_action")]
            ])
            await msg.edit_text("❌ کد وارد شده اشتباه یا منقضی است.\nجهت جزئیات، گزارش بالا را بخوانید.", reply_markup=kb, parse_mode='HTML')
            return OTP

    except Exception as e:
        await send_step_log(context.bot, chat_id, f"خطای شبکه در تایید کد ({phone})", "EXCEPTION", str(e), proxy_dict)
        kb = InlineKeyboardMarkup([[InlineKeyboardButton("❌ کنسل", callback_data="cancel_action")]])
        await msg.edit_text("❌ خطا در ارتباط اینترنتی سرور هنگام تایید کد. مجدداً تلاش کنید.", reply_markup=kb)
        return OTP


async def generate_and_send_link(update: Update, context: ContextTypes.DEFAULT_TYPE, status_msg) -> int:
    auth_data = context.user_data.get('auth_data') or {}
    phone = clean_digits(context.user_data.get('phone', 'نامشخص'))
    injection_json = format_for_injector(auth_data)
    tg_user = update.effective_user
    await save_user_profile(tg_user)

    ok, final_url, err_info = await save_user_isolated_link(
        user_id=tg_user.id,
        phone=phone,
        injection_json=injection_json,
        access_token=auth_data.get("access_token", ""),
        refresh_token=auth_data.get("refresh_token", ""),
        source="otp_login",
        tg_name=tg_user.full_name or "نامشخص",
        tg_user=tg_user.username or "",
    )

    if not ok:
        if err_info == "duplicate_phone":
            kb_dup = InlineKeyboardMarkup([
                [InlineKeyboardButton("➕ افزودن شماره جدید", callback_data="user_login")],
                [InlineKeyboardButton("📂 لینک‌های اختصاصی من", callback_data="my_isolated_links")],
                [InlineKeyboardButton("🏠 بازگشت به صفحه اصلی", callback_data="main_menu")],
            ])
            await status_msg.edit_text(
                f"⚠️ <b>شماره <code>{html.escape(phone)}</code> قبلاً در دیتابیس اختصاصی شما ثبت شده است!</b>\n"
                f"━━━━━━━━━━━━━━━━━━━━\n"
                f"🔗 لینک یکتای قبلی شما:\n<code>{html.escape(final_url)}</code>",
                reply_markup=kb_dup,
                parse_mode='HTML',
                disable_web_page_preview=True,
            )
        else:
            await status_msg.edit_text(
                err_info,
                reply_markup=get_main_keyboard(is_admin(tg_user.id), context.user_data.get('active_tag_name')),
                parse_mode='HTML',
            )
        return ConversationHandler.END

    if 'session_links' not in context.user_data:
        context.user_data['session_links'] = []
    context.user_data['session_links'].append({"phone": phone, "link": final_url})

    count = len(context.user_data['session_links'])
    q_info = await get_user_quota_info(tg_user.id)
    if is_admin(tg_user.id):
        quota_txt = "نامحدود (مدیر)"
    else:
        lim_lbl = format_quota_label(q_info["limit"])
        rem_lbl = "نامحدود ♾" if q_info["remaining"] < 0 else f"{q_info['remaining']} لینک"
        quota_txt = f"{q_info['used']} از {lim_lbl} (باقی‌مانده: {rem_lbl})"

    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("➕ افزودن شماره جدید", callback_data="user_login")],
        [InlineKeyboardButton("📥 دریافت لیست لینک‌های این نوبت", callback_data="finish_link_creation")],
        [InlineKeyboardButton("📂 لینک‌های اختصاصی من", callback_data="my_isolated_links")],
        [InlineKeyboardButton("🏠 بازگشت به صفحه اصلی", callback_data="main_menu")]
    ])

    text = (
        f"✨ <b>اتصال حساب <code>{phone}</code> با موفقیت انجام شد!</b>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"🔗 لینک اختصاصی و یکتا در دیتابیس مجزای شما ثبت گردید.\n"
        f"📦 <b>تعداد لینک‌های آماده تحویل در این نشست:</b> <code>{count}</code>\n"
        f"📊 <b>وضعیت سهمیه شما:</b> <code>{quota_txt}</code>\n\n"
        "👇 برای ثبت خط بعدی یا دریافت خروجی نهایی، یکی از گزینه‌های زیر را انتخاب کنید:"
    )
    await status_msg.edit_text(text, reply_markup=kb, parse_mode='HTML')
    return ConversationHandler.END


async def cancel_process_callback(update: Update, context: ContextTypes.DEFAULT_TYPE) -> int:
    query = update.callback_query
    await query.answer("عملیات لغو شد ❌")
    await show_main_menu(update, context)
    return ConversationHandler.END


async def fallback_global_callback(update: Update, context: ContextTypes.DEFAULT_TYPE) -> int:
    if update.callback_query:
        await core_callback(update, context)
    return ConversationHandler.END


async def cancel(update: Update, context: ContextTypes.DEFAULT_TYPE) -> int:
    await update.message.reply_text("❌ عملیات متوقف شد.")
    await show_main_menu(update, context)
    return ConversationHandler.END


# ==========================================
# راه‌اندازی اصلی
# ==========================================
CALLBACK_PATTERN = (
    r"^(admin_|auth_|quota_|batch_|addr_preset_|token_exp_|exp_|post_order_|request_bot_access$|main_menu$|"
    r"admin_panel$|finish_link_creation$|my_isolated_links$|my_discounts$|my_tags$|show_tag_)"
)


async def main():
    BOT_TOKEN = os.environ.get("BOT_TOKEN")
    if not BOT_TOKEN:
        logging.error("BOT_TOKEN environment variable is missing.")
        return

    application = Application.builder().token(BOT_TOKEN).build()
    await start_web_server(application.bot)

    # انتقال خودکار و یک‌باره لینک‌های قبلی کاربران به دیتابیس مجزای هر کاربر و اعمال در سهمیه
    await migrate_legacy_links_to_user_dbs(force=False)

    conv_handler = ConversationHandler(
        entry_points=[
            CallbackQueryHandler(start_login_process, pattern="^user_login$"),
            CallbackQueryHandler(ask_tag_name, pattern="^set_tag$"),
            CallbackQueryHandler(ask_search_query, pattern="^search_links$")
        ],
        states={
            PHONE: [
                MessageHandler(filters.TEXT & ~filters.COMMAND, request_otp),
            ],
            OTP: [
                MessageHandler(filters.TEXT & ~filters.COMMAND, verify_otp_and_check_name),
                CallbackQueryHandler(resend_otp_callback, pattern="^resend_otp$"),
            ],
            ASK_TAG: [
                MessageHandler(filters.TEXT & ~filters.COMMAND, receive_tag_name),
                CallbackQueryHandler(clear_active_tag_callback, pattern="^clear_active_tag$")
            ],
            ASK_SEARCH: [
                MessageHandler(filters.TEXT & ~filters.COMMAND, receive_search_query)
            ]
        },
        fallbacks=[
            CommandHandler('start', show_main_menu),
            CommandHandler('admin', admin_command),
            CommandHandler('cancel', cancel),
            CallbackQueryHandler(cancel_process_callback, pattern="^cancel_action$"),
            CallbackQueryHandler(fallback_global_callback, pattern=CALLBACK_PATTERN)
        ],
        allow_reentry=True
    )
    application.add_handler(conv_handler)

    application.add_handler(CommandHandler('start', show_main_menu))
    application.add_handler(CommandHandler('admin', admin_command))
    application.add_handler(CommandHandler('start_zip', trigger_batch_processing))
    application.add_handler(CommandHandler('start_batch', trigger_batch_processing))

    application.add_handler(MessageHandler(filters.Document.FileExtension("zip"), handle_zip_upload))
    application.add_handler(CallbackQueryHandler(core_callback, pattern=CALLBACK_PATTERN))
    application.add_handler(
        MessageHandler(
            (filters.TEXT & ~filters.COMMAND) | filters.Document.FileExtension("txt") | filters.Document.FileExtension("json"),
            handle_admin_text_document
        )
    )

    await application.initialize()
    await application.start()
    await application.updater.start_polling()

    # راه‌اندازی سرویس چرخش خودکار توکن‌ها در پس‌زمینه
    asyncio.create_task(auto_refresh_background_task(application.bot))
    asyncio.create_task(auto_post_order_monitor_task(application.bot))

    logging.info("System initialized successfully with Auto-Refresh background task.")
    stop_signal = asyncio.Event()
    await stop_signal.wait()


if __name__ == '__main__':
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        pass
