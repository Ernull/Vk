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
import hmac
import hashlib
import secrets
import csv
from collections import Counter
from urllib.parse import urlparse, quote, unquote, parse_qsl
from datetime import datetime, timedelta
import redis.asyncio as redis
from concurrent.futures import ThreadPoolExecutor
from aiohttp import web
from telegram import Update, InlineKeyboardMarkup, InlineKeyboardButton, WebAppInfo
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
warnings.filterwarnings("ignore", message=".*per_message.*", category=UserWarning)

logging.basicConfig(format='%(asctime)s - %(name)s - %(levelname)s - %(message)s', level=logging.INFO)

REDIS_URL = os.environ.get("REDIS_URL", "redis://localhost:6379")
redis_client = redis.Redis.from_url(REDIS_URL, decode_responses=True, max_connections=50)

WEB_DOMAIN = os.environ.get("WEB_DOMAIN", "http://localhost:8080").rstrip('/')
ADMIN_IDS = [int(aid.strip()) for aid in os.environ.get("ADMIN_ID", "0").split(",") if aid.strip().isdigit() and int(aid.strip()) > 0]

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
    """بررسی مجوز استفاده از ربات (الزام تایید توسط ادمین، عدم مسدودیت و عدم انقضا)"""
    if is_admin(user_id):
        return True
    if await is_user_blocked(user_id):
        return False
    if await is_user_expired(user_id):
        return False
    return bool(await redis_client.sismember("authorized_users", str(user_id)))


async def save_user_profile(tg_user) -> None:
    """ذخیره مشخصات کاربر در دیتابیس برای نمایش در پنل مدیریت سهمیه"""
    if not tg_user:
        return
    try:
        uid = tg_user.id
        now_seen = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        await redis_client.hset(
            f"user_profile:{uid}",
            mapping={
                "name": (tg_user.full_name or "بدون نام").strip(),
                "username": (tg_user.username or "").strip(),
                "last_seen": now_seen,
            },
        )
        await redis_client.hsetnx(f"user_profile:{uid}", "first_seen", now_seen)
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
    uid_set = set(aid for aid in ADMIN_IDS if aid > 0)
    try:
        for s_key in ("authorized_users", "blocked_users", "quota:active_creators"):
            members = await redis_client.smembers(s_key)
            for m in members:
                if str(m).isdigit() and int(m) > 0:
                    uid_set.add(int(m))
        for pattern, prefix in (
            ("user_quota:*", "user_quota:"),
            ("user_profile:*", "user_profile:"),
            ("user_perms:*", "user_perms:"),
            ("user_usage:*", "user_usage:"),
        ):
            keys = await redis_client.keys(pattern)
            for k in keys:
                tail = k.replace(prefix, "").strip()
                if tail.isdigit() and int(tail) > 0:
                    uid_set.add(int(tail))
        pending_map = await redis_client.hgetall("pending_access_requests")
        for pm_k in pending_map.keys():
            if str(pm_k).isdigit() and int(pm_k) > 0:
                uid_set.add(int(pm_k))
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
    executor_uid: int = 0,
    include_technical_logs: bool = True,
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
        exec_name = ""
        if executor_uid:
            prof = await get_user_profile(executor_uid)
            exec_name = prof.get("name", "")
        log_record = {
            "timestamp": now_str,
            "source_title": source_title,
            "user_id": int(executor_uid or 0),
            "user_name": exec_name,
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
        await redis_client.ltrim("logs:discount_checks", 0, 199)
    except Exception as e:
        logging.error(f"Error persisting discount check log record: {e}")

    # برای کاربران عادی فقط خلاصه تمیز بدون جزئیات پروکسی و لاگ خام HTTP ارسال شود
    if not include_technical_logs:
        user_summary = (
            f"📋 <b>خلاصه نهایی بررسی تخفیف‌ها</b>\n"
            f"━━━━━━━━━━━━━━━━━━━━\n"
            f"⏱ <b>مدت اجرا:</b> <code>{duration_str}</code>\n"
            f"👥 <b>کل بررسی‌شده:</b> <code>{total_checked}</code>\n"
            f"🎁 <b>دارای تخفیف:</b> <code>{with_discount}</code> (<code>{total_vouchers}</code> کد)\n"
            f"➖ <b>بدون تخفیف:</b> <code>{without_discount}</code>\n"
            f"♻️ <b>تازه‌سازی موفق توکن:</b> <code>{refreshed_ok}</code>\n"
            f"🔒 <b>منقضی / نامعتبر:</b> <code>{expired_401 + no_token_or_uuid}</code> | "
            f"⚠️ <b>خطای موقت:</b> <code>{api_errors}</code>"
        )
        try:
            await bot.send_message(chat_id=chat_id, text=user_summary, parse_mode='HTML')
        except Exception as e:
            logging.error(f"Error sending user discount summary message: {e}")
        return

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

    if not is_admin(chat_id):
        if query:
            try:
                await query.answer("⛔️ سرویس موقتاً در دسترس نیست. لطفاً به مدیریت اطلاع دهید.", show_alert=True)
            except Exception:
                pass
        kb = InlineKeyboardMarkup([[InlineKeyboardButton("🏠 بازگشت به منوی اصلی", callback_data="main_menu")]])
        err_text = (
            "⛔️ <b>سرویس موقتاً آماده نیست</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n"
            "در حال حاضر امکان اجرای این بررسی وجود ندارد. لطفاً دقایقی دیگر تلاش کنید یا به مدیریت اطلاع دهید."
        )
    else:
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
            if not is_auto_cycle:
                await ensure_proxies_available(bot, chat_id)
            return
        api = OkalaAPI(proxies_list=proxies_list)
        ts = int(time.time())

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
    if mode == 'user_discount_check':
        text += "\n" + await get_discount_collector_hint(chat_id)
        kb = await get_discount_collector_keyboard_for_user(chat_id, queue)
    else:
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
    if not is_admin(chat_id):
        if mode in ADMIN_ONLY_BATCH_MODES:
            await bot.send_message(chat_id=chat_id, text="⛔️ فقط مدیر سامانه مجاز به اجرای این عملیات است.")
            return
        perm_key = BATCH_MODE_TO_PERM.get(mode)
        if perm_key:
            ok_acc, reason_acc = await check_user_feature_access(chat_id, perm_key)
            if not ok_acc:
                await bot.send_message(
                    chat_id=chat_id,
                    text=reason_acc,
                    reply_markup=await get_main_keyboard_for_user(chat_id),
                    parse_mode='HTML',
                )
                return
        if mode == 'user_discount_check':
            if chat_id in _active_discount_users:
                await bot.send_message(
                    chat_id=chat_id,
                    text="⏳ یک بررسی تخفیف هم‌اکنون برای شما در حال اجرا یا در صف است. لطفاً تا پایان آن صبر کنید.",
                )
                return
            _active_discount_users.add(chat_id)
    try:
        return await _process_user_submitted_targets_batch_impl(bot, chat_id, mode, batch_items, addr_config, addr_desc)
    finally:
        _active_discount_users.discard(chat_id)


async def _process_user_submitted_targets_batch_impl(bot, chat_id: int, mode: str, batch_items: list, addr_config: dict = None, addr_desc: str = ""):
    ts = int(time.time())
    title = BATCH_MODE_TITLES.get(mode, "پردازش دسته‌ای اکانت‌های ارسالی")
    discount_trunc_notice = "" 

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
            if is_admin(chat_id):
                await bot.send_message(chat_id=chat_id, text="🎛 بازگشت به داشبورد مدیریت:", reply_markup=get_admin_keyboard())
            else:
                await bot.send_message(chat_id=chat_id, text="🏠 بازگشت به منوی اصلی:", reply_markup=await get_main_keyboard_for_user(chat_id))
            return

        if mode == 'user_discount_check' and not is_admin(chat_id):
            ok_lim, allowed_cnt, lim_msg = await check_user_discount_limits(chat_id, len(all_targets))
            if not ok_lim:
                try:
                    await live_msg.edit_text(lim_msg, parse_mode='HTML')
                except Exception:
                    await bot.send_message(chat_id=chat_id, text=lim_msg, parse_mode='HTML')
                await bot.send_message(chat_id=chat_id, text="🏠 بازگشت به منوی اصلی:", reply_markup=await get_main_keyboard_for_user(chat_id))
                return
            if allowed_cnt < len(all_targets):
                all_targets = all_targets[:allowed_cnt]
                discount_trunc_notice = lim_msg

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
        if is_admin(chat_id):
            phone_to_latest_link = await build_phone_to_link_map()
        else:
            _u_iso = await get_user_isolated_links(chat_id)
            phone_to_latest_link = {
                clean_digits(str(r.get("phone") or "")): r.get("link", "")
                for r in _u_iso if r.get("phone") and r.get("link")
            }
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

                            if acc_tok and acc_tok != old_acc:
                                await _persist_refreshed_token_scoped(chat_id, phone, local_lid, acc_tok, ref_tok, data)

                        link_out = await _resolve_link_scoped(chat_id, phone, orig_url, phone_to_latest_link, data, create_if_missing=False)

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

                            if acc_tok != old_acc:
                                await _persist_refreshed_token_scoped(chat_id, phone, local_lid, acc_tok, ref_tok, data)

                            async with lock:
                                disc_status_counter[str(status)] += 1

                            if valid_vouchers:
                                link_out = await _resolve_link_scoped(chat_id, phone, orig_url, phone_to_latest_link, data, create_if_missing=True)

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

                        if acc_tok != old_acc:
                            await _persist_refreshed_token_scoped(chat_id, phone, local_lid, acc_tok, ref_tok, data)

                        link_out = await _resolve_link_scoped(chat_id, phone, orig_url, phone_to_latest_link, data, create_if_missing=True)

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

                        if acc_tok != old_acc:
                            await _persist_refreshed_token_scoped(chat_id, phone, local_lid, acc_tok, ref_tok, data)

                        link_out = await _resolve_link_scoped(chat_id, phone, orig_url, phone_to_latest_link, data, create_if_missing=True)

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

                            await _persist_refreshed_token_scoped(chat_id, phone, local_lid, acc_tok, ref_tok, data)
                            if local_lid:
                                link_out = orig_url
                            else:
                                link_out = await _resolve_link_scoped(chat_id, phone, orig_url, phone_to_latest_link, data, create_if_missing=False)
                                if link_out and '/acc/' in link_out:
                                    ex_lid = link_out.split('/acc/')[-1].strip()
                                    await redis_client.set(f"acc_link:{ex_lid}", json.dumps(data, ensure_ascii=False))
                                else:
                                    link_out = await _resolve_link_scoped(chat_id, phone, orig_url, phone_to_latest_link, data, create_if_missing=True)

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
                + (f"\n{discount_trunc_notice}" if discount_trunc_notice else "")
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
            await record_user_discount_usage(chat_id, total_targets, len(discount_results))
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
                executor_uid=chat_id,
                include_technical_logs=is_admin(chat_id),
            )
        elif is_admin(chat_id):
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
        if is_admin(chat_id):
            await bot.send_message(chat_id=chat_id, text="🎛 بازگشت به داشبورد مدیریت:", reply_markup=get_admin_keyboard())
        else:
            await bot.send_message(chat_id=chat_id, text="🏠 بازگشت به منوی اصلی:", reply_markup=await get_main_keyboard_for_user(chat_id))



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

    if not is_admin(user_id):
        if mode in ADMIN_ONLY_BATCH_MODES:
            await context.bot.send_message(chat_id=user_id, text="⛔️ فقط مدیر سامانه مجاز به اجرای این عملیات است.")
            return
        perm_key = BATCH_MODE_TO_PERM.get(mode)
        if perm_key:
            ok_acc, reason_acc = await check_user_feature_access(user_id, perm_key)
            if not ok_acc:
                await context.bot.send_message(
                    chat_id=user_id,
                    text=reason_acc,
                    reply_markup=await get_main_keyboard_for_user(user_id),
                    parse_mode='HTML',
                )
                return

    if mode == 'zip_to_link':
        asyncio.create_task(process_batch_zips_to_links(context.bot, user_id, queue))
    elif mode == 'admin_zip_delete_db':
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

    if not context.user_data.get('batch_collect_mode'):
        if is_admin(user_id):
            action = context.user_data.get('admin_zip_action', 'zip_to_link')
            context.user_data['batch_collect_mode'] = 'user_discount_check' if action == 'zip_discount_check' else 'zip_to_link'
        else:
            ok_disc, reason_disc = await check_user_feature_access(user_id, 'can_discount_check')
            if ok_disc:
                context.user_data['batch_collect_mode'] = 'user_discount_check'
            else:
                ok_z2l, _ = await check_user_feature_access(user_id, 'can_zip_to_link')
                if ok_z2l:
                    context.user_data['batch_collect_mode'] = 'zip_to_link'
                else:
                    await update.message.reply_text(reason_disc, parse_mode='HTML')
                    return
    elif not is_admin(user_id):
        cur_mode = context.user_data.get('batch_collect_mode')
        perm_key = BATCH_MODE_TO_PERM.get(cur_mode)
        if cur_mode in ADMIN_ONLY_BATCH_MODES:
            context.user_data['batch_collect_mode'] = None
            await update.message.reply_text("⛔️ فقط مدیر سامانه مجاز به اجرای این عملیات است.")
            return
        if perm_key:
            ok_m, reason_m = await check_user_feature_access(user_id, perm_key)
            if not ok_m:
                context.user_data['batch_collect_mode'] = None
                await update.message.reply_text(reason_m, parse_mode='HTML')
                return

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


# ==========================================
# سیستم کنترل دسترسی (RBAC)، محدودیت چکر تخفیف، پنل وب و مینی‌اپ تلگرام (ویژه ادمین)
# ==========================================

RUNTIME_BOT_TOKEN = ""
RUNTIME_BOT = None
WEB_SESSION_TTL = int(os.environ.get("WEB_SESSION_TTL", "86400"))
WEB_MAGIC_TTL = int(os.environ.get("WEB_MAGIC_TTL", "300"))
WEB_INITDATA_MAX_AGE = int(os.environ.get("WEB_INITDATA_MAX_AGE", "3600"))
WEB_AUTH_RL_MAX = 20
WEB_AUTH_RL_WINDOW = 600

_active_discount_users = set()
_magic_token_lock = asyncio.Lock()

DEFAULT_USER_PERMS = {
    "can_login": True,
    "can_discount_check": True,
    "can_my_links": True,
    "can_order_check": False,
    "can_zip_to_link": False,
    "can_profile_update": False,
    "can_token_exp": False,
    "can_address_tools": False,
    "can_tags": False,
    "can_search": False,
}

PERM_LABELS_FA = {
    "can_login": "ورود و ساخت لینک (OTP)",
    "can_discount_check": "چکر تخفیف",
    "can_my_links": "لینک‌های اختصاصی من",
    "can_order_check": "استعلام سابقه خرید",
    "can_zip_to_link": "تبدیل انبوه ZIP به لینک",
    "can_profile_update": "بروزرسانی پروفایل",
    "can_token_exp": "بررسی انقضای توکن",
    "can_address_tools": "ساخت آدرس",
    "can_tags": "برچسب‌گذاری نشست",
    "can_search": "جستجو در لینک‌های خود",
}

BATCH_MODE_TO_PERM = {
    "user_discount_check": "can_discount_check",
    "user_check_orders": "can_order_check",
    "zip_to_link": "can_zip_to_link",
    "user_update_profile": "can_profile_update",
    "user_check_token_exp_fast": "can_token_exp",
    "user_check_token_exp_online": "can_token_exp",
    "user_create_address": "can_address_tools",
}

ADMIN_ONLY_BATCH_MODES = {
    "admin_zip_delete_db",
    "user_post_order_relink",
}

# ADMIN_PANEL_HTML در زمان ساخت فایل از قالب فشرده‌شده Base64 بارگذاری می‌شود
ADMIN_PANEL_HTML_B64 = """
PCFET0NUWVBFIGh0bWw+CjxodG1sIGxhbmc9ImZhIiBkaXI9InJ0bCIgZGF0YS10aGVtZT0iZGFyayI+CjxoZWFkPgogIDxtZXRhIGNoYXJzZXQ9IlVURi04
IiAvPgogIDxtZXRhIG5hbWU9InZpZXdwb3J0IiBjb250ZW50PSJ3aWR0aD1kZXZpY2Utd2lkdGgsIGluaXRpYWwtc2NhbGU9MS4wLCBtYXhpbXVtLXNjYWxl
PTEuMCwgdXNlci1zY2FsYWJsZT1ubywgdmlld3BvcnQtZml0PWNvdmVyIiAvPgogIDx0aXRsZT7ZvtmG2YQg2YXYr9uM2LHbjNiqINiz2KfZhdin2YbZhzwv
dGl0bGU+CiAgPHNjcmlwdCBzcmM9Imh0dHBzOi8vdGVsZWdyYW0ub3JnL2pzL3RlbGVncmFtLXdlYi1hcHAuanMiPjwvc2NyaXB0PgogIDxsaW5rIHJlbD0i
cHJlY29ubmVjdCIgaHJlZj0iaHR0cHM6Ly9mb250cy5nb29nbGVhcGlzLmNvbSIgLz4KICA8bGluayByZWw9InByZWNvbm5lY3QiIGhyZWY9Imh0dHBzOi8v
Zm9udHMuZ3N0YXRpYy5jb20iIGNyb3Nzb3JpZ2luIC8+CiAgPGxpbmsgaHJlZj0iaHR0cHM6Ly9mb250cy5nb29nbGVhcGlzLmNvbS9jc3MyP2ZhbWlseT1W
YXppcm1hdG46d2dodEA0MDA7NTAwOzYwMDs3MDA7ODAwJmRpc3BsYXk9c3dhcCIgcmVsPSJzdHlsZXNoZWV0IiAvPgogIDxzdHlsZT4KICAgIDpyb290IHsK
ICAgICAgLS1iZzogIzBiMTAxYjsKICAgICAgLS1iZy1zb2Z0OiAjMTExODI3OwogICAgICAtLWNhcmQ6ICMxNTFlMzA7CiAgICAgIC0tY2FyZC1ob3Zlcjog
IzFiMjYzZDsKICAgICAgLS1pbnB1dDogIzBlMTUyNDsKICAgICAgLS1ib3JkZXI6IHJnYmEoMTQ4LCAxNjMsIDE4NCwgMC4xNik7CiAgICAgIC0tYm9yZGVy
LXN0cm9uZzogcmdiYSgxNDgsIDE2MywgMTg0LCAwLjI4KTsKICAgICAgLS10ZXh0OiAjZjFmNWY5OwogICAgICAtLXRleHQtbXV0ZWQ6ICM5NGEzYjg7CiAg
ICAgIC0tcHJpbWFyeTogIzYzNjZmMTsKICAgICAgLS1wcmltYXJ5LWhvdmVyOiAjNGY0NmU1OwogICAgICAtLXByaW1hcnktc29mdDogcmdiYSg5OSwgMTAy
LCAyNDEsIDAuMTYpOwogICAgICAtLXN1Y2Nlc3M6ICMxMGI5ODE7CiAgICAgIC0tc3VjY2Vzcy1zb2Z0OiByZ2JhKDE2LCAxODUsIDEyOSwgMC4xNik7CiAg
ICAgIC0td2FybmluZzogI2Y1OWUwYjsKICAgICAgLS13YXJuaW5nLXNvZnQ6IHJnYmEoMjQ1LCAxNTgsIDExLCAwLjE2KTsKICAgICAgLS1kYW5nZXI6ICNm
NDNmNWU7CiAgICAgIC0tZGFuZ2VyLXNvZnQ6IHJnYmEoMjQ0LCA2MywgOTQsIDAuMTYpOwogICAgICAtLWluZm86ICMzOGJkZjg7CiAgICAgIC0taW5mby1z
b2Z0OiByZ2JhKDU2LCAxODksIDI0OCwgMC4xNik7CiAgICAgIC0tc2hhZG93OiAwIDEycHggMzJweCByZ2JhKDAsIDAsIDAsIDAuMzUpOwogICAgICAtLXJh
ZGl1czogMTRweDsKICAgICAgLS1yYWRpdXMtc206IDEwcHg7CiAgICAgIC0tc2lkZWJhci13OiAyNTJweDsKICAgICAgLS1oZWFkZXItaDogNjBweDsKICAg
ICAgLS1ibmF2LWg6IDY0cHg7CiAgICB9CgogICAgW2RhdGEtdGhlbWU9ImxpZ2h0Il0gewogICAgICAtLWJnOiAjZjFmNWY5OwogICAgICAtLWJnLXNvZnQ6
ICNmZmZmZmY7CiAgICAgIC0tY2FyZDogI2ZmZmZmZjsKICAgICAgLS1jYXJkLWhvdmVyOiAjZjhmYWZjOwogICAgICAtLWlucHV0OiAjZjhmYWZjOwogICAg
ICAtLWJvcmRlcjogcmdiYSgxNSwgMjMsIDQyLCAwLjEpOwogICAgICAtLWJvcmRlci1zdHJvbmc6IHJnYmEoMTUsIDIzLCA0MiwgMC4yKTsKICAgICAgLS10
ZXh0OiAjMGYxNzJhOwogICAgICAtLXRleHQtbXV0ZWQ6ICM2NDc0OGI7CiAgICAgIC0tcHJpbWFyeTogIzRmNDZlNTsKICAgICAgLS1wcmltYXJ5LWhvdmVy
OiAjNDMzOGNhOwogICAgICAtLXByaW1hcnktc29mdDogcmdiYSg3OSwgNzAsIDIyOSwgMC4xKTsKICAgICAgLS1zdWNjZXNzOiAjMDU5NjY5OwogICAgICAt
LXN1Y2Nlc3Mtc29mdDogcmdiYSg1LCAxNTAsIDEwNSwgMC4xMik7CiAgICAgIC0td2FybmluZzogI2Q5NzcwNjsKICAgICAgLS13YXJuaW5nLXNvZnQ6IHJn
YmEoMjE3LCAxMTksIDYsIDAuMTIpOwogICAgICAtLWRhbmdlcjogI2UxMWQ0ODsKICAgICAgLS1kYW5nZXItc29mdDogcmdiYSgyMjUsIDI5LCA3MiwgMC4x
MSk7CiAgICAgIC0taW5mbzogIzAyODRjNzsKICAgICAgLS1pbmZvLXNvZnQ6IHJnYmEoMiwgMTMyLCAxOTksIDAuMTIpOwogICAgICAtLXNoYWRvdzogMCAx
MHB4IDI2cHggcmdiYSgxNSwgMjMsIDQyLCAwLjA4KTsKICAgIH0KCiAgICAqIHsgYm94LXNpemluZzogYm9yZGVyLWJveDsgLXdlYmtpdC10YXAtaGlnaGxp
Z2h0LWNvbG9yOiB0cmFuc3BhcmVudDsgfQogICAgaHRtbCwgYm9keSB7CiAgICAgIG1hcmdpbjogMDsgcGFkZGluZzogMDsKICAgICAgZm9udC1mYW1pbHk6
ICdWYXppcm1hdG4nLCBUYWhvbWEsIHN5c3RlbS11aSwgLWFwcGxlLXN5c3RlbSwgc2Fucy1zZXJpZjsKICAgICAgYmFja2dyb3VuZDogdmFyKC0tYmcpOwog
ICAgICBjb2xvcjogdmFyKC0tdGV4dCk7CiAgICAgIG1pbi1oZWlnaHQ6IDEwMHZoOwogICAgICBmb250LXNpemU6IDE0cHg7CiAgICAgIGxpbmUtaGVpZ2h0
OiAxLjU1OwogICAgICBvdmVyZmxvdy14OiBoaWRkZW47CiAgICB9CiAgICBidXR0b24sIGlucHV0LCBzZWxlY3QsIHRleHRhcmVhIHsgZm9udC1mYW1pbHk6
IGluaGVyaXQ7IGZvbnQtc2l6ZTogMTMuNXB4OyBjb2xvcjogaW5oZXJpdDsgfQogICAgYnV0dG9uIHsgY3Vyc29yOiBwb2ludGVyOyBib3JkZXI6IG5vbmU7
IGJhY2tncm91bmQ6IG5vbmU7IH0KICAgIC5tb25vIHsgZm9udC1mYW1pbHk6IHVpLW1vbm9zcGFjZSwgU0ZNb25vLVJlZ3VsYXIsIE1lbmxvLCBDb25zb2xh
cywgbW9ub3NwYWNlOyBkaXJlY3Rpb246IGx0cjsgdW5pY29kZS1iaWRpOiBlbWJlZDsgfQogICAgLmhpZGRlbiB7IGRpc3BsYXk6IG5vbmUgIWltcG9ydGFu
dDsgfQoKICAgIC8qIEF1dGggR2F0ZSAqLwogICAgI2F1dGhHYXRlIHsKICAgICAgbWluLWhlaWdodDogMTAwdmg7CiAgICAgIGRpc3BsYXk6IGZsZXg7IGFs
aWduLWl0ZW1zOiBjZW50ZXI7IGp1c3RpZnktY29udGVudDogY2VudGVyOwogICAgICBwYWRkaW5nOiAyMHB4OwogICAgICBiYWNrZ3JvdW5kOiByYWRpYWwt
Z3JhZGllbnQoY2lyY2xlIGF0IDIwJSAyMCUsIHJnYmEoOTksMTAyLDI0MSwwLjE4KSwgdHJhbnNwYXJlbnQgNDUlKSwKICAgICAgICAgICAgICAgICAgcmFk
aWFsLWdyYWRpZW50KGNpcmNsZSBhdCA4MCUgODAlLCByZ2JhKDE2LDE4NSwxMjksMC4xNCksIHRyYW5zcGFyZW50IDQ1JSksCiAgICAgICAgICAgICAgICAg
IHZhcigtLWJnKTsKICAgIH0KICAgIC5hdXRoLWNhcmQgewogICAgICB3aWR0aDogMTAwJTsgbWF4LXdpZHRoOiA0MjBweDsKICAgICAgYmFja2dyb3VuZDog
dmFyKC0tY2FyZCk7CiAgICAgIGJvcmRlcjogMXB4IHNvbGlkIHZhcigtLWJvcmRlcik7CiAgICAgIGJvcmRlci1yYWRpdXM6IDIwcHg7CiAgICAgIHBhZGRp
bmc6IDMycHggMjRweDsKICAgICAgdGV4dC1hbGlnbjogY2VudGVyOwogICAgICBib3gtc2hhZG93OiB2YXIoLS1zaGFkb3cpOwogICAgfQogICAgLmF1dGgt
aWNvbiB7CiAgICAgIHdpZHRoOiA2OHB4OyBoZWlnaHQ6IDY4cHg7IGJvcmRlci1yYWRpdXM6IDE4cHg7CiAgICAgIG1hcmdpbjogMCBhdXRvIDE2cHg7CiAg
ICAgIGRpc3BsYXk6IGZsZXg7IGFsaWduLWl0ZW1zOiBjZW50ZXI7IGp1c3RpZnktY29udGVudDogY2VudGVyOwogICAgICBmb250LXNpemU6IDMwcHg7CiAg
ICAgIGJhY2tncm91bmQ6IHZhcigtLXByaW1hcnktc29mdCk7CiAgICAgIGJvcmRlcjogMXB4IHNvbGlkIHJnYmEoOTksMTAyLDI0MSwwLjM1KTsKICAgIH0K
ICAgIC5hdXRoLWNhcmQgaDEgeyBtYXJnaW46IDAgMCA4cHg7IGZvbnQtc2l6ZTogMjBweDsgZm9udC13ZWlnaHQ6IDgwMDsgfQogICAgLmF1dGgtY2FyZCBw
IHsgbWFyZ2luOiAwIDAgMThweDsgY29sb3I6IHZhcigtLXRleHQtbXV0ZWQpOyBmb250LXNpemU6IDEzLjVweDsgfQogICAgLnNwaW5uZXIgewogICAgICB3
aWR0aDogMzRweDsgaGVpZ2h0OiAzNHB4OyBib3JkZXItcmFkaXVzOiA1MCU7CiAgICAgIGJvcmRlcjogM3B4IHNvbGlkIHZhcigtLWJvcmRlcik7CiAgICAg
IGJvcmRlci10b3AtY29sb3I6IHZhcigtLXByaW1hcnkpOwogICAgICBhbmltYXRpb246IHNwaW4gMC44cyBsaW5lYXIgaW5maW5pdGU7CiAgICAgIG1hcmdp
bjogMTJweCBhdXRvOwogICAgfQogICAgQGtleWZyYW1lcyBzcGluIHsgdG8geyB0cmFuc2Zvcm06IHJvdGF0ZSgzNjBkZWcpOyB9IH0KCiAgICAvKiBTaGVs
bCAqLwogICAgLmFwcC1zaGVsbCB7IGRpc3BsYXk6IGZsZXg7IG1pbi1oZWlnaHQ6IDEwMHZoOyB9CgogICAgLnNpZGViYXIgewogICAgICBwb3NpdGlvbjog
Zml4ZWQ7IHRvcDogMDsgcmlnaHQ6IDA7IGJvdHRvbTogMDsKICAgICAgd2lkdGg6IHZhcigtLXNpZGViYXItdyk7CiAgICAgIGJhY2tncm91bmQ6IHZhcigt
LWJnLXNvZnQpOwogICAgICBib3JkZXItbGVmdDogMXB4IHNvbGlkIHZhcigtLWJvcmRlcik7CiAgICAgIGRpc3BsYXk6IGZsZXg7IGZsZXgtZGlyZWN0aW9u
OiBjb2x1bW47CiAgICAgIHotaW5kZXg6IDQwOwogICAgICBwYWRkaW5nOiAxNnB4IDEycHg7CiAgICAgIHRyYW5zaXRpb246IHRyYW5zZm9ybSAwLjIycyBl
YXNlOwogICAgfQogICAgLmJyYW5kIHsKICAgICAgZGlzcGxheTogZmxleDsgYWxpZ24taXRlbXM6IGNlbnRlcjsgZ2FwOiAxMHB4OwogICAgICBwYWRkaW5n
OiA2cHggMTBweCAxNnB4OwogICAgICBib3JkZXItYm90dG9tOiAxcHggc29saWQgdmFyKC0tYm9yZGVyKTsKICAgICAgbWFyZ2luLWJvdHRvbTogMTJweDsK
ICAgIH0KICAgIC5icmFuZC1sb2dvIHsKICAgICAgd2lkdGg6IDM4cHg7IGhlaWdodDogMzhweDsgYm9yZGVyLXJhZGl1czogMTJweDsKICAgICAgYmFja2dy
b3VuZDogbGluZWFyLWdyYWRpZW50KDEzNWRlZywgIzYzNjZmMSwgIzEwYjk4MSk7CiAgICAgIGRpc3BsYXk6IGZsZXg7IGFsaWduLWl0ZW1zOiBjZW50ZXI7
IGp1c3RpZnktY29udGVudDogY2VudGVyOwogICAgICBmb250LXdlaWdodDogODAwOyBmb250LXNpemU6IDE4cHg7IGNvbG9yOiAjZmZmOyBmbGV4LXNocmlu
azogMDsKICAgIH0KICAgIC5icmFuZC10aXRsZSB7IGZvbnQtd2VpZ2h0OiA4MDA7IGZvbnQtc2l6ZTogMTVweDsgfQogICAgLmJyYW5kLXN1YiB7IGZvbnQt
c2l6ZTogMTFweDsgY29sb3I6IHZhcigtLXRleHQtbXV0ZWQpOyB9CgogICAgLm5hdi1saXN0IHsgZmxleDogMTsgZGlzcGxheTogZmxleDsgZmxleC1kaXJl
Y3Rpb246IGNvbHVtbjsgZ2FwOiA0cHg7IG92ZXJmbG93LXk6IGF1dG87IH0KICAgIC5uYXYtaXRlbSB7CiAgICAgIGRpc3BsYXk6IGZsZXg7IGFsaWduLWl0
ZW1zOiBjZW50ZXI7IGdhcDogMTBweDsKICAgICAgcGFkZGluZzogMTBweCAxMnB4OyBib3JkZXItcmFkaXVzOiAxMXB4OwogICAgICBjb2xvcjogdmFyKC0t
dGV4dC1tdXRlZCk7IGZvbnQtd2VpZ2h0OiA2MDA7CiAgICAgIHRleHQtYWxpZ246IHJpZ2h0OyB0cmFuc2l0aW9uOiBhbGwgMC4xNXMgZWFzZTsKICAgICAg
cG9zaXRpb246IHJlbGF0aXZlOwogICAgfQogICAgLm5hdi1pdGVtOmhvdmVyIHsgYmFja2dyb3VuZDogdmFyKC0tY2FyZCk7IGNvbG9yOiB2YXIoLS10ZXh0
KTsgfQogICAgLm5hdi1pdGVtLmFjdGl2ZSB7IGJhY2tncm91bmQ6IHZhcigtLXByaW1hcnktc29mdCk7IGNvbG9yOiB2YXIoLS1wcmltYXJ5KTsgfQogICAg
Lm5hdi1pdGVtIC5pY28geyBmb250LXNpemU6IDE3cHg7IHdpZHRoOiAyMnB4OyB0ZXh0LWFsaWduOiBjZW50ZXI7IH0KICAgIC5uYXYtYmFkZ2UgewogICAg
ICBtYXJnaW4tcmlnaHQ6IGF1dG87CiAgICAgIGJhY2tncm91bmQ6IHZhcigtLWRhbmdlcik7IGNvbG9yOiAjZmZmOwogICAgICBmb250LXNpemU6IDExcHg7
IGZvbnQtd2VpZ2h0OiA3MDA7CiAgICAgIG1pbi13aWR0aDogMjBweDsgaGVpZ2h0OiAyMHB4OyBwYWRkaW5nOiAwIDZweDsKICAgICAgYm9yZGVyLXJhZGl1
czogOTk5cHg7CiAgICAgIGRpc3BsYXk6IGlubGluZS1mbGV4OyBhbGlnbi1pdGVtczogY2VudGVyOyBqdXN0aWZ5LWNvbnRlbnQ6IGNlbnRlcjsKICAgIH0K
CiAgICAuc2lkZWJhci1mb290ZXIgewogICAgICBib3JkZXItdG9wOiAxcHggc29saWQgdmFyKC0tYm9yZGVyKTsKICAgICAgcGFkZGluZy10b3A6IDEycHg7
IG1hcmdpbi10b3A6IDhweDsKICAgICAgZGlzcGxheTogZmxleDsgZmxleC1kaXJlY3Rpb246IGNvbHVtbjsgZ2FwOiA4cHg7CiAgICB9CiAgICAuYWRtaW4t
Y2hpcCB7CiAgICAgIGRpc3BsYXk6IGZsZXg7IGFsaWduLWl0ZW1zOiBjZW50ZXI7IGdhcDogOXB4OwogICAgICBwYWRkaW5nOiA4cHggMTBweDsgYm9yZGVy
LXJhZGl1czogMTFweDsKICAgICAgYmFja2dyb3VuZDogdmFyKC0tY2FyZCk7IGJvcmRlcjogMXB4IHNvbGlkIHZhcigtLWJvcmRlcik7CiAgICB9CiAgICAu
YWRtaW4tYXZhdGFyIHsKICAgICAgd2lkdGg6IDMycHg7IGhlaWdodDogMzJweDsgYm9yZGVyLXJhZGl1czogNTAlOwogICAgICBiYWNrZ3JvdW5kOiB2YXIo
LS1wcmltYXJ5LXNvZnQpOyBjb2xvcjogdmFyKC0tcHJpbWFyeSk7CiAgICAgIGRpc3BsYXk6IGZsZXg7IGFsaWduLWl0ZW1zOiBjZW50ZXI7IGp1c3RpZnkt
Y29udGVudDogY2VudGVyOwogICAgICBmb250LXdlaWdodDogODAwOyBmb250LXNpemU6IDEzcHg7IGZsZXgtc2hyaW5rOiAwOwogICAgfQogICAgLmFkbWlu
LW1ldGEgeyBtaW4td2lkdGg6IDA7IGZsZXg6IDE7IH0KICAgIC5hZG1pbi1uYW1lIHsgZm9udC1zaXplOiAxMi41cHg7IGZvbnQtd2VpZ2h0OiA3MDA7IHdo
aXRlLXNwYWNlOiBub3dyYXA7IG92ZXJmbG93OiBoaWRkZW47IHRleHQtb3ZlcmZsb3c6IGVsbGlwc2lzOyB9CiAgICAuYWRtaW4taWQgeyBmb250LXNpemU6
IDEwLjVweDsgY29sb3I6IHZhcigtLXRleHQtbXV0ZWQpOyB9CgogICAgLm1haW4td3JhcCB7CiAgICAgIGZsZXg6IDE7CiAgICAgIG1hcmdpbi1yaWdodDog
dmFyKC0tc2lkZWJhci13KTsKICAgICAgbWluLXdpZHRoOiAwOwogICAgICBkaXNwbGF5OiBmbGV4OyBmbGV4LWRpcmVjdGlvbjogY29sdW1uOwogICAgfQoK
ICAgIC50b3BiYXIgewogICAgICBwb3NpdGlvbjogc3RpY2t5OyB0b3A6IDA7IHotaW5kZXg6IDMwOwogICAgICBoZWlnaHQ6IHZhcigtLWhlYWRlci1oKTsK
ICAgICAgYmFja2dyb3VuZDogY29sb3ItbWl4KGluIHNyZ2IsIHZhcigtLWJnLXNvZnQpIDg2JSwgdHJhbnNwYXJlbnQpOwogICAgICBiYWNrZHJvcC1maWx0
ZXI6IGJsdXIoMTJweCk7CiAgICAgIGJvcmRlci1ib3R0b206IDFweCBzb2xpZCB2YXIoLS1ib3JkZXIpOwogICAgICBwYWRkaW5nOiAwIDIwcHg7CiAgICAg
IGRpc3BsYXk6IGZsZXg7IGFsaWduLWl0ZW1zOiBjZW50ZXI7IGp1c3RpZnktY29udGVudDogc3BhY2UtYmV0d2VlbjsgZ2FwOiAxMnB4OwogICAgfQogICAg
LnRvcGJhci1sZWZ0IHsgZGlzcGxheTogZmxleDsgYWxpZ24taXRlbXM6IGNlbnRlcjsgZ2FwOiAxMHB4OyBtaW4td2lkdGg6IDA7IH0KICAgIC5wYWdlLXRp
dGxlIHsgZm9udC1zaXplOiAxNi41cHg7IGZvbnQtd2VpZ2h0OiA4MDA7IG1hcmdpbjogMDsgd2hpdGUtc3BhY2U6IG5vd3JhcDsgb3ZlcmZsb3c6IGhpZGRl
bjsgdGV4dC1vdmVyZmxvdzogZWxsaXBzaXM7IH0KICAgIC50b3BiYXItYWN0aW9ucyB7IGRpc3BsYXk6IGZsZXg7IGFsaWduLWl0ZW1zOiBjZW50ZXI7IGdh
cDogOHB4OyB9CiAgICAuaWNvbi1idG4gewogICAgICB3aWR0aDogMzZweDsgaGVpZ2h0OiAzNnB4OyBib3JkZXItcmFkaXVzOiAxMHB4OwogICAgICBib3Jk
ZXI6IDFweCBzb2xpZCB2YXIoLS1ib3JkZXIpOwogICAgICBiYWNrZ3JvdW5kOiB2YXIoLS1jYXJkKTsKICAgICAgZGlzcGxheTogaW5saW5lLWZsZXg7IGFs
aWduLWl0ZW1zOiBjZW50ZXI7IGp1c3RpZnktY29udGVudDogY2VudGVyOwogICAgICBmb250LXNpemU6IDE2cHg7IHRyYW5zaXRpb246IDAuMTVzOwogICAg
fQogICAgLmljb24tYnRuOmhvdmVyIHsgYmFja2dyb3VuZDogdmFyKC0tY2FyZC1ob3Zlcik7IGJvcmRlci1jb2xvcjogdmFyKC0tYm9yZGVyLXN0cm9uZyk7
IH0KCiAgICAuY29udGVudCB7IHBhZGRpbmc6IDE4cHggMjBweCAzMnB4OyBtYXgtd2lkdGg6IDEzODBweDsgd2lkdGg6IDEwMCU7IG1hcmdpbjogMCBhdXRv
OyB9CgogICAgLyogTW9iaWxlIEJvdHRvbSBOYXYgKi8KICAgIC5ib3R0b20tbmF2IHsKICAgICAgZGlzcGxheTogbm9uZTsKICAgICAgcG9zaXRpb246IGZp
eGVkOyBsZWZ0OiAwOyByaWdodDogMDsgYm90dG9tOiAwOwogICAgICBoZWlnaHQ6IGNhbGModmFyKC0tYm5hdi1oKSArIGVudihzYWZlLWFyZWEtaW5zZXQt
Ym90dG9tLCAwcHgpKTsKICAgICAgcGFkZGluZy1ib3R0b206IGVudihzYWZlLWFyZWEtaW5zZXQtYm90dG9tLCAwcHgpOwogICAgICBiYWNrZ3JvdW5kOiBj
b2xvci1taXgoaW4gc3JnYiwgdmFyKC0tYmctc29mdCkgOTQlLCB0cmFuc3BhcmVudCk7CiAgICAgIGJhY2tkcm9wLWZpbHRlcjogYmx1cigxNHB4KTsKICAg
ICAgYm9yZGVyLXRvcDogMXB4IHNvbGlkIHZhcigtLWJvcmRlcik7CiAgICAgIHotaW5kZXg6IDQ1OwogICAgICBqdXN0aWZ5LWNvbnRlbnQ6IHNwYWNlLWFy
b3VuZDsgYWxpZ24taXRlbXM6IGNlbnRlcjsKICAgIH0KICAgIC5ibmF2LWJ0biB7CiAgICAgIGZsZXg6IDE7IGhlaWdodDogMTAwJTsKICAgICAgZGlzcGxh
eTogZmxleDsgZmxleC1kaXJlY3Rpb246IGNvbHVtbjsgYWxpZ24taXRlbXM6IGNlbnRlcjsganVzdGlmeS1jb250ZW50OiBjZW50ZXI7CiAgICAgIGdhcDog
MnB4OyBmb250LXNpemU6IDEwLjVweDsgZm9udC13ZWlnaHQ6IDYwMDsKICAgICAgY29sb3I6IHZhcigtLXRleHQtbXV0ZWQpOyBwb3NpdGlvbjogcmVsYXRp
dmU7CiAgICB9CiAgICAuYm5hdi1idG4gLmljbyB7IGZvbnQtc2l6ZTogMTlweDsgbGluZS1oZWlnaHQ6IDEuMTsgfQogICAgLmJuYXYtYnRuLmFjdGl2ZSB7
IGNvbG9yOiB2YXIoLS1wcmltYXJ5KTsgfQogICAgLmJuYXYtZG90IHsKICAgICAgcG9zaXRpb246IGFic29sdXRlOyB0b3A6IDhweDsgbGVmdDogY2FsYyg1
MCUgLSAxNnB4KTsKICAgICAgYmFja2dyb3VuZDogdmFyKC0tZGFuZ2VyKTsgY29sb3I6ICNmZmY7CiAgICAgIGZvbnQtc2l6ZTogOS41cHg7IGZvbnQtd2Vp
Z2h0OiA3MDA7CiAgICAgIG1pbi13aWR0aDogMTZweDsgaGVpZ2h0OiAxNnB4OyBwYWRkaW5nOiAwIDRweDsKICAgICAgYm9yZGVyLXJhZGl1czogOTk5cHg7
IGRpc3BsYXk6IGlubGluZS1mbGV4OyBhbGlnbi1pdGVtczogY2VudGVyOyBqdXN0aWZ5LWNvbnRlbnQ6IGNlbnRlcjsKICAgIH0KICAgIC5zaWRlYmFyLWJh
Y2tkcm9wIHsKICAgICAgZGlzcGxheTogbm9uZTsgcG9zaXRpb246IGZpeGVkOyBpbnNldDogMDsKICAgICAgYmFja2dyb3VuZDogcmdiYSgyLCA2LCAyMywg
MC41OCk7IHotaW5kZXg6IDM5OwogICAgfQogICAgLm1lbnUtdG9nZ2xlIHsgZGlzcGxheTogbm9uZTsgfQoKICAgIC8qIENhcmRzICYgR3JpZHMgKi8KICAg
IC5rcGktZ3JpZCB7CiAgICAgIGRpc3BsYXk6IGdyaWQ7CiAgICAgIGdyaWQtdGVtcGxhdGUtY29sdW1uczogcmVwZWF0KDQsIG1pbm1heCgwLCAxZnIpKTsK
ICAgICAgZ2FwOiAxMnB4OwogICAgICBtYXJnaW4tYm90dG9tOiAxNnB4OwogICAgfQogICAgLmtwaS1jYXJkIHsKICAgICAgYmFja2dyb3VuZDogdmFyKC0t
Y2FyZCk7CiAgICAgIGJvcmRlcjogMXB4IHNvbGlkIHZhcigtLWJvcmRlcik7CiAgICAgIGJvcmRlci1yYWRpdXM6IHZhcigtLXJhZGl1cyk7CiAgICAgIHBh
ZGRpbmc6IDE0cHggMTZweDsKICAgICAgZGlzcGxheTogZmxleDsgZmxleC1kaXJlY3Rpb246IGNvbHVtbjsgZ2FwOiA2cHg7CiAgICAgIHRyYW5zaXRpb246
IHRyYW5zZm9ybSAwLjE1cyBlYXNlLCBib3JkZXItY29sb3IgMC4xNXMgZWFzZTsKICAgIH0KICAgIC5rcGktY2FyZDpob3ZlciB7IGJvcmRlci1jb2xvcjog
dmFyKC0tYm9yZGVyLXN0cm9uZyk7IH0KICAgIC5rcGktdG9wIHsgZGlzcGxheTogZmxleDsgYWxpZ24taXRlbXM6IGNlbnRlcjsganVzdGlmeS1jb250ZW50
OiBzcGFjZS1iZXR3ZWVuOyB9CiAgICAua3BpLWxhYmVsIHsgZm9udC1zaXplOiAxMnB4OyBjb2xvcjogdmFyKC0tdGV4dC1tdXRlZCk7IGZvbnQtd2VpZ2h0
OiA2MDA7IH0KICAgIC5rcGktaWNvIHsKICAgICAgd2lkdGg6IDMycHg7IGhlaWdodDogMzJweDsgYm9yZGVyLXJhZGl1czogOXB4OwogICAgICBkaXNwbGF5
OiBmbGV4OyBhbGlnbi1pdGVtczogY2VudGVyOyBqdXN0aWZ5LWNvbnRlbnQ6IGNlbnRlcjsgZm9udC1zaXplOiAxNnB4OwogICAgfQogICAgLmtwaS12YWwg
eyBmb250LXNpemU6IDI0cHg7IGZvbnQtd2VpZ2h0OiA4MDA7IGxpbmUtaGVpZ2h0OiAxLjE1OyB9CiAgICAua3BpLXN1YiB7IGZvbnQtc2l6ZTogMTEuNXB4
OyBjb2xvcjogdmFyKC0tdGV4dC1tdXRlZCk7IH0KCiAgICAuZ3JpZC0yIHsgZGlzcGxheTogZ3JpZDsgZ3JpZC10ZW1wbGF0ZS1jb2x1bW5zOiByZXBlYXQo
MiwgbWlubWF4KDAsIDFmcikpOyBnYXA6IDE0cHg7IG1hcmdpbi1ib3R0b206IDE0cHg7IH0KICAgIC5ncmlkLTMgeyBkaXNwbGF5OiBncmlkOyBncmlkLXRl
bXBsYXRlLWNvbHVtbnM6IHJlcGVhdCgzLCBtaW5tYXgoMCwgMWZyKSk7IGdhcDogMTJweDsgfQoKICAgIC5jYXJkIHsKICAgICAgYmFja2dyb3VuZDogdmFy
KC0tY2FyZCk7CiAgICAgIGJvcmRlcjogMXB4IHNvbGlkIHZhcigtLWJvcmRlcik7CiAgICAgIGJvcmRlci1yYWRpdXM6IHZhcigtLXJhZGl1cyk7CiAgICAg
IHBhZGRpbmc6IDE2cHg7CiAgICAgIG1hcmdpbi1ib3R0b206IDE0cHg7CiAgICB9CiAgICAuY2FyZC1oZWFkIHsKICAgICAgZGlzcGxheTogZmxleDsgYWxp
Z24taXRlbXM6IGNlbnRlcjsganVzdGlmeS1jb250ZW50OiBzcGFjZS1iZXR3ZWVuOyBnYXA6IDEwcHg7CiAgICAgIG1hcmdpbi1ib3R0b206IDE0cHg7IGZs
ZXgtd3JhcDogd3JhcDsKICAgIH0KICAgIC5jYXJkLXRpdGxlIHsgZm9udC1zaXplOiAxNC41cHg7IGZvbnQtd2VpZ2h0OiA4MDA7IG1hcmdpbjogMDsgZGlz
cGxheTogZmxleDsgYWxpZ24taXRlbXM6IGNlbnRlcjsgZ2FwOiA4cHg7IH0KCiAgICAvKiBCdXR0b25zICovCiAgICAuYnRuIHsKICAgICAgZGlzcGxheTog
aW5saW5lLWZsZXg7IGFsaWduLWl0ZW1zOiBjZW50ZXI7IGp1c3RpZnktY29udGVudDogY2VudGVyOyBnYXA6IDZweDsKICAgICAgcGFkZGluZzogOHB4IDE0
cHg7IGJvcmRlci1yYWRpdXM6IHZhcigtLXJhZGl1cy1zbSk7CiAgICAgIGZvbnQtd2VpZ2h0OiA2MDA7IGZvbnQtc2l6ZTogMTNweDsKICAgICAgYm9yZGVy
OiAxcHggc29saWQgdHJhbnNwYXJlbnQ7IHRyYW5zaXRpb246IDAuMTVzOyB3aGl0ZS1zcGFjZTogbm93cmFwOwogICAgfQogICAgLmJ0bjpkaXNhYmxlZCB7
IG9wYWNpdHk6IDAuNTsgY3Vyc29yOiBub3QtYWxsb3dlZDsgfQogICAgLmJ0bi1zbSB7IHBhZGRpbmc6IDVweCAxMHB4OyBmb250LXNpemU6IDEycHg7IGJv
cmRlci1yYWRpdXM6IDhweDsgfQogICAgLmJ0bi14cyB7IHBhZGRpbmc6IDNweCA4cHg7IGZvbnQtc2l6ZTogMTFweDsgYm9yZGVyLXJhZGl1czogN3B4OyB9
CiAgICAuYnRuLXByaW1hcnkgeyBiYWNrZ3JvdW5kOiB2YXIoLS1wcmltYXJ5KTsgY29sb3I6ICNmZmY7IH0KICAgIC5idG4tcHJpbWFyeTpob3Zlcjpub3Qo
OmRpc2FibGVkKSB7IGJhY2tncm91bmQ6IHZhcigtLXByaW1hcnktaG92ZXIpOyB9CiAgICAuYnRuLXN1Y2Nlc3MgeyBiYWNrZ3JvdW5kOiB2YXIoLS1zdWNj
ZXNzLXNvZnQpOyBjb2xvcjogdmFyKC0tc3VjY2Vzcyk7IGJvcmRlci1jb2xvcjogcmdiYSgxNiwxODUsMTI5LDAuMyk7IH0KICAgIC5idG4tc3VjY2Vzczpo
b3Zlcjpub3QoOmRpc2FibGVkKSB7IGJhY2tncm91bmQ6IHZhcigtLXN1Y2Nlc3MpOyBjb2xvcjogI2ZmZjsgfQogICAgLmJ0bi1kYW5nZXIgeyBiYWNrZ3Jv
dW5kOiB2YXIoLS1kYW5nZXItc29mdCk7IGNvbG9yOiB2YXIoLS1kYW5nZXIpOyBib3JkZXItY29sb3I6IHJnYmEoMjQ0LDYzLDk0LDAuMyk7IH0KICAgIC5i
dG4tZGFuZ2VyOmhvdmVyOm5vdCg6ZGlzYWJsZWQpIHsgYmFja2dyb3VuZDogdmFyKC0tZGFuZ2VyKTsgY29sb3I6ICNmZmY7IH0KICAgIC5idG4td2Fybmlu
ZyB7IGJhY2tncm91bmQ6IHZhcigtLXdhcm5pbmctc29mdCk7IGNvbG9yOiB2YXIoLS13YXJuaW5nKTsgYm9yZGVyLWNvbG9yOiByZ2JhKDI0NSwxNTgsMTEs
MC4zKTsgfQogICAgLmJ0bi13YXJuaW5nOmhvdmVyOm5vdCg6ZGlzYWJsZWQpIHsgYmFja2dyb3VuZDogdmFyKC0td2FybmluZyk7IGNvbG9yOiAjZmZmOyB9
CiAgICAuYnRuLWdob3N0IHsgYmFja2dyb3VuZDogdmFyKC0taW5wdXQpOyBjb2xvcjogdmFyKC0tdGV4dCk7IGJvcmRlci1jb2xvcjogdmFyKC0tYm9yZGVy
KTsgfQogICAgLmJ0bi1naG9zdDpob3Zlcjpub3QoOmRpc2FibGVkKSB7IGJhY2tncm91bmQ6IHZhcigtLWNhcmQtaG92ZXIpOyBib3JkZXItY29sb3I6IHZh
cigtLWJvcmRlci1zdHJvbmcpOyB9CgogICAgLyogRm9ybSBDb250cm9scyAqLwogICAgLmlucHV0LCAuc2VsZWN0LCAudGV4dGFyZWEgewogICAgICB3aWR0
aDogMTAwJTsKICAgICAgYmFja2dyb3VuZDogdmFyKC0taW5wdXQpOwogICAgICBib3JkZXI6IDFweCBzb2xpZCB2YXIoLS1ib3JkZXIpOwogICAgICBib3Jk
ZXItcmFkaXVzOiB2YXIoLS1yYWRpdXMtc20pOwogICAgICBwYWRkaW5nOiA5cHggMTJweDsKICAgICAgY29sb3I6IHZhcigtLXRleHQpOwogICAgICBvdXRs
aW5lOiBub25lOwogICAgICB0cmFuc2l0aW9uOiBib3JkZXItY29sb3IgMC4xNXM7CiAgICB9CiAgICAuaW5wdXQ6Zm9jdXMsIC5zZWxlY3Q6Zm9jdXMsIC50
ZXh0YXJlYTpmb2N1cyB7IGJvcmRlci1jb2xvcjogdmFyKC0tcHJpbWFyeSk7IH0KICAgIC50ZXh0YXJlYSB7IHJlc2l6ZTogdmVydGljYWw7IG1pbi1oZWln
aHQ6IDkycHg7IH0KICAgIC5maWVsZCB7IG1hcmdpbi1ib3R0b206IDEycHg7IH0KICAgIC5maWVsZCBsYWJlbCB7IGRpc3BsYXk6IGJsb2NrOyBmb250LXNp
emU6IDEycHg7IGZvbnQtd2VpZ2h0OiA2MDA7IGNvbG9yOiB2YXIoLS10ZXh0LW11dGVkKTsgbWFyZ2luLWJvdHRvbTogNXB4OyB9CiAgICAuaGludCB7IGZv
bnQtc2l6ZTogMTEuNXB4OyBjb2xvcjogdmFyKC0tdGV4dC1tdXRlZCk7IG1hcmdpbi10b3A6IDRweDsgfQoKICAgIC8qIFRvZ2dsZSBTd2l0Y2ggKi8KICAg
IC5zd2l0Y2gtcm93IHsKICAgICAgZGlzcGxheTogZmxleDsgYWxpZ24taXRlbXM6IGNlbnRlcjsganVzdGlmeS1jb250ZW50OiBzcGFjZS1iZXR3ZWVuOyBn
YXA6IDEycHg7CiAgICAgIHBhZGRpbmc6IDEwcHggMTJweDsgYm9yZGVyLXJhZGl1czogMTFweDsKICAgICAgYmFja2dyb3VuZDogdmFyKC0taW5wdXQpOyBi
b3JkZXI6IDFweCBzb2xpZCB2YXIoLS1ib3JkZXIpOwogICAgICBtYXJnaW4tYm90dG9tOiA4cHg7CiAgICB9CiAgICAuc3dpdGNoLWluZm8geyBtaW4td2lk
dGg6IDA7IH0KICAgIC5zd2l0Y2gtdGl0bGUgeyBmb250LXNpemU6IDEzcHg7IGZvbnQtd2VpZ2h0OiA3MDA7IH0KICAgIC5zd2l0Y2gtZGVzYyB7IGZvbnQt
c2l6ZTogMTEuNXB4OyBjb2xvcjogdmFyKC0tdGV4dC1tdXRlZCk7IH0KICAgIC5zd2l0Y2ggewogICAgICBwb3NpdGlvbjogcmVsYXRpdmU7IHdpZHRoOiA0
NHB4OyBoZWlnaHQ6IDI0cHg7IGZsZXgtc2hyaW5rOiAwOwogICAgICBkaXNwbGF5OiBpbmxpbmUtYmxvY2s7CiAgICB9CiAgICAuc3dpdGNoIGlucHV0IHsg
b3BhY2l0eTogMDsgd2lkdGg6IDA7IGhlaWdodDogMDsgfQogICAgLnNsaWRlciB7CiAgICAgIHBvc2l0aW9uOiBhYnNvbHV0ZTsgaW5zZXQ6IDA7IGJvcmRl
ci1yYWRpdXM6IDk5OXB4OwogICAgICBiYWNrZ3JvdW5kOiAjNDc1NTY5OyBjdXJzb3I6IHBvaW50ZXI7IHRyYW5zaXRpb246IDAuMnM7CiAgICB9CiAgICAu
c2xpZGVyOmJlZm9yZSB7CiAgICAgIGNvbnRlbnQ6ICIiOyBwb3NpdGlvbjogYWJzb2x1dGU7IHdpZHRoOiAxOHB4OyBoZWlnaHQ6IDE4cHg7CiAgICAgIGxl
ZnQ6IDNweDsgYm90dG9tOiAzcHg7IGJvcmRlci1yYWRpdXM6IDUwJTsKICAgICAgYmFja2dyb3VuZDogI2ZmZjsgdHJhbnNpdGlvbjogMC4yczsKICAgIH0K
ICAgIC5zd2l0Y2ggaW5wdXQ6Y2hlY2tlZCArIC5zbGlkZXIgeyBiYWNrZ3JvdW5kOiB2YXIoLS1zdWNjZXNzKTsgfQogICAgLnN3aXRjaCBpbnB1dDpjaGVj
a2VkICsgLnNsaWRlcjpiZWZvcmUgeyB0cmFuc2Zvcm06IHRyYW5zbGF0ZVgoMjBweCk7IH0KICAgIC5zd2l0Y2guZGFuZ2VyLXN3IGlucHV0OmNoZWNrZWQg
KyAuc2xpZGVyIHsgYmFja2dyb3VuZDogdmFyKC0tZGFuZ2VyKTsgfQoKICAgIC8qIFRyaS1zdGF0ZSBTZWdtZW50ZWQgQ29udHJvbCAqLwogICAgLnRyaS1n
cm91cCB7CiAgICAgIGRpc3BsYXk6IGlubGluZS1mbGV4OyBib3JkZXItcmFkaXVzOiA5cHg7IG92ZXJmbG93OiBoaWRkZW47CiAgICAgIGJvcmRlcjogMXB4
IHNvbGlkIHZhcigtLWJvcmRlcik7IGJhY2tncm91bmQ6IHZhcigtLWJnKTsKICAgICAgZmxleC1zaHJpbms6IDA7CiAgICB9CiAgICAudHJpLWJ0biB7CiAg
ICAgIHBhZGRpbmc6IDVweCAxMHB4OyBmb250LXNpemU6IDExLjVweDsgZm9udC13ZWlnaHQ6IDcwMDsKICAgICAgY29sb3I6IHZhcigtLXRleHQtbXV0ZWQp
OyB0cmFuc2l0aW9uOiAwLjE1czsKICAgIH0KICAgIC50cmktYnRuLnNlbC1kZWZhdWx0IHsgYmFja2dyb3VuZDogdmFyKC0tcHJpbWFyeS1zb2Z0KTsgY29s
b3I6IHZhcigtLXByaW1hcnkpOyB9CiAgICAudHJpLWJ0bi5zZWwtb24geyBiYWNrZ3JvdW5kOiB2YXIoLS1zdWNjZXNzKTsgY29sb3I6ICNmZmY7IH0KICAg
IC50cmktYnRuLnNlbC1vZmYgeyBiYWNrZ3JvdW5kOiB2YXIoLS1kYW5nZXIpOyBjb2xvcjogI2ZmZjsgfQoKICAgIC8qIEJhZGdlcyAqLwogICAgLmJhZGdl
IHsKICAgICAgZGlzcGxheTogaW5saW5lLWZsZXg7IGFsaWduLWl0ZW1zOiBjZW50ZXI7IGdhcDogNHB4OwogICAgICBwYWRkaW5nOiAycHggOHB4OyBib3Jk
ZXItcmFkaXVzOiA5OTlweDsKICAgICAgZm9udC1zaXplOiAxMXB4OyBmb250LXdlaWdodDogNzAwOyB3aGl0ZS1zcGFjZTogbm93cmFwOwogICAgfQogICAg
LmItc3VjY2VzcyB7IGJhY2tncm91bmQ6IHZhcigtLXN1Y2Nlc3Mtc29mdCk7IGNvbG9yOiB2YXIoLS1zdWNjZXNzKTsgfQogICAgLmItZGFuZ2VyIHsgYmFj
a2dyb3VuZDogdmFyKC0tZGFuZ2VyLXNvZnQpOyBjb2xvcjogdmFyKC0tZGFuZ2VyKTsgfQogICAgLmItd2FybmluZyB7IGJhY2tncm91bmQ6IHZhcigtLXdh
cm5pbmctc29mdCk7IGNvbG9yOiB2YXIoLS13YXJuaW5nKTsgfQogICAgLmItcHJpbWFyeSB7IGJhY2tncm91bmQ6IHZhcigtLXByaW1hcnktc29mdCk7IGNv
bG9yOiB2YXIoLS1wcmltYXJ5KTsgfQogICAgLmItaW5mbyB7IGJhY2tncm91bmQ6IHZhcigtLWluZm8tc29mdCk7IGNvbG9yOiB2YXIoLS1pbmZvKTsgfQog
ICAgLmItbXV0ZWQgeyBiYWNrZ3JvdW5kOiByZ2JhKDE0OCwxNjMsMTg0LDAuMTYpOyBjb2xvcjogdmFyKC0tdGV4dC1tdXRlZCk7IH0KCiAgICAvKiBGaWx0
ZXJzICYgVG9vbGJhciAqLwogICAgLnRvb2xiYXIgeyBkaXNwbGF5OiBmbGV4OyBnYXA6IDhweDsgZmxleC13cmFwOiB3cmFwOyBhbGlnbi1pdGVtczogY2Vu
dGVyOyBtYXJnaW4tYm90dG9tOiAxMHB4OyB9CiAgICAudG9vbGJhciAuc2VhcmNoLWJveCB7IGZsZXg6IDE7IG1pbi13aWR0aDogMjAwcHg7IH0KICAgIC5w
aWxsLWJhciB7IGRpc3BsYXk6IGZsZXg7IGdhcDogNnB4OyBvdmVyZmxvdy14OiBhdXRvOyBwYWRkaW5nLWJvdHRvbTogNnB4OyBtYXJnaW4tYm90dG9tOiAx
MHB4OyB9CiAgICAucGlsbCB7CiAgICAgIHBhZGRpbmc6IDZweCAxMnB4OyBib3JkZXItcmFkaXVzOiA5OTlweDsKICAgICAgYm9yZGVyOiAxcHggc29saWQg
dmFyKC0tYm9yZGVyKTsgYmFja2dyb3VuZDogdmFyKC0taW5wdXQpOwogICAgICBjb2xvcjogdmFyKC0tdGV4dC1tdXRlZCk7IGZvbnQtc2l6ZTogMTJweDsg
Zm9udC13ZWlnaHQ6IDYwMDsKICAgICAgd2hpdGUtc3BhY2U6IG5vd3JhcDsgdHJhbnNpdGlvbjogMC4xNXM7CiAgICB9CiAgICAucGlsbC5hY3RpdmUgeyBi
YWNrZ3JvdW5kOiB2YXIoLS1wcmltYXJ5KTsgY29sb3I6ICNmZmY7IGJvcmRlci1jb2xvcjogdmFyKC0tcHJpbWFyeSk7IH0KCiAgICAuYnVsay1iYXIgewog
ICAgICBwb3NpdGlvbjogc3RpY2t5OyB0b3A6IGNhbGModmFyKC0taGVhZGVyLWgpICsgOHB4KTsgei1pbmRleDogMjU7CiAgICAgIGJhY2tncm91bmQ6IGxp
bmVhci1ncmFkaWVudCgxMzVkZWcsIHJnYmEoNzksNzAsMjI5LDAuOTYpLCByZ2JhKDMwLDQxLDU5LDAuOTYpKTsKICAgICAgY29sb3I6ICNmZmY7IGJvcmRl
ci1yYWRpdXM6IDEycHg7CiAgICAgIHBhZGRpbmc6IDEwcHggMTRweDsgbWFyZ2luLWJvdHRvbTogMTJweDsKICAgICAgZGlzcGxheTogZmxleDsgYWxpZ24t
aXRlbXM6IGNlbnRlcjsganVzdGlmeS1jb250ZW50OiBzcGFjZS1iZXR3ZWVuOwogICAgICBmbGV4LXdyYXA6IHdyYXA7IGdhcDogOHB4OwogICAgICBib3gt
c2hhZG93OiB2YXIoLS1zaGFkb3cpOwogICAgfQogICAgLmJ1bGstYmFyIC5idG4geyBmb250LXNpemU6IDExLjVweDsgcGFkZGluZzogNXB4IDlweDsgfQoK
ICAgIC8qIFRhYmxlICovCiAgICAudGFibGUtd3JhcCB7IG92ZXJmbG93LXg6IGF1dG87IGJvcmRlcjogMXB4IHNvbGlkIHZhcigtLWJvcmRlcik7IGJvcmRl
ci1yYWRpdXM6IHZhcigtLXJhZGl1cyk7IGJhY2tncm91bmQ6IHZhcigtLWNhcmQpOyB9CiAgICB0YWJsZSB7IHdpZHRoOiAxMDAlOyBib3JkZXItY29sbGFw
c2U6IGNvbGxhcHNlOyBtaW4td2lkdGg6IDgyMHB4OyB9CiAgICB0aCwgdGQgeyBwYWRkaW5nOiAxMXB4IDEycHg7IHRleHQtYWxpZ246IHJpZ2h0OyBib3Jk
ZXItYm90dG9tOiAxcHggc29saWQgdmFyKC0tYm9yZGVyKTsgdmVydGljYWwtYWxpZ246IG1pZGRsZTsgfQogICAgdGggeyBmb250LXNpemU6IDExLjVweDsg
Y29sb3I6IHZhcigtLXRleHQtbXV0ZWQpOyBmb250LXdlaWdodDogNzAwOyBiYWNrZ3JvdW5kOiB2YXIoLS1pbnB1dCk7IH0KICAgIHRyOmxhc3QtY2hpbGQg
dGQgeyBib3JkZXItYm90dG9tOiBub25lOyB9CiAgICB0Ym9keSB0cjpob3ZlciB7IGJhY2tncm91bmQ6IHZhcigtLWNhcmQtaG92ZXIpOyB9CiAgICAuY2hr
IHsgd2lkdGg6IDE3cHg7IGhlaWdodDogMTdweDsgYWNjZW50LWNvbG9yOiB2YXIoLS1wcmltYXJ5KTsgY3Vyc29yOiBwb2ludGVyOyB9CgogICAgLyogTW9i
aWxlIHVzZXIgY2FyZHMgKi8KICAgIC51c2VyLWNhcmRzIHsgZGlzcGxheTogbm9uZTsgZmxleC1kaXJlY3Rpb246IGNvbHVtbjsgZ2FwOiAxMHB4OyB9CiAg
ICAudS1jYXJkIHsKICAgICAgYmFja2dyb3VuZDogdmFyKC0tY2FyZCk7IGJvcmRlcjogMXB4IHNvbGlkIHZhcigtLWJvcmRlcik7CiAgICAgIGJvcmRlci1y
YWRpdXM6IHZhcigtLXJhZGl1cyk7IHBhZGRpbmc6IDEzcHg7CiAgICB9CiAgICAudS1jYXJkLXRvcCB7IGRpc3BsYXk6IGZsZXg7IGFsaWduLWl0ZW1zOiBm
bGV4LXN0YXJ0OyBnYXA6IDEwcHg7IGp1c3RpZnktY29udGVudDogc3BhY2UtYmV0d2VlbjsgfQogICAgLnUtY2FyZC1tZXRhIHsgZGlzcGxheTogZ3JpZDsg
Z3JpZC10ZW1wbGF0ZS1jb2x1bW5zOiByZXBlYXQoMywgMWZyKTsgZ2FwOiA2cHg7IG1hcmdpbjogMTBweCAwOyB9CiAgICAudS1zdGF0IHsKICAgICAgYmFj
a2dyb3VuZDogdmFyKC0taW5wdXQpOyBib3JkZXI6IDFweCBzb2xpZCB2YXIoLS1ib3JkZXIpOwogICAgICBib3JkZXItcmFkaXVzOiA5cHg7IHBhZGRpbmc6
IDZweCA4cHg7IHRleHQtYWxpZ246IGNlbnRlcjsKICAgIH0KICAgIC51LXN0YXQgc3BhbiB7IGRpc3BsYXk6IGJsb2NrOyBmb250LXNpemU6IDEwLjVweDsg
Y29sb3I6IHZhcigtLXRleHQtbXV0ZWQpOyB9CiAgICAudS1zdGF0IHN0cm9uZyB7IGZvbnQtc2l6ZTogMTIuNXB4OyB9CiAgICAudS1jYXJkLWZvb3QgeyBk
aXNwbGF5OiBmbGV4OyBnYXA6IDZweDsgZmxleC13cmFwOiB3cmFwOyBqdXN0aWZ5LWNvbnRlbnQ6IGZsZXgtZW5kOyB9CgogICAgLyogUHJvZ3Jlc3MgQmFy
ICovCiAgICAucHJvZ3Jlc3MtdHJhY2sgewogICAgICB3aWR0aDogMTAwJTsgaGVpZ2h0OiAxMHB4OyBib3JkZXItcmFkaXVzOiA5OTlweDsKICAgICAgYmFj
a2dyb3VuZDogdmFyKC0taW5wdXQpOyBvdmVyZmxvdzogaGlkZGVuOyBib3JkZXI6IDFweCBzb2xpZCB2YXIoLS1ib3JkZXIpOwogICAgfQogICAgLnByb2dy
ZXNzLWZpbGwgewogICAgICBoZWlnaHQ6IDEwMCU7IGJvcmRlci1yYWRpdXM6IDk5OXB4OwogICAgICBiYWNrZ3JvdW5kOiBsaW5lYXItZ3JhZGllbnQoOTBk
ZWcsICMxMGI5ODEsICM2MzY2ZjEpOwogICAgICB0cmFuc2l0aW9uOiB3aWR0aCAwLjM1cyBlYXNlOwogICAgfQoKICAgIC8qIEJhciBDaGFydCAqLwogICAg
LmNoYXJ0LWJveCB7CiAgICAgIGRpc3BsYXk6IGZsZXg7IGFsaWduLWl0ZW1zOiBmbGV4LWVuZDsgZ2FwOiA4cHg7CiAgICAgIGhlaWdodDogMTUwcHg7IHBh
ZGRpbmc6IDEycHggNnB4IDJweDsKICAgICAgYm9yZGVyLWJvdHRvbTogMXB4IHNvbGlkIHZhcigtLWJvcmRlcik7CiAgICAgIG92ZXJmbG93LXg6IGF1dG87
CiAgICB9CiAgICAuY2hhcnQtY29sIHsKICAgICAgZmxleDogMTsgbWluLXdpZHRoOiAyOHB4OyBoZWlnaHQ6IDEwMCU7CiAgICAgIGRpc3BsYXk6IGZsZXg7
IGZsZXgtZGlyZWN0aW9uOiBjb2x1bW47IGFsaWduLWl0ZW1zOiBjZW50ZXI7IGp1c3RpZnktY29udGVudDogZmxleC1lbmQ7IGdhcDogNHB4OwogICAgfQog
ICAgLmNoYXJ0LWJhcnMgeyB3aWR0aDogMTAwJTsgZmxleDogMTsgZGlzcGxheTogZmxleDsgYWxpZ24taXRlbXM6IGZsZXgtZW5kOyBqdXN0aWZ5LWNvbnRl
bnQ6IGNlbnRlcjsgZ2FwOiAycHg7IH0KICAgIC5iYXItdG90YWwgeyB3aWR0aDogNDUlOyBiYWNrZ3JvdW5kOiB2YXIoLS1wcmltYXJ5KTsgYm9yZGVyLXJh
ZGl1czogNXB4IDVweCAwIDA7IG1pbi1oZWlnaHQ6IDJweDsgdHJhbnNpdGlvbjogaGVpZ2h0IDAuM3M7IH0KICAgIC5iYXItaGl0IHsgd2lkdGg6IDQ1JTsg
YmFja2dyb3VuZDogdmFyKC0tc3VjY2Vzcyk7IGJvcmRlci1yYWRpdXM6IDVweCA1cHggMCAwOyBtaW4taGVpZ2h0OiAycHg7IHRyYW5zaXRpb246IGhlaWdo
dCAwLjNzOyB9CiAgICAuY2hhcnQtbGJsIHsgZm9udC1zaXplOiA5LjVweDsgY29sb3I6IHZhcigtLXRleHQtbXV0ZWQpOyB3aGl0ZS1zcGFjZTogbm93cmFw
OyB9CgogICAgLyogRHJhd2VyIC8gTW9kYWwgKi8KICAgIC5vdmVybGF5IHsKICAgICAgcG9zaXRpb246IGZpeGVkOyBpbnNldDogMDsgei1pbmRleDogNjA7
CiAgICAgIGJhY2tncm91bmQ6IHJnYmEoMiwgNiwgMjMsIDAuNjYpOwogICAgICBiYWNrZHJvcC1maWx0ZXI6IGJsdXIoNHB4KTsKICAgICAgZGlzcGxheTog
ZmxleDsganVzdGlmeS1jb250ZW50OiBmbGV4LWVuZDsKICAgIH0KICAgIC5vdmVybGF5LmNlbnRlciB7IGFsaWduLWl0ZW1zOiBjZW50ZXI7IGp1c3RpZnkt
Y29udGVudDogY2VudGVyOyBwYWRkaW5nOiAxNHB4OyB9CiAgICAuZHJhd2VyIHsKICAgICAgd2lkdGg6IDEwMCU7IG1heC13aWR0aDogNTYwcHg7IGhlaWdo
dDogMTAwJTsKICAgICAgYmFja2dyb3VuZDogdmFyKC0tYmctc29mdCk7CiAgICAgIGJvcmRlci1yaWdodDogMXB4IHNvbGlkIHZhcigtLWJvcmRlcik7CiAg
ICAgIGRpc3BsYXk6IGZsZXg7IGZsZXgtZGlyZWN0aW9uOiBjb2x1bW47CiAgICAgIGJveC1zaGFkb3c6IHZhcigtLXNoYWRvdyk7CiAgICAgIGFuaW1hdGlv
bjogc2xpZGVJbiAwLjJzIGVhc2U7CiAgICB9CiAgICBAa2V5ZnJhbWVzIHNsaWRlSW4geyBmcm9tIHsgdHJhbnNmb3JtOiB0cmFuc2xhdGVYKC0yOHB4KTsg
b3BhY2l0eTogMC43OyB9IHRvIHsgdHJhbnNmb3JtOiB0cmFuc2xhdGVYKDApOyBvcGFjaXR5OiAxOyB9IH0KICAgIC5tb2RhbCB7CiAgICAgIHdpZHRoOiAx
MDAlOyBtYXgtd2lkdGg6IDQ4MHB4OyBtYXgtaGVpZ2h0OiA5MHZoOwogICAgICBiYWNrZ3JvdW5kOiB2YXIoLS1iZy1zb2Z0KTsKICAgICAgYm9yZGVyOiAx
cHggc29saWQgdmFyKC0tYm9yZGVyKTsKICAgICAgYm9yZGVyLXJhZGl1czogMThweDsKICAgICAgZGlzcGxheTogZmxleDsgZmxleC1kaXJlY3Rpb246IGNv
bHVtbjsKICAgICAgb3ZlcmZsb3c6IGhpZGRlbjsgYm94LXNoYWRvdzogdmFyKC0tc2hhZG93KTsKICAgIH0KICAgIC5kcmF3ZXItaGVhZCwgLm1vZGFsLWhl
YWQgewogICAgICBwYWRkaW5nOiAxNHB4IDE4cHg7CiAgICAgIGJvcmRlci1ib3R0b206IDFweCBzb2xpZCB2YXIoLS1ib3JkZXIpOwogICAgICBkaXNwbGF5
OiBmbGV4OyBhbGlnbi1pdGVtczogY2VudGVyOyBqdXN0aWZ5LWNvbnRlbnQ6IHNwYWNlLWJldHdlZW47IGdhcDogMTBweDsKICAgIH0KICAgIC5kcmF3ZXIt
Ym9keSwgLm1vZGFsLWJvZHkgeyBmbGV4OiAxOyBvdmVyZmxvdy15OiBhdXRvOyBwYWRkaW5nOiAxNnB4IDE4cHg7IH0KICAgIC5kcmF3ZXItZm9vdCwgLm1v
ZGFsLWZvb3QgewogICAgICBwYWRkaW5nOiAxMnB4IDE4cHg7CiAgICAgIGJvcmRlci10b3A6IDFweCBzb2xpZCB2YXIoLS1ib3JkZXIpOwogICAgICBkaXNw
bGF5OiBmbGV4OyBhbGlnbi1pdGVtczogY2VudGVyOyBqdXN0aWZ5LWNvbnRlbnQ6IHNwYWNlLWJldHdlZW47IGdhcDogOHB4OwogICAgICBiYWNrZ3JvdW5k
OiB2YXIoLS1jYXJkKTsKICAgIH0KCiAgICAuc3ViLXRhYnMgeyBkaXNwbGF5OiBmbGV4OyBnYXA6IDZweDsgYm9yZGVyLWJvdHRvbTogMXB4IHNvbGlkIHZh
cigtLWJvcmRlcik7IG1hcmdpbi1ib3R0b206IDE0cHg7IG92ZXJmbG93LXg6IGF1dG87IH0KICAgIC5zdWItdGFiIHsKICAgICAgcGFkZGluZzogOHB4IDEy
cHg7IGZvbnQtc2l6ZTogMTIuNXB4OyBmb250LXdlaWdodDogNzAwOwogICAgICBjb2xvcjogdmFyKC0tdGV4dC1tdXRlZCk7IGJvcmRlci1ib3R0b206IDJw
eCBzb2xpZCB0cmFuc3BhcmVudDsgd2hpdGUtc3BhY2U6IG5vd3JhcDsKICAgIH0KICAgIC5zdWItdGFiLmFjdGl2ZSB7IGNvbG9yOiB2YXIoLS1wcmltYXJ5
KTsgYm9yZGVyLWJvdHRvbS1jb2xvcjogdmFyKC0tcHJpbWFyeSk7IH0KCiAgICAubGluay1yb3cgewogICAgICBkaXNwbGF5OiBmbGV4OyBhbGlnbi1pdGVt
czogY2VudGVyOyBqdXN0aWZ5LWNvbnRlbnQ6IHNwYWNlLWJldHdlZW47IGdhcDogOHB4OwogICAgICBwYWRkaW5nOiA5cHggMTFweDsgYm9yZGVyLXJhZGl1
czogMTBweDsKICAgICAgYmFja2dyb3VuZDogdmFyKC0taW5wdXQpOyBib3JkZXI6IDFweCBzb2xpZCB2YXIoLS1ib3JkZXIpOyBtYXJnaW4tYm90dG9tOiA3
cHg7CiAgICB9CiAgICAubG9nLWl0ZW0gewogICAgICBwYWRkaW5nOiAxMXB4IDEzcHg7IGJvcmRlci1yYWRpdXM6IDExcHg7CiAgICAgIGJhY2tncm91bmQ6
IHZhcigtLWlucHV0KTsgYm9yZGVyOiAxcHggc29saWQgdmFyKC0tYm9yZGVyKTsgbWFyZ2luLWJvdHRvbTogOHB4OwogICAgfQogICAgLmVtcHR5IHsgdGV4
dC1hbGlnbjogY2VudGVyOyBwYWRkaW5nOiAzNnB4IDE2cHg7IGNvbG9yOiB2YXIoLS10ZXh0LW11dGVkKTsgfQoKICAgIC8qIFRvYXN0ICovCiAgICAjdG9h
c3RXcmFwIHsKICAgICAgcG9zaXRpb246IGZpeGVkOyB0b3A6IDE2cHg7IGxlZnQ6IDE2cHg7IHotaW5kZXg6IDk5OwogICAgICBkaXNwbGF5OiBmbGV4OyBm
bGV4LWRpcmVjdGlvbjogY29sdW1uOyBnYXA6IDhweDsgbWF4LXdpZHRoOiAzNDBweDsKICAgIH0KICAgIC50b2FzdCB7CiAgICAgIGJhY2tncm91bmQ6IHZh
cigtLWNhcmQpOyBjb2xvcjogdmFyKC0tdGV4dCk7CiAgICAgIGJvcmRlcjogMXB4IHNvbGlkIHZhcigtLWJvcmRlci1zdHJvbmcpOwogICAgICBib3JkZXIt
cmlnaHQ6IDRweCBzb2xpZCB2YXIoLS1wcmltYXJ5KTsKICAgICAgYm9yZGVyLXJhZGl1czogMTFweDsgcGFkZGluZzogMTBweCAxNHB4OwogICAgICBmb250
LXNpemU6IDEzcHg7IGZvbnQtd2VpZ2h0OiA2MDA7CiAgICAgIGJveC1zaGFkb3c6IHZhcigtLXNoYWRvdyk7CiAgICAgIGFuaW1hdGlvbjogZmFkZUluIDAu
MThzIGVhc2U7CiAgICB9CiAgICAudG9hc3Qub2sgeyBib3JkZXItcmlnaHQtY29sb3I6IHZhcigtLXN1Y2Nlc3MpOyB9CiAgICAudG9hc3QuZXJyIHsgYm9y
ZGVyLXJpZ2h0LWNvbG9yOiB2YXIoLS1kYW5nZXIpOyB9CiAgICAudG9hc3Qud2FybiB7IGJvcmRlci1yaWdodC1jb2xvcjogdmFyKC0td2FybmluZyk7IH0K
ICAgIEBrZXlmcmFtZXMgZmFkZUluIHsgZnJvbSB7IG9wYWNpdHk6IDA7IHRyYW5zZm9ybTogdHJhbnNsYXRlWSgtNnB4KTsgfSB0byB7IG9wYWNpdHk6IDE7
IHRyYW5zZm9ybTogdHJhbnNsYXRlWSgwKTsgfSB9CgogICAgLnF1aWNrLWNoaXBzIHsgZGlzcGxheTogZmxleDsgZ2FwOiA2cHg7IGZsZXgtd3JhcDogd3Jh
cDsgbWFyZ2luLXRvcDogNnB4OyB9CiAgICAucGFnaW5hdGlvbiB7IGRpc3BsYXk6IGZsZXg7IGFsaWduLWl0ZW1zOiBjZW50ZXI7IGp1c3RpZnktY29udGVu
dDogY2VudGVyOyBnYXA6IDhweDsgbWFyZ2luLXRvcDogMTRweDsgfQoKICAgIEBtZWRpYSAobWF4LXdpZHRoOiAxMDI0cHgpIHsKICAgICAgLmtwaS1ncmlk
IHsgZ3JpZC10ZW1wbGF0ZS1jb2x1bW5zOiByZXBlYXQoMiwgbWlubWF4KDAsIDFmcikpOyB9CiAgICAgIC5ncmlkLTIgeyBncmlkLXRlbXBsYXRlLWNvbHVt
bnM6IDFmcjsgfQogICAgfQogICAgQG1lZGlhIChtYXgtd2lkdGg6IDg2MHB4KSB7CiAgICAgIC5zaWRlYmFyIHsgdHJhbnNmb3JtOiB0cmFuc2xhdGVYKDEw
MCUpOyB9CiAgICAgIC5zaWRlYmFyLm9wZW4geyB0cmFuc2Zvcm06IHRyYW5zbGF0ZVgoMCk7IH0KICAgICAgLnNpZGViYXItYmFja2Ryb3Aub3BlbiB7IGRp
c3BsYXk6IGJsb2NrOyB9CiAgICAgIC5tZW51LXRvZ2dsZSB7IGRpc3BsYXk6IGlubGluZS1mbGV4OyB9CiAgICAgIC5tYWluLXdyYXAgeyBtYXJnaW4tcmln
aHQ6IDA7IHBhZGRpbmctYm90dG9tOiBjYWxjKHZhcigtLWJuYXYtaCkgKyAxNHB4ICsgZW52KHNhZmUtYXJlYS1pbnNldC1ib3R0b20sIDBweCkpOyB9CiAg
ICAgIC5ib3R0b20tbmF2IHsgZGlzcGxheTogZmxleDsgfQogICAgICAudG9wYmFyIHsgcGFkZGluZzogMCAxMnB4OyB9CiAgICAgIC5jb250ZW50IHsgcGFk
ZGluZzogMTJweCAxMnB4IDI0cHg7IH0KICAgICAgLnRhYmxlLXdyYXAgeyBkaXNwbGF5OiBub25lOyB9CiAgICAgIC51c2VyLWNhcmRzIHsgZGlzcGxheTog
ZmxleDsgfQogICAgICAuZ3JpZC0zIHsgZ3JpZC10ZW1wbGF0ZS1jb2x1bW5zOiAxZnI7IH0KICAgICAgLmRyYXdlciB7IG1heC13aWR0aDogMTAwJTsgfQog
ICAgfQogIDwvc3R5bGU+CjwvaGVhZD4KPGJvZHk+CiAgPGRpdiBpZD0idG9hc3RXcmFwIj48L2Rpdj4KCiAgPCEtLSBBdXRoIEdhdGUgLS0+CiAgPGRpdiBp
ZD0iYXV0aEdhdGUiPgogICAgPGRpdiBjbGFzcz0iYXV0aC1jYXJkIj4KICAgICAgPGRpdiBjbGFzcz0iYXV0aC1pY29uIiBpZD0iYXV0aEljb24iPvCflJA8
L2Rpdj4KICAgICAgPGgxIGlkPSJhdXRoVGl0bGUiPtiv2LEg2K3Yp9mEINin2K3Ysdin2LIg2YfZiNuM2Kog2YXYr9uM2LEuLi48L2gxPgogICAgICA8cCBp
ZD0iYXV0aE1zZyI+2YTYt9mB2KfZiyDahtmG2K8g2YTYrdi42Ycg2LXYqNixINqp2YbbjNivLiDYr9iz2KrYsdiz24wg2KjZhyDYp9uM2YYg2b7ZhtmEINmF
2YbYrdi12LHYp9mLINio2LHYp9uMINin2K/ZhduM2YbigIzZh9in24wg2KrYp9uM24zYr9i02K/ZhyDYsdio2KfYqiDZgdi52KfZhCDYp9iz2KouPC9wPgog
ICAgICA8ZGl2IGlkPSJhdXRoU3Bpbm5lciIgY2xhc3M9InNwaW5uZXIiPjwvZGl2PgogICAgICA8ZGl2IGlkPSJhdXRoQWN0aW9ucyIgY2xhc3M9ImhpZGRl
biIgc3R5bGU9ImRpc3BsYXk6ZmxleDtnYXA6OHB4O2p1c3RpZnktY29udGVudDpjZW50ZXI7ZmxleC13cmFwOndyYXA7bWFyZ2luLXRvcDoxMnB4OyI+CiAg
ICAgICAgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi1wcmltYXJ5IiBvbmNsaWNrPSJib290QXV0aCgpIj7YqtmE2KfYtCDZhdis2K/YrzwvYnV0dG9uPgogICAg
ICA8L2Rpdj4KICAgIDwvZGl2PgogIDwvZGl2PgoKICA8IS0tIE1haW4gQWRtaW4gQXBwbGljYXRpb24gLS0+CiAgPGRpdiBpZD0iYXBwU2hlbGwiIGNsYXNz
PSJhcHAtc2hlbGwgaGlkZGVuIj4KICAgIDxkaXYgaWQ9InNpZGViYXJCYWNrZHJvcCIgY2xhc3M9InNpZGViYXItYmFja2Ryb3AiIG9uY2xpY2s9InRvZ2ds
ZVNpZGViYXIoZmFsc2UpIj48L2Rpdj4KCiAgICA8YXNpZGUgaWQ9InNpZGViYXIiIGNsYXNzPSJzaWRlYmFyIj4KICAgICAgPGRpdiBjbGFzcz0iYnJhbmQi
PgogICAgICAgIDxkaXYgY2xhc3M9ImJyYW5kLWxvZ28iPuKaoTwvZGl2PgogICAgICAgIDxkaXY+CiAgICAgICAgICA8ZGl2IGNsYXNzPSJicmFuZC10aXRs
ZSI+2b7ZhtmEINmF2K/bjNix24zYqiDYsdio2KfYqjwvZGl2PgogICAgICAgICAgPGRpdiBjbGFzcz0iYnJhbmQtc3ViIiBpZD0iYXV0aE1vZGVMYWJlbCI+
2YbYtNiz2Kog2KfZhdmGINin2K/ZhduM2YY8L2Rpdj4KICAgICAgICA8L2Rpdj4KICAgICAgPC9kaXY+CgogICAgICA8bmF2IGNsYXNzPSJuYXYtbGlzdCI+
CiAgICAgICAgPGJ1dHRvbiBjbGFzcz0ibmF2LWl0ZW0gYWN0aXZlIiBkYXRhLXZpZXc9ImRhc2hib2FyZCIgb25jbGljaz0ic3dpdGNoVmlldygnZGFzaGJv
YXJkJykiPgogICAgICAgICAgPHNwYW4gY2xhc3M9ImljbyI+8J+Tijwvc3Bhbj48c3Bhbj7Yr9in2LTYqNmI2LHYryDZiCDYotmF2KfYsTwvc3Bhbj4KICAg
ICAgICA8L2J1dHRvbj4KICAgICAgICA8YnV0dG9uIGNsYXNzPSJuYXYtaXRlbSIgZGF0YS12aWV3PSJ1c2VycyIgb25jbGljaz0ic3dpdGNoVmlldygndXNl
cnMnKSI+CiAgICAgICAgICA8c3BhbiBjbGFzcz0iaWNvIj7wn5GlPC9zcGFuPjxzcGFuPtmF2K/bjNix24zYqiDaqdin2LHYqNix2KfZhjwvc3Bhbj4KICAg
ICAgICA8L2J1dHRvbj4KICAgICAgICA8YnV0dG9uIGNsYXNzPSJuYXYtaXRlbSIgZGF0YS12aWV3PSJwZW5kaW5nIiBvbmNsaWNrPSJzd2l0Y2hWaWV3KCdw
ZW5kaW5nJykiPgogICAgICAgICAgPHNwYW4gY2xhc3M9ImljbyI+8J+UlDwvc3Bhbj48c3Bhbj7Yr9ix2K7ZiNin2LPYquKAjNmH2KfbjCDZiNix2YjYrzwv
c3Bhbj4KICAgICAgICAgIDxzcGFuIGlkPSJzaWRlUGVuZGluZ0JhZGdlIiBjbGFzcz0ibmF2LWJhZGdlIGhpZGRlbiI+MDwvc3Bhbj4KICAgICAgICA8L2J1
dHRvbj4KICAgICAgICA8YnV0dG9uIGNsYXNzPSJuYXYtaXRlbSIgZGF0YS12aWV3PSJzZXR0aW5ncyIgb25jbGljaz0ic3dpdGNoVmlldygnc2V0dGluZ3Mn
KSI+CiAgICAgICAgICA8c3BhbiBjbGFzcz0iaWNvIj7impnvuI88L3NwYW4+PHNwYW4+2KrZhti424zZhdin2Kog2Ygg2K/Ys9iq2LHYs9uMINm+24zYtOKA
jNmB2LHYtjwvc3Bhbj4KICAgICAgICA8L2J1dHRvbj4KICAgICAgICA8YnV0dG9uIGNsYXNzPSJuYXYtaXRlbSIgZGF0YS12aWV3PSJicm9hZGNhc3QiIG9u
Y2xpY2s9InN3aXRjaFZpZXcoJ2Jyb2FkY2FzdCcpIj4KICAgICAgICAgIDxzcGFuIGNsYXNzPSJpY28iPvCfk6M8L3NwYW4+PHNwYW4+2KfYsdiz2KfZhCDZ
vtuM2KfZhSDZh9mF2q/Yp9mG24w8L3NwYW4+CiAgICAgICAgPC9idXR0b24+CiAgICAgICAgPGJ1dHRvbiBjbGFzcz0ibmF2LWl0ZW0iIGRhdGEtdmlldz0i
cHJveGllcyIgb25jbGljaz0ic3dpdGNoVmlldygncHJveGllcycpIj4KICAgICAgICAgIDxzcGFuIGNsYXNzPSJpY28iPvCfm6E8L3NwYW4+PHNwYW4+2YXY
r9uM2LHbjNiqINm+2LHZiNqp2LPbjOKAjNmH2Kc8L3NwYW4+CiAgICAgICAgPC9idXR0b24+CiAgICAgICAgPGJ1dHRvbiBjbGFzcz0ibmF2LWl0ZW0iIGRh
dGEtdmlldz0ibG9ncyIgb25jbGljaz0ic3dpdGNoVmlldygnbG9ncycpIj4KICAgICAgICAgIDxzcGFuIGNsYXNzPSJpY28iPvCfk5w8L3NwYW4+PHNwYW4+
2YTYp9qv4oCM2YfYpyDZiCDYp9mF2YbbjNiqPC9zcGFuPgogICAgICAgIDwvYnV0dG9uPgogICAgICA8L25hdj4KCiAgICAgIDxkaXYgY2xhc3M9InNpZGVi
YXItZm9vdGVyIj4KICAgICAgICA8ZGl2IGNsYXNzPSJhZG1pbi1jaGlwIj4KICAgICAgICAgIDxkaXYgY2xhc3M9ImFkbWluLWF2YXRhciIgaWQ9ImFkbWlu
QXZhdGFyIj5BPC9kaXY+CiAgICAgICAgICA8ZGl2IGNsYXNzPSJhZG1pbi1tZXRhIj4KICAgICAgICAgICAgPGRpdiBjbGFzcz0iYWRtaW4tbmFtZSIgaWQ9
ImFkbWluTmFtZSI+2YXYr9uM2LE8L2Rpdj4KICAgICAgICAgICAgPGRpdiBjbGFzcz0iYWRtaW4taWQgbW9ubyIgaWQ9ImFkbWluSWRUZXh0Ij4tPC9kaXY+
CiAgICAgICAgICA8L2Rpdj4KICAgICAgICA8L2Rpdj4KICAgICAgICA8YnV0dG9uIGNsYXNzPSJidG4gYnRuLWRhbmdlciBidG4tc20iIHN0eWxlPSJ3aWR0
aDoxMDAlIiBvbmNsaWNrPSJsb2dvdXRDdXJyZW50KCkiPtiu2LHZiNisINin2LIg2YbYtNiz2Ko8L2J1dHRvbj4KICAgICAgPC9kaXY+CiAgICA8L2FzaWRl
PgoKICAgIDxkaXYgY2xhc3M9Im1haW4td3JhcCI+CiAgICAgIDxoZWFkZXIgY2xhc3M9InRvcGJhciI+CiAgICAgICAgPGRpdiBjbGFzcz0idG9wYmFyLWxl
ZnQiPgogICAgICAgICAgPGJ1dHRvbiBjbGFzcz0iaWNvbi1idG4gbWVudS10b2dnbGUiIG9uY2xpY2s9InRvZ2dsZVNpZGViYXIodHJ1ZSkiIGFyaWEtbGFi
ZWw9ItmF2YbZiCI+4piwPC9idXR0b24+CiAgICAgICAgICA8aDIgY2xhc3M9InBhZ2UtdGl0bGUiIGlkPSJwYWdlVGl0bGUiPtiv2KfYtNio2YjYsdivINmI
INii2YXYp9ixPC9oMj4KICAgICAgICA8L2Rpdj4KICAgICAgICA8ZGl2IGNsYXNzPSJ0b3BiYXItYWN0aW9ucyI+CiAgICAgICAgICA8YnV0dG9uIGNsYXNz
PSJidG4gYnRuLXByaW1hcnkgYnRuLXNtIiBvbmNsaWNrPSJvcGVuQWRkVXNlck1vZGFsKCkiPuKelSDaqdin2LHYqNixINis2K/bjNivPC9idXR0b24+CiAg
ICAgICAgICA8YnV0dG9uIGNsYXNzPSJpY29uLWJ0biIgb25jbGljaz0icmVmcmVzaEN1cnJlbnRWaWV3KCkiIHRpdGxlPSLYqNix2YjYstix2LPYp9mG24wi
PvCflIQ8L2J1dHRvbj4KICAgICAgICAgIDxidXR0b24gY2xhc3M9Imljb24tYnRuIiBpZD0idGhlbWVCdG4iIG9uY2xpY2s9InRvZ2dsZVRoZW1lKCkiIHRp
dGxlPSLYqti624zbjNixINm+2YjYs9iq2YciPuKYgO+4jzwvYnV0dG9uPgogICAgICAgIDwvZGl2PgogICAgICA8L2hlYWRlcj4KCiAgICAgIDxtYWluIGNs
YXNzPSJjb250ZW50Ij4KICAgICAgICA8IS0tIERBU0hCT0FSRCBWSUVXIC0tPgogICAgICAgIDxzZWN0aW9uIGlkPSJ2aWV3LWRhc2hib2FyZCIgY2xhc3M9
InZpZXciPgogICAgICAgICAgPGRpdiBjbGFzcz0ia3BpLWdyaWQiIGlkPSJkYXNoS3BpcyI+PC9kaXY+CgogICAgICAgICAgPGRpdiBjbGFzcz0iZ3JpZC0y
Ij4KICAgICAgICAgICAgPGRpdiBjbGFzcz0iY2FyZCI+CiAgICAgICAgICAgICAgPGRpdiBjbGFzcz0iY2FyZC1oZWFkIj4KICAgICAgICAgICAgICAgIDxo
MyBjbGFzcz0iY2FyZC10aXRsZSI+4pqhINqp2YbYqtix2YTigIzZh9in24wg2LPYsduM2Lk8L2gzPgogICAgICAgICAgICAgIDwvZGl2PgogICAgICAgICAg
ICAgIDxkaXYgY2xhc3M9InN3aXRjaC1yb3ciPgogICAgICAgICAgICAgICAgPGRpdiBjbGFzcz0ic3dpdGNoLWluZm8iPgogICAgICAgICAgICAgICAgICA8
ZGl2IGNsYXNzPSJzd2l0Y2gtdGl0bGUiPtqG2qnYsSDYqtiu2YHbjNmBINqp2KfYsdio2LHYp9mGINi52KfYr9uMPC9kaXY+CiAgICAgICAgICAgICAgICAg
IDxkaXYgY2xhc3M9InN3aXRjaC1kZXNjIj7aqdmE24zYryDYs9ix2KfYs9ix24wg2YHYudin2YQg24zYpyDYutuM2LHZgdi52KfZhOKAjNiz2KfYstuMINqG
2qnYsSDYqtiu2YHbjNmBPC9kaXY+CiAgICAgICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgICAgICAgIDxsYWJlbCBjbGFzcz0ic3dpdGNoIj4KICAgICAg
ICAgICAgICAgICAgPGlucHV0IHR5cGU9ImNoZWNrYm94IiBpZD0icURpc2NvdW50RW5hYmxlZCIgb25jaGFuZ2U9InF1aWNrU2F2ZVNldHRpbmcoJ2Rpc2Nv
dW50X2dsb2JhbF9lbmFibGVkJywgdGhpcy5jaGVja2VkKSIgLz4KICAgICAgICAgICAgICAgICAgPHNwYW4gY2xhc3M9InNsaWRlciI+PC9zcGFuPgogICAg
ICAgICAgICAgICAgPC9sYWJlbD4KICAgICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgICAgICA8ZGl2IGNsYXNzPSJzd2l0Y2gtcm93Ij4KICAgICAgICAg
ICAgICAgIDxkaXYgY2xhc3M9InN3aXRjaC1pbmZvIj4KICAgICAgICAgICAgICAgICAgPGRpdiBjbGFzcz0ic3dpdGNoLXRpdGxlIj7Yrdin2YTYqiDYqti5
2YXbjNix2KfYqiDYsdio2KfYqjwvZGl2PgogICAgICAgICAgICAgICAgICA8ZGl2IGNsYXNzPSJzd2l0Y2gtZGVzYyI+2YXYqtmI2YLZgSDaqdix2K/ZhiDZ
hdmI2YLYqiDZgdi52KfZhNuM2Kog2qnYp9ix2KjYsdin2YYg2LnYp9iv24w8L2Rpdj4KICAgICAgICAgICAgICAgIDwvZGl2PgogICAgICAgICAgICAgICAg
PGxhYmVsIGNsYXNzPSJzd2l0Y2ggZGFuZ2VyLXN3Ij4KICAgICAgICAgICAgICAgICAgPGlucHV0IHR5cGU9ImNoZWNrYm94IiBpZD0icU1haW50ZW5hbmNl
IiBvbmNoYW5nZT0icXVpY2tTYXZlU2V0dGluZygnbWFpbnRlbmFuY2UnLCB0aGlzLmNoZWNrZWQpIiAvPgogICAgICAgICAgICAgICAgICA8c3BhbiBjbGFz
cz0ic2xpZGVyIj48L3NwYW4+CiAgICAgICAgICAgICAgICA8L2xhYmVsPgogICAgICAgICAgICAgIDwvZGl2PgogICAgICAgICAgICAgIDxkaXYgc3R5bGU9
ImRpc3BsYXk6ZmxleDtnYXA6OHB4O2FsaWduLWl0ZW1zOmZsZXgtZW5kO21hcmdpbi10b3A6MTBweDsiPgogICAgICAgICAgICAgICAgPGRpdiBjbGFzcz0i
ZmllbGQiIHN0eWxlPSJmbGV4OjE7bWFyZ2luLWJvdHRvbTowOyI+CiAgICAgICAgICAgICAgICAgIDxsYWJlbD7Ys9mC2YEg2b7bjNi04oCM2YHYsdi2INiu
2LfZiNi3INiv2LEg2YfYsSDYqNix2LHYs9uMINqG2qnYsSDYqtiu2YHbjNmBPC9sYWJlbD4KICAgICAgICAgICAgICAgICAgPGlucHV0IHR5cGU9Im51bWJl
ciIgY2xhc3M9ImlucHV0IG1vbm8iIGlkPSJxTWF4TGluZXMiIG1pbj0iMSIgcGxhY2Vob2xkZXI9IjEwMCIgLz4KICAgICAgICAgICAgICAgIDwvZGl2Pgog
ICAgICAgICAgICAgICAgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi1wcmltYXJ5IiBvbmNsaWNrPSJxdWlja1NhdmVNYXhMaW5lcygpIj7YsNiu24zYsdmHINiz
2YLZgTwvYnV0dG9uPgogICAgICAgICAgICAgIDwvZGl2PgogICAgICAgICAgICA8L2Rpdj4KCiAgICAgICAgICAgIDxkaXYgY2xhc3M9ImNhcmQiPgogICAg
ICAgICAgICAgIDxkaXYgY2xhc3M9ImNhcmQtaGVhZCI+CiAgICAgICAgICAgICAgICA8aDMgY2xhc3M9ImNhcmQtdGl0bGUiPvCfp6Ag2YjYtti524zYqiDY
rdin2YHYuNmHIFJlZGlzPC9oMz4KICAgICAgICAgICAgICAgIDxzcGFuIGNsYXNzPSJiYWRnZSBiLWluZm8gbW9ubyIgaWQ9InJlZGlzUGN0QmFkZ2UiPjAl
PC9zcGFuPgogICAgICAgICAgICAgIDwvZGl2PgogICAgICAgICAgICAgIDxkaXYgY2xhc3M9InByb2dyZXNzLXRyYWNrIiBzdHlsZT0ibWFyZ2luLWJvdHRv
bToxMnB4OyI+CiAgICAgICAgICAgICAgICA8ZGl2IGNsYXNzPSJwcm9ncmVzcy1maWxsIiBpZD0icmVkaXNCYXIiIHN0eWxlPSJ3aWR0aDowJSI+PC9kaXY+
CiAgICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICAgICAgPGRpdiBjbGFzcz0iZ3JpZC0zIiBpZD0icmVkaXNTdGF0cyI+PC9kaXY+CiAgICAgICAgICAg
IDwvZGl2PgogICAgICAgICAgPC9kaXY+CgogICAgICAgICAgPGRpdiBjbGFzcz0iZ3JpZC0yIj4KICAgICAgICAgICAgPGRpdiBjbGFzcz0iY2FyZCI+CiAg
ICAgICAgICAgICAgPGRpdiBjbGFzcz0iY2FyZC1oZWFkIj4KICAgICAgICAgICAgICAgIDxoMyBjbGFzcz0iY2FyZC10aXRsZSI+8J+TiCDZhtmF2YjYr9in
2LEg2KjYsdix2LPbjOKAjNmH2KfbjCDYp9iu24zYsSDahtqp2LEg2KrYrtmB24zZgTwvaDM+CiAgICAgICAgICAgICAgICA8ZGl2IHN0eWxlPSJkaXNwbGF5
OmZsZXg7Z2FwOjEwcHg7Zm9udC1zaXplOjExLjVweDtjb2xvcjp2YXIoLS10ZXh0LW11dGVkKTsiPgogICAgICAgICAgICAgICAgICA8c3Bhbj48c3BhbiBz
dHlsZT0iY29sb3I6dmFyKC0tcHJpbWFyeSkiPuKXjzwvc3Bhbj4g2qnZhCDYrti32YjYtzwvc3Bhbj4KICAgICAgICAgICAgICAgICAgPHNwYW4+PHNwYW4g
c3R5bGU9ImNvbG9yOnZhcigtLXN1Y2Nlc3MpIj7il488L3NwYW4+INiq2K7ZgduM2YHigIzYr9in2LE8L3NwYW4+CiAgICAgICAgICAgICAgICA8L2Rpdj4K
ICAgICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgICAgICA8ZGl2IGlkPSJkYXNoQ2hhcnQiIGNsYXNzPSJjaGFydC1ib3giPjwvZGl2PgogICAgICAgICAg
ICA8L2Rpdj4KCiAgICAgICAgICAgIDxkaXYgY2xhc3M9ImNhcmQiPgogICAgICAgICAgICAgIDxkaXYgY2xhc3M9ImNhcmQtaGVhZCI+CiAgICAgICAgICAg
ICAgICA8aDMgY2xhc3M9ImNhcmQtdGl0bGUiPvCfj4Yg2KjYsdiq2LHbjNmGINqp2KfYsdio2LHYp9mGPC9oMz4KICAgICAgICAgICAgICAgIDxidXR0b24g
Y2xhc3M9ImJ0biBidG4tZ2hvc3QgYnRuLXhzIiBvbmNsaWNrPSJzd2l0Y2hWaWV3KCd1c2VycycpIj7Zhdi02KfZh9iv2Ycg2YfZhdmHPC9idXR0b24+CiAg
ICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICAgICAgPGRpdiBpZD0iZGFzaFRvcFVzZXJzIj48L2Rpdj4KICAgICAgICAgICAgPC9kaXY+CiAgICAgICAg
ICA8L2Rpdj4KICAgICAgICA8L3NlY3Rpb24+CgogICAgICAgIDwhLS0gVVNFUlMgVklFVyAtLT4KICAgICAgICA8c2VjdGlvbiBpZD0idmlldy11c2VycyIg
Y2xhc3M9InZpZXcgaGlkZGVuIj4KICAgICAgICAgIDxkaXYgY2xhc3M9InRvb2xiYXIiPgogICAgICAgICAgICA8ZGl2IGNsYXNzPSJzZWFyY2gtYm94Ij4K
ICAgICAgICAgICAgICA8aW5wdXQgdHlwZT0idGV4dCIgY2xhc3M9ImlucHV0IiBpZD0idXNlclNlYXJjaCIgcGxhY2Vob2xkZXI9IvCflI0g2KzYs9iq2KzZ
iCDYqNinINmG2KfZhdiMINuM2YjYstix2YbbjNmF2Iwg2KLbjNiv24wg2LnYr9iv24zYjCDZhtmC2LQg24zYpyDbjNin2K/Yr9in2LTYqi4uLiIgb25pbnB1
dD0ib25Vc2VyRmlsdGVyQ2hhbmdlKCkiIC8+CiAgICAgICAgICAgIDwvZGl2PgogICAgICAgICAgICA8c2VsZWN0IGNsYXNzPSJzZWxlY3QiIGlkPSJyb2xl
RmlsdGVyIiBzdHlsZT0id2lkdGg6YXV0bzttaW4td2lkdGg6MTMwcHg7IiBvbmNoYW5nZT0ib25Vc2VyRmlsdGVyQ2hhbmdlKCkiPgogICAgICAgICAgICAg
IDxvcHRpb24gdmFsdWU9ImFsbCI+2YfZhdmHINmG2YLYtOKAjNmH2Kc8L29wdGlvbj4KICAgICAgICAgICAgPC9zZWxlY3Q+CiAgICAgICAgICAgIDxzZWxl
Y3QgY2xhc3M9InNlbGVjdCIgaWQ9InVzZXJTb3J0IiBzdHlsZT0id2lkdGg6YXV0bzttaW4td2lkdGg6MTU1cHg7IiBvbmNoYW5nZT0ib25Vc2VyRmlsdGVy
Q2hhbmdlKCkiPgogICAgICAgICAgICAgIDxvcHRpb24gdmFsdWU9Imxhc3Rfc2VlbiI+2KzYr9uM2K/Yqtix24zZhiDZgdi52KfZhNuM2Ko8L29wdGlvbj4K
ICAgICAgICAgICAgICA8b3B0aW9uIHZhbHVlPSJ1c2VkX2Rlc2MiPtio24zYtNiq2LHbjNmGINmE24zZhtqpINiz2KfYrtiq2YfigIzYtNiv2Yc8L29wdGlv
bj4KICAgICAgICAgICAgICA8b3B0aW9uIHZhbHVlPSJkaXNjX2xpbmVzX2Rlc2MiPtio24zYtNiq2LHbjNmGINiu2Lcg2obaqeKAjNi02K/Zhzwvb3B0aW9u
PgogICAgICAgICAgICAgIDxvcHRpb24gdmFsdWU9ImRpc2NfdG9kYXlfZGVzYyI+2KjbjNi02KrYsduM2YYg2obaqSDYp9mF2LHZiNiyPC9vcHRpb24+CiAg
ICAgICAgICAgICAgPG9wdGlvbiB2YWx1ZT0iaXNvbGF0ZWRfZGVzYyI+2KjbjNi02KrYsduM2YYg2YTbjNmG2qkg2YHYudin2YQ8L29wdGlvbj4KICAgICAg
ICAgICAgICA8b3B0aW9uIHZhbHVlPSJpZF9hc2MiPtii24zYr9uMINi52K/Yr9uMPC9vcHRpb24+CiAgICAgICAgICAgIDwvc2VsZWN0PgogICAgICAgICAg
ICA8YnV0dG9uIGNsYXNzPSJidG4gYnRuLWdob3N0IiBvbmNsaWNrPSJleHBvcnRVc2Vyc0NzdigpIj7wn5OlINiu2LHZiNis24wgQ1NWPC9idXR0b24+CiAg
ICAgICAgICA8L2Rpdj4KCiAgICAgICAgICA8ZGl2IGNsYXNzPSJwaWxsLWJhciIgaWQ9InVzZXJGaWx0ZXJQaWxscyI+CiAgICAgICAgICAgIDxidXR0b24g
Y2xhc3M9InBpbGwgYWN0aXZlIiBkYXRhLWZpbHRlcj0iYWxsIiBvbmNsaWNrPSJzZXRVc2VyRmlsdGVyKCdhbGwnKSI+2YfZhdmHPC9idXR0b24+CiAgICAg
ICAgICAgIDxidXR0b24gY2xhc3M9InBpbGwiIGRhdGEtZmlsdGVyPSJhY3RpdmUiIG9uY2xpY2s9InNldFVzZXJGaWx0ZXIoJ2FjdGl2ZScpIj7inIUg2YHY
udin2YQ8L2J1dHRvbj4KICAgICAgICAgICAgPGJ1dHRvbiBjbGFzcz0icGlsbCIgZGF0YS1maWx0ZXI9ImJsb2NrZWQiIG9uY2xpY2s9InNldFVzZXJGaWx0
ZXIoJ2Jsb2NrZWQnKSI+8J+aqyDZhdiz2K/ZiNivPC9idXR0b24+CiAgICAgICAgICAgIDxidXR0b24gY2xhc3M9InBpbGwiIGRhdGEtZmlsdGVyPSJ1bmF1
dGhvcml6ZWQiIG9uY2xpY2s9InNldFVzZXJGaWx0ZXIoJ3VuYXV0aG9yaXplZCcpIj7ij7Mg2KjYr9mI2YYg2YXYrNmI2LI8L2J1dHRvbj4KICAgICAgICAg
ICAgPGJ1dHRvbiBjbGFzcz0icGlsbCIgZGF0YS1maWx0ZXI9ImV4cGlyZWQiIG9uY2xpY2s9InNldFVzZXJGaWx0ZXIoJ2V4cGlyZWQnKSI+4oybINmF2YbZ
gti224zigIzYtNiv2Yc8L2J1dHRvbj4KICAgICAgICAgICAgPGJ1dHRvbiBjbGFzcz0icGlsbCIgZGF0YS1maWx0ZXI9ImRpc2Nfb24iIG9uY2xpY2s9InNl
dFVzZXJGaWx0ZXIoJ2Rpc2Nfb24nKSI+8J+OqyDahtqp2LEg2YHYudin2YQ8L2J1dHRvbj4KICAgICAgICAgICAgPGJ1dHRvbiBjbGFzcz0icGlsbCIgZGF0
YS1maWx0ZXI9ImRpc2Nfb2ZmIiBvbmNsaWNrPSJzZXRVc2VyRmlsdGVyKCdkaXNjX29mZicpIj7wn5SSINqG2qnYsSDYutuM2LHZgdi52KfZhDwvYnV0dG9u
PgogICAgICAgICAgICA8YnV0dG9uIGNsYXNzPSJwaWxsIiBkYXRhLWZpbHRlcj0iY3JlYXRvcnMiIG9uY2xpY2s9InNldFVzZXJGaWx0ZXIoJ2NyZWF0b3Jz
JykiPvCflJcg2LPYp9iy2YbYr9qv2KfZhiDZhNuM2YbaqTwvYnV0dG9uPgogICAgICAgICAgICA8YnV0dG9uIGNsYXNzPSJwaWxsIiBkYXRhLWZpbHRlcj0i
YWRtaW5zIiBvbmNsaWNrPSJzZXRVc2VyRmlsdGVyKCdhZG1pbnMnKSI+8J+RkSDYp9iv2YXbjNmG4oCM2YfYpzwvYnV0dG9uPgogICAgICAgICAgPC9kaXY+
CgogICAgICAgICAgPGRpdiBpZD0iYnVsa0JhciIgY2xhc3M9ImJ1bGstYmFyIGhpZGRlbiI+CiAgICAgICAgICAgIDxkaXY+PHN0cm9uZyBpZD0iYnVsa0Nv
dW50Ij4wPC9zdHJvbmc+INqp2KfYsdio2LEg2KfZhtiq2K7Yp9ioINi02K/ZhzwvZGl2PgogICAgICAgICAgICA8ZGl2IHN0eWxlPSJkaXNwbGF5OmZsZXg7
Z2FwOjZweDtmbGV4LXdyYXA6d3JhcDsiPgogICAgICAgICAgICAgIDxidXR0b24gY2xhc3M9ImJ0biBidG4tc3VjY2VzcyIgb25jbGljaz0icnVuQnVsa0Fj
dGlvbignYXBwcm92ZScpIj7inIUg2KrYp9uM24zYrzwvYnV0dG9uPgogICAgICAgICAgICAgIDxidXR0b24gY2xhc3M9ImJ0biBidG4td2FybmluZyIgb25j
bGljaz0icnVuQnVsa0FjdGlvbigncmV2b2tlJykiPtmE2LrZiCDZhdis2YjYsjwvYnV0dG9uPgogICAgICAgICAgICAgIDxidXR0b24gY2xhc3M9ImJ0biBi
dG4tZGFuZ2VyIiBvbmNsaWNrPSJydW5CdWxrQWN0aW9uKCdibG9jaycpIj7wn5qrINio2YTYp9qpPC9idXR0b24+CiAgICAgICAgICAgICAgPGJ1dHRvbiBj
bGFzcz0iYnRuIGJ0bi1naG9zdCIgc3R5bGU9ImNvbG9yOiNmZmY7YmFja2dyb3VuZDpyZ2JhKDI1NSwyNTUsMjU1LDAuMTQpO2JvcmRlci1jb2xvcjpyZ2Jh
KDI1NSwyNTUsMjU1LDAuMjIpIiBvbmNsaWNrPSJydW5CdWxrQWN0aW9uKCd1bmJsb2NrJykiPtii2YbYqNmE2KfaqTwvYnV0dG9uPgogICAgICAgICAgICAg
IDxidXR0b24gY2xhc3M9ImJ0biBidG4tc3VjY2VzcyIgb25jbGljaz0icnVuQnVsa0FjdGlvbignZW5hYmxlX2Rpc2NvdW50JykiPvCfjqsg2YHYudin2YTi
gIzYs9in2LLbjCDahtqp2LE8L2J1dHRvbj4KICAgICAgICAgICAgICA8YnV0dG9uIGNsYXNzPSJidG4gYnRuLWRhbmdlciIgb25jbGljaz0icnVuQnVsa0Fj
dGlvbignZGlzYWJsZV9kaXNjb3VudCcpIj7wn5SSINmC2LfYuSDahtqp2LE8L2J1dHRvbj4KICAgICAgICAgICAgICA8YnV0dG9uIGNsYXNzPSJidG4gYnRu
LWdob3N0IiBzdHlsZT0iY29sb3I6I2ZmZjtiYWNrZ3JvdW5kOnJnYmEoMjU1LDI1NSwyNTUsMC4xNCk7Ym9yZGVyLWNvbG9yOnJnYmEoMjU1LDI1NSwyNTUs
MC4yMikiIG9uY2xpY2s9Im9wZW5CdWxrUHJvbXB0KCdzZXRfZGlzY291bnRfbWF4JykiPtiz2YLZgSDYrti3INqG2qnYsTwvYnV0dG9uPgogICAgICAgICAg
ICAgIDxidXR0b24gY2xhc3M9ImJ0biBidG4tZ2hvc3QiIHN0eWxlPSJjb2xvcjojZmZmO2JhY2tncm91bmQ6cmdiYSgyNTUsMjU1LDI1NSwwLjE0KTtib3Jk
ZXItY29sb3I6cmdiYSgyNTUsMjU1LDI1NSwwLjIyKSIgb25jbGljaz0ib3BlbkJ1bGtQcm9tcHQoJ3NldF9xdW90YScpIj7Ys9mH2YXbjNmHINmE24zZhtqp
PC9idXR0b24+CiAgICAgICAgICAgICAgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi1naG9zdCIgc3R5bGU9ImNvbG9yOiNmZmY7YmFja2dyb3VuZDpyZ2JhKDI1
NSwyNTUsMjU1LDAuMTQpO2JvcmRlci1jb2xvcjpyZ2JhKDI1NSwyNTUsMjU1LDAuMjIpIiBvbmNsaWNrPSJvcGVuQnVsa1Byb21wdCgnc2V0X3JvbGUnKSI+
2KrYuduM24zZhiDZhtmC2LQ8L2J1dHRvbj4KICAgICAgICAgICAgICA8YnV0dG9uIGNsYXNzPSJidG4gYnRuLWdob3N0IiBzdHlsZT0iY29sb3I6I2ZmZjti
YWNrZ3JvdW5kOnJnYmEoMjU1LDI1NSwyNTUsMC4xNCk7Ym9yZGVyLWNvbG9yOnJnYmEoMjU1LDI1NSwyNTUsMC4yMikiIG9uY2xpY2s9InJ1bkJ1bGtBY3Rp
b24oJ3Jlc2V0X2RhaWx5X2Rpc2NvdW50JykiPtix24zYs9iqINqG2qkg2KfZhdix2YjYsjwvYnV0dG9uPgogICAgICAgICAgICAgIDxidXR0b24gY2xhc3M9
ImJ0biBidG4tZ2hvc3QiIHN0eWxlPSJjb2xvcjojZmZmO2JhY2tncm91bmQ6dHJhbnNwYXJlbnQ7Ym9yZGVyLWNvbG9yOnJnYmEoMjU1LDI1NSwyNTUsMC4z
KSIgb25jbGljaz0iY2xlYXJTZWxlY3Rpb24oKSI+2YTYutmIPC9idXR0b24+CiAgICAgICAgICAgIDwvZGl2PgogICAgICAgICAgPC9kaXY+CgogICAgICAg
ICAgPGRpdiBzdHlsZT0iZGlzcGxheTpmbGV4O2p1c3RpZnktY29udGVudDpzcGFjZS1iZXR3ZWVuO2FsaWduLWl0ZW1zOmNlbnRlcjttYXJnaW4tYm90dG9t
OjhweDtmb250LXNpemU6MTJweDtjb2xvcjp2YXIoLS10ZXh0LW11dGVkKTsiPgogICAgICAgICAgICA8c3BhbiBpZD0idXNlcnNDb3VudEluZm8iPjAg2qnY
p9ix2KjYsTwvc3Bhbj4KICAgICAgICAgICAgPGxhYmVsIHN0eWxlPSJkaXNwbGF5OmlubGluZS1mbGV4O2FsaWduLWl0ZW1zOmNlbnRlcjtnYXA6NnB4O2N1
cnNvcjpwb2ludGVyOyI+CiAgICAgICAgICAgICAgPGlucHV0IHR5cGU9ImNoZWNrYm94IiBjbGFzcz0iY2hrIiBpZD0ic2VsZWN0QWxsTW9iaWxlIiBvbmNo
YW5nZT0idG9nZ2xlU2VsZWN0UGFnZSh0aGlzLmNoZWNrZWQpIiAvPgogICAgICAgICAgICAgINin2YbYqtiu2KfYqCDZh9mF2Ycg2KfbjNmGINi12YHYrdmH
CiAgICAgICAgICAgIDwvbGFiZWw+CiAgICAgICAgICA8L2Rpdj4KCiAgICAgICAgICA8ZGl2IGNsYXNzPSJ0YWJsZS13cmFwIj4KICAgICAgICAgICAgPHRh
YmxlPgogICAgICAgICAgICAgIDx0aGVhZD4KICAgICAgICAgICAgICAgIDx0cj4KICAgICAgICAgICAgICAgICAgPHRoIHN0eWxlPSJ3aWR0aDozNnB4OyI+
PGlucHV0IHR5cGU9ImNoZWNrYm94IiBjbGFzcz0iY2hrIiBpZD0ic2VsZWN0QWxsQ2hrIiBvbmNoYW5nZT0idG9nZ2xlU2VsZWN0UGFnZSh0aGlzLmNoZWNr
ZWQpIiAvPjwvdGg+CiAgICAgICAgICAgICAgICAgIDx0aD7aqdin2LHYqNixPC90aD4KICAgICAgICAgICAgICAgICAgPHRoPtmI2LbYuduM2KogLyDZhtmC
2LQ8L3RoPgogICAgICAgICAgICAgICAgICA8dGg+2LPZh9mF24zZhyDZhNuM2YbaqTwvdGg+CiAgICAgICAgICAgICAgICAgIDx0aD7ahtqp2LEg2KrYrtmB
24zZgTwvdGg+CiAgICAgICAgICAgICAgICAgIDx0aD7Zhdi12LHZgSDahtqp2LEgKNin2YXYsdmI2LIgLyDaqdmEKTwvdGg+CiAgICAgICAgICAgICAgICAg
IDx0aD7Yp9mG2YLYttinPC90aD4KICAgICAgICAgICAgICAgICAgPHRoPti52YXZhNuM2KfYqjwvdGg+CiAgICAgICAgICAgICAgICA8L3RyPgogICAgICAg
ICAgICAgIDwvdGhlYWQ+CiAgICAgICAgICAgICAgPHRib2R5IGlkPSJ1c2Vyc1Rib2R5Ij48L3Rib2R5PgogICAgICAgICAgICA8L3RhYmxlPgogICAgICAg
ICAgPC9kaXY+CgogICAgICAgICAgPGRpdiBjbGFzcz0idXNlci1jYXJkcyIgaWQ9InVzZXJzQ2FyZHMiPjwvZGl2PgogICAgICAgICAgPGRpdiBjbGFzcz0i
cGFnaW5hdGlvbiIgaWQ9InVzZXJzUGFnaW5hdGlvbiI+PC9kaXY+CiAgICAgICAgPC9zZWN0aW9uPgoKICAgICAgICA8IS0tIFBFTkRJTkcgUkVRVUVTVFMg
VklFVyAtLT4KICAgICAgICA8c2VjdGlvbiBpZD0idmlldy1wZW5kaW5nIiBjbGFzcz0idmlldyBoaWRkZW4iPgogICAgICAgICAgPGRpdiBjbGFzcz0iY2Fy
ZCI+CiAgICAgICAgICAgIDxkaXYgY2xhc3M9ImNhcmQtaGVhZCI+CiAgICAgICAgICAgICAgPGgzIGNsYXNzPSJjYXJkLXRpdGxlIj7wn5SUINiv2LHYrtmI
2KfYs9iq4oCM2YfYp9uMINiv2LPYqtix2LPbjCDYr9ixINin2YbYqti42KfYsSDYqtin24zbjNivPC9oMz4KICAgICAgICAgICAgICA8YnV0dG9uIGNsYXNz
PSJidG4gYnRuLWdob3N0IGJ0bi1zbSIgb25jbGljaz0ibG9hZFBlbmRpbmcoKSI+2KjYsdmI2LLYsdiz2KfZhtuMPC9idXR0b24+CiAgICAgICAgICAgIDwv
ZGl2PgogICAgICAgICAgICA8ZGl2IGlkPSJwZW5kaW5nTGlzdCI+PC9kaXY+CiAgICAgICAgICA8L2Rpdj4KICAgICAgICA8L3NlY3Rpb24+CgogICAgICAg
IDwhLS0gU0VUVElOR1MgVklFVyAtLT4KICAgICAgICA8c2VjdGlvbiBpZD0idmlldy1zZXR0aW5ncyIgY2xhc3M9InZpZXcgaGlkZGVuIj4KICAgICAgICAg
IDxkaXYgY2xhc3M9ImdyaWQtMiI+CiAgICAgICAgICAgIDxkaXYgY2xhc3M9ImNhcmQiPgogICAgICAgICAgICAgIDxkaXYgY2xhc3M9ImNhcmQtaGVhZCI+
CiAgICAgICAgICAgICAgICA8aDMgY2xhc3M9ImNhcmQtdGl0bGUiPvCfjqsg2KrZhti424zZhdin2Kog2obaqdixINiq2K7ZgduM2YEg2qnYp9ix2KjYsdin
2YYg2LnYp9iv24w8L2gzPgogICAgICAgICAgICAgIDwvZGl2PgogICAgICAgICAgICAgIDxkaXYgY2xhc3M9InN3aXRjaC1yb3ciPgogICAgICAgICAgICAg
ICAgPGRpdiBjbGFzcz0ic3dpdGNoLWluZm8iPgogICAgICAgICAgICAgICAgICA8ZGl2IGNsYXNzPSJzd2l0Y2gtdGl0bGUiPtmB2LnYp9mEINio2YjYr9mG
INiz2LHYp9iz2LHbjCDahtqp2LEg2KrYrtmB24zZgTwvZGl2PgogICAgICAgICAgICAgICAgICA8ZGl2IGNsYXNzPSJzd2l0Y2gtZGVzYyI+2K/YsSDYtdmI
2LHYqiDYrtin2YXZiNi0INi02K/ZhtiMINmH24zahiDaqdin2LHYqNixINi52KfYr9uMINin2YXaqdin2YYg2KfYs9iq2YHYp9iv2Ycg2KfYsiDahtqp2LEg
2LHYpyDZhtiv2KfYsdivPC9kaXY+CiAgICAgICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgICAgICAgIDxsYWJlbCBjbGFzcz0ic3dpdGNoIj4KICAgICAg
ICAgICAgICAgICAgPGlucHV0IHR5cGU9ImNoZWNrYm94IiBpZD0ic2V0RGlzY291bnRHbG9iYWwiIC8+CiAgICAgICAgICAgICAgICAgIDxzcGFuIGNsYXNz
PSJzbGlkZXIiPjwvc3Bhbj4KICAgICAgICAgICAgICAgIDwvbGFiZWw+CiAgICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICAgICAgPGRpdiBjbGFzcz0i
ZmllbGQiPgogICAgICAgICAgICAgICAgPGxhYmVsPtit2K/Yp9qp2KvYsSDYqti52K/Yp9ivINiu2Lcg2K/YsSDZh9ixINio2LHYsdiz24wgKNm+24zYtOKA
jNmB2LHYtjogMTAwKTwvbGFiZWw+CiAgICAgICAgICAgICAgICA8aW5wdXQgdHlwZT0ibnVtYmVyIiBjbGFzcz0iaW5wdXQgbW9ubyIgaWQ9InNldERpc2Nv
dW50TWF4TGluZXMiIG1pbj0iMSIgLz4KICAgICAgICAgICAgICAgIDxkaXYgY2xhc3M9ImhpbnQiPtio2LHYp9uMINqp2KfYsdio2LHYp9mGINi52KfYr9uM
INin2LnZhdin2YQg2YXbjOKAjNi02YjYryAo2YLYp9io2YQg2KrYutuM24zYsSDYp9iu2KrYtdin2LXbjCDYr9ixINqp2KfYsdiqINmH2LEg2qnYp9ix2KjY
sdibINin2K/ZhduM2YbigIzZh9inINmG2KfZhdit2K/ZiNivINmH2LPYqtmG2K8pLjwvZGl2PgogICAgICAgICAgICAgIDwvZGl2PgogICAgICAgICAgICAg
IDxkaXYgY2xhc3M9ImZpZWxkIj4KICAgICAgICAgICAgICAgIDxsYWJlbD7YsdmB2KrYp9ixINmH2Ybar9in2YUg2KfYsdiz2KfZhCDYqNuM2LTYqtixINin
2LIg2LPZgtmBINmF2KzYp9iyPC9sYWJlbD4KICAgICAgICAgICAgICAgIDxzZWxlY3QgY2xhc3M9InNlbGVjdCIgaWQ9InNldERpc2NvdW50T3ZlcmZsb3ci
PgogICAgICAgICAgICAgICAgICA8b3B0aW9uIHZhbHVlPSJyZWplY3QiPtix2K8g2qnYsdiv2YYg2K/Ysdiu2YjYp9iz2Kog2KjYpyDZhtmF2KfbjNi0INm+
24zYp9mFINiu2LfYpyAo2b7bjNi02YbZh9in2K/bjCk8L29wdGlvbj4KICAgICAgICAgICAgICAgICAgPG9wdGlvbiB2YWx1ZT0idHJ1bmNhdGUiPtio2LHY
sdiz24wg2K7ZiNiv2qnYp9ixINmB2YLYtyDYqtinINiz2YLZgSDZhdis2KfYsiAo2KjYsdi0INmE24zYs9iqKTwvb3B0aW9uPgogICAgICAgICAgICAgICAg
PC9zZWxlY3Q+CiAgICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICAgICAgPGRpdiBjbGFzcz0iZ3JpZC0yIiBzdHlsZT0ibWFyZ2luLWJvdHRvbTowOyI+
CiAgICAgICAgICAgICAgICA8ZGl2IGNsYXNzPSJmaWVsZCI+CiAgICAgICAgICAgICAgICAgIDxsYWJlbD7Ys9mC2YEg2K7YtyDYsdmI2LLYp9mG2Ycg2b7b
jNi04oCM2YHYsdi2ICgtMSA9INmG2KfZhdit2K/ZiNivKTwvbGFiZWw+CiAgICAgICAgICAgICAgICAgIDxpbnB1dCB0eXBlPSJudW1iZXIiIGNsYXNzPSJp
bnB1dCBtb25vIiBpZD0ic2V0RGlzY291bnREYWlseSIgbWluPSItMSIgLz4KICAgICAgICAgICAgICAgIDwvZGl2PgogICAgICAgICAgICAgICAgPGRpdiBj
bGFzcz0iZmllbGQiPgogICAgICAgICAgICAgICAgICA8bGFiZWw+2YHYp9i12YTZhyDYp9mG2KrYuNin2LEg2KjbjNmGINio2LHYsdiz24zigIzZh9inICjY
q9in2YbbjNmHKTwvbGFiZWw+CiAgICAgICAgICAgICAgICAgIDxpbnB1dCB0eXBlPSJudW1iZXIiIGNsYXNzPSJpbnB1dCBtb25vIiBpZD0ic2V0RGlzY291
bnRDb29sZG93biIgbWluPSIwIiAvPgogICAgICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICAgIDwvZGl2PgoKICAg
ICAgICAgICAgPGRpdiBjbGFzcz0iY2FyZCI+CiAgICAgICAgICAgICAgPGRpdiBjbGFzcz0iY2FyZC1oZWFkIj4KICAgICAgICAgICAgICAgIDxoMyBjbGFz
cz0iY2FyZC10aXRsZSI+8J+MjSDYqtmG2LjbjNmF2KfYqiDaqdmE24wg2Ygg2LPZh9mF24zZhyDYs9in2YXYp9mG2Yc8L2gzPgogICAgICAgICAgICAgIDwv
ZGl2PgogICAgICAgICAgICAgIDxkaXYgY2xhc3M9InN3aXRjaC1yb3ciPgogICAgICAgICAgICAgICAgPGRpdiBjbGFzcz0ic3dpdGNoLWluZm8iPgogICAg
ICAgICAgICAgICAgICA8ZGl2IGNsYXNzPSJzd2l0Y2gtdGl0bGUiPtit2KfZhNiqINiq2LnZhduM2LHYp9iqICjYrtin2YXZiNi0INqp2LHYr9mGINix2KjY
p9iqINio2LHYp9uMINqp2KfYsdio2LHYp9mGKTwvZGl2PgogICAgICAgICAgICAgICAgICA8ZGl2IGNsYXNzPSJzd2l0Y2gtZGVzYyI+2YHZgti3INin2K/Z
hduM2YbigIzZh9inINio2Ycg2LHYqNin2Kog2K/Ys9iq2LHYs9uMINiu2YjYp9mH2YbYryDYr9in2LTYqjwvZGl2PgogICAgICAgICAgICAgICAgPC9kaXY+
CiAgICAgICAgICAgICAgICA8bGFiZWwgY2xhc3M9InN3aXRjaCBkYW5nZXItc3ciPgogICAgICAgICAgICAgICAgICA8aW5wdXQgdHlwZT0iY2hlY2tib3gi
IGlkPSJzZXRNYWludGVuYW5jZSIgLz4KICAgICAgICAgICAgICAgICAgPHNwYW4gY2xhc3M9InNsaWRlciI+PC9zcGFuPgogICAgICAgICAgICAgICAgPC9s
YWJlbD4KICAgICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgICAgICA8ZGl2IGNsYXNzPSJncmlkLTIiIHN0eWxlPSJtYXJnaW4tYm90dG9tOjA7Ij4KICAg
ICAgICAgICAgICAgIDxkaXYgY2xhc3M9ImZpZWxkIj4KICAgICAgICAgICAgICAgICAgPGxhYmVsPtiz2YLZgSDaqdmEINmG2YHYsdin2Kog2LPYp9iy2YbY
r9mHINmE24zZhtqpICgwID0g2YbYp9mF2K3Yr9mI2K8pPC9sYWJlbD4KICAgICAgICAgICAgICAgICAgPGlucHV0IHR5cGU9Im51bWJlciIgY2xhc3M9Imlu
cHV0IG1vbm8iIGlkPSJzZXRNYXhDcmVhdG9ycyIgbWluPSIwIiAvPgogICAgICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICAgICAgICA8ZGl2IGNsYXNz
PSJmaWVsZCI+CiAgICAgICAgICAgICAgICAgIDxsYWJlbD7Ys9mH2YXbjNmHINm+24zYtOKAjNmB2LHYtiDZhNuM2YbaqSDZh9ixINqp2KfYsdio2LEgKC0x
ID0g2YbYp9mF2K3Yr9mI2K8pPC9sYWJlbD4KICAgICAgICAgICAgICAgICAgPGlucHV0IHR5cGU9Im51bWJlciIgY2xhc3M9ImlucHV0IG1vbm8iIGlkPSJz
ZXREZWZhdWx0UXVvdGEiIG1pbj0iLTEiIC8+CiAgICAgICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgICAgICA8ZGl2
IGNsYXNzPSJncmlkLTIiIHN0eWxlPSJtYXJnaW4tYm90dG9tOjA7Ij4KICAgICAgICAgICAgICAgIDxkaXYgY2xhc3M9ImZpZWxkIj4KICAgICAgICAgICAg
ICAgICAgPGxhYmVsPtmG2YjYs9in2LLbjCDYrtmI2K/aqdin2LEg2KrZiNqp2YYgKEF1dG8tUmVmcmVzaCk8L2xhYmVsPgogICAgICAgICAgICAgICAgICA8
c2VsZWN0IGNsYXNzPSJzZWxlY3QiIGlkPSJzZXRBdXRvUmVmcmVzaCI+CiAgICAgICAgICAgICAgICAgICAgPG9wdGlvbiB2YWx1ZT0iMCI+2LrbjNix2YHY
udin2YQ8L29wdGlvbj4KICAgICAgICAgICAgICAgICAgICA8b3B0aW9uIHZhbHVlPSIyMTYwMCI+2YfYsSDbtiDYs9in2LnYqjwvb3B0aW9uPgogICAgICAg
ICAgICAgICAgICAgIDxvcHRpb24gdmFsdWU9IjQzMjAwIj7Zh9ixINux27Ig2LPYp9i52Ko8L29wdGlvbj4KICAgICAgICAgICAgICAgICAgICA8b3B0aW9u
IHZhbHVlPSI4NjQwMCI+2YfYsSDbstu0INiz2KfYudiqPC9vcHRpb24+CiAgICAgICAgICAgICAgICAgIDwvc2VsZWN0PgogICAgICAgICAgICAgICAgPC9k
aXY+CiAgICAgICAgICAgICAgICA8ZGl2IGNsYXNzPSJmaWVsZCI+CiAgICAgICAgICAgICAgICAgIDxsYWJlbD7Zvtin24zYtCDYrtmI2K/aqdin2LEg2b7Y
syDYp9iyINiu2LHbjNivPC9sYWJlbD4KICAgICAgICAgICAgICAgICAgPHNlbGVjdCBjbGFzcz0ic2VsZWN0IiBpZD0ic2V0UG9zdE9yZGVyIj4KICAgICAg
ICAgICAgICAgICAgICA8b3B0aW9uIHZhbHVlPSIwIj7Yrtin2YXZiNi0ICjZgdmC2Lcg2K/Ys9iq24wpPC9vcHRpb24+CiAgICAgICAgICAgICAgICAgICAg
PG9wdGlvbiB2YWx1ZT0iOTAwIj7Zh9ixINux27Ug2K/ZgtuM2YLZhzwvb3B0aW9uPgogICAgICAgICAgICAgICAgICAgIDxvcHRpb24gdmFsdWU9IjE4MDAi
PtmH2LEg27PbsCDYr9mC24zZgtmHPC9vcHRpb24+CiAgICAgICAgICAgICAgICAgICAgPG9wdGlvbiB2YWx1ZT0iMzYwMCI+2YfYsSDbsSDYs9in2LnYqjwv
b3B0aW9uPgogICAgICAgICAgICAgICAgICAgIDxvcHRpb24gdmFsdWU9IjEwODAwIj7Zh9ixINuzINiz2KfYudiqPC9vcHRpb24+CiAgICAgICAgICAgICAg
ICAgIDwvc2VsZWN0PgogICAgICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICAgICAgPGRpdiBzdHlsZT0ibWFyZ2lu
LXRvcDo4cHg7Ij4KICAgICAgICAgICAgICAgIDxidXR0b24gY2xhc3M9ImJ0biBidG4tZ2hvc3QgYnRuLXNtIiBvbmNsaWNrPSJydW5MZWdhY3lNaWdyYXRp
b24oKSI+8J+UhCDZh9mF2q/Yp9mF4oCM2LPYp9iy24wg2YTbjNmG2qnigIzZh9in24wg2YLYr9uM2YXbjCDaqdin2LHYqNix2KfZhiAoTWlncmF0aW9uKTwv
YnV0dG9uPgogICAgICAgICAgICAgIDwvZGl2PgogICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgIDwvZGl2PgoKICAgICAgICAgIDxkaXYgY2xhc3M9ImNh
cmQiPgogICAgICAgICAgICA8ZGl2IGNsYXNzPSJjYXJkLWhlYWQiPgogICAgICAgICAgICAgIDxoMyBjbGFzcz0iY2FyZC10aXRsZSI+8J+nqSDYr9iz2KrY
sdiz24zigIzZh9in24wg2b7bjNi04oCM2YHYsdi2INqp2KfYsdio2LHYp9mGINi52KfYr9uMPC9oMz4KICAgICAgICAgICAgICA8c3BhbiBjbGFzcz0iaGlu
dCIgc3R5bGU9Im1hcmdpbjowOyI+2qnYp9ix2KjYsdin2YbbjCDaqdmHINiv2LPYqtix2LPbjCDYotmG4oCM2YfYpyDYsdmI24wgwqvZvtuM2LTigIzZgdix
2LbCuyDYqNin2LTYryDYp9iyINin24zZhiDYp9mE2q/ZiCDZvtuM2LHZiNuMINmF24zigIzaqdmG2YbYry48L3NwYW4+CiAgICAgICAgICAgIDwvZGl2Pgog
ICAgICAgICAgICA8ZGl2IGNsYXNzPSJncmlkLTIiIGlkPSJkZWZhdWx0UGVybXNHcmlkIj48L2Rpdj4KICAgICAgICAgICAgPGRpdiBzdHlsZT0iZGlzcGxh
eTpmbGV4O2p1c3RpZnktY29udGVudDpmbGV4LWVuZDttYXJnaW4tdG9wOjEycHg7Ij4KICAgICAgICAgICAgICA8YnV0dG9uIGNsYXNzPSJidG4gYnRuLXBy
aW1hcnkiIG9uY2xpY2s9InNhdmVHbG9iYWxTZXR0aW5ncygpIj7wn5K+INiw2K7bjNix2Ycg2KrZhdin2YXbjCDYqtmG2LjbjNmF2KfYqjwvYnV0dG9uPgog
ICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgIDwvZGl2PgogICAgICAgIDwvc2VjdGlvbj4KCiAgICAgICAgPCEtLSBCUk9BRENBU1QgVklFVyAtLT4KICAg
ICAgICA8c2VjdGlvbiBpZD0idmlldy1icm9hZGNhc3QiIGNsYXNzPSJ2aWV3IGhpZGRlbiI+CiAgICAgICAgICA8ZGl2IGNsYXNzPSJjYXJkIiBzdHlsZT0i
bWF4LXdpZHRoOjc0MHB4OyI+CiAgICAgICAgICAgIDxkaXYgY2xhc3M9ImNhcmQtaGVhZCI+CiAgICAgICAgICAgICAgPGgzIGNsYXNzPSJjYXJkLXRpdGxl
Ij7wn5OjINin2LHYs9in2YQg2b7bjNin2YUg2YfZhdqv2KfZhtuMINiv2LEg2KrZhNqv2LHYp9mFPC9oMz4KICAgICAgICAgICAgPC9kaXY+CiAgICAgICAg
ICAgIDxkaXYgY2xhc3M9ImZpZWxkIj4KICAgICAgICAgICAgICA8bGFiZWw+2YXYrtin2LfYqNin2YYg2b7bjNin2YU8L2xhYmVsPgogICAgICAgICAgICAg
IDxzZWxlY3QgY2xhc3M9InNlbGVjdCIgaWQ9ImJjVGFyZ2V0IiBvbmNoYW5nZT0idG9nZ2xlQmNFeHRyYSgpIj4KICAgICAgICAgICAgICAgIDxvcHRpb24g
dmFsdWU9ImF1dGhvcml6ZWQiPtmH2YXZhyDaqdin2LHYqNix2KfZhiDZgdi52KfZhCDZiCDYqtin24zbjNiv2LTYr9mHPC9vcHRpb24+CiAgICAgICAgICAg
ICAgICA8b3B0aW9uIHZhbHVlPSJkaXNjb3VudF9lbmFibGVkIj7ZgdmC2Lcg2qnYp9ix2KjYsdin2YYg2K/Yp9ix2KfbjCDYr9iz2KrYsdiz24wg2obaqdix
INiq2K7ZgduM2YE8L29wdGlvbj4KICAgICAgICAgICAgICAgIDxvcHRpb24gdmFsdWU9InJvbGUiPtqp2KfYsdio2LHYp9mGINiv2KfYsdin24wg24zaqSDZ
htmC2LQgLyDYqNix2obYs9ioINiu2KfYtTwvb3B0aW9uPgogICAgICAgICAgICAgICAgPG9wdGlvbiB2YWx1ZT0iY3VzdG9tIj7ZhNuM2LPYqiDYotuM2K/b
jCDYudiv2K/bjCDYr9mE2K7ZiNin2Yc8L29wdGlvbj4KICAgICAgICAgICAgICA8L3NlbGVjdD4KICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICAgIDxk
aXYgY2xhc3M9ImZpZWxkIGhpZGRlbiIgaWQ9ImJjUm9sZVdyYXAiPgogICAgICAgICAgICAgIDxsYWJlbD7YudmG2YjYp9mGINmG2YLYtCAvINio2LHahtiz
2KggKNmF2KvZhNin2YsgVklQKTwvbGFiZWw+CiAgICAgICAgICAgICAgPGlucHV0IHR5cGU9InRleHQiIGNsYXNzPSJpbnB1dCIgaWQ9ImJjUm9sZSIgcGxh
Y2Vob2xkZXI9IlZJUCIgLz4KICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICAgIDxkaXYgY2xhc3M9ImZpZWxkIGhpZGRlbiIgaWQ9ImJjQ3VzdG9tV3Jh
cCI+CiAgICAgICAgICAgICAgPGxhYmVsPtii24zYr9uM4oCM2YfYp9uMINi52K/Yr9uMICjYr9ixINiu2LfZiNi3INmF2KzYstinINuM2Kcg2KjYpyDaqdin
2YXYpyk8L2xhYmVsPgogICAgICAgICAgICAgIDx0ZXh0YXJlYSBjbGFzcz0idGV4dGFyZWEgbW9ubyIgaWQ9ImJjQ3VzdG9tSWRzIiBwbGFjZWhvbGRlcj0i
MTIzNDU2Nzg5JiMxMDs5ODc2NTQzMjEiPjwvdGV4dGFyZWE+CiAgICAgICAgICAgIDwvZGl2PgogICAgICAgICAgICA8ZGl2IGNsYXNzPSJmaWVsZCI+CiAg
ICAgICAgICAgICAgPGxhYmVsPtmF2KrZhiDZvtuM2KfZhSAo2b7YtNiq24zYqNin2YbbjCDYp9iyINiq2q/igIzZh9in24wgSFRNTCDYqtmE2q/Ysdin2YUg
2YXYq9mEICZsdDtiJmd0OyDZiCAmbHQ7Y29kZSZndDspPC9sYWJlbD4KICAgICAgICAgICAgICA8dGV4dGFyZWEgY2xhc3M9InRleHRhcmVhIiBpZD0iYmNN
ZXNzYWdlIiBzdHlsZT0ibWluLWhlaWdodDoxNDBweDsiIHBsYWNlaG9sZGVyPSLZhdiq2YYg2b7bjNin2YUg2K7ZiNivINix2Kcg2KjZhtmI24zYs9uM2K8u
Li4iPjwvdGV4dGFyZWE+CiAgICAgICAgICAgIDwvZGl2PgogICAgICAgICAgICA8ZGl2IHN0eWxlPSJkaXNwbGF5OmZsZXg7anVzdGlmeS1jb250ZW50OnNw
YWNlLWJldHdlZW47YWxpZ24taXRlbXM6Y2VudGVyO2dhcDoxMHB4O2ZsZXgtd3JhcDp3cmFwOyI+CiAgICAgICAgICAgICAgPHNwYW4gaWQ9ImJjUmVzdWx0
IiBjbGFzcz0iaGludCIgc3R5bGU9Im1hcmdpbjowOyI+PC9zcGFuPgogICAgICAgICAgICAgIDxidXR0b24gY2xhc3M9ImJ0biBidG4tcHJpbWFyeSIgaWQ9
ImJjU2VuZEJ0biIgb25jbGljaz0ic2VuZEJyb2FkY2FzdCgpIj7wn5qAINin2LHYs9in2YQg2b7bjNin2YUg2YfZhdqv2KfZhtuMPC9idXR0b24+CiAgICAg
ICAgICAgIDwvZGl2PgogICAgICAgICAgPC9kaXY+CiAgICAgICAgPC9zZWN0aW9uPgoKICAgICAgICA8IS0tIFBST1hJRVMgVklFVyAtLT4KICAgICAgICA8
c2VjdGlvbiBpZD0idmlldy1wcm94aWVzIiBjbGFzcz0idmlldyBoaWRkZW4iPgogICAgICAgICAgPGRpdiBjbGFzcz0iZ3JpZC0yIj4KICAgICAgICAgICAg
PGRpdiBjbGFzcz0iY2FyZCI+CiAgICAgICAgICAgICAgPGRpdiBjbGFzcz0iY2FyZC1oZWFkIj4KICAgICAgICAgICAgICAgIDxoMyBjbGFzcz0iY2FyZC10
aXRsZSI+4p6VINin2YHYstmI2K/ZhiDbjNinINis2KfbjNqv2LLbjNmG24wg2b7YsdmI2qnYs9uM4oCM2YfYpzwvaDM+CiAgICAgICAgICAgICAgPC9kaXY+
CiAgICAgICAgICAgICAgPGRpdiBjbGFzcz0iZmllbGQiPgogICAgICAgICAgICAgICAgPGxhYmVsPtmE24zYs9iqINm+2LHZiNqp2LPbjCDbjNinINmE24zZ
htqpINiz2KfYqNiz2qnYsduM2b7YtNmGICjZh9ixINiu2Lcg24zaqSDZhdmI2LHYryk8L2xhYmVsPgogICAgICAgICAgICAgICAgPHRleHRhcmVhIGNsYXNz
PSJ0ZXh0YXJlYSBtb25vIiBpZD0icHJveHlJbnB1dCIgc3R5bGU9Im1pbi1oZWlnaHQ6MTgwcHg7IiBwbGFjZWhvbGRlcj0idXNlcjpwYXNzQGhvc3Q6cG9y
dCYjMTA7aHR0cDovL2hvc3Q6cG9ydCYjMTA7c29ja3M1Oi8vdXNlcjpwYXNzQGhvc3Q6cG9ydCI+PC90ZXh0YXJlYT4KICAgICAgICAgICAgICA8L2Rpdj4K
ICAgICAgICAgICAgICA8ZGl2IHN0eWxlPSJkaXNwbGF5OmZsZXg7Z2FwOjhweDtmbGV4LXdyYXA6d3JhcDsiPgogICAgICAgICAgICAgICAgPGJ1dHRvbiBj
bGFzcz0iYnRuIGJ0bi1wcmltYXJ5IiBvbmNsaWNrPSJzYXZlUHJveGllcygncmVwbGFjZScpIj7YrNin24zar9iy24zZhtuMINqp2YQg2YTbjNiz2Ko8L2J1
dHRvbj4KICAgICAgICAgICAgICAgIDxidXR0b24gY2xhc3M9ImJ0biBidG4tc3VjY2VzcyIgb25jbGljaz0ic2F2ZVByb3hpZXMoJ2FwcGVuZCcpIj7Yp9mB
2LLZiNiv2YYg2KjZhyDZhNuM2LPYqiDZgdi52YTbjDwvYnV0dG9uPgogICAgICAgICAgICAgICAgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi1kYW5nZXIiIG9u
Y2xpY2s9ImNsZWFyUHJveGllcygpIj7Zvtin2qnYs9in2LLbjCDZh9mF2Yc8L2J1dHRvbj4KICAgICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgICAgPC9k
aXY+CiAgICAgICAgICAgIDxkaXYgY2xhc3M9ImNhcmQiPgogICAgICAgICAgICAgIDxkaXYgY2xhc3M9ImNhcmQtaGVhZCI+CiAgICAgICAgICAgICAgICA8
aDMgY2xhc3M9ImNhcmQtdGl0bGUiPvCfm6Eg2b7YsdmI2qnYs9uM4oCM2YfYp9uMINmB2LnYp9mEINmB2LnZhNuMPC9oMz4KICAgICAgICAgICAgICAgIDxz
cGFuIGNsYXNzPSJiYWRnZSBiLXByaW1hcnkgbW9ubyIgaWQ9InByb3h5Q291bnRCYWRnZSI+MDwvc3Bhbj4KICAgICAgICAgICAgICA8L2Rpdj4KICAgICAg
ICAgICAgICA8ZGl2IGlkPSJwcm94eUxpc3RCb3giIHN0eWxlPSJtYXgtaGVpZ2h0OjI4MHB4O292ZXJmbG93LXk6YXV0bzsiPjwvZGl2PgogICAgICAgICAg
ICA8L2Rpdj4KICAgICAgICAgIDwvZGl2PgogICAgICAgIDwvc2VjdGlvbj4KCiAgICAgICAgPCEtLSBMT0dTIFZJRVcgLS0+CiAgICAgICAgPHNlY3Rpb24g
aWQ9InZpZXctbG9ncyIgY2xhc3M9InZpZXcgaGlkZGVuIj4KICAgICAgICAgIDxkaXYgY2xhc3M9ImNhcmQiPgogICAgICAgICAgICA8ZGl2IGNsYXNzPSJj
YXJkLWhlYWQiPgogICAgICAgICAgICAgIDxoMyBjbGFzcz0iY2FyZC10aXRsZSI+8J+TnCDar9iy2KfYsdi04oCM2YfYpyDZiCDYp9mF2YbbjNiqPC9oMz4K
ICAgICAgICAgICAgICA8YnV0dG9uIGNsYXNzPSJidG4gYnRuLWRhbmdlciBidG4tc20iIG9uY2xpY2s9ImxvZ291dEFsbFNlc3Npb25zKCkiPvCflJIg2KjY
s9iq2YYg2YfZhdmHINmG2LTYs9iq4oCM2YfYp9uMINmI2Kgg2KfYr9mF24zZhjwvYnV0dG9uPgogICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgICAgPGRp
diBjbGFzcz0ic3ViLXRhYnMiPgogICAgICAgICAgICAgIDxidXR0b24gY2xhc3M9InN1Yi10YWIgYWN0aXZlIiBkYXRhLWx0YWI9ImRpc2NvdW50IiBvbmNs
aWNrPSJzd2l0Y2hMb2dUYWIoJ2Rpc2NvdW50JykiPvCfjqsg2YTYp9qvINqG2qnYsSDYqtiu2YHbjNmBPC9idXR0b24+CiAgICAgICAgICAgICAgPGJ1dHRv
biBjbGFzcz0ic3ViLXRhYiIgZGF0YS1sdGFiPSJhdWRpdCIgb25jbGljaz0ic3dpdGNoTG9nVGFiKCdhdWRpdCcpIj7wn5ugINmE2KfaryDYqti624zbjNix
2KfYqiDZhdiv24zYsduM2Ko8L2J1dHRvbj4KICAgICAgICAgICAgICA8YnV0dG9uIGNsYXNzPSJzdWItdGFiIiBkYXRhLWx0YWI9InNlY3VyaXR5IiBvbmNs
aWNrPSJzd2l0Y2hMb2dUYWIoJ3NlY3VyaXR5JykiPvCflJAg2YTYp9qvINmI2LHZiNivINmIINin2YXZhtuM2Ko8L2J1dHRvbj4KICAgICAgICAgICAgPC9k
aXY+CiAgICAgICAgICAgIDxkaXYgY2xhc3M9InRvb2xiYXIiPgogICAgICAgICAgICAgIDxpbnB1dCB0eXBlPSJ0ZXh0IiBjbGFzcz0iaW5wdXQiIGlkPSJs
b2dTZWFyY2giIHBsYWNlaG9sZGVyPSLwn5SNINmB24zZhNiq2LEg2KjYsSDYp9iz2KfYsyDYotuM2K/bjNiMINmG2KfZhSDbjNinINmF2KrZhi4uLiIgb25p
bnB1dD0icmVuZGVyQWN0aXZlTG9nVGFiKCkiIC8+CiAgICAgICAgICAgIDwvZGl2PgogICAgICAgICAgICA8ZGl2IGlkPSJsb2dzQ29udGFpbmVyIj48L2Rp
dj4KICAgICAgICAgIDwvZGl2PgogICAgICAgIDwvc2VjdGlvbj4KICAgICAgPC9tYWluPgogICAgPC9kaXY+CgogICAgPCEtLSBNb2JpbGUgQm90dG9tIE5h
dmlnYXRpb24gLS0+CiAgICA8bmF2IGNsYXNzPSJib3R0b20tbmF2Ij4KICAgICAgPGJ1dHRvbiBjbGFzcz0iYm5hdi1idG4gYWN0aXZlIiBkYXRhLXZpZXc9
ImRhc2hib2FyZCIgb25jbGljaz0ic3dpdGNoVmlldygnZGFzaGJvYXJkJykiPgogICAgICAgIDxzcGFuIGNsYXNzPSJpY28iPvCfk4o8L3NwYW4+PHNwYW4+
2K/Yp9i02KjZiNix2K88L3NwYW4+CiAgICAgIDwvYnV0dG9uPgogICAgICA8YnV0dG9uIGNsYXNzPSJibmF2LWJ0biIgZGF0YS12aWV3PSJ1c2VycyIgb25j
bGljaz0ic3dpdGNoVmlldygndXNlcnMnKSI+CiAgICAgICAgPHNwYW4gY2xhc3M9ImljbyI+8J+RpTwvc3Bhbj48c3Bhbj7aqdin2LHYqNix2KfZhjwvc3Bh
bj4KICAgICAgPC9idXR0b24+CiAgICAgIDxidXR0b24gY2xhc3M9ImJuYXYtYnRuIiBkYXRhLXZpZXc9InBlbmRpbmciIG9uY2xpY2s9InN3aXRjaFZpZXco
J3BlbmRpbmcnKSI+CiAgICAgICAgPHNwYW4gY2xhc3M9ImljbyI+8J+UlDwvc3Bhbj48c3Bhbj7Yr9ix2K7ZiNin2LPYqjwvc3Bhbj4KICAgICAgICA8c3Bh
biBpZD0ibW9iUGVuZGluZ0JhZGdlIiBjbGFzcz0iYm5hdi1kb3QgaGlkZGVuIj4wPC9zcGFuPgogICAgICA8L2J1dHRvbj4KICAgICAgPGJ1dHRvbiBjbGFz
cz0iYm5hdi1idG4iIGRhdGEtdmlldz0ic2V0dGluZ3MiIG9uY2xpY2s9InN3aXRjaFZpZXcoJ3NldHRpbmdzJykiPgogICAgICAgIDxzcGFuIGNsYXNzPSJp
Y28iPuKame+4jzwvc3Bhbj48c3Bhbj7YqtmG2LjbjNmF2KfYqjwvc3Bhbj4KICAgICAgPC9idXR0b24+CiAgICAgIDxidXR0b24gY2xhc3M9ImJuYXYtYnRu
IiBkYXRhLXZpZXc9ImxvZ3MiIG9uY2xpY2s9InN3aXRjaFZpZXcoJ2xvZ3MnKSI+CiAgICAgICAgPHNwYW4gY2xhc3M9ImljbyI+8J+TnDwvc3Bhbj48c3Bh
bj7ZhNin2q88L3NwYW4+CiAgICAgIDwvYnV0dG9uPgogICAgPC9uYXY+CiAgPC9kaXY+CgogIDwhLS0gVXNlciBEZXRhaWwgRHJhd2VyIC0tPgogIDxkaXYg
aWQ9InVzZXJEcmF3ZXJPdmVybGF5IiBjbGFzcz0ib3ZlcmxheSBoaWRkZW4iIG9uY2xpY2s9ImlmKGV2ZW50LnRhcmdldD09PXRoaXMpIGNsb3NlVXNlckRy
YXdlcigpIj4KICAgIDxkaXYgY2xhc3M9ImRyYXdlciI+CiAgICAgIDxkaXYgY2xhc3M9ImRyYXdlci1oZWFkIj4KICAgICAgICA8ZGl2IHN0eWxlPSJtaW4t
d2lkdGg6MDsiPgogICAgICAgICAgPGRpdiBzdHlsZT0iZm9udC1zaXplOjE2cHg7Zm9udC13ZWlnaHQ6ODAwO2Rpc3BsYXk6ZmxleDthbGlnbi1pdGVtczpj
ZW50ZXI7Z2FwOjhweDtmbGV4LXdyYXA6d3JhcDsiIGlkPSJkdU5hbWUiPtqp2KfYsdio2LE8L2Rpdj4KICAgICAgICAgIDxkaXYgc3R5bGU9ImZvbnQtc2l6
ZToxMnB4O2NvbG9yOnZhcigtLXRleHQtbXV0ZWQpO2Rpc3BsYXk6ZmxleDthbGlnbi1pdGVtczpjZW50ZXI7Z2FwOjhweDttYXJnaW4tdG9wOjJweDsiPgog
ICAgICAgICAgICA8c3BhbiBjbGFzcz0ibW9ubyIgaWQ9ImR1SWQiIHN0eWxlPSJjdXJzb3I6cG9pbnRlcjsiIG9uY2xpY2s9ImNvcHlUZXh0KFN0cmluZyhz
dGF0ZS5hY3RpdmVVc2VyLnVzZXJfaWQpKSIgdGl0bGU9Itqp2b7bjCDYotuM2K/bjCI+PC9zcGFuPgogICAgICAgICAgICA8c3BhbiBpZD0iZHVVc2VybmFt
ZSI+PC9zcGFuPgogICAgICAgICAgPC9kaXY+CiAgICAgICAgPC9kaXY+CiAgICAgICAgPGJ1dHRvbiBjbGFzcz0iaWNvbi1idG4iIG9uY2xpY2s9ImNsb3Nl
VXNlckRyYXdlcigpIj7inJU8L2J1dHRvbj4KICAgICAgPC9kaXY+CgogICAgICA8ZGl2IGNsYXNzPSJkcmF3ZXItYm9keSI+CiAgICAgICAgPGRpdiBzdHls
ZT0iZGlzcGxheTpmbGV4O2dhcDo2cHg7ZmxleC13cmFwOndyYXA7bWFyZ2luLWJvdHRvbToxMHB4OyIgaWQ9ImR1QmFkZ2VzIj48L2Rpdj4KICAgICAgICA8
ZGl2IHN0eWxlPSJkaXNwbGF5OmZsZXg7Z2FwOjZweDtmbGV4LXdyYXA6d3JhcDttYXJnaW4tYm90dG9tOjEycHg7IiBpZD0iZHVRdWlja0FjdGlvbnMiPjwv
ZGl2PgoKICAgICAgICA8bGFiZWwgc3R5bGU9ImRpc3BsYXk6aW5saW5lLWZsZXg7YWxpZ24taXRlbXM6Y2VudGVyO2dhcDo3cHg7Zm9udC1zaXplOjEycHg7
Y29sb3I6dmFyKC0tdGV4dC1tdXRlZCk7bWFyZ2luLWJvdHRvbToxMnB4O2N1cnNvcjpwb2ludGVyOyI+CiAgICAgICAgICA8aW5wdXQgdHlwZT0iY2hlY2ti
b3giIGNsYXNzPSJjaGsiIGlkPSJkdU5vdGlmeSIgY2hlY2tlZCAvPgogICAgICAgICAg2KfYt9mE2KfYueKAjNix2LPYp9mG24wg2K7ZiNiv2qnYp9ixINio
2Ycg2qnYp9ix2KjYsSDYr9ixINiq2YTar9ix2KfZhSDZh9mG2q/Yp9mFINiq2LrbjNuM2LEg2YjYtti524zYqgogICAgICAgIDwvbGFiZWw+CgogICAgICAg
IDxkaXYgY2xhc3M9InN1Yi10YWJzIj4KICAgICAgICAgIDxidXR0b24gY2xhc3M9InN1Yi10YWIgYWN0aXZlIiBkYXRhLWR1dGFiPSJwZXJtcyIgb25jbGlj
az0ic3dpdGNoRHJhd2VyVGFiKCdwZXJtcycpIj7wn6epINiv2LPYqtix2LPbjOKAjNmH2Kc8L2J1dHRvbj4KICAgICAgICAgIDxidXR0b24gY2xhc3M9InN1
Yi10YWIiIGRhdGEtZHV0YWI9ImxpbWl0cyIgb25jbGljaz0ic3dpdGNoRHJhd2VyVGFiKCdsaW1pdHMnKSI+8J+OqyDYs9mH2YXbjNmHINmIINqG2qnYsTwv
YnV0dG9uPgogICAgICAgICAgPGJ1dHRvbiBjbGFzcz0ic3ViLXRhYiIgZGF0YS1kdXRhYj0icHJvZmlsZSIgb25jbGljaz0ic3dpdGNoRHJhd2VyVGFiKCdw
cm9maWxlJykiPvCfk50g2KfYtNiq2LHYp9qpINmIINuM2KfYr9iv2KfYtNiqPC9idXR0b24+CiAgICAgICAgICA8YnV0dG9uIGNsYXNzPSJzdWItdGFiIiBk
YXRhLWR1dGFiPSJsaW5rcyIgb25jbGljaz0ic3dpdGNoRHJhd2VyVGFiKCdsaW5rcycpIj7wn5SXINmE24zZhtqp4oCM2YfYpyDZiCDZvtuM2KfZhTwvYnV0
dG9uPgogICAgICAgIDwvZGl2PgoKICAgICAgICA8ZGl2IGlkPSJkdS10YWItcGVybXMiPjwvZGl2PgoKICAgICAgICA8ZGl2IGlkPSJkdS10YWItbGltaXRz
IiBjbGFzcz0iaGlkZGVuIj4KICAgICAgICAgIDxkaXYgY2xhc3M9ImNhcmQiIHN0eWxlPSJwYWRkaW5nOjEzcHg7YmFja2dyb3VuZDp2YXIoLS1jYXJkKTsi
PgogICAgICAgICAgICA8ZGl2IHN0eWxlPSJmb250LXdlaWdodDo4MDA7bWFyZ2luLWJvdHRvbTo4cHg7Ij7wn5SXINiz2YfZhduM2Ycg2LPYp9iu2Kog2YTb
jNmG2qk8L2Rpdj4KICAgICAgICAgICAgPGRpdiBjbGFzcz0iZ3JpZC0zIiBzdHlsZT0ibWFyZ2luLWJvdHRvbToxMHB4OyIgaWQ9ImR1UXVvdGFTdGF0cyI+
PC9kaXY+CiAgICAgICAgICAgIDxkaXYgY2xhc3M9ImZpZWxkIj4KICAgICAgICAgICAgICA8bGFiZWw+2LPZgtmBINin2K7Yqti12KfYtduMINiz2YfZhduM
2Ycg2YTbjNmG2qkgKNiu2KfZhNuMID0g2b7bjNi04oCM2YHYsdi22IwgLTEgPSDZhtin2YXYrdiv2YjYr9iMIDAgPSDYutuM2LHZhdis2KfYsik8L2xhYmVs
PgogICAgICAgICAgICAgIDxpbnB1dCB0eXBlPSJudW1iZXIiIGNsYXNzPSJpbnB1dCBtb25vIiBpZD0iZHVMaW5rTGltaXQiIG1pbj0iLTEiIHBsYWNlaG9s
ZGVyPSLZvtuM2LTigIzZgdix2LYg2LPYp9mF2KfZhtmHIiAvPgogICAgICAgICAgICAgIDxkaXYgY2xhc3M9InF1aWNrLWNoaXBzIj4KICAgICAgICAgICAg
ICAgIDxidXR0b24gY2xhc3M9ImJ0biBidG4tZ2hvc3QgYnRuLXhzIiBvbmNsaWNrPSJzZXRWYWwoJ2R1TGlua0xpbWl0JywgJycpIj7ZvtuM2LTigIzZgdix
2LY8L2J1dHRvbj4KICAgICAgICAgICAgICAgIDxidXR0b24gY2xhc3M9ImJ0biBidG4tZ2hvc3QgYnRuLXhzIiBvbmNsaWNrPSJzZXRWYWwoJ2R1TGlua0xp
bWl0JywgJy0xJykiPuKZviDZhtin2YXYrdiv2YjYrzwvYnV0dG9uPgogICAgICAgICAgICAgICAgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi1naG9zdCBidG4t
eHMiIG9uY2xpY2s9InNldFZhbCgnZHVMaW5rTGltaXQnLCAnMCcpIj4wPC9idXR0b24+CiAgICAgICAgICAgICAgICA8YnV0dG9uIGNsYXNzPSJidG4gYnRu
LWdob3N0IGJ0bi14cyIgb25jbGljaz0iYWRqTGlua0xpbWl0KDUpIj4rNTwvYnV0dG9uPgogICAgICAgICAgICAgICAgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0
bi1naG9zdCBidG4teHMiIG9uY2xpY2s9ImFkakxpbmtMaW1pdCgyMCkiPisyMDwvYnV0dG9uPgogICAgICAgICAgICAgICAgPGJ1dHRvbiBjbGFzcz0iYnRu
IGJ0bi1naG9zdCBidG4teHMiIG9uY2xpY2s9ImFkakxpbmtMaW1pdCg1MCkiPis1MDwvYnV0dG9uPgogICAgICAgICAgICAgICAgPGJ1dHRvbiBjbGFzcz0i
YnRuIGJ0bi13YXJuaW5nIGJ0bi14cyIgb25jbGljaz0icmVzZXRBY3RpdmVVc2VyUXVvdGEoKSI+4pm777iPINix24zYs9iqINmF2LXYsdmBICgwKTwvYnV0
dG9uPgogICAgICAgICAgICAgIDwvZGl2PgogICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgIDwvZGl2PgoKICAgICAgICAgIDxkaXYgY2xhc3M9ImNhcmQi
IHN0eWxlPSJwYWRkaW5nOjEzcHg7YmFja2dyb3VuZDp2YXIoLS1jYXJkKTsiPgogICAgICAgICAgICA8ZGl2IHN0eWxlPSJmb250LXdlaWdodDo4MDA7bWFy
Z2luLWJvdHRvbTo4cHg7Ij7wn46rINmF2K3Yr9mI2K/bjNiq4oCM2YfYp9uMINqG2qnYsSDYqtiu2YHbjNmBINqp2KfYsdio2LE8L2Rpdj4KICAgICAgICAg
ICAgPGRpdiBjbGFzcz0iZ3JpZC0zIiBzdHlsZT0ibWFyZ2luLWJvdHRvbToxMHB4OyIgaWQ9ImR1RGlzY1N0YXRzIj48L2Rpdj4KICAgICAgICAgICAgPGRp
diBjbGFzcz0iZmllbGQiPgogICAgICAgICAgICAgIDxsYWJlbD7Yrdiv2Kfaqdir2LEg2K7YtyDYr9ixINmH2LEg2KjYsdix2LPbjCAo2K7Yp9mE24wgPSDZ
vtuM2LTigIzZgdix2LbYjCAtMSA9INmG2KfZhdit2K/ZiNivKTwvbGFiZWw+CiAgICAgICAgICAgICAgPGlucHV0IHR5cGU9Im51bWJlciIgY2xhc3M9Imlu
cHV0IG1vbm8iIGlkPSJkdURpc2NNYXhMaW5lcyIgbWluPSItMSIgcGxhY2Vob2xkZXI9Itm+24zYtOKAjNmB2LHYtiDYs9in2YXYp9mG2YcgKDEwMCkiIC8+
CiAgICAgICAgICAgICAgPGRpdiBjbGFzcz0icXVpY2stY2hpcHMiPgogICAgICAgICAgICAgICAgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi1naG9zdCBidG4t
eHMiIG9uY2xpY2s9InNldFZhbCgnZHVEaXNjTWF4TGluZXMnLCAnJykiPtm+24zYtOKAjNmB2LHYtjwvYnV0dG9uPgogICAgICAgICAgICAgICAgPGJ1dHRv
biBjbGFzcz0iYnRuIGJ0bi1naG9zdCBidG4teHMiIG9uY2xpY2s9InNldFZhbCgnZHVEaXNjTWF4TGluZXMnLCAnNTAnKSI+NTAg2K7YtzwvYnV0dG9uPgog
ICAgICAgICAgICAgICAgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi1naG9zdCBidG4teHMiIG9uY2xpY2s9InNldFZhbCgnZHVEaXNjTWF4TGluZXMnLCAnMTAw
JykiPjEwMCDYrti3PC9idXR0b24+CiAgICAgICAgICAgICAgICA8YnV0dG9uIGNsYXNzPSJidG4gYnRuLWdob3N0IGJ0bi14cyIgb25jbGljaz0ic2V0VmFs
KCdkdURpc2NNYXhMaW5lcycsICcyMDAnKSI+MjAwINiu2Lc8L2J1dHRvbj4KICAgICAgICAgICAgICAgIDxidXR0b24gY2xhc3M9ImJ0biBidG4tZ2hvc3Qg
YnRuLXhzIiBvbmNsaWNrPSJzZXRWYWwoJ2R1RGlzY01heExpbmVzJywgJzUwMCcpIj41MDAg2K7YtzwvYnV0dG9uPgogICAgICAgICAgICAgICAgPGJ1dHRv
biBjbGFzcz0iYnRuIGJ0bi1naG9zdCBidG4teHMiIG9uY2xpY2s9InNldFZhbCgnZHVEaXNjTWF4TGluZXMnLCAnLTEnKSI+4pm+INmG2KfZhdit2K/ZiNiv
PC9idXR0b24+CiAgICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICAgIDwvZGl2PgogICAgICAgICAgICA8ZGl2IGNsYXNzPSJncmlkLTIiIHN0eWxlPSJt
YXJnaW4tYm90dG9tOjZweDsiPgogICAgICAgICAgICAgIDxkaXYgY2xhc3M9ImZpZWxkIj4KICAgICAgICAgICAgICAgIDxsYWJlbD7Ys9mC2YEg2K7YtyDY
sdmI2LLYp9mG2YcgKNiu2KfZhNuMID0g2b7bjNi04oCM2YHYsdi22IwgLTEgPSDZhtin2YXYrdiv2YjYryk8L2xhYmVsPgogICAgICAgICAgICAgICAgPGlu
cHV0IHR5cGU9Im51bWJlciIgY2xhc3M9ImlucHV0IG1vbm8iIGlkPSJkdURpc2NEYWlseSIgbWluPSItMSIgcGxhY2Vob2xkZXI9Itm+24zYtOKAjNmB2LHY
tiIgLz4KICAgICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgICAgICA8ZGl2IGNsYXNzPSJmaWVsZCI+CiAgICAgICAgICAgICAgICA8bGFiZWw+2qnZiNmE
4oCM2K/Yp9mI2YYg2KjbjNmGINio2LHYsdiz24zigIzZh9inIC8g2KvYp9mG24zZhyAo2K7Yp9mE24wgPSDZvtuM2LTigIzZgdix2LYpPC9sYWJlbD4KICAg
ICAgICAgICAgICAgIDxpbnB1dCB0eXBlPSJudW1iZXIiIGNsYXNzPSJpbnB1dCBtb25vIiBpZD0iZHVEaXNjQ29vbGRvd24iIG1pbj0iMCIgcGxhY2Vob2xk
ZXI9Itm+24zYtOKAjNmB2LHYtiIgLz4KICAgICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICAgIDxkaXYgc3R5bGU9ImRp
c3BsYXk6ZmxleDtnYXA6OHB4O2ZsZXgtd3JhcDp3cmFwOyI+CiAgICAgICAgICAgICAgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi13YXJuaW5nIGJ0bi14cyIg
b25jbGljaz0icmVzZXRBY3RpdmVVc2VyRGlzY291bnQoZmFsc2UpIj7imbvvuI8g2LHbjNiz2Kog2YXYtdix2YEg2KfZhdix2YjYsiDZiCDaqdmI2YTigIzY
r9in2YjZhjwvYnV0dG9uPgogICAgICAgICAgICAgIDxidXR0b24gY2xhc3M9ImJ0biBidG4tZGFuZ2VyIGJ0bi14cyIgb25jbGljaz0icmVzZXRBY3RpdmVV
c2VyRGlzY291bnQodHJ1ZSkiPvCfl5Eg2LHbjNiz2Kog2KLZhdin2LEg2qnZhCDahtqp2LE8L2J1dHRvbj4KICAgICAgICAgICAgPC9kaXY+CiAgICAgICAg
ICA8L2Rpdj4KICAgICAgICA8L2Rpdj4KCiAgICAgICAgPGRpdiBpZD0iZHUtdGFiLXByb2ZpbGUiIGNsYXNzPSJoaWRkZW4iPgogICAgICAgICAgPGRpdiBj
bGFzcz0iZmllbGQiPgogICAgICAgICAgICA8bGFiZWw+2YbZgti0IC8g2KjYsdqG2LPYqCDYp9iu2KrYtdin2LXbjCDaqdin2LHYqNixPC9sYWJlbD4KICAg
ICAgICAgICAgPGlucHV0IHR5cGU9InRleHQiIGNsYXNzPSJpbnB1dCIgaWQ9ImR1Um9sZSIgcGxhY2Vob2xkZXI9ItmF2KvZhNin2YsgVklQ2Iwg2YHYsdmI
2LTZhtiv2YfYjCDZh9mF2qnYp9ixLi4uIiAvPgogICAgICAgICAgICA8ZGl2IGNsYXNzPSJxdWljay1jaGlwcyI+CiAgICAgICAgICAgICAgPGJ1dHRvbiBj
bGFzcz0iYnRuIGJ0bi1naG9zdCBidG4teHMiIG9uY2xpY2s9InNldFZhbCgnZHVSb2xlJywgJycpIj7YqNiv2YjZhiDZhtmC2LQ8L2J1dHRvbj4KICAgICAg
ICAgICAgICA8YnV0dG9uIGNsYXNzPSJidG4gYnRuLWdob3N0IGJ0bi14cyIgb25jbGljaz0ic2V0VmFsKCdkdVJvbGUnLCAn2LnYp9iv24wnKSI+2LnYp9iv
24w8L2J1dHRvbj4KICAgICAgICAgICAgICA8YnV0dG9uIGNsYXNzPSJidG4gYnRuLWdob3N0IGJ0bi14cyIgb25jbGljaz0ic2V0VmFsKCdkdVJvbGUnLCAn
VklQJykiPlZJUDwvYnV0dG9uPgogICAgICAgICAgICAgIDxidXR0b24gY2xhc3M9ImJ0biBidG4tZ2hvc3QgYnRuLXhzIiBvbmNsaWNrPSJzZXRWYWwoJ2R1
Um9sZScsICfZgdix2YjYtNmG2K/ZhycpIj7Zgdix2YjYtNmG2K/ZhzwvYnV0dG9uPgogICAgICAgICAgICAgIDxidXR0b24gY2xhc3M9ImJ0biBidG4tZ2hv
c3QgYnRuLXhzIiBvbmNsaWNrPSJzZXRWYWwoJ2R1Um9sZScsICfZh9mF2qnYp9ixJykiPtmH2YXaqdin2LE8L2J1dHRvbj4KICAgICAgICAgICAgICA8YnV0
dG9uIGNsYXNzPSJidG4gYnRuLWdob3N0IGJ0bi14cyIgb25jbGljaz0ic2V0VmFsKCdkdVJvbGUnLCAn2KLYstmF2KfbjNi024wnKSI+2KLYstmF2KfbjNi0
24w8L2J1dHRvbj4KICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICA8L2Rpdj4KICAgICAgICAgIDxkaXYgY2xhc3M9ImZpZWxkIj4KICAgICAgICAgICAg
PGxhYmVsPtiq2KfYsduM2K4g2KfZhtmC2LbYp9uMINin2LTYqtix2KfaqSAo2KfYrtiq24zYp9ix24wg4oCUINmB2LHZhdiqIFlZWVktTU0tREQgSEg6TU0p
PC9sYWJlbD4KICAgICAgICAgICAgPGlucHV0IHR5cGU9InRleHQiIGNsYXNzPSJpbnB1dCBtb25vIiBpZD0iZHVFeHBpcmVzIiBwbGFjZWhvbGRlcj0i2K7Y
p9mE24wgPSDYr9in2KbZhduMINio2K/ZiNmGINin2YbZgti22KciIC8+CiAgICAgICAgICAgIDxkaXYgY2xhc3M9InF1aWNrLWNoaXBzIj4KICAgICAgICAg
ICAgICA8YnV0dG9uIGNsYXNzPSJidG4gYnRuLWdob3N0IGJ0bi14cyIgb25jbGljaz0ic2V0RXhwaXJ5RGF5cygxKSI+KzEg2LHZiNiyPC9idXR0b24+CiAg
ICAgICAgICAgICAgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi1naG9zdCBidG4teHMiIG9uY2xpY2s9InNldEV4cGlyeURheXMoNykiPis3INix2YjYsjwvYnV0
dG9uPgogICAgICAgICAgICAgIDxidXR0b24gY2xhc3M9ImJ0biBidG4tZ2hvc3QgYnRuLXhzIiBvbmNsaWNrPSJzZXRFeHBpcnlEYXlzKDMwKSI+KzMwINix
2YjYsjwvYnV0dG9uPgogICAgICAgICAgICAgIDxidXR0b24gY2xhc3M9ImJ0biBidG4tZ2hvc3QgYnRuLXhzIiBvbmNsaWNrPSJzZXRFeHBpcnlEYXlzKDkw
KSI+KzkwINix2YjYsjwvYnV0dG9uPgogICAgICAgICAgICAgIDxidXR0b24gY2xhc3M9ImJ0biBidG4tZ2hvc3QgYnRuLXhzIiBvbmNsaWNrPSJzZXRWYWwo
J2R1RXhwaXJlcycsICcnKSI+4pm+INio2K/ZiNmGINin2YbZgti22Kc8L2J1dHRvbj4KICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICA8L2Rpdj4KICAg
ICAgICAgIDxkaXYgY2xhc3M9ImZpZWxkIj4KICAgICAgICAgICAgPGxhYmVsPtuM2KfYr9iv2KfYtNiqINmF2K3YsdmF2KfZhtmHINin2K/ZhduM2YYgKNqp
2KfYsdio2LEg2YbZhduM4oCM2KjbjNmG2K8pPC9sYWJlbD4KICAgICAgICAgICAgPHRleHRhcmVhIGNsYXNzPSJ0ZXh0YXJlYSIgaWQ9ImR1Tm90ZSIgcGxh
Y2Vob2xkZXI9Itiq2YjYttuM2K3Yp9iq2Iwg2LTZhdin2LHZhyDaqdin2LHYqtiMINiq2KfYsduM2K4g2b7Ysdiv2KfYrtiqINmILi4uIj48L3RleHRhcmVh
PgogICAgICAgICAgPC9kaXY+CiAgICAgICAgICA8ZGl2IGNsYXNzPSJoaW50IiBpZD0iZHVUaW1lc3RhbXBzIj48L2Rpdj4KICAgICAgICAgIDxkaXYgaWQ9
ImR1RGFuZ2VyWm9uZSIgc3R5bGU9Im1hcmdpbi10b3A6MThweDtwYWRkaW5nLXRvcDoxNHB4O2JvcmRlci10b3A6MXB4IHNvbGlkIHZhcigtLWJvcmRlcik7
Ij4KICAgICAgICAgICAgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi1kYW5nZXIgYnRuLXNtIiBvbmNsaWNrPSJkZWxldGVBY3RpdmVVc2VyKCkiPvCfl5Eg2K3Y
sNmBINqp2KfYsdio2LEg2KfYsiDZvtmG2YQ8L2J1dHRvbj4KICAgICAgICAgIDwvZGl2PgogICAgICAgIDwvZGl2PgoKICAgICAgICA8ZGl2IGlkPSJkdS10
YWItbGlua3MiIGNsYXNzPSJoaWRkZW4iPgogICAgICAgICAgPGRpdiBjbGFzcz0iY2FyZCIgc3R5bGU9InBhZGRpbmc6MTJweDtiYWNrZ3JvdW5kOnZhcigt
LWNhcmQpOyI+CiAgICAgICAgICAgIDxkaXYgc3R5bGU9ImZvbnQtd2VpZ2h0OjgwMDttYXJnaW4tYm90dG9tOjhweDsiPuKcie+4jyDYp9ix2LPYp9mEINm+
24zYp9mFINmF2LPYqtmC24zZhSDYqtmE2q/Ysdin2YU8L2Rpdj4KICAgICAgICAgICAgPHRleHRhcmVhIGNsYXNzPSJ0ZXh0YXJlYSIgaWQ9ImR1RGlyZWN0
TXNnIiBzdHlsZT0ibWluLWhlaWdodDo3NnB4OyIgcGxhY2Vob2xkZXI9Itm+24zYp9mFIEhUTUwg2KjZhyDYp9uM2YYg2qnYp9ix2KjYsS4uLiI+PC90ZXh0
YXJlYT4KICAgICAgICAgICAgPGRpdiBzdHlsZT0iZGlzcGxheTpmbGV4O2p1c3RpZnktY29udGVudDpmbGV4LWVuZDttYXJnaW4tdG9wOjhweDsiPgogICAg
ICAgICAgICAgIDxidXR0b24gY2xhc3M9ImJ0biBidG4tcHJpbWFyeSBidG4tc20iIG9uY2xpY2s9InNlbmREaXJlY3RNZXNzYWdlKCkiPtin2LHYs9in2YQg
2b7bjNin2YU8L2J1dHRvbj4KICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICA8L2Rpdj4KCiAgICAgICAgICA8ZGl2IHN0eWxlPSJkaXNwbGF5OmZsZXg7
YWxpZ24taXRlbXM6Y2VudGVyO2p1c3RpZnktY29udGVudDpzcGFjZS1iZXR3ZWVuO2dhcDo4cHg7bWFyZ2luLWJvdHRvbTo4cHg7Ij4KICAgICAgICAgICAg
PHN0cm9uZyBpZD0iZHVMaW5rc1RpdGxlIj7ZhNuM2YbaqeKAjNmH2KfbjCDYp9iu2KrYtdin2LXbjCDaqdin2LHYqNixPC9zdHJvbmc+CiAgICAgICAgICAg
IDxkaXYgc3R5bGU9ImRpc3BsYXk6ZmxleDtnYXA6NnB4OyI+CiAgICAgICAgICAgICAgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi1naG9zdCBidG4teHMiIG9u
Y2xpY2s9ImRvd25sb2FkVXNlckxpbmtzVHh0KCkiPvCfk6Ug2K/Yp9mG2YTZiNivIFRYVDwvYnV0dG9uPgogICAgICAgICAgICAgIDxidXR0b24gY2xhc3M9
ImJ0biBidG4tZ2hvc3QgYnRuLXhzIiBvbmNsaWNrPSJsb2FkQWN0aXZlVXNlckxpbmtzKCkiPvCflIQ8L2J1dHRvbj4KICAgICAgICAgICAgPC9kaXY+CiAg
ICAgICAgICA8L2Rpdj4KICAgICAgICAgIDxpbnB1dCB0eXBlPSJ0ZXh0IiBjbGFzcz0iaW5wdXQiIGlkPSJkdUxpbmtTZWFyY2giIHBsYWNlaG9sZGVyPSLY
rNiz2KrYrNmI24wg2LTZhdin2LHZhyDYr9ixINmE24zZhtqp4oCM2YfYp9uMINin24zZhiDaqdin2LHYqNixLi4uIiBvbmlucHV0PSJyZW5kZXJBY3RpdmVV
c2VyTGlua3MoKSIgc3R5bGU9Im1hcmdpbi1ib3R0b206OHB4OyIgLz4KICAgICAgICAgIDxkaXYgaWQ9ImR1TGlua3NMaXN0Ij48L2Rpdj4KICAgICAgICA8
L2Rpdj4KICAgICAgPC9kaXY+CgogICAgICA8ZGl2IGNsYXNzPSJkcmF3ZXItZm9vdCI+CiAgICAgICAgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi1naG9zdCIg
b25jbGljaz0iY2xvc2VVc2VyRHJhd2VyKCkiPtio2LPYqtmGPC9idXR0b24+CiAgICAgICAgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi1wcmltYXJ5IiBpZD0i
ZHVTYXZlQnRuIiBvbmNsaWNrPSJzYXZlQWN0aXZlVXNlcigpIj7wn5K+INiw2K7bjNix2Ycg2KrYutuM24zYsdin2Ko8L2J1dHRvbj4KICAgICAgPC9kaXY+
CiAgICA8L2Rpdj4KICA8L2Rpdj4KCiAgPCEtLSBBZGQgVXNlciBNb2RhbCAtLT4KICA8ZGl2IGlkPSJhZGRVc2VyT3ZlcmxheSIgY2xhc3M9Im92ZXJsYXkg
Y2VudGVyIGhpZGRlbiIgb25jbGljaz0iaWYoZXZlbnQudGFyZ2V0PT09dGhpcykgY2xvc2VBZGRVc2VyTW9kYWwoKSI+CiAgICA8ZGl2IGNsYXNzPSJtb2Rh
bCI+CiAgICAgIDxkaXYgY2xhc3M9Im1vZGFsLWhlYWQiPgogICAgICAgIDxzdHJvbmc+4p6VINin2YHYstmI2K/ZhiDZiCDZgdi52KfZhOKAjNiz2KfYstuM
INqp2KfYsdio2LEg2KzYr9uM2K88L3N0cm9uZz4KICAgICAgICA8YnV0dG9uIGNsYXNzPSJpY29uLWJ0biIgb25jbGljaz0iY2xvc2VBZGRVc2VyTW9kYWwo
KSI+4pyVPC9idXR0b24+CiAgICAgIDwvZGl2PgogICAgICA8ZGl2IGNsYXNzPSJtb2RhbC1ib2R5Ij4KICAgICAgICA8ZGl2IGNsYXNzPSJmaWVsZCI+CiAg
ICAgICAgICA8bGFiZWw+2KLbjNiv24wg2LnYr9iv24wg2KrZhNqv2LHYp9mFINqp2KfYsdio2LEgKjwvbGFiZWw+CiAgICAgICAgICA8aW5wdXQgdHlwZT0i
dGV4dCIgY2xhc3M9ImlucHV0IG1vbm8iIGlkPSJhdUlkIiBwbGFjZWhvbGRlcj0i2YXYq9in2YQ6IDEyMzQ1Njc4OSIgLz4KICAgICAgICA8L2Rpdj4KICAg
ICAgICA8ZGl2IGNsYXNzPSJncmlkLTIiIHN0eWxlPSJtYXJnaW4tYm90dG9tOjA7Ij4KICAgICAgICAgIDxkaXYgY2xhc3M9ImZpZWxkIj4KICAgICAgICAg
ICAgPGxhYmVsPtmG2KfZhSDZhtmF2KfbjNi024wgKNin2K7YqtuM2KfYsduMKTwvbGFiZWw+CiAgICAgICAgICAgIDxpbnB1dCB0eXBlPSJ0ZXh0IiBjbGFz
cz0iaW5wdXQiIGlkPSJhdU5hbWUiIHBsYWNlaG9sZGVyPSLYudmE24wg2YXYrdmF2K/bjCIgLz4KICAgICAgICAgIDwvZGl2PgogICAgICAgICAgPGRpdiBj
bGFzcz0iZmllbGQiPgogICAgICAgICAgICA8bGFiZWw+2YbZgti0IC8g2KjYsdqG2LPYqDwvbGFiZWw+CiAgICAgICAgICAgIDxpbnB1dCB0eXBlPSJ0ZXh0
IiBjbGFzcz0iaW5wdXQiIGlkPSJhdVJvbGUiIHBsYWNlaG9sZGVyPSLYudin2K/bjCAvIFZJUCIgLz4KICAgICAgICAgIDwvZGl2PgogICAgICAgIDwvZGl2
PgogICAgICAgIDxkaXYgY2xhc3M9ImdyaWQtMiIgc3R5bGU9Im1hcmdpbi1ib3R0b206MDsiPgogICAgICAgICAgPGRpdiBjbGFzcz0iZmllbGQiPgogICAg
ICAgICAgICA8bGFiZWw+2LPZh9mF24zZhyDZhNuM2YbaqSAo2K7Yp9mE24w92b7bjNi04oCM2YHYsdi22IwgLTE92YbYp9mF2K3Yr9mI2K8pPC9sYWJlbD4K
ICAgICAgICAgICAgPGlucHV0IHR5cGU9Im51bWJlciIgY2xhc3M9ImlucHV0IG1vbm8iIGlkPSJhdVF1b3RhIiBtaW49Ii0xIiBwbGFjZWhvbGRlcj0i2b7b
jNi04oCM2YHYsdi2IiAvPgogICAgICAgICAgPC9kaXY+CiAgICAgICAgICA8ZGl2IGNsYXNzPSJmaWVsZCI+CiAgICAgICAgICAgIDxsYWJlbD7Ys9mC2YEg
2K7YtyDahtqp2LEg2KrYrtmB24zZgSAo2K7Yp9mE24w92b7bjNi04oCM2YHYsdi2KTwvbGFiZWw+CiAgICAgICAgICAgIDxpbnB1dCB0eXBlPSJudW1iZXIi
IGNsYXNzPSJpbnB1dCBtb25vIiBpZD0iYXVEaXNjTWF4IiBtaW49Ii0xIiBwbGFjZWhvbGRlcj0iMTAwIiAvPgogICAgICAgICAgPC9kaXY+CiAgICAgICAg
PC9kaXY+CiAgICAgICAgPGRpdiBjbGFzcz0iZmllbGQiPgogICAgICAgICAgPGxhYmVsPtiv2LPYqtix2LPbjCDahtqp2LEg2KrYrtmB24zZgTwvbGFiZWw+
CiAgICAgICAgICA8c2VsZWN0IGNsYXNzPSJzZWxlY3QiIGlkPSJhdURpc2NQZXJtIj4KICAgICAgICAgICAgPG9wdGlvbiB2YWx1ZT0iZGVmYXVsdCI+2LfY
qNmCINm+24zYtOKAjNmB2LHYtiDYs9in2YXYp9mG2Yc8L29wdGlvbj4KICAgICAgICAgICAgPG9wdGlvbiB2YWx1ZT0iMSI+2YHYudin2YQg2KfYrtiq2LXY
p9i124wg4pyFPC9vcHRpb24+CiAgICAgICAgICAgIDxvcHRpb24gdmFsdWU9IjAiPti624zYsdmB2LnYp9mEINin2K7Yqti12KfYtduMIPCflJI8L29wdGlv
bj4KICAgICAgICAgIDwvc2VsZWN0PgogICAgICAgIDwvZGl2PgogICAgICAgIDxkaXYgY2xhc3M9ImZpZWxkIj4KICAgICAgICAgIDxsYWJlbD7Zhdiv2Kog
2KfYtNiq2LHYp9qpICjYsdmI2LIg4oCUINiu2KfZhNuMID0g2K/Yp9im2YXbjCk8L2xhYmVsPgogICAgICAgICAgPGlucHV0IHR5cGU9Im51bWJlciIgY2xh
c3M9ImlucHV0IG1vbm8iIGlkPSJhdUV4cERheXMiIG1pbj0iMSIgcGxhY2Vob2xkZXI9ItmF2KvZhNin2YsgMzAiIC8+CiAgICAgICAgPC9kaXY+CiAgICAg
ICAgPGRpdiBjbGFzcz0iZmllbGQiPgogICAgICAgICAgPGxhYmVsPtuM2KfYr9iv2KfYtNiqINin2K/ZhduM2YY8L2xhYmVsPgogICAgICAgICAgPGlucHV0
IHR5cGU9InRleHQiIGNsYXNzPSJpbnB1dCIgaWQ9ImF1Tm90ZSIgcGxhY2Vob2xkZXI9Itin2K7YqtuM2KfYsduMIiAvPgogICAgICAgIDwvZGl2PgogICAg
ICAgIDxsYWJlbCBzdHlsZT0iZGlzcGxheTppbmxpbmUtZmxleDthbGlnbi1pdGVtczpjZW50ZXI7Z2FwOjdweDtmb250LXNpemU6MTIuNXB4O2N1cnNvcjpw
b2ludGVyOyI+CiAgICAgICAgICA8aW5wdXQgdHlwZT0iY2hlY2tib3giIGNsYXNzPSJjaGsiIGlkPSJhdU5vdGlmeSIgY2hlY2tlZCAvPgogICAgICAgICAg
2KfYsdiz2KfZhCDZvtuM2KfZhSDZgdi52KfZhOKAjNiz2KfYstuMINiv2LEg2KrZhNqv2LHYp9mFCiAgICAgICAgPC9sYWJlbD4KICAgICAgPC9kaXY+CiAg
ICAgIDxkaXYgY2xhc3M9Im1vZGFsLWZvb3QiPgogICAgICAgIDxidXR0b24gY2xhc3M9ImJ0biBidG4tZ2hvc3QiIG9uY2xpY2s9ImNsb3NlQWRkVXNlck1v
ZGFsKCkiPtin2YbYtdix2KfZgTwvYnV0dG9uPgogICAgICAgIDxidXR0b24gY2xhc3M9ImJ0biBidG4tcHJpbWFyeSIgb25jbGljaz0ic3VibWl0QWRkVXNl
cigpIj7Yq9io2Kog2Ygg2KrYp9uM24zYryDaqdin2LHYqNixPC9idXR0b24+CiAgICAgIDwvZGl2PgogICAgPC9kaXY+CiAgPC9kaXY+CgogIDxzY3JpcHQ+
CiAgICBjb25zdCBQRVJNX0RFRlMgPSBbCiAgICAgIHsga2V5OiAnY2FuX2xvZ2luJywgbGFiZWw6ICfZiNix2YjYryDZiCDYs9in2K7YqiDZhNuM2YbaqSAo
T1RQKScsIGRlc2M6ICfYq9io2Kog2LTZhdin2LHZhyDYrNiv24zYryDZiCDYqtmI2YTbjNivINmE24zZhtqpINin2K7Yqti12KfYtduMJyB9LAogICAgICB7
IGtleTogJ2Nhbl9kaXNjb3VudF9jaGVjaycsIGxhYmVsOiAn2obaqdixINiq2K7ZgduM2YEg2YHYp9uM2YQv2YTbjNmG2qknLCBkZXNjOiAn2KjYsdix2LPb
jCDaqdiv2YfYp9uMINiq2K7ZgduM2YEg2KjYpyDYp9i52YXYp9mEINiz2YLZgSDYrti3INmF2KzYp9iyJyB9LAogICAgICB7IGtleTogJ2Nhbl9teV9saW5r
cycsIGxhYmVsOiAn2YTbjNmG2qnigIzZh9in24wg2KfYrtiq2LXYp9i124wg2YXZhicsIGRlc2M6ICfZhdi02KfZh9iv2Ycg2Ygg2K/Yp9mG2YTZiNivINmE
24zZhtqp4oCM2YfYp9uMINiz2KfYrtiq2YfigIzYtNiv2Ycg2K7ZiNivINqp2KfYsdio2LEnIH0sCiAgICAgIHsga2V5OiAnY2FuX29yZGVyX2NoZWNrJywg
bGFiZWw6ICfYp9iz2KrYudmE2KfZhSDYs9in2KjZgtmHINiu2LHbjNivJywgZGVzYzogJ9io2LHYsdiz24wg2LPYp9io2YLZhyDYs9mB2KfYsdi0INmB2Kfb
jNmEINuM2Kcg2YTbjNmG2qkg2KfYsdiz2KfZhNuMJyB9LAogICAgICB7IGtleTogJ2Nhbl96aXBfdG9fbGluaycsIGxhYmVsOiAn2KrYqNiv24zZhCDYp9mG
2KjZiNmHIFpJUCDYqNmHINmE24zZhtqpJywgZGVzYzogJ9iq2KjYr9uM2YQg2KLYsdi024zZiCBaSVAg2KjZhyDZhNuM2YbaqSDYr9in2KbZhduMICjYr9uM
2KrYp9io24zYsyDYp9i12YTbjCknIH0sCiAgICAgIHsga2V5OiAnY2FuX3Byb2ZpbGVfdXBkYXRlJywgbGFiZWw6ICfYqNix2YjYstix2LPYp9mG24wg2b7Y
sdmI2YHYp9uM2YQnLCBkZXNjOiAn2KvYqNiqINmG2KfZhSDZiCDYqtin2LHbjNiuINiq2YjZhNivINiq2LXYp9iv2YHbjCDYsdmI24wg2YHYp9uM2YQv2YTb
jNmG2qknIH0sCiAgICAgIHsga2V5OiAnY2FuX3Rva2VuX2V4cCcsIGxhYmVsOiAn2KjYsdix2LPbjCDYp9mG2YLYttin24wg2KrZiNqp2YYnLCBkZXNjOiAn
2KjYsdix2LPbjCDYotmB2YTYp9uM2YYg2Ygg2KLZhtmE2KfbjNmGINin2YbZgti22KfbjCBKV1Qg2Ygg2LHZgdix2LTigIzYqtmI2qnZhicgfSwKICAgICAg
eyBrZXk6ICdjYW5fYWRkcmVzc190b29scycsIGxhYmVsOiAn2LPYp9iu2Kog2KLYr9ix2LMg2LHZiNuMINmB2KfbjNmEL9mE24zZhtqpJywgZGVzYzogJ9ir
2KjYqiDYotiv2LHYsyDZvtuM2LTigIzZgdix2LYg24zYpyDYp9mE2q/ZiCDYsdmI24wg2Kfaqdin2YbYquKAjNmH2KfbjCDYp9ix2LPYp9mE24wnIH0sCiAg
ICAgIHsga2V5OiAnY2FuX3RhZ3MnLCBsYWJlbDogJ9io2LHahtiz2KjigIzar9iw2KfYsduMINmG2LTYs9iqJywgZGVzYzogJ9iz2KfYrtiqINmIINmF2LTY
p9mH2K/ZhyDYotix2LTbjNmIINio2LHahtiz2KjigIzZh9in24wg2YTbjNmG2qknIH0sCiAgICAgIHsga2V5OiAnY2FuX3NlYXJjaCcsIGxhYmVsOiAn2KzY
s9iq2KzZiCDYr9ixINmE24zZhtqp4oCM2YfYp9uMINiu2YjYrycsIGRlc2M6ICfYrNiz2KrYrNmI24wg2LTZhdin2LHZhyDZgdmC2Lcg2K/YsSDYr9uM2KrY
p9io24zYsyDYp9iu2KrYtdin2LXbjCDZh9mF24zZhiDaqdin2LHYqNixJyB9LAogICAgXTsKCiAgICBjb25zdCBWSUVXX1RJVExFUyA9IHsKICAgICAgZGFz
aGJvYXJkOiAn2K/Yp9i02KjZiNix2K8g2Ygg2KLZhdin2LEnLAogICAgICB1c2VyczogJ9mF2K/bjNix24zYqiDaqdin2LHYqNix2KfZhicsCiAgICAgIHBl
bmRpbmc6ICfYr9ix2K7ZiNin2LPYquKAjNmH2KfbjCDZiNix2YjYrycsCiAgICAgIHNldHRpbmdzOiAn2KrZhti424zZhdin2Kog2Ygg2K/Ys9iq2LHYs9uM
INm+24zYtOKAjNmB2LHYticsCiAgICAgIGJyb2FkY2FzdDogJ9in2LHYs9in2YQg2b7bjNin2YUg2YfZhdqv2KfZhtuMJywKICAgICAgcHJveGllczogJ9mF
2K/bjNix24zYqiDZvtix2Yjaqdiz24zigIzZh9inJywKICAgICAgbG9nczogJ9mE2Kfar+KAjNmH2Kcg2Ygg2KfZhdmG24zYqicsCiAgICB9OwoKICAgIGNv
bnN0IHRnID0gKHdpbmRvdy5UZWxlZ3JhbSAmJiB3aW5kb3cuVGVsZWdyYW0uV2ViQXBwKSA/IHdpbmRvdy5UZWxlZ3JhbS5XZWJBcHAgOiBudWxsOwoKICAg
IGNvbnN0IHN0YXRlID0gewogICAgICB0b2tlbjogc2Vzc2lvblN0b3JhZ2UuZ2V0SXRlbSgnYWRtaW5fd2ViX3Rva2VuJykgfHwgJycsCiAgICAgIGFkbWlu
OiBudWxsLAogICAgICB2aWV3OiAnZGFzaGJvYXJkJywKICAgICAgZGFzaGJvYXJkOiBudWxsLAogICAgICBzZXR0aW5nczogbnVsbCwKICAgICAgdXNlcnM6
IFtdLAogICAgICBmaWx0ZXJlZFVzZXJzOiBbXSwKICAgICAgZmlsdGVyOiAnYWxsJywKICAgICAgcGFnZTogMSwKICAgICAgcGVyUGFnZTogMjAsCiAgICAg
IHNlbGVjdGVkOiBuZXcgU2V0KCksCiAgICAgIHBlbmRpbmc6IFtdLAogICAgICBhY3RpdmVVc2VyOiBudWxsLAogICAgICBhY3RpdmVQZXJtRHJhZnQ6IHt9
LAogICAgICBhY3RpdmVVc2VyTGlua3M6IFtdLAogICAgICBsb2dzOiB7IGRpc2NvdW50OiBbXSwgYXVkaXQ6IFtdLCBzZWN1cml0eTogW10gfSwKICAgICAg
bG9nVGFiOiAnZGlzY291bnQnLAogICAgfTsKCiAgICBmdW5jdGlvbiBoYXB0aWModHlwZSkgewogICAgICB0cnkgewogICAgICAgIGlmICghdGcgfHwgIXRn
LkhhcHRpY0ZlZWRiYWNrKSByZXR1cm47CiAgICAgICAgaWYgKHR5cGUgPT09ICdvaycgfHwgdHlwZSA9PT0gJ2VycicgfHwgdHlwZSA9PT0gJ3dhcm4nKSB7
CiAgICAgICAgICBjb25zdCBtYXAgPSB7IG9rOiAnc3VjY2VzcycsIGVycjogJ2Vycm9yJywgd2FybjogJ3dhcm5pbmcnIH07CiAgICAgICAgICB0Zy5IYXB0
aWNGZWVkYmFjay5ub3RpZmljYXRpb25PY2N1cnJlZChtYXBbdHlwZV0pOwogICAgICAgIH0gZWxzZSB7CiAgICAgICAgICB0Zy5IYXB0aWNGZWVkYmFjay5p
bXBhY3RPY2N1cnJlZCgnbGlnaHQnKTsKICAgICAgICB9CiAgICAgIH0gY2F0Y2ggKGUpIHt9CiAgICB9CgogICAgZnVuY3Rpb24gZXNjKHMpIHsKICAgICAg
cmV0dXJuIFN0cmluZyhzID09IG51bGwgPyAnJyA6IHMpCiAgICAgICAgLnJlcGxhY2UoLyYvZywgJyZhbXA7JykucmVwbGFjZSgvPC9nLCAnJmx0OycpCiAg
ICAgICAgLnJlcGxhY2UoLz4vZywgJyZndDsnKS5yZXBsYWNlKC8iL2csICcmcXVvdDsnKS5yZXBsYWNlKC8nL2csICcmIzM5OycpOwogICAgfQoKICAgIGZ1
bmN0aW9uIGZtdE51bShuKSB7CiAgICAgIGNvbnN0IHggPSBOdW1iZXIobiB8fCAwKTsKICAgICAgcmV0dXJuIE51bWJlci5pc0Zpbml0ZSh4KSA/IHgudG9M
b2NhbGVTdHJpbmcoJ2ZhLUlSJykgOiAnMCc7CiAgICB9CgogICAgZnVuY3Rpb24gdG9hc3QobXNnLCBraW5kID0gJ2luZm8nKSB7CiAgICAgIGNvbnN0IHdy
YXAgPSBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgndG9hc3RXcmFwJyk7CiAgICAgIGNvbnN0IGVsID0gZG9jdW1lbnQuY3JlYXRlRWxlbWVudCgnZGl2Jyk7
CiAgICAgIGVsLmNsYXNzTmFtZSA9ICd0b2FzdCAnICsgKGtpbmQgPT09ICdvaycgPyAnb2snIDoga2luZCA9PT0gJ2VycicgPyAnZXJyJyA6IGtpbmQgPT09
ICd3YXJuJyA/ICd3YXJuJyA6ICcnKTsKICAgICAgZWwudGV4dENvbnRlbnQgPSBtc2c7CiAgICAgIHdyYXAuYXBwZW5kQ2hpbGQoZWwpOwogICAgICBoYXB0
aWMoa2luZCk7CiAgICAgIHNldFRpbWVvdXQoKCkgPT4geyBlbC5zdHlsZS5vcGFjaXR5ID0gJzAnOyBzZXRUaW1lb3V0KCgpID0+IGVsLnJlbW92ZSgpLCAy
MjApOyB9LCAzMTAwKTsKICAgIH0KCiAgICBhc3luYyBmdW5jdGlvbiBhcGlGZXRjaCh1cmwsIG9wdHMgPSB7fSkgewogICAgICBjb25zdCBoZWFkZXJzID0g
T2JqZWN0LmFzc2lnbih7ICdDb250ZW50LVR5cGUnOiAnYXBwbGljYXRpb24vanNvbicgfSwgb3B0cy5oZWFkZXJzIHx8IHt9KTsKICAgICAgaWYgKHN0YXRl
LnRva2VuKSBoZWFkZXJzWydBdXRob3JpemF0aW9uJ10gPSAnQmVhcmVyICcgKyBzdGF0ZS50b2tlbjsKICAgICAgY29uc3QgcmVzID0gYXdhaXQgZmV0Y2go
dXJsLCBPYmplY3QuYXNzaWduKHt9LCBvcHRzLCB7IGhlYWRlcnMsIGNyZWRlbnRpYWxzOiAnc2FtZS1vcmlnaW4nIH0pKTsKICAgICAgaWYgKHJlcy5zdGF0
dXMgPT09IDQwMSB8fCByZXMuc3RhdHVzID09PSA0MDMpIHsKICAgICAgICBsZXQgZXJyVGV4dCA9IHJlcy5zdGF0dXMgPT09IDQwMyA/ICfYtNmF2Kcg2K/Y
s9iq2LHYs9uMINmF2K/bjNix24zYqiDZhtiv2KfYsduM2K8uJyA6ICfZhti02LPYqiDZhdmG2YLYttuMINi02K8uINmE2LfZgdin2Ysg2YXYrNiv2K/Yp9mL
INmI2KfYsdivINi02YjbjNivLic7CiAgICAgICAgdHJ5IHsgY29uc3QgaiA9IGF3YWl0IHJlcy5qc29uKCk7IGlmIChqLmVycm9yKSBlcnJUZXh0ID0gai5l
cnJvcjsgfSBjYXRjaCAoZSkge30KICAgICAgICBpZiAoIXVybC5pbmNsdWRlcygnL2FwaS9hZG1pbi9hdXRoLycpKSB7CiAgICAgICAgICBzaG93QXV0aEVy
cm9yKGVyclRleHQsIHJlcy5zdGF0dXMgPT09IDQwMyA/ICfim5TvuI8nIDogJ/CflJInKTsKICAgICAgICB9CiAgICAgICAgdGhyb3cgbmV3IEVycm9yKGVy
clRleHQpOwogICAgICB9CiAgICAgIGNvbnN0IGN0eXBlID0gcmVzLmhlYWRlcnMuZ2V0KCdjb250ZW50LXR5cGUnKSB8fCAnJzsKICAgICAgaWYgKCFjdHlw
ZS5pbmNsdWRlcygnYXBwbGljYXRpb24vanNvbicpKSB7CiAgICAgICAgaWYgKCFyZXMub2spIHRocm93IG5ldyBFcnJvcign2K7Yt9inINiv2LEg2KfYsdiq
2KjYp9i3INio2Kcg2LPYsdmI2LEnKTsKICAgICAgICByZXR1cm4gYXdhaXQgcmVzLnRleHQoKTsKICAgICAgfQogICAgICBjb25zdCBkYXRhID0gYXdhaXQg
cmVzLmpzb24oKTsKICAgICAgaWYgKCFyZXMub2spIHRocm93IG5ldyBFcnJvcihkYXRhLmVycm9yIHx8ICfYrti32KfbjCDZhtin2YXYtNiu2LUg2LPYsdmI
2LEnKTsKICAgICAgcmV0dXJuIGRhdGE7CiAgICB9CgogICAgZnVuY3Rpb24gc2hvd0F1dGhFcnJvcihtc2csIGljb24gPSAn8J+UkicpIHsKICAgICAgZG9j
dW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2FwcFNoZWxsJykuY2xhc3NMaXN0LmFkZCgnaGlkZGVuJyk7CiAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdh
dXRoR2F0ZScpLmNsYXNzTGlzdC5yZW1vdmUoJ2hpZGRlbicpOwogICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnYXV0aEljb24nKS50ZXh0Q29udGVu
dCA9IGljb247CiAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdhdXRoVGl0bGUnKS50ZXh0Q29udGVudCA9ICfYr9iz2KrYsdiz24wg2LrbjNix2YXY
rNin2LInOwogICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnYXV0aE1zZycpLnRleHRDb250ZW50ID0gbXNnOwogICAgICBkb2N1bWVudC5nZXRFbGVt
ZW50QnlJZCgnYXV0aFNwaW5uZXInKS5jbGFzc0xpc3QuYWRkKCdoaWRkZW4nKTsKICAgICAgZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2F1dGhBY3Rpb25z
JykuY2xhc3NMaXN0LnJlbW92ZSgnaGlkZGVuJyk7CiAgICB9CgogICAgZnVuY3Rpb24gZW50ZXJBcHAoYWRtaW5JbmZvLCBtb2RlTGFiZWwpIHsKICAgICAg
c3RhdGUuYWRtaW4gPSBhZG1pbkluZm87CiAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdhZG1pbk5hbWUnKS50ZXh0Q29udGVudCA9IGFkbWluSW5m
by5uYW1lIHx8ICgn2KfYr9mF24zZhiAnICsgYWRtaW5JbmZvLmlkKTsKICAgICAgZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2FkbWluSWRUZXh0JykudGV4
dENvbnRlbnQgPSBTdHJpbmcoYWRtaW5JbmZvLmlkKTsKICAgICAgZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2FkbWluQXZhdGFyJykudGV4dENvbnRlbnQg
PSAoYWRtaW5JbmZvLm5hbWUgfHwgJ0EnKS50cmltKCkuY2hhckF0KDApLnRvVXBwZXJDYXNlKCk7CiAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdh
dXRoTW9kZUxhYmVsJykudGV4dENvbnRlbnQgPSBtb2RlTGFiZWw7CiAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdhdXRoR2F0ZScpLmNsYXNzTGlz
dC5hZGQoJ2hpZGRlbicpOwogICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnYXBwU2hlbGwnKS5jbGFzc0xpc3QucmVtb3ZlKCdoaWRkZW4nKTsKICAg
ICAgbG9hZEFsbEluaXRpYWwoKTsKICAgIH0KCiAgICBhc3luYyBmdW5jdGlvbiBib290QXV0aCgpIHsKICAgICAgZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQo
J2F1dGhTcGlubmVyJykuY2xhc3NMaXN0LnJlbW92ZSgnaGlkZGVuJyk7CiAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdhdXRoQWN0aW9ucycpLmNs
YXNzTGlzdC5hZGQoJ2hpZGRlbicpOwogICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnYXV0aEljb24nKS50ZXh0Q29udGVudCA9ICfwn5SQJzsKICAg
ICAgZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2F1dGhUaXRsZScpLnRleHRDb250ZW50ID0gJ9iv2LEg2K3Yp9mEINin2K3Ysdin2LIg2YfZiNuM2Kog2YXY
r9uM2LEuLi4nOwogICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnYXV0aE1zZycpLnRleHRDb250ZW50ID0gJ9mE2LfZgdin2Ysg2LXYqNixINqp2Ybb
jNivLiDYr9ixINit2KfZhCDYqNix2LHYs9uMINmF2KzZiNiyINmF2K/bjNix24zYqi4uLic7CgogICAgICBpZiAodGcpIHsKICAgICAgICB0cnkgewogICAg
ICAgICAgdGcucmVhZHkoKTsKICAgICAgICAgIHRnLmV4cGFuZCgpOwogICAgICAgICAgaWYgKHRnLmNvbG9yU2NoZW1lID09PSAnbGlnaHQnICYmICFsb2Nh
bFN0b3JhZ2UuZ2V0SXRlbSgnYWRtaW5fdGhlbWUnKSkgewogICAgICAgICAgICBhcHBseVRoZW1lKCdsaWdodCcsIGZhbHNlKTsKICAgICAgICAgIH0KICAg
ICAgICAgIHRnLkJhY2tCdXR0b24ub25DbGljaygoKSA9PiB7CiAgICAgICAgICAgIGlmICghZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ3VzZXJEcmF3ZXJP
dmVybGF5JykuY2xhc3NMaXN0LmNvbnRhaW5zKCdoaWRkZW4nKSkgY2xvc2VVc2VyRHJhd2VyKCk7CiAgICAgICAgICAgIGVsc2UgaWYgKCFkb2N1bWVudC5n
ZXRFbGVtZW50QnlJZCgnYWRkVXNlck92ZXJsYXknKS5jbGFzc0xpc3QuY29udGFpbnMoJ2hpZGRlbicpKSBjbG9zZUFkZFVzZXJNb2RhbCgpOwogICAgICAg
ICAgfSk7CiAgICAgICAgfSBjYXRjaCAoZSkge30KICAgICAgfQoKICAgICAgY29uc3QgcGFyYW1zID0gbmV3IFVSTFNlYXJjaFBhcmFtcyh3aW5kb3cubG9j
YXRpb24uc2VhcmNoKTsKICAgICAgY29uc3QgbWFnaWNUb2tlbiA9IHBhcmFtcy5nZXQoJ3Rva2VuJyk7CiAgICAgIGlmIChtYWdpY1Rva2VuKSB7CiAgICAg
ICAgdHJ5IHsKICAgICAgICAgIHdpbmRvdy5oaXN0b3J5LnJlcGxhY2VTdGF0ZSh7fSwgZG9jdW1lbnQudGl0bGUsIHdpbmRvdy5sb2NhdGlvbi5wYXRobmFt
ZSk7CiAgICAgICAgICBjb25zdCByZXMgPSBhd2FpdCBhcGlGZXRjaCgnL2FwaS9hZG1pbi9hdXRoL21hZ2ljJywgewogICAgICAgICAgICBtZXRob2Q6ICdQ
T1NUJywKICAgICAgICAgICAgYm9keTogSlNPTi5zdHJpbmdpZnkoeyB0b2tlbjogbWFnaWNUb2tlbiB9KSwKICAgICAgICAgIH0pOwogICAgICAgICAgc3Rh
dGUudG9rZW4gPSByZXMudG9rZW4gfHwgJyc7CiAgICAgICAgICBpZiAoc3RhdGUudG9rZW4pIHNlc3Npb25TdG9yYWdlLnNldEl0ZW0oJ2FkbWluX3dlYl90
b2tlbicsIHN0YXRlLnRva2VuKTsKICAgICAgICAgIGVudGVyQXBwKHJlcy5hZG1pbiwgJ9mI2LHZiNivINin2YXZhiDZhdix2YjYsdqv2LEnKTsKICAgICAg
ICAgIHJldHVybjsKICAgICAgICB9IGNhdGNoIChlKSB7CiAgICAgICAgICBzaG93QXV0aEVycm9yKGUubWVzc2FnZSB8fCAn2YTbjNmG2qkg2YjYsdmI2K8g
2YXZhtmC2LbbjCDYtNiv2Ycg24zYpyDZhtin2YXYudiq2KjYsSDYp9iz2KouINin2LIg2K/Ys9iq2YjYsSAvcGFuZWwg2K/YsSDYsdio2KfYqiDZhNuM2Yba
qSDYrNiv24zYryDYqNqv24zYsduM2K8uJywgJ+KblO+4jycpOwogICAgICAgICAgcmV0dXJuOwogICAgICAgIH0KICAgICAgfQoKICAgICAgaWYgKHRnICYm
IHRnLmluaXREYXRhICYmIHRnLmluaXREYXRhLmxlbmd0aCA+IDEwKSB7CiAgICAgICAgdHJ5IHsKICAgICAgICAgIGNvbnN0IHJlcyA9IGF3YWl0IGFwaUZl
dGNoKCcvYXBpL2FkbWluL2F1dGgvdGVsZWdyYW0nLCB7CiAgICAgICAgICAgIG1ldGhvZDogJ1BPU1QnLAogICAgICAgICAgICBib2R5OiBKU09OLnN0cmlu
Z2lmeSh7IGluaXREYXRhOiB0Zy5pbml0RGF0YSB9KSwKICAgICAgICAgIH0pOwogICAgICAgICAgc3RhdGUudG9rZW4gPSByZXMudG9rZW4gfHwgJyc7CiAg
ICAgICAgICBpZiAoc3RhdGUudG9rZW4pIHNlc3Npb25TdG9yYWdlLnNldEl0ZW0oJ2FkbWluX3dlYl90b2tlbicsIHN0YXRlLnRva2VuKTsKICAgICAgICAg
IGVudGVyQXBwKHJlcy5hZG1pbiwgJ1RlbGVncmFtIE1pbmkgQXBwJyk7CiAgICAgICAgICByZXR1cm47CiAgICAgICAgfSBjYXRjaCAoZSkgewogICAgICAg
ICAgc2hvd0F1dGhFcnJvcihlLm1lc3NhZ2UgfHwgJ9it2LPYp9ioINiq2YTar9ix2KfZhSDYtNmF2Kcg2K/YsSDZhNuM2LPYqiDYp9iv2YXbjNmG4oCM2YfY
p9uMINix2KjYp9iqINmG24zYs9iqLicsICfim5TvuI8nKTsKICAgICAgICAgIHJldHVybjsKICAgICAgICB9CiAgICAgIH0KCiAgICAgIHRyeSB7CiAgICAg
ICAgY29uc3QgcmVzID0gYXdhaXQgYXBpRmV0Y2goJy9hcGkvYWRtaW4vYXV0aC9tZScsIHsgbWV0aG9kOiAnR0VUJyB9KTsKICAgICAgICBlbnRlckFwcChy
ZXMuYWRtaW4sICfZhti02LPYqiDZgdi52KfZhCDYp9iv2YXbjNmGJyk7CiAgICAgIH0gY2F0Y2ggKGUpIHsKICAgICAgICBzaG93QXV0aEVycm9yKCfYp9uM
2YYg2b7ZhtmEINmB2YLYtyDYp9iyINi32LHbjNmCINiv2qnZhdmHINmF24zZhtuM4oCM2KfZviDbjNinINmE24zZhtqpINuM2qnigIzYqNin2LHZhdi12LHZ
gSDYr9ixINio2K7YtCAvYWRtaW4g24zYpyAvcGFuZWwg2LHYqNin2Kog2KrZhNqv2LHYp9mFINio2LHYp9uMINin2K/ZhduM2YbigIzZh9inINio2KfYsiDZ
hduM4oCM2LTZiNivLicsICfwn5SQJyk7CiAgICAgIH0KICAgIH0KCiAgICBmdW5jdGlvbiBhcHBseVRoZW1lKHRoZW1lLCBwZXJzaXN0ID0gdHJ1ZSkgewog
ICAgICBkb2N1bWVudC5kb2N1bWVudEVsZW1lbnQuc2V0QXR0cmlidXRlKCdkYXRhLXRoZW1lJywgdGhlbWUpOwogICAgICBkb2N1bWVudC5nZXRFbGVtZW50
QnlJZCgndGhlbWVCdG4nKS50ZXh0Q29udGVudCA9IHRoZW1lID09PSAnZGFyaycgPyAn4piA77iPJyA6ICfwn4yZJzsKICAgICAgaWYgKHBlcnNpc3QpIGxv
Y2FsU3RvcmFnZS5zZXRJdGVtKCdhZG1pbl90aGVtZScsIHRoZW1lKTsKICAgICAgdHJ5IHsKICAgICAgICBpZiAodGcgJiYgdGcuc2V0SGVhZGVyQ29sb3Ip
IHRnLnNldEhlYWRlckNvbG9yKHRoZW1lID09PSAnZGFyaycgPyAnIzExMTgyNycgOiAnI2ZmZmZmZicpOwogICAgICB9IGNhdGNoIChlKSB7fQogICAgfQoK
ICAgIGZ1bmN0aW9uIHRvZ2dsZVRoZW1lKCkgewogICAgICBjb25zdCBjdXIgPSBkb2N1bWVudC5kb2N1bWVudEVsZW1lbnQuZ2V0QXR0cmlidXRlKCdkYXRh
LXRoZW1lJykgfHwgJ2RhcmsnOwogICAgICBhcHBseVRoZW1lKGN1ciA9PT0gJ2RhcmsnID8gJ2xpZ2h0JyA6ICdkYXJrJywgdHJ1ZSk7CiAgICB9CgogICAg
ZnVuY3Rpb24gdG9nZ2xlU2lkZWJhcihvcGVuKSB7CiAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdzaWRlYmFyJykuY2xhc3NMaXN0LnRvZ2dsZSgn
b3BlbicsIG9wZW4pOwogICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnc2lkZWJhckJhY2tkcm9wJykuY2xhc3NMaXN0LnRvZ2dsZSgnb3BlbicsIG9w
ZW4pOwogICAgfQoKICAgIGZ1bmN0aW9uIHVwZGF0ZVBlbmRpbmdCYWRnZXMoY291bnQpIHsKICAgICAgWydzaWRlUGVuZGluZ0JhZGdlJywgJ21vYlBlbmRp
bmdCYWRnZSddLmZvckVhY2goaWQgPT4gewogICAgICAgIGNvbnN0IGVsID0gZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoaWQpOwogICAgICAgIGlmICghZWwp
IHJldHVybjsKICAgICAgICBpZiAoY291bnQgPiAwKSB7IGVsLnRleHRDb250ZW50ID0gY291bnQgPiA5OSA/ICc5OSsnIDogU3RyaW5nKGNvdW50KTsgZWwu
Y2xhc3NMaXN0LnJlbW92ZSgnaGlkZGVuJyk7IH0KICAgICAgICBlbHNlIGVsLmNsYXNzTGlzdC5hZGQoJ2hpZGRlbicpOwogICAgICB9KTsKICAgIH0KCiAg
ICBmdW5jdGlvbiBzd2l0Y2hWaWV3KHZpZXcpIHsKICAgICAgc3RhdGUudmlldyA9IHZpZXc7CiAgICAgIHRvZ2dsZVNpZGViYXIoZmFsc2UpOwogICAgICBk
b2N1bWVudC5xdWVyeVNlbGVjdG9yQWxsKCcudmlldycpLmZvckVhY2godiA9PiB2LmNsYXNzTGlzdC5hZGQoJ2hpZGRlbicpKTsKICAgICAgY29uc3QgdGFy
Z2V0ID0gZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ3ZpZXctJyArIHZpZXcpOwogICAgICBpZiAodGFyZ2V0KSB0YXJnZXQuY2xhc3NMaXN0LnJlbW92ZSgn
aGlkZGVuJyk7CiAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdwYWdlVGl0bGUnKS50ZXh0Q29udGVudCA9IFZJRVdfVElUTEVTW3ZpZXddIHx8ICfZ
hdiv24zYsduM2KonOwogICAgICBkb2N1bWVudC5xdWVyeVNlbGVjdG9yQWxsKCcubmF2LWl0ZW0sIC5ibmF2LWJ0bicpLmZvckVhY2goYiA9PiB7CiAgICAg
ICAgYi5jbGFzc0xpc3QudG9nZ2xlKCdhY3RpdmUnLCBiLmdldEF0dHJpYnV0ZSgnZGF0YS12aWV3JykgPT09IHZpZXcpOwogICAgICB9KTsKICAgICAgcmVm
cmVzaEN1cnJlbnRWaWV3KCk7CiAgICB9CgogICAgYXN5bmMgZnVuY3Rpb24gbG9hZEFsbEluaXRpYWwoKSB7CiAgICAgIGF3YWl0IFByb21pc2UuYWxsU2V0
dGxlZChbbG9hZERhc2hib2FyZCgpLCBsb2FkU2V0dGluZ3MoKSwgbG9hZFBlbmRpbmcoKV0pOwogICAgfQoKICAgIGZ1bmN0aW9uIHJlZnJlc2hDdXJyZW50
VmlldygpIHsKICAgICAgaWYgKHN0YXRlLnZpZXcgPT09ICdkYXNoYm9hcmQnKSBsb2FkRGFzaGJvYXJkKCk7CiAgICAgIGVsc2UgaWYgKHN0YXRlLnZpZXcg
PT09ICd1c2VycycpIGxvYWRVc2VycygpOwogICAgICBlbHNlIGlmIChzdGF0ZS52aWV3ID09PSAncGVuZGluZycpIGxvYWRQZW5kaW5nKCk7CiAgICAgIGVs
c2UgaWYgKHN0YXRlLnZpZXcgPT09ICdzZXR0aW5ncycpIGxvYWRTZXR0aW5ncygpOwogICAgICBlbHNlIGlmIChzdGF0ZS52aWV3ID09PSAncHJveGllcycp
IGxvYWRQcm94aWVzKCk7CiAgICAgIGVsc2UgaWYgKHN0YXRlLnZpZXcgPT09ICdsb2dzJykgbG9hZExvZ3MoKTsKICAgIH0KCiAgICAvKiA9PT09PT09PT09
PT0gREFTSEJPQVJEID09PT09PT09PT09PSAqLwogICAgYXN5bmMgZnVuY3Rpb24gbG9hZERhc2hib2FyZCgpIHsKICAgICAgdHJ5IHsKICAgICAgICBjb25z
dCBkID0gYXdhaXQgYXBpRmV0Y2goJy9hcGkvYWRtaW4vZGFzaGJvYXJkJyk7CiAgICAgICAgc3RhdGUuZGFzaGJvYXJkID0gZDsKICAgICAgICB1cGRhdGVQ
ZW5kaW5nQmFkZ2VzKGQuY291bnRzLnBlbmRpbmcgfHwgMCk7CgogICAgICAgIGNvbnN0IGtwaXMgPSBbCiAgICAgICAgICB7IGxhYmVsOiAn2qnZhCDaqdin
2LHYqNix2KfZhicsIHZhbDogZm10TnVtKGQuY291bnRzLnRvdGFsX3VzZXJzKSwgc3ViOiBg2KfYr9mF24zZhjogJHtmbXROdW0oZC5jb3VudHMuYWRtaW5z
KX1gLCBpY286ICfwn5GlJywgYmc6ICd2YXIoLS1wcmltYXJ5LXNvZnQpJyB9LAogICAgICAgICAgeyBsYWJlbDogJ9qp2KfYsdio2LHYp9mGINmB2LnYp9mE
JywgdmFsOiBmbXROdW0oZC5jb3VudHMuYXV0aG9yaXplZCksIHN1YjogYNiz2KfYstmG2K/ZhyDZhNuM2YbaqTogJHtmbXROdW0oZC5jb3VudHMuYWN0aXZl
X2NyZWF0b3JzKX1gLCBpY286ICfinIUnLCBiZzogJ3ZhcigtLXN1Y2Nlc3Mtc29mdCknIH0sCiAgICAgICAgICB7IGxhYmVsOiAn2K/YsSDYp9mG2KrYuNin
2LEg2KrYp9uM24zYrycsIHZhbDogZm10TnVtKGQuY291bnRzLnBlbmRpbmcpLCBzdWI6IGDZhdiz2K/ZiNiv2LTYr9mHOiAke2ZtdE51bShkLmNvdW50cy5i
bG9ja2VkKX1gLCBpY286ICfwn5SUJywgYmc6ICd2YXIoLS13YXJuaW5nLXNvZnQpJyB9LAogICAgICAgICAgeyBsYWJlbDogJ9qG2qnYsSDYqtiu2YHbjNmB
INin2YXYsdmI2LInLCB2YWw6IGZtdE51bShkLmRpc2NvdW50LnRvZGF5X2xpbmVzKSArICcg2K7YtycsIHN1YjogYCR7Zm10TnVtKGQuZGlzY291bnQudG9k
YXlfcnVucyl9INin2KzYsdinIHwgJHtmbXROdW0oZC5kaXNjb3VudC50b2RheV9oaXRzKX0g2KrYrtmB24zZgeKAjNiv2KfYsWAsIGljbzogJ/CfjqsnLCBi
ZzogJ3ZhcigtLWluZm8tc29mdCknIH0sCiAgICAgICAgICB7IGxhYmVsOiAn2qnZhCDYrti32YjYtyDahtqp4oCM2LTYr9mHJywgdmFsOiBmbXROdW0oZC5k
aXNjb3VudC50b3RhbF9saW5lcyksIHN1YjogYCR7Zm10TnVtKGQuZGlzY291bnQudG90YWxfcnVucyl9INio2LHYsdiz24wg2qnZhGAsIGljbzogJ/Cfk4on
LCBiZzogJ3ZhcigtLXByaW1hcnktc29mdCknIH0sCiAgICAgICAgICB7IGxhYmVsOiAn2K3Ys9in2KjigIzZh9in24wg2K/bjNiq2KfYqNuM2LMnLCB2YWw6
IGZtdE51bShkLmNvdW50cy5hY2NvdW50cyksIHN1YjogYNmE24zZhtqpINmB2LnYp9mEOiAke2ZtdE51bShkLmNvdW50cy5hY3RpdmVfbGlua3MpfWAsIGlj
bzogJ/Cfl4QnLCBiZzogJ3ZhcigtLXN1Y2Nlc3Mtc29mdCknIH0sCiAgICAgICAgICB7IGxhYmVsOiAn2b7YsdmI2qnYs9uM4oCM2YfYp9uMINmB2LnYp9mE
JywgdmFsOiBmbXROdW0oZC5jb3VudHMucHJveGllcyksIHN1YjogZC5jb3VudHMucHJveGllcyA+IDAgPyAn2LPYsdmI24zYsyDYotmF2KfYr9mHJyA6ICfZ
htuM2KfYstmF2YbYryDYq9io2Kog2b7YsdmI2qnYs9uMIScsIGljbzogJ/Cfm6EnLCBiZzogZC5jb3VudHMucHJveGllcyA+IDAgPyAndmFyKC0taW5mby1z
b2Z0KScgOiAndmFyKC0tZGFuZ2VyLXNvZnQpJyB9LAogICAgICAgICAgeyBsYWJlbDogJ9qp2KfYsdio2LHYp9mGINiv2KfYsdin24wg2obaqdixJywgdmFs
OiBmbXROdW0oZC5jb3VudHMuZGlzY291bnRfZW5hYmxlZF91c2VycyksIHN1YjogYNiz2YLZgSDZvtuM2LTigIzZgdix2LY6ICR7Zm10TnVtKGQuc2V0dGlu
Z3MuZGVmYXVsdF9kaXNjb3VudF9tYXhfbGluZXMpfSDYrti3YCwgaWNvOiAn4pqhJywgYmc6ICd2YXIoLS13YXJuaW5nLXNvZnQpJyB9LAogICAgICAgIF07
CiAgICAgICAgZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2Rhc2hLcGlzJykuaW5uZXJIVE1MID0ga3Bpcy5tYXAoayA9PiBgCiAgICAgICAgICA8ZGl2IGNs
YXNzPSJrcGktY2FyZCI+CiAgICAgICAgICAgIDxkaXYgY2xhc3M9ImtwaS10b3AiPgogICAgICAgICAgICAgIDxzcGFuIGNsYXNzPSJrcGktbGFiZWwiPiR7
ZXNjKGsubGFiZWwpfTwvc3Bhbj4KICAgICAgICAgICAgICA8c3BhbiBjbGFzcz0ia3BpLWljbyIgc3R5bGU9ImJhY2tncm91bmQ6JHtrLmJnfSI+JHtrLmlj
b308L3NwYW4+CiAgICAgICAgICAgIDwvZGl2PgogICAgICAgICAgICA8ZGl2IGNsYXNzPSJrcGktdmFsIj4ke2VzYyhrLnZhbCl9PC9kaXY+CiAgICAgICAg
ICAgIDxkaXYgY2xhc3M9ImtwaS1zdWIiPiR7ZXNjKGsuc3ViKX08L2Rpdj4KICAgICAgICAgIDwvZGl2PgogICAgICAgIGApLmpvaW4oJycpOwoKICAgICAg
ICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgncURpc2NvdW50RW5hYmxlZCcpLmNoZWNrZWQgPSAhIWQuc2V0dGluZ3MuZGlzY291bnRfZ2xvYmFsX2VuYWJs
ZWQ7CiAgICAgICAgZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ3FNYWludGVuYW5jZScpLmNoZWNrZWQgPSAhIWQuc2V0dGluZ3MubWFpbnRlbmFuY2U7CiAg
ICAgICAgZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ3FNYXhMaW5lcycpLnZhbHVlID0gZC5zZXR0aW5ncy5kZWZhdWx0X2Rpc2NvdW50X21heF9saW5lczsK
CiAgICAgICAgY29uc3QgciA9IGQucmVkaXMgfHwge307CiAgICAgICAgY29uc3QgcGN0ID0gTWF0aC5taW4oMTAwLCBNYXRoLm1heCgwLCBOdW1iZXIoci51
c2FnZV9wY3QgfHwgMCkpKTsKICAgICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgncmVkaXNQY3RCYWRnZScpLnRleHRDb250ZW50ID0gcGN0LnRvRml4
ZWQoMSkgKyAnJSc7CiAgICAgICAgZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ3JlZGlzQmFyJykuc3R5bGUud2lkdGggPSBwY3QgKyAnJSc7CiAgICAgICAg
ZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ3JlZGlzU3RhdHMnKS5pbm5lckhUTUwgPSBgCiAgICAgICAgICA8ZGl2IGNsYXNzPSJ1LXN0YXQiPjxzcGFuPtmF
2LXYsdmB4oCM2LTYr9mHPC9zcGFuPjxzdHJvbmcgY2xhc3M9Im1vbm8iPiR7ZXNjKHIudXNlZF9odW1hbiB8fCAnLScpfTwvc3Ryb25nPjwvZGl2PgogICAg
ICAgICAgPGRpdiBjbGFzcz0idS1zdGF0Ij48c3Bhbj7Yotiy2KfYryAvINi42LHZgduM2Ko8L3NwYW4+PHN0cm9uZyBjbGFzcz0ibW9ubyI+JHtlc2Moci5y
ZW1haW5pbmdfaHVtYW4gfHwgJy0nKX0gLyAke2VzYyhyLmxpbWl0X2h1bWFuIHx8ICctJyl9PC9zdHJvbmc+PC9kaXY+CiAgICAgICAgICA8ZGl2IGNsYXNz
PSJ1LXN0YXQiPjxzcGFuPtiq2LnYr9in2K8g2qnZhNuM2K/Zh9inPC9zcGFuPjxzdHJvbmcgY2xhc3M9Im1vbm8iPiR7Zm10TnVtKHIuZGJzaXplIHx8IDAp
fTwvc3Ryb25nPjwvZGl2PgogICAgICAgIGA7CgogICAgICAgIGNvbnN0IHNlcmllcyA9IChkLnJlY2VudF9jaGVja3MgfHwgW10pLnNsaWNlKCkucmV2ZXJz
ZSgpOwogICAgICAgIGNvbnN0IGNoYXJ0RWwgPSBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnZGFzaENoYXJ0Jyk7CiAgICAgICAgaWYgKCFzZXJpZXMubGVu
Z3RoKSB7CiAgICAgICAgICBjaGFydEVsLmlubmVySFRNTCA9ICc8ZGl2IGNsYXNzPSJlbXB0eSIgc3R5bGU9IndpZHRoOjEwMCU7cGFkZGluZzoyOHB4IDA7
Ij7Zh9mG2YjYsiDYqNix2LHYs9uMINiq2K7ZgduM2YHbjCDYq9io2Kog2YbYtNiv2Ycg2KfYs9iqLjwvZGl2Pic7CiAgICAgICAgfSBlbHNlIHsKICAgICAg
ICAgIGNvbnN0IG1heFYgPSBNYXRoLm1heCgxLCAuLi5zZXJpZXMubWFwKHMgPT4gcy50b3RhbF9jaGVja2VkIHx8IDApKTsKICAgICAgICAgIGNoYXJ0RWwu
aW5uZXJIVE1MID0gc2VyaWVzLm1hcChzID0+IHsKICAgICAgICAgICAgY29uc3QgaFRvdCA9IE1hdGgubWF4KDMsIE1hdGgucm91bmQoKChzLnRvdGFsX2No
ZWNrZWQgfHwgMCkgLyBtYXhWKSAqIDEwMCkpOwogICAgICAgICAgICBjb25zdCBoSGl0ID0gTWF0aC5tYXgocy53aXRoX2Rpc2NvdW50ID8gMyA6IDAsIE1h
dGgucm91bmQoKChzLndpdGhfZGlzY291bnQgfHwgMCkgLyBtYXhWKSAqIDEwMCkpOwogICAgICAgICAgICBjb25zdCBsYmwgPSAocy50aW1lc3RhbXAgfHwg
JycpLnNsaWNlKDExLCAxNikgfHwgJy0nOwogICAgICAgICAgICByZXR1cm4gYAogICAgICAgICAgICAgIDxkaXYgY2xhc3M9ImNoYXJ0LWNvbCIgdGl0bGU9
IiR7ZXNjKHMudXNlcl9uYW1lIHx8ICcnKX0gfCDaqdmEOiAke3MudG90YWxfY2hlY2tlZH0gfCDYqtiu2YHbjNmBOiAke3Mud2l0aF9kaXNjb3VudH0iPgog
ICAgICAgICAgICAgICAgPGRpdiBjbGFzcz0iY2hhcnQtYmFycyI+CiAgICAgICAgICAgICAgICAgIDxkaXYgY2xhc3M9ImJhci10b3RhbCIgc3R5bGU9Imhl
aWdodDoke2hUb3R9JSI+PC9kaXY+CiAgICAgICAgICAgICAgICAgIDxkaXYgY2xhc3M9ImJhci1oaXQiIHN0eWxlPSJoZWlnaHQ6JHtoSGl0fSUiPjwvZGl2
PgogICAgICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICAgICAgICA8c3BhbiBjbGFzcz0iY2hhcnQtbGJsIG1vbm8iPiR7ZXNjKGxibCl9PC9zcGFuPgog
ICAgICAgICAgICAgIDwvZGl2PgogICAgICAgICAgICBgOwogICAgICAgICAgfSkuam9pbignJyk7CiAgICAgICAgfQoKICAgICAgICBjb25zdCB0b3AgPSBk
LnRvcF91c2VycyB8fCBbXTsKICAgICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnZGFzaFRvcFVzZXJzJykuaW5uZXJIVE1MID0gIXRvcC5sZW5ndGgK
ICAgICAgICAgID8gJzxkaXYgY2xhc3M9ImVtcHR5IiBzdHlsZT0icGFkZGluZzoyMHB4OyI+2qnYp9ix2KjYsSDZgdi52KfZhNuMINir2KjYqiDZhti02K/Z
hyDYp9iz2KouPC9kaXY+JwogICAgICAgICAgOiB0b3AubWFwKCh1LCBpKSA9PiBgCiAgICAgICAgICAgIDxkaXYgY2xhc3M9Imxpbmstcm93IiBzdHlsZT0i
Y3Vyc29yOnBvaW50ZXI7IiBvbmNsaWNrPSJvcGVuVXNlckRyYXdlcigke3UudXNlcl9pZH0pIj4KICAgICAgICAgICAgICA8ZGl2IHN0eWxlPSJtaW4td2lk
dGg6MDsiPgogICAgICAgICAgICAgICAgPGRpdiBzdHlsZT0iZm9udC13ZWlnaHQ6NzAwO2ZvbnQtc2l6ZToxM3B4OyI+JHtpICsgMX0uICR7ZXNjKHUubmFt
ZSl9ICR7dS5yb2xlX2xhYmVsID8gYDxzcGFuIGNsYXNzPSJiYWRnZSBiLXByaW1hcnkiPiR7ZXNjKHUucm9sZV9sYWJlbCl9PC9zcGFuPmAgOiAnJ308L2Rp
dj4KICAgICAgICAgICAgICAgIDxkaXYgY2xhc3M9ImhpbnQgbW9ubyIgc3R5bGU9Im1hcmdpbjowOyI+JHt1LnVzZXJfaWR9PC9kaXY+CiAgICAgICAgICAg
ICAgPC9kaXY+CiAgICAgICAgICAgICAgPGRpdiBzdHlsZT0idGV4dC1hbGlnbjpsZWZ0O2ZvbnQtc2l6ZToxMnB4OyI+CiAgICAgICAgICAgICAgICA8ZGl2
PvCflJcgPHN0cm9uZz4ke2ZtdE51bSh1LnVzZWQpfTwvc3Ryb25nPiDZhNuM2YbaqTwvZGl2PgogICAgICAgICAgICAgICAgPGRpdiBzdHlsZT0iY29sb3I6
dmFyKC0tdGV4dC1tdXRlZCk7Ij7wn46rICR7Zm10TnVtKHUuZGlzY190b3RhbF9saW5lcyl9INiu2Lcg2obaqTwvZGl2PgogICAgICAgICAgICAgIDwvZGl2
PgogICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgIGApLmpvaW4oJycpOwogICAgICB9IGNhdGNoIChlKSB7CiAgICAgICAgdG9hc3QoJ9iu2LfYpyDYr9ix
INio2KfYsdqv2LDYp9ix24wg2K/Yp9i02KjZiNix2K86ICcgKyBlLm1lc3NhZ2UsICdlcnInKTsKICAgICAgfQogICAgfQoKICAgIGFzeW5jIGZ1bmN0aW9u
IHF1aWNrU2F2ZVNldHRpbmcoa2V5LCB2YWwpIHsKICAgICAgdHJ5IHsKICAgICAgICBhd2FpdCBhcGlGZXRjaCgnL2FwaS9hZG1pbi9zZXR0aW5ncycsIHsg
bWV0aG9kOiAnUEFUQ0gnLCBib2R5OiBKU09OLnN0cmluZ2lmeSh7IFtrZXldOiB2YWwgfSkgfSk7CiAgICAgICAgdG9hc3QoJ9iq2YbYuNuM2YUg2KjYpyDZ
hdmI2YHZgtuM2Kog2LDYrtuM2LHZhyDYtNivJywgJ29rJyk7CiAgICAgICAgbG9hZERhc2hib2FyZCgpOwogICAgICB9IGNhdGNoIChlKSB7CiAgICAgICAg
dG9hc3QoZS5tZXNzYWdlLCAnZXJyJyk7CiAgICAgIH0KICAgIH0KCiAgICBhc3luYyBmdW5jdGlvbiBxdWlja1NhdmVNYXhMaW5lcygpIHsKICAgICAgY29u
c3QgdiA9IHBhcnNlSW50KGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdxTWF4TGluZXMnKS52YWx1ZSwgMTApOwogICAgICBpZiAoIU51bWJlci5pc0Zpbml0
ZSh2KSB8fCB2IDwgMSkgeyB0b2FzdCgn2LnYr9ivINmF2LnYqtio2LEg2KjYstix2q/igIzYqtixINin2LIg2LXZgdixINmI2KfYsdivINqp2YbbjNivJywg
J3dhcm4nKTsgcmV0dXJuOyB9CiAgICAgIGF3YWl0IHF1aWNrU2F2ZVNldHRpbmcoJ2RlZmF1bHRfZGlzY291bnRfbWF4X2xpbmVzJywgdik7CiAgICB9Cgog
ICAgLyogPT09PT09PT09PT09IFVTRVJTID09PT09PT09PT09PSAqLwogICAgYXN5bmMgZnVuY3Rpb24gbG9hZFVzZXJzKCkgewogICAgICB0cnkgewogICAg
ICAgIGNvbnN0IHJlcyA9IGF3YWl0IGFwaUZldGNoKCcvYXBpL2FkbWluL3VzZXJzJyk7CiAgICAgICAgc3RhdGUudXNlcnMgPSByZXMudXNlcnMgfHwgW107
CiAgICAgICAgdXBkYXRlUGVuZGluZ0JhZGdlcyhyZXMucGVuZGluZ19jb3VudCB8fCAwKTsKCiAgICAgICAgY29uc3Qgcm9sZVNlbCA9IGRvY3VtZW50Lmdl
dEVsZW1lbnRCeUlkKCdyb2xlRmlsdGVyJyk7CiAgICAgICAgY29uc3QgcHJldlJvbGUgPSByb2xlU2VsLnZhbHVlOwogICAgICAgIGNvbnN0IHJvbGVzID0g
QXJyYXkuZnJvbShuZXcgU2V0KHN0YXRlLnVzZXJzLm1hcCh1ID0+ICh1LnJvbGVfbGFiZWwgfHwgJycpLnRyaW0oKSkuZmlsdGVyKEJvb2xlYW4pKSk7CiAg
ICAgICAgcm9sZVNlbC5pbm5lckhUTUwgPSAnPG9wdGlvbiB2YWx1ZT0iYWxsIj7Zh9mF2Ycg2YbZgti04oCM2YfYpzwvb3B0aW9uPicgKyByb2xlcy5tYXAo
ciA9PiBgPG9wdGlvbiB2YWx1ZT0iJHtlc2Mocil9Ij4ke2VzYyhyKX08L29wdGlvbj5gKS5qb2luKCcnKTsKICAgICAgICBpZiAocm9sZXMuaW5jbHVkZXMo
cHJldlJvbGUpKSByb2xlU2VsLnZhbHVlID0gcHJldlJvbGU7CgogICAgICAgIGFwcGx5VXNlckZpbHRlcnMoKTsKICAgICAgfSBjYXRjaCAoZSkgewogICAg
ICAgIHRvYXN0KCfYrti32Kcg2K/YsSDYr9ix24zYp9mB2Kog2qnYp9ix2KjYsdin2YY6ICcgKyBlLm1lc3NhZ2UsICdlcnInKTsKICAgICAgfQogICAgfQoK
ICAgIGZ1bmN0aW9uIHNldFVzZXJGaWx0ZXIoZikgewogICAgICBzdGF0ZS5maWx0ZXIgPSBmOwogICAgICBzdGF0ZS5wYWdlID0gMTsKICAgICAgZG9jdW1l
bnQucXVlcnlTZWxlY3RvckFsbCgnI3VzZXJGaWx0ZXJQaWxscyAucGlsbCcpLmZvckVhY2gocCA9PiBwLmNsYXNzTGlzdC50b2dnbGUoJ2FjdGl2ZScsIHAu
Z2V0QXR0cmlidXRlKCdkYXRhLWZpbHRlcicpID09PSBmKSk7CiAgICAgIGFwcGx5VXNlckZpbHRlcnMoKTsKICAgIH0KCiAgICBmdW5jdGlvbiBvblVzZXJG
aWx0ZXJDaGFuZ2UoKSB7CiAgICAgIHN0YXRlLnBhZ2UgPSAxOwogICAgICBhcHBseVVzZXJGaWx0ZXJzKCk7CiAgICB9CgogICAgZnVuY3Rpb24gYXBwbHlV
c2VyRmlsdGVycygpIHsKICAgICAgY29uc3QgcSA9IChkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgndXNlclNlYXJjaCcpLnZhbHVlIHx8ICcnKS50cmltKCku
dG9Mb3dlckNhc2UoKTsKICAgICAgY29uc3Qgcm9sZSA9IGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdyb2xlRmlsdGVyJykudmFsdWU7CiAgICAgIGNvbnN0
IHNvcnQgPSBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgndXNlclNvcnQnKS52YWx1ZTsKCiAgICAgIGxldCBsaXN0ID0gc3RhdGUudXNlcnMuZmlsdGVyKHUg
PT4gewogICAgICAgIGlmIChzdGF0ZS5maWx0ZXIgPT09ICdhY3RpdmUnICYmICghdS5hdXRob3JpemVkIHx8IHUuYmxvY2tlZCB8fCB1LmlzX2V4cGlyZWQp
KSByZXR1cm4gZmFsc2U7CiAgICAgICAgaWYgKHN0YXRlLmZpbHRlciA9PT0gJ2Jsb2NrZWQnICYmICF1LmJsb2NrZWQpIHJldHVybiBmYWxzZTsKICAgICAg
ICBpZiAoc3RhdGUuZmlsdGVyID09PSAndW5hdXRob3JpemVkJyAmJiAodS5hdXRob3JpemVkIHx8IHUuYmxvY2tlZCB8fCB1LmlzX2FkbWluKSkgcmV0dXJu
IGZhbHNlOwogICAgICAgIGlmIChzdGF0ZS5maWx0ZXIgPT09ICdleHBpcmVkJyAmJiAhdS5pc19leHBpcmVkKSByZXR1cm4gZmFsc2U7CiAgICAgICAgaWYg
KHN0YXRlLmZpbHRlciA9PT0gJ2Rpc2Nfb24nICYmICF1LmVmZmVjdGl2ZV9wZXJtcy5jYW5fZGlzY291bnRfY2hlY2spIHJldHVybiBmYWxzZTsKICAgICAg
ICBpZiAoc3RhdGUuZmlsdGVyID09PSAnZGlzY19vZmYnICYmIHUuZWZmZWN0aXZlX3Blcm1zLmNhbl9kaXNjb3VudF9jaGVjaykgcmV0dXJuIGZhbHNlOwog
ICAgICAgIGlmIChzdGF0ZS5maWx0ZXIgPT09ICdjcmVhdG9ycycgJiYgIXUuaXNfY3JlYXRvcikgcmV0dXJuIGZhbHNlOwogICAgICAgIGlmIChzdGF0ZS5m
aWx0ZXIgPT09ICdhZG1pbnMnICYmICF1LmlzX2FkbWluKSByZXR1cm4gZmFsc2U7CiAgICAgICAgaWYgKHJvbGUgIT09ICdhbGwnICYmICh1LnJvbGVfbGFi
ZWwgfHwgJycpICE9PSByb2xlKSByZXR1cm4gZmFsc2U7CiAgICAgICAgaWYgKHEpIHsKICAgICAgICAgIGNvbnN0IGhheSA9IGAke3UudXNlcl9pZH0gJHt1
Lm5hbWUgfHwgJyd9ICR7dS51c2VybmFtZSB8fCAnJ30gJHt1LnJvbGVfbGFiZWwgfHwgJyd9ICR7dS5ub3RlIHx8ICcnfWAudG9Mb3dlckNhc2UoKTsKICAg
ICAgICAgIGlmICghaGF5LmluY2x1ZGVzKHEpKSByZXR1cm4gZmFsc2U7CiAgICAgICAgfQogICAgICAgIHJldHVybiB0cnVlOwogICAgICB9KTsKCiAgICAg
IGxpc3Quc29ydCgoYSwgYikgPT4gewogICAgICAgIGlmIChzb3J0ID09PSAndXNlZF9kZXNjJykgcmV0dXJuIChiLnVzZWQgfHwgMCkgLSAoYS51c2VkIHx8
IDApOwogICAgICAgIGlmIChzb3J0ID09PSAnZGlzY19saW5lc19kZXNjJykgcmV0dXJuIChiLnVzYWdlLnRvdGFsX2xpbmVzIHx8IDApIC0gKGEudXNhZ2Uu
dG90YWxfbGluZXMgfHwgMCk7CiAgICAgICAgaWYgKHNvcnQgPT09ICdkaXNjX3RvZGF5X2Rlc2MnKSByZXR1cm4gKGIudXNhZ2UudG9kYXlfbGluZXMgfHwg
MCkgLSAoYS51c2FnZS50b2RheV9saW5lcyB8fCAwKTsKICAgICAgICBpZiAoc29ydCA9PT0gJ2lzb2xhdGVkX2Rlc2MnKSByZXR1cm4gKGIuaXNvbGF0ZWRf
Y291bnQgfHwgMCkgLSAoYS5pc29sYXRlZF9jb3VudCB8fCAwKTsKICAgICAgICBpZiAoc29ydCA9PT0gJ2lkX2FzYycpIHJldHVybiAoYS51c2VyX2lkIHx8
IDApIC0gKGIudXNlcl9pZCB8fCAwKTsKICAgICAgICByZXR1cm4gU3RyaW5nKGIubGFzdF9zZWVuIHx8ICcnKS5sb2NhbGVDb21wYXJlKFN0cmluZyhhLmxh
c3Rfc2VlbiB8fCAnJykpOwogICAgICB9KTsKCiAgICAgIHN0YXRlLmZpbHRlcmVkVXNlcnMgPSBsaXN0OwogICAgICByZW5kZXJVc2VycygpOwogICAgfQoK
ICAgIGZ1bmN0aW9uIHN0YXR1c0JhZGdlSHRtbCh1KSB7CiAgICAgIGlmICh1LmlzX2FkbWluKSByZXR1cm4gJzxzcGFuIGNsYXNzPSJiYWRnZSBiLXByaW1h
cnkiPvCfkZEg2YXYr9uM2LE8L3NwYW4+JzsKICAgICAgaWYgKHUuYmxvY2tlZCkgcmV0dXJuICc8c3BhbiBjbGFzcz0iYmFkZ2UgYi1kYW5nZXIiPvCfmqsg
2YXYs9iv2YjYrzwvc3Bhbj4nOwogICAgICBpZiAodS5pc19leHBpcmVkKSByZXR1cm4gJzxzcGFuIGNsYXNzPSJiYWRnZSBiLXdhcm5pbmciPuKMmyDZhdmG
2YLYttuMPC9zcGFuPic7CiAgICAgIGlmICh1LmF1dGhvcml6ZWQpIHJldHVybiAnPHNwYW4gY2xhc3M9ImJhZGdlIGItc3VjY2VzcyI+4pyFINmB2LnYp9mE
PC9zcGFuPic7CiAgICAgIHJldHVybiAnPHNwYW4gY2xhc3M9ImJhZGdlIGItbXV0ZWQiPuKPsyDYqNiv2YjZhiDZhdis2YjYsjwvc3Bhbj4nOwogICAgfQoK
ICAgIGZ1bmN0aW9uIHJlbmRlclVzZXJzKCkgewogICAgICBjb25zdCB0b3RhbCA9IHN0YXRlLmZpbHRlcmVkVXNlcnMubGVuZ3RoOwogICAgICBjb25zdCB0
b3RhbFBhZ2VzID0gTWF0aC5tYXgoMSwgTWF0aC5jZWlsKHRvdGFsIC8gc3RhdGUucGVyUGFnZSkpOwogICAgICBzdGF0ZS5wYWdlID0gTWF0aC5taW4oc3Rh
dGUucGFnZSwgdG90YWxQYWdlcyk7CiAgICAgIGNvbnN0IHN0YXJ0ID0gKHN0YXRlLnBhZ2UgLSAxKSAqIHN0YXRlLnBlclBhZ2U7CiAgICAgIGNvbnN0IHBh
Z2VJdGVtcyA9IHN0YXRlLmZpbHRlcmVkVXNlcnMuc2xpY2Uoc3RhcnQsIHN0YXJ0ICsgc3RhdGUucGVyUGFnZSk7CgogICAgICBkb2N1bWVudC5nZXRFbGVt
ZW50QnlJZCgndXNlcnNDb3VudEluZm8nKS50ZXh0Q29udGVudCA9IGDZhtmF2KfbjNi0ICR7Zm10TnVtKHBhZ2VJdGVtcy5sZW5ndGgpfSDYp9iyICR7Zm10
TnVtKHRvdGFsKX0g2qnYp9ix2KjYsSAo2qnZhDogJHtmbXROdW0oc3RhdGUudXNlcnMubGVuZ3RoKX0pYDsKICAgICAgdXBkYXRlQnVsa0JhcigpOwoKICAg
ICAgY29uc3QgdGJvZHkgPSBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgndXNlcnNUYm9keScpOwogICAgICBjb25zdCBjYXJkcyA9IGRvY3VtZW50LmdldEVs
ZW1lbnRCeUlkKCd1c2Vyc0NhcmRzJyk7CgogICAgICBpZiAoIXBhZ2VJdGVtcy5sZW5ndGgpIHsKICAgICAgICB0Ym9keS5pbm5lckhUTUwgPSAnPHRyPjx0
ZCBjb2xzcGFuPSI4Ij48ZGl2IGNsYXNzPSJlbXB0eSI+2qnYp9ix2KjYsduMINio2Kcg2KfbjNmGINmB24zZhNiq2LEg24zYp9mB2Kog2YbYtNivLjwvZGl2
PjwvdGQ+PC90cj4nOwogICAgICAgIGNhcmRzLmlubmVySFRNTCA9ICc8ZGl2IGNsYXNzPSJjYXJkIGVtcHR5Ij7aqdin2LHYqNix24wg2KjYpyDYp9uM2YYg
2YHbjNmE2KrYsSDbjNin2YHYqiDZhti02K8uPC9kaXY+JzsKICAgICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgndXNlcnNQYWdpbmF0aW9uJykuaW5u
ZXJIVE1MID0gJyc7CiAgICAgICAgcmV0dXJuOwogICAgICB9CgogICAgICB0Ym9keS5pbm5lckhUTUwgPSBwYWdlSXRlbXMubWFwKHUgPT4gewogICAgICAg
IGNvbnN0IGNoZWNrZWQgPSBzdGF0ZS5zZWxlY3RlZC5oYXModS51c2VyX2lkKSA/ICdjaGVja2VkJyA6ICcnOwogICAgICAgIGNvbnN0IHFMaW0gPSB1Lmlz
X2FkbWluIHx8IHUubGltaXQgPCAwID8gJ+KZvicgOiBmbXROdW0odS5saW1pdCk7CiAgICAgICAgY29uc3QgZE1heCA9IHUuaXNfYWRtaW4gfHwgdS5kaXNj
b3VudF9lZmZlY3RpdmUubWF4X2xpbmVzIDwgMCA/ICfimb4nIDogZm10TnVtKHUuZGlzY291bnRfZWZmZWN0aXZlLm1heF9saW5lcykgKyAnINiu2LcnOwog
ICAgICAgIGNvbnN0IGRpc2NCYWRnZSA9IHUuZWZmZWN0aXZlX3Blcm1zLmNhbl9kaXNjb3VudF9jaGVjawogICAgICAgICAgPyBgPHNwYW4gY2xhc3M9ImJh
ZGdlIGItc3VjY2VzcyI+2YHYudin2YQgKCR7ZE1heH0pPC9zcGFuPmAKICAgICAgICAgIDogYDxzcGFuIGNsYXNzPSJiYWRnZSBiLWRhbmdlciI+2LrbjNix
2YHYudin2YQ8L3NwYW4+YDsKICAgICAgICBjb25zdCBleHBUZXh0ID0gdS5leHBpcmVzX2F0ID8gYDxzcGFuIGNsYXNzPSJtb25vIiBzdHlsZT0iZm9udC1z
aXplOjExLjVweDtjb2xvcjoke3UuaXNfZXhwaXJlZCA/ICd2YXIoLS1kYW5nZXIpJyA6ICd2YXIoLS10ZXh0LW11dGVkKSd9Ij4ke2VzYyh1LmV4cGlyZXNf
YXQpfTwvc3Bhbj5gIDogJzxzcGFuIGNsYXNzPSJiYWRnZSBiLW11dGVkIj7Yr9in2KbZhduMPC9zcGFuPic7CiAgICAgICAgY29uc3QgdG9nZ2xlRGlzY0J0
biA9IHUuaXNfYWRtaW4gPyAnJyA6ICgKICAgICAgICAgIHUuZWZmZWN0aXZlX3Blcm1zLmNhbl9kaXNjb3VudF9jaGVjawogICAgICAgICAgICA/IGA8YnV0
dG9uIGNsYXNzPSJidG4gYnRuLXdhcm5pbmcgYnRuLXhzIiBvbmNsaWNrPSJxdWlja1RvZ2dsZVVzZXJEaXNjKCR7dS51c2VyX2lkfSwgZmFsc2UpIiB0aXRs
ZT0i2YLYt9i5INqG2qnYsSDYqtiu2YHbjNmBIj7wn5SSINqG2qnYsTwvYnV0dG9uPmAKICAgICAgICAgICAgOiBgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi1z
dWNjZXNzIGJ0bi14cyIgb25jbGljaz0icXVpY2tUb2dnbGVVc2VyRGlzYygke3UudXNlcl9pZH0sIHRydWUpIiB0aXRsZT0i2YHYudin2YTigIzYs9in2LLb
jCDahtqp2LEg2KrYrtmB24zZgSI+8J+OqyDahtqp2LE8L2J1dHRvbj5gCiAgICAgICAgKTsKICAgICAgICBjb25zdCBibGtCdG4gPSB1LmlzX2FkbWluID8g
JycgOiAoCiAgICAgICAgICB1LmJsb2NrZWQKICAgICAgICAgICAgPyBgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi1zdWNjZXNzIGJ0bi14cyIgb25jbGljaz0i
cXVpY2tUb2dnbGVCbG9jaygke3UudXNlcl9pZH0sIGZhbHNlKSI+2LHZgdi5INio2YTYp9qpPC9idXR0b24+YAogICAgICAgICAgICA6IGA8YnV0dG9uIGNs
YXNzPSJidG4gYnRuLWRhbmdlciBidG4teHMiIG9uY2xpY2s9InF1aWNrVG9nZ2xlQmxvY2soJHt1LnVzZXJfaWR9LCB0cnVlKSI+2KjZhNin2qk8L2J1dHRv
bj5gCiAgICAgICAgKTsKICAgICAgICByZXR1cm4gYAogICAgICAgICAgPHRyPgogICAgICAgICAgICA8dGQ+JHt1LmlzX2FkbWluID8gJycgOiBgPGlucHV0
IHR5cGU9ImNoZWNrYm94IiBjbGFzcz0iY2hrIiAke2NoZWNrZWR9IG9uY2hhbmdlPSJ0b2dnbGVTZWxlY3RVc2VyKCR7dS51c2VyX2lkfSwgdGhpcy5jaGVj
a2VkKSIgLz5gfTwvdGQ+CiAgICAgICAgICAgIDx0ZD4KICAgICAgICAgICAgICA8ZGl2IHN0eWxlPSJmb250LXdlaWdodDo3MDA7Ij4ke2VzYyh1Lm5hbWUp
fTwvZGl2PgogICAgICAgICAgICAgIDxkaXYgc3R5bGU9ImZvbnQtc2l6ZToxMS41cHg7Y29sb3I6dmFyKC0tdGV4dC1tdXRlZCk7Ij4KICAgICAgICAgICAg
ICAgIDxzcGFuIGNsYXNzPSJtb25vIj4ke3UudXNlcl9pZH08L3NwYW4+CiAgICAgICAgICAgICAgICAke3UudXNlcm5hbWUgPyBgIMK3IDxzcGFuIGNsYXNz
PSJtb25vIj5AJHtlc2ModS51c2VybmFtZSl9PC9zcGFuPmAgOiAnJ30KICAgICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgICAgICAke3Uubm90ZSA/IGA8
ZGl2IHN0eWxlPSJmb250LXNpemU6MTFweDtjb2xvcjp2YXIoLS1pbmZvKTttYXgtd2lkdGg6MjEwcHg7d2hpdGUtc3BhY2U6bm93cmFwO292ZXJmbG93Omhp
ZGRlbjt0ZXh0LW92ZXJmbG93OmVsbGlwc2lzOyI+8J+TnSAke2VzYyh1Lm5vdGUpfTwvZGl2PmAgOiAnJ30KICAgICAgICAgICAgPC90ZD4KICAgICAgICAg
ICAgPHRkPgogICAgICAgICAgICAgIDxkaXYgc3R5bGU9ImRpc3BsYXk6ZmxleDtnYXA6NHB4O2ZsZXgtd3JhcDp3cmFwOyI+CiAgICAgICAgICAgICAgICAk
e3N0YXR1c0JhZGdlSHRtbCh1KX0KICAgICAgICAgICAgICAgICR7dS5yb2xlX2xhYmVsID8gYDxzcGFuIGNsYXNzPSJiYWRnZSBiLWluZm8iPiR7ZXNjKHUu
cm9sZV9sYWJlbCl9PC9zcGFuPmAgOiAnJ30KICAgICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgICAgICA8ZGl2IHN0eWxlPSJmb250LXNpemU6MTAuNXB4
O2NvbG9yOnZhcigtLXRleHQtbXV0ZWQpO21hcmdpbi10b3A6M3B4OyIgY2xhc3M9Im1vbm8iPiR7ZXNjKHUubGFzdF9zZWVuIHx8ICctJyl9PC9kaXY+CiAg
ICAgICAgICAgIDwvdGQ+CiAgICAgICAgICAgIDx0ZD48c3Ryb25nPiR7Zm10TnVtKHUudXNlZCl9PC9zdHJvbmc+IC8gJHtxTGltfTxkaXYgc3R5bGU9ImZv
bnQtc2l6ZToxMXB4O2NvbG9yOnZhcigtLXRleHQtbXV0ZWQpOyI+2LDYrtuM2LHZh+KAjNi02K/ZhzogJHtmbXROdW0odS5pc29sYXRlZF9jb3VudCl9PC9k
aXY+PC90ZD4KICAgICAgICAgICAgPHRkPiR7ZGlzY0JhZGdlfTwvdGQ+CiAgICAgICAgICAgIDx0ZD48c3Ryb25nPiR7Zm10TnVtKHUudXNhZ2UudG9kYXlf
bGluZXMpfTwvc3Ryb25nPiAvICR7Zm10TnVtKHUudXNhZ2UudG90YWxfbGluZXMpfSDYrti3PGRpdiBzdHlsZT0iZm9udC1zaXplOjExcHg7Y29sb3I6dmFy
KC0tdGV4dC1tdXRlZCk7Ij4ke2ZtdE51bSh1LnVzYWdlLnRvdGFsX3J1bnMpfSDYp9is2LHYpzwvZGl2PjwvdGQ+CiAgICAgICAgICAgIDx0ZD4ke2V4cFRl
eHR9PC90ZD4KICAgICAgICAgICAgPHRkPgogICAgICAgICAgICAgIDxkaXYgc3R5bGU9ImRpc3BsYXk6ZmxleDtnYXA6NXB4O2ZsZXgtd3JhcDp3cmFwOyI+
CiAgICAgICAgICAgICAgICA8YnV0dG9uIGNsYXNzPSJidG4gYnRuLXByaW1hcnkgYnRuLXhzIiBvbmNsaWNrPSJvcGVuVXNlckRyYXdlcigke3UudXNlcl9p
ZH0pIj7Zhdiv24zYsduM2Ko8L2J1dHRvbj4KICAgICAgICAgICAgICAgICR7dG9nZ2xlRGlzY0J0bn0KICAgICAgICAgICAgICAgICR7YmxrQnRufQogICAg
ICAgICAgICAgIDwvZGl2PgogICAgICAgICAgICA8L3RkPgogICAgICAgICAgPC90cj4KICAgICAgICBgOwogICAgICB9KS5qb2luKCcnKTsKCiAgICAgIGNh
cmRzLmlubmVySFRNTCA9IHBhZ2VJdGVtcy5tYXAodSA9PiB7CiAgICAgICAgY29uc3QgY2hlY2tlZCA9IHN0YXRlLnNlbGVjdGVkLmhhcyh1LnVzZXJfaWQp
ID8gJ2NoZWNrZWQnIDogJyc7CiAgICAgICAgY29uc3QgcUxpbSA9IHUuaXNfYWRtaW4gfHwgdS5saW1pdCA8IDAgPyAn4pm+JyA6IGZtdE51bSh1LmxpbWl0
KTsKICAgICAgICBjb25zdCBkTWF4ID0gdS5pc19hZG1pbiB8fCB1LmRpc2NvdW50X2VmZmVjdGl2ZS5tYXhfbGluZXMgPCAwID8gJ+KZvicgOiBmbXROdW0o
dS5kaXNjb3VudF9lZmZlY3RpdmUubWF4X2xpbmVzKTsKICAgICAgICByZXR1cm4gYAogICAgICAgICAgPGRpdiBjbGFzcz0idS1jYXJkIj4KICAgICAgICAg
ICAgPGRpdiBjbGFzcz0idS1jYXJkLXRvcCI+CiAgICAgICAgICAgICAgPGRpdiBzdHlsZT0iZGlzcGxheTpmbGV4O2dhcDo5cHg7YWxpZ24taXRlbXM6Zmxl
eC1zdGFydDttaW4td2lkdGg6MDsiPgogICAgICAgICAgICAgICAgJHt1LmlzX2FkbWluID8gJycgOiBgPGlucHV0IHR5cGU9ImNoZWNrYm94IiBjbGFzcz0i
Y2hrIiBzdHlsZT0ibWFyZ2luLXRvcDozcHg7IiAke2NoZWNrZWR9IG9uY2hhbmdlPSJ0b2dnbGVTZWxlY3RVc2VyKCR7dS51c2VyX2lkfSwgdGhpcy5jaGVj
a2VkKSIgLz5gfQogICAgICAgICAgICAgICAgPGRpdiBzdHlsZT0ibWluLXdpZHRoOjA7Ij4KICAgICAgICAgICAgICAgICAgPGRpdiBzdHlsZT0iZm9udC13
ZWlnaHQ6ODAwO2ZvbnQtc2l6ZToxNHB4OyI+JHtlc2ModS5uYW1lKX08L2Rpdj4KICAgICAgICAgICAgICAgICAgPGRpdiBzdHlsZT0iZm9udC1zaXplOjEx
LjVweDtjb2xvcjp2YXIoLS10ZXh0LW11dGVkKTsiIGNsYXNzPSJtb25vIj4ke3UudXNlcl9pZH0ke3UudXNlcm5hbWUgPyAnIMK3IEAnICsgZXNjKHUudXNl
cm5hbWUpIDogJyd9PC9kaXY+CiAgICAgICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgICAgICA8ZGl2IHN0eWxlPSJk
aXNwbGF5OmZsZXg7Z2FwOjRweDtmbGV4LXdyYXA6d3JhcDtqdXN0aWZ5LWNvbnRlbnQ6ZmxleC1lbmQ7Ij4KICAgICAgICAgICAgICAgICR7c3RhdHVzQmFk
Z2VIdG1sKHUpfQogICAgICAgICAgICAgICAgJHt1LnJvbGVfbGFiZWwgPyBgPHNwYW4gY2xhc3M9ImJhZGdlIGItaW5mbyI+JHtlc2ModS5yb2xlX2xhYmVs
KX08L3NwYW4+YCA6ICcnfQogICAgICAgICAgICAgIDwvZGl2PgogICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgICAgJHt1Lm5vdGUgPyBgPGRpdiBzdHls
ZT0iZm9udC1zaXplOjExLjVweDtjb2xvcjp2YXIoLS1pbmZvKTttYXJnaW4tdG9wOjZweDsiPvCfk50gJHtlc2ModS5ub3RlKX08L2Rpdj5gIDogJyd9CiAg
ICAgICAgICAgIDxkaXYgY2xhc3M9InUtY2FyZC1tZXRhIj4KICAgICAgICAgICAgICA8ZGl2IGNsYXNzPSJ1LXN0YXQiPjxzcGFuPtiz2YfZhduM2Ycg2YTb
jNmG2qk8L3NwYW4+PHN0cm9uZz4ke2ZtdE51bSh1LnVzZWQpfSAvICR7cUxpbX08L3N0cm9uZz48L2Rpdj4KICAgICAgICAgICAgICA8ZGl2IGNsYXNzPSJ1
LXN0YXQiPjxzcGFuPtqG2qnYsSDYqtiu2YHbjNmBPC9zcGFuPjxzdHJvbmcgc3R5bGU9ImNvbG9yOiR7dS5lZmZlY3RpdmVfcGVybXMuY2FuX2Rpc2NvdW50
X2NoZWNrID8gJ3ZhcigtLXN1Y2Nlc3MpJyA6ICd2YXIoLS1kYW5nZXIpJ30iPiR7dS5lZmZlY3RpdmVfcGVybXMuY2FuX2Rpc2NvdW50X2NoZWNrID8gJ9mB
2LnYp9mEICgnICsgZE1heCArICcpJyA6ICfYrtin2YXZiNi0J308L3N0cm9uZz48L2Rpdj4KICAgICAgICAgICAgICA8ZGl2IGNsYXNzPSJ1LXN0YXQiPjxz
cGFuPtqG2qkg2KfZhdix2YjYsiAvINqp2YQ8L3NwYW4+PHN0cm9uZz4ke2ZtdE51bSh1LnVzYWdlLnRvZGF5X2xpbmVzKX0gLyAke2ZtdE51bSh1LnVzYWdl
LnRvdGFsX2xpbmVzKX08L3N0cm9uZz48L2Rpdj4KICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICAgIDxkaXYgY2xhc3M9InUtY2FyZC1mb290Ij4KICAg
ICAgICAgICAgICAke3UuaXNfYWRtaW4gPyAnJyA6ICh1LmVmZmVjdGl2ZV9wZXJtcy5jYW5fZGlzY291bnRfY2hlY2sKICAgICAgICAgICAgICAgID8gYDxi
dXR0b24gY2xhc3M9ImJ0biBidG4td2FybmluZyBidG4teHMiIG9uY2xpY2s9InF1aWNrVG9nZ2xlVXNlckRpc2MoJHt1LnVzZXJfaWR9LCBmYWxzZSkiPtmC
2LfYuSDahtqp2LE8L2J1dHRvbj5gCiAgICAgICAgICAgICAgICA6IGA8YnV0dG9uIGNsYXNzPSJidG4gYnRuLXN1Y2Nlc3MgYnRuLXhzIiBvbmNsaWNrPSJx
dWlja1RvZ2dsZVVzZXJEaXNjKCR7dS51c2VyX2lkfSwgdHJ1ZSkiPtmB2LnYp9mEINqG2qnYsTwvYnV0dG9uPmApfQogICAgICAgICAgICAgICR7dS5pc19h
ZG1pbiA/ICcnIDogKHUuYmxvY2tlZAogICAgICAgICAgICAgICAgPyBgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi1zdWNjZXNzIGJ0bi14cyIgb25jbGljaz0i
cXVpY2tUb2dnbGVCbG9jaygke3UudXNlcl9pZH0sIGZhbHNlKSI+2KLZhtio2YTYp9qpPC9idXR0b24+YAogICAgICAgICAgICAgICAgOiBgPGJ1dHRvbiBj
bGFzcz0iYnRuIGJ0bi1kYW5nZXIgYnRuLXhzIiBvbmNsaWNrPSJxdWlja1RvZ2dsZUJsb2NrKCR7dS51c2VyX2lkfSwgdHJ1ZSkiPtio2YTYp9qpPC9idXR0
b24+YCl9CiAgICAgICAgICAgICAgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi1wcmltYXJ5IGJ0bi14cyIgb25jbGljaz0ib3BlblVzZXJEcmF3ZXIoJHt1LnVz
ZXJfaWR9KSI+4pqZ77iPINmF2K/bjNix24zYqiDaqdin2YXZhDwvYnV0dG9uPgogICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgIDwvZGl2PgogICAgICAg
IGA7CiAgICAgIH0pLmpvaW4oJycpOwoKICAgICAgZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ3VzZXJzUGFnaW5hdGlvbicpLmlubmVySFRNTCA9IHRvdGFs
UGFnZXMgPD0gMSA/ICcnIDogYAogICAgICAgIDxidXR0b24gY2xhc3M9ImJ0biBidG4tZ2hvc3QgYnRuLXNtIiAke3N0YXRlLnBhZ2UgPD0gMSA/ICdkaXNh
YmxlZCcgOiAnJ30gb25jbGljaz0iZ29QYWdlKCR7c3RhdGUucGFnZSAtIDF9KSI+2LXZgdit2Ycg2YLYqNmEPC9idXR0b24+CiAgICAgICAgPHNwYW4gc3R5
bGU9ImZvbnQtc2l6ZToxMi41cHg7Y29sb3I6dmFyKC0tdGV4dC1tdXRlZCk7Ij7YtdmB2K3ZhyAke2ZtdE51bShzdGF0ZS5wYWdlKX0g2KfYsiAke2ZtdE51
bSh0b3RhbFBhZ2VzKX08L3NwYW4+CiAgICAgICAgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi1naG9zdCBidG4tc20iICR7c3RhdGUucGFnZSA+PSB0b3RhbFBh
Z2VzID8gJ2Rpc2FibGVkJyA6ICcnfSBvbmNsaWNrPSJnb1BhZ2UoJHtzdGF0ZS5wYWdlICsgMX0pIj7YtdmB2K3ZhyDYqNi52K88L2J1dHRvbj4KICAgICAg
YDsKICAgIH0KCiAgICBmdW5jdGlvbiBnb1BhZ2UocCkgeyBzdGF0ZS5wYWdlID0gcDsgcmVuZGVyVXNlcnMoKTsgd2luZG93LnNjcm9sbFRvKHsgdG9wOiAw
LCBiZWhhdmlvcjogJ3Ntb290aCcgfSk7IH0KCiAgICBmdW5jdGlvbiB0b2dnbGVTZWxlY3RVc2VyKHVpZCwgY2hlY2tlZCkgewogICAgICBpZiAoY2hlY2tl
ZCkgc3RhdGUuc2VsZWN0ZWQuYWRkKHVpZCk7CiAgICAgIGVsc2Ugc3RhdGUuc2VsZWN0ZWQuZGVsZXRlKHVpZCk7CiAgICAgIHVwZGF0ZUJ1bGtCYXIoKTsK
ICAgIH0KCiAgICBmdW5jdGlvbiB0b2dnbGVTZWxlY3RQYWdlKGNoZWNrZWQpIHsKICAgICAgY29uc3Qgc3RhcnQgPSAoc3RhdGUucGFnZSAtIDEpICogc3Rh
dGUucGVyUGFnZTsKICAgICAgc3RhdGUuZmlsdGVyZWRVc2Vycy5zbGljZShzdGFydCwgc3RhcnQgKyBzdGF0ZS5wZXJQYWdlKS5mb3JFYWNoKHUgPT4gewog
ICAgICAgIGlmICh1LmlzX2FkbWluKSByZXR1cm47CiAgICAgICAgaWYgKGNoZWNrZWQpIHN0YXRlLnNlbGVjdGVkLmFkZCh1LnVzZXJfaWQpOwogICAgICAg
IGVsc2Ugc3RhdGUuc2VsZWN0ZWQuZGVsZXRlKHUudXNlcl9pZCk7CiAgICAgIH0pOwogICAgICByZW5kZXJVc2VycygpOwogICAgfQoKICAgIGZ1bmN0aW9u
IGNsZWFyU2VsZWN0aW9uKCkgewogICAgICBzdGF0ZS5zZWxlY3RlZC5jbGVhcigpOwogICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnc2VsZWN0QWxs
Q2hrJykuY2hlY2tlZCA9IGZhbHNlOwogICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnc2VsZWN0QWxsTW9iaWxlJykuY2hlY2tlZCA9IGZhbHNlOwog
ICAgICByZW5kZXJVc2VycygpOwogICAgfQoKICAgIGZ1bmN0aW9uIHVwZGF0ZUJ1bGtCYXIoKSB7CiAgICAgIGNvbnN0IGJhciA9IGRvY3VtZW50LmdldEVs
ZW1lbnRCeUlkKCdidWxrQmFyJyk7CiAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdidWxrQ291bnQnKS50ZXh0Q29udGVudCA9IGZtdE51bShzdGF0
ZS5zZWxlY3RlZC5zaXplKTsKICAgICAgYmFyLmNsYXNzTGlzdC50b2dnbGUoJ2hpZGRlbicsIHN0YXRlLnNlbGVjdGVkLnNpemUgPT09IDApOwogICAgfQoK
ICAgIGFzeW5jIGZ1bmN0aW9uIHJ1bkJ1bGtBY3Rpb24oYWN0aW9uLCB2YWx1ZSA9IG51bGwpIHsKICAgICAgY29uc3QgdXNlcl9pZHMgPSBBcnJheS5mcm9t
KHN0YXRlLnNlbGVjdGVkKTsKICAgICAgaWYgKCF1c2VyX2lkcy5sZW5ndGgpIHJldHVybjsKICAgICAgdHJ5IHsKICAgICAgICBjb25zdCByZXMgPSBhd2Fp
dCBhcGlGZXRjaCgnL2FwaS9hZG1pbi91c2Vycy9idWxrJywgewogICAgICAgICAgbWV0aG9kOiAnUE9TVCcsCiAgICAgICAgICBib2R5OiBKU09OLnN0cmlu
Z2lmeSh7IHVzZXJfaWRzLCBhY3Rpb24sIHZhbHVlIH0pLAogICAgICAgIH0pOwogICAgICAgIHRvYXN0KGDYudmF2YTbjNin2Kog2LHZiNuMICR7Zm10TnVt
KHJlcy5hZmZlY3RlZCl9INqp2KfYsdio2LEg2KfZhtis2KfZhSDYtNivYCwgJ29rJyk7CiAgICAgICAgY2xlYXJTZWxlY3Rpb24oKTsKICAgICAgICBsb2Fk
VXNlcnMoKTsKICAgICAgfSBjYXRjaCAoZSkgewogICAgICAgIHRvYXN0KGUubWVzc2FnZSwgJ2VycicpOwogICAgICB9CiAgICB9CgogICAgZnVuY3Rpb24g
b3BlbkJ1bGtQcm9tcHQoYWN0aW9uKSB7CiAgICAgIGNvbnN0IHByb21wdHMgPSB7CiAgICAgICAgc2V0X2Rpc2NvdW50X21heDogJ9iz2YLZgSDYrti3INqG
2qnYsSDYqtiu2YHbjNmBINio2LHYp9uMINqp2KfYsdio2LHYp9mGINin2YbYqtiu2KfYqOKAjNi02K/ZhyAo2K7Yp9mE24w92b7bjNi04oCM2YHYsdi22Iwg
LTE92YbYp9mF2K3Yr9mI2K/YjCDZhdir2YTYp9mLIDEwMCk6JywKICAgICAgICBzZXRfcXVvdGE6ICfYs9mH2YXbjNmHINiz2KfYrtiqINmE24zZhtqpINio
2LHYp9uMINqp2KfYsdio2LHYp9mGINin2YbYqtiu2KfYqOKAjNi02K/ZhyAo2K7Yp9mE24w92b7bjNi04oCM2YHYsdi22IwgLTE92YbYp9mF2K3Yr9mI2K/Y
jCAwPdi624zYsdmF2KzYp9iyKTonLAogICAgICAgIHNldF9yb2xlOiAn2LnZhtmI2KfZhiDZhtmC2LQv2KjYsdqG2LPYqCDYrNiv24zYryAo2K7Yp9mE24wg
2KjYsdin24wg2K3YsNmBINmG2YLYtCk6JywKICAgICAgfTsKICAgICAgY29uc3QgdmFsID0gd2luZG93LnByb21wdChwcm9tcHRzW2FjdGlvbl0sICcnKTsK
ICAgICAgaWYgKHZhbCA9PT0gbnVsbCkgcmV0dXJuOwogICAgICBydW5CdWxrQWN0aW9uKGFjdGlvbiwgdmFsLnRyaW0oKSk7CiAgICB9CgogICAgYXN5bmMg
ZnVuY3Rpb24gcXVpY2tUb2dnbGVVc2VyRGlzYyh1aWQsIGFsbG93KSB7CiAgICAgIHRyeSB7CiAgICAgICAgYXdhaXQgYXBpRmV0Y2goJy9hcGkvYWRtaW4v
dXNlcnMvJyArIHVpZCwgewogICAgICAgICAgbWV0aG9kOiAnUEFUQ0gnLAogICAgICAgICAgYm9keTogSlNPTi5zdHJpbmdpZnkoeyBwZXJtczogeyBjYW5f
ZGlzY291bnRfY2hlY2s6IGFsbG93ID8gJzEnIDogJzAnIH0gfSksCiAgICAgICAgfSk7CiAgICAgICAgdG9hc3QoYWxsb3cgPyAn2obaqdixINiq2K7ZgduM
2YEg2qnYp9ix2KjYsSDZgdi52KfZhCDYtNivJyA6ICfahtqp2LEg2KrYrtmB24zZgSDaqdin2LHYqNixINmC2LfYuSDYtNivJywgJ29rJyk7CiAgICAgICAg
bG9hZFVzZXJzKCk7CiAgICAgIH0gY2F0Y2ggKGUpIHsgdG9hc3QoZS5tZXNzYWdlLCAnZXJyJyk7IH0KICAgIH0KCiAgICBhc3luYyBmdW5jdGlvbiBxdWlj
a1RvZ2dsZUJsb2NrKHVpZCwgYmxvY2tlZCkgewogICAgICB0cnkgewogICAgICAgIGF3YWl0IGFwaUZldGNoKCcvYXBpL2FkbWluL3VzZXJzLycgKyB1aWQs
IHsKICAgICAgICAgIG1ldGhvZDogJ1BBVENIJywKICAgICAgICAgIGJvZHk6IEpTT04uc3RyaW5naWZ5KHsgYmxvY2tlZCwgbm90aWZ5OiB0cnVlIH0pLAog
ICAgICAgIH0pOwogICAgICAgIHRvYXN0KGJsb2NrZWQgPyAn2qnYp9ix2KjYsSDZhdiz2K/ZiNivINi02K8nIDogJ9mF2LPYr9mI2K/bjNiqINqp2KfYsdio
2LEg2LHZgdi5INi02K8nLCAnb2snKTsKICAgICAgICBsb2FkVXNlcnMoKTsKICAgICAgfSBjYXRjaCAoZSkgeyB0b2FzdChlLm1lc3NhZ2UsICdlcnInKTsg
fQogICAgfQoKICAgIGFzeW5jIGZ1bmN0aW9uIGV4cG9ydFVzZXJzQ3N2KCkgewogICAgICB0cnkgewogICAgICAgIGNvbnN0IGNzdiA9IGF3YWl0IGFwaUZl
dGNoKCcvYXBpL2FkbWluL3VzZXJzL2V4cG9ydC5jc3YnLCB7IGhlYWRlcnM6IHt9IH0pOwogICAgICAgIGNvbnN0IGJsb2IgPSBuZXcgQmxvYihbY3N2XSwg
eyB0eXBlOiAndGV4dC9jc3Y7Y2hhcnNldD11dGYtODsnIH0pOwogICAgICAgIGNvbnN0IHVybCA9IFVSTC5jcmVhdGVPYmplY3RVUkwoYmxvYik7CiAgICAg
ICAgY29uc3QgYSA9IGRvY3VtZW50LmNyZWF0ZUVsZW1lbnQoJ2EnKTsKICAgICAgICBhLmhyZWYgPSB1cmw7IGEuZG93bmxvYWQgPSAndXNlcnNfZXhwb3J0
LmNzdic7IGEuY2xpY2soKTsKICAgICAgICBzZXRUaW1lb3V0KCgpID0+IFVSTC5yZXZva2VPYmplY3RVUkwodXJsKSwgMTAwMCk7CiAgICAgICAgdG9hc3Qo
J9mB2KfbjNmEIENTViDYr9in2YbZhNmI2K8g2LTYrycsICdvaycpOwogICAgICB9IGNhdGNoIChlKSB7IHRvYXN0KGUubWVzc2FnZSwgJ2VycicpOyB9CiAg
ICB9CgogICAgLyogPT09PT09PT09PT09IFVTRVIgRFJBV0VSID09PT09PT09PT09PSAqLwogICAgYXN5bmMgZnVuY3Rpb24gb3BlblVzZXJEcmF3ZXIodWlk
KSB7CiAgICAgIHRyeSB7CiAgICAgICAgY29uc3QgdSA9IGF3YWl0IGFwaUZldGNoKCcvYXBpL2FkbWluL3VzZXJzLycgKyB1aWQpOwogICAgICAgIHN0YXRl
LmFjdGl2ZVVzZXIgPSB1OwogICAgICAgIHN0YXRlLmFjdGl2ZVBlcm1EcmFmdCA9IE9iamVjdC5hc3NpZ24oe30sIHUucmF3X3Blcm1zIHx8IHt9KTsKICAg
ICAgICBwb3B1bGF0ZVVzZXJEcmF3ZXIodSk7CiAgICAgICAgZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ3VzZXJEcmF3ZXJPdmVybGF5JykuY2xhc3NMaXN0
LnJlbW92ZSgnaGlkZGVuJyk7CiAgICAgICAgdHJ5IHsgaWYgKHRnICYmIHRnLkJhY2tCdXR0b24pIHRnLkJhY2tCdXR0b24uc2hvdygpOyB9IGNhdGNoIChl
KSB7fQogICAgICAgIHN3aXRjaERyYXdlclRhYigncGVybXMnKTsKICAgICAgfSBjYXRjaCAoZSkgewogICAgICAgIHRvYXN0KCfYrti32Kcg2K/YsSDYqNin
2LIg2qnYsdiv2YYg2b7YsdmI2YHYp9uM2YQg2qnYp9ix2KjYsTogJyArIGUubWVzc2FnZSwgJ2VycicpOwogICAgICB9CiAgICB9CgogICAgZnVuY3Rpb24g
Y2xvc2VVc2VyRHJhd2VyKCkgewogICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgndXNlckRyYXdlck92ZXJsYXknKS5jbGFzc0xpc3QuYWRkKCdoaWRk
ZW4nKTsKICAgICAgc3RhdGUuYWN0aXZlVXNlciA9IG51bGw7CiAgICAgIHRyeSB7IGlmICh0ZyAmJiB0Zy5CYWNrQnV0dG9uKSB0Zy5CYWNrQnV0dG9uLmhp
ZGUoKTsgfSBjYXRjaCAoZSkge30KICAgIH0KCiAgICBmdW5jdGlvbiBwb3B1bGF0ZVVzZXJEcmF3ZXIodSkgewogICAgICBkb2N1bWVudC5nZXRFbGVtZW50
QnlJZCgnZHVOYW1lJykudGV4dENvbnRlbnQgPSB1Lm5hbWUgfHwgKCfaqdin2LHYqNixICcgKyB1LnVzZXJfaWQpOwogICAgICBkb2N1bWVudC5nZXRFbGVt
ZW50QnlJZCgnZHVJZCcpLnRleHRDb250ZW50ID0gJ/CfhpQgJyArIHUudXNlcl9pZDsKICAgICAgZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2R1VXNlcm5h
bWUnKS50ZXh0Q29udGVudCA9IHUudXNlcm5hbWUgPyAnQCcgKyB1LnVzZXJuYW1lIDogJyc7CiAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdkdUJh
ZGdlcycpLmlubmVySFRNTCA9IGAKICAgICAgICAke3N0YXR1c0JhZGdlSHRtbCh1KX0KICAgICAgICAke3Uucm9sZV9sYWJlbCA/IGA8c3BhbiBjbGFzcz0i
YmFkZ2UgYi1pbmZvIj4ke2VzYyh1LnJvbGVfbGFiZWwpfTwvc3Bhbj5gIDogJyd9CiAgICAgICAgJHt1LmlzX2NyZWF0b3IgPyAnPHNwYW4gY2xhc3M9ImJh
ZGdlIGItcHJpbWFyeSI+2LPYp9iy2YbYr9mHINmB2LnYp9mEINmE24zZhtqpPC9zcGFuPicgOiAnJ30KICAgICAgYDsKCiAgICAgIGNvbnN0IHFhID0gW107
CiAgICAgIGlmICghdS5pc19hZG1pbikgewogICAgICAgIGlmICghdS5hdXRob3JpemVkICYmICF1LmJsb2NrZWQpIHsKICAgICAgICAgIHFhLnB1c2goYDxi
dXR0b24gY2xhc3M9ImJ0biBidG4tc3VjY2VzcyBidG4tc20iIG9uY2xpY2s9InBhdGNoRHJhd2VyU3RhdHVzKHthdXRob3JpemVkOnRydWUsYmxvY2tlZDpm
YWxzZX0pIj7inIUg2KrYp9uM24zYryDYr9iz2KrYsdiz24w8L2J1dHRvbj5gKTsKICAgICAgICB9IGVsc2UgaWYgKHUuYXV0aG9yaXplZCkgewogICAgICAg
ICAgcWEucHVzaChgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi13YXJuaW5nIGJ0bi1zbSIgb25jbGljaz0icGF0Y2hEcmF3ZXJTdGF0dXMoe2F1dGhvcml6ZWQ6
ZmFsc2V9KSI+2YTYutmIINmF2KzZiNiyPC9idXR0b24+YCk7CiAgICAgICAgfQogICAgICAgIGlmICh1LmJsb2NrZWQpIHsKICAgICAgICAgIHFhLnB1c2go
YDxidXR0b24gY2xhc3M9ImJ0biBidG4tc3VjY2VzcyBidG4tc20iIG9uY2xpY2s9InBhdGNoRHJhd2VyU3RhdHVzKHtibG9ja2VkOmZhbHNlfSkiPuKchSDY
sdmB2Lkg2YXYs9iv2YjYr9uM2Ko8L2J1dHRvbj5gKTsKICAgICAgICB9IGVsc2UgewogICAgICAgICAgcWEucHVzaChgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0
bi1kYW5nZXIgYnRuLXNtIiBvbmNsaWNrPSJwYXRjaERyYXdlclN0YXR1cyh7YmxvY2tlZDp0cnVlfSkiPvCfmqsg2YXYs9iv2YjYryDaqdix2K/ZhjwvYnV0
dG9uPmApOwogICAgICAgIH0KICAgICAgfQogICAgICBxYS5wdXNoKGA8YnV0dG9uIGNsYXNzPSJidG4gYnRuLWdob3N0IGJ0bi1zbSIgb25jbGljaz0iY29w
eVRleHQoJyR7dS51c2VyX2lkfScpIj7wn5OLINqp2b7bjCDYotuM2K/bjDwvYnV0dG9uPmApOwogICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnZHVR
dWlja0FjdGlvbnMnKS5pbm5lckhUTUwgPSBxYS5qb2luKCcnKTsKCiAgICAgIHJlbmRlckRyYXdlclBlcm1zKHUpOwoKICAgICAgY29uc3QgcUxpbUxibCA9
IHUubGltaXQgPCAwID8gJ9mG2KfZhdit2K/ZiNivIOKZvicgOiBmbXROdW0odS5saW1pdCk7CiAgICAgIGNvbnN0IHFSZW1MYmwgPSB1LnJlbWFpbmluZyA8
IDAgPyAn2YbYp9mF2K3Yr9mI2K8g4pm+JyA6IGZtdE51bSh1LnJlbWFpbmluZyk7CiAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdkdVF1b3RhU3Rh
dHMnKS5pbm5lckhUTUwgPSBgCiAgICAgICAgPGRpdiBjbGFzcz0idS1zdGF0Ij48c3Bhbj7Zhdi12LHZgeKAjNi02K/Zhzwvc3Bhbj48c3Ryb25nPiR7Zm10
TnVtKHUudXNlZCl9PC9zdHJvbmc+PC9kaXY+CiAgICAgICAgPGRpdiBjbGFzcz0idS1zdGF0Ij48c3Bhbj7Ys9mC2YEg2YHYudmE24w8L3NwYW4+PHN0cm9u
Zz4ke3FMaW1MYmx9PC9zdHJvbmc+PC9kaXY+CiAgICAgICAgPGRpdiBjbGFzcz0idS1zdGF0Ij48c3Bhbj7YqNin2YLbjOKAjNmF2KfZhtiv2Yc8L3NwYW4+
PHN0cm9uZz4ke3FSZW1MYmx9PC9zdHJvbmc+PC9kaXY+CiAgICAgIGA7CiAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdkdUxpbmtMaW1pdCcpLnZh
bHVlID0gdS5pc19jdXN0b20gPyBTdHJpbmcodS5saW1pdCkgOiAnJzsKCiAgICAgIGNvbnN0IGRNYXhMYmwgPSB1LmRpc2NvdW50X2VmZmVjdGl2ZS5tYXhf
bGluZXMgPCAwID8gJ+KZvicgOiBmbXROdW0odS5kaXNjb3VudF9lZmZlY3RpdmUubWF4X2xpbmVzKTsKICAgICAgY29uc3QgZERheUxibCA9IHUuZGlzY291
bnRfZWZmZWN0aXZlLmRhaWx5X2xpbmVzIDwgMCA/ICfimb4nIDogZm10TnVtKHUuZGlzY291bnRfZWZmZWN0aXZlLmRhaWx5X2xpbmVzKTsKICAgICAgZG9j
dW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2R1RGlzY1N0YXRzJykuaW5uZXJIVE1MID0gYAogICAgICAgIDxkaXYgY2xhc3M9InUtc3RhdCI+PHNwYW4+2KfZhdix
2YjYsiAvINiz2YLZgSDYsdmI2LLYp9mG2Yc8L3NwYW4+PHN0cm9uZz4ke2ZtdE51bSh1LnVzYWdlLnRvZGF5X2xpbmVzKX0gLyAke2REYXlMYmx9PC9zdHJv
bmc+PC9kaXY+CiAgICAgICAgPGRpdiBjbGFzcz0idS1zdGF0Ij48c3Bhbj7Ys9mC2YEg2YfYsSDYqNix2LHYs9uMPC9zcGFuPjxzdHJvbmc+JHtkTWF4TGJs
fSDYrti3PC9zdHJvbmc+PC9kaXY+CiAgICAgICAgPGRpdiBjbGFzcz0idS1zdGF0Ij48c3Bhbj7aqdmEINqG2qkgLyDYqtiu2YHbjNmB4oCM2K/Yp9ixPC9z
cGFuPjxzdHJvbmc+JHtmbXROdW0odS51c2FnZS50b3RhbF9saW5lcyl9IC8gJHtmbXROdW0odS51c2FnZS50b3RhbF9oaXRzKX08L3N0cm9uZz48L2Rpdj4K
ICAgICAgYDsKICAgICAgZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2R1RGlzY01heExpbmVzJykudmFsdWUgPSB1LmRpc2NvdW50X2N1c3RvbS5tYXhfbGlu
ZXMgIT0gbnVsbCA/IFN0cmluZyh1LmRpc2NvdW50X2N1c3RvbS5tYXhfbGluZXMpIDogJyc7CiAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdkdURp
c2NEYWlseScpLnZhbHVlID0gdS5kaXNjb3VudF9jdXN0b20uZGFpbHlfbGluZXMgIT0gbnVsbCA/IFN0cmluZyh1LmRpc2NvdW50X2N1c3RvbS5kYWlseV9s
aW5lcykgOiAnJzsKICAgICAgZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2R1RGlzY0Nvb2xkb3duJykudmFsdWUgPSB1LmRpc2NvdW50X2N1c3RvbS5jb29s
ZG93bl9zZWMgIT0gbnVsbCA/IFN0cmluZyh1LmRpc2NvdW50X2N1c3RvbS5jb29sZG93bl9zZWMpIDogJyc7CgogICAgICBkb2N1bWVudC5nZXRFbGVtZW50
QnlJZCgnZHVSb2xlJykudmFsdWUgPSB1LnJvbGVfbGFiZWwgfHwgJyc7CiAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdkdUV4cGlyZXMnKS52YWx1
ZSA9IHUuZXhwaXJlc19hdCB8fCAnJzsKICAgICAgZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2R1Tm90ZScpLnZhbHVlID0gdS5ub3RlIHx8ICcnOwogICAg
ICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnZHVUaW1lc3RhbXBzJykudGV4dENvbnRlbnQgPSBg2KLYrtix24zZhiDZgdi52KfZhNuM2Ko6ICR7dS5sYXN0
X3NlZW4gfHwgJy0nfSB8INii2K7YsduM2YYg2obaqdixINiq2K7ZgduM2YE6ICR7dS51c2FnZS5sYXN0X2F0IHx8ICctJ31gOwogICAgICBkb2N1bWVudC5n
ZXRFbGVtZW50QnlJZCgnZHVEYW5nZXJab25lJykuY2xhc3NMaXN0LnRvZ2dsZSgnaGlkZGVuJywgISF1LmlzX2FkbWluKTsKICAgICAgZG9jdW1lbnQuZ2V0
RWxlbWVudEJ5SWQoJ2R1U2F2ZUJ0bicpLmRpc2FibGVkID0gZmFsc2U7CiAgICB9CgogICAgZnVuY3Rpb24gcmVuZGVyRHJhd2VyUGVybXModSkgewogICAg
ICBjb25zdCBkZWZhdWx0cyA9IHUuZGVmYXVsdF9wZXJtcyB8fCB7fTsKICAgICAgY29uc3QgYm94ID0gZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2R1LXRh
Yi1wZXJtcycpOwogICAgICBpZiAodS5pc19hZG1pbikgewogICAgICAgIGJveC5pbm5lckhUTUwgPSAnPGRpdiBjbGFzcz0ibG9nLWl0ZW0iPvCfkZEg2Kfb
jNmGINqp2KfYsdio2LEgPHN0cm9uZz7Zhdiv24zYsSDYs9in2YXYp9mG2Yc8L3N0cm9uZz4g2KfYs9iqINmIINio2Ycg2KrZhdin2YUg2YLYp9io2YTbjNiq
4oCM2YfYpyDYqNmH4oCM2LXZiNix2Kog2YbYp9mF2K3Yr9mI2K8g2K/Ys9iq2LHYs9uMINiv2KfYsdivLjwvZGl2Pic7CiAgICAgICAgcmV0dXJuOwogICAg
ICB9CiAgICAgIGJveC5pbm5lckhUTUwgPSBQRVJNX0RFRlMubWFwKHAgPT4gewogICAgICAgIGNvbnN0IHJhdyA9IHN0YXRlLmFjdGl2ZVBlcm1EcmFmdFtw
LmtleV0gfHwgJ2RlZmF1bHQnOwogICAgICAgIGNvbnN0IGRlZk9uID0gISFkZWZhdWx0c1twLmtleV07CiAgICAgICAgcmV0dXJuIGAKICAgICAgICAgIDxk
aXYgY2xhc3M9InN3aXRjaC1yb3ciPgogICAgICAgICAgICA8ZGl2IGNsYXNzPSJzd2l0Y2gtaW5mbyI+CiAgICAgICAgICAgICAgPGRpdiBjbGFzcz0ic3dp
dGNoLXRpdGxlIj4ke2VzYyhwLmxhYmVsKX08L2Rpdj4KICAgICAgICAgICAgICA8ZGl2IGNsYXNzPSJzd2l0Y2gtZGVzYyI+JHtlc2MocC5kZXNjKX0gwrcg
2b7bjNi04oCM2YHYsdi2OiA8c3Ryb25nPiR7ZGVmT24gPyAn2YHYudin2YQnIDogJ9iu2KfZhdmI2LQnfTwvc3Ryb25nPjwvZGl2PgogICAgICAgICAgICA8
L2Rpdj4KICAgICAgICAgICAgPGRpdiBjbGFzcz0idHJpLWdyb3VwIj4KICAgICAgICAgICAgICA8YnV0dG9uIGNsYXNzPSJ0cmktYnRuICR7cmF3ID09PSAn
MScgPyAnc2VsLW9uJyA6ICcnfSIgb25jbGljaz0ic2V0UGVybURyYWZ0KCcke3Aua2V5fScsICcxJykiPtmB2LnYp9mEPC9idXR0b24+CiAgICAgICAgICAg
ICAgPGJ1dHRvbiBjbGFzcz0idHJpLWJ0biAke3JhdyA9PT0gJ2RlZmF1bHQnID8gJ3NlbC1kZWZhdWx0JyA6ICcnfSIgb25jbGljaz0ic2V0UGVybURyYWZ0
KCcke3Aua2V5fScsICdkZWZhdWx0JykiPtm+24zYtOKAjNmB2LHYtjwvYnV0dG9uPgogICAgICAgICAgICAgIDxidXR0b24gY2xhc3M9InRyaS1idG4gJHty
YXcgPT09ICcwJyA/ICdzZWwtb2ZmJyA6ICcnfSIgb25jbGljaz0ic2V0UGVybURyYWZ0KCcke3Aua2V5fScsICcwJykiPtmC2LfYuTwvYnV0dG9uPgogICAg
ICAgICAgICA8L2Rpdj4KICAgICAgICAgIDwvZGl2PgogICAgICAgIGA7CiAgICAgIH0pLmpvaW4oJycpOwogICAgfQoKICAgIGZ1bmN0aW9uIHNldFBlcm1E
cmFmdChrZXksIG1vZGUpIHsKICAgICAgc3RhdGUuYWN0aXZlUGVybURyYWZ0W2tleV0gPSBtb2RlOwogICAgICByZW5kZXJEcmF3ZXJQZXJtcyhzdGF0ZS5h
Y3RpdmVVc2VyKTsKICAgIH0KCiAgICBmdW5jdGlvbiBzd2l0Y2hEcmF3ZXJUYWIodGFiKSB7CiAgICAgIFsncGVybXMnLCAnbGltaXRzJywgJ3Byb2ZpbGUn
LCAnbGlua3MnXS5mb3JFYWNoKHQgPT4gewogICAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdkdS10YWItJyArIHQpLmNsYXNzTGlzdC50b2dnbGUo
J2hpZGRlbicsIHQgIT09IHRhYik7CiAgICAgIH0pOwogICAgICBkb2N1bWVudC5xdWVyeVNlbGVjdG9yQWxsKCdbZGF0YS1kdXRhYl0nKS5mb3JFYWNoKGIg
PT4gYi5jbGFzc0xpc3QudG9nZ2xlKCdhY3RpdmUnLCBiLmdldEF0dHJpYnV0ZSgnZGF0YS1kdXRhYicpID09PSB0YWIpKTsKICAgICAgaWYgKHRhYiA9PT0g
J2xpbmtzJyAmJiBzdGF0ZS5hY3RpdmVVc2VyKSBsb2FkQWN0aXZlVXNlckxpbmtzKCk7CiAgICB9CgogICAgZnVuY3Rpb24gc2V0VmFsKGlkLCB2YWwpIHsg
ZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoaWQpLnZhbHVlID0gdmFsOyB9CgogICAgZnVuY3Rpb24gYWRqTGlua0xpbWl0KGRlbHRhKSB7CiAgICAgIGNvbnN0
IGVsID0gZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2R1TGlua0xpbWl0Jyk7CiAgICAgIGxldCBjdXIgPSBlbC52YWx1ZS50cmltKCkgPT09ICcnID8gKHN0
YXRlLmFjdGl2ZVVzZXIubGltaXQgPj0gMCA/IHN0YXRlLmFjdGl2ZVVzZXIubGltaXQgOiBzdGF0ZS5hY3RpdmVVc2VyLnVzZWQpIDogcGFyc2VJbnQoZWwu
dmFsdWUsIDEwKTsKICAgICAgaWYgKCFOdW1iZXIuaXNGaW5pdGUoY3VyKSB8fCBjdXIgPCAwKSBjdXIgPSBzdGF0ZS5hY3RpdmVVc2VyLnVzZWQgfHwgMDsK
ICAgICAgZWwudmFsdWUgPSBTdHJpbmcoTWF0aC5tYXgoMCwgY3VyICsgZGVsdGEpKTsKICAgIH0KCiAgICBmdW5jdGlvbiBzZXRFeHBpcnlEYXlzKGRheXMp
IHsKICAgICAgY29uc3QgZHQgPSBuZXcgRGF0ZShEYXRlLm5vdygpICsgZGF5cyAqIDg2NDAwICogMTAwMCk7CiAgICAgIGNvbnN0IHBhZCA9IG4gPT4gU3Ry
aW5nKG4pLnBhZFN0YXJ0KDIsICcwJyk7CiAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdkdUV4cGlyZXMnKS52YWx1ZSA9IGAke2R0LmdldEZ1bGxZ
ZWFyKCl9LSR7cGFkKGR0LmdldE1vbnRoKCkgKyAxKX0tJHtwYWQoZHQuZ2V0RGF0ZSgpKX0gJHtwYWQoZHQuZ2V0SG91cnMoKSl9OiR7cGFkKGR0LmdldE1p
bnV0ZXMoKSl9YDsKICAgIH0KCiAgICBhc3luYyBmdW5jdGlvbiBwYXRjaERyYXdlclN0YXR1cyhwYXlsb2FkKSB7CiAgICAgIGlmICghc3RhdGUuYWN0aXZl
VXNlcikgcmV0dXJuOwogICAgICBwYXlsb2FkLm5vdGlmeSA9IGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdkdU5vdGlmeScpLmNoZWNrZWQ7CiAgICAgIHRy
eSB7CiAgICAgICAgY29uc3QgcmVzID0gYXdhaXQgYXBpRmV0Y2goJy9hcGkvYWRtaW4vdXNlcnMvJyArIHN0YXRlLmFjdGl2ZVVzZXIudXNlcl9pZCwgewog
ICAgICAgICAgbWV0aG9kOiAnUEFUQ0gnLAogICAgICAgICAgYm9keTogSlNPTi5zdHJpbmdpZnkocGF5bG9hZCksCiAgICAgICAgfSk7CiAgICAgICAgc3Rh
dGUuYWN0aXZlVXNlciA9IHJlcy51c2VyOwogICAgICAgIHBvcHVsYXRlVXNlckRyYXdlcihyZXMudXNlcik7CiAgICAgICAgdG9hc3QoJ9mI2LbYuduM2Kog
2qnYp9ix2KjYsSDYqNix2YjYstix2LPYp9mG24wg2LTYrycsICdvaycpOwogICAgICAgIGlmIChzdGF0ZS52aWV3ID09PSAndXNlcnMnKSBsb2FkVXNlcnMo
KTsKICAgICAgICBsb2FkUGVuZGluZygpOwogICAgICB9IGNhdGNoIChlKSB7IHRvYXN0KGUubWVzc2FnZSwgJ2VycicpOyB9CiAgICB9CgogICAgYXN5bmMg
ZnVuY3Rpb24gc2F2ZUFjdGl2ZVVzZXIoKSB7CiAgICAgIGlmICghc3RhdGUuYWN0aXZlVXNlcikgcmV0dXJuOwogICAgICBjb25zdCB1aWQgPSBzdGF0ZS5h
Y3RpdmVVc2VyLnVzZXJfaWQ7CiAgICAgIGNvbnN0IHBheWxvYWQgPSB7CiAgICAgICAgcGVybXM6IHN0YXRlLmFjdGl2ZVBlcm1EcmFmdCwKICAgICAgICBs
aW5rX2xpbWl0OiBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnZHVMaW5rTGltaXQnKS52YWx1ZS50cmltKCksCiAgICAgICAgZGlzY291bnRfbWF4X2xpbmVz
OiBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnZHVEaXNjTWF4TGluZXMnKS52YWx1ZS50cmltKCksCiAgICAgICAgZGlzY291bnRfZGFpbHlfbGluZXM6IGRv
Y3VtZW50LmdldEVsZW1lbnRCeUlkKCdkdURpc2NEYWlseScpLnZhbHVlLnRyaW0oKSwKICAgICAgICBkaXNjb3VudF9jb29sZG93bl9zZWM6IGRvY3VtZW50
LmdldEVsZW1lbnRCeUlkKCdkdURpc2NDb29sZG93bicpLnZhbHVlLnRyaW0oKSwKICAgICAgICByb2xlX2xhYmVsOiBkb2N1bWVudC5nZXRFbGVtZW50QnlJ
ZCgnZHVSb2xlJykudmFsdWUudHJpbSgpLAogICAgICAgIGV4cGlyZXNfYXQ6IGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdkdUV4cGlyZXMnKS52YWx1ZS50
cmltKCksCiAgICAgICAgbm90ZTogZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2R1Tm90ZScpLnZhbHVlLnRyaW0oKSwKICAgICAgfTsKICAgICAgdHJ5IHsK
ICAgICAgICBjb25zdCByZXMgPSBhd2FpdCBhcGlGZXRjaCgnL2FwaS9hZG1pbi91c2Vycy8nICsgdWlkLCB7CiAgICAgICAgICBtZXRob2Q6ICdQQVRDSCcs
CiAgICAgICAgICBib2R5OiBKU09OLnN0cmluZ2lmeShwYXlsb2FkKSwKICAgICAgICB9KTsKICAgICAgICBzdGF0ZS5hY3RpdmVVc2VyID0gcmVzLnVzZXI7
CiAgICAgICAgc3RhdGUuYWN0aXZlUGVybURyYWZ0ID0gT2JqZWN0LmFzc2lnbih7fSwgcmVzLnVzZXIucmF3X3Blcm1zIHx8IHt9KTsKICAgICAgICBwb3B1
bGF0ZVVzZXJEcmF3ZXIocmVzLnVzZXIpOwogICAgICAgIHRvYXN0KCfYqti624zbjNix2KfYqiDaqdin2LHYqNixINiw2K7bjNix2Ycg2LTYrycsICdvaycp
OwogICAgICAgIGlmIChzdGF0ZS52aWV3ID09PSAndXNlcnMnKSBsb2FkVXNlcnMoKTsKICAgICAgfSBjYXRjaCAoZSkgeyB0b2FzdChlLm1lc3NhZ2UsICdl
cnInKTsgfQogICAgfQoKICAgIGFzeW5jIGZ1bmN0aW9uIHJlc2V0QWN0aXZlVXNlclF1b3RhKCkgewogICAgICBpZiAoIXN0YXRlLmFjdGl2ZVVzZXIgfHwg
IWNvbmZpcm0oJ9mF2LXYsdmBINiz2YfZhduM2Ycg2YTbjNmG2qkg2KfbjNmGINqp2KfYsdio2LEg2LXZgdixINi02YjYr9ifJykpIHJldHVybjsKICAgICAg
dHJ5IHsKICAgICAgICBjb25zdCByZXMgPSBhd2FpdCBhcGlGZXRjaChgL2FwaS9hZG1pbi91c2Vycy8ke3N0YXRlLmFjdGl2ZVVzZXIudXNlcl9pZH0vcmVz
ZXQtcXVvdGFgLCB7IG1ldGhvZDogJ1BPU1QnIH0pOwogICAgICAgIHN0YXRlLmFjdGl2ZVVzZXIgPSByZXMudXNlcjsKICAgICAgICBwb3B1bGF0ZVVzZXJE
cmF3ZXIocmVzLnVzZXIpOwogICAgICAgIHRvYXN0KCfZhdi12LHZgSDYs9mH2YXbjNmHINmE24zZhtqpINi12YHYsSDYtNivJywgJ29rJyk7CiAgICAgICAg
aWYgKHN0YXRlLnZpZXcgPT09ICd1c2VycycpIGxvYWRVc2VycygpOwogICAgICB9IGNhdGNoIChlKSB7IHRvYXN0KGUubWVzc2FnZSwgJ2VycicpOyB9CiAg
ICB9CgogICAgYXN5bmMgZnVuY3Rpb24gcmVzZXRBY3RpdmVVc2VyRGlzY291bnQoYWxsVGltZSkgewogICAgICBpZiAoIXN0YXRlLmFjdGl2ZVVzZXIpIHJl
dHVybjsKICAgICAgaWYgKGFsbFRpbWUgJiYgIWNvbmZpcm0oJ9ii2YXYp9ixINqp2YQg2obaqdixINiq2K7ZgduM2YEg2KfbjNmGINqp2KfYsdio2LEg2b7Y
p9qpINi02YjYr9ifJykpIHJldHVybjsKICAgICAgdHJ5IHsKICAgICAgICBjb25zdCByZXMgPSBhd2FpdCBhcGlGZXRjaChgL2FwaS9hZG1pbi91c2Vycy8k
e3N0YXRlLmFjdGl2ZVVzZXIudXNlcl9pZH0vcmVzZXQtZGlzY291bnQtdXNhZ2VgLCB7CiAgICAgICAgICBtZXRob2Q6ICdQT1NUJywKICAgICAgICAgIGJv
ZHk6IEpTT04uc3RyaW5naWZ5KHsgYWxsX3RpbWU6IGFsbFRpbWUgfSksCiAgICAgICAgfSk7CiAgICAgICAgc3RhdGUuYWN0aXZlVXNlciA9IHJlcy51c2Vy
OwogICAgICAgIHBvcHVsYXRlVXNlckRyYXdlcihyZXMudXNlcik7CiAgICAgICAgdG9hc3QoYWxsVGltZSA/ICfYotmF2KfYsSDaqdmEINqG2qnYsSDYtdmB
2LEg2LTYrycgOiAn2YXYtdix2YEg2KfZhdix2YjYsiDZiCDaqdmI2YTigIzYr9in2YjZhiDYsduM2LPYqiDYtNivJywgJ29rJyk7CiAgICAgICAgaWYgKHN0
YXRlLnZpZXcgPT09ICd1c2VycycpIGxvYWRVc2VycygpOwogICAgICB9IGNhdGNoIChlKSB7IHRvYXN0KGUubWVzc2FnZSwgJ2VycicpOyB9CiAgICB9Cgog
ICAgYXN5bmMgZnVuY3Rpb24gZGVsZXRlQWN0aXZlVXNlcigpIHsKICAgICAgaWYgKCFzdGF0ZS5hY3RpdmVVc2VyKSByZXR1cm47CiAgICAgIGNvbnN0IHVp
ZCA9IHN0YXRlLmFjdGl2ZVVzZXIudXNlcl9pZDsKICAgICAgaWYgKCFjb25maXJtKGDYotuM2Kcg2qnYp9ix2KjYsSAke3VpZH0g2KfYsiDZhNuM2LPYqiDZ
iCDYr9iz2KrYsdiz24zigIzZh9in24wg2LHYqNin2Kog2K3YsNmBINi02YjYr9ifYCkpIHJldHVybjsKICAgICAgY29uc3QgZGVsTGlua3MgPSBjb25maXJt
KCfYotuM2Kcg2YTbjNmG2qnigIzZh9in24wg2KfYrtiq2LXYp9i124wg2LPYp9iu2KrZh+KAjNi02K/ZhyDYp9uM2YYg2qnYp9ix2KjYsSDZh9mFINm+2Kfa
qSDYtNmI2YbYr9ifICjZhNi62YggPSDZgdmC2Lcg2K/Ys9iq2LHYs9uMINmIINm+2LHZiNmB2KfbjNmEINit2LDZgSDYtNmI2K8pJyk7CiAgICAgIHRyeSB7
CiAgICAgICAgYXdhaXQgYXBpRmV0Y2goYC9hcGkvYWRtaW4vdXNlcnMvJHt1aWR9P2RlbGV0ZV9saW5rcz0ke2RlbExpbmtzID8gJzEnIDogJzAnfWAsIHsg
bWV0aG9kOiAnREVMRVRFJyB9KTsKICAgICAgICB0b2FzdCgn2qnYp9ix2KjYsSDYrdiw2YEg2LTYrycsICdvaycpOwogICAgICAgIGNsb3NlVXNlckRyYXdl
cigpOwogICAgICAgIGxvYWRVc2VycygpOwogICAgICB9IGNhdGNoIChlKSB7IHRvYXN0KGUubWVzc2FnZSwgJ2VycicpOyB9CiAgICB9CgogICAgYXN5bmMg
ZnVuY3Rpb24gbG9hZEFjdGl2ZVVzZXJMaW5rcygpIHsKICAgICAgaWYgKCFzdGF0ZS5hY3RpdmVVc2VyKSByZXR1cm47CiAgICAgIHRyeSB7CiAgICAgICAg
Y29uc3QgcmVzID0gYXdhaXQgYXBpRmV0Y2goYC9hcGkvYWRtaW4vdXNlcnMvJHtzdGF0ZS5hY3RpdmVVc2VyLnVzZXJfaWR9L2xpbmtzYCk7CiAgICAgICAg
c3RhdGUuYWN0aXZlVXNlckxpbmtzID0gcmVzLmxpbmtzIHx8IFtdOwogICAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdkdUxpbmtzVGl0bGUnKS50
ZXh0Q29udGVudCA9IGDZhNuM2YbaqeKAjNmH2KfbjCDYp9iu2KrYtdin2LXbjCAoJHtmbXROdW0oc3RhdGUuYWN0aXZlVXNlckxpbmtzLmxlbmd0aCl9KWA7
CiAgICAgICAgcmVuZGVyQWN0aXZlVXNlckxpbmtzKCk7CiAgICAgIH0gY2F0Y2ggKGUpIHsgdG9hc3QoZS5tZXNzYWdlLCAnZXJyJyk7IH0KICAgIH0KCiAg
ICBmdW5jdGlvbiByZW5kZXJBY3RpdmVVc2VyTGlua3MoKSB7CiAgICAgIGNvbnN0IHEgPSAoZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2R1TGlua1NlYXJj
aCcpLnZhbHVlIHx8ICcnKS50cmltKCkudG9Mb3dlckNhc2UoKTsKICAgICAgY29uc3QgYm94ID0gZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2R1TGlua3NM
aXN0Jyk7CiAgICAgIGNvbnN0IGl0ZW1zID0gc3RhdGUuYWN0aXZlVXNlckxpbmtzLmZpbHRlcihsID0+ICFxIHx8IGAke2wucGhvbmV9ICR7bC5saW5rfWAu
dG9Mb3dlckNhc2UoKS5pbmNsdWRlcyhxKSk7CiAgICAgIGlmICghaXRlbXMubGVuZ3RoKSB7CiAgICAgICAgYm94LmlubmVySFRNTCA9ICc8ZGl2IGNsYXNz
PSJlbXB0eSIgc3R5bGU9InBhZGRpbmc6MThweDsiPtmE24zZhtqp24wg2KvYqNiqINmG2LTYr9mHINin2LPYqi48L2Rpdj4nOwogICAgICAgIHJldHVybjsK
ICAgICAgfQogICAgICBib3guaW5uZXJIVE1MID0gaXRlbXMuc2xpY2UoMCwgMTUwKS5tYXAobCA9PiBgCiAgICAgICAgPGRpdiBjbGFzcz0ibGluay1yb3ci
PgogICAgICAgICAgPGRpdiBzdHlsZT0ibWluLXdpZHRoOjA7ZmxleDoxOyI+CiAgICAgICAgICAgIDxkaXYgY2xhc3M9Im1vbm8iIHN0eWxlPSJmb250LXdl
aWdodDo3MDA7Zm9udC1zaXplOjEzcHg7Ij4ke2VzYyhsLnBob25lKX08L2Rpdj4KICAgICAgICAgICAgPGRpdiBjbGFzcz0ibW9ubyIgc3R5bGU9ImZvbnQt
c2l6ZToxMXB4O2NvbG9yOnZhcigtLXRleHQtbXV0ZWQpO3doaXRlLXNwYWNlOm5vd3JhcDtvdmVyZmxvdzpoaWRkZW47dGV4dC1vdmVyZmxvdzplbGxpcHNp
czsiPiR7ZXNjKGwubGluayl9PC9kaXY+CiAgICAgICAgICAgIDxkaXYgc3R5bGU9ImZvbnQtc2l6ZToxMC41cHg7Y29sb3I6dmFyKC0tdGV4dC1tdXRlZCk7
Ij4ke2VzYyhsLmNyZWF0ZWRfYXQgfHwgJy0nKX08L2Rpdj4KICAgICAgICAgIDwvZGl2PgogICAgICAgICAgPGRpdiBzdHlsZT0iZGlzcGxheTpmbGV4O2dh
cDo1cHg7Ij4KICAgICAgICAgICAgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi1naG9zdCBidG4teHMiIG9uY2xpY2s9ImNvcHlUZXh0KCcke2VzYyhsLmxpbmsp
fScpIj7aqdm+24w8L2J1dHRvbj4KICAgICAgICAgICAgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0bi1kYW5nZXIgYnRuLXhzIiBvbmNsaWNrPSJkZWxldGVVc2Vy
TGluaygnJHtlc2MobC5saW5rX2lkKX0nKSI+2K3YsNmBPC9idXR0b24+CiAgICAgICAgICA8L2Rpdj4KICAgICAgICA8L2Rpdj4KICAgICAgYCkuam9pbign
Jyk7CiAgICB9CgogICAgYXN5bmMgZnVuY3Rpb24gZGVsZXRlVXNlckxpbmsobGlua0lkKSB7CiAgICAgIGlmICghc3RhdGUuYWN0aXZlVXNlciB8fCAhY29u
ZmlybSgn2KfbjNmGINmE24zZhtqpINit2LDZgSDZiCDYutuM2LHZgdi52KfZhCDYtNmI2K/YnycpKSByZXR1cm47CiAgICAgIHRyeSB7CiAgICAgICAgYXdh
aXQgYXBpRmV0Y2goYC9hcGkvYWRtaW4vdXNlcnMvJHtzdGF0ZS5hY3RpdmVVc2VyLnVzZXJfaWR9L2xpbmtzLyR7ZW5jb2RlVVJJQ29tcG9uZW50KGxpbmtJ
ZCl9YCwgeyBtZXRob2Q6ICdERUxFVEUnIH0pOwogICAgICAgIHRvYXN0KCfZhNuM2YbaqSDYrdiw2YEg2LTYrycsICdvaycpOwogICAgICAgIGxvYWRBY3Rp
dmVVc2VyTGlua3MoKTsKICAgICAgfSBjYXRjaCAoZSkgeyB0b2FzdChlLm1lc3NhZ2UsICdlcnInKTsgfQogICAgfQoKICAgIGZ1bmN0aW9uIGRvd25sb2Fk
VXNlckxpbmtzVHh0KCkgewogICAgICBpZiAoIXN0YXRlLmFjdGl2ZVVzZXJMaW5rcy5sZW5ndGgpIHsgdG9hc3QoJ9mE24zZhtqp24wg2KjYsdin24wg2K/Y
p9mG2YTZiNivINmI2KzZiNivINmG2K/Yp9ix2K8nLCAnd2FybicpOyByZXR1cm47IH0KICAgICAgY29uc3QgdHh0ID0gc3RhdGUuYWN0aXZlVXNlckxpbmtz
Lm1hcChsID0+IGwubGluaykuZmlsdGVyKEJvb2xlYW4pLmpvaW4oJ1xuJyk7CiAgICAgIGNvbnN0IGJsb2IgPSBuZXcgQmxvYihbdHh0XSwgeyB0eXBlOiAn
dGV4dC9wbGFpbjtjaGFyc2V0PXV0Zi04OycgfSk7CiAgICAgIGNvbnN0IHVybCA9IFVSTC5jcmVhdGVPYmplY3RVUkwoYmxvYik7CiAgICAgIGNvbnN0IGEg
PSBkb2N1bWVudC5jcmVhdGVFbGVtZW50KCdhJyk7CiAgICAgIGEuaHJlZiA9IHVybDsgYS5kb3dubG9hZCA9IGB1c2VyXyR7c3RhdGUuYWN0aXZlVXNlci51
c2VyX2lkfV9saW5rcy50eHRgOyBhLmNsaWNrKCk7CiAgICAgIHNldFRpbWVvdXQoKCkgPT4gVVJMLnJldm9rZU9iamVjdFVSTCh1cmwpLCAxMDAwKTsKICAg
IH0KCiAgICBhc3luYyBmdW5jdGlvbiBzZW5kRGlyZWN0TWVzc2FnZSgpIHsKICAgICAgaWYgKCFzdGF0ZS5hY3RpdmVVc2VyKSByZXR1cm47CiAgICAgIGNv
bnN0IHRleHQgPSBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnZHVEaXJlY3RNc2cnKS52YWx1ZS50cmltKCk7CiAgICAgIGlmICghdGV4dCkgeyB0b2FzdCgn
2YXYqtmGINm+24zYp9mFINiu2KfZhNuMINin2LPYqicsICd3YXJuJyk7IHJldHVybjsgfQogICAgICB0cnkgewogICAgICAgIGF3YWl0IGFwaUZldGNoKGAv
YXBpL2FkbWluL3VzZXJzLyR7c3RhdGUuYWN0aXZlVXNlci51c2VyX2lkfS9tZXNzYWdlYCwgewogICAgICAgICAgbWV0aG9kOiAnUE9TVCcsCiAgICAgICAg
ICBib2R5OiBKU09OLnN0cmluZ2lmeSh7IHRleHQgfSksCiAgICAgICAgfSk7CiAgICAgICAgZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2R1RGlyZWN0TXNn
JykudmFsdWUgPSAnJzsKICAgICAgICB0b2FzdCgn2b7bjNin2YUg2KjYpyDZhdmI2YHZgtuM2Kog2KfYsdiz2KfZhCDYtNivJywgJ29rJyk7CiAgICAgIH0g
Y2F0Y2ggKGUpIHsgdG9hc3QoZS5tZXNzYWdlLCAnZXJyJyk7IH0KICAgIH0KCiAgICAvKiA9PT09PT09PT09PT0gQUREIFVTRVIgTU9EQUwgPT09PT09PT09
PT09ICovCiAgICBmdW5jdGlvbiBvcGVuQWRkVXNlck1vZGFsKCkgewogICAgICBbJ2F1SWQnLCAnYXVOYW1lJywgJ2F1Um9sZScsICdhdVF1b3RhJywgJ2F1
RGlzY01heCcsICdhdUV4cERheXMnLCAnYXVOb3RlJ10uZm9yRWFjaChpZCA9PiBzZXRWYWwoaWQsICcnKSk7CiAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRC
eUlkKCdhdURpc2NQZXJtJykudmFsdWUgPSAnZGVmYXVsdCc7CiAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdhdU5vdGlmeScpLmNoZWNrZWQgPSB0
cnVlOwogICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnYWRkVXNlck92ZXJsYXknKS5jbGFzc0xpc3QucmVtb3ZlKCdoaWRkZW4nKTsKICAgICAgdHJ5
IHsgaWYgKHRnICYmIHRnLkJhY2tCdXR0b24pIHRnLkJhY2tCdXR0b24uc2hvdygpOyB9IGNhdGNoIChlKSB7fQogICAgfQoKICAgIGZ1bmN0aW9uIGNsb3Nl
QWRkVXNlck1vZGFsKCkgewogICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnYWRkVXNlck92ZXJsYXknKS5jbGFzc0xpc3QuYWRkKCdoaWRkZW4nKTsK
ICAgICAgdHJ5IHsgaWYgKHRnICYmIHRnLkJhY2tCdXR0b24pIHRnLkJhY2tCdXR0b24uaGlkZSgpOyB9IGNhdGNoIChlKSB7fQogICAgfQoKICAgIGFzeW5j
IGZ1bmN0aW9uIHN1Ym1pdEFkZFVzZXIoKSB7CiAgICAgIGNvbnN0IHVpZCA9IGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdhdUlkJykudmFsdWUudHJpbSgp
OwogICAgICBpZiAoIS9eXGQrJC8udGVzdCh1aWQpKSB7IHRvYXN0KCfYotuM2K/bjCDYudiv2K/bjCDZhdi52KrYqNixINmI2KfYsdivINqp2YbbjNivJywg
J3dhcm4nKTsgcmV0dXJuOyB9CiAgICAgIGNvbnN0IGV4cERheXMgPSBwYXJzZUludChkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnYXVFeHBEYXlzJykudmFs
dWUsIDEwKTsKICAgICAgbGV0IGV4cGlyZXNfYXQgPSAnJzsKICAgICAgaWYgKE51bWJlci5pc0Zpbml0ZShleHBEYXlzKSAmJiBleHBEYXlzID4gMCkgewog
ICAgICAgIGNvbnN0IGR0ID0gbmV3IERhdGUoRGF0ZS5ub3coKSArIGV4cERheXMgKiA4NjQwMCAqIDEwMDApOwogICAgICAgIGNvbnN0IHBhZCA9IG4gPT4g
U3RyaW5nKG4pLnBhZFN0YXJ0KDIsICcwJyk7CiAgICAgICAgZXhwaXJlc19hdCA9IGAke2R0LmdldEZ1bGxZZWFyKCl9LSR7cGFkKGR0LmdldE1vbnRoKCkg
KyAxKX0tJHtwYWQoZHQuZ2V0RGF0ZSgpKX0gJHtwYWQoZHQuZ2V0SG91cnMoKSl9OiR7cGFkKGR0LmdldE1pbnV0ZXMoKSl9YDsKICAgICAgfQogICAgICB0
cnkgewogICAgICAgIGF3YWl0IGFwaUZldGNoKCcvYXBpL2FkbWluL3VzZXJzJywgewogICAgICAgICAgbWV0aG9kOiAnUE9TVCcsCiAgICAgICAgICBib2R5
OiBKU09OLnN0cmluZ2lmeSh7CiAgICAgICAgICAgIHVzZXJfaWQ6IE51bWJlcih1aWQpLAogICAgICAgICAgICBuYW1lOiBkb2N1bWVudC5nZXRFbGVtZW50
QnlJZCgnYXVOYW1lJykudmFsdWUudHJpbSgpLAogICAgICAgICAgICByb2xlX2xhYmVsOiBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnYXVSb2xlJykudmFs
dWUudHJpbSgpLAogICAgICAgICAgICBsaW5rX2xpbWl0OiBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnYXVRdW90YScpLnZhbHVlLnRyaW0oKSwKICAgICAg
ICAgICAgZGlzY291bnRfbWF4X2xpbmVzOiBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnYXVEaXNjTWF4JykudmFsdWUudHJpbSgpLAogICAgICAgICAgICBw
ZXJtczogeyBjYW5fZGlzY291bnRfY2hlY2s6IGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdhdURpc2NQZXJtJykudmFsdWUgfSwKICAgICAgICAgICAgZXhw
aXJlc19hdCwKICAgICAgICAgICAgbm90ZTogZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2F1Tm90ZScpLnZhbHVlLnRyaW0oKSwKICAgICAgICAgICAgbm90
aWZ5OiBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnYXVOb3RpZnknKS5jaGVja2VkLAogICAgICAgICAgfSksCiAgICAgICAgfSk7CiAgICAgICAgdG9hc3Qo
J9qp2KfYsdio2LEg2KjYpyDZhdmI2YHZgtuM2Kog2KfYttin2YHZhyDZiCDZgdi52KfZhCDYtNivJywgJ29rJyk7CiAgICAgICAgY2xvc2VBZGRVc2VyTW9k
YWwoKTsKICAgICAgICBpZiAoc3RhdGUudmlldyA9PT0gJ3VzZXJzJykgbG9hZFVzZXJzKCk7CiAgICAgICAgZWxzZSBsb2FkRGFzaGJvYXJkKCk7CiAgICAg
IH0gY2F0Y2ggKGUpIHsgdG9hc3QoZS5tZXNzYWdlLCAnZXJyJyk7IH0KICAgIH0KCiAgICAvKiA9PT09PT09PT09PT0gUEVORElORyBSRVFVRVNUUyA9PT09
PT09PT09PT0gKi8KICAgIGFzeW5jIGZ1bmN0aW9uIGxvYWRQZW5kaW5nKCkgewogICAgICB0cnkgewogICAgICAgIGNvbnN0IHJlcyA9IGF3YWl0IGFwaUZl
dGNoKCcvYXBpL2FkbWluL3BlbmRpbmcnKTsKICAgICAgICBzdGF0ZS5wZW5kaW5nID0gcmVzLnBlbmRpbmcgfHwgW107CiAgICAgICAgdXBkYXRlUGVuZGlu
Z0JhZGdlcyhzdGF0ZS5wZW5kaW5nLmxlbmd0aCk7CiAgICAgICAgY29uc3QgYm94ID0gZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ3BlbmRpbmdMaXN0Jyk7
CiAgICAgICAgaWYgKCFzdGF0ZS5wZW5kaW5nLmxlbmd0aCkgewogICAgICAgICAgYm94LmlubmVySFRNTCA9ICc8ZGl2IGNsYXNzPSJlbXB0eSI+4pyFINmH
24zahiDYr9ix2K7ZiNin2LPYqiDYr9ixINin2YbYqti42KfYsduMINmI2KzZiNivINmG2K/Yp9ix2K8uPC9kaXY+JzsKICAgICAgICAgIHJldHVybjsKICAg
ICAgICB9CiAgICAgICAgYm94LmlubmVySFRNTCA9IHN0YXRlLnBlbmRpbmcubWFwKHAgPT4gYAogICAgICAgICAgPGRpdiBjbGFzcz0ibG9nLWl0ZW0iIHN0
eWxlPSJkaXNwbGF5OmZsZXg7YWxpZ24taXRlbXM6Y2VudGVyO2p1c3RpZnktY29udGVudDpzcGFjZS1iZXR3ZWVuO2dhcDoxMnB4O2ZsZXgtd3JhcDp3cmFw
OyI+CiAgICAgICAgICAgIDxkaXY+CiAgICAgICAgICAgICAgPGRpdiBzdHlsZT0iZm9udC13ZWlnaHQ6ODAwOyI+JHtlc2MocC5uYW1lIHx8ICgn2qnYp9ix
2KjYsSAnICsgcC51c2VyX2lkKSl9PC9kaXY+CiAgICAgICAgICAgICAgPGRpdiBjbGFzcz0iaGludCBtb25vIiBzdHlsZT0ibWFyZ2luOjJweCAwIDA7Ij4k
e3AudXNlcl9pZH0ke3AudXNlcm5hbWUgPyAnIMK3IEAnICsgZXNjKHAudXNlcm5hbWUpIDogJyd9IMK3ICR7ZXNjKHAucmVxdWVzdGVkX2F0IHx8ICctJyl9
PC9kaXY+CiAgICAgICAgICAgIDwvZGl2PgogICAgICAgICAgICA8ZGl2IHN0eWxlPSJkaXNwbGF5OmZsZXg7Z2FwOjZweDtmbGV4LXdyYXA6d3JhcDsiPgog
ICAgICAgICAgICAgIDxidXR0b24gY2xhc3M9ImJ0biBidG4tc3VjY2VzcyBidG4tc20iIG9uY2xpY2s9ImhhbmRsZVBlbmRpbmcoJHtwLnVzZXJfaWR9LCAn
YXBwcm92ZScsICdkZWZhdWx0JykiPuKchSDYqtin24zbjNivINi52KfYr9uMPC9idXR0b24+CiAgICAgICAgICAgICAgPGJ1dHRvbiBjbGFzcz0iYnRuIGJ0
bi1wcmltYXJ5IGJ0bi1zbSIgb25jbGljaz0iaGFuZGxlUGVuZGluZygke3AudXNlcl9pZH0sICdhcHByb3ZlJywgJ2Rpc2NvdW50X29ubHknKSI+8J+OqyDZ
gdmC2Lcg2obaqdixINiq2K7ZgduM2YE8L2J1dHRvbj4KICAgICAgICAgICAgICA8YnV0dG9uIGNsYXNzPSJidG4gYnRuLXdhcm5pbmcgYnRuLXNtIiBvbmNs
aWNrPSJoYW5kbGVQZW5kaW5nKCR7cC51c2VyX2lkfSwgJ3JlamVjdCcsICdyZWplY3QnKSI+4p2MINix2K88L2J1dHRvbj4KICAgICAgICAgICAgICA8YnV0
dG9uIGNsYXNzPSJidG4gYnRuLWRhbmdlciBidG4tc20iIG9uY2xpY2s9ImhhbmRsZVBlbmRpbmcoJHtwLnVzZXJfaWR9LCAncmVqZWN0JywgJ2Jsb2NrJyki
PvCfmqsg2LHYryDZiCDYqNmE2KfaqTwvYnV0dG9uPgogICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgIDwvZGl2PgogICAgICAgIGApLmpvaW4oJycpOwog
ICAgICB9IGNhdGNoIChlKSB7IHRvYXN0KGUubWVzc2FnZSwgJ2VycicpOyB9CiAgICB9CgogICAgYXN5bmMgZnVuY3Rpb24gaGFuZGxlUGVuZGluZyh1aWQs
IGFjdGlvbiwgcHJlc2V0KSB7CiAgICAgIHRyeSB7CiAgICAgICAgYXdhaXQgYXBpRmV0Y2goYC9hcGkvYWRtaW4vcGVuZGluZy8ke3VpZH0vJHthY3Rpb259
YCwgewogICAgICAgICAgbWV0aG9kOiAnUE9TVCcsCiAgICAgICAgICBib2R5OiBKU09OLnN0cmluZ2lmeSh7IHByZXNldCB9KSwKICAgICAgICB9KTsKICAg
ICAgICB0b2FzdChhY3Rpb24gPT09ICdhcHByb3ZlJyA/ICfYr9ix2K7ZiNin2LPYqiDaqdin2LHYqNixINiq2KfbjNuM2K8g2LTYrycgOiAn2K/Ysdiu2YjY
p9iz2Kog2qnYp9ix2KjYsSDYsdivINi02K8nLCAnb2snKTsKICAgICAgICBsb2FkUGVuZGluZygpOwogICAgICB9IGNhdGNoIChlKSB7IHRvYXN0KGUubWVz
c2FnZSwgJ2VycicpOyB9CiAgICB9CgogICAgLyogPT09PT09PT09PT09IFNFVFRJTkdTID09PT09PT09PT09PSAqLwogICAgYXN5bmMgZnVuY3Rpb24gbG9h
ZFNldHRpbmdzKCkgewogICAgICB0cnkgewogICAgICAgIGNvbnN0IHMgPSBhd2FpdCBhcGlGZXRjaCgnL2FwaS9hZG1pbi9zZXR0aW5ncycpOwogICAgICAg
IHN0YXRlLnNldHRpbmdzID0gczsKICAgICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnc2V0RGlzY291bnRHbG9iYWwnKS5jaGVja2VkID0gISFzLmRp
c2NvdW50X2dsb2JhbF9lbmFibGVkOwogICAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdzZXREaXNjb3VudE1heExpbmVzJykudmFsdWUgPSBzLmRl
ZmF1bHRfZGlzY291bnRfbWF4X2xpbmVzOwogICAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdzZXREaXNjb3VudE92ZXJmbG93JykudmFsdWUgPSBz
LmRpc2NvdW50X292ZXJmbG93X21vZGUgfHwgJ3JlamVjdCc7CiAgICAgICAgZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ3NldERpc2NvdW50RGFpbHknKS52
YWx1ZSA9IHMuZGVmYXVsdF9kaXNjb3VudF9kYWlseV9saW5lczsKICAgICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnc2V0RGlzY291bnRDb29sZG93
bicpLnZhbHVlID0gcy5kZWZhdWx0X2Rpc2NvdW50X2Nvb2xkb3duX3NlYzsKICAgICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnc2V0TWFpbnRlbmFu
Y2UnKS5jaGVja2VkID0gISFzLm1haW50ZW5hbmNlOwogICAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdzZXRNYXhDcmVhdG9ycycpLnZhbHVlID0g
cy5tYXhfbGlua19jcmVhdG9yczsKICAgICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnc2V0RGVmYXVsdFF1b3RhJykudmFsdWUgPSBzLmRlZmF1bHRf
dXNlcl9xdW90YTsKICAgICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnc2V0QXV0b1JlZnJlc2gnKS52YWx1ZSA9IFN0cmluZyhzLmF1dG9fcmVmcmVz
aF9pbnRlcnZhbCA/PyA0MzIwMCk7CiAgICAgICAgZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ3NldFBvc3RPcmRlcicpLnZhbHVlID0gU3RyaW5nKHMucG9z
dF9vcmRlcl9hdXRvX2ludGVydmFsID8/IDApOwoKICAgICAgICBjb25zdCBkZWZzID0gcy5kZWZhdWx0X3VzZXJfcGVybXMgfHwge307CiAgICAgICAgZG9j
dW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2RlZmF1bHRQZXJtc0dyaWQnKS5pbm5lckhUTUwgPSBQRVJNX0RFRlMubWFwKHAgPT4gYAogICAgICAgICAgPGRpdiBj
bGFzcz0ic3dpdGNoLXJvdyIgc3R5bGU9Im1hcmdpbi1ib3R0b206MDsiPgogICAgICAgICAgICA8ZGl2IGNsYXNzPSJzd2l0Y2gtaW5mbyI+CiAgICAgICAg
ICAgICAgPGRpdiBjbGFzcz0ic3dpdGNoLXRpdGxlIj4ke2VzYyhwLmxhYmVsKX08L2Rpdj4KICAgICAgICAgICAgICA8ZGl2IGNsYXNzPSJzd2l0Y2gtZGVz
YyI+JHtlc2MocC5kZXNjKX08L2Rpdj4KICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICAgIDxsYWJlbCBjbGFzcz0ic3dpdGNoIj4KICAgICAgICAgICAg
ICA8aW5wdXQgdHlwZT0iY2hlY2tib3giIGlkPSJkZWZwZXJtXyR7cC5rZXl9IiAke2RlZnNbcC5rZXldID8gJ2NoZWNrZWQnIDogJyd9IC8+CiAgICAgICAg
ICAgICAgPHNwYW4gY2xhc3M9InNsaWRlciI+PC9zcGFuPgogICAgICAgICAgICA8L2xhYmVsPgogICAgICAgICAgPC9kaXY+CiAgICAgICAgYCkuam9pbign
Jyk7CiAgICAgIH0gY2F0Y2ggKGUpIHsgdG9hc3QoZS5tZXNzYWdlLCAnZXJyJyk7IH0KICAgIH0KCiAgICBhc3luYyBmdW5jdGlvbiBzYXZlR2xvYmFsU2V0
dGluZ3MoKSB7CiAgICAgIGNvbnN0IGRlZmF1bHRfdXNlcl9wZXJtcyA9IHt9OwogICAgICBQRVJNX0RFRlMuZm9yRWFjaChwID0+IHsKICAgICAgICBjb25z
dCBlbCA9IGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdkZWZwZXJtXycgKyBwLmtleSk7CiAgICAgICAgZGVmYXVsdF91c2VyX3Blcm1zW3Aua2V5XSA9ICEh
KGVsICYmIGVsLmNoZWNrZWQpOwogICAgICB9KTsKICAgICAgY29uc3QgcGF5bG9hZCA9IHsKICAgICAgICBkaXNjb3VudF9nbG9iYWxfZW5hYmxlZDogZG9j
dW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ3NldERpc2NvdW50R2xvYmFsJykuY2hlY2tlZCwKICAgICAgICBkZWZhdWx0X2Rpc2NvdW50X21heF9saW5lczogcGFy
c2VJbnQoZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ3NldERpc2NvdW50TWF4TGluZXMnKS52YWx1ZSwgMTApIHx8IDEwMCwKICAgICAgICBkaXNjb3VudF9v
dmVyZmxvd19tb2RlOiBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnc2V0RGlzY291bnRPdmVyZmxvdycpLnZhbHVlLAogICAgICAgIGRlZmF1bHRfZGlzY291
bnRfZGFpbHlfbGluZXM6IHBhcnNlSW50KGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdzZXREaXNjb3VudERhaWx5JykudmFsdWUsIDEwKSwKICAgICAgICBk
ZWZhdWx0X2Rpc2NvdW50X2Nvb2xkb3duX3NlYzogTWF0aC5tYXgoMCwgcGFyc2VJbnQoZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ3NldERpc2NvdW50Q29v
bGRvd24nKS52YWx1ZSwgMTApIHx8IDApLAogICAgICAgIG1haW50ZW5hbmNlOiBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnc2V0TWFpbnRlbmFuY2UnKS5j
aGVja2VkLAogICAgICAgIG1heF9saW5rX2NyZWF0b3JzOiBNYXRoLm1heCgwLCBwYXJzZUludChkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnc2V0TWF4Q3Jl
YXRvcnMnKS52YWx1ZSwgMTApIHx8IDApLAogICAgICAgIGRlZmF1bHRfdXNlcl9xdW90YTogcGFyc2VJbnQoZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ3Nl
dERlZmF1bHRRdW90YScpLnZhbHVlLCAxMCksCiAgICAgICAgYXV0b19yZWZyZXNoX2ludGVydmFsOiBwYXJzZUludChkb2N1bWVudC5nZXRFbGVtZW50QnlJ
ZCgnc2V0QXV0b1JlZnJlc2gnKS52YWx1ZSwgMTApIHx8IDAsCiAgICAgICAgcG9zdF9vcmRlcl9hdXRvX2ludGVydmFsOiBwYXJzZUludChkb2N1bWVudC5n
ZXRFbGVtZW50QnlJZCgnc2V0UG9zdE9yZGVyJykudmFsdWUsIDEwKSB8fCAwLAogICAgICAgIGRlZmF1bHRfdXNlcl9wZXJtcywKICAgICAgfTsKICAgICAg
aWYgKCFOdW1iZXIuaXNGaW5pdGUocGF5bG9hZC5kZWZhdWx0X2Rpc2NvdW50X2RhaWx5X2xpbmVzKSkgcGF5bG9hZC5kZWZhdWx0X2Rpc2NvdW50X2RhaWx5
X2xpbmVzID0gLTE7CiAgICAgIGlmICghTnVtYmVyLmlzRmluaXRlKHBheWxvYWQuZGVmYXVsdF91c2VyX3F1b3RhKSkgcGF5bG9hZC5kZWZhdWx0X3VzZXJf
cXVvdGEgPSAtMTsKICAgICAgdHJ5IHsKICAgICAgICBhd2FpdCBhcGlGZXRjaCgnL2FwaS9hZG1pbi9zZXR0aW5ncycsIHsgbWV0aG9kOiAnUEFUQ0gnLCBi
b2R5OiBKU09OLnN0cmluZ2lmeShwYXlsb2FkKSB9KTsKICAgICAgICB0b2FzdCgn2KrZhdin2YUg2KrZhti424zZhdin2Kog2LPYsdin2LPYsduMINiw2K7b
jNix2Ycg2LTYrycsICdvaycpOwogICAgICB9IGNhdGNoIChlKSB7IHRvYXN0KGUubWVzc2FnZSwgJ2VycicpOyB9CiAgICB9CgogICAgYXN5bmMgZnVuY3Rp
b24gcnVuTGVnYWN5TWlncmF0aW9uKCkgewogICAgICB0cnkgewogICAgICAgIGNvbnN0IHJlcyA9IGF3YWl0IGFwaUZldGNoKCcvYXBpL2FkbWluL3NldHRp
bmdzL21pZ3JhdGUnLCB7IG1ldGhvZDogJ1BPU1QnIH0pOwogICAgICAgIHRvYXN0KGDZh9mF2q/Yp9mF4oCM2LPYp9iy24wg2KfZhtis2KfZhSDYtNivOiAk
e2ZtdE51bShyZXMubWlncmF0ZWRfbGlua3MpfSDZhNuM2YbaqSDYqNix2KfbjCAke2ZtdE51bShyZXMudXNlcnNfdXBkYXRlZCl9INqp2KfYsdio2LFgLCAn
b2snKTsKICAgICAgfSBjYXRjaCAoZSkgeyB0b2FzdChlLm1lc3NhZ2UsICdlcnInKTsgfQogICAgfQoKICAgIC8qID09PT09PT09PT09PSBCUk9BRENBU1Qg
PT09PT09PT09PT09ICovCiAgICBmdW5jdGlvbiB0b2dnbGVCY0V4dHJhKCkgewogICAgICBjb25zdCB0ID0gZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2Jj
VGFyZ2V0JykudmFsdWU7CiAgICAgIGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdiY1JvbGVXcmFwJykuY2xhc3NMaXN0LnRvZ2dsZSgnaGlkZGVuJywgdCAh
PT0gJ3JvbGUnKTsKICAgICAgZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ2JjQ3VzdG9tV3JhcCcpLmNsYXNzTGlzdC50b2dnbGUoJ2hpZGRlbicsIHQgIT09
ICdjdXN0b20nKTsKICAgIH0KCiAgICBhc3luYyBmdW5jdGlvbiBzZW5kQnJvYWRjYXN0KCkgewogICAgICBjb25zdCB0ZXh0ID0gZG9jdW1lbnQuZ2V0RWxl
bWVudEJ5SWQoJ2JjTWVzc2FnZScpLnZhbHVlLnRyaW0oKTsKICAgICAgaWYgKCF0ZXh0KSB7IHRvYXN0KCfZhdiq2YYg2b7bjNin2YUg2LHYpyDZiNin2LHY
ryDaqdmG24zYrycsICd3YXJuJyk7IHJldHVybjsgfQogICAgICBjb25zdCB0YXJnZXQgPSBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnYmNUYXJnZXQnKS52
YWx1ZTsKICAgICAgY29uc3Qgcm9sZSA9IGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdiY1JvbGUnKS52YWx1ZS50cmltKCk7CiAgICAgIGNvbnN0IGN1c3Rv
bV9pZHMgPSBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgnYmNDdXN0b21JZHMnKS52YWx1ZS50cmltKCk7CiAgICAgIGlmICghY29uZmlybSgn2KLbjNinINin
2LIg2KfYsdiz2KfZhCDYp9uM2YYg2b7bjNin2YUg2YfZhdqv2KfZhtuMINmF2LfZhdim2YYg2YfYs9iq24zYr9ifJykpIHJldHVybjsKCiAgICAgIGNvbnN0
IGJ0biA9IGRvY3VtZW50LmdldEVsZW1lbnRCeUlkKCdiY1NlbmRCdG4nKTsKICAgICAgYnRuLmRpc2FibGVkID0gdHJ1ZTsKICAgICAgZG9jdW1lbnQuZ2V0
RWxlbWVudEJ5SWQoJ2JjUmVzdWx0JykudGV4dENvbnRlbnQgPSAn2K/YsSDYrdin2YQg2KfYsdiz2KfZhC4uLic7CiAgICAgIHRyeSB7CiAgICAgICAgY29u
c3QgcmVzID0gYXdhaXQgYXBpRmV0Y2goJy9hcGkvYWRtaW4vYnJvYWRjYXN0JywgewogICAgICAgICAgbWV0aG9kOiAnUE9TVCcsCiAgICAgICAgICBib2R5
OiBKU09OLnN0cmluZ2lmeSh7IHRhcmdldCwgcm9sZSwgY3VzdG9tX2lkcywgdGV4dCB9KSwKICAgICAgICB9KTsKICAgICAgICBkb2N1bWVudC5nZXRFbGVt
ZW50QnlJZCgnYmNSZXN1bHQnKS50ZXh0Q29udGVudCA9IGDinIUg2KfYsdiz2KfZhCDZhdmI2YHZgjogJHtmbXROdW0ocmVzLnNlbnQpfSB8IOKdjCDZhtin
2YXZiNmB2YI6ICR7Zm10TnVtKHJlcy5mYWlsZWQpfSAo2KfYsiAke2ZtdE51bShyZXMudG90YWwpfSDZhtmB2LEpYDsKICAgICAgICB0b2FzdChg2b7bjNin
2YUg2KjZhyAke2ZtdE51bShyZXMuc2VudCl9INmG2YHYsSDYp9ix2LPYp9mEINi02K9gLCAnb2snKTsKICAgICAgfSBjYXRjaCAoZSkgewogICAgICAgIGRv
Y3VtZW50LmdldEVsZW1lbnRCeUlkKCdiY1Jlc3VsdCcpLnRleHRDb250ZW50ID0gJyc7CiAgICAgICAgdG9hc3QoZS5tZXNzYWdlLCAnZXJyJyk7CiAgICAg
IH0gZmluYWxseSB7CiAgICAgICAgYnRuLmRpc2FibGVkID0gZmFsc2U7CiAgICAgIH0KICAgIH0KCiAgICAvKiA9PT09PT09PT09PT0gUFJPWElFUyA9PT09
PT09PT09PT0gKi8KICAgIGFzeW5jIGZ1bmN0aW9uIGxvYWRQcm94aWVzKCkgewogICAgICB0cnkgewogICAgICAgIGNvbnN0IHJlcyA9IGF3YWl0IGFwaUZl
dGNoKCcvYXBpL2FkbWluL3Byb3hpZXMnKTsKICAgICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgncHJveHlDb3VudEJhZGdlJykudGV4dENvbnRlbnQg
PSBmbXROdW0ocmVzLmNvdW50IHx8IDApOwogICAgICAgIGNvbnN0IGl0ZW1zID0gcmVzLm1hc2tlZCB8fCBbXTsKICAgICAgICBkb2N1bWVudC5nZXRFbGVt
ZW50QnlJZCgncHJveHlMaXN0Qm94JykuaW5uZXJIVE1MID0gIWl0ZW1zLmxlbmd0aAogICAgICAgICAgPyAnPGRpdiBjbGFzcz0iZW1wdHkiIHN0eWxlPSJw
YWRkaW5nOjIwcHg7Ij7Zh9uM2oYg2b7YsdmI2qnYs9uMINmB2LnYp9mE24wg2KvYqNiqINmG2LTYr9mHINin2LPYqi48L2Rpdj4nCiAgICAgICAgICA6IGl0
ZW1zLm1hcCgocCwgaSkgPT4gYDxkaXYgY2xhc3M9Imxpbmstcm93Ij48c3BhbiBjbGFzcz0ibW9ubyIgc3R5bGU9ImZvbnQtc2l6ZToxMnB4OyI+JHtpICsg
MX0uICR7ZXNjKHApfTwvc3Bhbj48L2Rpdj5gKS5qb2luKCcnKTsKICAgICAgfSBjYXRjaCAoZSkgeyB0b2FzdChlLm1lc3NhZ2UsICdlcnInKTsgfQogICAg
fQoKICAgIGFzeW5jIGZ1bmN0aW9uIHNhdmVQcm94aWVzKG1vZGUpIHsKICAgICAgY29uc3QgcmF3ID0gZG9jdW1lbnQuZ2V0RWxlbWVudEJ5SWQoJ3Byb3h5
SW5wdXQnKS52YWx1ZS50cmltKCk7CiAgICAgIGlmICghcmF3KSB7IHRvYXN0KCfYp9io2KrYr9inINmE24zYs9iqINm+2LHZiNqp2LPbjCDbjNinINmE24zZ
htqpINix2Kcg2YjYp9ix2K8g2qnZhtuM2K8nLCAnd2FybicpOyByZXR1cm47IH0KICAgICAgdHJ5IHsKICAgICAgICBjb25zdCByZXMgPSBhd2FpdCBhcGlG
ZXRjaCgnL2FwaS9hZG1pbi9wcm94aWVzJywgewogICAgICAgICAgbWV0aG9kOiAnUE9TVCcsCiAgICAgICAgICBib2R5OiBKU09OLnN0cmluZ2lmeSh7IG1v
ZGUsIHJhdyB9KSwKICAgICAgICB9KTsKICAgICAgICBkb2N1bWVudC5nZXRFbGVtZW50QnlJZCgncHJveHlJbnB1dCcpLnZhbHVlID0gJyc7CiAgICAgICAg
dG9hc3QoYNiq2LnYr9in2K8gJHtmbXROdW0ocmVzLmNvdW50KX0g2b7YsdmI2qnYs9uMINmB2LnYp9mEINiw2K7bjNix2Ycg2LTYr2AsICdvaycpOwogICAg
ICAgIGxvYWRQcm94aWVzKCk7CiAgICAgIH0gY2F0Y2ggKGUpIHsgdG9hc3QoZS5tZXNzYWdlLCAnZXJyJyk7IH0KICAgIH0KCiAgICBhc3luYyBmdW5jdGlv
biBjbGVhclByb3hpZXMoKSB7CiAgICAgIGlmICghY29uZmlybSgn2KrZhdin2YUg2b7YsdmI2qnYs9uM4oCM2YfYp9uMINiw2K7bjNix2YfigIzYtNiv2Ycg
2b7Yp9qpINi02YjZhtiv2J8nKSkgcmV0dXJuOwogICAgICB0cnkgewogICAgICAgIGF3YWl0IGFwaUZldGNoKCcvYXBpL2FkbWluL3Byb3hpZXMnLCB7IG1l
dGhvZDogJ1BPU1QnLCBib2R5OiBKU09OLnN0cmluZ2lmeSh7IG1vZGU6ICdjbGVhcicsIHJhdzogJycgfSkgfSk7CiAgICAgICAgdG9hc3QoJ9mE24zYs9iq
INm+2LHZiNqp2LPbjCDZvtin2qnYs9in2LLbjCDYtNivJywgJ3dhcm4nKTsKICAgICAgICBsb2FkUHJveGllcygpOwogICAgICB9IGNhdGNoIChlKSB7IHRv
YXN0KGUubWVzc2FnZSwgJ2VycicpOyB9CiAgICB9CgogICAgLyogPT09PT09PT09PT09IExPR1MgPT09PT09PT09PT09ICovCiAgICBhc3luYyBmdW5jdGlv
biBsb2FkTG9ncygpIHsKICAgICAgdHJ5IHsKICAgICAgICBzdGF0ZS5sb2dzID0gYXdhaXQgYXBpRmV0Y2goJy9hcGkvYWRtaW4vbG9ncycpOwogICAgICAg
IHJlbmRlckFjdGl2ZUxvZ1RhYigpOwogICAgICB9IGNhdGNoIChlKSB7IHRvYXN0KGUubWVzc2FnZSwgJ2VycicpOyB9CiAgICB9CgogICAgZnVuY3Rpb24g
c3dpdGNoTG9nVGFiKHRhYikgewogICAgICBzdGF0ZS5sb2dUYWIgPSB0YWI7CiAgICAgIGRvY3VtZW50LnF1ZXJ5U2VsZWN0b3JBbGwoJ1tkYXRhLWx0YWJd
JykuZm9yRWFjaChiID0+IGIuY2xhc3NMaXN0LnRvZ2dsZSgnYWN0aXZlJywgYi5nZXRBdHRyaWJ1dGUoJ2RhdGEtbHRhYicpID09PSB0YWIpKTsKICAgICAg
cmVuZGVyQWN0aXZlTG9nVGFiKCk7CiAgICB9CgogICAgZnVuY3Rpb24gcmVuZGVyQWN0aXZlTG9nVGFiKCkgewogICAgICBjb25zdCBxID0gKGRvY3VtZW50
LmdldEVsZW1lbnRCeUlkKCdsb2dTZWFyY2gnKS52YWx1ZSB8fCAnJykudHJpbSgpLnRvTG93ZXJDYXNlKCk7CiAgICAgIGNvbnN0IGJveCA9IGRvY3VtZW50
LmdldEVsZW1lbnRCeUlkKCdsb2dzQ29udGFpbmVyJyk7CiAgICAgIGNvbnN0IGxpc3QgPSAoc3RhdGUubG9nc1tzdGF0ZS5sb2dUYWJdIHx8IFtdKS5maWx0
ZXIoaXRlbSA9PiAhcSB8fCBKU09OLnN0cmluZ2lmeShpdGVtKS50b0xvd2VyQ2FzZSgpLmluY2x1ZGVzKHEpKTsKICAgICAgaWYgKCFsaXN0Lmxlbmd0aCkg
ewogICAgICAgIGJveC5pbm5lckhUTUwgPSAnPGRpdiBjbGFzcz0iZW1wdHkiIHN0eWxlPSJwYWRkaW5nOjI0cHg7Ij7Ysdqp2YjYsdiv24wg24zYp9mB2Kog
2YbYtNivLjwvZGl2Pic7CiAgICAgICAgcmV0dXJuOwogICAgICB9CiAgICAgIGlmIChzdGF0ZS5sb2dUYWIgPT09ICdkaXNjb3VudCcpIHsKICAgICAgICBi
b3guaW5uZXJIVE1MID0gbGlzdC5tYXAociA9PiBgCiAgICAgICAgICA8ZGl2IGNsYXNzPSJsb2ctaXRlbSI+CiAgICAgICAgICAgIDxkaXYgc3R5bGU9ImRp
c3BsYXk6ZmxleDtqdXN0aWZ5LWNvbnRlbnQ6c3BhY2UtYmV0d2VlbjtnYXA6OHB4O2ZsZXgtd3JhcDp3cmFwO21hcmdpbi1ib3R0b206NHB4OyI+CiAgICAg
ICAgICAgICAgPHN0cm9uZz4ke2VzYyhyLnNvdXJjZV90aXRsZSB8fCAn2KjYsdix2LPbjCDYqtiu2YHbjNmBJyl9ICR7ci51c2VyX25hbWUgPyBgwrcgJHtl
c2Moci51c2VyX25hbWUpfWAgOiAnJ30gJHtyLnVzZXJfaWQgPyBgPHNwYW4gY2xhc3M9Im1vbm8gaGludCI+KCR7ci51c2VyX2lkfSk8L3NwYW4+YCA6ICcn
fTwvc3Ryb25nPgogICAgICAgICAgICAgIDxzcGFuIGNsYXNzPSJtb25vIGhpbnQiIHN0eWxlPSJtYXJnaW46MDsiPiR7ZXNjKHIudGltZXN0YW1wIHx8ICct
Jyl9IMK3ICR7ZXNjKHIuZHVyYXRpb24gfHwgJycpfTwvc3Bhbj4KICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICAgIDxkaXYgc3R5bGU9ImRpc3BsYXk6
ZmxleDtnYXA6NnB4O2ZsZXgtd3JhcDp3cmFwOyI+CiAgICAgICAgICAgICAgPHNwYW4gY2xhc3M9ImJhZGdlIGItcHJpbWFyeSI+2qnZhDogJHtmbXROdW0o
ci50b3RhbF9jaGVja2VkKX08L3NwYW4+CiAgICAgICAgICAgICAgPHNwYW4gY2xhc3M9ImJhZGdlIGItc3VjY2VzcyI+2KrYrtmB24zZgeKAjNiv2KfYsTog
JHtmbXROdW0oci53aXRoX2Rpc2NvdW50KX0gKCR7Zm10TnVtKHIudG90YWxfdm91Y2hlcnMpfSDaqdivKTwvc3Bhbj4KICAgICAgICAgICAgICA8c3BhbiBj
bGFzcz0iYmFkZ2UgYi1tdXRlZCI+2KjYr9mI2YYg2KrYrtmB24zZgTogJHtmbXROdW0oci53aXRob3V0X2Rpc2NvdW50KX08L3NwYW4+CiAgICAgICAgICAg
ICAgPHNwYW4gY2xhc3M9ImJhZGdlIGItd2FybmluZyI+2YXZhtmC2LbbjCDbtNuw27E6ICR7Zm10TnVtKHIuZXhwaXJlZF80MDEpfTwvc3Bhbj4KICAgICAg
ICAgICAgICA8c3BhbiBjbGFzcz0iYmFkZ2UgYi1kYW5nZXIiPtiu2LfYpzogJHtmbXROdW0oci5hcGlfZXJyb3JzKX08L3NwYW4+CiAgICAgICAgICAgIDwv
ZGl2PgogICAgICAgICAgPC9kaXY+CiAgICAgICAgYCkuam9pbignJyk7CiAgICAgIH0gZWxzZSBpZiAoc3RhdGUubG9nVGFiID09PSAnYXVkaXQnKSB7CiAg
ICAgICAgYm94LmlubmVySFRNTCA9IGxpc3QubWFwKHIgPT4gYAogICAgICAgICAgPGRpdiBjbGFzcz0ibG9nLWl0ZW0iPgogICAgICAgICAgICA8ZGl2IHN0
eWxlPSJkaXNwbGF5OmZsZXg7anVzdGlmeS1jb250ZW50OnNwYWNlLWJldHdlZW47Z2FwOjhweDtmbGV4LXdyYXA6d3JhcDsiPgogICAgICAgICAgICAgIDxz
dHJvbmc+8J+boCAke2VzYyhyLmFjdGlvbiB8fCAnLScpfTwvc3Ryb25nPgogICAgICAgICAgICAgIDxzcGFuIGNsYXNzPSJtb25vIGhpbnQiIHN0eWxlPSJt
YXJnaW46MDsiPiR7ZXNjKHIudGltZXN0YW1wIHx8ICctJyl9PC9zcGFuPgogICAgICAgICAgICA8L2Rpdj4KICAgICAgICAgICAgPGRpdiBzdHlsZT0iZm9u
dC1zaXplOjEyLjVweDttYXJnaW4tdG9wOjNweDsiPiR7ZXNjKHIuZGV0YWlsIHx8ICcnKX08L2Rpdj4KICAgICAgICAgICAgPGRpdiBjbGFzcz0iaGludCBt
b25vIiBzdHlsZT0ibWFyZ2luLXRvcDoycHg7Ij7Yp9iv2YXbjNmGOiAke2VzYyhyLmFkbWluX25hbWUgfHwgJycpfSAoJHtyLmFkbWluX2lkIHx8ICctJ30p
PC9kaXY+CiAgICAgICAgICA8L2Rpdj4KICAgICAgICBgKS5qb2luKCcnKTsKICAgICAgfSBlbHNlIHsKICAgICAgICBib3guaW5uZXJIVE1MID0gbGlzdC5t
YXAociA9PiBgCiAgICAgICAgICA8ZGl2IGNsYXNzPSJsb2ctaXRlbSI+CiAgICAgICAgICAgIDxkaXYgc3R5bGU9ImRpc3BsYXk6ZmxleDtqdXN0aWZ5LWNv
bnRlbnQ6c3BhY2UtYmV0d2VlbjtnYXA6OHB4O2ZsZXgtd3JhcDp3cmFwOyI+CiAgICAgICAgICAgICAgPHNwYW4gY2xhc3M9ImJhZGdlICR7ci5vayA/ICdi
LXN1Y2Nlc3MnIDogJ2ItZGFuZ2VyJ30iPiR7ci5vayA/ICfinIUg2YjYsdmI2K8g2YXZiNmB2YInIDogJ+KblO+4jyDYqtmE2KfYtCDZhtin2YXZiNmB2YIn
fSDCtyAke2VzYyhyLm1ldGhvZCB8fCAnLScpfTwvc3Bhbj4KICAgICAgICAgICAgICA8c3BhbiBjbGFzcz0ibW9ubyBoaW50IiBzdHlsZT0ibWFyZ2luOjA7
Ij4ke2VzYyhyLnRpbWVzdGFtcCB8fCAnLScpfTwvc3Bhbj4KICAgICAgICAgICAgPC9kaXY+CiAgICAgICAgICAgIDxkaXYgc3R5bGU9ImZvbnQtc2l6ZTox
Mi41cHg7bWFyZ2luLXRvcDo0cHg7Ij4ke2VzYyhyLmRldGFpbCB8fCAnJyl9IMK3IElQOiA8c3BhbiBjbGFzcz0ibW9ubyI+JHtlc2Moci5pcCB8fCAnLScp
fTwvc3Bhbj48L2Rpdj4KICAgICAgICAgIDwvZGl2PgogICAgICAgIGApLmpvaW4oJycpOwogICAgICB9CiAgICB9CgogICAgYXN5bmMgZnVuY3Rpb24gbG9n
b3V0Q3VycmVudCgpIHsKICAgICAgdHJ5IHsgYXdhaXQgYXBpRmV0Y2goJy9hcGkvYWRtaW4vYXV0aC9sb2dvdXQnLCB7IG1ldGhvZDogJ1BPU1QnIH0pOyB9
IGNhdGNoIChlKSB7fQogICAgICBzdGF0ZS50b2tlbiA9ICcnOwogICAgICBzZXNzaW9uU3RvcmFnZS5yZW1vdmVJdGVtKCdhZG1pbl93ZWJfdG9rZW4nKTsK
ICAgICAgc2hvd0F1dGhFcnJvcign2KjYpyDZhdmI2YHZgtuM2Kog2KfYsiDZvtmG2YQg2K7Yp9ix2Kwg2LTYr9uM2K8uINio2LHYp9uMINmI2LHZiNivINmF
2KzYr9ivINin2LIg2K/aqdmF2Ycg2LHYqNin2Kog2KfYs9iq2YHYp9iv2Ycg2qnZhtuM2K8uJywgJ/CfkYsnKTsKICAgIH0KCiAgICBhc3luYyBmdW5jdGlv
biBsb2dvdXRBbGxTZXNzaW9ucygpIHsKICAgICAgaWYgKCFjb25maXJtKCfZh9mF2Ycg2YbYtNiz2KrigIzZh9in24wg2YHYudin2YQg2YjYqCDYp9iv2YXb
jNmG4oCM2YfYpyDYqNiz2KrZhyDYtNmI2K/YnycpKSByZXR1cm47CiAgICAgIHRyeSB7CiAgICAgICAgYXdhaXQgYXBpRmV0Y2goJy9hcGkvYWRtaW4vYXV0
aC9sb2dvdXRfYWxsJywgeyBtZXRob2Q6ICdQT1NUJyB9KTsKICAgICAgICBzdGF0ZS50b2tlbiA9ICcnOwogICAgICAgIHNlc3Npb25TdG9yYWdlLnJlbW92
ZUl0ZW0oJ2FkbWluX3dlYl90b2tlbicpOwogICAgICAgIHNob3dBdXRoRXJyb3IoJ9iq2YXYp9mF24wg2YbYtNiz2KrigIzZh9in24wg2YHYudin2YQg2KjY
p9i32YQg2LTYr9mG2K8uJywgJ/CflJInKTsKICAgICAgfSBjYXRjaCAoZSkgeyB0b2FzdChlLm1lc3NhZ2UsICdlcnInKTsgfQogICAgfQoKICAgIGZ1bmN0
aW9uIGNvcHlUZXh0KHR4dCkgewogICAgICBpZiAobmF2aWdhdG9yLmNsaXBib2FyZCAmJiBuYXZpZ2F0b3IuY2xpcGJvYXJkLndyaXRlVGV4dCkgewogICAg
ICAgIG5hdmlnYXRvci5jbGlwYm9hcmQud3JpdGVUZXh0KHR4dCkudGhlbigoKSA9PiB0b2FzdCgn2qnZvtuMINi02K8nLCAnb2snKSkuY2F0Y2goKCkgPT4g
ZmFsbGJhY2tDb3B5KHR4dCkpOwogICAgICB9IGVsc2UgZmFsbGJhY2tDb3B5KHR4dCk7CiAgICB9CgogICAgZnVuY3Rpb24gZmFsbGJhY2tDb3B5KHR4dCkg
ewogICAgICBjb25zdCB0YSA9IGRvY3VtZW50LmNyZWF0ZUVsZW1lbnQoJ3RleHRhcmVhJyk7CiAgICAgIHRhLnZhbHVlID0gdHh0OyBkb2N1bWVudC5ib2R5
LmFwcGVuZENoaWxkKHRhKTsgdGEuc2VsZWN0KCk7CiAgICAgIHRyeSB7IGRvY3VtZW50LmV4ZWNDb21tYW5kKCdjb3B5Jyk7IHRvYXN0KCfaqdm+24wg2LTY
rycsICdvaycpOyB9IGNhdGNoIChlKSB7fQogICAgICB0YS5yZW1vdmUoKTsKICAgIH0KCiAgICAoZnVuY3Rpb24gaW5pdCgpIHsKICAgICAgY29uc3Qgc2F2
ZWRUaGVtZSA9IGxvY2FsU3RvcmFnZS5nZXRJdGVtKCdhZG1pbl90aGVtZScpOwogICAgICBpZiAoc2F2ZWRUaGVtZSA9PT0gJ2xpZ2h0JyB8fCBzYXZlZFRo
ZW1lID09PSAnZGFyaycpIGFwcGx5VGhlbWUoc2F2ZWRUaGVtZSwgZmFsc2UpOwogICAgICBib290QXV0aCgpOwogICAgfSkoKTsKICA8L3NjcmlwdD4KPC9i
b2R5Pgo8L2h0bWw+Cg==
"""
ADMIN_PANEL_HTML = base64.b64decode(ADMIN_PANEL_HTML_B64).decode("utf-8")


def _safe_int(val, default=0) -> int:
    try:
        s = clean_digits(str(val).strip())
        if s == "":
            return default
        return int(s)
    except Exception:
        return default


def _parse_expiry_dt(raw: str):
    s = (raw or "").strip()
    if not s:
        return None
    for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M", "%Y-%m-%dT%H:%M:%S", "%Y-%m-%dT%H:%M", "%Y-%m-%d"):
        try:
            dt = datetime.strptime(s, fmt)
            if fmt == "%Y-%m-%d":
                dt = dt.replace(hour=23, minute=59, second=59)
            return dt
        except ValueError:
            continue
    return None


def _normalize_expiry_str(raw: str) -> str:
    s = (raw or "").strip()
    if not s:
        return ""
    dt = _parse_expiry_dt(s)
    if not dt:
        return ""
    return dt.strftime("%Y-%m-%d %H:%M")


async def get_user_meta_fields(user_id: int) -> dict:
    try:
        data = await redis_client.hgetall(f"user_profile:{user_id}")
    except Exception:
        data = {}
    return {
        "name": (data.get("name") or f"کاربر {user_id}").strip(),
        "username": (data.get("username") or "").strip().lstrip("@"),
        "last_seen": data.get("last_seen") or "-",
        "first_seen": data.get("first_seen") or data.get("last_seen") or "-",
        "role_label": (data.get("role_label") or "").strip(),
        "expires_at": (data.get("expires_at") or "").strip(),
        "note": (data.get("note") or "").strip(),
    }


async def is_user_expired(user_id: int) -> bool:
    if is_admin(user_id):
        return False
    try:
        raw_exp = await redis_client.hget(f"user_profile:{user_id}", "expires_at")
    except Exception:
        return False
    dt = _parse_expiry_dt(raw_exp or "")
    if not dt:
        return False
    return datetime.now() > dt


async def get_default_user_perms() -> dict:
    perms = dict(DEFAULT_USER_PERMS)
    try:
        raw = await redis_client.get("settings:default_user_perms")
        if raw:
            parsed = json.loads(raw)
            if isinstance(parsed, dict):
                for k in DEFAULT_USER_PERMS:
                    if k in parsed:
                        perms[k] = bool(parsed[k])
    except Exception as e:
        logging.error(f"Error loading default_user_perms: {e}")
    return perms


async def set_default_user_perms(updates: dict) -> dict:
    current = await get_default_user_perms()
    for k in DEFAULT_USER_PERMS:
        if k in updates:
            v = updates[k]
            if isinstance(v, str):
                current[k] = v.strip().lower() in ("1", "true", "yes", "on")
            else:
                current[k] = bool(v)
    await redis_client.set("settings:default_user_perms", json.dumps(current, ensure_ascii=False))
    return current


async def get_user_raw_perms(user_id: int) -> dict:
    try:
        data = await redis_client.hgetall(f"user_perms:{user_id}")
    except Exception:
        data = {}
    out = {}
    for k in DEFAULT_USER_PERMS:
        v = data.get(k)
        if v in ("0", "1"):
            out[k] = v
    return out


async def set_user_raw_perms(user_id: int, perm_updates: dict) -> dict:
    if is_admin(user_id) or not isinstance(perm_updates, dict):
        return {}
    key = f"user_perms:{user_id}"
    for k, v in perm_updates.items():
        if k not in DEFAULT_USER_PERMS:
            continue
        if v is None or v == "" or str(v).strip().lower() == "default":
            await redis_client.hdel(key, k)
        elif v is True or str(v).strip().lower() in ("1", "true", "on", "allow"):
            await redis_client.hset(key, k, "1")
        elif v is False or str(v).strip().lower() in ("0", "false", "off", "deny"):
            await redis_client.hset(key, k, "0")
    return await get_user_raw_perms(user_id)


async def get_user_effective_perms(user_id: int, default_perms: dict = None) -> dict:
    if is_admin(user_id):
        return {k: True for k in DEFAULT_USER_PERMS}
    defs = dict(default_perms) if default_perms is not None else await get_default_user_perms()
    raw = await get_user_raw_perms(user_id)
    eff = {}
    for k, d_val in defs.items():
        if k in raw:
            eff[k] = (raw[k] == "1")
        else:
            eff[k] = bool(d_val)
    return eff


async def get_global_panel_settings() -> dict:
    disc_global_raw = await redis_client.get("settings:discount_global_enabled")
    disc_global = True if disc_global_raw is None else (str(disc_global_raw).strip() != "0")

    max_lines_raw = await redis_client.get("settings:default_discount_max_lines")
    max_lines = 100 if max_lines_raw is None else max(-1, _safe_int(max_lines_raw, 100))

    overflow_raw = (await redis_client.get("settings:discount_overflow_mode") or "reject").strip().lower()
    overflow_mode = overflow_raw if overflow_raw in ("reject", "truncate") else "reject"

    daily_raw = await redis_client.get("settings:default_discount_daily_lines")
    daily_lines = -1 if daily_raw is None else max(-1, _safe_int(daily_raw, -1))

    cd_raw = await redis_client.get("settings:default_discount_cooldown_sec")
    cooldown_sec = 0 if cd_raw is None else max(0, _safe_int(cd_raw, 0))

    maint = (await redis_client.get("settings:maintenance") == "1")
    max_creators = await get_max_link_creators()
    default_quota = await get_default_user_quota()

    ar_raw = await redis_client.get("settings:auto_refresh_interval")
    auto_refresh_interval = 43200 if ar_raw is None else max(0, _safe_int(ar_raw, 43200))

    po_raw = await redis_client.get("settings:post_order_auto_interval")
    post_order_auto_interval = 0 if po_raw is None else max(0, _safe_int(po_raw, 0))

    default_perms = await get_default_user_perms()
    return {
        "discount_global_enabled": disc_global,
        "default_discount_max_lines": max_lines,
        "discount_overflow_mode": overflow_mode,
        "default_discount_daily_lines": daily_lines,
        "default_discount_cooldown_sec": cooldown_sec,
        "maintenance": maint,
        "max_link_creators": max_creators,
        "default_user_quota": default_quota,
        "auto_refresh_interval": auto_refresh_interval,
        "post_order_auto_interval": post_order_auto_interval,
        "default_user_perms": default_perms,
    }


async def get_user_discount_config(user_id: int, g_settings: dict = None) -> tuple:
    """برگرداندن (custom_dict, effective_dict) برای محدودیت‌های چکر تخفیف کاربر"""
    gs = g_settings if g_settings is not None else await get_global_panel_settings()
    if is_admin(user_id):
        custom = {"max_lines": None, "daily_lines": None, "cooldown_sec": None}
        eff = {
            "max_lines": -1,
            "daily_lines": -1,
            "cooldown_sec": 0,
            "overflow_mode": gs["discount_overflow_mode"],
            "global_enabled": True,
        }
        return custom, eff

    raw = await redis_client.hgetall(f"user_perms:{user_id}")
    custom = {}
    for field, rkey in (
        ("max_lines", "discount_max_lines"),
        ("daily_lines", "discount_daily_lines"),
        ("cooldown_sec", "discount_cooldown_sec"),
    ):
        rv = raw.get(rkey)
        if rv is not None and str(rv).strip() != "":
            val = _safe_int(rv, -999999)
            if val != -999999:
                custom[field] = max(0, val) if field == "cooldown_sec" else max(-1, val)
            else:
                custom[field] = None
        else:
            custom[field] = None

    eff = {
        "max_lines": custom["max_lines"] if custom["max_lines"] is not None else gs["default_discount_max_lines"],
        "daily_lines": custom["daily_lines"] if custom["daily_lines"] is not None else gs["default_discount_daily_lines"],
        "cooldown_sec": custom["cooldown_sec"] if custom["cooldown_sec"] is not None else gs["default_discount_cooldown_sec"],
        "overflow_mode": gs["discount_overflow_mode"],
        "global_enabled": gs["discount_global_enabled"],
    }
    return custom, eff


async def set_user_discount_override(user_id: int, field_key: str, raw_val) -> None:
    if is_admin(user_id):
        return
    if field_key not in ("discount_max_lines", "discount_daily_lines", "discount_cooldown_sec"):
        return
    key = f"user_perms:{user_id}"
    if raw_val is None or str(raw_val).strip() == "":
        await redis_client.hdel(key, field_key)
        return
    val = _safe_int(raw_val, -999999)
    if val == -999999:
        return
    val = max(0, val) if field_key == "discount_cooldown_sec" else max(-1, val)
    await redis_client.hset(key, field_key, str(val))


def _today_key_suffix() -> str:
    return datetime.now().strftime("%Y-%m-%d")


async def get_user_discount_usage(user_id: int) -> dict:
    today_key = f"user_usage_daily:{user_id}:{_today_key_suffix()}"
    tot_key = f"user_usage:{user_id}"
    try:
        d_map = await redis_client.hgetall(today_key)
        t_map = await redis_client.hgetall(tot_key)
    except Exception:
        d_map, t_map = {}, {}
    return {
        "today_lines": max(0, _safe_int(d_map.get("lines", 0), 0)),
        "today_runs": max(0, _safe_int(d_map.get("runs", 0), 0)),
        "today_hits": max(0, _safe_int(d_map.get("hits", 0), 0)),
        "total_lines": max(0, _safe_int(t_map.get("total_lines", 0), 0)),
        "total_runs": max(0, _safe_int(t_map.get("total_runs", 0), 0)),
        "total_hits": max(0, _safe_int(t_map.get("total_hits", 0), 0)),
        "last_at": t_map.get("last_at") or "",
        "last_ts": max(0, _safe_int(t_map.get("last_ts", 0), 0)),
    }


async def record_user_discount_usage(user_id: int, lines_checked: int, hits: int) -> None:
    if not user_id or lines_checked <= 0:
        return
    try:
        now_str = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        now_ts = int(time.time())
        today_key = f"user_usage_daily:{user_id}:{_today_key_suffix()}"
        tot_key = f"user_usage:{user_id}"
        await redis_client.hincrby(today_key, "lines", int(lines_checked))
        await redis_client.hincrby(today_key, "runs", 1)
        if hits > 0:
            await redis_client.hincrby(today_key, "hits", int(hits))
        await redis_client.expire(today_key, 35 * 86400)

        await redis_client.hincrby(tot_key, "total_lines", int(lines_checked))
        await redis_client.hincrby(tot_key, "total_runs", 1)
        if hits > 0:
            await redis_client.hincrby(tot_key, "total_hits", int(hits))
        await redis_client.hset(tot_key, mapping={"last_at": now_str, "last_ts": str(now_ts)})
    except Exception as e:
        logging.error(f"Error recording discount usage for {user_id}: {e}")


async def check_user_feature_access(user_id: int, perm_key: str) -> tuple:
    """بررسی جامع مجوز کاربر برای یک قابلیت مشخص. خروجی: (allowed: bool, html_reason: str)"""
    if is_admin(user_id):
        return True, ""
    if await is_user_blocked(user_id):
        return False, "🚫 <b>حساب کاربری شما مسدود شده است.</b>"
    if await is_user_expired(user_id):
        meta = await get_user_meta_fields(user_id)
        return False, (
            "⌛ <b>مهلت اشتراک / دسترسی شما به پایان رسیده است.</b>\n"
            f"📅 تاریخ انقضا: <code>{html.escape(meta['expires_at'])}</code>\n"
            "برای تمدید با مدیریت تماس بگیرید."
        )
    if not await redis_client.sismember("authorized_users", str(user_id)):
        return False, "🔒 <b>دسترسی شما هنوز توسط مدیریت تایید نشده است.</b>"
    if await redis_client.get("settings:maintenance") == "1":
        return False, "⛔️ سیستم در حال حاضر موقتاً در حالت تعمیرات و غیرفعال است."

    if perm_key == "can_discount_check":
        gs = await get_global_panel_settings()
        if not gs["discount_global_enabled"]:
            return False, "⛔️ <b>چکر تخفیف هم‌اکنون به‌صورت سراسری توسط مدیریت غیرفعال شده است.</b>"

    eff = await get_user_effective_perms(user_id)
    if not eff.get(perm_key, False):
        lbl = PERM_LABELS_FA.get(perm_key, perm_key)
        return False, (
            f"⛔️ <b>دسترسی شما به بخش «{html.escape(lbl)}» غیرفعال است.</b>\n"
            "در صورت نیاز، برای فعال‌سازی با مدیریت تماس بگیرید."
        )
    return True, ""


async def check_user_discount_limits(user_id: int, requested_count: int) -> tuple:
    """
    بررسی سقف هر اجرا، سقف روزانه و فاصله زمانی (Cooldown) چکر تخفیف.
    خروجی: (allowed: bool, allowed_count: int, message_html: str)
    """
    if is_admin(user_id):
        return True, requested_count, ""

    ok_feat, feat_msg = await check_user_feature_access(user_id, "can_discount_check")
    if not ok_feat:
        return False, 0, feat_msg

    gs = await get_global_panel_settings()
    _, eff = await get_user_discount_config(user_id, gs)
    usage = await get_user_discount_usage(user_id)

    # ۱. بررسی فاصله زمانی بین دو اجرا
    cd = eff["cooldown_sec"]
    if cd > 0 and usage["last_ts"] > 0:
        elapsed = int(time.time()) - usage["last_ts"]
        if elapsed < cd:
            wait_sec = cd - elapsed
            m, s = divmod(wait_sec, 60)
            wait_lbl = f"{m} دقیقه و {s} ثانیه" if m > 0 else f"{s} ثانیه"
            return False, 0, (
                "⏳ <b>محدودیت فاصله زمانی چکر تخفیف</b>\n"
                "━━━━━━━━━━━━━━━━━━━━\n"
                f"لطفاً <code>{wait_lbl}</code> دیگر صبر کنید و سپس دوباره اقدام نمایید."
            )

    notices = []
    allowed_count = requested_count
    overflow = eff["overflow_mode"]

    # ۲. بررسی سقف تعداد خط در هر نوبت (پیش‌فرض ۱۰۰ خط)
    max_lines = eff["max_lines"]
    if max_lines == 0:
        return False, 0, "⛔️ <b>سقف بررسی چکر تخفیف شما صفر تنظیم شده است.</b>"
    if max_lines > 0 and allowed_count > max_lines:
        if overflow == "truncate":
            notices.append(
                f"✂️ از <code>{requested_count}</code> خط ارسالی، مطابق سقف هر اجرا فقط <code>{max_lines}</code> خط اول بررسی می‌شود."
            )
            allowed_count = max_lines
        else:
            return False, 0, (
                "⛔️ <b>تعداد خطوط ارسالی بیش از حد مجاز است!</b>\n"
                "━━━━━━━━━━━━━━━━━━━━\n"
                f"📥 تعداد خطوط ارسالی شما: <code>{requested_count}</code> خط\n"
                f"🎯 حداکثر مجاز در هر نوبت: <code>{max_lines}</code> خط\n\n"
                f"💡 لطفاً لیست یا فایل خود را در دسته‌های حداکثر <b>{max_lines} تایی</b> ارسال کنید."
            )

    # ۳. بررسی سقف روزانه
    daily_lines = eff["daily_lines"]
    if daily_lines == 0:
        return False, 0, "⛔️ <b>سقف روزانه چکر تخفیف شما صفر تنظیم شده است.</b>"
    if daily_lines > 0:
        rem_today = max(0, daily_lines - usage["today_lines"])
        if rem_today <= 0:
            return False, 0, (
                "⛔️ <b>سقف روزانه چکر تخفیف شما تکمیل شده است!</b>\n"
                "━━━━━━━━━━━━━━━━━━━━\n"
                f"📊 مصرف امروز: <code>{usage['today_lines']}</code> از <code>{daily_lines}</code> خط\n"
                "فردا مجدداً سهمیه روزانه شما بازنشانی می‌شود."
            )
        if allowed_count > rem_today:
            if overflow == "truncate":
                notices.append(
                    f"✂️ به دلیل باقی‌مانده سهمیه روزانه، فقط <code>{rem_today}</code> خط بررسی می‌شود "
                    f"(مصرف امروز: <code>{usage['today_lines']}/{daily_lines}</code>)."
                )
                allowed_count = rem_today
            else:
                return False, 0, (
                    "⛔️ <b>تعداد خطوط بیشتر از سهمیه باقی‌مانده امروز شماست!</b>\n"
                    "━━━━━━━━━━━━━━━━━━━━\n"
                    f"📥 خطوط ارسالی: <code>{allowed_count}</code> خط\n"
                    f"📊 باقی‌مانده امروز: <code>{rem_today}</code> از <code>{daily_lines}</code> خط\n\n"
                    f"💡 لطفاً حداکثر <b>{rem_today}</b> خط ارسال نمایید."
                )

    return True, allowed_count, "\n".join(notices)


async def _persist_refreshed_token_scoped(executor_uid: int, phone: str, local_lid: str, acc_tok: str, ref_tok: str, data: dict):
    """ذخیره توکن تازه‌سازی‌شده با حفظ ایزوله‌سازی دیتابیس بین کاربران عادی و دیتابیس اصلی"""
    if is_admin(executor_uid):
        if phone:
            await redis_client.hset(f"account:{phone}", mapping={"access_token": acc_tok, "refresh_token": ref_tok or ""})
        if local_lid:
            await redis_client.set(f"acc_link:{local_lid}", json.dumps(data, ensure_ascii=False))
        return
    if local_lid:
        await redis_client.set(f"acc_link:{local_lid}", json.dumps(data, ensure_ascii=False))
    if phone:
        u_acc_key = f"user_db:{executor_uid}:account:{phone}"
        if await redis_client.exists(u_acc_key):
            await redis_client.hset(u_acc_key, mapping={"access_token": acc_tok, "refresh_token": ref_tok or ""})


async def _resolve_link_scoped(
    executor_uid: int,
    phone: str,
    orig_url: str,
    phone_to_latest_link: dict,
    data: dict,
    create_if_missing: bool = False,
) -> str:
    """یافتن یا ساخت لینک خروجی بدون افشای لینک‌های دیتابیس عمومی برای کاربران عادی"""
    if is_admin(executor_uid):
        link_out = orig_url or phone_to_latest_link.get(phone) or (await redis_client.get(f"phone_active_link:{phone}") if phone else "")
        if not link_out and create_if_missing:
            lid = await generate_unique_link_id(0)
            await redis_client.set(f"acc_link:{lid}", json.dumps(data, ensure_ascii=False))
            link_out = f"{WEB_DOMAIN}/acc/{lid}"
            if phone:
                await redis_client.set(f"phone_active_link:{phone}", link_out)
        return link_out or ""

    link_out = orig_url or phone_to_latest_link.get(phone) or (await get_user_phone_link(executor_uid, phone) if phone else "")
    if not link_out and create_if_missing:
        lid = await generate_unique_link_id(executor_uid)
        await redis_client.set(f"acc_link:{lid}", json.dumps(data, ensure_ascii=False))
        link_out = f"{WEB_DOMAIN}/acc/{lid}"
    return link_out or ""


async def get_discount_collector_hint(user_id: int) -> str:
    if is_admin(user_id):
        return "\n👑 <b>سقف بررسی شما:</b> <code>نامحدود (مدیر)</code>"
    gs = await get_global_panel_settings()
    _, eff = await get_user_discount_config(user_id, gs)
    usage = await get_user_discount_usage(user_id)
    max_lbl = "نامحدود ♾" if eff["max_lines"] < 0 else f"{eff['max_lines']} خط در هر نوبت"
    parts = [f"\n🎯 <b>سقف مجاز بررسی:</b> <code>{max_lbl}</code>"]
    if eff["daily_lines"] >= 0:
        rem = max(0, eff["daily_lines"] - usage["today_lines"])
        parts.append(f"📊 <b>سهمیه امروز:</b> <code>{usage['today_lines']}</code> از <code>{eff['daily_lines']}</code> (باقی‌مانده: <code>{rem}</code>)")
    if eff["cooldown_sec"] > 0:
        parts.append(f"⏳ <b>فاصله بین هر اجرا:</b> <code>{eff['cooldown_sec']} ثانیه</code>")
    if eff["overflow_mode"] == "truncate" and eff["max_lines"] > 0:
        parts.append(f"✂️ در صورت ارسال بیش از سقف، فقط <code>{eff['max_lines']}</code> خط اول بررسی می‌شود.")
    return "\n".join(parts)


async def get_discount_collector_keyboard_for_user(user_id: int, queue: list):
    zip_cnt = sum(1 for x in queue if x['kind'] == 'zip')
    doc_cnt = sum(1 for x in queue if x['kind'] in ('txt', 'json'))
    url_cnt = sum(len(x.get('urls', [])) for x in queue if x['kind'] == 'urls')
    phone_cnt = sum(len(x.get('phones', [])) for x in queue if x['kind'] == 'phones')
    base_markup = get_batch_collector_keyboard('user_discount_check', zip_cnt, doc_cnt, url_cnt, phone_cnt)
    rows = [list(r) for r in base_markup.inline_keyboard]
    if not queue:
        iso_cnt = await redis_client.hlen(f"user_db:{user_id}:links")
        if iso_cnt > 0:
            rows.insert(0, [InlineKeyboardButton(f"📂 بررسی لینک‌های اختصاصی خودم ({iso_cnt})", callback_data="user_discount_my_links")])
    return InlineKeyboardMarkup(rows)


def get_panel_launch_buttons() -> list:
    """دکمه‌های باز کردن پنل وب/مینی‌اپ تلگرام (فقط برای ادمین)"""
    rows = []
    if WEB_DOMAIN.lower().startswith("https://"):
        rows.append([
            InlineKeyboardButton("📱 باز کردن پنل وب مدیریت (مینی‌اپ)", web_app=WebAppInfo(url=f"{WEB_DOMAIN}/admin"))
        ])
    rows.append([
        InlineKeyboardButton("🔑 لینک ورود یک‌بارمصرف مرورگر (۵ دقیقه)", callback_data="admin_web_magic_link")
    ])
    return rows


async def get_main_keyboard_for_user(user_id: int, active_tag_name=None):
    """ساخت منوی اصلی پویا بر اساس دسترسی‌های فعال هر کاربر"""
    admin_flag = is_admin(user_id)
    gs = await get_global_panel_settings()
    eff = await get_user_effective_perms(user_id, gs["default_user_perms"])
    keyboard = []

    if admin_flag or eff.get("can_login"):
        keyboard.append([InlineKeyboardButton("🔐 ورود به حساب کاربری و ساخت لینک", callback_data="user_login")])

    if admin_flag or (gs["discount_global_enabled"] and eff.get("can_discount_check")):
        if admin_flag:
            disc_lbl = "🎫 چکر تخفیف فایل / لینک (نامحدود)"
        else:
            _, d_eff = await get_user_discount_config(user_id, gs)
            cap_txt = "نامحدود" if d_eff["max_lines"] < 0 else f"حداکثر {d_eff['max_lines']} خط"
            disc_lbl = f"🎫 چکر تخفیف ({cap_txt})"
        keyboard.append([InlineKeyboardButton(disc_lbl, callback_data="admin_zip_discount")])

    if admin_flag or eff.get("can_my_links"):
        keyboard.append([InlineKeyboardButton("📂 لینک‌های اختصاصی من", callback_data="my_isolated_links")])

    if not admin_flag:
        extras = []
        if eff.get("can_order_check"):
            extras.append(InlineKeyboardButton("🛒 استعلام سابقه خرید", callback_data="admin_orders_user"))
        if eff.get("can_zip_to_link"):
            extras.append(InlineKeyboardButton("📦 تبدیل ZIP به لینک", callback_data="admin_zip_to_link"))
        if eff.get("can_profile_update"):
            extras.append(InlineKeyboardButton("👤 بروزرسانی پروفایل", callback_data="admin_profile_user"))
        if eff.get("can_token_exp"):
            extras.append(InlineKeyboardButton("⏳ بررسی انقضای توکن", callback_data="admin_token_exp_user"))
        if eff.get("can_address_tools"):
            extras.append(InlineKeyboardButton("📍 ساخت آدرس", callback_data="admin_addr_user"))
        if eff.get("can_search"):
            extras.append(InlineKeyboardButton("🔎 جستجو در لینک‌های من", callback_data="search_links"))
        for i in range(0, len(extras), 2):
            keyboard.append(extras[i:i + 2])
        if eff.get("can_tags"):
            tag_lbl = f"🏷 برچسب: {active_tag_name}" if active_tag_name else "🏷 تنظیم برچسب نشست"
            keyboard.append([
                InlineKeyboardButton(tag_lbl, callback_data="set_tag"),
                InlineKeyboardButton("📁 برچسب‌های من", callback_data="my_tags"),
            ])
    else:
        keyboard.append([InlineKeyboardButton("🎛 داشبورد مدیریت و اتوماسیون", callback_data="admin_panel")])
        if WEB_DOMAIN.lower().startswith("https://"):
            keyboard.append([InlineKeyboardButton("📱 پنل وب مدیریت (مینی‌اپ)", web_app=WebAppInfo(url=f"{WEB_DOMAIN}/admin"))])

    return InlineKeyboardMarkup(keyboard)


async def append_admin_audit(admin_info: dict, action: str, detail: str) -> None:
    try:
        rec = {
            "timestamp": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
            "admin_id": admin_info.get("id", 0),
            "admin_name": admin_info.get("name", "مدیر"),
            "action": action,
            "detail": detail,
        }
        await redis_client.lpush("logs:admin_audit", json.dumps(rec, ensure_ascii=False))
        await redis_client.ltrim("logs:admin_audit", 0, 299)
    except Exception as e:
        logging.error(f"Error writing admin audit log: {e}")


async def append_security_log(ok: bool, method: str, detail: str, ip: str = "-") -> None:
    try:
        rec = {
            "timestamp": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
            "ok": bool(ok),
            "method": method,
            "detail": detail,
            "ip": ip or "-",
        }
        await redis_client.lpush("logs:security_audit", json.dumps(rec, ensure_ascii=False))
        await redis_client.ltrim("logs:security_audit", 0, 299)
    except Exception as e:
        logging.error(f"Error writing security audit log: {e}")


def _get_client_ip(request) -> str:
    fwd = request.headers.get("X-Forwarded-For", "").split(",")[0].strip()
    if fwd:
        return fwd[:64]
    xri = request.headers.get("X-Real-IP", "").strip()
    if xri:
        return xri[:64]
    return (request.remote or "unknown")[:64]


def _is_https_request(request) -> bool:
    if getattr(request, "scheme", "") == "https":
        return True
    proto = request.headers.get("X-Forwarded-Proto", "").split(",")[0].strip().lower()
    if proto == "https":
        return True
    return WEB_DOMAIN.lower().startswith("https://")


async def _is_auth_rate_limited(ip: str) -> bool:
    try:
        cnt = await redis_client.get(f"web_auth_rl:{ip}")
        return _safe_int(cnt, 0) >= WEB_AUTH_RL_MAX
    except Exception:
        return False


async def _record_auth_failure(ip: str) -> None:
    try:
        key = f"web_auth_rl:{ip}"
        val = await redis_client.incr(key)
        if val == 1:
            await redis_client.expire(key, WEB_AUTH_RL_WINDOW)
    except Exception:
        pass


def verify_telegram_init_data(init_data: str, bot_token: str, max_age: int = WEB_INITDATA_MAX_AGE) -> tuple:
    """اعتبارسنجی رسمی HMAC-SHA256 داده initData مینی‌اپ تلگرام"""
    if not init_data or not bot_token:
        return False, None, "اطلاعات احراز هویت ناقص است."
    try:
        pairs = parse_qsl(init_data, keep_blank_values=True, strict_parsing=False)
    except Exception:
        return False, None, "ساختار initData نامعتبر است."
    data = dict(pairs)
    received_hash = data.pop("hash", "")
    if not received_hash:
        return False, None, "امضای امنیتی تلگرام (hash) یافت نشد."

    data_check_string = "\n".join(f"{k}={v}" for k, v in sorted(data.items(), key=lambda kv: kv[0]))
    secret_key = hmac.new(b"WebAppData", bot_token.encode("utf-8"), hashlib.sha256).digest()
    computed_hash = hmac.new(secret_key, data_check_string.encode("utf-8"), hashlib.sha256).hexdigest()

    if not hmac.compare_digest(computed_hash.lower(), received_hash.strip().lower()):
        return False, None, "امضای امنیتی تلگرام نامعتبر است."

    auth_date = _safe_int(data.get("auth_date", ""), -1)
    now_ts = int(time.time())
    if auth_date <= 0:
        return False, None, "زمان احراز هویت (auth_date) نامعتبر است."
    if now_ts - auth_date > max_age or auth_date - now_ts > 120:
        return False, None, "نشست مینی‌اپ منقضی شده است؛ لطفاً پنل را دوباره از داخل تلگرام باز کنید."

    raw_user = data.get("user", "")
    try:
        user_obj = json.loads(raw_user) if raw_user else None
    except Exception:
        user_obj = None
    if not isinstance(user_obj, dict) or not str(user_obj.get("id", "")).isdigit():
        return False, None, "شناسه کاربر تلگرام در initData یافت نشد."

    uid = int(user_obj["id"])
    first = (user_obj.get("first_name") or "").strip()
    last = (user_obj.get("last_name") or "").strip()
    full_name = f"{first} {last}".strip() or f"ادمین {uid}"
    return True, {
        "id": uid,
        "name": full_name,
        "username": (user_obj.get("username") or "").strip(),
    }, ""


async def create_admin_magic_link(tg_user) -> str:
    """تولید لینک یک‌بارمصرف و زمان‌دار (۵ دقیقه) برای ورود ادمین در مرورگر"""
    token = secrets.token_urlsafe(32)
    payload = {
        "id": int(tg_user.id),
        "name": (getattr(tg_user, "full_name", None) or f"ادمین {tg_user.id}").strip(),
        "username": (getattr(tg_user, "username", None) or "").strip(),
        "created_at": int(time.time()),
    }
    await redis_client.setex(f"web_magic:{token}", WEB_MAGIC_TTL, json.dumps(payload, ensure_ascii=False))
    return f"{WEB_DOMAIN}/admin?token={token}"


async def _create_admin_web_session(admin_info: dict, method: str) -> str:
    sid = secrets.token_urlsafe(32)
    payload = {
        "id": int(admin_info["id"]),
        "name": admin_info.get("name") or f"ادمین {admin_info['id']}",
        "username": admin_info.get("username") or "",
        "method": method,
        "created_at": int(time.time()),
    }
    await redis_client.setex(f"web_session:{sid}", WEB_SESSION_TTL, json.dumps(payload, ensure_ascii=False))
    return sid


def _extract_session_token(request) -> str:
    auth_hdr = request.headers.get("Authorization", "").strip()
    if auth_hdr.lower().startswith("bearer "):
        tok = auth_hdr[7:].strip()
        if tok:
            return tok
    return (request.cookies.get("admin_session") or "").strip()


async def require_admin_session(request) -> tuple:
    """بررسی نشست فعال وب و عضویت زنده در ADMIN_IDS. خروجی: (admin_dict|None, sid, error_response|None)"""
    sid = _extract_session_token(request)
    if not sid:
        return None, "", web.json_response({"error": "نیاز به احراز هویت ادمین است."}, status=401)
    raw = await redis_client.get(f"web_session:{sid}")
    if not raw:
        return None, "", web.json_response({"error": "نشست منقضی شده یا نامعتبر است."}, status=401)
    try:
        sess = json.loads(raw)
        uid = int(sess.get("id", 0))
    except Exception:
        await redis_client.delete(f"web_session:{sid}")
        return None, "", web.json_response({"error": "نشست نامعتبر است."}, status=401)
    if not is_admin(uid):
        await redis_client.delete(f"web_session:{sid}")
        await append_security_log(False, "session", f"نشست کاربر غیرادمین {uid} ابطال شد", _get_client_ip(request))
        return None, "", web.json_response({"error": "دسترسی مدیریت برای این حساب وجود ندارد."}, status=403)
    return sess, sid, None


async def build_admin_user_dto(user_id: int, g_settings: dict = None) -> dict:
    gs = g_settings if g_settings is not None else await get_global_panel_settings()
    admin_flag = is_admin(user_id)
    meta = await get_user_meta_fields(user_id)
    q_info = await get_user_quota_info(user_id)
    raw_auth = True if admin_flag else bool(await redis_client.sismember("authorized_users", str(user_id)))
    blocked = False if admin_flag else bool(q_info["blocked"])
    expired = False if admin_flag else await is_user_expired(user_id)
    effective_auth = True if admin_flag else (raw_auth and not blocked and not expired)

    raw_perms = {} if admin_flag else await get_user_raw_perms(user_id)
    eff_perms = await get_user_effective_perms(user_id, gs["default_user_perms"])
    disc_custom, disc_eff = await get_user_discount_config(user_id, gs)
    usage = await get_user_discount_usage(user_id)

    return {
        "user_id": int(user_id),
        "name": meta["name"],
        "username": meta["username"],
        "last_seen": meta["last_seen"],
        "is_admin": admin_flag,
        "authorized": effective_auth,
        "blocked": blocked,
        "is_expired": expired,
        "expires_at": meta["expires_at"],
        "role_label": meta["role_label"],
        "note": meta["note"],
        "is_creator": bool(q_info["is_creator"]),
        "used": int(q_info["used"]),
        "limit": -1 if admin_flag else int(q_info["limit"]),
        "remaining": -1 if admin_flag else int(q_info["remaining"]),
        "is_custom": False if admin_flag else bool(q_info["is_custom"]),
        "isolated_count": int(q_info["isolated_count"]),
        "raw_perms": raw_perms,
        "default_perms": gs["default_user_perms"],
        "effective_perms": eff_perms,
        "discount_custom": disc_custom,
        "discount_effective": {
            "max_lines": disc_eff["max_lines"],
            "daily_lines": disc_eff["daily_lines"],
            "cooldown_sec": disc_eff["cooldown_sec"],
        },
        "usage": {
            "today_lines": usage["today_lines"],
            "today_runs": usage["today_runs"],
            "today_hits": usage["today_hits"],
            "total_lines": usage["total_lines"],
            "total_runs": usage["total_runs"],
            "total_hits": usage["total_hits"],
            "last_at": usage["last_at"],
        },
    }


async def _get_pending_requests_list() -> list:
    items = []
    try:
        raw_map = await redis_client.hgetall("pending_access_requests")
        for uid_s, raw_v in raw_map.items():
            if not str(uid_s).isdigit():
                continue
            uid = int(uid_s)
            if is_admin(uid) or await redis_client.sismember("authorized_users", str(uid)):
                await redis_client.hdel("pending_access_requests", str(uid))
                continue
            try:
                rec = json.loads(raw_v)
            except Exception:
                rec = {}
            prof = await get_user_meta_fields(uid)
            items.append({
                "user_id": uid,
                "name": rec.get("name") or prof["name"],
                "username": rec.get("username") or prof["username"],
                "requested_at": rec.get("requested_at") or prof["last_seen"] or "-",
            })
        # همگام‌سازی کلیدهای قدیمی pending_access_req:* اگر هنوز منقضی نشده‌اند
        known_ids = {x["user_id"] for x in items}
        legacy_keys = await redis_client.keys("pending_access_req:*")
        for lk in legacy_keys:
            tail = lk.replace("pending_access_req:", "").strip()
            if tail.isdigit() and int(tail) not in known_ids:
                uid = int(tail)
                if not is_admin(uid) and not await redis_client.sismember("authorized_users", str(uid)):
                    prof = await get_user_meta_fields(uid)
                    items.append({
                        "user_id": uid,
                        "name": prof["name"],
                        "username": prof["username"],
                        "requested_at": prof["last_seen"] or "-",
                    })
    except Exception as e:
        logging.error(f"Error loading pending requests: {e}")
    items.sort(key=lambda x: x.get("requested_at") or "", reverse=True)
    return items


async def _get_web_redis_stats() -> dict:
    try:
        mem_info = await redis_client.info("memory")
        used = int(mem_info.get("used_memory", 0) or 0)
        maxmem = int(mem_info.get("maxmemory", 0) or 0)
        if maxmem <= 0:
            maxmem = int(os.environ.get("REDIS_MAX_MEMORY_MB", "512")) * 1024 * 1024
        rem = max(0, maxmem - used)
        pct = round((used / maxmem) * 100.0, 2) if maxmem > 0 else 0.0
        dbsize = int(await redis_client.dbsize())
        return {
            "used_human": format_bytes(used),
            "remaining_human": format_bytes(rem),
            "limit_human": format_bytes(maxmem),
            "usage_pct": pct,
            "dbsize": dbsize,
        }
    except Exception:
        return {
            "used_human": "-",
            "remaining_human": "-",
            "limit_human": "-",
            "usage_pct": 0.0,
            "dbsize": 0,
        }


async def _read_json_list(key: str, limit: int = 120) -> list:
    out = []
    try:
        raw_items = await redis_client.lrange(key, 0, limit - 1)
        for ri in raw_items:
            try:
                obj = json.loads(ri)
                if isinstance(obj, dict):
                    out.append(obj)
            except Exception:
                pass
    except Exception:
        pass
    return out


async def _parse_request_json(request) -> tuple:
    try:
        body = await request.json()
        if not isinstance(body, dict):
            return None, web.json_response({"error": "بدنه JSON باید یک آبجکت باشد."}, status=400)
        return body, None
    except Exception:
        return None, web.json_response({"error": "فرمت JSON درخواست نامعتبر است."}, status=400)


def _parse_uid_param(request) -> tuple:
    raw = (request.match_info.get("uid") or "").strip()
    if not raw.isdigit() or int(raw) <= 0:
        return 0, web.json_response({"error": "شناسه عددی کاربر نامعتبر است."}, status=400)
    return int(raw), None


async def _notify_user_safe(user_id: int, text_html: str, include_menu: bool = False) -> bool:
    if not RUNTIME_BOT:
        return False
    try:
        kb = await get_main_keyboard_for_user(user_id) if include_menu else None
        await RUNTIME_BOT.send_message(
            chat_id=user_id,
            text=text_html[:4050],
            reply_markup=kb,
            parse_mode="HTML",
            disable_web_page_preview=True,
        )
        return True
    except Exception as e:
        logging.warning(f"Failed notifying user {user_id}: {e}")
        return False


def _set_session_cookie(resp, request, sid: str):
    resp.set_cookie(
        "admin_session",
        sid,
        max_age=WEB_SESSION_TTL,
        httponly=True,
        secure=_is_https_request(request),
        samesite="Lax",
        path="/",
    )


@web.middleware
async def admin_security_headers_middleware(request, handler):
    try:
        resp = await handler(request)
    except web.HTTPException as exc:
        resp = exc
    path = getattr(request, "path", "") or ""
    resp.headers["X-Content-Type-Options"] = "nosniff"
    resp.headers["Referrer-Policy"] = "no-referrer"
    if path.startswith("/admin") or path.startswith("/panel") or path.startswith("/api/admin"):
        resp.headers["Cache-Control"] = "no-store, no-cache, must-revalidate"
        resp.headers["Pragma"] = "no-cache"
    if path == "/admin" or path.startswith("/admin/"):
        resp.headers["Content-Security-Policy"] = (
            "frame-ancestors 'self' https://web.telegram.org https://*.telegram.org;"
        )
    return resp


# --- هندلرهای HTTP پنل مدیریت ---

async def web_handler_admin_page(request):
    return web.Response(text=ADMIN_PANEL_HTML, content_type="text/html", charset="utf-8")


async def web_handler_panel_redirect(request):
    qs = request.query_string
    target = f"/admin?{qs}" if qs else "/admin"
    raise web.HTTPFound(target)


async def web_api_auth_telegram(request):
    ip = _get_client_ip(request)
    if await _is_auth_rate_limited(ip):
        return web.json_response({"error": "تعداد تلاش‌های ناموفق زیاد است. چند دقیقه بعد امتحان کنید."}, status=429)
    body, err = await _parse_request_json(request)
    if err:
        return err
    init_data = str(body.get("initData") or "")
    token = RUNTIME_BOT_TOKEN or os.environ.get("BOT_TOKEN", "")
    ok, user_info, reason = verify_telegram_init_data(init_data, token)
    if not ok:
        await _record_auth_failure(ip)
        await append_security_log(False, "telegram_webapp", reason, ip)
        return web.json_response({"error": reason}, status=401)
    if not is_admin(user_info["id"]):
        await _record_auth_failure(ip)
        await append_security_log(
            False,
            "telegram_webapp",
            f"تلاش غیرمجاز کاربر {user_info['name']} ({user_info['id']})",
            ip,
        )
        return web.json_response({"error": "⛔️ دسترسی فقط برای ادمین‌های ربات مجاز است."}, status=403)

    sid = await _create_admin_web_session(user_info, "telegram_webapp")
    await append_security_log(True, "telegram_webapp", f"ورود {user_info['name']} ({user_info['id']})", ip)
    resp = web.json_response({"ok": True, "token": sid, "admin": user_info})
    _set_session_cookie(resp, request, sid)
    return resp


async def web_api_auth_magic(request):
    ip = _get_client_ip(request)
    if await _is_auth_rate_limited(ip):
        return web.json_response({"error": "تعداد تلاش‌های ناموفق زیاد است. چند دقیقه بعد امتحان کنید."}, status=429)
    body, err = await _parse_request_json(request)
    if err:
        return err
    magic = str(body.get("token") or "").strip()
    if not magic or len(magic) < 16:
        await _record_auth_failure(ip)
        await append_security_log(False, "magic_link", "توکن ورود کوتاه یا نامعتبر", ip)
        return web.json_response({"error": "لینک ورود نامعتبر است."}, status=401)

    mkey = f"web_magic:{magic}"
    async with _magic_token_lock:
        if hasattr(redis_client, "getdel"):
            try:
                raw = await redis_client.getdel(mkey)
            except Exception:
                raw = await redis_client.get(mkey)
                if raw is not None:
                    await redis_client.delete(mkey)
        else:
            raw = await redis_client.get(mkey)
            if raw is not None:
                await redis_client.delete(mkey)

    if not raw:
        await _record_auth_failure(ip)
        await append_security_log(False, "magic_link", "توکن ورود منقضی یا قبلاً مصرف شده است", ip)
        return web.json_response({"error": "این لینک ورود یک‌بارمصرف منقضی یا قبلاً استفاده شده است."}, status=401)

    try:
        user_info = json.loads(raw)
        uid = int(user_info.get("id", 0))
    except Exception:
        return web.json_response({"error": "داده لینک ورود نامعتبر است."}, status=401)

    if not is_admin(uid):
        await _record_auth_failure(ip)
        await append_security_log(False, "magic_link", f"تلاش غیرمجاز کاربر {uid}", ip)
        return web.json_response({"error": "⛔️ دسترسی فقط برای ادمین‌های ربات مجاز است."}, status=403)

    admin_obj = {
        "id": uid,
        "name": user_info.get("name") or f"ادمین {uid}",
        "username": user_info.get("username") or "",
    }
    sid = await _create_admin_web_session(admin_obj, "magic_link")
    await append_security_log(True, "magic_link", f"ورود مرورگر {admin_obj['name']} ({uid})", ip)
    resp = web.json_response({"ok": True, "token": sid, "admin": admin_obj})
    _set_session_cookie(resp, request, sid)
    return resp


async def web_api_auth_me(request):
    admin, _, err = await require_admin_session(request)
    if err:
        return err
    return web.json_response({"ok": True, "admin": {"id": admin["id"], "name": admin["name"], "username": admin.get("username", "")}})


async def web_api_auth_logout(request):
    sid = _extract_session_token(request)
    if sid:
        await redis_client.delete(f"web_session:{sid}")
    resp = web.json_response({"ok": True})
    resp.del_cookie("admin_session", path="/")
    return resp


async def web_api_auth_logout_all(request):
    admin, _, err = await require_admin_session(request)
    if err:
        return err
    keys = await redis_client.keys("web_session:*")
    for k in keys:
        await redis_client.delete(k)
    await append_admin_audit(admin, "logout_all", f"ابطال همه نشست‌های فعال ({len(keys)} نشست)")
    resp = web.json_response({"ok": True, "cleared": len(keys)})
    resp.del_cookie("admin_session", path="/")
    return resp


async def web_api_dashboard(request):
    _, _, err = await require_admin_session(request)
    if err:
        return err
    gs = await get_global_panel_settings()
    uids = await get_all_known_user_ids()
    users = [await build_admin_user_dto(uid, gs) for uid in uids]
    pending = await _get_pending_requests_list()

    admins_cnt = sum(1 for u in users if u["is_admin"])
    auth_cnt = sum(1 for u in users if u["authorized"])
    creators_cnt = sum(1 for u in users if u["is_creator"])
    blocked_cnt = sum(1 for u in users if u["blocked"])
    disc_enabled_cnt = sum(
        1 for u in users
        if (u["is_admin"] or (u["authorized"] and gs["discount_global_enabled"] and u["effective_perms"].get("can_discount_check")))
    )

    today_lines = sum(u["usage"]["today_lines"] for u in users)
    today_runs = sum(u["usage"]["today_runs"] for u in users)
    today_hits = sum(u["usage"]["today_hits"] for u in users)
    total_lines = sum(u["usage"]["total_lines"] for u in users)
    total_runs = sum(u["usage"]["total_runs"] for u in users)

    accounts_cnt = len(await redis_client.keys("account:*"))
    active_links_cnt = len(await redis_client.keys("acc_link:*"))
    proxies_list = await get_all_proxies_from_db()
    redis_stats = await _get_web_redis_stats()
    recent_checks = await _read_json_list("logs:discount_checks", limit=16)

    top_candidates = [u for u in users if (u["used"] > 0 or u["usage"]["total_lines"] > 0)]
    top_candidates.sort(key=lambda u: (u["usage"]["total_lines"], u["used"]), reverse=True)
    top_users = [
        {
            "user_id": u["user_id"],
            "name": u["name"],
            "role_label": u["role_label"],
            "used": u["used"],
            "disc_total_lines": u["usage"]["total_lines"],
        }
        for u in top_candidates[:8]
    ]

    return web.json_response({
        "counts": {
            "total_users": len(users),
            "admins": admins_cnt,
            "authorized": auth_cnt,
            "active_creators": creators_cnt,
            "pending": len(pending),
            "blocked": blocked_cnt,
            "accounts": accounts_cnt,
            "active_links": active_links_cnt,
            "proxies": len(proxies_list),
            "discount_enabled_users": disc_enabled_cnt,
        },
        "discount": {
            "today_lines": today_lines,
            "today_runs": today_runs,
            "today_hits": today_hits,
            "total_lines": total_lines,
            "total_runs": total_runs,
        },
        "settings": {
            "discount_global_enabled": gs["discount_global_enabled"],
            "maintenance": gs["maintenance"],
            "default_discount_max_lines": gs["default_discount_max_lines"],
        },
        "redis": redis_stats,
        "recent_checks": recent_checks,
        "top_users": top_users,
    })


async def web_api_users_list(request):
    _, _, err = await require_admin_session(request)
    if err:
        return err
    gs = await get_global_panel_settings()
    uids = await get_all_known_user_ids()
    users = [await build_admin_user_dto(uid, gs) for uid in uids]
    users.sort(key=lambda u: (not u["is_admin"], -(u["usage"]["today_lines"]), u["user_id"]))
    pending = await _get_pending_requests_list()
    return web.json_response({"users": users, "pending_count": len(pending)})


async def web_api_users_create(request):
    admin, _, err = await require_admin_session(request)
    if err:
        return err
    body, jerr = await _parse_request_json(request)
    if jerr:
        return jerr
    uid = _safe_int(body.get("user_id", 0), 0)
    if uid <= 0:
        return web.json_response({"error": "آیدی عددی معتبر وارد کنید."}, status=400)

    await redis_client.sadd("authorized_users", str(uid))
    await redis_client.srem("blocked_users", str(uid))
    await redis_client.hdel("pending_access_requests", str(uid))
    await redis_client.delete(f"pending_access_req:{uid}")

    prof_map = {}
    name = str(body.get("name") or "").strip()
    if name:
        prof_map["name"] = name[:120]
    role_label = str(body.get("role_label") or "").strip()
    if role_label:
        prof_map["role_label"] = role_label[:60]
    note = str(body.get("note") or "").strip()
    if note:
        prof_map["note"] = note[:500]
    exp_raw = str(body.get("expires_at") or "").strip()
    if exp_raw:
        norm_exp = _normalize_expiry_str(exp_raw)
        if not norm_exp:
            return web.json_response({"error": "فرمت تاریخ انقضا نامعتبر است (مثال: 2026-12-31 23:59)."}, status=400)
        prof_map["expires_at"] = norm_exp
    else:
        await redis_client.hdel(f"user_profile:{uid}", "expires_at")
    if prof_map:
        await redis_client.hset(f"user_profile:{uid}", mapping=prof_map)

    raw_quota = body.get("link_limit")
    if raw_quota is not None and str(raw_quota).strip() != "":
        await set_user_custom_quota(uid, _safe_int(raw_quota, -1))
    raw_dmax = body.get("discount_max_lines")
    if raw_dmax is not None and str(raw_dmax).strip() != "":
        await set_user_discount_override(uid, "discount_max_lines", raw_dmax)
    if isinstance(body.get("perms"), dict):
        await set_user_raw_perms(uid, body["perms"])

    if body.get("notify"):
        await _notify_user_safe(
            uid,
            "🎉 <b>دسترسی شما به ربات توسط مدیریت فعال شد!</b>\nاز منوی زیر می‌توانید استفاده کنید:",
            include_menu=True,
        )

    dto = await build_admin_user_dto(uid)
    await append_admin_audit(admin, "add_user", f"افزودن/فعال‌سازی کاربر {dto['name']} ({uid})")
    return web.json_response({"ok": True, "user": dto})


async def web_api_users_export_csv(request):
    _, _, err = await require_admin_session(request)
    if err:
        return err
    gs = await get_global_panel_settings()
    uids = await get_all_known_user_ids()
    users = [await build_admin_user_dto(uid, gs) for uid in uids]

    buf = io.StringIO()
    buf.write("\ufeff")
    writer = csv.writer(buf)
    writer.writerow([
        "user_id", "name", "username", "status", "role_label", "expires_at",
        "links_used", "links_limit", "isolated_count",
        "discount_enabled", "discount_max_lines", "discount_daily_lines", "discount_cooldown_sec",
        "discount_today_lines", "discount_total_lines", "discount_total_runs", "discount_total_hits",
        "last_seen", "note",
    ])
    for u in users:
        st = "admin" if u["is_admin"] else ("blocked" if u["blocked"] else ("expired" if u["is_expired"] else ("active" if u["authorized"] else "unauthorized")))
        writer.writerow([
            u["user_id"], u["name"], u["username"], st, u["role_label"], u["expires_at"],
            u["used"], u["limit"], u["isolated_count"],
            "1" if u["effective_perms"].get("can_discount_check") else "0",
            u["discount_effective"]["max_lines"],
            u["discount_effective"]["daily_lines"],
            u["discount_effective"]["cooldown_sec"],
            u["usage"]["today_lines"], u["usage"]["total_lines"], u["usage"]["total_runs"], u["usage"]["total_hits"],
            u["last_seen"], u["note"],
        ])
    return web.Response(
        text=buf.getvalue(),
        content_type="text/csv",
        charset="utf-8",
        headers={"Content-Disposition": 'attachment; filename="users_export.csv"'},
    )


async def web_api_users_bulk(request):
    admin, _, err = await require_admin_session(request)
    if err:
        return err
    body, jerr = await _parse_request_json(request)
    if jerr:
        return jerr
    raw_ids = body.get("user_ids") or []
    action = str(body.get("action") or "").strip()
    value = body.get("value")
    if not isinstance(raw_ids, list) or not action:
        return web.json_response({"error": "لیست کاربران یا نوع عملیات نامعتبر است."}, status=400)

    affected = 0
    for item in raw_ids:
        uid = _safe_int(item, 0)
        if uid <= 0 or is_admin(uid):
            continue
        if action == "approve":
            await redis_client.sadd("authorized_users", str(uid))
            await redis_client.srem("blocked_users", str(uid))
            await redis_client.hdel("pending_access_requests", str(uid))
            await redis_client.delete(f"pending_access_req:{uid}")
            if await is_user_expired(uid):
                await redis_client.hdel(f"user_profile:{uid}", "expires_at")
            affected += 1
        elif action == "revoke":
            await redis_client.srem("authorized_users", str(uid))
            affected += 1
        elif action == "block":
            await set_user_blocked(uid, True)
            await redis_client.hdel("pending_access_requests", str(uid))
            await redis_client.delete(f"pending_access_req:{uid}")
            affected += 1
        elif action == "unblock":
            await set_user_blocked(uid, False)
            affected += 1
        elif action == "enable_discount":
            await set_user_raw_perms(uid, {"can_discount_check": "1"})
            affected += 1
        elif action == "disable_discount":
            await set_user_raw_perms(uid, {"can_discount_check": "0"})
            affected += 1
        elif action == "set_discount_max":
            await set_user_discount_override(uid, "discount_max_lines", value)
            affected += 1
        elif action == "set_quota":
            if value is None or str(value).strip() == "":
                await clear_user_custom_quota(uid)
            else:
                await set_user_custom_quota(uid, _safe_int(value, -1))
            affected += 1
        elif action == "set_role":
            role_s = str(value or "").strip()[:60]
            if role_s:
                await redis_client.hset(f"user_profile:{uid}", "role_label", role_s)
            else:
                await redis_client.hdel(f"user_profile:{uid}", "role_label")
            affected += 1
        elif action == "reset_daily_discount":
            await redis_client.delete(f"user_usage_daily:{uid}:{_today_key_suffix()}")
            await redis_client.hdel(f"user_usage:{uid}", "last_ts")
            affected += 1
        else:
            return web.json_response({"error": f"عملیات ناشناخته: {action}"}, status=400)

    await append_admin_audit(admin, f"bulk:{action}", f"اعمال روی {affected} کاربر (مقدار: {value})")
    return web.json_response({"ok": True, "affected": affected})


async def web_api_user_get(request):
    _, _, err = await require_admin_session(request)
    if err:
        return err
    uid, uerr = _parse_uid_param(request)
    if uerr:
        return uerr
    dto = await build_admin_user_dto(uid)
    return web.json_response(dto)


async def web_api_user_patch(request):
    admin, _, err = await require_admin_session(request)
    if err:
        return err
    uid, uerr = _parse_uid_param(request)
    if uerr:
        return uerr
    body, jerr = await _parse_request_json(request)
    if jerr:
        return jerr

    admin_target = is_admin(uid)
    changes = []

    if "authorized" in body and not admin_target:
        if bool(body["authorized"]):
            await redis_client.sadd("authorized_users", str(uid))
            await redis_client.srem("blocked_users", str(uid))
            await redis_client.hdel("pending_access_requests", str(uid))
            await redis_client.delete(f"pending_access_req:{uid}")
            if "expires_at" not in body and await is_user_expired(uid):
                await redis_client.hdel(f"user_profile:{uid}", "expires_at")
            changes.append("تایید دسترسی")
            if body.get("notify"):
                await _notify_user_safe(uid, "🎉 <b>دسترسی شما توسط مدیریت تایید و فعال شد!</b>", include_menu=True)
        else:
            await redis_client.srem("authorized_users", str(uid))
            changes.append("لغو مجوز")
            if body.get("notify"):
                await _notify_user_safe(uid, "⚠️ دسترسی شما به ربات توسط مدیریت غیرفعال شد.")

    if "blocked" in body and not admin_target:
        blk = bool(body["blocked"])
        await set_user_blocked(uid, blk)
        if blk:
            await redis_client.hdel("pending_access_requests", str(uid))
            await redis_client.delete(f"pending_access_req:{uid}")
        changes.append("مسدودسازی" if blk else "رفع مسدودیت")
        if body.get("notify"):
            if blk:
                await _notify_user_safe(uid, "🚫 حساب کاربری شما توسط مدیریت مسدود شد.")
            else:
                await _notify_user_safe(uid, "✅ مسدودیت حساب کاربری شما برطرف شد.", include_menu=await is_user_authorized(uid))

    if "perms" in body and isinstance(body["perms"], dict) and not admin_target:
        await set_user_raw_perms(uid, body["perms"])
        changes.append("ویرایش دسترسی‌ها")

    if "link_limit" in body and not admin_target:
        lv = body["link_limit"]
        if lv is None or str(lv).strip() == "":
            await clear_user_custom_quota(uid)
        else:
            await set_user_custom_quota(uid, _safe_int(lv, -1))
        changes.append(f"سهمیه لینک={lv if str(lv).strip() != '' else 'پیش‌فرض'}")

    for fk in ("discount_max_lines", "discount_daily_lines", "discount_cooldown_sec"):
        if fk in body and not admin_target:
            await set_user_discount_override(uid, fk, body[fk])
            changes.append(f"{fk}={body[fk] if str(body[fk] or '').strip() != '' else 'پیش‌فرض'}")

    if "role_label" in body:
        rs = str(body["role_label"] or "").strip()[:60]
        if rs:
            await redis_client.hset(f"user_profile:{uid}", "role_label", rs)
        else:
            await redis_client.hdel(f"user_profile:{uid}", "role_label")
        changes.append("نقش")

    if "expires_at" in body and not admin_target:
        es = str(body["expires_at"] or "").strip()
        if not es:
            await redis_client.hdel(f"user_profile:{uid}", "expires_at")
            changes.append("حذف انقضا")
        else:
            norm = _normalize_expiry_str(es)
            if not norm:
                return web.json_response({"error": "فرمت تاریخ انقضا نامعتبر است (مثال: 2026-12-31 23:59)."}, status=400)
            await redis_client.hset(f"user_profile:{uid}", "expires_at", norm)
            changes.append(f"انقضا={norm}")

    if "note" in body:
        ns = str(body["note"] or "").strip()[:500]
        if ns:
            await redis_client.hset(f"user_profile:{uid}", "note", ns)
        else:
            await redis_client.hdel(f"user_profile:{uid}", "note")
        changes.append("یادداشت")

    if "name" in body:
        nm = str(body["name"] or "").strip()[:120]
        if nm:
            await redis_client.hset(f"user_profile:{uid}", "name", nm)
            changes.append("نام")

    dto = await build_admin_user_dto(uid)
    await append_admin_audit(admin, "update_user", f"کاربر {dto['name']} ({uid}): {', '.join(changes) or 'ذخیره پروفایل'}")
    return web.json_response({"ok": True, "user": dto})


async def web_api_user_delete(request):
    admin, _, err = await require_admin_session(request)
    if err:
        return err
    uid, uerr = _parse_uid_param(request)
    if uerr:
        return uerr
    if is_admin(uid):
        return web.json_response({"error": "امکان حذف مدیر اصلی سامانه وجود ندارد."}, status=400)

    del_links = request.query.get("delete_links", "0") == "1"
    removed_links = 0
    if del_links:
        recs = await get_user_isolated_links(uid)
        for r in recs:
            lid = r.get("link_id")
            phone = clean_digits(str(r.get("phone") or ""))
            url = r.get("link") or ""
            if lid:
                await redis_client.delete(f"acc_link:{lid}")
                await redis_client.delete(f"link_meta:{lid}")
                removed_links += 1
            if phone and url:
                cur = await redis_client.get(f"phone_active_link:{phone}")
                if cur == url:
                    await redis_client.delete(f"phone_active_link:{phone}")
        for k in await redis_client.keys(f"user_db:{uid}:*"):
            await redis_client.delete(k)

    await redis_client.srem("authorized_users", str(uid))
    await redis_client.srem("blocked_users", str(uid))
    await redis_client.srem("quota:active_creators", str(uid))
    await redis_client.hdel("pending_access_requests", str(uid))
    await redis_client.delete(f"pending_access_req:{uid}")
    for key in (f"user_profile:{uid}", f"user_quota:{uid}", f"user_perms:{uid}", f"user_usage:{uid}"):
        await redis_client.delete(key)
    for dk in await redis_client.keys(f"user_usage_daily:{uid}:*"):
        await redis_client.delete(dk)

    await append_admin_audit(admin, "delete_user", f"حذف کاربر {uid} (حذف لینک‌ها: {del_links}، تعداد: {removed_links})")
    return web.json_response({"ok": True, "removed_links": removed_links})


async def web_api_user_reset_quota(request):
    admin, _, err = await require_admin_session(request)
    if err:
        return err
    uid, uerr = _parse_uid_param(request)
    if uerr:
        return uerr
    await reset_user_quota_used(uid)
    dto = await build_admin_user_dto(uid)
    await append_admin_audit(admin, "reset_quota", f"صفر کردن مصرف سهمیه لینک کاربر {uid}")
    return web.json_response({"ok": True, "user": dto})


async def web_api_user_reset_discount_usage(request):
    admin, _, err = await require_admin_session(request)
    if err:
        return err
    uid, uerr = _parse_uid_param(request)
    if uerr:
        return uerr
    body = {}
    try:
        raw_b = await request.json()
        if isinstance(raw_b, dict):
            body = raw_b
    except Exception:
        pass
    all_time = bool(body.get("all_time"))
    await redis_client.delete(f"user_usage_daily:{uid}:{_today_key_suffix()}")
    await redis_client.hdel(f"user_usage:{uid}", "last_ts")
    if all_time:
        await redis_client.delete(f"user_usage:{uid}")
        for dk in await redis_client.keys(f"user_usage_daily:{uid}:*"):
            await redis_client.delete(dk)
    dto = await build_admin_user_dto(uid)
    await append_admin_audit(admin, "reset_discount_usage", f"بازنشانی مصرف چکر تخفیف کاربر {uid} (کل تاریخچه: {all_time})")
    return web.json_response({"ok": True, "user": dto})


async def web_api_user_message(request):
    admin, _, err = await require_admin_session(request)
    if err:
        return err
    uid, uerr = _parse_uid_param(request)
    if uerr:
        return uerr
    body, jerr = await _parse_request_json(request)
    if jerr:
        return jerr
    text = str(body.get("text") or "").strip()
    if not text:
        return web.json_response({"error": "متن پیام خالی است."}, status=400)
    if not RUNTIME_BOT:
        return web.json_response({"error": "ارتباط با ربات تلگرام هنوز برقرار نشده است."}, status=503)
    sent = await _notify_user_safe(uid, text, include_menu=False)
    if not sent:
        return web.json_response({"error": "ارسال پیام ناموفق بود (ممکن است کاربر ربات را بلاک کرده باشد)."}, status=400)
    await append_admin_audit(admin, "direct_message", f"ارسال پیام مستقیم به {uid}")
    return web.json_response({"ok": True})


async def web_api_user_links(request):
    _, _, err = await require_admin_session(request)
    if err:
        return err
    uid, uerr = _parse_uid_param(request)
    if uerr:
        return uerr
    links = await get_user_isolated_links(uid)
    return web.json_response({"links": links})


async def web_api_user_link_delete(request):
    admin, _, err = await require_admin_session(request)
    if err:
        return err
    uid, uerr = _parse_uid_param(request)
    if uerr:
        return uerr
    link_id = unquote((request.match_info.get("link_id") or "").strip())
    if not link_id:
        return web.json_response({"error": "شناسه لینک نامعتبر است."}, status=400)

    raw_rec = await redis_client.hget(f"user_db:{uid}:links", link_id)
    phone = ""
    url = ""
    if raw_rec:
        try:
            rec = json.loads(raw_rec)
            phone = clean_digits(str(rec.get("phone") or ""))
            url = rec.get("link") or ""
        except Exception:
            pass
    await redis_client.hdel(f"user_db:{uid}:links", link_id)
    await redis_client.srem(f"user_db:{uid}:link_ids", link_id)
    await redis_client.delete(f"acc_link:{link_id}")
    await redis_client.delete(f"link_meta:{link_id}")
    if phone:
        cur_u = await redis_client.get(f"user_db:{uid}:phone_link:{phone}")
        if not url or cur_u == url or (cur_u and cur_u.endswith(f"/{link_id}")):
            await redis_client.delete(f"user_db:{uid}:phone_link:{phone}")
            await redis_client.srem(f"user_db:{uid}:phones", phone)
            await redis_client.delete(f"user_db:{uid}:account:{phone}")
        cur_g = await redis_client.get(f"phone_active_link:{phone}")
        if cur_g and (cur_g == url or cur_g.endswith(f"/{link_id}")):
            await redis_client.delete(f"phone_active_link:{phone}")

    await append_admin_audit(admin, "delete_user_link", f"حذف لینک {link_id} متعلق به کاربر {uid}")
    return web.json_response({"ok": True})


async def web_api_pending_list(request):
    _, _, err = await require_admin_session(request)
    if err:
        return err
    items = await _get_pending_requests_list()
    return web.json_response({"pending": items})


async def web_api_pending_action(request):
    admin, _, err = await require_admin_session(request)
    if err:
        return err
    uid, uerr = _parse_uid_param(request)
    if uerr:
        return uerr
    action = (request.match_info.get("action") or "").strip().lower()
    if action not in ("approve", "reject"):
        return web.json_response({"error": "عملیات نامعتبر است."}, status=400)
    body = {}
    try:
        rb = await request.json()
        if isinstance(rb, dict):
            body = rb
    except Exception:
        pass
    preset = str(body.get("preset") or "default").strip().lower()

    await redis_client.hdel("pending_access_requests", str(uid))
    await redis_client.delete(f"pending_access_req:{uid}")

    if action == "approve":
        await redis_client.sadd("authorized_users", str(uid))
        await redis_client.srem("blocked_users", str(uid))
        if preset == "discount_only":
            await set_user_raw_perms(uid, {
                "can_login": "0",
                "can_discount_check": "1",
                "can_my_links": "0",
            })
            msg = "🎉 <b>دسترسی شما به چکر تخفیف توسط مدیریت فعال شد!</b>\nاز دکمه زیر برای بررسی تخفیف‌ها استفاده کنید:"
        else:
            msg = "🎉 <b>دسترسی شما توسط مدیریت تایید شد!</b>\nهم‌اکنون می‌توانید از امکانات ربات استفاده کنید:"
        await _notify_user_safe(uid, msg, include_menu=True)
        await append_admin_audit(admin, "pending_approve", f"تایید درخواست کاربر {uid} (حالت: {preset})")
    else:
        await redis_client.srem("authorized_users", str(uid))
        if preset == "block":
            await set_user_blocked(uid, True)
            await _notify_user_safe(uid, "🚫 درخواست شما رد و حساب شما مسدود شد.")
        else:
            await _notify_user_safe(uid, "⛔️ متاسفانه درخواست دسترسی شما به ربات توسط مدیریت رد شد.")
        await append_admin_audit(admin, "pending_reject", f"رد درخواست کاربر {uid} (حالت: {preset})")

    return web.json_response({"ok": True})


async def web_api_settings_get(request):
    _, _, err = await require_admin_session(request)
    if err:
        return err
    return web.json_response(await get_global_panel_settings())


async def web_api_settings_patch(request):
    admin, _, err = await require_admin_session(request)
    if err:
        return err
    body, jerr = await _parse_request_json(request)
    if jerr:
        return jerr

    updated_keys = []
    if "discount_global_enabled" in body:
        val = "1" if bool(body["discount_global_enabled"]) else "0"
        await redis_client.set("settings:discount_global_enabled", val)
        updated_keys.append(f"discount_global={val}")
    if "default_discount_max_lines" in body:
        val = max(-1, _safe_int(body["default_discount_max_lines"], 100))
        await redis_client.set("settings:default_discount_max_lines", str(val))
        updated_keys.append(f"max_lines={val}")
    if "discount_overflow_mode" in body:
        mode = str(body["discount_overflow_mode"] or "reject").strip().lower()
        if mode in ("reject", "truncate"):
            await redis_client.set("settings:discount_overflow_mode", mode)
            updated_keys.append(f"overflow={mode}")
    if "default_discount_daily_lines" in body:
        val = max(-1, _safe_int(body["default_discount_daily_lines"], -1))
        await redis_client.set("settings:default_discount_daily_lines", str(val))
        updated_keys.append(f"daily_lines={val}")
    if "default_discount_cooldown_sec" in body:
        val = max(0, _safe_int(body["default_discount_cooldown_sec"], 0))
        await redis_client.set("settings:default_discount_cooldown_sec", str(val))
        updated_keys.append(f"cooldown={val}")
    if "maintenance" in body:
        val = "1" if bool(body["maintenance"]) else "0"
        await redis_client.set("settings:maintenance", val)
        updated_keys.append(f"maintenance={val}")
    if "max_link_creators" in body:
        val = await set_max_link_creators(max(0, _safe_int(body["max_link_creators"], 0)))
        updated_keys.append(f"max_creators={val}")
    if "default_user_quota" in body:
        val = await set_default_user_quota(max(-1, _safe_int(body["default_user_quota"], -1)))
        updated_keys.append(f"default_quota={val}")
    if "auto_refresh_interval" in body:
        val = max(0, _safe_int(body["auto_refresh_interval"], 43200))
        await redis_client.set("settings:auto_refresh_interval", str(val))
        updated_keys.append(f"auto_refresh={val}")
    if "post_order_auto_interval" in body:
        val = max(0, _safe_int(body["post_order_auto_interval"], 0))
        await redis_client.set("settings:post_order_auto_interval", str(val))
        updated_keys.append(f"post_order={val}")
    if "default_user_perms" in body and isinstance(body["default_user_perms"], dict):
        await set_default_user_perms(body["default_user_perms"])
        updated_keys.append("default_user_perms")

    await append_admin_audit(admin, "update_settings", ", ".join(updated_keys) or "بروزرسانی تنظیمات")
    return web.json_response(await get_global_panel_settings())


async def web_api_settings_migrate(request):
    admin, _, err = await require_admin_session(request)
    if err:
        return err
    stats = await migrate_legacy_links_to_user_dbs(force=True)
    await append_admin_audit(admin, "migrate_legacy_links", json.dumps(stats, ensure_ascii=False))
    return web.json_response(stats)


async def web_api_broadcast(request):
    admin, _, err = await require_admin_session(request)
    if err:
        return err
    if not RUNTIME_BOT:
        return web.json_response({"error": "ارتباط با ربات تلگرام برقرار نیست."}, status=503)
    body, jerr = await _parse_request_json(request)
    if jerr:
        return jerr
    target = str(body.get("target") or "authorized").strip()
    role = str(body.get("role") or "").strip().lower()
    custom_raw = body.get("custom_ids") or ""
    text = str(body.get("text") or "").strip()
    if not text:
        return web.json_response({"error": "متن پیام همگانی خالی است."}, status=400)

    gs = await get_global_panel_settings()
    recipient_ids = []
    if target == "custom":
        if isinstance(custom_raw, list):
            tokens = [str(x) for x in custom_raw]
        else:
            tokens = re.findall(r"\d+", clean_digits(str(custom_raw)))
        recipient_ids = sorted({int(t) for t in tokens if t.isdigit() and int(t) > 0})
    else:
        for uid in await get_all_known_user_ids():
            dto = await build_admin_user_dto(uid, gs)
            if target == "authorized":
                if dto["authorized"] and not dto["blocked"]:
                    recipient_ids.append(uid)
            elif target == "discount_enabled":
                if dto["authorized"] and not dto["blocked"] and dto["effective_perms"].get("can_discount_check"):
                    recipient_ids.append(uid)
            elif target == "role":
                if role and dto["role_label"].strip().lower() == role and not dto["blocked"]:
                    recipient_ids.append(uid)

    sent = 0
    failed = 0
    for uid in recipient_ids:
        ok = await _notify_user_safe(uid, text, include_menu=False)
        if ok:
            sent += 1
        else:
            failed += 1
        await asyncio.sleep(0.05)

    await append_admin_audit(admin, "broadcast", f"هدف: {target} | کل: {len(recipient_ids)} | موفق: {sent} | ناموفق: {failed}")
    return web.json_response({"ok": True, "total": len(recipient_ids), "sent": sent, "failed": failed})


async def web_api_logs_get(request):
    _, _, err = await require_admin_session(request)
    if err:
        return err
    return web.json_response({
        "discount": await _read_json_list("logs:discount_checks", limit=150),
        "audit": await _read_json_list("logs:admin_audit", limit=200),
        "security": await _read_json_list("logs:security_audit", limit=200),
    })


def _mask_proxy_entry(p) -> str:
    if isinstance(p, dict):
        return mask_proxy(p)
    s_val = str(p or "").strip()
    if not s_val:
        return "بدون پروکسی"
    if "://" in s_val and "@" in s_val:
        scheme, rest = s_val.split("://", 1)
        return f"{scheme}://{rest.split('@')[-1]}"
    return s_val.split("@")[-1]


async def web_api_proxies_get(request):
    _, _, err = await require_admin_session(request)
    if err:
        return err
    proxies_list = await get_all_proxies_from_db()
    masked = [_mask_proxy_entry(p) for p in proxies_list]
    return web.json_response({"count": len(proxies_list), "masked": masked})


async def web_api_proxies_post(request):
    admin, _, err = await require_admin_session(request)
    if err:
        return err
    body, jerr = await _parse_request_json(request)
    if jerr:
        return jerr
    mode = str(body.get("mode") or "replace").strip().lower()
    raw = str(body.get("raw") or "").strip()

    if mode == "clear":
        await redis_client.delete("settings:proxies")
        await append_admin_audit(admin, "proxies_clear", "پاکسازی کامل لیست پروکسی‌ها")
        return web.json_response({"ok": True, "count": 0, "masked": []})

    if not raw:
        return web.json_response({"error": "لیست پروکسی یا لینک خالی است."}, status=400)
    loop = asyncio.get_running_loop()
    parsed = await loop.run_in_executor(executor, load_proxies_from_input, raw)
    if not parsed:
        return web.json_response({"error": "هیچ پروکسی معتبری از ورودی استخراج نشد."}, status=400)

    if mode == "append":
        existing = await get_all_proxies_from_db()
        seen = set()
        merged = []
        for p in existing + parsed:
            key = p.get("http") if isinstance(p, dict) else str(p)
            if key not in seen:
                seen.add(key)
                merged.append(p)
        final_proxies = merged
    else:
        final_proxies = parsed

    await redis_client.set("settings:proxies", json.dumps(final_proxies, ensure_ascii=False))
    await append_admin_audit(admin, f"proxies_{mode}", f"ذخیره {len(final_proxies)} پروکسی فعال")
    return web.json_response({
        "ok": True,
        "count": len(final_proxies),
        "masked": [_mask_proxy_entry(p) for p in final_proxies],
    })


async def panel_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> int:
    """دستور /panel ویژه ادمین برای باز کردن پنل وب یا دریافت لینک ورود یک‌بارمصرف"""
    if not is_admin(update.effective_user.id):
        await update.message.reply_text("⛔️ دسترسی به پنل وب مدیریت فقط برای ادمین‌های ربات مجاز است.")
        return ConversationHandler.END
    https_ok = WEB_DOMAIN.lower().startswith("https://")
    https_note = (
        "✅ دامنه شما دارای <b>HTTPS</b> است؛ می‌توانید پنل را مستقیماً به‌صورت <b>مینی‌اپ داخل تلگرام</b> باز کنید."
        if https_ok
        else (
            "⚠️ برای باز شدن پنل به‌صورت <b>مینی‌اپ داخل تلگرام</b>، متغیر محیطی <code>WEB_DOMAIN</code> باید با "
            "<code>https://</code> تنظیم شود (در حال حاضر فقط لینک ورود مرورگر فعال است)."
        )
    )
    text = (
        "🌐 <b>پنل وب مدیریت کاربران (ویژه ادمین)</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        f"{https_note}\n"
        f"🔗 آدرس پنل: <code>{html.escape(WEB_DOMAIN)}/admin</code>\n\n"
        "🔒 احراز هویت مینی‌اپ با امضای رمزنگاری‌شده تلگرام انجام می‌شود و لینک مرورگر یک‌بارمصرف با اعتبار ۵ دقیقه است."
    )
    await update.message.reply_text(
        text,
        reply_markup=InlineKeyboardMarkup(get_panel_launch_buttons()),
        parse_mode="HTML",
        disable_web_page_preview=True,
    )
    return ConversationHandler.END


async def start_web_server(bot=None):
    global RUNTIME_BOT
    if bot is not None:
        RUNTIME_BOT = bot
    app = web.Application(middlewares=[admin_security_headers_middleware], client_max_size=4 * 1024 * 1024)
    app.router.add_get('/acc/{link_id}', web_handler_get_account)
    app.router.add_get('/admin', web_handler_admin_page)
    app.router.add_get('/admin/', web_handler_admin_page)
    app.router.add_get('/panel', web_handler_panel_redirect)
    app.router.add_get('/panel/', web_handler_panel_redirect)

    app.router.add_post('/api/admin/auth/telegram', web_api_auth_telegram)
    app.router.add_post('/api/admin/auth/magic', web_api_auth_magic)
    app.router.add_get('/api/admin/auth/me', web_api_auth_me)
    app.router.add_post('/api/admin/auth/logout', web_api_auth_logout)
    app.router.add_post('/api/admin/auth/logout_all', web_api_auth_logout_all)

    app.router.add_get('/api/admin/dashboard', web_api_dashboard)
    app.router.add_get('/api/admin/users', web_api_users_list)
    app.router.add_post('/api/admin/users', web_api_users_create)
    app.router.add_get('/api/admin/users/export.csv', web_api_users_export_csv)
    app.router.add_post('/api/admin/users/bulk', web_api_users_bulk)
    app.router.add_get('/api/admin/users/{uid}', web_api_user_get)
    app.router.add_patch('/api/admin/users/{uid}', web_api_user_patch)
    app.router.add_delete('/api/admin/users/{uid}', web_api_user_delete)
    app.router.add_post('/api/admin/users/{uid}/reset-quota', web_api_user_reset_quota)
    app.router.add_post('/api/admin/users/{uid}/reset-discount-usage', web_api_user_reset_discount_usage)
    app.router.add_post('/api/admin/users/{uid}/message', web_api_user_message)
    app.router.add_get('/api/admin/users/{uid}/links', web_api_user_links)
    app.router.add_delete('/api/admin/users/{uid}/links/{link_id}', web_api_user_link_delete)

    app.router.add_get('/api/admin/pending', web_api_pending_list)
    app.router.add_post('/api/admin/pending/{uid}/{action}', web_api_pending_action)

    app.router.add_get('/api/admin/settings', web_api_settings_get)
    app.router.add_patch('/api/admin/settings', web_api_settings_patch)
    app.router.add_post('/api/admin/settings/migrate', web_api_settings_migrate)
    app.router.add_post('/api/admin/broadcast', web_api_broadcast)
    app.router.add_get('/api/admin/logs', web_api_logs_get)
    app.router.add_get('/api/admin/proxies', web_api_proxies_get)
    app.router.add_post('/api/admin/proxies', web_api_proxies_post)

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
    ]
    if is_admin_user:
        keyboard.append([InlineKeyboardButton("🎛 داشبورد مدیریت و اتوماسیون", callback_data="admin_panel")])
    return InlineKeyboardMarkup(keyboard)


def get_admin_keyboard(active_tag_name=None):
    tag_label = f"🏷 برچسب: {active_tag_name}" if active_tag_name else "🏷 تنظیم برچسب نشست"
    keyboard = [
        *get_panel_launch_buttons(),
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
        if await is_user_expired(user_id):
            u_meta = await get_user_meta_fields(user_id)
            kb = None
            unauth_text = (
                "⌛ <b>مهلت دسترسی حساب شما به پایان رسیده است</b>\n"
                "━━━━━━━━━━━━━━━━━━━━\n"
                f"🆔 شناسه کاربری شما: <code>{user_id}</code>\n"
                f"📅 تاریخ انقضا: <code>{html.escape(u_meta['expires_at'])}</code>\n\n"
                "برای تمدید اشتراک و فعال‌سازی مجدد، با مدیریت تماس بگیرید."
            )
        else:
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
    disc_line = ""
    if not admin_status:
        gs_menu = await get_global_panel_settings()
        eff_menu = await get_user_effective_perms(user_id, gs_menu["default_user_perms"])
        if gs_menu["discount_global_enabled"] and eff_menu.get("can_discount_check"):
            _, d_eff_m = await get_user_discount_config(user_id, gs_menu)
            d_cap_m = "نامحدود ♾" if d_eff_m["max_lines"] < 0 else f"حداکثر {d_eff_m['max_lines']} خط در هر اجرا"
            disc_line = f"\n🎫 <b>چکر تخفیف:</b> <code>فعال ({d_cap_m})</code>"
        else:
            disc_line = "\n🎫 <b>چکر تخفیف:</b> <code>غیرفعال</code>"

    main_kb = await get_main_keyboard_for_user(user_id, active_tag)
    text = (
        "💎 <b>سامانه هوشمند اتصال و مدیریت حساب</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        "✨ یکی از امکانات فعال زیر را انتخاب نمایید:"
        f"{quota_line}"
        f"{disc_line}"
        f"{tag_line}"
    )

    if update.message:
        await update.message.reply_text(text, reply_markup=main_kb, parse_mode='HTML')
    else:
        try:
            await update.callback_query.edit_message_text(text, reply_markup=main_kb, parse_mode='HTML')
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
    ok_tag, reason_tag = await check_user_feature_access(update.effective_user.id, "can_tags")
    if not ok_tag:
        await update.callback_query.answer("⛔️ دسترسی به این بخش غیرفعال است.", show_alert=True)
        await update.callback_query.edit_message_text(reason_tag, reply_markup=await get_main_keyboard_for_user(update.effective_user.id), parse_mode='HTML')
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
        reply_markup=get_admin_keyboard(tag_name) if is_admin(uid) else await get_main_keyboard_for_user(uid, tag_name)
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
    ok_srch, reason_srch = await check_user_feature_access(update.effective_user.id, "can_search")
    if not ok_srch:
        await update.callback_query.answer("⛔️ دسترسی به جستجو غیرفعال است.", show_alert=True)
        await update.callback_query.edit_message_text(reason_srch, reply_markup=await get_main_keyboard_for_user(update.effective_user.id), parse_mode='HTML')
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
    uid_srch = update.effective_user.id
    ok_srch, reason_srch = await check_user_feature_access(uid_srch, "can_search")
    if not ok_srch:
        await update.message.reply_text(reason_srch, parse_mode='HTML')
        return ConversationHandler.END
    queries = update.message.text.strip().split('\n')
    queries = [clean_digits(q.strip()) for q in queries if q.strip()]

    msg = await update.message.reply_text("⏳ در حال جستجو در دیتابیس...")
    if is_admin(uid_srch):
        phone_to_latest_link = await build_phone_to_link_map()
        active_keys = await redis_client.keys("phone_active_link:*")
        for ak in active_keys:
            p = clean_digits(ak.replace("phone_active_link:", ""))
            val = await redis_client.get(ak)
            if p and val:
                phone_to_latest_link[p] = val
    else:
        iso_links = await get_user_isolated_links(uid_srch)
        phone_to_latest_link = {
            clean_digits(str(r.get("phone") or "")): r.get("link", "")
            for r in iso_links if r.get("phone") and r.get("link")
        }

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
        await redis_client.hset(
            "pending_access_requests",
            str(user_id),
            json.dumps({
                "user_id": user_id,
                "name": (user.full_name or "بدون نام").strip(),
                "username": (user.username or "").strip(),
                "requested_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
            }, ensure_ascii=False),
        )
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
        await redis_client.hdel("pending_access_requests", str(target_uid))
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
                    reply_markup=await get_main_keyboard_for_user(target_uid),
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

    if data == "my_isolated_links":
        ok_ml, reason_ml = await check_user_feature_access(user_id, "can_my_links")
        if not ok_ml:
            await query.answer("⛔️ دسترسی به این بخش غیرفعال است.", show_alert=True)
            await query.edit_message_text(reason_ml, reply_markup=await get_main_keyboard_for_user(user_id), parse_mode='HTML')
            return
        await query.answer()
        user_links = await get_user_isolated_links(user_id)
        q_info = await get_user_quota_info(user_id)
        if not user_links:
            await query.edit_message_text(
                "📂 <b>لینک‌های اختصاصی شما</b>\n"
                "━━━━━━━━━━━━━━━━━━━━\n"
                "شما هنوز هیچ لینکی در دیتابیس اختصاصی خود ثبت نکرده‌اید.",
                reply_markup=await get_main_keyboard_for_user(user_id, context.user_data.get('active_tag_name')),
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
            reply_markup=await get_main_keyboard_for_user(user_id, context.user_data.get('active_tag_name')),
        )
        return

    if data == "finish_link_creation":
        await query.answer("در حال آماده‌سازی لینک‌های شما... ⏳")
        session_links = context.user_data.get('session_links', [])
        active_tag_name = context.user_data.get('active_tag_name')
        active_tag_id = context.user_data.get('active_tag_id')

        if not session_links:
            await query.edit_message_text("⚠️ هیچ لینکی در این نوبت ساخته نشده است.", reply_markup=await get_main_keyboard_for_user(user_id, active_tag_name))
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
            await context.bot.send_message(chat_id=user_id, text="بازگشت به منوی اصلی:", reply_markup=await get_main_keyboard_for_user(user_id, active_tag_name))
        else:
            await query.edit_message_text(report_text, disable_web_page_preview=True, parse_mode='HTML')
            await context.bot.send_message(chat_id=user_id, text="بازگشت به منوی اصلی:", reply_markup=await get_main_keyboard_for_user(user_id, active_tag_name))
        return

    if data == "my_tags":
        ok_mt, reason_mt = await check_user_feature_access(user_id, "can_tags")
        if not ok_mt:
            await query.answer("⛔️ دسترسی به برچسب‌ها غیرفعال است.", show_alert=True)
            await query.edit_message_text(reason_mt, reply_markup=await get_main_keyboard_for_user(user_id), parse_mode='HTML')
            return
        await query.answer()
        tag_ids = await redis_client.smembers(f"user_tags_set:{user_id}")
        active_tag_name = context.user_data.get('active_tag_name')

        if not tag_ids:
            await query.edit_message_text("⚠️ شما هنوز هیچ برچسبی ایجاد نکرده‌اید.", reply_markup=await get_main_keyboard_for_user(user_id, active_tag_name))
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
        ok_st, reason_st = await check_user_feature_access(user_id, "can_tags")
        if not ok_st:
            await query.answer("⛔️ دسترسی به برچسب‌ها غیرفعال است.", show_alert=True)
            await query.edit_message_text(reason_st, reply_markup=await get_main_keyboard_for_user(user_id), parse_mode='HTML')
            return
        tid = data.split("show_tag_")[1]
        if not is_admin(user_id) and not await redis_client.sismember(f"user_tags_set:{user_id}", tid):
            await query.answer("⛔️ این برچسب متعلق به شما نیست.", show_alert=True)
            return
        await query.answer()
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
        ok_p, reason_p = await check_user_feature_access(user_id, "can_zip_to_link")
        if not ok_p:
            await query.answer("⛔️ دسترسی به این بخش غیرفعال است.", show_alert=True)
            await query.edit_message_text(reason_p, reply_markup=await get_main_keyboard_for_user(user_id), parse_mode='HTML')
            return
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
        ok_p, reason_p = await check_user_feature_access(user_id, "can_discount_check")
        if not ok_p:
            await query.answer("⛔️ دسترسی به چکر تخفیف غیرفعال است.", show_alert=True)
            await query.edit_message_text(reason_p, reply_markup=await get_main_keyboard_for_user(user_id), parse_mode='HTML')
            return
        if not is_admin(user_id) and user_id in _active_discount_users:
            await query.answer("⏳ یک بررسی تخفیف هم‌اکنون برای شما در حال اجراست.", show_alert=True)
            return
        if not await ensure_proxies_available(context.bot, user_id, query):
            return
        await query.answer()
        context.user_data['batch_collect_mode'] = 'user_discount_check'
        context.user_data['admin_state'] = None
        context.user_data['batch_items_queue'] = []
        disc_text = get_batch_collector_status_text('user_discount_check', context.user_data) + "\n" + await get_discount_collector_hint(user_id)
        disc_kb = await get_discount_collector_keyboard_for_user(user_id, [])
        status_msg = await query.edit_message_text(
            text=disc_text,
            reply_markup=disc_kb,
            parse_mode='HTML'
        )
        context.user_data['batch_status_msg_id'] = status_msg.message_id
        return

    if data == "user_discount_my_links":
        ok_p, reason_p = await check_user_feature_access(user_id, "can_discount_check")
        if not ok_p:
            await query.answer("⛔️ دسترسی به چکر تخفیف غیرفعال است.", show_alert=True)
            await query.edit_message_text(reason_p, reply_markup=await get_main_keyboard_for_user(user_id), parse_mode='HTML')
            return
        if not await ensure_proxies_available(context.bot, user_id, query):
            return
        iso_links = await get_user_isolated_links(user_id)
        urls = [r["link"] for r in iso_links if r.get("link")]
        if not urls:
            await query.answer("⚠️ هیچ لینک اختصاصی برای بررسی ندارید.", show_alert=True)
            return
        if not is_admin(user_id):
            ok_lim, allowed_cnt, lim_msg = await check_user_discount_limits(user_id, len(urls))
            if not ok_lim:
                await query.answer("⛔️ محدودیت تعداد خط یا سهمیه", show_alert=True)
                await query.edit_message_text(lim_msg, reply_markup=await get_main_keyboard_for_user(user_id), parse_mode='HTML')
                return
        await query.answer("🚀 بررسی لینک‌های اختصاصی شما آغاز شد")
        context.user_data['batch_collect_mode'] = None
        context.user_data['batch_items_queue'] = []
        context.user_data.pop('batch_status_msg_id', None)
        try:
            await query.message.delete()
        except Exception:
            pass
        queue = [{"kind": "urls", "urls": urls, "file_size": sum(len(u) for u in urls)}]
        asyncio.create_task(process_user_submitted_targets_batch(context.bot, user_id, 'user_discount_check', queue))
        return

    if data == "admin_orders_user":
        ok_p, reason_p = await check_user_feature_access(user_id, "can_order_check")
        if not ok_p:
            await query.answer("⛔️ دسترسی به استعلام سفارش غیرفعال است.", show_alert=True)
            await query.edit_message_text(reason_p, reply_markup=await get_main_keyboard_for_user(user_id), parse_mode='HTML')
            return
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
        ok_p, reason_p = await check_user_feature_access(user_id, "can_profile_update")
        if not ok_p:
            await query.answer("⛔️ دسترسی به بروزرسانی پروفایل غیرفعال است.", show_alert=True)
            await query.edit_message_text(reason_p, reply_markup=await get_main_keyboard_for_user(user_id), parse_mode='HTML')
            return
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
        ok_p, reason_p = await check_user_feature_access(user_id, "can_token_exp")
        if not ok_p:
            await query.answer("⛔️ دسترسی به بررسی انقضای توکن غیرفعال است.", show_alert=True)
            await query.edit_message_text(reason_p, reply_markup=await get_main_keyboard_for_user(user_id), parse_mode='HTML')
            return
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
        ok_p, reason_p = await check_user_feature_access(user_id, "can_token_exp")
        if not ok_p:
            await query.answer("⛔️ دسترسی به بررسی انقضای توکن غیرفعال است.", show_alert=True)
            await query.edit_message_text(reason_p, reply_markup=await get_main_keyboard_for_user(user_id), parse_mode='HTML')
            return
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
        ok_p, reason_p = await check_user_feature_access(user_id, "can_address_tools")
        if not ok_p:
            await query.answer("⛔️ دسترسی به ساخت آدرس غیرفعال است.", show_alert=True)
            await query.edit_message_text(reason_p, reply_markup=await get_main_keyboard_for_user(user_id), parse_mode='HTML')
            return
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
        ok_p, reason_p = await check_user_feature_access(user_id, "can_address_tools")
        if not ok_p:
            await query.answer("⛔️ دسترسی به ساخت آدرس غیرفعال است.", show_alert=True)
            await query.edit_message_text(reason_p, reply_markup=await get_main_keyboard_for_user(user_id), parse_mode='HTML')
            return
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

    elif data == "admin_web_magic_link":
        magic_url = await create_admin_magic_link(user)
        btn_rows = []
        if magic_url.lower().startswith(("https://", "http://")) and "localhost" not in magic_url.lower() and "127.0.0.1" not in magic_url.lower():
            btn_rows.append([InlineKeyboardButton("🌐 ورود مستقیم در مرورگر", url=magic_url)])
        if WEB_DOMAIN.lower().startswith("https://"):
            btn_rows.append([InlineKeyboardButton("📱 باز کردن به‌صورت مینی‌اپ", web_app=WebAppInfo(url=f"{WEB_DOMAIN}/admin"))])
        btn_rows.append([InlineKeyboardButton("🔙 بازگشت به داشبورد مدیریت", callback_data="admin_panel")])
        await context.bot.send_message(
            chat_id=user_id,
            text=(
                "🔑 <b>لینک ورود یک‌بارمصرف پنل وب (ویژه ادمین)</b>\n"
                "━━━━━━━━━━━━━━━━━━━━\n"
                f"<code>{html.escape(magic_url)}</code>\n\n"
                "⏳ <b>اعتبار:</b> ۵ دقیقه | <b>نوع:</b> یک‌بارمصرف\n"
                "⚠️ این لینک را در اختیار افراد دیگر قرار ندهید."
            ),
            reply_markup=InlineKeyboardMarkup(btn_rows),
            parse_mode='HTML',
            disable_web_page_preview=True,
        )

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
        if not is_admin(user_id):
            cur_mode = context.user_data.get('batch_collect_mode')
            perm_key = BATCH_MODE_TO_PERM.get(cur_mode)
            if cur_mode in ADMIN_ONLY_BATCH_MODES:
                context.user_data['batch_collect_mode'] = None
                return
            if perm_key:
                ok_m, reason_m = await check_user_feature_access(user_id, perm_key)
                if not ok_m:
                    context.user_data['batch_collect_mode'] = None
                    await update.message.reply_text(reason_m, parse_mode='HTML')
                    return
        await enqueue_batch_input_message(update, context)
        return

    state = context.user_data.get('admin_state')
    if not state:
        return

    # ۲. دریافت آدرس برای ساخت آدرس روی لینک/زیپ ارسالی کاربر
    if state == 'waiting_addr_config_for_user':
        ok_addr, reason_addr = await check_user_feature_access(user_id, 'can_address_tools')
        if not ok_addr:
            context.user_data['admin_state'] = None
            await update.message.reply_text(reason_addr, parse_mode='HTML')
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
    ok_login, login_reason = await check_user_feature_access(user.id, "can_login")
    if not ok_login:
        await update.callback_query.answer("⛔️ دسترسی ورود غیرفعال است.", show_alert=True)
        await update.callback_query.edit_message_text(
            login_reason,
            reply_markup=await get_main_keyboard_for_user(user.id, context.user_data.get('active_tag_name')),
            parse_mode='HTML',
        )
        return ConversationHandler.END
    allowed, quota_reason = await check_user_link_quota(user.id)
    if not allowed:
        await update.callback_query.answer("⛔️ محدودیت سهمیه یا دسترسی", show_alert=True)
        await update.callback_query.edit_message_text(
            quota_reason,
            reply_markup=await get_main_keyboard_for_user(user.id, context.user_data.get('active_tag_name')),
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
    ok_login, login_reason = await check_user_feature_access(user.id, "can_login")
    if not ok_login:
        await update.message.reply_text(
            login_reason,
            reply_markup=await get_main_keyboard_for_user(user.id, context.user_data.get('active_tag_name')),
            parse_mode='HTML',
        )
        return ConversationHandler.END
    allowed, quota_reason = await check_user_link_quota(user.id)
    if not allowed:
        await update.message.reply_text(
            quota_reason,
            reply_markup=await get_main_keyboard_for_user(user.id, context.user_data.get('active_tag_name')),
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
                reply_markup=await get_main_keyboard_for_user(tg_user.id, context.user_data.get('active_tag_name')),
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
    r"admin_panel$|finish_link_creation$|my_isolated_links$|my_tags$|show_tag_|user_discount_my_links$)"
)


async def main():
    global RUNTIME_BOT_TOKEN, RUNTIME_BOT
    BOT_TOKEN = os.environ.get("BOT_TOKEN")
    if not BOT_TOKEN:
        logging.error("BOT_TOKEN environment variable is missing.")
        return

    RUNTIME_BOT_TOKEN = BOT_TOKEN
    application = Application.builder().token(BOT_TOKEN).build()
    RUNTIME_BOT = application.bot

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
            CommandHandler('panel', panel_command),
            CommandHandler('cancel', cancel),
            CallbackQueryHandler(cancel_process_callback, pattern="^cancel_action$"),
            CallbackQueryHandler(fallback_global_callback, pattern=CALLBACK_PATTERN)
        ],
        allow_reentry=True
    )
    application.add_handler(conv_handler)

    application.add_handler(CommandHandler('start', show_main_menu))
    application.add_handler(CommandHandler('admin', admin_command))
    application.add_handler(CommandHandler('panel', panel_command))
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
