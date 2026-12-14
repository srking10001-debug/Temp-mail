#!/usr/bin/env python3
"""
SR King Temp Mail — Live 3D Pro Edition (Hostless.cloud + Cloudflare Catch-All)
- Zero external Python dependencies (Python 3.11 stdlib only)
- Persistent keep-alive IMAP worker (2s incremental sync across INBOX + Gmail Spam)
- Sub-10ms RAM-cached API responses + Zero-blink smart DOM diffing
- Continue with Google (FedCM + COOP + HMAC-SHA256 HttpOnly cookies)
- Stealth Admin Panel (visible ONLY to srking5306@gmail.com)
- Live 60fps 3D Orbital Canvas + 3D Perspective Glass UI
"""

import base64
import datetime
import email
import email.header
import email.utils
import hashlib
import hmac
import html
import imaplib
import smtplib
from email.message import EmailMessage
import json
import os
import re
import secrets
import socket
import sqlite3
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from http.cookies import SimpleCookie
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse

# ============================================================
# Configuration (via Hostless Environment Variables)
# ============================================================
HOST = os.environ.get("HOST", "0.0.0.0")
PORT = int(os.environ.get("PORT", "8080"))
DOMAIN = os.environ.get("MAIL_DOMAIN", "srkings.in").strip().lower()
MAIL_DOMAINS = [
    d.strip().lower()
    for d in os.environ.get("MAIL_DOMAINS", DOMAIN).split(",")
    if d.strip()
] or [DOMAIN]
if DOMAIN not in MAIL_DOMAINS:
    MAIL_DOMAINS.insert(0, DOMAIN)
ADMIN_EMAIL = os.environ.get("ADMIN_EMAIL", "srking5306@gmail.com").strip().lower()
GOOGLE_CLIENT_ID = os.environ.get("GOOGLE_CLIENT_ID", "").strip()
SESSION_SECRET = os.environ.get("SESSION_SECRET", "").strip()
GMAIL_USER = os.environ.get("GMAIL_USER", "").strip()
GMAIL_APP_PASSWORD = os.environ.get("GMAIL_APP_PASSWORD", "").replace(" ", "").strip()
EXCLUDED_EMAILS = {
    e.strip().lower()
    for e in os.environ.get("EXCLUDED_EMAILS", f"support@{DOMAIN}").split(",")
    if e.strip()
}
IMAP_POLL_SECONDS = max(2, int(os.environ.get("IMAP_POLL_SECONDS", "2")))
RETENTION_HOURS = max(0, int(os.environ.get("RETENTION_HOURS", "0")))  # 0 = Unlimited / permanent until user deletes


def _pick_writable_dir() -> str:
    candidates = [
        os.environ.get("DATA_DIR", "").strip(),
        "/tmp/tempmail_data",
    ]
    for d in candidates:
        if not d:
            continue
        try:
            os.makedirs(d, exist_ok=True)
            probe = os.path.join(d, ".write_test")
            with open(probe, "w") as f:
                f.write("ok")
            os.remove(probe)
            return d
        except OSError:
            continue
    return ""


DATA_DIR = _pick_writable_dir()
DB_PATH = os.path.join(DATA_DIR, "tempmail.db") if DATA_DIR else ":memory:"
SECRET_FILE = os.path.join(DATA_DIR, ".session_secret") if DATA_DIR else ""
SHARED_MEM_CONN = None

IMAP_HOST = "imap.gmail.com"
IMAP_PORT = 993
IMAP_TIMEOUT = 10
INITIAL_SCAN_LIMIT = 40
IST_TZ = datetime.timezone(datetime.timedelta(hours=5, minutes=30))

ADJECTIVES = [
    "nova", "cyber", "pixel", "astro", "swift", "neon", "hyper", "zen",
    "turbo", "flux", "alpha", "prime", "pulse", "spark", "vibe", "echo",
    "orbit", "cloud", "blaze", "frost", "delta", "sonic", "lunar", "solar",
]
NOUNS = [
    "mail", "box", "drop", "hub", "node", "link", "wave", "core",
    "fox", "wolf", "hawk", "byte", "code", "dev", "pro", "zone",
    "star", "grid", "vault", "pass", "sync", "ping", "dash", "flow",
]

CACHE_LOCK = threading.RLock()
MESSAGES_BY_UID: dict = {}
UIDS_BY_RECIPIENT: dict = {}
SYNC_STATE = {
    "configured": bool(GMAIL_USER and GMAIL_APP_PASSWORD),
    "connected": False,
    "last_sync_ts": 0,
    "last_error": "",
    "last_uid": 0,
    "last_uid_by_folder": {},
    "cached_count": 0,
}
SYNC_WAKE_EVENT = threading.Event()
DB_LOCK = threading.Lock()


def ensure_session_secret() -> bytes:
    global SESSION_SECRET
    if SESSION_SECRET:
        return SESSION_SECRET.encode("utf-8")
    if SECRET_FILE:
        try:
            if os.path.exists(SECRET_FILE):
                with open(SECRET_FILE, "r", encoding="utf-8") as f:
                    SESSION_SECRET = f.read().strip()
            if not SESSION_SECRET:
                SESSION_SECRET = secrets.token_hex(32)
                with open(SECRET_FILE, "w", encoding="utf-8") as f:
                    f.write(SESSION_SECRET)
                try:
                    os.chmod(SECRET_FILE, 0o600)
                except OSError:
                    pass
            return SESSION_SECRET.encode("utf-8")
        except OSError:
            pass
    SESSION_SECRET = secrets.token_hex(32)
    return SESSION_SECRET.encode("utf-8")


def today_ist() -> str:
    return datetime.datetime.now(IST_TZ).strftime("%Y-%m-%d")


def generate_random_prefix() -> str:
    return f"{secrets.choice(ADJECTIVES)}.{secrets.choice(NOUNS)}{secrets.randbelow(900) + 100}"


def sanitize_prefix(raw: str) -> str:
    cleaned = re.sub(r"[^a-zA-Z0-9._-]", "", (raw or "").strip().lower()).strip("._-")
    return cleaned[:36] if cleaned else generate_random_prefix()


# ============================================================
# SQLite Storage (WAL + Read-Only Safe Fallback)
# ============================================================
class _NoCloseConn:
    def __init__(self, inner):
        self._inner = inner

    def close(self):
        pass

    def __getattr__(self, name):
        return getattr(self._inner, name)


def get_db() -> sqlite3.Connection:
    global SHARED_MEM_CONN
    if DB_PATH == ":memory:":
        if SHARED_MEM_CONN is None:
            c = sqlite3.connect(":memory:", timeout=15, check_same_thread=False)
            c.row_factory = sqlite3.Row
            SHARED_MEM_CONN = _NoCloseConn(c)
        return SHARED_MEM_CONN
    conn = sqlite3.connect(DB_PATH, timeout=15, check_same_thread=False)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA journal_mode=WAL;")
    conn.execute("PRAGMA synchronous=NORMAL;")
    return conn


def init_db() -> None:
    if DATA_DIR:
        os.makedirs(DATA_DIR, exist_ok=True)
    with DB_LOCK:
        conn = get_db()
        conn.executescript("""
            CREATE TABLE IF NOT EXISTS users (
                email TEXT PRIMARY KEY,
                name TEXT DEFAULT '',
                picture TEXT DEFAULT '',
                enabled INTEGER NOT NULL DEFAULT 0,
                daily_limit INTEGER NOT NULL DEFAULT 5,
                created_at INTEGER NOT NULL,
                last_login INTEGER NOT NULL DEFAULT 0
            );
            CREATE TABLE IF NOT EXISTS aliases (
                alias TEXT PRIMARY KEY,
                owner_email TEXT NOT NULL,
                created_date TEXT NOT NULL,
                created_at INTEGER NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_aliases_owner ON aliases(owner_email, created_at DESC);
            CREATE INDEX IF NOT EXISTS idx_aliases_quota ON aliases(owner_email, created_date);

            CREATE TABLE IF NOT EXISTS app_otps (
                email TEXT PRIMARY KEY,
                otp_hash TEXT NOT NULL,
                expires_at INTEGER NOT NULL,
                last_sent_at INTEGER NOT NULL,
                attempts INTEGER NOT NULL DEFAULT 0
            );
            CREATE TABLE IF NOT EXISTS messages (
                uid TEXT PRIMARY KEY,
                recipient TEXT NOT NULL,
                from_name TEXT NOT NULL,
                from_email TEXT NOT NULL,
                subject TEXT NOT NULL,
                snippet TEXT NOT NULL,
                plain_text TEXT NOT NULL,
                html_body TEXT NOT NULL,
                otp TEXT NOT NULL,
                timestamp INTEGER NOT NULL,
                synced_at INTEGER NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_messages_recip ON messages(recipient, timestamp DESC);
        """)
        now = int(time.time())
        conn.execute(
            """
            INSERT INTO users (email, name, enabled, daily_limit, created_at, last_login)
            VALUES (?, 'Admin', 1, 0, ?, 0)
            ON CONFLICT(email) DO UPDATE SET enabled=1, daily_limit=0
            """,
            (ADMIN_EMAIL, now),
        )
        conn.commit()
        conn.close()


def warm_ram_cache_from_db() -> None:
    with DB_LOCK:
        conn = get_db()
        if RETENTION_HOURS > 0:
            cutoff = int(time.time()) - (RETENTION_HOURS * 3600)
            conn.execute("DELETE FROM messages WHERE synced_at < ?", (cutoff,))
            conn.commit()
        rows = conn.execute("SELECT * FROM messages ORDER BY timestamp DESC").fetchall()
        conn.close()

    with CACHE_LOCK:
        MESSAGES_BY_UID.clear()
        UIDS_BY_RECIPIENT.clear()
        for r in rows:
            m = dict(r)
            uid_str = m["uid"]
            MESSAGES_BY_UID[uid_str] = m
            UIDS_BY_RECIPIENT.setdefault(m["recipient"], []).append(uid_str)
        SYNC_STATE["cached_count"] = len(MESSAGES_BY_UID)


# ============================================================
# Session Signing & Google Token Verification
# ============================================================
def create_session_token(user_email: str) -> str:
    exp = int(time.time()) + 30 * 86400
    payload = json.dumps({"e": user_email.lower(), "x": exp}, separators=(",", ":")).encode("utf-8")
    b64 = base64.urlsafe_b64encode(payload).decode("ascii").rstrip("=")
    sig = hmac.new(ensure_session_secret(), b64.encode("ascii"), hashlib.sha256).hexdigest()
    return f"{b64}.{sig}"


def verify_session_token(token: str) -> str:
    if not token or "." not in token:
        return ""
    b64, sig = token.rsplit(".", 1)
    expected = hmac.new(ensure_session_secret(), b64.encode("ascii"), hashlib.sha256).hexdigest()
    if not hmac.compare_digest(sig, expected):
        return ""
    try:
        pad = "=" * ((4 - len(b64) % 4) % 4)
        data = json.loads(base64.urlsafe_b64decode(b64 + pad).decode("utf-8"))
        if int(data.get("x", 0)) < int(time.time()):
            return ""
        return str(data.get("e", "")).strip().lower()
    except Exception:
        return ""


def verify_google_id_token(id_token: str) -> tuple:
    if not GOOGLE_CLIENT_ID:
        return False, "Server me GOOGLE_CLIENT_ID env variable set nahi hai.", None
    if not id_token or len(id_token) < 40:
        return False, "Invalid Google token.", None
    url = "https://oauth2.googleapis.com/tokeninfo?id_token=" + urllib.parse.quote(id_token)
    req = urllib.request.Request(url, headers={"User-Agent": "SRKingTempMail/2.0"})
    try:
        with urllib.request.urlopen(req, timeout=8) as resp:
            info = json.loads(resp.read().decode("utf-8"))
    except Exception as e:
        return False, f"Google verification failed: {e}", None

    if info.get("aud") != GOOGLE_CLIENT_ID:
        return False, "Google Client ID mismatch.", None
    if str(info.get("email_verified", "")).lower() != "true":
        return False, "Google email verified nahi hai.", None
    user_email = (info.get("email") or "").strip().lower()
    if not user_email:
        return False, "Email missing in Google token.", None
    return True, "OK", {
        "email": user_email,
        "name": (info.get("name") or user_email.split("@")[0]).strip()[:80],
        "picture": (info.get("picture") or "").strip()[:300],
    }


# ============================================================
# Email Parsing & Smart OTP Extraction
# ============================================================
def decode_mime_header(value: str) -> str:
    if not value:
        return ""
    out = []
    for part, enc in email.header.decode_header(value):
        if isinstance(part, bytes):
            try:
                out.append(part.decode(enc or "utf-8", errors="replace"))
            except LookupError:
                out.append(part.decode("utf-8", errors="replace"))
        else:
            out.append(str(part))
    return "".join(out).strip()


def extract_all_recipients(msg: email.message.Message) -> set:
    headers = [
        "To", "Delivered-To", "X-Original-To", "X-Forwarded-To",
        "Envelope-To", "Cc", "Apparently-To", "Resent-To",
    ]
    raw_vals = []
    for h in headers:
        raw_vals.extend(msg.get_all(h, []))
    found = set()
    for _, addr in email.utils.getaddresses(raw_vals):
        addr_l = (addr or "").strip().lower()
        if "@" in addr_l:
            found.add(addr_l)
    for rec in msg.get_all("Received", []):
        for match in re.findall(r"for\s+<?([a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,})>?", rec):
            found.add(match.lower())
    return found


def extract_bodies(msg: email.message.Message) -> tuple:
    text_parts, html_parts = [], []
    if msg.is_multipart():
        for part in msg.walk():
            ctype = (part.get_content_type() or "").lower()
            if "attachment" in (part.get("Content-Disposition") or "").lower():
                continue
            payload = part.get_payload(decode=True)
            if payload is None:
                continue
            charset = part.get_content_charset() or "utf-8"
            try:
                decoded = payload.decode(charset, errors="replace")
            except LookupError:
                decoded = payload.decode("utf-8", errors="replace")
            if ctype == "text/plain":
                text_parts.append(decoded)
            elif ctype == "text/html":
                html_parts.append(decoded)
    else:
        payload = msg.get_payload(decode=True)
        if payload is not None:
            charset = msg.get_content_charset() or "utf-8"
            try:
                decoded = payload.decode(charset, errors="replace")
            except LookupError:
                decoded = payload.decode("utf-8", errors="replace")
            if (msg.get_content_type() or "").lower() == "text/html":
                html_parts.append(decoded)
            else:
                text_parts.append(decoded)

    plain_text = "\n".join(text_parts).strip()
    html_body = "\n".join(html_parts).strip()
    if not plain_text and html_body:
        stripped = re.sub(r"(?is)<(script|style).*?>.*?</\1>", " ", html_body)
        stripped = re.sub(r"(?s)<[^>]+>", " ", stripped)
        plain_text = re.sub(r"\s+", " ", html.unescape(stripped)).strip()
    return plain_text[:30000], html_body[:80000]




def send_app_login_otp(to_email: str, code: str) -> tuple:
    if not GMAIL_USER or not GMAIL_APP_PASSWORD:
        return False, "SMTP not configured on server (GMAIL_USER / GMAIL_APP_PASSWORD missing)"
    msg = EmailMessage()
    msg["Subject"] = f"{code} is your SR TempMail login code"
    msg["From"] = f"SR TempMail <{GMAIL_USER}>"
    msg["To"] = to_email
    msg.set_content(
        f"SR TempMail Verification\n\n"
        f"Your 6-digit login code is: {code}\n"
        f"This code expires in 10 minutes.\n\n"
        f"If you did not request this, you can safely ignore this email."
    )
    try:
        with smtplib.SMTP("smtp.gmail.com", 587, timeout=12) as s:
            s.ehlo()
            s.starttls()
            s.ehlo()
            s.login(GMAIL_USER, GMAIL_APP_PASSWORD)
            s.send_message(msg)
        return True, ""
    except Exception:
        try:
            with smtplib.SMTP_SSL("smtp.gmail.com", 465, timeout=12) as s:
                s.login(GMAIL_USER, GMAIL_APP_PASSWORD)
                s.send_message(msg)
            return True, ""
        except Exception as e2:
            return False, f"Failed to send OTP email: {e2}"

def sanitize_email_html(raw_html: str) -> str:
    if not raw_html:
        return ""
    cleaned = re.sub(r"(?is)<script[^>]*>.*?</script>", "", raw_html)
    cleaned = re.sub(r"""(?i)href\s*=\s*(['"])\s*javascript:[^'"]*\1""", 'href="#"', cleaned)
    cleaned = re.sub(r"""(?i)href\s*=\s*(['"])//""", r"href=\1https://", cleaned)
    def _add_target(m):
        tag = m.group(0)
        if re.search(r"(?i)\btarget\s*=", tag):
            tag = re.sub(r"""(?i)\btarget\s*=\s*['"][^'"]*['"]""", 'target="_blank"', tag)
        else:
            tag = tag[:-1] + ' target="_blank" rel="noopener noreferrer">'
        return tag
    cleaned = re.sub(r"(?is)<a\b[^>]*>", _add_target, cleaned)
    base_tag = '<base target="_blank">'
    if re.search(r"(?i)<head[^>]*>", cleaned):
        cleaned = re.sub(r"(?i)(<head[^>]*>)", r"\1" + base_tag, cleaned, count=1)
    else:
        cleaned = base_tag + cleaned
    return cleaned


def extract_verify_link(plain_text: str, html_body: str = "") -> str:
    keywords = ("verify", "confirm", "activate", "magic", "auth", "token", "login", "signin", "reset", "validate", "email-confirm")
    bad = ("unsubscribe", "optout", "privacy", "terms", "facebook.com", "twitter.com", "instagram.com/p/", "mailto:", "tel:")
    candidates = []
    if html_body:
        norm_html = re.sub(r"""(?i)href\s*=\s*(['"])//""", r"href=\1https://", html_body)
        for m in re.finditer(r"""(?is)<a\b[^>]*href=['"](https?://[^'"]+)['"][^>]*>(.*?)</a>""", norm_html):
            url = html.unescape(m.group(1)).strip()
            label = re.sub(r"<[^>]+>", " ", m.group(2)).strip().lower()
            ul = url.lower()
            if any(b in ul for b in bad):
                continue
            score = 0
            if any(k in label for k in ("verify", "confirm", "activate", "sign in", "log in", "continue", "reset", "open")):
                score += 5
            if any(k in ul for k in keywords):
                score += 3
            if score > 0:
                candidates.append((score, url))
    if not candidates and plain_text:
        for m in re.finditer(r"""https?://[^\s<>"')]+""", plain_text):
            url = m.group(0).rstrip(".,;:")
            ul = url.lower()
            if any(b in ul for b in bad):
                continue
            if any(k in ul for k in keywords):
                candidates.append((2, url))
    if candidates:
        candidates.sort(key=lambda x: x[0], reverse=True)
        return candidates[0][1]
    return ""


def extract_smart_otp(subject: str, plain_text: str, html_body: str = "") -> str:
    text_body = plain_text or ""
    if html_body and len(text_body) < 40:
        text_body = re.sub(r"(?is)<style[^>]*>.*?</style>", " ", html_body)
        text_body = html.unescape(re.sub(r"<[^>]+>", " ", text_body))
    combined = f"{subject or ''}\n{text_body[:3500]}"
    patterns = [
        r"(?i)(?:otp|verification\s*code|verify\s*code|security\s*code|passcode|login\s*code|one[- ]time\s*(?:password|code)|confirm(?:ation)?\s*code|auth(?:entication)?\s*code|pin)[^A-Za-z0-9]{0,24}\b(G-\d{4,8}|\d{4,8}|[A-Z0-9]{3,4}-[A-Z0-9]{3,4})\b",
        r"(?i)\b(G-\d{4,8}|\d{4,8})\b[\s]{1,16}(?:is\s+your|is\s+the)\s+(?:otp|code|verification|pin|passcode|login)",
        r"(?i)(?:code|pin)\s*[:#-]+\s*\b([A-Z0-9-]{4,10})\b",
    ]
    for pat in patterns:
        m = re.search(pat, combined)
        if m:
            cand = m.group(1).strip()
            if any(c.isdigit() for c in cand) and not re.fullmatch(r"20[2-3]\d", cand):
                return cand
    if html_body:
        for m in re.finditer(r"(?is)<(?:strong|b|code|h1|h2|span|td)[^>]*>\s*(\d{4,8}|G-\d{6}|[A-Z0-9]{3,4}-[A-Z0-9]{3,4})\s*</(?:strong|b|code|h1|h2|span|td)>", html_body):
            cand = m.group(1).strip()
            if any(c.isdigit() for c in cand) and not re.fullmatch(r"20[2-3]\d", cand):
                return cand
    m_subj = re.search(r"\b(\d{6}|\d{4})\b", subject or "")
    if m_subj and not re.fullmatch(r"20[2-3]\d", m_subj.group(1)):
        return m_subj.group(1)
    return ""


def extract_otp(subject: str, plain_text: str) -> str:
    combined = f"{subject}\n{plain_text[:2500]}"
    patterns = [
        r"(?i)(?:otp|verification\s*code|verify\s*code|security\s*code|passcode|login\s*code|one[- ]time\s*(?:password|code)|confirm(?:ation)?\s*code|pin)[\s:is#-]{0,20}\b(\d{4,8})\b",
        r"(?i)\b(\d{4,8})\b[\s]{1,12}(?:is\s+your|is\s+the)\s+(?:otp|code|verification|pin|passcode)",
        r"(?i)(?:code|pin)[\s:]{1,8}\b([A-Z0-9]{4,8})\b",
    ]
    for pat in patterns:
        m = re.search(pat, combined)
        if m:
            cand = m.group(1)
            if any(c.isdigit() for c in cand) and not re.fullmatch(r"20[2-3]\d", cand):
                return cand
    m_subj = re.search(r"\b(\d{6})\b", subject or "")
    return m_subj.group(1) if m_subj else ""


def parse_sender(from_header: str) -> tuple:
    decoded = decode_mime_header(from_header)
    name, addr = email.utils.parseaddr(decoded)
    name = name.strip().strip('"') or (addr.split("@")[0] if addr else "Unknown")
    return name[:80], (addr or decoded)[:140]


def format_rel_time(ts: int) -> str:
    if not ts:
        return "Just now"
    diff = int(time.time()) - ts
    if diff < 60:
        return "Just now"
    if diff < 3600:
        return f"{diff // 60}m ago"
    if diff < 86400:
        return f"{diff // 3600}h ago"
    return datetime.datetime.fromtimestamp(ts, IST_TZ).strftime("%d %b, %I:%M %p")


def store_message_in_cache_and_db(m: dict) -> None:
    with DB_LOCK:
        conn = get_db()
        conn.execute(
            """
            INSERT OR REPLACE INTO messages
            (uid, recipient, from_name, from_email, subject, snippet, plain_text, html_body, otp, timestamp, synced_at)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                m["uid"], m["recipient"], m["from_name"], m["from_email"],
                m["subject"], m["snippet"], m["plain_text"], m["html_body"],
                m["otp"], m["timestamp"], m["synced_at"],
            ),
        )
        conn.commit()
        conn.close()

    with CACHE_LOCK:
        uid_str = m["uid"]
        MESSAGES_BY_UID[uid_str] = m
        lst = UIDS_BY_RECIPIENT.setdefault(m["recipient"], [])
        if uid_str not in lst:
            lst.insert(0, uid_str)
            lst.sort(key=lambda u: MESSAGES_BY_UID.get(u, {}).get("timestamp", 0), reverse=True)
        SYNC_STATE["cached_count"] = len(MESSAGES_BY_UID)


# ============================================================
# Persistent Keep-Alive IMAP Worker (2s Fast Sync, Zero Re-Login)
# ============================================================
def _scan_folder(conn: imaplib.IMAP4_SSL, folder_name: str, uid_prefix: str, folder_uids: dict, now: int) -> None:
    sel_typ, _ = conn.select(folder_name, readonly=True)
    if sel_typ != "OK":
        return

    last_uid = int(folder_uids.get(uid_prefix, 0))
    if last_uid > 0:
        typ, data = conn.uid("search", None, f"UID {last_uid + 1}:*")
    else:
        typ, data = conn.uid("search", None, "ALL")

    if typ != "OK" or not data or not data[0]:
        return

    uids = data[0].split()
    if last_uid == 0:
        uids = uids[-INITIAL_SCAN_LIMIT:]
    else:
        uids = [u for u in uids if u.isdigit() and int(u) > last_uid]

    for uid_b in uids:
        uid_str = uid_b.decode("ascii", errors="ignore")
        if uid_str.isdigit():
            last_uid = max(last_uid, int(uid_str))
        ftyp, msg_data = conn.uid("fetch", uid_b, "(BODY.PEEK[])")
        if ftyp != "OK" or not msg_data:
            continue
        raw_email = None
        for item in msg_data:
            if isinstance(item, tuple) and len(item) >= 2:
                raw_email = item[1]
                break
        if not raw_email:
            continue

        msg = email.message_from_bytes(raw_email)
        recips = extract_all_recipients(msg)
        domain_recips = [
            r for r in recips
            if r.endswith("@" + DOMAIN) and r not in EXCLUDED_EMAILS
        ]
        if not domain_recips:
            continue

        sender_name, sender_email = parse_sender(msg.get("From", ""))
        subject = decode_mime_header(msg.get("Subject", "")) or "(No Subject)"
        try:
            ts = int(email.utils.parsedate_to_datetime(msg.get("Date", "")).timestamp())
        except Exception:
            ts = now
        plain_text, html_body = extract_bodies(msg)
        otp = extract_otp(subject, plain_text)
        snippet = re.sub(r"\s+", " ", plain_text).strip()[:140] or "Open message to view"

        for r_addr in domain_recips:
            uid_key = f"{uid_prefix}:{uid_str}" if len(domain_recips) == 1 else f"{uid_prefix}:{uid_str}:{r_addr}"
            record = {
                "uid": uid_key,
                "recipient": r_addr,
                "from_name": sender_name,
                "from_email": sender_email,
                "subject": subject[:200],
                "snippet": snippet,
                "plain_text": plain_text,
                "html_body": html_body,
                "otp": otp,
                "timestamp": ts,
                "synced_at": now,
            }
            store_message_in_cache_and_db(record)

    folder_uids[uid_prefix] = last_uid


def imap_worker_loop() -> None:
    conn = None
    cycle = 0
    while True:
        if not GMAIL_USER or not GMAIL_APP_PASSWORD:
            SYNC_STATE["configured"] = False
            SYNC_STATE["connected"] = False
            SYNC_STATE["last_error"] = "GMAIL_USER / GMAIL_APP_PASSWORD not set"
            SYNC_WAKE_EVENT.wait(timeout=10)
            SYNC_WAKE_EVENT.clear()
            continue

        SYNC_STATE["configured"] = True
        old_timeout = socket.getdefaulttimeout()
        socket.setdefaulttimeout(IMAP_TIMEOUT)
        try:
            if conn is None:
                conn = imaplib.IMAP4_SSL(IMAP_HOST, IMAP_PORT)
                conn.login(GMAIL_USER, GMAIL_APP_PASSWORD)
            else:
                conn.noop()

            folder_uids = SYNC_STATE.setdefault("last_uid_by_folder", {})
            now = int(time.time())
            _scan_folder(conn, "INBOX", "in", folder_uids, now)
            # Scan Spam every 2nd cycle (every ~4s) to keep INBOX ultra snappy
            if cycle % 2 == 0:
                _scan_folder(conn, '"[Gmail]/Spam"', "sp", folder_uids, now)
            cycle += 1

            SYNC_STATE["last_uid"] = int(folder_uids.get("in", 0))
            SYNC_STATE["connected"] = True
            SYNC_STATE["last_sync_ts"] = now
            SYNC_STATE["last_error"] = ""
        except Exception as e:
            SYNC_STATE["connected"] = False
            SYNC_STATE["last_error"] = str(e)[:180]
            if conn is not None:
                try:
                    conn.logout()
                except Exception:
                    pass
                try:
                    conn.shutdown()
                except Exception:
                    pass
                conn = None
        finally:
            socket.setdefaulttimeout(old_timeout)

        SYNC_WAKE_EVENT.wait(timeout=IMAP_POLL_SECONDS)
        SYNC_WAKE_EVENT.clear()


# ============================================================
# User & Quota Helpers
# ============================================================
def get_user_profile(user_email: str) -> dict:
    e = user_email.strip().lower()
    is_admin = (e == ADMIN_EMAIL)
    t_ist = today_ist()
    with DB_LOCK:
        conn = get_db()
        row = conn.execute("SELECT * FROM users WHERE email = ?", (e,)).fetchone()
        if not row:
            now = int(time.time())
            conn.execute(
                "INSERT INTO users (email, name, enabled, daily_limit, created_at, last_login) VALUES (?, '', ?, ?, ?, ?)",
                (e, 1 if is_admin else 0, 0 if is_admin else 5, now, now),
            )
            conn.commit()
            row = conn.execute("SELECT * FROM users WHERE email = ?", (e,)).fetchone()
        used_today = conn.execute(
            "SELECT COUNT(*) AS c FROM aliases WHERE owner_email = ? AND created_date = ?",
            (e, t_ist),
        ).fetchone()["c"]
        aliases = [
            r["alias"]
            for r in conn.execute(
                "SELECT alias FROM aliases WHERE owner_email = ? ORDER BY created_at DESC LIMIT 20",
                (e,),
            ).fetchall()
        ]
        conn.close()

    return {
        "email": e,
        "name": row["name"] or e.split("@")[0],
        "picture": row["picture"] or "",
        "is_admin": is_admin,
        "enabled": True if is_admin else bool(row["enabled"]),
        "daily_limit": 0 if is_admin else int(row["daily_limit"]),
        "used_today": int(used_today),
        "aliases": aliases,
    }


def create_user_alias(user_email: str, custom_prefix: str = "") -> tuple:
    prof = get_user_profile(user_email)
    if not prof["enabled"]:
        return False, "Aapke Gmail ko abhi Admin permission nahi mili hai.", None
    limit = prof["daily_limit"]
    if not prof["is_admin"] and limit > 0 and prof["used_today"] >= limit:
        return False, f"Aaj ka daily limit ({limit}/day) poora ho gaya. Kal 12:00 AM IST pe reset hoga.", None

    prefix = sanitize_prefix(custom_prefix) if custom_prefix else generate_random_prefix()
    alias = f"{prefix}@{DOMAIN}".lower()
    if alias in EXCLUDED_EMAILS:
        return False, "Ye address reserved hai, koi aur naam try karo.", None

    now = int(time.time())
    t_ist = today_ist()
    with DB_LOCK:
        conn = get_db()
        existing = conn.execute("SELECT owner_email FROM aliases WHERE alias = ?", (alias,)).fetchone()
        if existing:
            if existing["owner_email"] == prof["email"]:
                conn.close()
                return True, "Already yours", alias
            conn.close()
            if custom_prefix:
                return False, "Ye custom naam pehle se kisi aur ke paas hai, dusra try karo.", None
            alias = f"{generate_random_prefix()}{secrets.randbelow(90)+10}@{DOMAIN}".lower()
            conn = get_db()
        conn.execute(
            "INSERT INTO aliases (alias, owner_email, created_date, created_at) VALUES (?, ?, ?, ?)",
            (alias, prof["email"], t_ist, now),
        )
        conn.commit()
        conn.close()
    return True, "Created", alias


# ============================================================
# Live 3D Animated Premium UI (Zero-Blink Smart DOM Diffing)
# ============================================================
HTML_PAGE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8" />
<meta name="viewport" content="width=device-width, initial-scale=1.0, viewport-fit=cover" />
<title>SR KING — Private Temp Mail (__DOMAIN__)</title>
<meta name="description" content="Private, ultra-fast disposable @__DOMAIN__ email & auto-OTP vault with 2-second live sync." />
<link rel="preconnect" href="https://fonts.googleapis.com" />
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin />
<link href="https://fonts.googleapis.com/css2?family=Space+Grotesk:wght@500;700&family=Syne:wght@700;800&family=JetBrains+Mono:wght@500;700&display=swap" rel="stylesheet" />
<script src="https://accounts.google.com/gsi/client" async defer></script>
<script src="https://cdn.jsdelivr.net/npm/three@0.160.0/build/three.min.js" defer></script>
<script src="https://cdn.jsdelivr.net/npm/gsap@3.12.5/dist/gsap.min.js" defer></script>
<style>
  :root {
    --bg: #07090d;
    --surface: #0d1118;
    --surface-2: #121822;
    --line: rgba(255, 255, 255, 0.09);
    --line-strong: rgba(255, 255, 255, 0.18);
    --text: #f3f5f8;
    --muted: #8a94a6;
    --emerald: #10b981;
    --emerald-bright: #34d399;
    --gold: #d4a853;
    --danger: #ef4444;
    --warn: #f59e0b;
    --font-display: "Syne", -apple-system, BlinkMacSystemFont, sans-serif;
    --font-sans: "Space Grotesk", -apple-system, BlinkMacSystemFont, sans-serif;
    --font-mono: "JetBrains Mono", ui-monospace, SFMono-Regular, monospace;
  }
  * { box-sizing: border-box; margin: 0; padding: 0; -webkit-tap-highlight-color: transparent; }
  html, body {
    background: var(--bg); color: var(--text);
    font-family: var(--font-sans); min-height: 100vh;
    overflow-x: hidden; line-height: 1.45;
    padding-bottom: env(safe-area-inset-bottom, 0px);
  }

  /* Subtle Architectural Studio Gradient (Zero Neon Slop) */
  .studio-bg {
    position: fixed; inset: 0; pointer-events: none; z-index: 0;
    background:
      radial-gradient(900px circle at 50% 0%, rgba(26, 36, 54, 0.55) 0%, transparent 55%),
      radial-gradient(500px circle at 85% 20%, rgba(16, 185, 129, 0.08) 0%, transparent 60%);
  }

  .wrap {
    position: relative; z-index: 1; max-width: 880px; margin: 0 auto;
    padding: max(14px, env(safe-area-inset-top)) 14px 64px;
  }

  /* Editorial Top Navigation */
  .topbar {
    display: flex; align-items: center; justify-content: space-between; gap: 10px;
    padding-bottom: 12px; border-bottom: 1px solid var(--line); margin-bottom: 16px;
  }
  .brand { display: flex; align-items: center; gap: 10px; }
  .brand-mark {
    width: 36px; height: 36px; border-radius: 10px;
    background: #f3f5f8; color: #07090d;
    display: grid; place-items: center; font-family: var(--font-display);
    font-weight: 800; font-size: 14px; letter-spacing: -0.04em;
  }
  .b-title { font-family: var(--font-display); font-size: 15.5px; font-weight: 800; letter-spacing: -0.02em; }
  .b-sub { font-family: var(--font-mono); font-size: 10.5px; color: var(--muted); display: flex; align-items: center; gap: 6px; text-transform: uppercase; letter-spacing: 0.06em; }
  .live-dot { width: 6px; height: 6px; border-radius: 50%; background: var(--emerald-bright); box-shadow: 0 0 8px var(--emerald); }

  .nav-right { display: flex; align-items: center; gap: 8px; }
  .btn-admin {
    display: none; align-items: center; gap: 6px;
    background: rgba(212, 168, 83, 0.14); border: 1px solid rgba(212, 168, 83, 0.5);
    color: #f6d88b; padding: 7px 12px; border-radius: 8px;
    font-family: var(--font-mono); font-size: 11.5px; font-weight: 700; cursor: pointer;
    min-height: 36px;
  }
  .btn-admin.show { display: inline-flex; }
  .user-pill {
    display: none; align-items: center; gap: 7px;
    background: var(--surface); border: 1px solid var(--line-strong);
    padding: 4px 10px 4px 5px; border-radius: 999px; font-size: 12px; font-weight: 700;
    color: var(--text); cursor: pointer; min-height: 36px;
  }
  .user-pill.show { display: inline-flex; }
  .user-pill img { width: 24px; height: 24px; border-radius: 50%; object-fit: cover; }
  .av-fb {
    width: 24px; height: 24px; border-radius: 50%; background: var(--emerald);
    color: #04130d; display: grid; place-items: center; font-weight: 800; font-size: 11px;
  }

  /* Cinematic Editorial 3D Hardware Stage (Reference A Typography + Reference C Exploded 3D Hardware) */
  .stage-section {
    position: relative; border: 1px solid var(--line); border-radius: 20px;
    background: linear-gradient(180deg, rgba(16, 22, 34, 0.85) 0%, rgba(9, 12, 18, 0.96) 100%);
    overflow: hidden; margin-bottom: 16px;
  }
  .stage-header {
    display: flex; align-items: center; justify-content: space-between; gap: 8px;
    padding: 11px 14px; border-bottom: 1px solid var(--line);
    font-family: var(--font-mono); font-size: 10.5px; color: var(--muted);
    letter-spacing: 0.08em; text-transform: uppercase;
  }
  .stage-canvas-wrap {
    position: relative; width: 100%; height: 270px; touch-action: pan-y; cursor: grab;
    display: flex; align-items: center; justify-content: center;
  }
  @media (min-width: 640px) { .stage-canvas-wrap { height: 320px; } }
  .stage-canvas-wrap:active { cursor: grabbing; }

  /* Oversized Editorial Typography Layered Behind the Real 3D Hardware */
  .bg-display-type {
    position: absolute; inset: 0; display: flex; flex-direction: column;
    align-items: center; justify-content: center; pointer-events: none; user-select: none;
    overflow: hidden; z-index: 0;
  }
  .bg-display-type span {
    font-family: var(--font-display); font-weight: 800;
    font-size: clamp(54px, 16vw, 132px); line-height: 0.88;
    letter-spacing: -0.04em; color: rgba(255, 255, 255, 0.045);
    white-space: nowrap;
  }
  #hardware3d { position: relative; z-index: 1; width: 100%; height: 100%; display: block; }

  .fallback-3d {
    display: none; position: relative; z-index: 1; text-align: center; padding: 24px;
  }
  .fallback-3d.show { display: block; }

  /* HALDEN-Style Camera & Exploded Layer Controls (Touch-Friendly 44px Hit Targets) */
  .stage-controls {
    display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between;
    gap: 8px; padding: 10px 12px; border-top: 1px solid var(--line);
    background: rgba(7, 9, 13, 0.78);
  }
  .cam-modes { display: flex; gap: 6px; flex-wrap: wrap; }
  .cam-btn {
    background: transparent; color: var(--muted); border: 1px solid var(--line);
    border-radius: 8px; padding: 7px 11px; min-height: 36px;
    font-family: var(--font-mono); font-size: 11px; font-weight: 700;
    letter-spacing: 0.04em; cursor: pointer; transition: all 0.18s;
  }
  .cam-btn.active {
    background: #f3f5f8; color: #07090d; border-color: #f3f5f8;
  }
  .cam-hint {
    font-family: var(--font-mono); font-size: 10.5px; color: var(--muted);
    display: flex; align-items: center; gap: 8px;
  }
  .btn-reset {
    background: transparent; border: 1px solid var(--line); color: var(--muted);
    border-radius: 7px; padding: 5px 9px; font-family: var(--font-mono); font-size: 10.5px;
    cursor: pointer; min-height: 32px;
  }
  .btn-reset:hover { color: var(--text); border-color: var(--line-strong); }

  /* Login & Pending Editorial Panels */
  .hidden { display: none !important; }
  .auth-panel {
    border: 1px solid var(--line-strong); border-radius: 20px; background: var(--surface);
    padding: 28px 20px; text-align: center; max-width: 460px; margin: 0 auto;
  }
  .auth-panel h1 { font-family: var(--font-display); font-size: 22px; font-weight: 800; margin-bottom: 8px; }
  .auth-panel p { font-size: 13.5px; color: var(--muted); margin-bottom: 20px; }
  .g-btn-wrap { display: flex; justify-content: center; min-height: 44px; }
  .badge-lock {
    display: inline-flex; align-items: center; gap: 6px; margin-bottom: 12px;
    background: rgba(245, 158, 11, 0.12); border: 1px solid rgba(245, 158, 11, 0.45);
    color: #fde68a; padding: 5px 12px; border-radius: 999px; font-family: var(--font-mono); font-size: 11px; font-weight: 700;
  }

  /* Active Email Command Bar */
  .command-card {
    border: 1px solid var(--line-strong); border-radius: 20px; background: var(--surface);
    padding: 18px 16px; margin-bottom: 16px;
  }
  .cmd-top {
    display: flex; align-items: center; justify-content: space-between; gap: 8px;
    margin-bottom: 10px; font-family: var(--font-mono); font-size: 10.5px;
    color: var(--muted); text-transform: uppercase; letter-spacing: 0.08em;
  }
  .quota-tag {
    color: var(--emerald-bright); background: rgba(16, 185, 129, 0.12);
    border: 1px solid rgba(16, 185, 129, 0.35); padding: 3px 10px; border-radius: 999px;
    font-weight: 700; text-transform: none; letter-spacing: 0;
  }
  .addr-bar {
    display: flex; align-items: center; gap: 10px;
    background: #07090d; border: 1px solid var(--line-strong); border-radius: 14px;
    padding: 12px 12px 12px 14px; transition: border-color 0.2s;
  }
  .addr-bar.flash { border-color: var(--emerald-bright); }
  .addr-text {
    flex: 1; font-family: var(--font-mono); font-size: clamp(14px, 3.8vw, 18px);
    font-weight: 700; color: #ffffff; word-break: break-all;
    transition: opacity 0.16s, transform 0.16s;
  }
  .addr-text.swap { opacity: 0; transform: translateY(-4px); }

  .btn-primary {
    flex-shrink: 0; background: var(--emerald); color: #04130d;
    border: none; border-radius: 10px; padding: 10px 16px; min-height: 44px;
    font-family: var(--font-sans); font-size: 13.5px; font-weight: 700; cursor: pointer;
    transition: transform 0.12s, background 0.15s;
  }
  .btn-primary:hover { background: var(--emerald-bright); }
  .btn-primary:active { transform: scale(0.96); }

  .cmd-actions { display: grid; grid-template-columns: repeat(2, 1fr); gap: 8px; margin-top: 10px; }
  .btn-outline {
    display: inline-flex; align-items: center; justify-content: center; gap: 7px;
    background: var(--surface-2); color: var(--text); border: 1px solid var(--line);
    border-radius: 11px; padding: 10px 12px; min-height: 44px;
    font-size: 13px; font-weight: 700; cursor: pointer; transition: border-color 0.15s, transform 0.12s;
  }
  .btn-outline:hover { border-color: var(--line-strong); }
  .btn-outline:active { transform: scale(0.97); }
  .spin { animation: spinOnce 0.45s cubic-bezier(0.22, 1, 0.36, 1); }
  @keyframes spinOnce { from { transform: rotate(0deg); } to { transform: rotate(360deg); } }

  .custom-bar { display: none; margin-top: 10px; gap: 8px; align-items: center; }
  .custom-bar.open { display: flex; }
  .custom-in {
    flex: 1; display: flex; align-items: center; background: #07090d;
    border: 1px solid var(--line-strong); border-radius: 11px; padding: 0 12px; min-height: 44px;
  }
  .custom-in input {
    width: 100%; background: transparent; border: none; outline: none;
    color: var(--text); font-family: var(--font-mono); font-size: 13.5px;
  }
  .custom-dom { color: var(--emerald-bright); font-family: var(--font-mono); font-size: 13px; font-weight: 700; }

  .chips { display: flex; gap: 7px; margin-top: 12px; overflow-x: auto; scrollbar-width: none; padding-bottom: 2px; }
  .chips::-webkit-scrollbar { display: none; }
  .chip {
    flex-shrink: 0; font-family: var(--font-mono); font-size: 11.5px;
    padding: 6px 12px; border-radius: 999px; background: #07090d; color: var(--muted);
    border: 1px solid var(--line); cursor: pointer; min-height: 32px;
  }
  .chip.active { background: rgba(16, 185, 129, 0.14); color: var(--emerald-bright); border-color: rgba(16, 185, 129, 0.45); font-weight: 700; }

  /* Inbox Panel (Zero-Blink Smart DOM Diffing) */
  .inbox-card { border: 1px solid var(--line-strong); border-radius: 20px; background: var(--surface); overflow: hidden; }
  .inbox-head {
    display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 10px;
    padding: 12px 14px; border-bottom: 1px solid var(--line); background: rgba(7, 9, 13, 0.6);
  }
  .tabs { display: inline-flex; background: #07090d; border-radius: 10px; padding: 3px; border: 1px solid var(--line); }
  .tab {
    border: none; background: transparent; color: var(--muted); padding: 6px 12px; min-height: 34px;
    border-radius: 7px; font-size: 12px; font-weight: 700; cursor: pointer;
  }
  .tab.active { background: var(--surface-2); color: var(--text); }
  .ref-ctrl { display: flex; align-items: center; gap: 8px; }
  .sync-pill {
    display: inline-flex; align-items: center; gap: 6px; font-family: var(--font-mono); font-size: 10.5px;
    color: var(--emerald-bright); padding: 4px 9px; border-radius: 999px;
    border: 1px solid rgba(16, 185, 129, 0.3); background: rgba(16, 185, 129, 0.08);
  }
  .btn-sm {
    background: var(--surface-2); border: 1px solid var(--line-strong); color: var(--text);
    border-radius: 8px; padding: 6px 11px; min-height: 34px; font-size: 12px; font-weight: 700; cursor: pointer;
  }

  .empty { padding: 38px 18px; text-align: center; }
  .empty h3 { font-family: var(--font-display); font-size: 16px; font-weight: 700; margin-bottom: 5px; }
  .empty p { font-size: 13px; color: var(--muted); max-width: 360px; margin: 0 auto; }

  .mail-row {
    display: flex; align-items: flex-start; gap: 12px; padding: 15px 16px;
    border-bottom: 1px solid var(--line); cursor: pointer; transition: background 0.14s;
  }
  .mail-row:last-child { border-bottom: none; }
  .mail-row:hover { background: rgba(255, 255, 255, 0.03); }
  .mail-row.mail-new { animation: slideNew 0.36s cubic-bezier(0.16, 1, 0.3, 1) forwards; }
  @keyframes slideNew {
    0% { opacity: 0; transform: translate3d(0, -12px, 0); background: rgba(16, 185, 129, 0.14); }
    100% { opacity: 1; transform: translate3d(0, 0, 0); background: transparent; }
  }
  .av {
    flex-shrink: 0; width: 40px; height: 40px; border-radius: 10px;
    background: var(--surface-2); border: 1px solid var(--line-strong);
    display: grid; place-items: center; font-family: var(--font-display);
    font-weight: 800; font-size: 15px; color: var(--emerald-bright);
  }
  .m-main { flex: 1; min-width: 0; }
  .m-top { display: flex; justify-content: space-between; gap: 8px; }
  .m-from { font-size: 14px; font-weight: 700; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  .m-time { font-family: var(--font-mono); font-size: 11px; color: var(--muted); white-space: nowrap; }
  .m-subj { font-size: 13.5px; font-weight: 600; color: #e2e8f0; margin-top: 2px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  .m-snip { font-size: 12.5px; color: var(--muted); margin-top: 2px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  .m-tags { display: flex; flex-wrap: wrap; gap: 6px; margin-top: 8px; }
  .otp-btn {
    background: rgba(16, 185, 129, 0.16); border: 1px solid rgba(16, 185, 129, 0.5);
    color: var(--emerald-bright); font-family: var(--font-mono); font-size: 12.5px; font-weight: 700;
    padding: 5px 12px; border-radius: 8px; cursor: pointer; min-height: 32px;
  }
  .to-tag { font-family: var(--font-mono); font-size: 11px; color: var(--muted); background: #07090d; padding: 4px 8px; border-radius: 6px; border: 1px solid var(--line); }

  /* Modals */
  .backdrop {
    position: fixed; inset: 0; z-index: 50; background: rgba(4, 6, 10, 0.84);
    backdrop-filter: blur(8px); display: none; align-items: center; justify-content: center; padding: 12px;
  }
  .backdrop.open { display: flex; }
  .modal {
    width: 100%; max-width: 720px; max-height: 90vh; background: var(--surface);
    border: 1px solid var(--line-strong); border-radius: 20px; overflow: hidden;
    display: flex; flex-direction: column; box-shadow: 0 30px 80px rgba(0, 0, 0, 0.85);
  }
  .m-head {
    display: flex; align-items: center; justify-content: space-between; gap: 10px;
    padding: 14px 16px; border-bottom: 1px solid var(--line); background: #07090d;
  }
  .m-head h2 { font-family: var(--font-display); font-size: 15px; font-weight: 800; }
  .m-body { padding: 16px; overflow-y: auto; flex: 1; }
  .btn-x { background: var(--surface-2); color: var(--text); border: 1px solid var(--line-strong); width: 36px; height: 36px; border-radius: 9px; cursor: pointer; }

  .add-user-row { display: grid; grid-template-columns: 1fr 110px auto; gap: 8px; margin-bottom: 14px; }
  @media (max-width: 540px) { .add-user-row { grid-template-columns: 1fr 1fr; } .add-user-row button { grid-column: span 2; } }
  .in-dark {
    background: #07090d; color: var(--text); border: 1px solid var(--line-strong);
    border-radius: 10px; padding: 10px 12px; font-size: 13.5px; outline: none; width: 100%; min-height: 44px;
  }
  .in-dark:focus { border-color: var(--emerald); }
  .admin-stats { display: flex; flex-wrap: wrap; gap: 8px; margin-bottom: 14px; font-family: var(--font-mono); font-size: 11.5px; }
  .stat-pill { background: #07090d; border: 1px solid var(--line); padding: 6px 10px; border-radius: 8px; color: var(--muted); }
  .stat-pill strong { color: var(--text); }
  .u-card {
    display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 10px;
    background: #07090d; border: 1px solid var(--line); border-radius: 12px; padding: 12px 14px; margin-bottom: 10px;
  }
  .u-info { min-width: 180px; flex: 1; }
  .u-email { font-size: 13.5px; font-weight: 700; word-break: break-all; }
  .u-meta { font-family: var(--font-mono); font-size: 11px; color: var(--muted); margin-top: 3px; }
  .u-ctrl { display: flex; align-items: center; gap: 7px; flex-wrap: wrap; }
  .limit-in {
    width: 72px; background: var(--surface); color: var(--text); border: 1px solid var(--line-strong);
    border-radius: 8px; padding: 6px 8px; font-family: var(--font-mono); font-size: 12.5px; font-weight: 700; text-align: center; min-height: 36px;
  }
  .btn-toggle { border: none; border-radius: 8px; padding: 7px 11px; min-height: 36px; font-size: 12px; font-weight: 700; cursor: pointer; }
  .btn-toggle.on { background: rgba(16, 185, 129, 0.16); color: var(--emerald-bright); border: 1px solid rgba(16, 185, 129, 0.45); }
  .btn-toggle.off { background: rgba(239, 68, 68, 0.14); color: #fca5a5; border: 1px solid rgba(239, 68, 68, 0.4); }
  .btn-save-u { background: rgba(255, 255, 255, 0.08); color: var(--text); border: 1px solid var(--line-strong); border-radius: 8px; padding: 7px 11px; min-height: 36px; font-size: 12px; font-weight: 700; cursor: pointer; }

  .reader-frame { width: 100%; height: 420px; border: 1px solid var(--line); border-radius: 12px; background: #fff; }
  .reader-plain {
    white-space: pre-wrap; word-break: break-word; font-family: var(--font-mono); font-size: 12.5px;
    background: #07090d; border: 1px solid var(--line); border-radius: 12px; padding: 14px; max-height: 420px; overflow-y: auto;
  }
  .toast {
    position: fixed; bottom: max(20px, env(safe-area-inset-bottom)); left: 50%;
    transform: translate3d(-50%, 16px, 0); background: #f3f5f8; color: #07090d;
    font-weight: 700; font-size: 13px; padding: 10px 18px; border-radius: 999px;
    z-index: 99; opacity: 0; pointer-events: none; transition: opacity 0.2s, transform 0.2s;
  }
  .toast.show { opacity: 1; transform: translate3d(-50%, 0, 0); }
  .toast.err { background: var(--danger); color: #fff; }
</style>
</head>
<body>
<div class="studio-bg"></div>
<div class="wrap">
  <header class="topbar">
    <div class="brand">
      <div class="brand-mark">SR</div>
      <div>
        <div class="b-title">SR KING MAIL</div>
        <div class="b-sub"><span class="live-dot"></span> __DOMAIN__ • 2S LIVE SYNC</div>
      </div>
    </div>
    <div class="nav-right">
      <button class="btn-admin" id="adminNavBtn" onclick="openAdmin()">ADMIN</button>
      <button class="user-pill" id="userPill" onclick="logoutConfirm()" title="Sign out">
        <span id="userAvWrap"></span>
        <span id="userNameLbl"></span>
      </button>
    </div>
  </header>

  <!-- REAL 3D HARDWARE VAULT STAGE (Exploded 4-Layer Titanium/Glass/PCB Mail Core) -->
  <section class="stage-section" aria-label="Interactive 3D Mail Vault">
    <div class="stage-header">
      <span id="stageReadout">01 / 03 — SEALED VAULT</span>
      <span id="tierBadge">3D ENGINE</span>
    </div>
    <div class="stage-canvas-wrap" id="stageWrap">
      <div class="bg-display-type" aria-hidden="true"><span>TEMP MAIL</span></div>
      <canvas id="hardware3d"></canvas>
      <div class="fallback-3d" id="fallback3d">
        <div style="font-family:var(--font-display);font-size:20px;font-weight:800;margin-bottom:6px;">SRK-01 ENCRYPTED VAULT</div>
        <div style="font-family:var(--font-mono);font-size:12px;color:var(--muted);">Private @__DOMAIN__ Catch-All • 2s Live Sync</div>
      </div>
    </div>
    <div class="stage-controls">
      <div class="cam-modes" role="tablist" aria-label="3D Vault View Modes">
        <button class="cam-btn active" id="modeSealed" onclick="setVaultMode('sealed')">01 SEALED</button>
        <button class="cam-btn" id="modeExploded" onclick="setVaultMode('exploded')">02 EXPLODED</button>
        <button class="cam-btn" id="modeCore" onclick="setVaultMode('core')">03 OTP CORE</button>
      </div>
      <div class="cam-hint">
        <span>Drag to rotate</span>
        <button class="btn-reset" onclick="resetVaultView()">Reset</button>
      </div>
    </div>
  </section>

  <!-- Instant Loading / Wake-up Panel (prevents blank screen on cold start) -->
  <section id="loadingView" class="auth-panel">
    <div class="badge-lock" style="background:rgba(16,185,129,0.12);border-color:rgba(16,185,129,0.4);color:#6ee7b7;">CONNECTING</div>
    <h1 id="loadingTitle">Opening Secure Inbox...</h1>
    <p id="loadingSub">Syncing session with SR King Mail server. This takes a moment if the server is waking up.</p>
    <button id="loadingRetryBtn" class="btn-primary hidden" onclick="checkMe(0)">Retry Connection</button>
  </section>

  <!-- Login Panel -->
  <section id="loginView" class="auth-panel hidden">
    <h1>Private Access Only</h1>
    <p>Instant <strong>@__DOMAIN__</strong> disposable addresses and real-time OTP capture. Continue with Google to open your isolated inbox.</p>
    <div id="googleBtn" class="g-btn-wrap"></div>
    <p id="loginErr" style="color:#fca5a5;margin-top:14px;margin-bottom:0;font-size:12.5px;"></p>
  </section>

  <!-- Pending Approval Panel -->
  <section id="pendingView" class="auth-panel hidden">
    <div class="badge-lock">APPROVAL REQUIRED</div>
    <h1>Permission Pending</h1>
    <p>Your Google account (<strong id="pendingEmail"></strong>) is not enabled yet. Ask the admin to activate your daily quota.</p>
    <button class="btn-primary" onclick="checkMe()">Refresh Access Status</button>
    <div style="margin-top:12px;"><button class="btn-sm" onclick="logout()">Sign Out</button></div>
  </section>

  <!-- Active Temp Mail Workspace -->
  <main id="appView" class="hidden">
    <section class="command-card">
      <div class="cmd-top">
        <span>Active Disposable Address</span>
        <span class="quota-tag" id="quotaBadge">Unlimited</span>
      </div>
      <div class="addr-bar" id="emailStage">
        <div class="addr-text" id="activeEmail">Generating...</div>
        <button class="btn-primary" onclick="copyActive()"><span id="copyLbl">Copy</span></button>
      </div>
      <div class="cmd-actions">
        <button class="btn-outline" onclick="createAlias(false, this)"><span class="ico">↻</span> New Random</button>
        <button class="btn-outline" onclick="toggleCustom()"><span>✎</span> Custom Alias</button>
      </div>
      <div class="custom-bar" id="customBar">
        <div class="custom-in">
          <input id="customPrefix" type="text" placeholder="e.g. signup99" onkeydown="if(event.key==='Enter') createAlias(true)" />
          <span class="custom-dom">@__DOMAIN__</span>
        </div>
        <button class="btn-primary" onclick="createAlias(true)">Create</button>
      </div>
      <div class="chips" id="aliasChips"></div>
    </section>

    <section class="inbox-card">
      <div class="inbox-head">
        <div class="tabs">
          <button class="tab active" id="tabSingle" onclick="setMode('single')">Current Inbox</button>
          <button class="tab" id="tabAll" onclick="setMode('all')">All My Mails</button>
        </div>
        <div class="ref-ctrl">
          <span class="sync-pill"><span class="live-dot"></span> LIVE</span>
          <button class="btn-sm" onclick="fetchInbox(true)" id="refBtn">Refresh</button>
        </div>
      </div>
      <div id="inboxBody"></div>
    </section>
  </main>
</div>

<!-- Email Reader Modal -->
<div class="backdrop" id="readerModal" onclick="if(event.target===this) closeModal('readerModal')">
  <div class="modal">
    <div class="m-head">
      <h2 id="rSubj" style="overflow:hidden;text-overflow:ellipsis;white-space:nowrap;">Email</h2>
      <button class="btn-x" onclick="closeModal('readerModal')" aria-label="Close">✕</button>
    </div>
    <div class="m-body">
      <div id="rMeta" style="font-size:12.5px;color:var(--muted);margin-bottom:12px;line-height:1.6;"></div>
      <div id="rOtp" style="margin-bottom:12px;display:none;"></div>
      <div style="display:flex;gap:8px;margin-bottom:10px;">
        <button class="tab active" id="vHtml" onclick="switchView('html')">HTML View</button>
        <button class="tab" id="vText" onclick="switchView('text')">Plain Text</button>
      </div>
      <iframe id="rFrame" class="reader-frame" sandbox="allow-popups allow-popups-to-escape-sandbox allow-top-navigation-by-user-activation"></iframe>
      <pre id="rPlain" class="reader-plain" style="display:none;"></pre>
    </div>
  </div>
</div>

<!-- Stealth Admin Panel Modal -->
<div class="backdrop" id="adminModal" onclick="if(event.target===this) closeModal('adminModal')">
  <div class="modal">
    <div class="m-head">
      <h2>ADMIN — USER PERMISSIONS & DAILY QUOTAS</h2>
      <button class="btn-x" onclick="closeModal('adminModal')" aria-label="Close">✕</button>
    </div>
    <div class="m-body">
      <div class="admin-stats" id="adminStats"></div>
      <div class="add-user-row">
        <input id="newEmail" class="in-dark" type="email" placeholder="Friend Gmail (e.g. dost@gmail.com)" />
        <input id="newLimit" class="in-dark" type="number" min="0" value="5" placeholder="Limit/day" title="0 = Unlimited" />
        <button class="btn-primary" onclick="adminAddUser()">+ Enable</button>
      </div>
      <div style="font-size:11.5px;color:var(--muted);margin-bottom:14px;">Set <strong>0</strong> for Unlimited per day. Edit limits or disable access anytime.</div>
      <div id="adminUsersList"></div>
    </div>
  </div>
</div>

<div class="toast" id="toast">Done</div>

<script>
/* =====================================================================
   SRK-01 REAL 3D EXPLODED HARDWARE MAIL VAULT (Three.js + GSAP)
   - 4 physical beveled 3D layers: Titanium Lid, Optical Glass, Gold-Pin PCB Core, Chassis Base
   - Studio PMREM Softbox HDRI Reflections
   - Interactive Touch Drag 360 + GSAP Camera Modes (SEALED / EXPLODED / OTP CORE)
   - Adaptive Android Quality Tier + IntersectionObserver Pause + Reduced-Motion Fallback
===================================================================== */
let setVaultMode = () => {};
let resetVaultView = () => {};
let pulseVaultSignal = () => {};

(function initVault3D() {
  const prefersReduced = window.matchMedia("(prefers-reduced-motion: reduce)").matches;
  const wrap = document.getElementById("stageWrap");
  const canvas = document.getElementById("hardware3d");
  const fallback = document.getElementById("fallback3d");
  const tierBadge = document.getElementById("tierBadge");

  function showFallback(reason) {
    canvas.style.display = "none";
    fallback.classList.add("show");
    tierBadge.textContent = reason;
  }

  if (prefersReduced) { showFallback("REDUCED MOTION"); return; }

  function boot() {
    if (!window.THREE) return setTimeout(boot, 100);
    const cores = navigator.hardwareConcurrency || 4;
    const isMobile = window.innerWidth < 640;
    const quality = (!isMobile && cores >= 6) ? "HIGH" : (cores >= 4 ? "BALANCED" : "LOW");
    tierBadge.textContent = `WEBGL • ${quality}`;

    let renderer;
    try {
      renderer = new THREE.WebGLRenderer({ canvas, antialias: quality !== "LOW", alpha: true, powerPreference: "high-performance" });
    } catch (e) { showFallback("STATIC FALLBACK"); return; }

    canvas.addEventListener("webglcontextlost", e => { e.preventDefault(); showFallback("WEBGL PAUSED"); });
    const maxPR = quality === "HIGH" ? 2 : (quality === "BALANCED" ? 1.5 : 1.15);
    renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, maxPR));
    renderer.toneMapping = THREE.ACESFilmicToneMapping;
    renderer.toneMappingExposure = 1.25;

    // Procedural Studio Softbox HDRI for Authentic Brushed Titanium & Optical Glass Reflections
    const pmrem = new THREE.PMREMGenerator(renderer);
    const envScene = new THREE.Scene();
    envScene.background = new THREE.Color(0x07090d);
    const addSoftbox = (hex, w, h, x, y, z, rx, ry) => {
      const m = new THREE.Mesh(new THREE.PlaneGeometry(w, h), new THREE.MeshBasicMaterial({ color: hex, side: THREE.DoubleSide }));
      m.position.set(x, y, z); m.rotation.set(rx, ry, 0); envScene.add(m);
    };
    addSoftbox(0xffffff, 16, 6, 0, 10, 2, Math.PI / 2, 0);
    addSoftbox(0xdbeafe, 10, 8, -11, 2, 4, 0, Math.PI / 2.2);
    addSoftbox(0x34d399, 8, 6, 11, 1, 3, 0, -Math.PI / 2.2);
    addSoftbox(0xfde68a, 8, 4, 0, -7, 5, -Math.PI / 2.5, 0);
    const envTex = pmrem.fromScene(envScene, 0.04).texture;

    const scene = new THREE.Scene();
    scene.environment = envTex;

    const camera = new THREE.PerspectiveCamera(32, wrap.clientWidth / wrap.clientHeight, 0.1, 60);
    const camState = { x: 0, y: 1.55, z: 6.4, lookY: 0 };
    camera.position.set(camState.x, camState.y, camState.z);

    scene.add(new THREE.AmbientLight(0x94a3b8, 0.35));
    const keyLight = new THREE.DirectionalLight(0xffffff, 2.3);
    keyLight.position.set(4.5, 7, 5.5);
    scene.add(keyLight);
    const rimLight = new THREE.DirectionalLight(0x34d399, 1.3);
    rimLight.position.set(-5, 2, -4);
    scene.add(rimLight);
    const coreLight = new THREE.PointLight(0x10b981, 0, 8);
    coreLight.position.set(0, 0.15, 0.6);
    scene.add(coreLight);

    const vaultRoot = new THREE.Group();
    scene.add(vaultRoot);

    function roundedRect(w, h, r) {
      const s = new THREE.Shape();
      const x = -w / 2, y = -h / 2;
      s.moveTo(x + r, y); s.lineTo(x + w - r, y); s.quadraticCurveTo(x + w, y, x + w, y + r);
      s.lineTo(x + w, y + h - r); s.quadraticCurveTo(x + w, y + h, x + w - r, y + h);
      s.lineTo(x + r, y + h); s.quadraticCurveTo(x, y + h, x, y + h - r);
      s.lineTo(x, y + r); s.quadraticCurveTo(x, y, x + r, y);
      return s;
    }

    const bevelSegs = quality === "LOW" ? 3 : 6;
    const titaniumMat = new THREE.MeshPhysicalMaterial({
      color: 0x1b2230, metalness: 0.88, roughness: 0.22, clearcoat: 0.7, clearcoatRoughness: 0.14, envMapIntensity: 1.5,
    });
    const chromeMat = new THREE.MeshPhysicalMaterial({
      color: 0xe2e8f0, metalness: 0.96, roughness: 0.08, clearcoat: 1.0, envMapIntensity: 1.8,
    });
    const goldMat = new THREE.MeshPhysicalMaterial({
      color: 0xd4a853, metalness: 0.94, roughness: 0.16, clearcoat: 0.8, envMapIntensity: 1.7,
    });
    const pcbMat = new THREE.MeshPhysicalMaterial({
      color: 0x09131c, metalness: 0.35, roughness: 0.42, clearcoat: 0.35,
    });
    const glassMat = new THREE.MeshPhysicalMaterial({
      color: 0x93c5fd, metalness: 0.05, roughness: 0.06, clearcoat: 1.0, transparent: true, opacity: 0.28, envMapIntensity: 2.0,
    });
    const diodeMat = new THREE.MeshStandardMaterial({
      color: 0x10b981, emissive: 0x10b981, emissiveIntensity: 1.6, roughness: 0.2,
    });

    // ---- LAYER 4 (BOTTOM): Machined Anodized Chassis Base ----
    const layerBase = new THREE.Group();
    const baseGeo = new THREE.ExtrudeGeometry(roundedRect(2.75, 1.85, 0.22), {
      depth: 0.14, bevelEnabled: true, bevelThickness: 0.04, bevelSize: 0.04, bevelSegments: bevelSegs,
    });
    baseGeo.center(); baseGeo.rotateX(Math.PI / 2);
    layerBase.add(new THREE.Mesh(baseGeo, titaniumMat));
    // Machined side trim rails
    const railGeo = new THREE.BoxGeometry(2.82, 0.05, 0.95);
    layerBase.add(new THREE.Mesh(railGeo, chromeMat));
    vaultRoot.add(layerBase);

    // ---- LAYER 3 (PCB CORE): Internal Encrypted OTP Processor Board + Instanced Gold Pins ----
    const layerPcb = new THREE.Group();
    const pcbGeo = new THREE.ExtrudeGeometry(roundedRect(2.5, 1.62, 0.14), {
      depth: 0.05, bevelEnabled: true, bevelThickness: 0.015, bevelSize: 0.015, bevelSegments: 2,
    });
    pcbGeo.center(); pcbGeo.rotateX(Math.PI / 2);
    layerPcb.add(new THREE.Mesh(pcbGeo, pcbMat));

    // Central raised 3D Silicon/Titanium OTP Processor Die
    const chipHousing = new THREE.Mesh(new THREE.BoxGeometry(0.84, 0.11, 0.84), titaniumMat);
    chipHousing.position.y = 0.06;
    layerPcb.add(chipHousing);
    const chipCap = new THREE.Mesh(new THREE.BoxGeometry(0.66, 0.03, 0.66), goldMat);
    chipCap.position.y = 0.125;
    layerPcb.add(chipCap);
    // Glowing emerald optical signal ring on top of OTP chip
    const coreDiode = new THREE.Mesh(new THREE.BoxGeometry(0.28, 0.035, 0.28), diodeMat);
    coreDiode.position.y = 0.145;
    layerPcb.add(coreDiode);

    // Instanced Gold Circuit Pins & Traces (1 Draw Call for 28 precision gold pins!)
    const pinGeo = new THREE.BoxGeometry(0.05, 0.03, 0.16);
    const pins = new THREE.InstancedMesh(pinGeo, goldMat, 28);
    const dummy = new THREE.Object3D();
    let pIdx = 0;
    for (let i = -3; i <= 3; i++) {
      // North & South pins
      dummy.position.set(i * 0.11, 0.045, 0.54); dummy.rotation.set(0, 0, 0); dummy.updateMatrix(); pins.setMatrixAt(pIdx++, dummy.matrix);
      dummy.position.set(i * 0.11, 0.045, -0.54); dummy.updateMatrix(); pins.setMatrixAt(pIdx++, dummy.matrix);
      // East & West pins
      dummy.position.set(0.54, 0.045, i * 0.11); dummy.rotation.set(0, Math.PI / 2, 0); dummy.updateMatrix(); pins.setMatrixAt(pIdx++, dummy.matrix);
      dummy.position.set(-0.54, 0.045, i * 0.11); dummy.updateMatrix(); pins.setMatrixAt(pIdx++, dummy.matrix);
    }
    layerPcb.add(pins);
    vaultRoot.add(layerPcb);

    // ---- LAYER 2 (OPTICAL GLASS WAFER): Precision Clearcoat Shield Plate ----
    const layerGlass = new THREE.Group();
    const glassGeo = new THREE.ExtrudeGeometry(roundedRect(2.62, 1.72, 0.18), {
      depth: 0.04, bevelEnabled: true, bevelThickness: 0.015, bevelSize: 0.015, bevelSegments: 3,
    });
    glassGeo.center(); glassGeo.rotateX(Math.PI / 2);
    layerGlass.add(new THREE.Mesh(glassGeo, glassMat));
    vaultRoot.add(layerGlass);

    // ---- LAYER 1 (TOP ARMORED LID): Sculpted Titanium Shell + Precision Mail Chevron Inlay ----
    const layerLid = new THREE.Group();
    const lidGeo = new THREE.ExtrudeGeometry(roundedRect(2.75, 1.85, 0.22), {
      depth: 0.11, bevelEnabled: true, bevelThickness: 0.04, bevelSize: 0.04, bevelSegments: bevelSegs,
    });
    lidGeo.center(); lidGeo.rotateX(Math.PI / 2);
    layerLid.add(new THREE.Mesh(lidGeo, titaniumMat));

    // Recessed Precision Mail Chevron V-Inlay in Brushed Chrome
    const chev = new THREE.Shape();
    chev.moveTo(-1.08, 0.56); chev.lineTo(-0.92, 0.56); chev.lineTo(0, -0.10);
    chev.lineTo(0.92, 0.56); chev.lineTo(1.08, 0.56); chev.lineTo(0, -0.26); chev.closePath();
    const chevGeo = new THREE.ExtrudeGeometry(chev, { depth: 0.03, bevelEnabled: true, bevelThickness: 0.01, bevelSize: 0.01, bevelSegments: 2 });
    chevGeo.rotateX(-Math.PI / 2);
    const chevMesh = new THREE.Mesh(chevGeo, chromeMat);
    chevMesh.position.set(0, 0.085, 0.04);
    layerLid.add(chevMesh);

    // Emerald Status LED Slit on front edge of Lid
    const slitMesh = new THREE.Mesh(new THREE.BoxGeometry(0.65, 0.03, 0.05), diodeMat);
    slitMesh.position.set(0, 0.09, 0.68);
    layerLid.add(slitMesh);
    vaultRoot.add(layerLid);

    // Layer Y offsets (Sealed vs Exploded)
    const layerY = { lid: 0.14, glass: 0.05, pcb: -0.02, base: -0.12 };
    function applyLayerY() {
      layerLid.position.y = layerY.lid;
      layerGlass.position.y = layerY.glass;
      layerPcb.position.y = layerY.pcb;
      layerBase.position.y = layerY.base;
    }
    applyLayerY();

    // Interactive Touch Drag 360 + Smooth Damping
    let dragging = false, lastX = 0, lastY = 0;
    let targetRotY = -0.32, targetRotX = 0.22, curRotY = -0.32, curRotX = 0.22;
    let currentMode = "sealed";

    function updateReadout(m) {
      const map = { sealed: "01 / 03 — SEALED VAULT", exploded: "02 / 03 — EXPLODED HARDWARE LAYERS", core: "03 / 03 — OTP PROCESSOR CORE" };
      document.getElementById("stageReadout").textContent = map[m] || map.sealed;
      ["modeSealed", "modeExploded", "modeCore"].forEach(id => {
        const el = document.getElementById(id);
        if (el) el.classList.toggle("active", id.toLowerCase().includes(m));
      });
    }

    setVaultMode = (mode) => {
      currentMode = mode;
      updateReadout(mode);
      const dur = 0.85, ease = "power3.inOut";
      const useGsap = !!window.gsap;
      const targets = mode === "exploded"
        ? { lid: 0.92, glass: 0.34, pcb: -0.22, base: -0.82, cx: 0.2, cy: 1.25, cz: 7.3, ly: 0.05, light: 12 }
        : mode === "core"
        ? { lid: 1.35, glass: 0.72, pcb: 0.0, base: -0.95, cx: 0.0, cy: 1.55, cz: 4.5, ly: 0.08, light: 22 }
        : { lid: 0.14, glass: 0.05, pcb: -0.02, base: -0.12, cx: 0.0, cy: 1.55, cz: 6.4, ly: 0.0, light: 4 };

      if (useGsap) {
        gsap.to(layerY, { lid: targets.lid, glass: targets.glass, pcb: targets.pcb, base: targets.base, duration: dur, ease, onUpdate: applyLayerY });
        gsap.to(camState, { x: targets.cx, y: targets.cy, z: targets.cz, lookY: targets.ly, duration: dur, ease });
        gsap.to(coreLight, { intensity: targets.light, duration: dur, ease });
      } else {
        Object.assign(layerY, { lid: targets.lid, glass: targets.glass, pcb: targets.pcb, base: targets.base });
        applyLayerY();
        Object.assign(camState, { x: targets.cx, y: targets.cy, z: targets.cz, lookY: targets.ly });
        coreLight.intensity = targets.light;
      }
    };

    resetVaultView = () => {
      targetRotY = -0.32; targetRotX = 0.22;
      setVaultMode("sealed");
    };

    pulseVaultSignal = () => {
      if (!window.gsap) return;
      gsap.fromTo(diodeMat, { emissiveIntensity: 5.5 }, { emissiveIntensity: 1.6, duration: 1.1, ease: "power2.out" });
      if (currentMode === "sealed") {
        gsap.to(layerY, {
          lid: 0.38, glass: 0.16, duration: 0.28, ease: "power2.out", onUpdate: applyLayerY,
          onComplete: () => gsap.to(layerY, { lid: 0.14, glass: 0.05, duration: 0.55, ease: "power3.out", onUpdate: applyLayerY })
        });
      }
    };

    wrap.addEventListener("pointerdown", e => { dragging = true; lastX = e.clientX; lastY = e.clientY; }, { passive: true });
    window.addEventListener("pointermove", e => {
      if (!dragging) return;
      targetRotY += (e.clientX - lastX) * 0.011;
      targetRotX = Math.max(-0.55, Math.min(0.85, targetRotX + (e.clientY - lastY) * 0.008));
      lastX = e.clientX; lastY = e.clientY;
    }, { passive: true });
    window.addEventListener("pointerup", () => { dragging = false; }, { passive: true });

    let isVisible = true;
    if ("IntersectionObserver" in window) {
      new IntersectionObserver(entries => { isVisible = entries[0].isIntersecting; }, { threshold: 0.05 }).observe(wrap);
    }

    function resize() {
      const w = wrap.clientWidth || 360, h = wrap.clientHeight || 270;
      camera.aspect = w / h;
      camera.updateProjectionMatrix();
      renderer.setSize(w, h, false);
      const s = w < 480 ? 0.86 : 1.05;
      vaultRoot.scale.setScalar(s);
    }
    window.addEventListener("resize", resize, { passive: true });
    resize();

    const clock = new THREE.Clock();
    function animate() {
      requestAnimationFrame(animate);
      if (document.hidden || !isVisible) return;
      const t = clock.getElapsedTime();

      if (!dragging) targetRotY += 0.0028;
      curRotY += (targetRotY - curRotY) * 0.09;
      curRotX += (targetRotX - curRotX) * 0.09;

      vaultRoot.rotation.y = curRotY;
      vaultRoot.rotation.x = curRotX;
      vaultRoot.position.y = Math.sin(t * 1.15) * 0.06;

      camera.position.set(camState.x, camState.y, camState.z);
      camera.lookAt(0, camState.lookY, 0);
      renderer.render(scene, camera);
    }
    animate();
  }
  try { boot(); } catch (e) { try { showFallback('STATIC FALLBACK'); } catch (_) {} }
})();

/* =====================================================================
   APP STATE, GOOGLE AUTH, ZERO-BLINK SYNC & STEALTH ADMIN PANEL
===================================================================== */
const GOOGLE_CLIENT_ID = "__GOOGLE_CLIENT_ID__";
let S = {
  user: null, activeAlias: "", mode: "single",
  messages: [], byUid: {}, renderedUids: [], lastScopeKey: "", timer: null, inFlight: false,
};

function esc(s) { return String(s || "").replace(/[&<>"']/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c])); }
function toast(msg, err = false) {
  const t = document.getElementById("toast");
  t.textContent = msg; t.className = "toast show" + (err ? " err" : "");
  clearTimeout(t._id); t._id = setTimeout(() => t.className = "toast", 2200);
}
async function copyStr(txt, label = "Copied!") {
  try { await navigator.clipboard.writeText(txt); } catch {
    const a = document.createElement("textarea"); a.value = txt; document.body.appendChild(a);
    a.select(); document.execCommand("copy"); a.remove();
  }
  toast(label);
}
function showView(id) {
  ["loadingView", "loginView", "pendingView", "appView"].forEach(v => {
    const el = document.getElementById(v);
    if (el) el.classList.toggle("hidden", v !== id);
  });
}

function initGoogleButton() {
  if (!GOOGLE_CLIENT_ID) {
    document.getElementById("loginErr").textContent = "GOOGLE_CLIENT_ID env variable Hostless me set karo.";
    return;
  }
  const tryRender = () => {
    if (!window.google || !google.accounts || !google.accounts.id) return setTimeout(tryRender, 200);
    google.accounts.id.initialize({
      client_id: GOOGLE_CLIENT_ID, callback: handleGoogleCredential,
      use_fedcm_for_prompt: true, use_fedcm_for_button: true,
    });
    google.accounts.id.renderButton(document.getElementById("googleBtn"), {
      theme: "filled_black", size: "large", shape: "pill", width: 290, text: "continue_with",
    });
  };
  tryRender();
}

async function handleGoogleCredential(resp) {
  const errEl = document.getElementById("loginErr");
  errEl.style.color = "#34d399"; errEl.textContent = "Signing in...";
  try {
    if (!resp || !resp.credential) { errEl.style.color = "#fca5a5"; errEl.textContent = "Google credential missing."; return; }
    const res = await fetch("/api/auth/google", {
      method: "POST", credentials: "include",
      headers: {"Content-Type": "application/json"},
      body: JSON.stringify({ credential: resp.credential }),
    });
    const text = await res.text();
    let data = {};
    try { data = JSON.parse(text); } catch { data = { ok: false, error: "Server error (" + res.status + ")" }; }
    if (!data.ok) { errEl.style.color = "#fca5a5"; errEl.textContent = data.error || "Login failed"; return; }
    errEl.textContent = "";
    await checkMe();
  } catch (e) {
    errEl.style.color = "#fca5a5"; errEl.textContent = "Login error: " + (e && e.message ? e.message : e);
  }
}

async function checkMe(attempt = 0) {
  const retryBtn = document.getElementById("loadingRetryBtn");
  const loadTitle = document.getElementById("loadingTitle");
  const loadSub = document.getElementById("loadingSub");
  if (retryBtn) retryBtn.classList.add("hidden");

  try {
    const ctrl = new AbortController();
    const tid = setTimeout(() => ctrl.abort(), 12000);
    const res = await fetch("/api/me", { credentials: "include", cache: "no-store", signal: ctrl.signal });
    clearTimeout(tid);
    if (!res.ok) throw new Error("Server returned HTTP " + res.status);
    const data = await res.json();

    if (!data || !data.authenticated || !data.user) {
      S.user = null;
      const adm = document.getElementById("adminNavBtn");
      const up = document.getElementById("userPill");
      if (adm) adm.classList.remove("show");
      if (up) up.classList.remove("show");
      showView("loginView");
      initGoogleButton();
      return;
    }

    S.user = data.user;
    S.user.aliases = Array.isArray(S.user.aliases) ? S.user.aliases : [];
    const safeName = String(S.user.name || S.user.email || "User");
    const safeEmail = String(S.user.email || "");

    const up = document.getElementById("userPill");
    if (up) up.classList.add("show");
    const un = document.getElementById("userNameLbl");
    if (un) un.textContent = safeName.split(" ")[0];
    const av = document.getElementById("userAvWrap");
    if (av) {
      av.innerHTML = S.user.picture
        ? `<img src="${esc(S.user.picture)}" alt="" />`
        : `<span class="av-fb">${esc((safeEmail[0] || "U").toUpperCase())}</span>`;
    }
    const adm = document.getElementById("adminNavBtn");
    if (adm) adm.classList.toggle("show", !!S.user.is_admin);

    if (!S.user.enabled) {
      const pe = document.getElementById("pendingEmail");
      if (pe) pe.textContent = safeEmail;
      showView("pendingView");
      return;
    }

    showView("appView");
    updateQuotaUI();
    if (!S.user.aliases.length) {
      await createAlias(false);
    } else {
      if (!S.activeAlias || !S.user.aliases.includes(S.activeAlias)) S.activeAlias = S.user.aliases[0];
      renderAliasUI();
      fetchInbox(true);
    }
    if (!S.timer) S.timer = setInterval(() => { if (S.user && S.user.enabled) fetchInbox(false); }, 2500);
  } catch (err) {
    if (attempt < 3) {
      showView("loadingView");
      if (loadTitle) loadTitle.textContent = `Waking up server (${attempt + 1}/3)...`;
      if (loadSub) loadSub.textContent = "Cold start detected. Automatically reconnecting in 2 seconds...";
      setTimeout(() => checkMe(attempt + 1), 2000);
    } else {
      showView("loadingView");
      if (loadTitle) loadTitle.textContent = "Connection Timed Out";
      if (loadSub) loadSub.textContent = (err && err.message ? err.message : "Could not reach /api/me") + " — tap Retry below.";
      if (retryBtn) retryBtn.classList.remove("hidden");
    }
  }
}

function updateQuotaUI() {
  const b = document.getElementById("quotaBadge");
  if (S.user.is_admin || S.user.daily_limit === 0) b.textContent = "Unlimited";
  else b.textContent = `${Math.max(0, S.user.daily_limit - S.user.used_today)} / ${S.user.daily_limit} left today`;
}

function renderAliasUI() {
  const el = document.getElementById("activeEmail");
  if (el.textContent !== S.activeAlias) {
    el.classList.add("swap");
    setTimeout(() => { el.textContent = S.activeAlias || "No email yet"; el.classList.remove("swap"); }, 120);
  }
  document.getElementById("aliasChips").innerHTML = (S.user.aliases || []).map(a =>
    `<button class="chip${a === S.activeAlias ? " active" : ""}" onclick="pickAlias('${esc(a)}')">${esc(a)}</button>`
  ).join("");
}

function pickAlias(a) { S.activeAlias = a; S.lastScopeKey = ""; renderAliasUI(); fetchInbox(true); }

function copyActive() {
  if (!S.activeAlias) return;
  copyStr(S.activeAlias, "Email Copied!");
  pulseVaultSignal();
  const st = document.getElementById("emailStage"); const lb = document.getElementById("copyLbl");
  st.classList.add("flash"); lb.textContent = "Copied ✓";
  setTimeout(() => { st.classList.remove("flash"); lb.textContent = "Copy"; }, 1200);
}

function toggleCustom() {
  const bar = document.getElementById("customBar");
  bar.classList.toggle("open");
  if (bar.classList.contains("open")) document.getElementById("customPrefix").focus();
}

async function createAlias(isCustom, btn) {
  if (btn) { const i = btn.querySelector(".ico"); if (i) { i.classList.remove("spin"); void i.offsetWidth; i.classList.add("spin"); } }
  const prefix = isCustom ? document.getElementById("customPrefix").value.trim() : "";
  if (isCustom && !prefix) return toast("Enter an alias prefix", true);
  const res = await fetch("/api/alias", {
    method: "POST", credentials: "include",
    headers: {"Content-Type": "application/json"}, body: JSON.stringify({ prefix }),
  });
  const data = await res.json();
  if (!data.ok) return toast(data.error || "Failed", true);
  S.user = data.user; S.activeAlias = data.alias; S.lastScopeKey = "";
  pulseVaultSignal();
  if (isCustom) { document.getElementById("customPrefix").value = ""; document.getElementById("customBar").classList.remove("open"); }
  updateQuotaUI(); renderAliasUI(); toast("New Alias Ready!"); fetchInbox(true);
}

function setMode(m) {
  S.mode = m; S.lastScopeKey = "";
  document.getElementById("tabSingle").classList.toggle("active", m === "single");
  document.getElementById("tabAll").classList.toggle("active", m === "all");
  fetchInbox(true);
}

function buildMailRowHtml(m, animateNew) {
  const cls = animateNew ? "mail-row mail-new" : "mail-row";
  return `
    <div class="${cls}" data-uid="${esc(m.uid)}" onclick="openReaderByUid('${esc(m.uid)}')">
      <div class="av">${esc((m.from_name || "?")[0].toUpperCase())}</div>
      <div class="m-main">
        <div class="m-top">
          <div class="m-from">${esc(m.from_name)}</div>
          <div class="m-time" data-time-uid="${esc(m.uid)}">${esc(m.time_label)}</div>
        </div>
        <div class="m-subj">${esc(m.subject)}</div>
        <div class="m-snip">${esc(m.snippet)}</div>
        ${(m.otp || S.mode === "all") ? `<div class="m-tags">
          ${m.otp ? `<button class="otp-btn" onclick="event.stopPropagation(); copyStr('${esc(m.otp)}', 'OTP ${esc(m.otp)} Copied!')">OTP: ${esc(m.otp)} • Copy</button>` : ""}
          ${S.mode === "all" ? `<span class="to-tag">→ ${esc(m.recipient)}</span>` : ""}
        </div>` : ""}
      </div>
    </div>`;
}

function renderEmpty() {
  return `
    <div class="empty">
      <h3>Vault Listening</h3>
      <p>${S.mode === "single"
        ? `Incoming OTPs and messages for <strong>${esc(S.activeAlias)}</strong> appear here silently with zero flicker.`
        : "Any incoming email to your active aliases will appear here silently."}</p>
    </div>`;
}

async function fetchInbox(manual) {
  if (S.inFlight) return;
  S.inFlight = true;
  const btn = document.getElementById("refBtn");
  if (manual) btn.textContent = "Syncing...";
  try {
    const q = new URLSearchParams({ mode: S.mode, alias: S.activeAlias, sync: manual ? "1" : "0" });
    const res = await fetch("/api/inbox?" + q.toString(), { credentials: "include", cache: "no-store" });
    const data = await res.json();
    if (!data.ok) return;

    const msgs = data.messages || [];
    const scopeKey = `${S.mode}|${S.activeAlias}`;
    const body = document.getElementById("inboxBody");
    S.messages = msgs; S.byUid = {};
    msgs.forEach(m => { S.byUid[m.uid] = m; });

    const newUids = msgs.map(m => m.uid);
    const scopeChanged = (scopeKey !== S.lastScopeKey);

    if (!msgs.length) {
      if (scopeChanged || S.renderedUids.length > 0 || !body.querySelector(".empty")) body.innerHTML = renderEmpty();
      S.renderedUids = []; S.lastScopeKey = scopeKey; return;
    }

    if (scopeChanged || S.renderedUids.length === 0) {
      body.innerHTML = msgs.map(m => buildMailRowHtml(m, false)).join("");
      S.renderedUids = newUids; S.lastScopeKey = scopeKey; return;
    }

    const existingSet = new Set(S.renderedUids);
    const arrived = msgs.filter(m => !existingSet.has(m.uid));
    if (arrived.length > 0) {
      body.insertAdjacentHTML("afterbegin", arrived.map(m => buildMailRowHtml(m, true)).join(""));
      pulseVaultSignal();
      toast(arrived[0].otp ? `New OTP: ${arrived[0].otp}` : "New Email Arrived!");
    }

    msgs.forEach(m => {
      const tEl = body.querySelector(`[data-time-uid="${CSS.escape(m.uid)}"]`);
      if (tEl && tEl.textContent !== m.time_label) tEl.textContent = m.time_label;
    });

    S.renderedUids = newUids; S.lastScopeKey = scopeKey;
  } finally {
    S.inFlight = false;
    if (manual) btn.textContent = "Refresh";
  }
}

function openReaderByUid(uid) {
  const m = S.byUid[uid];
  if (!m) return;
  document.getElementById("rSubj").textContent = m.subject;
  document.getElementById("rMeta").innerHTML = `
    <div><strong>From:</strong> ${esc(m.from_name)} &lt;${esc(m.from_email)}&gt;</div>
    <div><strong>To:</strong> ${esc(m.recipient)} • ${esc(m.time_label)}</div>`;
  const otp = document.getElementById("rOtp");
  if (m.otp) {
    otp.style.display = "block";
    otp.innerHTML = `<button class="otp-btn" style="padding:8px 14px;font-size:14px;" onclick="copyStr('${esc(m.otp)}', 'OTP Copied!')">Detected OTP: ${esc(m.otp)} — Tap to Copy</button>`;
  } else otp.style.display = "none";
  document.getElementById("rFrame").srcdoc = (m.html_body ? (`<base target="_blank">` + m.html_body) : "") || `<pre style="font-family:sans-serif;white-space:pre-wrap;padding:12px;">${esc(m.plain_text)}</pre>`;
  document.getElementById("rPlain").textContent = m.plain_text || "(Empty)";
  switchView(m.html_body ? "html" : "text");
  document.getElementById("readerModal").classList.add("open");
}
function switchView(v) {
  document.getElementById("vHtml").classList.toggle("active", v === "html");
  document.getElementById("vText").classList.toggle("active", v === "text");
  document.getElementById("rFrame").style.display = v === "html" ? "block" : "none";
  document.getElementById("rPlain").style.display = v === "text" ? "block" : "none";
}
function closeModal(id) { document.getElementById(id).classList.remove("open"); }

/* Stealth Admin Panel */
async function openAdmin() { document.getElementById("adminModal").classList.add("open"); await loadAdminData(); }
async function loadAdminData() {
  const res = await fetch("/api/admin/users", { credentials: "include", cache: "no-store" });
  const data = await res.json();
  if (!data.ok) return toast(data.error || "Unauthorized", true);
  const st = data.sync || {};
  document.getElementById("adminStats").innerHTML = `
    <div class="stat-pill">IMAP: <strong style="color:${st.connected ? '#34d399' : '#fca5a5'}">${st.connected ? 'LIVE (2s)' : (st.last_error || 'OFFLINE')}</strong></div>
    <div class="stat-pill">CACHED: <strong>${st.cached_count || 0}</strong></div>
    <div class="stat-pill">USERS: <strong>${data.users.length}</strong></div>
    <button class="btn-sm" onclick="forceSync()">↻ Sync Now</button>`;

  document.getElementById("adminUsersList").innerHTML = data.users.map(u => {
    const safeId = btoa(u.email).replace(/=/g, "");
    const limText = u.daily_limit === 0 ? "Unlimited" : `${u.daily_limit}/day`;
    return `
      <div class="u-card">
        <div class="u-info">
          <div class="u-email">${esc(u.email)} ${u.is_admin ? '<span style="color:#f6d88b;font-size:11px;">(ADMIN)</span>' : ''}</div>
          <div class="u-meta">TODAY: <strong>${u.used_today}</strong> / ${limText} • ALIASES: ${u.total_aliases}</div>
        </div>
        ${u.is_admin ? '' : `
        <div class="u-ctrl">
          <input id="lim_${safeId}" class="limit-in" type="number" min="0" value="${u.daily_limit}" title="0 = Unlimited" />
          <button class="btn-save-u" onclick="adminSaveUser('${esc(u.email)}', ${u.enabled ? 'true' : 'false'}, '${safeId}')">Save</button>
          <button class="btn-toggle ${u.enabled ? 'on' : 'off'}" onclick="adminSaveUser('${esc(u.email)}', ${u.enabled ? 'false' : 'true'}, '${safeId}')">${u.enabled ? 'Enabled' : 'Disabled'}</button>
        </div>`}
      </div>`;
  }).join("");
}

async function adminAddUser() {
  const email = document.getElementById("newEmail").value.trim().toLowerCase();
  const limit = parseInt(document.getElementById("newLimit").value || "5", 10);
  if (!email || !email.includes("@")) return toast("Valid Gmail required", true);
  const res = await fetch("/api/admin/users", {
    method: "POST", credentials: "include",
    headers: {"Content-Type": "application/json"},
    body: JSON.stringify({ email, enabled: true, daily_limit: isNaN(limit) ? 5 : Math.max(0, limit) }),
  });
  const data = await res.json();
  if (!data.ok) return toast(data.error || "Failed", true);
  document.getElementById("newEmail").value = ""; toast(`${email} enabled!`); loadAdminData();
}

async function adminSaveUser(email, enabled, safeId) {
  const limEl = document.getElementById("lim_" + safeId);
  const limit = parseInt(limEl ? limEl.value : "5", 10);
  const res = await fetch("/api/admin/users", {
    method: "POST", credentials: "include",
    headers: {"Content-Type": "application/json"},
    body: JSON.stringify({ email, enabled, daily_limit: isNaN(limit) ? 5 : Math.max(0, limit) }),
  });
  const data = await res.json();
  if (!data.ok) return toast(data.error || "Update failed", true);
  toast("Permission updated!"); loadAdminData();
}

async function forceSync() {
  await fetch("/api/admin/sync", { method: "POST", credentials: "include" });
  toast("IMAP Sync triggered!"); setTimeout(loadAdminData, 800);
}

function logoutConfirm() { if (confirm(`Sign out ${S.user.email}?`)) logout(); }
async function logout() { await fetch("/api/auth/logout", { method: "POST", credentials: "include" }); location.reload(); }

checkMe();
</script>
</body>
</html>
"""


def render_html() -> bytes:
    page = HTML_PAGE.replace("__DOMAIN__", DOMAIN).replace("__GOOGLE_CLIENT_ID__", GOOGLE_CLIENT_ID)
    return page.encode("utf-8")


# ============================================================
# HTTP Request Handler
# ============================================================
class TempMailHandler(BaseHTTPRequestHandler):
    def log_message(self, format, *args):
        sys.stdout.write(f"[SRKingMail] {self.address_string()} - {format % args}\n")
        sys.stdout.flush()

    def _get_session_email(self) -> str:
        auth_hdr = (self.headers.get("Authorization") or "").strip()
        if auth_hdr.lower().startswith("bearer "):
            tok = auth_hdr[7:].strip()
            em = verify_session_token(tok)
            if em:
                return em
        raw_cookie = self.headers.get("Cookie", "")
        if not raw_cookie:
            return ""
        c = SimpleCookie()
        try:
            c.load(raw_cookie)
        except Exception:
            return ""
        morsel = c.get("srk_session")
        return verify_session_token(morsel.value) if morsel else ""

    def _send_json(self, obj: dict, status: int = 200, extra_headers: dict = None):
        body = json.dumps(obj, separators=(",", ":")).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Headers", "Content-Type, Authorization")
        self.send_header("Access-Control-Allow-Methods", "GET, POST, DELETE, OPTIONS")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        if extra_headers:
            for k, v in extra_headers.items():
                self.send_header(k, v)
        self.end_headers()
        self.wfile.write(body)

    def _read_json(self) -> dict:
        length = int(self.headers.get("Content-Length", "0") or "0")
        if length <= 0 or length > 65536:
            return {}
        try:
            return json.loads(self.rfile.read(length).decode("utf-8"))
        except Exception:
            return {}

    def do_OPTIONS(self):
        self.send_response(204)
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Headers", "Content-Type, Authorization")
        self.send_header("Access-Control-Allow-Methods", "GET, POST, DELETE, OPTIONS")
        self.end_headers()

    def do_GET(self):
        parsed = urlparse(self.path)
        path = parsed.path


        if path == "/api/app/auth/me":
            user_email = self._get_session_email()
            if not user_email or not user_email.endswith("@gmail.com"):
                self._send_json({"ok": False, "authenticated": False}, status=401)
                return
            self._send_json({"ok": True, "authenticated": True, "email": user_email, "is_admin": user_email == ADMIN_EMAIL})
            return

        if path == "/api/app/domains":
            self._send_json({"ok": True, "primary": DOMAIN, "domains": MAIL_DOMAINS, "cached_mails": SYNC_STATE["cached_count"]})
            return

        if path == "/api/app/check":
            qs = parse_qs(parsed.query)
            raw_prefix = (qs.get("prefix", [""])[0] or "").strip().lower()
            dom = (qs.get("domain", [DOMAIN])[0] or DOMAIN).strip().lower()
            if dom not in MAIL_DOMAINS:
                dom = DOMAIN
            clean = re.sub(r"[^a-z0-9._-]", "", raw_prefix)[:32]
            if len(clean) < 3:
                self._send_json({"ok": True, "valid": False, "available": False, "reason": "Min 3 chars", "email": ""})
                return
            full_addr = f"{clean}@{dom}"
            if full_addr in EXCLUDED_EMAILS:
                self._send_json({"ok": True, "valid": False, "available": False, "reason": "Reserved", "email": full_addr})
                return
            with DB_LOCK:
                conn = get_db()
                row = conn.execute("SELECT alias FROM aliases WHERE alias = ?", (full_addr,)).fetchone()
                conn.close()
            avail = row is None
            self._send_json({
                "ok": True,
                "valid": True,
                "available": avail,
                "reason": "Available" if avail else "Already created (tap to open)",
                "email": full_addr,
            })
            return

        if path == "/api/app/inboxes":
            user_email = self._get_session_email()
            if not user_email or not user_email.endswith("@gmail.com"):
                self._send_json({"ok": False, "error": "Sign in with Gmail required"}, status=401)
                return
            inboxes = {}
            with DB_LOCK:
                conn = get_db()
                if user_email == ADMIN_EMAIL:
                    arows = conn.execute("SELECT alias, created_at FROM aliases ORDER BY created_at DESC").fetchall()
                else:
                    arows = conn.execute("SELECT alias, created_at FROM aliases WHERE owner_email = ? ORDER BY created_at DESC", (user_email,)).fetchall()
                conn.close()
            for r in arows:
                em = (r["alias"] or "").lower()
                if em and em not in EXCLUDED_EMAILS:
                    inboxes[em] = {
                        "email": em,
                        "domain": em.split("@")[1] if "@" in em else DOMAIN,
                        "created_at": int(r["created_at"] or 0),
                        "mail_count": 0,
                        "latest_ts": int(r["created_at"] or 0),
                        "latest_subject": "",
                    }
            with CACHE_LOCK:
                for recip, uids in UIDS_BY_RECIPIENT.items():
                    em = (recip or "").lower()
                    if not em or em in EXCLUDED_EMAILS:
                        continue
                    if em not in inboxes:
                        if user_email != ADMIN_EMAIL:
                            continue
                        inboxes[em] = {
                            "email": em,
                            "domain": em.split("@")[1] if "@" in em else DOMAIN,
                            "created_at": 0,
                            "mail_count": 0,
                            "latest_ts": 0,
                            "latest_subject": "",
                        }
                    valid_msgs = [MESSAGES_BY_UID[u] for u in uids if u in MESSAGES_BY_UID]
                    inboxes[em]["mail_count"] = len(valid_msgs)
                    if valid_msgs:
                        newest = max(valid_msgs, key=lambda x: x["timestamp"])
                        inboxes[em]["latest_ts"] = max(inboxes[em]["latest_ts"], int(newest["timestamp"] or 0))
                        inboxes[em]["latest_subject"] = newest.get("subject", "")
            out = sorted(inboxes.values(), key=lambda x: x["latest_ts"], reverse=True)
            self._send_json({"ok": True, "domains": MAIL_DOMAINS, "inboxes": out[:200]})
            return

        if path == "/api/app/messages":
            user_email = self._get_session_email()
            if not user_email or not user_email.endswith("@gmail.com"):
                self._send_json({"ok": False, "error": "Sign in with Gmail required"}, status=401)
                return
            qs = parse_qs(parsed.query)
            if qs.get("sync", ["0"])[0] == "1":
                SYNC_WAKE_EVENT.set()
            mode = (qs.get("mode", ["single"])[0] or "single").lower()
            email_addr = (qs.get("email", [""])[0] or "").strip().lower()
            results = []
            with CACHE_LOCK:
                if mode == "all":
                    for recip, uids in UIDS_BY_RECIPIENT.items():
                        if recip.lower() in EXCLUDED_EMAILS:
                            continue
                        for uid in uids:
                            m = MESSAGES_BY_UID.get(uid)
                            if m:
                                results.append(dict(m))
                elif email_addr and email_addr not in EXCLUDED_EMAILS:
                    for uid in UIDS_BY_RECIPIENT.get(email_addr, []):
                        m = MESSAGES_BY_UID.get(uid)
                        if m:
                            results.append(dict(m))
            enriched = []
            for m in results:
                otp = m.get("otp") or extract_smart_otp(m.get("subject", ""), m.get("plain_text", ""), m.get("html_body", ""))
                vlink = extract_verify_link(m.get("plain_text", ""), m.get("html_body", ""))
                m["otp"] = otp
                m["verify_url"] = vlink
                m["html_body"] = sanitize_email_html(m.get("html_body", ""))
                m["time_label"] = format_rel_time(m.get("timestamp", 0))
                ts = int(m.get("timestamp", 0) or 0)
                m["exact_time"] = datetime.datetime.fromtimestamp(ts, IST_TZ).strftime("%I:%M %p, %d %b") if ts else ""
                enriched.append(m)
            enriched.sort(key=lambda x: x.get("timestamp", 0), reverse=True)
            self._send_json({"ok": True, "messages": enriched[:100]})
            return

        if path == "/health":
            self._send_json({"ok": True, "domain": DOMAIN, "cached_mails": SYNC_STATE["cached_count"]})
            return

        if path == "/" or path == "/index.html":
            body = render_html()
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-cache")
            self.send_header("X-Content-Type-Options", "nosniff")
            self.send_header("Cross-Origin-Opener-Policy", "same-origin-allow-popups")
            self.end_headers()
            self.wfile.write(body)
            return

        if path == "/api/me":
            user_email = self._get_session_email()
            if not user_email:
                self._send_json({"authenticated": False})
                return
            self._send_json({"authenticated": True, "user": get_user_profile(user_email)})
            return

        if path == "/api/inbox":
            user_email = self._get_session_email()
            if not user_email:
                self._send_json({"ok": False, "error": "Unauthorized"}, status=401)
                return
            prof = get_user_profile(user_email)
            if not prof["enabled"]:
                self._send_json({"ok": False, "error": "Access pending"}, status=403)
                return

            qs = parse_qs(parsed.query)
            if qs.get("sync", ["0"])[0] == "1":
                SYNC_WAKE_EVENT.set()
            mode = (qs.get("mode", ["single"])[0] or "single").lower()
            requested_alias = (qs.get("alias", [""])[0] or "").strip().lower()
            owned_set = set(prof["aliases"])

            targets = []
            if mode == "all":
                targets = list(owned_set)
            elif requested_alias in owned_set:
                targets = [requested_alias]

            results = []
            with CACHE_LOCK:
                for addr in targets:
                    for uid in UIDS_BY_RECIPIENT.get(addr, []):
                        m = MESSAGES_BY_UID.get(uid)
                        if m:
                            copy_m = dict(m)
                            copy_m["time_label"] = format_rel_time(m["timestamp"])
                            results.append(copy_m)
            results.sort(key=lambda x: x["timestamp"], reverse=True)
            self._send_json({"ok": True, "messages": results[:50]})
            return

        if path == "/api/admin/users":
            user_email = self._get_session_email()
            if user_email != ADMIN_EMAIL:
                self._send_json({"ok": False, "error": "Forbidden"}, status=403)
                return
            t_ist = today_ist()
            with DB_LOCK:
                conn = get_db()
                rows = conn.execute("SELECT * FROM users ORDER BY (email = ?) DESC, created_at DESC", (ADMIN_EMAIL,)).fetchall()
                users = []
                for r in rows:
                    em = r["email"]
                    used_today = conn.execute(
                        "SELECT COUNT(*) AS c FROM aliases WHERE owner_email = ? AND created_date = ?",
                        (em, t_ist),
                    ).fetchone()["c"]
                    total_aliases = conn.execute(
                        "SELECT COUNT(*) AS c FROM aliases WHERE owner_email = ?",
                        (em,),
                    ).fetchone()["c"]
                    users.append({
                        "email": em,
                        "name": r["name"],
                        "enabled": bool(r["enabled"]),
                        "daily_limit": int(r["daily_limit"]),
                        "used_today": int(used_today),
                        "total_aliases": int(total_aliases),
                        "is_admin": em == ADMIN_EMAIL,
                    })
                conn.close()
            self._send_json({"ok": True, "users": users, "sync": dict(SYNC_STATE)})
            return

        self._send_json({"ok": False, "error": "Not found"}, status=404)

    def do_POST(self):
        parsed = urlparse(self.path)
        path = parsed.path
        data = self._read_json()



        if path == "/api/app/auth/send-otp":
            target_email = (data.get("email") or "").strip().lower()
            if not re.fullmatch(r"[a-z0-9._%+-]+@gmail\.com", target_email):
                self._send_json({"ok": False, "error": "Only @gmail.com accounts are allowed"}, status=400)
                return
            now = int(time.time())
            with DB_LOCK:
                conn = get_db()
                prev = conn.execute("SELECT last_sent_at FROM app_otps WHERE email = ?", (target_email,)).fetchone()
                if prev and (now - int(prev["last_sent_at"] or 0)) < 45:
                    wait = 45 - (now - int(prev["last_sent_at"] or 0))
                    conn.close()
                    self._send_json({"ok": False, "error": f"Please wait {wait}s before requesting another code"}, status=429)
                    return
                code = f"{secrets.randbelow(900000) + 100000}"
                otp_hash = hashlib.sha256(f"{target_email}:{code}:{SESSION_SECRET}".encode("utf-8")).hexdigest()
                conn.execute(
                    """
                    INSERT INTO app_otps (email, otp_hash, expires_at, last_sent_at, attempts)
                    VALUES (?, ?, ?, ?, 0)
                    ON CONFLICT(email) DO UPDATE SET
                        otp_hash = excluded.otp_hash,
                        expires_at = excluded.expires_at,
                        last_sent_at = excluded.last_sent_at,
                        attempts = 0
                    """,
                    (target_email, otp_hash, now + 600, now),
                )
                conn.commit()
                conn.close()
            ok, err = send_app_login_otp(target_email, code)
            if not ok:
                self._send_json({"ok": False, "error": err}, status=502)
                return
            self._send_json({"ok": True, "email": target_email, "expires_in": 600})
            return

        if path == "/api/app/auth/verify-otp":
            target_email = (data.get("email") or "").strip().lower()
            code = re.sub(r"\D", "", str(data.get("otp") or ""))
            if not re.fullmatch(r"[a-z0-9._%+-]+@gmail\.com", target_email):
                self._send_json({"ok": False, "error": "Only @gmail.com accounts are allowed"}, status=400)
                return
            if len(code) != 6:
                self._send_json({"ok": False, "error": "Enter the 6-digit OTP"}, status=400)
                return
            now = int(time.time())
            with DB_LOCK:
                conn = get_db()
                row = conn.execute("SELECT * FROM app_otps WHERE email = ?", (target_email,)).fetchone()
                if not row:
                    conn.close()
                    self._send_json({"ok": False, "error": "No OTP requested for this Gmail"}, status=400)
                    return
                if now > int(row["expires_at"] or 0):
                    conn.close()
                    self._send_json({"ok": False, "error": "OTP expired. Request a new code"}, status=400)
                    return
                if int(row["attempts"] or 0) >= 5:
                    conn.close()
                    self._send_json({"ok": False, "error": "Too many wrong attempts. Request a new code"}, status=429)
                    return
                expected = hashlib.sha256(f"{target_email}:{code}:{SESSION_SECRET}".encode("utf-8")).hexdigest()
                if not hmac.compare_digest(expected, row["otp_hash"]):
                    conn.execute("UPDATE app_otps SET attempts = attempts + 1 WHERE email = ?", (target_email,))
                    conn.commit()
                    conn.close()
                    self._send_json({"ok": False, "error": "Invalid OTP code"}, status=401)
                    return
                conn.execute("DELETE FROM app_otps WHERE email = ?", (target_email,))
                conn.execute(
                    """
                    INSERT INTO users (email, name, picture, enabled, daily_limit, created_at, last_login)
                    VALUES (?, ?, '', 1, 20, ?, ?)
                    ON CONFLICT(email) DO UPDATE SET last_login = excluded.last_login, enabled = 1
                    """,
                    (target_email, target_email.split("@")[0], now, now),
                )
                conn.commit()
                conn.close()
            tok = create_session_token(target_email)
            self._send_json({
                "ok": True,
                "token": tok,
                "user": {"email": target_email, "is_admin": target_email == ADMIN_EMAIL},
            })
            return

        if path == "/api/app/alias":
            user_email = self._get_session_email()
            if not user_email or not user_email.endswith("@gmail.com"):
                self._send_json({"ok": False, "error": "Sign in with Gmail required"}, status=401)
                return
            raw_prefix = (data.get("prefix") or "").strip().lower()
            dom = (data.get("domain") or DOMAIN).strip().lower()
            if dom not in MAIL_DOMAINS:
                dom = DOMAIN
            clean = re.sub(r"[^a-z0-9._-]", "", raw_prefix)[:32]
            if not clean:
                adjs = ["swift", "nova", "pixel", "cyber", "mint", "echo", "zen", "arc", "flux", "neo"]
                nouns = ["mail", "box", "dev", "node", "drop", "byte", "pulse", "vault", "core", "link"]
                clean = f"{secrets.choice(adjs)}.{secrets.choice(nouns)}{secrets.randbelow(900)+100}"
            if len(clean) < 3:
                self._send_json({"ok": False, "error": "Prefix must be at least 3 characters"}, status=400)
                return
            full_addr = f"{clean}@{dom}"
            if full_addr in EXCLUDED_EMAILS:
                self._send_json({"ok": False, "error": "This address is reserved"}, status=403)
                return
            now = int(time.time())
            with DB_LOCK:
                conn = get_db()
                conn.execute(
                    "INSERT OR IGNORE INTO aliases (alias, owner_email, created_date, created_at) VALUES (?, ?, ?, ?)",
                    (full_addr, user_email, today_ist(), now),
                )
                conn.commit()
                conn.close()
            self._send_json({"ok": True, "email": full_addr, "domain": dom})
            return

        if path == "/api/app/delete_message":
            user_email = self._get_session_email()
            if not user_email or not user_email.endswith("@gmail.com"):
                self._send_json({"ok": False, "error": "Unauthorized"}, status=401)
                return
            uid = str(data.get("uid") or "").strip()
            if not uid:
                self._send_json({"ok": False, "error": "uid required"}, status=400)
                return
            with DB_LOCK:
                conn = get_db()
                conn.execute("DELETE FROM messages WHERE uid = ?", (uid,))
                conn.commit()
                conn.close()
            with CACHE_LOCK:
                m = MESSAGES_BY_UID.pop(uid, None)
                if m:
                    r = (m.get("recipient") or "").lower()
                    if r in UIDS_BY_RECIPIENT:
                        UIDS_BY_RECIPIENT[r] = [u for u in UIDS_BY_RECIPIENT[r] if u != uid]
                SYNC_STATE["cached_count"] = len(MESSAGES_BY_UID)
            self._send_json({"ok": True, "deleted_uid": uid})
            return

        if path == "/api/app/delete_inbox":
            user_email = self._get_session_email()
            if not user_email or not user_email.endswith("@gmail.com"):
                self._send_json({"ok": False, "error": "Unauthorized"}, status=401)
                return
            target_email = str(data.get("email") or "").strip().lower()
            if not target_email or "@" not in target_email:
                self._send_json({"ok": False, "error": "valid email required"}, status=400)
                return
            with DB_LOCK:
                conn = get_db()
                conn.execute("DELETE FROM aliases WHERE alias = ?", (target_email,))
                conn.execute("DELETE FROM messages WHERE LOWER(recipient) = ?", (target_email,))
                conn.commit()
                conn.close()
            with CACHE_LOCK:
                uids = UIDS_BY_RECIPIENT.pop(target_email, [])
                for u in uids:
                    MESSAGES_BY_UID.pop(u, None)
                SYNC_STATE["cached_count"] = len(MESSAGES_BY_UID)
            self._send_json({"ok": True, "deleted_email": target_email})
            return

        if path == "/api/auth/google":
            ok, err, info = verify_google_id_token(data.get("credential", ""))
            if not ok:
                self._send_json({"ok": False, "error": err}, status=401)
                return
            now = int(time.time())
            is_admin = (info["email"] == ADMIN_EMAIL)
            with DB_LOCK:
                conn = get_db()
                conn.execute(
                    """
                    INSERT INTO users (email, name, picture, enabled, daily_limit, created_at, last_login)
                    VALUES (?, ?, ?, ?, ?, ?, ?)
                    ON CONFLICT(email) DO UPDATE SET
                        name = excluded.name,
                        picture = excluded.picture,
                        last_login = excluded.last_login
                    """,
                    (info["email"], info["name"], info["picture"], 1 if is_admin else 0, 0 if is_admin else 5, now, now),
                )
                conn.commit()
                conn.close()
            token = create_session_token(info["email"])
            cookie_val = f"srk_session={token}; Path=/; HttpOnly; SameSite=Lax; Max-Age={30 * 86400}"
            if self.headers.get("X-Forwarded-Proto") == "https":
                cookie_val += "; Secure"
            self._send_json({"ok": True}, extra_headers={"Set-Cookie": cookie_val})
            return

        if path == "/api/auth/logout":
            self._send_json({"ok": True}, extra_headers={"Set-Cookie": "srk_session=; Path=/; HttpOnly; Max-Age=0"})
            return

        if path == "/api/alias":
            user_email = self._get_session_email()
            if not user_email:
                self._send_json({"ok": False, "error": "Unauthorized"}, status=401)
                return
            ok, msg, alias = create_user_alias(user_email, data.get("prefix", ""))
            if not ok:
                self._send_json({"ok": False, "error": msg}, status=403)
                return
            self._send_json({"ok": True, "alias": alias, "user": get_user_profile(user_email)})
            return

        if path == "/api/admin/users":
            user_email = self._get_session_email()
            if user_email != ADMIN_EMAIL:
                self._send_json({"ok": False, "error": "Forbidden"}, status=403)
                return
            target = (data.get("email") or "").strip().lower()
            if not target or "@" not in target:
                self._send_json({"ok": False, "error": "Valid email required"}, status=400)
                return
            if target == ADMIN_EMAIL:
                self._send_json({"ok": False, "error": "Admin cannot be disabled"}, status=400)
                return
            enabled = 1 if data.get("enabled", True) else 0
            daily_limit = max(0, int(data.get("daily_limit", 5)))
            now = int(time.time())
            with DB_LOCK:
                conn = get_db()
                conn.execute(
                    """
                    INSERT INTO users (email, name, enabled, daily_limit, created_at, last_login)
                    VALUES (?, '', ?, ?, ?, 0)
                    ON CONFLICT(email) DO UPDATE SET enabled = excluded.enabled, daily_limit = excluded.daily_limit
                    """,
                    (target, enabled, daily_limit, now),
                )
                conn.commit()
                conn.close()
            self._send_json({"ok": True})
            return

        if path == "/api/admin/sync":
            user_email = self._get_session_email()
            if user_email != ADMIN_EMAIL:
                self._send_json({"ok": False, "error": "Forbidden"}, status=403)
                return
            SYNC_WAKE_EVENT.set()
            self._send_json({"ok": True})
            return

        self._send_json({"ok": False, "error": "Not found"}, status=404)


def main():
    init_db()
    warm_ram_cache_from_db()
    t = threading.Thread(target=imap_worker_loop, daemon=True)
    t.start()
    server = ThreadingHTTPServer((HOST, PORT), TempMailHandler)
    print(f"[SRKingMail] Live 3D Pro running on http://{HOST}:{PORT}/ | Domain={DOMAIN} | Admin={ADMIN_EMAIL}", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
