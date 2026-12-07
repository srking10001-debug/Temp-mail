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
RETENTION_HOURS = max(1, int(os.environ.get("RETENTION_HOURS", "24")))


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
    cutoff = int(time.time()) - (RETENTION_HOURS * 3600)
    with DB_LOCK:
        conn = get_db()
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
<meta name="viewport" content="width=device-width, initial-scale=1.0, maximum-scale=1.0" />
<title>SR King Temp Mail • __DOMAIN__</title>
<script src="https://accounts.google.com/gsi/client" async defer></script>
<script src="https://cdn.jsdelivr.net/npm/three@0.160.0/build/three.min.js" defer></script>
<style>
  :root {
    --bg: #050814;
    --bg2: #0a1024;
    --glass: rgba(13, 20, 38, 0.68);
    --solid: #0b1224;
    --border: rgba(255, 255, 255, 0.09);
    --border-hi: rgba(255, 255, 255, 0.18);
    --text: #f8fafc;
    --muted: #94a3b8;
    --emerald: #10b981;
    --cyan: #06b6d4;
    --violet: #8b5cf6;
    --danger: #ef4444;
    --warn: #f59e0b;
  }
  * { box-sizing: border-box; margin: 0; padding: 0; -webkit-tap-highlight-color: transparent; }
  body {
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Inter, sans-serif;
    background: radial-gradient(1200px circle at 50% -10%, #101b38 0%, #060a18 48%, #03050c 100%);
    color: var(--text); min-height: 100vh; overflow-x: hidden; line-height: 1.45;
  }

  /* Soft studio ambient bloom (clean, zero clutter) */
  .studio-bloom {
    position: fixed; inset: 0; pointer-events: none; z-index: 0;
    background:
      radial-gradient(520px circle at 20% 12%, rgba(16, 185, 129, 0.12), transparent 60%),
      radial-gradient(480px circle at 82% 16%, rgba(139, 92, 246, 0.13), transparent 60%),
      radial-gradient(600px circle at 50% 95%, rgba(6, 182, 212, 0.08), transparent 60%);
  }

  .wrap {
    position: relative; z-index: 1; max-width: 840px; margin: 0 auto;
    padding: 14px 14px 56px;
  }

  /* Header */
  .topbar { display: flex; align-items: center; justify-content: space-between; gap: 10px; margin-bottom: 12px; }
  .brand { display: flex; align-items: center; gap: 11px; }
  .logo-badge {
    width: 42px; height: 42px; border-radius: 14px;
    background: linear-gradient(145deg, #34d399 0%, #10b981 45%, #0891b2 100%);
    display: grid; place-items: center; font-weight: 900; font-size: 16px; color: #02140e;
    box-shadow:
      0 10px 26px rgba(16, 185, 129, 0.38),
      inset 0 2px 3px rgba(255, 255, 255, 0.55),
      inset 0 -3px 6px rgba(0, 0, 0, 0.35);
  }
  .b-title { font-size: 17px; font-weight: 900; letter-spacing: -0.025em; }
  .b-sub { font-size: 11.5px; color: var(--muted); display: flex; align-items: center; gap: 6px; }
  .live-dot {
    width: 7px; height: 7px; border-radius: 50%; background: var(--emerald);
    box-shadow: 0 0 10px var(--emerald); animation: pulseLive 2.2s ease-in-out infinite;
  }
  @keyframes pulseLive { 0%, 100% { opacity: 1; transform: scale(1); } 50% { opacity: 0.45; transform: scale(0.8); } }

  .nav-right { display: flex; align-items: center; gap: 8px; }
  .btn-admin {
    display: none; align-items: center; gap: 6px;
    background: linear-gradient(145deg, rgba(139, 92, 246, 0.32), rgba(6, 182, 212, 0.24));
    border: 1px solid rgba(196, 181, 253, 0.45); color: #f3e8ff;
    padding: 7px 13px; border-radius: 999px; font-size: 12.5px; font-weight: 800;
    cursor: pointer; box-shadow: 0 8px 22px rgba(139, 92, 246, 0.25), inset 0 1px 1px rgba(255,255,255,0.28);
    transition: transform 0.15s;
  }
  .btn-admin.show { display: inline-flex; }
  .btn-admin:active { transform: scale(0.95); }

  .user-pill {
    display: none; align-items: center; gap: 7px;
    background: rgba(15, 23, 42, 0.78); border: 1px solid var(--border-hi);
    padding: 4px 11px 4px 5px; border-radius: 999px; font-size: 12px; font-weight: 700;
    cursor: pointer; backdrop-filter: blur(14px);
    box-shadow: 0 6px 18px rgba(0, 0, 0, 0.35), inset 0 1px 0 rgba(255,255,255,0.12);
  }
  .user-pill.show { display: inline-flex; }
  .user-pill img { width: 25px; height: 25px; border-radius: 50%; object-fit: cover; }
  .av-fallback {
    width: 25px; height: 25px; border-radius: 50%;
    background: linear-gradient(135deg, var(--emerald), var(--cyan));
    color: #03150f; display: grid; place-items: center; font-weight: 900; font-size: 11px;
  }

  /* Dedicated Interactive 3D Studio Stage (Real Beveled 3D Envelope + Shield + Iridescent Orb) */
  .stage-3d-wrap {
    position: relative; width: 100%; height: 220px; margin-bottom: -24px;
    border-radius: 26px; overflow: hidden; touch-action: pan-y; cursor: grab;
  }
  .stage-3d-wrap:active { cursor: grabbing; }
  #studio3d { width: 100%; height: 100%; display: block; }
  .stage-hint {
    position: absolute; top: 12px; right: 14px;
    font-size: 10.5px; font-weight: 700; letter-spacing: 0.05em; text-transform: uppercase;
    color: rgba(203, 213, 225, 0.72); background: rgba(6, 10, 24, 0.55);
    border: 1px solid rgba(255, 255, 255, 0.1); padding: 4px 10px; border-radius: 999px;
    backdrop-filter: blur(8px); pointer-events: none;
  }

  /* Login & Pending Cards */
  .center-card {
    max-width: 440px; margin: 18px auto 0; text-align: center;
    background: var(--glass); backdrop-filter: blur(26px); -webkit-backdrop-filter: blur(26px);
    border: 1px solid var(--border-hi); border-radius: 26px; padding: 30px 24px;
    box-shadow: 0 30px 70px rgba(0, 0, 0, 0.6), inset 0 1px 0 rgba(255, 255, 255, 0.14);
    animation: cardIn 0.3s cubic-bezier(0.16, 1, 0.3, 1);
  }
  @keyframes cardIn { from { opacity: 0; transform: translate3d(0, 14px, 0); } to { opacity: 1; transform: translate3d(0, 0, 0); } }
  .center-card h1 { font-size: 23px; font-weight: 900; margin-bottom: 8px; letter-spacing: -0.025em; }
  .center-card p { font-size: 13.5px; color: var(--muted); margin-bottom: 22px; }
  .g-btn-wrap { display: flex; justify-content: center; min-height: 44px; }
  .badge-lock {
    display: inline-flex; align-items: center; gap: 6px;
    background: rgba(245, 158, 11, 0.15); border: 1px solid rgba(245, 158, 11, 0.45);
    color: #fde68a; padding: 6px 13px; border-radius: 999px; font-size: 12px; font-weight: 700; margin-bottom: 14px;
  }

  .hidden { display: none !important; }

  /* Frosted 3D Glass Hero Card */
  .hero-card {
    position: relative; z-index: 2;
    background: rgba(11, 18, 36, 0.78); backdrop-filter: blur(28px); -webkit-backdrop-filter: blur(28px);
    border: 1px solid var(--border-hi); border-radius: 26px; padding: 20px 18px;
    margin-bottom: 16px;
    box-shadow:
      0 28px 65px rgba(0, 0, 0, 0.62),
      0 0 0 1px rgba(16, 185, 129, 0.12),
      inset 0 1px 0 rgba(255, 255, 255, 0.16);
  }
  .hero-top {
    display: flex; align-items: center; justify-content: space-between; gap: 8px;
    font-size: 11px; font-weight: 800; color: var(--muted); text-transform: uppercase;
    letter-spacing: 0.09em; margin-bottom: 11px;
  }
  .quota-pill {
    text-transform: none; letter-spacing: 0;
    background: linear-gradient(135deg, rgba(16, 185, 129, 0.2), rgba(6, 182, 212, 0.16));
    border: 1px solid rgba(52, 211, 153, 0.4); color: #6ee7b7;
    padding: 3px 11px; border-radius: 999px; font-size: 11.5px; font-weight: 800;
    box-shadow: inset 0 1px 0 rgba(255,255,255,0.2);
  }

  .email-stage {
    display: flex; align-items: center; gap: 10px;
    background: rgba(4, 8, 20, 0.85); border: 1px solid rgba(52, 211, 153, 0.32);
    border-radius: 17px; padding: 13px 14px;
    box-shadow: inset 0 3px 14px rgba(0, 0, 0, 0.65), 0 1px 0 rgba(255, 255, 255, 0.06);
    transition: border-color 0.2s, box-shadow 0.2s;
  }
  .email-stage.flash {
    border-color: var(--emerald);
    box-shadow: 0 0 0 3px rgba(16, 185, 129, 0.25), inset 0 3px 14px rgba(0,0,0,0.6);
  }
  .email-text {
    flex: 1; font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
    font-size: clamp(14.5px, 3.9vw, 19.5px); font-weight: 800; color: #f0fdfa;
    word-break: break-all; transition: opacity 0.15s, transform 0.15s;
  }
  .email-text.swap { opacity: 0; transform: translate3d(0, -6px, 0); }

  /* Tactile 3D Glossy Buttons (Dribbble Keycap / Glass Feel) */
  .btn-copy {
    flex-shrink: 0;
    background: linear-gradient(180deg, #34d399 0%, #10b981 55%, #059669 100%);
    color: #021a12; border: none; border-radius: 13px; padding: 11px 17px;
    font-size: 13.5px; font-weight: 900; cursor: pointer;
    box-shadow:
      0 8px 22px rgba(16, 185, 129, 0.4),
      inset 0 2px 2px rgba(255, 255, 255, 0.55),
      inset 0 -3px 4px rgba(0, 0, 0, 0.25);
    transition: transform 0.12s cubic-bezier(0.22, 1, 0.36, 1), box-shadow 0.15s;
  }
  .btn-copy:active { transform: translateY(2px) scale(0.96); box-shadow: 0 3px 10px rgba(16, 185, 129, 0.3); }

  .actions { display: grid; grid-template-columns: repeat(2, 1fr); gap: 10px; margin-top: 12px; }
  .btn-3d {
    display: inline-flex; align-items: center; justify-content: center; gap: 8px;
    background: linear-gradient(180deg, rgba(38, 52, 84, 0.85) 0%, rgba(20, 30, 54, 0.92) 100%);
    color: var(--text); border: 1px solid rgba(255, 255, 255, 0.12); border-radius: 14px;
    padding: 11px 12px; font-size: 13px; font-weight: 800; cursor: pointer;
    box-shadow:
      0 8px 20px rgba(0, 0, 0, 0.38),
      inset 0 1.5px 1px rgba(255, 255, 255, 0.18),
      inset 0 -3px 5px rgba(0, 0, 0, 0.35);
    transition: transform 0.12s, border-color 0.18s;
  }
  .btn-3d:hover { border-color: rgba(52, 211, 153, 0.45); }
  .btn-3d:active { transform: translateY(2px) scale(0.97); }
  .ico-3d {
    width: 22px; height: 22px; border-radius: 7px; display: grid; place-items: center;
    font-size: 12px; font-weight: 900;
    background: linear-gradient(145deg, rgba(16, 185, 129, 0.35), rgba(6, 182, 212, 0.3));
    box-shadow: inset 0 1px 1px rgba(255,255,255,0.35), 0 3px 8px rgba(0,0,0,0.35);
    color: #6ee7b7;
  }
  .ico-3d.violet {
    background: linear-gradient(145deg, rgba(139, 92, 246, 0.42), rgba(56, 189, 248, 0.3));
    color: #ddd6fe;
  }
  .spin { animation: spinOnce 0.5s cubic-bezier(0.22, 1, 0.36, 1); }
  @keyframes spinOnce { from { transform: rotate(0deg); } to { transform: rotate(360deg); } }

  .custom-bar { display: none; margin-top: 12px; gap: 8px; align-items: center; }
  .custom-bar.open { display: flex; animation: cardIn 0.18s ease; }
  .custom-in {
    flex: 1; display: flex; align-items: center;
    background: rgba(4, 8, 20, 0.9); border: 1px solid var(--border-hi);
    border-radius: 13px; padding: 0 12px;
  }
  .custom-in input {
    width: 100%; background: transparent; border: none; outline: none;
    color: var(--text); font-size: 14px; padding: 10px 4px; font-family: monospace;
  }
  .custom-dom { color: var(--emerald); font-family: monospace; font-size: 13.5px; font-weight: 800; }

  .chips { display: flex; gap: 7px; margin-top: 12px; overflow-x: auto; scrollbar-width: none; }
  .chips::-webkit-scrollbar { display: none; }
  .chip {
    flex-shrink: 0; font-size: 12px; font-family: monospace; padding: 5px 12px;
    border-radius: 999px; background: rgba(15, 23, 42, 0.85); color: var(--muted);
    border: 1px solid var(--border); cursor: pointer; transition: all 0.16s;
  }
  .chip.active {
    background: linear-gradient(135deg, rgba(16, 185, 129, 0.22), rgba(6, 182, 212, 0.18));
    color: #6ee7b7; border-color: rgba(52, 211, 153, 0.55); font-weight: 800;
  }

  /* Inbox Glass Panel */
  .inbox-card {
    background: var(--glass); backdrop-filter: blur(26px); -webkit-backdrop-filter: blur(26px);
    border: 1px solid var(--border-hi); border-radius: 26px; overflow: hidden;
    box-shadow: 0 26px 60px rgba(0, 0, 0, 0.5), inset 0 1px 0 rgba(255, 255, 255, 0.12);
  }
  .inbox-head {
    display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between;
    gap: 10px; padding: 14px 16px; border-bottom: 1px solid var(--border);
    background: rgba(9, 15, 30, 0.72);
  }
  .tabs { display: inline-flex; background: rgba(4, 8, 20, 0.82); border-radius: 12px; padding: 3px; border: 1px solid var(--border); }
  .tab {
    border: none; background: transparent; color: var(--muted); padding: 6px 13px;
    border-radius: 9px; font-size: 12px; font-weight: 800; cursor: pointer; transition: all 0.15s;
  }
  .tab.active { background: rgba(16, 185, 129, 0.22); color: #6ee7b7; box-shadow: inset 0 1px 0 rgba(255,255,255,0.15); }
  .ref-ctrl { display: flex; align-items: center; gap: 8px; }
  .sync-badge {
    display: inline-flex; align-items: center; gap: 6px; font-size: 11px; font-weight: 800;
    color: #6ee7b7; background: rgba(16, 185, 129, 0.13); border: 1px solid rgba(16, 185, 129, 0.3);
    padding: 4px 10px; border-radius: 999px;
  }
  .btn-sm {
    background: rgba(30, 41, 59, 0.85); border: 1px solid var(--border-hi); color: var(--text);
    border-radius: 10px; padding: 6px 12px; font-size: 12px; font-weight: 800; cursor: pointer;
    box-shadow: inset 0 1px 0 rgba(255,255,255,0.14);
  }
  .btn-sm:active { transform: scale(0.95); }

  /* Empty State */
  .empty { padding: 40px 20px; text-align: center; }
  .empty-pill {
    display: inline-flex; align-items: center; gap: 8px; padding: 7px 15px; border-radius: 999px;
    background: rgba(16, 185, 129, 0.12); border: 1px solid rgba(16, 185, 129, 0.35);
    color: #6ee7b7; font-size: 12px; font-weight: 800; margin-bottom: 12px;
  }
  .empty h3 { font-size: 16px; font-weight: 800; margin-bottom: 5px; }
  .empty p { font-size: 12.5px; color: var(--muted); max-width: 360px; margin: 0 auto; }

  /* Mail Rows (ZERO BLINK) */
  .mail-row {
    display: flex; align-items: flex-start; gap: 13px; padding: 15px 17px;
    border-bottom: 1px solid var(--border); cursor: pointer; transition: background 0.15s;
  }
  .mail-row:last-child { border-bottom: none; }
  .mail-row:hover { background: rgba(30, 41, 59, 0.45); }
  .mail-row.mail-new { animation: slideNew 0.38s cubic-bezier(0.16, 1, 0.3, 1) forwards; }
  @keyframes slideNew {
    0% { opacity: 0; transform: translate3d(0, -14px, 0) scale(0.98); background: rgba(16, 185, 129, 0.18); }
    100% { opacity: 1; transform: translate3d(0, 0, 0) scale(1); background: transparent; }
  }
  .av {
    flex-shrink: 0; width: 44px; height: 44px; border-radius: 14px;
    background: linear-gradient(145deg, rgba(16, 185, 129, 0.32), rgba(6, 182, 212, 0.25));
    border: 1px solid rgba(52, 211, 153, 0.42); display: grid; place-items: center;
    font-weight: 900; font-size: 16px; color: #a7f3d0;
    box-shadow: 0 8px 18px rgba(0,0,0,0.35), inset 0 1.5px 1px rgba(255,255,255,0.3);
  }
  .m-main { flex: 1; min-width: 0; }
  .m-top { display: flex; justify-content: space-between; gap: 8px; }
  .m-from { font-size: 14px; font-weight: 800; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  .m-time { font-size: 11px; color: var(--muted); white-space: nowrap; }
  .m-subj { font-size: 13.5px; font-weight: 700; color: #e2e8f0; margin-top: 2px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  .m-snip { font-size: 12px; color: var(--muted); margin-top: 2px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  .m-tags { display: flex; flex-wrap: wrap; gap: 6px; margin-top: 8px; }
  .otp-btn {
    background: linear-gradient(145deg, rgba(16, 185, 129, 0.26), rgba(6, 182, 212, 0.2));
    border: 1px solid rgba(52, 211, 153, 0.58); color: #a7f3d0;
    font-family: monospace; font-size: 12.5px; font-weight: 900;
    padding: 4px 12px; border-radius: 10px; cursor: pointer;
    box-shadow: 0 5px 14px rgba(16, 185, 129, 0.2), inset 0 1px 0 rgba(255,255,255,0.28);
  }
  .otp-btn:active { transform: scale(0.95); }
  .to-tag { font-size: 11px; font-family: monospace; color: var(--muted); background: rgba(4, 8, 20, 0.78); padding: 3px 8px; border-radius: 7px; border: 1px solid var(--border); }

  /* Modals */
  .backdrop {
    position: fixed; inset: 0; z-index: 50; background: rgba(3, 6, 16, 0.82);
    backdrop-filter: blur(12px); display: none; align-items: center; justify-content: center; padding: 12px;
  }
  .backdrop.open { display: flex; }
  .modal {
    width: 100%; max-width: 720px; max-height: 90vh; background: var(--solid);
    border: 1px solid var(--border-hi); border-radius: 26px; overflow: hidden;
    display: flex; flex-direction: column;
    box-shadow: 0 32px 80px rgba(0, 0, 0, 0.85), inset 0 1px 0 rgba(255,255,255,0.14);
    animation: cardIn 0.22s cubic-bezier(0.16, 1, 0.3, 1);
  }
  .m-head {
    display: flex; align-items: center; justify-content: space-between; gap: 10px;
    padding: 15px 18px; border-bottom: 1px solid var(--border); background: rgba(15, 23, 42, 0.92);
  }
  .m-head h2 { font-size: 15.5px; font-weight: 800; }
  .m-body { padding: 16px 18px; overflow-y: auto; flex: 1; }
  .btn-x { background: rgba(30, 41, 59, 0.9); color: var(--text); border: 1px solid var(--border-hi); width: 32px; height: 32px; border-radius: 10px; cursor: pointer; }

  .add-user-row { display: grid; grid-template-columns: 1fr 110px auto; gap: 8px; margin-bottom: 16px; }
  @media (max-width: 540px) { .add-user-row { grid-template-columns: 1fr 1fr; } .add-user-row button { grid-column: span 2; } }
  .in-dark {
    background: #040712; color: var(--text); border: 1px solid var(--border-hi);
    border-radius: 12px; padding: 10px 12px; font-size: 13.5px; outline: none; width: 100%;
  }
  .in-dark:focus { border-color: var(--emerald); }
  .admin-stats { display: flex; flex-wrap: wrap; gap: 8px; margin-bottom: 14px; font-size: 12px; }
  .stat-pill { background: rgba(4, 8, 20, 0.85); border: 1px solid var(--border); padding: 6px 11px; border-radius: 10px; color: var(--muted); }
  .stat-pill strong { color: var(--text); }
  .u-card {
    display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 10px;
    background: rgba(4, 8, 20, 0.72); border: 1px solid var(--border);
    border-radius: 15px; padding: 12px 14px; margin-bottom: 10px;
  }
  .u-info { min-width: 180px; flex: 1; }
  .u-email { font-size: 13.5px; font-weight: 800; word-break: break-all; }
  .u-meta { font-size: 11.5px; color: var(--muted); margin-top: 2px; }
  .u-ctrl { display: flex; align-items: center; gap: 7px; flex-wrap: wrap; }
  .limit-in {
    width: 72px; background: #0f172a; color: var(--text); border: 1px solid var(--border-hi);
    border-radius: 9px; padding: 6px 8px; font-size: 12.5px; font-weight: 700; text-align: center;
  }
  .btn-toggle { border: none; border-radius: 9px; padding: 7px 11px; font-size: 12px; font-weight: 800; cursor: pointer; }
  .btn-toggle.on { background: rgba(16, 185, 129, 0.2); color: #6ee7b7; border: 1px solid rgba(16, 185, 129, 0.5); }
  .btn-toggle.off { background: rgba(239, 68, 68, 0.16); color: #fca5a5; border: 1px solid rgba(239, 68, 68, 0.45); }
  .btn-save-u { background: rgba(6, 182, 212, 0.2); color: #67e8f9; border: 1px solid rgba(6, 182, 212, 0.5); border-radius: 9px; padding: 7px 11px; font-size: 12px; font-weight: 800; cursor: pointer; }

  .reader-frame { width: 100%; height: 420px; border: 1px solid var(--border); border-radius: 14px; background: #fff; }
  .reader-plain {
    white-space: pre-wrap; word-break: break-word; font-family: monospace; font-size: 12.5px;
    background: #040712; border: 1px solid var(--border); border-radius: 14px; padding: 14px; max-height: 420px; overflow-y: auto;
  }
  .toast {
    position: fixed; bottom: 20px; left: 50%; transform: translate3d(-50%, 16px, 0);
    background: linear-gradient(135deg, #34d399, #06b6d4); color: #021a12; font-weight: 900; font-size: 13px;
    padding: 10px 18px; border-radius: 999px; z-index: 99; opacity: 0; pointer-events: none;
    transition: opacity 0.2s, transform 0.2s; box-shadow: 0 12px 30px rgba(16, 185, 129, 0.45);
  }
  .toast.show { opacity: 1; transform: translate3d(-50%, 0, 0); }
  .toast.err { background: var(--danger); color: #fff; box-shadow: 0 12px 30px rgba(239, 68, 68, 0.45); }
</style>
</head>
<body>
<div class="studio-bloom"></div>
<div class="wrap">
  <header class="topbar">
    <div class="brand">
      <div class="logo-badge">SR</div>
      <div>
        <div class="b-title">SR King Temp Mail</div>
        <div class="b-sub"><span class="live-dot"></span> Studio 3D Inbox • __DOMAIN__</div>
      </div>
    </div>
    <div class="nav-right">
      <button class="btn-admin" id="adminNavBtn" onclick="openAdmin()">★ Admin Panel</button>
      <button class="user-pill" id="userPill" onclick="logoutConfirm()" title="Tap to sign out">
        <span id="userAvWrap"></span>
        <span id="userNameLbl"></span>
      </button>
    </div>
  </header>

  <!-- Interactive Studio 3D Showcase: Sculpted Beveled 3D Envelope + 3D Shield + Iridescent Glass Orb -->
  <div class="stage-3d-wrap" id="stageWrap">
    <canvas id="studio3d"></canvas>
    <div class="stage-hint">Drag 3D</div>
  </div>

  <section id="loginView" class="center-card hidden">
    <h1>Private Temp Mail</h1>
    <p>Instant <strong>@__DOMAIN__</strong> disposable emails aur auto-OTP inbox. Continue with Google karke apna private inbox kholo.</p>
    <div id="googleBtn" class="g-btn-wrap"></div>
    <p id="loginErr" style="color:#fca5a5;margin-top:14px;margin-bottom:0;font-size:12.5px;"></p>
  </section>

  <section id="pendingView" class="center-card hidden">
    <div class="badge-lock">Access Approval Required</div>
    <h1>Permission Pending</h1>
    <p>Aapka Gmail (<strong id="pendingEmail"></strong>) abhi enabled nahi hai. Admin se permission milte hi aap temp emails aur OTPs use kar paoge.</p>
    <button class="btn-copy" onclick="checkMe()">Refresh Access Status</button>
    <div style="margin-top:14px;"><button class="btn-sm" onclick="logout()">Sign Out</button></div>
  </section>

  <main id="appView" class="hidden">
    <section class="hero-card">
      <div class="hero-top">
        <span>Your Active Temp Email</span>
        <span class="quota-pill" id="quotaBadge">Unlimited</span>
      </div>
      <div class="email-stage" id="emailStage">
        <div class="email-text" id="activeEmail">Tap New Random →</div>
        <button class="btn-copy" onclick="copyActive()"><span id="copyLbl">Copy</span></button>
      </div>
      <div class="actions">
        <button class="btn-3d" onclick="createAlias(false, this)"><span class="ico-3d ico">↻</span> New Random</button>
        <button class="btn-3d" onclick="toggleCustom()"><span class="ico-3d violet">✎</span> Custom Name</button>
      </div>
      <div class="custom-bar" id="customBar">
        <div class="custom-in">
          <input id="customPrefix" type="text" placeholder="e.g. promo99" onkeydown="if(event.key==='Enter') createAlias(true)" />
          <span class="custom-dom">@__DOMAIN__</span>
        </div>
        <button class="btn-copy" onclick="createAlias(true)">Create</button>
      </div>
      <div class="chips" id="aliasChips"></div>
    </section>

    <section class="inbox-card">
      <div class="inbox-head">
        <div class="tabs">
          <button class="tab active" id="tabSingle" onclick="setMode('single')">Current Inbox</button>
          <button class="tab" id="tabAll" onclick="setMode('all')">My All Mails</button>
        </div>
        <div class="ref-ctrl">
          <span class="sync-badge"><span class="live-dot"></span> Live Sync</span>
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
      <button class="btn-x" onclick="closeModal('readerModal')">✕</button>
    </div>
    <div class="m-body">
      <div id="rMeta" style="font-size:12.5px;color:var(--muted);margin-bottom:12px;line-height:1.6;"></div>
      <div id="rOtp" style="margin-bottom:12px;display:none;"></div>
      <div style="display:flex;gap:8px;margin-bottom:10px;">
        <button class="tab active" id="vHtml" onclick="switchView('html')">HTML View</button>
        <button class="tab" id="vText" onclick="switchView('text')">Plain Text</button>
      </div>
      <iframe id="rFrame" class="reader-frame" sandbox="allow-popups allow-popups-to-escape-sandbox"></iframe>
      <pre id="rPlain" class="reader-plain" style="display:none;"></pre>
    </div>
  </div>
</div>

<!-- Stealth Admin Panel Modal -->
<div class="backdrop" id="adminModal" onclick="if(event.target===this) closeModal('adminModal')">
  <div class="modal">
    <div class="m-head">
      <h2>★ Admin Panel — User Permissions & Limits</h2>
      <button class="btn-x" onclick="closeModal('adminModal')">✕</button>
    </div>
    <div class="m-body">
      <div class="admin-stats" id="adminStats"></div>
      <div class="add-user-row">
        <input id="newEmail" class="in-dark" type="email" placeholder="Friend ka Gmail (e.g. dost@gmail.com)" />
        <input id="newLimit" class="in-dark" type="number" min="0" value="5" placeholder="Limit/day" title="0 = Unlimited" />
        <button class="btn-copy" onclick="adminAddUser()">+ Enable User</button>
      </div>
      <div style="font-size:11.5px;color:var(--muted);margin-bottom:14px;">Tip: Daily Limit me <strong>0</strong> = <strong>Unlimited</strong>. Baad me kabhi bhi limit edit ya access OFF kar sakte ho.</div>
      <div id="adminUsersList"></div>
    </div>
  </div>
</div>

<div class="toast" id="toast">Done</div>

<script>
/* ====== DRIBBBLE-GRADE STUDIO 3D ENGINE (Procedural HDRI Softboxes + Sculpted 3D Mail Envelope + 3D Shield + Iridescent Orb) ====== */
let pulse3DMail = () => {};
(function initStudio3D() {
  function boot() {
    if (!window.THREE) return setTimeout(boot, 100);
    const wrap = document.getElementById("stageWrap");
    const canvas = document.getElementById("studio3d");
    let renderer;
    try {
      renderer = new THREE.WebGLRenderer({ canvas, antialias: true, alpha: true, powerPreference: "high-performance" });
    } catch (e) { return; }
    renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
    renderer.toneMapping = THREE.ACESFilmicToneMapping;
    renderer.toneMappingExposure = 1.3;

    // 1. Build Real Procedural Studio HDRI Environment (Softbox Light Panels for Blender/C4D Gloss Reflections!)
    const pmrem = new THREE.PMREMGenerator(renderer);
    const envScene = new THREE.Scene();
    envScene.background = new THREE.Color(0x060916);
    const makePanel = (color, w, h, x, y, z, rx, ry) => {
      const m = new THREE.Mesh(
        new THREE.PlaneGeometry(w, h),
        new THREE.MeshBasicMaterial({ color, side: THREE.DoubleSide })
      );
      m.position.set(x, y, z); m.rotation.set(rx, ry, 0);
      envScene.add(m);
    };
    makePanel(0xffffff, 14, 6, 0, 9, 2, Math.PI / 2, 0);        // Overhead white studio softbox
    makePanel(0x34d399, 10, 8, 10, 2, 4, 0, -Math.PI / 2.2);   // Right emerald softbox
    makePanel(0x38bdf8, 10, 8, -10, 1, 4, 0, Math.PI / 2.2);   // Left cyan softbox
    makePanel(0xa78bfa, 12, 6, 0, -6, 6, -Math.PI / 2.6, 0);   // Bottom violet bounce fill
    makePanel(0xffffff, 6, 6, 3, 4, -8, 0, 0);                  // Rear rim reflection
    const envTex = pmrem.fromScene(envScene, 0.035).texture;

    const scene = new THREE.Scene();
    scene.environment = envTex;

    const camera = new THREE.PerspectiveCamera(34, wrap.clientWidth / wrap.clientHeight, 0.1, 60);
    camera.position.set(0, 0.25, 7.6);

    // Studio key + rim lights
    scene.add(new THREE.AmbientLight(0x94a3b8, 0.35));
    const keyL = new THREE.DirectionalLight(0xffffff, 2.2);
    keyL.position.set(4, 6, 6);
    scene.add(keyL);
    const emL = new THREE.PointLight(0x10b981, 18, 18);
    emL.position.set(3.8, -1.5, 3.5);
    scene.add(emL);
    const vioL = new THREE.PointLight(0x8b5cf6, 16, 18);
    vioL.position.set(-4.2, 2.2, 3.2);
    scene.add(vioL);

    const heroGroup = new THREE.Group();
    scene.add(heroGroup);

    // Helper: Rounded Rectangle Shape for sleek Blender-beveled 3D solids
    function roundedRectShape(w, h, r) {
      const s = new THREE.Shape();
      const x = -w / 2, y = -h / 2;
      s.moveTo(x + r, y);
      s.lineTo(x + w - r, y);
      s.quadraticCurveTo(x + w, y, x + w, y + r);
      s.lineTo(x + w, y + h - r);
      s.quadraticCurveTo(x + w, y + h, x + w - r, y + h);
      s.lineTo(x + r, y + h);
      s.quadraticCurveTo(x, y + h, x, y + h - r);
      s.lineTo(x, y + r);
      s.quadraticCurveTo(x, y, x + r, y);
      return s;
    }

    // ---- OBJECT 1: Sculpted Glossy 3D Mail Envelope (Centerpiece) ----
    const envGroup = new THREE.Group();
    heroGroup.add(envGroup);

    // Thick beveled obsidian-glass envelope body
    const bodyGeo = new THREE.ExtrudeGeometry(roundedRectShape(2.55, 1.72, 0.26), {
      depth: 0.32, bevelEnabled: true, bevelThickness: 0.11, bevelSize: 0.09, bevelSegments: 8, curveSegments: 24,
    });
    bodyGeo.center();
    const bodyMat = new THREE.MeshPhysicalMaterial({
      color: 0x0f1a33,
      metalness: 0.55,
      roughness: 0.12,
      clearcoat: 1.0,
      clearcoatRoughness: 0.05,
      envMapIntensity: 1.5,
    });
    envGroup.add(new THREE.Mesh(bodyGeo, bodyMat));

    // Raised Glossy Emerald-Cyan V-Flap on front face
    const flapShape = new THREE.Shape();
    flapShape.moveTo(-1.14, 0.72);
    flapShape.lineTo(1.14, 0.72);
    flapShape.quadraticCurveTo(1.22, 0.72, 1.16, 0.62);
    flapShape.lineTo(0.08, -0.14);
    flapShape.quadraticCurveTo(0, -0.20, -0.08, -0.14);
    flapShape.lineTo(-1.16, 0.62);
    flapShape.quadraticCurveTo(-1.22, 0.72, -1.14, 0.72);
    const flapGeo = new THREE.ExtrudeGeometry(flapShape, {
      depth: 0.08, bevelEnabled: true, bevelThickness: 0.05, bevelSize: 0.04, bevelSegments: 6,
    });
    const flapMat = new THREE.MeshPhysicalMaterial({
      color: 0x10b981,
      emissive: 0x047857,
      emissiveIntensity: 0.35,
      metalness: 0.35,
      roughness: 0.10,
      clearcoat: 1.0,
      clearcoatRoughness: 0.04,
      envMapIntensity: 1.8,
    });
    const flapMesh = new THREE.Mesh(flapGeo, flapMat);
    flapMesh.position.set(0, 0.05, 0.22);
    envGroup.add(flapMesh);

    // Chrome Metallic Rim Accent Bar at bottom of envelope
    const barGeo = new THREE.ExtrudeGeometry(roundedRectShape(1.5, 0.14, 0.07), {
      depth: 0.05, bevelEnabled: true, bevelThickness: 0.025, bevelSize: 0.02, bevelSegments: 4,
    });
    barGeo.center();
    const chromeMat = new THREE.MeshPhysicalMaterial({
      color: 0xe2e8f0, metalness: 0.96, roughness: 0.08, clearcoat: 1.0, envMapIntensity: 1.9,
    });
    const barMesh = new THREE.Mesh(barGeo, chromeMat);
    barMesh.position.set(0, -0.48, 0.28);
    envGroup.add(barMesh);

    // Floating Glossy 3D Notification Pill (top-right of envelope)
    const notifGeo = new THREE.SphereGeometry(0.32, 32, 32);
    const notifMat = new THREE.MeshPhysicalMaterial({
      color: 0x34d399, emissive: 0x10b981, emissiveIntensity: 0.65,
      metalness: 0.25, roughness: 0.08, clearcoat: 1.0, envMapIntensity: 1.6,
    });
    const notifMesh = new THREE.Mesh(notifGeo, notifMat);
    notifMesh.position.set(1.26, 0.86, 0.38);
    envGroup.add(notifMesh);

    // ---- OBJECT 2: Floating 3D Glossy Privacy Shield (Left Side) ----
    const shieldShape = new THREE.Shape();
    shieldShape.moveTo(0, 0.68);
    shieldShape.lineTo(0.54, 0.46);
    shieldShape.lineTo(0.48, -0.10);
    shieldShape.quadraticCurveTo(0.42, -0.52, 0, -0.72);
    shieldShape.quadraticCurveTo(-0.42, -0.52, -0.48, -0.10);
    shieldShape.lineTo(-0.54, 0.46);
    shieldShape.closePath();
    const shieldGeo = new THREE.ExtrudeGeometry(shieldShape, {
      depth: 0.16, bevelEnabled: true, bevelThickness: 0.07, bevelSize: 0.06, bevelSegments: 6,
    });
    shieldGeo.center();
    const shieldMat = new THREE.MeshPhysicalMaterial({
      color: 0x0ea5e9, emissive: 0x0369a1, emissiveIntensity: 0.35,
      metalness: 0.45, roughness: 0.10, clearcoat: 1.0, clearcoatRoughness: 0.05, envMapIntensity: 1.8,
    });
    const shieldMesh = new THREE.Mesh(shieldGeo, shieldMat);
    shieldMesh.position.set(-2.55, 0.12, -0.55);
    shieldMesh.rotation.set(0.1, 0.42, -0.08);
    heroGroup.add(shieldMesh);

    // ---- OBJECT 3: Iridescent Liquid-Glass 3D Blob Orb (Right Side — Dribbble Style!) ----
    const orbGeo = new THREE.SphereGeometry(0.68, 48, 48);
    const orbBase = new Float32Array(orbGeo.attributes.position.array);
    const orbMat = new THREE.MeshPhysicalMaterial({
      color: 0x8b5cf6,
      emissive: 0x4c1d95,
      emissiveIntensity: 0.28,
      metalness: 0.3,
      roughness: 0.06,
      clearcoat: 1.0,
      clearcoatRoughness: 0.03,
      iridescence: 1.0,
      iridescenceIOR: 1.45,
      iridescenceThicknessRange: [120, 520],
      envMapIntensity: 2.0,
    });
    const orbMesh = new THREE.Mesh(orbGeo, orbMat);
    orbMesh.position.set(2.55, -0.05, -0.65);
    heroGroup.add(orbMesh);

    // Interactive Drag-to-Rotate + Smooth Spring Return
    let dragging = false, lastX = 0, lastY = 0;
    let targetRotY = 0, targetRotX = 0.08, curRotY = 0, curRotX = 0.08;
    let bounceAmt = 0;

    pulse3DMail = () => { bounceAmt = 1.0; };

    wrap.addEventListener("pointerdown", e => {
      dragging = true; lastX = e.clientX; lastY = e.clientY;
    }, { passive: true });
    window.addEventListener("pointermove", e => {
      if (!dragging) return;
      targetRotY += (e.clientX - lastX) * 0.012;
      targetRotX = Math.max(-0.55, Math.min(0.55, targetRotX + (e.clientY - lastY) * 0.009));
      lastX = e.clientX; lastY = e.clientY;
    }, { passive: true });
    window.addEventListener("pointerup", () => { dragging = false; }, { passive: true });

    function resize() {
      const w = wrap.clientWidth || 360, h = wrap.clientHeight || 220;
      camera.aspect = w / h;
      camera.updateProjectionMatrix();
      renderer.setSize(w, h, false);
      const compact = w < 520;
      heroGroup.scale.setScalar(compact ? 0.78 : 0.96);
      shieldMesh.position.x = compact ? -2.05 : -2.65;
      orbMesh.position.x = compact ? 2.05 : 2.65;
    }
    window.addEventListener("resize", resize, { passive: true });
    resize();

    const clock = new THREE.Clock();
    function animate() {
      requestAnimationFrame(animate);
      if (document.hidden) return;
      const t = clock.getElapsedTime();

      if (!dragging) {
        // Gentle spring back toward showcase angle
        targetRotY += (Math.sin(t * 0.55) * 0.24 - targetRotY) * 0.03;
        targetRotX += (0.08 + Math.cos(t * 0.45) * 0.06 - targetRotX) * 0.03;
      }
      curRotY += (targetRotY - curRotY) * 0.1;
      curRotX += (targetRotX - curRotX) * 0.1;

      // New-mail celebratory 3D bounce
      if (bounceAmt > 0.005) bounceAmt *= 0.92; else bounceAmt = 0;
      const popScale = 1 + Math.sin(bounceAmt * Math.PI) * 0.14;

      envGroup.rotation.y = curRotY;
      envGroup.rotation.x = curRotX;
      envGroup.position.y = Math.sin(t * 1.4) * 0.11 + bounceAmt * 0.25;
      envGroup.scale.setScalar(popScale);

      notifMesh.position.y = 0.86 + Math.sin(t * 2.4) * 0.07;
      notifMesh.scale.setScalar(1 + Math.sin(t * 2.8) * 0.06 + bounceAmt * 0.25);

      shieldMesh.position.y = 0.12 + Math.sin(t * 1.2 + 1.2) * 0.15;
      shieldMesh.rotation.y = 0.42 + Math.sin(t * 0.9) * 0.22;

      // Smooth organic liquid morph on the iridescent glass orb
      const pos = orbGeo.attributes.position;
      for (let i = 0; i < pos.count; i++) {
        const bx = orbBase[i * 3], by = orbBase[i * 3 + 1], bz = orbBase[i * 3 + 2];
        const disp = 1 + 0.09 * Math.sin(bx * 3.1 + t * 1.4) * Math.cos(by * 3.1 + t * 1.1) * Math.sin(bz * 2.7 + t * 0.9);
        pos.setXYZ(i, bx * disp, by * disp, bz * disp);
      }
      pos.needsUpdate = true;
      orbGeo.computeVertexNormals();
      orbMesh.position.y = -0.05 + Math.cos(t * 1.15) * 0.14;
      orbMesh.rotation.y = t * 0.35;

      renderer.render(scene, camera);
    }
    animate();
  }
  boot();
})();

/* ====== App State & Zero-Blink Inbox Engine ====== */
const GOOGLE_CLIENT_ID = "__GOOGLE_CLIENT_ID__";
let S = {
  user: null,
  activeAlias: "",
  mode: "single",
  messages: [],
  byUid: {},
  renderedUids: [],
  lastScopeKey: "",
  timer: null,
  inFlight: false,
};

function esc(s) {
  return String(s || "").replace(/[&<>"']/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
}
function toast(msg, err = false) {
  const t = document.getElementById("toast");
  t.textContent = msg;
  t.className = "toast show" + (err ? " err" : "");
  clearTimeout(t._id);
  t._id = setTimeout(() => t.className = "toast", 2200);
}
async function copyStr(txt, label = "Copied!") {
  try { await navigator.clipboard.writeText(txt); } catch {
    const a = document.createElement("textarea"); a.value = txt;
    document.body.appendChild(a); a.select(); document.execCommand("copy"); a.remove();
  }
  toast(label);
}
function showView(id) {
  ["loginView", "pendingView", "appView"].forEach(v =>
    document.getElementById(v).classList.toggle("hidden", v !== id)
  );
}

function initGoogleButton() {
  if (!GOOGLE_CLIENT_ID) {
    document.getElementById("loginErr").textContent = "GOOGLE_CLIENT_ID env variable Hostless me set karo.";
    return;
  }
  const tryRender = () => {
    if (!window.google || !google.accounts || !google.accounts.id) return setTimeout(tryRender, 200);
    google.accounts.id.initialize({
      client_id: GOOGLE_CLIENT_ID,
      callback: handleGoogleCredential,
      use_fedcm_for_prompt: true,
      use_fedcm_for_button: true,
    });
    google.accounts.id.renderButton(document.getElementById("googleBtn"), {
      theme: "filled_black", size: "large", shape: "pill", width: 290, text: "continue_with",
    });
  };
  tryRender();
}

async function handleGoogleCredential(resp) {
  const errEl = document.getElementById("loginErr");
  errEl.style.color = "#6ee7b7";
  errEl.textContent = "Signing in...";
  try {
    if (!resp || !resp.credential) {
      errEl.style.color = "#fca5a5";
      errEl.textContent = "Google credential missing. Please retry.";
      return;
    }
    const res = await fetch("/api/auth/google", {
      method: "POST",
      credentials: "include",
      headers: {"Content-Type": "application/json"},
      body: JSON.stringify({ credential: resp.credential }),
    });
    const text = await res.text();
    let data = {};
    try { data = JSON.parse(text); } catch { data = { ok: false, error: "Server error (" + res.status + ")" }; }
    if (!data.ok) {
      errEl.style.color = "#fca5a5";
      errEl.textContent = data.error || "Login failed";
      return;
    }
    errEl.textContent = "";
    await checkMe();
  } catch (e) {
    errEl.style.color = "#fca5a5";
    errEl.textContent = "Login error: " + (e && e.message ? e.message : e);
  }
}

async function checkMe() {
  const res = await fetch("/api/me", { credentials: "include", cache: "no-store" });
  const data = await res.json();
  if (!data.authenticated) {
    S.user = null;
    document.getElementById("adminNavBtn").classList.remove("show");
    document.getElementById("userPill").classList.remove("show");
    showView("loginView");
    initGoogleButton();
    return;
  }
  S.user = data.user;
  document.getElementById("userPill").classList.add("show");
  document.getElementById("userNameLbl").textContent = S.user.name.split(" ")[0];
  document.getElementById("userAvWrap").innerHTML = S.user.picture
    ? `<img src="${esc(S.user.picture)}" alt="" />`
    : `<span class="av-fallback">${esc(S.user.email[0].toUpperCase())}</span>`;
  document.getElementById("adminNavBtn").classList.toggle("show", !!S.user.is_admin);

  if (!S.user.enabled) {
    document.getElementById("pendingEmail").textContent = S.user.email;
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
}

function updateQuotaUI() {
  const b = document.getElementById("quotaBadge");
  if (S.user.is_admin || S.user.daily_limit === 0) {
    b.textContent = "Unlimited • Active";
  } else {
    const left = Math.max(0, S.user.daily_limit - S.user.used_today);
    b.textContent = `${left} / ${S.user.daily_limit} left today`;
  }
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

function pickAlias(a) {
  S.activeAlias = a;
  S.lastScopeKey = "";
  renderAliasUI();
  fetchInbox(true);
}

function copyActive() {
  if (!S.activeAlias) return;
  copyStr(S.activeAlias, "Email Copied!");
  pulse3DMail();
  const st = document.getElementById("emailStage");
  const lb = document.getElementById("copyLbl");
  st.classList.add("flash"); lb.textContent = "Copied ✓";
  setTimeout(() => { st.classList.remove("flash"); lb.textContent = "Copy"; }, 1300);
}

function toggleCustom() {
  const bar = document.getElementById("customBar");
  bar.classList.toggle("open");
  if (bar.classList.contains("open")) document.getElementById("customPrefix").focus();
}

async function createAlias(isCustom, btn) {
  if (btn) { const i = btn.querySelector(".ico"); if (i) { i.classList.remove("spin"); void i.offsetWidth; i.classList.add("spin"); } }
  const prefix = isCustom ? document.getElementById("customPrefix").value.trim() : "";
  if (isCustom && !prefix) return toast("Koi naam toh likho!", true);
  const res = await fetch("/api/alias", {
    method: "POST",
    credentials: "include",
    headers: {"Content-Type": "application/json"},
    body: JSON.stringify({ prefix }),
  });
  const data = await res.json();
  if (!data.ok) return toast(data.error || "Failed", true);
  S.user = data.user;
  S.activeAlias = data.alias;
  S.lastScopeKey = "";
  pulse3DMail();
  if (isCustom) {
    document.getElementById("customPrefix").value = "";
    document.getElementById("customBar").classList.remove("open");
  }
  updateQuotaUI();
  renderAliasUI();
  toast("New Temp Mail Ready!");
  fetchInbox(true);
}

function setMode(m) {
  S.mode = m;
  S.lastScopeKey = "";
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
      <div class="empty-pill"><span class="live-dot"></span> Listening on __DOMAIN__</div>
      <h3>Waiting for incoming emails...</h3>
      <p>${S.mode === "single"
        ? `<strong>${esc(S.activeAlias)}</strong> pe OTP ya email aate hi bina blink hue smoothly aa jaayega.`
        : "Aapke banaye hue kisi bhi temp email pe mail aate hi yahan smoothly aa jaayega."}</p>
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
    S.messages = msgs;
    S.byUid = {};
    msgs.forEach(m => { S.byUid[m.uid] = m; });

    const newUids = msgs.map(m => m.uid);
    const scopeChanged = (scopeKey !== S.lastScopeKey);

    if (!msgs.length) {
      if (scopeChanged || S.renderedUids.length > 0 || !body.querySelector(".empty")) {
        body.innerHTML = renderEmpty();
      }
      S.renderedUids = [];
      S.lastScopeKey = scopeKey;
      return;
    }

    if (scopeChanged || S.renderedUids.length === 0) {
      body.innerHTML = msgs.map(m => buildMailRowHtml(m, false)).join("");
      S.renderedUids = newUids;
      S.lastScopeKey = scopeKey;
      return;
    }

    const existingSet = new Set(S.renderedUids);
    const arrived = msgs.filter(m => !existingSet.has(m.uid));
    if (arrived.length > 0) {
      body.insertAdjacentHTML("afterbegin", arrived.map(m => buildMailRowHtml(m, true)).join(""));
      pulse3DMail();
      toast(arrived[0].otp ? `New OTP: ${arrived[0].otp}` : "New Email Arrived!");
    }

    msgs.forEach(m => {
      const tEl = body.querySelector(`[data-time-uid="${CSS.escape(m.uid)}"]`);
      if (tEl && tEl.textContent !== m.time_label) tEl.textContent = m.time_label;
    });

    S.renderedUids = newUids;
    S.lastScopeKey = scopeKey;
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
  document.getElementById("rFrame").srcdoc = m.html_body || `<pre style="font-family:sans-serif;white-space:pre-wrap;padding:12px;">${esc(m.plain_text)}</pre>`;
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
async function openAdmin() {
  document.getElementById("adminModal").classList.add("open");
  await loadAdminData();
}
async function loadAdminData() {
  const res = await fetch("/api/admin/users", { credentials: "include", cache: "no-store" });
  const data = await res.json();
  if (!data.ok) return toast(data.error || "Unauthorized", true);
  const st = data.sync || {};
  document.getElementById("adminStats").innerHTML = `
    <div class="stat-pill">IMAP: <strong style="color:${st.connected ? '#6ee7b7' : '#fca5a5'}">${st.connected ? 'Live (2s Sync)' : (st.last_error || 'Not Connected')}</strong></div>
    <div class="stat-pill">Cached Mails: <strong>${st.cached_count || 0}</strong></div>
    <div class="stat-pill">Users: <strong>${data.users.length}</strong></div>
    <button class="btn-sm" onclick="forceSync()">↻ Sync Now</button>`;

  document.getElementById("adminUsersList").innerHTML = data.users.map(u => {
    const safeId = btoa(u.email).replace(/=/g, "");
    const limText = u.daily_limit === 0 ? "Unlimited" : `${u.daily_limit}/day`;
    return `
      <div class="u-card">
        <div class="u-info">
          <div class="u-email">${esc(u.email)} ${u.is_admin ? '<span style="color:#c4b5fd;font-size:11px;">(ADMIN)</span>' : ''}</div>
          <div class="u-meta">Today: <strong>${u.used_today}</strong> / ${limText} • Total aliases: ${u.total_aliases}</div>
        </div>
        ${u.is_admin ? '' : `
        <div class="u-ctrl">
          <input id="lim_${safeId}" class="limit-in" type="number" min="0" value="${u.daily_limit}" title="0 = Unlimited" />
          <button class="btn-save-u" onclick="adminSaveUser('${esc(u.email)}', ${u.enabled ? 'true' : 'false'}, '${safeId}')">Save Limit</button>
          <button class="btn-toggle ${u.enabled ? 'on' : 'off'}" onclick="adminSaveUser('${esc(u.email)}', ${u.enabled ? 'false' : 'true'}, '${safeId}')">${u.enabled ? 'Enabled ✓' : 'Disabled ✕'}</button>
        </div>`}
      </div>`;
  }).join("");
}

async function adminAddUser() {
  const email = document.getElementById("newEmail").value.trim().toLowerCase();
  const limit = parseInt(document.getElementById("newLimit").value || "5", 10);
  if (!email || !email.includes("@")) return toast("Valid Gmail daalo!", true);
  const res = await fetch("/api/admin/users", {
    method: "POST",
    credentials: "include",
    headers: {"Content-Type": "application/json"},
    body: JSON.stringify({ email, enabled: true, daily_limit: isNaN(limit) ? 5 : Math.max(0, limit) }),
  });
  const data = await res.json();
  if (!data.ok) return toast(data.error || "Failed", true);
  document.getElementById("newEmail").value = "";
  toast(`${email} enabled!`);
  loadAdminData();
}

async function adminSaveUser(email, enabled, safeId) {
  const limEl = document.getElementById("lim_" + safeId);
  const limit = parseInt(limEl ? limEl.value : "5", 10);
  const res = await fetch("/api/admin/users", {
    method: "POST",
    credentials: "include",
    headers: {"Content-Type": "application/json"},
    body: JSON.stringify({ email, enabled, daily_limit: isNaN(limit) ? 5 : Math.max(0, limit) }),
  });
  const data = await res.json();
  if (!data.ok) return toast(data.error || "Update failed", true);
  toast("Permission updated!");
  loadAdminData();
}

async function forceSync() {
  await fetch("/api/admin/sync", { method: "POST", credentials: "include" });
  toast("Instant IMAP Sync triggered!");
  setTimeout(loadAdminData, 800);
}

function logoutConfirm() { if (confirm(`Sign out ${S.user.email}?`)) logout(); }
async function logout() {
  await fetch("/api/auth/logout", { method: "POST", credentials: "include" });
  location.reload();
}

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

    def do_GET(self):
        parsed = urlparse(self.path)
        path = parsed.path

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
