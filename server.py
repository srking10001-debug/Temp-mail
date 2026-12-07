#!/usr/bin/env python3
"""
SR King Temp Mail (Hostless.cloud + Cloudflare Catch-All Edition)
- Zero external Python dependencies (Python 3.11 stdlib only)
- Sub-20ms API latency via background incremental IMAP sync + RAM cache + SQLite WAL
- Continue with Google (Google Identity Services JWT verification + HMAC-SHA256 HttpOnly cookies)
- Stealth Admin Panel (visible ONLY to ADMIN_EMAIL — zero /admin URL)
- Per-user whitelist, editable daily quota (IST reset), and strict inbox isolation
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
IMAP_POLL_SECONDS = max(3, int(os.environ.get("IMAP_POLL_SECONDS", "5")))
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
IMAP_TIMEOUT = 12
INITIAL_SCAN_LIMIT = 50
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

# Global thread-safe RAM cache for <10ms inbox reads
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
# SQLite Storage (WAL mode for concurrent fast reads)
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
        # Ensure Admin user always exists and is enabled with unlimited (0) quota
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
        max_uid = 0
        for r in rows:
            m = dict(r)
            uid_str = m["uid"]
            if uid_str.isdigit():
                max_uid = max(max_uid, int(uid_str))
            MESSAGES_BY_UID[uid_str] = m
            UIDS_BY_RECIPIENT.setdefault(m["recipient"], []).append(uid_str)
        SYNC_STATE["last_uid"] = max_uid
        SYNC_STATE["cached_count"] = len(MESSAGES_BY_UID)


# ============================================================
# Session Signing (HMAC-SHA256 — 0.05ms verify, zero network)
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
    req = urllib.request.Request(url, headers={"User-Agent": "SRKingTempMail/1.0"})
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
# Background Incremental IMAP Sync Worker (Zero User Latency)
# ============================================================
def sync_imap_once() -> None:
    if not GMAIL_USER or not GMAIL_APP_PASSWORD:
        SYNC_STATE["configured"] = False
        SYNC_STATE["connected"] = False
        SYNC_STATE["last_error"] = "GMAIL_USER / GMAIL_APP_PASSWORD not set"
        return

    SYNC_STATE["configured"] = True
    old_timeout = socket.getdefaulttimeout()
    socket.setdefaulttimeout(IMAP_TIMEOUT)
    conn = None
    try:
        conn = imaplib.IMAP4_SSL(IMAP_HOST, IMAP_PORT)
        conn.login(GMAIL_USER, GMAIL_APP_PASSWORD)
        folder_uids = SYNC_STATE.setdefault("last_uid_by_folder", {})
        now = int(time.time())

        # Scan BOTH INBOX and Gmail Spam folder so forwarded OTPs are NEVER missed!
        for folder_name, uid_prefix in (("INBOX", "in"), ('"[Gmail]/Spam"', "sp")):
            sel_typ, _ = conn.select(folder_name, readonly=True)
            if sel_typ != "OK":
                continue

            last_uid = int(folder_uids.get(uid_prefix, 0))
            if last_uid > 0:
                typ, data = conn.uid("search", None, f"UID {last_uid + 1}:*")
            else:
                typ, data = conn.uid("search", None, "ALL")

            if typ != "OK" or not data or not data[0]:
                continue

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
                # Strictly ignore excluded permanent addresses like support@srkings.in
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

        conn.logout()
        SYNC_STATE["last_uid"] = int(folder_uids.get("in", 0))
        SYNC_STATE["connected"] = True
        SYNC_STATE["last_sync_ts"] = int(time.time())
        SYNC_STATE["last_error"] = ""
    except Exception as e:
        SYNC_STATE["connected"] = False
        SYNC_STATE["last_error"] = str(e)[:180]
    finally:
        socket.setdefaulttimeout(old_timeout)
        if conn is not None:
            try:
                conn.shutdown()
            except Exception:
                pass


def imap_worker_loop() -> None:
    while True:
        sync_imap_once()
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
            # Retry with fresh random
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
# Modern, 60fps Animated Temp Mail + Gmail + Stealth Admin UI
# ============================================================
HTML_PAGE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8" />
<meta name="viewport" content="width=device-width, initial-scale=1.0, maximum-scale=1.0" />
<title>SR King Temp Mail • __DOMAIN__</title>
<script src="https://accounts.google.com/gsi/client" async defer></script>
<style>
  :root {
    --bg: #060913;
    --card: rgba(15, 23, 42, 0.78);
    --solid: #0f172a;
    --border: rgba(148, 163, 184, 0.14);
    --glow: rgba(16, 185, 129, 0.45);
    --text: #f8fafc;
    --muted: #94a3b8;
    --accent: #10b981;
    --cyan: #06b6d4;
    --purple: #8b5cf6;
    --danger: #ef4444;
    --warn: #f59e0b;
  }
  * { box-sizing: border-box; margin: 0; padding: 0; -webkit-tap-highlight-color: transparent; }
  body {
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Inter, sans-serif;
    background: var(--bg); color: var(--text); min-height: 100vh;
    overflow-x: hidden; line-height: 1.45;
  }
  .aura {
    position: fixed; inset: 0; pointer-events: none; z-index: 0;
    background:
      radial-gradient(560px circle at 10% 8%, rgba(16, 185, 129, 0.14), transparent 55%),
      radial-gradient(500px circle at 92% 14%, rgba(6, 182, 212, 0.12), transparent 55%),
      radial-gradient(600px circle at 50% 95%, rgba(139, 92, 246, 0.08), transparent 60%);
    will-change: transform;
    animation: auraDrift 14s ease-in-out infinite alternate;
  }
  @keyframes auraDrift {
    from { transform: translate3d(0, 0, 0) scale(1); }
    to { transform: translate3d(0, -10px, 0) scale(1.04); }
  }
  .wrap { position: relative; z-index: 1; max-width: 860px; margin: 0 auto; padding: 16px 14px 56px; }

  /* Header */
  .topbar { display: flex; align-items: center; justify-content: space-between; gap: 10px; margin-bottom: 18px; }
  .brand { display: flex; align-items: center; gap: 10px; }
  .logo {
    width: 40px; height: 40px; border-radius: 12px;
    background: linear-gradient(135deg, var(--accent), var(--cyan));
    display: grid; place-items: center; font-weight: 900; font-size: 16px; color: #03150f;
    box-shadow: 0 8px 24px rgba(16, 185, 129, 0.35);
  }
  .b-title { font-size: 16.5px; font-weight: 800; letter-spacing: -0.02em; }
  .b-sub { font-size: 11.5px; color: var(--muted); }
  .nav-right { display: flex; align-items: center; gap: 8px; }

  .btn-admin {
    display: none; align-items: center; gap: 6px;
    background: linear-gradient(135deg, rgba(139, 92, 246, 0.25), rgba(6, 182, 212, 0.22));
    border: 1px solid rgba(139, 92, 246, 0.55); color: #e9d5ff;
    padding: 7px 13px; border-radius: 999px; font-size: 12.5px; font-weight: 800;
    cursor: pointer; transition: transform 0.15s, box-shadow 0.2s;
  }
  .btn-admin.show { display: inline-flex; }
  .btn-admin:hover { transform: translateY(-1px); box-shadow: 0 6px 20px rgba(139, 92, 246, 0.35); }

  .user-pill {
    display: none; align-items: center; gap: 7px;
    background: rgba(15, 23, 42, 0.85); border: 1px solid var(--border);
    padding: 5px 11px 5px 6px; border-radius: 999px; font-size: 12px; font-weight: 600;
    cursor: pointer;
  }
  .user-pill.show { display: inline-flex; }
  .user-pill img { width: 24px; height: 24px; border-radius: 50%; object-fit: cover; }
  .user-pill .av-fallback {
    width: 24px; height: 24px; border-radius: 50%; background: var(--accent); color: #03150f;
    display: grid; place-items: center; font-weight: 800; font-size: 11px;
  }

  /* Login & Pending Cards */
  .center-card {
    max-width: 440px; margin: 54px auto 0; text-align: center;
    background: var(--card); backdrop-filter: blur(18px);
    border: 1px solid var(--border); border-radius: 24px; padding: 32px 24px;
    box-shadow: 0 24px 60px rgba(0, 0, 0, 0.5);
    animation: popUp 0.28s cubic-bezier(0.16, 1, 0.3, 1);
  }
  @keyframes popUp { from { opacity: 0; transform: translate3d(0, 14px, 0); } to { opacity: 1; transform: translate3d(0, 0, 0); } }
  .center-card h1 { font-size: 22px; font-weight: 900; margin-bottom: 8px; letter-spacing: -0.02em; }
  .center-card p { font-size: 13.5px; color: var(--muted); margin-bottom: 22px; }
  .g-btn-wrap { display: flex; justify-content: center; min-height: 44px; }
  .badge-lock {
    display: inline-flex; align-items: center; gap: 6px;
    background: rgba(245, 158, 11, 0.14); border: 1px solid rgba(245, 158, 11, 0.45);
    color: #fde68a; padding: 6px 13px; border-radius: 999px; font-size: 12px; font-weight: 700;
    margin-bottom: 14px;
  }

  /* Main App */
  .hidden { display: none !important; }
  .hero {
    background: var(--card); backdrop-filter: blur(18px);
    border: 1px solid var(--border); border-radius: 22px; padding: 20px 18px;
    box-shadow: 0 20px 50px rgba(0, 0, 0, 0.45); margin-bottom: 16px; position: relative; overflow: hidden;
  }
  .hero::before {
    content: ""; position: absolute; top: 0; left: 0; right: 0; height: 2px;
    background: linear-gradient(90deg, transparent, var(--accent), var(--cyan), transparent);
  }
  .hero-top {
    display: flex; align-items: center; justify-content: space-between; gap: 8px;
    font-size: 11.5px; font-weight: 700; color: var(--muted); text-transform: uppercase;
    letter-spacing: 0.07em; margin-bottom: 10px;
  }
  .quota-pill {
    text-transform: none; letter-spacing: 0;
    background: rgba(16, 185, 129, 0.14); border: 1px solid rgba(16, 185, 129, 0.35);
    color: #6ee7b7; padding: 3px 10px; border-radius: 999px; font-size: 11.5px; font-weight: 700;
  }
  .email-stage {
    display: flex; align-items: center; gap: 10px;
    background: rgba(2, 6, 23, 0.78); border: 1px solid rgba(16, 185, 129, 0.32);
    border-radius: 15px; padding: 12px 14px; transition: border-color 0.2s, box-shadow 0.2s;
  }
  .email-stage.flash { border-color: var(--accent); box-shadow: 0 0 0 3px rgba(16, 185, 129, 0.18); }
  .email-text {
    flex: 1; font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
    font-size: clamp(14px, 3.8vw, 19px); font-weight: 800; color: #ecfdf5;
    word-break: break-all; transition: opacity 0.16s, transform 0.16s;
  }
  .email-text.swap { opacity: 0; transform: translate3d(0, -5px, 0); }

  .btn-copy {
    flex-shrink: 0; background: linear-gradient(135deg, var(--accent), #059669);
    color: #031912; border: none; border-radius: 11px; padding: 10px 15px;
    font-size: 13.5px; font-weight: 800; cursor: pointer;
    box-shadow: 0 6px 18px rgba(16, 185, 129, 0.32); transition: transform 0.12s;
  }
  .btn-copy:active { transform: scale(0.95); }

  .actions { display: grid; grid-template-columns: repeat(2, 1fr); gap: 8px; margin-top: 12px; }
  .btn-sec {
    display: inline-flex; align-items: center; justify-content: center; gap: 6px;
    background: rgba(30, 41, 59, 0.72); color: var(--text);
    border: 1px solid var(--border); border-radius: 12px; padding: 10px;
    font-size: 13px; font-weight: 700; cursor: pointer; transition: transform 0.12s, background 0.18s;
  }
  .btn-sec:hover { background: rgba(51, 65, 85, 0.85); }
  .btn-sec:active { transform: scale(0.96); }
  .spin { animation: spinOnce 0.5s cubic-bezier(0.22, 1, 0.36, 1); }
  @keyframes spinOnce { from { transform: rotate(0deg); } to { transform: rotate(360deg); } }

  .custom-bar { display: none; margin-top: 12px; gap: 8px; align-items: center; }
  .custom-bar.open { display: flex; animation: popUp 0.18s ease; }
  .custom-in {
    flex: 1; display: flex; align-items: center;
    background: rgba(2, 6, 23, 0.85); border: 1px solid var(--border);
    border-radius: 12px; padding: 0 12px;
  }
  .custom-in input {
    width: 100%; background: transparent; border: none; outline: none;
    color: var(--text); font-size: 14px; padding: 10px 4px; font-family: monospace;
  }
  .custom-dom { color: var(--accent); font-family: monospace; font-size: 13.5px; font-weight: 800; }

  .chips { display: flex; gap: 7px; margin-top: 12px; overflow-x: auto; scrollbar-width: none; }
  .chips::-webkit-scrollbar { display: none; }
  .chip {
    flex-shrink: 0; font-size: 12px; font-family: monospace; padding: 5px 11px;
    border-radius: 999px; background: rgba(15, 23, 42, 0.82); color: var(--muted);
    border: 1px solid var(--border); cursor: pointer; transition: all 0.16s;
  }
  .chip.active { background: rgba(16, 185, 129, 0.16); color: #6ee7b7; border-color: rgba(16, 185, 129, 0.5); font-weight: 700; }

  /* Inbox */
  .inbox-card {
    background: var(--card); backdrop-filter: blur(18px);
    border: 1px solid var(--border); border-radius: 22px; overflow: hidden;
    box-shadow: 0 20px 50px rgba(0, 0, 0, 0.4);
  }
  .inbox-head {
    display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between;
    gap: 10px; padding: 13px 16px; border-bottom: 1px solid var(--border);
    background: rgba(15, 23, 42, 0.6);
  }
  .tabs { display: inline-flex; background: rgba(2, 6, 23, 0.72); border-radius: 10px; padding: 3px; border: 1px solid var(--border); }
  .tab {
    border: none; background: transparent; color: var(--muted); padding: 6px 12px;
    border-radius: 8px; font-size: 12px; font-weight: 700; cursor: pointer;
  }
  .tab.active { background: rgba(16, 185, 129, 0.2); color: #6ee7b7; }
  .ref-ctrl { display: flex; align-items: center; gap: 8px; font-size: 11.5px; color: var(--muted); }
  .latency-tag {
    font-family: monospace; font-size: 11px; color: #6ee7b7;
    background: rgba(16, 185, 129, 0.12); padding: 3px 8px; border-radius: 6px;
  }
  .btn-sm {
    background: rgba(30, 41, 59, 0.8); border: 1px solid var(--border); color: var(--text);
    border-radius: 9px; padding: 6px 10px; font-size: 12px; font-weight: 700; cursor: pointer;
  }

  /* Radar Empty State */
  .empty { padding: 44px 20px; text-align: center; }
  .radar { position: relative; width: 72px; height: 72px; margin: 0 auto 14px; display: grid; place-items: center; }
  .r-ring {
    position: absolute; inset: 0; border-radius: 50%; border: 2px solid rgba(16, 185, 129, 0.55);
    will-change: transform, opacity; animation: rPulse 2.2s cubic-bezier(0.16, 1, 0.3, 1) infinite;
  }
  .r-ring:nth-child(2) { animation-delay: 0.75s; }
  .r-ring:nth-child(3) { animation-delay: 1.5s; }
  @keyframes rPulse { 0% { transform: scale(0.35); opacity: 0.9; } 100% { transform: scale(1.35); opacity: 0; } }
  .r-core {
    width: 34px; height: 34px; border-radius: 50%;
    background: linear-gradient(135deg, var(--accent), var(--cyan));
    display: grid; place-items: center; color: #03150f; font-weight: 900; font-size: 16px;
    box-shadow: 0 0 24px rgba(16, 185, 129, 0.5);
  }
  .empty h3 { font-size: 15.5px; font-weight: 800; margin-bottom: 4px; }
  .empty p { font-size: 12.5px; color: var(--muted); max-width: 360px; margin: 0 auto; }

  /* Mail Rows */
  .mail-row {
    display: flex; align-items: flex-start; gap: 12px; padding: 14px 16px;
    border-bottom: 1px solid var(--border); cursor: pointer; transition: background 0.15s;
    animation: popUp 0.22s ease both;
  }
  .mail-row:last-child { border-bottom: none; }
  .mail-row:hover { background: rgba(30, 41, 59, 0.52); }
  .av {
    flex-shrink: 0; width: 40px; height: 40px; border-radius: 12px;
    background: linear-gradient(135deg, rgba(16, 185, 129, 0.25), rgba(6, 182, 212, 0.25));
    border: 1px solid rgba(16, 185, 129, 0.35); display: grid; place-items: center;
    font-weight: 800; font-size: 15px; color: #6ee7b7;
  }
  .m-main { flex: 1; min-width: 0; }
  .m-top { display: flex; justify-content: space-between; gap: 8px; }
  .m-from { font-size: 13.5px; font-weight: 800; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  .m-time { font-size: 11px; color: var(--muted); white-space: nowrap; }
  .m-subj { font-size: 13px; font-weight: 600; color: #e2e8f0; margin-top: 2px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  .m-snip { font-size: 12px; color: var(--muted); margin-top: 2px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  .m-tags { display: flex; flex-wrap: wrap; gap: 6px; margin-top: 7px; }
  .otp-btn {
    background: rgba(16, 185, 129, 0.18); border: 1px solid rgba(16, 185, 129, 0.55);
    color: #6ee7b7; font-family: monospace; font-size: 12px; font-weight: 800;
    padding: 3px 10px; border-radius: 8px; cursor: pointer;
  }
  .to-tag { font-size: 11px; font-family: monospace; color: var(--muted); background: rgba(2, 6, 23, 0.7); padding: 2px 8px; border-radius: 6px; border: 1px solid var(--border); }

  /* Modals */
  .backdrop {
    position: fixed; inset: 0; z-index: 50; background: rgba(2, 6, 23, 0.8);
    backdrop-filter: blur(8px); display: none; align-items: center; justify-content: center; padding: 12px;
  }
  .backdrop.open { display: flex; }
  .modal {
    width: 100%; max-width: 720px; max-height: 90vh; background: var(--solid);
    border: 1px solid var(--border); border-radius: 22px; overflow: hidden;
    display: flex; flex-direction: column; box-shadow: 0 25px 70px rgba(0, 0, 0, 0.75);
    animation: popUp 0.2s cubic-bezier(0.16, 1, 0.3, 1);
  }
  .m-head {
    display: flex; align-items: center; justify-content: space-between; gap: 10px;
    padding: 14px 18px; border-bottom: 1px solid var(--border); background: rgba(15, 23, 42, 0.9);
  }
  .m-head h2 { font-size: 15.5px; font-weight: 800; }
  .m-body { padding: 16px 18px; overflow-y: auto; flex: 1; }
  .btn-x { background: rgba(30, 41, 59, 0.9); color: var(--text); border: 1px solid var(--border); width: 32px; height: 32px; border-radius: 10px; cursor: pointer; }

  /* Admin Panel Styles */
  .add-user-row {
    display: grid; grid-template-columns: 1fr 110px auto; gap: 8px; margin-bottom: 16px;
  }
  @media (max-width: 540px) { .add-user-row { grid-template-columns: 1fr 1fr; } .add-user-row button { grid-column: span 2; } }
  .in-dark {
    background: #060913; color: var(--text); border: 1px solid var(--border);
    border-radius: 11px; padding: 10px 12px; font-size: 13.5px; outline: none; width: 100%;
  }
  .in-dark:focus { border-color: var(--accent); }
  .admin-stats {
    display: flex; flex-wrap: wrap; gap: 8px; margin-bottom: 14px; font-size: 12px;
  }
  .stat-pill {
    background: rgba(2, 6, 23, 0.75); border: 1px solid var(--border);
    padding: 6px 11px; border-radius: 10px; color: var(--muted);
  }
  .stat-pill strong { color: var(--text); }
  .u-card {
    display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 10px;
    background: rgba(2, 6, 23, 0.65); border: 1px solid var(--border);
    border-radius: 14px; padding: 12px 14px; margin-bottom: 10px;
  }
  .u-info { min-width: 180px; flex: 1; }
  .u-email { font-size: 13.5px; font-weight: 800; word-break: break-all; }
  .u-meta { font-size: 11.5px; color: var(--muted); margin-top: 2px; }
  .u-ctrl { display: flex; align-items: center; gap: 7px; flex-wrap: wrap; }
  .limit-in {
    width: 72px; background: #0f172a; color: var(--text); border: 1px solid var(--border);
    border-radius: 9px; padding: 6px 8px; font-size: 12.5px; font-weight: 700; text-align: center;
  }
  .btn-toggle {
    border: none; border-radius: 9px; padding: 7px 11px; font-size: 12px; font-weight: 800; cursor: pointer;
  }
  .btn-toggle.on { background: rgba(16, 185, 129, 0.2); color: #6ee7b7; border: 1px solid rgba(16, 185, 129, 0.5); }
  .btn-toggle.off { background: rgba(239, 68, 68, 0.16); color: #fca5a5; border: 1px solid rgba(239, 68, 68, 0.45); }
  .btn-save-u {
    background: rgba(6, 182, 212, 0.2); color: #67e8f9; border: 1px solid rgba(6, 182, 212, 0.5);
    border-radius: 9px; padding: 7px 11px; font-size: 12px; font-weight: 800; cursor: pointer;
  }

  .reader-frame { width: 100%; height: 420px; border: 1px solid var(--border); border-radius: 14px; background: #fff; }
  .reader-plain {
    white-space: pre-wrap; word-break: break-word; font-family: monospace; font-size: 12.5px;
    background: #060913; border: 1px solid var(--border); border-radius: 14px; padding: 14px; max-height: 420px; overflow-y: auto;
  }
  .toast {
    position: fixed; bottom: 20px; left: 50%; transform: translate3d(-50%, 16px, 0);
    background: var(--accent); color: #03150f; font-weight: 800; font-size: 13px;
    padding: 10px 18px; border-radius: 999px; z-index: 99; opacity: 0; pointer-events: none;
    transition: opacity 0.2s, transform 0.2s;
  }
  .toast.show { opacity: 1; transform: translate3d(-50%, 0, 0); }
  .toast.err { background: var(--danger); color: #fff; }
</style>
</head>
<body>
<div class="aura"></div>
<div class="wrap">
  <header class="topbar">
    <div class="brand">
      <div class="logo">SR</div>
      <div>
        <div class="b-title">SR King Temp Mail</div>
        <div class="b-sub">Ultra-Fast Private Inbox • __DOMAIN__</div>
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

  <!-- 1. Login View -->
  <section id="loginView" class="center-card hidden">
    <h1>Private Temp Mail</h1>
    <p>Instant <strong>@__DOMAIN__</strong> disposable emails aur auto-OTP inbox. Continue with Google karke apna private inbox kholo.</p>
    <div id="googleBtn" class="g-btn-wrap"></div>
    <p id="loginErr" style="color:#fca5a5;margin-top:14px;margin-bottom:0;font-size:12.5px;"></p>
  </section>

  <!-- 2. Pending Permission View -->
  <section id="pendingView" class="center-card hidden">
    <div class="badge-lock">Access Approval Required</div>
    <h1>Permission Pending</h1>
    <p>Aapka Gmail (<strong id="pendingEmail"></strong>) abhi enabled nahi hai. Admin se permission milte hi aap temp emails aur OTPs use kar paoge.</p>
    <button class="btn-copy" onclick="checkMe()">Refresh Access Status</button>
    <div style="margin-top:14px;"><button class="btn-sm" onclick="logout()">Sign Out</button></div>
  </section>

  <!-- 3. Main Temp Mail App -->
  <main id="appView" class="hidden">
    <section class="hero">
      <div class="hero-top">
        <span>Your Active Temp Email</span>
        <span class="quota-pill" id="quotaBadge">Unlimited</span>
      </div>
      <div class="email-stage" id="emailStage">
        <div class="email-text" id="activeEmail">Tap New Random →</div>
        <button class="btn-copy" onclick="copyActive()"><span id="copyLbl">Copy</span></button>
      </div>
      <div class="actions">
        <button class="btn-sec" onclick="createAlias(false, this)"><span class="ico">↻</span> New Random</button>
        <button class="btn-sec" onclick="toggleCustom()"><span>✎</span> Custom Name</button>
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
          <span class="latency-tag" id="latencyTag">-- ms</span>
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

<!-- Stealth Admin Panel Modal (Only accessible by Admin Gmail) -->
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
      <div style="font-size:11.5px;color:var(--muted);margin-bottom:14px;">Tip: Daily Limit me <strong>0</strong> daalne se <strong>Unlimited</strong> ho jaata hai. Baad me kabhi bhi limit edit ya access OFF kar sakte ho.</div>
      <div id="adminUsersList"></div>
    </div>
  </div>
</div>

<div class="toast" id="toast">Done</div>

<script>
const GOOGLE_CLIENT_ID = "__GOOGLE_CLIENT_ID__";
let S = {
  user: null,
  activeAlias: "",
  mode: "single",
  messages: [],
  timer: null,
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
  // User header pill
  const pill = document.getElementById("userPill");
  pill.classList.add("show");
  document.getElementById("userNameLbl").textContent = S.user.name.split(" ")[0];
  document.getElementById("userAvWrap").innerHTML = S.user.picture
    ? `<img src="${esc(S.user.picture)}" alt="" />`
    : `<span class="av-fallback">${esc(S.user.email[0].toUpperCase())}</span>`;

  // Stealth Admin button — ONLY shown if backend confirms is_admin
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
  if (!S.timer) S.timer = setInterval(() => { if (S.user && S.user.enabled) fetchInbox(false); }, 4000);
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
  el.classList.add("swap");
  setTimeout(() => { el.textContent = S.activeAlias || "No email yet"; el.classList.remove("swap"); }, 120);
  document.getElementById("aliasChips").innerHTML = (S.user.aliases || []).map(a =>
    `<button class="chip${a === S.activeAlias ? " active" : ""}" onclick="pickAlias('${esc(a)}')">${esc(a)}</button>`
  ).join("");
}

function pickAlias(a) {
  S.activeAlias = a;
  renderAliasUI();
  fetchInbox(true);
}

function copyActive() {
  if (!S.activeAlias) return;
  copyStr(S.activeAlias, "Email Copied!");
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
    headers: {"Content-Type": "application/json"},
    body: JSON.stringify({ prefix }),
  });
  const data = await res.json();
  if (!data.ok) return toast(data.error || "Failed", true);
  S.user = data.user;
  S.activeAlias = data.alias;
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
  document.getElementById("tabSingle").classList.toggle("active", m === "single");
  document.getElementById("tabAll").classList.toggle("active", m === "all");
  fetchInbox(true);
}

async function fetchInbox(manual) {
  const t0 = performance.now();
  const btn = document.getElementById("refBtn");
  if (manual) btn.textContent = "...";
  try {
    const q = new URLSearchParams({ mode: S.mode, alias: S.activeAlias });
    const res = await fetch("/api/inbox?" + q.toString());
    const data = await res.json();
    const ms = Math.max(1, Math.round(performance.now() - t0));
    document.getElementById("latencyTag").textContent = `${ms} ms`;
    if (data.ok) {
      S.messages = data.messages || [];
      renderInbox();
    }
  } finally {
    if (manual) btn.textContent = "Refresh";
  }
}

function renderInbox() {
  const body = document.getElementById("inboxBody");
  if (!S.messages.length) {
    body.innerHTML = `
      <div class="empty">
        <div class="radar"><div class="r-ring"></div><div class="r-ring"></div><div class="r-ring"></div><div class="r-core">✉</div></div>
        <h3>Waiting for incoming emails...</h3>
        <p>${S.mode === "single"
          ? `<strong>${esc(S.activeAlias)}</strong> pe OTP ya email aate hi yahan live dikh jaayega.`
          : "Aapke banaye hue kisi bhi temp email pe mail aate hi yahan dikh jaayega."}</p>
      </div>`;
    return;
  }
  body.innerHTML = S.messages.map((m, idx) => `
    <div class="mail-row" style="animation-delay:${Math.min(idx * 25, 180)}ms" onclick="openReader(${idx})">
      <div class="av">${esc((m.from_name || "?")[0].toUpperCase())}</div>
      <div class="m-main">
        <div class="m-top">
          <div class="m-from">${esc(m.from_name)}</div>
          <div class="m-time">${esc(m.time_label)}</div>
        </div>
        <div class="m-subj">${esc(m.subject)}</div>
        <div class="m-snip">${esc(m.snippet)}</div>
        ${(m.otp || S.mode === "all") ? `<div class="m-tags">
          ${m.otp ? `<button class="otp-btn" onclick="event.stopPropagation(); copyStr('${esc(m.otp)}', 'OTP ${esc(m.otp)} Copied!')">OTP: ${esc(m.otp)} • Copy</button>` : ""}
          ${S.mode === "all" ? `<span class="to-tag">→ ${esc(m.recipient)}</span>` : ""}
        </div>` : ""}
      </div>
    </div>`).join("");
}

function openReader(idx) {
  const m = S.messages[idx];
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
  const res = await fetch("/api/admin/users");
  const data = await res.json();
  if (!data.ok) return toast(data.error || "Unauthorized", true);
  const st = data.sync || {};
  document.getElementById("adminStats").innerHTML = `
    <div class="stat-pill">IMAP: <strong style="color:${st.connected ? '#6ee7b7' : '#fca5a5'}">${st.connected ? 'Live' : (st.last_error || 'Not Connected')}</strong></div>
    <div class="stat-pill">Cached Mails: <strong>${st.cached_count || 0}</strong></div>
    <div class="stat-pill">Users: <strong>${data.users.length}</strong></div>
    <button class="btn-sm" onclick="forceSync()">↻ Sync IMAP</button>`;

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
    headers: {"Content-Type": "application/json"},
    body: JSON.stringify({ email, enabled, daily_limit: isNaN(limit) ? 5 : Math.max(0, limit) }),
  });
  const data = await res.json();
  if (!data.ok) return toast(data.error || "Update failed", true);
  toast("Permission updated!");
  loadAdminData();
}

async function forceSync() {
  await fetch("/api/admin/sync", { method: "POST" });
  toast("IMAP Sync triggered!");
  setTimeout(loadAdminData, 1200);
}

function logoutConfirm() { if (confirm(`Sign out ${S.user.email}?`)) logout(); }
async function logout() {
  await fetch("/api/auth/logout", { method: "POST" });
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
    print(f"[SRKingMail] Running on http://{HOST}:{PORT}/ | Domain={DOMAIN} | Admin={ADMIN_EMAIL}", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
