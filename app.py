import os, re, time, json, hashlib, secrets, mimetypes, base64, threading, zipfile, unicodedata
from urllib.parse import quote, unquote
import requests
from cryptography.fernet import Fernet, InvalidToken
from flask import (Flask, request, session, redirect, flash, get_flashed_messages,
                   render_template_string, Response, stream_with_context)

# ---- config ----
API = os.environ.get("BUNNY_API", "https://cutebunny.io").rstrip("/")
H_REGISTER = "Register-Content"
H_LOGIN = "Login-Content"
H_FILENAME = "File-Name"
H_RENAME = "Rename-Content"
H_PUBLISH = "Publish-Content"
# PublishInfoContent maps its AccessEndTime property to the JSON name "accessStartTime"
END_KEY = "accessStartTime"
HWID_SALT = os.environ.get("HWID_SALT", "change-me")
VERIFY = os.environ.get("VERIFY_TLS", "1") == "1"

def hwid(email):  # 64 alphanumeric chars, stable per email
    return hashlib.sha256((HWID_SALT + email.lower()).encode()).hexdigest().upper()

app = Flask(__name__)
app.config["SESSION_COOKIE_SAMESITE"] = "Lax"  # POST forms (bulk download) must not carry the session cross-site
app.secret_key = os.environ.get("SECRET_KEY") or secrets.token_hex(32)
SESS = {}  # sid -> {token, ext}


class AuthError(Exception):
    pass


# The server puts the stored file name into response headers, which Kestrel only allows as ASCII;
# files with other characters (emoji, Cyrillic, ...) can't be downloaded. Keep new names ASCII.
DOWNLOAD_PATH = os.environ.get("DOWNLOAD_PATH", "/download")
DOWNLOAD_ENABLED = os.environ.get("DOWNLOAD_ENABLED", "0") == "1"


def local_dl():
    """Dev feature: only offered when DOWNLOAD_ENABLED=1 and DOWNLOAD_PATH exists and is writable."""
    return DOWNLOAD_ENABLED and os.path.isdir(DOWNLOAD_PATH) and os.access(DOWNLOAD_PATH, os.W_OK)


STRICT_NAMES = os.environ.get("STRICT_NAMES", "1") == "1"
_CYR = dict(zip("абвгдеёжзийклмнопрстуфхцчшщъыьэюя",
                ["a", "b", "v", "g", "d", "e", "yo", "zh", "z", "i", "y", "k", "l", "m", "n", "o", "p", "r", "s", "t",
                 "u", "f", "kh", "ts", "ch", "sh", "shch", "", "y", "", "e", "yu", "ya"]))
_CYR.update({"і": "i", "ї": "yi", "є": "ye", "ґ": "g"})


def safe_name(name):
    out = []
    for ch in name:
        if ch.isascii():
            out.append(ch)
        elif ch.lower() in _CYR:
            t = _CYR[ch.lower()]
            out.append(t.capitalize() if ch != ch.lower() else t)
        else:  # strip accents (é -> e); emoji and other symbols are dropped
            out.append("".join(c for c in unicodedata.normalize("NFKD", ch) if c.isascii()))
    s = re.sub(r"\s+\.", ".", re.sub(r"\s+", " ", "".join(out))).strip()  # no space left before the extension
    return "file" + s if not s or s.startswith(".") else s


# The server stores uploads under hex(AES-padded file name) in a temp folder; with a 255-char file system limit
# that allows at most 111 bytes (2 * 16 * (n // 16 + 1) <= 255). Longer names fail with PathTooLongException.
MAX_NAME_LENGTH = int(os.environ.get("MAX_NAME_LENGTH", "100"))  # bytes; 0 disables


def fit_name(name):
    """Shorten names over MAX_NAME_LENGTH bytes: keep the extension, add a short hash so names stay unique."""
    if not MAX_NAME_LENGTH or len(name.encode()) <= MAX_NAME_LENGTH:
        return name
    stem, dot, ext = name.rpartition(".")
    if not dot or not stem or len(ext) > 12 or " " in ext:
        stem, ext = name, ""
    else:
        ext = "." + ext
    tag = "~" + hashlib.sha1(name.encode()).hexdigest()[:6]
    room = max(MAX_NAME_LENGTH - len(ext.encode()) - len(tag), 1)
    stem = stem.encode()[:room].decode("utf-8", "ignore").rstrip(" .")
    return (stem or "file") + tag + ext


def reason(r):
    try:
        try:
            j = r.json()
            if isinstance(j, dict):
                return next((str(v) for k, v in j.items() if k.lower() == "reason"), str(j))
        except ValueError:
            pass
        return r.text or f"HTTP {r.status_code}"
    except Exception:  # truncated body, e.g. the server aborted the response midway
        r.close()
        return f"Server error (HTTP {r.status_code})"


def reason_for(r, name):
    if r.status_code == 500 and not name.isascii():  # server puts the raw name into response headers
        r.close()
        return ("The server could not send this file, probably because of special characters (e.g. emoji) "
                "in its name. Renaming it to plain ASCII should fix it.")
    return reason(r)


def start_session(r):
    try:
        token = r.json().get("session")
    except ValueError:
        token = None
    if not token:
        raise RuntimeError("No session in response: " + r.text[:200])
    sid = secrets.token_hex(16)
    SESS[sid] = {"token": token, "ext": time.time()}
    session["sid"] = sid


def remember(resp, body):  # license + email only; the password stays with the browser's password manager
    for k, v in (("lic", body["license"]), ("em", body["email"])):
        resp.set_cookie(k, v, max_age=365 * 86400, httponly=True, samesite="Lax")
    return resp


# ---- "stay signed in": credentials kept encrypted on the server, looked up via a random cookie token ----
DATA_DIR = os.environ.get("DATA_DIR", "/data")
STAY_DAYS = 90
_store_lock, _login_lock = threading.Lock(), threading.Lock()
_fernet = None
AUTO = {}  # sha256(rt token) -> sid of the session auto-login created (so parallel requests share one login)


def fernet():
    global _fernet
    if _fernet is None:
        key = os.environ.get("REMEMBER_KEY", "").encode()
        if not key:
            os.makedirs(DATA_DIR, exist_ok=True)
            path = os.path.join(DATA_DIR, "remember.key")
            if not os.path.exists(path):
                with os.fdopen(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600), "wb") as f:
                    f.write(Fernet.generate_key())
            key = open(path, "rb").read()
        _fernet = Fernet(key)
    return _fernet


def _h(tok):
    return hashlib.sha256(tok.encode()).hexdigest()


def _load():
    try:
        with open(os.path.join(DATA_DIR, "remember.json")) as f:
            return json.load(f)
    except (OSError, ValueError):
        return {}


def _save(d):
    os.makedirs(DATA_DIR, exist_ok=True)
    path = os.path.join(DATA_DIR, "remember.json")
    with open(path + ".tmp", "w") as f:
        json.dump(d, f)
    os.replace(path + ".tmp", path)


def stay_save(creds):
    tok, now = secrets.token_urlsafe(32), time.time()
    with _store_lock:
        d = {k: v for k, v in _load().items() if v["exp"] > now}
        d[_h(tok)] = {"exp": now + STAY_DAYS * 86400, "c": fernet().encrypt(json.dumps(creds).encode()).decode()}
        _save(d)
    return tok


def stay_get(tok):
    entry = _load().get(_h(tok)) if tok else None
    if not entry or entry["exp"] < time.time():
        return None
    try:
        return json.loads(fernet().decrypt(entry["c"].encode()))
    except InvalidToken:
        return None


def stay_forget(tok):
    if not tok:
        return
    AUTO.pop(_h(tok), None)
    with _store_lock:
        d = _load()
        if d.pop(_h(tok), None):
            _save(d)


def auto_login(bad_sid=None):
    """Log in again with the stored credentials of this browser's 'rt' cookie; None if not possible."""
    tok = request.cookies.get("rt")
    creds = stay_get(tok)
    if not creds:
        return None
    h = _h(tok)
    with _login_lock:
        sid = AUTO.get(h)
        if sid in SESS and sid != bad_sid:  # another request already refreshed the session
            session["sid"] = sid
            return SESS[sid]
        SESS.pop(bad_sid, None)
        body = {"license": creds["license"], "hwid": hwid(creds["email"]),
                "email": creds["email"], "password": creds["password"]}
        try:
            r = requests.get(f"{API}/api/license/login", headers={H_LOGIN: json.dumps(body)},
                             verify=VERIFY, timeout=30)
            if not r.ok:
                return None
            start_session(r)
        except Exception:
            return None
        AUTO[h] = session["sid"]
        return SESS[session["sid"]]


def drop():
    SESS.pop(session.pop("sid", None), None)


def api(method, path, **kw):
    sid = session.get("sid")
    s = SESS.get(sid) or auto_login(sid)
    if not s:
        raise AuthError
    if time.time() - s["ext"] > 20 * 60:
        e = requests.post(f"{API}/api/license/extend", headers={"Auth-Token": s["token"]}, timeout=30, verify=VERIFY)
        if e.ok:
            s["ext"] = time.time()
        else:
            drop()
            s = auto_login(sid)
            if not s:
                raise AuthError
    headers = kw.pop("headers", {})
    # requests sends str header values as latin-1; send non-ASCII (e.g. Cyrillic) names as UTF-8 bytes
    headers = {k: v.encode("utf-8") if isinstance(v, str) and not v.isascii() else v for k, v in headers.items()}
    timeout = kw.pop("timeout", 30)
    for attempt in (0, 1):
        r = requests.request(method, f"{API}{path}", headers={"Auth-Token": s["token"], **headers},
                             timeout=timeout, verify=VERIFY, **kw)
        if r.status_code not in (401, 403):
            return r
        cur = session.get("sid")
        drop()
        if attempt or "data" in kw:  # a consumed upload body can't be replayed
            raise AuthError
        s = auto_login(cur)
        if not s:
            raise AuthError


def human(n):
    if not isinstance(n, (int, float)):
        return ""
    for u in ("B", "KB", "MB", "GB", "TB"):
        if n < 1024:
            return f"{n:.1f} {u}" if u != "B" else f"{int(n)} B"
        n /= 1024
    return f"{n:.1f} PB"


KINDS = {
    "video": "mkv mp4 avi mov webm m4v wmv ogv",
    "audio": "mp3 flac wav ogg m4a aac opus",
    "image": "jpg jpeg png gif webp bmp svg avif",
    "archive": "zip rar 7z tar gz zst xz iso",
    "doc": "pdf txt doc docx md odt epub",
    "code": "py cs js ts json html css yaml yml sh xml",
    "app": "exe msi deb rpm appimage",
}
ICONS = {
    "file": '<path d="M14 2H6a2 2 0 0 0-2 2v16a2 2 0 0 0 2 2h12a2 2 0 0 0 2-2V8z"/><path d="M14 2v6h6"/>',
    "video": '<rect x="2" y="4" width="20" height="16" rx="2"/><path d="m10 9 5 3-5 3z"/>',
    "audio": '<path d="M9 18V5l12-2v13"/><circle cx="6" cy="18" r="3"/><circle cx="18" cy="16" r="3"/>',
    "image": '<rect x="3" y="3" width="18" height="18" rx="2"/><circle cx="9" cy="9" r="2"/><path d="m21 15-3.1-3.1a2 2 0 0 0-2.8 0L6 21"/>',
    "archive": '<path d="M21 8v13H3V8"/><path d="M1 3h22v5H1z"/><path d="M10 12h4"/>',
    "doc": '<path d="M14 2H6a2 2 0 0 0-2 2v16a2 2 0 0 0 2 2h12a2 2 0 0 0 2-2V8z"/><path d="M14 2v6h6M16 13H8M16 17H8M10 9H8"/>',
    "code": '<path d="m16 18 6-6-6-6"/><path d="m8 6-6 6 6 6"/>',
    "app": '<rect x="4" y="4" width="16" height="16" rx="2"/><path d="M9 9h6v6H9z"/>',
    "bunny": '<path fill="currentColor" stroke="none" fill-rule="evenodd" d="M128 112C174.39 112 212 142.89 212 181C212 219.11 174.39 250 128 250C81.61 250 44 219.11 44 181C44 142.89 81.61 112 128 112ZM83.63 7.37C96.84 6.21 109.41 26.68 111.73 53.09C114.04 79.5 105.2 101.84 92 103C78.8 104.16 66.22 83.68 63.91 57.27C61.6 30.87 70.43 8.52 83.63 7.37ZM147.79 13.97L196.22 53.41C200.44 56.84 198.27 63.67 192.84 64.05L187.63 64.4C183.45 64.69 180.85 69.06 182.58 72.87L191.5 92.49C192.88 95.53 191.52 99.1 188.47 100.46L181.5 103.56C178.46 104.9 174.91 103.53 173.57 100.5L164.29 79.45C162.65 75.75 157.91 74.69 154.86 77.34L147.94 83.36C144.05 86.74 138 83.98 138 78.83L138 18.62C138 13.57 143.87 10.78 147.79 13.97ZM96 163C89.37 163 84 169.27 84 177C84 184.73 89.37 191 96 191C102.63 191 108 184.73 108 177C108 169.27 102.63 163 96 163ZM160 163C153.37 163 148 169.27 148 177C148 184.73 153.37 191 160 191C166.63 191 172 184.73 172 177C172 169.27 166.63 163 160 163ZM118.34 199.82Q117.85 198.02 116.23 197.09Q114.61 196.17 112.82 196.66Q111.02 197.15 110.09 198.77Q109.17 200.39 109.66 202.18Q111.24 207.97 117.07 211.14Q121.87 213.75 128 213.75Q134.13 213.75 138.93 211.14Q144.76 207.97 146.34 202.18Q146.83 200.39 145.91 198.77Q144.98 197.15 143.18 196.66Q141.39 196.17 139.77 197.09Q138.15 198.02 137.66 199.82Q136.31 204.75 128 204.75Q119.69 204.75 118.34 199.82Z"/>',  # logo-svg/interactive/symbol-white.svg, viewBox 0 0 256 256
    "trash": '<path d="M3 6h18"/><path d="M19 6v14a2 2 0 0 1-2 2H7a2 2 0 0 1-2-2V6"/><path d="M8 6V4a2 2 0 0 1 2-2h4a2 2 0 0 1 2 2v2"/><path d="M10 11v6M14 11v6"/>',
    "pencil": '<path d="M17 3a2.85 2.83 0 1 1 4 4L7.5 20.5 2 22l1.5-5.5Z"/><path d="m15 5 4 4"/>',
    "eye": '<path d="M2 12s3-7 10-7 10 7 10 7-3 7-10 7-10-7-10-7Z"/><circle cx="12" cy="12" r="3"/>',
    "x": '<path d="M18 6 6 18M6 6l12 12"/>',
    "list": '<path d="M8 6h13M8 12h13M8 18h13M3 6h.01M3 12h.01M3 18h.01"/>',
    "grid": '<rect x="3" y="3" width="7" height="7" rx="1"/><rect x="14" y="3" width="7" height="7" rx="1"/><rect x="14" y="14" width="7" height="7" rx="1"/><rect x="3" y="14" width="7" height="7" rx="1"/>',
    "globe": '<circle cx="12" cy="12" r="10"/><path d="M2 12h20"/><path d="M12 2a15.3 15.3 0 0 1 4 10 15.3 15.3 0 0 1-4 10 15.3 15.3 0 0 1-4-10 15.3 15.3 0 0 1 4-10z"/>',
    "lock": '<rect x="3" y="11" width="18" height="11" rx="2"/><path d="M7 11V7a5 5 0 0 1 10 0v4"/>',
    "copy": '<rect x="9" y="9" width="13" height="13" rx="2"/><path d="M5 15H4a2 2 0 0 1-2-2V4a2 2 0 0 1 2-2h9a2 2 0 0 1 2 2v1"/>',
    "dots": '<circle cx="12" cy="5" r="1"/><circle cx="12" cy="12" r="1"/><circle cx="12" cy="19" r="1"/>',
    "prev": '<path d="m15 18-6-6 6-6"/>',
    "next": '<path d="m9 18 6-6-6-6"/>',
    "select": '<path d="m9 11 3 3L22 4"/><path d="M21 12v7a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h11"/>',
    "warn": '<path d="m21.73 18-8-14a2 2 0 0 0-3.48 0l-8 14A2 2 0 0 0 4 21h16a2 2 0 0 0 1.73-3Z"/><path d="M12 9v4M12 17h.01"/>',
    "filter": '<path d="M21 4h-7M10 4H3M21 12h-9M8 12H3M21 20h-5M12 20H3M14 2v4M8 10v4M16 18v4"/>',
    "search": '<circle cx="11" cy="11" r="7"/><path d="m21 21-4.3-4.3"/>',
    "upload": '<path d="M21 15v4a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2v-4"/><path d="m17 8-5-5-5 5M12 3v12"/>',
    "hdd": '<path d="M22 12H2"/><path d="M5.45 5.11 2 12v6a2 2 0 0 0 2 2h16a2 2 0 0 0 2-2v-6l-3.45-6.89A2 2 0 0 0 16.76 4H7.24a2 2 0 0 0-1.79 1.11z"/><path d="M6 16h.01M10 16h.01"/>',
    "download": '<path d="M21 15v4a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2v-4"/><path d="m7 10 5 5 5-5M12 15V3"/>',
}


app.jinja_env.globals["logo"] = ICONS["bunny"]


PREVIEW = {"video": "mp4 webm mkv m4v mov ogv", "audio": "mp3 flac wav ogg m4a aac opus",
           "image": "jpg jpeg png gif webp bmp svg avif"}


GALLERY_MAX = 10 * 1024 * 1024  # gallery tiles: viewable images/videos below this size


def preview(name):
    ext = name.rsplit(".", 1)[-1].lower() if "." in name else ""
    return next((k for k, v in PREVIEW.items() if ext in v.split()), "")


def kind(name):
    ext = name.rsplit(".", 1)[-1].lower() if "." in name else ""
    return next((k for k, v in KINDS.items() if ext in v.split()), "file")


LAYOUT = """<!doctype html><meta charset=utf-8><meta name=viewport content="width=device-width,initial-scale=1">
<title>Bunny Interactive</title><link rel=icon href="/favicon.ico?v={{iv}}" sizes=any><link rel=icon type=image/png sizes=192x192 href="/icon-192.png?v={{iv}}"><link rel=manifest href="/manifest.webmanifest?v={{iv}}"><meta name=theme-color content="#09090b"><link rel=apple-touch-icon href="/apple-touch-icon.png?v={{iv}}"><meta name=apple-mobile-web-app-capable content=yes><style>
:root{--bg:#09090b;--card:#111113;--line:#1f1f23;--text:#e4e4e7;--mute:#71717a;--acc:#8b5cf6}
*{box-sizing:border-box}[hidden]{display:none!important}
body{margin:0;background:var(--bg);color:var(--text);font:15px/1.5 Inter,system-ui,-apple-system,sans-serif}
a{color:var(--text)}svg{width:18px;height:18px;fill:none;stroke:currentColor;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round;flex:none}
.brand{display:flex;align-items:center;gap:10px;font-weight:600;font-size:17px}
.dot{width:30px;height:30px;border-radius:9px;display:grid;place-items:center;color:#fff;background:linear-gradient(135deg,var(--acc),#38bdf8)}.dot svg{width:20px;height:20px;stroke-width:2}
input{background:#0c0c0e;color:var(--text);border:1px solid var(--line);border-radius:10px;padding:11px 14px;font:inherit;outline:0;width:100%;transition:.15s}
input:focus{border-color:var(--acc);box-shadow:0 0 0 3px #8b5cf622}
.btn{display:inline-flex;align-items:center;justify-content:center;gap:8px;background:var(--acc);color:#fff;border:0;border-radius:10px;padding:10px 16px;font:inherit;font-weight:500;cursor:pointer;text-decoration:none;transition:.15s}
.btn:hover{filter:brightness(1.15)}.btn.ghost{background:transparent;color:var(--text);border:1px solid var(--line)}
.btn.ghost:hover{border-color:#3f3f46;background:#18181b;filter:none}.btn.sm{padding:7px 10px}
.chk{display:flex;align-items:center;gap:8px;color:var(--mute);font-size:14px;cursor:pointer}
.chk input{width:auto;padding:0;accent-color:var(--acc)}
.msgs{position:fixed;top:16px;right:16px;display:grid;gap:8px;z-index:50}
.alert{background:#2a1215;border:1px solid #5b1f27;color:#fca5a5;padding:10px 14px;border-radius:10px;max-width:360px}
body.auth{min-height:100vh;display:flex;align-items:center;justify-content:center;padding:16px;
background:radial-gradient(600px 300px at 50% -10%,#8b5cf633,transparent),var(--bg)}
.card{width:100%;max-width:360px;background:var(--card);border:1px solid var(--line);border-radius:16px;padding:32px}
.card h1{font-size:22px;margin:24px 0 4px}.card .sub{color:var(--mute);margin:0 0 20px}
form{display:grid;gap:12px}.alt{text-align:center;color:var(--mute);margin:20px 0 0}
.bar{display:flex;justify-content:space-between;align-items:center;max-width:880px;margin:0 auto;padding:20px 16px}
main{max-width:880px;margin:0 auto;padding:0 16px 60px}
.tools{display:flex;gap:10px}.search{position:relative;flex:1}.search svg{position:absolute;left:13px;top:50%;margin-top:-9px;color:var(--mute)}
.search input{padding-left:40px}
.info-line{display:flex;align-items:center;gap:12px;color:var(--mute);font-size:13px;margin:14px 2px 8px}
.filters{display:flex;gap:8px;flex-wrap:wrap;margin-top:10px}
.sel{display:flex;align-items:center;gap:8px;background:#0c0c0e;border:1px solid var(--line);border-radius:10px;padding:0 10px 0 12px;color:var(--mute);font-size:13px;transition:.15s}
.sel:hover,.sel:focus-within{border-color:#3f3f46}
.sel select{appearance:none;background:transparent;border:0;color:var(--text);font:inherit;font-size:13px;padding:8px 18px 8px 0;outline:0;cursor:pointer;
background:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='12' height='12' viewBox='0 0 24 24' fill='none' stroke='%2371717a' stroke-width='2.5' stroke-linecap='round'%3E%3Cpath d='m6 9 6 6 6-6'/%3E%3C/svg%3E") no-repeat right center}
.sel option{background:#111113}
.list{border:1px solid var(--line);border-radius:14px;background:var(--card);overflow:hidden}
.row{display:flex;align-items:center;gap:14px;padding:12px 16px;border-bottom:1px solid var(--line);transition:.12s}
.row:last-child{border:0}.row:hover{background:#16161a}
.ico{width:38px;height:38px;border-radius:10px;display:grid;place-items:center;color:var(--c,#a1a1aa);background:color-mix(in srgb,var(--c,#a1a1aa) 14%,transparent)}
.k-video{--c:#f472b6}.k-audio{--c:#34d399}.k-image{--c:#38bdf8}.k-archive{--c:#fbbf24}.k-doc{--c:#a78bfa}.k-code{--c:#fb923c}.k-app{--c:#f87171}
.info{flex:1;min-width:0}.nm{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}.sub2{color:var(--mute);font-size:13px}
.btn.outline{background:#0c0c0e;border:1px solid var(--acc);color:#c4b5fd}.btn.outline:hover{background:#8b5cf61f;filter:none}
.ren{padding:6px 10px;min-width:0}#pv,#pb{position:fixed;inset:0;background:#000d;display:grid;place-items:center;z-index:45;padding:16px;backdrop-filter:blur(6px)}
.pvbox{background:var(--card);border:1px solid var(--line);border-radius:14px;max-width:min(94vw,1100px);min-width:min(94vw,360px);overflow:hidden}
.pvbar{display:flex;justify-content:space-between;align-items:center;gap:12px;padding:10px 14px;border-bottom:1px solid var(--line)}
.pvbar span{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
#pvm{display:grid;place-items:center;background:#000;min-height:80px}
#pvm video,#pvm img{display:block;max-width:100%;max-height:calc(100vh - 200px)}#pvm audio{width:min(90vw,480px);margin:24px}
.row.pv .ico,.row.pv .nm{cursor:pointer}.row.pv .nm:hover{text-decoration:underline}
.rt{display:flex;gap:8px;margin-left:auto}
.fbtn{display:none!important}.fbtn #fbadge{background:var(--acc);color:#fff;border-radius:9px;font-size:11px;padding:0 6px;line-height:16px}
.sel.tog{padding:8px 10px 8px 12px;cursor:pointer;user-select:none}
input.sw{appearance:none;-webkit-appearance:none;width:30px;height:18px;padding:0;margin:0;border-radius:9px;background:#27272a;border:1px solid #3f3f46;position:relative;cursor:pointer;transition:.15s;flex:none}
input.sw::after{content:'';position:absolute;top:2px;left:2px;width:12px;height:12px;border-radius:50%;background:#a1a1aa;transition:.15s}
input.sw:checked{background:var(--acc);border-color:var(--acc)}input.sw:checked::after{left:14px;background:#fff}
.seg{display:flex;border:1px solid var(--line);border-radius:10px;overflow:hidden}
.seg button{display:flex;background:transparent;border:0;color:var(--mute);padding:8px 11px;cursor:pointer;transition:.15s}
.seg button:hover{color:var(--text)}.seg button.on{background:#18181b;color:var(--text)}
.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(150px,1fr));gap:10px}
.tile{position:relative;aspect-ratio:1;border-radius:12px;overflow:hidden;background:var(--card);border:1px solid var(--line);cursor:pointer;transition:.15s}
.tile:hover{border-color:#3f3f46}
.tile .ph{position:absolute;inset:0;display:grid;place-items:center;color:var(--c,#52525b)}
.tile .ph svg{width:34px;height:34px;opacity:.45}.tile.bad .ph svg{opacity:.9}
.tile img,.tile video{position:absolute;inset:0;width:100%;height:100%;object-fit:cover;transition:opacity .25s}
.tile .cap{position:absolute;left:0;right:0;bottom:0;padding:22px 10px 8px;font-size:12px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;background:linear-gradient(transparent,#000c);opacity:0;transition:.15s}
.tile:hover .cap{opacity:1}
.tile[data-pv=video]::after{content:'';position:absolute;right:8px;top:8px;width:24px;height:24px;border-radius:50%;background:#000a url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 24 24' fill='white'%3E%3Cpath d='M8 5v14l11-7z'/%3E%3C/svg%3E") center/12px no-repeat}
.act{display:flex;gap:6px}.btn.danger:hover{color:#f87171;border-color:#5b1f27;background:#2a121566}
.empty{text-align:center;color:var(--mute);padding:40px 0}
#prog{position:fixed;top:0;left:0;right:0;height:3px}#bar{display:block;height:100%;width:0;background:linear-gradient(90deg,var(--acc),#38bdf8);transition:width .1s}
#drop{position:fixed;inset:0;background:#000c;display:none;place-items:center;font-size:20px;border:2px dashed var(--acc);z-index:40;pointer-events:none}
body.drag #drop{display:grid}
.pbadge{display:inline-flex;align-items:center;gap:4px;color:#c4b5fd;background:#8b5cf61f;border-radius:6px;padding:2px 6px;cursor:pointer;flex:none}
.pbadge svg{width:13px;height:13px}
.warnb{display:inline-flex;align-items:center;color:#fbbf24;background:#fbbf2420;border-radius:6px;padding:2px 6px;cursor:pointer;flex:none}.warnb svg{width:13px;height:13px}.pbadge .lk{display:none}.pbadge.lock .lk{display:block}
.tile .pbadge{position:absolute;left:8px;top:8px;z-index:2;background:#000a;padding:4px 6px}
.btn.ghost.on{color:#c4b5fd;border-color:#4c2f9e}.btn.ok{color:#34d399;border-color:#14532d}
.nmrow{display:flex;align-items:center;gap:8px;min-width:0}.nmrow .nm{min-width:0}.nmrow .ren{flex:1}
.dlg{width:min(94vw,440px);min-width:0}.pbody{padding:16px;display:grid;gap:14px}
.lbl{font-size:13px;color:var(--mute);margin-bottom:6px}.linkrow{display:flex;gap:8px}.linkrow input{font-size:13px}
.hint{color:var(--mute);font-size:12px;margin-top:6px}.sub{margin:-4px 0 0 26px}
.pvact{display:flex;gap:8px;padding:10px 12px;border-top:1px solid var(--line)}.pvact .btn{flex:1;gap:6px}
.pvbar .ren{flex:1;min-width:0}
@media(max-width:480px){.pvact .btn span{display:none}.pvact .btn{padding:9px 6px}}
.pager{display:flex;align-items:center;justify-content:center;gap:12px;margin:18px 0 4px;flex-wrap:wrap}
.pager .btn:disabled{opacity:.35;cursor:default;filter:none}#pinfo{color:var(--mute);font-size:14px;min-width:90px;text-align:center}
.sall{display:flex;align-items:center;gap:10px}
input.rsel,#sa{display:none;width:18px;height:18px;flex:none;margin:0;padding:0;position:relative;appearance:none;-webkit-appearance:none;
background:#0c0c0e;border:1px solid #3f3f46;border-radius:5px;cursor:pointer;transition:.15s}
input.rsel:hover,#sa:hover{border-color:var(--acc)}
input.rsel:checked,#sa:checked{background:var(--acc);border-color:var(--acc)}
input.rsel:checked::after,#sa:checked::after{content:'';position:absolute;left:5px;top:2px;width:4px;height:8px;
border:solid #fff;border-width:0 2px 2px 0;transform:rotate(45deg)}
#sa:indeterminate{background:var(--acc);border-color:var(--acc)}
#sa:indeterminate::after{content:'';position:absolute;left:4px;top:8px;width:8px;height:2px;background:#fff;border-radius:1px}
input.rsel:focus-visible,#sa:focus-visible{outline:2px solid var(--acc);outline-offset:2px}
body.selmode input.rsel,body.selmode #sa{display:block}
.row:has(.rsel:checked){background:#8b5cf614}
.bulk{position:fixed;left:50%;bottom:calc(16px + env(safe-area-inset-bottom));transform:translateX(-50%);z-index:44;display:flex;align-items:center;gap:14px;background:var(--card);border:1px solid var(--line);border-radius:14px;padding:10px 12px 10px 16px;box-shadow:0 12px 40px #000c;width:max-content;max-width:calc(100vw - 24px)}
.bact{display:flex;gap:8px}body.bulkon main{padding-bottom:96px}
@media(max-width:480px){.bulk{gap:8px;padding-left:12px}.bact .btn span{display:none}}
.sl{display:grid;gap:14px;margin:18px 0}.si{display:grid;gap:6px}.si progress{width:100%;height:6px;accent-color:var(--acc)}
.ss{color:var(--mute);font-size:12px}.sact{display:flex;gap:8px;justify-content:flex-end}
.pbfoot{display:flex;justify-content:flex-end;gap:8px;margin-top:4px}input[type=datetime-local]{color-scheme:dark}
.more{display:none!important}
.menu{position:fixed;z-index:48;background:var(--card);border:1px solid var(--line);border-radius:12px;padding:6px;min-width:190px;box-shadow:0 12px 40px #000c}
.mi{display:flex;align-items:center;gap:10px;width:100%;background:transparent;border:0;color:var(--text);padding:10px 12px;border-radius:8px;font:inherit;cursor:pointer;text-align:left}
.mi:hover{background:#18181b}.mi.danger{color:#f87171}
@media(max-width:640px){
body{font-size:14px}.bar,main{padding-left:12px;padding-right:12px}
.row{padding:10px 12px;gap:10px}.ico{width:34px;height:34px}
.act>[data-act]{display:none!important}.act>.more{display:inline-flex!important}
.sub2{font-size:12px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.tools{gap:8px}.btn.outline{padding:10px 12px}.btn.outline .lbl{display:none}
.fbtn{display:inline-flex!important;padding:10px 12px;gap:6px}.fbtn.on{color:#c4b5fd;border-color:#4c2f9e}
.filters{display:none;margin-top:8px;padding:10px;background:var(--card);border:1px solid var(--line);border-radius:12px;gap:8px;grid-template-columns:1fr 1fr}
.filters.open{display:grid}.filters .sel{width:100%;justify-content:space-between;min-width:0}.filters .sel select{max-width:62%;text-overflow:ellipsis}
.filters .sel:first-child,.filters .tog{grid-column:1/-1}.filters #rs{grid-column:1/-1;justify-self:end}
.info-line .rt{gap:6px}.rt #selbtn:not(.on) span{display:none}
.grid{grid-template-columns:repeat(auto-fill,minmax(105px,1fr));gap:8px}.tile .cap{opacity:1;padding-top:16px}
.msgs{left:12px;right:12px}.alert{max-width:none}
}
</style>
<body class="{{cls}}"><div class=msgs>{% for m in msgs %}<div class=alert>{{m}}</div>{% endfor %}</div>
{{body|safe}}<script>setTimeout(()=>document.querySelector('.msgs').remove(),7000);if('serviceWorker' in navigator)navigator.serviceWorker.register('/sw.js')</script>"""


def page(tpl, cls="", **ctx):
    return render_template_string(LAYOUT, cls=cls, msgs=get_flashed_messages(),
                                  body=render_template_string(tpl, **ctx))


LOGIN = """<div class=card><div class=brand><span class=dot><svg viewBox="0 0 256 256">{{logo|safe}}</svg></span>Bunny Interactive</div>
<h1>Welcome back</h1><p class=sub>Sign in to your files</p><form method=post>
<input type=hidden name=next value="{{nxt}}">
<input name=license placeholder="License ID" value="{{lic}}" required>
<input name=email type=email placeholder=Email value="{{em}}" autocomplete=username required>
<input name=password type=password placeholder=Password autocomplete=current-password {% if em %}autofocus{% endif %} required>
<label class=chk><input type=checkbox name=stay>Stay signed in</label>
<button class=btn>Sign in</button></form><p class=alt>No account? <a href=/register>Register</a></p></div>"""

REGISTER = """<div class=card><div class=brand><span class=dot><svg viewBox="0 0 256 256">{{logo|safe}}</svg></span>Bunny Interactive</div>
<h1>Create account</h1><p class=sub>Activate your license</p><form method=post>
<input name=license placeholder="License ID" required>
<input name=username placeholder=Username minlength=3 maxlength=15 autocomplete=username required>
<input name=email type=email placeholder=Email autocomplete=email required>
<input name=password type=password placeholder=Password minlength=5 maxlength=120 autocomplete=new-password required>
<button class=btn>Register</button></form><p class=alt>Have an account? <a href=/login>Sign in</a></p></div>"""

FILES = """<div id=prog><i id=bar></i></div>
<header class=bar><div class=brand><span class=dot><svg viewBox="0 0 256 256">{{logo|safe}}</svg></span>Bunny Interactive</div><a class="btn ghost sm" href=/logout>Logout</a></header>
<main>
<div class=tools>
<label class=search><svg viewBox="0 0 24 24">{{icons.search|safe}}</svg><input id=q placeholder="Search files   ( / )" autocomplete=off></label>
<button class="btn ghost fbtn" id=fbtn title=Filters><svg viewBox="0 0 24 24">{{icons.filter|safe}}</svg><span id=fbadge hidden></span></button>
<button class="btn outline" title=Upload onclick="f.click()"><svg viewBox="0 0 24 24">{{icons.upload|safe}}</svg><span class=lbl>Upload</span></button>
<input type=file id=f multiple hidden></div>
<div class=filters id=filters>
<label class=sel><span>Sort</span><select id=so><option value=new>Newest</option><option value=old>Oldest</option><option value=az>Name A–Z</option><option value=za>Name Z–A</option><option value=big>Largest</option><option value=small>Smallest</option></select></label>
<label class=sel><span>Uploaded</span><select id=dt><option value=0>Any time</option><option value=1>Last 24 hours</option><option value=7>Last 7 days</option><option value=30>Last 30 days</option><option value=365>Last year</option></select></label>
<label class=sel><span>Size</span><select id=sz><option value="">Any size</option><option value=0-10485760>&lt; 10 MB</option><option value=10485760-1073741824>10 MB – 1 GB</option><option value=1073741824-10737418240>1 – 10 GB</option><option value=10737418240-1e18>&gt; 10 GB</option></select></label>
<label class="sel tog"><span>Show .bunnyc files</span><input type=checkbox id=hid class=sw></label>
{% if local_dl() %}<label class="sel tog" title="Downloads are saved on the server instead of this device"><span>Download to server</span><input type=checkbox id=ldt class=sw></label>{% endif %}
<button class="btn ghost sm" id=rs hidden>Reset</button></div>
<div class=info-line><span class=sall><input type=checkbox id=sa title="Select all"><span id=cnt>{{files|length}} files</span></span><span id=st></span>
<div class=rt><button class="btn ghost sm" id=selbtn title="Select files (Shift+click to select a range)"><svg viewBox="0 0 24 24">{{icons.select|safe}}</svg><span id=sbl>Select</span></button>
<div class=seg><button id=vl title=List class=on><svg viewBox="0 0 24 24">{{icons.list|safe}}</svg></button><button id=vg title=Grid><svg viewBox="0 0 24 24">{{icons.grid|safe}}</svg></button></div></div></div>
<div class=list>{% for f in files %}
<div class="row{% if f.pv %} pv{% endif %}" data-i="{{loop.index0}}" data-fn="{{f.name}}" data-pv="{{f.pv}}" data-name="{{f.name|lower}}" data-size="{{f.bytes}}" data-time="{{f.time}}"{% if f.hid %} data-hid=1{% endif %}{% if f.bad %} data-bad=1 data-safe="{{f.safe}}"{% endif %}{% if f.pub %} data-pub='{{f.pub|tojson}}'{% endif %}><input type=checkbox class=rsel onchange="updateBulk()" aria-label="Select file">
<div class="ico k-{{f.kind}}"><svg viewBox="0 0 24 24">{{icons[f.kind]|safe}}</svg></div>
<div class=info><div class=nmrow><div class=nm title="{{f.name}}">{{f.name}}</div><span class="pbadge{% if f.pub and f.pub.pw %} lock{% endif %}"{% if not f.pub %} hidden{% endif %} title="Published - click to manage" onclick="pubOpen(this.closest('.row'))"><svg viewBox="0 0 24 24">{{icons.globe|safe}}</svg><svg class=lk viewBox="0 0 24 24">{{icons.lock|safe}}</svg></span>{% if f.bad %}<span class=warnb title="The server cannot send files whose names contain special characters or emoji, so this file cannot be downloaded or previewed. Click to rename it." onclick="ren(this.closest('.row').querySelector('[data-act=ren]'))"><svg viewBox="0 0 24 24">{{icons.warn|safe}}</svg></span>{% endif %}</div>
<div class=sub2>{{f.size}}{% if f.by %} · {{f.by}}{% endif %}{% if f.when %} · {{f.when}}{% endif %}</div></div>
<div class=act>{% if f.pv %}<button class="btn ghost sm" data-act=pv title=Preview onclick="pvRow(this)"><svg viewBox="0 0 24 24">{{icons.eye|safe}}</svg></button>{% endif %}
<a class="btn ghost sm" data-act=dl title=Download href="/download?name={{f.name|urlencode}}"><svg viewBox="0 0 24 24">{{icons.download|safe}}</svg></a>
<button class="btn ghost sm{% if f.pub %} on{% endif %}" data-act=pub title="{% if f.pub %}Manage publishing{% else %}Publish{% endif %}" onclick="pubOpen(this.closest('.row'))"><svg viewBox="0 0 24 24">{{icons.globe|safe}}</svg></button>
<button class="btn ghost sm" data-act=ren title=Rename data-n="{{f.name}}" onclick="ren(this)"><svg viewBox="0 0 24 24">{{icons.pencil|safe}}</svg></button>
<button class="btn ghost sm danger" data-act=del title=Delete data-n="{{f.name}}" onclick="del(this)"><svg viewBox="0 0 24 24">{{icons.trash|safe}}</svg></button>
<button class="btn ghost sm more" title=More onclick="openMenu(this)"><svg viewBox="0 0 24 24">{{icons.dots|safe}}</svg></button></div></div>{% endfor %}
<p id=empty class=empty {% if files %}hidden{% endif %}>No files</p></div>
<div id=grid class=grid hidden>{% for f in files %}{% if f.gal %}
<div class=tile data-i="{{loop.index0}}" data-fn="{{f.name}}" data-pv="{{f.pv}}" data-time="{{f.time}}"{% if f.bad %} data-bad=1{% endif %} title="{{f.name}}"><span class="pbadge{% if f.pub and f.pub.pw %} lock{% endif %}"{% if not f.pub %} hidden{% endif %} title="Published - click to manage" onclick="pubOpen(rows[this.closest('.tile').dataset.i])"><svg viewBox="0 0 24 24">{{icons.globe|safe}}</svg><svg class=lk viewBox="0 0 24 24">{{icons.lock|safe}}</svg></span><div class="ph k-{{f.kind}}"><svg viewBox="0 0 24 24">{{icons[f.kind]|safe}}</svg></div><div class=cap>{{f.name}}</div></div>{% endif %}{% endfor %}</div>
<p id=gempty class=empty hidden>No viewable files under 10 MB</p>
<div id=pager class=pager hidden><button class="btn ghost sm" id=pp title=Previous><svg viewBox="0 0 24 24">{{icons.prev|safe}}</svg></button><span id=pinfo></span><button class="btn ghost sm" id=pn title=Next><svg viewBox="0 0 24 24">{{icons.next|safe}}</svg></button><label class=sel><span>Per page</span><select id=ps><option>24</option><option>48</option><option>96</option></select></label></div>
</main>
<div id=pv hidden><div class=pvbox><div class=pvbar><span id=pvt></span><button class="btn ghost sm" id=pvx title=Close><svg viewBox="0 0 24 24">{{icons.x|safe}}</svg></button></div><div id=pvm></div>
<div class=pvact>
<a class="btn ghost sm" id=pvdl title=Download><svg viewBox="0 0 24 24">{{icons.download|safe}}</svg><span>Download</span></a>
<button class="btn ghost sm" id=pvpb title=Publish><svg viewBox="0 0 24 24">{{icons.globe|safe}}</svg><span id=pvpbl>Publish</span></button>
<button class="btn ghost sm" id=pvrn title=Rename><svg viewBox="0 0 24 24">{{icons.pencil|safe}}</svg><span>Rename</span></button>
<button class="btn ghost sm danger" id=pvdel title=Delete><svg viewBox="0 0 24 24">{{icons.trash|safe}}</svg><span>Delete</span></button></div>
</div></div>
<div id=pb hidden><div class="pvbox dlg"><div class=pvbar><span id=pbt></span><button class="btn ghost sm" id=pbx title=Close><svg viewBox="0 0 24 24">{{icons.x|safe}}</svg></button></div>
<div class=pbody>
<div id=pblink hidden><div class=lbl>Public link</div><div class=linkrow><input id=pburl readonly><button class="btn ghost" id=pbcp title=Copy onclick="pubCopy()"><svg viewBox="0 0 24 24">{{icons["copy"]|safe}}</svg></button></div><div class=hint id=pbinfo></div></div>
<label class=chk><input type=checkbox id=pbmime>Show media in a viewer on the public page</label>
<label class=chk><input type=checkbox id=pbname>Serve the original file name</label>
<label class=chk><input type=checkbox id=pbexp onchange=pbSync()>Time limit</label>
<div class=sub id=pbendw hidden><input type=datetime-local id=pbend><div class=hint>Expires at this time, server local time</div></div>
<label class=chk><input type=checkbox id=pbpw onchange=pbSync()>Password protect</label>
<div class=sub id=pbpassw hidden><input type=password id=pbpass autocomplete=new-password></div>
<div class=pbfoot><button class="btn ghost" id=pbun hidden onclick="pubUn()">Unpublish</button><button class=btn id=pbgo onclick="pubSave()">Publish</button></div>
</div></div></div>
<div id=menu class=menu hidden></div>
<div id=bulk class=bulk hidden><span id=bcnt></span><div class=bact>
<button class="btn ghost sm" id=bdl title="Download selected"><svg viewBox="0 0 24 24">{{icons.download|safe}}</svg><span>Download</span></button>
<button class="btn ghost sm danger" id=bdel title="Delete selected"><svg viewBox="0 0 24 24">{{icons.trash|safe}}</svg><span>Delete</span></button>
<button class="btn ghost sm" id=bx title="Clear selection"><svg viewBox="0 0 24 24">{{icons.x|safe}}</svg></button></div></div>

<div id=drop>Drop files to upload</div>
<script>
const q=document.getElementById('q'),rows=[...document.querySelectorAll('.row')],cnt=document.getElementById('cnt'),
emp=document.getElementById('empty'),st=document.getElementById('st'),bar=document.getElementById('bar');
const list=document.querySelector('.list'),so=document.getElementById('so'),dt=document.getElementById('dt'),
sz=document.getElementById('sz'),rs=document.getElementById('rs'),total=rows.length;
const cmp={new:(a,b)=>b.t-a.t,old:(a,b)=>a.t-b.t,
az:(a,b)=>a.n.localeCompare(b.n,undefined,{numeric:true}),za:(a,b)=>b.n.localeCompare(a.n,undefined,{numeric:true}),
big:(a,b)=>b.s-a.s,small:(a,b)=>a.s-b.s};
const grid=document.getElementById('grid'),gemp=document.getElementById('gempty'),tl={},
pager=document.getElementById('pager'),pinfo=document.getElementById('pinfo'),pp=document.getElementById('pp'),pn=document.getElementById('pn'),ps=document.getElementById('ps');
let page=1,pgSize=24;try{const v=+localStorage.getItem('bunny-pgsize');if([24,48,96].includes(v))pgSize=v}catch(e){}ps.value=pgSize;
document.querySelectorAll('.tile').forEach(t=>tl[t.dataset.i]=t);
const totalG=Object.keys(tl).length;let mode='list';
try{if(localStorage.getItem('bunny-view')=='grid')mode='grid'}catch(e){}
const sels=rows.map(r=>r.querySelector('input.rsel')),sa=document.getElementById('sa'),bulk=document.getElementById('bulk'),bcnt=document.getElementById('bcnt'),selbtn=document.getElementById('selbtn');
let selMode=false;
const filters=document.getElementById('filters'),fbtn=document.getElementById('fbtn'),fbadge=document.getElementById('fbadge'),hidT=document.getElementById('hid');
let showHid=false;try{showHid=sessionStorage.getItem('bunny-showhid')=='1'}catch(e){}hidT.checked=showHid;
const meta=rows.map(r=>({r,g:tl[r.dataset.i],h:!!r.dataset.hid,n:r.dataset.name,s:+r.dataset.size,t:Date.parse(r.dataset.time)||0}));
function apply(){const v=q.value.toLowerCase().trim(),days=+dt.value,now=Date.now(),
[lo,hi]=sz.value?sz.value.split('-').map(Number):[0,0];let n=0,ng=0,tot=0,totG=0;const okT=[];
meta.sort(cmp[so.value]).forEach(m=>{
const el=showHid||!m.h,ok=el&&m.n.includes(v)&&(!days||now-m.t<=days*864e5)&&(!sz.value||(m.s>=lo&&m.s<hi));
if(el){tot++;if(m.g)totG++}
m.r.hidden=!ok;if(ok)n++;list.insertBefore(m.r,emp);
if(m.g){m.g.hidden=true;if(ok){ng++;okT.push(m.g)}grid.appendChild(m.g)}});
const pages=Math.max(1,Math.ceil(ng/pgSize));if(page>pages)page=pages;
okT.slice((page-1)*pgSize,page*pgSize).forEach(t=>t.hidden=false);
pager.hidden=mode!='grid'||ng<=24;pinfo.textContent='Page '+page+' of '+pages;pp.disabled=page<=1;pn.disabled=page>=pages;
const g=mode=='grid',c=g?ng:n,tt=g?totG:tot;
cnt.textContent=(c<tt?c+' of '+tt:c)+(g?' item':' file')+(tt==1?'':'s');
emp.hidden=n>0;gemp.hidden=!g||ng>0;rs.hidden=!(v||days||sz.value||so.value!='new'||showHid);
const fa=(days?1:0)+(sz.value?1:0)+(so.value!='new'?1:0)+(showHid?1:0);fbadge.textContent=fa;fbadge.hidden=!fa;
rows.forEach((r,i)=>{if(r.hidden)sels[i].checked=false});updateBulk()}
// gallery: tiles load their media only near the viewport and release it again when scrolled far away
const io=new IntersectionObserver(es=>es.forEach(e=>e.isIntersecting?gl(e.target):gu(e.target)),{rootMargin:'700px 0px'});
function gl(t){if(t.m||t.dataset.bad)return;const k=t.dataset.pv,u='/stream?name='+encodeURIComponent(t.dataset.fn)+'&v='+encodeURIComponent(t.dataset.time);let m;
if(k=='image'){m=new Image();m.decoding='async';m.src=u}
else{m=document.createElement('video');m.muted=true;m.playsInline=true;m.preload='metadata';m.src=u+'#t=0.1'}
m.style.opacity=0;m.onload=m.onloadeddata=()=>{m.style.opacity=1};
m.onerror=()=>{gu(t);t.classList.add('bad')};t.classList.remove('bad');t.querySelector('.ph').after(m);t.m=m}  // above the placeholder icon, below badge and caption
function gu(t){const m=t.m;if(!m)return;m.onerror=m.onload=m.onloadeddata=null;m.removeAttribute('src');if(m.load)m.load();m.remove();t.m=null}
document.querySelectorAll('.tile').forEach(t=>io.observe(t));
grid.addEventListener('click',e=>{const t=e.target.closest('.tile');if(t&&!e.target.closest('.pbadge'))view(t.dataset.fn,t.dataset.pv)});
const vl=document.getElementById('vl'),vg=document.getElementById('vg');
function setView(m){mode=m;if(m=='grid')setSelMode(false);list.hidden=m=='grid';grid.hidden=m!='grid';vl.classList.toggle('on',m=='list');vg.classList.toggle('on',m=='grid');
try{localStorage.setItem('bunny-view',m)}catch(e){}apply()}
vl.onclick=()=>setView('list');vg.onclick=()=>setView('grid');
function go(p){page=p;apply();if(grid.scrollIntoView)grid.scrollIntoView()}
pp.onclick=()=>go(page-1);pn.onclick=()=>go(page+1);
ps.onchange=()=>{pgSize=+ps.value;page=1;try{localStorage.setItem('bunny-pgsize',pgSize)}catch(e){}apply()};
hidT.onchange=()=>{showHid=hidT.checked;try{sessionStorage.setItem('bunny-showhid',showHid?'1':'')}catch(e){}page=1;apply()};
fbtn.onclick=()=>{filters.classList.toggle('open');fbtn.classList.toggle('on',filters.classList.contains('open'))};
[q,so,dt,sz].forEach(e=>e.oninput=()=>{page=1;apply()});
rs.onclick=()=>{q.value='';so.value='new';dt.value='0';sz.value='';showHid=false;hidT.checked=false;try{sessionStorage.removeItem('bunny-showhid')}catch(e){}page=1;apply()};setView(mode);
addEventListener('keydown',e=>{if(e.key=='/'&&!/^(INPUT|TEXTAREA|SELECT)$/.test(document.activeElement.tagName)){e.preventDefault();q.focus()}});
f.onchange=()=>upAll(f.files);
let d=0;addEventListener('dragenter',e=>{e.preventDefault();d++;document.body.classList.add('drag')});
addEventListener('dragleave',()=>{if(--d<=0){d=0;document.body.classList.remove('drag')}});
addEventListener('dragover',e=>e.preventDefault());
addEventListener('drop',e=>{e.preventDefault();d=0;document.body.classList.remove('drag');upAll(e.dataTransfer.files)});
async function doRename(old,nw){const go=n=>fetch('/rename',{method:'POST',headers:{'X-File-Name':encodeURIComponent(old),'X-New-Name':encodeURIComponent(n)}});
let r=await go(nw);
if(r.status==422){const sug=await r.text();
if(!confirm('This server cannot send files whose names contain special characters or emoji, so downloads and previews would fail. Rename to "'+sug+'" instead?'))return null;
nw=sug;r=await go(nw)}
if(r.status==401){location='/files';return null}
if(!r.ok){alert(await r.text()||'Rename failed');return null}
return nw}
function ren(b){const row=b.closest('.row'),nm=row.querySelector('.nm'),old=b.dataset.n,v0=row.dataset.safe||old,
i=document.createElement('input'),dot=v0.lastIndexOf('.');let done=false;
i.value=v0;i.className='ren';nm.replaceWith(i);i.focus();i.setSelectionRange(0,dot>0?dot:v0.length);
const fin=async save=>{if(done)return;done=true;const v=i.value.trim();
if(!save||!v||v==old){i.replaceWith(nm);return}
if(await doRename(old,v))location.reload();else i.replaceWith(nm)};
i.onkeydown=e=>{if(e.key=='Enter')fin(true);if(e.key=='Escape')fin(false)};i.onblur=()=>fin(false)}
const pv=document.getElementById('pv'),pvm=document.getElementById('pvm'),pvt=document.getElementById('pvt');
function view(n,k){const rw=rows.find(r=>r.dataset.fn==n);
if(rw&&rw.dataset.bad){pvt.textContent=n;pvm.innerHTML='<p class=empty>The server cannot send files with special characters in their name. Use Rename to fix it.</p>';pvOpen(n);pv.hidden=false;return}
const u='/stream?name='+encodeURIComponent(n);let e;
if(k=='image'){e=new Image();e.src=u}
else{e=document.createElement(k);e.controls=true;e.autoplay=true;e.preload='metadata';e.src=u}
e.onerror=()=>{pvm.innerHTML='<p class=empty>Cannot preview this file in the browser. Try downloading it.</p>'};
pvt.textContent=n;pvm.replaceChildren(e);pvOpen(n);pv.hidden=false}
function pvRow(b){const r=b.closest('.row');view(r.dataset.fn,r.dataset.pv)}
function closePv(){pv.hidden=true;const e=pvm.firstChild;if(e&&e.pause){e.pause();e.removeAttribute('src');e.load()}pvm.replaceChildren()}
pv.onclick=e=>{if(e.target==pv)closePv()};document.getElementById('pvx').onclick=closePv;
// selection: click toggles a row in select mode; Shift+click (desktop) enters select mode and sets the whole range since the last clicked row
let anchor=null;
list.addEventListener('mousedown',e=>{if(e.shiftKey)e.preventDefault()});  // no text selection on Shift+click
list.addEventListener('click',e=>{if(e.target.closest('.act,.ren,.pbadge'))return;const r=e.target.closest('.row');if(!r)return;
const c=r.querySelector('input.rsel'),box=e.target==c;
if(!selMode&&!e.shiftKey){if(r.classList.contains('pv'))view(r.dataset.fn,r.dataset.pv);return}
if(!selMode)setSelMode(true);
if(!box)c.checked=!c.checked;  // a click on the checkbox itself has already toggled it
if(e.shiftKey&&anchor&&anchor!=r&&!anchor.hidden){const vis=[...list.querySelectorAll('.row:not([hidden])')],a=vis.indexOf(anchor),b=vis.indexOf(r);
vis.slice(Math.min(a,b),Math.max(a,b)+1).forEach(x=>{x.querySelector('input.rsel').checked=c.checked})}
anchor=r;updateBulk()});
const BASE={{base|tojson}},pb=document.getElementById('pb'),mn=document.getElementById('menu'),E=id=>document.getElementById(id);
let pbRow=null;const ts=s=>(s||'').slice(0,16).replace('T',' ');
function pubUrl(p){return BASE+(p.pw?'file/protected/access?id=':'file?id=')+encodeURIComponent(p.id)}
function pubOpen(r){const p=JSON.parse(r.dataset.pub||'null');pbRow=r;
E('pbt').textContent=(p?'Published · ':'Publish · ')+r.dataset.fn;
E('pbmime').checked=!!(p&&p.mime);E('pbname').checked=!!(p&&p.name);
E('pbexp').checked=!!(p&&p.end);E('pbend').value=p&&p.end?p.end.slice(0,16):'';
E('pbpw').checked=!!(p&&p.pw);E('pbpass').value='';E('pbpass').placeholder=p&&p.pw?'Leave blank to keep the current password':'Password';
E('pblink').hidden=!p;E('pbun').hidden=!p;E('pbgo').textContent=p?'Save changes':'Publish';
if(p){E('pburl').value=pubUrl(p);E('pbinfo').textContent=(p.start?'Published '+ts(p.start):'Published')+(p.end?' · expires '+ts(p.end):'')}
pbSync();pb.hidden=false}
function pbSync(){E('pbendw').hidden=!E('pbexp').checked;E('pbpassw').hidden=!E('pbpw').checked}
function setPub(r,d){const p=d&&d.isPublished?{id:d.publicAccessId,pw:!!d.publicIsPasswordProtected,start:d.publicAccessStartTime,end:d.publicAccessEndTime,mime:!!d.serveMimeType,name:!!d.serveFileName}:null;
r.dataset.pub=p?JSON.stringify(p):'';
const b=r.querySelector('[data-act=pub]');b.classList.toggle('on',!!p);b.title=p?'Manage publishing':'Publish';
[r,tl[r.dataset.i]].forEach(e=>{if(!e)return;const x=e.querySelector('.pbadge');x.hidden=!p;x.classList.toggle('lock',!!(p&&p.pw))});syncPv()}
async function pubSave(){const r=pbRow,p=JSON.parse(r.dataset.pub||'null'),pw=E('pbpass').value,prot=E('pbpw').checked,ex=E('pbexp').checked,end=ex?E('pbend').value:'';
if(ex&&!end){alert('Pick an expiry date and time');return}
if(end&&new Date(end)<new Date()&&!confirm('This expiry is in the past, so the link would be expired immediately. Continue?'))return;
if(prot&&!pw&&!(p&&p.pw)){alert('Enter a password');return}
E('pbgo').disabled=true;
const x=await fetch('/publish',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({name:r.dataset.fn,mime:E('pbmime').checked,fname:E('pbname').checked,end:end,protect:prot,password:pw})});
E('pbgo').disabled=false;
if(x.status==401){location='/files';return}
if(!x.ok){alert(await x.text()||'Publish failed');return}
setPub(r,await x.json());pubOpen(r)}
async function pubUn(){const r=pbRow;if(!confirm('Unpublish this file? The public link will stop working.'))return;
const x=await fetch('/unpublish',{method:'POST',headers:{'X-File-Name':encodeURIComponent(r.dataset.fn)}});
if(x.status==401){location='/files';return}
if(!x.ok){alert(await x.text()||'Unpublish failed');return}
setPub(r,null);pubOpen(r)}
async function pubCopy(){const u=E('pburl');u.select();try{await navigator.clipboard.writeText(u.value)}catch(e){document.execCommand('copy')}
const b=E('pbcp');b.classList.add('ok');setTimeout(()=>b.classList.remove('ok'),1200)}
function openMenu(b){const r=b.closest('.row');mn.replaceChildren();
r.querySelectorAll('.act [data-act]').forEach(a=>{const i=document.createElement('button'),s=document.createElement('span');
i.className='mi'+(a.dataset.act=='del'?' danger':'');i.innerHTML=a.innerHTML;s.textContent=a.title;i.append(s);
i.onclick=()=>{closeMenu();a.click()};mn.append(i)});
const R=b.getBoundingClientRect();mn.hidden=false;
mn.style.right=(innerWidth-R.right)+'px';mn.style.top=Math.max(8,Math.min(R.bottom+4,innerHeight-mn.offsetHeight-8))+'px'}
let toSrv=false;const ldt=E('ldt');if(ldt){try{toSrv=sessionStorage.getItem('bunny-ldl')=='1'}catch(e){}ldt.checked=toSrv;
ldt.onchange=()=>{toSrv=ldt.checked;try{sessionStorage.setItem('bunny-ldl',toSrv?'1':'')}catch(e){}}}
document.addEventListener('click',e=>{const a=toSrv&&e.target.closest('a[href^="/download?name="]');if(!a)return;
e.preventDefault();ldl(decodeURIComponent(a.getAttribute('href').split('name=')[1]),a)},true);
async function ldl(n,b){if(!n||b.dataset.busy)return;b.dataset.busy=1;b.style.opacity=.6;
try{const x=await fetch('/download-local?name='+encodeURIComponent(n),{method:'POST'});
if(x.status==401){location='/files';return}
if(!x.ok){alert(await x.text()||'Local download failed');return}
b.classList.add('ok');setTimeout(()=>b.classList.remove('ok'),1500)}
catch(e){alert('Local download failed')}finally{delete b.dataset.busy;b.style.opacity=''}}
function closeMenu(){mn.hidden=true}
addEventListener('click',e=>{if(!e.target.closest('#menu,.more'))closeMenu()});
addEventListener('scroll',closeMenu,true);addEventListener('resize',closeMenu);
pb.onclick=e=>{if(e.target==pb)pb.hidden=true};E('pbx').onclick=()=>{pb.hidden=true};
let pvCur=null;
function pvOpen(n){pvCur=rows.find(r=>r.dataset.fn==n)||null;E('pvdl').href='/download?name='+encodeURIComponent(n);syncPv()}
function syncPv(){if(!pvCur)return;const on=!!pvCur.dataset.pub;E('pvpb').classList.toggle('on',on);E('pvpbl').textContent=on?'Published':'Publish'}
E('pvpb').onclick=()=>{if(pvCur)pubOpen(pvCur)};
E('pvdel').onclick=()=>{if(pvCur)del(pvCur.querySelector('[data-act=del]'))};
E('pvrn').onclick=()=>{if(!pvCur)return;const old=pvCur.dataset.fn,v0=pvCur.dataset.safe||old,t=E('pvt'),i=document.createElement('input'),dot=v0.lastIndexOf('.');let done=false;
i.value=v0;i.className='ren';t.replaceWith(i);i.focus();i.setSelectionRange(0,dot>0?dot:v0.length);
const fin=async save=>{if(done)return;done=true;const v=i.value.trim();i.replaceWith(t);if(!save||!v||v==old)return;
const n=await doRename(old,v);if(n){try{sessionStorage.setItem('bunny-open',n)}catch(e){}location.reload()}};
i.onkeydown=e=>{if(e.key=='Enter')fin(true);if(e.key=='Escape'){e.stopPropagation();fin(false)}};i.onblur=()=>fin(false)};
// Escape closes only the topmost layer: menu, then publish dialog, then preview
addEventListener('keydown',e=>{if(e.key!='Escape')return;if(!mn.hidden)closeMenu();else if(!pb.hidden)pb.hidden=true;else if(!pv.hidden)closePv();else if(!bulk.hidden)clearSel();else if(selMode)setSelMode(false)});
// after a rename from the preview the page reloads; reopen the preview of the renamed file
try{const o=sessionStorage.getItem('bunny-open');if(o){sessionStorage.removeItem('bunny-open');const r=rows.find(x=>x.dataset.fn==o);if(r&&r.dataset.pv)view(o,r.dataset.pv)}}catch(e){}
// bulk actions (list view): selection = ticked rows that are currently visible
function selRows(){return rows.filter((r,i)=>!r.hidden&&sels[i].checked)}
function updateBulk(){const n=selRows().length,vis=rows.filter(r=>!r.hidden).length;
bulk.hidden=n==0||mode!='list';bcnt.textContent=n+' selected';
sa.hidden=!selMode||mode!='list';sa.checked=n>0&&n==vis;sa.indeterminate=n>0&&n<vis;selbtn.hidden=mode!='list';
document.body.classList.toggle('bulkon',!bulk.hidden);document.body.classList.toggle('selmode',selMode&&mode=='list')}
function setSelMode(on){selMode=on;anchor=null;if(!on)sels.forEach(c=>{c.checked=false});selbtn.classList.toggle('on',on);
document.getElementById('sbl').textContent=on?'Done':'Select';updateBulk()}
selbtn.onclick=()=>setSelMode(!selMode);
sa.onchange=()=>{rows.forEach((r,i)=>{sels[i].checked=sa.checked&&!r.hidden});updateBulk()};
function clearSel(){sels.forEach(c=>{c.checked=false});updateBulk()}
E('bx').onclick=clearSel;E('bdl').onclick=()=>bulkDl();E('bdel').onclick=()=>bulkDel();
function bulkDl(){const sel=selRows();if(!sel.length)return;
if(toSrv){bulkSrv(sel);return}
if(sel.length==1){location.href='/download?name='+encodeURIComponent(sel[0].dataset.fn);return}
const fm=document.createElement('form'),i=document.createElement('input');fm.method='post';fm.action='/bulk-download';
i.type='hidden';i.name='names';i.value=JSON.stringify(sel.map(r=>r.dataset.fn));fm.append(i);document.body.append(fm);fm.submit();fm.remove()}
let busy=false;
async function bulkSrv(sel){if(busy)return;busy=true;E('bdel').disabled=E('bdl').disabled=true;const fail=[];
for(let i=0;i<sel.length;i++){const n=sel[i].dataset.fn;bcnt.textContent='Saving '+(i+1)+' of '+sel.length+' on server...';
try{let x;for(let t=0;;t++){try{x=await fetch('/download-local?name='+encodeURIComponent(n),{method:'POST'});break}catch(e){if(t)throw e}}
if(x.status==401){location='/files';return}
if(!x.ok)fail.push(n+': '+(await x.text()||'failed'))}catch(e){fail.push(n+': connection to Bunny Interactive lost')}}
busy=false;E('bdel').disabled=E('bdl').disabled=false;
if(fail.length){alert('Could not save '+fail.length+' file(s) on the server: '+fail.join(' | '));updateBulk()}
else{bcnt.textContent='Saved '+sel.length+' on server';setTimeout(updateBulk,2000)}}
async function bulkDel(){if(busy)return;const sel=selRows();if(!sel.length)return;
if(!confirm('Delete '+sel.length+(sel.length==1?' file':' files')+'? This cannot be undone.'))return;
busy=true;E('bdel').disabled=E('bdl').disabled=true;const fail=[];
for(let i=0;i<sel.length;i++){bcnt.textContent='Deleting '+(i+1)+' of '+sel.length+'...';
const r=await fetch('/delete',{method:'POST',headers:{'X-File-Name':encodeURIComponent(sel[i].dataset.fn)}});
if(r.status==401){location='/files';return}
if(!r.ok)fail.push(sel[i].dataset.fn+': '+(await r.text()||'failed'))}
if(fail.length)alert('Could not delete '+fail.length+' file(s): '+fail.join(' | '));
location.reload()}
async function del(b){const n=b.dataset.n;if(!confirm('Delete "'+n+'"? This cannot be undone.'))return;
const r=await fetch('/delete',{method:'POST',headers:{'X-File-Name':encodeURIComponent(n)}});
if(r.status==401)location='/files';else if(r.ok)location.reload();else alert(await r.text()||'Delete failed')}
const saved=[];
async function upAll(fl){fl=[...fl];let ok=true;
for(let i=0;i<fl.length;i++){st.textContent='Uploading '+fl[i].name+' ('+(i+1)+'/'+fl.length+')';
if(!await up(fl[i]))ok=false}
if(saved.length){alert('These names contain characters the server cannot send, so they were saved as: '+saved.join(', '));saved.length=0}
if(ok)location.reload();else{st.textContent='Some uploads failed';bar.style.width=0}}
function up(file){return new Promise(res=>{const x=new XMLHttpRequest();
x.open('POST','/upload');x.setRequestHeader('X-File-Name',encodeURIComponent(file.name));
x.setRequestHeader('Content-Type','application/octet-stream');
x.upload.onprogress=e=>{bar.style.width=e.loaded/e.total*100+'%'};
x.onload=()=>{if(x.status==401)location='/files';
if(x.status!=200)alert(file.name+': '+(x.responseText||'Upload failed'));
const sv=x.getResponseHeader('X-Saved-As');if(x.status==200&&sv&&sv!=file.name)saved.push(file.name+' -> '+sv);res(x.status==200)};
x.onerror=()=>{alert(file.name+': Upload failed');res(false)};x.send(file)})}
</script>"""


SW_JS = r"""const C = 'bunny-v2-ICONV', OFF = '/offline', SH = 'bunny-share';
self.addEventListener('install', e => { e.waitUntil(caches.open(C).then(c => c.add(OFF))); self.skipWaiting(); });
self.addEventListener('activate', e => e.waitUntil(
  caches.keys().then(k => Promise.all(k.filter(x => x != C && x != SH).map(x => caches.delete(x)))).then(() => clients.claim())));
// files shared to the app (Web Share Target): park them in the cache, the page then uploads them with the normal session
async function handleShare(req) {
  const files = (await req.formData()).getAll('files').filter(f => typeof f != 'string');
  await caches.delete(SH);
  const c = await caches.open(SH);
  for (let i = 0; i < files.length; i++)
    await c.put('/share-file/' + i, new Response(files[i], {headers: {'X-Name': encodeURIComponent(files[i].name), 'Content-Type': files[i].type || 'application/octet-stream'}}));
  return Response.redirect('/share-receive?n=' + files.length, 303);
}
// pages are never cached (file lists and sessions must stay live); only an offline fallback is served
self.addEventListener('fetch', e => {
  const p = new URL(e.request.url).pathname;
  if (e.request.method == 'POST' && p == '/share') { e.respondWith(handleShare(e.request)); return; }
  if (e.request.mode == 'navigate' && !/^\/(download|stream)/.test(p))
    e.respondWith(fetch(e.request).catch(() => caches.match(OFF)));
});
"""

OFFLINE = """<div class=card><div class=brand><span class=dot><svg viewBox="0 0 256 256">{{logo|safe}}</svg></span>Bunny Interactive</div>
<h1>You're offline</h1><p class=sub>Check your connection and try again.</p>
<button class=btn onclick="location.reload()">Retry</button></div>"""


SHARE = """<div class=card style="max-width:460px"><div class=brand><span class=dot><svg viewBox="0 0 256 256">{{logo|safe}}</svg></span>Bunny Interactive</div>
<h1>Shared files</h1><p class=sub id=ssub>Preparing...</p><div class=sl id=sl></div>
<div class=sact id=sact hidden><button class="btn ghost" id=sretry>Retry failed</button><a class=btn href=/files>Open files</a></div></div>
<script>
const n=+new URLSearchParams(location.search).get('n')||0,sl=document.getElementById('sl'),ssub=document.getElementById('ssub'),sact=document.getElementById('sact'),sretry=document.getElementById('sretry'),items=[];
function row(it){const d=document.createElement('div');d.className='si';d.innerHTML='<div class=nm></div><progress value=0 max=100></progress><div class=ss>Waiting</div>';
d.firstChild.textContent=it.name;it.bar=d.children[1];it.st=d.children[2];sl.append(d)}
function send(it){return new Promise(res=>{const x=new XMLHttpRequest();x.open('POST','/upload');
x.setRequestHeader('X-File-Name',encodeURIComponent(it.name));x.setRequestHeader('Content-Type','application/octet-stream');
x.upload.onprogress=e=>{it.bar.value=e.loaded/e.total*100};
x.onload=()=>{if(x.status==200){it.bar.value=100;const sv=x.getResponseHeader('X-Saved-As');it.st.textContent=sv&&sv!=it.name?'Uploaded as '+sv:'Uploaded';it.done=true;res('ok')}
else if(x.status==401)res('auth');else{it.st.textContent=x.responseText||'Upload failed';res('fail')}};
x.onerror=()=>{it.st.textContent='Upload failed';res('fail')};it.st.textContent='Uploading...';x.send(it.blob)})}
async function run(){sact.hidden=true;let fail=0;
for(const it of items){if(it.done)continue;const r=await send(it);
if(r=='auth'){ssub.textContent='Please sign in to continue.';location.href='/login?next='+encodeURIComponent(location.pathname+location.search);return}
if(r=='fail')fail++}
if(!fail){ssub.textContent='All files uploaded.';try{await caches.delete('bunny-share')}catch(e){}sretry.hidden=true}
else{ssub.textContent=fail+(fail==1?' file':' files')+' failed.';sretry.hidden=false}
sact.hidden=false}
sretry.onclick=run;
(async()=>{try{const c=await caches.open('bunny-share');
for(let i=0;i<n;i++){const r=await c.match('/share-file/'+i);if(r){const it={name:decodeURIComponent(r.headers.get('X-Name')),blob:await r.blob()};items.push(it);row(it)}}}catch(e){}
if(!items.length){ssub.textContent='Nothing to upload.';sretry.hidden=true;sact.hidden=false;return}
ssub.textContent=items.length+(items.length==1?' file':' files')+' received';run()})();
</script>"""


@app.route("/share", methods=["GET", "POST"])
def share():  # normally intercepted by the service worker; this is only the fallback
    return redirect("/files", 303)


@app.route("/share-receive")
def share_receive():
    sid = session.get("sid")
    if not (SESS.get(sid) or auto_login(sid)):
        return redirect("/login?next=" + quote(request.full_path.rstrip("?"), safe=""))
    return page(SHARE, "auth")


@app.route("/manifest.webmanifest")
def manifest():
    return Response(json.dumps({
        "name": "Bunny Interactive", "short_name": "Bunny Interactive",
        "start_url": "/files", "scope": "/", "display": "standalone",
        "background_color": "#09090b", "theme_color": "#09090b",
        "share_target": {"action": "/share", "method": "POST", "enctype": "multipart/form-data",
                         "params": {"files": [{"name": "files", "accept": ["image/*", "video/*", "audio/*", "application/*", "text/*"]}]}},
        "id": "/?app=bunny-interactive",
        "icons": [
            {"src": f"/icon-192.png?v={ICON_V}", "sizes": "192x192", "type": "image/png", "purpose": "any"},
            {"src": f"/icon-512.png?v={ICON_V}", "sizes": "512x512", "type": "image/png", "purpose": "any"},
            {"src": f"/icon-maskable-512.png?v={ICON_V}", "sizes": "512x512", "type": "image/png", "purpose": "maskable"}]}),
        headers={"Cache-Control": "no-cache"},
        mimetype="application/manifest+json")


@app.route("/sw.js")
def sw():
    return Response(SW_JS.replace("ICONV", ICON_V), mimetype="text/javascript", headers={"Cache-Control": "no-cache"})


_NOCACHE = {"Cache-Control": "no-cache, max-age=0, must-revalidate"}


@app.route("/icon-<int:size>.png")
def icon(size):
    data = {192: ICON_192, 512: ICON_512}.get(size)
    return Response(data, mimetype="image/png", headers=_NOCACHE) if data else ("", 404)


@app.route("/icon-maskable-512.png")
def icon_maskable():
    return Response(ICON_MASK, mimetype="image/png", headers=_NOCACHE)


@app.route("/apple-touch-icon.png")
def apple_icon():
    return Response(ICON_APPLE, mimetype="image/png", headers=_NOCACHE)


@app.route("/offline")
def offline():  # rendered without flash messages so the service worker's install fetch can't consume any
    return render_template_string(LAYOUT, cls="auth", msgs=[], body=render_template_string(OFFLINE))


@app.route("/favicon.ico")
def favicon():
    return Response(FAVICON_ICO, mimetype="image/x-icon", headers=_NOCACHE)


@app.route("/")
def index():
    return redirect("/files")


@app.route("/login", methods=["GET", "POST"])
def login():
    nxt = request.values.get("next", "")
    if not (nxt.startswith("/") and not nxt.startswith("//") and "\\" not in nxt and len(nxt) < 300):
        nxt = ""
    if request.method == "POST":
        f = request.form
        body = {"license": f["license"].strip(), "hwid": hwid(f["email"]),
                "email": f["email"].strip(), "password": f["password"]}
        try:
            r = requests.get(f"{API}/api/license/login", headers={H_LOGIN: json.dumps(body)},
                             verify=VERIFY, timeout=30)
            if r.ok:
                start_session(r)
                resp = remember(redirect(nxt or "/files"), body)
                stay_forget(request.cookies.get("rt"))
                if f.get("stay"):
                    tok = stay_save({"license": body["license"], "email": body["email"], "password": body["password"]})
                    AUTO[_h(tok)] = session["sid"]
                    resp.set_cookie("rt", tok, max_age=STAY_DAYS * 86400, httponly=True, samesite="Lax")
                else:
                    resp.delete_cookie("rt")
                return resp
            flash(reason(r))
        except Exception as e:
            flash(str(e))
    return page(LOGIN, "auth", lic=request.form.get("license") or request.cookies.get("lic", ""),
                em=request.form.get("email") or request.cookies.get("em", ""), nxt=nxt)


@app.route("/register", methods=["GET", "POST"])
def register():
    if request.method == "POST":
        f = request.form
        body = {"license": f["license"].strip(), "hwid": hwid(f["email"]),
                "email": f["email"].strip(), "username": f["username"].strip(),
                "password": f["password"]}
        try:
            r = requests.get(f"{API}/api/license/register", headers={H_REGISTER: json.dumps(body)},
                             verify=VERIFY, timeout=30)
            if r.ok:
                start_session(r)
                return remember(redirect("/files"), body)
            flash(reason(r))
        except Exception as e:
            flash(str(e))
    return page(REGISTER, "auth")


@app.route("/logout")
def logout():
    drop()
    stay_forget(request.cookies.get("rt"))
    resp = redirect("/login")
    resp.delete_cookie("rt")
    return resp


@app.route("/files")
def files():
    try:
        r = api("GET", "/api/read")
    except AuthError:
        return redirect("/login")
    items = []
    if r.ok:
        for d in r.json():
            low = {k.lower(): v for k, v in d.items()}
            pv = preview(str(low.get("filename", "")))
            size = low["filesize"] if isinstance(low.get("filesize"), int) else -1
            pub = None
            if low.get("ispublished"):
                pub = {"id": low.get("publicaccessid"), "pw": bool(low.get("publicispasswordprotected")),
                       "start": low.get("publicaccessstarttime"), "end": low.get("publicaccessendtime"),
                       "mime": bool(low.get("servemimetype")), "name": bool(low.get("servefilename"))}
            items.append({"name": low.get("filename", "?"), "size": human(low.get("filesize")),
                          "by": low.get("uploadername", ""), "kind": kind(str(low.get("filename", ""))),
                          "when": str(low.get("uploadtime", ""))[:16].replace("T", " "),
                          "time": str(low.get("uploadtime", "")),
                          "bytes": size,
                          "pv": pv, "gal": pv in ("image", "video") and 0 <= size < GALLERY_MAX, "pub": pub,
                          "bad": STRICT_NAMES and not str(low.get("filename", "")).isascii(),
                          "safe": safe_name(str(low.get("filename", ""))),
                          "hid": str(low.get("filename", "")).lower().startswith(".bunnyc")})
    else:
        flash(reason(r))
    return page(FILES, files=items, icons=ICONS, base=API + "/")


@app.route("/download")
def download():
    name = request.args["name"]
    try:
        r = api("GET", "/api/download", headers={H_FILENAME: name}, stream=True, timeout=(30, None))
    except AuthError:
        return redirect("/login")
    if not r.ok:
        flash(reason_for(r, name))
        return redirect("/files")
    h = {"Content-Disposition": f"attachment; filename*=UTF-8''{quote(name)}"}
    if "Content-Length" in r.headers:
        h["Content-Length"] = r.headers["Content-Length"]
    return Response(stream_with_context(r.iter_content(65536)),
                    content_type="application/octet-stream", headers=h)


@app.route("/download-local", methods=["POST"])
def download_local():
    if not local_dl():
        return "Local download is not enabled", 404
    name = request.args["name"]
    dest = os.path.join(DOWNLOAD_PATH, os.path.basename(name.replace("\\", "/")))
    if os.path.basename(dest) in ("", ".", ".."):
        return "Invalid file name", 400
    tmp = f"{dest}.{secrets.token_hex(4)}.part"  # unique, so a repeated request never writes into the same file
    try:
        for attempt in range(3):  # the server sometimes aborts a download midway; start over (no range support)
            try:
                r = api("GET", "/api/download", headers={H_FILENAME: name}, stream=True, timeout=(30, None))
            except AuthError:
                return "", 401
            if not r.ok:
                return reason_for(r, name), 502
            try:
                with open(tmp, "wb") as fh:
                    for chunk in r.iter_content(65536):
                        fh.write(chunk)
                break
            except requests.RequestException:
                if attempt == 2:
                    raise
            finally:
                r.close()
        os.replace(tmp, dest)
    except Exception as e:
        return f"Save failed: {e}", 500
    finally:
        try:
            os.remove(tmp)  # leftover of a failed attempt; gone after a successful replace
        except OSError:
            pass
    return {"saved": dest, "size": os.path.getsize(dest)}


@app.route("/stream")
def stream():
    name = request.args.get("name", "")
    try:
        r = api("GET", "/api/download", headers={H_FILENAME: name}, stream=True, timeout=(30, None))
    except AuthError:
        return "", 401
    if not r.ok:
        return reason_for(r, name), 400
    total = int(r.headers.get("Content-Length") or 0)
    start, end, status = 0, total - 1, 200
    m = re.match(r"bytes=(\d*)-(\d*)$", request.headers.get("Range", "")) if total else None
    if m and (m[1] or m[2]):
        if m[1]:
            start = int(m[1])
            if m[2]:
                end = min(int(m[2]), end)
        else:
            start = max(total - int(m[2]), 0)
        if start > end:
            r.close()
            return "", 416, {"Content-Range": f"bytes */{total}"}
        status = 206

    def gen():  # upstream has no range support: skip bytes up to `start`, stop after `end`
        skip, left = start, (end - start + 1) if total else float("inf")
        try:
            for chunk in r.iter_content(262144):
                if skip:
                    if len(chunk) <= skip:
                        skip -= len(chunk)
                        continue
                    chunk, skip = chunk[skip:], 0
                if len(chunk) >= left:
                    yield chunk[:int(left)]
                    return
                left -= len(chunk)
                yield chunk
        finally:
            r.close()

    h = {"Accept-Ranges": "bytes", "Content-Disposition": "inline",
         "X-Content-Type-Options": "nosniff", "Content-Security-Policy": "sandbox"}
    if total:
        h["Content-Length"] = str(end - start + 1)
    if request.args.get("v"):  # versioned URL (gallery): let the browser cache it
        h["Cache-Control"] = "private, max-age=86400"
    if status == 206:
        h["Content-Range"] = f"bytes {start}-{end}/{total}"
    return Response(stream_with_context(gen()), status=status, headers=h,
                    content_type=mimetypes.guess_type(name)[0] or "application/octet-stream")


@app.route("/rename", methods=["POST"])
def rename():
    old = unquote(request.headers.get("X-File-Name", ""))
    new = unquote(request.headers.get("X-New-Name", ""))
    if not old or not new:
        return "Missing file name", 400
    if STRICT_NAMES and not new.isascii():
        return safe_name(new), 422
    try:
        r = api("GET", "/api/rename",
                headers={H_RENAME: json.dumps({"fileNameOld": old, "fileNameNew": new})})
    except AuthError:
        return "", 401
    return ("", 200) if r.ok else (reason(r), 400)


@app.route("/publish", methods=["POST"])
def publish():
    j = request.get_json(silent=True) or {}
    name = j.get("name", "")
    if not name:
        return "Missing file name", 400
    body = {"fileName": name, "serveMimeType": bool(j.get("mime")), "serveFileName": bool(j.get("fname")),
            "isPasswordProtected": bool(j.get("protect")), "passwordHash": ""}
    end = j.get("end") or ""
    if end:
        if not re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d(:\d\d)?", end):
            return "Invalid expiry time", 400
        body[END_KEY] = end if len(end) > 16 else end + ":00"
    if body["isPasswordProtected"] and j.get("password"):  # blank = keep the current password
        body["passwordHash"] = hashlib.sha256(j["password"].encode()).hexdigest()
    try:
        r = api("GET", "/api/publish", headers={H_PUBLISH: json.dumps(body)})
    except AuthError:
        return "", 401
    return Response(r.text, mimetype="application/json") if r.ok else (reason(r), 400)


@app.route("/unpublish", methods=["POST"])
def unpublish():
    name = unquote(request.headers.get("X-File-Name", ""))
    if not name:
        return "Missing file name", 400
    try:
        r = api("GET", "/api/unpublish", headers={H_FILENAME: name})
    except AuthError:
        return "", 401
    return Response(r.text, mimetype="application/json") if r.ok else (reason(r), 400)


class _Sink:  # unseekable write target for streaming zipfile output
    def __init__(self):
        self.parts = []

    def write(self, b):
        self.parts.append(bytes(b))
        return len(b)

    def flush(self):
        pass

    def take(self):
        data, self.parts = b"".join(self.parts), []
        return data


@app.route("/bulk-download", methods=["POST"])
def bulk_download():
    try:
        names = json.loads(request.form.get("names", "[]"))
    except ValueError:
        names = []
    names = [n for n in names if isinstance(n, str) and n] if isinstance(names, list) else []
    if not names:
        return "No files selected", 400
    skipped, opened, it = [], None, iter(names)
    for name in it:  # open the first available file now, so auth/server errors can still redirect
        try:
            r = api("GET", "/api/download", headers={H_FILENAME: name}, stream=True, timeout=(30, None))
        except AuthError:
            return redirect("/login")
        if r.ok:
            opened = (name, r)
            break
        r.close()
        skipped.append(name)
    if not opened:
        flash("None of the selected files could be downloaded")
        return redirect("/files")

    def gen():
        sink, current = _Sink(), opened
        z = zipfile.ZipFile(sink, "w", zipfile.ZIP_STORED, allowZip64=True)
        pending = it
        while current:
            name, r = current
            try:
                safe = name.replace("\\", "_").replace("/", "_")
                info = zipfile.ZipInfo(safe if safe.strip(".") else "_" + safe, time.localtime()[:6])
                info.compress_type = zipfile.ZIP_STORED
                with z.open(info, "w", force_zip64=True) as dest:
                    for chunk in r.iter_content(262144):
                        dest.write(chunk)
                        data = sink.take()
                        if data:
                            yield data
            finally:
                r.close()
            current = None
            for nxt in pending:
                try:
                    r2 = api("GET", "/api/download", headers={H_FILENAME: nxt}, stream=True, timeout=(30, None))
                except AuthError:
                    skipped.append(nxt)
                    skipped.extend(pending)
                    break
                if r2.ok:
                    current = (nxt, r2)
                    break
                r2.close()
                skipped.append(nxt)
        if skipped:
            z.writestr("_skipped.txt", "These files could not be downloaded:\r\n" + "\r\n".join(skipped) + "\r\n")
        z.close()
        data = sink.take()
        if data:
            yield data

    fname = f"bunny-{time.strftime('%Y%m%d-%H%M')}.zip"
    return Response(stream_with_context(gen()), mimetype="application/zip",
                    headers={"Content-Disposition": f"attachment; filename=\"{fname}\"", "X-Accel-Buffering": "no"})


@app.route("/delete", methods=["POST"])
def delete():
    name = unquote(request.headers.get("X-File-Name", ""))
    if not name:
        return "Missing file name", 400
    try:
        r = api("GET", "/api/delete", headers={H_FILENAME: name})
    except AuthError:
        return "", 401
    return ("", 200) if r.ok else (reason(r), 400)


@app.route("/upload", methods=["POST"])
def upload():
    name = unquote(request.headers.get("X-File-Name", ""))
    if not name:
        return "Missing file name", 400
    if STRICT_NAMES and not name.isascii():
        name = safe_name(name)
    name = fit_name(name)
    boundary = secrets.token_hex(16)
    ascii_name = name.encode("ascii", "replace").decode().replace('"', "_")
    head = (f'--{boundary}\r\nContent-Disposition: form-data; name="file"; filename="{ascii_name}"; '
            f"filename*=UTF-8''{quote(name)}\r\nContent-Type: application/octet-stream\r\n\r\n").encode()
    tail = f"\r\n--{boundary}--\r\n".encode()

    def body():
        yield head
        while chunk := request.stream.read(65536):
            yield chunk
        yield tail

    try:
        r = api("POST", "/api/upload", data=body(), timeout=(30, None), headers={
            "File-Size": str(request.content_length or 0),
            "Content-Type": f"multipart/form-data; boundary={boundary}"})
    except AuthError:
        return "", 401
    return ("", 200, {"X-Saved-As": name}) if r.ok else (reason(r), 400)


# --- icons (PNG/ICO, base64): rounded 'any' icons, full-bleed maskable + Apple touch icon, multi-size favicon ---
ICON_192 = base64.b64decode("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")
ICON_512 = base64.b64decode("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")
ICON_MASK = base64.b64decode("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")
ICON_APPLE = base64.b64decode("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")
FAVICON_ICO = base64.b64decode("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")
ICON_V = hashlib.sha1(ICON_192 + ICON_512 + ICON_MASK + ICON_APPLE + FAVICON_ICO).hexdigest()[:8]  # changes whenever an icon changes
app.jinja_env.globals["iv"] = ICON_V
app.jinja_env.globals["local_dl"] = local_dl
