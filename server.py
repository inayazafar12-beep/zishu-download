#!/usr/bin/env python3
"""Zishu Download - all-in-one public media downloader.

Pinterest, Instagram, Facebook, YouTube and TikTok:
full videos, short videos (Reels / Shorts), images and song/audio.

Run:  pip install -r requirements.txt && python3 server.py
Then open http://localhost:8000
Only public content works. Download only what you own or have
permission to use. Not affiliated with any platform.
"""
import hashlib
import hmac
import html as html_mod
import json
import os
import re
import shutil
import ssl
import sys
import subprocess
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
import urllib.parse
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

# Allow running with yt-dlp installed in a local folder (used on Muse VM)
for p in (Path.home() / "workspace/tools/pylibs",):
    if p.exists() and str(p) not in sys.path:
        sys.path.insert(0, str(p))

import yt_dlp  # noqa: E402

HERE = Path(__file__).resolve().parent
PORT = int(os.environ.get("PORT", "8000"))
INSECURE = os.environ.get("INSECURE_SSL") == "1"  # only for proxied dev VMs
HAS_FFMPEG = bool(shutil.which("ffmpeg"))
# Private site: set ACCESS_PIN in the server environment. When set,
# every page/API/download needs the PIN (login cookie). When unset,
# the site stays open (local testing).
ACCESS_PIN = os.environ.get("ACCESS_PIN", "").strip()
AUTH_COOKIE = "zishu_auth"
# Brute-force guard: lock an IP out after repeated wrong PINs.
LOGIN_FAILS = {}  # ip -> (count, locked_until_epoch)
LOGIN_PAGE = """<!DOCTYPE html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="robots" content="noindex, nofollow">
<title>Zishu Download - Private</title>
<style>body{font-family:system-ui,sans-serif;background:#F3F7FF;color:#172B4D;
display:flex;align-items:center;justify-content:center;min-height:100vh;margin:0}
.card{background:#fff;padding:32px 28px;border-radius:20px;box-shadow:0 10px 40px rgba(36,87,230,.15);
width:min(92vw,360px);text-align:center}h1{font-size:24px;margin:0 0 8px}
p{color:#5a6b8a;margin:0 0 20px}input{width:100%;box-sizing:border-box;padding:14px;
font-size:20px;text-align:center;letter-spacing:6px;border:2px solid #d7e3fb;border-radius:12px}
button{width:100%;margin-top:14px;padding:14px;font-size:17px;font-weight:700;color:#fff;
background:#2457E6;border:0;border-radius:12px;cursor:pointer}
.err{color:#d92d20;margin-top:12px;display:none}</style></head>
<body><form class="card" method="POST" action="/login">
<h1>Zishu Download</h1><p>This is a private website.<br>Enter your PIN to continue.</p>
<input name="pin" type="password" inputmode="numeric" autocomplete="current-password"
placeholder="PIN" autofocus required>
<button type="submit">Unlock</button>
<div class="err" id="err">Wrong PIN. Try again.</div></form>
<script>if(new URLSearchParams(location.search).get('wrong'))document.getElementById('err').style.display='block'</script>
</body></html>"""
MAX_MERGE_BYTES = 250 * 1024 * 1024  # guard for merged / converted downloads
UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/120.0 Safari/537.36")

# Image files may only be streamed from these platform CDNs (SSRF guard).
IMAGE_CDN_SUFFIXES = (
    "pinimg.com", "cdninstagram.com", "fbcdn.net", "ytimg.com",
    "tiktokcdn.com", "tiktokcdn-us.com", "muscdn.com",
)

CONTENT_TYPES = {
    "mp4": "video/mp4", "webm": "video/webm", "mov": "video/quicktime",
    "m4a": "audio/mp4", "mp3": "audio/mpeg", "opus": "audio/opus",
    "ogg": "audio/ogg", "jpg": "image/jpeg", "jpeg": "image/jpeg",
    "png": "image/png", "webp": "image/webp", "gif": "image/gif",
}


def platform_of(url: str):
    host = (urllib.parse.urlparse(url).hostname or "").lower()
    if host.endswith("instagram.com"):
        return "Instagram"
    if host.endswith(("facebook.com", "fb.watch", "fb.com")):
        return "Facebook"
    if host.endswith("tiktok.com"):
        return "TikTok"
    if host.endswith(("youtube.com", "youtu.be", "youtube-nocookie.com")):
        return "YouTube"
    if host == "pin.it" or re.fullmatch(r"([a-z0-9-]+\.)?pinterest\.[a-z.]+", host):
        return "Pinterest"
    return None


def _deno_path():
    found = shutil.which("deno")
    if found:
        return found
    # pip-installed deno script may live next to the python executable
    for cand in (Path(sys.executable).parent / "deno",
                 Path.home() / ".local" / "bin" / "deno"):
        if cand.exists():
            return str(cand)
    return None


def base_opts():
    opts = {
        "quiet": True,
        "no_warnings": True,
        "socket_timeout": 30,
        "nocheckcertificate": INSECURE,
        "noplaylist": True,
        # Photo posts / image pins have no video formats; still return
        # their info (thumbnail = the image) instead of raising.
        "ignore_no_formats_error": True,
    }
    # YouTube needs a JS runtime to solve its player challenges;
    # without one, formats come back empty on servers.
    deno = _deno_path()
    if deno:
        opts["js_runtimes"] = {"deno": {"path": deno}}
    return opts


def _extract_once(url: str, opts):
    with yt_dlp.YoutubeDL(opts) as ydl:
        info = ydl.extract_info(url, download=False)
        # TikTok CDN returns 403 without the session cookies from extraction.
        info["_cookiejar"] = ydl.cookiejar
        return info


def _has_formats(info):
    if not info:
        return False
    entries = info.get("entries") or [info]
    return any(
        f.get("url")
        for e in entries if e
        for f in (e.get("formats") or [])
    )


# Cache extraction results so Download does not search again.
EXTRACT_CACHE = {}
EXTRACT_CACHE_TTL = 900
WINNING_CLIENT = {"clients": None}


def _yt_opts(clients):
    opts = base_opts()
    opts["socket_timeout"] = 20
    if clients:
        opts["extractor_args"] = {"youtube": {"player_client": clients}}
    return opts


IG_RESERVED = {"p", "reel", "reels", "stories", "explore", "accounts",
               "direct", "tv", "live", "about", "developer"}


def ig_username_of(url):
    """Instagram username from a profile link, @name, or plain name."""
    u = (url or "").strip()
    m = re.match(r"^@([A-Za-z0-9._]{1,30})$", u)
    if m:
        return m.group(1)
    m = re.match(r"^([A-Za-z0-9_]{1,30})$", u)
    if m:
        return m.group(1)
    m = re.search(r"instagram\.com/([A-Za-z0-9._]{1,30})/?(?:\?.*)?$", u)
    if m and m.group(1).lower() not in IG_RESERVED:
        return m.group(1)
    return None


def ig_profile_info(username):
    """Public Instagram profile DP (HD); tries both IG API hosts."""
    ctx = (ssl._create_unverified_context() if INSECURE
           else ssl.create_default_context())
    last = None
    for host in ("www.instagram.com", "i.instagram.com"):
        api = (f"https://{host}/api/v1/users/web_profile_info/"
               f"?username={urllib.parse.quote(username)}")
        req = urllib.request.Request(api, headers={
            "User-Agent": UA, "x-ig-app-id": "936619743392459",
            "Accept": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=25, context=ctx) as r:
                data = json.loads(r.read().decode("utf-8", "ignore"))
        except Exception as e:
            last = e
            continue
        user = ((data.get("data") or {}).get("user") or {})
        dp = user.get("profile_pic_url_hd") or user.get("profile_pic_url")
        if dp:
            name = user.get("full_name") or username
            return {"title": f"{name} (@{username}) - Profile DP",
                    "uploader": username, "formats": [], "_dp": True,
                    "thumbnail": dp,
                    "thumbnails": [{"url": dp, "width": 1080}]}
        last = Exception("DP not found")
    raise last or Exception("DP not found")


def extract(url: str):
    now = time.time()
    hit = EXTRACT_CACHE.get(url)
    if hit and now - hit[0] < EXTRACT_CACHE_TTL:
        return hit[1]
    username = ig_username_of(url)
    if username:
        info = ig_profile_info(username)
        EXTRACT_CACHE[url] = (now, info)
        return info
    if platform_of(url) != "YouTube":
        info = _extract_once(url, base_opts())
        EXTRACT_CACHE[url] = (now, info)
        return info
    # Race player clients in parallel; first with formats wins.
    # The winning client is tried first next time.
    groups = [[WINNING_CLIENT["clients"], ["android_vr"], ["ios"]],
              [None, ["tv"], ["web_safari"], ["mweb"], ["android"]]]
    last_error = None
    for group in groups:
        seen, todo = set(), []
        for c in group:
            key = tuple(c) if c else ()
            if key not in seen:
                seen.add(key); todo.append(c)
        with ThreadPoolExecutor(max_workers=len(todo)) as pool:
            futures = {pool.submit(_extract_once, url, _yt_opts(c)): c
                       for c in todo}
            fallback = None
            for fut in as_completed(futures):
                try:
                    info = fut.result()
                except Exception as e:
                    last_error = e
                    continue
                if not _has_formats(info):
                    last_error = last_error or Exception("No formats returned")
                    continue
                # Accept at once if rich (audio/merge qualities);
                # else keep it and see if a parallel client is richer.
                if best_audio_format(info) or len(combined_formats(info)) > 1:
                    WINNING_CLIENT["clients"] = futures[fut]
                    EXTRACT_CACHE[url] = (time.time(), info)
                    return info
                fallback = fallback or (futures[fut], info)
            if fallback:
                WINNING_CLIENT["clients"] = fallback[0]
                EXTRACT_CACHE[url] = (time.time(), fallback[1])
                return fallback[1]
    raise last_error or Exception("Extraction failed")


def quality_of(f):
    w, h = f.get("width"), f.get("height")
    if w and h:
        return min(w, h)  # vertical video: 720x1280 is "720p"
    fid = str(f.get("format_id", "")).lower()
    if fid == "hd":
        return 720
    if fid == "sd":
        return 360
    return h or w or 0


def size_mb(n):
    return round(n / 1048576, 1) if n else None


def all_entries(info):
    entries = [e for e in (info.get("entries") or []) if e]
    return entries or [info]


def combined_formats(info):
    """Direct-stream formats with both video+audio, best first."""
    out, seen = [], set()
    for entry in all_entries(info):
        fmts = [f for f in entry.get("formats", []) if f.get("url")
                and f.get("ext") in ("mp4", "webm", "mov")
                and f.get("protocol") in (None, "https", "http")]
        # Drop explicit video-only (DASH, no sound) and audio-only.
        # Unknown codecs (Instagram/Pinterest progressive) pass.
        pool = [f for f in fmts
                if f.get("vcodec") != "none" and f.get("acodec") != "none"]
        pool.sort(key=lambda f: (quality_of(f), str(f.get("vcodec") or "").startswith(("avc", "h264")), f.get("tbr") or 0), reverse=True)
        for i, f in enumerate(pool):
            q = quality_of(f)
            fid = str(f.get("format_id", "")).upper()
            if fid in ("SD", "HD"):
                label = fid + " Quality"
            elif q:
                label = f"{q}p" + (" HD" if q >= 720 else "")
            elif i == 0:
                label = "Best Quality (HD)"
            else:
                label = "Standard Quality"
            if label in seen:
                continue
            seen.add(label)
            out.append({
                "format_id": str(f.get("format_id")),
                "label": label,
                "ext": f.get("ext") or "mp4",
                "size_mb": size_mb(f.get("filesize") or f.get("filesize_approx")),
                "quality": q,
            })
        if out:
            break
    return out[:4]


def merge_formats(info):
    """YouTube-style video-only qualities, merged with audio via ffmpeg.

    Only advertised when ffmpeg exists at runtime; otherwise the site
    honestly offers only combined formats.
    """
    if not HAS_FFMPEG:
        return []
    audio = best_audio_format(info)
    audio_size = (audio.get("filesize") or audio.get("filesize_approx")) if audio else None
    by_quality = {}
    for entry in all_entries(info):
        for f in entry.get("formats", []):
            if not f.get("url") or f.get("vcodec") in (None, "none"):
                continue
            if f.get("acodec") != "none":
                continue  # combined formats are offered separately
            q = quality_of(f)
            if not q or q > 1080:
                continue
            cur = by_quality.get(q)
            # Prefer mp4 video so the merged file is a clean MP4.
            score = (str(f.get("vcodec") or "").startswith(("avc", "h264")), f.get("ext") == "mp4", f.get("tbr") or 0)
            if cur is None or score > cur[0]:
                by_quality[q] = (score, f)
    out = []
    for q in sorted(by_quality, reverse=True)[:4]:
        f = by_quality[q][1]
        vsize = f.get("filesize") or f.get("filesize_approx")
        total = (vsize + audio_size) if (vsize and audio_size) else vsize
        out.append({
            "format_id": "merge:" + str(f.get("format_id")),
            "label": f"{q}p" + (" HD" if q >= 720 else ""),
            "ext": "mp4",
            "size_mb": size_mb(total),
            "quality": q,
        })
    return out


def best_audio_format(info):
    pool = []
    for entry in all_entries(info):
        for f in entry.get("formats", []):
            if (f.get("url") and f.get("vcodec") == "none"
                    and f.get("acodec") not in (None, "none")
                    and f.get("ext") in ("m4a", "webm", "mp3", "opus", "ogg")):
                pool.append(f)
    if not pool:
        return None
    # Prefer m4a (plays everywhere), then highest bitrate.
    pool.sort(key=lambda f: (f.get("ext") == "m4a", f.get("abr") or f.get("tbr") or 0),
              reverse=True)
    return pool[0]


def audio_option(info):
    f = best_audio_format(info)
    if not f:
        return None
    if HAS_FFMPEG:
        ext, label = "mp3", "Song / Audio (MP3)"
    else:
        ext = f.get("ext") or "m4a"
        label = f"Song / Audio ({ext.upper()})"
    return {"label": label, "ext": ext,
            "size_mb": size_mb(f.get("filesize") or f.get("filesize_approx"))}


def largest_thumbnail(entry):
    thumbs = [t for t in (entry.get("thumbnails") or []) if t.get("url")]
    if thumbs:
        thumbs.sort(key=lambda t: (t.get("width") or 0) * (t.get("height") or 0))
        return thumbs[-1]["url"]
    return entry.get("thumbnail")


def image_options(info, platform, has_video):
    """Downloadable images: photo posts, carousels, pins, thumbnails."""
    images = []
    if not has_video:
        for entry in all_entries(info):
            url = largest_thumbnail(entry)
            if url and url not in [i["preview"] for i in images]:
                images.append({"preview": url})
    elif platform in ("YouTube", "Pinterest"):
        url = largest_thumbnail(info)
        if url:
            images.append({"preview": url})
    for i, img in enumerate(images):
        img["index"] = i
        if has_video:
            img["label"] = "Thumbnail Image"
        elif len(images) > 1:
            img["label"] = f"Image {i + 1}"
        elif info.get("_dp"):
            img["label"] = "Profile DP (HD)"
        else:
            img["label"] = "Image"
    return images


def scrape_og(url):
    """Fallback for pages yt-dlp cannot read: og:image / og:title only."""
    req = urllib.request.Request(url, headers={"User-Agent": UA,
                                                "Accept-Language": "en-US,en;q=0.9"})
    ctx = ssl._create_unverified_context() if INSECURE else ssl.create_default_context()
    with urllib.request.urlopen(req, timeout=30, context=ctx) as r:
        page = r.read(2000000).decode("utf-8", "ignore")

    def meta(prop):
        for tag in re.findall(r"<meta[^>]+>", page):
            if f'"{prop}"' in tag or f"'{prop}'" in tag:
                m = re.search(r'content="([^"]+)"', tag) or re.search(r"content='([^']+)'", tag)
                if m:
                    return html_mod.unescape(m.group(1))
        return None

    image = meta("og:image") or meta("twitter:image")
    if image and "pinimg.com" in image:
        # Pinterest serves the full-size original at /originals/
        image = re.sub(r"pinimg\.com/\d+x\d*/", "pinimg.com/originals/", image)
        image = re.sub(r"pinimg\.com/\d+x/", "pinimg.com/originals/", image)
    return image, meta("og:title")


def build_result(url, platform, info):
    combined = combined_formats(info)
    merged = merge_formats(info)
    # Merge qualities first when they beat the best combined quality
    # (YouTube), otherwise direct combined formats first.
    if merged and (not combined or merged[0]["quality"] > combined[0]["quality"]):
        formats = merged + [f for f in combined
                            if f["label"] not in {m["label"] for m in merged}]
    else:
        formats = combined
    formats = formats[:5]
    has_video = bool(formats)
    images = image_options(info, platform, has_video)
    preview_format = combined[0]["format_id"] if combined else None
    return {
        "platform": platform,
        "title": info.get("title") or f"{platform} {'Video' if has_video else 'Image'}",
        "thumbnail": info.get("thumbnail") or (images[0]["preview"] if images else None),
        "duration": info.get("duration"),
        "uploader": info.get("uploader") or info.get("channel"),
        "media_type": "video" if has_video else "image",
        "formats": [{k: f[k] for k in ("format_id", "label", "ext", "size_mb")}
                    for f in formats],
        "preview_format_id": preview_format,
        "audio": audio_option(info) if has_video else None,
        "images": images,
    }


def safe_title(info, fallback="download"):
    title = re.sub(r"[^A-Za-z0-9 _-]", "", info.get("title") or "")[:50].strip()
    return title or fallback


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *a):  # quiet
        pass

    def send_json(self, code, obj):
        body = json.dumps(obj).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def send_file_bytes(self, data, content_type):
        self.send_response(200)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def stream_upstream(self, upstream, filename, content_type, inline=False):
        self.send_response(200)
        self.send_header("Content-Type", content_type)
        disposition = "inline" if inline else "attachment"
        self.send_header("Content-Disposition",
                         f'{disposition}; filename="{filename}"')
        length = upstream.headers.get("Content-Length")
        if length:
            self.send_header("Content-Length", length)
        self.end_headers()
        try:
            shutil.copyfileobj(upstream, self.wfile, 262144)
        except Exception:
            pass

    def stream_process(self, cmd, filename, content_type):
        """Stream ffmpeg output to the user as it is produced."""
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE,
                                stderr=subprocess.DEVNULL)
        first = proc.stdout.read(65536)
        if not first:
            proc.wait()
            return self.send_json(502, {"error": "Download failed. Please try again."})
        self.send_response(200)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Disposition",
                         f'attachment; filename="{filename}"')
        self.end_headers()
        try:
            self.wfile.write(first)
            shutil.copyfileobj(proc.stdout, self.wfile, 262144)
        except (BrokenPipeError, ConnectionResetError):
            proc.kill()
        proc.wait()

    def stream_local_file(self, path, filename, content_type):
        self.send_response(200)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Disposition",
                         f'attachment; filename="{filename}"')
        self.send_header("Content-Length", str(path.stat().st_size))
        self.end_headers()
        try:
            with open(path, "rb") as fh:
                shutil.copyfileobj(fh, self.wfile, 262144)
        except (BrokenPipeError, ConnectionResetError):
            pass

    def open_upstream(self, url, headers, cookiejar=None):
        # Fetch through yt-dlp's networking layer: plain urllib gets
        # truncated responses from some CDNs (e.g. pinimg), yt-dlp's
        # client does not, and it carries extraction cookies (TikTok).
        headers = dict(headers or {})
        headers.setdefault("User-Agent", UA)
        ydl = yt_dlp.YoutubeDL({
            "quiet": True, "no_warnings": True,
            "nocheckcertificate": INSECURE, "socket_timeout": 60,
            "http_headers": headers,
        })
        if cookiejar is not None:
            ydl.cookiejar = cookiejar
        return ydl.urlopen(url)

    # ---- private PIN auth -------------------------------------------
    def _auth_token(self):
        return hmac.new(ACCESS_PIN.encode(), b"zishu-download-auth",
                        hashlib.sha256).hexdigest()

    def is_authed(self):
        if not ACCESS_PIN:
            return True
        cookies = {}
        for part in (self.headers.get("Cookie") or "").split(";"):
            if "=" in part:
                k, v = part.strip().split("=", 1)
                cookies[k] = v
        return hmac.compare_digest(cookies.get(AUTH_COOKIE, ""),
                                   self._auth_token())

    def require_auth_page(self):
        self.send_file_bytes(LOGIN_PAGE.encode(), "text/html; charset=utf-8")

    def handle_login(self):
        ip = self.client_address[0] if self.client_address else "?"
        count, locked_until = LOGIN_FAILS.get(ip, (0, 0))
        if time.time() < locked_until:
            self.send_response(429)
            self.send_header("Content-Type", "text/plain; charset=utf-8")
            self.end_headers()
            self.wfile.write(b"Too many wrong PINs. Wait 10 minutes and try again.")
            return
        try:
            length = int(self.headers.get("Content-Length", 0))
            form = urllib.parse.parse_qs(
                self.rfile.read(length).decode("utf-8", "ignore"))
            pin = (form.get("pin") or [""])[0].strip()
        except Exception:
            pin = ""
        if ACCESS_PIN and hmac.compare_digest(pin, ACCESS_PIN):
            LOGIN_FAILS.pop(ip, None)
            self.send_response(303)
            self.send_header("Location", "/")
            self.send_header(
                "Set-Cookie",
                f"{AUTH_COOKIE}={self._auth_token()}; Path=/; "
                "HttpOnly; SameSite=Lax; Max-Age=2592000")
            self.end_headers()
        else:
            count += 1
            LOGIN_FAILS[ip] = (count, time.time() + 600 if count >= 5 else 0)
            if count >= 5:
                LOGIN_FAILS[ip] = (0, time.time() + 600)
            self.send_response(303)
            self.send_header("Location", "/?wrong=1")
            self.end_headers()

    # ---- routes ------------------------------------------------------
    def do_GET(self):
        parsed = urllib.parse.urlparse(self.path)
        if parsed.path == "/health":
            return self.send_json(200, {"ok": True, "ffmpeg": HAS_FFMPEG,
                                        "private": bool(ACCESS_PIN)})
        if parsed.path == "/robots.txt":
            return self.send_file_bytes(
                b"User-agent: *\nDisallow: /\n", "text/plain; charset=utf-8")
        if not self.is_authed():
            return self.require_auth_page()
        if parsed.path in ("/", "/index.html"):
            self.send_file_bytes((HERE / "index.html").read_bytes(),
                                 "text/html; charset=utf-8")
        elif parsed.path in ("/icon.png", "/favicon.ico"):
            self.send_file_bytes((HERE / "icon.png").read_bytes(), "image/png")
        elif parsed.path == "/api/download":
            self.handle_download(urllib.parse.parse_qs(parsed.query))
        else:
            self.send_json(404, {"error": "Not found"})

    def do_POST(self):
        if urllib.parse.urlparse(self.path).path == "/login":
            return self.handle_login()
        if not self.is_authed():
            return self.send_json(401, {"error": "Private website. Enter the PIN first."})
        if urllib.parse.urlparse(self.path).path != "/api/info":
            return self.send_json(404, {"error": "Not found"})
        try:
            length = int(self.headers.get("Content-Length", 0))
            url = (json.loads(self.rfile.read(length) or b"{}").get("url") or "").strip()
        except Exception:
            return self.send_json(400, {"error": "Invalid request."})
        platform = platform_of(url)
        if not platform and ig_username_of(url):
            platform = "Instagram"
        if not platform:
            return self.send_json(400, {"error":
                "Paste a Pinterest, Instagram, Facebook, YouTube or TikTok link, "
                "or an Instagram username for profile DP."})
        info, extract_error = None, None
        try:
            info = extract(url)
        except Exception as e:  # fall through to og:image scrape
            extract_error = str(e).lower()
        if info is not None:
            result = build_result(url, platform, info)
            if result["formats"] or result["images"]:
                return self.send_json(200, result)
        # Fallback: page preview image (image pins / photo posts).
        try:
            image, title = scrape_og(url)
        except Exception:
            image, title = None, None
        if image:
            return self.send_json(200, {
                "platform": platform,
                "title": title or f"{platform} Image",
                "thumbnail": image, "duration": None, "uploader": None,
                "media_type": "image", "formats": [],
                "preview_format_id": None, "audio": None,
                "images": [{"index": 0, "label": "Image", "preview": image}],
            })
        if "instagram.com/stories/" in url:
            return self.send_json(422, {"error":
                "Instagram Story download needs an Instagram login, "
                "so it cannot be downloaded here. Public reels, posts, "
                "photos and profile DP work."})
        msg = extract_error or ""
        if any(k in msg for k in ("login", "private", "sign in", "not a bot", "age")):
            err = ("This content is private or needs a login. "
                   "Only public videos, images and songs can be downloaded.")
        else:
            err = "Nothing found at this link. Check the link and try again."
        self.send_json(422, {"error": err})

    # ---- downloads ---------------------------------------------------
    def handle_download(self, qs):
        url = (qs.get("url") or [""])[0]
        kind = (qs.get("type") or ["video"])[0]
        platform = platform_of(url)
        if not platform and ig_username_of(url):
            platform = "Instagram"
        if not platform:
            return self.send_json(400, {"error": "Invalid link."})
        try:
            info = extract(url)
        except Exception:
            info = None
        if kind == "image":
            return self.download_image(url, platform, info, qs)
        if info is None:
            return self.send_json(502, {"error": "Download failed. Please try again."})
        if kind == "audio":
            return self.download_audio(url, platform, info)
        format_id = (qs.get("format_id") or [""])[0]
        if format_id.startswith("merge:"):
            return self.download_merged(url, platform, info, format_id[6:])
        return self.download_direct(platform, info, format_id,
                                    inline=(qs.get("inline") or [""])[0] == "1")

    def find_format(self, info, format_id):
        for entry in all_entries(info):
            for f in entry.get("formats", []):
                if str(f.get("format_id")) == format_id and f.get("url"):
                    return f
        return None

    def download_direct(self, platform, info, format_id, inline=False):
        fmt = self.find_format(info, format_id)
        if not fmt:
            combined = combined_formats(info)
            if combined:
                fmt = self.find_format(info, combined[0]["format_id"])
        if not fmt:
            return self.send_json(422, {"error": "Video format not found."})
        headers = dict(fmt.get("http_headers") or {})
        if platform == "TikTok":
            headers.setdefault("Referer", "https://www.tiktok.com/")
        ext = fmt.get("ext") or "mp4"
        try:
            upstream = self.open_upstream(fmt["url"], headers, info.get("_cookiejar"))
        except Exception:
            return self.send_json(502, {"error": "Download failed. Please try again."})
        filename = f"{platform.lower()}-{safe_title(info, 'video')}.{ext}"
        self.stream_upstream(upstream, filename,
                             CONTENT_TYPES.get(ext, "video/mp4"), inline=inline)

    def download_merged(self, url, platform, info, video_format_id):
        if not HAS_FFMPEG:
            return self.send_json(422, {"error":
                "High quality merge is not available on this server. "
                "Please choose another quality."})
        fmt = self.find_format(info, video_format_id)
        approx = (fmt.get("filesize") or fmt.get("filesize_approx")) if fmt else None
        if approx and approx > MAX_MERGE_BYTES:
            return self.send_json(422, {"error":
                "This video is too large to prepare here. "
                "Please choose a lower quality."})
        audio = best_audio_format(info)
        if not fmt or not audio:
            return self.send_json(422, {"error": "Video format not found."})
        filename = f"{platform.lower()}-{safe_title(info, 'video')}.mp4"
        cmd = ["ffmpeg", "-y", "-v", "error",
               "-i", fmt["url"], "-i", audio["url"],
               "-map", "0:v:0", "-map", "1:a:0", "-c", "copy",
               "-movflags", "frag_keyframe+empty_moov+default_base_moof",
               "-f", "mp4", "pipe:1"]
        self.stream_process(cmd, filename, "video/mp4")

    def download_audio(self, url, platform, info):
        fmt = best_audio_format(info)
        if not fmt:
            return self.send_json(422, {"error": "No audio found for this link."})
        filename_base = f"{platform.lower()}-{safe_title(info, 'song')}"
        if not HAS_FFMPEG:
            ext = fmt.get("ext") or "m4a"
            try:
                upstream = self.open_upstream(fmt["url"], fmt.get("http_headers"),
                                              info.get("_cookiejar"))
            except Exception:
                return self.send_json(502, {"error": "Download failed. Please try again."})
            return self.stream_upstream(upstream, f"{filename_base}.{ext}",
                                        CONTENT_TYPES.get(ext, "audio/mp4"))
        cmd = ["ffmpeg", "-y", "-v", "error", "-i", fmt["url"],
               "-vn", "-codec:a", "libmp3lame", "-b:a", "192k",
               "-f", "mp3", "pipe:1"]
        self.stream_process(cmd, f"{filename_base}.mp3", "audio/mpeg")

    def download_image(self, url, platform, info, qs):
        try:
            index = int((qs.get("index") or ["0"])[0])
        except ValueError:
            index = 0
        image_url = None
        if info is not None:
            result = build_result(url, platform, info)
            if 0 <= index < len(result["images"]):
                image_url = result["images"][index]["preview"]
        if not image_url:
            try:
                image_url, _ = scrape_og(url)
            except Exception:
                image_url = None
        if not image_url:
            return self.send_json(422, {"error": "Image not found at this link."})
        host = (urllib.parse.urlparse(image_url).hostname or "").lower()
        if not host.endswith(IMAGE_CDN_SUFFIXES):
            return self.send_json(422, {"error": "Image not found at this link."})
        try:
            upstream = self.open_upstream(image_url, {"User-Agent": UA},
                                          info.get("_cookiejar") if info else None)
        except Exception:
            return self.send_json(502, {"error": "Download failed. Please try again."})
        ctype = upstream.headers.get_content_type() or "image/jpeg"
        ext = {v: k for k, v in CONTENT_TYPES.items()}.get(ctype, "jpg")
        if ext == "jpeg":
            ext = "jpg"
        title = safe_title(info, "image") if info else "image"
        filename = f"{platform.lower()}-{title}.{ext}"
        self.stream_upstream(upstream, filename, ctype)


if __name__ == "__main__":
    print(f"Zishu Download running: http://localhost:{PORT} (ffmpeg={HAS_FFMPEG})")
    ThreadingHTTPServer(("0.0.0.0", PORT), Handler).serve_forever()
