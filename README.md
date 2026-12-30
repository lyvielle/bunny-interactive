<p align="center">
  <img src="docs/banner.png" alt="Bunny Interactive" width="100%">
</p>

<p align="center">
  Browse, upload, preview and share the files on your <b>Bunny</b> server from any browser.<br>
  Works on desktop and phone, and installs as an app.
</p>

<p align="center">
  <img src="docs/screenshots/files.png" alt="File list" width="88%">
</p>

---

## What you can do

| | |
|---|---|
| **Find files fast** | Search, filter by upload date or size, and sort by name, date or size. |
| **Upload** | Drag and drop, pick files, or share straight from another app on your phone. |
| **Preview** | Images, videos and audio open in the browser without downloading first. |
| **Gallery** | A photo and video grid with thumbnails that load as you scroll. |
| **Share links** | Publish a file as a public link, with an optional password. |
| **Bulk actions** | Select many files (Shift+click selects a range) and download them as one ZIP or delete them together. |
| **Stay signed in** | Optional, per device. |

<table>
  <tr>
    <td width="50%"><img src="docs/screenshots/gallery.png" alt="Gallery view"></td>
    <td width="50%"><img src="docs/screenshots/preview.png" alt="Media preview"></td>
  </tr>
  <tr>
    <td align="center"><sub>Gallery</sub></td>
    <td align="center"><sub>Preview</sub></td>
  </tr>
  <tr>
    <td width="50%"><img src="docs/screenshots/publish.png" alt="Public link with password"></td>
    <td width="50%"><img src="docs/screenshots/bulk.png" alt="Bulk selection"></td>
  </tr>
  <tr>
    <td align="center"><sub>Public links</sub></td>
    <td align="center"><sub>Bulk select</sub></td>
  </tr>
</table>

---

## Before you start

You need:

- **A Bunny server** and an account on it (license key, email, password). Bunny Interactive holds no files of its own; everything stays on your Bunny server.
- **Docker** with Docker Compose on the machine that will run it.
- **A way to reach it safely**, see [Making it reachable](#making-it-reachable).

## Setup

**1. Get the code**

```bash
git clone https://github.com/lyvielle/bunny-interactive
cd bunny-interactive
```

**2. Create a `.env` file** next to `docker-compose.yml`

```env
BUNNY_API=https://bunny.example.com
HWID_SALT=paste-a-long-random-string
SECRET_KEY=paste-another-long-random-string
```

A quick way to make random strings: `openssl rand -hex 32`

> [!IMPORTANT]
> Pick `HWID_SALT` once and never change it. Your account is tied to it when you register, and a different value means you can no longer sign in.

**3. Start it**

```bash
docker compose up -d --build
```

Open `http://<your-machine>:8000` and sign in, or register a new account with your license key.

**Updating** later: `git pull && docker compose up -d --build`

## Settings

All settings go in `.env` (or your environment).

**Required**

| Variable | What it does |
|---|---|
| `BUNNY_API` | Address of your Bunny server. Defaults to `https://cutebunny.io`, so set this if you run your own. |
| `HWID_SALT` | Random string that ties accounts to this installation. Set once, never change. |
| `SECRET_KEY` | Random string that protects sign-in cookies. Without it everyone is signed out on every restart. |

**Optional**

| Variable | Default | What it does |
|---|---|---|
| `BIND_ADDR` | `0.0.0.0` | Network interface to listen on. Use `127.0.0.1` when a reverse proxy runs on the same machine. |
| `HOST_PORT` | `8000` | Port on the host. |
| `DATA_DIR` | Docker volume | Where "stay signed in" data is kept. Set a folder path to keep it on the host instead. |
| `REMEMBER_KEY` | generated | Encryption key for "stay signed in". Generated and stored in `DATA_DIR` if not set. |
| `STRICT_NAMES` | `1` | Turns special characters in new file names into plain ones (see [Good to know](#good-to-know)). `0` turns it off. |
| `MAX_NAME_LENGTH` | `100` | Longer upload names are shortened. `0` turns it off. |
| `VERIFY_TLS` | `1` | Check the Bunny server's certificate. Only set `0` for testing. |
| `DOWNLOAD_ENABLED` | `0` | `1` adds a "Download to server" switch that saves files into `./download` on the host instead of your device. Meant for single-user setups. |

## Making it reachable

Bunny Interactive talks plain HTTP on port 8000 and has no HTTPS of its own. Your password and session pass through it, so don't expose that port to the internet as it is. Common setups:

- **Behind a reverse proxy with HTTPS.** Any proxy works, for example Caddy, nginx, Traefik or Apache, with a certificate from Let's Encrypt or your own. Set `BIND_ADDR=127.0.0.1` if the proxy runs on the same machine.
- **Only on a private network or VPN.** Keep it on your home network, or reach it through a VPN such as WireGuard, Tailscale, NetBird or ZeroTier. HTTPS is still a good idea here, and installing it as an app needs HTTPS anyway (see below).
- **Both**, for the strictest setup.

> [!TIP]
> For big uploads and downloads, turn off the proxy's size limit and buffering. Without that, large files can fail or stall.

<details>
<summary><b>Example: Caddy</b></summary>

```caddy
files.example.com {
    reverse_proxy 127.0.0.1:8000
}
```

Caddy gets the certificate for you and doesn't limit upload size by default.
</details>

<details>
<summary><b>Example: nginx</b></summary>

```nginx
server {
    listen 443 ssl;
    server_name files.example.com;
    ssl_certificate     /path/to/fullchain.pem;
    ssl_certificate_key /path/to/privkey.pem;

    client_max_body_size 0;
    proxy_request_buffering off;
    proxy_buffering off;
    proxy_read_timeout 1h;

    location / {
        proxy_pass http://127.0.0.1:8000;
        proxy_set_header Host $host;
    }
}
```
</details>

## Install it as an app

<img src="docs/screenshots/mobile.png" alt="Phone view" width="230" align="right">

Once it runs over HTTPS, your browser offers to install it:

- **Android (Chrome):** menu, then *Install app*. It then shows up in the share menu, so you can send photos and files from other apps straight to your Bunny server.
- **iPhone / iPad (Safari):** share button, then *Add to Home Screen*.
- **Desktop (Chrome, Edge):** the install icon in the address bar.

The app always shows your live file list. It doesn't keep copies of files offline.

<br clear="right">

## Good to know

- **Special characters in file names.** The Bunny server can't send back files whose names contain emoji or non-Latin letters. New uploads and renames are turned into plain names automatically (for example `Café.jpg` becomes `Cafe.jpg`), and existing files with such names get a warning with a suggested rename.
- **Very long file names** are shortened on upload, because the Bunny server rejects them. The new name is shown after the upload.
- **Seeking in long videos** can take a moment, since the Bunny server always sends the file from the start.
- **Time limits on public links** are not supported by the Bunny server yet.
- **"Stay signed in"** keeps your login on the machine running Bunny Interactive, encrypted. Anyone with access to that machine's data folder could read it. Leave the box unticked if that matters to you.
- **Restarts** sign everyone out, except devices with "stay signed in", which sign back in on their own.
- Run a **single instance** only. Don't scale it to several copies behind a load balancer.
