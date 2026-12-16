"""bot.py

All-in-one standalone Telegram Bot for Facebook Auto-Login, Multi-Format Parsing,
Number:OTP Automation, Mandatory Geo-Residential Proxy System, Live 2FA Generator,
and Full Admin Panel + User Data Management.

Everything lives inside this single file (`bot.py`).
"""
import argparse
import base64
import concurrent.futures
import csv
import hashlib
import hmac
import html
import io
import json
import os
import random
import re
import shutil
import signal
import socket
import string
import struct
import sys
import tempfile
import threading
import time
import traceback
import urllib.parse
import urllib.request
import zipfile
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple

try:
    import requests as _requests
    from requests.adapters import HTTPAdapter as _HTTPAdapter
except ImportError:
    _requests = None
    _HTTPAdapter = None


DEFAULT_ADMIN_IDS = {7831629041}
DATA_FILE = Path(__file__).resolve().parent / "bot_data.json"
MASTER_DATA_FILE = Path(__file__).resolve().parent / "bot_all_data.txt"
def _default_max_concurrent_browsers() -> int:
    env_val = os.environ.get("MAX_CONCURRENT_BROWSERS", "").strip()
    if env_val.isdigit() and int(env_val) > 0:
        return int(env_val)
    mem_mb = 0
    for cg_path in ("/sys/fs/cgroup/memory.max", "/sys/fs/cgroup/memory/memory.limit_in_bytes"):
        try:
            raw = Path(cg_path).read_text(encoding="utf-8").strip()
            if raw.isdigit():
                val = int(raw)
                if 0 < val < (1 << 50):
                    mem_mb = val // (1024 * 1024)
                    break
        except Exception:
            pass
    if mem_mb and mem_mb <= 700:
        return 2
    if mem_mb and mem_mb <= 1500:
        return 4
    if os.environ.get("RENDER"):
        return 2
    return 25


MAX_CONCURRENT_BROWSERS = _default_max_concurrent_browsers()
_BROWSER_SEMAPHORE = threading.BoundedSemaphore(MAX_CONCURRENT_BROWSERS)
_CHROMEDRIVER_INIT_LOCK = threading.Lock()


def extract_fb_uid(uid: str, cookies: str = "") -> str:
    """Resolve numeric Facebook UID from c_user cookie or raw UID string."""
    if cookies:
        m = re.search(r"(?:^|;\s*)c_user=(\d+)", cookies)
        if m:
            return m.group(1)
    s = str(uid or "").strip()
    if s.isdigit():
        return s
    return s


def classify_uid_series(uid: str, cookies: str = "", fb_uid: str = "") -> str:
    """Classify Facebook account UID into '1000', '615', or 'other' series."""
    candidates = [str(fb_uid or "").strip(), extract_fb_uid(uid, cookies), str(uid or "").strip()]
    for cand in candidates:
        if not cand:
            continue
        digits = re.sub(r"\D", "", cand) if cand.isdigit() else ""
        check = digits or cand
        if check.startswith("1000"):
            return "1000"
        if check.startswith("615"):
            return "615"
    return "other"


# ===========================================================================
# 1. Persistent Data Store (Users, Proxy Config, Login History, Settings)
# ===========================================================================

class BotDatabase:
    """Thread-safe JSON persistence for users, proxy setup, and login records."""

    def __init__(self, path: Path = DATA_FILE) -> None:
        self.path = path
        self._lock = threading.Lock()
        self._user_last_save: Dict[str, float] = {}
        self.data: Dict[str, Any] = {
            "proxy": {
                "enabled": True,
                "mandatory": True,
                "auto_country": True,
                "warmup_seconds": 3,
                "proxies": [],  # list of {"host": ..., "port": ..., "username": ..., "password": ...}
                "rr_index": 0,
            },
            "user_proxies": {},  # str(user_id) -> {"enabled": True, "auto_country": True, "proxies": [...], "rr_index": 0}
            "target_password": "NewSecurePassword99!",
            "auto_2fa": False,
            "sub_admins": [],  # list of int user IDs
            "report_config": {
                "delay_hours": 12,       # 7, 12, or 24 hours
                "rate_per_account": 2.0, # fallback rate
                "rate_1000": 2.0,        # 1000 Series pay rate
                "rate_615": 2.0,         # 615 Series pay rate
                "rate_other": 2.0,       # Other series pay rate
                "currency": "TK",
            },
            "bot_config": {
                "maintenance_mode": False,
                "auto_login_enabled": True,
                "require_pw_change": True,
                "accept_series": "all",  # all | 1000 | 615 | 1000_615
                "force_join_channel": "",
                "support_username": "",
            },
            "withdraw_config": {
                "enabled": True,
                "bkash": True,
                "nagad": True,
                "binance": True,
                "min_amount": 10.0,
            },
            "users": {},  # str(user_id) -> {"id", "username", "first_name", "banned", "balance", "total_earned", "total_withdrawn", "good_reports", "bad_reports", ...}
            "history": [],  # recent login records
            "accounts_db": [],  # list of {"uid", "pw", "secret_key", "cookies", "status", "user_id", "submitted_ts", "due_ts", ...}
            "withdraw_requests": [],  # list of {"id", "user_id", "method", "account", "amount", "status", ...}
            "settings": {},  # str(chat_id) -> {"headless", "auto_close", "auto_screenshot"}
        }
        self._load()
        master_path = self.path.with_name(MASTER_DATA_FILE.name)
        if not master_path.is_file():
            with self._lock:
                self._sync_master_data_file()

    def _load(self) -> None:
        if not self.path.is_file():
            return
        try:
            loaded = json.loads(self.path.read_text(encoding="utf-8"))
            if isinstance(loaded, dict):
                for key in (
                    "proxy",
                    "user_proxies",
                    "target_password",
                    "auto_2fa",
                    "sub_admins",
                    "report_config",
                    "bot_config",
                    "withdraw_config",
                    "users",
                    "history",
                    "accounts_db",
                    "withdraw_requests",
                    "settings",
                ):
                    if key in loaded:
                        if isinstance(self.data[key], dict) and isinstance(loaded[key], dict):
                            self.data[key].update(loaded[key])
                        else:
                            self.data[key] = loaded[key]
        except Exception:
            pass

    def _format_master_data_text(self) -> str:
        accs = self.data.get("accounts_db") or []
        users = self.data.get("users") or {}
        global_proxies = (self.data.get("proxy") or {}).get("proxies") or []
        user_proxy_pools = sum(
            1 for up in (self.data.get("user_proxies") or {}).values() if isinstance(up, dict) and (up.get("proxies") or [])
        )
        c1000 = sum(1 for a in accs if a.get("uid_series") == "1000")
        c615 = sum(1 for a in accs if a.get("uid_series") == "615")
        cother = len(accs) - c1000 - c615
        c2fa = sum(1 for a in accs if str(a.get("secret_key") or "").strip())

        lines = [
            "# FB OTP SEL - MASTER DATA FILE (AUTO-SYNCED)",
            f"# Updated: {time.strftime('%Y-%m-%d %H:%M:%S')}",
            f"# Total Users: {len(users)} | Global Proxies: {len(global_proxies)} | Custom User Proxy Pools: {user_proxy_pools}",
            f"# Saved Accounts: {len(accs)} (1000: {c1000} | 615: {c615} | Other: {cother} | 2FA ON: {c2fa})",
            "# Format: UID|FB_UID|PASSWORD|2FA_SECRET|COOKIES|SERIES|COUNTRY|PROXY|USER_ID|STATUS|TIME",
        ]

        def _clean_field(v: Any) -> str:
            return str(v or "").replace("\r", " ").replace("\n", " ").replace("|", "/").strip()

        for a in accs:
            uid_v = _clean_field(a.get("uid", ""))
            fb_uid_v = _clean_field(a.get("fb_uid") or extract_fb_uid(str(a.get("uid", "")), str(a.get("cookies", ""))))
            pw_v = _clean_field(a.get("pw", ""))
            sec_v = _clean_field(a.get("secret_key", ""))
            cks_v = _clean_field(a.get("cookies", ""))
            ser_v = _clean_field(a.get("uid_series") or classify_uid_series(uid_v, cks_v, fb_uid_v))
            cc_v = _clean_field(a.get("country", ""))
            prx_v = _clean_field(a.get("proxy", ""))
            owner_v = _clean_field(a.get("user_id", ""))
            st_v = _clean_field(a.get("status", "pending_report"))
            tm_v = _clean_field(a.get("time", ""))
            lines.append(f"{uid_v}|{fb_uid_v}|{pw_v}|{sec_v}|{cks_v}|{ser_v}|{cc_v}|{prx_v}|{owner_v}|{st_v}|{tm_v}")
        return "\n".join(lines) + "\n"

    def _sync_master_data_file(self) -> None:
        try:
            master_path = self.path.with_name(MASTER_DATA_FILE.name)
            tmp_m = master_path.with_name(f".{master_path.name}.{threading.get_ident()}.tmp")
            tmp_m.write_text(self._format_master_data_text(), encoding="utf-8")
            tmp_m.replace(master_path)
        except Exception:
            pass

    def export_master_data_bytes(self) -> bytes:
        with self._lock:
            self._sync_master_data_file()
            return self._format_master_data_text().encode("utf-8")

    def _save(self) -> None:
        try:
            tmp = self.path.with_name(f".{self.path.name}.{threading.get_ident()}.tmp")
            tmp.write_text(json.dumps(self.data, indent=2, ensure_ascii=False), encoding="utf-8")
            tmp.replace(self.path)
        except Exception:
            pass
        self._sync_master_data_file()

    def _ensure_user_wallet_fields(self, rec: Dict[str, Any]) -> None:
        rec.setdefault("balance", 0.0)
        rec.setdefault("total_earned", 0.0)
        rec.setdefault("total_withdrawn", 0.0)
        rec.setdefault("good_reports", 0)
        rec.setdefault("bad_reports", 0)

    def register_user(self, user_obj: Dict[str, Any]) -> Dict[str, Any]:
        uid = str(user_obj.get("id", ""))
        if not uid:
            return {}
        with self._lock:
            users = self.data["users"]
            rec = users.get(uid)
            now = time.strftime("%Y-%m-%d %H:%M:%S")
            now_mono = time.monotonic()
            need_save = False
            if rec is None:
                rec = {
                    "id": int(uid) if uid.lstrip("-").isdigit() else uid,
                    "username": user_obj.get("username") or "",
                    "first_name": user_obj.get("first_name") or "",
                    "banned": False,
                    "joined_at": now,
                    "last_seen": now,
                    "total": 0,
                    "success": 0,
                    "failed": 0,
                    "balance": 0.0,
                    "total_earned": 0.0,
                    "total_withdrawn": 0.0,
                    "good_reports": 0,
                    "bad_reports": 0,
                }
                users[uid] = rec
                need_save = True
            else:
                new_uname = user_obj.get("username") or rec.get("username", "")
                new_fname = user_obj.get("first_name") or rec.get("first_name", "")
                if new_uname != rec.get("username", "") or new_fname != rec.get("first_name", ""):
                    need_save = True
                elif now_mono - self._user_last_save.get(uid, 0.0) >= 60.0:
                    need_save = True
                rec["username"] = new_uname
                rec["first_name"] = new_fname
                rec["last_seen"] = now
                self._ensure_user_wallet_fields(rec)
            if need_save:
                self._user_last_save[uid] = now_mono
                self._save()
            return dict(rec)

    def is_banned(self, user_id: Optional[int]) -> bool:
        if user_id is None:
            return False
        with self._lock:
            rec = self.data["users"].get(str(user_id))
            return bool(rec and rec.get("banned"))

    def set_user_banned(self, user_id: str, banned: bool) -> bool:
        with self._lock:
            rec = self.data["users"].get(str(user_id))
            if not rec:
                return False
            rec["banned"] = banned
            self._save()
            return True

    def clear_user(self, user_id: str) -> bool:
        with self._lock:
            if str(user_id) in self.data["users"]:
                del self.data["users"][str(user_id)]
                self._save()
                return True
            return False

    def list_users(self) -> List[Dict[str, Any]]:
        with self._lock:
            out = []
            for v in self.data["users"].values():
                d = dict(v)
                self._ensure_user_wallet_fields(d)
                out.append(d)
            return out

    def get_user(self, user_id: str) -> Optional[Dict[str, Any]]:
        with self._lock:
            rec = self.data["users"].get(str(user_id))
            if not rec:
                return None
            d = dict(rec)
            self._ensure_user_wallet_fields(d)
            return d

    def get_settings(self, chat_id: int) -> Dict[str, Any]:
        key = str(chat_id)
        with self._lock:
            s = self.data["settings"].get(key)
            if not s:
                s = {"headless": True, "auto_close": True, "auto_screenshot": True}
                self.data["settings"][key] = s
                self._save()
            return dict(s)

    def update_setting(self, chat_id: int, field: str, value: Any) -> Dict[str, Any]:
        key = str(chat_id)
        with self._lock:
            s = self.data["settings"].setdefault(
                key, {"headless": True, "auto_close": True, "auto_screenshot": True}
            )
            s[field] = value
            self._save()
            return dict(s)

    def get_proxy_config(self) -> Dict[str, Any]:
        with self._lock:
            return json.loads(json.dumps(self.data["proxy"]))

    def get_target_password(self) -> str:
        with self._lock:
            return self.data.get("target_password", "NewSecurePassword99!")

    def set_target_password(self, pwd: str) -> None:
        with self._lock:
            self.data["target_password"] = pwd.strip()
            self._save()

    def get_auto_2fa(self) -> bool:
        with self._lock:
            return bool(self.data.get("auto_2fa", False))

    def set_auto_2fa(self, enabled: bool) -> bool:
        with self._lock:
            self.data["auto_2fa"] = bool(enabled)
            self._save()
            return bool(self.data["auto_2fa"])

    def adjust_user_balance(self, user_id: str, delta: float) -> Tuple[bool, float]:
        with self._lock:
            rec = self.data["users"].get(str(user_id))
            if not rec:
                return False, 0.0
            self._ensure_user_wallet_fields(rec)
            cur = float(rec.get("balance", 0.0))
            new_bal = round(max(0.0, cur + float(delta)), 2)
            rec["balance"] = new_bal
            if delta > 0:
                rec["total_earned"] = round(float(rec.get("total_earned", 0.0)) + float(delta), 2)
            self._save()
            return True, new_bal

    # --- Sub-Admins ---
    def list_sub_admins(self) -> List[int]:
        with self._lock:
            return [int(x) for x in (self.data.get("sub_admins") or []) if str(x).lstrip("-").isdigit()]

    def is_sub_admin(self, user_id: Optional[int]) -> bool:
        if user_id is None:
            return False
        with self._lock:
            return int(user_id) in [int(x) for x in (self.data.get("sub_admins") or []) if str(x).lstrip("-").isdigit()]

    def add_sub_admin(self, user_id: int) -> bool:
        with self._lock:
            subs = [int(x) for x in (self.data.get("sub_admins") or []) if str(x).lstrip("-").isdigit()]
            if int(user_id) in subs:
                return False
            subs.append(int(user_id))
            self.data["sub_admins"] = subs
            self._save()
            return True

    def remove_sub_admin(self, user_id: int) -> bool:
        with self._lock:
            subs = [int(x) for x in (self.data.get("sub_admins") or []) if str(x).lstrip("-").isdigit()]
            if int(user_id) not in subs:
                return False
            self.data["sub_admins"] = [x for x in subs if x != int(user_id)]
            self._save()
            return True

    # --- Report Config, Series Pricing & Accounts Lifecycle ---
    def get_report_config(self) -> Dict[str, Any]:
        with self._lock:
            cfg = dict(
                self.data.get("report_config")
                or {"delay_hours": 12, "rate_per_account": 2.0, "currency": "TK"}
            )
            base_rate = float(cfg.get("rate_per_account", 2.0))
            cfg.setdefault("rate_1000", base_rate)
            cfg.setdefault("rate_615", base_rate)
            cfg.setdefault("rate_other", base_rate)
            return cfg

    def update_report_config(self, field: str, value: Any) -> Dict[str, Any]:
        with self._lock:
            cfg = self.data.setdefault(
                "report_config",
                {
                    "delay_hours": 12,
                    "rate_per_account": 2.0,
                    "rate_1000": 2.0,
                    "rate_615": 2.0,
                    "rate_other": 2.0,
                    "currency": "TK",
                },
            )
            cfg[field] = value
            self._save()
            return dict(cfg)

    def _rate_for_acc_locked(self, acc: Dict[str, Any]) -> float:
        cfg = self.data.get("report_config") or {}
        base_rate = float(cfg.get("rate_per_account", 2.0))
        series = str(acc.get("uid_series") or "").strip().lower()
        if not series:
            series = classify_uid_series(
                str(acc.get("uid", "")), str(acc.get("cookies", "")), str(acc.get("fb_uid", ""))
            )
        if series == "1000":
            return float(cfg.get("rate_1000", base_rate))
        if series == "615":
            return float(cfg.get("rate_615", base_rate))
        return float(cfg.get("rate_other", base_rate))

    def get_series_rates(self) -> Dict[str, float]:
        with self._lock:
            cfg = self.data.get("report_config") or {}
            base = float(cfg.get("rate_per_account", 2.0))
            return {
                "1000": float(cfg.get("rate_1000", base)),
                "615": float(cfg.get("rate_615", base)),
                "other": float(cfg.get("rate_other", base)),
                "default": base,
            }

    def set_series_rate(self, series_key: str, amount: float) -> None:
        val = round(max(0.0, float(amount)), 2)
        with self._lock:
            cfg = self.data.setdefault("report_config", {"delay_hours": 12, "rate_per_account": 2.0, "currency": "TK"})
            sk = str(series_key).lower()
            if sk == "1000":
                cfg["rate_1000"] = val
            elif sk == "615":
                cfg["rate_615"] = val
            elif sk == "other":
                cfg["rate_other"] = val
            else:
                cfg["rate_per_account"] = val
                cfg["rate_1000"] = val
                cfg["rate_615"] = val
                cfg["rate_other"] = val
            self._save()

    def get_bot_config(self) -> Dict[str, Any]:
        with self._lock:
            defaults = {
                "maintenance_mode": False,
                "auto_login_enabled": True,
                "require_pw_change": True,
                "accept_series": "all",
                "force_join_channel": "",
                "support_username": "",
            }
            cur = dict(defaults)
            cur.update(self.data.get("bot_config") or {})
            return cur

    def update_bot_config(self, field: str, value: Any) -> Dict[str, Any]:
        with self._lock:
            cfg = self.data.setdefault(
                "bot_config",
                {
                    "maintenance_mode": False,
                    "auto_login_enabled": True,
                    "require_pw_change": True,
                    "accept_series": "all",
                    "force_join_channel": "",
                    "support_username": "",
                },
            )
            cfg[field] = value
            self._save()
            return dict(cfg)

    def clear_history(self) -> None:
        with self._lock:
            self.data["history"] = []
            self._save()

    def export_backup_bytes(self) -> bytes:
        with self._lock:
            return json.dumps(self.data, indent=2, ensure_ascii=False).encode("utf-8")

    @staticmethod
    def _norm_uid(uid: str) -> str:
        s = str(uid or "").strip().strip("\"'")
        if not s:
            return ""
        compact = re.sub(r"[\s\-().]", "", s).lstrip("+")
        if compact.startswith("00") and len(compact) > 6:
            compact = compact[2:]
        return compact.lower()

    def add_saved_account(self, acc_record: Dict[str, Any]) -> Dict[str, Any]:
        with self._lock:
            lst = self.data.setdefault("accounts_db", [])
            cfg = self.data.get("report_config") or {"delay_hours": 12}
            delay_h = int(cfg.get("delay_hours", 12))
            now_ts = time.time()
            rec = dict(acc_record)
            rec.setdefault("status", "pending_report")
            rec.setdefault("submitted_ts", now_ts)
            rec.setdefault("due_ts", now_ts + delay_h * 3600)
            rec.setdefault("report_hours", delay_h)
            rec.setdefault("notified_due", False)
            rec.setdefault("paid_amount", 0.0)
            rec.setdefault("verified_at", "")
            rec.setdefault("verified_by", None)

            uid_raw = str(rec.get("uid", "")).strip()
            cookies_raw = str(rec.get("cookies", ""))
            resolved_fb_uid = str(rec.get("fb_uid") or extract_fb_uid(uid_raw, cookies_raw))
            resolved_series = str(rec.get("uid_series") or classify_uid_series(uid_raw, cookies_raw, resolved_fb_uid))
            rec["fb_uid"] = resolved_fb_uid
            rec["uid_series"] = resolved_series

            uid_norm = self._norm_uid(uid_raw)
            existing = next((x for x in lst if self._norm_uid(x.get("uid", "")) == uid_norm), None)
            if existing:
                # Preserve verified status if already verified; otherwise refresh full login info
                if existing.get("status") != "good_verified":
                    existing.update(rec)
                else:
                    existing["pw"] = rec.get("pw", existing.get("pw"))
                    existing["pw_changed"] = rec.get("pw_changed", existing.get("pw_changed", False))
                    existing["cookies"] = rec.get("cookies", existing.get("cookies"))
                    existing["secret_key"] = rec.get("secret_key", existing.get("secret_key", ""))
                    existing["2fa_enabled"] = rec.get("2fa_enabled", existing.get("2fa_enabled", False))
                    existing["fb_uid"] = resolved_fb_uid
                    existing["uid_series"] = resolved_series
                    existing["country"] = rec.get("country", existing.get("country", ""))
                    existing["proxy"] = rec.get("proxy", existing.get("proxy", ""))
                    existing["time"] = rec.get("time", existing.get("time", ""))
                saved_ref = dict(existing)
            else:
                lst.append(rec)
                saved_ref = dict(rec)
            if len(lst) > 10000:
                self.data["accounts_db"] = lst[-10000:]
            self._save()
            return saved_ref

    def list_saved_accounts(
        self,
        user_id: Optional[int] = None,
        status: Optional[str] = None,
        uid_series: Optional[str] = None,
    ) -> List[Dict[str, Any]]:
        with self._lock:
            items = self.data.get("accounts_db") or []
            if user_id is not None:
                items = [x for x in items if str(x.get("user_id")) == str(user_id)]
            if status is not None:
                items = [x for x in items if x.get("status", "pending_report") == status]
            out: List[Dict[str, Any]] = []
            for x in items:
                d = dict(x)
                if not d.get("fb_uid"):
                    d["fb_uid"] = extract_fb_uid(str(d.get("uid", "")), str(d.get("cookies", "")))
                if not d.get("uid_series"):
                    d["uid_series"] = classify_uid_series(
                        str(d.get("uid", "")), str(d.get("cookies", "")), str(d.get("fb_uid", ""))
                    )
                if uid_series is not None and d["uid_series"] != uid_series:
                    continue
                out.append(d)
            return out

    def clear_saved_accounts(self) -> None:
        with self._lock:
            self.data["accounts_db"] = []
            self._save()

    def _credit_user_for_account(self, acc: Dict[str, Any], rate: float, admin_id: int) -> None:
        uid_key = str(acc.get("user_id", ""))
        u = self.data["users"].get(uid_key)
        if u is None and uid_key:
            u = {
                "id": int(uid_key) if uid_key.lstrip("-").isdigit() else uid_key,
                "username": "",
                "first_name": "",
                "banned": False,
                "joined_at": time.strftime("%Y-%m-%d %H:%M:%S"),
                "last_seen": time.strftime("%Y-%m-%d %H:%M:%S"),
                "total": 1,
                "success": 1,
                "failed": 0,
                "balance": 0.0,
                "total_earned": 0.0,
                "total_withdrawn": 0.0,
                "good_reports": 0,
                "bad_reports": 0,
            }
            self.data["users"][uid_key] = u
        if u is not None:
            self._ensure_user_wallet_fields(u)
            u["balance"] = round(float(u["balance"]) + rate, 2)
            u["total_earned"] = round(float(u["total_earned"]) + rate, 2)
            u["good_reports"] = int(u["good_reports"]) + 1
        acc["status"] = "good_verified"
        acc["paid_amount"] = rate
        acc["verified_at"] = time.strftime("%Y-%m-%d %H:%M:%S")
        acc["verified_by"] = admin_id

    def verify_good_accounts(
        self, uid_tokens: List[str], admin_id: int
    ) -> Tuple[List[Dict[str, Any]], List[str]]:
        """Match UID/number tokens against pending accounts, mark good, and auto-pay per-series rates."""
        with self._lock:
            lst = self.data.get("accounts_db") or []
            norm_map: Dict[str, Dict[str, Any]] = {}
            for acc in lst:
                nk = self._norm_uid(acc.get("uid", ""))
                if nk:
                    norm_map[nk] = acc
                fb_nk = self._norm_uid(acc.get("fb_uid") or extract_fb_uid(acc.get("uid", ""), acc.get("cookies", "")))
                if fb_nk and fb_nk not in norm_map:
                    norm_map[fb_nk] = acc

            verified: List[Dict[str, Any]] = []
            skipped: List[str] = []
            seen: set[str] = set()
            for tok in uid_tokens:
                nk = self._norm_uid(tok)
                if not nk or nk in seen:
                    continue
                seen.add(nk)
                acc = norm_map.get(nk)
                if acc is None:
                    skipped.append(f"{tok} (not found)")
                    continue
                if acc.get("status") == "good_verified":
                    skipped.append(f"{tok} (already paid)")
                    continue
                rate = self._rate_for_acc_locked(acc)
                self._credit_user_for_account(acc, rate, admin_id)
                verified.append(dict(acc))

            if verified:
                self._save()
            return verified, skipped

    def verify_all_pending_accounts(self, admin_id: int, only_due: bool = False) -> List[Dict[str, Any]]:
        with self._lock:
            now_ts = time.time()
            verified: List[Dict[str, Any]] = []
            for acc in (self.data.get("accounts_db") or []):
                if acc.get("status", "pending_report") != "pending_report":
                    continue
                if only_due and float(acc.get("due_ts", 0)) > now_ts:
                    continue
                rate = self._rate_for_acc_locked(acc)
                self._credit_user_for_account(acc, rate, admin_id)
                verified.append(dict(acc))
            if verified:
                self._save()
            return verified

    def reject_bad_accounts(
        self, uid_tokens: Optional[List[str]], admin_id: int, reject_remaining_pending: bool = False
    ) -> List[Dict[str, Any]]:
        with self._lock:
            lst = self.data.get("accounts_db") or []
            rejected: List[Dict[str, Any]] = []
            now_str = time.strftime("%Y-%m-%d %H:%M:%S")
            target_norms = {self._norm_uid(t) for t in (uid_tokens or []) if self._norm_uid(t)}

            for acc in lst:
                if acc.get("status", "pending_report") != "pending_report":
                    continue
                nk = self._norm_uid(acc.get("uid", ""))
                fb_nk = self._norm_uid(acc.get("fb_uid") or extract_fb_uid(acc.get("uid", ""), acc.get("cookies", "")))
                if reject_remaining_pending or (nk in target_norms) or (fb_nk and fb_nk in target_norms):
                    acc["status"] = "bad_rejected"
                    acc["paid_amount"] = 0.0
                    acc["verified_at"] = now_str
                    acc["verified_by"] = admin_id
                    u = self.data["users"].get(str(acc.get("user_id", "")))
                    if u is not None:
                        self._ensure_user_wallet_fields(u)
                        u["bad_reports"] = int(u["bad_reports"]) + 1
                    rejected.append(dict(acc))
            if rejected:
                self._save()
            return rejected

    def list_due_unnotified_accounts(self) -> List[Dict[str, Any]]:
        now_ts = time.time()
        with self._lock:
            return [
                dict(a)
                for a in (self.data.get("accounts_db") or [])
                if a.get("status", "pending_report") == "pending_report"
                and not a.get("notified_due")
                and float(a.get("due_ts", 0)) <= now_ts
            ]

    def mark_accounts_due_notified(self, uids: List[str]) -> None:
        norms = {self._norm_uid(u) for u in uids}
        with self._lock:
            changed = False
            for a in (self.data.get("accounts_db") or []):
                if self._norm_uid(a.get("uid", "")) in norms and not a.get("notified_due"):
                    a["notified_due"] = True
                    changed = True
            if changed:
                self._save()

    # --- Withdraw Config & Requests ---
    def get_withdraw_config(self) -> Dict[str, Any]:
        with self._lock:
            return dict(
                self.data.get("withdraw_config")
                or {"enabled": True, "bkash": True, "nagad": True, "binance": True, "min_amount": 10.0}
            )

    def update_withdraw_config(self, field: str, value: Any) -> Dict[str, Any]:
        with self._lock:
            cfg = self.data.setdefault(
                "withdraw_config", {"enabled": True, "bkash": True, "nagad": True, "binance": True, "min_amount": 10.0}
            )
            cfg[field] = value
            self._save()
            return dict(cfg)

    def create_withdraw_request(
        self, user_id: int, chat_id: int, username: str, method: str, target_account: str, amount: float
    ) -> Tuple[bool, str, Optional[Dict[str, Any]]]:
        with self._lock:
            wcfg = self.data.get("withdraw_config") or {}
            if not wcfg.get("enabled", True):
                return False, "Withdraw is currently disabled by Admin.", None
            if not wcfg.get(method.lower(), False):
                return False, f"{method.upper()} withdraw is disabled by Admin.", None
            min_amt = float(wcfg.get("min_amount", 10.0))
            amt = round(float(amount), 2)
            if amt < min_amt:
                return False, f"Minimum withdraw is {min_amt:.2f} TK.", None
            u = self.data["users"].get(str(user_id))
            if not u:
                return False, "User record not found.", None
            self._ensure_user_wallet_fields(u)
            bal = float(u["balance"])
            if amt > bal:
                return False, f"Insufficient balance ({bal:.2f} TK).", None

            u["balance"] = round(bal - amt, 2)
            reqs = self.data.setdefault("withdraw_requests", [])
            req_id = f"WD{1001 + len(reqs)}"
            rec = {
                "id": req_id,
                "user_id": user_id,
                "chat_id": chat_id,
                "username": username,
                "method": method.lower(),
                "account": target_account.strip(),
                "amount": amt,
                "status": "pending",
                "created_at": time.strftime("%Y-%m-%d %H:%M:%S"),
                "processed_at": "",
                "processed_by": None,
            }
            reqs.append(rec)
            self._save()
            return True, "Withdraw request created.", dict(rec)

    def list_withdraw_requests(
        self, status: Optional[str] = None, user_id: Optional[int] = None
    ) -> List[Dict[str, Any]]:
        with self._lock:
            items = self.data.get("withdraw_requests") or []
            if status is not None:
                items = [x for x in items if x.get("status") == status]
            if user_id is not None:
                items = [x for x in items if str(x.get("user_id")) == str(user_id)]
            return [dict(x) for x in reversed(items)]

    def process_withdraw_request(self, req_id: str, approve: bool, admin_id: int) -> Tuple[bool, str, Optional[Dict[str, Any]]]:
        with self._lock:
            reqs = self.data.get("withdraw_requests") or []
            rec = next((x for x in reqs if x.get("id") == req_id), None)
            if not rec:
                return False, "Request not found.", None
            if rec.get("status") != "pending":
                return False, f"Already {rec.get('status')}.", None
            u = self.data["users"].get(str(rec.get("user_id")))
            if approve:
                rec["status"] = "paid"
                if u is not None:
                    self._ensure_user_wallet_fields(u)
                    u["total_withdrawn"] = round(float(u["total_withdrawn"]) + float(rec["amount"]), 2)
            else:
                rec["status"] = "rejected"
                if u is not None:
                    self._ensure_user_wallet_fields(u)
                    u["balance"] = round(float(u["balance"]) + float(rec["amount"]), 2)
            rec["processed_at"] = time.strftime("%Y-%m-%d %H:%M:%S")
            rec["processed_by"] = admin_id
            self._save()
            return True, "Approved & Paid" if approve else "Rejected & Refunded", dict(rec)

    def set_proxies(self, proxies: List[Dict[str, str]]) -> None:
        with self._lock:
            self.data["proxy"]["proxies"] = proxies
            self.data["proxy"]["rr_index"] = 0
            self.data["proxy"]["enabled"] = True
            self._save()

    def clear_proxies(self) -> None:
        with self._lock:
            self.data["proxy"]["proxies"] = []
            self.data["proxy"]["rr_index"] = 0
            self._save()

    def update_proxy_flag(self, field: str, value: Any) -> Dict[str, Any]:
        with self._lock:
            self.data["proxy"][field] = value
            self._save()
            return json.loads(json.dumps(self.data["proxy"]))

    def next_proxy_entry(self) -> Optional[Dict[str, str]]:
        with self._lock:
            proxies = self.data["proxy"].get("proxies") or []
            if not proxies:
                return None
            idx = self.data["proxy"].get("rr_index", 0) % len(proxies)
            self.data["proxy"]["rr_index"] = (idx + 1) % len(proxies)
            return dict(proxies[idx])

    # --- Per-User Custom Proxy Pool ---
    def get_user_proxy_config(self, user_id: int) -> Dict[str, Any]:
        key = str(user_id)
        with self._lock:
            ups = self.data.setdefault("user_proxies", {})
            cfg = ups.get(key)
            if not isinstance(cfg, dict):
                return {"enabled": True, "auto_country": True, "proxies": [], "rr_index": 0}
            return {
                "enabled": bool(cfg.get("enabled", True)),
                "auto_country": bool(cfg.get("auto_country", True)),
                "proxies": [dict(p) for p in (cfg.get("proxies") or [])],
                "rr_index": int(cfg.get("rr_index", 0)),
            }

    def set_user_proxies(self, user_id: int, proxies: List[Dict[str, str]]) -> None:
        key = str(user_id)
        with self._lock:
            ups = self.data.setdefault("user_proxies", {})
            cur = ups.get(key) if isinstance(ups.get(key), dict) else {}
            ups[key] = {
                "enabled": True,
                "auto_country": bool(cur.get("auto_country", True)),
                "proxies": proxies,
                "rr_index": 0,
            }
            self._save()

    def clear_user_proxies(self, user_id: int) -> None:
        key = str(user_id)
        with self._lock:
            ups = self.data.setdefault("user_proxies", {})
            cur = ups.get(key) if isinstance(ups.get(key), dict) else {}
            ups[key] = {
                "enabled": bool(cur.get("enabled", True)),
                "auto_country": bool(cur.get("auto_country", True)),
                "proxies": [],
                "rr_index": 0,
            }
            self._save()

    def update_user_proxy_flag(self, user_id: int, field: str, value: Any) -> Dict[str, Any]:
        key = str(user_id)
        with self._lock:
            ups = self.data.setdefault("user_proxies", {})
            cur = ups.setdefault(key, {"enabled": True, "auto_country": True, "proxies": [], "rr_index": 0})
            cur[field] = value
            self._save()
            return json.loads(json.dumps(cur))

    def next_user_proxy_entry(self, user_id: int) -> Optional[Dict[str, str]]:
        key = str(user_id)
        with self._lock:
            ups = self.data.get("user_proxies") or {}
            cur = ups.get(key)
            if not isinstance(cur, dict) or not cur.get("enabled", True):
                return None
            proxies = cur.get("proxies") or []
            if not proxies:
                return None
            idx = int(cur.get("rr_index", 0)) % len(proxies)
            cur["rr_index"] = (idx + 1) % len(proxies)
            return dict(proxies[idx])

    def record_login(self, user_id: int, account_uid: str, success: bool, detail: str, proxy_label: str) -> None:
        with self._lock:
            u = self.data["users"].get(str(user_id))
            if u:
                self._ensure_user_wallet_fields(u)
                u["total"] = int(u.get("total", 0)) + 1
                if success:
                    u["success"] = int(u.get("success", 0)) + 1
                else:
                    u["failed"] = int(u.get("failed", 0)) + 1
            self.data["history"].append(
                {
                    "time": time.strftime("%Y-%m-%d %H:%M:%S"),
                    "user_id": user_id,
                    "account": account_uid,
                    "success": success,
                    "detail": detail,
                    "proxy": proxy_label,
                }
            )
            if len(self.data["history"]) > 500:
                self.data["history"] = self.data["history"][-500:]
            self._save()

    def get_history(self, limit: int = 15, user_id: Optional[int] = None) -> List[Dict[str, Any]]:
        with self._lock:
            items = self.data["history"]
            if user_id is not None:
                items = [x for x in items if str(x.get("user_id")) == str(user_id)]
            return list(reversed(items[-limit:]))


# ===========================================================================
# 2. Geo-Residential Proxy Parser, Country Mapper & Chrome Auth Extension
# ===========================================================================

PHONE_COUNTRY_MAP: List[Tuple[str, str]] = sorted(
    [
        # NANP (+1): Canada & Caribbean specific area codes before US default
        ("1242", "bs"), ("1246", "bb"), ("1264", "ai"), ("1268", "ag"), ("1284", "vg"),
        ("1340", "vi"), ("1345", "ky"), ("1441", "bm"), ("1473", "gd"), ("1649", "tc"),
        ("1658", "jm"), ("1664", "ms"), ("1670", "mp"), ("1671", "gu"), ("1684", "as"),
        ("1721", "sx"), ("1758", "lc"), ("1767", "dm"), ("1784", "vc"), ("1787", "pr"),
        ("1809", "do"), ("1829", "do"), ("1849", "do"), ("1868", "tt"), ("1869", "kn"),
        ("1876", "jm"), ("1939", "pr"),
        ("1204", "ca"), ("1226", "ca"), ("1236", "ca"), ("1249", "ca"), ("1250", "ca"),
        ("1289", "ca"), ("1306", "ca"), ("1343", "ca"), ("1365", "ca"), ("1403", "ca"),
        ("1416", "ca"), ("1418", "ca"), ("1431", "ca"), ("1437", "ca"), ("1438", "ca"),
        ("1450", "ca"), ("1506", "ca"), ("1514", "ca"), ("1519", "ca"), ("1548", "ca"),
        ("1579", "ca"), ("1581", "ca"), ("1587", "ca"), ("1604", "ca"), ("1613", "ca"),
        ("1639", "ca"), ("1647", "ca"), ("1672", "ca"), ("1705", "ca"), ("1709", "ca"),
        ("1778", "ca"), ("1780", "ca"), ("1782", "ca"), ("1807", "ca"), ("1819", "ca"),
        ("1825", "ca"), ("1867", "ca"), ("1873", "ca"), ("1902", "ca"), ("1905", "ca"),
        # Kazakhstan (+76 / +77) vs Russia (+7)
        ("76", "kz"), ("77", "kz"),
        # 3-digit codes
        ("211", "ss"), ("212", "ma"), ("213", "dz"), ("216", "tn"), ("218", "ly"),
        ("220", "gm"), ("221", "sn"), ("222", "mr"), ("223", "ml"), ("224", "gn"),
        ("225", "ci"), ("226", "bf"), ("227", "ne"), ("228", "tg"), ("229", "bj"),
        ("230", "mu"), ("231", "lr"), ("232", "sl"), ("233", "gh"), ("234", "ng"),
        ("235", "td"), ("236", "cf"), ("237", "cm"), ("238", "cv"), ("239", "st"),
        ("240", "gq"), ("241", "ga"), ("242", "cg"), ("243", "cd"), ("244", "ao"),
        ("245", "gw"), ("248", "sc"), ("249", "sd"), ("250", "rw"), ("251", "et"),
        ("252", "so"), ("253", "dj"), ("254", "ke"), ("255", "tz"), ("256", "ug"),
        ("257", "bi"), ("258", "mz"), ("260", "zm"), ("261", "mg"), ("262", "re"),
        ("263", "zw"), ("264", "na"), ("265", "mw"), ("266", "ls"), ("267", "bw"),
        ("268", "sz"), ("269", "km"), ("291", "er"), ("297", "aw"), ("298", "fo"),
        ("299", "gl"),
        ("350", "gi"), ("351", "pt"), ("352", "lu"), ("353", "ie"), ("354", "is"),
        ("355", "al"), ("356", "mt"), ("357", "cy"), ("358", "fi"), ("359", "bg"),
        ("370", "lt"), ("371", "lv"), ("372", "ee"), ("373", "md"), ("374", "am"),
        ("375", "by"), ("376", "ad"), ("377", "mc"), ("378", "sm"), ("380", "ua"),
        ("381", "rs"), ("382", "me"), ("383", "xk"), ("385", "hr"), ("386", "si"),
        ("387", "ba"), ("389", "mk"),
        ("420", "cz"), ("421", "sk"), ("423", "li"),
        ("500", "fk"), ("501", "bz"), ("502", "gt"), ("503", "sv"), ("504", "hn"),
        ("505", "ni"), ("506", "cr"), ("507", "pa"), ("509", "ht"),
        ("590", "gp"), ("591", "bo"), ("592", "gy"), ("593", "ec"), ("594", "gf"),
        ("595", "py"), ("596", "mq"), ("597", "sr"), ("598", "uy"), ("599", "cw"),
        ("670", "tl"), ("673", "bn"), ("674", "nr"), ("675", "pg"), ("676", "to"),
        ("677", "sb"), ("678", "vu"), ("679", "fj"), ("680", "pw"), ("685", "ws"),
        ("686", "ki"), ("687", "nc"), ("689", "pf"), ("691", "fm"), ("692", "mh"),
        ("852", "hk"), ("853", "mo"), ("855", "kh"), ("856", "la"),
        ("880", "bd"), ("886", "tw"),
        ("960", "mv"), ("961", "lb"), ("962", "jo"), ("963", "sy"), ("964", "iq"),
        ("965", "kw"), ("966", "sa"), ("967", "ye"), ("968", "om"), ("970", "ps"),
        ("971", "ae"), ("972", "il"), ("973", "bh"), ("974", "qa"), ("975", "bt"),
        ("976", "mn"), ("977", "np"),
        ("992", "tj"), ("993", "tm"), ("994", "az"), ("995", "ge"), ("996", "kg"),
        ("998", "uz"),
        # 2-digit codes
        ("20", "eg"), ("27", "za"), ("30", "gr"), ("31", "nl"), ("32", "be"),
        ("33", "fr"), ("34", "es"), ("36", "hu"), ("39", "it"), ("40", "ro"),
        ("41", "ch"), ("43", "at"), ("44", "gb"), ("45", "dk"), ("46", "se"),
        ("47", "no"), ("48", "pl"), ("49", "de"), ("51", "pe"), ("52", "mx"),
        ("53", "cu"), ("54", "ar"), ("55", "br"), ("56", "cl"), ("57", "co"),
        ("58", "ve"), ("60", "my"), ("61", "au"), ("62", "id"), ("63", "ph"),
        ("64", "nz"), ("65", "sg"), ("66", "th"), ("81", "jp"), ("82", "kr"),
        ("84", "vn"), ("86", "cn"), ("90", "tr"), ("91", "in"), ("92", "pk"),
        ("93", "af"), ("94", "lk"), ("95", "mm"), ("98", "ir"),
        # 1-digit codes
        ("7", "ru"), ("1", "us"),
    ],
    key=lambda item: len(item[0]),
    reverse=True,
)


def detect_country_from_uid(uid: str) -> str:
    """Detect ISO-2 country short name (e.g. 'gb', 'de', 'it', 'bd', 'us') from a phone UID."""
    s = uid.strip()
    if not s or "@" in s:
        return ""
    compact = re.sub(r"[\s\-().]", "", s)
    has_intl_prefix = False
    if compact.startswith("+"):
        digits = compact[1:]
        has_intl_prefix = True
    elif compact.startswith("00"):
        digits = compact[2:]
        has_intl_prefix = True
    elif re.fullmatch(r"\d{9,13}", compact) and not compact.startswith(("0", "1000", "615")):
        digits = compact
    else:
        return ""

    if not digits.isdigit() or len(digits) < 7 or len(digits) > 15:
        return ""

    for prefix, cc in PHONE_COUNTRY_MAP:
        if not has_intl_prefix and len(prefix) == 1:
            # Without '+' or '00', only accept 1-prefix for strict 11-digit NANP (+1) or Russian (+7) numbers
            if prefix == "1" and len(digits) != 11:
                continue
            if prefix == "7" and len(digits) != 11:
                continue
        if digits.startswith(prefix):
            return cc
    return ""


def parse_proxy_entries(raw: str) -> Tuple[List[Dict[str, str]], List[str]]:
    """Parse proxy strings in any common format:
      - user:pass:host:port   (NiceProxy / 9Proxy generator format)
      - host:port:user:pass
      - host:port
      - http://user:pass@host:port
      - socks5://user:pass@host:port
      - user:pass@host:port
    """
    entries: List[Dict[str, str]] = []
    errors: List[str] = []

    for idx, raw_line in enumerate(raw.splitlines(), start=1):
        line = raw_line.strip()
        if not line or line.startswith("#"):
            continue
        # Skip pure index lines like "1", "2" from copy-pasted batch tables
        if line.isdigit():
            continue

        try:
            scheme = "http"
            scheme_match = re.match(r"^(https?|socks5?)://", line, flags=re.IGNORECASE)
            if scheme_match:
                raw_scheme = scheme_match.group(1).lower()
                scheme = "socks5" if raw_scheme.startswith("socks") else "http"
                cleaned = line[scheme_match.end():].rstrip("/")
            else:
                cleaned = line.rstrip("/")

            if "@" in cleaned:
                auth_part, addr_part = cleaned.rsplit("@", 1)
                user, pwd = (auth_part.split(":", 1) + [""])[:2]
                host, port = addr_part.split(":", 1)
                if not host or not port.isdigit():
                    raise ValueError("Invalid host:port")
                entries.append(
                    {
                        "scheme": scheme,
                        "host": host.strip(),
                        "port": port.strip(),
                        "username": user.strip(),
                        "password": pwd.strip(),
                    }
                )
                continue

            parts = [p.strip() for p in cleaned.split(":")]
            if len(parts) == 2 and parts[1].isdigit():
                entries.append({"scheme": scheme, "host": parts[0], "port": parts[1], "username": "", "password": ""})
            elif len(parts) == 4:
                if parts[1].isdigit():
                    # host:port:user:pass
                    entries.append(
                        {
                            "scheme": scheme,
                            "host": parts[0],
                            "port": parts[1],
                            "username": parts[2],
                            "password": parts[3],
                        }
                    )
                elif parts[3].isdigit():
                    # user:pass:host:port (NiceProxy standard)
                    entries.append(
                        {
                            "scheme": scheme,
                            "host": parts[2],
                            "port": parts[3],
                            "username": parts[0],
                            "password": parts[1],
                        }
                    )
                else:
                    raise ValueError("Port must be numeric")
            else:
                raise ValueError("Use user:pass:host:port, host:port:user:pass, or http://user:pass@host:port")
        except Exception as exc:
            errors.append(f"Line {idx}: {exc}")

    return entries, errors


def _is_geo_parameterized_proxy(host: str, username: str) -> bool:
    h = host.lower()
    u = username.lower()
    return (
        "niceproxy" in h
        or "9proxy" in h
        or "-ssid-" in u
        or "-country-" in u
        or "_country_" in u
        or "-region-" in u
        or "-sst-" in u
    )


def build_proxy_for_account(proxy_entry: Dict[str, str], uid: str, auto_country: bool = True) -> Dict[str, str]:
    """Customize multi-provider proxy username with detected country short code cleanly."""
    scheme = proxy_entry.get("scheme", "http")
    host = proxy_entry["host"]
    port = proxy_entry["port"]
    raw_username = proxy_entry.get("username", "")
    username = raw_username
    password = proxy_entry.get("password", "")
    cc = detect_country_from_uid(uid) if auto_country else ""
    host_low = host.lower()
    is_nice_or_9 = ("niceproxy" in host_low) or ("9proxy" in host_low)

    if username and _is_geo_parameterized_proxy(host, username):
        if cc:
            if re.search(r"-country-[A-Za-z]{2}\b", username, re.IGNORECASE):
                username = re.sub(
                    r"-country-([A-Za-z]{2})\b",
                    lambda m: f"-country-{cc.upper() if m.group(1).isupper() else cc.lower()}",
                    username,
                    count=1,
                    flags=re.IGNORECASE,
                )
            elif re.search(r"_country_[A-Za-z]{2}\b", username, re.IGNORECASE):
                username = re.sub(
                    r"_country_([A-Za-z]{2})\b",
                    lambda m: f"_country_{cc.upper() if m.group(1).isupper() else cc.lower()}",
                    username,
                    count=1,
                    flags=re.IGNORECASE,
                )
            elif re.search(r"-region-[A-Za-z]{2}\b", username, re.IGNORECASE):
                username = re.sub(
                    r"-region-([A-Za-z]{2})\b",
                    lambda m: f"-region-{cc.upper() if m.group(1).isupper() else cc.lower()}",
                    username,
                    count=1,
                    flags=re.IGNORECASE,
                )
            elif is_nice_or_9:
                if re.search(r"-ssid-[A-Za-z0-9]+", username, re.IGNORECASE):
                    username = re.sub(
                        r"(-ssid-[A-Za-z0-9]+)",
                        f"-country-{cc}\\1",
                        username,
                        count=1,
                        flags=re.IGNORECASE,
                    )
                else:
                    username = f"{username}-country-{cc}"

        # Rotate session ID ONLY if provider natively uses -ssid- or is NiceProxy/9Proxy
        rand_ssid = "".join(random.choices(string.ascii_letters + string.digits, k=10))
        if re.search(r"-ssid-[A-Za-z0-9]+", username, re.IGNORECASE):
            username = re.sub(
                r"-ssid-[A-Za-z0-9]+",
                f"-ssid-{rand_ssid}",
                username,
                count=1,
                flags=re.IGNORECASE,
            )
        elif is_nice_or_9:
            username = f"{username}-ssid-{rand_ssid}-sst-5"

    return {
        "scheme": scheme,
        "host": host,
        "port": port,
        "username": username,
        "password": password,
        "country": cc or "auto",
        "expected_country": cc,
        "is_geo_dynamic": bool(raw_username and _is_geo_parameterized_proxy(host, raw_username)),
        "raw_entry": dict(proxy_entry),
    }


def _extract_geo_from_response(raw_text: str) -> Dict[str, str]:
    """Extract IP and ISO-2 country short code from proxy IP-check response, rejecting HTML error pages."""
    info: Dict[str, str] = {"ip": "", "country": "", "raw": raw_text[:350]}
    txt_strip = raw_text.lstrip()
    txt_low = raw_text.lower()
    if txt_strip.startswith("<") or any(
        err in txt_low
        for err in ("temporarily unavailable", "bad gateway", "proxy authentication", "access denied", "cloudflare")
    ):
        return info

    def _valid_ip(val: str) -> str:
        v = str(val or "").strip()
        if re.fullmatch(r"(?:\d{1,3}\.){3}\d{1,3}", v):
            return v
        if ":" in v and len(v) <= 45 and re.fullmatch(r"[0-9a-fA-F:]+", v):
            return v
        return ""

    try:
        data = json.loads(raw_text)
        if isinstance(data, dict):
            if data.get("success") is False or str(data.get("status", "")).lower() == "fail":
                return info
            ip_val = _valid_ip(data.get("ip") or data.get("query") or data.get("ipAddress") or "")
            cc_val = (
                data.get("country_code")
                or data.get("countryCode")
                or data.get("country_iso")
                or data.get("iso_code")
                or data.get("country")
                or ""
            )
            if isinstance(cc_val, dict):
                cc_val = cc_val.get("iso_code") or cc_val.get("code") or ""
            cc_str = str(cc_val).strip().lower()
            if len(cc_str) > 2 and isinstance(data.get("country_code"), str):
                cc_str = data["country_code"].strip().lower()
            info["ip"] = ip_val
            info["country"] = cc_str[:2] if len(cc_str) == 2 else cc_str
    except Exception:
        ip_m = re.search(r"\b(\d{1,3}(?:\.\d{1,3}){3})\b", raw_text)
        if ip_m:
            info["ip"] = ip_m.group(1)
    return info


def verify_proxy_geo(proxy_entry: Dict[str, str], timeout: int = 10) -> Tuple[bool, Dict[str, str]]:
    """Verify proxy connectivity AND extract verified exit IP + country short code."""
    scheme = proxy_entry.get("scheme", "http")
    host = proxy_entry["host"]
    port = proxy_entry["port"]
    user = proxy_entry.get("username", "")
    pwd = proxy_entry.get("password", "")
    if user:
        u_enc = urllib.parse.quote(user, safe="")
        p_enc = urllib.parse.quote(pwd, safe="")
        proxy_url = f"{scheme}://{u_enc}:{p_enc}@{host}:{port}"
    else:
        proxy_url = f"{scheme}://{host}:{port}"

    test_urls = (
        "https://ip-info.9proxy.com",
        "http://ip-api.com/json/",
        "https://api.ipify.org?format=json",
        "https://ipwho.is/",
    )
    last_err = "Proxy check failed"
    for target in test_urls:
        try:
            if _requests is not None:
                resp = _requests.get(
                    target,
                    proxies={"http": proxy_url, "https": proxy_url},
                    timeout=(min(2.5, float(timeout)), float(timeout)),
                )
                txt = (resp.text or "").strip()
                if resp.status_code == 200 and txt:
                    geo = _extract_geo_from_response(txt)
                    if geo.get("ip"):
                        return True, geo
                    last_err = txt[:140]
            else:
                if scheme == "socks5":
                    raise RuntimeError("Install `requests[socks]` for SOCKS5 pre-check")
                handler = urllib.request.ProxyHandler({"http": proxy_url, "https": proxy_url})
                opener = urllib.request.build_opener(handler)
                with opener.open(target, timeout=timeout) as resp:
                    txt = resp.read().decode("utf-8", errors="replace").strip()
                    if txt:
                        geo = _extract_geo_from_response(txt)
                        if geo.get("ip"):
                            return True, geo
                        last_err = txt[:140]
        except Exception as exc:
            last_err = str(exc)
            err_low = last_err.lower()
            if any(
                fatal in err_low
                for fatal in (
                    "407",
                    "proxy authentication",
                    "401",
                    "connection refused",
                    "name or service not known",
                    "failed to resolve",
                    "missing dependencies for socks",
                )
            ):
                break
            continue
    return False, {"ip": "", "country": "", "raw": last_err}


def test_proxy_connection(proxy_entry: Dict[str, str], timeout: int = 10) -> Tuple[bool, str]:
    """Verify proxy connectivity using ipwho.is / 9proxy / ip-api / ipify endpoint."""
    ok, geo = verify_proxy_geo(proxy_entry, timeout=timeout)
    if ok:
        parts = []
        if geo.get("ip"):
            parts.append(f"IP: {geo['ip']}")
        if geo.get("country"):
            parts.append(f"Country: {geo['country'].upper()}")
        summary = " | ".join(parts) if parts else geo.get("raw", "OK")
        return True, f"{summary}\n{geo.get('raw', '')}"[:350]
    return False, geo.get("raw", "Proxy check failed")


def create_chrome_proxy_extension(
    host: str, port: str, username: str, password: str, scheme: str = "http"
) -> str:
    """Create a temporary unpacked Chrome extension directory for authenticated HTTP/SOCKS5 proxies."""
    ext_dir = tempfile.mkdtemp(prefix="fb_proxy_ext_")
    proxy_scheme = "socks5" if scheme == "socks5" else "http"
    manifest = {
        "version": "1.0.0",
        "manifest_version": 2,
        "name": "FB Proxy Auth",
        "permissions": ["proxy", "tabs", "unlimitedStorage", "storage", "<all_urls>", "webRequest", "webRequestBlocking"],
        "background": {"scripts": ["background.js"]},
        "minimum_chrome_version": "22.0.0",
    }
    background_js = f"""
var config = {{
    mode: "fixed_servers",
    rules: {{
        singleProxy: {{
            scheme: {json.dumps(proxy_scheme)},
            host: {json.dumps(host)},
            port: parseInt({json.dumps(str(port))}, 10)
        }},
        bypassList: ["localhost", "127.0.0.1"]
    }}
}};
chrome.proxy.settings.set({{value: config, scope: "regular"}}, function() {{}});
function callbackFn(details) {{
    return {{
        authCredentials: {{
            username: {json.dumps(username)},
            password: {json.dumps(password)}
        }}
    }};
}}
chrome.webRequest.onAuthRequired.addListener(
    callbackFn,
    {{urls: ["<all_urls>"]}},
    ["blocking"]
);
"""
    (Path(ext_dir) / "manifest.json").write_text(json.dumps(manifest), encoding="utf-8")
    (Path(ext_dir) / "background.js").write_text(background_js, encoding="utf-8")
    return ext_dir


class LocalProxyTunnel:
    """Lightweight per-browser local HTTP proxy tunnel supporting upstream HTTP & SOCKS5 auth.

    Avoids Chrome Manifest V2 proxy extension blocks in modern headless Chromium (v130+).
    """

    def __init__(self, host: str, port: str, username: str = "", password: str = "", scheme: str = "http") -> None:
        self.upstream_host = host
        self.upstream_port = int(port)
        self.username = username or ""
        self.password = password or ""
        self.scheme = (scheme or "http").lower()
        self._stop_event = threading.Event()
        self._server_sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        self._server_sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self._server_sock.bind(("127.0.0.1", 0))
        self._server_sock.listen(64)
        self._server_sock.settimeout(0.5)
        self.port: int = self._server_sock.getsockname()[1]
        self._accept_thread = threading.Thread(target=self._accept_loop, daemon=True)
        self._accept_thread.start()

    def stop(self) -> None:
        self._stop_event.set()
        try:
            self._server_sock.close()
        except Exception:
            pass

    def _auth_header_line(self) -> str:
        if not self.username and not self.password:
            return ""
        tok = base64.b64encode(f"{self.username}:{self.password}".encode("utf-8")).decode("ascii")
        return f"Proxy-Authorization: Basic {tok}\r\n"

    def _connect_socks5(self, target_host: str, target_port: int) -> socket.socket:
        try:
            import socks as _pysocks
            up = _pysocks.socksocket()
            up.settimeout(18)
            up.set_proxy(
                _pysocks.SOCKS5,
                self.upstream_host,
                self.upstream_port,
                rdns=True,
                username=self.username or None,
                password=self.password or None,
            )
            up.connect((target_host, int(target_port)))
            return up
        except ImportError:
            pass

        # Pure-socket RFC 1928 + RFC 1929 SOCKS5 client fallback
        up = socket.create_connection((self.upstream_host, self.upstream_port), timeout=18)
        methods = b"\x00\x02" if (self.username or self.password) else b"\x00"
        up.sendall(bytes([0x05, len(methods)]) + methods)
        resp = up.recv(2)
        if len(resp) < 2 or resp[0] != 0x05:
            up.close()
            raise RuntimeError("Invalid SOCKS5 greeting")
        if resp[1] == 0x02:
            u_b = self.username.encode("utf-8")
            p_b = self.password.encode("utf-8")
            up.sendall(bytes([0x01, len(u_b)]) + u_b + bytes([len(p_b)]) + p_b)
            auth_resp = up.recv(2)
            if len(auth_resp) < 2 or auth_resp[1] != 0x00:
                up.close()
                raise RuntimeError("SOCKS5 authentication failed")
        elif resp[1] != 0x00:
            up.close()
            raise RuntimeError("SOCKS5 auth method rejected")

        h_b = target_host.encode("utf-8")
        req = bytes([0x05, 0x01, 0x00, 0x03, len(h_b)]) + h_b + struct.pack(">H", int(target_port))
        up.sendall(req)
        reply = up.recv(4)
        if len(reply) < 4 or reply[1] != 0x00:
            up.close()
            raise RuntimeError(f"SOCKS5 connect error: {reply[1] if len(reply) >= 2 else 'empty'}")
        atyp = reply[3]
        if atyp == 0x01:
            up.recv(6)
        elif atyp == 0x03:
            alen = up.recv(1)[0]
            up.recv(alen + 2)
        elif atyp == 0x04:
            up.recv(18)
        return up

    @staticmethod
    def _relay(src: socket.socket, dst: socket.socket) -> None:
        try:
            while True:
                data = src.recv(65536)
                if not data:
                    break
                dst.sendall(data)
        except Exception:
            pass
        finally:
            try:
                dst.shutdown(socket.SHUT_WR)
            except Exception:
                pass

    def _pipe(self, c_sock: socket.socket, u_sock: socket.socket) -> None:
        t1 = threading.Thread(target=self._relay, args=(c_sock, u_sock), daemon=True)
        t2 = threading.Thread(target=self._relay, args=(u_sock, c_sock), daemon=True)
        t1.start()
        t2.start()
        t1.join()
        t2.join()

    def _accept_loop(self) -> None:
        while not self._stop_event.is_set():
            try:
                client_sock, _ = self._server_sock.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            threading.Thread(target=self._handle_client, args=(client_sock,), daemon=True).start()

    def _handle_client(self, client_sock: socket.socket) -> None:
        up_sock: Optional[socket.socket] = None
        try:
            client_sock.settimeout(25)
            buf = b""
            while b"\r\n\r\n" not in buf and len(buf) < 65536:
                chunk = client_sock.recv(8192)
                if not chunk:
                    return
                buf += chunk
            if b"\r\n\r\n" not in buf:
                return
            header_bytes, body_rest = buf.split(b"\r\n\r\n", 1)
            header_text = header_bytes.decode("latin-1", errors="replace")
            lines = header_text.split("\r\n")
            if not lines:
                return
            parts = lines[0].split()
            if len(parts) < 3:
                return
            method, target, proto = parts[0].upper(), parts[1], parts[2]

            if method == "CONNECT":
                if ":" in target:
                    t_host, t_port_s = target.rsplit(":", 1)
                    t_port = int(t_port_s) if t_port_s.isdigit() else 443
                else:
                    t_host, t_port = target, 443
                t_host = t_host.strip("[]")

                if self.scheme.startswith("socks"):
                    up_sock = self._connect_socks5(t_host, t_port)
                    client_sock.sendall(b"HTTP/1.1 200 Connection Established\r\n\r\n")
                else:
                    up_sock = socket.create_connection((self.upstream_host, self.upstream_port), timeout=20)
                    connect_req = (
                        f"CONNECT {t_host}:{t_port} HTTP/1.1\r\n"
                        f"Host: {t_host}:{t_port}\r\n"
                        f"{self._auth_header_line()}"
                        "Proxy-Connection: Keep-Alive\r\n\r\n"
                    ).encode("latin-1")
                    up_sock.sendall(connect_req)
                    up_buf = b""
                    while b"\r\n\r\n" not in up_buf and len(up_buf) < 16384:
                        ch = up_sock.recv(4096)
                        if not ch:
                            break
                        up_buf += ch
                    if b"\r\n\r\n" not in up_buf:
                        client_sock.sendall(b"HTTP/1.1 502 Bad Gateway\r\n\r\n")
                        return
                    up_hdr, up_rest = up_buf.split(b"\r\n\r\n", 1)
                    status_line = up_hdr.split(b"\r\n", 1)[0].decode("latin-1", errors="replace")
                    if " 200" not in status_line:
                        client_sock.sendall(up_hdr + b"\r\n\r\n")
                        return
                    client_sock.sendall(b"HTTP/1.1 200 Connection Established\r\n\r\n")
                    if up_rest:
                        client_sock.sendall(up_rest)

                if body_rest:
                    up_sock.sendall(body_rest)
                self._pipe(client_sock, up_sock)
                return

            # Plain HTTP request forwarding
            parsed_url = urllib.parse.urlsplit(target)
            if self.scheme.startswith("socks"):
                t_host = parsed_url.hostname or ""
                t_port = parsed_url.port or 80
                if not t_host:
                    for hline in lines[1:]:
                        if hline.lower().startswith("host:"):
                            hv = hline.split(":", 1)[1].strip()
                            t_host, _, tp = hv.partition(":")
                            t_port = int(tp) if tp.isdigit() else 80
                            break
                up_sock = self._connect_socks5(t_host, t_port)
                rel_path = parsed_url.path or "/"
                if parsed_url.query:
                    rel_path += f"?{parsed_url.query}"
                req_line = f"{method} {rel_path} {proto}\r\n"
                filtered_hdrs = [
                    ln for ln in lines[1:]
                    if not ln.lower().startswith(("proxy-connection:", "proxy-authorization:"))
                ]
                out_hdr = req_line + "\r\n".join(filtered_hdrs) + "\r\n\r\n"
                up_sock.sendall(out_hdr.encode("latin-1") + body_rest)
                self._pipe(client_sock, up_sock)
            else:
                up_sock = socket.create_connection((self.upstream_host, self.upstream_port), timeout=20)
                filtered_hdrs = [
                    ln for ln in lines[1:]
                    if not ln.lower().startswith("proxy-authorization:")
                ]
                auth_ln = self._auth_header_line().rstrip("\r\n")
                if auth_ln:
                    filtered_hdrs.append(auth_ln)
                out_hdr = lines[0] + "\r\n" + "\r\n".join(filtered_hdrs) + "\r\n\r\n"
                up_sock.sendall(out_hdr.encode("latin-1") + body_rest)
                self._pipe(client_sock, up_sock)
        except Exception:
            try:
                client_sock.sendall(b"HTTP/1.1 502 Bad Gateway\r\n\r\n")
            except Exception:
                pass
        finally:
            try:
                client_sock.close()
            except Exception:
                pass
            if up_sock is not None:
                try:
                    up_sock.close()
                except Exception:
                    pass


# ===========================================================================
# 3. Multi-Format Credential Parser & 2FA TOTP Generator
# ===========================================================================

_DIRECT_OTP_RE = re.compile(r"^\d{4,8}$")
_BASE32_CLEAN_RE = re.compile(r"^[A-Z2-7]+=*$")
_LABELED_LINE_RE = re.compile(
    r"^\s*(uid|id|user|username|email|mail|phone|number|num|mobile|tel|"
    r"pw|pass|password|pwd|2fa|fa|secret|secret_key|totp|key|otp|code)\s*[:=]\s*(.+?)\s*$",
    re.IGNORECASE,
)


def is_phone_number(val: str) -> bool:
    s = val.strip()
    if not s or "@" in s:
        return False
    compact = re.sub(r"[\s\-().]", "", s)
    if re.fullmatch(r"\+\d{7,15}", compact):
        return True
    if re.fullmatch(r"00\d{7,15}", compact) or re.fullmatch(r"0\d{8,14}", compact):
        return True
    if re.fullmatch(r"\d{8,13}", compact) and not compact.startswith(("1000", "615")):
        return True
    return False


def is_direct_otp(val: str) -> bool:
    compact = re.sub(r"\s+", "", val.strip())
    return bool(_DIRECT_OTP_RE.fullmatch(compact))


def normalize_base32_secret(val: str) -> str:
    return re.sub(r"[\s\-]+", "", val.strip()).upper()


def is_base32_secret(val: str) -> bool:
    cleaned = normalize_base32_secret(val)
    if not cleaned or "@" in cleaned or "=" in cleaned.rstrip("="):
        return False
    raw_no_pad = cleaned.rstrip("=")
    if len(raw_no_pad) < 12 or not any("A" <= ch <= "Z" for ch in raw_no_pad):
        return False
    if not _BASE32_CLEAN_RE.fullmatch(cleaned):
        return False
    padded = raw_no_pad + "=" * ((8 - len(raw_no_pad) % 8) % 8)
    try:
        base64.b32decode(padded, casefold=True)
        return True
    except Exception:
        return False


def generate_otp(secret_key: str) -> str:
    if not secret_key or not secret_key.strip():
        raise ValueError("secret_key cannot be empty")
    if is_direct_otp(secret_key):
        return re.sub(r"\s+", "", secret_key.strip())
    try:
        cleaned = normalize_base32_secret(secret_key)
        raw_no_pad = cleaned.rstrip("=")
        padded = raw_no_pad + "=" * ((8 - len(raw_no_pad) % 8) % 8)
        try:
            import pyotp
            return pyotp.TOTP(padded).now()
        except ImportError:
            key = base64.b32decode(padded, casefold=True)
            counter = int(time.time() // 30)
            msg = struct.pack(">Q", counter)
            digest = hmac.new(key, msg, hashlib.sha1).digest()
            offset = digest[-1] & 0x0F
            code_int = struct.unpack(">I", digest[offset : offset + 4])[0] & 0x7FFFFFFF
            return f"{code_int % 1000000:06d}"
    except Exception as e:
        raise ValueError(f"Invalid 2FA secret key: {e}")


def _split_line_parts(line: str) -> List[str]:
    for delim in ("|", "\t", ";", ":", ","):
        if delim in line:
            return [p.strip() for p in line.split(delim)]
    return [p.strip() for p in line.split() if p.strip()]


def _map_labeled_key(key: str) -> str:
    k = key.strip().lower()
    if k in ("uid", "id", "user", "username", "email", "mail", "phone", "number", "num", "mobile", "tel"):
        return "uid"
    if k in ("pw", "pass", "password", "pwd"):
        return "pw"
    if k in ("2fa", "fa", "secret", "secret_key", "totp", "key"):
        return "secret_key"
    if k in ("otp", "code"):
        return "otp"
    return ""


def _parse_labeled_pairs(lines: List[str]) -> Dict[str, str]:
    result: Dict[str, str] = {"uid": "", "pw": "", "secret_key": "", "otp": "", "format": "labeled"}
    matched_any = False
    for line in lines:
        segments = [seg.strip() for seg in re.split(r"[|;\t]+", line) if seg.strip()]
        for seg in segments:
            m = _LABELED_LINE_RE.match(seg)
            if not m:
                return {}
            field = _map_labeled_key(m.group(1))
            val = m.group(2).strip()
            if field:
                matched_any = True
                if field == "otp" and is_base32_secret(val):
                    result["secret_key"] = normalize_base32_secret(val)
                elif field == "secret_key" and is_direct_otp(val):
                    result["otp"] = re.sub(r"\s+", "", val)
                else:
                    result[field] = normalize_base32_secret(val) if field == "secret_key" else val
    if not matched_any or not result["uid"]:
        return {}
    if not result["pw"] and result["otp"]:
        result["format"] = "number:otp"
    return result


def _parse_json_input(s: str) -> List[Dict[str, str]]:
    data: Any = json.loads(s)
    items = data if isinstance(data, list) else [data]
    parsed: List[Dict[str, str]] = []
    for item in items:
        if not isinstance(item, dict):
            raise ValueError("JSON entries must be objects")
        lowered = {str(k).strip().lower(): str(v).strip() for k, v in item.items() if v is not None}
        uid = (
            lowered.get("uid")
            or lowered.get("id")
            or lowered.get("number")
            or lowered.get("phone")
            or lowered.get("email")
            or lowered.get("user")
            or lowered.get("username")
            or ""
        )
        pw = lowered.get("pw") or lowered.get("password") or lowered.get("pass") or ""
        secret_key = (
            lowered.get("secret_key")
            or lowered.get("2fa")
            or lowered.get("totp")
            or lowered.get("secret")
            or ""
        )
        otp = lowered.get("otp") or lowered.get("code") or ""
        if secret_key and is_direct_otp(secret_key) and not otp:
            otp = re.sub(r"\s+", "", secret_key)
            secret_key = ""
        elif secret_key:
            secret_key = normalize_base32_secret(secret_key)
        fmt = "number:otp" if (not pw and otp) else "json"
        parsed.append({"uid": uid, "pw": pw, "secret_key": secret_key, "otp": otp, "format": fmt})
    return parsed


def _parse_single_line(line: str) -> Dict[str, str]:
    labeled = _parse_labeled_pairs([line])
    if labeled:
        return labeled

    parts = _split_line_parts(line)
    if len(parts) < 2:
        raise ValueError("Invalid format. Supported: UID|PW|2FA, UID:PW, number:otp, or number|otp")

    if len(parts) == 2:
        p1, p2 = parts[0], parts[1]
        if is_phone_number(p1) and is_direct_otp(p2):
            return {"uid": p1.strip(), "pw": "", "secret_key": "", "otp": re.sub(r"\s+", "", p2), "format": "number:otp"}
        if is_base32_secret(p2):
            return {"uid": p1.strip(), "pw": "", "secret_key": normalize_base32_secret(p2), "otp": "", "format": "uid|2fa"}
        return {"uid": p1.strip(), "pw": p2, "secret_key": "", "otp": "", "format": "uid|pw"}

    if len(parts) == 3:
        uid, pw, third = parts[0], parts[1], parts[2]
        if not third:
            return {"uid": uid.strip(), "pw": pw, "secret_key": "", "otp": "", "format": "uid|pw|"}
        if is_direct_otp(third):
            return {"uid": uid.strip(), "pw": pw, "secret_key": "", "otp": re.sub(r"\s+", "", third), "format": "uid|pw|otp"}
        return {"uid": uid.strip(), "pw": pw, "secret_key": normalize_base32_secret(third), "otp": "", "format": "uid|pw|2fa"}

    uid, pw = parts[0], parts[1]
    secret_key = ""
    otp = ""
    for extra in parts[2:]:
        if not extra:
            continue
        if not secret_key and is_base32_secret(extra):
            secret_key = normalize_base32_secret(extra)
            break
        if not otp and is_direct_otp(extra):
            otp = re.sub(r"\s+", "", extra)
    return {"uid": uid.strip(), "pw": pw, "secret_key": secret_key, "otp": otp, "format": "via_extended"}


def _validate_parsed(data: Dict[str, str]) -> Tuple[bool, str]:
    if not data.get("uid"):
        return False, "UID / Number is empty"
    if not data.get("pw") and not data.get("otp") and not data.get("secret_key"):
        return False, "Password or OTP is empty"
    return True, "OK"


def process_via_batch(s: str) -> Tuple[List[Dict[str, str]], List[str]]:
    if not isinstance(s, str) or not s.strip():
        return [], ["Input is empty"]

    stripped = s.strip()
    valid: List[Dict[str, str]] = []
    errors: List[str] = []

    if stripped.startswith(("{", "[")):
        try:
            items = _parse_json_input(stripped)
            for idx, item in enumerate(items, start=1):
                ok, msg = _validate_parsed(item)
                if ok:
                    valid.append(item)
                else:
                    errors.append(f"Item {idx}: {msg}")
            return valid, errors
        except Exception as exc:
            return [], [f"Invalid JSON: {exc}"]

    lines = [ln.strip() for ln in stripped.splitlines() if ln.strip() and not ln.strip().startswith("#")]
    if not lines:
        return [], ["Input is empty"]

    if len(lines) > 1:
        labeled = _parse_labeled_pairs(lines)
        if labeled:
            ok, msg = _validate_parsed(labeled)
            return ([labeled], []) if ok else ([], [msg])

    for idx, line in enumerate(lines, start=1):
        try:
            item = _parse_single_line(line)
            ok, msg = _validate_parsed(item)
            if ok:
                valid.append(item)
            else:
                errors.append(f"Line {idx}: {msg}")
        except ValueError as exc:
            errors.append(f"Line {idx} ({line[:30]}): {exc}")

    return valid, errors


# ===========================================================================
# 4. Selenium Facebook Auto-Login & Proxy-Protected OTP Automation
# ===========================================================================

class LoginSessionController:
    def __init__(self) -> None:
        self.stop_event = threading.Event()
        self.next_event = threading.Event()
        self._lock = threading.Lock()
        self._driver = None
        self._drivers: List[Any] = []
        self.current_index = 0
        self.completed_count = 0
        self.total = 0
        self.current_uid = ""
        self.running = False

    def set_driver(self, driver) -> None:
        with self._lock:
            self._driver = driver
            if driver is not None and driver not in self._drivers:
                self._drivers.append(driver)

    def unregister_driver(self, driver) -> None:
        with self._lock:
            if driver in self._drivers:
                self._drivers.remove(driver)
            if self._driver is driver:
                self._driver = self._drivers[-1] if self._drivers else None

    def mark_done(self) -> int:
        with self._lock:
            self.completed_count += 1
            if self.completed_count > self.current_index:
                self.current_index = self.completed_count
            return self.completed_count

    def get_driver(self):
        with self._lock:
            if self._driver is not None:
                return self._driver
            return self._drivers[-1] if self._drivers else None

    def stop(self) -> None:
        self.stop_event.set()
        self.next_event.set()
        with self._lock:
            drvs = list(self._drivers)
            if self._driver is not None and self._driver not in drvs:
                drvs.append(self._driver)
        for drv in drvs:
            try:
                drv.quit()
            except Exception:
                pass

    def skip_to_next(self) -> None:
        self.next_event.set()
        drv = self.get_driver()
        if drv is not None:
            try:
                drv.quit()
            except Exception:
                pass

    def capture_screenshot(self) -> Optional[bytes]:
        drv = self.get_driver()
        if drv is None:
            return None
        try:
            return drv.get_screenshot_as_png()
        except Exception:
            return None

    def send_otp_now(self, code_or_secret: str) -> Tuple[bool, str]:
        drv = self.get_driver()
        if drv is None:
            return False, "No active browser window"
        try:
            from selenium.webdriver.common.by import By
            from selenium.webdriver.common.keys import Keys
        except Exception:
            return False, "Selenium not available"

        try:
            code = generate_otp(code_or_secret)
        except Exception as e:
            return False, str(e)

        locators = [
            (By.XPATH, "//*[@id='_r_7_']"),
            (By.NAME, "approvals_code"),
            (By.ID, "recovery_code_entry"),
            (By.NAME, "n"),
            (By.NAME, "code"),
            (By.CSS_SELECTOR, "input[autocomplete='one-time-code']"),
            (By.CSS_SELECTOR, "input[placeholder*='code' i]"),
            (By.CSS_SELECTOR, "input[aria-label*='code' i]"),
            (By.XPATH, "//input[@type='text']"),
            (By.XPATH, "//input[@type='tel']"),
            (By.XPATH, "//input[@type='number']"),
        ]
        target = None
        for by, val in locators:
            try:
                for el in drv.find_elements(by, val):
                    if el and el.is_displayed():
                        name_attr = (el.get_attribute("name") or "").lower()
                        id_attr = (el.get_attribute("id") or "").lower()
                        if name_attr not in ("email", "pass") and id_attr not in ("email", "pass"):
                            target = el
                            break
                if target is not None:
                    break
            except Exception:
                continue

        if target is None:
            return False, "OTP/2FA input field not found on current page"

        try:
            drv.execute_script(
                "var el=arguments[0],val=arguments[1];el.focus();"
                "var d=Object.getOwnPropertyDescriptor(Object.getPrototypeOf(el),'value');"
                "if(d&&d.set){d.set.call(el,val);}else{el.value=val;}"
                "el.dispatchEvent(new Event('input',{bubbles:true}));"
                "el.dispatchEvent(new Event('change',{bubbles:true}));",
                target,
                code,
            )
        except Exception:
            target.clear()
            target.send_keys(code)

        time.sleep(0.5)
        submitted = False
        for xpath in (
            "//button[@type='submit']",
            "//button[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'continue')]",
            "//div[@role='button' and contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'continue')]",
        ):
            try:
                for btn in drv.find_elements(By.XPATH, xpath):
                    if btn.is_displayed():
                        btn.click()
                        submitted = True
                        break
                if submitted:
                    break
            except Exception:
                continue
        if not submitted:
            target.send_keys(Keys.ENTER)
        return True, f"Submitted code {code}"


def run_facebook_login_batch(
    accounts: List[Dict[str, str]],
    on_status: Optional[Callable[[str], None]] = None,
    on_screenshot: Optional[Callable[[bytes, str], None]] = None,
    on_login_result: Optional[Callable[[Dict[str, str], bool, str, str], None]] = None,
    controller: Optional[LoginSessionController] = None,
    headless: bool = False,
    auto_close_after_submit: bool = False,
    proxy_resolver: Optional[Callable[[str], Optional[Dict[str, str]]]] = None,
    proxy_mandatory: bool = False,
    proxy_warmup_seconds: int = 3,
    target_password: Optional[str] = None,
    enable_2fa: bool = False,
    require_pw_change: bool = True,
    accept_series: str = "all",
    proxy_pool_size: int = 1,
) -> None:
    ctrl = controller or LoginSessionController()
    ctrl.running = True
    ctrl.total = len(accounts)

    def notify(msg: str) -> None:
        if on_status:
            try:
                on_status(msg)
            except Exception:
                pass

    def log_debug(msg: str) -> None:
        try:
            with open("selenium_debug.log", "a", encoding="utf-8") as f:
                f.write(msg + "\n")
        except Exception:
            pass

    def sleep_interruptible(seconds: int) -> bool:
        for _ in range(max(0, int(seconds))):
            if ctrl.stop_event.is_set() or ctrl.next_event.is_set():
                return False
            time.sleep(1)
        return True

    try:
        try:
            from selenium import webdriver
            from selenium.webdriver.common.by import By
            from selenium.webdriver.common.keys import Keys
            from selenium.webdriver.support.ui import WebDriverWait
            from selenium.webdriver.support import expected_conditions as EC
            from selenium.webdriver.chrome.service import Service
            from webdriver_manager.chrome import ChromeDriverManager
        except Exception:
            notify("Missing packages: run `pip install selenium webdriver-manager`")
            return

        set_value_script = """
var el = arguments[0], val = arguments[1];
el.focus();
el.scrollIntoView({block:'center'});
var proto = Object.getPrototypeOf(el);
var desc = Object.getOwnPropertyDescriptor(proto, 'value');
if (desc && desc.set) {
  desc.set.call(el, val);
} else {
  el.value = val;
}
el.dispatchEvent(new Event('input', {bubbles:true}));
el.dispatchEvent(new Event('change', {bubbles:true}));
"""

        def set_input_value(driver, el, value: str) -> None:
            try:
                driver.execute_script(set_value_script, el, value)
                time.sleep(0.15)
            except Exception as e:
                log_debug(f"JS set_value failed, falling back to send_keys: {e}")
                try:
                    el.click()
                except Exception:
                    pass
                el.clear()
                time.sleep(0.2)
                el.send_keys(value)

        def is_browser_open(driver) -> bool:
            try:
                return bool(driver.window_handles)
            except Exception:
                return False

        def safe_click(drv, el) -> bool:
            if el is None:
                return False
            try:
                el.click()
                return True
            except Exception:
                try:
                    drv.execute_script("arguments[0].scrollIntoView({block:'center'}); arguments[0].click();", el)
                    return True
                except Exception:
                    try:
                        el.find_element(By.XPATH, "..").click()
                        return True
                    except Exception:
                        return False

        def dismiss_cookie_banner(drv) -> None:
            for xp in (
                "//button[@data-cookiebanner='accept_button']",
                "//button[@data-testid='cookie-policy-manage-dialog-accept-button']",
                "//div[@role='button' and contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'allow all cookies')]",
                "//button[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'allow all cookies') or contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'accept all')]",
            ):
                try:
                    for b in drv.find_elements(By.XPATH, xp):
                        if b and b.is_displayed():
                            if safe_click(drv, b):
                                time.sleep(0.3)
                                return
                except Exception:
                    continue

        def has_chrome_proxy_error(drv) -> bool:
            try:
                src = drv.page_source or ""
            except Exception:
                return False
            return any(
                err in src
                for err in (
                    "ERR_PROXY_CONNECTION_FAILED",
                    "ERR_TUNNEL_CONNECTION_FAILED",
                    "ERR_PROXY_AUTH_UNSUPPORTED",
                    "ERR_INVALID_AUTH_CREDENTIALS",
                    "ERR_NO_SUPPORTED_PROXIES",
                )
            )

        def find_first_clickable(driver, wait, locators, max_wait: float = 4.0):
            deadline = time.monotonic() + max(0.5, float(max_wait))
            while True:
                for by, val in locators:
                    try:
                        els = driver.find_elements(by, val)
                        for el in els:
                            if el and el.is_displayed():
                                return el
                    except Exception:
                        pass
                if time.monotonic() >= deadline:
                    break
                time.sleep(0.15)
            return None

        def find_otp_field(driver, exclude_elements=()):
            specific_locators = [
                (By.XPATH, "//*[@id='_r_7_']"),
                (By.NAME, "approvals_code"),
                (By.ID, "recovery_code_entry"),
                (By.NAME, "n"),
                (By.NAME, "code"),
                (By.CSS_SELECTOR, "input[autocomplete='one-time-code']"),
                (By.CSS_SELECTOR, "input[placeholder*='code' i]"),
                (By.CSS_SELECTOR, "input[aria-label*='code' i]"),
                (By.CSS_SELECTOR, "input[placeholder*='OTP' i]"),
            ]
            for by, val in specific_locators:
                try:
                    for el in driver.find_elements(by, val):
                        if el and el.is_displayed() and el not in exclude_elements:
                            name_attr = (el.get_attribute("name") or "").lower()
                            id_attr = (el.get_attribute("id") or "").lower()
                            if name_attr in ("email", "pass") or id_attr in ("email", "pass", "identify_email"):
                                continue
                            return el
                except Exception:
                    continue

            try:
                cur_url = (driver.current_url or "").lower()
            except Exception:
                cur_url = ""
            if any(k in cur_url for k in ("checkpoint", "recover", "two_step", "confirm", "verify", "code")):
                for xpath in ("//input[@type='text']", "//input[@type='tel']", "//input[@type='number']"):
                    try:
                        for el in driver.find_elements(By.XPATH, xpath):
                            if el and el.is_displayed() and el not in exclude_elements:
                                name_attr = (el.get_attribute("name") or "").lower()
                                id_attr = (el.get_attribute("id") or "").lower()
                                if name_attr not in ("email", "pass") and id_attr not in ("email", "pass", "identify_email"):
                                    return el
                    except Exception:
                        continue
            return None

        def click_continue_or_enter(driver, code_field) -> None:
            continue_btn_xpaths = [
                "//*[@id='mount_0_0_PE']/div/div[1]/div/div[2]/div/div/div[1]/div[1]/div/div/div[1]/div/div/div/div[1]/div/div/div[3]/div/div[1]/div/div/div/div[1]/div/span/span",
                "//button[@name='reset_action']",
                "//button[@name='btn_continue']",
                "//button[@type='submit']",
                "//input[@type='submit']",
                "//button[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'continue')]",
                "//div[@role='button' and contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'continue')]",
                "//span[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'continue')]",
                "//button[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'confirm') or contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'next')]",
                "//div[@role='button' and (contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'confirm') or contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'next'))]",
                "//button[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'submit')]",
            ]
            clicked = False
            for xpath in continue_btn_xpaths:
                try:
                    for btn in driver.find_elements(By.XPATH, xpath):
                        if not btn.is_displayed():
                            continue
                        if safe_click(driver, btn):
                            clicked = True
                            break
                    if clicked:
                        break
                except Exception:
                    continue
            if not clicked and code_field is not None:
                try:
                    code_field.send_keys(Keys.ENTER)
                except Exception:
                    pass
                time.sleep(0.5)

        total = len(accounts)
        effective_headless_global = bool(
            headless or (sys.platform.startswith("linux") and not os.environ.get("DISPLAY"))
        )
        with _CHROMEDRIVER_INIT_LOCK:
            resolved_driver_bin = ""
            for cand_driver in (
                os.environ.get("CHROMEDRIVER_PATH", "").strip(),
                shutil.which("chromedriver") or "",
                "/usr/bin/chromedriver",
                "/usr/lib/chromium/chromedriver",
            ):
                if cand_driver and Path(cand_driver).is_file():
                    resolved_driver_bin = cand_driver
                    break
            if not resolved_driver_bin:
                try:
                    resolved_driver_bin = ChromeDriverManager().install()
                except Exception as e:
                    log_debug(f"ChromeDriverManager failed: {traceback.format_exc()}")
                    notify(f"ChromeDriver setup failed: {e}")
                    return

        def _process_one(idx: int, acc: Dict[str, str]) -> None:
            if ctrl.stop_event.is_set():
                return

            uid = acc.get("uid", "")
            pw = acc.get("pw", "")
            secret_key = acc.get("secret_key", "")
            direct_otp = acc.get("otp", "")
            fmt = acc.get("format", "auto")
            ctrl.current_uid = uid
            is_otp_recovery = (fmt == "number:otp") or (not pw and bool(direct_otp))

            proxy_info = proxy_resolver(uid) if proxy_resolver else None
            if proxy_mandatory and not proxy_info:
                notify(f"[{idx}/{total}] Proxy required but not configured!")
                if on_login_result:
                    try:
                        on_login_result(acc, False, "Proxy Not Configured", "none")
                    except Exception:
                        pass
                ctrl.mark_done()
                return

            proxy_label = "DIRECT"
            verified_ip = ""
            verified_cc = ""
            if proxy_info:
                expected_cc = (proxy_info.get("expected_country") or "").lower()
                proxy_ok = False
                geo_info: Dict[str, str] = {}
                fallback_pair: Optional[Tuple[Dict[str, str], Dict[str, str]]] = None
                attempts = 2 if proxy_pool_size <= 1 else min(int(proxy_pool_size), 3)
                for attempt in range(attempts):
                    if ctrl.stop_event.is_set() or ctrl.next_event.is_set():
                        break
                    if attempt > 0 and proxy_resolver:
                        cand = proxy_resolver(uid)
                        if cand:
                            proxy_info = cand
                    notify(
                        f"[{idx}/{total}] Checking proxy {attempt + 1}/{attempts} ({(proxy_info.get('country') or 'auto').upper()})..."
                    )
                    proxy_ok, geo_info = verify_proxy_geo(proxy_info, timeout=3)
                    if not proxy_ok and isinstance(proxy_info.get("raw_entry"), dict):
                        raw_e = dict(proxy_info["raw_entry"])
                        if raw_e.get("username") != proxy_info.get("username"):
                            raw_ok, raw_geo = verify_proxy_geo(raw_e, timeout=3)
                            if raw_ok:
                                proxy_ok = True
                                geo_info = raw_geo
                                proxy_info = {
                                    **proxy_info,
                                    "username": raw_e.get("username", ""),
                                    "password": raw_e.get("password", ""),
                                    "country": (raw_geo.get("country") or "auto"),
                                }
                    if proxy_ok:
                        actual_cc = (geo_info.get("country") or "").lower()
                        if expected_cc and actual_cc and actual_cc != expected_cc:
                            if fallback_pair is None:
                                fallback_pair = (proxy_info, geo_info)
                            if attempt < attempts - 1 and proxy_pool_size > 1:
                                notify(
                                    f"[{idx}/{total}] Geo mismatch ({actual_cc.upper()} != {expected_cc.upper()}), trying next proxy..."
                                )
                                continue
                        break

                if (not proxy_ok or (expected_cc and (geo_info.get("country") or "").lower() != expected_cc)) and fallback_pair is not None:
                    proxy_info, geo_info = fallback_pair
                    proxy_ok = True

                if not proxy_ok and proxy_mandatory:
                    err_reason = f"Proxy Failed: {geo_info.get('raw', 'Unreachable')[:80]}"
                    notify(f"[{idx}/{total}] {err_reason}")
                    if on_login_result:
                        try:
                            on_login_result(
                                acc,
                                False,
                                err_reason,
                                f"{proxy_info['host']}:{proxy_info['port']}",
                            )
                        except Exception:
                            pass
                    ctrl.mark_done()
                    return

                verified_ip = geo_info.get("ip", "")
                verified_cc = (geo_info.get("country") or proxy_info.get("country") or "auto").upper()
                if verified_ip:
                    proxy_label = f"{proxy_info['host']}:{proxy_info['port']} ({verified_cc} | {verified_ip})"
                else:
                    proxy_label = f"{proxy_info['host']}:{proxy_info['port']} ({verified_cc})"

            ext_dir: Optional[str] = None
            profile_dir: Optional[str] = None
            proxy_tunnel: Optional[LocalProxyTunnel] = None
            driver = None
            browser_slot_acquired = False

            def wipe_browser_data(drv) -> None:
                if drv is None:
                    return
                try:
                    drv.delete_all_cookies()
                except Exception:
                    pass
                try:
                    drv.execute_script(
                        "try{window.localStorage&&window.localStorage.clear();}catch(e){}"
                        "try{window.sessionStorage&&window.sessionStorage.clear();}catch(e){}"
                        "try{if(window.indexedDB&&indexedDB.databases){"
                        "indexedDB.databases().then(function(dbs){dbs.forEach(function(d){"
                        "if(d.name)indexedDB.deleteDatabase(d.name);});});}}catch(e){}"
                    )
                except Exception:
                    pass

            def extract_2fa_secret_from_driver(drv) -> str:
                try:
                    src = drv.page_source or ""
                except Exception:
                    src = ""
                m_otpauth = re.search(r"otpauth://[^\"'<>\s]*?secret=([A-Z2-7=]{16,64})", src, re.IGNORECASE)
                if m_otpauth:
                    cand = m_otpauth.group(1).replace("=", "").upper()
                    try:
                        generate_otp(cand)
                        return cand
                    except Exception:
                        pass
                # Look for explicit Base32 code blocks in DOM elements
                try:
                    for el in drv.find_elements(
                        By.XPATH,
                        "//code | //span[@dir='ltr'] | //div[@dir='ltr'] | //strong | //div[contains(@aria-label,'key') or contains(@class,'key')]",
                    ):
                        txt = (el.text or "").strip()
                        if not txt:
                            continue
                        cleaned = re.sub(r"[\s\-]", "", txt).upper()
                        if 16 <= len(cleaned) <= 64 and re.fullmatch(r"[A-Z2-7]+", cleaned):
                            try:
                                generate_otp(cleaned)
                                return cleaned
                            except Exception:
                                continue
                except Exception:
                    pass
                # Fallback regex scan in visible page body text for grouped Base32 (e.g. ABCD EFGH IJKL MNOP ...)
                try:
                    body_txt = (drv.find_element(By.TAG_NAME, "body").text or "")
                    for grp in re.findall(r"\b(?:[A-Z2-7]{4}[\s\-]?){4,8}\b", body_txt.upper()):
                        cleaned = re.sub(r"[\s\-]", "", grp)
                        if 16 <= len(cleaned) <= 64 and re.fullmatch(r"[A-Z2-7]+", cleaned):
                            try:
                                generate_otp(cleaned)
                                return cleaned
                            except Exception:
                                continue
                except Exception:
                    pass
                return ""

            def enable_facebook_2fa(drv, current_pw_val: str) -> Tuple[bool, str]:
                setup_urls = [
                    "https://accountscenter.facebook.com/password_and_security/two_factor",
                    "https://www.facebook.com/security/2fac/setup/intro/",
                    "https://m.facebook.com/security/2fac/setup/intro/",
                ]
                for s_url in setup_urls:
                    if ctrl.stop_event.is_set() or not is_browser_open(drv):
                        break
                    try:
                        drv.get(s_url)
                        for _ in range(16):
                            time.sleep(0.3)
                            try:
                                if (
                                    drv.find_elements(By.CSS_SELECTOR, "input[type='password']")
                                    or extract_2fa_secret_from_driver(drv)
                                    or ("accountscenter.facebook.com" in (drv.current_url or "").lower()
                                        and drv.find_elements(By.XPATH, "//div[@role='button' or @role='link']"))
                                ):
                                    break
                            except Exception:
                                break

                        # Select Facebook profile in Accounts Center if prompted
                        if "accountscenter.facebook.com" in (drv.current_url or "").lower():
                            try:
                                for prof_btn in drv.find_elements(
                                    By.XPATH, "//div[@role='button' or @role='link']//span[normalize-space(.)!='']"
                                ):
                                    ptxt = (prof_btn.text or "").strip().lower()
                                    if ptxt and "two-factor" not in ptxt and "learn more" not in ptxt and "back" not in ptxt:
                                        safe_click(drv, prof_btn)
                                        time.sleep(1.5)
                                        break
                            except Exception:
                                pass

                        # Re-enter password if Facebook asks for password confirmation
                        for _ in range(2):
                            vis_pw = [
                                el for el in drv.find_elements(By.CSS_SELECTOR, "input[type='password']")
                                if el and el.is_displayed()
                            ]
                            if vis_pw and current_pw_val:
                                set_input_value(drv, vis_pw[0], current_pw_val)
                                time.sleep(0.4)
                                click_continue_or_enter(drv, vis_pw[0])
                                time.sleep(1.8)
                            else:
                                break

                        # Select Authenticator App option if choices are shown
                        for opt_xp in (
                            "//*[self::label or @role='radio' or @role='button' or self::div or self::span][contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'authentication app') or contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'authenticator app')]",
                            "//input[@type='radio' and contains(translate(@value, 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'totp')]",
                            "//a[contains(@href, 'qrcode') or contains(@href, 'app')]",
                        ):
                            clicked_opt = False
                            for oel in drv.find_elements(By.XPATH, opt_xp):
                                if oel and oel.is_displayed() and safe_click(drv, oel):
                                    clicked_opt = True
                                    break
                            if clicked_opt:
                                time.sleep(1.0)
                                break

                        # Click Next / Continue / Use Authentication App button if key isn't visible yet
                        secret_found = extract_2fa_secret_from_driver(drv)
                        if not secret_found:
                            for nxt_xp in (
                                "//div[@role='button' and (contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'next') or contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'continue') or contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'use authentication app'))]",
                                "//button[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'next') or contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'continue') or contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'use authentication app')]",
                            ):
                                for bel in drv.find_elements(By.XPATH, nxt_xp):
                                    if bel and bel.is_displayed():
                                        safe_click(drv, bel)
                                        time.sleep(1.8)
                                        secret_found = extract_2fa_secret_from_driver(drv)
                                        if secret_found:
                                            break
                                if secret_found:
                                    break

                        if not secret_found:
                            continue

                        # Advance past QR / Secret display page to the 6-digit OTP verification step if needed
                        otp_box = find_otp_field(drv)
                        if otp_box is None:
                            for nxt_xp in (
                                "//div[@role='button' and (contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'next') or contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'continue'))]",
                                "//button[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'next') or contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'continue')]",
                            ):
                                for bel in drv.find_elements(By.XPATH, nxt_xp):
                                    if bel and bel.is_displayed():
                                        safe_click(drv, bel)
                                        time.sleep(1.5)
                                        otp_box = find_otp_field(drv)
                                        if otp_box is not None:
                                            break
                                if otp_box is not None:
                                    break

                        if otp_box is None:
                            continue

                        totp_now = generate_otp(secret_found)
                        set_input_value(drv, otp_box, totp_now)
                        time.sleep(0.25)
                        click_continue_or_enter(drv, otp_box)
                        for _ in range(8):
                            time.sleep(0.25)
                            try:
                                pg_low_now = (drv.page_source or "").lower()
                                if any(ok in pg_low_now for ok in ("two-factor authentication is on", "all set", "enabled", "turned on", "done")):
                                    break
                                if find_otp_field(drv) is None:
                                    break
                            except Exception:
                                break

                        # Click final "Done" button if displayed
                        for done_xp in (
                            "//div[@role='button' and contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'done')]",
                            "//button[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'done')]",
                        ):
                            for del_btn in drv.find_elements(By.XPATH, done_xp):
                                if del_btn and del_btn.is_displayed():
                                    safe_click(drv, del_btn)
                                    time.sleep(0.5)
                                    break

                        page_after = (drv.page_source or "").lower()
                        err_2fa = any(
                            ep in page_after
                            for ep in ("invalid code", "code didn't match", "incorrect code", "wrong code", "try again")
                        )
                        still_otp = find_otp_field(drv)
                        if not err_2fa and (
                            still_otp is None
                            or any(ok in page_after for ok in ("two-factor authentication is on", "all set", "enabled", "turned on"))
                        ):
                            return True, secret_found
                    except Exception:
                        continue
                return False, ""

            try:
                _BROWSER_SEMAPHORE.acquire()
                browser_slot_acquired = True
                profile_dir = tempfile.mkdtemp(prefix="fb_chrome_prof_")
                options = webdriver.ChromeOptions()
                try:
                    options.page_load_strategy = "eager"
                except Exception:
                    pass
                for cand_chrome in (
                    os.environ.get("CHROME_BIN", "").strip(),
                    shutil.which("chromium") or "",
                    shutil.which("chromium-browser") or "",
                    shutil.which("google-chrome") or "",
                    "/usr/bin/chromium",
                    "/usr/bin/google-chrome",
                ):
                    if cand_chrome and Path(cand_chrome).is_file():
                        options.binary_location = cand_chrome
                        break
                options.add_argument(f"--user-data-dir={profile_dir}")
                options.add_argument("--no-first-run")
                options.add_argument("--no-default-browser-check")
                options.add_argument("--disable-application-cache")
                options.add_argument("--disable-background-networking")
                options.add_argument("--disable-sync")
                options.add_argument("--disable-default-apps")
                options.add_argument("--disable-notifications")
                options.add_argument("--mute-audio")
                options.add_argument("--no-sandbox")
                options.add_argument("--disable-dev-shm-usage")
                options.add_argument("--disable-background-timer-throttling")
                options.add_argument("--disable-renderer-backgrounding")
                options.add_argument("--disable-backgrounding-occluded-windows")
                options.add_argument("--disable-popup-blocking")
                options.add_argument("--disable-blink-features=AutomationControlled")
                try:
                    options.add_experimental_option("excludeSwitches", ["enable-logging"])
                except Exception:
                    pass
                effective_headless = bool(
                    headless or (sys.platform.startswith("linux") and not os.environ.get("DISPLAY"))
                )
                if effective_headless:
                    options.add_argument("--headless=new")
                    options.add_argument("--window-size=1366,768")
                    options.add_argument("--disable-gpu")
                    options.add_argument("--disable-software-rasterizer")
                    options.add_argument("--renderer-process-limit=2")
                    options.add_argument("--js-flags=--max-old-space-size=192")
                else:
                    options.add_argument("--start-maximized")

                options.add_argument("--disable-extensions")
                options.add_argument("--disable-features=TranslateUI")

                if proxy_info:
                    p_scheme = proxy_info.get("scheme", "http")
                    p_host = proxy_info["host"]
                    p_port = proxy_info["port"]
                    p_user = proxy_info.get("username", "")
                    p_pass = proxy_info.get("password", "")

                    notify(f"[{idx}/{total}] Proxy ready: {proxy_label} ({proxy_warmup_seconds}s)...")
                    if p_user or p_scheme.startswith("socks"):
                        proxy_tunnel = LocalProxyTunnel(p_host, p_port, p_user, p_pass, scheme=p_scheme)
                        options.add_argument(f"--proxy-server=http://127.0.0.1:{proxy_tunnel.port}")
                    else:
                        options.add_argument(f"--proxy-server={p_scheme}://{p_host}:{p_port}")

                local_service = Service(resolved_driver_bin) if resolved_driver_bin else Service()
                driver = webdriver.Chrome(service=local_service, options=options)
                try:
                    driver.set_page_load_timeout(12)
                except Exception:
                    pass
                ctrl.set_driver(driver)

                wait = WebDriverWait(driver, 6)
                otp_submitted = False
                otp_error_detail = ""
                pwd_already_updated = False
                final_password = pw
                pw_changed = False
                has_c_user = False

                def safe_get(drv, url: str) -> None:
                    try:
                        drv.get(url)
                    except Exception:
                        try:
                            drv.execute_script("try{window.stop();}catch(e){}")
                        except Exception:
                            pass

                if is_otp_recovery:
                    otp_to_fill = direct_otp
                    notify(f"[{idx}/{total}] Opening FB Recovery for {uid} [{proxy_label}]...")
                    recover_urls = (
                        "https://www.facebook.com/login/identify/?ctx=recover&ars=facebook_login&from_login_screen=0",
                        "https://m.facebook.com/login/identify/?ctx=recover",
                    )
                    code_field = None
                    account_missing = False

                    for r_url in recover_urls:
                        if ctrl.stop_event.is_set() or ctrl.next_event.is_set() or not is_browser_open(driver):
                            break
                        safe_get(driver, r_url)
                        if "chrome-error://" in (driver.current_url or "").lower() or (proxy_info and has_chrome_proxy_error(driver)):
                            raise RuntimeError("Chrome proxy tunnel/network failed")
                        dismiss_cookie_banner(driver)

                        code_field = find_otp_field(driver)
                        if code_field is not None:
                            break

                        identify_locators = [
                            (By.ID, "identify_email"),
                            (By.CSS_SELECTOR, "input[name='email']"),
                            (By.CSS_SELECTOR, "input[type='tel']"),
                            (By.CSS_SELECTOR, "input[placeholder*='Mobile number' i]"),
                            (By.CSS_SELECTOR, "input[placeholder*='email' i]"),
                            (By.CSS_SELECTOR, "input[type='text']"),
                        ]
                        first_id_el = find_first_clickable(driver, wait, identify_locators, max_wait=4.0)
                        if first_id_el is None:
                            continue

                        search_candidates = [uid]
                        compact_uid = re.sub(r"[\s\-().]", "", uid)
                        if compact_uid.isdigit() and not uid.strip().startswith("+"):
                            search_candidates.append(f"+{compact_uid}")

                        for sc_idx, cand_uid in enumerate(search_candidates):
                            if sc_idx > 0:
                                account_missing = False
                                safe_get(driver, r_url)
                                dismiss_cookie_banner(driver)
                                id_el = find_first_clickable(driver, wait, identify_locators, max_wait=3.0)
                                if id_el is None:
                                    break
                            else:
                                id_el = first_id_el

                            set_input_value(driver, id_el, cand_uid)
                            time.sleep(0.1)
                            notify(f"[{idx}/{total}] Searching FB account for {cand_uid}...")
                            search_clicked = False
                            for s_by, s_val in (
                                (By.ID, "did_submit"),
                                (By.NAME, "did_submit"),
                                (By.CSS_SELECTOR, "button[type='submit']"),
                                (By.CSS_SELECTOR, "input[type='submit']"),
                                (By.XPATH, "//div[@role='button' and contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'search')]"),
                            ):
                                try:
                                    for sb in driver.find_elements(s_by, s_val):
                                        if sb and sb.is_displayed() and safe_click(driver, sb):
                                            search_clicked = True
                                            break
                                    if search_clicked:
                                        break
                                except Exception:
                                    continue
                            if not search_clicked:
                                try:
                                    id_el.send_keys(Keys.ENTER)
                                except Exception:
                                    pass

                            # Fast step-by-step recovery navigation (This is my account -> Try another way -> SMS/Code option -> Continue -> OTP input)
                            try_another_clicks = 0
                            idle_ticks = 0
                            recovery_js = """
var out = {acted: false, missing: false, has_radios: false, blocked: false};
var txt = (document.body ? (document.body.innerText || '') : '').toLowerCase();
if (txt.indexOf('no search results') !== -1 || txt.indexOf('your search did not return any results') !== -1 || txt.indexOf("couldn't find your account") !== -1 || txt.indexOf('no account found') !== -1) {
    out.missing = true; return out;
}
if (txt.indexOf("you're temporarily blocked") !== -1 || txt.indexOf('misusing this feature') !== -1) {
    out.blocked = true; return out;
}
var vis = function(el){ return !!(el && (el.offsetWidth || el.offsetHeight || el.getClientRects().length)); };
// 1) This is my account
var allBtns = document.querySelectorAll('a,button,div[role="button"]');
for (var i=0; i<allBtns.length; i++){
    var b = allBtns[i];
    if (!vis(b)) continue;
    var t = (b.innerText || '').trim().toLowerCase();
    if (t.indexOf('this is my account') !== -1){
        b.click(); out.acted = true; return out;
    }
}
// 2) Select SMS/WhatsApp/Phone radio or div[role=radio]
var radios = document.querySelectorAll('input[type="radio"]:not(:disabled)');
var roleRadios = document.querySelectorAll('div[role="radio"]');
if (radios.length > 0 || roleRadios.length > 0){
    out.has_radios = true;
    var picked = null;
    for (var i=0; i<radios.length; i++){
        var r = radios[i];
        var c = r.closest('label,tr,li,div[role="listitem"]') || (r.parentElement && r.parentElement.parentElement) || r.parentElement;
        var rv = ((r.value||'') + ' ' + (r.id||'') + ' ' + (c ? c.innerText : '')).toLowerCase();
        if (rv.indexOf('sms') !== -1 || rv.indexOf('whatsapp') !== -1 || rv.indexOf('text message') !== -1 || rv.indexOf('send_sms') !== -1 || rv.indexOf('phone') !== -1){
            picked = r; break;
        }
    }
    if (picked){
        if (!picked.checked) picked.click();
    } else if (roleRadios.length > 0){
        for (var j=0; j<roleRadios.length; j++){
            var rr = roleRadios[j];
            var rtxt = (rr.innerText || '').toLowerCase();
            if (rtxt.indexOf('sms') !== -1 || rtxt.indexOf('whatsapp') !== -1 || rtxt.indexOf('text message') !== -1 || rtxt.indexOf('phone') !== -1){
                rr.click(); break;
            }
        }
    }
}
// 3) Click Continue / Send code / reset_action
var cont = document.querySelector('button[name="reset_action"], button[type="submit"]:not([name="did_submit"]), input[type="submit"]:not([name="did_submit"])');
if (vis(cont)){
    cont.click(); out.acted = true; return out;
}
for (var i=0; i<allBtns.length; i++){
    var b = allBtns[i];
    if (!vis(b)) continue;
    var t = (b.innerText || '').trim().toLowerCase();
    var hr = (b.getAttribute('href') || '').toLowerCase();
    if (hr.indexOf('/recover/code') !== -1 || hr.indexOf('send_sms') !== -1 || t === 'continue' || t === 'send code' || t === 'next'){
        b.click(); out.acted = true; return out;
    }
}
return out;
"""
                            for _ in range(20):
                                if ctrl.stop_event.is_set() or ctrl.next_event.is_set() or not is_browser_open(driver):
                                    break
                                time.sleep(0.25)
                                dismiss_cookie_banner(driver)
                                code_field = find_otp_field(driver, exclude_elements=(id_el,))
                                if code_field is not None:
                                    break

                                js_res = None
                                try:
                                    js_res = driver.execute_script(recovery_js)
                                except Exception:
                                    js_res = None

                                if isinstance(js_res, dict):
                                    if js_res.get("missing"):
                                        account_missing = True
                                        break
                                    if js_res.get("blocked"):
                                        otp_error_detail = "FB Recovery Temporarily Blocked"
                                        break
                                    if js_res.get("acted"):
                                        idle_ticks = 0
                                        time.sleep(0.45)
                                        continue
                                    if not js_res.get("has_radios") and try_another_clicks < 2:
                                        clicked_taw = False
                                        for taw_xp in (
                                            "//a[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'try another way')]",
                                            "//button[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'try another way')]",
                                            "//div[@role='button' and contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'try another way')]",
                                        ):
                                            try:
                                                for tb in driver.find_elements(By.XPATH, taw_xp):
                                                    if tb and tb.is_displayed() and safe_click(driver, tb):
                                                        try_another_clicks += 1
                                                        clicked_taw = True
                                                        idle_ticks = 0
                                                        time.sleep(0.45)
                                                        break
                                                if clicked_taw:
                                                    break
                                            except Exception:
                                                continue
                                        if clicked_taw:
                                            continue
                                    idle_ticks += 1
                                    if idle_ticks >= 6:
                                        break
                                    continue

                                try:
                                    pg_low = (driver.page_source or "").lower()
                                except Exception:
                                    pg_low = ""
                                if any(
                                    nf in pg_low
                                    for nf in (
                                        "no search results",
                                        "your search did not return any results",
                                        "couldn't find your account",
                                        "no account found",
                                    )
                                ):
                                    account_missing = True
                                    break

                                step_acted = False
                                for acc_xp in (
                                    "//a[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'this is my account')]",
                                    "//button[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'this is my account')]",
                                    "//div[@role='button' and contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'this is my account')]",
                                ):
                                    try:
                                        for ab in driver.find_elements(By.XPATH, acc_xp):
                                            if ab and ab.is_displayed() and safe_click(drv=driver, el=ab):
                                                step_acted = True
                                                time.sleep(0.45)
                                                break
                                        if step_acted:
                                            break
                                    except Exception:
                                        continue
                                if step_acted:
                                    idle_ticks = 0
                                    continue

                                radios = []
                                try:
                                    radios = [
                                        r for r in driver.find_elements(By.CSS_SELECTOR, "input[type='radio']")
                                        if r and r.is_enabled()
                                    ]
                                    if radios:
                                        picked = None
                                        for r in radios:
                                            rv = ((r.get_attribute("value") or "") + " " + (r.get_attribute("id") or "")).lower()
                                            if any(k in rv for k in ("sms", "whatsapp", "phone", "send_sms", "text message")):
                                                picked = r
                                                break
                                        if picked is None:
                                            picked = next((r for r in radios if r.is_selected()), radios[0])
                                        if picked and not picked.is_selected():
                                            safe_click(driver, picked)
                                            time.sleep(0.15)
                                except Exception:
                                    pass

                                if not radios and try_another_clicks < 2:
                                    for taw_xp in (
                                        "//a[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'try another way')]",
                                        "//button[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'try another way')]",
                                        "//div[@role='button' and contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'try another way')]",
                                    ):
                                        try:
                                            for tb in driver.find_elements(By.XPATH, taw_xp):
                                                if tb and tb.is_displayed() and safe_click(driver, tb):
                                                    try_another_clicks += 1
                                                    step_acted = True
                                                    time.sleep(0.45)
                                                    break
                                            if step_acted:
                                                break
                                        except Exception:
                                            continue
                                if step_acted:
                                    idle_ticks = 0
                                    continue

                                for cont_xp in (
                                    "//button[@name='reset_action']",
                                    "//button[@type='submit' and not(@name='did_submit')]",
                                    "//input[@type='submit' and not(@name='did_submit')]",
                                    "//a[contains(@href, '/recover/code') or contains(@href, 'send_sms')]",
                                    "//div[@role='button' and (contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'continue') or contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'send code'))]",
                                    "//button[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'continue') or contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'send code')]",
                                ):
                                    try:
                                        for cb in driver.find_elements(By.XPATH, cont_xp):
                                            if cb and cb.is_displayed() and safe_click(driver, cb):
                                                step_acted = True
                                                time.sleep(0.45)
                                                break
                                        if step_acted:
                                            break
                                    except Exception:
                                        continue
                                if step_acted:
                                    idle_ticks = 0
                                else:
                                    idle_ticks += 1
                                    if idle_ticks >= 6:
                                        break

                            if code_field is not None or not account_missing:
                                break

                        if code_field is not None or account_missing:
                            break

                    if account_missing:
                        otp_error_detail = "Account Not Found on Facebook"
                        notify(f"[{idx}/{total}] Account not found ({uid})")
                    elif code_field is not None and not ctrl.stop_event.is_set():
                        # Brief geo-proxy stabilization (1-2s) BEFORE pasting & confirming OTP
                        pre_otp_wait = max(1, min(2, int(proxy_warmup_seconds)))
                        notify(f"[{idx}/{total}] Confirming OTP ({pre_otp_wait}s)...")
                        if sleep_interruptible(pre_otp_wait) and is_browser_open(driver):
                            set_input_value(driver, code_field, otp_to_fill)
                            time.sleep(0.2)
                            click_continue_or_enter(driver, code_field)
                            otp_submitted = True

                            # Fast poll post-OTP steps: error, keep logged in, or Choose New Password
                            for _ in range(18):
                                if ctrl.stop_event.is_set() or not is_browser_open(driver):
                                    break
                                time.sleep(0.3)
                                try:
                                    cur_post_url = (driver.current_url or "").lower()
                                    cks_now = driver.get_cookies() or []
                                except Exception:
                                    cur_post_url, cks_now = "", []

                                if any(c.get("name") == "c_user" and c.get("value") for c in cks_now):
                                    has_c_user = True
                                    if "/recover/" not in cur_post_url and "new password" not in (driver.page_source or "").lower() and find_otp_field(driver) is None:
                                        break

                                try:
                                    pg_post = (driver.page_source or "").lower()
                                except Exception:
                                    pg_post = ""

                                if any(
                                    ep in pg_post
                                    for ep in (
                                        "didn't match",
                                        "does not match",
                                        "invalid code",
                                        "incorrect code",
                                        "wrong code",
                                        "code has expired",
                                    )
                                ):
                                    otp_error_detail = "Invalid or Expired OTP"
                                    break

                                # Handle post-OTP "Create/Choose a new password" recovery screen
                                new_pw_inputs = [
                                    el
                                    for el in driver.find_elements(
                                        By.CSS_SELECTOR,
                                        "input[name='password_new'], input[name='new_password'], input[type='password']",
                                    )
                                    if el and el.is_displayed()
                                ]
                                if new_pw_inputs and not cur_post_url.split("?")[0].rstrip("/").endswith("/login"):
                                    if target_password:
                                        for npi in new_pw_inputs:
                                            set_input_value(driver, npi, target_password)
                                        time.sleep(0.2)
                                        click_continue_or_enter(driver, new_pw_inputs[0])
                                        for _ in range(12):
                                            time.sleep(0.25)
                                            try:
                                                if any(c.get("name") == "c_user" and c.get("value") for c in driver.get_cookies()):
                                                    has_c_user = True
                                                    break
                                            except Exception:
                                                pass
                                        pwd_already_updated = True
                                        pw_changed = True
                                        final_password = target_password
                                        notify(f"[{idx}/{total}] Recovery password set for {uid}")
                                    else:
                                        for sk_xp in (
                                            "//a[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'skip')]",
                                            "//button[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'skip')]",
                                            "//div[@role='button' and contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'skip')]",
                                        ):
                                            for skb in driver.find_elements(By.XPATH, sk_xp):
                                                if skb and skb.is_displayed() and safe_click(driver, skb):
                                                    time.sleep(0.6)
                                                    break
                                    break

                                # Handle "Log out of other devices" / "Trust device" / "Continue"
                                for post_xp in (
                                    "//button[@name='submit[Continue]']",
                                    "//div[@role='button' and (contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'keep me logged in') or contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'trust this device') or contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'continue'))]",
                                    "//button[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'continue') or contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'next')]",
                                ):
                                    clicked_next = False
                                    for pb in driver.find_elements(By.XPATH, post_xp):
                                        if pb and pb.is_displayed() and find_otp_field(driver) is None:
                                            if safe_click(driver, pb):
                                                clicked_next = True
                                                time.sleep(0.5)
                                                break
                                    if clicked_next:
                                        break
                    elif is_browser_open(driver) and not ctrl.stop_event.is_set() and not ctrl.next_event.is_set():
                        otp_error_detail = "OTP Field Not Reached"
                        notify(f"[{idx}/{total}] OTP field not reached ({uid})")
                else:
                    notify(f"[{idx}/{total}] Opening Facebook for {uid} [{proxy_label}]...")
                    safe_get(driver, "https://www.facebook.com/login")
                    if "chrome-error://" in (driver.current_url or "").lower() or (proxy_info and has_chrome_proxy_error(driver)):
                        raise RuntimeError("Chrome proxy tunnel/network failed")
                    dismiss_cookie_banner(driver)

                    email_locators = [
                        (By.XPATH, "//*[@id='_R_1h6kqsqppb6amH1_']"),
                        (By.ID, "email"),
                        (By.NAME, "email"),
                        (By.CSS_SELECTOR, "input[name='email']"),
                        (By.CSS_SELECTOR, "input[autocomplete='username']"),
                        (By.CSS_SELECTOR, "input[placeholder*='Email' i], input[placeholder*='Mobile' i]"),
                        (By.XPATH, "//input[@name='email']"),
                    ]
                    pass_locators = [
                        (By.XPATH, "//*[@id='_R_1hmkqsqppb6amH1_']"),
                        (By.ID, "pass"),
                        (By.NAME, "pass"),
                        (By.CSS_SELECTOR, "input[name='pass']"),
                        (By.CSS_SELECTOR, "input[autocomplete='current-password']"),
                        (By.CSS_SELECTOR, "input[type='password']"),
                        (By.XPATH, "//input[@name='pass']"),
                    ]

                    email_el = find_first_clickable(driver, wait, email_locators)
                    if email_el is None:
                        raise RuntimeError("Could not locate email/number input")

                    set_input_value(driver, email_el, uid)
                    time.sleep(0.15)
                    pwd_el = find_first_clickable(driver, wait, pass_locators)
                    if pwd_el is None:
                        raise RuntimeError("Could not locate password input")

                    set_input_value(driver, pwd_el, pw)
                    time.sleep(0.25)

                    clicked = False
                    try:
                        for el in driver.find_elements(
                            By.XPATH, "//*[@id='login_form']/div/div[1]/div/div[3]/div/div/div"
                        ):
                            if el and el.is_displayed() and safe_click(driver, el):
                                clicked = True
                                break

                        if not clicked:
                            candidates = []
                            candidates.extend(driver.find_elements(By.ID, "loginbutton"))
                            candidates.extend(driver.find_elements(By.NAME, "login"))
                            candidates.extend(driver.find_elements(By.CSS_SELECTOR, "button[type='submit'], input[type='submit']"))
                            candidates.extend(
                                driver.find_elements(
                                    By.XPATH,
                                    "//div[@role='button' and (contains(translate(@aria-label, 'ABCDEFGHIJKLMNOPQRSTUVWXYZ','abcdefghijklmnopqrstuvwxyz'), 'log in') or contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ','abcdefghijklmnopqrstuvwxyz'), 'log in'))]",
                                )
                            )
                            candidates.extend(
                                driver.find_elements(
                                    By.XPATH,
                                    "//button[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ','abcdefghijklmnopqrstuvwxyz'), 'log in')]",
                                )
                            )
                            candidates.extend(
                                driver.find_elements(
                                    By.XPATH,
                                    "//span[contains(translate(text(), 'ABCDEFGHIJKLMNOPQRSTUVWXYZ','abcdefghijklmnopqrstuvwxyz'), 'log in')]",
                                )
                            )
                            for b in candidates:
                                if b is not None and b.is_displayed() and safe_click(driver, b):
                                    clicked = True
                                    break
                    except Exception:
                        pass

                    if not clicked:
                        try:
                            pwd_el.send_keys(Keys.ENTER)
                            clicked = True
                        except Exception:
                            pass
                    if not clicked:
                        try:
                            driver.execute_script("var f = document.querySelector('form'); if(f) f.submit();")
                        except Exception:
                            pass

                    auth_token = direct_otp or secret_key
                    if auth_token:
                        notify(f"[{idx}/{total}] Waiting for 2FA/OTP...")
                        code_field = None
                        for _ in range(28):
                            if ctrl.stop_event.is_set() or ctrl.next_event.is_set() or not is_browser_open(driver):
                                break
                            code_field = find_otp_field(driver, exclude_elements=(email_el, pwd_el))
                            if code_field is not None:
                                break
                            time.sleep(0.4)

                        if code_field is None:
                            notify(f"[{idx}/{total}] 2FA field not found ({uid})")
                        else:
                            pre_otp_wait = max(1, min(10, int(proxy_warmup_seconds)))
                            notify(f"[{idx}/{total}] Holding proxy {pre_otp_wait}s before OTP confirm...")
                            if sleep_interruptible(pre_otp_wait) and is_browser_open(driver):
                                totp_code = direct_otp if direct_otp else generate_otp(secret_key)
                                notify(f"[{idx}/{total}] Filling 2FA: {totp_code}")
                                set_input_value(driver, code_field, totp_code)
                                time.sleep(0.3)
                                click_continue_or_enter(driver, code_field)
                                for _ in range(24):
                                    time.sleep(0.35)
                                    try:
                                        if any(c.get("name") == "c_user" and c.get("value") for c in driver.get_cookies()):
                                            has_c_user = True
                                            break
                                        cur_2 = (driver.current_url or "").lower()
                                        if "remember_browser" in cur_2 or ("two_step" not in cur_2 and "checkpoint" not in cur_2):
                                            break
                                    except Exception:
                                        pass
                                otp_submitted = True
                                notify(f"[{idx}/{total}] 2FA submitted ({uid})")
                                # Handle optional "Trust this device" / "Save browser" step
                                try:
                                    cur_2fa_url = (driver.current_url or "").lower()
                                    if "remember_browser" in cur_2fa_url or "two_step" in cur_2fa_url:
                                        for tb_xpath in (
                                            "//div[@role='button' and (contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'trust this device') or contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'always confirm'))]",
                                            "//button[contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'trust') or contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'save')]",
                                        ):
                                            for tb in driver.find_elements(By.XPATH, tb_xpath):
                                                if tb.is_displayed() and safe_click(driver, tb):
                                                    time.sleep(1.0)
                                                    break
                                except Exception:
                                    pass
                    else:
                        for _ in range(44):
                            time.sleep(0.25)
                            try:
                                if any(c.get("name") == "c_user" and c.get("value") for c in driver.get_cookies()):
                                    has_c_user = True
                                    break
                                cur_u_now = (driver.current_url or "").lower()
                                if cur_u_now and "/login" not in cur_u_now:
                                    break
                                errs_el = driver.find_elements(By.CSS_SELECTOR, "#error_box, div[data-testid='royal_login_error']")
                                if any(e.is_displayed() for e in errs_el):
                                    break
                            except Exception:
                                break
                        notify(f"[{idx}/{total}] Login submitted ({uid})")

                login_ok = False
                outcome_detail = "Login Failed"
                if is_browser_open(driver) and not ctrl.stop_event.is_set():
                    try:
                        cur_url = (driver.current_url or "").lower()
                    except Exception:
                        cur_url = ""
                    try:
                        pg_src_low = (driver.page_source or "").lower()
                    except Exception:
                        pg_src_low = ""
                    try:
                        cks_check = driver.get_cookies()
                        if any(c.get("name") == "c_user" and c.get("value") for c in cks_check):
                            has_c_user = True
                    except Exception:
                        pass

                    has_login_err = False
                    for err_sel in ("#error_box", "div[data-testid='royal_login_error']"):
                        try:
                            errs_el = driver.find_elements(By.CSS_SELECTOR, err_sel)
                            if any(e.is_displayed() for e in errs_el):
                                has_login_err = True
                                break
                        except Exception:
                            pass

                    is_network_err = cur_url.startswith("chrome-error://") or not pg_src_low.strip()
                    is_checkpoint = (
                        "checkpoint" in cur_url
                        or "suspended" in cur_url
                        or "account has been disabled" in pg_src_low
                        or "account has been suspended" in pg_src_low
                    )
                    is_two_factor_prompt = (
                        any(k in cur_url for k in ("two_step", "two_factor", "approvals"))
                        or any(k in pg_src_low for k in ("enter login code", "two-factor authentication required", "check your notifications on another device"))
                    )
                    still_on_login = "/login" in cur_url and "two_step" not in cur_url and "checkpoint" not in cur_url

                    if is_network_err and not has_c_user:
                        outcome_detail = "Proxy / Network Connection Failed"
                    elif is_otp_recovery:
                        if otp_error_detail:
                            outcome_detail = otp_error_detail
                        elif is_checkpoint and not has_c_user:
                            outcome_detail = "Account Checkpoint / Suspended"
                        elif otp_submitted and not has_login_err and (has_c_user or pwd_already_updated or "/recover/code" not in cur_url):
                            login_ok = True
                            outcome_detail = "Login Success"
                        else:
                            outcome_detail = "OTP Not Accepted"
                    else:
                        if is_checkpoint and not has_c_user:
                            outcome_detail = "Account Checkpoint / Suspended"
                        elif is_two_factor_prompt and not has_c_user and not otp_submitted:
                            outcome_detail = "2FA / Approval Required"
                        elif not has_login_err and (has_c_user or not still_on_login or otp_submitted):
                            login_ok = True
                            outcome_detail = "Login Success"
                        elif has_login_err:
                            outcome_detail = "Invalid Credentials"
                        else:
                            outcome_detail = "Still on Login Page"

                if login_ok and target_password:
                    pwd_change_success = bool(pwd_already_updated)
                    if pwd_change_success:
                        final_password = target_password
                        pw_changed = True
                    elif is_otp_recovery and has_c_user and not pw:
                        notify(f"[{idx}/{total}] OTP session active ({uid})")
                    else:
                        notify(f"[{idx}/{total}] Changing password for {uid}...")
                        change_urls = [
                            "https://accountscenter.facebook.com/password_and_security/password/change",
                            "https://www.facebook.com/settings?tab=security&section=password",
                            "https://m.facebook.com/settings/security/password/",
                        ]
                        for ch_url in change_urls:
                            if ctrl.stop_event.is_set() or not is_browser_open(driver):
                                break
                            try:
                                driver.get(ch_url)
                                for _ in range(16):
                                    time.sleep(0.3)
                                    try:
                                        if (
                                            driver.find_elements(By.CSS_SELECTOR, "input[type='password']")
                                            or ("accountscenter.facebook.com" in (driver.current_url or "").lower()
                                                and driver.find_elements(By.XPATH, "//div[@role='button' or @role='link']"))
                                        ):
                                            break
                                    except Exception:
                                        break

                                # Accounts Center often asks to select the Facebook profile before showing password inputs
                                vis_check = [
                                    el for el in driver.find_elements(By.CSS_SELECTOR, "input[type='password']")
                                    if el and el.is_displayed()
                                ]
                                if not vis_check and "accountscenter.facebook.com" in (driver.current_url or "").lower():
                                    try:
                                        for prof_btn in driver.find_elements(
                                            By.XPATH, "//div[@role='button' or @role='link']//span[normalize-space(.)!='']"
                                        ):
                                            txt_p = (prof_btn.text or "").strip().lower()
                                            if txt_p and "change password" not in txt_p and "learn more" not in txt_p:
                                                safe_click(driver, prof_btn)
                                                time.sleep(1.5)
                                                break
                                    except Exception:
                                        pass

                                cur_pwd_el = None
                                new_pwd_els = []
                                for p_by, p_val in (
                                    (By.NAME, "password_old"),
                                    (By.NAME, "current_password"),
                                    (By.NAME, "old_password"),
                                ):
                                    for el in driver.find_elements(p_by, p_val):
                                        if el and el.is_displayed():
                                            cur_pwd_el = el
                                            break
                                    if cur_pwd_el is not None:
                                        break

                                for p_by, p_val in (
                                    (By.NAME, "password_new"),
                                    (By.NAME, "new_password"),
                                    (By.NAME, "password_confirm"),
                                    (By.NAME, "reenter_new_password"),
                                ):
                                    for el in driver.find_elements(p_by, p_val):
                                        if el and el.is_displayed() and el not in new_pwd_els:
                                            new_pwd_els.append(el)

                                # Fallback generic password inputs on Accounts Center React page
                                if not new_pwd_els:
                                    vis_pw = [
                                        el
                                        for el in driver.find_elements(By.CSS_SELECTOR, "input[type='password']")
                                        if el and el.is_displayed()
                                    ]
                                    if len(vis_pw) >= 3:
                                        cur_pwd_el = vis_pw[0]
                                        new_pwd_els = vis_pw[1:3]
                                    elif not pw and len(vis_pw) >= 1:
                                        new_pwd_els = vis_pw[:2]

                                if new_pwd_els and (cur_pwd_el is not None and pw):
                                    set_input_value(driver, cur_pwd_el, pw)
                                    for nel in new_pwd_els:
                                        set_input_value(driver, nel, target_password)
                                elif len(new_pwd_els) >= 1 and not pw and cur_pwd_el is None:
                                    for nel in new_pwd_els:
                                        set_input_value(driver, nel, target_password)
                                else:
                                    continue

                                time.sleep(0.4)
                                submitted_pw = False
                                for btn_xpath in (
                                    "//button[@type='submit']",
                                    "//input[@type='submit']",
                                    "//div[@role='button' and (contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'change password') or contains(translate(., 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'save changes'))]",
                                    "//span[contains(translate(text(), 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'save changes') or contains(translate(text(), 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz'), 'change password')]",
                                ):
                                    for b in driver.find_elements(By.XPATH, btn_xpath):
                                        if b.is_displayed() and safe_click(driver, b):
                                            submitted_pw = True
                                            break
                                    if submitted_pw:
                                        break

                                if not submitted_pw and new_pwd_els:
                                    try:
                                        new_pwd_els[-1].send_keys(Keys.ENTER)
                                        submitted_pw = True
                                    except Exception:
                                        pass

                                if submitted_pw:
                                    err_found = False
                                    confirmed = False
                                    err_phrases = (
                                        "incorrect password",
                                        "password you entered is incorrect",
                                        "passwords don't match",
                                        "passwords do not match",
                                        "at least 6 characters",
                                        "too short",
                                        "create a stronger password",
                                        "you can't make this change",
                                        "something went wrong",
                                        "try again later",
                                    )
                                    ok_phrases = (
                                        "password changed",
                                        "you changed your password",
                                        "password has been changed",
                                        "changes saved",
                                    )
                                    for _ in range(9):
                                        time.sleep(0.25)
                                        try:
                                            page_low = (driver.page_source or "").lower()
                                            after_url = (driver.current_url or "").lower()
                                            if any(ep in page_low for ep in err_phrases):
                                                err_found = True
                                                break
                                            still_pw_inputs = [
                                                el
                                                for el in driver.find_elements(By.CSS_SELECTOR, "input[type='password']")
                                                if el and el.is_displayed()
                                            ]
                                            if any(okp in page_low for okp in ok_phrases):
                                                confirmed = True
                                                break
                                            if not still_pw_inputs or (after_url != ch_url.lower() and "/password/change" not in after_url):
                                                confirmed = True
                                                break
                                        except Exception:
                                            pass
                                    if confirmed and not err_found:
                                        pwd_change_success = True
                                        final_password = target_password
                                        pw_changed = True
                                        notify(f"[{idx}/{total}] Password changed for {uid}")
                                        break
                            except Exception:
                                continue

                    if not pwd_change_success:
                        if require_pw_change and not (is_otp_recovery and has_c_user and not pw):
                            login_ok = False
                            outcome_detail = "Password Change Unsupported - Rejected"
                            notify(f"[{idx}/{total}] REJECTED: Password change unavailable ({uid})")
                        else:
                            notify(f"[{idx}/{total}] Password unchanged (kept original for {uid})")

                if login_ok and enable_2fa:
                    existing_sec = re.sub(r"[\s\-]", "", str(acc.get("secret_key", ""))).upper()
                    has_valid_existing = False
                    if len(existing_sec) >= 12:
                        try:
                            generate_otp(existing_sec)
                            has_valid_existing = True
                        except Exception:
                            has_valid_existing = False

                    if has_valid_existing:
                        acc["secret_key"] = existing_sec
                        acc["2fa_enabled"] = True
                    else:
                        notify(f"[{idx}/{total}] Enabling 2FA for {uid}...")
                        twofa_ok, new_sec = enable_facebook_2fa(driver, final_password)
                        if twofa_ok and new_sec:
                            acc["secret_key"] = new_sec
                            acc["2fa_enabled"] = True
                            notify(f"[{idx}/{total}] 2FA enabled ({uid})")
                        else:
                            login_ok = False
                            outcome_detail = "2FA Setup Unsupported - Rejected"
                            notify(f"[{idx}/{total}] REJECTED: 2FA setup unavailable ({uid})")

                if login_ok:
                    try:
                        cks = driver.get_cookies() or []
                        if not any(c.get("name") == "c_user" and c.get("value") for c in cks):
                            try:
                                driver.get("https://www.facebook.com/")
                                time.sleep(0.35)
                                fb_cks = driver.get_cookies() or []
                                merged = {c["name"]: c for c in cks if c.get("name") and c.get("value")}
                                for c in fb_cks:
                                    if c.get("name") and c.get("value"):
                                        merged[c["name"]] = c
                                cks = list(merged.values())
                            except Exception:
                                pass
                        cookie_pairs = [f"{c['name']}={c['value']}" for c in cks if c.get("name") and c.get("value")]
                        acc["cookies"] = "; ".join(cookie_pairs)
                    except Exception:
                        acc["cookies"] = ""
                    acc["pw"] = final_password
                    acc["pw_changed"] = pw_changed
                    acc["country"] = verified_cc or detect_country_from_uid(uid).upper()
                    acc["fb_uid"] = extract_fb_uid(uid, acc["cookies"])
                    acc["uid_series"] = classify_uid_series(uid, acc["cookies"], acc["fb_uid"])
                    s_filter = (accept_series or "all").lower()
                    s_val = acc["uid_series"]
                    if (
                        (s_filter == "1000" and s_val != "1000")
                        or (s_filter == "615" and s_val != "615")
                        or (s_filter == "1000_615" and s_val not in ("1000", "615"))
                    ):
                        login_ok = False
                        outcome_detail = f"Series {s_val.upper()} Not Accepted - Rejected"
                        notify(f"[{idx}/{total}] REJECTED: Series {s_val.upper()} filtered out ({uid})")

                if on_login_result and not ctrl.stop_event.is_set():
                    try:
                        on_login_result(acc, login_ok, outcome_detail, proxy_label)
                    except Exception:
                        pass

                if on_screenshot and is_browser_open(driver):
                    try:
                        png = driver.get_screenshot_as_png()
                    except Exception:
                        png = None
                    if png:
                        try:
                            on_screenshot(png, f"[{idx}/{total}] {uid} | {proxy_label}")
                        except Exception:
                            pass

                if auto_close_after_submit or effective_headless:
                    if is_browser_open(driver):
                        wipe_browser_data(driver)
                    try:
                        driver.quit()
                    except Exception:
                        pass
                    ctrl.unregister_driver(driver)
                    driver = None
                    return

                if idx < total:
                    notify(f"[{idx}/{total}] Done. Close browser or press NEXT for {idx + 1}/{total}.")
                else:
                    notify(f"[{idx}/{total}] Browser opened; follow any prompts.")

                for _ in range(600):
                    if ctrl.stop_event.is_set() or ctrl.next_event.is_set() or not is_browser_open(driver):
                        break
                    time.sleep(1)
            except Exception as e:
                tb = traceback.format_exc()
                log_debug("---\n" + tb)
                print(tb)
                notify(f"[{idx}/{total}] Automation error: {e}")
                if on_login_result and not ctrl.stop_event.is_set():
                    try:
                        on_login_result(acc, False, str(e)[:120], proxy_label)
                    except Exception:
                        pass
                if on_screenshot and driver is not None and is_browser_open(driver):
                    try:
                        png = driver.get_screenshot_as_png()
                    except Exception:
                        png = None
                    if png:
                        try:
                            on_screenshot(png, f"[{idx}/{total}] Error: {uid}")
                        except Exception:
                            pass
            finally:
                if driver is not None:
                    if is_browser_open(driver):
                        wipe_browser_data(driver)
                    try:
                        driver.quit()
                    except Exception:
                        pass
                    ctrl.unregister_driver(driver)
                if proxy_tunnel is not None:
                    proxy_tunnel.stop()
                if ext_dir:
                    shutil.rmtree(ext_dir, ignore_errors=True)
                if profile_dir:
                    shutil.rmtree(profile_dir, ignore_errors=True)
                if browser_slot_acquired:
                    _BROWSER_SEMAPHORE.release()
                ctrl.mark_done()

        use_parallel = total > 1 and (auto_close_after_submit or effective_headless_global)
        if use_parallel:
            max_workers = min(total, MAX_CONCURRENT_BROWSERS)
            with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as batch_pool:
                futs = [batch_pool.submit(_process_one, idx, acc) for idx, acc in enumerate(accounts, start=1)]
                for fut in concurrent.futures.as_completed(futs):
                    try:
                        fut.result()
                    except Exception as exc:
                        log_debug(f"Parallel batch worker error: {exc}")
        else:
            for idx, acc in enumerate(accounts, start=1):
                if ctrl.stop_event.is_set():
                    notify("Automation stopped.")
                    break
                ctrl.next_event.clear()
                ctrl.current_index = idx
                _process_one(idx, acc)

        if not ctrl.stop_event.is_set():
            notify(f"Completed processing {total} account(s).")
    finally:
        ctrl.running = False
        ctrl.set_driver(None)


# ===========================================================================
# 5. Telegram Bot API Client & Bold Zero-Emoji UI
# ===========================================================================

class TelegramAPI:
    def __init__(self, token: str) -> None:
        self.token = token.strip()
        self.base_url = f"https://api.telegram.org/bot{self.token}"
        self.file_url = f"https://api.telegram.org/file/bot{self.token}"
        self._session = None
        if _requests is not None:
            self._session = _requests.Session()
            if _HTTPAdapter is not None:
                adapter = _HTTPAdapter(pool_connections=256, pool_maxsize=256)
                self._session.mount("https://", adapter)
                self._session.mount("http://", adapter)

    def _post_json(self, method: str, payload: Dict[str, Any], timeout: int = 35) -> Any:
        url = f"{self.base_url}/{method}"
        if self._session is not None:
            resp = self._session.post(url, json=payload, timeout=timeout)
            data = resp.json()
        else:
            body = json.dumps(payload).encode("utf-8")
            req = urllib.request.Request(
                url, data=body, headers={"Content-Type": "application/json"}, method="POST"
            )
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                data = json.loads(resp.read().decode("utf-8"))
        if not data.get("ok"):
            raise RuntimeError(f"Telegram API error ({method}): {data.get('description', data)}")
        return data.get("result")

    def get_me(self) -> Dict[str, Any]:
        return self._post_json("getMe", {})

    def get_updates(self, offset: Optional[int], timeout: int = 25) -> List[Dict[str, Any]]:
        payload: Dict[str, Any] = {"timeout": timeout, "allowed_updates": ["message", "callback_query"]}
        if offset is not None:
            payload["offset"] = offset
        return self._post_json("getUpdates", payload, timeout=timeout + 10) or []

    def set_webhook(self, url: str, secret_token: str = "", drop_pending_updates: bool = False) -> bool:
        payload: Dict[str, Any] = {
            "url": url,
            "allowed_updates": ["message", "callback_query"],
            "drop_pending_updates": drop_pending_updates,
            "max_connections": 40,
        }
        if secret_token:
            payload["secret_token"] = secret_token
        return bool(self._post_json("setWebhook", payload, timeout=15))

    def delete_webhook(self, drop_pending_updates: bool = False) -> bool:
        return bool(self._post_json("deleteWebhook", {"drop_pending_updates": drop_pending_updates}, timeout=15))

    def send_message(
        self,
        chat_id: int,
        text: str,
        reply_markup: Optional[Dict[str, Any]] = None,
        parse_mode: Optional[str] = "HTML",
    ) -> Dict[str, Any]:
        if len(text) > 4000:
            text = text[:3990] + "\n...(truncated)"
        payload: Dict[str, Any] = {"chat_id": chat_id, "text": text}
        if parse_mode:
            payload["parse_mode"] = parse_mode
        if reply_markup is not None:
            payload["reply_markup"] = reply_markup
        return self._post_json("sendMessage", payload)

    def edit_message_text(
        self,
        chat_id: int,
        message_id: int,
        text: str,
        reply_markup: Optional[Dict[str, Any]] = None,
        parse_mode: Optional[str] = "HTML",
    ) -> Dict[str, Any]:
        if len(text) > 4000:
            text = text[:3990] + "\n...(truncated)"
        payload: Dict[str, Any] = {"chat_id": chat_id, "message_id": message_id, "text": text}
        if parse_mode:
            payload["parse_mode"] = parse_mode
        if reply_markup is not None:
            payload["reply_markup"] = reply_markup
        return self._post_json("editMessageText", payload)

    def answer_callback_query(self, callback_query_id: str, text: str = "", show_alert: bool = False) -> None:
        payload: Dict[str, Any] = {"callback_query_id": callback_query_id}
        if text:
            payload["text"] = text[:190]
        if show_alert:
            payload["show_alert"] = True
        try:
            self._post_json("answerCallbackQuery", payload)
        except Exception:
            pass

    def get_chat_member_status(self, chat_id: str, user_id: int) -> str:
        res = self._post_json("getChatMember", {"chat_id": chat_id, "user_id": user_id}, timeout=15)
        return str((res or {}).get("status", "")).lower()

    def send_photo(
        self,
        chat_id: int,
        photo_bytes: bytes,
        caption: str = "",
        reply_markup: Optional[Dict[str, Any]] = None,
    ) -> Dict[str, Any]:
        url = f"{self.base_url}/sendPhoto"
        if self._session is not None:
            files = {"photo": ("screenshot.png", io.BytesIO(photo_bytes), "image/png")}
            data: Dict[str, Any] = {"chat_id": str(chat_id)}
            if caption:
                data["caption"] = caption[:1000]
            if reply_markup is not None:
                data["reply_markup"] = json.dumps(reply_markup)
            res = self._session.post(url, data=data, files=files, timeout=30).json()
            if not res.get("ok"):
                raise RuntimeError(f"Telegram sendPhoto error: {res}")
            return res.get("result", {})

        boundary = f"----FBBotBoundary{int(time.time() * 1000)}"
        parts: List[bytes] = []

        def add_field(name: str, val: str) -> None:
            parts.append(
                f"--{boundary}\r\nContent-Disposition: form-data; name=\"{name}\"\r\n\r\n{val}\r\n".encode("utf-8")
            )

        add_field("chat_id", str(chat_id))
        if caption:
            add_field("caption", caption[:1000])
        if reply_markup is not None:
            add_field("reply_markup", json.dumps(reply_markup))
        parts.append(
            f"--{boundary}\r\nContent-Disposition: form-data; name=\"photo\"; filename=\"screenshot.png\"\r\n"
            f"Content-Type: image/png\r\n\r\n".encode("utf-8")
            + photo_bytes
            + b"\r\n"
        )
        parts.append(f"--{boundary}--\r\n".encode("utf-8"))
        req = urllib.request.Request(
            url,
            data=b"".join(parts),
            headers={"Content-Type": f"multipart/form-data; boundary={boundary}"},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=30) as resp:
            res = json.loads(resp.read().decode("utf-8"))
        if not res.get("ok"):
            raise RuntimeError(f"Telegram sendPhoto error: {res}")
        return res.get("result", {})

    def download_file_text(self, file_id: str) -> str:
        info = self._post_json("getFile", {"file_id": file_id})
        file_path = info.get("file_path")
        if not file_path:
            raise RuntimeError("Could not resolve Telegram file path")
        url = f"{self.file_url}/{file_path}"
        if self._session is not None:
            resp = self._session.get(url, timeout=30)
            resp.raise_for_status()
            return resp.content.decode("utf-8", errors="replace")
        with urllib.request.urlopen(url, timeout=30) as resp:
            return resp.read().decode("utf-8", errors="replace")

    def send_document(
        self,
        chat_id: int,
        filename: str,
        file_bytes: bytes,
        caption: str = "",
        mime_type: str = "application/octet-stream",
    ) -> Dict[str, Any]:
        url = f"{self.base_url}/sendDocument"
        if self._session is not None:
            files = {"document": (filename, io.BytesIO(file_bytes), mime_type)}
            data: Dict[str, Any] = {"chat_id": str(chat_id)}
            if caption:
                data["caption"] = caption[:1000]
            res = self._session.post(url, data=data, files=files, timeout=30).json()
            if not res.get("ok"):
                raise RuntimeError(f"Telegram sendDocument error: {res}")
            return res.get("result", {})

        boundary = f"----FBBotDocBoundary{int(time.time() * 1000)}"
        parts: List[bytes] = []

        def add_field(name: str, val: str) -> None:
            parts.append(
                f"--{boundary}\r\nContent-Disposition: form-data; name=\"{name}\"\r\n\r\n{val}\r\n".encode("utf-8")
            )

        add_field("chat_id", str(chat_id))
        if caption:
            add_field("caption", caption[:1000])
        parts.append(
            f"--{boundary}\r\nContent-Disposition: form-data; name=\"document\"; filename=\"{filename}\"\r\n"
            f"Content-Type: {mime_type}\r\n\r\n".encode("utf-8")
            + file_bytes
            + b"\r\n"
        )
        parts.append(f"--{boundary}--\r\n".encode("utf-8"))
        req = urllib.request.Request(
            url,
            data=b"".join(parts),
            headers={"Content-Type": f"multipart/form-data; boundary={boundary}"},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=30) as resp:
            res = json.loads(resp.read().decode("utf-8"))
        if not res.get("ok"):
            raise RuntimeError(f"Telegram sendDocument error: {res}")
        return res.get("result", {})


def _to_bold_ui(text: str) -> str:
    """Convert ASCII alphanumerics into Unicode Sans-Serif Bold for crisp, heavy button labels."""
    out = []
    for ch in text:
        o = ord(ch)
        if 65 <= o <= 90:
            out.append(chr(0x1D5D4 + (o - 65)))
        elif 97 <= o <= 122:
            out.append(chr(0x1D5EE + (o - 97)))
        elif 48 <= o <= 57:
            out.append(chr(0x1D7EC + (o - 48)))
        else:
            out.append(ch)
    return "".join(out)


def _normalize_ui_text(text: str) -> str:
    out = []
    for ch in text:
        o = ord(ch)
        if 0x1D5D4 <= o <= 0x1D5ED:
            out.append(chr(65 + (o - 0x1D5D4)))
        elif 0x1D5EE <= o <= 0x1D607:
            out.append(chr(97 + (o - 0x1D5EE)))
        elif 0x1D7EC <= o <= 0x1D7F5:
            out.append(chr(48 + (o - 0x1D7EC)))
        elif ch.isascii() and (ch.isalnum() or ch.isspace()):
            out.append(ch)
    return " ".join("".join(out).upper().split())


def _btn(emoji: str, label: str) -> str:
    return f"{emoji} {_to_bold_ui(label)}"


BTN_FB_OTP_SEL = _btn("🔐", "FB OTP SEL")
BTN_GEN_2FA = _btn("🛡️", "GEN 2FA")
BTN_MY_DETAILS = _btn("👤", "MY DETAILS")
BTN_STATUS = _btn("📡", "STATUS")
BTN_WALLET = _btn("💰", "WALLET")
BTN_MY_REPORTS = _btn("📊", "MY REPORTS")
BTN_MY_PROXY = _btn("🌐", "MY PROXY")
BTN_SETTINGS = _btn("⚙️", "SETTINGS")
BTN_FORMATS = _btn("📄", "FORMATS")
BTN_ADMIN_PANEL = _btn("👑", "ADMIN PANEL")


def main_reply_keyboard(is_admin: bool = False) -> Dict[str, Any]:
    rows = [
        [{"text": BTN_FB_OTP_SEL}],
        [{"text": BTN_GEN_2FA}, {"text": BTN_MY_DETAILS}],
        [{"text": BTN_WALLET}, {"text": BTN_MY_REPORTS}],
        [{"text": BTN_MY_PROXY}, {"text": BTN_SETTINGS}],
        [{"text": BTN_STATUS}, {"text": BTN_FORMATS}],
    ]
    if is_admin:
        rows[-1] = [{"text": BTN_STATUS}, {"text": BTN_FORMATS}, {"text": BTN_ADMIN_PANEL}]
    return {
        "keyboard": rows,
        "resize_keyboard": True,
        "is_persistent": True,
    }


def parsed_actions_keyboard(has_2fa: bool, count: int) -> Dict[str, Any]:
    rows = [
        [
            {"text": _btn("▶️", f"RUN LOGIN ({count})"), "callback_data": "run_parsed"},
            {"text": _btn("🥷", "HEADLESS"), "callback_data": "run_headless"},
        ]
    ]
    row2 = []
    if has_2fa:
        row2.append({"text": _btn("🛡️", "GEN 2FA"), "callback_data": "gen_parsed_2fa"})
    row2.append({"text": _btn("🗑️", "CLEAR"), "callback_data": "clear_pending"})
    rows.append(row2)
    return {"inline_keyboard": rows}


def active_job_keyboard() -> Dict[str, Any]:
    return {
        "inline_keyboard": [
            [
                {"text": _btn("📸", "SCREENSHOT"), "callback_data": "job_screenshot"},
                {"text": _btn("📲", "SEND OTP"), "callback_data": "job_send_otp"},
            ],
            [
                {"text": _btn("⏭️", "NEXT"), "callback_data": "job_next"},
                {"text": _btn("🛑", "STOP"), "callback_data": "job_stop"},
            ],
            [
                {"text": _btn("📜", "LOGS"), "callback_data": "view_logs"},
                {"text": _btn("🔄", "REFRESH"), "callback_data": "job_status"},
            ],
        ]
    }


def idle_status_keyboard() -> Dict[str, Any]:
    return {
        "inline_keyboard": [
            [
                {"text": _btn("📜", "DEBUG LOG"), "callback_data": "view_logs"},
                {"text": _btn("🧹", "CLEAR LOG"), "callback_data": "clear_logs"},
            ]
        ]
    }


def settings_keyboard(settings: Dict[str, Any]) -> Dict[str, Any]:
    browser_lbl = "HEADLESS" if settings["headless"] else "VISIBLE"
    close_lbl = "ON" if settings["auto_close"] else "OFF"
    shot_lbl = "ON" if settings["auto_screenshot"] else "OFF"
    return {
        "inline_keyboard": [
            [{"text": _btn("🌐", f"BROWSER : {browser_lbl}"), "callback_data": "set_toggle_headless"}],
            [{"text": _btn("🔒", f"AUTO CLOSE : {close_lbl}"), "callback_data": "set_toggle_autoclose"}],
            [{"text": _btn("📸", f"SCREENSHOT : {shot_lbl}"), "callback_data": "set_toggle_screenshot"}],
            [{"text": _btn("🛡️", "MY PROXY SETUP"), "callback_data": "usr_proxy"}],
            [{"text": _btn("❌", "CLOSE"), "callback_data": "close_msg"}],
        ]
    }


def user_proxy_keyboard(u_cfg: Dict[str, Any]) -> Dict[str, Any]:
    use_lbl = "ON" if u_cfg.get("enabled", True) else "OFF"
    auto_c = "ON" if u_cfg.get("auto_country", True) else "OFF"
    return {
        "inline_keyboard": [
            [
                {"text": _btn("➕", "SET MY PROXY"), "callback_data": "usr_proxy_set"},
                {"text": _btn("🧪", "TEST MY PROXY"), "callback_data": "usr_proxy_test"},
            ],
            [
                {"text": _btn("⚡", f"USE MY PROXY : {use_lbl}"), "callback_data": "usr_proxy_toggle"},
                {"text": _btn("🌍", f"AUTO COUNTRY : {auto_c}"), "callback_data": "usr_proxy_country"},
            ],
            [
                {"text": _btn("🧹", "REMOVE DEAD"), "callback_data": "usr_proxy_prune"},
                {"text": _btn("🗑️", "CLEAR MY PROXY"), "callback_data": "usr_proxy_clear"},
            ],
            [{"text": _btn("❌", "CLOSE"), "callback_data": "close_msg"}],
        ]
    }


def admin_panel_keyboard(
    is_main_admin: bool = True, auto_2fa: bool = False, maintenance: bool = False
) -> Dict[str, Any]:
    twofa_lbl = "ON" if auto_2fa else "OFF"
    maint_btn = _btn("🚧", "MAINT : ON") if maintenance else _btn("🎛️", "BOT CONTROL")
    rows = [
        [
            {"text": _btn("🌐", "PROXY SETUP"), "callback_data": "adm_proxy"},
            {"text": _btn("💾", "SAVED ACCOUNTS"), "callback_data": "adm_saved_accs"},
        ],
        [
            {"text": _btn("💹", "SERIES RATES"), "callback_data": "adm_rates"},
            {"text": maint_btn, "callback_data": "adm_bot_ctrl"},
        ],
        [
            {"text": _btn("🔐", f"2FA : {twofa_lbl}"), "callback_data": "adm_toggle_2fa"},
            {"text": _btn("🔑", "SET TARGET PASS"), "callback_data": "adm_set_target_pwd"},
        ],
        [
            {"text": _btn("📋", "REPORT SYSTEM"), "callback_data": "adm_reports"},
            {"text": _btn("💳", "WITHDRAW SETUP"), "callback_data": "adm_withdraws"},
        ],
        [
            {"text": _btn("👥", "USERS DATA"), "callback_data": "adm_users"},
            {"text": _btn("📜", "LOGIN HISTORY"), "callback_data": "adm_history"},
        ],
        [
            {"text": _btn("📊", "BOT STATS"), "callback_data": "adm_stats"},
            {"text": _btn("📢", "BROADCAST"), "callback_data": "adm_broadcast"},
        ],
    ]
    if is_main_admin:
        rows.append(
            [
                {"text": _btn("🛡️", "SUB ADMINS"), "callback_data": "adm_subadmins"},
                {"text": _btn("❌", "CLOSE"), "callback_data": "close_msg"},
            ]
        )
    else:
        rows.append([{"text": _btn("❌", "CLOSE"), "callback_data": "close_msg"}])
    return {"inline_keyboard": rows}


def admin_proxy_keyboard(cfg: Dict[str, Any]) -> Dict[str, Any]:
    mand = "ON" if cfg.get("mandatory", True) else "OFF"
    auto_c = "ON" if cfg.get("auto_country", True) else "OFF"
    warmup = int(cfg.get("warmup_seconds", 5))
    return {
        "inline_keyboard": [
            [
                {"text": _btn("➕", "SET PROXY"), "callback_data": "adm_proxy_set"},
                {"text": _btn("🧪", "TEST PROXY"), "callback_data": "adm_proxy_test"},
            ],
            [
                {"text": _btn("🔒", f"MANDATORY : {mand}"), "callback_data": "adm_proxy_mand"},
                {"text": _btn("🌍", f"AUTO COUNTRY : {auto_c}"), "callback_data": "adm_proxy_country"},
            ],
            [
                {"text": _btn("⏱️", f"WARMUP : {warmup}S"), "callback_data": "adm_proxy_warmup"},
                {"text": _btn("🧹", "REMOVE DEAD"), "callback_data": "adm_proxy_prune"},
            ],
            [
                {"text": _btn("🗑️", "CLEAR PROXY"), "callback_data": "adm_proxy_clear"},
                {"text": _btn("🔙", "BACK"), "callback_data": "adm_home"},
            ],
        ]
    }


def admin_report_keyboard(rcfg: Dict[str, Any]) -> Dict[str, Any]:
    hours = int(rcfg.get("delay_hours", 12))
    return {
        "inline_keyboard": [
            [
                {"text": _btn("✅", "VERIFY GOOD LIST"), "callback_data": "adm_rep_verify_list"},
                {"text": _btn("❌", "REJECT BAD LIST"), "callback_data": "adm_rep_reject_list"},
            ],
            [
                {"text": _btn("⚡", "VERIFY ALL PENDING"), "callback_data": "adm_rep_verify_all"},
                {"text": _btn("🚫", "REJECT REMAINING"), "callback_data": "adm_rep_reject_rest"},
            ],
            [
                {"text": _btn("⏱️", f"DELAY : {hours}H"), "callback_data": "adm_rep_toggle_hours"},
                {"text": _btn("💹", "SERIES RATES"), "callback_data": "adm_rates"},
            ],
            [{"text": _btn("🔙", "BACK"), "callback_data": "adm_home"}],
        ]
    }


def admin_series_rates_keyboard(rcfg: Dict[str, Any]) -> Dict[str, Any]:
    base = float(rcfg.get("rate_per_account", 2.0))
    r1000 = float(rcfg.get("rate_1000", base))
    r615 = float(rcfg.get("rate_615", base))
    rother = float(rcfg.get("rate_other", base))
    curr = str(rcfg.get("currency", "TK"))
    hours = int(rcfg.get("delay_hours", 12))
    return {
        "inline_keyboard": [
            [
                {"text": _btn("🔢", f"1000 SERIES : {r1000:.2f} {curr}"), "callback_data": "adm_rate_set_1000"},
                {"text": _btn("🆔", f"615 SERIES : {r615:.2f} {curr}"), "callback_data": "adm_rate_set_615"},
            ],
            [
                {"text": _btn("🌐", f"OTHER SERIES : {rother:.2f} {curr}"), "callback_data": "adm_rate_set_other"},
                {"text": _btn("💰", "SET ALL SERIES RATE"), "callback_data": "adm_rate_set_all"},
            ],
            [
                {"text": _btn("💱", f"CURRENCY : {curr}"), "callback_data": "adm_rate_currency"},
                {"text": _btn("⏱️", f"DELAY : {hours}H"), "callback_data": "adm_rep_toggle_hours"},
            ],
            [
                {"text": _btn("📋", "REPORT SYSTEM"), "callback_data": "adm_reports"},
                {"text": _btn("🔙", "BACK"), "callback_data": "adm_home"},
            ],
        ]
    }


def _series_filter_label(val: str) -> str:
    s = str(val or "all").lower()
    if s == "1000_615":
        return "1000+615"
    if s in ("1000", "615"):
        return s
    return "ALL"


def admin_bot_control_keyboard(bcfg: Dict[str, Any], auto_2fa: bool, target_pwd: str) -> Dict[str, Any]:
    maint_lbl = "ON" if bcfg.get("maintenance_mode", False) else "OFF"
    autolog_lbl = "ON" if bcfg.get("auto_login_enabled", True) else "OFF"
    pwreq_lbl = "ON" if bcfg.get("require_pw_change", True) else "OFF"
    series_lbl = _series_filter_label(str(bcfg.get("accept_series", "all")))
    twofa_lbl = "ON" if auto_2fa else "OFF"
    ch_set = "SET" if bcfg.get("force_join_channel") else "OFF"
    sup_set = "SET" if bcfg.get("support_username") else "OFF"
    return {
        "inline_keyboard": [
            [
                {"text": _btn("🚧", f"MAINTENANCE : {maint_lbl}"), "callback_data": "adm_ctrl_maint"},
                {"text": _btn("⚡", f"AUTO LOGIN : {autolog_lbl}"), "callback_data": "adm_ctrl_autologin"},
            ],
            [
                {"text": _btn("🔑", f"PW CHANGE : {pwreq_lbl}"), "callback_data": "adm_ctrl_pwreq"},
                {"text": _btn("🏷️", f"SERIES : {series_lbl}"), "callback_data": "adm_ctrl_series"},
            ],
            [
                {"text": _btn("🔐", f"2FA : {twofa_lbl}"), "callback_data": "adm_toggle_2fa"},
                {"text": _btn("🔑", "SET TARGET PASS"), "callback_data": "adm_set_target_pwd"},
            ],
            [
                {"text": _btn("📢", f"FORCE CHANNEL : {ch_set}"), "callback_data": "adm_ctrl_channel"},
                {"text": _btn("🎧", f"SUPPORT : {sup_set}"), "callback_data": "adm_ctrl_support"},
            ],
            [
                {"text": _btn("💾", "BACKUP JSON"), "callback_data": "adm_backup_db"},
                {"text": _btn("📦", "MASTER DATA FILE"), "callback_data": "adm_export_master"},
            ],
            [
                {"text": _btn("🗑️", "CLEAR HISTORY"), "callback_data": "adm_clear_hist"},
                {"text": _btn("🧹", "CLEAR DEBUG LOG"), "callback_data": "adm_clear_logs"},
            ],
            [
                {"text": _btn("🔙", "BACK"), "callback_data": "adm_home"},
            ],
        ]
    }


def admin_withdraw_keyboard(wcfg: Dict[str, Any], pending_reqs: List[Dict[str, Any]]) -> Dict[str, Any]:
    w_on = "ON" if wcfg.get("enabled", True) else "OFF"
    b_on = "ON" if wcfg.get("bkash", True) else "OFF"
    n_on = "ON" if wcfg.get("nagad", True) else "OFF"
    bi_on = "ON" if wcfg.get("binance", True) else "OFF"
    min_amt = float(wcfg.get("min_amount", 10.0))
    rows = [
        [
            {"text": _btn("💳", f"WITHDRAW : {w_on}"), "callback_data": "adm_wd_toggle_all"},
            {"text": _btn("💵", f"MIN : {min_amt:.0f} TK"), "callback_data": "adm_wd_set_min"},
        ],
        [
            {"text": _btn("📱", f"BKASH : {b_on}"), "callback_data": "adm_wd_toggle_bkash"},
            {"text": _btn("📲", f"NAGAD : {n_on}"), "callback_data": "adm_wd_toggle_nagad"},
            {"text": _btn("🟡", f"BINANCE : {bi_on}"), "callback_data": "adm_wd_toggle_binance"},
        ],
    ]
    for r in pending_reqs[:6]:
        rid = r["id"]
        rows.append(
            [
                {"text": _btn("✅", f"PAY {rid} ({r['amount']:.0f})"), "callback_data": f"adm_wd_pay:{rid}"},
                {"text": _btn("❌", f"REJECT {rid}"), "callback_data": f"adm_wd_rej:{rid}"},
            ]
        )
    rows.append([{"text": _btn("🔙", "BACK"), "callback_data": "adm_home"}])
    return {"inline_keyboard": rows}


def admin_subadmin_keyboard(sub_ids: List[int]) -> Dict[str, Any]:
    rows = [[{"text": _btn("➕", "ADD SUB ADMIN"), "callback_data": "adm_sub_add"}]]
    for sid in sub_ids[:10]:
        rows.append([{"text": _btn("🗑️", f"REMOVE {sid}"), "callback_data": f"adm_sub_del:{sid}"}])
    rows.append([{"text": _btn("🔙", "BACK"), "callback_data": "adm_home"}])
    return {"inline_keyboard": rows}


def user_wallet_keyboard(wcfg: Dict[str, Any]) -> Dict[str, Any]:
    rows = []
    if wcfg.get("enabled", True) and any(wcfg.get(m, False) for m in ("bkash", "nagad", "binance")):
        rows.append(
            [
                {"text": _btn("💸", "WITHDRAW"), "callback_data": "usr_withdraw"},
                {"text": _btn("👤", "MY DETAILS"), "callback_data": "usr_details"},
            ]
        )
    else:
        rows.append([{"text": _btn("👤", "MY DETAILS"), "callback_data": "usr_details"}])
    rows.append([{"text": _btn("❌", "CLOSE"), "callback_data": "close_msg"}])
    return {"inline_keyboard": rows}


def withdraw_method_keyboard(wcfg: Dict[str, Any]) -> Dict[str, Any]:
    m_icons = {"bkash": "📱", "nagad": "📲", "binance": "🟡"}
    row = []
    for m in ("bkash", "nagad", "binance"):
        if wcfg.get(m, False):
            row.append({"text": _btn(m_icons.get(m, "💳"), m.upper()), "callback_data": f"wd_method:{m}"})
    rows = [row] if row else []
    rows.append([{"text": _btn("❌", "CANCEL"), "callback_data": "close_msg"}])
    return {"inline_keyboard": rows}


def format_parsed_summary(accounts: List[Dict[str, str]], errors: List[str]) -> str:
    lines: List[str] = [f"<b>READY ({len(accounts)})</b>\n━━━━━━━━━━━━━━"]
    for idx, data in enumerate(accounts[:25], start=1):
        uid_raw = data.get("uid", "")
        uid = html.escape(uid_raw)
        cc = detect_country_from_uid(uid_raw)
        cc_tag = f" <b>[{cc.upper()}]</b>" if cc else ""
        if data.get("format") == "number:otp":
            otp = html.escape(data.get("otp", ""))
            lines.append(f"<b>[{idx}]</b> <code>{uid}</code>{cc_tag} | <b>OTP:</b> <code>{otp}</code>")
        else:
            parts = [f"<b>[{idx}]</b> <code>{uid}</code>{cc_tag}"]
            if data.get("pw"):
                parts.append(f"<b>PW:</b> <code>{html.escape(data['pw'])}</code>")
            if data.get("secret_key"):
                parts.append(f"<b>2FA:</b> <code>{html.escape(data['secret_key'])}</code>")
            if data.get("otp"):
                parts.append(f"<b>OTP:</b> <code>{html.escape(data['otp'])}</code>")
            lines.append(" | ".join(parts))

    if len(accounts) > 25:
        lines.append(f"<b>+{len(accounts) - 25} more</b>")

    if errors:
        lines.append(f"\n<b>ERRORS ({len(errors)}):</b>")
        for err in errors[:5]:
            lines.append(f"<b>•</b> <code>{html.escape(err)}</code>")
    return "\n".join(lines)


class FBLoginTelegramBot:
    def __init__(self, token: str, admin_ids: Optional[set[int]] = None, db_path: Path = DATA_FILE) -> None:
        self.api = TelegramAPI(token)
        self.admin_ids = set(admin_ids) if admin_ids else set(DEFAULT_ADMIN_IDS)
        self.db = BotDatabase(db_path)
        self._lock = threading.Lock()
        self._chat_locks_guard = threading.Lock()
        self._chat_locks: Dict[int, threading.Lock] = {}
        self.user_modes: Dict[int, str] = {}
        self.pending_accounts: Dict[int, List[Dict[str, str]]] = {}
        self.last_2fa_keys: Dict[int, List[str]] = {}
        self.active_jobs: Dict[int, Dict[str, Any]] = {}

    def _get_chat_lock(self, chat_id: int) -> threading.Lock:
        with self._chat_locks_guard:
            lk = self._chat_locks.get(chat_id)
            if lk is None:
                lk = threading.Lock()
                self._chat_locks[chat_id] = lk
            return lk

    def _is_main_admin(self, user_id: Optional[int]) -> bool:
        if user_id is None:
            return False
        try:
            return int(user_id) in self.admin_ids
        except (TypeError, ValueError):
            return False

    def _is_admin(self, user_id: Optional[int]) -> bool:
        return self._is_main_admin(user_id) or self.db.is_sub_admin(user_id)

    def _staff_ids(self) -> List[int]:
        return sorted(set(self.admin_ids) | set(self.db.list_sub_admins()))

    def _get_settings(self, chat_id: int) -> Dict[str, Any]:
        return self.db.get_settings(chat_id)

    def _check_user_access(
        self, chat_id: int, user_id: Optional[int], cq_id: str = ""
    ) -> bool:
        if self._is_admin(user_id):
            return True
        if self.db.is_banned(user_id):
            if cq_id:
                self.api.answer_callback_query(cq_id, "Access Denied", show_alert=True)
            else:
                self.api.send_message(chat_id, "<b>ACCESS DENIED</b>")
            return False
        bcfg = self.db.get_bot_config()
        if bcfg.get("maintenance_mode", False):
            sup = str(bcfg.get("support_username") or "").strip()
            sup_line = f"\n<b>Support:</b> <code>{html.escape(sup)}</code>" if sup else ""
            if cq_id:
                self.api.answer_callback_query(cq_id, "Bot is under maintenance", show_alert=True)
            else:
                self.api.send_message(
                    chat_id,
                    f"<b>BOT UNDER MAINTENANCE</b>\n━━━━━━━━━━━━━━\n<b>Please try again shortly.</b>{sup_line}",
                )
            return False
        channel = str(bcfg.get("force_join_channel") or "").strip()
        if channel:
            uid_num = int(user_id or chat_id)
            try:
                status = self.api.get_chat_member_status(channel, uid_num)
            except Exception:
                status = ""
            if status in ("left", "kicked"):
                if cq_id:
                    self.api.answer_callback_query(cq_id, f"Join {channel} first", show_alert=True)
                kb_rows: List[List[Dict[str, str]]] = []
                if channel.startswith("@"):
                    kb_rows.append([{"text": _btn("📢", "JOIN CHANNEL"), "url": f"https://t.me/{channel.lstrip('@')}"}])
                kb_rows.append([{"text": _btn("✅", "CHECK JOIN"), "callback_data": "usr_check_join"}])
                self.api.send_message(
                    chat_id,
                    f"<b>CHANNEL JOIN REQUIRED</b>\n━━━━━━━━━━━━━━\n<b>Please join</b> <code>{html.escape(channel)}</code> <b>then tap CHECK JOIN.</b>",
                    reply_markup={"inline_keyboard": kb_rows},
                )
                return False
        return True

    def _send_welcome(self, chat_id: int, user_id: Optional[int] = None) -> None:
        rcfg = self.db.get_report_config()
        bcfg = self.db.get_bot_config()
        rates = self.db.get_series_rates()
        hours = int(rcfg.get("delay_hours", 12))
        curr = rcfg.get("currency", "TK")
        sup = str(bcfg.get("support_username") or "").strip()
        sup_line = f"\n<b>Support:</b> <code>{html.escape(sup)}</code>" if sup else ""
        text = (
            "<b>FB OTP SEL</b>\n"
            "━━━━━━━━━━━━━━\n"
            f"<b>Report Cycle:</b> <code>{hours}H</code> | <b>Currency:</b> <code>{html.escape(curr)}</code>\n"
            f"<b>Rates:</b> <b>1000:</b> <code>{rates['1000']:.2f}</code> | <b>615:</b> <code>{rates['615']:.2f}</code> | <b>Other:</b> <code>{rates['other']:.2f}</code>"
            f"{sup_line}\n"
            "<b>Select a button below to start.</b>"
        )
        self.api.send_message(chat_id, text, reply_markup=main_reply_keyboard(is_admin=self._is_admin(user_id)))

    def _send_help(self, chat_id: int, user_id: Optional[int] = None) -> None:
        text = (
            "<b>SUPPORTED FORMATS</b>\n"
            "━━━━━━━━━━━━━━\n"
            "<code>UID|Password|2FA</code>\n"
            "<code>UID|Password|2FA|OTP</code>\n"
            "<code>UID|Password</code>\n"
            "<code>number|otp</code>\n"
            "<code>number:otp</code>\n"
            "<code>.txt / JSON / Multi-line</code>"
        )
        self.api.send_message(chat_id, text, reply_markup=main_reply_keyboard(is_admin=self._is_admin(user_id)))

    def _send_debug_logs(self, chat_id: int) -> None:
        log_path = Path("selenium_debug.log")
        if not log_path.is_file():
            self.api.send_message(chat_id, "<b>NO DEBUG LOG FOUND</b>")
            return
        content = log_path.read_text(encoding="utf-8", errors="replace").strip()
        if not content:
            self.api.send_message(chat_id, "<b>DEBUG LOG EMPTY</b>")
            return
        tail = content[-2500:]
        self.api.send_message(
            chat_id,
            f"<b>DEBUG LOG</b>\n━━━━━━━━━━━━━━\n<pre>{html.escape(tail)}</pre>",
            reply_markup=idle_status_keyboard(),
        )

    def _send_settings(self, chat_id: int, edit_msg_id: Optional[int] = None) -> None:
        s = self._get_settings(chat_id)
        text = (
            "<b>SETTINGS</b>\n"
            "━━━━━━━━━━━━━━\n"
            f"<b>Browser:</b> <code>{'HEADLESS' if s['headless'] else 'VISIBLE'}</code>\n"
            f"<b>Auto Close:</b> <code>{'ON' if s['auto_close'] else 'OFF'}</code>\n"
            f"<b>Screenshot:</b> <code>{'ON' if s['auto_screenshot'] else 'OFF'}</code>"
        )
        kb = settings_keyboard(s)
        if edit_msg_id:
            self.api.edit_message_text(chat_id, edit_msg_id, text, reply_markup=kb)
        else:
            self.api.send_message(chat_id, text, reply_markup=kb)

    def _send_user_proxy(self, chat_id: int, user_id: Optional[int], edit_msg_id: Optional[int] = None) -> None:
        uid = int(user_id or chat_id)
        u_cfg = self.db.get_user_proxy_config(uid)
        u_proxies = u_cfg.get("proxies") or []
        g_cfg = self.db.get_proxy_config()
        g_proxies = g_cfg.get("proxies") or []

        if u_proxies:
            first = u_proxies[0]
            pool_lbl = f"{first['host']}:{first['port']} ({len(u_proxies)} total)"
            mode_lbl = "ACTIVE (MY PROXY)" if u_cfg.get("enabled", True) else "PAUSED (USING GLOBAL)"
        else:
            pool_lbl = "NONE"
            mode_lbl = f"GLOBAL FALLBACK ({len(g_proxies)} Global Proxies)" if g_proxies else "NO PROXY CONFIGURED"

        text = (
            "<b>MY PROXY SETUP</b>\n"
            "━━━━━━━━━━━━━━\n"
            f"<b>My Pool:</b> <code>{html.escape(pool_lbl)}</code>\n"
            f"<b>Active Mode:</b> <code>{html.escape(mode_lbl)}</code>\n"
            f"<b>Auto Country:</b> <code>{'ON' if u_cfg.get('auto_country', True) else 'OFF'}</code>\n"
            f"<b>Global Pool:</b> <code>{len(g_proxies)} proxies</code>\n"
            "<b>Add your own proxies or fallback to Global Pool automatically.</b>"
        )
        kb = user_proxy_keyboard(u_cfg)
        if edit_msg_id:
            self.api.edit_message_text(chat_id, edit_msg_id, text, reply_markup=kb)
        else:
            self.api.send_message(chat_id, text, reply_markup=kb)

    def _send_user_wallet(self, chat_id: int, user_id: Optional[int], edit_msg_id: Optional[int] = None) -> None:
        uid = int(user_id or chat_id)
        u = self.db.get_user(str(uid)) or {}
        bal = float(u.get("balance", 0.0))
        earned = float(u.get("total_earned", 0.0))
        withdrawn = float(u.get("total_withdrawn", 0.0))
        good_cnt = int(u.get("good_reports", 0))
        bad_cnt = int(u.get("bad_reports", 0))

        wcfg = self.db.get_withdraw_config()
        curr = self.db.get_report_config().get("currency", "TK")
        methods = [m.upper() for m in ("bkash", "nagad", "binance") if wcfg.get(m, False)]
        methods_lbl = " | ".join(methods) if (wcfg.get("enabled", True) and methods) else "DISABLED"
        min_amt = float(wcfg.get("min_amount", 10.0))

        lines = [
            "<b>MY WALLET</b>\n━━━━━━━━━━━━━━",
            f"<b>Balance:</b> <code>{bal:.2f} {html.escape(curr)}</code>",
            f"<b>Total Earned:</b> <code>{earned:.2f} {html.escape(curr)}</code>",
            f"<b>Total Withdrawn:</b> <code>{withdrawn:.2f} {html.escape(curr)}</code>",
            f"<b>Reports:</b> <code>{good_cnt} GOOD | {bad_cnt} BAD</code>",
            f"<b>Withdraw:</b> <code>{methods_lbl}</code> (<b>Min:</b> <code>{min_amt:.0f} {html.escape(curr)}</code>)",
        ]

        my_wds = self.db.list_withdraw_requests(user_id=uid)[:5]
        if my_wds:
            lines.append("\n<b>RECENT WITHDRAWS:</b>")
            for w in my_wds:
                lines.append(
                    f"<code>{html.escape(str(w['id']))}</code> | <b>{html.escape(w['method'].upper())}</b> | "
                    f"<code>{float(w['amount']):.2f} {html.escape(curr)}</code> | <code>{html.escape(w['status'].upper())}</code>"
                )

        text = "\n".join(lines)
        kb = user_wallet_keyboard(wcfg)
        if edit_msg_id:
            self.api.edit_message_text(chat_id, edit_msg_id, text, reply_markup=kb)
        else:
            self.api.send_message(chat_id, text, reply_markup=kb)

    def _send_user_reports(self, chat_id: int, user_id: Optional[int]) -> None:
        uid = int(user_id or chat_id)
        accs = self.db.list_saved_accounts(user_id=uid)
        pending = [a for a in accs if a.get("status", "pending_report") == "pending_report"]
        good = [a for a in accs if a.get("status") == "good_verified"]
        bad = [a for a in accs if a.get("status") == "bad_rejected"]
        curr = self.db.get_report_config().get("currency", "TK")

        lines = [
            "<b>MY REPORTS</b>\n━━━━━━━━━━━━━━",
            f"<b>Total Submitted:</b> <code>{len(accs)}</code>",
            f"<b>Pending:</b> <code>{len(pending)}</code> | <b>Good:</b> <code>{len(good)}</code> | <b>Rejected:</b> <code>{len(bad)}</code>",
        ]
        now_ts = time.time()
        if accs:
            lines.append("\n<b>RECENT ACCOUNTS:</b>")
            for a in accs[-15:][::-1]:
                st = a.get("status", "pending_report")
                auid = html.escape(str(a.get("uid", "")))
                if st == "good_verified":
                    tag = f"GOOD (+{float(a.get('paid_amount', 0.0)):.2f} {curr})"
                elif st == "bad_rejected":
                    tag = "REJECTED (0)"
                else:
                    rem_sec = int(float(a.get("due_ts", now_ts)) - now_ts)
                    if rem_sec <= 0:
                        tag = "DUE NOW"
                    else:
                        h = rem_sec // 3600
                        m = (rem_sec % 3600) // 60
                        tag = f"PENDING ({h}h {m}m)"
                lines.append(f"<code>{auid}</code> | <b>{html.escape(tag)}</b>")
        else:
            lines.append("\n<b>NO ACCOUNTS SUBMITTED YET</b>")

        self.api.send_message(
            chat_id,
            "\n".join(lines),
            reply_markup={"inline_keyboard": [[{"text": _btn("❌", "CLOSE"), "callback_data": "close_msg"}]]},
        )

    def _send_user_details(self, chat_id: int, user_id: Optional[int], edit_msg_id: Optional[int] = None) -> None:
        uid = int(user_id or chat_id)
        u = self.db.get_user(str(uid)) or {}
        uname = f"@{u['username']}" if u.get("username") else (u.get("first_name") or str(uid))
        joined = str(u.get("joined_at") or "-")
        last_seen = str(u.get("last_seen") or "-")
        bal = float(u.get("balance", 0.0))
        earned = float(u.get("total_earned", 0.0))
        withdrawn = float(u.get("total_withdrawn", 0.0))
        tot_att = int(u.get("total", 0))
        tot_ok = int(u.get("success", 0))
        tot_fail = int(u.get("failed", 0))

        accs = self.db.list_saved_accounts(user_id=uid)
        pending = [a for a in accs if a.get("status", "pending_report") == "pending_report"]
        good = [a for a in accs if a.get("status") == "good_verified"]
        bad = [a for a in accs if a.get("status") == "bad_rejected"]

        rcfg = self.db.get_report_config()
        rates = self.db.get_series_rates()
        bcfg = self.db.get_bot_config()
        curr = rcfg.get("currency", "TK")
        hours = int(rcfg.get("delay_hours", 12))
        wds = self.db.list_withdraw_requests(user_id=uid)
        wd_pend = sum(1 for w in wds if w.get("status") == "pending")
        wd_paid = sum(1 for w in wds if w.get("status") == "paid")

        next_due_lbl = "NONE"
        if pending:
            now_ts = time.time()
            min_rem = min(int(float(a.get("due_ts", now_ts)) - now_ts) for a in pending)
            if min_rem <= 0:
                next_due_lbl = "DUE NOW"
            else:
                next_due_lbl = f"{min_rem // 3600}h {(min_rem % 3600) // 60}m"

        sup = str(bcfg.get("support_username") or "").strip()
        lines = [
            "<b>MY DETAILS</b>\n━━━━━━━━━━━━━━",
            f"<b>User:</b> <b>{html.escape(str(uname))}</b> (<code>{uid}</code>)",
            f"<b>Status:</b> <code>{'BANNED' if u.get('banned') else 'ACTIVE'}</code> | <b>Joined:</b> <code>{html.escape(joined)}</code>",
            f"<b>Last Active:</b> <code>{html.escape(last_seen)}</code>",
            f"<b>Balance:</b> <code>{bal:.2f} {html.escape(curr)}</code> | <b>Earned:</b> <code>{earned:.2f} {html.escape(curr)}</code>",
            f"<b>Withdrawn:</b> <code>{withdrawn:.2f} {html.escape(curr)}</code> (<b>Paid:</b> <code>{wd_paid}</code> | <b>Pending:</b> <code>{wd_pend}</code>)",
            f"<b>Logins:</b> <code>{tot_ok}/{tot_att}</code> (<b>Failed:</b> <code>{tot_fail}</code>)",
            f"<b>Reports:</b> <code>{len(pending)} Pending</code> | <code>{len(good)} Good</code> | <code>{len(bad)} Bad</code>",
            f"<b>Next Report Due:</b> <code>{next_due_lbl}</code> | <b>Cycle:</b> <code>{hours}H</code>",
            f"<b>Series Rates ({html.escape(curr)}):</b> <b>1000:</b> <code>{rates['1000']:.2f}</code> | <b>615:</b> <code>{rates['615']:.2f}</code> | <b>Other:</b> <code>{rates['other']:.2f}</code>",
        ]
        if sup:
            lines.append(f"<b>Support:</b> <code>{html.escape(sup)}</code>")
        if wds:
            lines.append("\n<b>RECENT WITHDRAWS:</b>")
            for w in wds[:3]:
                lines.append(
                    f"<code>{html.escape(str(w['id']))}</code> | <b>{html.escape(w['method'].upper())}</b> | "
                    f"<code>{float(w['amount']):.2f} {html.escape(curr)}</code> | <code>{html.escape(w['status'].upper())}</code>"
                )
        wcfg = self.db.get_withdraw_config()
        kb_rows = []
        if wcfg.get("enabled", True) and any(wcfg.get(m, False) for m in ("bkash", "nagad", "binance")):
            kb_rows.append([{"text": _btn("💸", "WITHDRAW"), "callback_data": "usr_withdraw"}])
        kb_rows.append([{"text": _btn("❌", "CLOSE"), "callback_data": "close_msg"}])
        kb = {"inline_keyboard": kb_rows}
        text = "\n".join(lines)
        if edit_msg_id:
            self.api.edit_message_text(chat_id, edit_msg_id, text, reply_markup=kb)
        else:
            self.api.send_message(chat_id, text, reply_markup=kb)

    def _send_admin_panel(self, chat_id: int, user_id: Optional[int] = None, edit_msg_id: Optional[int] = None) -> None:
        cfg = self.db.get_proxy_config()
        bcfg = self.db.get_bot_config()
        rcfg = self.db.get_report_config()
        rates = self.db.get_series_rates()
        curr = rcfg.get("currency", "TK")
        p_count = len(cfg.get("proxies") or [])
        users_count = len(self.db.list_users())
        pending_rep = len(self.db.list_saved_accounts(status="pending_report"))
        pending_wd = len(self.db.list_withdraw_requests(status="pending"))
        auto_2fa = self.db.get_auto_2fa()
        maint = bool(bcfg.get("maintenance_mode", False))
        series_lbl = _series_filter_label(str(bcfg.get("accept_series", "all")))
        is_main = self._is_main_admin(user_id if user_id is not None else chat_id)
        role_lbl = "MAIN ADMIN" if is_main else "SUB ADMIN"
        text = (
            f"<b>ADMIN PANEL ({role_lbl})</b>\n"
            "━━━━━━━━━━━━━━\n"
            f"<b>Users:</b> <code>{users_count}</code> | <b>Proxies:</b> <code>{p_count}</code>\n"
            f"<b>Pending Reports:</b> <code>{pending_rep}</code> | <b>Pending Withdraws:</b> <code>{pending_wd}</code>\n"
            f"<b>Rates ({html.escape(curr)}):</b> <b>1000:</b> <code>{rates['1000']:.2f}</code> | <b>615:</b> <code>{rates['615']:.2f}</code> | <b>Other:</b> <code>{rates['other']:.2f}</code>\n"
            f"<b>Auto 2FA:</b> <code>{'ON' if auto_2fa else 'OFF'}</code> | <b>Series Filter:</b> <code>{series_lbl}</code> | <b>Maint:</b> <code>{'ON' if maint else 'OFF'}</code>"
        )
        kb = admin_panel_keyboard(is_main_admin=is_main, auto_2fa=auto_2fa, maintenance=maint)
        if edit_msg_id:
            self.api.edit_message_text(chat_id, edit_msg_id, text, reply_markup=kb)
        else:
            self.api.send_message(chat_id, text, reply_markup=kb)

    def _send_admin_series_rates(self, chat_id: int, edit_msg_id: Optional[int] = None) -> None:
        rcfg = self.db.get_report_config()
        rates = self.db.get_series_rates()
        curr = rcfg.get("currency", "TK")
        hours = int(rcfg.get("delay_hours", 12))
        all_accs = self.db.list_saved_accounts()
        c_1000 = sum(1 for a in all_accs if a.get("uid_series") == "1000")
        c_615 = sum(1 for a in all_accs if a.get("uid_series") == "615")
        c_other = sum(1 for a in all_accs if a.get("uid_series") not in ("1000", "615"))
        text = (
            "<b>SERIES ID RATES &amp; PRICING</b>\n"
            "━━━━━━━━━━━━━━\n"
            f"<b>1000 Series Rate:</b> <code>{rates['1000']:.2f} {html.escape(curr)}</code> (<b>Saved:</b> <code>{c_1000}</code>)\n"
            f"<b>615 Series Rate:</b> <code>{rates['615']:.2f} {html.escape(curr)}</code> (<b>Saved:</b> <code>{c_615}</code>)\n"
            f"<b>Other Series Rate:</b> <code>{rates['other']:.2f} {html.escape(curr)}</code> (<b>Saved:</b> <code>{c_other}</code>)\n"
            f"<b>Currency:</b> <code>{html.escape(curr)}</code> | <b>Report Delay:</b> <code>{hours}H</code>\n"
            "<b>Tap any button below to set that series price:</b>"
        )
        kb = admin_series_rates_keyboard(rcfg)
        if edit_msg_id:
            self.api.edit_message_text(chat_id, edit_msg_id, text, reply_markup=kb)
        else:
            self.api.send_message(chat_id, text, reply_markup=kb)

    def _send_admin_bot_control(self, chat_id: int, edit_msg_id: Optional[int] = None) -> None:
        bcfg = self.db.get_bot_config()
        auto_2fa = self.db.get_auto_2fa()
        target_pwd = self.db.get_target_password()
        ch = str(bcfg.get("force_join_channel") or "").strip() or "OFF"
        sup = str(bcfg.get("support_username") or "").strip() or "NOT SET"
        series_lbl = _series_filter_label(str(bcfg.get("accept_series", "all")))
        text = (
            "<b>BOT CONTROL PANEL</b>\n"
            "━━━━━━━━━━━━━━\n"
            f"<b>Maintenance Mode:</b> <code>{'ON' if bcfg.get('maintenance_mode') else 'OFF'}</code>\n"
            f"<b>Auto-Start Login:</b> <code>{'ON' if bcfg.get('auto_login_enabled', True) else 'OFF'}</code>\n"
            f"<b>Require PW Change:</b> <code>{'ON' if bcfg.get('require_pw_change', True) else 'OFF'}</code>\n"
            f"<b>Accepted Series:</b> <code>{series_lbl}</code> | <b>Auto 2FA:</b> <code>{'ON' if auto_2fa else 'OFF'}</code>\n"
            f"<b>Target Password:</b> <code>{html.escape(target_pwd)}</code>\n"
            f"<b>Force Join Channel:</b> <code>{html.escape(ch)}</code>\n"
            f"<b>Support Contact:</b> <code>{html.escape(sup)}</code>\n"
            f"<b>Max Browsers:</b> <code>{MAX_CONCURRENT_BROWSERS}</code>"
        )
        kb = admin_bot_control_keyboard(bcfg, auto_2fa=auto_2fa, target_pwd=target_pwd)
        if edit_msg_id:
            self.api.edit_message_text(chat_id, edit_msg_id, text, reply_markup=kb)
        else:
            self.api.send_message(chat_id, text, reply_markup=kb)

    def _send_admin_stats(self, chat_id: int, edit_msg_id: Optional[int] = None) -> None:
        users = self.db.list_users()
        banned = sum(1 for u in users if u.get("banned"))
        tot_attempts = sum(int(u.get("total", 0)) for u in users)
        tot_success = sum(int(u.get("success", 0)) for u in users)
        tot_failed = sum(int(u.get("failed", 0)) for u in users)

        accs = self.db.list_saved_accounts()
        acc_pend = sum(1 for a in accs if a.get("status", "pending_report") == "pending_report")
        acc_good = sum(1 for a in accs if a.get("status") == "good_verified")
        acc_bad = sum(1 for a in accs if a.get("status") == "bad_rejected")

        wds = self.db.list_withdraw_requests()
        wd_pend = sum(1 for w in wds if w.get("status") == "pending")
        wd_paid = sum(float(w.get("amount", 0.0)) for w in wds if w.get("status") == "paid")

        rcfg = self.db.get_report_config()
        rates = self.db.get_series_rates()
        curr = rcfg.get("currency", "TK")
        p_cnt = len(self.db.get_proxy_config().get("proxies") or [])
        sub_cnt = len(self.db.list_sub_admins())

        text = (
            "<b>BOT STATS</b>\n"
            "━━━━━━━━━━━━━━\n"
            f"<b>Users:</b> <code>{len(users)}</code> (<b>Banned:</b> <code>{banned}</code>) | <b>Sub-Admins:</b> <code>{sub_cnt}</code>\n"
            f"<b>Logins:</b> <code>{tot_success}/{tot_attempts}</code> (<b>Failed:</b> <code>{tot_failed}</code>)\n"
            f"<b>Accounts DB:</b> <code>{len(accs)}</code> (<b>P:</b><code>{acc_pend}</code> <b>G:</b><code>{acc_good}</code> <b>B:</b><code>{acc_bad}</code>)\n"
            f"<b>Withdraws:</b> <code>{wd_pend} Pending</code> | <code>{wd_paid:.2f} {html.escape(curr)} Paid</code>\n"
            f"<b>Series Rates ({html.escape(curr)}):</b> <code>1000={rates['1000']:.2f} | 615={rates['615']:.2f} | Other={rates['other']:.2f}</code>\n"
            f"<b>Proxies Loaded:</b> <code>{p_cnt}</code>"
        )
        kb = {"inline_keyboard": [[{"text": _btn("🔙", "BACK"), "callback_data": "adm_home"}]]}
        if edit_msg_id:
            self.api.edit_message_text(chat_id, edit_msg_id, text, reply_markup=kb)
        else:
            self.api.send_message(chat_id, text, reply_markup=kb)

    def _send_admin_proxy(self, chat_id: int, edit_msg_id: Optional[int] = None) -> None:
        cfg = self.db.get_proxy_config()
        proxies = cfg.get("proxies") or []
        if proxies:
            first = proxies[0]
            sample = f"{first['host']}:{first['port']} ({len(proxies)} total)"
        else:
            sample = "NONE"
        text = (
            "<b>PROXY SETUP</b>\n"
            "━━━━━━━━━━━━━━\n"
            f"<b>Pool:</b> <code>{html.escape(sample)}</code>\n"
            f"<b>Mandatory:</b> <code>{'ON' if cfg.get('mandatory', True) else 'OFF'}</code>\n"
            f"<b>Auto Country:</b> <code>{'ON' if cfg.get('auto_country', True) else 'OFF'}</code>\n"
            f"<b>Warmup Delay:</b> <code>{int(cfg.get('warmup_seconds', 3))}s</code>"
        )
        kb = admin_proxy_keyboard(cfg)
        if edit_msg_id:
            self.api.edit_message_text(chat_id, edit_msg_id, text, reply_markup=kb)
        else:
            self.api.send_message(chat_id, text, reply_markup=kb)

    def _send_admin_users(self, chat_id: int, page: int = 0, edit_msg_id: Optional[int] = None) -> None:
        users = self.db.list_users()
        users_sorted = sorted(users, key=lambda x: str(x.get("last_seen", "")), reverse=True)
        curr = self.db.get_report_config().get("currency", "TK")
        per_page = 8
        total_pages = max(1, (len(users_sorted) + per_page - 1) // per_page)
        page = max(0, min(page, total_pages - 1))
        chunk = users_sorted[page * per_page : (page + 1) * per_page]

        lines = [f"<b>USERS DATA ({len(users_sorted)}) | PAGE {page + 1}/{total_pages}</b>\n━━━━━━━━━━━━━━"]
        kb_rows = []
        for u in chunk:
            uid = str(u["id"])
            uname = f"@{u['username']}" if u.get("username") else u.get("first_name", uid)
            status = "BANNED" if u.get("banned") else "ACTIVE"
            bal = float(u.get("balance", 0.0))
            lines.append(
                f"<code>{uid}</code> | <b>{html.escape(str(uname))}</b> | "
                f"<b>{bal:.2f} {html.escape(curr)}</b> | "
                f"<b>{u.get('success', 0)}/{u.get('total', 0)}</b> | <code>{status}</code>"
            )
            action_lbl = "UNBAN" if u.get("banned") else "BAN"
            action_ico = "🔓" if u.get("banned") else "🚫"
            kb_rows.append(
                [
                    {"text": _btn("👁️", f"VIEW {uid}"), "callback_data": f"adm_user_view:{uid}"},
                    {"text": _btn(action_ico, f"{action_lbl} {uid}"), "callback_data": f"adm_toggle_ban:{uid}:{page}"},
                ]
            )
        if not users_sorted:
            lines.append("<b>NO USERS YET</b>")

        nav_row = []
        if page > 0:
            nav_row.append({"text": _btn("⬅️", "PREV"), "callback_data": f"adm_users_page:{page - 1}"})
        if page + 1 < total_pages:
            nav_row.append({"text": _btn("➡️", "NEXT"), "callback_data": f"adm_users_page:{page + 1}"})
        if nav_row:
            kb_rows.append(nav_row)

        kb_rows.append([{"text": _btn("🔙", "BACK"), "callback_data": "adm_home"}])
        text = "\n".join(lines)
        kb = {"inline_keyboard": kb_rows}
        if edit_msg_id:
            self.api.edit_message_text(chat_id, edit_msg_id, text, reply_markup=kb)
        else:
            self.api.send_message(chat_id, text, reply_markup=kb)

    def _send_admin_user_detail(self, chat_id: int, target_uid: str, edit_msg_id: Optional[int] = None) -> None:
        u = self.db.get_user(target_uid)
        if not u:
            text = "<b>USER NOT FOUND</b>"
            kb = {"inline_keyboard": [[{"text": _btn("🔙", "BACK"), "callback_data": "adm_users"}]]}
            if edit_msg_id:
                self.api.edit_message_text(chat_id, edit_msg_id, text, reply_markup=kb)
            else:
                self.api.send_message(chat_id, text, reply_markup=kb)
            return

        uid = str(u["id"])
        uname = f"@{u['username']}" if u.get("username") else (u.get("first_name") or uid)
        curr = self.db.get_report_config().get("currency", "TK")
        bal = float(u.get("balance", 0.0))
        earned = float(u.get("total_earned", 0.0))
        withdrawn = float(u.get("total_withdrawn", 0.0))
        uid_int = int(uid) if uid.lstrip("-").isdigit() else None
        accs = self.db.list_saved_accounts(user_id=uid_int) if uid_int is not None else []
        pend_c = sum(1 for a in accs if a.get("status", "pending_report") == "pending_report")
        good_c = sum(1 for a in accs if a.get("status") == "good_verified")
        bad_c = sum(1 for a in accs if a.get("status") == "bad_rejected")
        wds = self.db.list_withdraw_requests(user_id=uid_int) if uid_int is not None else []

        lines = [
            f"<b>USER DETAILS ({html.escape(uid)})</b>\n━━━━━━━━━━━━━━",
            f"<b>Name:</b> <b>{html.escape(str(uname))}</b> | <b>Status:</b> <code>{'BANNED' if u.get('banned') else 'ACTIVE'}</code>",
            f"<b>Joined:</b> <code>{html.escape(str(u.get('joined_at', '-')))}</code>",
            f"<b>Last Seen:</b> <code>{html.escape(str(u.get('last_seen', '-')))}</code>",
            f"<b>Balance:</b> <code>{bal:.2f} {html.escape(curr)}</code> | <b>Earned:</b> <code>{earned:.2f}</code> | <b>Withdrawn:</b> <code>{withdrawn:.2f}</code>",
            f"<b>Logins:</b> <code>{u.get('success', 0)}/{u.get('total', 0)}</code> (<b>Failed:</b> <code>{u.get('failed', 0)}</code>)",
            f"<b>Accounts:</b> <code>{len(accs)}</code> (<b>P:</b><code>{pend_c}</code> <b>G:</b><code>{good_c}</code> <b>B:</b><code>{bad_c}</code>)",
            f"<b>Withdraw Requests:</b> <code>{len(wds)}</code>",
        ]
        ban_lbl = "UNBAN" if u.get("banned") else "BAN"
        ban_ico = "🔓" if u.get("banned") else "🚫"
        kb = {
            "inline_keyboard": [
                [
                    {"text": _btn("➕", "ADD BALANCE"), "callback_data": f"adm_user_addbal:{uid}"},
                    {"text": _btn("➖", "DEDUCT BALANCE"), "callback_data": f"adm_user_subbal:{uid}"},
                ],
                [
                    {"text": _btn("💾", "USER ACCOUNTS"), "callback_data": f"adm_user_accs:{uid}"},
                    {"text": _btn("📜", "USER LOGS"), "callback_data": f"adm_user_hist:{uid}"},
                ],
                [
                    {"text": _btn(ban_ico, ban_lbl), "callback_data": f"adm_user_ban:{uid}"},
                    {"text": _btn("🔙", "BACK"), "callback_data": "adm_users"},
                ],
            ]
        }
        text = "\n".join(lines)
        if edit_msg_id:
            self.api.edit_message_text(chat_id, edit_msg_id, text, reply_markup=kb)
        else:
            self.api.send_message(chat_id, text, reply_markup=kb)

    def _send_admin_user_accounts(self, chat_id: int, target_uid: str, edit_msg_id: Optional[int] = None) -> None:
        uid_int = int(target_uid) if str(target_uid).lstrip("-").isdigit() else None
        accs = self.db.list_saved_accounts(user_id=uid_int) if uid_int is not None else []
        lines = [f"<b>USER {html.escape(str(target_uid))} ACCOUNTS ({len(accs)})</b>\n━━━━━━━━━━━━━━"]
        for a in accs[-15:][::-1]:
            series = str(a.get("uid_series", "other")).upper()
            st = str(a.get("status", "pending_report")).upper()
            lines.append(f"<code>{html.escape(str(a.get('uid', '')))}</code> | <b>{series}</b> | <b>{st}</b>")
        if not accs:
            lines.append("<b>NO ACCOUNTS SUBMITTED</b>")
        kb = {"inline_keyboard": [[{"text": _btn("🔙", "BACK"), "callback_data": f"adm_user_view:{target_uid}"}]]}
        text = "\n".join(lines)
        if edit_msg_id:
            self.api.edit_message_text(chat_id, edit_msg_id, text, reply_markup=kb)
        else:
            self.api.send_message(chat_id, text, reply_markup=kb)

    def _send_admin_history(self, chat_id: int, user_filter: Optional[int] = None, edit_msg_id: Optional[int] = None) -> None:
        hist = self.db.get_history(limit=15, user_id=user_filter)
        title = f"USER {user_filter} LOGS" if user_filter else "LOGIN HISTORY"
        lines = [f"<b>{title}</b>\n━━━━━━━━━━━━━━"]
        for item in hist:
            res = "SUCCESS" if item.get("success") else "FAILED"
            lines.append(
                f"<code>{html.escape(str(item.get('account', '')))}</code> | <b>{res}</b> | "
                f"<code>{html.escape(str(item.get('proxy', '')))}</code>"
            )
        if not hist:
            lines.append("<b>NO RECORDS</b>")
        back_cb = f"adm_user_view:{user_filter}" if user_filter else "adm_home"
        kb = {"inline_keyboard": [[{"text": _btn("🔙", "BACK"), "callback_data": back_cb}]]}
        text = "\n".join(lines)
        if edit_msg_id:
            self.api.edit_message_text(chat_id, edit_msg_id, text, reply_markup=kb)
        else:
            self.api.send_message(chat_id, text, reply_markup=kb)

    @staticmethod
    def _format_saved_account_line(a: Dict[str, Any]) -> str:
        uid = html.escape(str(a.get("uid", "")))
        fb_uid = str(a.get("fb_uid") or "")
        uid_lbl = f"{uid} ({html.escape(fb_uid)})" if (fb_uid and fb_uid != str(a.get("uid", ""))) else uid
        pw = html.escape(str(a.get("pw", "")))
        ck_raw = str(a.get("cookies", ""))
        ck_prev = html.escape((ck_raw[:24] + "...") if len(ck_raw) > 24 else (ck_raw or "NONE"))
        sec = html.escape(str(a.get("secret_key", "")) or "NONE")
        st = html.escape(str(a.get("status", "pending_report")).upper())
        return f"<code>{uid_lbl}:{pw}:{ck_prev}:{sec}</code> | <b>{st}</b>"

    def _send_admin_saved_accounts(
        self,
        chat_id: int,
        series_filter: Optional[str] = None,
        edit_msg_id: Optional[int] = None,
    ) -> None:
        all_accs = self.db.list_saved_accounts()
        accs_1000 = [a for a in all_accs if a.get("uid_series") == "1000"]
        accs_615 = [a for a in all_accs if a.get("uid_series") == "615"]
        accs_other = [a for a in all_accs if a.get("uid_series") not in ("1000", "615")]
        target_pwd = self.db.get_target_password()
        auto_2fa = self.db.get_auto_2fa()
        twofa_lbl = "ON" if auto_2fa else "OFF"

        if series_filter in ("1000", "615", "other"):
            if series_filter == "1000":
                filtered = accs_1000
                title_lbl = "1000 SERIES ACCOUNTS"
            elif series_filter == "615":
                filtered = accs_615
                title_lbl = "615 SERIES ACCOUNTS"
            else:
                filtered = accs_other
                title_lbl = "OTHER SERIES ACCOUNTS"
            lines = [
                f"<b>{title_lbl} ({len(filtered)})</b>\n━━━━━━━━━━━━━━",
                f"<b>Target Pass:</b> <code>{html.escape(target_pwd)}</code> | <b>Auto 2FA:</b> <code>{twofa_lbl}</code>",
            ]
            for a in filtered[-15:]:
                lines.append(self._format_saved_account_line(a))
            if not filtered:
                lines.append(f"<b>NO {html.escape(title_lbl)} YET</b>")

            sfx = f":{series_filter}"
            ex_tag = series_filter.upper()
            kb = {
                "inline_keyboard": [
                    [
                        {"text": _btn("📄", f"EXPORT {ex_tag} TXT"), "callback_data": f"adm_export_txt{sfx}"},
                        {"text": _btn("📊", f"EXPORT {ex_tag} XLSX"), "callback_data": f"adm_export_xlsx{sfx}"},
                        {"text": _btn("📑", f"EXPORT {ex_tag} CSV"), "callback_data": f"adm_export_csv{sfx}"},
                    ],
                    [
                        {"text": _btn("📂", "1000 SERIES"), "callback_data": "adm_saved_1000"},
                        {"text": _btn("📂", "615 SERIES"), "callback_data": "adm_saved_615"},
                        {"text": _btn("📂", "OTHER SERIES"), "callback_data": "adm_saved_other"},
                    ],
                    [
                        {"text": _btn("💾", "ALL ACCOUNTS"), "callback_data": "adm_saved_accs"},
                        {"text": _btn("🔙", "BACK"), "callback_data": "adm_home"},
                    ],
                ]
            }
        else:
            c_2fa = sum(1 for a in all_accs if str(a.get("secret_key") or "").strip())
            lines = [
                f"<b>SAVED ACCOUNTS ({len(all_accs)})</b>\n━━━━━━━━━━━━━━",
                f"<b>Target Pass:</b> <code>{html.escape(target_pwd)}</code> | <b>Auto 2FA:</b> <code>{twofa_lbl}</code> (<b>2FA Saved:</b> <code>{c_2fa}</code>)",
                f"<b>1000 Series:</b> <code>{len(accs_1000)}</code> | <b>615 Series:</b> <code>{len(accs_615)}</code> | <b>Other:</b> <code>{len(accs_other)}</code>",
                "\n<b>[ 1000 SERIES ]</b>",
            ]
            if accs_1000:
                for a in accs_1000[-5:]:
                    lines.append(self._format_saved_account_line(a))
            else:
                lines.append("<code>NONE</code>")

            lines.append("\n<b>[ 615 SERIES ]</b>")
            if accs_615:
                for a in accs_615[-5:]:
                    lines.append(self._format_saved_account_line(a))
            else:
                lines.append("<code>NONE</code>")

            if accs_other:
                lines.append(f"\n<b>[ OTHER ({len(accs_other)}) ]</b>")
                for a in accs_other[-3:]:
                    lines.append(self._format_saved_account_line(a))

            kb = {
                "inline_keyboard": [
                    [
                        {"text": _btn("📂", f"1000 ({len(accs_1000)})"), "callback_data": "adm_saved_1000"},
                        {"text": _btn("📂", f"615 ({len(accs_615)})"), "callback_data": "adm_saved_615"},
                        {"text": _btn("📂", f"OTHER ({len(accs_other)})"), "callback_data": "adm_saved_other"},
                    ],
                    [
                        {"text": _btn("🔐", f"2FA : {twofa_lbl}"), "callback_data": "adm_toggle_2fa"},
                        {"text": _btn("🔑", "SET TARGET PASS"), "callback_data": "adm_set_target_pwd"},
                    ],
                    [
                        {"text": _btn("📄", "EXPORT TXT"), "callback_data": "adm_export_txt"},
                        {"text": _btn("📊", "EXPORT XLSX"), "callback_data": "adm_export_xlsx"},
                        {"text": _btn("📑", "EXPORT CSV"), "callback_data": "adm_export_csv"},
                    ],
                    [
                        {"text": _btn("📦", "MASTER DATA FILE"), "callback_data": "adm_export_master"},
                    ],
                    [
                        {"text": _btn("🗑️", "CLEAR ACCOUNTS"), "callback_data": "adm_clear_saved"},
                        {"text": _btn("🔙", "BACK"), "callback_data": "adm_home"},
                    ],
                ]
            }

        text = "\n".join(lines)
        if edit_msg_id:
            self.api.edit_message_text(chat_id, edit_msg_id, text, reply_markup=kb)
        else:
            self.api.send_message(chat_id, text, reply_markup=kb)

    @staticmethod
    def _build_txt_bytes(accs: List[Dict[str, Any]]) -> bytes:
        rows = [
            f"{a.get('uid', '')}:{a.get('pw', '')}:{a.get('cookies', '')}:{a.get('secret_key', '')}"
            for a in accs
        ]
        return "\n".join(rows).encode("utf-8")

    @staticmethod
    def _build_csv_bytes(accs: List[Dict[str, Any]]) -> bytes:
        buf = io.StringIO()
        writer = csv.writer(buf)
        writer.writerow(["UID", "Password", "Cookies", "2FA", "Series", "FB_UID", "Country", "Status", "Time"])
        for a in accs:
            writer.writerow([
                a.get("uid", ""),
                a.get("pw", ""),
                a.get("cookies", ""),
                a.get("secret_key", ""),
                a.get("uid_series", ""),
                a.get("fb_uid", ""),
                a.get("country", ""),
                a.get("status", "pending_report"),
                a.get("time", ""),
            ])
        return buf.getvalue().encode("utf-8-sig")

    @staticmethod
    def _build_xlsx_bytes(accs: List[Dict[str, Any]]) -> bytes:
        def col_letter(idx: int) -> str:
            res = ""
            n = idx
            while n > 0:
                n, rem = divmod(n - 1, 26)
                res = chr(65 + rem) + res
            return res

        def xml_clean(val: Any) -> str:
            s = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", str(val or ""))
            return html.escape(s, quote=True)

        rows_data: List[List[str]] = [["UID", "Password", "Cookies", "2FA", "Series", "FB_UID", "Country", "Status", "Time"]]
        for a in accs:
            rows_data.append([
                str(a.get("uid", "")),
                str(a.get("pw", "")),
                str(a.get("cookies", "")),
                str(a.get("secret_key", "")),
                str(a.get("uid_series", "")),
                str(a.get("fb_uid", "")),
                str(a.get("country", "")),
                str(a.get("status", "pending_report")),
                str(a.get("time", "")),
            ])

        sheet_rows_xml = []
        for r_idx, row in enumerate(rows_data, start=1):
            cells = []
            for c_idx, cell_val in enumerate(row, start=1):
                ref = f"{col_letter(c_idx)}{r_idx}"
                cells.append(f'<c r="{ref}" t="inlineStr"><is><t>{xml_clean(cell_val)}</t></is></c>')
            sheet_rows_xml.append(f'<row r="{r_idx}">{"".join(cells)}</row>')

        sheet_xml = (
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
            '<worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">'
            f'<sheetData>{"".join(sheet_rows_xml)}</sheetData>'
            '</worksheet>'
        )
        content_types = (
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
            '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
            '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
            '<Default Extension="xml" ContentType="application/xml"/>'
            '<Override PartName="/xl/workbook.xml" '
            'ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>'
            '<Override PartName="/xl/worksheets/sheet1.xml" '
            'ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/>'
            '</Types>'
        )
        root_rels = (
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
            '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
            '<Relationship Id="rId1" '
            'Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" '
            'Target="xl/workbook.xml"/>'
            '</Relationships>'
        )
        workbook_xml = (
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
            '<workbook xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" '
            'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships">'
            '<sheets><sheet name="Accounts" sheetId="1" r:id="rId1"/></sheets>'
            '</workbook>'
        )
        workbook_rels = (
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
            '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
            '<Relationship Id="rId1" '
            'Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" '
            'Target="worksheets/sheet1.xml"/>'
            '</Relationships>'
        )

        out = io.BytesIO()
        with zipfile.ZipFile(out, "w", compression=zipfile.ZIP_DEFLATED) as zf:
            zf.writestr("[Content_Types].xml", content_types)
            zf.writestr("_rels/.rels", root_rels)
            zf.writestr("xl/workbook.xml", workbook_xml)
            zf.writestr("xl/_rels/workbook.xml.rels", workbook_rels)
            zf.writestr("xl/worksheets/sheet1.xml", sheet_xml)
        return out.getvalue()

    def _export_accounts_file(self, chat_id: int, fmt: str, series_filter: Optional[str] = None) -> None:
        accs = self.db.list_saved_accounts(uid_series=series_filter)
        if not accs:
            lbl = f"{series_filter} SERIES " if series_filter else ""
            self.api.send_message(chat_id, f"<b>NO {lbl}ACCOUNTS TO EXPORT</b>")
            return

        fmt_low = fmt.lower()
        if fmt_low == "csv":
            ext = "csv"
            mime = "text/csv"
            file_bytes = self._build_csv_bytes(accs)
        elif fmt_low == "xlsx":
            ext = "xlsx"
            mime = "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet"
            file_bytes = self._build_xlsx_bytes(accs)
        else:
            ext = "txt"
            mime = "text/plain"
            file_bytes = self._build_txt_bytes(accs)

        series_tag = f"_{series_filter}" if series_filter else ""
        filename = f"fb_saved_accounts{series_tag}_{time.strftime('%Y%m%d_%H%M%S')}.{ext}"
        caption_series = f"[{series_filter} SERIES] " if series_filter else ""
        caption = f"{caption_series}Exported {len(accs)} account(s) ({ext.upper()})"
        try:
            self.api.send_document(chat_id, filename, file_bytes, caption=caption, mime_type=mime)
        except Exception as e:
            self.api.send_message(chat_id, f"<b>EXPORT ERROR:</b> <code>{html.escape(str(e))}</code>")

    def _send_admin_reports(self, chat_id: int, edit_msg_id: Optional[int] = None) -> None:
        rcfg = self.db.get_report_config()
        rates = self.db.get_series_rates()
        accs = self.db.list_saved_accounts()
        now_ts = time.time()
        pending = [a for a in accs if a.get("status", "pending_report") == "pending_report"]
        due_now = [a for a in pending if float(a.get("due_ts", 0)) <= now_ts]
        good = [a for a in accs if a.get("status") == "good_verified"]
        bad = [a for a in accs if a.get("status") == "bad_rejected"]

        curr = rcfg.get("currency", "TK")
        hours = int(rcfg.get("delay_hours", 12))

        lines = [
            "<b>REPORT SYSTEM</b>\n━━━━━━━━━━━━━━",
            f"<b>Delay:</b> <code>{hours}H</code> | <b>Currency:</b> <code>{html.escape(curr)}</code>",
            f"<b>Rates:</b> <b>1000:</b> <code>{rates['1000']:.2f}</code> | <b>615:</b> <code>{rates['615']:.2f}</code> | <b>Other:</b> <code>{rates['other']:.2f}</code>",
            f"<b>Pending:</b> <code>{len(pending)}</code> (<b>Matured/Due:</b> <code>{len(due_now)}</code>)",
            f"<b>Verified Good:</b> <code>{len(good)}</code> | <b>Rejected Bad:</b> <code>{len(bad)}</code>",
        ]
        if pending:
            lines.append("\n<b>PENDING SAMPLE:</b>")
            for a in pending[-8:]:
                rem_sec = int(float(a.get("due_ts", now_ts)) - now_ts)
                rem_lbl = "DUE" if rem_sec <= 0 else f"{rem_sec // 3600}h{(rem_sec % 3600) // 60}m"
                lines.append(f"<code>{html.escape(str(a.get('uid', '')))}</code> | <b>User:</b> <code>{a.get('user_id')}</code> | <b>{rem_lbl}</b>")

        text = "\n".join(lines)
        kb = admin_report_keyboard(rcfg)
        if edit_msg_id:
            self.api.edit_message_text(chat_id, edit_msg_id, text, reply_markup=kb)
        else:
            self.api.send_message(chat_id, text, reply_markup=kb)

    @staticmethod
    def _extract_uid_tokens(raw_text: str) -> List[str]:
        tokens: List[str] = []
        seen: set[str] = set()
        for raw_ln in raw_text.splitlines():
            ln = raw_ln.strip()
            if not ln or ln.startswith("#"):
                continue
            first = re.split(r"[|,\t;\s]+", ln)[0].strip().strip("\"'")
            if ":" in first:
                first = first.split(":", 1)[0].strip().strip("\"'")
            nk = BotDatabase._norm_uid(first)
            if nk and nk not in seen:
                seen.add(nk)
                tokens.append(first)
        return tokens

    def _notify_verified_and_rejected(
        self,
        verified: List[Dict[str, Any]],
        rejected: List[Dict[str, Any]],
    ) -> None:
        curr = self.db.get_report_config().get("currency", "TK")
        if verified:
            by_user: Dict[int, List[Dict[str, Any]]] = {}
            for acc in verified:
                target_chat = int(acc.get("chat_id") or acc.get("user_id") or 0)
                if target_chat:
                    by_user.setdefault(target_chat, []).append(acc)
            for target_chat, items in by_user.items():
                uid_key = str(items[0].get("user_id") or target_chat)
                u = self.db.get_user(uid_key) or {}
                total_add = sum(float(x.get("paid_amount", 0.0)) for x in items)
                new_bal = float(u.get("balance", 0.0))
                sample_uids = "\n".join(f"<code>{html.escape(str(x.get('uid', '')))}</code>" for x in items[:15])
                more_line = f"\n<b>+{len(items) - 15} more</b>" if len(items) > 15 else ""
                try:
                    self.api.send_message(
                        target_chat,
                        "<b>REPORT VERIFIED & PAID</b>\n"
                        "━━━━━━━━━━━━━━\n"
                        f"<b>Verified Good:</b> <code>{len(items)}</code>\n"
                        f"<b>Credited:</b> <code>+{total_add:.2f} {html.escape(curr)}</code>\n"
                        f"<b>New Balance:</b> <code>{new_bal:.2f} {html.escape(curr)}</code>\n"
                        f"{sample_uids}{more_line}",
                    )
                except Exception:
                    pass

        if rejected:
            by_user_rej: Dict[int, List[Dict[str, Any]]] = {}
            for acc in rejected:
                target_chat = int(acc.get("chat_id") or acc.get("user_id") or 0)
                if target_chat:
                    by_user_rej.setdefault(target_chat, []).append(acc)
            for target_chat, items in by_user_rej.items():
                sample_uids = "\n".join(f"<code>{html.escape(str(x.get('uid', '')))}</code>" for x in items[:15])
                more_line = f"\n<b>+{len(items) - 15} more</b>" if len(items) > 15 else ""
                try:
                    self.api.send_message(
                        target_chat,
                        "<b>REPORT REJECTED (BAD)</b>\n"
                        "━━━━━━━━━━━━━━\n"
                        f"<b>Rejected Count:</b> <code>{len(items)}</code>\n"
                        f"<b>Pay:</b> <code>0.00 {html.escape(curr)}</code>\n"
                        f"{sample_uids}{more_line}",
                    )
                except Exception:
                    pass

    def _process_admin_report_input(self, chat_id: int, admin_id: int, raw_text: str, is_reject: bool) -> None:
        tokens = self._extract_uid_tokens(raw_text)
        if not tokens:
            self.api.send_message(chat_id, "<b>NO VALID UID / NUMBERS FOUND</b>")
            return

        curr = self.db.get_report_config().get("currency", "TK")
        if is_reject:
            rejected = self.db.reject_bad_accounts(tokens, admin_id=admin_id)
            self._notify_verified_and_rejected([], rejected)
            self.api.send_message(
                chat_id,
                f"<b>BAD REPORTS REJECTED</b>\n━━━━━━━━━━━━━━\n<b>Rejected:</b> <code>{len(rejected)}</code> | <b>Requested:</b> <code>{len(tokens)}</code>",
            )
        else:
            verified, skipped = self.db.verify_good_accounts(tokens, admin_id=admin_id)
            self._notify_verified_and_rejected(verified, [])
            total_paid = sum(float(x.get("paid_amount", 0.0)) for x in verified)
            skip_txt = f"\n<b>Skipped:</b> <code>{html.escape(', '.join(skipped[:8]))}</code>" if skipped else ""
            self.api.send_message(
                chat_id,
                "<b>GOOD REPORTS VERIFIED & PAID</b>\n"
                "━━━━━━━━━━━━━━\n"
                f"<b>Paid Accounts:</b> <code>{len(verified)}</code>\n"
                f"<b>Total Credited:</b> <code>{total_paid:.2f} {html.escape(curr)}</code>"
                f"{skip_txt}",
            )
        self._send_admin_reports(chat_id)

    def _send_admin_withdraws(self, chat_id: int, edit_msg_id: Optional[int] = None) -> None:
        wcfg = self.db.get_withdraw_config()
        pending = self.db.list_withdraw_requests(status="pending")
        curr = self.db.get_report_config().get("currency", "TK")

        lines = [
            "<b>WITHDRAW SETUP & REQUESTS</b>\n━━━━━━━━━━━━━━",
            f"<b>Global:</b> <code>{'ON' if wcfg.get('enabled', True) else 'OFF'}</code> | "
            f"<b>Min:</b> <code>{float(wcfg.get('min_amount', 10.0)):.0f} {html.escape(curr)}</code>",
            f"<b>bKash:</b> <code>{'ON' if wcfg.get('bkash', True) else 'OFF'}</code> | "
            f"<b>Nagad:</b> <code>{'ON' if wcfg.get('nagad', True) else 'OFF'}</code> | "
            f"<b>Binance:</b> <code>{'ON' if wcfg.get('binance', True) else 'OFF'}</code>",
            f"\n<b>PENDING REQUESTS ({len(pending)}):</b>",
        ]
        if pending:
            for r in pending[:6]:
                uname = f"@{r['username']}" if r.get("username") else str(r.get("user_id", ""))
                lines.append(
                    f"<b>{html.escape(str(r['id']))}</b> | <code>{html.escape(str(uname))}</code> | "
                    f"<b>{html.escape(r['method'].upper())}</b>: <code>{html.escape(str(r['account']))}</code> | "
                    f"<b>{float(r['amount']):.2f} {html.escape(curr)}</b>"
                )
        else:
            lines.append("<b>NONE</b>")

        text = "\n".join(lines)
        kb = admin_withdraw_keyboard(wcfg, pending)
        if edit_msg_id:
            self.api.edit_message_text(chat_id, edit_msg_id, text, reply_markup=kb)
        else:
            self.api.send_message(chat_id, text, reply_markup=kb)

    def _send_admin_subadmins(self, chat_id: int, edit_msg_id: Optional[int] = None) -> None:
        subs = self.db.list_sub_admins()
        lines = [f"<b>SUB ADMINS ({len(subs)})</b>\n━━━━━━━━━━━━━━"]
        for sid in subs:
            u = self.db.get_user(str(sid)) or {}
            uname = f"@{u['username']}" if u.get("username") else u.get("first_name", "")
            lbl = f"{sid} ({uname})" if uname else str(sid)
            lines.append(f"<code>{html.escape(lbl)}</code>")
        if not subs:
            lines.append("<b>NO SUB ADMINS ADDED</b>")
        text = "\n".join(lines)
        kb = admin_subadmin_keyboard(subs)
        if edit_msg_id:
            self.api.edit_message_text(chat_id, edit_msg_id, text, reply_markup=kb)
        else:
            self.api.send_message(chat_id, text, reply_markup=kb)

    def _check_due_reports(self) -> int:
        due = self.db.list_due_unnotified_accounts()
        if not due:
            return 0
        lines = [
            f"<b>REPORT MATURED ({len(due)})</b>\n━━━━━━━━━━━━━━",
            "<b>Accounts ready for report verification:</b>",
        ]
        for a in due[:10]:
            lines.append(f"<code>{html.escape(str(a.get('uid', '')))}</code> | <b>User:</b> <code>{a.get('user_id')}</code>")
        if len(due) > 10:
            lines.append(f"<b>+{len(due) - 10} more</b>")
        msg_txt = "\n".join(lines)
        kb = {"inline_keyboard": [[{"text": _btn("📋", "OPEN REPORT SYSTEM"), "callback_data": "adm_reports"}]]}
        for sid in self._staff_ids():
            try:
                self.api.send_message(sid, msg_txt, reply_markup=kb)
            except Exception:
                pass
        self.db.mark_accounts_due_notified([str(a.get("uid", "")) for a in due])
        return len(due)

    def _generate_2fa_response(self, chat_id: int, keys: List[str], edit_msg_id: Optional[int] = None) -> None:
        rem = 30 - (int(time.time()) % 30)
        lines = [f"<b>2FA CODE ({rem}s)</b>\n━━━━━━━━━━━━━━"]
        for idx, k in enumerate(keys[:25], start=1):
            try:
                code = generate_otp(k)
                lines.append(f"<b>[{idx}]</b> <code>{code}</code>")
            except Exception as e:
                lines.append(f"<b>[{idx}]</b> <b>ERR:</b> <code>{html.escape(str(e))}</code>")

        self.last_2fa_keys[chat_id] = keys
        kb = {
            "inline_keyboard": [
                [
                    {"text": _btn("🔄", "REFRESH"), "callback_data": "refresh_2fa"},
                    {"text": _btn("❌", "CLOSE"), "callback_data": "close_msg"},
                ]
            ]
        }
        msg_text = "\n".join(lines)
        if edit_msg_id:
            self.api.edit_message_text(chat_id, edit_msg_id, msg_text, reply_markup=kb)
        else:
            self.api.send_message(chat_id, msg_text, reply_markup=kb)

    def _start_login_job(
        self,
        chat_id: int,
        user_id: int,
        accounts: List[Dict[str, str]],
        headless_override: Optional[bool] = None,
    ) -> None:
        proxy_cfg = self.db.get_proxy_config()
        bcfg = self.db.get_bot_config()
        global_proxies = proxy_cfg.get("proxies") or []
        mandatory = bool(proxy_cfg.get("mandatory", True))
        global_auto_country = bool(proxy_cfg.get("auto_country", True))
        warmup_secs = int(proxy_cfg.get("warmup_seconds", 3))

        u_proxy_cfg = self.db.get_user_proxy_config(user_id)
        u_proxies = u_proxy_cfg.get("proxies") or []
        use_user_proxy = bool(u_proxy_cfg.get("enabled", True) and u_proxies)
        active_proxies = u_proxies if use_user_proxy else global_proxies
        active_auto_country = bool(u_proxy_cfg.get("auto_country", True)) if use_user_proxy else global_auto_country
        proxy_source_lbl = "MY PROXY" if use_user_proxy else ("GLOBAL" if global_proxies else "DIRECT")

        target_pwd_val = self.db.get_target_password()
        auto_2fa_val = self.db.get_auto_2fa()
        req_pw_change = bool(bcfg.get("require_pw_change", True))
        acc_series_filter = str(bcfg.get("accept_series", "all"))
        rates_map = self.db.get_series_rates()
        curr = self.db.get_report_config().get("currency", "TK")

        if mandatory and not active_proxies:
            self.api.send_message(
                chat_id,
                "<b>PROXY REQUIRED</b>\n━━━━━━━━━━━━━━\n<b>No active proxy found. Add your own in MY PROXY (/proxy) or contact Admin.</b>",
            )
            return

        with self._lock:
            existing = self.active_jobs.get(chat_id)
            if existing and existing["controller"].running:
                self.api.send_message(
                    chat_id,
                    "<b>JOB ALREADY RUNNING</b>",
                    reply_markup=active_job_keyboard(),
                )
                return

            settings = self._get_settings(chat_id)
            headless = settings["headless"] if headless_override is None else headless_override
            auto_close = settings["auto_close"]
            auto_screenshot = settings["auto_screenshot"]

            ctrl = LoginSessionController()
            status_msg = self.api.send_message(
                chat_id,
                f"<b>RUNNING ({len(accounts)})</b>\n━━━━━━━━━━━━━━\n<b>Mode:</b> <code>{'HEADLESS' if headless else 'VISIBLE'}</code> | <b>Proxy:</b> <code>{proxy_source_lbl} ({len(active_proxies)})</code> | <b>2FA:</b> <code>{'ON' if auto_2fa_val else 'OFF'}</code>",
                reply_markup=active_job_keyboard(),
            )
            job_info = {
                "controller": ctrl,
                "status_msg_id": status_msg.get("message_id"),
                "last_status": "Starting...",
                "accounts": accounts,
            }
            self.active_jobs[chat_id] = job_info

        def resolve_proxy(uid: str) -> Optional[Dict[str, str]]:
            if use_user_proxy:
                entry = self.db.next_user_proxy_entry(user_id)
                if entry:
                    return build_proxy_for_account(entry, uid, auto_country=active_auto_country)
            entry = self.db.next_proxy_entry()
            if not entry:
                return None
            return build_proxy_for_account(entry, uid, auto_country=global_auto_country)

        _last_edit_ts = [0.0]
        _edit_lock = threading.Lock()

        def on_status(msg: str) -> None:
            job_info["last_status"] = msg
            msg_id = job_info.get("status_msg_id")
            if not msg_id:
                return
            now_m = time.monotonic()
            is_priority = any(k in msg for k in ("Holding proxy", "Confirming OTP", "Login Success", "Password changed", "REJECTED", "Completed"))
            with _edit_lock:
                if not is_priority and (now_m - _last_edit_ts[0] < 0.85):
                    return
                _last_edit_ts[0] = now_m
            try:
                self.api.edit_message_text(
                    chat_id,
                    msg_id,
                    f"<b>RUNNING</b>\n━━━━━━━━━━━━━━\n<code>{html.escape(msg)}</code>",
                    reply_markup=active_job_keyboard(),
                )
            except Exception:
                pass

        def on_login_result(acc: Dict[str, str], success: bool, detail: str, proxy_label: str) -> None:
            uid_raw = acc.get("uid", "")
            self.db.record_login(user_id=user_id, account_uid=uid_raw, success=success, detail=detail, proxy_label=proxy_label)
            uid = html.escape(uid_raw)
            if success:
                saved_pw = acc.get("pw") or target_pwd_val or ""
                pw_updated = bool(acc.get("pw_changed"))
                saved_secret = str(acc.get("secret_key") or "").strip()
                saved_cookies = acc.get("cookies", "")
                country_code = acc.get("country") or detect_country_from_uid(uid_raw).upper() or "AUTO"
                fb_uid_val = acc.get("fb_uid") or extract_fb_uid(uid_raw, saved_cookies)
                uid_series_val = acc.get("uid_series") or classify_uid_series(uid_raw, saved_cookies, fb_uid_val)
                saved_rec = self.db.add_saved_account({
                    "uid": uid_raw,
                    "fb_uid": fb_uid_val,
                    "uid_series": uid_series_val,
                    "pw": saved_pw,
                    "pw_changed": pw_updated,
                    "cookies": saved_cookies,
                    "secret_key": saved_secret,
                    "2fa_enabled": bool(saved_secret or acc.get("2fa_enabled")),
                    "country": country_code,
                    "proxy": proxy_label,
                    "time": time.strftime("%Y-%m-%d %H:%M:%S"),
                    "user_id": user_id,
                    "chat_id": chat_id,
                })
                delay_h = int(saved_rec.get("report_hours", 12))
                series_lbl = f"{uid_series_val.upper()} SERIES" if uid_series_val in ("1000", "615") else "OTHER"
                est_rate = rates_map.get(uid_series_val, rates_map["other"])
                twofa_status = f"ON ({html.escape(saved_secret)})" if saved_secret else "OFF"
                self.api.send_message(
                    chat_id,
                    "<b>Login Success &amp; Saved</b>\n"
                    "━━━━━━━━━━━━━━\n"
                    f"<b>Account:</b> <code>{uid}</code> | <b>Series:</b> <code>{series_lbl}</code> (<code>{est_rate:.2f} {html.escape(curr)}</code>)\n"
                    f"<b>Proxy:</b> <code>{html.escape(proxy_label)}</code>\n"
                    f"<b>Password Updated:</b> <code>{'Yes' if pw_updated else 'Original'}</code> | <b>2FA:</b> <code>{twofa_status}</code>\n"
                    f"<b>Report Cycle:</b> <code>{delay_h}H PENDING</code>",
                )
            else:
                hdr = "ID REJECTED" if "rejected" in detail.lower() else "LOGIN FAILED"
                self.api.send_message(
                    chat_id,
                    f"<b>{hdr}</b>\n━━━━━━━━━━━━━━\n<b>Account:</b> <code>{uid}</code>\n<b>Reason:</b> <code>{html.escape(detail)}</code>",
                )

        def on_screenshot(png_bytes: bytes, caption: str) -> None:
            if not auto_screenshot:
                return
            try:
                self.api.send_photo(chat_id, png_bytes, caption=caption)
            except Exception:
                pass

        def runner() -> None:
            try:
                run_facebook_login_batch(
                    accounts=accounts,
                    on_status=on_status,
                    on_screenshot=on_screenshot if auto_screenshot else None,
                    on_login_result=on_login_result,
                    controller=ctrl,
                    headless=headless,
                    auto_close_after_submit=auto_close,
                    proxy_resolver=resolve_proxy if active_proxies else None,
                    proxy_mandatory=mandatory,
                    proxy_warmup_seconds=warmup_secs,
                    target_password=target_pwd_val,
                    enable_2fa=auto_2fa_val,
                    require_pw_change=req_pw_change,
                    accept_series=acc_series_filter,
                    proxy_pool_size=len(active_proxies),
                )
            finally:
                final_text = (
                    f"<b>COMPLETED ({ctrl.current_index}/{ctrl.total})</b>\n"
                    f"━━━━━━━━━━━━━━\n"
                    f"<code>{html.escape(job_info.get('last_status', 'Done'))}</code>"
                )
                msg_id = job_info.get("status_msg_id")
                if msg_id:
                    try:
                        self.api.edit_message_text(chat_id, msg_id, final_text)
                    except Exception:
                        self.api.send_message(chat_id, final_text)

        threading.Thread(target=runner, daemon=True).start()

    def _handle_credential_text(self, chat_id: int, user_id: int, raw_text: str, auto_run: bool = False) -> None:
        accounts, errors = process_via_batch(raw_text)
        if not accounts:
            err_lines = "\n".join(f"<b>•</b> <code>{html.escape(e)}</code>" for e in errors[:5])
            self.api.send_message(
                chat_id,
                f"<b>INVALID FORMAT</b>\n━━━━━━━━━━━━━━\n{err_lines}",
            )
            return

        self.pending_accounts[chat_id] = accounts
        summary = format_parsed_summary(accounts, errors)
        has_2fa = any(a.get("secret_key") or a.get("otp") for a in accounts)

        if auto_run:
            self.api.send_message(chat_id, summary)
            self._start_login_job(chat_id, user_id, accounts)
        else:
            self.api.send_message(
                chat_id,
                summary,
                reply_markup=parsed_actions_keyboard(has_2fa=has_2fa, count=len(accounts)),
            )

    def _handle_message(self, msg: Dict[str, Any]) -> None:
        chat_id = msg["chat"]["id"]
        from_user = msg.get("from", {})
        user_id = from_user.get("id")
        if from_user:
            self.db.register_user(from_user)

        if not self._check_user_access(chat_id, user_id):
            return

        bcfg = self.db.get_bot_config()
        auto_login_flag = bool(bcfg.get("auto_login_enabled", True))

        if "document" in msg:
            doc = msg["document"]
            if doc.get("file_size", 0) > 2 * 1024 * 1024:
                self.api.send_message(chat_id, "<b>FILE TOO LARGE (MAX 2MB)</b>")
                return
            try:
                content = self.api.download_file_text(doc["file_id"])
            except Exception as e:
                self.api.send_message(chat_id, f"<b>FILE ERROR:</b> <code>{html.escape(str(e))}</code>")
                return

            mode = self.user_modes.pop(chat_id, "parse")
            if mode == "admin_set_proxy":
                if not self._is_admin(user_id):
                    return
                entries, errs = parse_proxy_entries(content)
                if not entries:
                    self.api.send_message(chat_id, f"<b>INVALID PROXY FILE</b>\n<code>{html.escape('; '.join(errs[:3]))}</code>")
                    return
                self.db.set_proxies(entries)
                self.api.send_message(chat_id, f"<b>PROXY SAVED ({len(entries)})</b>")
                self._send_admin_proxy(chat_id)
                return

            if mode == "user_set_proxy":
                entries, errs = parse_proxy_entries(content)
                if not entries:
                    self.api.send_message(chat_id, f"<b>INVALID PROXY FILE</b>\n<code>{html.escape('; '.join(errs[:3]))}</code>")
                    return
                uid_int = int(user_id or chat_id)
                self.db.set_user_proxies(uid_int, entries)
                self.api.send_message(chat_id, f"<b>MY PROXY SAVED ({len(entries)})</b>")
                self._send_user_proxy(chat_id, uid_int)
                return

            if mode in ("admin_verify_good", "admin_reject_bad"):
                if not self._is_admin(user_id):
                    return
                self._process_admin_report_input(
                    chat_id,
                    int(user_id or chat_id),
                    content,
                    is_reject=(mode == "admin_reject_bad"),
                )
                return

            self._handle_credential_text(chat_id, int(user_id or chat_id), content, auto_run=auto_login_flag)
            return

        text = (msg.get("text") or "").strip()
        if not text:
            return

        cmd = text.split()[0].lower() if text.startswith("/") else ""
        norm = _normalize_ui_text(text)

        if cmd in ("/start", "/menu"):
            self.user_modes.pop(chat_id, None)
            self._send_welcome(chat_id, user_id=user_id)
            return

        if cmd == "/help" or norm == "FORMATS":
            self.user_modes.pop(chat_id, None)
            self._send_help(chat_id, user_id=user_id)
            return

        if cmd == "/settings" or norm == "SETTINGS":
            self.user_modes.pop(chat_id, None)
            self._send_settings(chat_id)
            return

        if cmd in ("/proxy", "/myproxy") or norm == "MY PROXY":
            self.user_modes.pop(chat_id, None)
            self._send_user_proxy(chat_id, user_id)
            return

        if cmd == "/wallet" or norm == "WALLET":
            self.user_modes.pop(chat_id, None)
            self._send_user_wallet(chat_id, user_id)
            return

        if cmd in ("/profile", "/details") or norm == "MY DETAILS":
            self.user_modes.pop(chat_id, None)
            self._send_user_details(chat_id, user_id)
            return

        if cmd == "/reports" or norm == "MY REPORTS":
            self.user_modes.pop(chat_id, None)
            self._send_user_reports(chat_id, user_id)
            return

        if cmd == "/admin" or norm == "ADMIN PANEL":
            self.user_modes.pop(chat_id, None)
            if not self._is_admin(user_id):
                self.api.send_message(chat_id, "<b>ADMIN ONLY</b>")
                return
            self._send_admin_panel(chat_id, user_id=user_id)
            return

        if cmd == "/status" or norm == "STATUS":
            job = self.active_jobs.get(chat_id)
            if not job or not job["controller"].running:
                self.api.send_message(
                    chat_id,
                    "<b>NO ACTIVE JOB</b>",
                    reply_markup=idle_status_keyboard(),
                )
            else:
                ctrl = job["controller"]
                self.api.send_message(
                    chat_id,
                    f"<b>ACTIVE JOB ({ctrl.current_index}/{ctrl.total})</b>\n"
                    f"━━━━━━━━━━━━━━\n"
                    f"<b>Account:</b> <code>{html.escape(ctrl.current_uid)}</code>\n"
                    f"<b>Status:</b> <code>{html.escape(job.get('last_status', ''))}</code>",
                    reply_markup=active_job_keyboard(),
                )
            return

        if cmd == "/logs":
            self._send_debug_logs(chat_id)
            return

        if cmd == "/sendotp":
            parts = text.split(maxsplit=1)
            job = self.active_jobs.get(chat_id)
            if not job or not job["controller"].running:
                self.api.send_message(chat_id, "<b>NO ACTIVE JOB</b>")
                return
            if len(parts) < 2:
                self.user_modes[chat_id] = "send_otp_live"
                self.api.send_message(chat_id, "<b>SEND OTP CODE:</b>")
                return
            ok, msg_out = job["controller"].send_otp_now(parts[1].strip())
            self.api.send_message(chat_id, f"<b>{'SUCCESS' if ok else 'FAILED'}:</b> <code>{html.escape(msg_out)}</code>")
            return

        if cmd == "/stop":
            job = self.active_jobs.get(chat_id)
            if job and job["controller"].running:
                job["controller"].stop()
                self.api.send_message(chat_id, "<b>STOPPED</b>")
            else:
                self.api.send_message(chat_id, "<b>NO ACTIVE JOB</b>")
            return

        if cmd == "/next":
            job = self.active_jobs.get(chat_id)
            if job and job["controller"].running:
                job["controller"].skip_to_next()
                self.api.send_message(chat_id, "<b>NEXT ACCOUNT</b>")
            else:
                self.api.send_message(chat_id, "<b>NO ACTIVE JOB</b>")
            return

        if cmd == "/screenshot":
            job = self.active_jobs.get(chat_id)
            if job and job["controller"].running:
                png = job["controller"].capture_screenshot()
                if png:
                    self.api.send_photo(chat_id, png, caption=job["controller"].current_uid)
                else:
                    self.api.send_message(chat_id, "<b>SCREENSHOT FAILED</b>")
            else:
                self.api.send_message(chat_id, "<b>NO ACTIVE JOB</b>")
            return

        if cmd == "/login" or norm == "FB OTP SEL":
            self.user_modes[chat_id] = "login"
            self.api.send_message(
                chat_id,
                "<b>FB OTP SEL</b>\n"
                "━━━━━━━━━━━━━━\n"
                "<b>Send Account Info:</b>\n"
                "<code>UID|Password|2FA</code>\n"
                "<code>number|otp</code>",
            )
            return

        if cmd == "/otp" or norm == "GEN 2FA":
            self.user_modes[chat_id] = "2fa"
            self.api.send_message(
                chat_id,
                "<b>GEN 2FA</b>\n"
                "━━━━━━━━━━━━━━\n"
                "<b>Send 2FA Secret Key:</b>",
            )
            return

        mode = self.user_modes.pop(chat_id, None)
        if mode == "admin_set_proxy":
            if not self._is_admin(user_id):
                return
            entries, errs = parse_proxy_entries(text)
            if not entries:
                self.api.send_message(
                    chat_id,
                    f"<b>INVALID PROXY</b>\n━━━━━━━━━━━━━━\n<code>{html.escape('; '.join(errs[:3]))}</code>",
                )
                return
            self.db.set_proxies(entries)
            self.api.send_message(chat_id, f"<b>PROXY SAVED ({len(entries)})</b>")
            self._send_admin_proxy(chat_id)
            return

        if mode == "user_set_proxy":
            entries, errs = parse_proxy_entries(text)
            if not entries:
                self.api.send_message(
                    chat_id,
                    f"<b>INVALID PROXY</b>\n━━━━━━━━━━━━━━\n<code>{html.escape('; '.join(errs[:3]))}</code>",
                )
                return
            uid_int = int(user_id or chat_id)
            self.db.set_user_proxies(uid_int, entries)
            self.api.send_message(chat_id, f"<b>MY PROXY SAVED ({len(entries)})</b>")
            self._send_user_proxy(chat_id, uid_int)
            return

        if mode == "admin_set_target_pwd":
            if not self._is_admin(user_id):
                return
            new_pwd = text.strip()
            if len(new_pwd) < 6:
                self.api.send_message(chat_id, "<b>PASSWORD MUST BE AT LEAST 6 CHARACTERS</b>")
                return
            self.db.set_target_password(new_pwd)
            self.api.send_message(chat_id, f"<b>TARGET PASSWORD UPDATED:</b> <code>{html.escape(new_pwd)}</code>")
            self._send_admin_saved_accounts(chat_id)
            return

        if mode in ("admin_verify_good", "admin_reject_bad"):
            if not self._is_admin(user_id):
                return
            self._process_admin_report_input(
                chat_id,
                int(user_id or chat_id),
                text,
                is_reject=(mode == "admin_reject_bad"),
            )
            return

        if mode in ("admin_set_rate_1000", "admin_set_rate_615", "admin_set_rate_other", "admin_set_report_rate"):
            if not self._is_admin(user_id):
                return
            try:
                rate = round(float(text.strip()), 2)
                if rate < 0:
                    raise ValueError("Negative rate")
            except Exception:
                self.api.send_message(chat_id, "<b>INVALID AMOUNT. Send a number like 2 or 3.5</b>")
                return
            series_key_map = {
                "admin_set_rate_1000": "1000",
                "admin_set_rate_615": "615",
                "admin_set_rate_other": "other",
                "admin_set_report_rate": "all",
            }
            sk = series_key_map[mode]
            self.db.set_series_rate(sk, rate)
            curr = self.db.get_report_config().get("currency", "TK")
            lbl = "ALL SERIES" if sk == "all" else f"{sk.upper()} SERIES"
            self.api.send_message(
                chat_id,
                f"<b>{lbl} RATE UPDATED:</b> <code>{rate:.2f} {html.escape(curr)}</code>",
            )
            self._send_admin_series_rates(chat_id)
            return

        if mode == "admin_set_force_channel":
            if not self._is_admin(user_id):
                return
            val = text.strip()
            if val.upper() in ("OFF", "NONE", "CLEAR", "0"):
                val = ""
            self.db.update_bot_config("force_join_channel", val)
            self.api.send_message(
                chat_id,
                f"<b>FORCE JOIN CHANNEL:</b> <code>{html.escape(val or 'OFF')}</code>",
            )
            self._send_admin_bot_control(chat_id)
            return

        if mode == "admin_set_support_user":
            if not self._is_admin(user_id):
                return
            val = text.strip()
            if val.upper() in ("OFF", "NONE", "CLEAR", "0"):
                val = ""
            elif not val.startswith("@") and not val.startswith("http"):
                val = "@" + val
            self.db.update_bot_config("support_username", val)
            self.api.send_message(
                chat_id,
                f"<b>SUPPORT CONTACT UPDATED:</b> <code>{html.escape(val or 'OFF')}</code>",
            )
            self._send_admin_bot_control(chat_id)
            return

        if mode == "admin_set_min_withdraw":
            if not self._is_admin(user_id):
                return
            try:
                min_amt = round(float(text.strip()), 2)
                if min_amt < 1:
                    raise ValueError("Minimum must be >= 1")
            except Exception:
                self.api.send_message(chat_id, "<b>INVALID MINIMUM AMOUNT (must be &gt;= 1)</b>")
                return
            self.db.update_withdraw_config("min_amount", min_amt)
            self.api.send_message(chat_id, f"<b>MIN WITHDRAW UPDATED:</b> <code>{min_amt:.2f}</code>")
            self._send_admin_withdraws(chat_id)
            return

        if mode == "admin_add_subadmin":
            if not self._is_main_admin(user_id):
                self.api.send_message(chat_id, "<b>MAIN ADMIN ONLY</b>")
                return
            raw_id = text.strip()
            if not raw_id.lstrip("-").isdigit():
                self.api.send_message(chat_id, "<b>INVALID TELEGRAM USER ID</b>")
                return
            sid = int(raw_id)
            if sid in self.admin_ids:
                self.api.send_message(chat_id, "<b>USER IS ALREADY MAIN ADMIN</b>")
                return
            added = self.db.add_sub_admin(sid)
            if added:
                self.api.send_message(chat_id, f"<b>SUB ADMIN ADDED:</b> <code>{sid}</code>")
                try:
                    self.api.send_message(
                        sid,
                        "<b>SUB ADMIN ACCESS GRANTED</b>\n━━━━━━━━━━━━━━\n<b>Press /start to open Admin Panel.</b>",
                    )
                except Exception:
                    pass
            else:
                self.api.send_message(chat_id, f"<b>ALREADY SUB ADMIN:</b> <code>{sid}</code>")
            self._send_admin_subadmins(chat_id)
            return

        if mode and mode.startswith("withdraw_account:"):
            method = mode.split(":", 1)[1]
            acc_str = text.strip()
            if not acc_str or len(acc_str) < 3:
                self.api.send_message(chat_id, "<b>INVALID ACCOUNT NUMBER / ID</b>")
                return
            uid = int(user_id or chat_id)
            u = self.db.get_user(str(uid)) or {}
            bal = float(u.get("balance", 0.0))
            wcfg = self.db.get_withdraw_config()
            min_amt = float(wcfg.get("min_amount", 10.0))
            curr = self.db.get_report_config().get("currency", "TK")
            self.user_modes[chat_id] = f"withdraw_amount:{method}:{acc_str}"
            self.api.send_message(
                chat_id,
                f"<b>WITHDRAW {html.escape(method.upper())}</b>\n"
                "━━━━━━━━━━━━━━\n"
                f"<b>Account:</b> <code>{html.escape(acc_str)}</code>\n"
                f"<b>Available:</b> <code>{bal:.2f} {html.escape(curr)}</code> | <b>Min:</b> <code>{min_amt:.0f} {html.escape(curr)}</code>\n"
                "<b>Enter amount (or send ALL):</b>",
            )
            return

        if mode and mode.startswith("withdraw_amount:"):
            parts = mode.split(":", 2)
            if len(parts) < 3:
                return
            method, target_acc = parts[1], parts[2]
            uid = int(user_id or chat_id)
            u = self.db.get_user(str(uid)) or {}
            raw_amt = text.strip().upper()
            try:
                amount = float(u.get("balance", 0.0)) if raw_amt == "ALL" else float(text.strip())
            except Exception:
                self.api.send_message(chat_id, "<b>INVALID AMOUNT. Send a numeric value or ALL.</b>")
                return
            uname = from_user.get("username") or from_user.get("first_name") or str(uid)
            ok, msg_out, req = self.db.create_withdraw_request(uid, chat_id, uname, method, target_acc, amount)
            if not ok or not req:
                self.api.send_message(chat_id, f"<b>WITHDRAW FAILED</b>\n━━━━━━━━━━━━━━\n<b>{html.escape(msg_out)}</b>")
                return
            curr = self.db.get_report_config().get("currency", "TK")
            self.api.send_message(
                chat_id,
                "<b>WITHDRAW SUBMITTED</b>\n"
                "━━━━━━━━━━━━━━\n"
                f"<b>ID:</b> <code>{html.escape(req['id'])}</code>\n"
                f"<b>Method:</b> <code>{html.escape(method.upper())}</code>\n"
                f"<b>Account:</b> <code>{html.escape(target_acc)}</code>\n"
                f"<b>Amount:</b> <code>{req['amount']:.2f} {html.escape(curr)}</code>",
            )
            staff_kb = {
                "inline_keyboard": [
                    [
                        {"text": _to_bold_ui(f"PAY {req['id']}"), "callback_data": f"adm_wd_pay:{req['id']}"},
                        {"text": _to_bold_ui(f"REJECT {req['id']}"), "callback_data": f"adm_wd_rej:{req['id']}"},
                    ]
                ]
            }
            staff_txt = (
                "<b>NEW WITHDRAW REQUEST</b>\n"
                "━━━━━━━━━━━━━━\n"
                f"<b>ID:</b> <code>{html.escape(req['id'])}</code> | <b>User:</b> <code>{uid}</code> (<b>@{html.escape(str(uname))}</b>)\n"
                f"<b>Method:</b> <code>{html.escape(method.upper())}</code> | <b>Account:</b> <code>{html.escape(target_acc)}</code>\n"
                f"<b>Amount:</b> <code>{req['amount']:.2f} {html.escape(curr)}</code>"
            )
            for sid in self._staff_ids():
                try:
                    self.api.send_message(sid, staff_txt, reply_markup=staff_kb)
                except Exception:
                    pass
            return

        if mode and (mode.startswith("admin_add_bal:") or mode.startswith("admin_sub_bal:")):
            if not self._is_admin(user_id):
                return
            is_add = mode.startswith("admin_add_bal:")
            target_uid = mode.split(":", 1)[1]
            try:
                amt = round(float(text.strip()), 2)
                if amt <= 0:
                    raise ValueError("Must be > 0")
            except Exception:
                self.api.send_message(chat_id, "<b>INVALID AMOUNT (must be &gt; 0)</b>")
                return
            delta = amt if is_add else -amt
            ok, new_bal = self.db.adjust_user_balance(target_uid, delta)
            if not ok:
                self.api.send_message(chat_id, "<b>USER NOT FOUND</b>")
                return
            curr = self.db.get_report_config().get("currency", "TK")
            op_lbl = f"+{amt:.2f}" if is_add else f"-{amt:.2f}"
            self.api.send_message(
                chat_id,
                f"<b>BALANCE UPDATED ({html.escape(target_uid)})</b>\n"
                "━━━━━━━━━━━━━━\n"
                f"<b>Change:</b> <code>{op_lbl} {html.escape(curr)}</code> | <b>New Balance:</b> <code>{new_bal:.2f} {html.escape(curr)}</code>",
            )
            if target_uid.lstrip("-").isdigit():
                try:
                    self.api.send_message(
                        int(target_uid),
                        f"<b>WALLET UPDATED BY ADMIN</b>\n"
                        "━━━━━━━━━━━━━━\n"
                        f"<b>Adjustment:</b> <code>{op_lbl} {html.escape(curr)}</code>\n"
                        f"<b>New Balance:</b> <code>{new_bal:.2f} {html.escape(curr)}</code>",
                    )
                except Exception:
                    pass
            self._send_admin_user_detail(chat_id, target_uid)
            return

        if mode == "admin_broadcast":
            if not self._is_admin(user_id):
                return
            sent_cnt = 0
            for u in self.db.list_users():
                try:
                    self.api.send_message(int(u["id"]), f"<b>NOTICE</b>\n━━━━━━━━━━━━━━\n<b>{html.escape(text)}</b>")
                    sent_cnt += 1
                except Exception:
                    pass
            self.api.send_message(chat_id, f"<b>BROADCAST SENT ({sent_cnt})</b>")
            return

        if mode == "send_otp_live":
            job = self.active_jobs.get(chat_id)
            if not job or not job["controller"].running:
                self.api.send_message(chat_id, "<b>NO ACTIVE JOB</b>")
                return
            ok, msg_out = job["controller"].send_otp_now(text.strip())
            self.api.send_message(chat_id, f"<b>{'SUCCESS' if ok else 'FAILED'}:</b> <code>{html.escape(msg_out)}</code>")
            return

        if mode == "2fa":
            keys = [ln.strip() for ln in text.splitlines() if ln.strip()]
            self._generate_2fa_response(chat_id, keys)
            return

        if mode in ("login", "number_otp"):
            self._handle_credential_text(chat_id, int(user_id or chat_id), text, auto_run=auto_login_flag)
            return

        self._handle_credential_text(chat_id, int(user_id or chat_id), text, auto_run=auto_login_flag)

    def _handle_callback(self, cq: Dict[str, Any]) -> None:
        cq_id = cq["id"]
        user_id = cq.get("from", {}).get("id")
        msg = cq.get("message", {})
        chat_id = msg.get("chat", {}).get("id")
        msg_id = msg.get("message_id")
        data = cq.get("data", "")

        if not chat_id:
            self.api.answer_callback_query(cq_id, "Unauthorized", show_alert=True)
            return

        if data == "usr_check_join":
            if not self._check_user_access(chat_id, user_id, cq_id=cq_id):
                return
            self.api.answer_callback_query(cq_id, "Verified")
            self._send_welcome(chat_id, user_id=user_id)
            return

        if not self._check_user_access(chat_id, user_id, cq_id=cq_id):
            return

        if data == "close_msg":
            self.api.answer_callback_query(cq_id)
            try:
                self.api.edit_message_text(chat_id, msg_id, "<b>CLOSED</b>")
            except Exception:
                pass
            return

        if data == "clear_pending":
            self.pending_accounts.pop(chat_id, None)
            self.api.answer_callback_query(cq_id, "Cleared")
            try:
                self.api.edit_message_text(chat_id, msg_id, "<b>CLEARED</b>")
            except Exception:
                pass
            return

        if data in ("run_parsed", "run_headless"):
            accounts = self.pending_accounts.get(chat_id)
            if not accounts:
                self.api.answer_callback_query(cq_id, "No pending accounts.", show_alert=True)
                return
            self.api.answer_callback_query(cq_id, "Starting...")
            self._start_login_job(
                chat_id, int(user_id or chat_id), accounts, headless_override=True if data == "run_headless" else None
            )
            return

        if data == "gen_parsed_2fa":
            accounts = self.pending_accounts.get(chat_id) or []
            tokens = [a.get("secret_key") or a.get("otp") for a in accounts if a.get("secret_key") or a.get("otp")]
            if not tokens:
                self.api.answer_callback_query(cq_id, "No 2FA/OTP keys found", show_alert=True)
                return
            self.api.answer_callback_query(cq_id, "Generated")
            self._generate_2fa_response(chat_id, tokens)
            return

        if data == "refresh_2fa":
            keys = self.last_2fa_keys.get(chat_id)
            if not keys:
                self.api.answer_callback_query(cq_id, "Send 2FA keys first", show_alert=True)
                return
            self.api.answer_callback_query(cq_id, "Refreshed")
            self._generate_2fa_response(chat_id, keys, edit_msg_id=msg_id)
            return

        if data in ("set_toggle_headless", "set_toggle_autoclose", "set_toggle_screenshot"):
            s = self._get_settings(chat_id)
            if data == "set_toggle_headless":
                self.db.update_setting(chat_id, "headless", not s["headless"])
            elif data == "set_toggle_autoclose":
                self.db.update_setting(chat_id, "auto_close", not s["auto_close"])
            elif data == "set_toggle_screenshot":
                self.db.update_setting(chat_id, "auto_screenshot", not s["auto_screenshot"])
            self.api.answer_callback_query(cq_id, "Updated")
            self._send_settings(chat_id, edit_msg_id=msg_id)
            return

        if data == "view_logs":
            self.api.answer_callback_query(cq_id)
            self._send_debug_logs(chat_id)
            return

        if data == "clear_logs":
            try:
                Path("selenium_debug.log").unlink(missing_ok=True)
                self.api.answer_callback_query(cq_id, "Cleared")
                self.api.send_message(chat_id, "<b>DEBUG LOG CLEARED</b>")
            except Exception as e:
                self.api.answer_callback_query(cq_id, str(e), show_alert=True)
            return

        # User Wallet, Proxy, Details & Withdraw Callbacks
        if data == "usr_proxy":
            self.api.answer_callback_query(cq_id)
            self._send_user_proxy(chat_id, user_id, edit_msg_id=msg_id)
            return

        if data == "usr_proxy_set":
            self.user_modes[chat_id] = "user_set_proxy"
            self.api.answer_callback_query(cq_id, "Send your proxy list")
            self.api.send_message(
                chat_id,
                "<b>SET MY PROXY</b>\n━━━━━━━━━━━━━━\n"
                "<code>host:port:user:pass</code>\n"
                "<code>user:pass:host:port</code>\n"
                "<code>http://user:pass@host:port</code>\n"
                "<b>Send proxies as text or .txt file:</b>",
            )
            return

        if data == "usr_proxy_clear":
            uid_int = int(user_id or chat_id)
            self.db.clear_user_proxies(uid_int)
            self.api.answer_callback_query(cq_id, "My proxies cleared")
            self._send_user_proxy(chat_id, uid_int, edit_msg_id=msg_id)
            return

        if data == "usr_proxy_toggle":
            uid_int = int(user_id or chat_id)
            ucfg = self.db.get_user_proxy_config(uid_int)
            self.db.update_user_proxy_flag(uid_int, "enabled", not ucfg.get("enabled", True))
            self.api.answer_callback_query(cq_id, "Updated")
            self._send_user_proxy(chat_id, uid_int, edit_msg_id=msg_id)
            return

        if data == "usr_proxy_country":
            uid_int = int(user_id or chat_id)
            ucfg = self.db.get_user_proxy_config(uid_int)
            self.db.update_user_proxy_flag(uid_int, "auto_country", not ucfg.get("auto_country", True))
            self.api.answer_callback_query(cq_id, "Updated")
            self._send_user_proxy(chat_id, uid_int, edit_msg_id=msg_id)
            return

        if data == "usr_proxy_test":
            uid_int = int(user_id or chat_id)
            ucfg = self.db.get_user_proxy_config(uid_int)
            u_proxies = ucfg.get("proxies") or []
            if not u_proxies:
                self.api.answer_callback_query(cq_id, "No custom proxy set", show_alert=True)
                return
            self.api.answer_callback_query(cq_id, f"Testing {len(u_proxies)} proxy...")

            def _u_probe_one(item: Tuple[int, Dict[str, str]]) -> Tuple[int, Dict[str, str], bool, Dict[str, str]]:
                p_idx, entry = item
                ok, geo = verify_proxy_geo(entry, timeout=8)
                return p_idx, entry, ok, geo

            with concurrent.futures.ThreadPoolExecutor(max_workers=min(12, len(u_proxies))) as pool:
                u_results = list(pool.map(_u_probe_one, enumerate(u_proxies, start=1)))

            live_cnt = sum(1 for _, _, ok, _ in u_results if ok)
            dead_cnt = len(u_results) - live_cnt
            lines = [f"<b>MY PROXY TEST: {live_cnt}/{len(u_results)} LIVE</b>\n━━━━━━━━━━━━━━"]
            for p_idx, entry, ok, geo in u_results[:20]:
                hp = f"{entry.get('host', '')}:{entry.get('port', '')}"
                if ok:
                    cc_lbl = (geo.get("country") or "AUTO").upper()
                    ip_lbl = geo.get("ip") or "OK"
                    lines.append(f"<b>[{p_idx}] OK</b> <code>{html.escape(hp)}</code> | <code>{html.escape(cc_lbl)} | {html.escape(ip_lbl)}</code>")
                else:
                    err_short = str(geo.get("raw") or "Failed")
                    if "407" in err_short:
                        err_lbl = "407 Auth Failed"
                    elif "401" in err_short:
                        err_lbl = "401 Unauthorized"
                    else:
                        err_lbl = err_short[:45]
                    lines.append(f"<b>[{p_idx}] FAIL</b> <code>{html.escape(hp)}</code> | <code>{html.escape(err_lbl)}</code>")
            if len(u_results) > 20:
                lines.append(f"<b>+{len(u_results) - 20} more</b>")
            kb_rows = []
            if dead_cnt > 0:
                kb_rows.append([{"text": _btn("🧹", f"REMOVE DEAD ({dead_cnt})"), "callback_data": "usr_proxy_prune"}])
            kb_rows.append([{"text": _btn("🔙", "BACK"), "callback_data": "usr_proxy"}])
            self.api.send_message(chat_id, "\n".join(lines), reply_markup={"inline_keyboard": kb_rows})
            return

        if data == "usr_proxy_prune":
            uid_int = int(user_id or chat_id)
            ucfg = self.db.get_user_proxy_config(uid_int)
            u_proxies = ucfg.get("proxies") or []
            if not u_proxies:
                self.api.answer_callback_query(cq_id, "No custom proxy set", show_alert=True)
                return
            self.api.answer_callback_query(cq_id, f"Cleaning dead proxies ({len(u_proxies)})...")

            def _u_is_alive(entry: Dict[str, str]) -> bool:
                ok, _ = verify_proxy_geo(entry, timeout=8)
                return ok

            with concurrent.futures.ThreadPoolExecutor(max_workers=min(12, len(u_proxies))) as pool:
                statuses = list(pool.map(_u_is_alive, u_proxies))
            alive = [p for p, ok in zip(u_proxies, statuses) if ok]
            removed = len(u_proxies) - len(alive)
            self.db.set_user_proxies(uid_int, alive)
            self.api.send_message(
                chat_id,
                f"<b>MY DEAD PROXIES REMOVED</b>\n━━━━━━━━━━━━━━\n<b>Removed:</b> <code>{removed}</code> | <b>Active Kept:</b> <code>{len(alive)}</code>",
            )
            self._send_user_proxy(chat_id, uid_int)
            return

        if data == "usr_details":
            self.api.answer_callback_query(cq_id)
            self._send_user_details(chat_id, user_id, edit_msg_id=msg_id)
            return

        if data == "usr_withdraw":
            wcfg = self.db.get_withdraw_config()
            if not wcfg.get("enabled", True) or not any(wcfg.get(m, False) for m in ("bkash", "nagad", "binance")):
                self.api.answer_callback_query(cq_id, "Withdraw is currently OFF", show_alert=True)
                return
            uid = int(user_id or chat_id)
            u = self.db.get_user(str(uid)) or {}
            bal = float(u.get("balance", 0.0))
            min_amt = float(wcfg.get("min_amount", 10.0))
            curr = self.db.get_report_config().get("currency", "TK")
            if bal < min_amt:
                self.api.answer_callback_query(cq_id, f"Minimum {min_amt:.0f} {curr} required", show_alert=True)
                return
            self.api.answer_callback_query(cq_id)
            self.api.send_message(
                chat_id,
                f"<b>SELECT WITHDRAW METHOD</b>\n━━━━━━━━━━━━━━\n<b>Balance:</b> <code>{bal:.2f} {html.escape(curr)}</code>",
                reply_markup=withdraw_method_keyboard(wcfg),
            )
            return

        if data.startswith("wd_method:"):
            method = data.split(":", 1)[1].lower()
            wcfg = self.db.get_withdraw_config()
            if not wcfg.get("enabled", True) or not wcfg.get(method, False):
                self.api.answer_callback_query(cq_id, f"{method.upper()} is currently disabled", show_alert=True)
                return
            self.user_modes[chat_id] = f"withdraw_account:{method}"
            self.api.answer_callback_query(cq_id, f"{method.upper()} selected")
            prompt_lbl = "Binance Pay ID / UID / Email" if method == "binance" else f"{method.upper()} Personal Number"
            self.api.send_message(
                chat_id,
                f"<b>{html.escape(method.upper())} WITHDRAW</b>\n━━━━━━━━━━━━━━\n<b>Enter your {html.escape(prompt_lbl)}:</b>",
            )
            return

        # Admin Callbacks (Main Admin + Sub-Admin; Sub-Admin management restricted to Main Admin)
        if data.startswith("adm_"):
            if not self._is_admin(user_id):
                self.api.answer_callback_query(cq_id, "Admin Only", show_alert=True)
                return
            if data == "adm_home":
                self.api.answer_callback_query(cq_id)
                self._send_admin_panel(chat_id, user_id=user_id, edit_msg_id=msg_id)
                return
            if data == "adm_proxy":
                self.api.answer_callback_query(cq_id)
                self._send_admin_proxy(chat_id, edit_msg_id=msg_id)
                return
            if data == "adm_proxy_set":
                self.user_modes[chat_id] = "admin_set_proxy"
                self.api.answer_callback_query(cq_id, "Send proxy list")
                self.api.send_message(
                    chat_id,
                    "<b>SET PROXY</b>\n━━━━━━━━━━━━━━\n"
                    "<code>user:pass:host:port</code>\n"
                    "<code>http://user:pass@host:port</code>",
                )
                return
            if data == "adm_proxy_clear":
                self.db.clear_proxies()
                self.api.answer_callback_query(cq_id, "Proxies cleared")
                self._send_admin_proxy(chat_id, edit_msg_id=msg_id)
                return
            if data == "adm_proxy_mand":
                cfg = self.db.get_proxy_config()
                self.db.update_proxy_flag("mandatory", not cfg.get("mandatory", True))
                self.api.answer_callback_query(cq_id, "Updated")
                self._send_admin_proxy(chat_id, edit_msg_id=msg_id)
                return
            if data == "adm_proxy_country":
                cfg = self.db.get_proxy_config()
                self.db.update_proxy_flag("auto_country", not cfg.get("auto_country", True))
                self.api.answer_callback_query(cq_id, "Updated")
                self._send_admin_proxy(chat_id, edit_msg_id=msg_id)
                return
            if data == "adm_proxy_warmup":
                cfg = self.db.get_proxy_config()
                cur = int(cfg.get("warmup_seconds", 3))
                nxt = 3 if cur < 3 else (5 if cur == 3 else (7 if cur == 5 else (10 if cur == 7 else 3)))
                self.db.update_proxy_flag("warmup_seconds", nxt)
                self.api.answer_callback_query(cq_id, f"Warmup {nxt}s")
                self._send_admin_proxy(chat_id, edit_msg_id=msg_id)
                return
            if data == "adm_proxy_test":
                cfg = self.db.get_proxy_config()
                proxies = cfg.get("proxies") or []
                if not proxies:
                    self.api.answer_callback_query(cq_id, "No proxy set", show_alert=True)
                    return
                self.api.answer_callback_query(cq_id, f"Testing {len(proxies)} proxy...")

                def _probe_one(item: Tuple[int, Dict[str, str]]) -> Tuple[int, Dict[str, str], bool, Dict[str, str]]:
                    p_idx, entry = item
                    ok, geo = verify_proxy_geo(entry, timeout=8)
                    return p_idx, entry, ok, geo

                results: List[Tuple[int, Dict[str, str], bool, Dict[str, str]]] = []
                with concurrent.futures.ThreadPoolExecutor(max_workers=min(12, len(proxies))) as pool:
                    results = list(pool.map(_probe_one, enumerate(proxies, start=1)))

                live_cnt = sum(1 for _, _, ok, _ in results if ok)
                dead_cnt = len(results) - live_cnt
                lines = [
                    f"<b>PROXY TEST: {live_cnt}/{len(results)} LIVE</b>\n━━━━━━━━━━━━━━",
                ]
                for p_idx, entry, ok, geo in results[:20]:
                    hp = f"{entry.get('host', '')}:{entry.get('port', '')}"
                    if ok:
                        cc_lbl = (geo.get("country") or "AUTO").upper()
                        ip_lbl = geo.get("ip") or "OK"
                        lines.append(f"<b>[{p_idx}] OK</b> <code>{html.escape(hp)}</code> | <code>{html.escape(cc_lbl)} | {html.escape(ip_lbl)}</code>")
                    else:
                        err_short = str(geo.get("raw") or "Failed")
                        if "407" in err_short:
                            err_lbl = "407 Auth Failed"
                        elif "401" in err_short:
                            err_lbl = "401 Unauthorized"
                        else:
                            err_lbl = err_short[:45]
                        lines.append(f"<b>[{p_idx}] FAIL</b> <code>{html.escape(hp)}</code> | <code>{html.escape(err_lbl)}</code>")
                if len(results) > 20:
                    lines.append(f"<b>+{len(results) - 20} more</b>")
                kb_rows = []
                if dead_cnt > 0:
                    kb_rows.append([{"text": _btn("🧹", f"REMOVE DEAD ({dead_cnt})"), "callback_data": "adm_proxy_prune"}])
                kb_rows.append([{"text": _btn("🔙", "BACK"), "callback_data": "adm_proxy"}])
                self.api.send_message(chat_id, "\n".join(lines), reply_markup={"inline_keyboard": kb_rows})
                return
            if data == "adm_proxy_prune":
                cfg = self.db.get_proxy_config()
                proxies = cfg.get("proxies") or []
                if not proxies:
                    self.api.answer_callback_query(cq_id, "No proxy set", show_alert=True)
                    return
                self.api.answer_callback_query(cq_id, f"Cleaning dead proxies ({len(proxies)})...")

                def _is_alive(entry: Dict[str, str]) -> bool:
                    ok, _ = verify_proxy_geo(entry, timeout=8)
                    return ok

                with concurrent.futures.ThreadPoolExecutor(max_workers=min(12, len(proxies))) as pool:
                    statuses = list(pool.map(_is_alive, proxies))
                alive = [p for p, ok in zip(proxies, statuses) if ok]
                removed = len(proxies) - len(alive)
                self.db.set_proxies(alive)
                self.api.send_message(
                    chat_id,
                    f"<b>DEAD PROXIES REMOVED</b>\n━━━━━━━━━━━━━━\n<b>Removed:</b> <code>{removed}</code> | <b>Active Kept:</b> <code>{len(alive)}</code>",
                )
                self._send_admin_proxy(chat_id)
                return
            if data == "adm_users":
                self.api.answer_callback_query(cq_id)
                self._send_admin_users(chat_id, page=0, edit_msg_id=msg_id)
                return
            if data.startswith("adm_users_page:"):
                pg_str = data.split(":", 1)[1]
                pg = int(pg_str) if pg_str.isdigit() else 0
                self.api.answer_callback_query(cq_id)
                self._send_admin_users(chat_id, page=pg, edit_msg_id=msg_id)
                return
            if data == "adm_toggle_2fa":
                new_2fa = self.db.set_auto_2fa(not self.db.get_auto_2fa())
                self.api.answer_callback_query(cq_id, f"Auto 2FA {'ON' if new_2fa else 'OFF'}")
                txt_now = msg.get("text") or ""
                if "SAVED ACCOUNTS" in txt_now:
                    self._send_admin_saved_accounts(chat_id, series_filter=None, edit_msg_id=msg_id)
                elif "BOT CONTROL PANEL" in txt_now:
                    self._send_admin_bot_control(chat_id, edit_msg_id=msg_id)
                else:
                    self._send_admin_panel(chat_id, user_id=user_id, edit_msg_id=msg_id)
                return
            if data == "adm_saved_accs":
                self.api.answer_callback_query(cq_id)
                self._send_admin_saved_accounts(chat_id, series_filter=None, edit_msg_id=msg_id)
                return
            if data in ("adm_saved_1000", "adm_saved_615", "adm_saved_other"):
                sf = "1000" if data == "adm_saved_1000" else ("615" if data == "adm_saved_615" else "other")
                self.api.answer_callback_query(cq_id)
                self._send_admin_saved_accounts(chat_id, series_filter=sf, edit_msg_id=msg_id)
                return
            if data == "adm_set_target_pwd":
                self.user_modes[chat_id] = "admin_set_target_pwd"
                self.api.answer_callback_query(cq_id, "Send new password")
                self.api.send_message(chat_id, "<b>ENTER NEW TARGET PASSWORD FOR AUTO-CHANGE:</b>")
                return
            if data.startswith("adm_export_txt") or data.startswith("adm_export_xlsx") or data.startswith("adm_export_csv"):
                if ":" in data:
                    base_cmd, sf = data.split(":", 1)
                else:
                    base_cmd, sf = data, None
                fmt = base_cmd.rsplit("_", 1)[1]
                self._export_accounts_file(chat_id, fmt, series_filter=sf)
                self.api.answer_callback_query(cq_id, f"Exported {fmt.upper()}")
                return
            if data == "adm_clear_saved":
                self.db.clear_saved_accounts()
                self.api.answer_callback_query(cq_id, "Cleared saved accounts")
                self._send_admin_saved_accounts(chat_id, edit_msg_id=msg_id)
                return

            # Series Pricing & Rates Callbacks
            if data == "adm_rates":
                self.api.answer_callback_query(cq_id)
                self._send_admin_series_rates(chat_id, edit_msg_id=msg_id)
                return
            if data in ("adm_rate_set_1000", "adm_rate_set_615", "adm_rate_set_other", "adm_rate_set_all"):
                mode_map = {
                    "adm_rate_set_1000": ("admin_set_rate_1000", "1000 SERIES"),
                    "adm_rate_set_615": ("admin_set_rate_615", "615 SERIES"),
                    "adm_rate_set_other": ("admin_set_rate_other", "OTHER SERIES"),
                    "adm_rate_set_all": ("admin_set_report_rate", "ALL SERIES"),
                }
                mode_name, label = mode_map[data]
                self.user_modes[chat_id] = mode_name
                curr = self.db.get_report_config().get("currency", "TK")
                self.api.answer_callback_query(cq_id, f"Enter {label} rate")
                self.api.send_message(
                    chat_id,
                    f"<b>SET {label} RATE ({html.escape(curr)})</b>\n━━━━━━━━━━━━━━\n<b>Send numeric rate per account (e.g. 3 or 4.5):</b>",
                )
                return
            if data == "adm_rate_currency":
                cur_c = str(self.db.get_report_config().get("currency", "TK")).upper()
                order = ["TK", "USD", "BDT", "USDT"]
                nxt_c = order[(order.index(cur_c) + 1) % len(order)] if cur_c in order else "TK"
                self.db.update_report_config("currency", nxt_c)
                self.api.answer_callback_query(cq_id, f"Currency: {nxt_c}")
                self._send_admin_series_rates(chat_id, edit_msg_id=msg_id)
                return

            # Bot Control Panel Callbacks
            if data == "adm_bot_ctrl":
                self.api.answer_callback_query(cq_id)
                self._send_admin_bot_control(chat_id, edit_msg_id=msg_id)
                return
            if data == "adm_ctrl_maint":
                bcfg = self.db.get_bot_config()
                nxt = not bool(bcfg.get("maintenance_mode", False))
                self.db.update_bot_config("maintenance_mode", nxt)
                self.api.answer_callback_query(cq_id, f"Maintenance {'ON' if nxt else 'OFF'}")
                self._send_admin_bot_control(chat_id, edit_msg_id=msg_id)
                return
            if data == "adm_ctrl_autologin":
                bcfg = self.db.get_bot_config()
                nxt = not bool(bcfg.get("auto_login_enabled", True))
                self.db.update_bot_config("auto_login_enabled", nxt)
                self.api.answer_callback_query(cq_id, f"Auto Login {'ON' if nxt else 'OFF'}")
                self._send_admin_bot_control(chat_id, edit_msg_id=msg_id)
                return
            if data == "adm_ctrl_pwreq":
                bcfg = self.db.get_bot_config()
                nxt = not bool(bcfg.get("require_pw_change", True))
                self.db.update_bot_config("require_pw_change", nxt)
                self.api.answer_callback_query(cq_id, f"Require PW Change {'ON' if nxt else 'OFF'}")
                self._send_admin_bot_control(chat_id, edit_msg_id=msg_id)
                return
            if data == "adm_ctrl_series":
                bcfg = self.db.get_bot_config()
                cur_s = str(bcfg.get("accept_series", "all")).lower()
                cycle = ["all", "1000", "615", "1000_615"]
                nxt_s = cycle[(cycle.index(cur_s) + 1) % len(cycle)] if cur_s in cycle else "all"
                self.db.update_bot_config("accept_series", nxt_s)
                self.api.answer_callback_query(cq_id, f"Accept Series: {_series_filter_label(nxt_s)}")
                self._send_admin_bot_control(chat_id, edit_msg_id=msg_id)
                return
            if data == "adm_ctrl_channel":
                self.user_modes[chat_id] = "admin_set_force_channel"
                self.api.answer_callback_query(cq_id, "Send channel @username")
                self.api.send_message(
                    chat_id,
                    "<b>FORCE JOIN CHANNEL</b>\n━━━━━━━━━━━━━━\n<b>Send @ChannelUsername (or send OFF to disable):</b>",
                )
                return
            if data == "adm_ctrl_support":
                self.user_modes[chat_id] = "admin_set_support_user"
                self.api.answer_callback_query(cq_id, "Send support username")
                self.api.send_message(
                    chat_id,
                    "<b>SUPPORT CONTACT</b>\n━━━━━━━━━━━━━━\n<b>Send @SupportUsername (or send OFF to clear):</b>",
                )
                return
            if data == "adm_backup_db":
                backup_bytes = self.db.export_backup_bytes()
                fname = f"bot_backup_{time.strftime('%Y%m%d_%H%M%S')}.json"
                try:
                    self.api.send_document(chat_id, fname, backup_bytes, caption="Full Bot Database Backup", mime_type="application/json")
                    self.api.answer_callback_query(cq_id, "Backup sent")
                except Exception as exc:
                    self.api.answer_callback_query(cq_id, str(exc), show_alert=True)
                return
            if data == "adm_export_master":
                master_bytes = self.db.export_master_data_bytes()
                try:
                    self.api.send_document(
                        chat_id,
                        "bot_all_data.txt",
                        master_bytes,
                        caption="Master Bot Data File (bot_all_data.txt)",
                        mime_type="text/plain",
                    )
                    self.api.answer_callback_query(cq_id, "Master data file sent")
                except Exception as exc:
                    self.api.answer_callback_query(cq_id, str(exc), show_alert=True)
                return
            if data == "adm_clear_hist":
                self.db.clear_history()
                self.api.answer_callback_query(cq_id, "Login history cleared")
                self._send_admin_bot_control(chat_id, edit_msg_id=msg_id)
                return
            if data == "adm_clear_logs":
                Path("selenium_debug.log").unlink(missing_ok=True)
                self.api.answer_callback_query(cq_id, "Debug logs cleared")
                self._send_admin_bot_control(chat_id, edit_msg_id=msg_id)
                return

            # Report System Callbacks
            if data == "adm_reports":
                self.api.answer_callback_query(cq_id)
                self._send_admin_reports(chat_id, edit_msg_id=msg_id)
                return
            if data == "adm_rep_verify_list":
                self.user_modes[chat_id] = "admin_verify_good"
                self.api.answer_callback_query(cq_id, "Send good UIDs/numbers")
                self.api.send_message(
                    chat_id,
                    "<b>VERIFY GOOD LIST</b>\n━━━━━━━━━━━━━━\n"
                    "<b>Send or upload .txt of GOOD UIDs/numbers (one per line). Users will be paid automatically:</b>",
                )
                return
            if data == "adm_rep_reject_list":
                self.user_modes[chat_id] = "admin_reject_bad"
                self.api.answer_callback_query(cq_id, "Send bad UIDs/numbers")
                self.api.send_message(
                    chat_id,
                    "<b>REJECT BAD LIST</b>\n━━━━━━━━━━━━━━\n"
                    "<b>Send or upload .txt of BAD UIDs/numbers to reject (0 pay):</b>",
                )
                return
            if data == "adm_rep_verify_all":
                verified = self.db.verify_all_pending_accounts(admin_id=int(user_id or chat_id), only_due=False)
                self._notify_verified_and_rejected(verified, [])
                self.api.answer_callback_query(cq_id, f"Verified & paid {len(verified)}")
                self._send_admin_reports(chat_id, edit_msg_id=msg_id)
                return
            if data == "adm_rep_reject_rest":
                rejected = self.db.reject_bad_accounts(None, admin_id=int(user_id or chat_id), reject_remaining_pending=True)
                self._notify_verified_and_rejected([], rejected)
                self.api.answer_callback_query(cq_id, f"Rejected {len(rejected)}")
                self._send_admin_reports(chat_id, edit_msg_id=msg_id)
                return
            if data == "adm_rep_toggle_hours":
                rcfg = self.db.get_report_config()
                cur_h = int(rcfg.get("delay_hours", 12))
                nxt_h = 12 if cur_h == 7 else (24 if cur_h == 12 else 7)
                self.db.update_report_config("delay_hours", nxt_h)
                self.api.answer_callback_query(cq_id, f"Delay set to {nxt_h}H")
                if "SERIES ID RATES" in (msg.get("text") or ""):
                    self._send_admin_series_rates(chat_id, edit_msg_id=msg_id)
                else:
                    self._send_admin_reports(chat_id, edit_msg_id=msg_id)
                return
            if data == "adm_rep_set_rate":
                self.user_modes[chat_id] = "admin_set_report_rate"
                self.api.answer_callback_query(cq_id, "Send rate per account")
                self.api.send_message(chat_id, "<b>ENTER PAY RATE PER GOOD ACCOUNT (ALL SERIES, e.g. 2 or 3):</b>")
                return

            # Withdraw Setup & Requests Callbacks
            if data == "adm_withdraws":
                self.api.answer_callback_query(cq_id)
                self._send_admin_withdraws(chat_id, edit_msg_id=msg_id)
                return
            if data == "adm_wd_toggle_all":
                wcfg = self.db.get_withdraw_config()
                self.db.update_withdraw_config("enabled", not wcfg.get("enabled", True))
                self.api.answer_callback_query(cq_id, "Updated")
                self._send_admin_withdraws(chat_id, edit_msg_id=msg_id)
                return
            if data in ("adm_wd_toggle_bkash", "adm_wd_toggle_nagad", "adm_wd_toggle_binance"):
                m = data.rsplit("_", 1)[1]
                wcfg = self.db.get_withdraw_config()
                self.db.update_withdraw_config(m, not wcfg.get(m, True))
                self.api.answer_callback_query(cq_id, f"{m.upper()} toggled")
                self._send_admin_withdraws(chat_id, edit_msg_id=msg_id)
                return
            if data == "adm_wd_set_min":
                self.user_modes[chat_id] = "admin_set_min_withdraw"
                self.api.answer_callback_query(cq_id, "Send minimum amount")
                self.api.send_message(chat_id, "<b>ENTER MINIMUM WITHDRAW AMOUNT:</b>")
                return
            if data.startswith("adm_wd_pay:") or data.startswith("adm_wd_rej:"):
                approve = data.startswith("adm_wd_pay:")
                req_id = data.split(":", 1)[1]
                ok, msg_out, rec = self.db.process_withdraw_request(req_id, approve=approve, admin_id=int(user_id or chat_id))
                if not ok or not rec:
                    self.api.answer_callback_query(cq_id, msg_out, show_alert=True)
                    return
                self.api.answer_callback_query(cq_id, msg_out)
                curr = self.db.get_report_config().get("currency", "TK")
                u_chat = int(rec.get("chat_id") or rec.get("user_id") or 0)
                if u_chat:
                    try:
                        status_hdr = "WITHDRAW PAID" if approve else "WITHDRAW REJECTED & REFUNDED"
                        self.api.send_message(
                            u_chat,
                            f"<b>{status_hdr}</b>\n"
                            "━━━━━━━━━━━━━━\n"
                            f"<b>ID:</b> <code>{html.escape(rec['id'])}</code>\n"
                            f"<b>Method:</b> <code>{html.escape(rec['method'].upper())}</code> | <code>{html.escape(rec['account'])}</code>\n"
                            f"<b>Amount:</b> <code>{float(rec['amount']):.2f} {html.escape(curr)}</code>",
                        )
                    except Exception:
                        pass
                # Refresh Withdraw panel if triggered inside Withdraw Setup; otherwise update inline notification
                try:
                    if "WITHDRAW SETUP" in (msg.get("text") or ""):
                        self._send_admin_withdraws(chat_id, edit_msg_id=msg_id)
                    else:
                        self.api.edit_message_text(
                            chat_id,
                            msg_id,
                            f"<b>{html.escape(rec['id'])}: {html.escape(msg_out.upper())}</b>",
                        )
                except Exception:
                    pass
                return

            # Sub-Admin Management Callbacks (Main Admin Only)
            if data == "adm_subadmins" or data == "adm_sub_add" or data.startswith("adm_sub_del:"):
                if not self._is_main_admin(user_id):
                    self.api.answer_callback_query(cq_id, "Main Admin Only", show_alert=True)
                    return
                if data == "adm_subadmins":
                    self.api.answer_callback_query(cq_id)
                    self._send_admin_subadmins(chat_id, edit_msg_id=msg_id)
                    return
                if data == "adm_sub_add":
                    self.user_modes[chat_id] = "admin_add_subadmin"
                    self.api.answer_callback_query(cq_id, "Send Telegram User ID")
                    self.api.send_message(chat_id, "<b>SEND USER TELEGRAM ID TO ADD AS SUB-ADMIN:</b>")
                    return
                if data.startswith("adm_sub_del:"):
                    sid_str = data.split(":", 1)[1]
                    if sid_str.lstrip("-").isdigit():
                        self.db.remove_sub_admin(int(sid_str))
                    self.api.answer_callback_query(cq_id, "Sub-Admin removed")
                    self._send_admin_subadmins(chat_id, edit_msg_id=msg_id)
                    return

            if data.startswith("adm_user_view:"):
                target_uid = data.split(":", 1)[1]
                self.api.answer_callback_query(cq_id)
                self._send_admin_user_detail(chat_id, target_uid, edit_msg_id=msg_id)
                return
            if data.startswith("adm_user_ban:"):
                target_uid = data.split(":", 1)[1]
                u = self.db.get_user(target_uid)
                if u:
                    self.db.set_user_banned(target_uid, not u.get("banned", False))
                self.api.answer_callback_query(cq_id, "Updated")
                self._send_admin_user_detail(chat_id, target_uid, edit_msg_id=msg_id)
                return
            if data.startswith("adm_user_addbal:") or data.startswith("adm_user_subbal:"):
                target_uid = data.split(":", 1)[1]
                is_add = data.startswith("adm_user_addbal:")
                self.user_modes[chat_id] = f"{'admin_add_bal' if is_add else 'admin_sub_bal'}:{target_uid}"
                self.api.answer_callback_query(cq_id, "Enter amount")
                self.api.send_message(
                    chat_id,
                    f"<b>ENTER AMOUNT TO {'ADD TO' if is_add else 'DEDUCT FROM'} USER {html.escape(target_uid)}:</b>",
                )
                return
            if data.startswith("adm_user_accs:"):
                target_uid = data.split(":", 1)[1]
                self.api.answer_callback_query(cq_id)
                self._send_admin_user_accounts(chat_id, target_uid, edit_msg_id=msg_id)
                return
            if data.startswith("adm_toggle_ban:"):
                parts = data.split(":")
                target_uid = parts[1]
                pg = int(parts[2]) if len(parts) > 2 and parts[2].isdigit() else 0
                u = self.db.get_user(target_uid)
                if u:
                    self.db.set_user_banned(target_uid, not u.get("banned", False))
                self.api.answer_callback_query(cq_id, "Updated")
                self._send_admin_users(chat_id, page=pg, edit_msg_id=msg_id)
                return
            if data.startswith("adm_user_hist:"):
                target_uid = data.split(":", 1)[1]
                self.api.answer_callback_query(cq_id)
                self._send_admin_history(chat_id, user_filter=int(target_uid), edit_msg_id=msg_id)
                return
            if data == "adm_history":
                self.api.answer_callback_query(cq_id)
                self._send_admin_history(chat_id, edit_msg_id=msg_id)
                return
            if data == "adm_stats":
                self.api.answer_callback_query(cq_id)
                self._send_admin_stats(chat_id, edit_msg_id=msg_id)
                return
            if data == "adm_broadcast":
                self.user_modes[chat_id] = "admin_broadcast"
                self.api.answer_callback_query(cq_id, "Send broadcast text")
                self.api.send_message(chat_id, "<b>SEND BROADCAST MESSAGE:</b>")
                return

        job = self.active_jobs.get(chat_id)
        if data == "job_send_otp":
            if not job or not job["controller"].running:
                self.api.answer_callback_query(cq_id, "No active session", show_alert=True)
                return
            self.user_modes[chat_id] = "send_otp_live"
            self.api.answer_callback_query(cq_id, "Send OTP code")
            self.api.send_message(chat_id, "<b>SEND OTP CODE:</b>")
            return

        if data == "job_screenshot":
            if not job or not job["controller"].running:
                self.api.answer_callback_query(cq_id, "No active session", show_alert=True)
                return
            png = job["controller"].capture_screenshot()
            if png:
                self.api.answer_callback_query(cq_id, "Captured")
                self.api.send_photo(chat_id, png, caption=job["controller"].current_uid)
            else:
                self.api.answer_callback_query(cq_id, "Not ready", show_alert=True)
            return

        if data == "job_next":
            if not job or not job["controller"].running:
                self.api.answer_callback_query(cq_id, "No active job", show_alert=True)
                return
            job["controller"].skip_to_next()
            self.api.answer_callback_query(cq_id, "Moving to next account...")
            return

        if data == "job_stop":
            if not job or not job["controller"].running:
                self.api.answer_callback_query(cq_id, "No active job", show_alert=True)
                return
            job["controller"].stop()
            self.api.answer_callback_query(cq_id, "Stopping job...")
            return

        if data == "job_status":
            if not job or not job["controller"].running:
                self.api.answer_callback_query(cq_id, "Job is not running")
                return
            ctrl = job["controller"]
            self.api.answer_callback_query(cq_id, f"[{ctrl.current_index}/{ctrl.total}] {ctrl.current_uid}")
            return

    @staticmethod
    def _extract_update_chat_id(upd: Dict[str, Any]) -> Optional[int]:
        if "message" in upd:
            return upd["message"].get("chat", {}).get("id")
        if "callback_query" in upd:
            return upd["callback_query"].get("message", {}).get("chat", {}).get("id")
        return None

    def _dispatch_update(self, upd: Dict[str, Any]) -> None:
        chat_id = self._extract_update_chat_id(upd)
        lk = self._get_chat_lock(int(chat_id)) if chat_id is not None else None
        try:
            if lk is not None:
                with lk:
                    if "message" in upd:
                        self._handle_message(upd["message"])
                    elif "callback_query" in upd:
                        self._handle_callback(upd["callback_query"])
            else:
                if "message" in upd:
                    self._handle_message(upd["message"])
                elif "callback_query" in upd:
                    self._handle_callback(upd["callback_query"])
        except Exception as exc:
            print(f"[TelegramBot] Update handler error: {exc}")

    def run_once(
        self,
        timeout: int = 1,
        offset: Optional[int] = None,
        executor: Optional[concurrent.futures.ThreadPoolExecutor] = None,
    ) -> Tuple[Optional[int], int]:
        updates = self.api.get_updates(offset=offset, timeout=timeout)
        next_offset = offset
        processed = 0
        for upd in updates:
            next_offset = upd["update_id"] + 1
            processed += 1
            if executor is not None:
                executor.submit(self._dispatch_update, upd)
            else:
                self._dispatch_update(upd)
        return next_offset, processed

    @staticmethod
    def _start_health_server(
        on_webhook_update: Optional[Callable[[Dict[str, Any]], None]] = None,
        webhook_secret: str = "",
    ) -> None:
        port_raw = os.environ.get("PORT", "").strip()
        if not port_raw and os.environ.get("RENDER"):
            port_raw = "10000"
        if not port_raw or not port_raw.isdigit():
            return
        from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

        class HealthHandler(BaseHTTPRequestHandler):
            def do_GET(self) -> None:
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.end_headers()
                self.wfile.write(b'{"status":"ok"}')

            def do_HEAD(self) -> None:
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.end_headers()

            def do_POST(self) -> None:
                if self.path.split("?")[0].rstrip("/") == "/tg-webhook" and on_webhook_update is not None:
                    if webhook_secret:
                        hdr_sec = (self.headers.get("X-Telegram-Bot-Api-Secret-Token") or "").strip()
                        if not hmac.compare_digest(hdr_sec, webhook_secret):
                            self.send_response(403)
                            self.end_headers()
                            return
                    try:
                        clen = int(self.headers.get("Content-Length", "0") or 0)
                        raw_body = self.rfile.read(min(max(0, clen), 2 * 1024 * 1024))
                        upd = json.loads(raw_body.decode("utf-8"))
                        if isinstance(upd, dict):
                            on_webhook_update(upd)
                    except Exception:
                        pass
                    self.send_response(200)
                    self.send_header("Content-Type", "application/json")
                    self.end_headers()
                    self.wfile.write(b'{"ok":true}')
                    return
                self.send_response(404)
                self.end_headers()

            def log_message(self, format: str, *args: Any) -> None:
                pass

        port = int(port_raw)
        srv = ThreadingHTTPServer(("0.0.0.0", port), HealthHandler)
        threading.Thread(target=srv.serve_forever, daemon=True).start()
        print(f"[TelegramBot] Health HTTP server listening on 0.0.0.0:{port}", flush=True)

    @staticmethod
    def _start_render_keepalive(stop_event: threading.Event) -> None:
        ext_url = os.environ.get("RENDER_EXTERNAL_URL", "").strip().rstrip("/")
        if not ext_url:
            return
        health_url = f"{ext_url}/health"

        def pinger() -> None:
            while not stop_event.is_set():
                try:
                    urllib.request.urlopen(health_url, timeout=10).read()
                except Exception:
                    pass
                stop_event.wait(240)

        threading.Thread(target=pinger, daemon=True).start()
        print(f"[TelegramBot] Render keepalive active -> {health_url}", flush=True)

    def run_forever(self) -> None:
        stop_bg = threading.Event()

        def _handle_signal(signum: int, _frame: Any) -> None:
            print(f"[TelegramBot] Received signal {signum}, shutting down cleanly...", flush=True)
            stop_bg.set()

        for sig in (signal.SIGTERM, signal.SIGINT):
            try:
                signal.signal(sig, _handle_signal)
            except Exception:
                pass

        workers = max(8, int(os.environ.get("BOT_WORKER_THREADS", "64")))
        webhook_secret = hashlib.sha256(self.api.token.encode("utf-8")).hexdigest()[:32]
        pool = concurrent.futures.ThreadPoolExecutor(max_workers=workers)

        self._start_health_server(
            on_webhook_update=lambda upd: pool.submit(self._dispatch_update, upd),
            webhook_secret=webhook_secret,
        )
        self._start_render_keepalive(stop_bg)

        username = "unknown"
        while not stop_bg.is_set():
            try:
                me = self.api.get_me()
                username = me.get("username", "unknown")
                break
            except Exception as exc:
                print(f"[TelegramBot] Waiting for Telegram API ({exc})...", flush=True)
                stop_bg.wait(5)

        if stop_bg.is_set():
            pool.shutdown(wait=False)
            return

        def due_watcher() -> None:
            while not stop_bg.is_set():
                try:
                    self._check_due_reports()
                except Exception:
                    pass
                stop_bg.wait(60)

        threading.Thread(target=due_watcher, daemon=True).start()

        ext_url = os.environ.get("RENDER_EXTERNAL_URL", "").strip().rstrip("/")
        use_webhook = False
        if ext_url.startswith("https://"):
            wh_url = f"{ext_url}/tg-webhook"
            try:
                if self.api.set_webhook(wh_url, secret_token=webhook_secret, drop_pending_updates=False):
                    use_webhook = True
                    print(
                        f"[TelegramBot] Connected as @{username} (workers={workers}, max_browsers={MAX_CONCURRENT_BROWSERS}). Webhook -> {wh_url}",
                        flush=True,
                    )
            except Exception as exc:
                print(f"[TelegramBot] Webhook setup skipped ({exc}), falling back to polling.", flush=True)

        if not use_webhook:
            try:
                self.api.delete_webhook(drop_pending_updates=False)
            except Exception:
                pass
            print(
                f"[TelegramBot] Connected as @{username} (workers={workers}, max_browsers={MAX_CONCURRENT_BROWSERS}). Polling...",
                flush=True,
            )

        offset: Optional[int] = None
        try:
            if use_webhook:
                while not stop_bg.is_set():
                    stop_bg.wait(5)
            else:
                while not stop_bg.is_set():
                    try:
                        offset, _ = self.run_once(timeout=25, offset=offset, executor=pool)
                    except KeyboardInterrupt:
                        print("\n[TelegramBot] Stopped by user.", flush=True)
                        break
                    except Exception as exc:
                        err_txt = str(exc)
                        if "conflict" in err_txt.lower():
                            print("[TelegramBot] Polling conflict detected; waiting for other instance to exit...", flush=True)
                            stop_bg.wait(5)
                        else:
                            print(f"[TelegramBot] Polling error: {err_txt}", flush=True)
                            stop_bg.wait(3)
        finally:
            stop_bg.set()
            pool.shutdown(wait=False)


def _load_dotenv_files() -> None:
    for env_path in (Path(__file__).resolve().parent / ".env", Path.cwd() / ".env"):
        if not env_path.is_file():
            continue
        try:
            for raw in env_path.read_text(encoding="utf-8").splitlines():
                line = raw.strip()
                if not line or line.startswith("#") or "=" not in line:
                    continue
                k, v = line.split("=", 1)
                k, v = k.strip(), v.strip().strip('"').strip("'")
                if k and k not in os.environ:
                    os.environ[k] = v
        except Exception:
            pass


def _parse_admin_ids() -> set[int]:
    raw = os.environ.get("TELEGRAM_ADMIN_IDS", "").strip()
    ids: set[int] = set(DEFAULT_ADMIN_IDS)
    for part in raw.split(","):
        part = part.strip()
        if part.lstrip("-").isdigit():
            ids.add(int(part))
    return ids


def main() -> None:
    _load_dotenv_files()
    parser = argparse.ArgumentParser(description="All-in-One Facebook Auto-Login Telegram Bot")
    parser.add_argument("--token", help="Telegram Bot Token (or set TELEGRAM_BOT_TOKEN env var)")
    parser.add_argument("--once", action="store_true", help="Process pending updates once and exit")
    args = parser.parse_args()

    token = (args.token or os.environ.get("TELEGRAM_BOT_TOKEN", "")).strip()
    if not token and sys.stdin.isatty():
        token = input("Enter TELEGRAM_BOT_TOKEN: ").strip()
    if not token:
        print("Error: TELEGRAM_BOT_TOKEN is required. Set it in .env, env var, or pass --token.")
        sys.exit(1)

    bot = FBLoginTelegramBot(token=token, admin_ids=_parse_admin_ids())
    if args.once:
        me = bot.api.get_me()
        _, count = bot.run_once(timeout=1)
        print(f"[TelegramBot] @{me.get('username')} processed {count} update(s).")
    else:
        bot.run_forever()


if __name__ == "__main__":
    main()
