"""via_processor.py

Smart multi-format parser and validator for Facebook login credentials.

Automatically detects and parses:
  - UID|pw|SECRET_KEY_2FA (or separated by ':', ';', ',', tab, or spaces)
  - UID|pw (2-part credentials without 2FA)
  - UID|pw|OTP_CODE (3-part credentials with direct 4-8 digit OTP)
  - number:otp / number | otp (e.g. +491556859379 | 153767 or +491556859379:153767)
  - Extended VIA lines (e.g. UID|pw|2FA|cookie|email|...)
  - Labeled key-value formats (e.g. "UID: ... | PW: ... | 2FA: ..." or "Number: ...\nOTP: ...")
  - JSON objects or arrays
  - Multi-line batch input (multiple accounts, one per line)

Provides:
  - parse_via_input(s): returns dict with keys 'uid','pw','secret_key','otp','format'
  - process_via_input(s): returns (True, data) or (False, error_message)
  - process_via_batch(s): returns (valid_accounts, errors)
  - generate_otp(secret_key): returns 6-digit TOTP code (or direct OTP if already 4-8 digits)
"""
import base64
import hashlib
import hmac
import json
import re
import struct
import time
from typing import Any, Dict, List, Tuple

__all__ = [
    "parse_via_input",
    "process_via_input",
    "process_via_batch",
    "generate_otp",
]

_DIRECT_OTP_RE = re.compile(r"^\d{4,8}$")
_BASE32_CLEAN_RE = re.compile(r"^[A-Z2-7]+=*$")
_EMAIL_RE = re.compile(r"^[^@\s]+@[^@\s]+\.[^@\s]+$")
_LABELED_LINE_RE = re.compile(
    r"^\s*(uid|id|user|username|email|mail|phone|number|num|mobile|tel|"
    r"pw|pass|password|pwd|2fa|fa|secret|secret_key|totp|key|otp|code)\s*[:=]\s*(.+?)\s*$",
    re.IGNORECASE,
)


def _clean_phone_or_uid(val: str) -> str:
    return val.strip()


def is_phone_number(val: str) -> bool:
    """Detect whether a string looks like a phone number."""
    s = val.strip()
    if not s or "@" in s:
        return False
    compact = re.sub(r"[\s\-().]", "", s)
    if re.fullmatch(r"\+\d{7,15}", compact):
        return True
    if re.fullmatch(r"00\d{7,15}", compact) or re.fullmatch(r"0\d{8,14}", compact):
        return True
    # International digits without '+': 8-13 digits not starting with typical FB UID prefixes (1000 / 615)
    if re.fullmatch(r"\d{8,13}", compact) and not compact.startswith(("1000", "615")):
        return True
    return False


def is_direct_otp(val: str) -> bool:
    """Detect a static 4-8 digit numeric OTP code (e.g. 153767)."""
    compact = re.sub(r"\s+", "", val.strip())
    return bool(_DIRECT_OTP_RE.fullmatch(compact))


def normalize_base32_secret(val: str) -> str:
    """Remove whitespace/hyphens and uppercase a Base32 TOTP secret."""
    return re.sub(r"[\s\-]+", "", val.strip()).upper()


def is_base32_secret(val: str) -> bool:
    """Check if a string is a valid Base32 TOTP secret key."""
    cleaned = normalize_base32_secret(val)
    if not cleaned or "@" in cleaned or "=" in cleaned.rstrip("="):
        return False
    raw_no_pad = cleaned.rstrip("=")
    if len(raw_no_pad) < 12:
        return False
    if not any("A" <= ch <= "Z" for ch in raw_no_pad):
        return False
    if not _BASE32_CLEAN_RE.fullmatch(cleaned):
        return False
    padded = raw_no_pad + "=" * ((8 - len(raw_no_pad) % 8) % 8)
    try:
        base64.b32decode(padded, casefold=True)
        return True
    except Exception:
        return False


def _split_line_parts(line: str) -> List[str]:
    """Automatically split a single credential line by its delimiter."""
    for delim in ("|", "\t", ";", ":", ","):
        if delim in line:
            return [p.strip() for p in line.split(delim)]
    # Fallback: whitespace-separated tokens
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
        # Also support "UID: 123 | PW: abc | 2FA: xyz" on a single line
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
    """Parse a single non-empty credential line into normalized fields."""
    # Try labeled single-line first (e.g. "Number: +491556859379 | OTP: 153767")
    labeled = _parse_labeled_pairs([line])
    if labeled:
        return labeled

    parts = _split_line_parts(line)
    if len(parts) < 2:
        raise ValueError(
            "Invalid format. Supported: UID|PW|2FA, UID:PW, number:otp, or number | otp"
        )

    if len(parts) == 2:
        p1, p2 = parts[0], parts[1]
        if is_phone_number(p1) and is_direct_otp(p2):
            return {
                "uid": _clean_phone_or_uid(p1),
                "pw": "",
                "secret_key": "",
                "otp": re.sub(r"\s+", "", p2),
                "format": "number:otp",
            }
        if is_base32_secret(p2):
            return {
                "uid": _clean_phone_or_uid(p1),
                "pw": "",
                "secret_key": normalize_base32_secret(p2),
                "otp": "",
                "format": "uid|2fa",
            }
        return {
            "uid": _clean_phone_or_uid(p1),
            "pw": p2,
            "secret_key": "",
            "otp": "",
            "format": "uid|pw",
        }

    if len(parts) == 3:
        uid, pw, third = parts[0], parts[1], parts[2]
        if not third:
            return {
                "uid": _clean_phone_or_uid(uid),
                "pw": pw,
                "secret_key": "",
                "otp": "",
                "format": "uid|pw|",
            }
        if is_direct_otp(third):
            return {
                "uid": _clean_phone_or_uid(uid),
                "pw": pw,
                "secret_key": "",
                "otp": re.sub(r"\s+", "", third),
                "format": "uid|pw|otp",
            }
        return {
            "uid": _clean_phone_or_uid(uid),
            "pw": pw,
            "secret_key": normalize_base32_secret(third),
            "otp": "",
            "format": "uid|pw|2fa",
        }

    # 4 or more parts (e.g. UID|PW|2FA|Cookie|Email|...): scan remaining parts for 2FA/OTP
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
    return {
        "uid": _clean_phone_or_uid(uid),
        "pw": pw,
        "secret_key": secret_key,
        "otp": otp,
        "format": "via_extended",
    }


def _validate_parsed(data: Dict[str, str]) -> Tuple[bool, str]:
    """Validate parsed credential fields."""
    if not data.get("uid"):
        return False, "UID / Number is empty"
    if not data.get("pw") and not data.get("otp") and not data.get("secret_key"):
        return False, "Password or OTP is empty"
    return True, "OK"


def parse_via_input(s: str) -> Dict[str, str]:
    """Parse a single VIA / credential input string (supports any supported format)."""
    if not isinstance(s, str):
        raise ValueError("input must be a string")

    stripped = s.strip()
    if not stripped:
        raise ValueError("Input is empty")

    if stripped.startswith(("{", "[")):
        items = _parse_json_input(stripped)
        if not items:
            raise ValueError("Empty JSON input")
        return items[0]

    lines = [ln.strip() for ln in stripped.splitlines() if ln.strip() and not ln.strip().startswith("#")]
    if not lines:
        raise ValueError("Input is empty")

    if len(lines) > 1:
        labeled = _parse_labeled_pairs(lines)
        if labeled:
            return labeled

    return _parse_single_line(lines[0])


def process_via_input(s: str) -> Tuple[bool, Dict[str, str] | str]:
    """Parse and validate a single input string.

    Returns:
      - (True, data_dict) on success
      - (False, error_message) on failure
    """
    try:
        data = parse_via_input(s)
    except ValueError as exc:
        return False, str(exc)

    ok, msg = _validate_parsed(data)
    if not ok:
        return False, msg

    return True, data


def process_via_batch(s: str) -> Tuple[List[Dict[str, str]], List[str]]:
    """Parse and validate single or multi-line batch inputs.

    Returns:
      - (valid_accounts, error_messages)
    """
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

    # Check if multi-line input represents a single labeled account block
    if len(lines) > 1:
        labeled = _parse_labeled_pairs(lines)
        if labeled:
            ok, msg = _validate_parsed(labeled)
            if ok:
                return [labeled], []
            return [], [msg]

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


def generate_otp(secret_key: str) -> str:
    """Generate a 6-digit TOTP code from a base32 secret key, or return direct numeric OTP."""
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


if __name__ == "__main__":
    samples = """
    100089123456789|MyPass123|JBSWY3DPEBLW64TMMQ======
    user@gmail.com:MyPass123:JBSW Y3DP EBLW 64TM
    +491556859379 | 153767
    +447559516268:324138
    user2 | pass |
    """
    valid_list, errs = process_via_batch(samples)
    print("Valid:", len(valid_list), "Errors:", len(errs))
    for item in valid_list:
        print(" ", item)
    for err in errs:
        print("  ERR:", err)
