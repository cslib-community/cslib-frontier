#!/usr/bin/env python3
"""Extract 24-byte salts and reference HKDF-Expand-SHA512 subkeys from C2SP
Cobblestone Wycheproof JSON vectors (data-only; uses stdlib zlib/hmac/hashlib)."""

import hashlib
import hmac
import json
import pathlib
import sys
import zlib


def hkdf_expand_sha512(prk: bytes, info: bytes, length: int) -> bytes:
    out = bytearray()
    t = b""
    ctr = 1
    while len(out) < length:
        t = hmac.new(prk, t + info + bytes([ctr]), hashlib.sha512).digest()
        out.extend(t)
        ctr += 1
    return bytes(out[:length])


def extract_file(src_path: pathlib.Path, dst_path: pathlib.Path) -> int:
    data = json.loads(src_path.read_text(encoding="utf-8"))
    rows = []
    for g in data.get("testGroups", []):
        aead = g.get("aead", "")
        key_len = 16 if "128" in aead else 32
        for tv in g.get("tests", []):
            key = bytes.fromhex(tv["key"])
            ctx = bytes.fromhex(tv.get("ctx", ""))
            ct_raw = bytes.fromhex(tv.get("ct", ""))
            if tv.get("ctCompressed"):
                try:
                    ct = zlib.decompress(ct_raw)
                except zlib.error:
                    ct = b""
            else:
                ct = ct_raw
            salt = ct[:24] if len(ct) >= 24 else b""
            if len(salt) == 24:
                info = b"c2sp.org/chunked-encryption\x00" + aead.encode("ascii") + b"\x00" + salt + ctx
                okm = hkdf_expand_sha512(key, info, key_len + 12)
                aead_key, base_nonce = okm[:key_len], okm[key_len:]
            else:
                aead_key, base_nonce = b"", b""
            rows.append({
                "tcId": tv["tcId"],
                "aead": aead,
                "result": tv["result"],
                "flags": tv.get("flags", []),
                "comment": tv.get("comment", ""),
                "key": key.hex(),
                "ctx": ctx.hex(),
                "salt": salt.hex(),
                "aeadKey": aead_key.hex(),
                "baseNonce": base_nonce.hex(),
            })
    dst_path.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8")
    return len(rows)


def main() -> None:
    if len(sys.argv) < 3:
        sys.exit("Usage: extract_cobblestone.py <wycheproof_testvectors_v1_dir> <out_dir>")
    vdir = pathlib.Path(sys.argv[1])
    odir = pathlib.Path(sys.argv[2])
    odir.mkdir(parents=True, exist_ok=True)
    for fn in [
        "c2sp_chunked_encryption_aes_128_gcm_test.json",
        "c2sp_chunked_encryption_aes_256_gcm_test.json",
    ]:
        n = extract_file(vdir / fn, odir / f"{fn}.extracted.json")
        print(f"Extracted {n} Cobblestone rows from {fn}")


if __name__ == "__main__":
    main()
