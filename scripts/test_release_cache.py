#!/usr/bin/env python3
"""Offline unit tests for scripts/cache/release_cache.py."""

from __future__ import annotations

import http.server
import io
import json
import subprocess
import sys
import tempfile
import threading
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "cache"))

import release_cache  # noqa: E402


class _FixtureHandler(http.server.BaseHTTPRequestHandler):
    routes: dict[str, tuple[int, bytes]] = {}

    def do_HEAD(self):  # noqa: N802
        status, body = self.routes.get(self.path, (404, b""))
        self.send_response(status)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()

    def do_GET(self):  # noqa: N802
        status, body = self.routes.get(self.path, (404, b""))
        self.send_response(status)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        if status == 200:
            self.wfile.write(body)

    def log_message(self, format, *args):  # noqa: A002
        return


def _start_server(routes: dict[str, tuple[int, bytes]]):
    handler = type("Handler", (_FixtureHandler,), {"routes": dict(routes)})
    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler)
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    return server, f"http://127.0.0.1:{server.server_port}"


def _git(repo: Path, *args: str) -> str:
    res = subprocess.run(
        ["git", "-C", str(repo), "-c", "commit.gpgSign=false", "-c", "tag.gpgSign=false", *args],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        stdin=subprocess.DEVNULL,
        text=True,
        check=True,
    )
    return res.stdout.strip()


def _make_git_repo(root: Path) -> tuple[str, str]:
    _git(root, "init", "-q")
    _git(root, "config", "user.name", "Test User")
    _git(root, "config", "user.email", "test@example.com")
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.37.0\n", encoding="utf-8")
    _git(root, "add", "lean-toolchain")
    _git(root, "commit", "-q", "-m", "v4.37.0")
    sha1 = _git(root, "rev-parse", "HEAD")
    _git(root, "tag", "v4.37.0")
    _git(root, "tag", "not-a-release")

    (root / "lean-toolchain").write_text("leanprover/lean4:v4.38.0-rc2\n", encoding="utf-8")
    _git(root, "add", "lean-toolchain")
    _git(root, "commit", "-q", "-m", "v4.38.0-rc2")
    sha2 = _git(root, "rev-parse", "HEAD")
    _git(root, "tag", "-a", "v4.38.0-rc2", "-m", "annotated release tag")
    return sha1, sha2


class ReleaseCacheTests(unittest.TestCase):
    def test_encode_toolchain_and_urls(self):
        sha = "a" * 40
        self.assertEqual(
            release_cache.encode_toolchain("leanprover/lean4:v4.37.0\n"),
            "leanprover--lean4---v4.37.0",
        )
        self.assertEqual(
            release_cache.mapping_url("https://complexitycache.csail.mit.edu/", "leanprover/lean4:v4.37.0", sha),
            f"https://complexitycache.csail.mit.edu/r0/cslib-community/complexitylib/tc/leanprover--lean4---v4.37.0/{sha}.jsonl",
        )
        self.assertEqual(
            release_cache.artifact_url("https://complexitycache.csail.mit.edu", "0123456789abcdef.ltar"),
            "https://complexitycache.csail.mit.edu/a0/cslib-community/complexitylib/0123456789abcdef.art",
        )
        with self.assertRaises(ValueError):
            release_cache.validate_origin("http://example.com")
        with self.assertRaises(ValueError):
            release_cache.mapping_url("https://complexitycache.csail.mit.edu", "../bad", sha)

    def test_parse_mapping_bytes_validation(self):
        valid = b'"2026-03-17"\n["0000000000000001","000000000000000a.ltar"]\n["0000000000000002","000000000000000b.ltar"]\n'
        self.assertEqual(
            release_cache.parse_mapping_bytes(valid),
            ["000000000000000a.ltar", "000000000000000b.ltar"],
        )
        for bad in (
            b"",
            b'"2099-01-01"\n["0000000000000001","000000000000000a.ltar"]\n',
            b'"2026-03-17"\n',
            b'"2026-03-17"\n["0000000000000001","bad.ltar"]\n',
            b'"2026-03-17"\n["0000000000000001","000000000000000a.ltar"]\n["0000000000000001","000000000000000b.ltar"]\n',
        ):
            with self.assertRaises(ValueError):
                release_cache.parse_mapping_bytes(bad)

    def test_pins_filters_and_peels_annotated_tags(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            sha1, sha2 = _make_git_repo(repo)
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = release_cache.main(["pins", "--repo", str(repo)])
            self.assertEqual(rc, 0)
            lines = buf.getvalue().splitlines()
            expected = sorted([f"{sha1} # v4.37.0", f"{sha2} # v4.38.0-rc2"])
            self.assertEqual(lines, expected)

    def test_check_origin_fallback_and_artifact_validation(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            sha1, sha2 = _make_git_repo(repo)
            mapping_body = b'"2026-03-17"\n["0000000000000001","000000000000000a.ltar"]\n'
            p1 = f"/r0/{release_cache.SCOPE}/tc/leanprover--lean4---v4.37.0/{sha1}.jsonl"
            p2 = f"/r0/{release_cache.SCOPE}/tc/leanprover--lean4---v4.38.0-rc2/{sha2}.jsonl"
            a1 = f"/a0/{release_cache.SCOPE}/000000000000000a.art"

            s_down, url_down = _start_server({p1: (403, b""), p2: (403, b"")})
            s_ok, url_ok = _start_server({p1: (200, mapping_body), p2: (404, b""), a1: (200, b"art")})
            try:
                buf = io.StringIO()
                with redirect_stdout(buf):
                    rc = release_cache.main([
                        "check", "--repo", str(repo), "--tag", "v4.37.0",
                        "--origin", url_down, "--origin", url_ok,
                        "--validate-mapping", "--check-artifacts", "1", "--json",
                    ])
                self.assertEqual(rc, 0)
                data = json.loads(buf.getvalue())
                self.assertTrue(data["ok"])
                self.assertEqual(data["targets"][0]["origins"][1]["archive_count"], 1)
                self.assertEqual(data["targets"][0]["origins"][1]["artifacts_checked"], 1)

                # Requiring all origins must fail when the first returns 403.
                buf2 = io.StringIO()
                with redirect_stdout(buf2):
                    rc2 = release_cache.main([
                        "check", "--repo", str(repo), "--tag", "v4.37.0",
                        "--origin", url_down, "--origin", url_ok,
                        "--require-all-origins", "--json",
                    ])
                self.assertEqual(rc2, 1)

                # Missing tag on all origins must fail.
                buf3 = io.StringIO()
                with redirect_stdout(buf3):
                    rc3 = release_cache.main([
                        "check", "--repo", str(repo), "--all-release-tags",
                        "--origin", url_down, "--origin", url_ok, "--json",
                    ])
                self.assertEqual(rc3, 1)
                data3 = json.loads(buf3.getvalue())
                self.assertFalse(data3["ok"])
                by_label = {t["label"]: t["ok"] for t in data3["targets"]}
                self.assertEqual(by_label, {"v4.37.0": True, "v4.38.0-rc2": False})
            finally:
                s_down.shutdown()
                s_ok.shutdown()
                s_down.server_close()
                s_ok.server_close()


if __name__ == "__main__":
    unittest.main()
