# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for `tools/viz/github_prs.py` cache-loading resilience."""

from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock
import urllib.error

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import github_prs  # noqa: E402


class _FakeResponse:
    def __init__(self, body: bytes) -> None:
        self._buf = io.BytesIO(body)

    def read(self, *args, **kwargs) -> bytes:
        return self._buf.read(*args, **kwargs)

    def __enter__(self) -> _FakeResponse:
        return self

    def __exit__(self, *_exc) -> None:
        return None


class LoadPreviousTests(unittest.TestCase):
    def test_missing_local_file_returns_empty_without_warning(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            missing = str(Path(tmp) / "missing.json")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertEqual(github_prs.load_previous(missing), [])
            self.assertEqual(err.getvalue(), "")

    def test_valid_local_file_returns_entries(self) -> None:
        payload = [{"number": 1, "updatedAt": "2026-12-01T00:00:00Z"}]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "prs.json"
            path.write_text(json.dumps(payload), encoding="utf-8")
            self.assertEqual(github_prs.load_previous(str(path)), payload)

    def test_corrupt_or_wrong_shape_local_file_warns_and_returns_empty(self) -> None:
        cases = (
            ("empty", b""),
            ("non-utf8", b"\x80\x81\x82"),
            ("truncated-json", b"[{\"number\": 1"),
            ("dict-not-list", b"{\"entries\": []}"),
            ("scalar-json", b"123"),
            ("null-json", b"null"),
            ("non-dict-element", b"[{\"number\": 1}, \"bad\"]"),
        )
        with tempfile.TemporaryDirectory() as tmp:
            for label, raw in cases:
                with self.subTest(case=label):
                    path = Path(tmp) / f"{label}.json"
                    path.write_bytes(raw)
                    err = io.StringIO()
                    with contextlib.redirect_stderr(err):
                        self.assertEqual(github_prs.load_previous(str(path)), [])
                    self.assertIn("warning:", err.getvalue())

    def test_unreadable_local_directory_warns_and_returns_empty(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertEqual(github_prs.load_previous(tmp), [])
            self.assertIn("warning:", err.getvalue())

    def test_http_404_returns_empty_and_500_still_raises(self) -> None:
        not_found = urllib.error.HTTPError("https://example.test/prs.json", 404, "Not Found", {}, None)
        with mock.patch.object(github_prs.urllib.request, "urlopen", side_effect=not_found):
            self.assertEqual(github_prs.load_previous("https://example.test/prs.json"), [])

        server_err = urllib.error.HTTPError("https://example.test/prs.json", 500, "Server Error", {}, None)
        with mock.patch.object(github_prs.urllib.request, "urlopen", side_effect=server_err), \
                mock.patch.object(github_prs.time, "sleep"), \
                contextlib.redirect_stderr(io.StringIO()), \
                self.assertRaises(urllib.error.HTTPError):
            github_prs.load_previous("https://example.test/prs.json")

    def test_http_corrupt_or_non_list_json_warns_and_returns_empty(self) -> None:
        for label, raw in (
            ("invalid-json", b"{not json"),
            ("non-utf8", b"\x80\x81\x82"),
            ("dict-json", b"{\"entries\": []}"),
            ("bad-item", b"[1, 2]"),
        ):
            with self.subTest(case=label):
                err = io.StringIO()
                with mock.patch.object(
                    github_prs.urllib.request,
                    "urlopen",
                    side_effect=lambda *_a, _b=raw, **_kw: _FakeResponse(_b),
                ), mock.patch.object(github_prs.time, "sleep"), contextlib.redirect_stderr(err):
                    self.assertEqual(github_prs.load_previous("https://example.test/prs.json"), [])
                self.assertIn("warning:", err.getvalue())


if __name__ == "__main__":
    unittest.main()
