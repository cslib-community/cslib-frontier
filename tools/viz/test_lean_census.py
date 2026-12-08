# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for `tools/viz/lean_census.py` cache-loading and subprocess timeout hardening."""

from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock
import urllib.error

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import github_prs  # noqa: E402
import lean_census as lc  # noqa: E402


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
    def test_missing_or_empty_source_returns_empty(self) -> None:
        self.assertEqual(lc.load_previous(None), [])
        self.assertEqual(lc.load_previous(""), [])
        with tempfile.TemporaryDirectory() as tmp:
            self.assertEqual(lc.load_previous(str(Path(tmp) / "missing.json")), [])

    def test_valid_local_series_returns_entries(self) -> None:
        entries = [{"date": "2026-12-01", "sha": "a" * 40, "time": 1}]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "lean-history.json"
            path.write_text(json.dumps({"entries": entries}), encoding="utf-8")
            self.assertEqual(lc.load_previous(str(path)), entries)

    def test_corrupt_non_utf8_non_dict_or_missing_entries_local_file_fails_closed(self) -> None:
        cases = (
            ("empty", b""),
            ("non-utf8", b"\x80\x81\x82"),
            ("invalid-json", b"{\"entries\": ["),
            ("list-not-dict", b"[]"),
            ("scalar-json", b"42"),
            ("missing-entries", b"{}"),
            ("entries-not-list", b"{\"entries\": {\"a\": 1}}"),
            ("entries-non-dict-item", b"{\"entries\": [123]}"),
        )
        with tempfile.TemporaryDirectory() as tmp:
            for label, raw in cases:
                with self.subTest(case=label):
                    path = Path(tmp) / f"{label}.json"
                    path.write_bytes(raw)
                    with self.assertRaises(ValueError):
                        lc.load_previous(str(path))

    def test_unreadable_local_directory_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(RuntimeError):
                lc.load_previous(tmp)

    def test_http_404_returns_empty_and_corrupt_or_500_fails_closed(self) -> None:
        url = "https://example.test/lean-history.json"
        not_found = urllib.error.HTTPError(url, 404, "Not Found", {}, None)
        with mock.patch.object(lc.urllib.request, "urlopen", side_effect=not_found):
            self.assertEqual(lc.load_previous(url), [])

        for label, raw in (
            ("html-error-page", b"<html><body>502 Bad Gateway</body></html>"),
            ("non-utf8", b"\x80\x81\x82"),
            ("invalid-json", b"{bad"),
            ("non-dict", b"[]"),
            ("missing-entries", b"{}"),
            ("bad-entry", b"{\"entries\": [\"x\"]}"),
        ):
            with self.subTest(case=label):
                with mock.patch.object(
                    lc.urllib.request,
                    "urlopen",
                    side_effect=lambda *_a, _b=raw, **_kw: _FakeResponse(_b),
                ), mock.patch.object(github_prs.time, "sleep"), \
                        contextlib.redirect_stderr(io.StringIO()), \
                        self.assertRaises(ValueError):
                    lc.load_previous(url)

        server_err = urllib.error.HTTPError(url, 500, "Server Error", {}, None)
        with mock.patch.object(lc.urllib.request, "urlopen", side_effect=server_err), \
                mock.patch.object(github_prs.time, "sleep"), \
                contextlib.redirect_stderr(io.StringIO()), \
                self.assertRaises(urllib.error.HTTPError):
            lc.load_previous(url)


class SubprocessTimeoutTests(unittest.TestCase):
    def setUp(self) -> None:
        self._saved_registry = (lc._registry, lc._registry_ok)
        lc._registry, lc._registry_ok = None, False

    def tearDown(self) -> None:
        lc._registry, lc._registry_ok = self._saved_registry

    def test_registered_results_passes_timeout_and_handles_timeout_and_malformed_json(self) -> None:
        ok = subprocess.CompletedProcess(["python3"], 0, stdout='{"results": [{"id": "r1"}]}', stderr="")
        with mock.patch.object(lc.subprocess, "run", return_value=ok) as run_mock:
            self.assertEqual(lc.registered_results(Path(".")), [{"id": "r1"}])
            self.assertTrue(lc.registry_available())
        self.assertEqual(run_mock.call_args.kwargs.get("timeout"), lc.REGISTRY_TIMEOUT)

        # Timeout degrades cleanly when require=False and exits when require=True.
        lc._registry, lc._registry_ok = None, False
        err = io.StringIO()
        timeout_exc = subprocess.TimeoutExpired(["python3"], lc.REGISTRY_TIMEOUT)
        with mock.patch.object(lc.subprocess, "run", side_effect=timeout_exc), \
                contextlib.redirect_stderr(err):
            self.assertEqual(lc.registered_results(Path("."), require=False), [])
            self.assertFalse(lc.registry_available())
        self.assertIn("timed out", err.getvalue())

        lc._registry, lc._registry_ok = None, False
        with mock.patch.object(lc.subprocess, "run", side_effect=timeout_exc), \
                self.assertRaises(SystemExit) as ctx:
            lc.registered_results(Path("."), require=True)
        self.assertIn("timed out", str(ctx.exception))

        # Malformed stdout JSON degrades cleanly when require=False and exits when require=True.
        lc._registry, lc._registry_ok = None, False
        bad = subprocess.CompletedProcess(["python3"], 0, stdout="{not json", stderr="")
        err2 = io.StringIO()
        with mock.patch.object(lc.subprocess, "run", return_value=bad), \
                contextlib.redirect_stderr(err2):
            self.assertEqual(lc.registered_results(Path("."), require=False), [])
            self.assertFalse(lc.registry_available())
        self.assertIn("malformed output", err2.getvalue())

        lc._registry, lc._registry_ok = None, False
        with mock.patch.object(lc.subprocess, "run", return_value=bad), \
                self.assertRaises(SystemExit):
            lc.registered_results(Path("."), require=True)

    def test_compile_census_passes_timeouts_to_all_three_subprocesses(self) -> None:
        calls: list[tuple[list[str], int | None]] = []
        with tempfile.TemporaryDirectory() as tmp:
            fake_here = Path(tmp)
            (fake_here / "LeanDecls.lean").write_text("-- dummy\n", encoding="utf-8")

            def fake_run(cmd, **kwargs):
                calls.append((list(cmd), kwargs.get("timeout")))
                if "--print-prefix" in cmd:
                    return subprocess.CompletedProcess(cmd, 0, stdout=f"{tmp}/toolchain\n", stderr="")
                if "-o" in cmd:
                    out_path = Path(cmd[cmd.index("-o") + 1])
                    out_path.write_bytes(b"bin")
                return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

            with mock.patch.object(lc, "HERE", fake_here), \
                    mock.patch.object(lc.subprocess, "run", side_effect=fake_run):
                exe = lc.compile_census(fake_here)
            self.assertTrue(exe.exists())
        self.assertEqual(len(calls), 3)
        self.assertEqual(calls[0][1], lc.LEAN_PREFIX_TIMEOUT)
        self.assertEqual(calls[1][1], lc.COMPILE_TIMEOUT)
        self.assertEqual(calls[2][1], lc.COMPILE_TIMEOUT)

    def test_run_passes_timeout_and_exits_cleanly_on_timeout(self) -> None:
        ok = subprocess.CompletedProcess(
            ["lake"], 0, stdout='{"modules": {}, "missing": []}\n', stderr=""
        )
        with mock.patch.object(lc, "compile_census", return_value=Path("/tmp/fake_census")), \
                mock.patch.object(lc.subprocess, "run", return_value=ok) as run_mock:
            report = lc.run(Path("."), Path("."), ["CslibFrontier.Init"], [])
        self.assertEqual(report, {"modules": {}, "missing": []})
        self.assertEqual(run_mock.call_args.kwargs.get("timeout"), lc.CENSUS_TIMEOUT)

        timeout_exc = subprocess.TimeoutExpired(["lake"], lc.CENSUS_TIMEOUT)
        with mock.patch.object(lc, "compile_census", return_value=Path("/tmp/fake_census")), \
                mock.patch.object(lc.subprocess, "run", side_effect=timeout_exc), \
                self.assertRaises(SystemExit) as ctx:
            lc.run(Path("."), Path("."), ["CslibFrontier.Init"], [])
        self.assertIn("timed out", str(ctx.exception))


if __name__ == "__main__":
    unittest.main()
