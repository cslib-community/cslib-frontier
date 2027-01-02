"""Tests for the published-cache signal."""

import contextlib
import io
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import queue_status as qs

BASE = "b" * 40


class QueueStatusTests(unittest.TestCase):
    def test_probe_requires_a_mapping_row_and_bounds_the_read(self):
        header = b'"2026-03-17"\n'
        row = b'["0000000000000001","deadbeefdeadbeef.ltar"]'
        for content, expected in ((header + row + b"\n", True), (header + row, False),
                                  (b'"future"\n' + row + b"\n", False), (header + b"{}\n", False),
                                  (header + b'["input","danger"]\n', False), (b"", False)):
            with self.subTest(content=content), mock.patch.object(qs, "urlopen") as open_url:
                response = open_url.return_value.__enter__.return_value
                response.status = 206
                response.geturl.return_value = "https://example.test/rev.jsonl"
                response.read.return_value = content
                self.assertEqual(qs.published("https://example.test/rev.jsonl"), expected)
                response.read.assert_called_once_with(1024)
                request = open_url.call_args.args[0]
                self.assertEqual(request.get_header("Range"), "bytes=0-1023")

    def test_pin_wait_uses_landed_toolchain_and_configured_mirrors(self):
        with mock.patch.dict(os.environ, {"COMPLEXITYLIB_CACHE_URLS": "https://a https://b"},
                             clear=True), mock.patch.object(qs.cr, "out", return_value="owner/tc:v1") as git, \
             mock.patch.object(qs, "published", side_effect=[OSError("offline"), False, True]) as probe, \
             mock.patch.object(qs, "compatible_main_pushes", return_value=[]), \
             mock.patch.object(qs.time, "sleep") as sleep, contextlib.redirect_stdout(io.StringIO()):
            self.assertTrue(qs.pin_ready(Path("."), qs.gh_records.REPO, BASE, 2))
            git.assert_called_once_with(Path("."), "show", BASE + ":lean-toolchain")
            path = f"/r0/{qs.restore.SCOPE}/tc/owner--tc---v1/{BASE}.jsonl"
            self.assertEqual(probe.call_args_list, [mock.call(u + path) for u in
                                                    ("https://a", "https://b", "https://a")])
            sleep.assert_called_once_with(60)

    def test_coalesced_pin_only_accepts_a_first_parent_descendant_with_matching_inputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            def git(*args):
                return subprocess.check_output(["git", "-c", "user.name=t", "-c", "user.email=t@x",
                                                *args], cwd=root, text=True).strip()
            def commit(name, path):
                (root / path).write_text(name)
                git("add", ".")
                git("commit", "-qm", name)
                return git("rev-parse", "HEAD")
            git("init", "-q", "-b", "main")
            before = commit("initial", "lean-toolchain")
            pin = commit("landed", "lake-manifest.json")
            eligible = commit("doc", "readme")
            wrong = commit("changed", "lakefile.toml")
            git("switch", "-q", "--detach", before)
            commit("other", "extra")
            git("merge", "-q", "--no-ff", pin, "-m", "pin only via second parent")
            side = git("rev-parse", "HEAD")
            runs = {"workflow_runs": [{"head_sha": sha} for sha in (wrong, side, eligible, pin, before)]}
            with mock.patch.object(qs.cache_handoff, "gh_get", return_value=runs), \
                 mock.patch.object(qs, "fetch_objects"):
                self.assertEqual(list(qs.compatible_main_pushes(root, qs.gh_records.REPO, pin)), [eligible])
            with mock.patch.dict(os.environ, {"COMPLEXITYLIB_CACHE_URL": "https://a"}, clear=True), \
                 mock.patch.object(qs, "compatible_main_pushes", return_value=[eligible]), \
                 mock.patch.object(qs, "published_origin", side_effect=[False, True]) as probe, \
                 contextlib.redirect_stdout(io.StringIO()):
                self.assertTrue(qs.pin_ready(root, qs.gh_records.REPO, pin, 0))
                self.assertEqual([c.args[2] for c in probe.call_args_list], [pin, eligible])

    def test_exit_status_says_whether_the_cache_is_published(self):
        for available in (False, True):
            with self.subTest(available=available), mock.patch.object(qs, "fetch_objects"), \
                 mock.patch.object(qs, "pin_ready", return_value=available):
                self.assertEqual(qs.main(["cache-ready", BASE]), 0 if available else 1)
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(qs.main(["cache-ready", "main"]), 2)


if __name__ == "__main__":
    unittest.main()
