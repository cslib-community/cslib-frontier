# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for scripts/ci/runner_disk.py."""

from __future__ import annotations

from collections import namedtuple
import contextlib
import io
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.ci import runner_disk  # noqa: E402

GIB = 2**30
Usage = namedtuple("Usage", ["total", "used", "free"])


class RunnerDiskTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="runner-disk-test-")
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.runner_temp = self.tmp / "runner-temp"
        self.runner_temp.mkdir()
        self.sample_dir = self.runner_temp / "lean-disk-sample"
        self.summary = self.tmp / "step-summary.md"

    def test_free_bytes_reads_root_disk_usage(self) -> None:
        with mock.patch.object(
            runner_disk.shutil, "disk_usage", return_value=Usage(100, 40, 60)
        ) as usage:
            self.assertEqual(runner_disk.free_bytes(), 60)
        usage.assert_called_once_with("/")

    def test_record_updates_minimum_atomically_only_when_lower(self) -> None:
        self.sample_dir.mkdir()
        low = self.sample_dir / "minimum"
        low.write_text(str(10 * GIB), encoding="utf-8")

        # Higher or equal readings leave `minimum` untouched and leave no `.tmp` file.
        for reading in (12 * GIB, 10 * GIB):
            with mock.patch.object(runner_disk, "free_bytes", return_value=reading):
                runner_disk.record(self.sample_dir)
            self.assertEqual(int(low.read_text(encoding="utf-8")), 10 * GIB)
            self.assertFalse((self.sample_dir / "minimum.tmp").exists())

        # Lower reading replaces `minimum` atomically via `minimum.tmp`.
        with mock.patch.object(runner_disk, "free_bytes", return_value=7 * GIB):
            runner_disk.record(self.sample_dir)
        self.assertEqual(int(low.read_text(encoding="utf-8")), 7 * GIB)
        self.assertFalse((self.sample_dir / "minimum.tmp").exists())

    def test_start_initializes_directory_and_spawns_detached_sampler(self) -> None:
        env = {"RUNNER_TEMP": str(self.runner_temp)}
        with mock.patch.dict(os.environ, env, clear=False), \
                mock.patch.object(runner_disk, "free_bytes", return_value=20 * GIB), \
                mock.patch.object(runner_disk.subprocess, "Popen") as popen:
            runner_disk.main(["start"])

        self.assertEqual((self.sample_dir / "initial").read_text(encoding="utf-8"), str(20 * GIB))
        self.assertEqual((self.sample_dir / "minimum").read_text(encoding="utf-8"), str(20 * GIB))
        self.assertFalse((self.sample_dir / "stop").exists())
        popen.assert_called_once_with(
            [sys.executable, runner_disk.__file__, "sample"],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            start_new_session=True,
        )

    def test_start_is_idempotent_on_shared_runner_temp_rerun(self) -> None:
        # Simulate an earlier completed run in the same RUNNER_TEMP (existing dir + stale `stop`).
        self.sample_dir.mkdir()
        (self.sample_dir / "initial").write_text(str(5 * GIB), encoding="utf-8")
        (self.sample_dir / "minimum").write_text(str(3 * GIB), encoding="utf-8")
        (self.sample_dir / "stop").touch()

        env = {"RUNNER_TEMP": str(self.runner_temp)}
        with mock.patch.dict(os.environ, env, clear=False), \
                mock.patch.object(runner_disk, "free_bytes", return_value=18 * GIB), \
                mock.patch.object(runner_disk.subprocess, "Popen") as popen:
            runner_disk.main(["start"])

        self.assertEqual((self.sample_dir / "initial").read_text(encoding="utf-8"), str(18 * GIB))
        self.assertEqual((self.sample_dir / "minimum").read_text(encoding="utf-8"), str(18 * GIB))
        self.assertFalse((self.sample_dir / "stop").exists())
        popen.assert_called_once()

    def test_start_creates_missing_runner_temp_parent(self) -> None:
        missing_parent = self.tmp / "nested" / "runner-temp"
        env = {"RUNNER_TEMP": str(missing_parent)}
        with mock.patch.dict(os.environ, env, clear=False), \
                mock.patch.object(runner_disk, "free_bytes", return_value=12 * GIB), \
                mock.patch.object(runner_disk.subprocess, "Popen"):
            runner_disk.main(["start"])
        self.assertTrue((missing_parent / "lean-disk-sample" / "initial").is_file())

    def test_sample_loops_until_stop_file_appears_and_tracks_lowest_reading(self) -> None:
        self.sample_dir.mkdir()
        (self.sample_dir / "minimum").write_text(str(15 * GIB), encoding="utf-8")
        readings = iter([14 * GIB, 9 * GIB, 11 * GIB])
        sleeps: list[float] = []

        def fake_sleep(seconds: float) -> None:
            sleeps.append(seconds)
            if len(sleeps) >= 3:
                (self.sample_dir / "stop").touch()

        env = {"RUNNER_TEMP": str(self.runner_temp)}
        with mock.patch.dict(os.environ, env, clear=False), \
                mock.patch.object(runner_disk, "free_bytes", side_effect=lambda: next(readings)), \
                mock.patch.object(runner_disk.time, "sleep", side_effect=fake_sleep):
            runner_disk.main(["sample"])

        self.assertEqual(sleeps, [5, 5, 5])
        self.assertEqual(
            int((self.sample_dir / "minimum").read_text(encoding="utf-8")), 9 * GIB
        )

    def test_sample_exits_immediately_when_stop_already_exists(self) -> None:
        self.sample_dir.mkdir()
        (self.sample_dir / "stop").touch()
        env = {"RUNNER_TEMP": str(self.runner_temp)}
        with mock.patch.dict(os.environ, env, clear=False), \
                mock.patch.object(runner_disk, "record") as rec, \
                mock.patch.object(runner_disk.time, "sleep") as sleep:
            runner_disk.main(["sample"])
        rec.assert_not_called()
        sleep.assert_not_called()

    def test_report_touches_stop_and_appends_summary_using_overall_minimum(self) -> None:
        self.summary.write_text("Prior summary line.\n", encoding="utf-8")
        env = {
            "RUNNER_TEMP": str(self.runner_temp),
            "GITHUB_STEP_SUMMARY": str(self.summary),
        }
        # Case 1: sampled minimum (12.5 GiB) is lower than final reading (15.0 GiB).
        self.sample_dir.mkdir()
        (self.sample_dir / "initial").write_text(str(20 * GIB), encoding="utf-8")
        (self.sample_dir / "minimum").write_text(str(int(12.5 * GIB)), encoding="utf-8")
        with mock.patch.dict(os.environ, env, clear=False), \
                mock.patch.object(runner_disk, "free_bytes", return_value=15 * GIB):
            runner_disk.main(["report"])

        self.assertTrue((self.sample_dir / "stop").exists())
        text = self.summary.read_text(encoding="utf-8")
        self.assertTrue(text.startswith("Prior summary line.\n"))
        self.assertIn(
            "Lean runner disk after setup: 20.0 GiB free. "
            "Minimum sampled free space: 12.5 GiB. "
            "Largest sampled decrease: 7.5 GiB (five-second samples).",
            text,
        )

        # Case 2: final reading (10.0 GiB) is lower than sampled minimum (12.5 GiB).
        with mock.patch.dict(os.environ, env, clear=False), \
                mock.patch.object(runner_disk, "free_bytes", return_value=10 * GIB):
            runner_disk.main(["report"])
        text = self.summary.read_text(encoding="utf-8")
        self.assertIn(
            "Lean runner disk after setup: 20.0 GiB free. "
            "Minimum sampled free space: 10.0 GiB. "
            "Largest sampled decrease: 10.0 GiB (five-second samples).",
            text,
        )

    def test_main_reads_sys_argv_and_rejects_invalid_modes(self) -> None:
        # Invalid CLI arguments raise ValueError even when RUNNER_TEMP is unset.
        clean_env = {k: v for k, v in os.environ.items() if k != "RUNNER_TEMP"}
        with mock.patch.dict(os.environ, clean_env, clear=True):
            with mock.patch.object(sys, "argv", ["runner_disk.py", "bogus"]):
                with self.assertRaisesRegex(ValueError, "Unknown measurement mode: bogus"):
                    runner_disk.main()
            with self.assertRaisesRegex(ValueError, "Expected one measurement mode"):
                runner_disk.main([])
            with self.assertRaisesRegex(ValueError, "Expected one measurement mode"):
                runner_disk.main(["start", "extra"])

    def test_report_without_prior_start_degrades_cleanly(self) -> None:
        env = {
            "RUNNER_TEMP": str(self.runner_temp),
            "GITHUB_STEP_SUMMARY": str(self.summary),
        }
        err = io.StringIO()
        with mock.patch.dict(os.environ, env, clear=False), contextlib.redirect_stderr(err):
            runner_disk.main(["report"])
        self.assertIn("skipping report", err.getvalue())
        self.assertIn("does not exist", err.getvalue())
        self.assertFalse(self.sample_dir.exists())
        self.assertFalse(self.summary.exists())

    def test_report_with_missing_empty_or_corrupt_sample_files_degrades_cleanly(self) -> None:
        cases = (
            ("missing-initial", None, str(10 * GIB)),
            ("missing-minimum", str(10 * GIB), None),
            ("empty-initial", "", str(10 * GIB)),
            ("corrupt-minimum", str(10 * GIB), "not-an-int"),
            ("negative-initial", "-5", str(10 * GIB)),
        )
        env = {
            "RUNNER_TEMP": str(self.runner_temp),
            "GITHUB_STEP_SUMMARY": str(self.summary),
        }
        for label, init_val, min_val in cases:
            with self.subTest(case=label):
                for name in ("initial", "minimum", "stop"):
                    (self.sample_dir / name).unlink(missing_ok=True)
                self.sample_dir.mkdir(exist_ok=True)
                if init_val is not None:
                    (self.sample_dir / "initial").write_text(init_val, encoding="utf-8")
                if min_val is not None:
                    (self.sample_dir / "minimum").write_text(min_val, encoding="utf-8")
                err = io.StringIO()
                with mock.patch.dict(os.environ, env, clear=False), contextlib.redirect_stderr(err):
                    runner_disk.main(["report"])
                self.assertTrue((self.sample_dir / "stop").exists())
                self.assertIn("skipping report", err.getvalue())
                self.assertFalse(self.summary.exists())

    def test_report_without_step_summary_env_degrades_cleanly(self) -> None:
        self.sample_dir.mkdir()
        (self.sample_dir / "initial").write_text(str(20 * GIB), encoding="utf-8")
        (self.sample_dir / "minimum").write_text(str(15 * GIB), encoding="utf-8")
        clean_env = {k: v for k, v in os.environ.items() if k != "GITHUB_STEP_SUMMARY"}
        clean_env["RUNNER_TEMP"] = str(self.runner_temp)
        err = io.StringIO()
        with mock.patch.dict(os.environ, clean_env, clear=True), \
                mock.patch.object(runner_disk, "free_bytes", return_value=14 * GIB), \
                contextlib.redirect_stderr(err):
            runner_disk.main(["report"])
        self.assertTrue((self.sample_dir / "stop").exists())
        self.assertIn("GITHUB_STEP_SUMMARY is not set", err.getvalue())

    def test_record_recovers_from_missing_empty_corrupt_or_negative_minimum(self) -> None:
        for label, content in (
            ("missing", None),
            ("empty", ""),
            ("corrupt", "garbage\n"),
            ("negative", "-100"),
        ):
            with self.subTest(case=label):
                self.sample_dir.mkdir(exist_ok=True)
                low = self.sample_dir / "minimum"
                if content is None:
                    low.unlink(missing_ok=True)
                else:
                    low.write_text(content, encoding="utf-8")
                err = io.StringIO()
                with mock.patch.object(runner_disk, "free_bytes", return_value=9 * GIB), \
                        contextlib.redirect_stderr(err):
                    runner_disk.record(self.sample_dir)
                self.assertEqual(int(low.read_text(encoding="utf-8")), 9 * GIB)
                self.assertFalse((self.sample_dir / "minimum.tmp").exists())
                self.assertIn("resetting missing or corrupt", err.getvalue())


if __name__ == "__main__":
    unittest.main()
