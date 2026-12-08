# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Hardening regression tests for `full_check.py`, `check.sh`, `setup-gcs.sh`, and `get.sh`."""

from __future__ import annotations

import io
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[1]
SCRIPTS = REPO / "scripts"
if str(SCRIPTS) not in sys.path:
    sys.path.insert(0, str(SCRIPTS))

import full_check as full  # noqa: E402


class FullCheckCleanupTests(unittest.TestCase):
    def test_run_steps_cleans_up_log_dir_on_keyboard_interrupt_and_exception(self) -> None:
        for exc in (KeyboardInterrupt(), RuntimeError("boom")):
            for fail_first in (False, True):
                with self.subTest(exc=type(exc).__name__, fail_first=fail_first):
                    out = io.StringIO()
                    with tempfile.TemporaryDirectory() as temp, \
                         patch.object(full.tempfile, "tempdir", temp):
                        root = Path(temp) / "checkout"
                        root.mkdir()
                        real_run = full.run_logged
                        calls = 0

                        def side_effect(*args, **kwargs):
                            nonlocal calls
                            calls += 1
                            if fail_first and calls == 1:
                                return real_run(*args, **kwargs)
                            raise exc

                        steps = (
                            (full.Step("first", ("false",)), full.Step("second", ("true",)))
                            if fail_first
                            else (full.Step("only", ("true",)),)
                        )
                        with patch.object(full, "run_logged", side_effect=side_effect):
                            with self.assertRaises(type(exc)):
                                full.run_steps(steps, "origin/main", root=root, out=out)
                        leftover = list(Path(temp).glob("cslib-frontier-check.*"))
                        self.assertEqual(leftover, [])


@unittest.skipUnless(os.name == "posix" and shutil.which("bash"), "needs POSIX bash")
class CheckShTrapTests(unittest.TestCase):
    def _make_stub_checkout(self, root: Path, manual_body: str, ensure_body: str = "exit 0\n") -> None:
        (root / "scripts" / "cache").mkdir(parents=True)
        shutil.copy2(REPO / "scripts/check.sh", root / "scripts/check.sh")
        (root / "scripts/check_operator_manual.py").write_text(manual_body)
        (root / "scripts/test_operator_manual.py").write_text("raise SystemExit(0)\n")
        (root / "scripts/check_vm_map_count.py").write_text("raise SystemExit(0)\n")
        (root / "scripts/quick_check.py").write_text("raise SystemExit(0)\n")
        (root / "scripts/full_check.py").write_text("raise SystemExit(0)\n")
        ensure = root / "scripts/cache/ensure.sh"
        ensure.write_text("#!/usr/bin/env bash\n" + ensure_body)
        ensure.chmod(0o755)

    def test_check_sh_signal_interrupt_cleans_up_temp_dir(self) -> None:
        for sig in (signal.SIGTERM, signal.SIGINT):
            with self.subTest(sig=sig.name), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp) / "repo"
                tmpdir = Path(tmp) / "tmp"
                tmpdir.mkdir()
                ready = Path(tmp) / "ready"
                self._make_stub_checkout(
                    root,
                    f"from pathlib import Path\nimport time\n"
                    f"Path({str(ready)!r}).touch()\n"
                    f"time.sleep(30)\n",
                )
                env = {**os.environ, "TMPDIR": str(tmpdir)}
                with subprocess.Popen(
                    ["bash", str(root / "scripts/check.sh"), "--quick"],
                    cwd=root,
                    env=env,
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                    start_new_session=True,
                ) as proc:
                    try:
                        deadline = time.monotonic() + 10
                        while not ready.exists():
                            self.assertIsNone(proc.poll(), "check.sh exited before ready marker")
                            self.assertLess(time.monotonic(), deadline, "timed out waiting for ready marker")
                            time.sleep(0.02)
                        os.killpg(proc.pid, sig)
                        proc.wait(timeout=10)
                    finally:
                        if proc.poll() is None:
                            os.killpg(proc.pid, signal.SIGKILL)
                            proc.wait(timeout=5)
                    self.assertEqual(proc.returncode, -sig)
                leftover = list(tmpdir.glob("cslib-frontier-check.*"))
                self.assertEqual(leftover, [])

    def test_check_sh_preserves_logs_on_preflight_failure_and_cleans_on_ensure_failure(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            tmpdir = Path(tmp) / "tmp"
            tmpdir.mkdir()
            self._make_stub_checkout(root, "print('broken manual')\nraise SystemExit(1)\n")
            res = subprocess.run(
                ["bash", str(root / "scripts/check.sh"), "--quick"],
                cwd=root,
                env={**os.environ, "TMPDIR": str(tmpdir)},
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertEqual(res.returncode, 1)
            self.assertIn("Full logs: ", res.stdout)
            leftover = list(tmpdir.glob("cslib-frontier-check.*"))
            self.assertEqual(len(leftover), 1)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            tmpdir = Path(tmp) / "tmp"
            tmpdir.mkdir()
            self._make_stub_checkout(root, "raise SystemExit(0)\n", ensure_body="exit 125\n")
            res = subprocess.run(
                ["bash", str(root / "scripts/check.sh"), "--quick"],
                cwd=root,
                env={**os.environ, "TMPDIR": str(tmpdir)},
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertEqual(res.returncode, 125)
            self.assertEqual(list(tmpdir.glob("cslib-frontier-check.*")), [])


@unittest.skipUnless(os.name == "posix" and shutil.which("bash"), "needs POSIX bash")
class SetupGcsAndGetShHardeningTests(unittest.TestCase):
    FAKE_GCLOUD = r"""#!/usr/bin/env bash
printf 'gcloud %s\n' "$*" >> "$FAKE_LOG"
case "$*" in
  *"storage buckets update"*)
    [ -z "${FAIL_BUCKET_UPDATE:-}" ] || exit 17 ;;
  *"monitoring policies create"*)
    [ -z "${FAIL_POLICY_CREATE:-}" ] || exit 19 ;;
  *"projects describe"*"--format"*) echo 123456789 ;;
  *describe*) exit 1 ;;
  *"channels list"*) ;;
  *"channels create"*) echo "projects/p/notificationChannels/ch1" ;;
esac
exit 0
"""

    def _run_setup(self, *steps: str, **extra_env: str) -> tuple[subprocess.CompletedProcess, str, list[str]]:
        with tempfile.TemporaryDirectory() as directory:
            bin_dir = Path(directory) / "bin"
            bin_dir.mkdir()
            tmpdir = Path(directory) / "tmp"
            tmpdir.mkdir()
            fake = bin_dir / "gcloud"
            fake.write_text(self.FAKE_GCLOUD)
            fake.chmod(0o755)
            log = Path(directory) / "log"
            env = {k: v for k, v in os.environ.items()
                   if k not in {"PROFILE", "BUCKET", "BUMP_BUCKET", "REGION", "BUDGET_USD",
                                "EGRESS_ALERT_GB"}}
            env.update(
                PATH=str(bin_dir) + os.pathsep + env["PATH"],
                TMPDIR=str(tmpdir),
                FAKE_LOG=str(log),
                PROJECT="proj",
                BILLING_ACCOUNT="billing",
                **extra_env,
            )
            res = subprocess.run(
                ["bash", str(REPO / "scripts/cache/setup-gcs.sh"), *steps],
                env=env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            logged = log.read_text() if log.exists() else ""
            leftovers = sorted(p.name for p in tmpdir.iterdir())
            return res, logged, leftovers

    def test_setup_gcs_cleans_mktemp_json_on_gcloud_failure(self) -> None:
        res, _, leftovers = self._run_setup("bucket", FAIL_BUCKET_UPDATE="1")
        self.assertEqual(res.returncode, 17, res.stderr)
        self.assertEqual(leftovers, [], f"leaked lifecycle tempfile: {leftovers}")

        res, _, leftovers = self._run_setup("alert", FAIL_POLICY_CREATE="1")
        self.assertEqual(res.returncode, 19, res.stderr)
        self.assertEqual(leftovers, [], f"leaked alert policy tempfile: {leftovers}")

    def test_setup_gcs_rejects_unknown_or_disallowed_steps_before_running_anything(self) -> None:
        cases = [
            (("bogus",), {}),
            (("../evil",), {}),
            (("bucket;echo_pwned",), {}),
            (("",), {}),
            (("bucket", "bogus"), {}),
            (("project",), {"PROFILE": "bump"}),
            (("budget",), {"PROFILE": "bump"}),
        ]
        for steps, extra_env in cases:
            with self.subTest(steps=steps, env=extra_env):
                res, logged, leftovers = self._run_setup(*steps, **extra_env)
                self.assertEqual(res.returncode, 2, res.stderr)
                self.assertIn("unknown step", res.stderr)
                self.assertEqual(logged, "", "invalid step must not invoke gcloud")
                self.assertEqual(leftovers, [])

    def test_get_sh_disable_cache_restore_is_case_insensitive(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            cache_dir = root / "scripts/cache"
            cache_dir.mkdir(parents=True)
            shutil.copy2(REPO / "scripts/cache/get.sh", cache_dir / "get.sh")
            marker = Path(tmp) / "ran"
            (cache_dir / "get_mathlib.py").write_text(
                f"from pathlib import Path\nPath({str(marker)!r}).write_text('mathlib')\n"
            )
            (cache_dir / "restore.py").write_text("raise SystemExit(0)\n")

            for val in ("1", "true", "TRUE", "True", "TrUe"):
                with self.subTest(disabled=val):
                    marker.unlink(missing_ok=True)
                    res = subprocess.run(
                        ["bash", str(cache_dir / "get.sh")],
                        cwd=root,
                        env={**os.environ, "DISABLE_CACHE_RESTORE": val},
                        capture_output=True,
                        text=True,
                        timeout=30,
                    )
                    self.assertEqual(res.returncode, 0, res.stderr)
                    self.assertFalse(marker.exists(), f"DISABLE_CACHE_RESTORE={val!r} should skip restore")

            for val in ("", "0", "false", "FALSE", "2", "truee"):
                with self.subTest(enabled=val):
                    marker.unlink(missing_ok=True)
                    res = subprocess.run(
                        ["bash", str(cache_dir / "get.sh")],
                        cwd=root,
                        env={**os.environ, "DISABLE_CACHE_RESTORE": val},
                        capture_output=True,
                        text=True,
                        timeout=30,
                    )
                    self.assertEqual(res.returncode, 0, res.stderr)
                    self.assertTrue(marker.exists(), f"DISABLE_CACHE_RESTORE={val!r} should run restore")


if __name__ == "__main__":
    unittest.main()
