"""Tests for scripts/ci/cache_volume.py, with a symbolic link standing in for the bind mount."""
import contextlib
import io
import os
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from scripts.ci import cache_volume

KEY = "lake-packages-0-Linux-X64-abc-def"


def link(source: Path, target: Path) -> None:
    target.rmdir()
    target.symlink_to(source)


class CacheVolumeTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        self.volume = root / "cache"
        self.volume.mkdir()
        self.target = root / "checkout/.lake/packages"
        self.outputs = root / "outputs"
        self.base = self.volume / cache_volume.NAMESPACE
        self.environment = {"NSC_CACHE_PATH": str(self.volume), "PACKAGES_KEY": KEY,
                            "GITHUB_OUTPUT": str(self.outputs), "GITHUB_RUN_ID": "7",
                            "GITHUB_SHA": "cafe"}

    def run_command(self, command, **overrides):
        self.outputs.write_text("")
        environment = {**self.environment, **overrides}
        with mock.patch.dict(os.environ, environment, clear=True), \
                contextlib.redirect_stdout(io.StringIO()) as printed:
            if command == "attach":
                status = cache_volume.attach(self.target, mount=link)
            else:
                status = cache_volume.seal(self.target)
        self.assertEqual(status, 0)
        self.printed = printed.getvalue()
        return dict(line.split("=", 1) for line in self.outputs.read_text().splitlines())

    def test_first_job_fills_and_seals_and_the_next_job_hits(self):
        self.assertEqual(self.run_command("attach"), {"attached": "true", "hit": "false"})
        (self.target / "mathlib").mkdir()
        self.assertTrue((self.base / KEY / "mathlib").is_dir())
        self.run_command("seal")
        self.assertEqual((self.base / (KEY + ".complete")).read_text(), "run 7 at cafe\n")
        self.target.unlink()
        self.assertEqual(self.run_command("attach"), {"attached": "true", "hit": "true"})
        self.assertTrue((self.target / "mathlib").is_dir())

    def test_an_unsealed_directory_is_emptied(self):
        self.run_command("attach")
        (self.target / "partial").mkdir()
        self.target.unlink()
        self.assertEqual(self.run_command("attach"), {"attached": "true", "hit": "false"})
        self.assertEqual(list(self.target.iterdir()), [])

    def test_an_empty_directory_is_not_sealed(self):
        self.run_command("attach")
        self.run_command("seal")
        self.assertFalse((self.base / (KEY + ".complete")).exists())

    def test_seal_requires_the_attached_directory(self):
        self.run_command("attach")
        (self.target / "mathlib").mkdir()
        self.target.unlink()
        self.target.mkdir()
        self.run_command("seal")
        self.assertFalse((self.base / (KEY + ".complete")).exists())

    def test_other_keys_are_deleted(self):
        self.run_command("attach")
        (self.target / "mathlib").mkdir()
        self.run_command("seal")
        self.target.unlink()
        other = "lake-packages-0-Linux-X64-abc-new"
        self.assertEqual(self.run_command("attach", PACKAGES_KEY=other),
                         {"attached": "true", "hit": "false"})
        self.assertEqual([path.name for path in self.base.iterdir()], [other])

    def test_no_volume_bad_key_or_existing_packages_change_nothing(self):
        missing = {"attached": "false", "hit": "false"}
        self.assertEqual(self.run_command("attach", NSC_CACHE_PATH=""), missing)
        self.assertEqual(self.run_command("attach", NSC_CACHE_PATH=str(self.volume / "none")),
                         missing)
        for key in ("", "lake-build-0", "lake-packages-../x", "lake-packages-a/b"):
            self.assertEqual(self.run_command("attach", PACKAGES_KEY=key), missing)
        self.assertFalse(self.base.exists())
        (self.target / "mathlib").mkdir(parents=True)
        self.assertEqual(self.run_command("attach"), missing)
        self.assertFalse(self.base.exists())
        self.run_command("seal")
        self.assertFalse(self.base.exists())

    def test_a_failed_mount_is_reported_as_not_attached(self):
        def fail(source, target):
            raise OSError("mount refused")
        self.outputs.write_text("")
        with mock.patch.dict(os.environ, self.environment, clear=True), \
                contextlib.redirect_stdout(io.StringIO()) as printed:
            self.assertEqual(cache_volume.attach(self.target, mount=fail), 0)
        self.assertEqual(self.outputs.read_text(), "attached=false\nhit=false\n")
        self.assertIn("::warning title=Cache volume not attached::mount refused",
                      printed.getvalue())


if __name__ == "__main__":
    unittest.main()
