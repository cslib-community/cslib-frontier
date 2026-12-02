"""Tests for scripts/ci/cache_volume.py, with plain directories standing in for the mounts."""
import contextlib
import io
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from scripts.ci import cache_volume

KEY = "lake-packages-0-Linux-X64-abc-def"


class FakeMounts:
    """A bind mount is a symbolic link; an overlay is a private copy, so writes stay out of
    the lower directory as they do with the real one."""

    def __init__(self, fail=()):
        self.fail = set(fail)
        self.calls = []

    def call(self, name):
        self.calls.append(name)
        if name in self.fail:
            raise subprocess.CalledProcessError(32, name)

    def bind(self, source, target):
        self.call("bind")
        target.rmdir()
        target.symlink_to(source)

    def unmount(self, target):
        self.call("unmount")
        target.unlink()
        target.mkdir()

    def overlay(self, lower, target):
        self.call("overlay")
        shutil.copytree(lower, target, symlinks=True, dirs_exist_ok=True)

    def copy(self, source, target):
        self.call("copy")
        shutil.copytree(source, target, symlinks=True, dirs_exist_ok=True)


class CacheVolumeTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.volume = self.root / "cache"
        self.volume.mkdir()
        self.outputs = self.root / "outputs"
        self.base = self.volume / cache_volume.NAMESPACE
        self.entry = self.base / KEY
        self.marker = self.base / (KEY + ".complete")
        self.environment = {"NSC_CACHE_PATH": str(self.volume), "PACKAGES_KEY": KEY,
                            "GITHUB_OUTPUT": str(self.outputs), "GITHUB_RUN_ID": "7",
                            "GITHUB_SHA": "cafe"}
        self.jobs = 0
        self.new_job()

    def new_job(self):
        """Each job has its own checkout; only the volume carries over."""
        self.jobs += 1
        self.target = self.root / f"checkout-{self.jobs}/.lake/packages"

    def run_command(self, command, mounts=None, **overrides):
        self.outputs.write_text("")
        self.mounts = mounts or FakeMounts()
        with mock.patch.dict(os.environ, {**self.environment, **overrides}, clear=True), \
                contextlib.redirect_stdout(io.StringIO()) as printed:
            status = getattr(cache_volume, command)(self.target, self.mounts)
        self.assertEqual(status, 0)
        self.printed = printed.getvalue()
        return dict(line.split("=", 1) for line in self.outputs.read_text().splitlines())

    def fill(self, restored="true"):
        """A job that finds no sealed copy: attach, the Actions cache restore, seal."""
        self.assertEqual(self.run_command("attach"), {"attached": "true", "hit": "false"})
        if restored == "true":
            (self.target / "mathlib").mkdir()
            (self.target / "mathlib/Mathlib.olean").write_text("from main")
        return self.run_command("seal", RESTORED=restored)

    def test_fill_seals_what_the_actions_cache_restored_and_the_next_job_hits(self):
        self.assertEqual(self.fill(), {"sealed": "true"})
        self.assertEqual(self.mounts.calls, ["unmount", "overlay"])
        self.assertEqual((self.target / "mathlib/Mathlib.olean").read_text(), "from main")
        self.assertEqual(self.marker.read_text().split()[1:], ["run", "7", "at", "cafe"])
        self.new_job()
        self.assertEqual(self.run_command("attach"), {"attached": "true", "hit": "true"})
        self.assertEqual(self.mounts.calls, ["overlay"])
        self.assertEqual((self.target / "mathlib/Mathlib.olean").read_text(), "from main")

    def test_what_a_job_writes_after_the_seal_is_not_on_the_volume(self):
        """The filling job and a later hit both build with `.lake/packages` detached from the
        volume's copy, so their changes do not reach the next job."""
        self.fill()
        before = cache_volume.listing(self.entry)
        for _ in range(2):
            (self.target / "mathlib/Mathlib.olean").write_text("compiled by a merge group")
            (self.target / "added").write_text("x")
            self.new_job()
            self.assertEqual(self.run_command("attach"), {"attached": "true", "hit": "true"})
            self.assertEqual((self.target / "mathlib/Mathlib.olean").read_text(), "from main")
            self.assertFalse((self.target / "added").exists())
            self.assertEqual(cache_volume.listing(self.entry), before)

    def test_a_copy_that_no_longer_matches_its_seal_is_refilled(self):
        self.fill()
        for change in ("add", "resize", "delete"):
            with self.subTest(change):
                if change == "add":
                    (self.entry / "added").write_text("x")
                elif change == "resize":
                    (self.entry / "mathlib/Mathlib.olean").write_text("changed on the volume")
                else:
                    (self.entry / "mathlib/Mathlib.olean").unlink()
                self.new_job()
                self.assertEqual(self.run_command("attach"), {"attached": "true", "hit": "false"})
                self.assertIn("::warning title=Cache volume discarded::", self.printed)
                self.assertEqual(self.mounts.calls, ["bind"])
                self.assertEqual(list(self.entry.iterdir()), [])
                self.assertFalse(self.marker.exists())
                self.target.unlink()
                self.new_job()
                self.fill()

    def test_packages_that_the_actions_cache_did_not_supply_are_not_kept(self):
        for restored in ("false", ""):
            with self.subTest(restored):
                self.run_command("attach")
                (self.target / "partial").write_text("x")
                self.assertEqual(self.run_command("seal", RESTORED=restored),
                                 {"sealed": "false"})
                self.assertEqual(self.mounts.calls, ["unmount"])
                self.assertFalse(self.entry.exists())
                self.assertFalse(self.marker.exists())
                self.assertEqual(list(self.target.iterdir()), [])
                self.new_job()

    def test_an_unsealed_copy_is_emptied(self):
        self.run_command("attach")
        (self.target / "partial").write_text("x")
        self.new_job()
        self.assertEqual(self.run_command("attach"), {"attached": "true", "hit": "false"})
        self.assertEqual(list(self.target.iterdir()), [])

    def test_other_keys_are_deleted(self):
        self.fill()
        self.new_job()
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
        (self.target / "mathlib").mkdir(parents=True)
        self.assertEqual(self.run_command("attach"), missing)
        self.assertEqual(self.mounts.calls, [])
        self.assertFalse(self.base.exists())
        self.assertEqual(self.run_command("seal", NSC_CACHE_PATH=""), {"sealed": "false"})
        self.assertEqual(self.mounts.calls, [])

    def test_a_failed_mount_on_attach_leaves_the_job_to_the_actions_cache(self):
        self.fill()
        for step in ("overlay", "bind"):
            with self.subTest(step):
                if step == "bind":
                    self.marker.unlink()
                self.new_job()
                self.assertEqual(self.run_command("attach", FakeMounts(fail={step})),
                                 {"attached": "false", "hit": "false"})
                self.assertIn("::warning title=Cache volume not attached::", self.printed)
                self.assertEqual(list(self.target.iterdir()), [])

    def test_a_failed_overlay_on_seal_copies_the_restored_packages(self):
        self.run_command("attach")
        (self.target / "mathlib").mkdir()
        self.assertEqual(self.run_command("seal", FakeMounts(fail={"overlay"}), RESTORED="true"),
                         {"sealed": "true"})
        self.assertEqual(self.mounts.calls, ["unmount", "overlay", "copy"])
        self.assertTrue((self.target / "mathlib").is_dir())
        self.assertTrue(self.marker.is_file())

    def test_a_copy_that_cannot_be_unmounted_is_not_sealed(self):
        self.run_command("attach")
        (self.target / "mathlib").mkdir()
        self.assertEqual(self.run_command("seal", FakeMounts(fail={"unmount"}), RESTORED="true"),
                         {"sealed": "false"})
        self.assertIn("::warning title=Cache volume not sealed::", self.printed)
        self.assertFalse(self.marker.exists())
        self.new_job()
        self.assertEqual(self.run_command("attach"), {"attached": "true", "hit": "false"})


if __name__ == "__main__":
    unittest.main()
