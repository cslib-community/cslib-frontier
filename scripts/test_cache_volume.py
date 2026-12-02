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


def populate(packages: Path) -> None:
    """What the Actions cache restore of `main`'s entry unpacks."""
    (packages / "mathlib/.lake").mkdir(parents=True)
    (packages / "mathlib/Mathlib.olean").write_text("from main")
    (packages / "mathlib/script").write_text("#!/bin/sh\n")
    (packages / "mathlib/script").chmod(0o755)
    (packages / "mathlib/link").symlink_to("Mathlib.olean")


class DigestTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name) / "packages"
        populate(self.root)
        self.digest = cache_volume.digest(self.root)

    def test_equal_trees_have_equal_digests_whatever_their_times(self):
        other = self.root.parent / "other"
        populate(other)
        os.utime(other / "mathlib/Mathlib.olean", (1, 1))
        self.assertEqual(cache_volume.digest(other), self.digest)
        self.assertRegex(self.digest, "^[0-9a-f]{64}$")

    def test_any_change_of_content_names_links_or_executability_changes_the_digest(self):
        olean = self.root / "mathlib/Mathlib.olean"
        changes = {
            "same size and time": lambda: (olean.write_text("from mine"),
                                           os.utime(olean, ns=self.times)),
            "added file": lambda: (self.root / "mathlib/added").write_text(""),
            "added directory": lambda: (self.root / "mathlib/.lake/build").mkdir(),
            "deleted file": olean.unlink,
            "renamed file": lambda: olean.rename(olean.with_name("Other.olean")),
            "executable": lambda: olean.chmod(0o755),
            "link target": lambda: ((self.root / "mathlib/link").unlink(),
                                    (self.root / "mathlib/link").symlink_to("script")),
            "file for link": lambda: ((self.root / "mathlib/link").unlink(),
                                      (self.root / "mathlib/link").write_text("from main")),
        }
        for name, change in changes.items():
            with self.subTest(name):
                shutil.rmtree(self.root)
                populate(self.root)
                status = olean.stat()
                self.times = (status.st_atime_ns, status.st_mtime_ns)
                change()
                self.assertNotEqual(cache_volume.digest(self.root), self.digest)

    def test_the_fallback_without_sha256sum_gives_the_same_digest(self):
        with mock.patch.object(cache_volume.subprocess, "run", side_effect=FileNotFoundError):
            self.assertEqual(cache_volume.digest(self.root), self.digest)

    def test_garbled_or_incomplete_sha256sum_output_is_not_used(self):
        """Parallel `sha256sum` processes that share a pipe interleave their lines."""
        good = cache_volume.hash_files
        for garble in (lambda lines: lines[:-1], lambda lines: [b"  " + lines[0][66:]] + lines[1:],
                       lambda lines: [lines[0][:70]] + lines[1:], lambda lines: lines + lines):
            with mock.patch.object(cache_volume, "hash_files",
                                   lambda root, files: garble(good(root, files))):
                self.assertEqual(cache_volume.digest(self.root), self.digest)

    def test_many_files_hash_the_same_in_parallel_and_in_one_process(self):
        for index in range(600):
            (self.root / f"mathlib/file-{index}").write_text(str(index) * 50)
        parallel = cache_volume.digest(self.root)
        with mock.patch.object(cache_volume.subprocess, "run", side_effect=FileNotFoundError):
            self.assertEqual(cache_volume.digest(self.root), parallel)

    def test_record_reports_a_change_only_when_the_digest_differs_from_the_newest_record(self):
        destination = self.root.parent / "packages-digest/sha256"
        outputs = self.root.parent / "outputs"
        (self.root.parent / "packages-digest").mkdir()
        for before, changed in ((None, "true"), (self.digest + "\n", "false"),
                                ("0" * 64 + "\n", "true"), ("garbage", "true")):
            with self.subTest(before):
                destination.unlink(missing_ok=True)
                if before is not None:
                    destination.write_text(before)
                outputs.write_text("")
                with mock.patch.dict(os.environ, {"GITHUB_OUTPUT": str(outputs)}), \
                        contextlib.redirect_stdout(io.StringIO()):
                    self.assertEqual(cache_volume.record(self.root, destination), 0)
                self.assertEqual(outputs.read_text(), f"changed={changed}\n")
                self.assertEqual(destination.read_text(), self.digest + "\n")
                self.assertEqual(cache_volume.trusted(destination), self.digest)

    def test_only_a_sha256_is_a_trusted_digest(self):
        record = self.root.parent / "sha256"
        self.assertIsNone(cache_volume.trusted(record))
        for text in ("", "abc", "g" * 64, "a" * 63, "a" * 64 + " x"):
            record.write_text(text)
            self.assertIsNone(cache_volume.trusted(record), text)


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
        # `main` recorded the digest of the entry it saved; a merge group restores that record.
        populate(self.root / "main")
        self.record = self.root / "packages-digest/sha256"
        with contextlib.redirect_stdout(io.StringIO()):
            cache_volume.record(self.root / "main", self.record)
        self.environment = {"NSC_CACHE_PATH": str(self.volume), "PACKAGES_KEY": KEY,
                            "GITHUB_OUTPUT": str(self.outputs)}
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
            status = getattr(cache_volume, command)(self.target, self.mounts, self.record)
        self.assertEqual(status, 0)
        self.printed = printed.getvalue()
        return dict(line.split("=", 1) for line in self.outputs.read_text().splitlines())

    def fill(self, restored="true", mounts=None):
        """A job that finds no usable copy: attach, the Actions cache restore, seal."""
        self.assertEqual(self.run_command("attach"), {"attached": "true", "hit": "false"})
        self.assertEqual(self.mounts.calls, ["bind"])
        if restored == "true":
            populate(self.target)
        return self.run_command("seal", mounts, RESTORED=restored)

    def assert_packages_from_main(self):
        self.assertEqual(cache_volume.digest(self.target), self.record.read_text().strip())

    def test_fill_keeps_what_the_actions_cache_restored_and_the_next_job_hits(self):
        self.assertEqual(self.fill(), {"sealed": "true"})
        self.assertEqual(self.mounts.calls, ["unmount", "overlay"])
        self.assert_packages_from_main()
        self.new_job()
        self.assertEqual(self.run_command("attach"), {"attached": "true", "hit": "true"})
        self.assertEqual(self.mounts.calls, ["overlay"])
        self.assert_packages_from_main()

    def test_what_a_job_writes_after_the_seal_is_not_on_the_volume(self):
        """The filling job and a later hit both build with `.lake/packages` detached from the
        volume's copy, so their changes do not reach the next job."""
        self.fill()
        for _ in range(2):
            (self.target / "mathlib/Mathlib.olean").write_text("compiled by a merge group")
            (self.target / "added").write_text("x")
            self.new_job()
            self.assertEqual(self.run_command("attach"), {"attached": "true", "hit": "true"})
            self.assert_packages_from_main()

    def test_a_copy_changed_on_the_volume_is_refilled_from_the_actions_cache(self):
        """Whatever a job did to the volume directly, a later job uses the copy only when its
        contents have the digest that `main` recorded."""
        self.fill()
        olean = self.entry / "mathlib/Mathlib.olean"
        status = olean.stat()
        changes = {
            "content with the same size and time":
                lambda: (olean.write_text("from mine"),
                         os.utime(olean, ns=(status.st_atime_ns, status.st_mtime_ns))),
            "added file": lambda: (self.entry / "mathlib/added").write_text("x"),
            "deleted file": olean.unlink,
            "replaced by a link": lambda: (shutil.rmtree(self.entry),
                                           self.entry.symlink_to(self.root / "main")),
        }
        for name, change in changes.items():
            with self.subTest(name):
                change()
                self.new_job()
                self.assertEqual(self.fill(), {"sealed": "true"})
                self.assertFalse(self.entry.is_symlink())
                self.assert_packages_from_main()
        self.assertIn("mathlib", os.listdir(self.root / "main"))

    def test_packages_that_the_actions_cache_did_not_supply_are_not_kept(self):
        for restored in ("false", ""):
            with self.subTest(restored):
                self.run_command("attach")
                (self.target / "partial").write_text("x")
                self.assertEqual(self.run_command("seal", RESTORED=restored),
                                 {"sealed": "false"})
                self.assertEqual(self.mounts.calls, ["unmount"])
                self.assertFalse(self.entry.exists())
                self.assertEqual(list(self.target.iterdir()), [])
                self.new_job()

    def test_a_stale_record_costs_no_copy_and_ends_when_main_records_again(self):
        """`main` saved the packages entry again after recording the digest. Until its next push
        records the new one, each job uses what it unpacked itself and no later job reuses it."""
        def later_main(packages):
            populate(packages)
            (packages / "mathlib/Mathlib.olean").write_text("from a later main")

        for _ in range(2):
            self.run_command("attach")
            self.assertEqual(self.mounts.calls, ["bind"])
            later_main(self.target)
            self.assertEqual(self.run_command("seal", RESTORED="true"), {"sealed": "false"})
            self.assertEqual(self.mounts.calls, ["unmount", "overlay"])
            self.assertIn("::warning title=Packages digest mismatch::", self.printed)
            self.assertEqual((self.target / "mathlib/Mathlib.olean").read_text(),
                             "from a later main")
            self.new_job()
        later_main(self.root / "later-main")
        with contextlib.redirect_stdout(io.StringIO()):
            cache_volume.record(self.root / "later-main", self.record)
        self.assertEqual(self.run_command("attach"), {"attached": "true", "hit": "true"})
        self.assertEqual((self.target / "mathlib/Mathlib.olean").read_text(), "from a later main")

    def test_other_keys_are_deleted(self):
        self.fill()
        self.new_job()
        other = "lake-packages-0-Linux-X64-abc-new"
        self.assertEqual(self.run_command("attach", PACKAGES_KEY=other),
                         {"attached": "true", "hit": "false"})
        self.assertEqual([path.name for path in self.base.iterdir()], [other])

    def test_no_volume_digest_or_key_or_existing_packages_change_nothing(self):
        missing = {"attached": "false", "hit": "false"}
        self.assertEqual(self.run_command("attach", NSC_CACHE_PATH=""), missing)
        self.assertEqual(self.run_command("attach", NSC_CACHE_PATH=str(self.volume / "none")),
                         missing)
        for key in ("", "lake-build-0", "lake-packages-../x", "lake-packages-a/b"):
            self.assertEqual(self.run_command("attach", PACKAGES_KEY=key), missing)
        (self.target / "mathlib").mkdir(parents=True)
        self.assertEqual(self.run_command("attach"), missing)
        self.new_job()
        digest = self.record.read_text()
        for text in (None, "", "not a digest"):
            self.record.unlink()
            if text is not None:
                self.record.write_text(text)
            self.assertEqual(self.run_command("attach"), missing)
            self.assertIn("no packages digest from `main`", self.printed)
            self.record.write_text(digest)
        self.assertEqual(self.mounts.calls, [])
        self.assertFalse(self.base.exists())
        self.assertEqual(self.run_command("seal", NSC_CACHE_PATH=""), {"sealed": "false"})
        self.assertEqual(self.mounts.calls, [])

    def test_a_failed_mount_on_attach_leaves_the_job_to_the_actions_cache(self):
        self.fill()
        for step in ("overlay", "bind"):
            with self.subTest(step):
                if step == "bind":
                    shutil.rmtree(self.entry)
                self.new_job()
                self.assertEqual(self.run_command("attach", FakeMounts(fail={step})),
                                 {"attached": "false", "hit": "false"})
                self.assertIn("::warning title=Cache volume not attached::", self.printed)
                self.assertEqual(list(self.target.iterdir()), [])

    def test_a_failed_overlay_on_seal_copies_the_restored_packages(self):
        self.assertEqual(self.fill(mounts=FakeMounts(fail={"overlay"})), {"sealed": "false"})
        self.assertEqual(self.mounts.calls, ["unmount", "overlay", "copy"])
        self.assert_packages_from_main()

    def test_a_copy_that_cannot_be_unmounted_is_reported(self):
        self.assertEqual(self.fill(mounts=FakeMounts(fail={"unmount"})), {"sealed": "false"})
        self.assertIn("::warning title=Cache volume not sealed::", self.printed)


if __name__ == "__main__":
    unittest.main()
