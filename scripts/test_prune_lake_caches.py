"""Tests for deleting superseded `.lake` entries from the Actions cache."""

import io
import subprocess
import unittest
from contextlib import redirect_stdout
from unittest import mock

from scripts.ci import prune_lake_caches as prune

KEEP = "lake-packages-0-Linux-X64-tc-manifest"
SNAPSHOT = "lake-build-0-Linux-X64-tc-manifest-bbb"
CACHES = "repos/owner/repo/actions/caches"


def entry(number, key, ref=prune.REF):
    return {"id": number, "key": key, "ref": ref, "size_in_bytes": 2 ** 30}


ENTRIES = [
    entry(1, KEEP),
    entry(2, "lake-build-0-Linux-X64-tc-manifest-aaa"),
    entry(3, "lake-packages-0-Linux-X64-tc-oldmanifest"),
    entry(4, "lake-0-Linux-X64-tc-manifest-ccc"),
    entry(5, "elan-Linux-X64-tc"),
    entry(6, "lake-build-0-Linux-X64-tc-manifest-ddd", ref="refs/pull/7/merge"),
    entry(7, SNAPSHOT),
]


class PruneTests(unittest.TestCase):
    def run_main(self, *, keep=KEEP, snapshot=SNAPSHOT, fail=None, entries=ENTRIES):
        self.calls = []

        def gh(endpoint, *, method="GET", items=None):
            self.calls.append((method, endpoint))
            if method == "GET":
                return entries
            if endpoint == f"{CACHES}/{fail}":
                raise subprocess.CalledProcessError(1, "gh", stderr="HTTP 500")

        env = {"GITHUB_REPOSITORY": "owner/repo", "PACKAGES_KEY": keep,
               "SNAPSHOT_KEY": snapshot}
        out = io.StringIO()
        with mock.patch.object(prune, "gh", gh), mock.patch.dict("os.environ", env), \
                redirect_stdout(out):
            return prune.main(), out.getvalue()

    def test_deletes_the_lake_entries_of_main_except_the_two_kept_ones(self):
        status, _ = self.run_main()
        self.assertEqual(status, 0)
        self.assertEqual(self.calls, [
            ("GET", f"{CACHES}?ref=refs/heads/main&key=lake-&per_page=100"),
            *(("DELETE", f"{CACHES}/{number}") for number in (2, 3, 4))])

    def test_a_failed_deletion_does_not_stop_the_others(self):
        status, out = self.run_main(fail=3)
        self.assertEqual(status, 1)
        self.assertEqual(len(self.calls), 4)
        self.assertIn(
            "::warning::could not delete lake-packages-0-Linux-X64-tc-oldmanifest: HTTP 500", out)

    def test_deletes_nothing_unless_the_new_snapshot_is_listed(self):
        for entries in (ENTRIES[:-1], [*ENTRIES[:-1], entry(7, SNAPSHOT, ref="refs/pull/7/merge")]):
            with self.subTest(entries=len(entries)):
                status, out = self.run_main(entries=entries)
                self.assertEqual(status, 1)
                self.assertEqual([method for method, _ in self.calls], ["GET"])
                self.assertIn(
                    f"::warning::{SNAPSHOT} is not in the Actions cache; nothing deleted", out)

    def test_refuses_keys_of_the_wrong_kind(self):
        for keys, message in (({"keep": "lake-"}, "PACKAGES_KEY is not a packages key"),
                              ({"snapshot": ""}, "SNAPSHOT_KEY is not a build key"),
                              ({"snapshot": KEEP}, "SNAPSHOT_KEY is not a build key")):
            with self.subTest(keys=keys), self.assertRaisesRegex(SystemExit, message):
                self.run_main(**keys)
            self.assertEqual(self.calls, [])


if __name__ == "__main__":
    unittest.main()
