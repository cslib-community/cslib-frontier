"""Tests for deleting superseded `.lake` entries from the Actions cache."""

import io
import subprocess
import unittest
from contextlib import redirect_stdout
from unittest import mock

from scripts.ci import prune_lake_caches as prune

KEEP = "lake-packages-0-Linux-X64-tc-manifest"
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
]


class PruneTests(unittest.TestCase):
    def run_main(self, *, keep=KEEP, fail=None):
        self.calls = []

        def gh(endpoint, *, method="GET", items=None):
            self.calls.append((method, endpoint))
            if method == "GET":
                return ENTRIES
            if endpoint == f"{CACHES}/{fail}":
                raise subprocess.CalledProcessError(1, "gh", stderr="HTTP 500")

        env = {"GITHUB_REPOSITORY": "owner/repo", "KEEP_KEY": keep}
        out = io.StringIO()
        with mock.patch.object(prune, "gh", gh), mock.patch.dict("os.environ", env), \
                redirect_stdout(out):
            return prune.main(), out.getvalue()

    def test_deletes_the_lake_entries_of_main_except_the_kept_one(self):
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

    def test_refuses_a_keep_key_that_is_not_a_packages_key(self):
        with self.assertRaisesRegex(SystemExit, "KEEP_KEY is not a packages key"):
            self.run_main(keep="lake-")
        self.assertEqual(self.calls, [])


if __name__ == "__main__":
    unittest.main()
