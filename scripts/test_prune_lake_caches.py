"""Tests for deleting superseded `.lake` entries from the Actions cache."""

import io
import subprocess
import unittest
from contextlib import redirect_stderr, redirect_stdout
from unittest import mock

from scripts.ci import prune_lake_caches as prune

KEEP = "lake-packages-0-Linux-X64-tc-manifest"
MAIN = "refs/heads/main"


def entry(number, key, ref=MAIN, created="2026-12-01T10:00:00Z"):
    return {"id": number, "key": key, "ref": ref, "created_at": created, "size_in_bytes": 2 ** 30}


ENTRIES = [
    entry(1, KEEP),
    entry(2, "lake-build-0-Linux-X64-tc-manifest-aaa", created="2026-12-01T12:00:00Z"),
    entry(3, "lake-build-0-Linux-X64-tc-manifest-bbb", created="2026-12-01T11:00:00Z"),
    entry(4, "lake-packages-0-Linux-X64-tc-oldmanifest"),
    entry(5, "lake-0-Linux-X64-tc-manifest-ccc", created="2026-12-01T09:00:00Z"),
    entry(6, "elan-Linux-X64-tc"),
    entry(7, "docgen-db-v1-0-hash-sha-1"),
    entry(8, "lake-build-0-Linux-X64-tc-manifest-ddd", ref="refs/pull/7/merge"),
]


class SupersededTests(unittest.TestCase):
    def test_keeps_the_current_packages_entry_and_other_caches(self):
        self.assertEqual([item["id"] for item in prune.superseded(ENTRIES, KEEP)], [5, 4, 3, 2])

    def test_an_empty_listing_deletes_nothing(self):
        self.assertEqual(prune.superseded([], KEEP), [])


class MainTests(unittest.TestCase):
    def run_main(self, argv, *, keep=KEEP, fail=()):
        calls = []

        def gh(endpoint, *, method="GET", items=None):
            calls.append((method, endpoint))
            if method == "DELETE":
                if endpoint.rsplit("/", 1)[1] in fail:
                    raise subprocess.CalledProcessError(1, "gh", stderr="HTTP 500")
                return None
            return ENTRIES

        env = {"GITHUB_REPOSITORY": "owner/repo", "KEEP_KEY": keep}
        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(prune, "gh", gh), mock.patch.dict("os.environ", env), \
                mock.patch("sys.argv", ["prune_lake_caches.py", *argv]), \
                redirect_stdout(out), redirect_stderr(err):
            status = prune.main()
        return status, calls, out.getvalue(), err.getvalue()

    def test_dry_run_lists_without_deleting(self):
        status, calls, out, _ = self.run_main([])
        self.assertEqual(status, 0)
        self.assertEqual([method for method, _ in calls], ["GET"])
        self.assertIn("ref=refs/heads/main&key=lake-", calls[0][1])
        self.assertEqual(out.count("Would delete"), 4)
        self.assertNotIn(KEEP + " ", out)

    def test_apply_deletes_each_superseded_entry_by_id(self):
        status, calls, out, _ = self.run_main(["--apply"])
        self.assertEqual(status, 0)
        self.assertEqual([endpoint for method, endpoint in calls if method == "DELETE"],
                         [f"repos/owner/repo/actions/caches/{number}" for number in (5, 4, 3, 2)])
        self.assertEqual(out.count("Deleted"), 4)

    def test_a_failed_deletion_does_not_stop_the_others(self):
        status, calls, out, err = self.run_main(["--apply"], fail=("4",))
        self.assertEqual(status, 1)
        self.assertEqual(sum(method == "DELETE" for method, _ in calls), 4)
        self.assertEqual(out.count("Deleted"), 3)
        self.assertIn("could not delete lake-packages-0-Linux-X64-tc-oldmanifest", err)

    def test_refuses_a_keep_key_that_is_not_a_packages_key(self):
        status, calls, _, err = self.run_main(["--apply"], keep="lake-")
        self.assertEqual((status, calls), (2, []))
        self.assertIn("KEEP_KEY is not a packages key", err)


if __name__ == "__main__":
    unittest.main()
