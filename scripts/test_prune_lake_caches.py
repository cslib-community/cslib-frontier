"""Tests for deleting superseded Actions cache entries of `main`."""

import io
from pathlib import Path
import re
import subprocess
import unittest
from contextlib import redirect_stdout
from unittest import mock

from scripts.ci import prune_lake_caches as prune

ROOT = Path(__file__).resolve().parents[1]
KEEP = "lake-packages-0-Linux-X64-tc-manifest"
SNAPSHOT = "lake-build-0-Linux-X64-tc-manifest-bbb"
CACHES = "repos/owner/repo/actions/caches"
LIST_ENDPOINT = f"{CACHES}?ref=refs/heads/main&per_page=100"


def entry(number, key, ref=prune.REF, created_at="2026-12-05T03:30:00Z"):
    return {"id": number, "key": key, "ref": ref, "created_at": created_at,
            "size_in_bytes": 2 ** 30}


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
            ("GET", LIST_ENDPOINT),
            *(("DELETE", f"{CACHES}/{number}") for number in (2, 3, 4))])

    def test_a_failed_deletion_does_not_stop_the_others(self):
        status, out = self.run_main(fail=3)
        self.assertEqual(status, 1)
        self.assertEqual(len(self.calls), 4)
        self.assertIn(
            "::warning::could not delete lake-packages-0-Linux-X64-tc-oldmanifest: HTTP 500", out)

    def test_deletes_no_lake_entries_unless_the_new_snapshot_is_listed(self):
        for entries in (ENTRIES[:-1], [*ENTRIES[:-1], entry(7, SNAPSHOT, ref="refs/pull/7/merge")]):
            with self.subTest(entries=len(entries)):
                status, out = self.run_main(entries=entries)
                self.assertEqual(status, 1)
                self.assertEqual([method for method, _ in self.calls], ["GET"])
                self.assertIn(
                    f"::warning::{SNAPSHOT} is not in the Actions cache; no lake- entries deleted",
                    out)

    def test_missing_snapshot_still_prunes_superseded_rolling_entries_only(self):
        entries = [
            *ENTRIES[:-1],
            entry(10, "docgen-db-v1-0-h-aaa-1", created_at="2026-12-04T03:30:00Z"),
            entry(11, "docgen-db-v1-0-h-bbb-2", created_at="2026-12-05T03:30:00Z"),
        ]
        status, out = self.run_main(entries=entries)
        self.assertEqual(status, 1)
        self.assertEqual(self.calls, [
            ("GET", LIST_ENDPOINT),
            ("DELETE", f"{CACHES}/10"),
        ])
        self.assertIn(
            f"::warning::{SNAPSHOT} is not in the Actions cache; no lake- entries deleted", out)

    def test_refuses_keys_of_the_wrong_kind(self):
        for keys, message in (({"keep": "lake-"}, "PACKAGES_KEY is not a packages key"),
                              ({"snapshot": "lake-"}, "SNAPSHOT_KEY is not a build key"),
                              ({"snapshot": KEEP}, "SNAPSHOT_KEY is not a build key")):
            with self.subTest(keys=keys), self.assertRaisesRegex(SystemExit, message):
                self.run_main(**keys)
            self.assertEqual(self.calls, [])

    def test_empty_snapshot_keeps_packages_and_deletes_build_snapshots(self):
        status, _ = self.run_main(snapshot="")
        self.assertEqual(status, 0)
        self.assertEqual(self.calls, [
            ("GET", LIST_ENDPOINT),
            *(("DELETE", f"{CACHES}/{number}") for number in (2, 3, 4, 7))])

    def test_empty_snapshot_deletes_no_lake_entries_when_packages_missing(self):
        entries = [e for e in ENTRIES if e["key"] != KEEP]
        status, out = self.run_main(snapshot="", entries=entries)
        self.assertEqual(status, 1)
        self.assertEqual([method for method, _ in self.calls], ["GET"])
        self.assertIn(
            f"::warning::{KEEP} is not in the Actions cache; no lake- entries deleted", out)

    def test_prunes_superseded_rolling_entries_and_leaves_fixed_keys_alone(self):
        entries = [
            entry(1, KEEP),
            entry(7, SNAPSHOT),
            # Fixed-key caches with multiple entries are never deleted.
            entry(20, "elan-Linux-X64-tc-old", created_at="2026-12-01T00:00:00Z"),
            entry(21, "elan-Linux-X64-tc-new", created_at="2026-12-05T00:00:00Z"),
            entry(22, "guide-deps-v1-old", created_at="2026-12-01T00:00:00Z"),
            entry(23, "guide-deps-v1-new", created_at="2026-12-05T00:00:00Z"),
            entry(24, "manual-debs-ubuntu24-old", created_at="2026-12-01T00:00:00Z"),
            entry(25, "manual-debs-ubuntu24-new", created_at="2026-12-05T00:00:00Z"),
            # docgen-db-v1-: keep newest (id 32, even across hash change), delete 30 & 31.
            entry(30, "docgen-db-v1-0-oldhash-aaa-1", created_at="2026-12-03T03:30:00Z"),
            entry(31, "docgen-db-v1-0-newhash-bbb-2", created_at="2026-12-04T03:30:00Z"),
            entry(32, "docgen-db-v1-0-newhash-ccc-3", created_at="2026-12-05T03:30:00.500Z"),
            # Newer non-main entry must be ignored and never cause deletion.
            entry(33, "docgen-db-v1-0-newhash-ddd-4", ref="refs/heads/feature",
                  created_at="2026-12-06T03:30:00Z"),
            # codebase-viz-v1-: tie on created_at broken by id descending (keep 42, delete 41).
            entry(41, "codebase-viz-v1-h-aaa-1", created_at="2026-12-05T03:30:00Z"),
            entry(42, "codebase-viz-v1-h-bbb-2", created_at="2026-12-05T03:30:00+00:00"),
            # lean-stats-v1-: single main entry + newer PR entry -> delete nothing.
            entry(50, "lean-stats-v1-h-aaa-1", created_at="2026-12-05T03:30:00Z"),
            entry(51, "lean-stats-v1-h-bbb-2", ref="refs/pull/9/merge",
                  created_at="2026-12-06T03:30:00Z"),
        ]
        status, _ = self.run_main(entries=entries)
        self.assertEqual(status, 0)
        self.assertEqual(self.calls, [
            ("GET", LIST_ENDPOINT),
            ("DELETE", f"{CACHES}/31"),
            ("DELETE", f"{CACHES}/30"),
            ("DELETE", f"{CACHES}/41"),
        ])

    def test_rolling_fractional_seconds_and_duplicate_page_ids(self):
        # Fractional seconds compare chronologically (`.500Z` > `Z`), and a duplicate id from
        # pagination drift does not delete the single surviving entry.
        entries = [
            entry(1, KEEP),
            entry(7, SNAPSHOT),
            entry(60, "lean-stats-v1-h-aaa-1", created_at="2026-12-05T03:30:00Z"),
            entry(61, "lean-stats-v1-h-bbb-2", created_at="2026-12-05T03:30:00.500Z"),
            entry(70, "codebase-viz-v1-h-only-1", created_at="2026-12-05T03:30:00Z"),
            entry(70, "codebase-viz-v1-h-only-1", created_at="2026-12-05T03:30:00Z"),
        ]
        status, _ = self.run_main(entries=entries)
        self.assertEqual(status, 0)
        self.assertEqual(self.calls, [
            ("GET", LIST_ENDPOINT),
            ("DELETE", f"{CACHES}/60"),
        ])

    def test_failed_rolling_deletion_warns_and_continues(self):
        entries = [
            entry(1, KEEP),
            entry(7, SNAPSHOT),
            entry(80, "docgen-db-v1-0-h-aaa-1", created_at="2026-12-03T03:30:00Z"),
            entry(81, "docgen-db-v1-0-h-bbb-2", created_at="2026-12-04T03:30:00Z"),
            entry(82, "docgen-db-v1-0-h-ccc-3", created_at="2026-12-05T03:30:00Z"),
        ]
        status, out = self.run_main(entries=entries, fail=81)
        self.assertEqual(status, 1)
        self.assertEqual(self.calls, [
            ("GET", LIST_ENDPOINT),
            ("DELETE", f"{CACHES}/81"),
            ("DELETE", f"{CACHES}/80"),
        ])
        self.assertIn("::warning::could not delete docgen-db-v1-0-h-bbb-2: HTTP 500", out)

    def test_malformed_rolling_timestamp_skips_only_that_prefix(self):
        entries = [
            entry(1, KEEP),
            entry(7, SNAPSHOT),
            entry(90, "docgen-db-v1-0-h-aaa-1", created_at="not-a-timestamp"),
            entry(91, "docgen-db-v1-0-h-bbb-2", created_at="2026-12-05T03:30:00Z"),
            entry(92, "lean-stats-v1-h-aaa-1", created_at="2026-12-04T03:30:00Z"),
            entry(93, "lean-stats-v1-h-bbb-2", created_at="2026-12-05T03:30:00Z"),
        ]
        status, out = self.run_main(entries=entries)
        self.assertEqual(status, 1)
        self.assertEqual(self.calls, [
            ("GET", LIST_ENDPOINT),
            ("DELETE", f"{CACHES}/92"),
        ])
        self.assertIn("::warning::could not order docgen-db-v1- entries:", out)

    def test_none_or_non_string_key_and_none_size_in_bytes_handled_cleanly(self):
        entries = [
            entry(1, KEEP),
            entry(7, SNAPSHOT),
            {"id": 100, "key": None, "ref": prune.REF, "created_at": "2026-12-05T03:30:00Z", "size_in_bytes": 10},
            {"id": 101, "ref": prune.REF, "created_at": "2026-12-05T03:30:00Z", "size_in_bytes": 10},
            {"id": 102, "key": 12345, "ref": prune.REF, "created_at": "2026-12-05T03:30:00Z", "size_in_bytes": 10},
            {"id": 103, "key": "lake-build-0-Linux-X64-tc-manifest-nullsize", "ref": prune.REF,
             "created_at": "2026-12-04T03:30:00Z", "size_in_bytes": None},
            {"id": 104, "key": "docgen-db-v1-0-h-aaa-1", "ref": prune.REF,
             "created_at": "2026-12-04T03:30:00Z", "size_in_bytes": None},
            {"id": 105, "key": "docgen-db-v1-0-h-bbb-2", "ref": prune.REF,
             "created_at": "2026-12-05T03:30:00Z", "size_in_bytes": 2 ** 20},
        ]
        stale, warnings = prune.select_superseded_rolling(entries)
        self.assertEqual([e["id"] for e in stale], [104])
        self.assertEqual(warnings, [])

        status, out = self.run_main(entries=entries)
        self.assertEqual(status, 0)
        self.assertEqual(self.calls, [
            ("GET", LIST_ENDPOINT),
            ("DELETE", f"{CACHES}/103"),
            ("DELETE", f"{CACHES}/104"),
        ])
        self.assertIn("Deleted lake-build-0-Linux-X64-tc-manifest-nullsize (0 MiB)", out)
        self.assertIn("Deleted docgen-db-v1-0-h-aaa-1 (0 MiB)", out)
        self.assertNotIn("::warning::", out)

    def test_none_created_at_in_rolling_warns_without_attribute_error(self):
        entries = [
            entry(1, KEEP),
            entry(7, SNAPSHOT),
            {"id": 110, "key": "lean-stats-v1-h-aaa-1", "ref": prune.REF, "created_at": None, "size_in_bytes": 0},
            entry(111, "lean-stats-v1-h-bbb-2", created_at="2026-12-05T03:30:00Z"),
        ]
        status, out = self.run_main(entries=entries)
        self.assertEqual(status, 1)
        self.assertEqual(self.calls, [("GET", LIST_ENDPOINT)])
        self.assertIn("::warning::could not order lean-stats-v1- entries:", out)

    def test_initial_listing_failure_emits_warning_and_exits_nonzero(self):
        def failing_gh(endpoint, *, method="GET", items=None):
            raise subprocess.CalledProcessError(1, "gh", stderr="HTTP 503")

        env = {"GITHUB_REPOSITORY": "owner/repo", "PACKAGES_KEY": KEEP, "SNAPSHOT_KEY": SNAPSHOT}
        out = io.StringIO()
        with mock.patch.object(prune, "gh", failing_gh), mock.patch.dict("os.environ", env), \
                redirect_stdout(out):
            status = prune.main()
        self.assertEqual(status, 1)
        self.assertIn("::warning::could not list Actions caches: HTTP 503", out.getvalue())

    def test_rolling_prefixes_cover_every_per_commit_or_run_workflow_cache_key(self):
        docs = (ROOT / ".github/workflows/docs.yml").read_text(encoding="utf-8")
        for prefix in prune.ROLLING_PREFIXES:
            self.assertIn(prefix, docs)
        covered = (prune.PREFIX, *prune.ROLLING_PREFIXES)
        for workflow in sorted((ROOT / ".github/workflows").glob("*.yml")):
            for line in workflow.read_text(encoding="utf-8").splitlines():
                match = re.match(r"^\s*key:\s*(.+)$", line)
                if not match:
                    continue
                key = match.group(1).strip()
                if "github.sha" in key or "github.run_id" in key:
                    self.assertTrue(
                        key.startswith(covered),
                        f"{workflow.name} defines unpruned rolling cache key: {key}",
                    )


if __name__ == "__main__":
    unittest.main()
