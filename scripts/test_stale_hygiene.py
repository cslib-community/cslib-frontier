#!/usr/bin/env python3
"""Unit tests for scripts/ci/stale_hygiene.py."""

from __future__ import annotations

import datetime as dt
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "ci"))
import stale_hygiene  # noqa: E402


NOW = dt.datetime(2026, 12, 21, 12, 0, tzinfo=dt.timezone.utc)


def _iso_days_ago(days: float) -> str:
  return (NOW - dt.timedelta(days=days)).strftime("%Y-%m-%dT%H:%M:%SZ")


class TestStaleHygiene(unittest.TestCase):
  def test_collect_doc_referenced_issues(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      root = Path(td)
      (root / "ROADMAP.md").write_text("Tracks #897 and #1212.\n", encoding="utf-8")
      (root / "policy").mkdir()
      (root / "policy/review.md").write_text("See #13224.\n", encoding="utf-8")
      (root / "results").mkdir()
      (root / "results/arora.md").write_text("Tracked in #4711.\n", encoding="utf-8")
      refs = stale_hygiene.collect_doc_referenced_issues(root)
      self.assertEqual(refs, {897, 1212, 13224, 4711})

  def test_select_stale_prs_respects_protections_and_thresholds(self) -> None:
    prs = [
        # Eligible: conflicting draft idle 9d
        {
            "number": 101,
            "isDraft": True,
            "isInMergeQueue": False,
            "mergeable": "CONFLICTING",
            "updatedAt": _iso_days_ago(9),
            "createdAt": _iso_days_ago(12),
            "labels": {"nodes": []},
            "commits": {"nodes": [{"commit": {"committedDate": _iso_days_ago(9)}}]},
        },
        # Protected: mergeable draft (not conflicting)
        {
            "number": 102,
            "isDraft": True,
            "isInMergeQueue": False,
            "mergeable": "MERGEABLE",
            "updatedAt": _iso_days_ago(15),
            "createdAt": _iso_days_ago(15),
            "labels": {"nodes": []},
            "commits": {"nodes": [{"commit": {"committedDate": _iso_days_ago(15)}}]},
        },
        # Protected: keep-open label
        {
            "number": 103,
            "isDraft": True,
            "isInMergeQueue": False,
            "mergeable": "CONFLICTING",
            "updatedAt": _iso_days_ago(20),
            "createdAt": _iso_days_ago(20),
            "labels": {"nodes": [{"name": "keep-open"}]},
            "commits": {"nodes": [{"commit": {"committedDate": _iso_days_ago(20)}}]},
        },
        # Eligible: non-draft conflicting with commit 16d ago & updated 4d ago
        {
            "number": 104,
            "isDraft": False,
            "isInMergeQueue": False,
            "mergeable": "CONFLICTING",
            "updatedAt": _iso_days_ago(4),
            "createdAt": _iso_days_ago(20),
            "labels": {"nodes": []},
            "commits": {"nodes": [{"commit": {"committedDate": _iso_days_ago(16)}}]},
        },
        # Protected: recently commented non-draft (<3d)
        {
            "number": 105,
            "isDraft": False,
            "isInMergeQueue": False,
            "mergeable": "CONFLICTING",
            "updatedAt": _iso_days_ago(1),
            "createdAt": _iso_days_ago(20),
            "labels": {"nodes": []},
            "commits": {"nodes": [{"commit": {"committedDate": _iso_days_ago(16)}}]},
        },
    ]
    sel = stale_hygiene.select_stale_prs(prs, NOW)
    self.assertEqual([r["number"] for r in sel], [104, 101])

  def test_select_stale_issues_protects_docs_open_prs_and_bots(self) -> None:
    issues = [
        # Protected: doc ref
        {
            "number": 897,
            "updatedAt": _iso_days_ago(40),
            "author": {"login": "alice"},
            "labels": {"nodes": []},
            "timelineItems": {"nodes": []},
        },
        # Protected: live open PR
        {
            "number": 201,
            "updatedAt": _iso_days_ago(40),
            "author": {"login": "alice"},
            "labels": {"nodes": []},
            "timelineItems": {
                "nodes": [{"source": {"__typename": "PullRequest", "number": 999, "state": "OPEN", "merged": False}}]
            },
        },
        # Protected: github-actions bot canary
        {
            "number": 202,
            "updatedAt": _iso_days_ago(40),
            "author": {"login": "github-actions"},
            "labels": {"nodes": []},
            "timelineItems": {"nodes": []},
        },
        # Eligible: merged PR quiet 16d
        {
            "number": 203,
            "updatedAt": _iso_days_ago(16),
            "author": {"login": "bob"},
            "labels": {"nodes": []},
            "timelineItems": {
                "nodes": [{"source": {"__typename": "PullRequest", "number": 500, "state": "MERGED", "merged": True}}]
            },
        },
        # Eligible: zero PRs dormant 25d
        {
            "number": 204,
            "updatedAt": _iso_days_ago(25),
            "author": {"login": "carol"},
            "labels": {"nodes": []},
            "timelineItems": {"nodes": []},
        },
        # Protected: dormant only 15d (<21d) with no merged PR
        {
            "number": 205,
            "updatedAt": _iso_days_ago(15),
            "author": {"login": "dave"},
            "labels": {"nodes": []},
            "timelineItems": {"nodes": []},
        },
    ]
    sel = stale_hygiene.select_stale_issues(issues, NOW, doc_refs={897})
    self.assertEqual([(r["number"], r["reason"]) for r in sel], [(204, "dormant_no_pr"), (203, "inactive_merged_milestone")])


if __name__ == "__main__":
  unittest.main(verbosity=2)
