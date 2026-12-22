#!/usr/bin/env python3
"""Unit tests for scripts/ci/stale_hygiene.py."""

from __future__ import annotations

import datetime as dt
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "ci"))
import stale_hygiene  # noqa: E402


NOW = dt.datetime(2026, 12, 21, 12, 0, tzinfo=dt.timezone.utc)
REPO = "cslib-community/cslib-frontier"


def _iso_days_ago(days: float) -> str:
  return (NOW - dt.timedelta(days=days)).strftime("%Y-%m-%dT%H:%M:%SZ")


class TestStaleHygiene(unittest.TestCase):
  def test_collect_doc_referenced_issues_includes_roadmap_and_issue_urls(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      root = Path(td)
      (root / "ROADMAP.md").write_text("Tracks #897 and #1212.\n", encoding="utf-8")
      (root / "policy").mkdir()
      (root / "policy/review.md").write_text("See #13224.\n", encoding="utf-8")
      (root / "results").mkdir()
      (root / "results/README.md").write_text(
          "See [Handbook](https://github.com/cslib-community/cslib-frontier/issues/9974) "
          "and external https://github.com/other/repo/issues/77777 and #4711.\n",
          encoding="utf-8",
      )
      (root / "roadmap").mkdir()
      (root / "roadmap/cryptography.md").write_text("Direction #2767 and #5770.\n", encoding="utf-8")
      refs = stale_hygiene.collect_doc_referenced_issues(root, repo=REPO)
      self.assertEqual(refs, {897, 1212, 13224, 9974, 4711, 2767, 5770})
      self.assertNotIn(77777, refs)

  def test_parse_iso_rejects_naive_timestamps(self) -> None:
    self.assertIsNotNone(stale_hygiene.parse_iso("2026-12-21T12:00:00Z"))
    self.assertIsNone(stale_hygiene.parse_iso("2026-12-21T12:00:00"))
    self.assertIsNone(stale_hygiene.parse_iso("not-a-date"))

  def test_select_stale_prs_respects_protections_pushed_date_and_truncation(self) -> None:
    prs = [
        None,  # Null GraphQL node must be skipped safely
        # Eligible: conflicting draft idle 9d
        {
            "number": 101,
            "isDraft": True,
            "isInMergeQueue": False,
            "mergeable": "CONFLICTING",
            "updatedAt": _iso_days_ago(9),
            "createdAt": _iso_days_ago(12),
            "labels": {"pageInfo": {"hasNextPage": False}, "nodes": [None]},
            "commits": {"nodes": [{"commit": {"committedDate": _iso_days_ago(9), "pushedDate": _iso_days_ago(9)}}]},
        },
        # Protected: mergeable draft (not conflicting)
        {
            "number": 102,
            "isDraft": True,
            "isInMergeQueue": False,
            "mergeable": "MERGEABLE",
            "updatedAt": _iso_days_ago(15),
            "createdAt": _iso_days_ago(15),
            "labels": {"pageInfo": {"hasNextPage": False}, "nodes": []},
            "commits": {"nodes": [{"commit": {"committedDate": _iso_days_ago(15), "pushedDate": _iso_days_ago(15)}}]},
        },
        # Protected: keep-open label
        {
            "number": 103,
            "isDraft": True,
            "isInMergeQueue": False,
            "mergeable": "CONFLICTING",
            "updatedAt": _iso_days_ago(20),
            "createdAt": _iso_days_ago(20),
            "labels": {"pageInfo": {"hasNextPage": False}, "nodes": [{"name": "keep-open"}]},
            "commits": {"nodes": [{"commit": {"committedDate": _iso_days_ago(20), "pushedDate": _iso_days_ago(20)}}]},
        },
        # Protected: truncated labels fail-safe
        {
            "number": 106,
            "isDraft": True,
            "isInMergeQueue": False,
            "mergeable": "CONFLICTING",
            "updatedAt": _iso_days_ago(20),
            "createdAt": _iso_days_ago(20),
            "labels": {"pageInfo": {"hasNextPage": True}, "nodes": []},
            "commits": {"nodes": [{"commit": {"committedDate": _iso_days_ago(20), "pushedDate": _iso_days_ago(20)}}]},
        },
        # Eligible: non-draft conflicting with code idle 16d & updated 4d ago
        {
            "number": 104,
            "isDraft": False,
            "isInMergeQueue": False,
            "mergeable": "CONFLICTING",
            "updatedAt": _iso_days_ago(4),
            "createdAt": _iso_days_ago(20),
            "labels": {"pageInfo": {"hasNextPage": False}, "nodes": []},
            "commits": {"nodes": [{"commit": {"committedDate": _iso_days_ago(16), "pushedDate": _iso_days_ago(16)}}]},
        },
        # Protected: fresh PR (created 4d ago) carrying an old cherry-picked committedDate (20d ago)
        {
            "number": 107,
            "isDraft": False,
            "isInMergeQueue": False,
            "mergeable": "CONFLICTING",
            "updatedAt": _iso_days_ago(4),
            "createdAt": _iso_days_ago(4),
            "labels": {"pageInfo": {"hasNextPage": False}, "nodes": []},
            "commits": {"nodes": [{"commit": {"committedDate": _iso_days_ago(20), "pushedDate": _iso_days_ago(4)}}]},
        },
        # Protected: recently commented non-draft (<3d)
        {
            "number": 105,
            "isDraft": False,
            "isInMergeQueue": False,
            "mergeable": "CONFLICTING",
            "updatedAt": _iso_days_ago(1),
            "createdAt": _iso_days_ago(20),
            "labels": {"pageInfo": {"hasNextPage": False}, "nodes": []},
            "commits": {"nodes": [{"commit": {"committedDate": _iso_days_ago(16), "pushedDate": _iso_days_ago(16)}}]},
        },
    ]
    sel = stale_hygiene.select_stale_prs(prs, NOW)
    self.assertEqual([r["number"] for r in sel], [104, 101])

  def test_select_stale_issues_protects_docs_open_prs_truncation_and_cross_repo(self) -> None:
    issues = [
        None,
        # Protected: doc ref
        {
            "number": 897,
            "updatedAt": _iso_days_ago(40),
            "author": {"login": "alice"},
            "labels": {"pageInfo": {"hasNextPage": False}, "nodes": []},
            "timelineItems": {"pageInfo": {"hasPreviousPage": False}, "nodes": []},
        },
        # Protected: live open PR in target repo
        {
            "number": 201,
            "updatedAt": _iso_days_ago(40),
            "author": {"login": "alice"},
            "labels": {"pageInfo": {"hasNextPage": False}, "nodes": []},
            "timelineItems": {
                "pageInfo": {"hasPreviousPage": False},
                "nodes": [
                    None,
                    {
                        "source": {
                            "__typename": "PullRequest",
                            "number": 999,
                            "state": "OPEN",
                            "merged": False,
                            "repository": {"nameWithOwner": REPO},
                        }
                    },
                ],
            },
        },
        # Protected: truncated timelineItems fail-safe
        {
            "number": 206,
            "updatedAt": _iso_days_ago(40),
            "author": {"login": "alice"},
            "labels": {"pageInfo": {"hasNextPage": False}, "nodes": []},
            "timelineItems": {
                "pageInfo": {"hasPreviousPage": True},
                "nodes": [
                    {
                        "source": {
                            "__typename": "PullRequest",
                            "number": 500,
                            "state": "MERGED",
                            "merged": True,
                            "repository": {"nameWithOwner": REPO},
                        }
                    }
                ],
            },
        },
        # Protected: fork merged PR must NOT shrink 21d window to 14d (16d quiet -> stay open)
        {
            "number": 207,
            "updatedAt": _iso_days_ago(16),
            "author": {"login": "bob"},
            "labels": {"pageInfo": {"hasNextPage": False}, "nodes": []},
            "timelineItems": {
                "pageInfo": {"hasPreviousPage": False},
                "nodes": [
                    {
                        "source": {
                            "__typename": "PullRequest",
                            "number": 12,
                            "state": "MERGED",
                            "merged": True,
                            "repository": {"nameWithOwner": "someone/fork"},
                        }
                    }
                ],
            },
        },
        # Protected: github-actions bot canary
        {
            "number": 202,
            "updatedAt": _iso_days_ago(40),
            "author": {"login": "github-actions"},
            "labels": {"pageInfo": {"hasNextPage": False}, "nodes": []},
            "timelineItems": {"pageInfo": {"hasPreviousPage": False}, "nodes": []},
        },
        # Eligible: target-repo merged PR quiet 16d
        {
            "number": 203,
            "updatedAt": _iso_days_ago(16),
            "author": {"login": "bob"},
            "labels": {"pageInfo": {"hasNextPage": False}, "nodes": []},
            "timelineItems": {
                "pageInfo": {"hasPreviousPage": False},
                "nodes": [
                    {
                        "source": {
                            "__typename": "PullRequest",
                            "number": 500,
                            "state": "MERGED",
                            "merged": True,
                            "repository": {"nameWithOwner": REPO},
                        }
                    }
                ],
            },
        },
        # Eligible: zero PRs dormant 25d
        {
            "number": 204,
            "updatedAt": _iso_days_ago(25),
            "author": {"login": "carol"},
            "labels": {"pageInfo": {"hasNextPage": False}, "nodes": []},
            "timelineItems": {"pageInfo": {"hasPreviousPage": False}, "nodes": []},
        },
        # Protected: dormant only 15d (<21d) with no merged PR
        {
            "number": 205,
            "updatedAt": _iso_days_ago(15),
            "author": {"login": "dave"},
            "labels": {"pageInfo": {"hasNextPage": False}, "nodes": []},
            "timelineItems": {"pageInfo": {"hasPreviousPage": False}, "nodes": []},
        },
    ]
    sel = stale_hygiene.select_stale_issues(issues, NOW, doc_refs={897}, repo=REPO)
    self.assertEqual(
        [(r["number"], r["reason"]) for r in sel],
        [(204, "dormant_no_pr"), (203, "inactive_merged_milestone")],
    )

  def test_graphql_paginate_fails_closed_on_errors_and_cursor_loops(self) -> None:
    def err_runner(cmd, **kwargs):
      return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps({"data": {}, "errors": [{"message": "boom"}]}), stderr="")

    with self.assertRaisesRegex(RuntimeError, "GraphQL returned errors"):
      stale_hygiene._graphql_paginate("o", "r", "q", "issues", runner=err_runner)

    def loop_runner(cmd, **kwargs):
      payload = {
          "data": {
              "repository": {
                  "issues": {
                      "pageInfo": {"hasNextPage": True, "endCursor": "SAME_CUR"},
                      "nodes": [None, {"number": 1}],
                  }
              }
          }
      }
      return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps(payload), stderr="")

    with self.assertRaisesRegex(RuntimeError, "cursor stalled/repeated"):
      stale_hygiene._graphql_paginate("o", "r", "q", "issues", runner=loop_runner)


if __name__ == "__main__":
  unittest.main(verbosity=2)
