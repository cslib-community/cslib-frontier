"""Exercise the investigation reader with the repository's offline GitHub fixtures."""

import json
import unittest

import pr_trace
from test_gh_records import FakeRun, HEAD, OLD, Page, Seq, stamp


ROOT = f"repos/{pr_trace.gr.REPO}"
PULL = f"{ROOT}/pulls/7"
TIMELINE = f"{ROOT}/issues/7/timeline?per_page=100"
PR = {"number": 7, "created_at": stamp(0), "updated_at": stamp(6), "head": {"sha": HEAD},
      "state": "open", "draft": False, "merged_at": None, "body": "private text"}


class TraceTests(unittest.TestCase):
    def test_paginated_history_preserves_evidence_without_personal_details(self):
        comment = {"event": "commented", "created_at": stamp(2), "user": {"login": "someone"},
                   "body": "private text"}
        gate = {"created_at": stamp(6), "context": "gate/review", "state": "failure",
                "description": "misses a case"}
        review = {"event": "reviewed", "submitted_at": stamp(4), "commit_id": HEAD,
                  "state": "approved", "body": "private text"}
        run = FakeRun({
            PULL: PR, TIMELINE: Page([{"event": "ready_for_review", "created_at": stamp(1)},
                                     comment], "next"),
            "next": [review, dict(review, submitted_at=stamp(3), state="dismissed"),
                     {"event": "added_to_merge_queue", "created_at": stamp(5)},
                     {"event": "committed", "sha": OLD}],
            f"{ROOT}/commits/{OLD}/statuses?per_page=100": [
                gate, {**gate, "context": "other", "created_at": stamp(7)}],
        })
        data = pr_trace.trace(pr_trace.gr.GitHub(run=run), 7)
        events = data["events"]
        self.assertEqual([r["at"] for r in events], [stamp(h) for h in range(1, 7)])
        self.assertEqual(events[5], {"at": stamp(6), "kind": "gate", "gate": "gate/review",
                                     "state": "failure", "commit": OLD,
                                     "reason": "misses a case"})
        self.assertEqual(events[2]["state"], "dismissed")
        self.assertNotIn("someone", json.dumps(data))
        self.assertNotIn("private text", json.dumps(data))
        self.assertEqual(run.writes(), [])

    def test_changing_head_or_updated_time_invalidates_collection(self):
        for changed in [dict(PR, head={"sha": OLD}), dict(PR, updated_at=stamp(7))]:
            run = FakeRun({PULL: Seq(PR, changed), TIMELINE: []})
            with self.assertRaisesRegex(ValueError, "changed"):
                pr_trace.trace(pr_trace.gr.GitHub(run=run), 7)


if __name__ == "__main__":
    unittest.main()
