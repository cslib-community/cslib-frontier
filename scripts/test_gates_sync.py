"""Tests for the sweep over open pull requests, without the network."""

from __future__ import annotations

import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gates  # noqa: E402
from gate_rules import REVIEW, SCOPE, SOURCE  # noqa: E402
import gates_sync  # noqa: E402
import gh_records as gr  # noqa: E402
from test_gates import ENTRY, check, node, status  # noqa: E402
from test_gh_records import HEAD, OLD, REPO, FakeRun, stamp  # noqa: E402

ARTIFACTS = f"repos/{REPO}/actions/artifacts?name={gates_sync.SCAN_ARTIFACT}&per_page=100"
STATUSES = f"POST repos/{REPO}/statuses/{HEAD}"
SCANNED = check(gates.SCAN_CHECK, "NEUTRAL")
WORKFLOW = {"path": ".github/workflows/a.yml", "additions": 1, "deletions": 0,
            "changeType": "MODIFIED"}


class SweepTests(unittest.TestCase):
    def sweep(self, *pulls: dict, same: bool = False, token: str = "", scan: str = "",
              reread: tuple[dict, ...] = (), routes: dict | None = None) -> tuple[int, str]:
        """Run one sweep; record the posted statuses, check runs and queue entries."""
        def graphql(body: str) -> dict:
            if "enqueuePullRequest" in body:
                return {"data": {"enqueuePullRequest": {"mergeQueueEntry": {"position": 1}}}}
            return {"data": {"repository": {
                "frozenIssues": {"nodes": []}, "frozenPulls": {"nodes": []},
                "pullRequest": next((p for p in reread or pulls
                                     if f"number={p['number']}" in body), None),
                "pullRequests": {"nodes": list(pulls), "pageInfo": {"hasNextPage": False}}}}}

        artifacts = [{"expired": False, "workflow_run": {"head_sha": HEAD, "id": 5}}]
        run = FakeRun({"graphql": graphql, STATUSES: {}, f"POST repos/{REPO}/check-runs": {},
                       ARTIFACTS: {"artifacts": artifacts if scan else []}, **(routes or {})})
        self.tokens: list[str | None] = []

        def process(*args, env: dict | None = None, **kwargs):
            if env:
                self.tokens.append(env["GH_TOKEN"])
            return run(*args, **kwargs)

        github = gr.GitHub
        environ = {"GITHUB_REPOSITORY": REPO, "QUEUE_TOKEN": token}
        out = io.StringIO()
        with mock.patch.dict(os.environ, environ), contextlib.redirect_stdout(out), \
                mock.patch.object(gates_sync.subprocess, "run", process), \
                mock.patch.object(gates_sync.gr, "GitHub",
                                  lambda repo, run=process: github(repo, run=run)), \
                mock.patch.object(gates_sync, "same_change", return_value=same) as self.compared, \
                mock.patch.object(gates_sync, "read_scan", return_value=scan):
            code = gates_sync.main()
        writes = run.writes()
        self.statuses = [json.loads(body) for _, path, body in writes if "/statuses/" in path]
        self.reports = [json.loads(body) for _, path, body in writes if "check-runs" in path]
        self.enqueued = [body for _, _, body in writes if "enqueuePullRequest" in (body or "")]
        return code, out.getvalue()

    def posted(self) -> list[tuple[str, str, str]]:
        return [(s["context"], s["state"], s["description"]) for s in self.statuses]

    def test_gates_that_the_diff_needs_become_pending_once(self):
        self.sweep(node(stamps=[], files=[ENTRY]))
        self.assertEqual([(gate, state) for gate, state, _ in self.posted()],
                         [(REVIEW, "pending"), (SOURCE, "pending")])
        requested = [status(REVIEW, "pending", description="Required: independent review")]
        self.sweep(node(stamps=requested))
        self.assertEqual(self.posted(), [])

    def test_decisions_follow_a_mechanical_update(self):
        earlier = [status(REVIEW, "success", description="fine", url="https://x/c"),
                   status(SOURCE, "failure", description=f"Carried from {'d' * 12}: wrong theorem"),
                   status(SCOPE, "pending", description="Required: maintainer sign-off")]
        self.sweep(node(stamps=[], earlier=earlier, files=[ENTRY, WORKFLOW]), same=True)
        self.assertEqual(self.posted()[:2], [
            (REVIEW, "success", f"Carried from {OLD[:12]}: fine"),
            (SOURCE, "failure", f"Carried from {OLD[:12]}: wrong theorem")])
        self.assertEqual(self.posted()[2][:2], (SCOPE, "pending"))
        self.assertEqual(self.statuses[0]["target_url"], "https://x/c")

    def test_a_different_change_needs_new_decisions(self):
        self.sweep(node(stamps=[], earlier=[status(REVIEW, "success")]))
        self.assertEqual(self.posted(), [
            (REVIEW, "pending", f"Required: independent review (changed since {OLD[:12]})")])

    def test_a_comparison_that_cannot_run_is_not_a_different_change(self):
        for codes, expected in (((0, 0), True), ((0, 1), False), ((0, 2), None), ((1,), None)):
            def run(command, codes=iter(codes), check=False, **_):
                if command[0] == "git":
                    self.assertIn("+refs/heads/main:refs/remotes/origin/main", command)
                result = subprocess.CompletedProcess(command, next(codes))
                if check:
                    result.check_returncode()
                return result

            with self.subTest(codes=codes), mock.patch.object(gates_sync.subprocess, "run", run):
                gates_sync.same_change.cache_clear()
                if expected is None:
                    with self.assertRaises(subprocess.SubprocessError):
                        gates_sync.same_change(OLD, HEAD)
                else:
                    self.assertEqual(gates_sync.same_change(OLD, HEAD), expected)

    def test_decisions_made_on_the_head_are_kept(self):
        self.sweep(node(stamps=[status(REVIEW, "failure", hours=2)],
                        earlier=[status(REVIEW, "success")]), same=True)
        self.compared.assert_not_called()
        self.assertEqual(self.posted(), [])

    def test_each_gate_follows_its_own_newest_decision(self):
        claim = status(REVIEW, "pending", hours=2, description="reviewing by a")
        rejected = status(REVIEW, "failure", hours=2)
        for on_head in (claim, rejected):
            earlier = [status(REVIEW, "success", hours=1), status(SOURCE, "success", hours=3)]
            self.sweep(node(stamps=[on_head], earlier=earlier, files=[ENTRY]), same=True)
            self.assertEqual([(gate, state) for gate, state, _ in self.posted()],
                             [(SOURCE, "success")])

    def test_a_later_decision_on_another_gate_does_not_renew_a_review(self):
        self.sweep(node(stamps=[], files=[ENTRY], interruption={"createdAt": stamp(2)},
                        earlier=[status(REVIEW, "success", hours=1),
                                 status(SOURCE, "success", hours=3)]), same=True)
        self.assertEqual([(gate, state) for gate, state, _ in self.posted()],
                         [(REVIEW, "pending"), (SOURCE, "success")])

    def test_a_pull_request_paused_during_the_sweep_is_not_enqueued(self):
        self.sweep(node(), reread=(node(labels=("hold",)),), token="app")
        self.assertEqual(self.enqueued, [])

    def test_a_rejection_made_during_the_sweep_is_kept(self):
        earlier = [status(REVIEW, "success", hours=1)]
        rejected = status(REVIEW, "failure", hours=2)
        for reread in (node(stamps=[rejected], earlier=earlier),
                       node(stamps=[], earlier=[rejected])):
            self.sweep(node(stamps=[], earlier=earlier), reread=(reread,), same=True, token="app")
            self.assertNotIn("success", [state for _, state, _ in self.posted()])
            self.assertEqual(self.enqueued, [])

    def test_a_review_on_top_of_another_pull_request_does_not_cover_the_change_to_main(self):
        earlier = [status(REVIEW, "success", hours=1)]
        self.sweep(node(stamps=[], earlier=earlier, baseRefName="feat/lower"), same=True)
        self.assertEqual(self.posted(), [])
        for hours, state in ((2, "pending"), (0, "success")):
            with self.subTest(base_changed_at=hours):
                self.sweep(node(stamps=[], earlier=earlier,
                                interruption={"createdAt": stamp(hours)}), same=True)
                self.assertEqual([s["state"] for s in self.statuses], [state])

    def test_a_pull_request_that_left_the_queue_returns_after_a_mechanical_update(self):
        removal = {"createdAt": stamp(2), "reason": "merge_conflict"}
        self.sweep(node(stamps=[], earlier=[status(REVIEW, "success")], interruption=removal),
                   same=True, token="app")
        self.assertEqual(len(self.enqueued), 1)

    def test_the_scan_report_is_posted_once_on_the_scanned_commit(self):
        self.sweep(node(), scan="looks like `foo`")
        [report] = self.reports
        self.assertEqual((report["head_sha"], report["conclusion"], report["output"]["text"]),
                         (HEAD, "neutral", "looks like `foo`"))
        self.sweep(node(checks=[check(), SCANNED]), scan="looks like `foo`")
        self.assertEqual(self.reports, [])

    def test_only_the_queue_token_enqueues(self):
        _, out = self.sweep(node())
        self.assertEqual(self.enqueued, [])
        self.assertIn("ready for a coordinator to enqueue", out)
        code, _ = self.sweep(node(), token="app")
        self.assertEqual((code, len(self.enqueued), self.tokens), (0, 1, ["app"]))

    def test_blocked_draft_and_queued_pull_requests_are_not_enqueued(self):
        removed = {"createdAt": stamp(2), "reason": "failed_checks"}
        self.sweep(node(stamps=[]), node(isDraft=True), node(position=1), node(labels=("hold",)),
                   node(interruption=removed), token="app")
        self.assertEqual(self.enqueued, [])

    def test_one_failure_does_not_stop_the_sweep(self):
        code, out = self.sweep(node(1, stamps=[]), node(2), token="app",
                               routes={STATUSES: gr.GitHubError("HTTP 422")})
        self.assertEqual((code, len(self.enqueued)), (1, 1))
        self.assertIn("::warning::#1", out)


if __name__ == "__main__":
    unittest.main()
