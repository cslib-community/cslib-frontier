"""Tests for the list of open pull requests and the improvement share, without the network."""

from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import sys
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import bump_next  # noqa: E402
from test_gates import ENTRY, node  # noqa: E402
from test_gh_records import HEAD, REPO, fake_github, stamp  # noqa: E402
import tender_report as tr  # noqa: E402


class ReportTests(unittest.TestCase):
    def report(self, *pulls: dict, argv: tuple[str, ...] = (), issues: tuple[dict, ...] = (),
               frozen: tuple[int, ...] = ()) -> str:
        gh = fake_github({
            "graphql": {"data": {"repository": {
                "frozenIssues": {"nodes": [{"number": n} for n in frozen]},
                "frozenPulls": {"nodes": []},
                "pullRequests": {"nodes": list(pulls), "pageInfo": {"hasNextPage": False}}}}},
            tr.BUMP_NEXT_SEARCH.format(repo=REPO): {"items": list(issues)}})
        out = io.StringIO()
        with mock.patch.object(tr.gr, "GitHub", return_value=gh), \
                contextlib.redirect_stdout(out):
            self.assertEqual(tr.main(list(argv)), 0)
        return out.getvalue()

    def sections(self, *pulls: dict, **options) -> dict[str, list[int]]:
        """The pull requests listed under each heading."""
        found: dict[str, list[int]] = {}
        heading = ""
        for line in self.report(*pulls, **options).splitlines():
            if line.startswith("## "):
                heading = line.removeprefix("## ").rsplit(" (", 1)[0]
            elif line.startswith("- [#"):
                found.setdefault(heading, []).append(int(line[4:line.index("]")]))
        return found

    def test_each_pull_request_is_listed_under_who_can_act_now(self):
        self.assertEqual(
            self.sections(node(1), node(2, stamps=[], files=[ENTRY]),
                          node(3, stamps=[], mergeable="CONFLICTING"),
                          node(4, stamps=[], baseRefName="feat/lower"), node(5, checks=[])),
            {"Enqueue": [1], "Review": [2], "Check sources": [2], "Waiting for CI": [5],
             "Waiting for the pull request below": [4], "Waiting for the author": [3]})

    def test_drafts_and_queued_pull_requests_are_only_counted(self):
        report = self.report(node(1, isDraft=True), node(2, stamps=[], position=1))
        self.assertIn("2 open, 1 in the merge queue, 1 drafts.", report)
        self.assertNotIn("- [#", report)

    def test_a_ready_pull_request_comes_with_its_command(self):
        self.assertIn(f"ready: `python3 scripts/gates.py enqueue 1 {HEAD}`",
                      self.report(node(1)))

    def test_a_queue_freeze_is_named(self):
        report = self.report(node(1), frozen=(9,))
        self.assertIn("frozen by #9", report)
        self.assertIn("## Waiting for the queue freeze (1)", report)

    def test_only_a_trusted_bump_next_issue_is_reported(self):
        issue = {"number": 8, "title": bump_next.ISSUE_TITLE, "html_url": "https://x/8",
                 "created_at": stamp(), "user": {"login": "someone"}}
        self.assertNotIn("bump/next", self.report(issues=(issue,)))
        self.assertIn("[#8](https://x/8)",
                      self.report(issues=({**issue, "author_association": "MEMBER"},)))

    def test_json_lists_the_chosen_pull_requests(self):
        data = json.loads(self.report(node(1), node(2, stamps=[]), argv=("--json", "--pr", "2")))
        [pull] = data["pulls"]
        self.assertEqual((pull["number"], pull["head"]), (2, HEAD))
        self.assertEqual(pull["steps"],
                         [{"who": "reviewer", "what": "gate/review: independent review"}])


class ImprovementShareTests(unittest.TestCase):
    def test_counts_improvement_titles_and_labels_advisory_proxy(self):
        log = "\n".join(["A\tfeat(X): add a theorem (#1)"] * 8
                        + ["A\trefactor(X)!: share a lemma (#2)", "A\tperf: faster (#3)",
                           "B\tfeat: one (#4)", "B\tstyle(Y): rename (#5)",
                           "C\tfeat(Z): add (#6)"] + ["C\tfeat(Z): more (#7)"] * 9
                        + ["D\trefactoring is not a type (#8)", "malformed line"])
        rows = {r["author"]: r for r in tr.improvement_share(log)}
        self.assertEqual((rows["A"]["merged"], rows["A"]["improvements"], rows["A"]["below"]),
                         (10, 2, False))
        self.assertEqual((rows["B"]["improvements"], rows["B"]["below"]), (1, False))
        self.assertEqual((rows["C"]["merged"], rows["C"]["below"]), (10, True))
        self.assertEqual(rows["D"]["improvements"], 0)
        self.assertNotIn("malformed line", rows)
        rendered = tr.render_share(list(rows.values()), "main", 7)
        self.assertIn("Advisory, title-based per-author proxy", rendered)
        self.assertIn("proxy below one in five", rendered)

        out = io.StringIO()
        fake_proc = mock.Mock(stdout=log)
        with mock.patch.object(tr.subprocess, "run", return_value=fake_proc) as run_mock, \
                contextlib.redirect_stdout(out):
            self.assertEqual(tr.main(["--share", "--json"]), 0)
        cmd = run_mock.call_args.args[0]
        self.assertIn("--end-of-options", cmd)
        self.assertLess(cmd.index("--end-of-options"), cmd.index("origin/main"))
        self.assertEqual(cmd[-1], "--")
        payload = json.loads(out.getvalue())
        self.assertEqual(payload["exempt_below"], tr.SHARE_EXEMPT_BELOW)
        self.assertEqual(len(payload["authors"]), 4)

    def test_share_ref_rejects_flag_injection(self):
        for bad_ref in ("--output=/tmp/pwned", "-n1", "--all", "", "main\n--all"):
            err = io.StringIO()
            with self.subTest(bad_ref=bad_ref), \
                 mock.patch.object(tr.subprocess, "run") as run_mock, \
                 contextlib.redirect_stderr(err):
                self.assertEqual(tr.main(["--share", f"--ref={bad_ref}"]), 2)
            run_mock.assert_not_called()
            self.assertIn("cannot read", err.getvalue())

    def test_negative_days_rejected_by_argparse(self):
        err = io.StringIO()
        with mock.patch.object(tr.subprocess, "run") as run_mock, \
             contextlib.redirect_stderr(err):
            with self.assertRaises(SystemExit) as ctx:
                tr.main(["--share", "--days", "-1"])
        self.assertEqual(ctx.exception.code, 2)
        run_mock.assert_not_called()
        self.assertIn("--days", err.getvalue())


if __name__ == "__main__":
    unittest.main()
