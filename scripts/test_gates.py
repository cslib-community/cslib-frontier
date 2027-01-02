"""Tests for reading and setting gates, without the network."""

from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gates  # noqa: E402
from gate_rules import REVIEW, SCOPE, SOURCE  # noqa: E402
from test_gh_records import HEAD, OLD, REPO, Seq, fake_github, stamp  # noqa: E402

LIBRARY = {"path": "CslibFrontier/A.lean", "additions": 1, "deletions": 0, "changeType": "ADDED"}
ENTRY = {**LIBRARY, "path": "CslibFrontierResults/Entries/A.lean"}


def status(gate: str, state: str, hours: float = 1, description: str = "", url: str = "") -> dict:
    return {"context": gate, "state": state.upper(), "description": description,
            "targetUrl": url, "createdAt": stamp(hours)}


def check(name: str = "ci-checks", conclusion: str | None = "SUCCESS", hours: float = 0,
          app: int = gates.ACTIONS_APP) -> dict:
    return {"name": name, "status": "COMPLETED" if conclusion else "IN_PROGRESS",
            "conclusion": conclusion, "startedAt": stamp(hours),
            "checkSuite": {"app": {"databaseId": app}}}


def rollup(checks: list[dict], after: str | None = None) -> dict:
    return {"contexts": {"nodes": checks,
                         "pageInfo": {"hasNextPage": after is not None, "endCursor": after}}}


def node(number: int = 7, *, stamps: list[dict] | None = None, earlier: list[dict] | None = None,
         checks: list[dict] | None = None, files: list[dict] | None = None,
         labels: tuple[str, ...] = (), position: int | None = None,
         interruption: dict | None = None, total_files: int | None = None, **fields) -> dict:
    """The GraphQL answer for a reviewed pull request whose checks passed."""
    def commit(oid: str, contexts: list[dict]) -> dict:
        return {"oid": oid, "status": {"contexts": contexts} if contexts else None}

    files = [LIBRARY] if files is None else files
    stamps = [status(REVIEW, "success")] if stamps is None else stamps
    return {
        "id": f"PR{number}", "number": number, "title": f"PR {number}",
        "url": f"https://x/{number}",
        "state": "OPEN", "isDraft": False, "baseRefName": "main", "headRefOid": HEAD,
        "mergeable": "MERGEABLE", "body": "", "author": {"login": "author"},
        "labels": {"nodes": [{"name": name} for name in labels]},
        "files": {"totalCount": total_files or len(files), "nodes": files},
        "mergeQueueEntry": None if position is None else {"position": position},
        "interruptions": {"nodes": [interruption] if interruption else []},
        "forcePushes": {"nodes": [{"beforeCommit": commit(OLD, earlier)}] if earlier else []},
        "commits": {"nodes": [{"commit": commit(HEAD, stamps)}]},
        "head": {"nodes": [{"commit": {"oid": HEAD, "statusCheckRollup": rollup(
            [check()] if checks is None else checks)}}]},
        **fields}


def answer(pull: dict, frozen: tuple[int, ...] = ()) -> dict:
    return {"data": {"repository": {
        "frozenIssues": {"nodes": [{"number": n} for n in frozen]}, "frozenPulls": {"nodes": []},
        "pullRequest": pull}}}


class NextStepTests(unittest.TestCase):
    def steps(self, *, frozen: tuple[int, ...] = (), routes: dict | None = None,
              **fields) -> list[gates.Step]:
        gh = fake_github({"graphql": answer(node(**fields), frozen), **(routes or {})})
        return gates.next_steps(gh, *gates.fetch(gh, 7))

    def who(self, **fields) -> list[str]:
        return [step.who for step in self.steps(**fields)]

    def test_a_reviewed_pull_request_with_passing_checks_is_ready(self):
        self.assertEqual(self.steps(), [])

    def test_required_gates_wait_for_who_decides_them(self):
        self.assertEqual(self.who(stamps=[], files=[ENTRY]), ["reviewer", "source checker"])
        requested = status(SCOPE, "pending", description="Required: maintainer sign-off")
        workflow = {**LIBRARY, "path": ".github/workflows/a.yml"}
        self.assertEqual(self.who(stamps=[status(REVIEW, "success"), requested], files=[workflow]),
                         ["maintainer"])

    def test_a_request_that_the_diff_no_longer_needs_does_not_block(self):
        old = status(SCOPE, "pending", description="Required: maintainer sign-off")
        self.assertEqual(self.steps(stamps=[status(REVIEW, "success"), old]), [])

    def test_a_gate_set_by_hand_blocks_whatever_the_diff(self):
        approved = status(REVIEW, "success")
        self.assertEqual(self.who(stamps=[approved, status(SCOPE, "pending", description="ask")]),
                         ["maintainer"])
        self.assertEqual(self.who(stamps=[approved, status(SOURCE, "failure")]), ["author"])
        self.assertEqual(self.who(stamps=[approved, status(SOURCE, "error")]), ["author"])

    def test_ci_must_pass_for_the_required_app_and_nothing_may_fail(self):
        self.assertEqual(self.who(checks=[]), ["CI"])
        self.assertEqual(self.who(checks=[check(conclusion=None)]), ["CI"])
        self.assertEqual(self.who(checks=[check(app=1)]), ["CI"])
        [step] = self.steps(checks=[check(), check("docs", "FAILURE")])
        self.assertEqual(step, ("author", "failed checks: docs"))

    def test_only_the_latest_run_of_a_check_counts(self):
        self.assertEqual(self.steps(checks=[check(conclusion="FAILURE"), check(hours=1)]), [])
        self.assertEqual(self.who(checks=[check(), check(conclusion=None, hours=1)]), ["CI"])
        rerun = [check(), check("docs", "FAILURE"), check("docs", None, hours=1)]
        self.assertEqual(self.who(checks=rerun), ["author"])

    def test_every_page_of_checks_counts_and_a_check_may_have_no_app(self):
        pull = node()
        pull["head"]["nodes"][0]["commit"]["statusCheckRollup"] = rollup(
            [{**check("other"), "checkSuite": {"app": None}}], after="c1")
        more = {"data": {"repository": {"object": {"statusCheckRollup": rollup(
            [check(), check("docs", "FAILURE")])}}}}
        gh = fake_github({"graphql": Seq(answer(pull), more)})
        self.assertEqual([step.what for step in gates.next_steps(gh, *gates.fetch(gh, 7))],
                         ["failed checks: docs"])

    def test_the_author_pauses_with_a_draft_or_the_label(self):
        self.assertEqual(self.who(isDraft=True), ["author"])
        self.assertEqual(self.who(labels=("hold",)), ["author"])
        self.assertEqual(self.who(mergeable="CONFLICTING"), ["author"])

    def test_a_stacked_pull_request_waits_for_the_one_below(self):
        self.assertEqual(self.who(baseRefName="feat/lower"), ["a lower pull request"])

    def test_a_freeze_admits_only_what_carries_its_label(self):
        self.assertEqual(self.who(frozen=(3,)), ["the queue freeze"])
        self.assertEqual(self.steps(frozen=(3,), labels=("queue-freeze",)), [])

    def test_declared_dependencies_must_have_merged(self):
        lower = {"state": "open", "merged": False, "base": {"ref": "main"}}
        self.assertEqual(self.who(body="Depends-on: #4",
                                  routes={f"repos/{REPO}/pulls/4": lower}),
                         ["another pull request"])

    def test_leaving_the_queue_after_the_review_needs_a_coordinator(self):
        removed = {"createdAt": stamp(2), "reason": "failed_checks"}
        self.assertEqual(self.who(interruption=removed), ["coordinator"])
        self.assertEqual(self.who(interruption={**removed, "createdAt": stamp(0)}), [])

    def test_unlisted_files_and_old_names_are_read_from_rest(self):
        routes = {f"repos/{REPO}/pulls/7/files?per_page=100": [
            {"filename": "CslibFrontier/B.lean", "additions": 0, "deletions": 0,
             "previous_filename": ENTRY["path"]}]}
        for fields in ({"total_files": 101}, {"files": [{**LIBRARY, "changeType": "RENAMED"}]}):
            with self.subTest(fields=fields):
                self.assertEqual(self.who(routes=routes, **fields), ["source checker"])


class CommandTests(unittest.TestCase):
    STATUSES = f"POST repos/{REPO}/statuses/{HEAD}"

    def run_command(self, *argv: str, pull: dict, routes: dict | None = None):
        gh = fake_github({"graphql": answer(pull), **(routes or {})})
        out = io.StringIO()
        with mock.patch.object(gates.gr, "GitHub", return_value=gh), \
                contextlib.redirect_stdout(out):
            code = gates.main(list(argv))
        return code, out.getvalue(), gh._run.writes()

    def test_status_says_what_is_missing(self):
        self.assertEqual(self.run_command("status", "7", pull=node())[:2],
                         (0, f"#7 at {HEAD} is ready to enqueue.\n"))
        code, out, _ = self.run_command("status", "7", pull=node(stamps=[]))
        self.assertEqual((code, out.splitlines()[1]),
                         (1, "- reviewer: gate/review: independent review"))
        code, out, _ = self.run_command("status", "7", pull=node(stamps=[], position=3))
        self.assertEqual(code, 0)
        self.assertIn("position 3", out)

    def test_scan_prints_the_report_of_the_head(self):
        pull = {f"repos/{REPO}/pulls/7": {"head": {"sha": HEAD}}}
        runs = f"repos/{REPO}/commits/{HEAD}/check-runs?check_name=advisory-scan"
        found = {"check_runs": [{"output": {"text": "looks like `foo`"}}]}
        code, out, _ = self.run_command("scan", "7", pull=node(), routes={**pull, runs: found})
        self.assertEqual(code, 0)
        self.assertIn("looks like `foo`", out)
        code, _, _ = self.run_command("scan", "7", pull=node(),
                                      routes={**pull, runs: {"check_runs": []}})
        self.assertEqual(code, 1)

    def test_stamp_links_the_status_to_the_comment_with_the_reasons(self):
        with tempfile.NamedTemporaryFile("w", suffix=".md") as file:
            file.write("Why.")
            file.flush()
            code, out, writes = self.run_command(
                "stamp", "7", HEAD, "review", "success", "--reason", "fine " * 60, "--comment",
                file.name, pull=node(stamps=[]), routes={
                    f"POST repos/{REPO}/issues/7/comments": {"html_url": "https://x/c"},
                    self.STATUSES: {}})
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(writes[-2][2]), {"body": "Why."})
        sent = json.loads(writes[-1][2])
        self.assertEqual((sent["context"], sent["state"], sent["target_url"]),
                         (REVIEW, "success", "https://x/c"))
        self.assertLessEqual(len(sent["description"]), 140)
        self.assertIn("ready to enqueue", out)

    def test_a_withdrawn_approval_takes_a_queued_pull_request_out(self):
        for state in ("failure", "pending"):
            with self.subTest(state=state):
                code, out, writes = self.run_command(
                    "stamp", "7", HEAD, "source", state, "--reason", "wrong theorem",
                    pull=node(position=1), routes={self.STATUSES: {}})
                self.assertEqual(code, 0)
                self.assertIn("dequeuePullRequest", writes[-1][2])
                self.assertIn("wrong theorem", out)

    def test_stamp_accepts_only_commits_of_the_pull_request(self):
        code, out, writes = self.run_command(
            "stamp", "7", "c" * 40, "review", "success", "--reason", "r", pull=node())
        self.assertEqual((code, [w for w in writes if w[1] != "graphql"]), (1, []))
        self.assertIn("is not a recent commit", out)
        earlier = [status(REVIEW, "pending", description="Required: independent review")]
        code, out, _ = self.run_command(
            "stamp", "7", OLD, "review", "success", "--reason", "r",
            pull=node(stamps=[], earlier=earlier),
            routes={f"POST repos/{REPO}/statuses/{OLD}": {}})
        self.assertEqual(code, 0)
        self.assertIn(f"The head is now {HEAD}", out)

    def enqueue(self, pull: dict, *options: str):
        def graphql(body: str) -> dict:
            if "enqueuePullRequest" not in body:
                return answer(pull)
            return {"data": {"enqueuePullRequest": {"mergeQueueEntry": {"position": 2}}}}

        code, out, writes = self.run_command("enqueue", "7", HEAD, *options, pull=pull,
                                             routes={"graphql": graphql})
        return code, out, [body for _, _, body in writes if "enqueuePullRequest" in body]

    def test_enqueue_adds_the_named_head_when_nothing_blocks_it(self):
        code, out, [sent] = self.enqueue(node())
        self.assertEqual(code, 0)
        self.assertIn(f"sha={HEAD}", sent)
        self.assertIn("jump: false", sent)
        self.assertIn("position 2", out)
        self.assertIn("jump: true", self.enqueue(node(), "--jump")[2][0])

    def test_enqueue_refuses_what_is_blocked_or_has_moved(self):
        for pull in (node(stamps=[]), node(headRefOid=OLD), node(isDraft=True)):
            with self.subTest(pull=pull):
                code, _, sent = self.enqueue(pull)
                self.assertEqual((code, sent), (1, []))

    def test_a_coordinator_may_enqueue_again_after_a_removal(self):
        removed = {"createdAt": stamp(2), "reason": "failed_checks"}
        self.assertEqual(self.enqueue(node(interruption=removed))[0], 0)

    def test_a_member_of_a_native_stack_enters_through_the_asynchronous_endpoint(self):
        gh = fake_github({
            "graphql": Seq({"errors": [{"message": "Pull request is part of a stack"}]},
                           answer(node()), answer(node(position=4))),
            f"PUT repos/{REPO}/pulls/7/merge-async": {}})
        pr = gates._pull(gh, node())
        self.assertEqual(gates.enqueue(gh, pr, sleep=lambda seconds: None), 4)

    def test_a_github_error_exits_2(self):
        with contextlib.redirect_stderr(io.StringIO()) as err:
            code, _, _ = self.run_command("status", "7", pull={}, routes={
                "graphql": {"errors": [{"message": "no such pull request"}]}})
        self.assertEqual(code, 2)
        self.assertIn("no such pull request", err.getvalue())


if __name__ == "__main__":
    unittest.main()
