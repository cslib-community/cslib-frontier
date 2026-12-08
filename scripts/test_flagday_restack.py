"""Unit tests for scripts/flagday_restack.py."""

from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import flagday_restack as fr  # noqa: E402
import rename_module_root as rmr  # noqa: E402


def make_pr(
    number: int,
    *,
    head: str = "feat",
    base: str = "main",
    oid: str | None = None,
    state: str = "OPEN",
    cross: bool = False,
    maintainer: bool = True,
    owner: dict | None = None,
    repo: dict | None = None,
) -> dict:
    return {
        "number": number,
        "headRefName": head,
        "headRefOid": oid or (f"{number:040x}"),
        "baseRefName": base,
        "isCrossRepository": cross,
        "headRepositoryOwner": owner if cross else {"login": "cslib-community"},
        "headRepository": repo if cross else {"name": "cslib-frontier"},
        "maintainerCanModify": maintainer,
        "state": state,
    }


class FlagdayRestackTests(unittest.TestCase):
    def test_push_url_handles_same_repo_fork_no_edits_and_deleted_fork(self) -> None:
        same = make_pr(1, cross=False)
        self.assertEqual(
            fr.push_url("cslib-community/cslib-frontier", same),
            "https://github.com/cslib-community/cslib-frontier.git",
        )

        no_edits = make_pr(
            2, cross=True, maintainer=False, owner={"login": "alice"}, repo={"name": "fork"}
        )
        self.assertIsNone(fr.push_url("cslib-community/cslib-frontier", no_edits))

        fork_ok = make_pr(
            3, cross=True, maintainer=True, owner={"login": "alice"}, repo={"name": "fork"}
        )
        self.assertEqual(
            fr.push_url("cslib-community/cslib-frontier", fork_ok),
            "https://github.com/alice/fork.git",
        )

        # Deleted forks return null owner/repository from GitHub GraphQL; must return None, not TypeError.
        for bad_owner, bad_repo in (
            (None, {"name": "fork"}),
            ({"login": "alice"}, None),
            (None, None),
            ({}, {"name": "fork"}),
            ({"login": "alice"}, {}),
            ({"login": 123}, {"name": "fork"}),
            ({"login": "alice"}, {"name": ["fork"]}),
        ):
            with self.subTest(owner=bad_owner, repo=bad_repo):
                deleted = make_pr(4, cross=True, maintainer=True, owner=bad_owner, repo=bad_repo)
                self.assertIsNone(fr.push_url("cslib-community/cslib-frontier", deleted))

    def test_stack_order_ignores_closed_pr_sharing_branch_name(self) -> None:
        open_base = make_pr(10, head="feat-a", base="main", state="OPEN")
        closed_dup = make_pr(11, head="feat-a", base="main", state="CLOSED")
        open_top = make_pr(12, head="feat-b", base="feat-a", state="OPEN")

        # Even when the closed PR appears after the open PR in the input list, `open_top` must
        # follow `open_base` rather than being ordered against `closed_dup`.
        ordered = fr.stack_order([open_top, open_base, closed_dup])
        numbers = [info["number"] for info in ordered]
        self.assertLess(numbers.index(10), numbers.index(12))
        self.assertEqual(set(numbers), {10, 11, 12})

    def test_rejects_nonpositive_pr_numbers(self) -> None:
        for bad in ("0", "-7"):
            with self.subTest(pr=bad), contextlib.redirect_stderr(io.StringIO()) as err, \
                    mock.patch.object(rmr, "git") as git_mock, \
                    self.assertRaises(SystemExit) as ctx:
                fr.main([bad])
            self.assertEqual(ctx.exception.code, 2)
            self.assertIn("positive", err.getvalue())
            git_mock.assert_not_called()

    def test_pr_info_failures_exit_nonzero_when_all_or_some_fail(self) -> None:
        onto = "a" * 40
        ref = "b" * 40
        err_proc = subprocess.CalledProcessError(1, ["gh"], stderr="not found\n")

        def fake_git(_repo, *args, **_kwargs):
            if args[:2] == ("rev-parse", "--show-toplevel"):
                return subprocess.CompletedProcess(args, 0, stdout="/tmp/fake-repo\n", stderr="")
            return subprocess.CompletedProcess(args, 0, stdout="", stderr="")

        # 100% pr_info failures must return 1 (not silent 0).
        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(rmr, "git", side_effect=fake_git), \
                mock.patch.object(rmr, "resolve_onto", return_value=onto), \
                mock.patch.object(rmr, "pre_rename_counterpart", return_value=ref), \
                mock.patch.object(fr, "pr_info", side_effect=err_proc), \
                contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = fr.main(["101", "102"])
        self.assertEqual(rc, 1)
        lines = out.getvalue().splitlines()
        self.assertEqual(lines[0], "number\told_head\tnew_head\tstatus\tcarry")
        self.assertEqual(lines[1], "101\t-\t-\terror\tn.a.")
        self.assertEqual(lines[2], "102\t-\t-\terror\tn.a.")

        # Partial pr_info failure + clean sibling PR must STILL return 1.
        good = make_pr(102, head="good", base="main", state="OPEN")
        out2, err2 = io.StringIO(), io.StringIO()
        with mock.patch.object(rmr, "git", side_effect=fake_git), \
                mock.patch.object(rmr, "resolve_onto", return_value=onto), \
                mock.patch.object(rmr, "pre_rename_counterpart", return_value=ref), \
                mock.patch.object(fr, "pr_info", side_effect=[err_proc, good]), \
                mock.patch.object(fr, "restack_one", return_value=(good["headRefOid"], "c" * 40, "clean", "OK")), \
                contextlib.redirect_stdout(out2), contextlib.redirect_stderr(err2):
            rc2 = fr.main(["101", "102"])
        self.assertEqual(rc2, 1)
        self.assertIn("101\t-\t-\terror\tn.a.", out2.getvalue())
        self.assertIn("\tclean\tOK", out2.getvalue())

    def test_deleted_fork_records_push_failed_and_continues_batch(self) -> None:
        onto = "a" * 40
        ref = "b" * 40
        deleted_fork = make_pr(201, head="fork-branch", base="main", cross=True,
                               maintainer=True, owner=None, repo=None)
        sibling = make_pr(202, head="same-repo", base="main", cross=False)

        def fake_git(_repo, *args, **_kwargs):
            if args[:2] == ("rev-parse", "--show-toplevel"):
                return subprocess.CompletedProcess(args, 0, stdout="/tmp/fake-repo\n", stderr="")
            return subprocess.CompletedProcess(args, 0, stdout="", stderr="")

        def fake_rev(_repo, spec):
            return deleted_fork["headRefOid"] if spec.endswith("/201") else sibling["headRefOid"]

        fake_result = mock.Mock(status="clean", head="d" * 40)
        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(rmr, "git", side_effect=fake_git), \
                mock.patch.object(rmr, "resolve_onto", return_value=onto), \
                mock.patch.object(rmr, "pre_rename_counterpart", return_value=ref), \
                mock.patch.object(rmr, "rev", side_effect=fake_rev), \
                mock.patch.object(rmr, "compute_restack", return_value=fake_result), \
                mock.patch.object(rmr, "is_ancestor", return_value=True), \
                mock.patch.object(rmr, "verify_carry", return_value=(True, [])), \
                mock.patch.object(fr, "pr_info", side_effect=[deleted_fork, sibling]), \
                contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = fr.main(["201", "202"])

        self.assertEqual(rc, 1)
        rows = [line.split("\t") for line in out.getvalue().splitlines()[1:]]
        self.assertEqual([(r[0], r[3], r[4]) for r in rows], [
            ("201", "push-failed", "OK"),
            ("202", "clean", "OK"),
        ])
        self.assertIn("deleted fork repository", err.getvalue())

    def test_main_closed_pr_on_shared_branch_does_not_block_open_stack_or_external_base(self) -> None:
        onto = "a" * 40
        ref = "b" * 40
        open_base = make_pr(10, head="feat-a", base="main", state="OPEN")
        closed_dup = make_pr(11, head="feat-a", base="main", state="CLOSED")
        open_top = make_pr(12, head="feat-b", base="feat-a", state="OPEN")
        closed_only = make_pr(20, head="ext-base", base="main", state="CLOSED")
        open_on_ext = make_pr(21, head="feat-ext", base="ext-base", state="OPEN")

        git_calls: list[tuple[str, ...]] = []

        def fake_git(_repo, *args, **_kwargs):
            git_calls.append(args)
            if args[:2] == ("rev-parse", "--show-toplevel"):
                return subprocess.CompletedProcess(args, 0, stdout="/tmp/fake-repo\n", stderr="")
            return subprocess.CompletedProcess(args, 0, stdout="", stderr="")

        restack_calls: list[tuple[int, str]] = []

        def fake_restack(_repo, info, onto_arg, **_kwargs):
            restack_calls.append((info["number"], onto_arg))
            return info["headRefOid"], f"{info['number']:040x}", "clean", "OK"

        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(rmr, "git", side_effect=fake_git), \
                mock.patch.object(rmr, "resolve_onto", return_value=onto), \
                mock.patch.object(rmr, "pre_rename_counterpart", return_value=ref), \
                mock.patch.object(rmr, "rev", return_value="e" * 40), \
                mock.patch.object(rmr, "has_path", return_value=True), \
                mock.patch.object(fr, "pr_info", side_effect=[open_top, open_base, closed_dup, closed_only, open_on_ext]), \
                mock.patch.object(fr, "restack_one", side_effect=fake_restack), \
                contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = fr.main(["12", "10", "11", "20", "21"])

        self.assertEqual(rc, 0)
        # #12 must restack onto #10's new head; #21 must fetch origin/ext-base using --end-of-options
        # rather than being blocked by closed #20.
        self.assertEqual(restack_calls, [
            (10, onto),
            (12, f"{10:040x}"),
            (21, "e" * 40),
        ])
        self.assertIn(
            ("fetch", "-q", "--no-tags", "--end-of-options", "origin", "ext-base"),
            git_calls,
        )

    def test_fetch_base_passes_end_of_options_for_flag_like_branch(self) -> None:
        onto = "a" * 40
        ref = "b" * 40
        weird = make_pr(30, head="feat", base="--upload-pack=evil", state="OPEN")
        git_calls: list[tuple[str, ...]] = []

        def fake_git(_repo, *args, **_kwargs):
            git_calls.append(args)
            if args[:2] == ("rev-parse", "--show-toplevel"):
                return subprocess.CompletedProcess(args, 0, stdout="/tmp/fake-repo\n", stderr="")
            if "--end-of-options" in args:
                raise subprocess.CalledProcessError(128, ["git", *args], stderr="no such ref")
            return subprocess.CompletedProcess(args, 0, stdout="", stderr="")

        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(rmr, "git", side_effect=fake_git), \
                mock.patch.object(rmr, "resolve_onto", return_value=onto), \
                mock.patch.object(rmr, "pre_rename_counterpart", return_value=ref), \
                mock.patch.object(fr, "pr_info", return_value=weird), \
                contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = fr.main(["30"])

        self.assertEqual(rc, 1)
        self.assertIn(
            ("fetch", "-q", "--no-tags", "--end-of-options", "origin", "--upload-pack=evil"),
            git_calls,
        )

    def test_tsv_appends_with_single_header_and_closes_on_exception(self) -> None:
        onto = "a" * 40
        ref = "b" * 40
        good = make_pr(40, head="feat", base="main", state="OPEN")

        def fake_git(_repo, *args, **_kwargs):
            if args[:2] == ("rev-parse", "--show-toplevel"):
                return subprocess.CompletedProcess(args, 0, stdout="/tmp/fake-repo\n", stderr="")
            return subprocess.CompletedProcess(args, 0, stdout="", stderr="")

        with tempfile.TemporaryDirectory(prefix="flagday-tsv-") as tmp:
            tsv = Path(tmp) / "out.tsv"
            with mock.patch.object(rmr, "git", side_effect=fake_git), \
                    mock.patch.object(rmr, "resolve_onto", return_value=onto), \
                    mock.patch.object(rmr, "pre_rename_counterpart", return_value=ref), \
                    mock.patch.object(fr, "pr_info", return_value=good), \
                    mock.patch.object(fr, "restack_one", return_value=(good["headRefOid"], "f" * 40, "clean", "OK")), \
                    contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(fr.main(["--tsv", str(tsv), "40"]), 0)
                self.assertEqual(fr.main(["--tsv", str(tsv), "40"]), 0)
            lines = tsv.read_text(encoding="utf-8").splitlines()
            self.assertEqual(len(lines), 3)
            self.assertEqual(lines[0], "number\told_head\tnew_head\tstatus\tcarry")

            # Verify file descriptor is closed via context manager even on unexpected exception.
            opened: list[io.TextIOBase] = []
            real_open = Path.open

            def tracking_open(self_path, *a, **kw):
                handle = real_open(self_path, *a, **kw)
                if self_path == tsv:
                    opened.append(handle)
                return handle

            with mock.patch.object(Path, "open", tracking_open), \
                    mock.patch.object(rmr, "git", side_effect=fake_git), \
                    mock.patch.object(rmr, "resolve_onto", return_value=onto), \
                    mock.patch.object(rmr, "pre_rename_counterpart", return_value=ref), \
                    mock.patch.object(fr, "pr_info", side_effect=RuntimeError("boom")), \
                    contextlib.redirect_stderr(io.StringIO()), \
                    self.assertRaisesRegex(RuntimeError, "boom"):
                fr.main(["--tsv", str(tsv), "40"])
            self.assertEqual(len(opened), 1)
            self.assertTrue(opened[0].closed)

    def test_pr_info_passes_timeout_and_rejects_malformed_json_or_timeout(self) -> None:
        good = make_pr(55, head="feat", base="main", state="OPEN")
        ok_proc = subprocess.CompletedProcess(["gh"], 0, stdout=json.dumps(good), stderr="")
        with mock.patch.object(fr.subprocess, "run", return_value=ok_proc) as run_mock:
            self.assertEqual(fr.pr_info("o/r", 55), good)
        self.assertEqual(run_mock.call_args.kwargs.get("timeout"), fr.GH_TIMEOUT)

        with mock.patch.object(
            fr.subprocess, "run", side_effect=subprocess.TimeoutExpired(["gh"], fr.GH_TIMEOUT)
        ), self.assertRaisesRegex(rmr.ToolError, "timed out"):
            fr.pr_info("o/r", 55)

        with mock.patch.object(
            fr.subprocess, "run", side_effect=FileNotFoundError("no gh")
        ), self.assertRaisesRegex(rmr.ToolError, "cannot run gh"):
            fr.pr_info("o/r", 55)

        for label, bad_stdout in (
            ("invalid-json", "{truncated"),
            ("list-json", "[]"),
            ("null-json", "null"),
            ("missing-number", json.dumps({k: v for k, v in good.items() if k != "number"})),
            ("bool-number", json.dumps({**good, "number": True})),
            ("missing-cross", json.dumps({k: v for k, v in good.items() if k != "isCrossRepository"})),
            ("missing-head", json.dumps({**good, "headRefName": ""})),
        ):
            with self.subTest(case=label):
                bad_proc = subprocess.CompletedProcess(["gh"], 0, stdout=bad_stdout, stderr="")
                with mock.patch.object(fr.subprocess, "run", return_value=bad_proc), \
                        self.assertRaises(rmr.ToolError):
                    fr.pr_info("o/r", 55)

    def test_main_continues_batch_when_gh_returns_malformed_json_or_times_out(self) -> None:
        onto = "a" * 40
        ref = "b" * 40
        good = make_pr(103, head="good", base="main", state="OPEN")

        def fake_git(_repo, *args, **_kwargs):
            if args[:2] == ("rev-parse", "--show-toplevel"):
                return subprocess.CompletedProcess(args, 0, stdout="/tmp/fake-repo\n", stderr="")
            return subprocess.CompletedProcess(args, 0, stdout="", stderr="")

        gh_responses = [
            subprocess.CompletedProcess(["gh"], 0, stdout="{bad json", stderr=""),
            subprocess.TimeoutExpired(["gh"], fr.GH_TIMEOUT),
            subprocess.CompletedProcess(["gh"], 0, stdout=json.dumps(good), stderr=""),
        ]
        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(rmr, "git", side_effect=fake_git), \
                mock.patch.object(rmr, "resolve_onto", return_value=onto), \
                mock.patch.object(rmr, "pre_rename_counterpart", return_value=ref), \
                mock.patch.object(fr.subprocess, "run", side_effect=gh_responses), \
                mock.patch.object(fr, "restack_one", return_value=(good["headRefOid"], "c" * 40, "clean", "OK")), \
                contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = fr.main(["101", "102", "103"])

        self.assertEqual(rc, 1)
        rows = [line.split("\t") for line in out.getvalue().splitlines()[1:]]
        self.assertEqual(rows, [
            ["101", "-", "-", "error", "n.a."],
            ["102", "-", "-", "error", "n.a."],
            ["103", good["headRefOid"], "c" * 40, "clean", "OK"],
        ])
        self.assertIn("invalid JSON", err.getvalue())
        self.assertIn("timed out", err.getvalue())


if __name__ == "__main__":
    unittest.main()
