"""Offline tests for scripts/land_bump.py."""

from __future__ import annotations

import contextlib
import datetime
import io
import pathlib
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import land_bump  # noqa: E402
import queue_freeze  # noqa: E402
import queue_pr  # noqa: E402
from test_queue_pr import SHA, check_run, pr  # noqa: E402

NOW = datetime.datetime(2026, 12, 7, 12, 0, tzinfo=datetime.timezone.utc)
BASE = "b" * 40
APPROVE = f"**APPROVE** at {SHA} by rev-1"
REQUEST = f"LAND-DIRECT head={SHA} by=maintainer reason=land the bump from a local build"
FREEZE = queue_freeze.Freeze(12, True, "bump", NOW.replace(hour=18), "bump", "u", frozenset())


def post(body: str, posted: str = "2026-12-07T11:00:00Z", author: str = "alice",
         writer: bool = True) -> queue_pr.ReviewPost:
    return queue_pr.ReviewPost(f"https://example.test/{posted}", posted, body, author, writer)


MAINTAINER = queue_pr.MAINTAINER_LOGIN


class LandRequestTests(unittest.TestCase):
    def test_counts_only_for_this_head_from_the_maintainer_account(self) -> None:
        for name, body, author, found in (
                ("maintainer", REQUEST, MAINTAINER, True),
                ("in a longer comment", f"Please land it.\n\n{REQUEST}", MAINTAINER.lower(), True),
                ("another account with write access", REQUEST, "bob", False),
                ("another head", REQUEST.replace(SHA, "c" * 40), MAINTAINER, False),
                ("fenced", f"```\n{REQUEST}\n```", MAINTAINER, False),
                ("inside a longer fence", f"````\n```\nx\n```\n{REQUEST}\n````", MAINTAINER,
                 False),
                ("no reason", f"LAND-DIRECT head={SHA} by=maintainer reason=", MAINTAINER, False)):
            with self.subTest(name):
                result = land_bump.land_request([post(body, author=author)], SHA)
                self.assertEqual(result is not None, found)


class PreconditionTests(unittest.TestCase):
    READY = (post(APPROVE), post(REQUEST, author=MAINTAINER))

    def check(self, posts=READY, *, freezes=(FREEZE,), files=("lake-manifest.json", "A.lean"),
              library=False, **fields):
        with patch.object(queue_pr, "fetch_pr",
                          return_value=pr(check_run(), queueDepth=0, **fields)), \
             patch.object(queue_pr, "fetch_review_posts", return_value=list(posts)), \
             patch.object(queue_pr, "changes_library", return_value=library), \
             patch.object(land_bump, "changed_files", return_value=set(files)), \
             patch.object(queue_freeze, "active_freezes", return_value=list(freezes)):
            try:
                return land_bump.preconditions("o", "r", 12, SHA, NOW)
            except land_bump.Refused as refused:
                return str(refused)

    def test_everything_in_place(self) -> None:
        request, depth, advisories = self.check()
        self.assertEqual((request.body, depth, advisories), (REQUEST, 0, []))

    def test_each_missing_condition_is_named(self) -> None:
        ready = list(self.READY)
        hold = post("HOLD owner=x until=2026-12-08T00:00Z reason=wait", "2026-12-07T11:30:00Z")
        other = FREEZE._replace(holder=9)
        for name, kwargs, text in (
                ("no approval", {"posts": ready[1:]}, "no **APPROVE** at"),
                ("approval without write access",
                 {"posts": [post(APPROVE, writer=False), ready[1]]}, "write access"),
                ("no request", {"posts": ready[:1]}, "no `LAND-DIRECT head="),
                ("request from another account", {"posts": [ready[0], post(REQUEST)]},
                 f"posted from the `{MAINTAINER}` account"),
                ("no freeze", {"freezes": ()}, "does not hold a queue freeze"),
                ("freeze held elsewhere", {"freezes": (other,)}, "does not hold a queue freeze"),
                ("a second freeze excludes it", {"freezes": (FREEZE, other)}, "frozen by #9"),
                ("not a pin bump", {"files": ("CslibFrontier/A.lean",)}, "changes no pin file"),
                ("no review record on a library change", {"library": True}, "Scope:"),
                ("hold", {"posts": ready + [hold]}, "HOLD owner=x"),
                ("draft", {"isDraft": True}, "it is a draft"),
                ("stacked", {"baseRefName": "lower"}, "based on `lower`"),
                ("queued", {"mergeQueueEntry": {"position": 1, "state": "QUEUED"}},
                 "in the merge queue"),
                ("moved head", {"headRefOid": "c" * 40}, "its head is"),
                ("closed", {"state": "MERGED"}, "is merged")):
            with self.subTest(name):
                result = self.check(**kwargs)
                self.assertIsInstance(result, str, name)
                self.assertIn(text, result)

    def test_free_text_holds_are_returned_as_advisories(self) -> None:
        note = post("Please hold this until Friday.", "2026-12-07T11:40:00Z")
        *_, advisories = self.check(list(self.READY) + [note])
        self.assertEqual(len(advisories), 1)
        self.assertIn("hold this until Friday", advisories[0])

    def test_named_proofs_are_checked_when_the_record_has_answers(self) -> None:
        with patch.object(queue_pr, "read_record", return_value=(None, ["a proof"])), \
             patch.object(queue_pr, "unnamed_proofs_refusal",
                          return_value="the review names no long proof") as named:
            self.assertIn("names no long proof", self.check())
        named.assert_called_once_with("o", "r", 12, SHA, ["a proof"])

    def test_failed_pr_checks_do_not_block(self) -> None:
        # The local build replaces the PR's cold required check.
        with patch.object(queue_pr, "fetch_pr", return_value=pr(
                check_run(conclusion="FAILURE"), queueDepth=0)), \
             patch.object(queue_pr, "fetch_review_posts", return_value=list(self.READY)), \
             patch.object(queue_pr, "changes_library", return_value=False), \
             patch.object(land_bump, "changed_files", return_value={"lean-toolchain"}), \
             patch.object(queue_freeze, "active_freezes", return_value=[FREEZE]):
            self.assertEqual(land_bump.preconditions("o", "r", 12, SHA, NOW)[1], 0)


class TreeTests(unittest.TestCase):
    """`prepare_tree` against real repositories; its network fetch is skipped."""

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = pathlib.Path(self.tmp.name) / "repo"
        self.root.mkdir()
        self.git("init", "--quiet", "--initial-branch=main")
        self.write("a.txt", "one\n")
        self.base0 = self.commit("base")
        self.git("checkout", "--quiet", "-b", "bump")
        self.write("pin.txt", "new pin\n")
        self.head = self.commit("bump")
        self.git("checkout", "--quiet", "main")
        self.write("b.txt", "later on main\n")
        self.base1 = self.commit("main moves")
        self.tree = pathlib.Path(self.tmp.name) / "tree"
        real = land_bump.git
        patcher = patch.object(land_bump, "git", side_effect=lambda *a, cwd: (
            "" if a[0] == "fetch" else real(*a, cwd=cwd)))
        patcher.start()
        self.addCleanup(patcher.stop)

    def git(self, *args: str, cwd: pathlib.Path | None = None) -> str:
        return subprocess.run(
            ["git", "-c", "user.name=t", "-c", "user.email=t@example.test", *args],
            cwd=cwd or self.root, check=True, capture_output=True, text=True).stdout.strip()

    def write(self, name: str, text: str) -> None:
        (self.root / name).write_text(text)

    def commit(self, message: str) -> str:
        self.git("add", "-A")
        self.git("commit", "--quiet", "-m", message)
        return self.git("rev-parse", "HEAD")

    def prepare(self, base: str, head: str | None = None) -> str:
        commit, built = land_bump.prepare_tree(self.root, self.tree, "o", "r", 12, base,
                                               head or self.head)
        self.assertEqual(self.git("rev-parse", "HEAD", cwd=self.tree), commit)
        return built

    def test_one_run_at_a_time_may_use_a_tree(self) -> None:
        with land_bump.exclusive(self.root, self.tree):
            with self.assertRaisesRegex(land_bump.Refused, "another land_bump run"):
                with land_bump.exclusive(self.root, self.tree):
                    self.fail("the second run entered")
            with land_bump.exclusive(self.root, self.tree.with_name("other")):
                pass
        with land_bump.exclusive(self.root, self.tree):
            pass

    def test_the_tree_is_the_squash_of_the_head_onto_main(self) -> None:
        built = self.prepare(self.base1)
        self.assertEqual({p.name for p in self.tree.iterdir()} - {".git"},
                         {"a.txt", "b.txt", "pin.txt"})
        self.assertEqual(self.git("status", "--porcelain", cwd=self.tree), "")
        self.assertEqual(self.git("rev-parse", "HEAD^{tree}", cwd=self.tree), built)
        self.git("merge", "--quiet", "--squash", self.head)
        self.assertEqual(self.git("write-tree"), built)

    def test_its_own_tree_is_reset_and_reused_with_build_outputs_kept(self) -> None:
        self.prepare(self.base0)
        (self.tree / "build.out").write_text("untracked build output\n")
        (self.tree / "a.txt").write_text("edited by a failed check\n")
        self.prepare(self.base1)
        self.assertEqual((self.tree / "a.txt").read_text(), "one\n")
        self.assertTrue((self.tree / "build.out").exists())
        self.assertTrue((self.tree / "b.txt").exists())

    def test_a_tree_it_did_not_create_is_refused_untouched(self) -> None:
        self.git("worktree", "add", "--quiet", "--detach", str(self.tree), self.base0)
        (self.tree / "a.txt").write_text("someone's work\n")
        with self.assertRaisesRegex(land_bump.Refused, "was not created by this script"):
            self.prepare(self.base1)
        self.assertEqual((self.tree / "a.txt").read_text(), "someone's work\n")

    def test_a_conflict_is_refused_and_leaves_the_tree_clean(self) -> None:
        self.git("checkout", "--quiet", "-b", "clash", self.base0)
        self.write("b.txt", "clashes\n")
        clash = self.commit("clash")
        self.git("checkout", "--quiet", "main")
        with self.assertRaisesRegex(land_bump.Refused, r"does not merge into `main`.*b\.txt"):
            self.prepare(self.base1, clash)
        self.assertEqual(self.git("status", "--porcelain", cwd=self.tree), "")


class LandTests(unittest.TestCase):
    PREPARED, BUILT = "9" * 40, "7" * 40

    def land(self, *, merge=False, mains=(BASE,), depths=(0,), check_ok=True, head=None,
             dirty="", merge_ok=True, rounds=3, drain=0, landed=None, advisories=()):
        request = post(REQUEST, author=MAINTAINER)
        states = iter([(request, depth, list(advisories)) for depth in depths]
                      + [(request, 0, [])] * 10)
        shas = iter(list(mains) + [mains[-1]] * 10)
        runs: list[list[str]] = []

        def run(command, **_):
            runs.append(command)
            return subprocess.CompletedProcess(command, 0 if merge_ok else 1, "", "not allowed")

        def git(*args, cwd):
            return (head or self.PREPARED) if args[0] == "rev-parse" else dirty

        out = io.StringIO()
        with tempfile.TemporaryDirectory() as tmp, \
             patch.object(land_bump, "preconditions", side_effect=lambda *a: next(states)), \
             patch.object(land_bump, "main_sha", side_effect=lambda *a: next(shas)), \
             patch.object(land_bump, "prepare_tree",
                          return_value=(self.PREPARED, self.BUILT)) as prepare, \
             patch.object(land_bump, "run_check", return_value=check_ok) as check, \
             patch.object(land_bump, "git", side_effect=git), \
             patch.object(land_bump, "exclusive", return_value=contextlib.nullcontext()), \
             patch.object(land_bump, "merged_commit", return_value=landed or (
                 "e" * 40, [mains[-1]], self.BUILT)), \
             patch.object(land_bump, "gh_json", return_value={}) as posted, \
             patch.object(land_bump.subprocess, "run", side_effect=run), \
             patch.object(land_bump.time, "sleep"), \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            try:
                code = land_bump.land("o", "r", 12, SHA, root=pathlib.Path(tmp),
                                      tree=pathlib.Path(tmp) / "t", check="check {base}",
                                      drain=drain, rounds=rounds, merge=merge)
            except (land_bump.Refused, land_bump.GhError) as error:
                code = f"{type(error).__name__}: {error}"
        return code, out.getvalue(), runs, prepare, check, posted

    def test_without_merge_it_builds_and_stops(self) -> None:
        code, out, runs, prepare, check, _ = self.land(advisories=["u: hold this"])
        self.assertEqual(code, 0, out)
        self.assertEqual(runs, [])
        self.assertEqual(check.call_args.args[0], f"check {BASE}")
        self.assertEqual(prepare.call_args.args[5:], (BASE, SHA))
        self.assertIn("Ready: `check " + BASE, out)
        self.assertIn("Advisory: comments since the approval", out)
        self.assertIn("u: hold this", out)

    def test_merge_pins_the_head_and_records_the_verified_commit(self) -> None:
        code, out, runs, _, _, posted = self.land(merge=True)
        self.assertEqual(code, 0, out)
        self.assertEqual(runs, [["gh", "pr", "merge", "12", "--repo", "o/r", "--admin",
                                 "--squash", "--match-head-commit", SHA]])
        body = posted.call_args.args[-1]
        for part in ("e" * 40, SHA, BASE, self.BUILT, "exactly what was built",
                     "merge queue did not build"):
            self.assertIn(part, body)
        self.assertIn("the commit that was built", out)

    def test_a_landed_commit_that_differs_is_recorded_and_is_an_error(self) -> None:
        for landed in (("e" * 40, ["c" * 40], self.BUILT),      # `main` moved under the merge
                       ("e" * 40, [BASE], "8" * 40)):           # another tree
            code, out, _, _, _, posted = self.land(merge=True, landed=landed)
            self.assertIn("GhError", code)
            self.assertIn("is not the one built", code)
            self.assertIn("**It is not what was built**", posted.call_args.args[-1])

    def test_a_failed_check_or_changed_tree_never_merges(self) -> None:
        for kwargs, text in (({"check_ok": False}, "failed on"),
                             ({"dirty": " M a.txt"}, "no longer exactly the prepared commit"),
                             ({"head": "3" * 40}, "no longer exactly the prepared commit")):
            code, _, runs, *_ = self.land(merge=True, **kwargs)
            self.assertIn(text, code)
            self.assertEqual(runs, [])

    def test_main_moving_rebuilds_then_gives_up(self) -> None:
        other = "c" * 40
        code, out, runs, prepare, *_ = self.land(merge=True, mains=(BASE, other, other, other))
        self.assertEqual(code, 0, out)
        self.assertEqual([c.args[5] for c in prepare.call_args_list], [BASE, other])
        moving = [f"{i:040x}" for i in range(1, 9)]
        code, _, runs, *_ = self.land(merge=True, mains=moving, rounds=2)
        self.assertIn("kept moving for 2 rounds", code)
        self.assertEqual(runs, [])

    def test_a_queue_that_is_not_empty_blocks_unless_it_drains(self) -> None:
        code, _, runs, prepare, *_ = self.land(merge=True, depths=(2,))
        self.assertIn("still has 2 entries", code)
        prepare.assert_not_called()
        code, out, *_ = self.land(depths=(2, 1, 0), drain=5)
        self.assertEqual(code, 0, out)
        code, _, runs, *_ = self.land(merge=True, depths=(0, 1))
        self.assertIn("no longer empty", code)
        self.assertEqual(runs, [])

    def test_a_refused_merge_is_an_error(self) -> None:
        code, *_ = self.land(merge=True, merge_ok=False)
        self.assertIn("GhError: the merge was refused: not allowed", code)


class MainTests(unittest.TestCase):
    def test_exit_statuses(self) -> None:
        for effect, status in ((land_bump.Refused("x"), 1), (land_bump.GhError("x"), 2)):
            out = io.StringIO()
            with patch.object(land_bump, "land", side_effect=effect), \
                 contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
                self.assertEqual(land_bump.main(["12", SHA]), status)
        for argv in (["12", "abc"], ["12", SHA, "--merge", "--check", "true"]):
            with self.subTest(argv), contextlib.redirect_stderr(io.StringIO()), \
                 self.assertRaises(SystemExit):
                land_bump.main(argv)


if __name__ == "__main__":
    unittest.main()
