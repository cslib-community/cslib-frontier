"""Unit tests for scripts/bump_next.py."""

from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import bump_next  # noqa: E402
import check_pin  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parents[1]
OLD, NEW = "a" * 40, "b" * 40


def git(root: pathlib.Path, *args: str) -> str:
    return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args],
                          cwd=root, check=True, capture_output=True, text=True).stdout.strip()


class RequirementRevTests(unittest.TestCase):
    def test_real_lakefiles(self) -> None:
        for path, name in (("lakefile.toml", "cslib"), ("docbuild/lakefile.toml", "doc-gen4"),
                           ("guide/lakefile.toml", "verso")):
            text = (ROOT / path).read_text()
            updated = bump_next.set_requirement_rev(text, name, "NEWREV")
            before, after = text.splitlines(), updated.splitlines()
            changed = [(a, b) for a, b in zip(before, after, strict=True) if a != b]
            self.assertEqual([b for _, b in changed], ['rev = "NEWREV"'], path)

    def test_only_the_named_requirement_changes(self) -> None:
        text = ('[[require]]\nname = "a"\nrev = "1"\n\n[[require]]\nname = "b"\n'
                'git = "u"\nrev = "2"\n\n[[lean_lib]]\nname = "c"\n')
        self.assertEqual(bump_next.set_requirement_rev(text, "b", "9"),
                         text.replace('rev = "2"', 'rev = "9"'))

    def test_missing_rev_is_a_failure(self) -> None:
        with self.assertRaises(bump_next.Failure):
            bump_next.set_requirement_rev('[[require]]\nname = "a"\npath = ".."\n', "a", "9")

    def test_does_not_cross_single_bracket_table_header(self) -> None:
        text = ('[[require]]\nname = "cslib"\npath = "../cslib"\n\n'
                '[other]\nrev = "keep-me"\n')
        with self.assertRaises(bump_next.Failure):
            bump_next.set_requirement_rev(text, "cslib", "NEW")

    def test_rev_before_name_in_same_require_block(self) -> None:
        text = ('[other]\nname = "cslib"\nrev = "keep-before"\n\n'
                '[[require]]\nrev = "old" # pinned\ngit = "https://example.test/cslib"\n'
                'name = "cslib"\n\n'
                '[after]\nrev = "keep-after"\n')
        updated = bump_next.set_requirement_rev(text, "cslib", "NEWREV")
        self.assertIn('rev = "keep-before"', updated)
        self.assertIn('rev = "keep-after"', updated)
        self.assertIn('rev = "NEWREV" # pinned', updated)
        self.assertNotIn('rev = "old"', updated)

    def test_single_quoted_and_eof_rev_without_newline(self) -> None:
        text = "[[require]]\nname = 'cslib'\nrev = 'old'"
        self.assertEqual(bump_next.set_requirement_rev(text, "cslib", "new"),
                         "[[require]]\nname = 'cslib'\nrev = 'new'")

    def test_duplicate_rev_or_require_fails(self) -> None:
        dup_rev = '[[require]]\nname = "cslib"\nrev = "1"\nrev = "2"\n'
        with self.assertRaises(bump_next.Failure):
            bump_next.set_requirement_rev(dup_rev, "cslib", "3")
        dup_block = '[[require]]\nname = "cslib"\nrev = "1"\n\n[[require]]\nname = "cslib"\nrev = "2"\n'
        with self.assertRaises(bump_next.Failure):
            bump_next.set_requirement_rev(dup_block, "cslib", "3")

    def test_escapes_backslashes_and_quotes_and_round_trips_toml(self) -> None:
        cases = [
            ('[[require]]\nname = "cslib"\nrev = "old"\n', r"a\b"),
            ('[[require]]\nname = "cslib"\nrev = "old"\n', r"a\x"),
            ('[[require]]\nname = "cslib"\nrev = "old"\n', r'a"b\c'),
            ("[[require]]\nname = 'cslib'\nrev = 'old'\n", r"a\b"),
            ("[[require]]\nname = 'cslib'\nrev = 'old'\n", r"a'\b"),
            ("[[require]]\nname = 'cslib'\nrev = 'old'\n", r'''a'"\x'''),
        ]
        for lakefile, rev in cases:
            with self.subTest(lakefile=lakefile, rev=rev):
                updated = bump_next.set_requirement_rev(lakefile, "cslib", rev)
                parsed = tomllib.loads(updated)
                self.assertEqual(parsed["require"][0]["rev"], rev)

    def test_rejects_control_characters_in_rev(self) -> None:
        lakefile_double = '[[require]]\nname = "cslib"\nrev = "old"\n'
        lakefile_single = "[[require]]\nname = 'cslib'\nrev = 'old'\n"
        for bad in ("v1\n", "v1\r", "v1\x00", "v1\x07", "v1\x08", "v1\t", "v1\x7f"):
            for lakefile in (lakefile_double, lakefile_single):
                with self.subTest(bad=bad, single="'old'" in lakefile):
                    with self.assertRaises(bump_next.Failure):
                        bump_next.set_requirement_rev(lakefile, "cslib", bad)

    def test_ignores_multiline_toml_strings_containing_fake_require_and_rev(self) -> None:
        # Fake `rev` and `[other]` inside `"""..."""` (including escaped `\"""` and `""""` close).
        text_basic = (
            'note = """\n'
            '\\"""\n'
            '[[require]]\n'
            'name = "cslib"\n'
            'rev = "fake-top"\n'
            '""""\n\n'
            '[[require]]\n'
            'name = "cslib"\n'
            'desc = """\n'
            'rev = "fake-inner"\n'
            '[other]\n'
            '"""\n'
            'rev = "real"\n'
        )
        updated = bump_next.set_requirement_rev(text_basic, "cslib", "NEWREV")
        parsed = tomllib.loads(updated)
        self.assertEqual(parsed["require"][0]["rev"], "NEWREV")
        self.assertIn('rev = "fake-top"', parsed["note"])
        self.assertIn('rev = "fake-inner"', parsed["require"][0]["desc"])

        # Fake `[[require]]` inside `'''...'''` with literal trailing backslash before `'''`.
        text_literal = (
            "note = '''\n"
            '[[require]]\n'
            'name = "cslib"\n'
            'rev = "fake-lit"\n'
            "\\'''\n\n"
            '[[require]]\n'
            'name = "cslib"\n'
            'rev = "real-lit"\n'
        )
        updated_lit = bump_next.set_requirement_rev(text_literal, "cslib", "NEWLIT")
        parsed_lit = tomllib.loads(updated_lit)
        self.assertEqual(parsed_lit["require"][0]["rev"], "NEWLIT")
        self.assertIn('rev = "fake-lit"', parsed_lit["note"])

        # Only a fake `rev` inside `"""..."""` (no real `rev`) must fail rather than edit the string.
        fake_only = (
            '[[require]]\n'
            'name = "cslib"\n'
            'desc = """\n'
            'rev = "fake-only"\n'
            '"""\n'
        )
        with self.assertRaises(bump_next.Failure):
            bump_next.set_requirement_rev(fake_only, "cslib", "NEWREV")

    def test_invalid_toml_after_update_fails(self) -> None:
        broken = '[[require]]\nname = "cslib"\nrev = "old"\nbroken = [\n'
        with self.assertRaises(bump_next.Failure):
            bump_next.set_requirement_rev(broken, "cslib", "NEWREV")


class MergeTests(unittest.TestCase):
    def repository(self, directory: str, theirs: str) -> pathlib.Path:
        root = pathlib.Path(directory)
        git(root, "init", "-q", "-b", "work")
        (root / "f").write_text("base\n")
        git(root, "add", "-A")
        git(root, "commit", "-qm", "base")
        git(root, "checkout", "-q", "-b", "main")
        (root / theirs).write_text("main\n")
        git(root, "add", "-A")
        git(root, "commit", "-qm", "main")
        git(root, "update-ref", "refs/remotes/origin/main", "main")
        git(root, "checkout", "-q", "work")
        (root / "f").write_text("work\n")
        git(root, "commit", "-qam", "work")
        return root

    def test_clean_merge(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = self.repository(directory, "g")
            bump_next.merge_main(root)
            self.assertEqual((root / "g").read_text(), "main\n")
            self.assertEqual(len(git(root, "show", "-s", "--format=%P").split()), 2)

    def test_conflict_is_abandoned_and_names_the_files(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = self.repository(directory, "f")
            head = git(root, "rev-parse", "HEAD")
            with self.assertRaises(bump_next.Failure) as raised:
                bump_next.merge_main(root)
            self.assertIn("- `f`", str(raised.exception))
            self.assertEqual(git(root, "rev-parse", "HEAD"), head)
            self.assertEqual(git(root, "status", "--porcelain"), "")


class AdvancePinTests(unittest.TestCase):
    def tree(self, directory: str) -> pathlib.Path:
        root = pathlib.Path(directory)
        git(root, "init", "-q")
        (root / "lakefile.toml").write_text(
            f'[[require]]\nname = "cslib"\ngit = "{check_pin.CSLIB_URL}"\nrev = "{OLD}"\n')
        (root / "lean-toolchain").write_text("leanprover/lean4:v1\n")
        (root / "lake-manifest.json").write_text("{}\n")
        for project, generator in bump_next.GENERATORS:
            (root / project).mkdir()
            (root / project / "lakefile.toml").write_text(
                f'[[require]]\nname = "{generator}"\nrev = "v1"\n')
            (root / project / "lean-toolchain").write_text("leanprover/lean4:v1\n")
            (root / project / "lake-manifest.json").write_text("{}\n")
        git(root, "add", "-A")
        git(root, "commit", "-qm", "base")
        return root

    def advance(self, root: pathlib.Path, *, problems=(), stray=False):
        calls = []
        real_out = bump_next.out

        def out(command, *, cwd, env=None, timeout=3600):
            if command[0] == "lake":
                calls.append((command, cwd.name, env))
                (cwd / "lake-manifest.json").write_text('{"updated": true}\n')
                if stray:
                    (root / "lakefile.toml").with_name("stray.txt").write_text("x\n")
                    git(root, "add", "-N", "stray.txt")
                return ""
            if command[:3] == [sys.executable, "-B", "scripts/check_docs.py"]:
                return ""
            return real_out(command, cwd=cwd, env=env, timeout=timeout)

        with mock.patch.object(bump_next, "out", out), \
                mock.patch.dict("os.environ", {"GH_TOKEN": "secret", "PUSH_TOKEN": "secret"}):
            made = bump_next.advance_pin(
                root, NEW, fetch=lambda endpoint, raw=False: "leanprover/lean4:v2\n",
                check=lambda *files: list(problems))
        return made, calls

    def test_commits_only_pin_files_without_tokens(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = self.tree(directory)
            made, calls = self.advance(root)
            self.assertTrue(made)
            self.assertEqual([(command, where) for command, where, _ in calls],
                             [(["lake", "update", "cslib"], root.name),
                              (["lake", "update"], "docbuild"), (["lake", "update"], "guide")])
            for _, _, env in calls:
                self.assertNotIn("GH_TOKEN", env)
                self.assertNotIn("PUSH_TOKEN", env)
                self.assertEqual(env["MATHLIB_NO_CACHE_ON_UPDATE"], "1")
            changed = set(git(root, "show", "--name-only", "--format=", "HEAD").split())
            self.assertEqual(changed, set(check_pin.PIN_FILES))
            self.assertIn(f'rev = "{NEW}"', (root / "lakefile.toml").read_text())
            self.assertIn('rev = "v2"', (root / "guide/lakefile.toml").read_text())
            self.assertEqual((root / "docbuild/lean-toolchain").read_text(),
                             "leanprover/lean4:v2\n")
            self.assertIn(f"advance cslib to {NEW[:7]}", git(root, "show", "-s", "--format=%s"))

    def test_current_pin_is_a_no_op(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = self.tree(directory)
            with mock.patch.object(bump_next, "out", side_effect=AssertionError):
                self.assertFalse(bump_next.advance_pin(root, OLD, fetch=None, check=None))

    def test_rejected_pins_are_rolled_back(self) -> None:
        for kwargs in ({"problems": ["off main"]}, {"stray": True}):
            with tempfile.TemporaryDirectory() as directory:
                root = self.tree(directory)
                head = git(root, "rev-parse", "HEAD")
                with self.assertRaises(bump_next.Failure) as raised:
                    self.advance(root, **kwargs)
                self.assertIn("could not be advanced", str(raised.exception))
                self.assertEqual(git(root, "rev-parse", "HEAD"), head)
                self.assertEqual(git(root, "diff", "HEAD", "--", *check_pin.PIN_FILES), "")


class ReportTests(unittest.TestCase):
    def report(self, problems, issue, *, green=False, dry_run=False):
        with mock.patch.object(bump_next, "tracking_issue", return_value=issue), \
                mock.patch.object(bump_next, "out", return_value="") as out:
            result = bump_next.report("o/r", problems, green=green, head=NEW, cwd=ROOT,
                                      dry_run=dry_run)
        return result, [call.args[0] for call in out.call_args_list]

    def test_opens_one_issue_with_a_marker(self) -> None:
        result, commands = self.report([("merge", "conflict"), ("ci", "red")], None)
        self.assertEqual(result, "opened the tracking issue")
        self.assertEqual(commands[0][:3], ["gh", "issue", "create"])
        body = commands[0][commands[0].index("--body") + 1]
        self.assertIn("conflict\n\nred", body)
        self.assertEqual(bump_next.MARKER.search(body)[1], "ci merge")

    def test_comments_when_the_problems_change_and_not_otherwise(self) -> None:
        result, commands = self.report([("ci", "red")], {"number": 7, "marker": "merge"})
        self.assertEqual(result, "commented on #7")
        self.assertEqual(commands[0][:4], ["gh", "issue", "comment", "7"])
        result, commands = self.report([("ci", "red")], {"number": 7, "marker": "ci"})
        self.assertEqual((result, commands), ("#7 already reports this", []))

    def test_closes_only_when_green(self) -> None:
        issue = {"number": 7, "marker": "ci"}
        self.assertEqual(self.report([], issue), ("nothing to report", []))
        result, commands = self.report([], issue, green=True)
        self.assertEqual(result, "closed #7")
        self.assertEqual(commands[0][:4], ["gh", "issue", "close", "7"])
        self.assertEqual(self.report([], None, green=True), ("nothing to report", []))

    def test_dry_run_writes_nothing(self) -> None:
        result, commands = self.report([("pin", "no tag")], None, dry_run=True)
        self.assertIn("would report", result)
        self.assertEqual(commands, [])
        self.assertEqual(self.report([], {"number": 7, "marker": "x"}, green=True, dry_run=True),
                         ("closed #7", []))


class TrackingIssueTests(unittest.TestCase):
    def test_paginates_comments_past_100(self) -> None:
        commands: list[list[str]] = []
        issue_json = ('[{"number": 7, "title": "ci: bump/next needs attention", '
                      '"body": "initial <!-- bump-next: merge -->"}]')
        page1 = "[" + ",".join(
            '{"body": "old <!-- bump-next: ci -->"}' for _ in range(100)
        ) + "]"
        page2 = '[{"body": "latest <!-- bump-next: pin -->"}]'

        def fake_out(command, *, cwd, env=None, timeout=3600):
            commands.append(command)
            if command[:3] == ["gh", "issue", "list"]:
                return issue_json
            if command[:3] == ["gh", "api", "--paginate"]:
                return page1 + page2
            raise AssertionError(f"unexpected command: {command}")

        with mock.patch.object(bump_next, "out", fake_out):
            issue = bump_next.tracking_issue("o/r", cwd=ROOT)
        self.assertEqual(issue, {"number": 7, "marker": "pin"})
        self.assertEqual(
            commands[1],
            ["gh", "api", "--paginate", "repos/o/r/issues/7/comments?per_page=100"],
        )

    def test_empty_comments_page_uses_issue_body_marker(self) -> None:
        issue_json = ('[{"number": 9, "title": "ci: bump/next needs attention", '
                      '"body": "<!-- bump-next: ci -->"}]')

        def fake_out(command, *, cwd, env=None, timeout=3600):
            if command[:3] == ["gh", "issue", "list"]:
                return issue_json
            return "[]\n"

        with mock.patch.object(bump_next, "out", fake_out):
            self.assertEqual(bump_next.tracking_issue("o/r", cwd=ROOT),
                             {"number": 9, "marker": "ci"})

    def test_non_list_paginated_response_fails(self) -> None:
        with mock.patch.object(bump_next, "out", return_value='{"message": "bad"}'):
            with self.assertRaises(bump_next.Failure):
                bump_next.gh_json("repos/o/r/issues/1/comments?per_page=100",
                                  cwd=ROOT, paginate=True)


class CiStateTests(unittest.TestCase):
    def state(self, runs):
        with mock.patch.object(bump_next, "gh_json", return_value={"workflow_runs": runs}):
            return bump_next.ci_state("o/r", NEW, cwd=ROOT)[0]

    def test_newest_run_decides(self) -> None:
        run = lambda created, status, conclusion: {  # noqa: E731
            "created_at": created, "status": status, "conclusion": conclusion, "html_url": "u"}
        self.assertEqual(self.state([]), "none")
        self.assertEqual(self.state([run("1", "completed", "failure"),
                                     run("2", "completed", "success")]), "success")
        self.assertEqual(self.state([run("2", "completed", "timed_out"),
                                     run("1", "completed", "success")]), "failure")
        self.assertEqual(self.state([run("1", "in_progress", None)]), "running")
        # A cancelled run says nothing about the head: start another.
        self.assertEqual(self.state([run("1", "completed", "cancelled")]), "none")


class RunTests(unittest.TestCase):
    def run_job(self, *, exists=True, ci=("success", "u"), merge=None, pin=False, pushed=None,
                dry_run=False, token="t0ken", require_token=True):
        """Run with Git and GitHub replaced: `merge` and `pushed` are the errors those steps
        raise, `pin` whether the pin moves. The credential inputs are explicit (by default
        those of a scheduled run with its secret), so the outcome does not depend on whether
        the tests themselves run in GitHub Actions. Returns the log, the reported problems and
        `green`, and the commands that would have changed GitHub."""
        heads = iter([OLD, NEW if (pin or (merge is None and not exists)) else OLD])
        commands = []

        def out(command, *, cwd, env=None, timeout=3600):
            commands.append(command)
            if command[:2] == ["git", "ls-remote"]:
                if command[2] == check_pin.CSLIB_URL:
                    return f"{NEW}\trefs/heads/main\n"
                return "x\n" if exists else ""
            if command[:2] == ["git", "rev-parse"]:
                return next(heads) + "\n"
            return ""

        reported = {}

        def report(repo, problems, *, green, head, cwd, dry_run):
            reported.update(problems=[kind for kind, _ in problems], green=green, head=head)
            return "reported"

        with mock.patch.object(bump_next, "out", out), \
                mock.patch.object(bump_next, "merge_main", side_effect=merge), \
                mock.patch.object(bump_next, "advance_pin", return_value=pin), \
                mock.patch.object(bump_next, "push", side_effect=pushed) as push, \
                mock.patch.object(bump_next, "ci_state", return_value=ci), \
                mock.patch.object(bump_next, "report", report):
            log, updated = bump_next.run("o/r", pathlib.Path("/nonexistent/tree"),
                                         dry_run=dry_run, pin=True, token=token,
                                         require_token=require_token, root=ROOT)
        reported["updated"] = updated
        reported["push_token"] = push.call_args.args[2] if push.called else None
        dispatched = any(command[:3] == ["gh", "workflow", "run"] for command in commands)
        return log, reported, push.called, dispatched

    def test_current_green_branch_changes_nothing(self) -> None:
        _, reported, pushed, dispatched = self.run_job()
        self.assertEqual((reported["problems"], reported["green"]), ([], True))
        self.assertFalse(pushed or dispatched)
        self.assertTrue(reported["updated"])

    def test_moved_pin_is_pushed_and_built(self) -> None:
        _, reported, pushed, dispatched = self.run_job(pin=True)
        self.assertTrue(pushed and dispatched)
        self.assertEqual((reported["green"], reported["head"]), (False, NEW))

    def test_failed_ci_is_reported_even_when_the_branch_moves(self) -> None:
        _, reported, _, dispatched = self.run_job(ci=("failure", "u"), pin=True)
        self.assertEqual(reported["problems"], ["ci"])
        self.assertTrue(dispatched)
        _, reported, pushed, dispatched = self.run_job(ci=("failure", "u"))
        self.assertEqual(reported["problems"], ["ci"])
        self.assertFalse(pushed or dispatched)

    def test_conflict_leaves_the_pin_and_the_branch(self) -> None:
        _, reported, pushed, dispatched = self.run_job(merge=bump_next.Failure("conflict"))
        self.assertEqual(reported["problems"], ["merge"])
        self.assertFalse(pushed or dispatched)

    def test_head_without_a_run_gets_one(self) -> None:
        _, _, pushed, dispatched = self.run_job(ci=("none", ""))
        self.assertTrue(dispatched and not pushed)

    def test_new_branch_is_created(self) -> None:
        _, reported, pushed, dispatched = self.run_job(exists=False, pin=True)
        self.assertTrue(pushed and dispatched)
        self.assertEqual(reported["problems"], [])

    def test_rejected_push_is_reported_and_starts_no_run(self) -> None:
        _, reported, _, dispatched = self.run_job(pin=True, pushed=bump_next.Failure("no"))
        self.assertEqual(reported["problems"], ["push"])
        self.assertFalse(dispatched)
        self.assertEqual(reported["head"], OLD)
        self.assertFalse(reported["updated"])

    def test_other_problems_do_not_fail_the_run(self) -> None:
        for kwargs in ({"merge": bump_next.Failure("conflict")}, {"ci": ("failure", "u")}):
            self.assertTrue(self.run_job(**kwargs)[1]["updated"])

    def test_required_token_missing_does_no_work_and_reports_it(self) -> None:
        log, reported, pushed, dispatched = self.run_job(pin=True, token="")
        self.assertFalse(reported["updated"])
        self.assertEqual(reported["problems"], ["token"])
        self.assertFalse(pushed or dispatched)
        self.assertEqual(log[0], "no PUSH_TOKEN: nothing was merged, pinned or pushed")

    def test_permitted_credential_cases_push(self) -> None:
        # A scheduled run with its secret, and a maintainer's run with their own credentials.
        for token, require_token in (("t0ken", True), ("", False), ("t0ken", False)):
            with self.subTest(token=token, require_token=require_token):
                _, reported, pushed, dispatched = self.run_job(
                    pin=True, token=token, require_token=require_token)
                self.assertTrue(reported["updated"] and pushed and dispatched)
                self.assertEqual(reported["push_token"], token)
        # A dry run needs no token.
        self.assertTrue(self.run_job(pin=True, dry_run=True, token="")[1]["updated"])

    def test_outcome_does_not_depend_on_the_callers_environment(self) -> None:
        for environment in ({"GITHUB_ACTIONS": "true", "PUSH_TOKEN": ""},
                            {"GITHUB_ACTIONS": "", "PUSH_TOKEN": "other"}):
            with mock.patch.dict("os.environ", environment):
                self.assertEqual(self.run_job(pin=True)[1]["push_token"], "t0ken")
                self.assertFalse(self.run_job(pin=True, token="")[1]["updated"])
                self.assertTrue(
                    self.run_job(pin=True, token="", require_token=False)[1]["updated"])


class PushTests(unittest.TestCase):
    TOKEN = "ghp_t0kenValue123"
    ENCODED = bump_next.basic_auth(TOKEN)

    def setUp(self) -> None:
        # Each test starts with no credential known to the redactor.
        patcher = mock.patch.object(bump_next, "_SECRETS", set())
        patcher.start()
        self.addCleanup(patcher.stop)

    def test_token_reaches_git_through_its_environment_never_argv(self) -> None:
        done = subprocess.CompletedProcess([], 0, "", "")
        with mock.patch.object(bump_next.subprocess, "run", return_value=done) as run, \
                mock.patch.dict("os.environ", {"GIT_TRACE": "1", "GIT_CURL_VERBOSE": "1",
                                               "GIT_CONFIG_COUNT": "1", "GH_TOKEN": "other"}):
            bump_next.push(ROOT, "o/r", self.TOKEN)
        command, env = run.call_args.args[0], run.call_args.kwargs["env"]
        self.assertEqual(command, ["git", "push", "https://github.com/o/r.git",
                                   "HEAD:refs/heads/bump/next"])
        self.assertNotIn(self.TOKEN, " ".join(command))
        self.assertNotIn(self.ENCODED, " ".join(command))
        # One more configuration entry after the caller's, and no tracing of the header.
        self.assertEqual(env["GIT_CONFIG_COUNT"], "2")
        self.assertEqual(env["GIT_CONFIG_KEY_1"], "http.https://github.com/.extraheader")
        self.assertEqual(env["GIT_CONFIG_VALUE_1"], f"AUTHORIZATION: basic {self.ENCODED}")
        self.assertNotIn("GIT_TRACE", env)
        self.assertNotIn("GIT_CURL_VERBOSE", env)

    def test_workflow_token_is_never_used_to_push(self) -> None:
        done = subprocess.CompletedProcess([], 0, "", "")
        with mock.patch.object(bump_next.subprocess, "run", return_value=done) as run, \
                mock.patch.dict("os.environ", {"PUSH_TOKEN": "", "GH_TOKEN": "workflow-token",
                                               "GITHUB_TOKEN": "workflow-token"}):
            bump_next.push(ROOT, "o/r")
        env = run.call_args.kwargs["env"]
        self.assertFalse(any(key.startswith("GIT_CONFIG_") for key in env))

    def assert_clean(self, text: str) -> None:
        self.assertNotIn(self.TOKEN, text)
        self.assertNotIn(self.ENCODED, text)

    def test_timeout_message_has_neither_the_token_nor_its_encoding(self) -> None:
        def timed_out(command, **kwargs):
            # What Python raises: its text repeats the whole command.
            raise subprocess.TimeoutExpired(command, kwargs["timeout"])

        with mock.patch.object(bump_next.subprocess, "run", timed_out), \
                mock.patch.dict("os.environ", {"PUSH_TOKEN": self.TOKEN}):
            with self.assertRaises(bump_next.Failure) as raised:
                bump_next.push(ROOT, "o/r", self.TOKEN)
        self.assertEqual(str(raised.exception),
                         "`git push https://github.com/o/r.git` timed out after 600 s")
        self.assert_clean(str(raised.exception))
        self.assertIsNone(raised.exception.__cause__)
        self.assertTrue(raised.exception.__suppress_context__)

    def assert_no_fragment(self, text: str, length: int = 6) -> None:
        """No run of `length` characters of the token, or of its encoding, is in `text`."""
        for secret in (self.TOKEN, self.ENCODED):
            for start in range(len(secret) - length + 1):
                self.assertNotIn(secret[start:start + length], text)

    def straddling(self, secret: str, limit: int = 1500) -> str:
        """Output whose last `limit` characters begin in the middle of `secret`."""
        text = "fatal: sent " + secret + "x" * (limit - len(secret) // 2)
        cut = text[-limit:]
        self.assertTrue(cut.startswith(secret[len(secret) - len(secret) // 2:]))
        self.assertNotIn(secret, cut)  # exact-match redaction after the cut would miss it
        return text

    def test_cut_inside_a_credential_leaves_no_fragment_anywhere(self) -> None:
        # The credential is given to `push` alone: no environment variable holds it.
        for secret in (self.TOKEN, self.ENCODED):
            failed = subprocess.CompletedProcess([], 128, "", self.straddling(secret))
            printed = []
            with mock.patch.object(bump_next.subprocess, "run", return_value=failed), \
                    mock.patch.dict("os.environ", {"PUSH_TOKEN": "", "GH_TOKEN": ""}), \
                    mock.patch("builtins.print",
                               lambda *args, **kwargs: printed.append(" ".join(map(str, args)))):
                with self.assertRaises(bump_next.Failure) as raised:
                    bump_next.push(ROOT, "o/r", self.TOKEN)
            # The failure, which the tracking issue repeats, has no Git output at all.
            self.assertEqual(str(raised.exception),
                             "The push to `bump/next` was rejected (`git push` exited 128). "
                             "The job's log has Git's message.")
            # The job's log has the output, redacted before it was shortened.
            self.assertIn("sent ***x", printed[0])
            self.assert_no_fragment("\n".join(printed) + str(raised.exception))

    def test_other_command_failures_are_redacted_before_they_are_shortened(self) -> None:
        bump_next.protect(self.TOKEN)
        for secret in (self.TOKEN, self.ENCODED):
            failed = subprocess.CompletedProcess([], 1, "", self.straddling(secret))
            with mock.patch.object(bump_next.subprocess, "run", return_value=failed):
                with self.assertRaises(bump_next.Failure) as command_failure:
                    bump_next.out(["lake", "update"], cwd=ROOT)
                with self.assertRaises(bump_next.Failure) as merge_failure:
                    bump_next.merge_main(ROOT)
            for failure in (command_failure, merge_failure):
                self.assertIn("***", str(failure.exception))
                self.assert_no_fragment(str(failure.exception))

    def test_run_protects_its_token_and_main_withholds_it_from_other_commands(self) -> None:
        seen = {}

        def run(repo, tree, *, token, **kwargs):
            seen.update(token=token, inherited=bump_next.os.environ.get("PUSH_TOKEN"))
            raise OSError(f"cannot reach {token} / {bump_next.basic_auth(token)}")

        printed = []
        with mock.patch.object(bump_next, "run", run), \
                mock.patch.dict("os.environ", {"PUSH_TOKEN": self.TOKEN}), \
                mock.patch("builtins.print",
                           lambda *args, **kwargs: printed.append(" ".join(map(str, args)))):
            self.assertEqual(bump_next.main([]), 1)
        self.assertEqual(seen, {"token": self.TOKEN, "inherited": None})
        self.assertEqual(printed, ["bump_next: OSError: cannot reach *** / ***"])

    def test_whole_run_prints_nothing_secret_when_the_push_times_out_or_echoes(self) -> None:
        echoed = subprocess.CompletedProcess(
            [], 1, "", f"fatal: header AUTHORIZATION: basic {self.ENCODED} for {self.TOKEN}")

        def timed_out(command, **kwargs):
            raise subprocess.TimeoutExpired([*command, self.ENCODED], kwargs["timeout"])

        for behaviour in (timed_out, lambda command, **kwargs: echoed, OSError(self.TOKEN),
                          subprocess.TimeoutExpired(["git", self.ENCODED], 1)):
            printed = []
            patch = (mock.patch.object(bump_next, "run", side_effect=behaviour)
                     if isinstance(behaviour, Exception)
                     else mock.patch.object(bump_next.subprocess, "run", behaviour))
            with patch, mock.patch.dict("os.environ", {"PUSH_TOKEN": self.TOKEN}), \
                    mock.patch("builtins.print",
                               lambda *args, **kwargs: printed.append(" ".join(map(str, args)))):
                if isinstance(behaviour, Exception):
                    self.assertEqual(bump_next.main(["--dry-run"]), 1)
                else:
                    with self.assertRaises(bump_next.Failure) as raised:
                        bump_next.push(ROOT, "o/r", self.TOKEN)
                    printed.append(str(raised.exception))
            self.assertTrue(printed)
            self.assert_clean("\n".join(printed))

    def test_ruleset_rejection_names_the_role_the_token_needs(self) -> None:
        failed = subprocess.CompletedProcess(
            [], 1, "", "remote: error: GH013: Repository rule violations found for "
                       "refs/heads/bump/next.\nremote: - Cannot update this protected ref.")
        with mock.patch.object(bump_next, "sh", return_value=failed), \
                mock.patch("builtins.print"):
            with self.assertRaises(bump_next.Failure) as raised:
                bump_next.push(ROOT, "o/r")
        self.assertIn("admin or maintain role", str(raised.exception))
        self.assertIn("BUMP_NEXT_TOKEN", str(raised.exception))
        self.assertIn("(`git push` exited 1)", str(raised.exception))
        # Git's own words stay out of what the tracking issue repeats.
        self.assertNotIn("GH013", str(raised.exception))
        self.assertNotIn("remote:", str(raised.exception))

    def test_workflow_rejection_names_the_secret(self) -> None:
        failed = subprocess.CompletedProcess(
            [], 1, "", "refusing to allow a GitHub App to create or update workflow "
                       "`.github/workflows/x.yml` without `workflows` permission")
        with mock.patch.object(bump_next, "sh", return_value=failed), \
                mock.patch("builtins.print"):
            with self.assertRaises(bump_next.Failure) as raised:
                bump_next.push(ROOT, "o/r")
        self.assertIn("BUMP_NEXT_TOKEN", str(raised.exception))



class MainTests(unittest.TestCase):
    def test_exit_status_says_whether_the_branch_could_be_updated(self) -> None:
        for updated, status in ((True, 0), (False, bump_next.NOT_UPDATED)):
            with mock.patch.object(bump_next, "run", return_value=(["log"], updated)), \
                    mock.patch.object(bump_next, "sh"), mock.patch("builtins.print"):
                self.assertEqual(bump_next.main(["--dry-run"]), status)

    def test_workflow_gives_the_push_only_the_secret(self) -> None:
        workflow = (ROOT / ".github/workflows/bump-next.yml").read_text()
        self.assertIn("PUSH_TOKEN: ${{ secrets.BUMP_NEXT_TOKEN }}\n", workflow)
        self.assertIn("contents: read ", workflow)
        self.assertNotIn("contents: write", workflow.split("jobs:", 1)[1])
        self.assertIn("persist-credentials: false", workflow)

    def test_cleans_up_temp_parent_directory_on_exit_and_error(self) -> None:
        for behavior, create_tree, expected_code in (
            (lambda repo, tree, **kw: (["ok"], True), False, 0),
            (lambda repo, tree, **kw: (["ok"], True), True, 0),
            (lambda repo, tree, **kw: (_ for _ in ()).throw(bump_next.Failure("boom")), True, 1),
            (lambda repo, tree, **kw: (_ for _ in ()).throw(OSError("io")), False, 1),
        ):
            with self.subTest(create_tree=create_tree, expected_code=expected_code):
                seen_trees: list[pathlib.Path] = []
                removed: list[list[str]] = []

                def fake_run(repo, tree, **kw):
                    seen_trees.append(tree)
                    if create_tree:
                        tree.mkdir(parents=True)
                        (tree / "file").write_text("x")
                    return behavior(repo, tree, **kw)

                def fake_sh(command, *, cwd, env=None, timeout=3600):
                    removed.append(command)
                    return subprocess.CompletedProcess(command, 0, "", "")

                with mock.patch.object(bump_next, "run", fake_run), \
                        mock.patch.object(bump_next, "sh", fake_sh), \
                        mock.patch("builtins.print"):
                    self.assertEqual(bump_next.main(["--dry-run"]), expected_code)
                self.assertEqual(len(seen_trees), 1)
                self.assertFalse(seen_trees[0].parent.exists())
                if create_tree:
                    self.assertEqual(
                        removed,
                        [["git", "worktree", "remove", "--force", str(seen_trees[0])]],
                    )
                else:
                    self.assertEqual(removed, [])

    def test_keep_worktree_preserves_temp_parent_directory(self) -> None:
        seen_trees: list[pathlib.Path] = []

        def fake_run(repo, tree, **kw):
            seen_trees.append(tree)
            tree.mkdir(parents=True)
            return ["ok"], True

        with mock.patch.object(bump_next, "run", fake_run), mock.patch("builtins.print"):
            self.assertEqual(bump_next.main(["--dry-run", "--keep-worktree"]), 0)
        self.assertEqual(len(seen_trees), 1)
        try:
            self.assertTrue(seen_trees[0].exists())
            self.assertTrue(seen_trees[0].parent.exists())
        finally:
            bump_next.shutil.rmtree(seen_trees[0].parent, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
