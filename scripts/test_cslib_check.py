#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for scripts/cslib_check.py."""

from __future__ import annotations

import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import cslib_check  # noqa: E402


def _git(cwd: Path, *args: str) -> str:
    proc = subprocess.run(
        ["git", *args],
        cwd=cwd,
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout.strip()


def _write_stub(path: Path, body: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(f"#!/usr/bin/env python3\n{body}\n", encoding="utf-8")


class SelectionTests(unittest.TestCase):
    def test_default_selection_excludes_lean_checks(self) -> None:
        selected = [s.name for s in cslib_check.select_checks(only=None, skip=None, with_lean=False)]
        self.assertEqual(
            selected,
            ["hygiene", "axioms", "docstrings", "changed-files", "encoding", "ratchets", "preflight"],
        )

    def test_with_lean_includes_compiled_checks(self) -> None:
        selected = [s.name for s in cslib_check.select_checks(only=None, skip=None, with_lean=True)]
        self.assertIn("frontier-lint", selected)
        self.assertIn("parallel-defs", selected)
        self.assertIn("mk-all", selected)

    def test_only_and_skip_preserve_canonical_order(self) -> None:
        selected = [
            s.name
            for s in cslib_check.select_checks(
                only=["preflight,hygiene", "encoding"],
                skip=["encoding"],
                with_lean=False,
            )
        ]
        self.assertEqual(selected, ["hygiene", "preflight"])

    def test_only_can_select_lean_check_explicitly(self) -> None:
        selected = [s.name for s in cslib_check.select_checks(only=["mk-all"], skip=None, with_lean=False)]
        self.assertEqual(selected, ["mk-all"])

    def test_unknown_check_raises(self) -> None:
        with self.assertRaises(cslib_check.CheckError):
            cslib_check.select_checks(only=["nonexistent"], skip=None, with_lean=False)
        with self.assertRaises(cslib_check.CheckError):
            cslib_check.select_checks(only=None, skip=["bogus"], with_lean=False)


class EndToEndStubRepoTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        _git(self.root, "init", "-b", "main")
        _git(self.root, "config", "user.name", "Test User")
        _git(self.root, "config", "user.email", "test@users.noreply.github.com")

        # Install minimal stub scripts recording their argv into a JSON log.
        self.log_dir = self.root / ".stub_logs"
        self.log_dir.mkdir()
        stub_common = (
            "import json, pathlib, sys\n"
            "log = pathlib.Path('.stub_logs') / (pathlib.Path(__file__).stem + '.jsonl')\n"
            "with log.open('a', encoding='utf-8') as fh:\n"
            "    fh.write(json.dumps(sys.argv[1:]) + '\\n')\n"
        )
        for name in (
            "check_hygiene.py",
            "check_timem.py",
            "check_docs.py",
            "check_operator_manual.py",
            "check_changed_files.py",
            "check_encoding_readability.py",
            "check_root_namespaces.py",
            "check_foundations_layering.py",
            "check_hardness_assumptions.py",
            "check_reduction_witnesses.py",
            "proof_lengths.py",
            "frontier_lint.py",
            "parallel_defs.py",
        ):
            _write_stub(self.root / "scripts" / name, stub_common + "print('ok')\n")

        preflight_stub = stub_common + (
            "payload = {\n"
            "    'checks': [\n"
            "        {'name': 'branch-sanity', 'status': 'PASS', 'summary': 'ok'},\n"
            "    ]\n"
            "}\n"
            "print(json.dumps(payload))\n"
        )
        _write_stub(self.root / "scripts" / "pr_preflight.py", preflight_stub)

        (self.root / "README.md").write_text("hello\n", encoding="utf-8")
        _git(self.root, "add", ".")
        _git(self.root, "commit", "-m", "initial")

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def _run_cli(self, *argv: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            rc = cslib_check.main(["--root", str(self.root), "--base", "main", *argv])
        return rc, out.getvalue(), err.getvalue()

    def test_list_prints_checks_and_exits_zero(self) -> None:
        rc, out, err = self._run_cli("--list")
        self.assertEqual(rc, 0, err)
        self.assertIn("hygiene", out)
        self.assertIn("preflight", out)
        self.assertIn("[with-lean]", out)

    def test_clean_tree_skips_preflight_and_passes(self) -> None:
        rc, out, err = self._run_cli("--json")
        self.assertEqual(rc, 0, err)
        data = json.loads(out)
        self.assertTrue(data["passed"])
        self.assertEqual(data["changed_count"], 0)
        by_name = {c["name"]: c for c in data["checks"]}
        self.assertEqual(by_name["preflight"]["status"], "SKIP")
        self.assertEqual(by_name["hygiene"]["status"], "PASS")
        self.assertEqual(by_name["axioms"]["status"], "PASS")
        self.assertEqual(by_name["docstrings"]["status"], "PASS")
        self.assertEqual(by_name["changed-files"]["status"], "PASS")
        self.assertEqual(by_name["encoding"]["status"], "PASS")
        self.assertEqual(by_name["ratchets"]["status"], "PASS")

    def test_changed_lean_file_is_forwarded_to_hygiene_and_axioms(self) -> None:
        lean_file = self.root / "CslibFrontier" / "Demo.lean"
        lean_file.parent.mkdir(parents=True, exist_ok=True)
        lean_file.write_text("module\n", encoding="utf-8")

        rc, out, err = self._run_cli("--json", "--title", "feat(Demo): add demo")
        self.assertEqual(rc, 0, err)
        data = json.loads(out)
        self.assertTrue(data["passed"])
        self.assertEqual(data["changed_count"], 1)

        hygiene_calls = [
            json.loads(line)
            for line in (self.log_dir / "check_hygiene.jsonl").read_text().splitlines()
        ]
        self.assertTrue(
            any("--check-simp" in c and "CslibFrontier/Demo.lean" in c for c in hygiene_calls),
            hygiene_calls,
        )
        self.assertTrue(
            any("--no-check-simp" in c and "CslibFrontier/Demo.lean" in c for c in hygiene_calls),
            hygiene_calls,
        )
        self.assertTrue(
            any("--added-only" in c and "--max-lines" in c for c in hygiene_calls),
            hygiene_calls,
        )

        pf_calls = [
            json.loads(line)
            for line in (self.log_dir / "pr_preflight.jsonl").read_text().splitlines()
        ]
        self.assertEqual(len(pf_calls), 1)
        self.assertIn("--skip-repo-checks", pf_calls[0])
        self.assertIn("--title", pf_calls[0])
        self.assertIn("feat(Demo): add demo", pf_calls[0])

    def test_all_flag_runs_whole_repo_hygiene(self) -> None:
        rc, out, err = self._run_cli("--only", "hygiene", "--all", "--json")
        self.assertEqual(rc, 0, err)
        hygiene_calls = [
            json.loads(line)
            for line in (self.log_dir / "check_hygiene.jsonl").read_text().splitlines()
        ]
        self.assertIn(["--check-simp"], hygiene_calls)

    def test_failing_subcheck_propagates_exit_one(self) -> None:
        _write_stub(
            self.root / "scripts" / "check_encoding_readability.py",
            "import sys\nprint('encoding violation', file=sys.stderr)\nsys.exit(1)\n",
        )
        rc, out, err = self._run_cli("--only", "encoding")
        self.assertEqual(rc, 1, err)
        self.assertIn("FAIL", out)
        self.assertIn("encoding violation", out)
        self.assertIn("Overall: FAIL", out)

    def test_preflight_warn_respects_strict_flag(self) -> None:
        _write_stub(
            self.root / "scripts" / "pr_preflight.py",
            (
                "import json, sys\n"
                "strict = '--strict' in sys.argv\n"
                "payload = {'checks': [{'name': 'branch-sanity', 'status': 'WARN', 'summary': 'dirty tree'}]}\n"
                "print(json.dumps(payload))\n"
                "sys.exit(1 if strict else 0)\n"
            ),
        )
        (self.root / "README.md").write_text("changed\n", encoding="utf-8")

        rc_lax, out_lax, _ = self._run_cli("--only", "preflight", "--json")
        self.assertEqual(rc_lax, 0)
        d_lax = json.loads(out_lax)
        self.assertTrue(d_lax["passed"])
        self.assertEqual(d_lax["checks"][0]["status"], "WARN")

        rc_strict, out_strict, _ = self._run_cli("--only", "preflight", "--strict", "--json")
        self.assertEqual(rc_strict, 1)
        d_strict = json.loads(out_strict)
        self.assertFalse(d_strict["passed"])
        self.assertEqual(d_strict["checks"][0]["status"], "WARN")

    def test_standalone_preflight_with_lean_omits_skip_repo_checks(self) -> None:
        (self.root / "README.md").write_text("changed\n", encoding="utf-8")
        rc, _, err = self._run_cli("--only", "preflight", "--with-lean", "--json")
        self.assertEqual(rc, 0, err)
        pf_calls = [
            json.loads(line)
            for line in (self.log_dir / "pr_preflight.jsonl").read_text().splitlines()
        ]
        self.assertEqual(len(pf_calls), 1)
        self.assertIn("--with-lean", pf_calls[0])
        self.assertNotIn("--skip-repo-checks", pf_calls[0])

    def test_invalid_base_or_unknown_check_exits_two(self) -> None:
        rc_bad_check, _, err1 = self._run_cli("--only", "nope")
        self.assertEqual(rc_bad_check, 2)
        self.assertIn("unknown check name", err1)

        rc_empty, _, err2 = self._run_cli("--only", "hygiene", "--skip", "hygiene")
        self.assertEqual(rc_empty, 2)
        self.assertIn("no checks selected", err2)

        out, err3 = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err3):
            rc_bad_base = cslib_check.main(
                ["--root", str(self.root), "--base", "refs/heads/does-not-exist", "--only", "hygiene"]
            )
        self.assertEqual(rc_bad_base, 2)
        self.assertIn("git diff", err3.getvalue())


if __name__ == "__main__":
    unittest.main()
