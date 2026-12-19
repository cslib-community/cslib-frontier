#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit and integration tests for scripts/preflight_pr.py."""

from __future__ import annotations

import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import preflight_pr as pf  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts" / "preflight_pr.py"


def _git_env() -> dict[str, str]:
    return {
        **os.environ,
        "GIT_AUTHOR_NAME": "Ada Lovelace",
        "GIT_AUTHOR_EMAIL": "adalovelace@users.noreply.github.com",
        "GIT_COMMITTER_NAME": "Ada Lovelace",
        "GIT_COMMITTER_EMAIL": "adalovelace@users.noreply.github.com",
    }


def _stub_script(body: str) -> str:
    return "#!/usr/bin/env python3\nimport json, pathlib, sys\n" + body


class ArgParseTests(unittest.TestCase):
    def test_defaults(self) -> None:
        args = pf.build_parser().parse_args([])
        self.assertEqual(args.base, "origin/main")
        self.assertIsNone(args.pr_body)
        self.assertFalse(args.json)
        self.assertFalse(args.strict)
        self.assertFalse(args.skip_lean)
        self.assertFalse(args.check_imports)
        self.assertFalse(args.no_color)
        self.assertEqual(args.jobs, pf.DEFAULT_JOBS)
        self.assertEqual(args.timeout, pf.DEFAULT_SUBPROCESS_TIMEOUT_S)

    def test_all_flags(self) -> None:
        args = pf.build_parser().parse_args([
            "--base", "main",
            "--pr-body", "body.md",
            "--json",
            "--strict",
            "--skip-lean",
            "--check-imports",
            "--no-color",
            "--jobs", "2",
            "--timeout", "45",
            "--root", "/tmp",
        ])
        self.assertEqual(args.base, "main")
        self.assertEqual(args.pr_body, "body.md")
        self.assertTrue(args.json)
        self.assertTrue(args.strict)
        self.assertTrue(args.skip_lean)
        self.assertTrue(args.check_imports)
        self.assertTrue(args.no_color)
        self.assertEqual(args.jobs, 2)
        self.assertEqual(args.timeout, 45)
        self.assertEqual(args.root, Path("/tmp"))

    def test_invalid_jobs_and_timeout_exit_2(self) -> None:
        for flag in (["--jobs", "0"], ["--timeout", "0"]):
            err = io.StringIO()
            with contextlib.redirect_stderr(err), self.assertRaises(SystemExit) as ctx:
                pf.main(flag)
            self.assertEqual(ctx.exception.code, 2)


class ProofLengthsParserTests(unittest.TestCase):
    def test_clean_output(self) -> None:
        stdout = (
            "### Long-proof notice (advisory)\n\n"
            "0 added or lengthened proofs over 60 lines. "
            "The review record's *Proofs* answer names each of them.\n"
        )
        parsed = pf.parse_proof_lengths_output(stdout)
        self.assertFalse(parsed["has_findings"])
        self.assertEqual(parsed["standalone_over_100"], [])
        self.assertEqual(parsed["private_splits_over_100"], [])

    def test_highlights_standalone_over_100_and_private_split_over_100(self) -> None:
        stdout = (
            "### Long-proof notice (advisory)\n\n"
            "2 added or lengthened proofs over 60 lines.\n\n"
            "- 145 lines: `Cslib.Demo.hugeThm` (CslibFrontier/Demo.lean:42)\n"
            "- 78 lines: `Cslib.Demo.midThm` (CslibFrontier/Demo.lean:210)\n\n"
            "### Single-use private proof-split notice (advisory)\n\n"
            "2 added or modified proof(s) call single-use `private` helper(s).\n\n"
            "- 55 lines (122 combined with 2 single-use `private` helpers: "
            "`part1` 34L, `part2` 33L; crosses >60, >100): "
            "`Cslib.Demo.splitHeavy` (CslibFrontier/Demo.lean:310)\n"
            "- 45 lines (80 combined with 1 single-use `private` helper: "
            "`aux` 35L; crosses >60): "
            "`Cslib.Demo.splitMid` (CslibFrontier/Demo.lean:400)\n\n"
            "### Semicolon-packing notice (advisory)\n\n"
            "1 added or modified proof(s) use sequential `;`-packing.\n"
        )
        parsed = pf.parse_proof_lengths_output(stdout)
        self.assertTrue(parsed["has_findings"])
        self.assertEqual(
            parsed["standalone_over_100"],
            [{
                "lines": 145,
                "name": "Cslib.Demo.hugeThm",
                "location": "CslibFrontier/Demo.lean:42",
            }],
        )
        self.assertEqual(len(parsed["standalone_61_to_100"]), 1)
        self.assertEqual(parsed["standalone_61_to_100"][0]["lines"], 78)
        self.assertEqual(len(parsed["private_splits_over_100"]), 1)
        self.assertEqual(parsed["private_splits_over_100"][0]["combined_lines"], 122)
        self.assertEqual(parsed["private_splits_over_100"][0]["name"], "Cslib.Demo.splitHeavy")
        self.assertEqual(len(parsed["private_splits_61_to_100"]), 1)
        self.assertEqual(parsed["private_splits_61_to_100"][0]["combined_lines"], 80)
        self.assertEqual(parsed["other_notices"], ["Semicolon-packing notice (advisory)"])


class ModuleOpacityScannerTests(unittest.TestCase):
    def test_non_module_file_is_ignored(self) -> None:
        src = (
            "-- upstream: candidate\n"
            "namespace Cslib.Demo\n"
            "def unexposedDef (n : Nat) : Nat := n + 1\n"
            "end Cslib.Demo\n"
        )
        self.assertEqual(pf.scan_module_opacity(src, "CslibFrontier/Demo.lean"), [])

    def test_flags_public_non_expose_def_and_respects_expose_private_protected(self) -> None:
        src = (
            "module\n"
            "-- upstream: candidate\n"
            "public section\n"
            "namespace Cslib.Demo\n\n"
            "@[expose] def exposedOne (n : Nat) : Nat := n + 1\n"
            "@[simp, expose] noncomputable def exposedMulti (n : Nat) : Nat := n + 2\n"
            "@[expose]\n"
            "-- comment between attr and def\n"
            "def exposedNextLine (n : Nat) : Nat := n + 3\n"
            "@[\n"
            "  inline,\n"
            "  expose\n"
            "]\n"
            "def exposedMultilineAttr (n : Nat) : Nat := n + 4\n"
            "private def hiddenHelper (n : Nat) : Nat := n + 5\n"
            "def bareOpaque (n : Nat) : Nat := n + 6\n"
            "protected def protectedOpaque (n : Nat) : Nat := n + 7\n"
            "abbrev transparentAlias (n : Nat) : Nat := n + 8\n"
            "theorem myThm : True := trivial\n"
            "lemma myLem : True := trivial\n"
            "structure MyStruct where x : Nat\n"
            "inductive MyInd | a | b\n"
            "class MyClass (α : Type) where f : α → α\n"
            "instance : MyClass Nat where f := id\n"
            "opaque myOpaque : Nat\n"
            "end Cslib.Demo\n"
            "end\n"
            "def outsidePublicSection (n : Nat) : Nat := n\n"
            "public def explicitPublicOutside (n : Nat) : Nat := n\n"
            "public protected def explicitPubProt (n : Nat) : Nat := n\n"
            "protected public def explicitProtPub (n : Nat) : Nat := n\n"
        )
        findings = pf.scan_module_opacity(src, "CslibFrontier/Demo.lean")
        names = [(f.fqn, f.line) for f in findings]
        self.assertEqual(
            names,
            [
                ("Cslib.Demo.bareOpaque", 17),
                ("Cslib.Demo.protectedOpaque", 18),
                ("explicitPublicOutside", 30),
                ("explicitPubProt", 31),
                ("explicitProtPub", 32),
            ],
        )

    def test_expose_public_section_and_no_expose_override(self) -> None:
        src = (
            "module\n"
            "@[expose] public section\n"
            "namespace Cslib.Demo\n"
            "def autoExposed (n : Nat) : Nat := n\n"
            "@[no_expose]\n"
            "def optedOutNoSpec (n : Nat) : Nat := n + 1\n"
            "@[no_expose]\n"
            "def optedOutWithSpec (n : Nat) : Nat := n + 2\n"
            "theorem optedOutWithSpec_spec (n : Nat) : optedOutWithSpec n = n + 2 := rfl\n"
            "end Cslib.Demo\n"
        )
        findings = pf.scan_module_opacity(src, "CslibFrontier/Demo.lean")
        self.assertEqual([f.fqn for f in findings], ["Cslib.Demo.optedOutNoSpec"])

    def test_spec_eq_equation_lemmas_and_private_non_match(self) -> None:
        src = (
            "module\n"
            "public section\n"
            "namespace Cslib.Api\n"
            "def withSpec (n : Nat) : Nat := n + 1\n"
            "theorem withSpec_spec (n : Nat) : withSpec n > n := by omega\n"
            "def withEq (n : Nat) : Nat := n + 2\n"
            "theorem withEq_eq_add (n : Nat) : withEq n = n + 2 := rfl\n"
            "def withEquationSig (n : Nat) : Nat := n + 3\n"
            "theorem helper_zero : ∀ n, 0 < n → withEquationSig n = n + 3 := by intros; rfl\n"
            "def withSimp (n : Nat) : Nat := n + 4\n"
            "@[simp] theorem custom_simp (n : Nat) : withSimp n = n + 4 := rfl\n"
            "@[simps] def withSimps (n : Nat) : Nat × Nat := (n, n)\n"
            "def withPrivateSpecOnly (n : Nat) : Nat := n + 5\n"
            "private theorem withPrivateSpecOnly_spec (n : Nat) :\n"
            "    withPrivateSpecOnly n = n + 5 := rfl\n"
            "def withIneqOnly (n : Nat) : Nat := n + 6\n"
            "theorem withIneqOnly_pos (n : Nat) : 0 < withIneqOnly n := by omega\n"
            "def withHypMentionOnly (n : Nat) : Nat := n + 7\n"
            "theorem unrelated_eq (n : Nat) : withHypMentionOnly n = 0 → n = 0 := by omega\n"
            "def withRhsOnly (n : Nat) : Nat := n + 8\n"
            "theorem other_eq (n : Nat) : withSpec n = withRhsOnly n := by sorry\n"
            "def IsNice (n : Nat) : Prop := n > 0\n"
            "theorem isNice_iff (n : Nat) : IsNice n ↔ n > 0 := Iff.rfl\n"
            "end Cslib.Api\n"
        )
        findings = pf.scan_module_opacity(src, "CslibFrontier/Api.lean")
        self.assertEqual(
            [f.fqn for f in findings],
            [
                "Cslib.Api.withPrivateSpecOnly",
                "Cslib.Api.withIneqOnly",
                "Cslib.Api.withHypMentionOnly",
                "Cslib.Api.withRhsOnly",
            ],
        )

    def test_multiline_signatures_comments_posthoc_attr_and_simp_trap(self) -> None:
        src = (
            "module\n"
            "/-!\n"
            "def fakeInDocstring : Nat := 0\n"
            "-/\n"
            "public section\n"
            "namespace Cslib.Multi\n"
            "def posthocDef (n : Nat) : Nat := n\n"
            "attribute [expose] posthocDef\n"
            "@[simp [expose]]\n"
            "def simpExposeTrap (n : Nat) : Nat := n\n"
            "open Classical in\n"
            "noncomputable def\n"
            "  nextLineName\n"
            "    (x : Nat)\n"
            "    (y : Nat) : Nat :=\n"
            "  localWhere x\n"
            "where\n"
            "  localWhere (k : Nat) : Nat := k + 1\n"
            "def stringLiteral : String := \"def notADef := 0\"\n"
            "theorem stringLiteral_eq : stringLiteral = \"def notADef := 0\" := rfl\n"
            "end Cslib.Multi\n"
        )
        findings = pf.scan_module_opacity(src, "CslibFrontier/Multi.lean")
        self.assertEqual(
            [f.fqn for f in findings],
            ["Cslib.Multi.simpExposeTrap", "Cslib.Multi.nextLineName"],
        )

    def test_namespace_isolation_prevents_cross_namespace_match(self) -> None:
        src = (
            "module\n"
            "public section\n"
            "namespace A\n"
            "def helper (n : Nat) : Nat := n\n"
            "end A\n"
            "namespace B\n"
            "def helper (n : Nat) : Nat := n + 1\n"
            "theorem helper_spec (n : Nat) : helper n = n + 1 := rfl\n"
            "end B\n"
        )
        findings = pf.scan_module_opacity(src, "CslibFrontier/Ns.lean")
        self.assertEqual([f.fqn for f in findings], ["A.helper"])

    def test_mutual_block_defs(self) -> None:
        src = (
            "module\n"
            "public section\n"
            "namespace Cslib.Mut\n"
            "mutual\n"
            "  def isEven : Nat → Bool\n"
            "    | 0 => true\n"
            "    | n + 1 => isOdd n\n"
            "  def isOdd : Nat → Bool\n"
            "    | 0 => false\n"
            "    | n + 1 => isEven n\n"
            "end\n"
            "theorem isEven_spec (n : Nat) : isEven n = (n % 2 == 0) := by sorry\n"
            "end Cslib.Mut\n"
        )
        findings = pf.scan_module_opacity(src, "CslibFrontier/Mut.lean")
        self.assertEqual([f.fqn for f in findings], ["Cslib.Mut.isOdd"])

    def test_linear_time_on_adversarial_input(self) -> None:
        payload = "module\npublic section\n" + ("@[a]\n" * 2500) + ("namespace N\n" * 500)
        t0 = time.process_time()
        pf.scan_module_opacity(payload, "CslibFrontier/Perf.lean")
        elapsed_ms = (time.process_time() - t0) * 1000.0
        self.assertLess(elapsed_ms, 500.0)


class EntriesSplitAdvisoryTests(unittest.TestCase):
    def test_only_library_passes(self) -> None:
        diff = pf.DiffInfo("main", "abc123", ("CslibFrontier/Foo.lean",), (), ())
        res = pf.check_entries_split_advisory(diff)
        self.assertEqual(res.status, "PASS")

    def test_only_entries_passes(self) -> None:
        diff = pf.DiffInfo("main", "abc123", ("CslibFrontierResults/Entries/Foo.lean",), (), ())
        res = pf.check_entries_split_advisory(diff)
        self.assertEqual(res.status, "PASS")

    def test_mixed_library_and_entries_warns(self) -> None:
        diff = pf.DiffInfo(
            "main",
            "abc123",
            ("CslibFrontierResults/Entries/Foo.lean",),
            ("CslibFrontier/Foo.lean",),
            (),
        )
        res = pf.check_entries_split_advisory(diff)
        self.assertEqual(res.status, "WARN")
        self.assertIn("CslibFrontierResults/Entries/", res.summary)
        self.assertTrue(any("separate registry PR" in d for d in res.details))


class ModuleImportProbeTests(unittest.TestCase):
    def _sample_finding(self) -> pf.OpaqueDefFinding:
        return pf.OpaqueDefFinding(
            path="CslibFrontier/Demo.lean",
            line=10,
            name="mystery",
            fqn="Cslib.Demo.mystery",
            reason="opaque",
        )

    def test_probe_skips_when_skip_lean(self) -> None:
        res = pf.run_module_import_probe(
            Path("/tmp"), [self._sample_finding()], skip_lean=True
        )
        self.assertEqual(res.status, "SKIP")
        self.assertIn("--skip-lean", res.summary)

    def test_probe_passes_with_zero_findings(self) -> None:
        res = pf.run_module_import_probe(Path("/tmp"), [], skip_lean=False)
        self.assertEqual(res.status, "PASS")

    def test_probe_skips_when_build_dir_missing(self) -> None:
        with tempfile.TemporaryDirectory(prefix="probe-nobuild-") as td:
            res = pf.run_module_import_probe(
                Path(td), [self._sample_finding()], skip_lean=False
            )
        self.assertEqual(res.status, "SKIP")

    def test_probe_reports_opaque_exposed_missing_and_error(self) -> None:
        with tempfile.TemporaryDirectory(prefix="probe-mock-") as td:
            root = Path(td)
            olean = root / ".lake" / "build" / "lib" / "lean" / "CslibFrontier" / "Demo.olean"
            olean.parent.mkdir(parents=True, exist_ok=True)
            olean.write_bytes(b"stub")

            captured_src: list[str] = []

            def fake_exec(cmd: tuple[str, ...], cwd: Path, *, timeout: int = 120):
                captured_src.append(Path(cmd[-1]).read_text(encoding="utf-8"))
                return 0, "OPAQUE:Cslib.Demo.mystery\n", "", 0.05, None

            with mock.patch.object(pf.shutil, "which", return_value="/usr/bin/lake"), \
                 mock.patch.object(pf, "_exec_subprocess", side_effect=fake_exec):
                res = pf.run_module_import_probe(
                    root, [self._sample_finding()], skip_lean=False
                )
            self.assertEqual(res.status, "WARN")
            self.assertIn("confirmed opaque", res.summary)
            self.assertIn("import CslibFrontier.Demo", captured_src[0])
            self.assertIn("`Cslib.Demo.mystery", captured_src[0])

            with mock.patch.object(pf.shutil, "which", return_value="/usr/bin/lake"), \
                 mock.patch.object(
                     pf,
                     "_exec_subprocess",
                     return_value=(0, "EXPOSED:Cslib.Demo.mystery\n", "", 0.02, None),
                 ):
                res_ok = pf.run_module_import_probe(
                    root, [self._sample_finding()], skip_lean=False
                )
            self.assertEqual(res_ok.status, "PASS")

            with mock.patch.object(pf.shutil, "which", return_value="/usr/bin/lake"), \
                 mock.patch.object(
                     pf,
                     "_exec_subprocess",
                     return_value=(0, "MISSING:Cslib.Demo.mystery\n", "", 0.02, None),
                 ):
                res_stale = pf.run_module_import_probe(
                    root, [self._sample_finding()], skip_lean=False
                )
            self.assertEqual(res_stale.status, "WARN")
            self.assertIn("stale .olean", res_stale.summary)

            with mock.patch.object(pf.shutil, "which", return_value="/usr/bin/lake"), \
                 mock.patch.object(
                     pf,
                     "_exec_subprocess",
                     return_value=(1, "", "error: unknown module", 0.02, None),
                 ):
                res_fail = pf.run_module_import_probe(
                    root, [self._sample_finding()], skip_lean=False
                )
            self.assertEqual(res_fail.status, "FAIL")


class TempRepoOrchestrationTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="preflight-pr-test-")
        self.addCleanup(self._tmp.cleanup)
        self.repo = Path(self._tmp.name) / "repo"
        self.repo.mkdir()
        self.log_dir = Path(self._tmp.name) / "logs"
        self.log_dir.mkdir()
        self._git("init", "-b", "main")
        self._git("config", "user.name", "Ada Lovelace")
        self._git("config", "user.email", "adalovelace@users.noreply.github.com")
        self._write("README.md", "# Demo\n")
        self._install_default_stubs()
        self._commit("initial commit")
        self._git("checkout", "-b", "feat/demo")

    def _git(self, *args: str) -> str:
        proc = subprocess.run(
            ["git", "-c", "commit.gpgsign=false", *args],
            cwd=self.repo,
            env=_git_env(),
            capture_output=True,
            text=True,
            check=True,
        )
        return proc.stdout

    def _write(self, rel: str, text: str) -> Path:
        target = self.repo / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text, encoding="utf-8")
        return target

    def _commit(self, msg: str) -> None:
        self._git("add", "-A")
        self._git("commit", "-m", msg)

    def _install_stub(self, script_name: str, body: str) -> None:
        log_file = self.log_dir / f"{script_name}.jsonl"
        prefix = (
            f"with pathlib.Path({str(log_file)!r}).open('a', encoding='utf-8') as _f:\n"
            f"    _f.write(json.dumps(sys.argv[1:]) + '\\n')\n"
        )
        self._write(f"scripts/{script_name}", _stub_script(prefix + body))

    def _stub_calls(self, script_name: str) -> list[list[str]]:
        log_file = self.log_dir / f"{script_name}.jsonl"
        if not log_file.is_file():
            return []
        return [
            json.loads(line)
            for line in log_file.read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]

    def _install_default_stubs(self) -> None:
        self._install_stub(
            "proof_lengths.py",
            'print("### Long-proof notice (advisory)\\n\\n"\n'
            '      "0 added or lengthened proofs over 60 lines.")\n',
        )
        self._install_stub(
            "frontier_lint.py",
            "mode = sys.argv[1] if len(sys.argv) > 1 else ''\n"
            "if mode == 'tactics':\n"
            "    print('### Tactic adoption (advisory)\\n\\n'\n"
            "          'No tactic-adoption or hygiene findings across 1 file(s) scanned.')\n"
            "elif mode == 'dead-code' and '--pure-imports' in sys.argv:\n"
            "    print('### Unused imports (advisory)\\n\\n'\n"
            "          'No newly unused private or pure-lemma imports across 1 file(s).')\n"
            "elif mode == 'dead-code':\n"
            "    print('Dead-code check passed (1 changed Lean file(s)).')\n"
            "elif mode == 'projections':\n"
            "    print('0 counted projection chain(s) in 0 module(s); none exceeds its limit.')\n",
        )
        self._install_stub(
            "parallel_defs.py",
            'print("### Duplicate-statement notice (advisory)\\n\\n"\n'
            '      "No theorem among the 1 examined has the statement of another.")\n',
        )
        self._install_stub(
            "proof_copies.py",
            'print("### Repeated-proof-block notice (advisory)\\n\\n"\n'
            '      "No repeated proof block in the 1 proofs examined.")\n',
        )
        self._install_stub("check_hygiene.py", 'print("All hygiene checks passed.")\n')
        self._install_stub("check_root_namespaces.py", 'print("0 outside-root declarations.")\n')
        self._install_stub("check_foundations_layering.py", 'print("Layering passed.")\n')
        self._install_stub("check_encoding_readability.py", 'print("Encodings passed.")\n')
        self._install_stub(
            "check_quality_pass.py",
            'print("Quality pass: Q1–Q5 present with template status tags.")\n',
        )
        self._install_stub("check_pr_names.py", 'print("All 3 backticked names are declared.")\n')

    def _run_cli(
        self, *args: str, stdin_text: str | None = None
    ) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [
                sys.executable,
                "-B",
                str(SCRIPT),
                "--root",
                str(self.repo),
                "--base",
                "main",
                "--jobs",
                "1",
                *args,
            ],
            input=stdin_text,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )

    def test_clean_library_pr_passes_and_forwards_exact_flags(self) -> None:
        self._write(
            "CslibFrontier/Demo.lean",
            "module\npublic section\n@[expose] def cleanDef (n : Nat) : Nat := n\n",
        )
        body = self._write("pr_body.md", "Quality pass:\n- Q1: checked — ok.\n")
        self._commit("add clean lean file")

        proc = self._run_cli("--json", "--pr-body", str(body))
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        payload = json.loads(proc.stdout)
        self.assertTrue(payload["passed"])
        self.assertEqual(payload["verdict"], "PASS")
        self.assertEqual(payload["counts"]["fail"], 0)
        self.assertEqual(payload["counts"]["warn"], 0)
        self.assertEqual(payload["counts"]["skip"], 0)

        merge_base = payload["merge_base"]
        self.assertEqual(self._stub_calls("proof_lengths.py"), [["--base", merge_base]])
        self.assertEqual(
            self._stub_calls("frontier_lint.py"),
            [
                ["tactics", "--base", merge_base],
                ["dead-code", "--base", merge_base],
                ["dead-code", "--pure-imports", "--base", merge_base],
                ["projections", "--base", merge_base],
            ],
        )
        self.assertEqual(
            self._stub_calls("parallel_defs.py"), [["--theorems", "--base", merge_base]]
        )
        self.assertEqual(self._stub_calls("proof_copies.py"), [["--base", merge_base]])
        self.assertEqual(
            self._stub_calls("check_hygiene.py"),
            [
                ["--check-simp", "CslibFrontier/Demo.lean"],
                ["--added-only", "--base", merge_base, "--max-lines", "2000", "--lines-only"],
            ],
        )
        self.assertEqual(self._stub_calls("check_root_namespaces.py"), [["--base", merge_base]])
        self.assertEqual(
            self._stub_calls("check_foundations_layering.py"), [["--base", merge_base]]
        )
        self.assertEqual(
            self._stub_calls("check_encoding_readability.py"), [["--base", merge_base]]
        )
        self.assertEqual(
            self._stub_calls("check_quality_pass.py"),
            [["--file", str(body.resolve()), "--base", merge_base, "--strict"]],
        )
        self.assertEqual(
            self._stub_calls("check_pr_names.py"),
            [["--file", str(body.resolve()), "--base", merge_base, "--strict"]],
        )

    def test_advisories_warn_normally_and_fail_under_strict(self) -> None:
        self._install_stub(
            "proof_lengths.py",
            'print("### Long-proof notice (advisory)\\n\\n"\n'
            '      "1 added or lengthened proofs over 60 lines.\\n\\n"\n'
            '      "- 130 lines: `Cslib.Demo.big` (CslibFrontier/Demo.lean:20)\\n\\n"\n'
            '      "### Single-use private proof-split notice (advisory)\\n\\n"\n'
            '      "- 50 lines (115 combined with 1 single-use `private` helper: `h` 65L; "\n'
            '      "crosses >60, >100): `Cslib.Demo.split` (CslibFrontier/Demo.lean:160)")\n',
        )
        self._write(
            "CslibFrontier/Demo.lean",
            "module\npublic section\ndef opaqueFoo (n : Nat) : Nat := n\n",
        )
        self._write("CslibFrontierResults/Entries/Demo.lean", "-- entry\n")
        self._commit("add advisories")

        proc_normal = self._run_cli("--json")
        self.assertEqual(proc_normal.returncode, 0, proc_normal.stdout + proc_normal.stderr)
        data = json.loads(proc_normal.stdout)
        self.assertTrue(data["passed"])
        self.assertGreaterEqual(data["counts"]["warn"], 3)
        self.assertEqual(len(data["highlights"]["standalone_proofs_over_100"]), 1)
        self.assertEqual(len(data["highlights"]["private_split_chains_over_100"]), 1)
        self.assertEqual(len(data["highlights"]["opaque_module_defs"]), 1)
        self.assertTrue(data["highlights"]["mixed_entries_advisory"])

        proc_strict = self._run_cli("--json", "--strict")
        self.assertEqual(proc_strict.returncode, 1, proc_strict.stdout + proc_strict.stderr)
        strict_data = json.loads(proc_strict.stdout)
        self.assertFalse(strict_data["passed"])
        self.assertEqual(strict_data["verdict"], "FAIL")

    def test_blocking_failure_exits_1_and_terminal_renders_findings(self) -> None:
        self._install_stub(
            "check_root_namespaces.py",
            'sys.stderr.write(\n'
            '    "ERROR: CslibFrontier/Demo.lean:3: BadRoot.foo outside Cslib.*/Turing.*\\n"\n'
            ')\n'
            "sys.exit(1)\n",
        )
        self._write(
            "CslibFrontier/Demo.lean",
            "module\npublic section\n@[expose] def foo : Nat := 0\n",
        )
        self._commit("bad namespace")

        proc = self._run_cli("--no-color")
        self.assertEqual(proc.returncode, 1)
        self.assertIn("Pre-PR Preflight Report: FAIL", proc.stdout)
        self.assertIn("[FAIL] root-namespaces:", proc.stdout)
        self.assertIn("BadRoot.foo", proc.stdout)

    def test_skip_lean_skips_compiled_checks_only(self) -> None:
        self._write(
            "CslibFrontier/Demo.lean",
            "module\npublic section\n@[expose] def ok : Nat := 0\n",
        )
        self._commit("add file")

        proc = self._run_cli("--json", "--skip-lean", "--check-imports")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        data = json.loads(proc.stdout)
        by_name = {c["name"]: c for c in data["checks"]}
        for lean_check in (
            "frontier-lint-tactics",
            "frontier-lint-dead-code",
            "frontier-lint-pure-imports",
            "frontier-lint-projections",
            "parallel-theorems",
            "module-opacity-probe",
        ):
            self.assertEqual(by_name[lean_check]["status"], "SKIP", lean_check)
        self.assertEqual(self._stub_calls("frontier_lint.py"), [])
        self.assertEqual(self._stub_calls("parallel_defs.py"), [])
        self.assertEqual(len(self._stub_calls("proof_copies.py")), 1)
        self.assertEqual(by_name["module-opacity"]["status"], "PASS")

    def test_advisory_skipped_message_classified_as_skip(self) -> None:
        self._install_stub(
            "parallel_defs.py",
            'print("### Duplicate-statement notice (advisory)\\n\\n"\n'
            '      "Duplicate-statement notice skipped: no build outputs; run `lake build`.")\n',
        )
        proc = self._run_cli("--json")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        by_name = {c["name"]: c for c in json.loads(proc.stdout)["checks"]}
        self.assertEqual(by_name["parallel-theorems"]["status"], "SKIP")

    def test_pr_body_stdin_and_strict_failure(self) -> None:
        self._install_stub(
            "check_pr_names.py",
            'print("- `NonExistent.thm`: not found")\nsys.exit(1)\n',
        )
        proc = self._run_cli("--json", "--pr-body", "-", stdin_text="Mentions `NonExistent.thm`.\n")
        self.assertEqual(proc.returncode, 1)
        by_name = {c["name"]: c for c in json.loads(proc.stdout)["checks"]}
        self.assertEqual(by_name["pr-names"]["status"], "FAIL")
        self.assertEqual(by_name["pr-quality-pass"]["status"], "PASS")

    def test_error_handling_exits_2(self) -> None:
        bad_base = self._run_cli("--base", "refs/heads/does-not-exist")
        self.assertEqual(bad_base.returncode, 2)
        self.assertIn("cannot resolve comparison base", bad_base.stderr)

        bad_body = self._run_cli("--pr-body", str(self.repo / "missing.md"))
        self.assertEqual(bad_body.returncode, 2)
        self.assertIn("--pr-body file not found", bad_body.stderr)

        with tempfile.TemporaryDirectory(prefix="non-git-") as nogit:
            non_git = subprocess.run(
                [sys.executable, "-B", str(SCRIPT), "--root", nogit, "--base", "main"],
                capture_output=True,
                text=True,
            )
            self.assertEqual(non_git.returncode, 2)
            self.assertIn("not a git repository", non_git.stderr)

    def test_subprocess_timeout_reports_fail_cleanly(self) -> None:
        self._install_stub("proof_copies.py", "import time; time.sleep(5)\n")
        proc = self._run_cli("--json", "--skip-lean", "--timeout", "1")
        self.assertEqual(proc.returncode, 1)
        by_name = {c["name"]: c for c in json.loads(proc.stdout)["checks"]}
        self.assertEqual(by_name["proof-copies"]["status"], "FAIL")
        self.assertIn("timed out", by_name["proof-copies"]["summary"])

    def test_metadata_change_forwards_check_metadata_and_qp_advisory_warns(self) -> None:
        self._install_stub(
            "check_quality_pass.py",
            'print("### Quality pass notice (advisory)\\n\\nNon-template layout.")\n',
        )
        self._write("references.bib", "@misc{Demo2026, title={Demo}}\n")
        body = self._write("pr_body.md", "Quality pass: informal note.\n")
        self._commit("update bib")

        proc = self._run_cli("--json", "--skip-lean", "--pr-body", str(body))
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        data = json.loads(proc.stdout)
        by_name = {c["name"]: c for c in data["checks"]}
        self.assertEqual(by_name["pr-quality-pass"]["status"], "WARN")
        self.assertEqual(
            self._stub_calls("check_hygiene.py")[0],
            ["--check-simp", "--check-metadata"],
        )

    def test_colored_vs_plain_terminal_rendering(self) -> None:
        diff = pf.DiffInfo("main", "abcdef123456", ("a.py",), (), ())
        results = [
            pf.CheckResult("ok-check", "cat", "PASS", True, 0.1, "all good"),
            pf.CheckResult("warn-check", "cat", "WARN", False, 0.2, "note", details=("w1",)),
            pf.CheckResult("fail-check", "cat", "FAIL", True, 0.3, "boom", details=("f1",)),
        ]
        plain = pf.render_terminal_report(
            diff, results, strict=False, skip_lean=False, elapsed_s=0.6, use_color=False
        )
        self.assertNotIn("\033[", plain)
        self.assertLess(plain.index("[FAIL] fail-check:"), plain.index("[WARN] warn-check:"))

        colored = pf.render_terminal_report(
            diff, results, strict=False, skip_lean=False, elapsed_s=0.6, use_color=True
        )
        self.assertIn("\033[", colored)


if __name__ == "__main__":
    unittest.main()
