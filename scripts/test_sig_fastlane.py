# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit and real-Lean integration tests for `scripts/ci/sig_fastlane.py`."""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
CI_DIR = ROOT / "scripts" / "ci"
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import sig_fastlane as sf  # noqa: E402


def _git(cwd: Path, *args: str) -> str:
    proc = subprocess.run(
        ["git", *args],
        cwd=cwd,
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout.strip()


def _init_repo(repo: Path) -> None:
    _git(repo, "init", "-b", "main")
    _git(repo, "config", "user.name", "Test User")
    _git(repo, "config", "user.email", "test@example.com")


class SyntacticAuditTests(unittest.TestCase):
    """Verify the pre-build syntactic gate closes every unchecked surface of `SigSnapshot`."""

    BASE_FILE = """module
public import CslibFrontier.Init

namespace Cslib.Demo

/-- Helper definition. -/
public def square (n : Nat) : Nat := n * n

/-- Main theorem. -/
@[simp, scoped grind =] theorem add_zero_right (n : Nat) : n + 0 = n := by
  omega

/-- Theorem using match in return type. -/
theorem match_type (b : Bool) :
    match b with
    | true => 0 = 0
    | false => 1 = 1 := by
  cases b <;> rfl

end Cslib.Demo
"""

    def test_accepts_pure_proof_body_and_comment_refactors(self):
        after = self.BASE_FILE.replace(
            "  omega",
            "  -- shorter proof\n  exact Nat.add_zero n",
        )
        ok, _ = sf.audit_lean_source_change(self.BASE_FILE, after, "Demo.lean")
        self.assertTrue(ok)

    def test_accepts_comments_and_docstrings_only(self):
        after = self.BASE_FILE.replace("Main theorem.", "Expanded theorem documentation.")
        ok, reason = sf.audit_lean_source_change(self.BASE_FILE, after, "Demo.lean")
        self.assertTrue(ok)
        self.assertIn("comments", reason)

    def test_accepts_added_and_removed_attribute_free_private_lemma(self):
        after = self.BASE_FILE.replace(
            "/-- Main theorem. -/",
            "private lemma aux_add (n : Nat) : n + 0 = n := Nat.add_zero n\n\n/-- Main theorem. -/",
        ).replace("  omega", "  exact aux_add n")
        ok, detail = sf.audit_lean_source_change(self.BASE_FILE, after, "Demo.lean")
        self.assertTrue(ok, detail)
        # Removing the private helper back is also accepted.
        ok2, detail2 = sf.audit_lean_source_change(after, self.BASE_FILE, "Demo.lean")
        self.assertTrue(ok2, detail2)

    def test_accepts_match_in_return_type_proof_edit(self):
        after = self.BASE_FILE.replace("  cases b <;> rfl", "  cases b\n  · rfl\n  · rfl")
        ok, detail = sf.audit_lean_source_change(self.BASE_FILE, after, "Demo.lean")
        self.assertTrue(ok, detail)

    def test_rejects_public_def_body_edit(self):
        after = self.BASE_FILE.replace("n * n", "n * n + 0")
        ok, reason = sf.audit_lean_source_change(self.BASE_FILE, after, "Demo.lean")
        self.assertFalse(ok)
        self.assertIn("non-theorem", reason)

    def test_rejects_binder_display_name_rename(self):
        after = self.BASE_FILE.replace(
            "theorem add_zero_right (n : Nat) : n + 0 = n := by\n  omega",
            "theorem add_zero_right (m : Nat) : m + 0 = m := by\n  omega",
        )
        ok, reason = sf.audit_lean_source_change(self.BASE_FILE, after, "Demo.lean")
        self.assertFalse(ok)
        self.assertIn("header", reason)

    def test_rejects_inline_or_standalone_attribute_change(self):
        # Inline attribute removal
        after1 = self.BASE_FILE.replace("@[simp, scoped grind =] theorem", "@[simp] theorem")
        ok1, _ = sf.audit_lean_source_change(self.BASE_FILE, after1, "Demo.lean")
        self.assertFalse(ok1)

        # Standalone attribute line above theorem
        base2 = "@[simp]\ntheorem foo (n : Nat) : n = n := rfl\n"
        after2 = "@[simp, grind =]\ntheorem foo (n : Nat) : n = n := rfl\n"
        ok2, _ = sf.audit_lean_source_change(base2, after2, "Demo.lean")
        self.assertFalse(ok2)

    def test_rejects_attributed_private_lemma(self):
        after = self.BASE_FILE.replace(
            "/-- Main theorem. -/",
            "@[local simp] private lemma aux_add (n : Nat) : n + 0 = n := Nat.add_zero n\n\n/-- Main theorem. -/",
        )
        ok, _ = sf.audit_lean_source_change(self.BASE_FILE, after, "Demo.lean")
        self.assertFalse(ok)

    def test_rejects_import_or_open_or_namespace_change(self):
        for old, new in (
            ("public import CslibFrontier.Init", "import CslibFrontier.Init"),
            ("namespace Cslib.Demo", "namespace Cslib.Demo\nopen Nat"),
        ):
            after = self.BASE_FILE.replace(old, new)
            ok, _ = sf.audit_lean_source_change(self.BASE_FILE, after, "Demo.lean")
            self.assertFalse(ok, f"Should reject change {old!r} -> {new!r}")

    def test_rejects_sorry_admit_native_decide_and_indented_commands_in_proof(self):
        for payload in (
            "  sorry",
            "  admit",
            "  native_decide",
            "  set_option maxHeartbeats 400000 in omega",
            "  attribute [simp] square",
        ):
            after = self.BASE_FILE.replace("  omega", payload)
            ok, reason = sf.audit_lean_source_change(self.BASE_FILE, after, "Demo.lean")
            self.assertFalse(ok, f"Should reject {payload!r}")
            self.assertIn("forbidden", reason)

    def test_rejects_unused_private_sorry_helper(self):
        after = self.BASE_FILE.replace(
            "/-- Main theorem. -/",
            "private lemma hidden_sorry : False := sorry\n\n/-- Main theorem. -/",
        )
        ok, reason = sf.audit_lean_source_change(self.BASE_FILE, after, "Demo.lean")
        self.assertFalse(ok)
        self.assertIn("sorry", reason)

    def test_rejects_top_level_let_in_theorem_header_fail_closed(self):
        base = "theorem foo (n : Nat) :\n    let m := n + 1\n    m = n + 1 := by\n  rfl\n"
        after = "theorem foo (n : Nat) :\n    let m := n + 1\n    m = n + 1 := by\n  exact rfl\n"
        ok, _ = sf.audit_lean_source_change(base, after, "Demo.lean")
        self.assertFalse(ok)

    def test_ignores_forbidden_words_inside_comments_and_strings(self):
        after = self.BASE_FILE.replace(
            "  omega",
            '  -- no sorry or attribute or def here\n  exact Nat.add_zero n',
        )
        ok, detail = sf.audit_lean_source_change(self.BASE_FILE, after, "Demo.lean")
        self.assertTrue(ok, detail)


class FileDiscoveryAndCLITests(unittest.TestCase):
    def test_discover_eligible_files_rejects_added_deleted_and_outside_paths(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            (repo / "CslibFrontier/Demo").mkdir(parents=True)
            (repo / "CslibFrontier/Demo/A.lean").write_text("theorem a : True := trivial\n")
            (repo / "README.md").write_text("hi\n")
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "base")
            base = _git(repo, "rev-parse", "HEAD")

            # Modified library file -> eligible
            (repo / "CslibFrontier/Demo/A.lean").write_text("theorem a : True := by trivial\n")
            _git(repo, "commit", "-am", "proof edit")
            rels, mods, err = sf.discover_eligible_files(repo, base)
            self.assertIsNone(err)
            self.assertEqual(rels, ["CslibFrontier/Demo/A.lean"])
            self.assertEqual(mods, ["CslibFrontier.Demo.A"])

            # Added file -> rejected
            (repo / "CslibFrontier/Demo/B.lean").write_text("theorem b : True := trivial\n")
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add B")
            _, _, err2 = sf.discover_eligible_files(repo, base)
            self.assertIsNotNone(err2)
            self.assertIn("non-modification", err2)

            # Reset and edit outside CslibFrontier/ -> rejected
            _git(repo, "reset", "--hard", base)
            (repo / "README.md").write_text("updated\n")
            _git(repo, "commit", "-am", "doc edit")
            _, _, err3 = sf.discover_eligible_files(repo, base)
            self.assertIsNotNone(err3)
            self.assertIn("outside CslibFrontier", err3)

    def test_certify_renders_attestation_and_fails_closed_on_mismatch(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            snap = root / "before.json"
            snap.write_text("{}", encoding="utf-8")
            mods_file = root / "mods.txt"
            mods_file.write_text("CslibFrontier.Demo.A\n", encoding="utf-8")
            gh_out = root / "gh_out.txt"
            summary = root / "notices.md"
            step_sum = root / "step.md"

            fake_ok = subprocess.CompletedProcess(
                args=[],
                returncode=0,
                stdout=json.dumps({
                    "certified": True,
                    "counts": {
                        "before": 4,
                        "after": 4,
                        "unchanged": 4,
                    },
                }),
                stderr="",
            )
            with mock.patch.object(sf.subprocess, "run", return_value=fake_ok):
                rc = sf.main([
                    "certify",
                    "--root", str(root),
                    "--before-snapshot", str(snap),
                    "--modules-file", str(mods_file),
                    "--summary-file", str(summary),
                    "--step-summary", str(step_sum),
                    "--github-output", str(gh_out),
                ])
            self.assertEqual(rc, 0)
            self.assertIn("certified=true", gh_out.read_text())
            self.assertIn("Signature-Lock Attestation", summary.read_text())
            self.assertIn("`CslibFrontier.Demo.A`", step_sum.read_text())

            # Mismatch -> exit 0 with certified=false (fail-closed fallback to full build)
            gh_out2 = root / "gh_out2.txt"
            fake_fail = subprocess.CompletedProcess(
                args=[],
                returncode=1,
                stdout=json.dumps({"certified": False, "failures": ["axiom changed"]}),
                stderr="",
            )
            with mock.patch.object(sf.subprocess, "run", return_value=fake_fail):
                rc2 = sf.main([
                    "certify",
                    "--root", str(root),
                    "--before-snapshot", str(snap),
                    "--modules-file", str(mods_file),
                    "--github-output", str(gh_out2),
                ])
            self.assertEqual(rc2, 0)
            self.assertIn("certified=false", gh_out2.read_text())

    def test_workflow_wires_fastlane_fail_closed_only_on_pr(self):
        wf = (ROOT / ".github/workflows/lean_action_ci.yml").read_text(encoding="utf-8")
        self.assertIn("id: sig-fastlane-prep", wf)
        self.assertIn("id: build-fastlane", wf)
        self.assertIn("id: sig-fastlane-certify", wf)
        self.assertIn("steps.pr-handoff.outputs.restored == 'true'", wf)
        self.assertIn("vars.DISABLE_SIG_FASTLANE", wf)
        self.assertIn("steps.sig-fastlane-certify.outputs.certified != 'true'", wf)
        self.assertIn("scripts/test_sig_fastlane.py", wf)


@unittest.skipUnless(
    shutil.which("lake") and shutil.which("lean"),
    "requires Lean 4 / Lake installation",
)
class RealLeanFastLaneTests(unittest.TestCase):
    """End-to-end Lean 4 test: prepare -> targeted build -> certify (pass + strict-axioms fallback)."""

    def test_end_to_end_proof_refactor_skips_client_and_certifies(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            (repo / "lean-toolchain").write_text(
                (ROOT / "lean-toolchain").read_text(encoding="utf-8"),
                encoding="utf-8",
            )
            (repo / "lakefile.toml").write_text(
                'name = "demo"\n'
                'defaultTargets = ["CslibFrontier"]\n'
                '[[lean_lib]]\n'
                'name = "CslibFrontier"\n'
                'roots = []\n'
                'globs = ["CslibFrontier.+"]\n',
                encoding="utf-8",
            )
            (repo / "scripts").mkdir()
            shutil.copy2(ROOT / "scripts/SigSnapshot.lean", repo / "scripts/SigSnapshot.lean")
            shutil.copy2(ROOT / "scripts/check_sig_unchanged.py", repo / "scripts/check_sig_unchanged.py")
            shutil.copy2(ROOT / "scripts/lean_outputs.py", repo / "scripts/lean_outputs.py")
            shutil.copy2(ROOT / "scripts/lean_source.py", repo / "scripts/lean_source.py")

            (repo / "CslibFrontier/Demo").mkdir(parents=True)
            hub = repo / "CslibFrontier/Demo/Hub.lean"
            client = repo / "CslibFrontier/Demo/Client.lean"
            hub.write_text(
                "module\n"
                "public theorem add_zero_right (n : Nat) : n + 0 = n :=\n"
                "  Nat.add_zero n\n",
                encoding="utf-8",
            )
            client.write_text(
                "module\n"
                "public import CslibFrontier.Demo.Hub\n"
                "public theorem client_use (n : Nat) : n + 0 = n := add_zero_right n\n",
                encoding="utf-8",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "base")
            base = _git(repo, "rev-parse", "HEAD")

            # Build full base (simulating pr-handoff restoration).
            subprocess.run(["lake", "build"], cwd=repo, check=True, capture_output=True)
            client_olean = repo / ".lake/build/lib/lean/CslibFrontier/Demo/Client.olean"
            client_mtime_before = client_olean.stat().st_mtime_ns

            # Pure proof-body refactor in Hub.
            hub.write_text(
                "module\n"
                "private theorem helper_zero (n : Nat) : n + 0 = n := Nat.add_zero n\n"
                "public theorem add_zero_right (n : Nat) : n + 0 = n := by\n"
                "  exact helper_zero n\n",
                encoding="utf-8",
            )
            _git(repo, "commit", "-am", "refactor proof")

            snap = repo / "sig-before.json"
            mods_file = repo / "sig-modules.txt"
            prep_out = repo / "prep.out"
            cert_out = repo / "cert.out"
            notices = repo / "notices.md"

            rc_prep = sf.main([
                "prepare",
                "--root", str(repo),
                "--base", base,
                "--snapshot-out", str(snap),
                "--modules-file", str(mods_file),
                "--github-output", str(prep_out),
            ])
            self.assertEqual(rc_prep, 0)
            self.assertIn("eligible=true", prep_out.read_text())

            # Targeted build compiles ONLY Hub, NOT Client!
            rc_build = sf.main([
                "build",
                "--root", str(repo),
                "--modules-file", str(mods_file),
            ])
            self.assertEqual(rc_build, 0)
            self.assertEqual(client_olean.stat().st_mtime_ns, client_mtime_before)

            # Certify passes with --strict-axioms and emits attestation.
            rc_cert = sf.main([
                "certify",
                "--root", str(repo),
                "--before-snapshot", str(snap),
                "--modules-file", str(mods_file),
                "--summary-file", str(notices),
                "--github-output", str(cert_out),
            ])
            self.assertEqual(rc_cert, 0)
            self.assertIn("certified=true", cert_out.read_text())
            notices_txt = notices.read_text()
            self.assertIn("Signature-Lock Attestation", notices_txt)
            self.assertIn("**1/1** unchanged public declaration(s)", notices_txt)

            # Now introduce a new standard axiom (Classical.choice) into a formerly axiom-free
            # proof: syntactic gate may pass, so kernel --strict-axioms catches it and fails closed!
            hub.write_text(
                "module\n"
                "public theorem add_zero_right (n : Nat) : n + 0 = n := by\n"
                "  cases Classical.em (n = 0) <;> exact Nat.add_zero n\n",
                encoding="utf-8",
            )
            rc_build2 = sf.main([
                "build",
                "--root", str(repo),
                "--modules-file", str(mods_file),
            ])
            self.assertEqual(rc_build2, 0)
            cert_out2 = repo / "cert2.out"
            rc_cert2 = sf.main([
                "certify",
                "--root", str(repo),
                "--before-snapshot", str(snap),
                "--modules-file", str(mods_file),
                "--github-output", str(cert_out2),
            ])
            self.assertEqual(rc_cert2, 0)
            self.assertIn("certified=false", cert_out2.read_text())


class WorkflowWiringTests(unittest.TestCase):
    def test_parallel_defs_step_preserves_attestation_when_fastlane_certified(self):
        import test_full_check as tfc

        steps = {
            s.get("name"): s
            for s in tfc.job_steps(tfc.WORKFLOW.read_text(encoding="utf-8"), "lean-checks")
        }
        pdef = steps["Parallel-definition and duplicate-statement notices (advisory)"]
        with tempfile.TemporaryDirectory(prefix="sig-fastlane-wf-") as tmp:
            runner_temp = Path(tmp)
            notices = runner_temp / "lean-advisory-notices.md"
            sentinel = "### SigSnapshot Refactor Fast-Lane — Signature-Lock Attestation\n"
            notices.write_text(sentinel, encoding="utf-8")
            res = subprocess.run(
                ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", pdef["run"]],
                cwd=ROOT,
                env={
                    **os.environ,
                    "RUNNER_TEMP": str(runner_temp),
                    "SIG_FASTLANE_CERTIFIED": "true",
                },
                capture_output=True,
                text=True,
            )
            self.assertEqual(res.returncode, 0, res.stderr)
            self.assertEqual(notices.read_text(encoding="utf-8"), sentinel)

        prep = steps["Prepare SigSnapshot refactor fast-lane"]
        self.assertIn("github.event_name == 'pull_request'", prep["if"])
        self.assertIn("github.base_ref == 'main'", prep["if"])
        self.assertIn("steps.pr-handoff.outputs.restored == 'true'", prep["if"])
        self.assertIn("vars.DISABLE_SIG_FASTLANE != 'true'", prep["if"])
        fast_post = steps["Post-build audits (SigSnapshot fast-lane)"]
        self.assertIn("steps.sig-fastlane-certify.outputs.certified == 'true'", fast_post["if"])
        self.assertIn("--no-build-check", fast_post["run"])


if __name__ == "__main__":
    unittest.main()
