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
import tomllib
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = ROOT / "scripts"
CI_DIR = SCRIPTS_DIR / "ci"
for _p in (str(SCRIPTS_DIR), str(CI_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import sig_fastlane as sf  # noqa: E402
import test_full_check as tfc  # noqa: E402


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


def _clean_env(overrides: dict[str, str]) -> dict[str, str]:
    env = {k: v for k, v in os.environ.items() if not k.startswith("GITHUB_")}
    env.update(overrides)
    return env


def _sample_snapshot(axioms: list[str] | None = None) -> dict:
    snap = sf.csu.Snapshot(
        modules=("CslibFrontier.Demo.A",),
        declarations=(
            sf.csu.DeclSig(
                module="CslibFrontier.Demo.A",
                name="Cslib.Demo.add_zero_right",
                kind="thm",
                exported_kind="thm",
                reducibility="",
                level_params=(),
                level_count=0,
                type_pp="∀ n : Nat, n + 0 = n",
                kernel_type="forall n : Nat, Eq Nat (Nat.add n 0) n",
                exposed_body_hash="",
                axioms=tuple(sorted(axioms or ())),
            ),
        ),
    )
    return snap.to_dict()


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
        ok, _, has_priv = sf.audit_lean_source_change_details(self.BASE_FILE, after, "Demo.lean")
        self.assertTrue(ok)
        self.assertFalse(has_priv)

    def test_accepts_comments_and_docstrings_only(self):
        after = self.BASE_FILE.replace("Main theorem.", "Expanded theorem documentation.")
        ok, reason, has_priv = sf.audit_lean_source_change_details(self.BASE_FILE, after, "Demo.lean")
        self.assertTrue(ok)
        self.assertFalse(has_priv)
        self.assertIn("comments", reason)

    def test_preserves_multiline_string_literal_blank_lines_and_trailing_spaces(self):
        base = 'public def msg : String :=\n  "hello\n\nworld"\n'
        drop_blank = 'public def msg : String :=\n  "hello\nworld"\n'
        add_trail = 'public def msg : String :=\n  "hello \n\nworld"\n'
        ok1, _ = sf.audit_lean_source_change(base, drop_blank, "Demo.lean")
        ok2, _ = sf.audit_lean_source_change(base, add_trail, "Demo.lean")
        self.assertFalse(ok1)
        self.assertFalse(ok2)
        # Trailing comment after closing quote is still treated as comment-only.
        with_comment = 'public def msg : String :=\n  "hello\n\nworld" -- note\n'
        ok3, reason3 = sf.audit_lean_source_change(base, with_comment, "Demo.lean")
        self.assertTrue(ok3, reason3)

    def test_accepts_added_and_removed_attribute_free_private_lemma(self):
        after = self.BASE_FILE.replace(
            "/-- Main theorem. -/",
            "private lemma aux_add (n : Nat) : n + 0 = n := Nat.add_zero n\n\n/-- Main theorem. -/",
        ).replace("  omega", "  exact aux_add n")
        ok, detail, has_priv = sf.audit_lean_source_change_details(self.BASE_FILE, after, "Demo.lean")
        self.assertTrue(ok, detail)
        self.assertTrue(has_priv)
        # Removing the private helper back is also accepted and adds no new private helpers.
        ok2, detail2, has_priv2 = sf.audit_lean_source_change_details(after, self.BASE_FILE, "Demo.lean")
        self.assertTrue(ok2, detail2)
        self.assertFalse(has_priv2)

    def test_accepts_match_in_return_type_proof_edit(self):
        after = self.BASE_FILE.replace("  cases b <;> rfl", "  cases b\n  · rfl\n  · rfl")
        ok, detail = sf.audit_lean_source_change(self.BASE_FILE, after, "Demo.lean")
        self.assertTrue(ok, detail)

    def test_accepts_array_literal_hash_bracket_in_proof(self):
        after = self.BASE_FILE.replace(
            "  omega",
            "  have h := (#[1, 2].size)\n  omega",
        )
        ok, detail = sf.audit_lean_source_change(self.BASE_FILE, after, "Demo.lean")
        self.assertTrue(ok, detail)

    def test_standalone_attr_followed_by_indented_line_terminates_cleanly(self):
        base = "@[simp]\n  theorem foo : True := trivial\n"
        after_proof = "@[simp]\n  theorem foo : True := by trivial\n"
        after_attr = "@[simp, grind =]\n  theorem foo : True := trivial\n"
        blocks = sf.split_top_level_commands(base)
        self.assertEqual(len(blocks), 1)
        self.assertEqual(blocks[0].kind, "theorem")
        self.assertTrue(blocks[0].has_attr)
        self.assertTrue(sf.audit_lean_source_change(base, after_proof, "Demo.lean")[0])
        self.assertFalse(sf.audit_lean_source_change(base, after_attr, "Demo.lean")[0])

        base_def = "@[simp]\n  def bar : Nat := 1\n"
        after_def = "@[simp]\n  def bar : Nat := 2\n"
        self.assertFalse(sf.audit_lean_source_change(base_def, after_def, "Demo.lean")[0])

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
        after1 = self.BASE_FILE.replace("@[simp, scoped grind =] theorem", "@[simp] theorem")
        ok1, _ = sf.audit_lean_source_change(self.BASE_FILE, after1, "Demo.lean")
        self.assertFalse(ok1)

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

    def test_rejects_qualified_axioms_and_all_env_mutating_commands_in_proof(self):
        for payload in (
            "  sorry",
            "  admit",
            "  exact sorryAx _ false",
            "  exact _root_.sorryAx _ false",
            "  exact Lean.ofReduceBool true",
            "  exact Lean.trustCompiler",
            "  native_decide",
            "  set_option maxHeartbeats 400000 in omega",
            "  attribute [simp] square",
            "  grind_pattern add_zero_right => square n",
            "  run_cmd pure ()",
            "  run_meta pure ()",
            "  add_aesop_rules safe [add_zero_right]",
            "  simproc mySimproc (square _) := fun _ => pure .continue",
            "  dsimproc myDsimproc (square _) := fun _ => pure .continue",
            "  builtin_simproc_decl myDecl (square _) := fun _ => pure .continue",
            "  gen_injective_theorems% Nat",
            "  register_label_attr my_label",
            "  declare_simp_like_tactic my_simp",
            "  add_tactic_doc { name := \"x\" }",
            "  recommended_spelling \"foo\" for \"bar\" in [square]",
            "  localized [Foo] notation \"★\" => square",
            "  #check add_zero_right",
            "  open Nat in omega",
            "  omega run_cmd pure ()",
        ):
            after = self.BASE_FILE.replace("  omega", payload)
            ok, reason = sf.audit_lean_source_change(self.BASE_FILE, after, "Demo.lean")
            self.assertFalse(ok, f"Should reject {payload!r}")
            self.assertTrue("forbidden" in reason or "top-level command" in reason, reason)

    def test_rejects_deleting_indented_command_from_before_block(self):
        for indented_cmd in (
            "  attribute [simp] square",
            "  grind_pattern add_zero_right => square n",
            "  run_cmd pure ()",
        ):
            base_with_cmd = self.BASE_FILE.replace("  omega", f"  omega\n{indented_cmd}")
            ok, reason = sf.audit_lean_source_change(base_with_cmd, self.BASE_FILE, "Demo.lean")
            self.assertFalse(ok, f"Should reject deleting {indented_cmd!r} from before block")
            self.assertIn("(base)", reason)

        priv_with_cmd = self.BASE_FILE.replace(
            "/-- Main theorem. -/",
            "private theorem p : True := trivial\n  attribute [simp] square\n\n/-- Main theorem. -/",
        )
        ok2, reason2 = sf.audit_lean_source_change(priv_with_cmd, self.BASE_FILE, "Demo.lean")
        self.assertFalse(ok2)
        self.assertIn("(base)", reason2)

    def test_rejects_relocating_or_deduplicating_unsafe_private_helpers_across_scopes(self):
        # Relocating an unchanged private helper containing an indented command across namespaces.
        base_move = (
            "namespace A\n"
            "private theorem h : True := trivial\n"
            "  grind_pattern add_zero_right => square n\n"
            "end A\n"
            "namespace B\n"
            "end B\n"
        )
        after_move = (
            "namespace A\n"
            "end A\n"
            "namespace B\n"
            "private theorem h : True := trivial\n"
            "  grind_pattern add_zero_right => square n\n"
            "end B\n"
        )
        ok_move, reason_move = sf.audit_lean_source_change(base_move, after_move, "Demo.lean")
        self.assertFalse(ok_move)
        self.assertIn("grind_pattern", reason_move)

        # Deleting one of two identical private helpers containing an indented attribute.
        base_dup = (
            "namespace A\n"
            "private theorem h : True := trivial\n"
            "  attribute [simp] square\n"
            "end A\n"
            "namespace B\n"
            "private theorem h : True := trivial\n"
            "  attribute [simp] square\n"
            "end B\n"
        )
        after_dup = (
            "namespace A\n"
            "end A\n"
            "namespace B\n"
            "private theorem h : True := trivial\n"
            "  attribute [simp] square\n"
            "end B\n"
        )
        ok_dup, reason_dup = sf.audit_lean_source_change(base_dup, after_dup, "Demo.lean")
        self.assertFalse(ok_dup)
        self.assertIn("(base)", reason_dup)

        # Relocating a clean private helper sets `has_private_add_or_mod = True`.
        base_clean = "namespace A\nprivate theorem h : True := trivial\nend A\nnamespace B\nend B\n"
        after_clean = "namespace A\nend A\nnamespace B\nprivate theorem h : True := trivial\nend B\n"
        ok_clean, _, has_priv = sf.audit_lean_source_change_details(base_clean, after_clean, "Demo.lean")
        self.assertTrue(ok_clean)
        self.assertTrue(has_priv)

    def test_rejects_indented_preamble_command_change(self):
        base = "  run_cmd pure ()\ntheorem foo : True := trivial\n"
        after = "theorem foo : True := trivial\n"
        ok, _ = sf.audit_lean_source_change(base, after, "Demo.lean")
        self.assertFalse(ok)

    def test_rejects_unused_private_sorry_helper(self):
        after = self.BASE_FILE.replace(
            "/-- Main theorem. -/",
            "private lemma hidden_sorry : False := sorry\n\n/-- Main theorem. -/",
        )
        ok, reason = sf.audit_lean_source_change(self.BASE_FILE, after, "Demo.lean")
        self.assertFalse(ok)
        self.assertIn("sorry", reason)

    def test_rejects_top_level_let_have_fun_by_do_and_tracks_strict_implicit_binders(self):
        base_let = "theorem foo (n : Nat) :\n    let m := n + 1\n    m = n + 1 := by\n  rfl\n"
        after_let = base_let.replace("  rfl", "  exact rfl")
        self.assertFalse(sf.audit_lean_source_change(base_let, after_let, "Demo.lean")[0])

        base_have = "public theorem foo : have k := 1; ∀ (a : Nat), a + k = a + 1 := by intro k a; rfl\n"
        after_have = "public theorem foo : have k := 1; ∀ (b : Nat), b + k = b + 1 := by intro k b; rfl\n"
        self.assertFalse(sf.audit_lean_source_change(base_have, after_have, "Demo.lean")[0])

        base_fun = "theorem bar : P <| fun\n  | 0 => 0\n  | _ => 1 := by\n  rfl\n"
        after_fun = "theorem bar : P <| fun\n  | 0 => 0\n  | _ => 1 := by\n  exact rfl\n"
        self.assertFalse(sf.audit_lean_source_change(base_fun, after_fun, "Demo.lean")[0])

        # Top-level `by` tactic block inside theorem type -> fail closed
        base_by = (
            "public theorem by_type (x : Bool) : by\n"
            "  cases x with\n"
            "  | true => exact ∀ (a : Nat), a = a\n"
            "  | false => exact ∀ (a : Nat), a = a := by\n"
            "  cases x <;> intro a <;> rfl\n"
        )
        after_by = base_by.replace("(a : Nat)", "(b : Nat)")
        self.assertFalse(sf.audit_lean_source_change(base_by, after_by, "Demo.lean")[0])

        # Top-level `do` block inside theorem type -> fail closed
        base_do = "theorem do_type : Id.run do\n  let k := 1\n  pure (k = 1) := rfl\n"
        after_do = "theorem do_type : Id.run do\n  let k := 1\n  pure (k = 1) := by rfl\n"
        self.assertFalse(sf.audit_lean_source_change(base_do, after_do, "Demo.lean")[0])

        # Strict-implicit `⦃a : Nat := 0⦄` exercises `:=` inside `⦃...⦄` brackets!
        base_si = "theorem si ⦃a : Nat := 0⦄ : a = a := rfl\n"
        renamed_si = "theorem si ⦃b : Nat := 0⦄ : b = b := rfl\n"
        proof_si = "theorem si ⦃a : Nat := 0⦄ : a = a := by exact rfl\n"
        self.assertFalse(sf.audit_lean_source_change(base_si, renamed_si, "Demo.lean")[0])
        self.assertTrue(sf.audit_lean_source_change(base_si, proof_si, "Demo.lean")[0])

    def test_fails_closed_gracefully_on_unterminated_comment_or_string(self):
        bad = self.BASE_FILE + "\n/- unterminated comment\n"
        ok, reason = sf.audit_lean_source_change(self.BASE_FILE, bad, "Demo.lean")
        self.assertFalse(ok)
        self.assertIn("scan failed", reason)

    def test_ignores_forbidden_words_inside_comments_and_strings(self):
        after = self.BASE_FILE.replace(
            "  omega",
            '  -- no sorry or attribute or def or grind_pattern here\n'
            '  have _msg := "sorry attribute grind_pattern Lean.ofReduceBool"\n'
            '  exact Nat.add_zero n',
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
            (repo / "CslibFrontier/Demo/Del.lean").write_text("theorem d : True := trivial\n")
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

            # Deleted file -> rejected
            _git(repo, "reset", "--hard", base)
            _git(repo, "rm", "CslibFrontier/Demo/Del.lean")
            _git(repo, "commit", "-m", "delete Del")
            _, _, err_del = sf.discover_eligible_files(repo, base)
            self.assertIsNotNone(err_del)
            self.assertIn("non-modification", err_del)

            # Edit outside CslibFrontier/ -> rejected
            _git(repo, "reset", "--hard", base)
            (repo / "README.md").write_text("updated\n")
            _git(repo, "commit", "-am", "doc edit")
            _, _, err3 = sf.discover_eligible_files(repo, base)
            self.assertIsNotNone(err3)
            self.assertIn("outside CslibFrontier", err3)

    def test_find_import_all_clients_detects_all_valid_forms_and_ignores_comments_and_strings(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            (repo / "CslibFrontier/Demo").mkdir(parents=True)
            (repo / "CslibFrontierTests/Demo").mkdir(parents=True)
            (repo / "CslibFrontier/Demo/A.lean").write_text("module\n")
            (repo / "CslibFrontier/Demo/CommentAndStr.lean").write_text(
                'module\n-- import all CslibFrontier.Demo.A\n'
                'def s := "import all CslibFrontier.Demo.A"\n'
            )
            (repo / "CslibFrontierTests/Demo/Plain.lean").write_text(
                "module\nimport all CslibFrontier.Demo.A\n"
            )
            (repo / "CslibFrontierTests/Demo/LineCommentSplit.lean").write_text(
                "module\nimport -- private helpers\n  all CslibFrontier.Demo.A\n"
            )
            (repo / "CslibFrontierTests/Demo/SameLineModule.lean").write_text(
                "module import all CslibFrontier.Demo.A\n"
            )
            (repo / "CslibFrontierTests/Demo/ChainedImport.lean").write_text(
                "module\nimport Init import all CslibFrontier.Demo.A\n"
            )
            hits, err = sf.find_import_all_clients(repo, ["CslibFrontier.Demo.A"])
            self.assertIsNone(err)
            self.assertEqual(
                hits,
                [
                    ("CslibFrontierTests/Demo/ChainedImport.lean", "CslibFrontier.Demo.A"),
                    ("CslibFrontierTests/Demo/LineCommentSplit.lean", "CslibFrontier.Demo.A"),
                    ("CslibFrontierTests/Demo/Plain.lean", "CslibFrontier.Demo.A"),
                    ("CslibFrontierTests/Demo/SameLineModule.lean", "CslibFrontier.Demo.A"),
                ],
            )

    def test_prepare_fails_closed_exit_0_on_unterminated_comment_and_dirty_tree(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            (repo / "CslibFrontier/Demo").mkdir(parents=True)
            a = repo / "CslibFrontier/Demo/A.lean"
            a.write_text("theorem a : True := trivial\n")
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "base")
            base = _git(repo, "rev-parse", "HEAD")

            a.write_text("theorem a : True := trivial\n/- oops\n")
            _git(repo, "commit", "-am", "unclosed")
            gh_out = repo / "prep.out"
            rc = sf.main([
                "prepare",
                "--root", str(repo),
                "--base", base,
                "--snapshot-out", str(repo / "snap.json"),
                "--modules-file", str(repo / "mods.txt"),
                "--github-output", str(gh_out),
            ])
            self.assertEqual(rc, 0)
            self.assertIn("eligible=false", gh_out.read_text())

            a.write_text("theorem a : True := by trivial\n")
            _git(repo, "commit", "-am", "clean proof")
            a.write_text("theorem a : True := sorry\n")
            gh_out2 = repo / "prep2.out"
            rc2 = sf.main([
                "prepare",
                "--root", str(repo),
                "--base", base,
                "--snapshot-out", str(repo / "snap.json"),
                "--modules-file", str(repo / "mods.txt"),
                "--github-output", str(gh_out2),
            ])
            self.assertEqual(rc2, 0)
            txt2 = gh_out2.read_text()
            self.assertIn("eligible=false", txt2)
            self.assertIn("uncommitted", txt2)

    def test_certify_renders_attestation_and_rejects_axiom_shrinking_and_oserror(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            snap = root / "before.json"
            snap.write_text(
                json.dumps(_sample_snapshot(["Classical.choice", "propext", "Quot.sound"])),
                encoding="utf-8",
            )
            mods_file = root / "mods.txt"
            mods_file.write_text("CslibFrontier.Demo.A\n", encoding="utf-8")

            def _make_snap_runner(after_payload: dict):
                def _runner(cmd, **_kwargs):
                    out_path = Path(cmd[cmd.index("--snapshot-out") + 1])
                    out_path.write_text(json.dumps(after_payload), encoding="utf-8")
                    return subprocess.CompletedProcess(args=cmd, returncode=0, stdout="", stderr="")
                return _runner

            gh_out = root / "gh_out.txt"
            summary = root / "notices.md"
            step_sum = root / "step.md"
            with mock.patch.object(
                sf.subprocess,
                "run",
                side_effect=_make_snap_runner(
                    _sample_snapshot(["Classical.choice", "propext", "Quot.sound"])
                ),
            ):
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

            gh_out2 = root / "gh_out2.txt"
            with mock.patch.object(
                sf.subprocess,
                "run",
                side_effect=_make_snap_runner(_sample_snapshot([])),
            ):
                rc2 = sf.main([
                    "certify",
                    "--root", str(root),
                    "--before-snapshot", str(snap),
                    "--modules-file", str(mods_file),
                    "--github-output", str(gh_out2),
                ])
            self.assertEqual(rc2, 0)
            txt2 = gh_out2.read_text()
            self.assertIn("certified=false", txt2)
            self.assertIn("exact axiom set changed", txt2)

            gh_out3 = root / "gh_out3.txt"
            with mock.patch.object(sf.subprocess, "run", side_effect=OSError("spawn failed")):
                rc3 = sf.main([
                    "certify",
                    "--root", str(root),
                    "--before-snapshot", str(snap),
                    "--modules-file", str(mods_file),
                    "--github-output", str(gh_out3),
                ])
            self.assertEqual(rc3, 0)
            self.assertIn("certified=false", gh_out3.read_text())

    def test_lint_subcommand_delegates_to_quick_check_run_lint(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            mods_file = root / "mods.txt"
            mods_file.write_text("CslibFrontier.Demo.A\nCslibFrontier.Demo.B\n", encoding="utf-8")
            with mock.patch.object(sf.quick_check, "run_lint", return_value=0) as mock_lint:
                rc = sf.main(["lint", "--root", str(root), "--modules-file", str(mods_file)])
            self.assertEqual(rc, 0)
            mock_lint.assert_called_once()
            passed_root, plan = mock_lint.call_args.args
            self.assertEqual(passed_root, root.resolve())
            self.assertEqual(plan.targets, ["CslibFrontier.Demo.A", "CslibFrontier.Demo.B"])
            self.assertEqual(
                plan.lint,
                {
                    "CslibFrontier.Demo.A": ["CslibFrontier.Demo.A"],
                    "CslibFrontier.Demo.B": ["CslibFrontier.Demo.B"],
                },
            )

    def test_helper_exes_match_declared_lakefile_targets(self):
        cfg = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
        declared_exes = {
            exe["name"]
            for exe in cfg.get("lean_exe", [])
            if isinstance(exe, dict) and isinstance(exe.get("name"), str)
        }
        self.assertTrue(set(sf.HELPER_EXES).issubset(declared_exes), declared_exes)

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
    """End-to-end Lean 4 tests: targeted build, exact-axiom certification, and import-all gating."""

    def test_end_to_end_proof_refactor_exact_axioms_and_import_all_gate(self):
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
                "  Nat.add_zero n\n"
                "public theorem classical_zero (n : Nat) : n + 0 = n := by\n"
                "  cases Classical.em (n = 0) <;> exact Nat.add_zero n\n",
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

            subprocess.run(["lake", "build"], cwd=repo, check=True, capture_output=True)
            client_olean = repo / ".lake/build/lib/lean/CslibFrontier/Demo/Client.olean"
            client_mtime_before = client_olean.stat().st_mtime_ns

            # 1. Pure proof-body refactor in Hub adding a private helper.
            hub.write_text(
                "module\n"
                "private theorem helper_zero (n : Nat) : n + 0 = n := Nat.add_zero n\n"
                "public theorem add_zero_right (n : Nat) : n + 0 = n := by\n"
                "  exact helper_zero n\n"
                "public theorem classical_zero (n : Nat) : n + 0 = n := by\n"
                "  cases Classical.em (n = 0) <;> exact helper_zero n\n",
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
            prep_txt = prep_out.read_text()
            self.assertIn("eligible=true", prep_txt)
            self.assertIn("has_private_changes=true", prep_txt)

            rc_build = sf.main([
                "build",
                "--root", str(repo),
                "--modules-file", str(mods_file),
            ])
            self.assertEqual(rc_build, 0)
            self.assertEqual(client_olean.stat().st_mtime_ns, client_mtime_before)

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
            self.assertIn("**2/2** unchanged public declaration(s)", notices_txt)

            # 2. Axiom EXPANSION in add_zero_right -> certified=false.
            hub.write_text(
                "module\n"
                "public theorem add_zero_right (n : Nat) : n + 0 = n := by\n"
                "  cases Classical.em (n = 0) <;> exact Nat.add_zero n\n"
                "public theorem classical_zero (n : Nat) : n + 0 = n := by\n"
                "  cases Classical.em (n = 0) <;> exact Nat.add_zero n\n",
                encoding="utf-8",
            )
            self.assertEqual(sf.main(["build", "--root", str(repo), "--modules-file", str(mods_file)]), 0)
            cert_out2 = repo / "cert2.out"
            self.assertEqual(sf.main([
                "certify",
                "--root", str(repo),
                "--before-snapshot", str(snap),
                "--modules-file", str(mods_file),
                "--github-output", str(cert_out2),
            ]), 0)
            self.assertIn("certified=false", cert_out2.read_text())

            # 3. Axiom REDUCTION in classical_zero (dropping Classical.choice) -> certified=false.
            hub.write_text(
                "module\n"
                "public theorem add_zero_right (n : Nat) : n + 0 = n :=\n"
                "  Nat.add_zero n\n"
                "public theorem classical_zero (n : Nat) : n + 0 = n :=\n"
                "  Nat.add_zero n\n",
                encoding="utf-8",
            )
            self.assertEqual(sf.main(["build", "--root", str(repo), "--modules-file", str(mods_file)]), 0)
            cert_out3 = repo / "cert3.out"
            self.assertEqual(sf.main([
                "certify",
                "--root", str(repo),
                "--before-snapshot", str(snap),
                "--modules-file", str(mods_file),
                "--github-output", str(cert_out3),
            ]), 0)
            txt3 = cert_out3.read_text()
            self.assertIn("certified=false", txt3)
            self.assertIn("exact axiom set changed", txt3)

            # 4. Downstream client using `import all` -> prepare fails closed.
            client.write_text(
                "module\n"
                "import all CslibFrontier.Demo.Hub\n"
                "public theorem client_use (n : Nat) : n + 0 = n := add_zero_right n\n",
                encoding="utf-8",
            )
            _git(repo, "commit", "-am", "client uses import all")
            base_all = _git(repo, "rev-parse", "HEAD")
            hub.write_text(
                "module\n"
                "public theorem add_zero_right (n : Nat) : n + 0 = n := by\n"
                "  exact Nat.add_zero n\n"
                "public theorem classical_zero (n : Nat) : n + 0 = n :=\n"
                "  Nat.add_zero n\n",
                encoding="utf-8",
            )
            _git(repo, "commit", "-am", "hub proof edit with import all client")
            prep_all = repo / "prep_all.out"
            self.assertEqual(sf.main([
                "prepare",
                "--root", str(repo),
                "--base", base_all,
                "--snapshot-out", str(repo / "snap_all.json"),
                "--modules-file", str(repo / "mods_all.txt"),
                "--github-output", str(prep_all),
            ]), 0)
            prep_all_txt = prep_all.read_text()
            self.assertIn("eligible=false", prep_all_txt)
            self.assertIn("import all", prep_all_txt)


class WorkflowWiringTests(unittest.TestCase):
    def test_parallel_defs_step_behavior_with_and_without_private_helper_changes(self):
        steps = {
            s.get("name"): s
            for s in tfc.job_steps(tfc.WORKFLOW.read_text(encoding="utf-8"), "lean-checks")
        }
        pdef = steps["Parallel-definition and duplicate-statement notices (advisory)"]

        # 1. Certified + NO private helper changes -> exits 0, preserves attestation, skips scans.
        with tempfile.TemporaryDirectory(prefix="sig-fastlane-wf-") as tmp:
            runner_temp = Path(tmp)
            notices = runner_temp / "lean-advisory-notices.md"
            sentinel = "### Signature-Lock Attestation\n"
            notices.write_text(sentinel, encoding="utf-8")
            res = subprocess.run(
                ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", pdef["run"]],
                cwd=ROOT,
                env=_clean_env({
                    "RUNNER_TEMP": str(runner_temp),
                    "SIG_FASTLANE_CERTIFIED": "true",
                    "SIG_FASTLANE_PRIVATE_CHANGES": "false",
                }),
                capture_output=True,
                text=True,
            )
            self.assertEqual(res.returncode, 0, res.stderr)
            self.assertEqual(notices.read_text(encoding="utf-8"), sentinel)

        # 2. Certified + private helper changes -> preserves attestation AND runs `--theorems` only.
        with tempfile.TemporaryDirectory(prefix="sig-fastlane-wf-priv-") as tmp:
            tmp_path = Path(tmp)
            work = tmp_path / "work"
            work.mkdir()
            _init_repo(work)
            (work / "README").write_text("base\n", encoding="utf-8")
            _git(work, "add", "README")
            _git(work, "commit", "-m", "base")
            base_sha = _git(work, "rev-parse", "HEAD")
            (work / "README").write_text("head\n", encoding="utf-8")
            _git(work, "commit", "-am", "head")
            (work / "scripts/ci").mkdir(parents=True)
            shutil.copy2(ROOT / "scripts/ci/comparison_base.sh", work / "scripts/ci")
            (work / "scripts/parallel_defs.py").write_text(
                "import pathlib, sys\n"
                "args = sys.argv[1:]\n"
                "sf = pathlib.Path(args[args.index('--summary-file') + 1])\n"
                "kind = 'THEOREMS' if '--theorems' in args else 'DEFS'\n"
                "sf.open('a').write(f'RAN:{kind}\\n')\n",
                encoding="utf-8",
            )
            runner_temp = tmp_path / "runner_temp"
            runner_temp.mkdir()
            notices = runner_temp / "lean-advisory-notices.md"
            sentinel = "### Signature-Lock Attestation\n"
            notices.write_text(sentinel, encoding="utf-8")
            res = subprocess.run(
                ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", pdef["run"]],
                cwd=work,
                env=_clean_env({
                    "RUNNER_TEMP": str(runner_temp),
                    "GITHUB_EVENT_NAME": "pull_request",
                    "RECORDED_BASE": base_sha,
                    "SIG_FASTLANE_CERTIFIED": "true",
                    "SIG_FASTLANE_PRIVATE_CHANGES": "true",
                }),
                capture_output=True,
                text=True,
            )
            self.assertEqual(res.returncode, 0, res.stderr)
            out_txt = notices.read_text(encoding="utf-8")
            self.assertTrue(out_txt.startswith(sentinel), out_txt)
            self.assertIn("RAN:THEOREMS\n", out_txt)
            self.assertNotIn("RAN:DEFS\n", out_txt)

        prep = steps["Prepare SigSnapshot refactor fast-lane"]
        self.assertIn("github.event_name == 'pull_request'", prep["if"])
        self.assertIn("github.base_ref == 'main'", prep["if"])
        self.assertIn("steps.pr-handoff.outputs.restored == 'true'", prep["if"])
        self.assertIn("vars.DISABLE_SIG_FASTLANE != 'true'", prep["if"])
        self.assertIn('echo "eligible=false"', prep["run"])
        cert = steps["Certify unchanged public signatures (SigSnapshot)"]
        self.assertIn('echo "certified=false"', cert["run"])
        fast_post = steps["Post-build audits (SigSnapshot fast-lane)"]
        self.assertIn("steps.sig-fastlane-certify.outcome == 'success'", fast_post["if"])
        self.assertIn("steps.sig-fastlane-certify.outputs.certified == 'true'", fast_post["if"])
        self.assertIn("--no-build-check", fast_post["run"])


if __name__ == "__main__":
    unittest.main()
