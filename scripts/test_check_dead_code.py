"""Unit tests for scripts/check_dead_code.py."""

from __future__ import annotations

import contextlib
import io
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_dead_code as cdc  # noqa: E402

HEADER = "module\n-- upstream: candidate\n\npublic import CslibFrontier.Init\n\npublic section\n\n"


class OrphanedPrivateDeclTests(unittest.TestCase):
    def check(self, body: str, rel: str = "CslibFrontier/Demo.lean") -> list[cdc.Finding]:
        return cdc.scan_text(HEADER + body, rel)

    def test_detects_orphaned_theorem_lemma_def_abbrev(self) -> None:
        body = (
            "private theorem unused_thm : True := trivial\n"
            "private lemma unused_lem : True := trivial\n"
            "private def unused_def : Nat := 1\n"
            "private noncomputable abbrev unused_abbrev := Nat\n"
            "noncomputable private def unused_reordered : Nat := 2\n"
            "theorem live : True := trivial\n"
        )
        found = self.check(body)
        self.assertEqual(
            [(f.kind, f.name) for f in found],
            [
                ("private", "unused_thm"),
                ("private", "unused_lem"),
                ("private", "unused_def"),
                ("private", "unused_abbrev"),
                ("private", "unused_reordered"),
            ],
        )

    def test_used_private_decl_is_clean(self) -> None:
        body = (
            "private def helper (n : Nat) : Nat := n + 1\n"
            "private theorem helper_pos (n : Nat) : 0 < helper n := Nat.succ_pos n\n"
            "theorem main_thm (n : Nat) : 0 < helper n := helper_pos n\n"
        )
        self.assertEqual(self.check(body), [])

    def test_self_recursive_uncalled_private_def_is_flagged(self) -> None:
        body = (
            "private def loop : Nat → Nat\n"
            "  | 0 => 0\n"
            "  | n + 1 => loop n\n"
            "theorem other : True := trivial\n"
        )
        found = self.check(body)
        self.assertEqual([(f.kind, f.name) for f in found], [("private", "loop")])

    def test_mutual_recursion_between_two_private_defs_is_not_false_positive(self) -> None:
        body = (
            "mutual\n"
            "private def isEven : Nat → Bool\n"
            "  | 0 => true\n"
            "  | n + 1 => isOdd n\n"
            "private def isOdd : Nat → Bool\n"
            "  | 0 => false\n"
            "  | n + 1 => isEven n\n"
            "end\n"
        )
        self.assertEqual(self.check(body), [])

    def test_dotted_name_dot_notation_qualified_and_unqualified_calls(self) -> None:
        body = (
            "structure Box where\n"
            "  val : Nat\n"
            "private theorem Box.used_dot (b : Box) : b.val = b.val := rfl\n"
            "private theorem Box.used_qual (b : Box) : b.val = b.val := rfl\n"
            "private theorem Box.used_bare (b : Box) : b.val = b.val := rfl\n"
            "private theorem Box.unused_dot (b : Box) : b.val = b.val := rfl\n"
            "theorem caller (b : Box) : b.val = b.val := by\n"
            "  have _ := b.used_dot\n"
            "  have _ := Box.used_qual b\n"
            "  exact used_bare b\n"
        )
        found = self.check(body)
        self.assertEqual([(f.kind, f.name) for f in found], [("private", "Box.unused_dot")])

    def test_guillemet_escaped_and_universe_polymorphic_names(self) -> None:
        body = (
            "private def «my helper» : Nat := 1\n"
            "private def «unused helper» : Nat := 2\n"
            "private def «plain» : Nat := 3\n"
            "private theorem poly_used.{u} (α : Type u) : α → α := id\n"
            "private theorem poly_dead.{u} (α : Type u) : α → α := id\n"
            "def useAll : Nat := «my helper» + plain\n"
            "theorem usePoly : Nat → Nat := poly_used Nat\n"
        )
        found = self.check(body)
        self.assertEqual(
            [(f.kind, f.name) for f in found],
            [("private", "«unused helper»"), ("private", "poly_dead")],
        )

    def test_comments_and_docstrings_do_not_count_as_references(self) -> None:
        body = (
            "private theorem only_in_comment : True := trivial\n"
            "-- Mentioning only_in_comment in a line comment\n"
            "/- Nested /- only_in_comment -/ comment -/\n"
            "/-- Docstring mentioning `only_in_comment`. -/\n"
            "theorem other : True := trivial\n"
        )
        found = self.check(body)
        self.assertEqual([(f.kind, f.name) for f in found], [("private", "only_in_comment")])

    def test_string_interpolation_counts_as_reference(self) -> None:
        body = (
            'private def supported : String := "a, b"\n'
            'def errMsg (w : String) : String := s!"unsupported {w} (supported: {supported})"\n'
        )
        self.assertEqual(self.check(body), [])

    def test_substring_identifier_does_not_count_as_reference(self) -> None:
        body = (
            "private theorem foo : True := trivial\n"
            "theorem foo_bar : True := trivial\n"
            "theorem my_foo : True := foo_bar\n"
            "theorem foo' : True := my_foo\n"
            "def foo! : Nat := 1\n"
            "def foo? : Option Nat := none\n"
        )
        found = self.check(body)
        self.assertEqual([(f.kind, f.name) for f in found], [("private", "foo")])

    def test_prefix_bang_and_question_calls_count_as_references(self) -> None:
        body = (
            "private def isIdFn (n : Nat) : Bool := n == 0\n"
            "private def hasPowTwo (n : Nat) : Bool := n == 2\n"
            "private def metaTarget : Nat := 1\n"
            "def check (n : Nat) : Bool := !isIdFn n && !hasPowTwo n\n"
            "def pat : Nat := ?metaTarget\n"
        )
        self.assertEqual(self.check(body), [])

    def test_attribute_registered_private_decls_are_ignored(self) -> None:
        body = (
            "@[simp] private theorem simp_helper : True := trivial\n"
            "@[local simp]\n"
            "private lemma local_simp_helper : True := trivial\n"
            "@[fun_prop] private theorem fp_helper : True := trivial\n"
            "@[ext] private theorem ext_helper : True := trivial\n"
            "@[wram_arith] private theorem wram_helper : True := trivial\n"
            "@[aesop safe] private theorem aesop_helper : True := trivial\n"
            "set_option maxHeartbeats 400000 in\n"
            "@[grind]\n"
            "private theorem after_prefix_attr : True := trivial\n"
            "private theorem later_attr : True := trivial\n"
            "attribute [local simp] later_attr\n"
        )
        self.assertEqual(self.check(body), [])

    def test_non_checked_private_kinds_are_ignored(self) -> None:
        body = (
            "private instance : Inhabited Unit := ⟨()⟩\n"
            "private structure LocalRec where\n"
            "  x : Nat\n"
            "private inductive LocalInd | a | b\n"
            "private class LocalClass (α : Type) where\n"
            "  tag : Nat\n"
            "private opaque LocalOpaque : Nat\n"
        )
        self.assertEqual(self.check(body), [])

    def test_prefix_commands_report_exact_declaration_line(self) -> None:
        body = (
            "open Nat\n"
            "  List in\n"
            "set_option maxHeartbeats 200000 in\n"
            "private theorem after_prefixes : True := trivial\n"
        )
        found = self.check(body)
        self.assertEqual(len(found), 1)
        self.assertEqual(found[0].name, "after_prefixes")
        # HEADER has 7 lines, `after_prefixes` is on line 11.
        self.assertEqual(found[0].line, HEADER.count("\n") + 4)

    def test_following_simproc_and_encoding_commands_start_new_commands(self) -> None:
        body = (
            "private meta def reduceHelper (e : Nat) : Nat := e\n"
            "simproc [fo_realize] reduceThing (Nat.succ _) := reduceHelper\n"
            "private def encHelper : Nat := 1\n"
            "word_enc_structure encMyStruct : MyStruct where\n"
            "  field := encHelper\n"
            "private def indHelper : Nat := 2\n"
            "enc_inductive encMyInd : MyInd where\n"
            "  ctor := indHelper\n"
        )
        self.assertEqual(self.check(body), [])

    def test_following_custom_commands_and_scoped_namespace_start_new_commands(self) -> None:
        body = (
            "private abbrev SimStateRep := Nat\n"
            "private port_equiv simStateEquiv : CoinTossSimState ≃ SimStateRep where\n"
            "  toFun := id\n"
            "private def decHelper : Nat := 1\n"
            "private dec_structure encSlot decSlot : Slot where\n"
            "  field := decHelper\n"
            "private def tacHelper : Nat := 2\n"
            "tactic_extension myExt := tacHelper\n"
            "private def linHelper : Nat := 3\n"
            "linear_rule myRule : linHelper\n"
            "private def ramHelper : Nat := 4\n"
            "ram_eval_simp_set mySet [ramHelper]\n"
            "private def ramForHelper : Nat := 5\n"
            "ram_eval_simp_set_for mySetFor [ramForHelper]\n"
            "private def unusedTacHelper : Nat := 6\n"
            "allow_unused_tactic unusedTacHelper\n"
            "private def batchHelper : Nat := 7\n"
            "scoped[FRIBatchNotation] notation \"batch\" => batchHelper\n"
            "private def spacedHelper : Nat := 8\n"
            "scoped [SpacedNs] notation \"spaced\" => spacedHelper\n"
        )
        self.assertEqual(self.check(body), [])

    def test_column_zero_local_grind_pattern_reproducer_is_clean(self) -> None:
        # Exact column-zero reproducer from PR #10573 review follow-up (passes
        # `lean -DwarningAsError=true` under the pinned toolchain).
        text = (
            "module\n"
            "public import Init\n\n"
            "public section\n\n"
            "namespace Review10573\n\n"
            "def marker (n : Nat) : Nat := n + 1\n\n"
            "private theorem le_marker (n : Nat) : n ≤ marker n := Nat.le_succ n\n\n"
            "local grind_pattern le_marker => marker n\n\n"
            "theorem used (n : Nat) : n ≤ marker n := by grind\n\n"
            "end Review10573\n"
        )
        self.assertIn(text.index("local grind_pattern"), cdc.ext_command_starts(text))
        self.assertEqual(cdc.scan_text(text, "CslibFrontier/Review10573.lean"), [])

    def test_additional_lean_mathlib_and_cslib_commands_start_new_commands(self) -> None:
        body = (
            "private theorem gnHelper : True := trivial\n"
            "init_grind_norm gnHelper |\n"
            "private def not3Helper : Nat := 1\n"
            "scoped notation3 \"not3\" => not3Helper\n"
            "private def cbvHelper (e : Nat) : Nat := e\n"
            "cbv_simproc cbvProc (Nat.succ _) := cbvHelper\n"
            "private def patHelper : Nat := 2\n"
            "simproc_pattern% Nat.succ _ => patHelper\n"
            "private theorem aesopEraseHelper : True := trivial\n"
            "erase_aesop_rules [aesopEraseHelper]\n"
            "private def derivHelper : Type := Nat\n"
            "deriving noncomputable instance Repr for derivHelper\n"
            "private def relHelper : Nat → Nat → Prop := Eq\n"
            "scoped reduction_notation relHelper \"→\"\n"
            "private def ltsHelper : Nat := 3\n"
            "create_lts ltsHelper myLts\n"
            "private def ltsNotHelper : Nat := 4\n"
            "scoped lts_transition_notation ltsNotHelper \"↦\"\n"
            "private theorem reproveHelper : True := trivial\n"
            "reprove reproveHelper by trivial\n"
            "private def compileHelper : Nat := 5\n"
            "compile_def% compileHelper\n"
            "private theorem noSorryHelper : True := trivial\n"
            "assert_no_sorry noSorryHelper\n"
            "private def dualHelper : Nat := 6\n"
            "to_dual_for dualHelper := dualHelper\n"
            "private def docHelper : Nat := 7\n"
            "extend_docs docHelper after \"extra\"\n"
        )
        for line in body.splitlines():
            self.assertIsNotNone(cdc.EXT_COMMAND.match(line), f"EXT_COMMAND missed: {line}")
        self.assertEqual(self.check(body), [])

    def test_indented_unknown_and_same_line_command_boundaries_avoid_false_positives(self) -> None:
        # Exact indented-command reproducer from PR #10573 review.
        indented_repro = (
            "module\n"
            "public import Init\n\n"
            "public section\n\n"
            "namespace Review10573\n\n"
            "private theorem reflexive (n : Nat) : n = n := rfl\n\n"
            "  theorem used (n : Nat) : n = n := reflexive n\n\n"
            "end Review10573\n"
        )
        self.assertEqual(cdc.scan_text(indented_repro, "CslibFrontier/Review10573.lean"), [])

        # Unrecognized future/user-defined column-0 command referencing the preceding private decl.
        unknown_col0 = (
            "private theorem helper (n : Nat) : n = n := rfl\n\n"
            "my_future_command helper => n\n\n"
            "theorem other : True := trivial\n"
        )
        self.assertEqual(self.check(unknown_col0), [])

        # Two commands on the same line, and indented prefix-wrapped command.
        same_line = (
            "private theorem inline_a : True := trivial theorem inline_b : True := inline_a\n"
            "private theorem prefixed_a : True := trivial\n"
            "  open Nat in theorem prefixed_b : True := prefixed_a\n"
        )
        self.assertEqual(self.check(same_line), [])

    def test_column_zero_symbolic_and_unclassified_starters_avoid_false_positives(self) -> None:
        # Exact column-zero symbolic-command reproducer from PR #10573 review at be05f72885
        # (verified with `lean -DwarningAsError=true` under the pinned toolchain).
        diamond_repro = (
            "module\n"
            "public import Init\n\n"
            "public section\n\n"
            'syntax "♦ " term : command\n\n'
            "macro_rules\n"
            "  | `(♦ $t:term) => `(#check $t)\n\n"
            "private theorem helper (n : Nat) : n = n := rfl\n\n"
            "♦ helper\n"
        )
        self.assertEqual(cdc.scan_text(diamond_repro, "CslibFrontier/Review10573Diamond.lean"), [])

        # Other unclassified column-0 starters: Unicode word, postfix command starting with the
        # private name itself, continuation-word prefix with symbol (`by!`), string-headed custom
        # command, and opening-delimiter command.
        for label, snippet in [
            (
                "unicode_word",
                "private theorem u_helper (n : Nat) : n = n := rfl\n\nα_check u_helper\n",
            ),
            (
                "postfix_ident",
                "private theorem p_helper (n : Nat) : n = n := rfl\n\np_helper ♦\n",
            ),
            (
                "by_bang",
                "private theorem b_helper (n : Nat) : n = n := rfl\n\nby! b_helper\n",
            ),
            (
                "string_headed",
                'private theorem s_helper (n : Nat) : n = n := rfl\n\n"check" s_helper\n',
            ),
            (
                "open_delim",
                "private theorem d_helper (n : Nat) : n = n := rfl\n\n(♦ d_helper)\n",
            ),
        ]:
            with self.subTest(label=label):
                self.assertEqual(self.check(snippet), [])

    def test_boundary_guard_still_flags_genuinely_orphaned_and_self_recursive_decls(self) -> None:
        body = (
            "private theorem dead_before_indented (n : Nat) : n = n := rfl\n\n"
            "  theorem unrelated (n : Nat) : n = n := rfl\n"
            "private theorem dead_before_symbolic (n : Nat) : n = n := rfl\n\n"
            "♦ unrelated\n"
            "private def dead_loop : Nat → Nat\n"
            "  | 0 => 0\n"
            "-- column-zero line comment must not suppress self-recursion\n"
            "/- column-zero block comment -/\n"
            "  | n + 1 => dead_loop n\n\n"
            "  theorem also_unrelated : True := trivial\n"
            "private def dead_loop_where (n : Nat) : Nat := aux n\n"
            "where\n"
            "  aux (m : Nat) : Nat := if m = 0 then 0 else dead_loop_where (m - 1)\n"
            "private theorem dead_by_col0 : True :=\n"
            "by\n"
            "  exact dead_by_col0\n"
            "private def dead_closing_delim : Nat :=\n"
            ")\n"
            "  dead_closing_delim\n"
            "private def dead_crlf : Nat → Nat\r\n"
            "  | 0 => 0\r\n"
            "\r\n"
            "  | n + 1 => dead_crlf n\r\n"
            "private def dead_with_card_and_name (s : Nat) : Nat :=\n"
            "  let _ := #s\n"
            "  let _ := `theorem\n"
            "  let _ := s.end\n"
            "  dead_with_card_and_name s\n"
            "theorem final_thm : True := trivial\n"
        )
        found = self.check(body)
        self.assertEqual(
            [(f.kind, f.name) for f in found],
            [
                ("private", "dead_before_indented"),
                ("private", "dead_before_symbolic"),
                ("private", "dead_loop"),
                ("private", "dead_loop_where"),
                ("private", "dead_by_col0"),
                ("private", "dead_closing_delim"),
                ("private", "dead_crlf"),
                ("private", "dead_with_card_and_name"),
            ],
        )

    def test_module_docstring_main_section_exempts_private_main_results(self) -> None:
        text = (
            "module\n-- upstream: candidate\n\n"
            "public import CslibFrontier.Init\n\n"
            "/-!\n# Internal equivalence\n\n"
            "Also mentions `prose_only` outside Main sections.\n\n"
            "## Main results\n\n"
            "* `main_private_thm`: advertised module result.\n"
            "-/\n\n"
            "private theorem main_private_thm : True := trivial\n"
            "private theorem prose_only : True := trivial\n"
        )
        found = cdc.scan_text(text, "CslibFrontier/InternalEquiv.lean")
        self.assertEqual([(f.kind, f.name) for f in found], [("private", "prose_only")])

    def test_namespace_scopes_qualify_finding_key(self) -> None:
        body = (
            "namespace Foo.Bar\n"
            "private theorem orphan : True := trivial\n"
            "end Foo.Bar\n"
        )
        found = self.check(body)
        self.assertEqual(len(found), 1)
        self.assertEqual(found[0].name, "Foo.Bar.orphan")

    def test_test_files_do_not_flag_private_declarations(self) -> None:
        body = (
            "private def witness : Nat := 42\n"
            "private theorem test_case : 1 + 1 = 2 := rfl\n"
        )
        self.assertEqual(self.check(body, rel="CslibFrontierTests/Sample.lean"), [])
        self.assertEqual(self.check(body, rel="CslibFrontierKiCadTests/Sample.lean"), [])


class UnusedTacticImportTests(unittest.TestCase):
    def check(self, text: str, rel: str = "CslibFrontier/Demo.lean") -> list[cdc.Finding]:
        return cdc.scan_text(text, rel)

    def test_flags_all_tracked_unused_tactic_imports(self) -> None:
        imports = "\n".join(f"import {mod}" for mod in sorted(cdc.TACTIC_IMPORTS))
        text = f"module\npublic import CslibFrontier.Init\n{imports}\n\ntheorem t : True := trivial\n"
        found = self.check(text)
        self.assertEqual([f.name for f in found], sorted(cdc.TACTIC_IMPORTS))
        self.assertTrue(all(f.kind == "import" for f in found))

    def test_tactic_variants_and_bang_forms_satisfy_imports(self) -> None:
        cases = [
            ("Mathlib.Tactic.Ring", "by ring"),
            ("Mathlib.Tactic.Ring", "by ring_nf!"),
            ("Mathlib.Tactic.Ring", "by ring1"),
            ("Mathlib.Tactic.Ring", "by ring1_nf!"),
            ("Mathlib.Tactic.Ring.RingNF", "by ring_nf"),
            ("Mathlib.Tactic.Ring.RingNF", "by ring1_nf"),
            ("Mathlib.Tactic.Linarith", "by linarith!"),
            ("Mathlib.Tactic.Linarith", "by nlinarith only [h]"),
            ("Mathlib.Tactic.NormNum", "by norm_num"),
            ("Mathlib.Tactic.NormNum", "by norm_num1"),
            ("Mathlib.Tactic.NormNum", "by norm_cast"),
            ("Mathlib.Tactic.NormNum", "by positivity"),
            ("Mathlib.Tactic.NormNum", "by field_simp"),
            ("Mathlib.Tactic.NormNum", "by field"),
            ("Mathlib.Tactic.NormNum", "by bound"),
            ("Mathlib.Tactic.NormNum", "by gcongr"),
            ("Mathlib.Tactic.NormNum", "by gconvert h"),
            ("Mathlib.Tactic.NormNum", "by finiteness"),
            ("Mathlib.Tactic.NormNum", "by cancel_denoms"),
            ("Mathlib.Tactic.NormNum", "by linear_combination h"),
            ("Mathlib.Tactic.NormNum", "by try?"),
            ("Mathlib.Tactic.NormNum", "Mathlib.Meta.NormNum.derive"),
            ("Mathlib.Tactic.Positivity", "by positivity"),
            ("Mathlib.Tactic.Positivity", "by gcongr"),
            ("Mathlib.Tactic.Positivity", "by gconvert h"),
            ("Mathlib.Tactic.Positivity", "by field_simp"),
            ("Mathlib.Tactic.Positivity", "by field"),
            ("Mathlib.Tactic.Positivity", "by linear_combination h"),
            ("Mathlib.Tactic.Positivity", "by nlinarith"),
            ("Mathlib.Tactic.Positivity", "by try?"),
            ("Mathlib.Tactic.Positivity", "Mathlib.Meta.Positivity.solve"),
            ("Mathlib.Tactic.FieldSimp", "by field_simp"),
            ("Mathlib.Tactic.FieldSimp", "by simp only [field, h]"),
            ("Mathlib.Tactic.FieldSimp", "by simp? [field]"),
            ("Mathlib.Tactic.FieldSimp", "by simp_all [field]"),
            ("Mathlib.Tactic.FieldSimp", "by simp_all only [field]"),
            ("Mathlib.Tactic.FieldSimp", "by dsimp [field]"),
            ("Mathlib.Tactic.FieldSimp", "by simpa [field] using h"),
            ("Mathlib.Tactic.FieldSimp", "by simp +contextual [field]"),
            ("Mathlib.Tactic.FieldSimp", "by simp (discharger := positivity) [field]"),
            ("Mathlib.Tactic.FieldSimp", "attribute [field] mySimproc"),
            ("Mathlib.Tactic.FieldSimp", "simproc [field] myProc (_) := id"),
            ("Mathlib.Tactic.FieldSimp", "@[field] theorem t : True := trivial"),
            ("Mathlib.Tactic.FieldSimp", "by try?"),
            ("Mathlib.Tactic.FinCases", "by fin_cases i"),
            ("Mathlib.Tactic.IntervalCases", "by interval_cases n"),
            ("Mathlib.Tactic.LinearCombination", "by linear_combination' h"),
            ("Mathlib.Tactic.Abel", "by abel_nf!"),
            ("Mathlib.Tactic.GCongr", "@[gcongr] theorem t : True := trivial"),
            ("Mathlib.Tactic.GCongr", "@[gcongr_forward] theorem t : True := trivial"),
            ("Mathlib.Tactic.GCongr", "by gconvert h"),
            ("Mathlib.Tactic.GCongr", "by gcongr_discharger"),
            ("Mathlib.Tactic.GCongr", "gcongrHole% x"),
            ("Mathlib.Tactic.GCongr", "by rel [h]"),
            ("Mathlib.Tactic.NoncommRing", "by noncomm_ring"),
            ("Mathlib.Tactic.NoncommRing", "by try?"),
            ("Mathlib.Tactic.Tauto", "by tauto"),
            ("Mathlib.Tactic.SplitIfs", "by split_ifs"),
            ("Mathlib.Tactic.Group", "by group"),
            ("Mathlib.Tactic.Zify", "by zify"),
            ("Mathlib.Tactic.Zify", "by qify"),
            ("CslibFrontier.Tactic.OptionMatch", "by option_match_to_elim"),
            ("CslibFrontier.Tactic.StrideOmega", "by stride_omega"),
            ("CslibFrontier.Tactic.StrideOmega", "@[wram_arith] def x : Nat := 1"),
            ("CslibFrontier.Tactic.StrideOmega", "by exact mul_add_le_of_lt"),
            ("CslibFrontier.Tactic.StrideOmega", "by exact runOnGoal"),
            ("CslibFrontier.Tactic.StrideOmega", "by exact prove?"),
            ("CslibFrontier.Tactic.StrideOmega", "by exact isPowerOfTwo"),
            ("CslibFrontier.Tactic.UpdateSimp", "by update_simp"),
            ("CslibFrontier.Tactic.UpdateSimp", "by simp only [reduceUpdate]"),
            ("CslibFrontier.Tactic.UpdateSimp", "by exact reduceUpdateStep"),
            ("CslibFrontier.Tactic.UpdateSimp", "by rw [ite_update_of_ne]"),
            ("CslibFrontier.Tactic.UpdateSimp", "by stride_omega"),
            ("CslibFrontier.Tactic.UpdateSimp", "@[wram_arith] def y : Nat := 2"),
            ("CslibFrontier.Tactic.WramOmega", "by wram_omega"),
            ("CslibFrontier.Tactic.WramOmega", "by wram_omega_silent"),
            ("CslibFrontier.Tactic.WramOmega", "@[wram_arith] def base : Nat := 0"),
            ("CslibFrontier.Tactic.WramOmega", "by exact tryProve"),
            ("CslibFrontier.Tactic.WramOmega", "by exact proveOmega?"),
            ("CslibFrontier.Tactic.WramOmega", "by exact isPowerOfTwo"),
            (
                "CslibFrontier.Tactic.WramOmega",
                "set_option linter.unnecessaryWramOmega false in theorem t : True := trivial",
            ),
        ]
        for mod, snippet in cases:
            with self.subTest(mod=mod, snippet=snippet):
                body = (
                    snippet
                    if snippet.startswith(("@[", "attribute ", "simproc ", "set_option "))
                    else f"theorem t : True := {snippet}"
                )
                text = f"module\nimport {mod}\n\n{body}\n"
                self.assertEqual(self.check(text), [])

    def test_each_tracked_cslib_tactic_flagged_when_unused(self) -> None:
        cslib_tracked = sorted(
            mod for mod in cdc.TACTIC_IMPORTS if mod.startswith("CslibFrontier.Tactic.")
        )
        self.assertEqual(
            cslib_tracked,
            [
                "CslibFrontier.Tactic.OptionMatch",
                "CslibFrontier.Tactic.StrideOmega",
                "CslibFrontier.Tactic.UpdateSimp",
                "CslibFrontier.Tactic.WramOmega",
            ],
        )
        for mod in cslib_tracked:
            with self.subTest(mod=mod):
                tok = cdc.TACTIC_IMPORT_TOKENS[mod][0]
                text = (
                    "module\n"
                    f"import {mod}\n\n"
                    f"-- by {tok}\n"
                    f'def s : String := "{tok}"\n'
                    "theorem t : True := trivial\n"
                )
                found = self.check(text)
                self.assertEqual([(f.line, f.kind, f.name) for f in found], [(2, "import", mod)])

    def test_cslib_tactic_imports_flagged_without_mathlib_tactic_imports(self) -> None:
        text = (
            "module\n"
            "import CslibFrontier.Tactic.OptionMatch\n"
            "import CslibFrontier.Tactic.WramOmega\n"
            "import CslibFrontier.Tactic.GameHop\n"
            "import CslibFrontier.Tactic.FinIndex\n"
            "import CslibFrontier.Tactic.EncLen\n"
            "import CslibFrontier.Tactic.PolyTime\n"
            "import CslibFrontier.Tactic.PPT\n"
            "import CslibFrontier.Tactic.PositivityLemma\n\n"
            "-- by option_match_to_elim; wram_omega\n"
            "theorem t : True := trivial\n"
        )
        found = self.check(text)
        self.assertEqual(
            [(f.line, f.kind, f.name) for f in found],
            [
                (2, "import", "CslibFrontier.Tactic.OptionMatch"),
                (3, "import", "CslibFrontier.Tactic.WramOmega"),
            ],
        )

    def test_reexport_only_usage_has_no_false_positives(self) -> None:
        cases = [
            (
                "UpdateSimp_stride_omega_only",
                "module\nimport CslibFrontier.Tactic.UpdateSimp\n\n"
                "theorem t : 1 = 1 := by stride_omega\n",
            ),
            (
                "UpdateSimp_wram_arith_only",
                "module\nimport CslibFrontier.Tactic.UpdateSimp\n\n"
                "@[wram_arith] def x : Nat := 1\n",
            ),
            (
                "LinarithCast_linarith_only",
                "module\nimport CslibFrontier.Tactic.LinarithCast\n\n"
                "theorem t (x : Nat) : x ≤ x := by linarith\n",
            ),
            (
                "LinarithCast_norm_num_only",
                "module\npublic import CslibFrontier.Init\nimport CslibFrontier.Tactic.LinarithCast\n\n"
                "example : (2 : Nat) + 2 = 4 := by norm_num\n",
            ),
            (
                "LinarithCast_zify_only",
                "module\npublic import CslibFrontier.Init\nimport CslibFrontier.Tactic.LinarithCast\n\n"
                "example (a b : Nat) (h : a ≤ b) : (a : Int) ≤ b := by zify at *; exact h\n",
            ),
            (
                "GameHop_pmf_norm_only",
                "module\nimport CslibFrontier.Tactic.GameHop\n\n"
                "example : True := by simp only [pmf_norm]\n",
            ),
            (
                "FinIndex_Fin_snoc_only",
                "module\nimport CslibFrontier.Tactic.FinIndex\n\n"
                "example := @Fin.snoc\n",
            ),
        ]
        for label, text in cases:
            with self.subTest(label=label):
                self.assertEqual(self.check(text), [])

    def test_tracked_cslib_tactics_have_safe_public_imports_and_reexported_tokens(self) -> None:
        """Structural guard on live repo: tracked `CslibFrontier.Tactic.*` modules may only
        transitively `public import` or `public meta import` `CslibFrontier.Init`, `Lean.*`
        (meta-only), explicitly vetted helper submodules (with all required tokens propagated), or
        other tracked `CslibFrontier.Tactic.*` modules (with every re-exported module's tokens and
        extra usage regex propagated into the importing module). Any external `Mathlib.*`/library
        `public import`, unvetted submodule, or global extension registration fails."""
        cslib_tracked = sorted(
            mod for mod in cdc.TACTIC_IMPORTS if mod.startswith("CslibFrontier.Tactic.")
        )
        self.assertTrue(cslib_tracked)
        allowed_helper_submodules: dict[str, tuple[str, ...]] = {
            "CslibFrontier.Tactic.WramOmega.Init": (
                "wram_arith", "wramArith", "wramArithExt", "isPowerOfTwo",
                "WramOmega", "Tactic.WramOmega",
            ),
            "CslibFrontier.Tactic.WramOmega.Prove": (
                "proveOmega?", "WramOmega", "Tactic.WramOmega",
            ),
        }
        global_ext_re = re.compile(
            r"(?:@|(?<![A-Za-z0-9_'])attribute\s+)\[(?![^\]]*\blocal\b)"
            r"[^\]]*\b(?:simp|fun_prop|aesop|positivity|grind)\b"
            r"|^\s*(?!local\b)(?:(?:public|scoped|meta)\s+)*(?:simproc|dsimproc|cbv_simproc)(?!_decl)\b"
            r"|\b(?:register_simp_attr|grind_pattern|init_grind_norm|add_aesop_rules"
            r"|register_hint)\b"
            r"|(?<![A-Za-z0-9_'])register_try\?_tactic(?![A-Za-z0-9_'])",
            re.M,
        )

        def assert_tokens_propagated(
            root_tracked: str, cur_mod: str, target: str, required_tokens: tuple[str, ...]
        ) -> None:
            missing = sorted(
                set(required_tokens) - set(cdc.TACTIC_IMPORT_TOKENS[root_tracked])
            )
            self.assertEqual(
                missing,
                [],
                f"{root_tracked} publicly re-exports {target} (via {cur_mod}), "
                f"but is missing tokens: {missing}",
            )

        def check_module(cur_mod: str, root_tracked: str, visited: set[str]) -> None:
            if cur_mod in visited:
                return
            visited.add(cur_mod)
            path = cdc.ROOT / (cur_mod.replace(".", "/") + ".lean")
            self.assertTrue(
                path.is_file(), f"tracked tactic module {cur_mod} missing source file {path}"
            )
            text = path.read_text(encoding="utf-8")
            _, syntax = cdc.masks(text)
            self.assertIsNone(
                global_ext_re.search(syntax),
                f"{cur_mod} (reachable from {root_tracked}) registers a global extension "
                "and cannot be checked by token presence alone",
            )
            for match in cdc._IMPORT_LINE_RE.finditer(syntax):
                if not match.group("pub"):
                    continue
                target = match.group("mod")
                if match.group("meta") and (target == "Lean" or target.startswith("Lean.")):
                    continue
                if target == "CslibFrontier.Init":
                    continue
                if target in allowed_helper_submodules:
                    assert_tokens_propagated(
                        root_tracked, cur_mod, target, allowed_helper_submodules[target]
                    )
                    check_module(target, root_tracked, visited)
                    continue
                if target in cdc.TACTIC_IMPORTS and target.startswith("CslibFrontier.Tactic."):
                    assert_tokens_propagated(
                        root_tracked, cur_mod, target, cdc.TACTIC_IMPORT_TOKENS[target]
                    )
                    target_extra = cdc._TACTIC_IMPORT_SPECS[target][2]
                    if target_extra is not None:
                        self.assertEqual(
                            cdc._TACTIC_IMPORT_SPECS[root_tracked][2],
                            target_extra,
                            f"{root_tracked} publicly re-exports {target} without propagating its "
                            "extra usage regex",
                        )
                    check_module(target, root_tracked, visited)
                    continue
                kind = "public meta import" if match.group("meta") else "public import"
                self.fail(
                    f"{cur_mod} (reachable from {root_tracked}) has unsafe `{kind} "
                    f"{target}` outside `CslibFrontier.Init`, vetted helper submodules, "
                    "and tracked `CslibFrontier.Tactic.*` modules"
                )

        for mod in cslib_tracked:
            with self.subTest(mod=mod):
                check_module(mod, mod, set())

    def test_field_simp_does_not_match_unrelated_simp_before_list_literal(self) -> None:
        text = (
            "module\n"
            "import Mathlib.Tactic.FieldSimp\n\n"
            "theorem t (field : Nat) : List Nat := by simp; exact [field]\n"
        )
        found = self.check(text)
        self.assertEqual([(f.line, f.name) for f in found], [(2, "Mathlib.Tactic.FieldSimp")])

    def test_per_line_shake_keep_exempts_only_marked_import(self) -> None:
        text = (
            "module\n"
            "import Mathlib.Tactic.Ring  -- shake: keep (extension needed)\n"
            "import Mathlib.Tactic.Linarith\n\n"
            "theorem t : True := trivial\n"
        )
        found = self.check(text)
        self.assertEqual([(f.line, f.name) for f in found], [(3, "Mathlib.Tactic.Linarith")])

    def test_comments_strings_and_substrings_do_not_satisfy_tactic_import(self) -> None:
        text = (
            "module\n"
            "import Mathlib.Tactic.Ring\n"
            "import Mathlib.Tactic.Linarith\n\n"
            "-- by ring; linarith\n"
            'def ring_hom : String := "ring linarith"\n'
            "theorem my_ring : True := trivial\n"
        )
        found = self.check(text)
        self.assertEqual(
            [(f.line, f.name) for f in found],
            [(2, "Mathlib.Tactic.Ring"), (3, "Mathlib.Tactic.Linarith")],
        )

    def test_skips_public_meta_import_all_keep_all_and_hub_files(self) -> None:
        cases = [
            "module\npublic import Mathlib.Tactic.Ring\n\ntheorem t : True := trivial\n",
            "module\npublic meta import Mathlib.Tactic.NormNum\n\ntheorem t : True := trivial\n",
            "module\nmeta import Mathlib.Tactic.Linarith\n\ntheorem t : True := trivial\n",
            "module\nimport all Mathlib.Tactic.Ring\n\ntheorem t : True := trivial\n",
            "module -- shake: keep-all\nimport Mathlib.Tactic.Ring\n\ntheorem t : True := trivial\n",
            "module\nimport Mathlib.Tactic.Ring\nimport CslibFrontier.Init\n",
        ]
        for text in cases:
            with self.subTest(text=text):
                self.assertEqual(self.check(text), [])

    def test_checks_test_files_for_unused_tactic_imports(self) -> None:
        text = "import Mathlib.Tactic.FieldSimp\n\nexample : 1 = 1 := rfl\n"
        found = self.check(text, rel="CslibFrontierTests/Demo.lean")
        self.assertEqual([(f.line, f.kind, f.name) for f in found], [(1, "import", "Mathlib.Tactic.FieldSimp")])


class ImportAllTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name)

    def write(self, rel: str, text: str) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def test_non_git_import_all_exemption_and_comment_safety(self) -> None:
        self.write(
            "CslibFrontier/Sub/Target.lean",
            HEADER + "private theorem exposed_via_all : True := trivial\n",
        )
        self.write(
            "CslibFrontier/Sub/CommentOnly.lean",
            HEADER + "private theorem still_orphaned : True := trivial\n",
        )
        self.write(
            "CslibFrontierTests/Nested/Consumer.lean",
            "module\nimport all CslibFrontier.Sub.Target\n"
            "-- import all CslibFrontier.Sub.CommentOnly\n"
            "/-! import all CslibFrontier.Sub.CommentOnly -/\n"
            "example : True := trivial\n",
        )
        found = cdc.scan_tree(
            self.root,
            ["CslibFrontier/Sub/Target.lean", "CslibFrontier/Sub/CommentOnly.lean"],
            parallel=False,
        )
        self.assertEqual(
            [(f.path, f.name) for f in found],
            [("CslibFrontier/Sub/CommentOnly.lean", "still_orphaned")],
        )

    def test_empty_candidates_skips_scan(self) -> None:
        with mock.patch.object(cdc.ccf, "git", side_effect=AssertionError("should not scan")):
            self.assertEqual(cdc.find_import_all_targets(self.root, set()), set())


class ChangedFilesAndCliTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name)
        self.git("init", "-q")
        self.git("config", "user.name", "Fixture")
        self.git("config", "user.email", "fixture@example.invalid")
        self.write(
            "CslibFrontier/Preexisting.lean",
            "module\n"
            "import Mathlib.Tactic.Ring\n"
            "import Mathlib.Tactic.Linarith\n\n"
            "private theorem old_dead : True := trivial\n"
            "private theorem live_helper : True := trivial\n"
            "theorem main_thm (n : Nat) : n = n := by\n"
            "  have _ := live_helper\n"
            "  linarith\n",
        )
        self.write(
            "CslibFrontier/Exported.lean",
            HEADER + "private theorem exported_priv : True := trivial\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

    def git(self, *args: str) -> str:
        env = {**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
        return subprocess.check_output(["git", *args], cwd=self.root, env=env, text=True)

    def write(self, rel: str, text: str) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def run_main(self, *argv: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = cdc.main(list(argv), root=self.root)
        return code, out.getvalue(), err.getvalue()

    def test_clean_tree_passes(self) -> None:
        code, out, err = self.run_main("--base", "origin/main")
        self.assertEqual((code, err), (0, ""))
        self.assertIn("0 changed Lean file(s)", out)

    def test_preexisting_findings_in_modified_file_do_not_block_even_when_lines_shift(self) -> None:
        self.write(
            "CslibFrontier/Preexisting.lean",
            "module\n"
            "-- inserted comment shifting line numbers\n"
            "import Mathlib.Tactic.Ring\n"
            "import Mathlib.Tactic.Linarith\n\n"
            "private theorem old_dead : True := trivial\n"
            "private theorem live_helper : True := trivial\n"
            "theorem main_thm (n : Nat) : n = n := by\n"
            "  have _ := live_helper\n"
            "  linarith\n",
        )
        code, out, err = self.run_main("--base", "origin/main")
        self.assertEqual((code, err), (0, ""))
        self.assertIn("pre-existing dead-code finding(s)", out)
        self.assertIn("old_dead", out)
        self.assertIn("Mathlib.Tactic.Ring", out)

        # `--whole-file` enforces pre-existing findings in touched files too.
        code_wf, _, err_wf = self.run_main("--base", "origin/main", "--whole-file")
        self.assertEqual(code_wf, 1)
        self.assertIn("old_dead", err_wf)
        self.assertIn("Mathlib.Tactic.Ring", err_wf)

    def test_refactor_orphaning_existing_helper_and_tactic_import_fails(self) -> None:
        self.write(
            "CslibFrontier/Preexisting.lean",
            "module\n"
            "import Mathlib.Tactic.Ring\n"
            "import Mathlib.Tactic.Linarith\n\n"
            "private theorem old_dead : True := trivial\n"
            "private theorem live_helper : True := trivial\n"
            "theorem main_thm (n : Nat) : n = n := rfl\n",
        )
        code, out, err = self.run_main("--base", "origin/main")
        self.assertEqual(code, 1)
        # Pre-existing `old_dead` and `Ring` stay non-blocking notes; newly orphaned
        # `live_helper` and `Linarith` fail on stderr.
        self.assertIn("live_helper", err)
        self.assertIn("Mathlib.Tactic.Linarith", err)
        self.assertNotIn("old_dead", err)
        self.assertNotIn("Mathlib.Tactic.Ring", err)
        self.assertIn("old_dead", out)

    def test_added_and_untracked_files_are_checked_and_untracked_import_all_exempts(self) -> None:
        self.write(
            "CslibFrontier/Added.lean",
            "module\nimport Mathlib.Tactic.FinCases\n\n"
            "private theorem fresh_dead : True := trivial\n",
        )
        code, _, err = self.run_main("--base", "origin/main")
        self.assertEqual(code, 1)
        self.assertIn("fresh_dead", err)
        self.assertIn("Mathlib.Tactic.FinCases", err)

        # Adding an untracked `import all` consumer exempts `Added.lean`'s private declaration
        # while keeping its unused tactic import flagged.
        self.write(
            "CslibFrontierTests/Sub/UseAdded.lean",
            "module\nimport all CslibFrontier.Added\nexample : True := trivial\n",
        )
        code2, _, err2 = self.run_main("--base", "origin/main")
        self.assertEqual(code2, 1)
        self.assertNotIn("fresh_dead", err2)
        self.assertIn("Mathlib.Tactic.FinCases", err2)

    def test_all_report_and_list_modes(self) -> None:
        code_all, out_all, _ = self.run_main("--all")
        self.assertEqual(code_all, 1)
        self.assertIn("old_dead", out_all)
        self.assertIn("exported_priv", out_all)

        code_rep, out_rep, _ = self.run_main("--report")
        self.assertEqual(code_rep, 0)
        self.assertIn("2 orphaned private declaration(s), 1 unused tactic import(s)", out_rep)

        code_list, out_list, _ = self.run_main("--list", "CslibFrontier/Exported.lean")
        self.assertEqual(code_list, 0)
        self.assertIn("exported_priv", out_list)
        self.assertNotIn("old_dead", out_list)

    def test_base_without_merge_base_compares_directly(self) -> None:
        self.git("checkout", "-q", "--orphan", "unrelated")
        self.write(
            "CslibFrontier/OrphanBranch.lean",
            "module\nimport Mathlib.Tactic.Abel\n\ntheorem ok : True := trivial\n",
        )
        self.git("add", "CslibFrontier/OrphanBranch.lean")
        self.git("commit", "-qm", "orphan")
        code, _, err = self.run_main("--base", "origin/main")
        self.assertEqual(code, 1)
        self.assertIn("Mathlib.Tactic.Abel", err)

    def test_added_symbolic_command_file_passes_base_head_gate(self) -> None:
        self.write(
            "CslibFrontier/SymbolicCmd.lean",
            "module\n"
            "public import Init\n\n"
            "public section\n\n"
            'syntax "♦ " term : command\n\n'
            "macro_rules\n"
            "  | `(♦ $t:term) => `(#check $t)\n\n"
            "private theorem helper (n : Nat) : n = n := rfl\n\n"
            "♦ helper\n",
        )
        code, out, err = self.run_main("--base", "HEAD")
        self.assertEqual((code, err), (0, ""))
        self.assertIn("1 changed Lean file(s)", out)


if __name__ == "__main__":
    unittest.main()
