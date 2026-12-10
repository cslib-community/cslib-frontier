"""Unit tests for scripts/check_dead_code.py."""

from __future__ import annotations

import contextlib
import io
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile
import time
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

    def test_test_files_flag_orphaned_private_def_and_abbrev_only(self) -> None:
        body = (
            "private def witness : Nat := 42\n"
            "private noncomputable abbrev alias := Nat\n"
            "private def usedHelper : Nat := 7\n"
            "private theorem test_case : usedHelper = 7 := rfl\n"
            "private lemma test_lemma : 1 + 1 = 2 := rfl\n"
        )
        for rel in ("CslibFrontierTests/Sample.lean", "CslibFrontierTests/KiCad/Sample.lean"):
            found = self.check(body, rel=rel)
            self.assertEqual([(f.kind, f.name) for f in found], [("private", "witness"), ("private", "alias")])
            self.assertIn("turn a witness into `example`", found[0].detail)

    def test_test_file_private_def_exemptions(self) -> None:
        body = (
            "private def unitCheck : Unit := ()\n"
            "private def unitWithBinders (n : Nat) : Unit := by exact ()\n"
            "private def punitCheck : PUnit := PUnit.unit\n"
            "private def rootUnitCheck : _root_.Unit := ()\n"
            "@[simp] private def attrDef : Nat := 1\n"
            "-- shake: keep\n"
            "private def keptAbove : Nat := 2\n"
            "private def keptInline : Nat := 3 -- shake: keep\n"
            "structure Bundled where\n"
            "  val : Nat\n"
            "/-- Concrete non-vacuity witness for `Bundled`. -/\n"
            "private def sampleBundled : Bundled where\n"
            "  val := 1\n"
            "open Nat in\n"
            "/-- Prefixed concrete witness for `Bundled`. -/\n"
            "private def prefixedWitness : Bundled where\n"
            "  val := 1\n"
            "set_option linter.unusedVariables false in\n"
            "/-- Prefixed witness with intervening line comment. -/\n"
            "-- ordinary comment between docstring and decl\n"
            "private noncomputable def prefixedWithNote : Bundled where\n"
            "  val := 1\n"
            "-- shake: keep\n"
            "/-- Kept via pragma directly above docstring. -/\n"
            "private def keptAboveDoc : Bundled := ⟨1⟩\n"
            "-- Non-exempt cases that MUST still be flagged:\n"
            "private abbrev unitAbbrev : Unit := ()\n"
            "private def envOfUnit : List Unit := [()]\n"
            "private def fnFromUnit : Unit → Nat := fun _ => 0\n"
            "private def undocWhere : Bundled where\n"
            "  val := 2\n"
            "open Nat in\n"
            "private def prefixedUndocWhere : Bundled where\n"
            "  val := 3\n"
            "/-- Documented parameterized helper is NOT a ground witness. -/\n"
            "private def paramWhere (k : Nat) : Bundled where\n"
            "  val := k\n"
            "def prevCmd : Nat := 0 -- shake: keep\n"
            "private def notKeptByPrevTrailing : Nat := 4\n"
            "-- shake: keep\n"
            "\n"
            "private def notKeptAcrossBlankLine : Nat := 5\n"
        )
        found = self.check(body, rel="CslibFrontierTests/Exemptions.lean")
        self.assertEqual(
            [f.name for f in found],
            [
                "unitAbbrev",
                "envOfUnit",
                "fnFromUnit",
                "undocWhere",
                "prefixedUndocWhere",
                "paramWhere",
                "notKeptByPrevTrailing",
                "notKeptAcrossBlankLine",
            ],
        )

    def test_live_test_files_unit_and_witness_have_no_false_positives(self) -> None:
        for rel in (
            "CslibFrontierTests/SpaceTactic.lean",
            "CslibFrontierTests/DataStructure/SplayTree/Geometry/MarkerBundles.lean",
        ):
            text = (cdc.ROOT / rel).read_text(encoding="utf-8")
            self.assertEqual(cdc.orphaned_private_decls(text, rel), [], msg=rel)

    def test_internal_bang_question_and_guillemet_ref_index_parity(self) -> None:
        body = (
            "private def foo : Nat := 1\n"
            "private def bar : Nat := 2\n"
            "private def baz : Nat := 3\n"
            "private def qux : Nat := 4\n"
            "private def «escaped space» : Nat := 5\n"
            "private def «plainEsc» : Nat := 6\n"
            "private def «dot.name» : Nat := 7\n"
            "private def deadNum : Nat := 8\n"
            "private def deadBang : Nat := 9\n"
            "def uses : Nat :=\n"
            "  !foo + other!bar + other?baz + a!qux!qux +\n"
            "  «escaped space» + plainEsc + «dot.name» +\n"
            "  0deadNum + deadBang!\n"
        )
        found = self.check(body)
        self.assertEqual([f.name for f in found], ["deadNum", "deadBang"])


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
            ("CslibFrontier.Tactic.SumMatch", "by sum_match_to_elim"),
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
                "CslibFrontier.Tactic.SumMatch",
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
            "import CslibFrontier.Tactic.SumMatch\n"
            "import CslibFrontier.Tactic.WramOmega\n"
            "import CslibFrontier.Tactic.GameHop\n"
            "import CslibFrontier.Tactic.FinIndex\n"
            "import CslibFrontier.Tactic.EncLen\n"
            "import CslibFrontier.Tactic.PolyTime\n"
            "import CslibFrontier.Tactic.PPT\n"
            "import CslibFrontier.Tactic.PositivityLemma\n\n"
            "-- by option_match_to_elim; sum_match_to_elim; wram_omega\n"
            "theorem t : True := trivial\n"
        )
        found = self.check(text)
        self.assertEqual(
            [(f.line, f.kind, f.name) for f in found],
            [
                (2, "import", "CslibFrontier.Tactic.OptionMatch"),
                (3, "import", "CslibFrontier.Tactic.SumMatch"),
                (4, "import", "CslibFrontier.Tactic.WramOmega"),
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

    def test_same_line_guillemet_multiline_and_comment_pragma_tactic_imports(self) -> None:
        # Same-line imports after `module` or another import, and guillemet-escaped prefixes,
        # must still be caught and must not self-satisfy `Tactic.Ring` / `OptionMatch`.
        cases = [
            (
                "module_same_line",
                "module import CslibFrontier.Tactic.OptionMatch\ntheorem t : True := trivial\n",
                [(1, "CslibFrontier.Tactic.OptionMatch")],
            ),
            (
                "two_imports_same_line",
                "module\nimport Init import Mathlib.Tactic.Ring\ntheorem t : True := trivial\n",
                [(2, "Mathlib.Tactic.Ring")],
            ),
            (
                "guillemet_cslib_tactic",
                "module\nimport «CslibFrontier».Tactic.OptionMatch\ntheorem t : True := trivial\n",
                [(2, "CslibFrontier.Tactic.OptionMatch")],
            ),
            (
                "guillemet_mathlib_tactic",
                "module\nimport «Mathlib».Tactic.Ring\ntheorem t : True := trivial\n",
                [(2, "Mathlib.Tactic.Ring")],
            ),
            (
                "fake_keep_all_in_string",
                'module\nimport Mathlib.Tactic.Ring\ndef msg := "-- shake: keep-all"\n',
                [(2, "Mathlib.Tactic.Ring")],
            ),
            (
                "fake_keep_all_in_docstring",
                "module\nimport Mathlib.Tactic.Ring\n/-! Mentioning `-- shake: keep-all`. -/\n"
                "theorem t : True := trivial\n",
                [(2, "Mathlib.Tactic.Ring")],
            ),
            (
                "fake_keep_in_block_comment_same_line",
                "module\nimport Mathlib.Tactic.Ring /- -- shake: keep -/\n"
                "theorem t : True := trivial\n",
                [(2, "Mathlib.Tactic.Ring")],
            ),
            (
                "guillemet_dash_dash_does_not_bypass_next_import",
                "module\nimport «foo--bar»\nimport Mathlib.Tactic.Ring\n"
                "theorem t : True := trivial\n",
                [(3, "Mathlib.Tactic.Ring")],
            ),
            (
                "same_line_shake_keep_does_not_bleed_left",
                "module\nimport Mathlib.Tactic.Ring import Init -- shake: keep\n"
                "theorem t : True := trivial\n",
                [(2, "Mathlib.Tactic.Ring")],
            ),
            (
                "guillemet_shake_keep_does_not_bleed_right",
                "module\nimport «foo-- shake: keep» import Mathlib.Tactic.Ring\n"
                "theorem t : True := trivial\n",
                [(2, "Mathlib.Tactic.Ring")],
            ),
        ]
        for label, text, expected in cases:
            with self.subTest(label=label):
                found = self.check(text)
                self.assertEqual([(f.line, f.name) for f in found], expected)

        # Valid pragmas: multiline import with `-- shake: keep` on the module line, duplicate
        # import with `-- shake: keep` on the second copy, trailing same-line `-- shake: keep`,
        # and multi-pragma `-- shake: keep-all`.
        clean_cases = [
            (
                "multiline_shake_keep",
                "module\nimport\n  Mathlib.Tactic.Ring -- shake: keep\n"
                "theorem t : True := trivial\n",
            ),
            (
                "same_line_shake_keep_last_import",
                "module\nimport Init import Mathlib.Tactic.Ring -- shake: keep\n"
                "theorem t : True := trivial\n",
            ),
            (
                "multi_pragma_keep_all",
                "module -- shake: keep-downstream, shake: keep-all\n"
                "import Mathlib.Tactic.Ring\ntheorem t : True := trivial\n",
            ),
        ]
        for label, text in clean_cases:
            with self.subTest(clean=label):
                self.assertEqual(self.check(text), [])
        # Duplicate tactic import where the second line carries `-- shake: keep`:
        # `unused_tactic_imports` stays silent (no `"import"`), while `duplicate_imports`
        # still flags the exact duplicate on line 3.
        dup_keep = (
            "module\nimport Mathlib.Tactic.Ring\n"
            "import Mathlib.Tactic.Ring -- shake: keep\n"
            "theorem t : True := trivial\n"
        )
        self.assertEqual(
            [(f.line, f.kind, f.name) for f in self.check(dup_keep)],
            [(3, "duplicate_import", "Mathlib.Tactic.Ring")],
        )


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

    def test_all_prefixed_module_comment_does_not_exempt_private_or_pure_import(self) -> None:
        leaf = "CslibFrontier/Leaf.lean"
        target = "CslibFrontier/DeadProofs.lean"
        for name in ("allFixture.lean", "all/Fixture.lean", "with.dot.lean"):
            self.write(name, "module\npublic theorem fixture : True := trivial\n")
        self.write(leaf, "module\npublic theorem leafProof : True := trivial\n")
        self.write(target, "module\nimport CslibFrontier.Leaf\n"
                   "private theorem orphanProof : True := trivial\n"
                   "public theorem publicProof : True := trivial\n")
        self.write("CslibFrontierTests/Consumer.lean",
                   "module\nimport allFixture\nimport all.Fixture\nimport «with.dot»\n"
                   "import all CslibFrontier.Leaf\n"
                   "-- import all CslibFrontier.DeadProofs\n"
                   "def «helper-name» : Nat := 0\n")
        self.assertEqual(cdc.find_import_all_targets(self.root, advisory=True),
                         {"CslibFrontier.Leaf"})
        self.assertEqual(
            [(f.kind, f.name) for f in cdc.scan_tree(
                self.root, [target], parallel=False, check_pure_imports=True,
            )],
            [("pure_import", "CslibFrontier.Leaf"), ("private", "orphanProof")],
        )

    def test_tracked_import_all_adjacent_to_quoted_module(self) -> None:
        self.write("CslibFrontier/Leaf.lean",
                   "module\npublic theorem leafProof : True := trivial\n")
        middle = "CslibFrontier/DeadProofs.lean"
        self.write(middle, "module\nimport CslibFrontier.Leaf\n"
                   "public theorem publicProof : True := trivial\n")
        self.write("CslibFrontierTests/Consumer.lean",
                   "module\nimport all«CslibFrontier».DeadProofs\n"
                   "public theorem fromLeaf : True := leafProof\n")
        subprocess.check_call(["git", "init", "-q"], cwd=self.root)
        subprocess.check_call(["git", "add", "."], cwd=self.root)
        self.assertEqual(cdc.find_import_all_targets(self.root, advisory=True),
                         {"CslibFrontier.DeadProofs"})
        self.assertEqual(cdc.scan_tree(self.root, [middle], check_pure_imports=True), [])

    def test_inconclusive_import_all_header_suppresses_advisory_only(self) -> None:
        self.write("CslibFrontier/Leaf.lean",
                   "module\npublic theorem leafProof : True := trivial\n")
        target = "CslibFrontier/DeadProofs.lean"
        self.write(target, "module\nimport CslibFrontier.Leaf\n"
                   "private theorem orphanProof : True := trivial\n"
                   "public theorem publicProof : True := trivial\n")
        self.write("Consumer.lean",
                   "module\nimport «unresolved/path--» import all CslibFrontier.DeadProofs\n")
        self.assertIsNone(cdc.find_import_all_targets(self.root, advisory=True))
        self.assertEqual(
            [(f.kind, f.name) for f in cdc.scan_tree(
                self.root, [target], parallel=False, check_pure_imports=True,
            )],
            [("private", "orphanProof")],
        )

    def test_empty_candidates_skips_scan(self) -> None:
        with mock.patch.object(cdc.ccf, "git", side_effect=AssertionError("should not scan")):
            self.assertEqual(cdc.find_import_all_targets(self.root, set()), set())

    def test_blocking_import_all_handles_whitespace_comments_guillemets_and_root_files(self) -> None:
        targets = [f"T{i}" for i in range(1, 10)]
        for name in targets:
            self.write(
                f"CslibFrontier/{name}.lean",
                HEADER + f"private theorem priv_{name} : True := trivial\n",
            )
        self.write(
            "CslibFrontier/StillDead.lean",
            HEADER + "private theorem still_dead : True := trivial\n",
        )
        self.write(
            "CslibFrontierTests/MultiSpace.lean",
            "module\nimport  all CslibFrontier.T1\nexample : True := trivial\n",
        )
        self.write(
            "CslibFrontierTests/Tab.lean",
            "module\nimport\tall CslibFrontier.T2\nexample : True := trivial\n",
        )
        self.write(
            "CslibFrontierTests/Multiline.lean",
            "module\nimport\n  all CslibFrontier.T3\nexample : True := trivial\n",
        )
        self.write(
            "CslibFrontierTests/CommentBetween.lean",
            "module\nimport /- c -/ all CslibFrontier.T4\nexample : True := trivial\n",
        )
        self.write(
            "CslibFrontierTests/LeadComment.lean",
            "/- c -/ import all CslibFrontier.T5\nexample : True := trivial\n",
        )
        self.write(
            "CslibFrontierTests/SameLineMod.lean",
            "module import all CslibFrontier.T6\nexample : True := trivial\n",
        )
        self.write(
            "CslibFrontierTests/SameLineImp.lean",
            "module\nimport Init import all CslibFrontier.T7\nexample : True := trivial\n",
        )
        self.write(
            "CslibFrontierTests/Guillemet.lean",
            "module\nimport all«CslibFrontier».T8\nexample : True := trivial\n",
        )
        self.write(
            "RootConsumer.lean",
            "import all CslibFrontier.T9\n",
        )
        # Unterminated string in body with commented-out `import all` must NOT exempt StillDead.
        self.write(
            "CslibFrontierTests/BrokenComment.lean",
            'module\n-- import all CslibFrontier.StillDead\ndef bad := "unterminated\n',
        )
        # AmbiguousHeader fallback must still catch `private import all` and prime-named modules.
        self.assertEqual(
            cdc._extract_import_all_targets(
                "module\nimport «bad/mod»\nprivate import all CslibFrontier.M\n"
                "import all CslibFrontier.M'\n"
            ),
            {"CslibFrontier.M", "CslibFrontier.M'"},
        )
        rels = [f"CslibFrontier/{name}.lean" for name in targets] + ["CslibFrontier/StillDead.lean"]
        # Non-git scan path.
        found_nogit = cdc.scan_tree(self.root, rels, parallel=False)
        self.assertEqual(
            [(f.path, f.name) for f in found_nogit],
            [("CslibFrontier/StillDead.lean", "still_dead")],
        )
        # Git-grep scan path.
        env = {**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
        subprocess.check_call(["git", "init", "-q"], cwd=self.root, env=env)
        subprocess.check_call(["git", "config", "user.name", "Fixture"], cwd=self.root, env=env)
        subprocess.check_call(["git", "config", "user.email", "f@example.invalid"], cwd=self.root, env=env)
        subprocess.check_call(["git", "add", "."], cwd=self.root, env=env)
        subprocess.check_call(["git", "commit", "-qm", "init"], cwd=self.root, env=env)
        found_git = cdc.scan_tree(self.root, rels, parallel=False)
        self.assertEqual(
            [(f.path, f.name) for f in found_git],
            [("CslibFrontier/StillDead.lean", "still_dead")],
        )

    def test_linear_time_on_adversarial_payloads(self) -> None:
        payloads = [
            "module\nprivate theorem x : True := by\n" + ("  x\n" * 1500),
            "open " * 1000,
            "open (" + ("open " * 1000),
            "open " + ("(" * 1000) + ("open " * 500) + (")" * 1000),
            "open Nat in\n" * 1000 + "private theorem f : True := trivial\n",
            "open scoped " * 1000,
        ]
        for payload in payloads:
            t0 = time.monotonic()
            cdc.scan_text(payload, "CslibFrontier/Adv.lean", check_private=True, check_imports=True)
            cdc._extract_open_tokens(payload)
            cdc.ext_command_starts(payload)
            cdc._has_open_scoped_violation(payload)
            self.assertLess(time.monotonic() - t0, 0.25)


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
        self.assertIn(
            "2 orphaned private declaration(s), 1 unused tactic import(s).",
            out_rep,
        )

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

    def test_removing_base_import_all_exposes_newly_dead_private_and_pure_imports(self) -> None:
        self.write(
            "CslibFrontier/PureLeaf.lean",
            "module\npublic section\ntheorem pure_lem : True := trivial\n",
        )
        self.write(
            "CslibFrontier/WasAllTarget.lean",
            "module\n"
            "import CslibFrontier.PureLeaf\n"
            "import Mathlib.Tactic.Ring\n\n"
            "private theorem exposed_at_base : True := trivial\n"
            "public theorem pub_t : True := trivial\n",
        )
        self.write(
            "CslibFrontierTests/AllConsumer.lean",
            "module\nimport all CslibFrontier.WasAllTarget\nexample : True := trivial\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "add import-all target")
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

        # While `AllConsumer.lean` keeps `import all`, modifying `WasAllTarget.lean` stays exempt
        # for `private` and `pure_import`, while a newly added unused tactic import still fails.
        self.write(
            "CslibFrontier/WasAllTarget.lean",
            "module\n-- touch\n"
            "import CslibFrontier.PureLeaf\n"
            "import Mathlib.Tactic.Ring\n\n"
            "private theorem exposed_at_base : True := trivial\n"
            "public theorem pub_t : True := trivial\n",
        )
        code_kept, out_kept, err_kept = self.run_main("--base", "origin/main")
        self.assertEqual((code_kept, err_kept), (0, ""))
        self.assertIn("Mathlib.Tactic.Ring", out_kept)

        # Now remove `import all` from `AllConsumer.lean`: `exposed_at_base` and `PureLeaf` were
        # NOT dead at base (exempted by `import all`), so they must now report as NEW findings,
        # whereas `Mathlib.Tactic.Ring` (never exempted by `import all`) stays pre-existing.
        self.write(
            "CslibFrontierTests/AllConsumer.lean",
            "module\nimport CslibFrontier.WasAllTarget\nexample : True := trivial\n",
        )
        code_blk, out_blk, err_blk = self.run_main("--base", "origin/main")
        self.assertEqual(code_blk, 1)
        self.assertIn("exposed_at_base", err_blk)
        self.assertNotIn("Mathlib.Tactic.Ring", err_blk)
        self.assertIn("Mathlib.Tactic.Ring", out_blk)

        code_pure, out_pure, err_pure = self.run_main("--pure-imports", "--base", "origin/main")
        self.assertEqual((code_pure, err_pure), (0, ""))
        self.assertIn("advisory: CslibFrontier/WasAllTarget.lean:3:", out_pure)
        self.assertIn("CslibFrontier.PureLeaf", out_pure)


class UnusedPureLemmaImportTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name)

    def write(self, rel: str, text: str) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def scan(self, *rels: str) -> list[cdc.Finding]:
        return cdc.scan_tree(self.root, list(rels), parallel=False, check_pure_imports=True)

    def test_flags_unused_pure_lemma_import_and_ignores_comments_and_substrings(self) -> None:
        self.write(
            "CslibFrontier/Base.lean",
            "module\npublic section\nnamespace Demo\ndef baseVal : Nat := 1\nend Demo\n",
        )
        self.write(
            "CslibFrontier/Leaf.lean",
            "module\npublic import CslibFrontier.Base\n"
            "import Mathlib.Data.Nat.Basic\n"  # private import: must not require coverage
            "public section\nnamespace Demo\n"
            "open scoped Nat\nvariable {n : Nat}\n"
            "private theorem helper : True := trivial\n"
            "open Classical in\n"
            "theorem leaf_thm : True := helper\n"
            "protected lemma Box.sub_lem.{u} (α : Type u) (x : α) : x = x := rfl\n"
            "end Demo\n",
        )
        self.write(
            "CslibFrontier/Client.lean",
            "module\n"
            "public import CslibFrontier.Base\n"
            "import CslibFrontier.Leaf\n\n"
            "-- leaf_thm and sub_lem in comment\n"
            "/- nested /- leaf_thm -/ -/\n"
            "/-- docstring `leaf_thm` `sub_lem` -/\n"
            "open Demo\n"
            "theorem leaf_thm_extra : True := trivial\n"
            "theorem my_leaf_thm : True := trivial\n"
            "theorem leaf_thm' : True := trivial\n"
            "def leaf_thm! : Nat := 0\n"
            "def leaf_thm? : Nat := 0\n",
        )
        found = self.scan("CslibFrontier/Client.lean")
        self.assertEqual(
            [(f.line, f.kind, f.name) for f in found],
            [(3, "pure_import", "CslibFrontier.Leaf")],
        )
        self.assertIn("-- shake: keep", found[0].detail)

    def test_used_pure_lemma_import_forms_not_flagged(self) -> None:
        self.write(
            "CslibFrontier/Leaf.lean",
            "module\npublic section\nnamespace Demo\n"
            "theorem Box.use_me : True := trivial\n"
            "end Demo\n",
        )
        snippets = [
            ("unqualified", "theorem t : True := use_me\n"),
            ("qualified", "theorem t : True := Demo.Box.use_me\n"),
            ("dot_notation", "theorem t (b : Nat) : True := b.use_me\n"),
            ("guillemet", "theorem t : True := «use_me»\n"),
            ("interpolation", 'def s : String := s!"val={use_me}"\n'),
            ("prefix_bang", "def b : Bool := !use_me\n"),
            ("prefix_qmark", "def q : Nat := ?use_me\n"),
            ("module_name_ref", "def m := `CslibFrontier.Leaf\n"),
        ]
        for label, body in snippets:
            with self.subTest(label=label):
                rel = f"CslibFrontier/Use_{label}.lean"
                self.write(rel, f"module\nimport CslibFrontier.Leaf\n\n{body}")
                self.assertEqual(self.scan(rel), [])

    def test_rejects_non_pure_or_attributed_target_modules(self) -> None:
        cases = [
            ("simp_attr", "module\npublic section\n@[simp] theorem f : True := trivial\n"),
            ("fun_prop_attr", "module\npublic section\n@[fun_prop] theorem f : True := trivial\n"),
            ("expose_section", "module\n@[expose] public section\ntheorem f : True := trivial\n"),
            ("local_attr", "module\npublic section\n@[local simp] private theorem h : True := trivial\ntheorem f : True := h\n"),
            ("open_in_attr", "module\npublic section\nopen Nat in\n@[simp] theorem f : True := trivial\n"),
            ("attribute_cmd", "module\npublic section\ntheorem f : True := trivial\nattribute [simp] f\n"),
            ("attribute_in", "module\npublic section\nattribute [local simp] Nat.add_zero in\ntheorem f : True := trivial\n"),
            ("instance", "module\npublic section\ninstance : Inhabited Unit := ⟨()⟩\ntheorem f : True := trivial\n"),
            ("def", "module\npublic section\ndef x : Nat := 1\ntheorem f : True := trivial\n"),
            ("private_def", "module\npublic section\nprivate def x : Nat := 1\ntheorem f : True := trivial\n"),
            ("abbrev", "module\npublic section\nabbrev X := Nat\ntheorem f : True := trivial\n"),
            ("structure", "module\npublic section\nstructure S where\n  a : Nat\ntheorem f : True := trivial\n"),
            ("inductive", "module\npublic section\ninductive I | a\ntheorem f : True := trivial\n"),
            ("class", "module\npublic section\nclass C (α : Type) where\n  x : α\ntheorem f : True := trivial\n"),
            ("notation", 'module\npublic section\nnotation "★" => 1\ntheorem f : True := trivial\n'),
            ("export", "module\npublic section\nexport Nat (add_zero)\ntheorem f : True := trivial\n"),
            ("alias", "module\npublic section\ntheorem f : True := trivial\nalias g := f\n"),
            ("macro", 'module\npublic section\nmacro "my_m" : tactic => `(tactic| trivial)\ntheorem f : True := trivial\n'),
            ("syntax", 'module\npublic section\nsyntax "my_s" : command\ntheorem f : True := trivial\n'),
            ("universe", "module\npublic section\nuniverse u\ntheorem f (α : Type u) (x : α) : x = x := rfl\n"),
            ("mutual", "module\npublic section\nmutual\ntheorem f : True := trivial\nend\n"),
            ("where_clause", "module\npublic section\ntheorem f : True := aux\n  where aux : True := trivial\n"),
            ("deriving", "module\npublic section\ntheorem f : True := trivial\nderiving instance Repr for Nat\n"),
            ("register_simp_attr", "module\npublic section\nregister_simp_attr my_simps\ntheorem f : True := trivial\n"),
            ("enc_structure", "module\npublic section\nenc_structure encS : S where\ntheorem f : True := trivial\n"),
            ("hash_cmd", "module\npublic section\n#eval 1\ntheorem f : True := trivial\n"),
            ("unknown_col0", "module\npublic section\ntheorem f : True := trivial\n♦ custom\n"),
            ("indented_instance", "module\npublic section\ntheorem f : True := trivial\n  instance : Inhabited Unit := ⟨()⟩\n"),
            ("inline_instance", "module\npublic section\ntheorem f : True := trivial instance : Inhabited Unit := ⟨()⟩\n"),
            ("indented_alias", "module\npublic section\ntheorem f : True := trivial\n  alias g := f\n"),
            ("inline_infixl", 'module\npublic section\ntheorem f : True := trivial infixl:65 " ⊕⊕ " => Nat.add\n'),
            ("inline_infixr", 'module\npublic section\ntheorem f : True := trivial infixr:65 " ⊕⊕ " => Nat.add\n'),
            ("inline_infix", 'module\npublic section\ntheorem f : True := trivial infix:65 " ⊕⊕ " => Nat.add\n'),
            ("inline_prefix", 'module\npublic section\ntheorem f : True := trivial prefix:100 " §§ " => Nat.succ\n'),
            ("inline_postfix", 'module\npublic section\ntheorem f : True := trivial postfix:100 " §§ " => Nat.succ\n'),
            ("inline_notation", 'module\npublic section\ntheorem f : True := trivial notation "★★" => 1\n'),
            ("inline_notation3", 'module\npublic section\ntheorem f : True := trivial notation3 "★★" => 1\n'),
            ("inline_local_notation", 'module\npublic section\ntheorem f : True := trivial local_notation "★★" => 1\n'),
            ("indented_open_in_infixl", 'module\npublic section\ntheorem f : True := trivial\n  open Nat in infixl:65 " ⊕⊕ " => Nat.add\n'),
            ("inline_alias", "module\npublic section\ntheorem f : True := trivial alias g := f\n"),
            ("inline_mk_iff", "module\npublic section\ntheorem f : True := trivial mk_iff_of_inductive_prop True true_iff\n"),
            ("inline_gen_inj", "module\npublic section\ntheorem f : True := trivial gen_injective_theorems Nat\n"),
            ("inline_to_add_trans", "module\npublic section\ntheorem f : True := trivial insert_to_additive_translation f f\n"),
            ("inline_derive_enc", "module\npublic section\ntheorem f : True := trivial derive_encoding encFoo : Nat\n"),
            ("inline_create_lts", "module\npublic section\ntheorem f : True := trivial create_lts lts Foo\n"),
            ("inline_simproc_decl", "module\npublic section\ntheorem f : True := trivial simproc_decl mySp (_ + _) := fun _ => pure .continue\n"),
            ("inline_deprecated_mod", 'module\npublic section\ntheorem f : True := trivial deprecated_module "old"\n'),
            ("inline_hash_eval", "module\npublic section\ntheorem f : True := trivial #eval 1\n"),
            ("inline_public_mod", "module\npublic section\ntheorem f : True := trivial public custom_cmd\n"),
            ("open_tail_infixl", 'module\npublic section\nopen Nat infixl:65 " ⊕⊕ " => Nat.add\ntheorem f : True := trivial\n'),
            ("var_tail_eval", "module\npublic section\nvariable (x : Nat) #eval 1\ntheorem f : True := trivial\n"),
            ("interp_hides_simp", 'module\npublic section\ntheorem f : s!"{"--"}" = "--" := rfl @[simp] theorem hidden_simp : 1 + 1 = 2 := rfl\n'),
            ("interp_space_hides_simp", 'module\npublic section\ntheorem f : s! "{"--"}" = "--" := rfl @[simp] theorem hidden_simp : 1 + 1 = 2 := rfl\n'),
            ("indented_section_thm", "module\npublic section\nsection\n  theorem hidden : True := trivial\nend\ntheorem f : True := trivial\n"),
            ("pub_meta_import", "module\npublic meta import Lean\npublic section\ntheorem f : True := trivial\n"),
            ("pub_import_all", "module\npublic import all CslibFrontier.Init\npublic section\ntheorem f : True := trivial\n"),
            ("non_module", "public import CslibFrontier.Init\ntheorem f : True := trivial\n"),
            ("prelude", "prelude\nmodule\npublic section\ntheorem f : True := trivial\n"),
            ("only_private", "module\npublic section\nprivate theorem h : True := trivial\n"),
            ("before_pub_section", "module\ntheorem hidden : True := trivial\n"),
            ("guillemet_thm", "module\npublic section\ntheorem «weird name» : True := trivial\n"),
            ("unbalanced_paren", "module\npublic section\ntheorem f : True := (\n"),
            ("scope_mismatch", "module\npublic section\nnamespace A\ntheorem f : True := trivial\nend B\n"),
            ("scoped_not_open", 'module\npublic section\nscoped notation "z" => 0\ntheorem f : True := trivial\n'),
        ]
        for label, mod_text in cases:
            with self.subTest(label=label):
                self.assertIsNone(cdc.classify_pure_lemma_module(mod_text))
                mod_name = f"CslibFrontier.Bad_{label}"
                self.write(f"CslibFrontier/Bad_{label}.lean", mod_text)
                client_rel = f"CslibFrontier/Cli_{label}.lean"
                self.write(client_rel, f"module\nimport {mod_name}\n\ntheorem t : True := trivial\n")
                self.assertEqual(self.scan(client_rel), [])

    def test_transitive_public_import_coverage_and_cycles(self) -> None:
        self.write(
            "CslibFrontier/Deep.lean",
            "module\n"
            "/- outer /- inner1 /- inner2\nstill comment -/ -/ -/\n"
            "public import Mathlib.Foo\n"
            "public section\ndef deep : Nat := 1\n",
        )
        self.write(
            "CslibFrontier/Mid.lean",
            "module\npublic import CslibFrontier.Deep\npublic section\ndef mid : Nat := 1\n",
        )
        self.write(
            "CslibFrontier/Leaf.lean",
            "module\npublic import Mathlib.Foo\npublic section\ntheorem leaf_f : True := trivial\n",
        )
        # Uncovered Mathlib.Foo -> NOT flagged.
        self.write(
            "CslibFrontier/Uncovered.lean",
            "module\nimport CslibFrontier.Leaf\n\ntheorem t : True := trivial\n",
        )
        self.assertEqual(self.scan("CslibFrontier/Uncovered.lean"), [])

        # `meta import` must NOT cover a non-meta `public import`.
        self.write(
            "CslibFrontier/MetaOnly.lean",
            "module\nmeta import Mathlib.Foo\nimport CslibFrontier.Leaf\n\ntheorem t : True := trivial\n",
        )
        self.assertEqual(self.scan("CslibFrontier/MetaOnly.lean"), [])

        # Covered transitively via `Mid -> Deep -> Mathlib.Foo` -> IS flagged.
        self.write(
            "CslibFrontier/Covered.lean",
            "module\nimport CslibFrontier.Mid\nimport CslibFrontier.Leaf\n\ntheorem t : True := trivial\n",
        )
        found = self.scan("CslibFrontier/Covered.lean")
        self.assertEqual([(f.line, f.name) for f in found], [(3, "CslibFrontier.Leaf")])

        # Cyclic public imports terminate cleanly without infinite recursion.
        self.write("CslibFrontier/CycA.lean", "module\npublic import CslibFrontier.CycB\npublic section\ndef a : Nat := 0\n")
        self.write("CslibFrontier/CycB.lean", "module\npublic import CslibFrontier.CycA\npublic section\ndef b : Nat := 0\n")
        idx = cdc.ModuleIndex(self.root)
        self.assertEqual(idx.pub_closure("CslibFrontier.CycA"), frozenset({"CslibFrontier.CycA", "CslibFrontier.CycB"}))

    def test_skips_public_meta_all_keep_hub_non_module_import_all_and_search_tactics(self) -> None:
        self.write(
            "CslibFrontier/Leaf.lean",
            "module\npublic section\ntheorem leaf_f : True := trivial\n",
        )
        # `unused_pure_lemma_imports` skips `public import` (no `pure_import` finding), while
        # `public_pure_lemma_imports` reports it separately as `public_pure_import`.
        pub_rel = "CslibFrontier/Skip_public_import.lean"
        pub_text = "module\npublic import CslibFrontier.Leaf\n\ntheorem t : True := trivial\n"
        self.write(pub_rel, pub_text)
        idx = cdc.ModuleIndex(self.root)
        self.assertEqual(cdc.unused_pure_lemma_imports(pub_text, pub_rel, idx), [])
        self.assertEqual(
            [(f.kind, f.name) for f in self.scan(pub_rel)],
            [("public_pure_import", "CslibFrontier.Leaf")],
        )

        clean_cases = [
            ("public_meta", "module\npublic meta import CslibFrontier.Leaf\n\ntheorem t : True := trivial\n"),
            ("meta_import", "module\nmeta import CslibFrontier.Leaf\n\ntheorem t : True := trivial\n"),
            ("import_all", "module\nimport all CslibFrontier.Leaf\n\ntheorem t : True := trivial\n"),
            ("shake_keep", "module\nimport CslibFrontier.Leaf -- shake: keep\n\ntheorem t : True := trivial\n"),
            ("shake_keep_all", "module -- shake: keep-all\nimport CslibFrontier.Leaf\n\ntheorem t : True := trivial\n"),
            ("hub_file", "module\nimport CslibFrontier.Leaf\nimport CslibFrontier.Init\n"),
            ("non_module_importer", "import CslibFrontier.Leaf\n\nexample : True := trivial\n"),
            ("exact_q", "module\nimport CslibFrontier.Leaf\n\ntheorem t : True := by exact?\n"),
            ("apply_q", "module\nimport CslibFrontier.Leaf\n\ntheorem t : True := by apply?\n"),
            ("try_q", "module\nimport CslibFrontier.Leaf\n\ntheorem t : True := by try?\n"),
            ("hint_tac", "module\nimport CslibFrontier.Leaf\n\ntheorem t : True := by hint\n"),
            ("rw_qq", "module\nimport CslibFrontier.Leaf\n\n#rw?? 1 + 0\n"),
            ("have_q", "module\nimport CslibFrontier.Leaf\n\ntheorem t : True := by have?\n"),
            ("library_search", "module\nimport CslibFrontier.Leaf\n\ntheorem t : True := by library_search\n"),
            ("loogle", "module\nimport CslibFrontier.Leaf\n\n#loogle Nat.add\n"),
            ("leansearch", "module\nimport CslibFrontier.Leaf\n\n#leansearch \"add\"\n"),
            ("set_lib_sugg", "module\nimport CslibFrontier.Leaf\n\nset_library_suggestions none\ntheorem t : True := trivial\n"),
            ("grind_suggestions", "module\nimport CslibFrontier.Leaf\n\ntheorem t : True := by grind -ring +suggestions\n"),
            ("hash_find", "module\nimport CslibFrontier.Leaf\n\n#find True\n"),
            ("lean_get_env", "module\nimport CslibFrontier.Leaf\n\nrun_cmd do let env ← Lean.getEnv; pure ()\n"),
            ("env_constants", "module\nimport CslibFrontier.Leaf\n\ndef check (env : Unit) := env.constants\n"),
            ("env_contains", "module\nimport CslibFrontier.Leaf\n\ndef check (env : Unit) := env.contains `a\n"),
            ("env_find", "module\nimport CslibFrontier.Leaf\n\ndef check (env : Unit) := env.find? `a\n"),
            ("get_const_info", "module\nimport CslibFrontier.Leaf\n\ndef check := getConstInfo `a\n"),
            ("assert_not_exists", "module\nimport CslibFrontier.Leaf\n\nassert_not_exists Nat.foo\n"),
            ("assert_not_imported", "module\nimport CslibFrontier.Leaf\n\nassert_not_imported Mathlib.Foo\n"),
            ("assert_no_sorry", "module\nimport CslibFrontier.Leaf\n\nassert_no_sorry True.intro\n"),
            ("to_additive", "module\nimport CslibFrontier.Leaf\n\n@[to_additive] theorem t : True := trivial\n"),
            ("to_additive_list", "module\nimport CslibFrontier.Leaf\n\n@[simp, to_additive t_add] theorem t : True := trivial\n"),
            ("to_dual", "module\nimport CslibFrontier.Leaf\n\n@[to_dual] theorem t : True := trivial\n"),
            ("insert_to_additive", "module\nimport CslibFrontier.Leaf\n\ninsert_to_additive_translation a b\n"),
        ]
        for label, text in clean_cases:
            with self.subTest(label=label):
                rel = f"CslibFrontier/Skip_{label}.lean"
                self.write(rel, text)
                self.assertEqual(self.scan(rel), [])

        # Duplicate pure import where the second line carries `-- shake: keep`:
        # `unused_pure_lemma_imports` skips it (no `pure_import`), while `duplicate_imports`
        # still flags the exact duplicate on line 3.
        dup_keep_rel = "CslibFrontier/Skip_shake_keep_dup.lean"
        self.write(
            dup_keep_rel,
            "module\nimport CslibFrontier.Leaf\nimport CslibFrontier.Leaf -- shake: keep\n\n"
            "theorem t : True := trivial\n",
        )
        self.assertEqual(
            [(f.line, f.kind, f.name) for f in self.scan(dup_keep_rel)],
            [(3, "duplicate_import", "CslibFrontier.Leaf")],
        )

        # Importer itself imported via `import all` exposes its private imports -> exempted.
        self.write(
            "CslibFrontier/Reexposed.lean",
            "module\nimport CslibFrontier.Leaf\n\ntheorem t : True := trivial\n",
        )
        self.write(
            "CslibFrontierTests/AllConsumer.lean",
            "module\nimport all CslibFrontier.Reexposed\nexample : True := trivial\n",
        )
        self.assertEqual(self.scan("CslibFrontier/Reexposed.lean"), [])

        # Module test file NOT imported via `import all` IS checked.
        self.write(
            "CslibFrontierTests/DeadTest.lean",
            "module\nimport CslibFrontier.Leaf\n\nexample : True := trivial\n",
        )
        self.assertEqual(
            [(f.kind, f.name) for f in self.scan("CslibFrontierTests/DeadTest.lean")],
            [("pure_import", "CslibFrontier.Leaf")],
        )

    def test_namespace_safety_unique_private_multiline_and_shared(self) -> None:
        self.write(
            "CslibFrontier/OnlyNs.lean",
            "module\npublic section\n"
            "namespace Outer.OnlyInM\ntheorem leaf_f : True := trivial\nend Outer.OnlyInM\n"
            "private theorem PrivOnly.helper : True := trivial\n",
        )
        for label, body in [
            ("open_direct", "open Outer.OnlyInM\ntheorem t : True := trivial\n"),
            ("open_scoped", "open scoped OnlyInM\ntheorem t : True := trivial\n"),
            ("open_parent", "open Outer\ntheorem t : True := trivial\n"),
            ("open_multiline", "open Nat\n  OnlyInM\ntheorem t : True := trivial\n"),
            ("open_in_prefix", "open OnlyInM in\ntheorem t : True := trivial\n"),
            ("open_priv_ns", "open PrivOnly\ntheorem t : True := trivial\n"),
        ]:
            with self.subTest(label=label):
                rel = f"CslibFrontier/Ns_{label}.lean"
                self.write(rel, f"module\nimport CslibFrontier.OnlyNs\n\n{body}")
                self.assertEqual(self.scan(rel), [])

        # Another kept import registering ONLY a private theorem does not guarantee public_namespaces.
        self.write(
            "CslibFrontier/PrivProvider.lean",
            "module\nnamespace Outer.OnlyInM\ntheorem hidden : True := trivial\nend Outer.OnlyInM\n",
        )
        self.write(
            "CslibFrontier/WithPrivProv.lean",
            "module\nimport CslibFrontier.PrivProvider\nimport CslibFrontier.OnlyNs\n"
            "open Outer.OnlyInM\ntheorem t : True := trivial\n",
        )
        self.assertEqual(self.scan("CslibFrontier/WithPrivProv.lean"), [])

        # A kept import with a real public declaration in `Outer.OnlyInM` covers the namespace.
        self.write(
            "CslibFrontier/PubProvider.lean",
            "module\npublic section\nnamespace Outer.OnlyInM\ndef shared : Nat := 1\nend Outer.OnlyInM\n",
        )
        self.write(
            "CslibFrontier/WithPubProv.lean",
            "module\nimport CslibFrontier.PubProvider\nimport CslibFrontier.OnlyNs\n"
            "open Outer.OnlyInM\ntheorem t : True := trivial\n",
        )
        self.assertEqual(
            [f.name for f in self.scan("CslibFrontier/WithPubProv.lean")],
            ["CslibFrontier.OnlyNs"],
        )

    def test_diamond_chain_duplicate_and_flagged_tactic_coverage(self) -> None:
        self.write(
            "CslibFrontier/M1.lean",
            "module\npublic import Mathlib.Shared\npublic section\ntheorem m1_f : True := trivial\n",
        )
        self.write(
            "CslibFrontier/M2.lean",
            "module\npublic import Mathlib.Shared\npublic section\ntheorem m2_f : True := trivial\n",
        )
        self.write(
            "CslibFrontier/M2Extra.lean",
            "module\npublic import Mathlib.Shared\npublic import Mathlib.Extra\n"
            "public section\ntheorem m2e_f : True := trivial\n",
        )
        self.write(
            "CslibFrontier/ChainTop.lean",
            "module\npublic import CslibFrontier.M1\npublic section\ntheorem top_f : True := trivial\n",
        )
        # Symmetric diamond without Mathlib.Shared -> neither flagged in either order.
        for label, order in [("12", ("M1", "M2")), ("21", ("M2", "M1"))]:
            rel = f"CslibFrontier/Sym_{label}.lean"
            self.write(
                rel,
                f"module\nimport CslibFrontier.{order[0]}\nimport CslibFrontier.{order[1]}\n\n"
                "theorem t : True := trivial\n",
            )
            self.assertEqual(self.scan(rel), [])

        # Asymmetric diamond: M2Extra cannot be dropped (Mathlib.Extra uncovered), so M1 IS flagged
        # deterministically regardless of import order.
        for label, order in [("1e", ("M1", "M2Extra")), ("e1", ("M2Extra", "M1"))]:
            rel = f"CslibFrontier/Asym_{label}.lean"
            self.write(
                rel,
                f"module\nimport CslibFrontier.{order[0]}\nimport CslibFrontier.{order[1]}\n\n"
                "theorem t : True := trivial\n",
            )
            self.assertEqual([f.name for f in self.scan(rel)], ["CslibFrontier.M1"])

        # Both M1 and M2 covered by kept Mathlib.Shared -> both flagged.
        self.write(
            "CslibFrontier/BothCovered.lean",
            "module\nimport Mathlib.Shared\nimport CslibFrontier.M1\nimport CslibFrontier.M2\n\n"
            "theorem t : True := trivial\n",
        )
        self.assertEqual(
            [f.name for f in self.scan("CslibFrontier/BothCovered.lean")],
            ["CslibFrontier.M1", "CslibFrontier.M2"],
        )

        # Chain: when M1 is used, ChainTop is flagged; when neither used and Shared absent, neither.
        self.write(
            "CslibFrontier/ChainUsed.lean",
            "module\nimport CslibFrontier.ChainTop\nimport CslibFrontier.M1\n\n"
            "theorem t : True := m1_f\n",
        )
        self.assertEqual(
            [f.name for f in self.scan("CslibFrontier/ChainUsed.lean")],
            ["CslibFrontier.ChainTop"],
        )
        self.write(
            "CslibFrontier/ChainUnused.lean",
            "module\nimport CslibFrontier.ChainTop\nimport CslibFrontier.M1\n\n"
            "theorem t : True := trivial\n",
        )
        self.assertEqual(self.scan("CslibFrontier/ChainUnused.lean"), [])

        # Duplicate plain import: `pure_import` reported once (line 3), plus exact
        # `duplicate_import` reported on line 4.
        self.write(
            "CslibFrontier/Dup.lean",
            "module\nimport Mathlib.Shared\nimport CslibFrontier.M1\nimport CslibFrontier.M1\n\n"
            "theorem t : True := trivial\n",
        )
        self.assertEqual(
            [(f.line, f.kind, f.name) for f in self.scan("CslibFrontier/Dup.lean")],
            [(3, "pure_import", "CslibFrontier.M1"), (4, "duplicate_import", "CslibFrontier.M1")],
        )

        # Flagged unused tactic import does not count toward covering a pure-lemma import.
        self.write(
            "CslibFrontier/NeedsRing.lean",
            "module\npublic import Mathlib.Tactic.Ring\npublic section\ntheorem nr : True := trivial\n",
        )
        self.write(
            "CslibFrontier/WithDeadRing.lean",
            "module\nimport Mathlib.Tactic.Ring\nimport CslibFrontier.NeedsRing\n\n"
            "theorem t : True := trivial\n",
        )
        self.assertEqual(
            [(f.kind, f.name) for f in self.scan("CslibFrontier/WithDeadRing.lean")],
            [("import", "Mathlib.Tactic.Ring")],
        )

    def test_base_ratchet_and_changed_target_module_handling(self) -> None:
        env = {**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}

        def git(*args: str) -> str:
            return subprocess.check_output(["git", *args], cwd=self.root, env=env, text=True)

        def run_main(*argv: str) -> tuple[int, str, str]:
            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                code = cdc.main(list(argv), root=self.root)
            return code, out.getvalue(), err.getvalue()

        git("init", "-q")
        git("config", "user.name", "Fixture")
        git("config", "user.email", "fixture@example.invalid")
        self.write(
            "CslibFrontier/OldLeaf.lean",
            "module\npublic section\ntheorem old_f : True := trivial\n",
        )
        self.write(
            "CslibFrontier/RenamedLeaf.lean",
            "module\npublic section\ntheorem before_rename : True := trivial\n",
        )
        self.write(
            "CslibFrontier/Consumer.lean",
            "module\nimport CslibFrontier.OldLeaf\nimport CslibFrontier.RenamedLeaf\n\n"
            "theorem t : True := before_rename\n",
        )
        git("add", ".")
        git("commit", "-qm", "base")
        git("update-ref", "refs/remotes/origin/main", "HEAD")

        # Pre-existing dead `OldLeaf` is non-blocking and reported as a note under `--pure-imports`.
        self.write(
            "CslibFrontier/Consumer.lean",
            "module\n-- shift\nimport CslibFrontier.OldLeaf\nimport CslibFrontier.RenamedLeaf\n\n"
            "theorem t : True := before_rename\n",
        )
        code, out, err = run_main("--pure-imports", "--base", "origin/main")
        self.assertEqual((code, err), (0, ""))
        self.assertIn("CslibFrontier.OldLeaf", out)
        self.assertIn("No newly unused pure-lemma imports found", out)

        # Rename `before_rename -> after_rename` in target AND drop its use in Consumer:
        # base index reads `RenamedLeaf` at base commit, so `RenamedLeaf` is caught as NEW.
        self.write(
            "CslibFrontier/RenamedLeaf.lean",
            "module\npublic section\ntheorem after_rename : True := trivial\n",
        )
        self.write(
            "CslibFrontier/NewLeaf.lean",
            "module\npublic section\ntheorem fresh_f : True := trivial\n",
        )
        self.write(
            "CslibFrontier/Consumer.lean",
            "module\nimport CslibFrontier.OldLeaf\nimport CslibFrontier.RenamedLeaf\n"
            "import CslibFrontier.NewLeaf\n\ntheorem t : True := trivial\n",
        )
        # Default blocking `--base`, `--all`, and `--report` must NOT emit `pure_import` errors.
        blk_code, blk_out, blk_err = run_main("--base", "origin/main")
        self.assertEqual((blk_code, blk_err), (0, ""))
        self.assertNotIn("RenamedLeaf", blk_out)
        self.assertNotIn("NewLeaf", blk_out)
        all_code, all_out, _ = run_main("--all")
        self.assertEqual(all_code, 0)
        self.assertNotIn("NewLeaf", all_out)

        # Standalone `--pure-imports --base` is strictly advisory (exit 0, no stderr).
        code2, out2, err2 = run_main("--pure-imports", "--base", "origin/main")
        self.assertEqual((code2, err2), (0, ""))
        self.assertIn("advisory: CslibFrontier/Consumer.lean:3:", out2)
        self.assertIn("CslibFrontier.RenamedLeaf", out2)
        self.assertIn("CslibFrontier.NewLeaf", out2)
        self.assertIn("Note: 1 pre-existing unused pure-lemma import(s)", out2)
        self.assertIn("CslibFrontier.OldLeaf", out2)

        # `--github --limit 1` emits capped `::warning` annotations and writes `$GITHUB_STEP_SUMMARY`.
        summary_file = self.root / "step-summary.md"
        with mock.patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": str(summary_file)}):
            gh_code, gh_out, gh_err = run_main(
                "--pure-imports", "--base", "origin/main", "--github", "--limit", "1"
            )
        self.assertEqual((gh_code, gh_err), (0, ""))
        self.assertEqual(
            sum(1 for ln in gh_out.splitlines() if ln.startswith("::warning ")), 1
        )
        self.assertIn("title=Unused pure-lemma import (advisory)::", gh_out)
        self.assertIn("omitted 1 additional ::warning", gh_out)
        summary_text = summary_file.read_text(encoding="utf-8")
        self.assertIn("### Unused pure-lemma imports (advisory)", summary_text)
        self.assertIn("`CslibFrontier.RenamedLeaf`", summary_text)
        self.assertIn("`CslibFrontier.NewLeaf`", summary_text)
        self.assertIn("non-`module`", summary_text)

        # `--pure-imports --report` and `--list` exit 0 and show pure-lemma counts.
        rep_code, rep_out, _ = run_main("--pure-imports", "--report")
        self.assertEqual(rep_code, 0)
        self.assertIn("3 unused pure-lemma import(s).", rep_out)
        lst_code, lst_out, _ = run_main("--pure-imports", "--list", "CslibFrontier/Consumer.lean")
        self.assertEqual(lst_code, 0)
        self.assertIn("3 unused pure-lemma import(s).", lst_out)

        # Invalid flag combinations are rejected by argparse.
        for bad_args in (
            ("--pure-imports", "--all"),
            ("--base", "origin/main", "--github"),
            ("--pure-imports", "--report", "--github"),
            ("--pure-imports", "--base", "origin/main", "--limit", "-1"),
        ):
            with self.subTest(bad_args=bad_args), contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as cm:
                    cdc.main(list(bad_args), root=self.root)
                self.assertEqual(cm.exception.code, 2)

    def test_no_double_report_with_tracked_cslib_tactic_modules(self) -> None:
        # Even if a tracked tactic module file looked pure-lemma in a synthetic tree, check #3 skips it.
        self.write(
            "CslibFrontier/Tactic/OptionMatch.lean",
            "module\npublic section\ntheorem option_lem : True := trivial\n",
        )
        self.write(
            "CslibFrontier/Client.lean",
            "module\nimport CslibFrontier.Tactic.OptionMatch\n\ntheorem t : True := trivial\n",
        )
        self.assertEqual(
            [(f.kind, f.name) for f in self.scan("CslibFrontier/Client.lean")],
            [("import", "CslibFrontier.Tactic.OptionMatch")],
        )

    def test_live_repo_reference_modules_classification(self) -> None:
        idx = cdc.ModuleIndex(cdc.ROOT)
        for mod in (
            "CslibFrontier.Probability.PMF.Bind",
            "CslibFrontier.Probability.PMF.Bool",
            "CslibFrontier.Probability.PMF.Event",
            "CslibFrontier.Probability.PMF.Uniform",
            "CslibFrontier.Crypto.Game.Order",
            "CslibFrontier.Computability.Circuit.Program",
        ):
            with self.subTest(expected="pure", mod=mod):
                info = idx.pure_lemma_info(mod)
                self.assertIsNotNone(info)
                assert info is not None
                self.assertGreater(len(info.short_names), 0)
        for mod in (
            "CslibFrontier.Languages.Probabilistic.Oracle.Norm",
            "CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections",
        ):
            with self.subTest(expected="excluded", mod=mod):
                self.assertIsNone(idx.pure_lemma_info(mod))

        # Regression: environment-audit test scanning `Lean.getEnv` / `env.constants` is skipped.
        self.assertEqual(
            cdc.scan_tree(
                cdc.ROOT,
                ["CslibFrontierTests/PlainBigODerived.lean"],
                parallel=False,
                module_index=idx,
            ),
            [],
        )

    def test_dynamically_probed_modules_suppressed_only_when_tactic_used(self) -> None:
        probed = [
            ("CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength", "growth_poly"),
            ("CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts", "growth_poly"),
            ("CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops", "growth_poly"),
            ("CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops", "negligible"),
        ]
        for mod in {m for m, _ in probed}:
            rel = mod.replace(".", "/") + ".lean"
            self.write(
                rel,
                "module\npublic import Mathlib.Shared\npublic section\ntheorem probed_lem : True := trivial\n",
            )
        self.write(
            "CslibFrontier/ApplyLem.lean",
            "module\npublic section\ntheorem encFoo_apply : True := trivial\n",
        )
        for mod, tac in probed:
            with self.subTest(mod=mod, tac=tac):
                cli = f"CslibFrontier/Cli_{mod.rsplit('.', 1)[-1]}_{tac}.lean"
                self.write(
                    cli,
                    f"module\nimport Mathlib.Shared\nimport {mod}\n\ntheorem t : True := by {tac}\n",
                )
                self.assertEqual(self.scan(cli), [])

        # `growth_poly` also protects `*_apply` theorems probed via `structEncApply?`.
        self.write(
            "CslibFrontier/CliApplyUsed.lean",
            "module\nimport CslibFrontier.ApplyLem\n\ntheorem t : True := by growth_poly\n",
        )
        self.assertEqual(self.scan("CslibFrontier/CliApplyUsed.lean"), [])
        self.write(
            "CslibFrontier/CliApplyUnused.lean",
            "module\nimport CslibFrontier.ApplyLem\n\ntheorem t : True := trivial\n",
        )
        self.assertEqual(
            [f.name for f in self.scan("CslibFrontier/CliApplyUnused.lean")],
            ["CslibFrontier.ApplyLem"],
        )

        # Without the probing tactic (or when only in a comment), the import IS still flagged.
        nat_len = "CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength"
        self.write(
            "CslibFrontier/CliCommentOnly.lean",
            f"module\nimport Mathlib.Shared\nimport {nat_len}\n\n-- growth_poly\ntheorem t : True := by negligible\n",
        )
        self.assertEqual(
            [f.name for f in self.scan("CslibFrontier/CliCommentOnly.lean")],
            [nat_len],
        )

    def test_live_repo_dynamic_probe_consistency(self) -> None:
        idx = cdc.ModuleIndex(cdc.ROOT)
        # Every `certificateLemmas` module in `Automation.lean` that classifies as pure-lemma must
        # be registered in `_DYNAMICALLY_PROBED_MODULES` for `growth_poly`.
        auto_text = (
            cdc.ROOT
            / "CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds/Polynomial/Automation.lean"
        ).read_text(encoding="utf-8")
        cert_mods = set(re.findall(r"module\s*:=\s*`(CslibFrontier\.[A-Za-z0-9_.]+)", auto_text))
        self.assertTrue(cert_mods)
        for mod in sorted(cert_mods):
            if idx.pure_lemma_info(mod) is not None:
                pat = cdc._DYNAMICALLY_PROBED_MODULES.get(mod)
                self.assertIsNotNone(pat, f"Missing probed module {mod}")
                assert pat is not None
                self.assertIsNotNone(pat.search("by growth_poly"))

        # Every `env.contains `...` lemma in `Automation.lean` and `unaryPolyCertificateLemmas` in
        # `Negligible.lean` is explicitly accounted for (any pure-lemma target must stay registered).
        auto_probes = set(re.findall(r"env\.contains\s+`([A-Za-z0-9_.']+)", auto_text))
        known_auto_probes = {
            "Cslib.Encoding.length_encProd",
            "Turing.MultiTapeTM.length_le_encProd_left",
            "Turing.MultiTapeTM.length_le_encProd_right",
            "Turing.MultiTapeTM.encUnary_apply",
            "Turing.MultiTapeTM.encBits_apply",
            "Turing.MultiTapeTM.length_encNat_le_self",
            "Turing.MultiTapeTM.length_encNat_le_log2",
        }
        self.assertEqual(
            auto_probes,
            known_auto_probes,
            "Automation.lean env.contains probes changed; update _DYNAMICALLY_PROBED_MODULES if pure",
        )
        negl_text = (cdc.ROOT / "CslibFrontier/Tactic/Negligible.lean").read_text(encoding="utf-8")
        negl_block = re.search(
            r"def unaryPolyCertificateLemmas\s*:\s*List Name\s*:=\s*\[([^\]]*)\]", negl_text
        )
        self.assertIsNotNone(negl_block)
        assert negl_block is not None
        negl_probes = set(re.findall(r"`([A-Za-z0-9_.']+)", negl_block.group(1)))
        self.assertEqual(
            negl_probes,
            {"Turing.MultiTapeTM.ComputableInPolyTime.polynomiallyBounded"},
            "Negligible.lean unaryPolyCertificateLemmas changed; update _DYNAMICALLY_PROBED_MODULES",
        )
        expected_known = {
            "CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength": "growth_poly",
            "CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts": "growth_poly",
            "CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops": "negligible",
        }
        for mod, tac in expected_known.items():
            pat = cdc._DYNAMICALLY_PROBED_MODULES.get(mod)
            self.assertIsNotNone(pat, f"Missing {mod}")
            assert pat is not None
            self.assertIsNotNone(pat.search(f"by {tac}"))

        # `CounterProgram/Step.lean` `cp_step` probes `Reaches.*` rules via `env.contains`.
        step_text = (
            cdc.ROOT
            / "CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/LogSpace/CounterProgram/Step.lean"
        ).read_text(encoding="utf-8")
        step_block = re.search(
            r"private def rules\s*:\s*List Name\s*:=\s*\[([^\]]*)\]", step_text
        )
        self.assertIsNotNone(step_block)
        assert step_block is not None
        step_probes = set(re.findall(r"`([A-Za-z0-9_.']+)", step_block.group(1)))
        self.assertEqual(
            step_probes,
            {
                "Turing.CounterProgram.Reaches.assign",
                "Turing.CounterProgram.Reaches.lt",
                "Turing.CounterProgram.Reaches.read",
                "Turing.CounterProgram.Reaches.sassign",
                "Turing.CounterProgram.Reaches.slt",
                "Turing.CounterProgram.Reaches.oassign",
                "Turing.CounterProgram.Reaches.olt",
                "Turing.CounterProgram.Reaches.oread",
            },
            "CounterProgram/Step.lean rules changed; update _DYNAMICALLY_PROBED_MODULES if pure",
        )
        for cp_mod in (
            "CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.AllBranches",
            "CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Block",
        ):
            pat = cdc._DYNAMICALLY_PROBED_MODULES.get(cp_mod)
            self.assertIsNotNone(pat, f"Missing {cp_mod}")
            assert pat is not None
            self.assertIsNotNone(pat.search("by cp_step"))

        # `MemFrame.lean` (`J ++ `mem_eq`) and `Frame.lean` (`J ++ `regs_eq`) suffix probes.
        mem_frame_text = (
            cdc.ROOT / "CslibFrontier/Computability/WordRAM/SymbolicExec/MemFrame.lean"
        ).read_text(encoding="utf-8")
        frame_text = (
            cdc.ROOT / "CslibFrontier/Computability/WordRAM/SymbolicExec/Frame.lean"
        ).read_text(encoding="utf-8")
        self.assertIn("J ++ `mem_eq", mem_frame_text)
        self.assertIn("J ++ `regs_eq", frame_text)
        self.assertIn("mem_eq", cdc._DYNAMIC_SHORT_NAME_PROBES)
        self.assertIn("regs_eq", cdc._DYNAMIC_SHORT_NAME_PROBES)

        # Non-pure probed modules from `Structure.lean` (`Words`), `Frame.lean:488-496` +
        # `MemFrame.lean:348` + `Call.lean:302` (`Havoc`), and `UpdateSimp.lean` (`Data`): if any
        # is ever refactored to become pure-lemma, force `_DYNAMICALLY_PROBED_MODULES` update.
        for mod in (
            "CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words",
            "CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc",
            "CslibFrontier.Computability.WordRAM.Data",
        ):
            if idx.pure_lemma_info(mod) is not None:
                self.assertIn(mod, cdc._DYNAMICALLY_PROBED_MODULES)

    def test_header_parser_ignores_string_literals_and_matches_across_order_and_parallel(self) -> None:
        # Counterexample 3(b)(1): multiline string with `/- ... -/` must not forge `public import`.
        self.write(
            "CslibFrontier/FakeHeader.lean",
            'module\ndef s : String := " /-\n-/\npublic import CslibFrontier.RealDep\n"\n',
        )
        self.write(
            "CslibFrontier/FakeRawHeader.lean",
            'module\ndef s : String := r#" /-\n-/\npublic import CslibFrontier.RealDep\n"#\n',
        )
        self.write(
            "CslibFrontier/Leaf.lean",
            "module\npublic import CslibFrontier.RealDep\npublic section\ntheorem leaf_f : True := trivial\n",
        )
        self.write(
            "CslibFrontier/ClientFake.lean",
            "module\nimport CslibFrontier.FakeHeader\nimport CslibFrontier.Leaf\n\ntheorem t : True := trivial\n",
        )
        self.assertEqual(self.scan("CslibFrontier/ClientFake.lean"), [])
        idx0 = cdc.ModuleIndex(self.root)
        self.assertEqual(idx0.pub_imports("CslibFrontier.FakeHeader"), ())
        self.assertEqual(idx0.pub_imports("CslibFrontier.FakeRawHeader"), ())

        # Counterexample 3(b)(2): multiline comment starting after `public import` must agree
        # regardless of cache lookup order or serial vs parallel worker indexing.
        tricky_text = (
            "module\n"
            "/- lead\ncomment -/ public import Mathlib.Shared /- start\nend -/\n"
            "public section\ntheorem tricky_f : True := trivial\n"
        )
        self.write("CslibFrontier/Tricky.lean", tricky_text)
        idx_pub_first = cdc.ModuleIndex(self.root)
        pub_a = idx_pub_first.pub_imports("CslibFrontier.Tricky")
        info_a = idx_pub_first.pure_lemma_info("CslibFrontier.Tricky")
        idx_pure_first = cdc.ModuleIndex(self.root)
        info_b = idx_pure_first.pure_lemma_info("CslibFrontier.Tricky")
        pub_b = idx_pure_first.pub_imports("CslibFrontier.Tricky")
        _, pub_w, info_w = cdc._index_lib_worker(
            (str(self.root / "CslibFrontier/Tricky.lean"), "CslibFrontier/Tricky.lean")
        )
        self.assertEqual(pub_a, ("Mathlib.Shared",))
        self.assertEqual(pub_b, ("Mathlib.Shared",))
        self.assertEqual(pub_w, ("Mathlib.Shared",))
        self.assertIsNotNone(info_a)
        self.assertEqual(info_a, info_b)
        self.assertEqual(info_a, info_w)

    def test_public_namespaces_ignores_macro_quotes_and_scope_drift(self) -> None:
        self.write(
            "CslibFrontier/MacroCov.lean",
            'module\npublic section\n'
            'macro "mkFake" : command => `(\ndef FakeNs.y : Nat := 1\n)\n'
            "def RealNs.z : Nat := 1\n",
        )
        self.write(
            "CslibFrontier/MacroEndCov.lean",
            'module\npublic section\n'
            'macro "mkFake" : command => `(\ndef FakeNs.y : Nat := 1\n) end\n'
            "def AfterEnd.z : Nat := 1\n",
        )
        self.write(
            "CslibFrontier/InlineEndCov.lean",
            "module\npublic section\ndef x : Nat := 1 end\ndef FakeNs.y : Nat := 1\n",
        )
        self.write(
            "CslibFrontier/IndentedEndCov.lean",
            "module\npublic section\nnamespace FakeNs\n  end FakeNs\ndef y : Nat := 1\n",
        )
        self.write(
            "CslibFrontier/MetaSecCov.lean",
            "module\nmeta section\npublic section\ndef FakeNs.y : Nat := 1\n",
        )
        self.write(
            "CslibFrontier/LeafFakeNs.lean",
            "module\npublic section\nnamespace FakeNs\ntheorem leaf_f : True := trivial\nend FakeNs\n",
        )
        idx = cdc.ModuleIndex(self.root)
        self.assertEqual(idx.public_namespaces("CslibFrontier.MacroCov"), frozenset({"RealNs"}))
        self.assertEqual(idx.public_namespaces("CslibFrontier.MacroEndCov"), frozenset())
        self.assertEqual(idx.public_namespaces("CslibFrontier.InlineEndCov"), frozenset())
        self.assertEqual(idx.public_namespaces("CslibFrontier.IndentedEndCov"), frozenset())
        self.assertEqual(idx.public_namespaces("CslibFrontier.MetaSecCov"), frozenset())
        for cov in ("MacroCov", "MacroEndCov", "InlineEndCov", "IndentedEndCov", "MetaSecCov"):
            with self.subTest(cov=cov):
                rel = f"CslibFrontier/Cli_{cov}.lean"
                self.write(
                    rel,
                    f"module\nimport CslibFrontier.{cov}\nimport CslibFrontier.LeafFakeNs\n\n"
                    "open FakeNs\ntheorem t : True := trivial\n",
                )
                self.assertEqual(self.scan(rel), [])

    def test_multiline_open_and_export_with_non_reserved_namespace_names(self) -> None:
        for ns in ("linear_rule", "register_state", "alias", "lemma"):
            with self.subTest(ns=ns):
                self.write(
                    f"CslibFrontier/Leaf_{ns}.lean",
                    f"module\npublic section\nnamespace {ns}\ntheorem f_{ns} : True := trivial\nend {ns}\n",
                )
                rel = f"CslibFrontier/Cli_{ns}.lean"
                self.write(
                    rel,
                    f"module\nimport CslibFrontier.Leaf_{ns}\n\n"
                    f"open Nat\n  {ns}\ntheorem t : True := trivial\n",
                )
                self.assertEqual(self.scan(rel), [])

        # `export\nOnlyExport (x)` is valid at column 0 in Lean 4.
        self.write(
            "CslibFrontier/LeafExp.lean",
            "module\npublic section\nnamespace OnlyExport\ntheorem f_exp : True := trivial\nend OnlyExport\n",
        )
        self.write(
            "CslibFrontier/CliExp.lean",
            "module\nimport CslibFrontier.LeafExp\n\nexport\nOnlyExport (x)\ntheorem t : True := trivial\n",
        )
        self.assertEqual(self.scan("CslibFrontier/CliExp.lean"), [])

    def test_interpolated_string_nested_quotes_bail_out_conservatively(self) -> None:
        self.write(
            "CslibFrontier/Leaf.lean",
            "module\npublic section\nnamespace FakeNs\ntheorem leaf_thm : True := trivial\nend FakeNs\n",
        )
        client_cases = [
            ("s_bang", 'theorem t : s!"{"--"}" = "--" ∧ True := ⟨rfl, leaf_thm⟩\n'),
            ("s_bang_space", 'theorem t : s! "{"--"}" = "--" ∧ True := ⟨rfl, leaf_thm⟩\n'),
            ("s_bang_nl", 'theorem t : s!\n  "{"--"}" = "--" ∧ True := ⟨rfl, leaf_thm⟩\n'),
            ("s_bang_comment", 'theorem t : s! /- c -/ "{"--"}" = "--" ∧ True := ⟨rfl, leaf_thm⟩\n'),
            ("m_bang", 'def msg := m!"{"--"}" -- leaf_thm\n'),
            ("f_bang", 'def fmt := f!"{"--"}"\n'),
            ("char_quote", 'def s := s!"{\'"\'}"\n'),
            ("raw_in_hole", 'def s := s!"{r#"--"#}"\n'),
            ("line_comment_in_hole", 'def s := s!"{1 -- "\n}"\n'),
            ("char_rbrace_then_quote", 'def s := s!"{\'}\'} {"--"}"\n'),
        ]
        for label, body in client_cases:
            with self.subTest(label=label):
                rel = f"CslibFrontier/Interp_{label}.lean"
                self.write(rel, f"module\nimport CslibFrontier.Leaf\n\n{body}")
                self.assertEqual(self.scan(rel), [])

        # Covering module with nested quote cannot forge `FakeNs`.
        self.write(
            "CslibFrontier/InterpCov.lean",
            'module\npublic section\ndef s : String := s!"{"\ndef FakeNs.y : Nat := 1\n"}"\n',
        )
        self.write(
            "CslibFrontier/InterpCovClient.lean",
            "module\nimport CslibFrontier.InterpCov\nimport CslibFrontier.Leaf\n\n"
            "open FakeNs\ntheorem t : True := trivial\n",
        )
        self.assertEqual(self.scan("CslibFrontier/InterpCovClient.lean"), [])

        # Ordinary interpolated strings (no nested quotes) and custom non-`!` `interpolatedStr`
        # macros also bail out conservatively (F2), since `masks` blanks `{...}` expressions.
        extra_interp = [
            ("plain_open", 'def msg : String := s!"{open FakeNs in 1}"\n'),
            ("plain_env_contains", 'def chk (env : Lean.Environment) (n : Lean.Name) : String := s!"{env.contains n}"\n'),
            ("plain_exact_q", 'def msg : String := s!"{show True by exact?}"\n'),
            ("plain_growth_poly", 'def msg : String := s!"{show True by growth_poly}"\n'),
            ("plain_var", 'def s (n : Nat) : String := s!"val={n}"\n'),
            ("custom_macro_quote", 'theorem t : my_s"{"--"}" = "--" ∧ True := ⟨rfl, FakeNs.leaf_thm⟩\n'),
            ("custom_macro_open", 'def msg : String := my_s"{open FakeNs in 1}"\n'),
            ("escaped_backslash_brace", 'def msg : String := s!"\\\\{open FakeNs in 1}"\n'),
        ]
        for label, body in extra_interp:
            with self.subTest(label=label):
                rel = f"CslibFrontier/Interp_{label}.lean"
                self.write(rel, f"module\nimport CslibFrontier.Leaf\n\n{body}")
                self.assertEqual(self.scan(rel), [])

        # Plain strings without unescaped `{` (and raw strings `r#"..."#`) are still checked.
        for label, body in (
            ("plain", 'def s : String := "hello world"\n'),
            ("escaped_brace", 'def s : String := "literal \\{brace}"\n'),
            ("raw_brace", 'def s : String := r#"raw {brace} «--»"#\n'),
        ):
            with self.subTest(checked_string=label):
                rel = f"CslibFrontier/StrOk_{label}.lean"
                self.write(rel, f"module\nimport CslibFrontier.Leaf\n\n{body}")
                self.assertEqual([f.name for f in self.scan(rel)], ["CslibFrontier.Leaf"])

    def test_multiline_import_all_exempts_target(self) -> None:
        self.write(
            "CslibFrontier/Leaf.lean",
            "module\npublic section\ntheorem leaf_f : True := trivial\n",
        )
        self.write(
            "CslibFrontier/TargetA.lean",
            "module\nimport CslibFrontier.Leaf\n\ntheorem a : True := trivial\n",
        )
        self.write(
            "CslibFrontier/TargetB.lean",
            "module\nimport CslibFrontier.Leaf\n\ntheorem b : True := trivial\n",
        )
        self.write(
            "CslibFrontierTests/MultiConsumer.lean",
            "module\nimport\n  all CslibFrontier.TargetA\n"
            "import /- c -/ all CslibFrontier.TargetB\nexample : True := trivial\n",
        )
        # Non-git scan path.
        self.assertEqual(self.scan("CslibFrontier/TargetA.lean", "CslibFrontier/TargetB.lean"), [])
        # Git grep scan path.
        env = {**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
        subprocess.check_call(["git", "init", "-q"], cwd=self.root, env=env)
        subprocess.check_call(["git", "config", "user.name", "Fixture"], cwd=self.root, env=env)
        subprocess.check_call(["git", "config", "user.email", "f@example.invalid"], cwd=self.root, env=env)
        subprocess.check_call(["git", "add", "."], cwd=self.root, env=env)
        subprocess.check_call(["git", "commit", "-qm", "init"], cwd=self.root, env=env)
        self.assertEqual(self.scan("CslibFrontier/TargetA.lean", "CslibFrontier/TargetB.lean"), [])

    def test_base_ratchet_preserves_preexisting_across_git_mv(self) -> None:
        env = {**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}

        def git(*args: str) -> str:
            return subprocess.check_output(["git", *args], cwd=self.root, env=env, text=True)

        git("init", "-q")
        git("config", "user.name", "Fixture")
        git("config", "user.email", "fixture@example.invalid")
        git("config", "diff.renames", "true")
        self.write(
            "CslibFrontier/MidOld.lean",
            "module\npublic import Mathlib.Shared\npublic section\ndef mid : Nat := 1\n",
        )
        self.write(
            "CslibFrontier/Leaf.lean",
            "module\npublic import Mathlib.Shared\npublic section\ntheorem leaf_f : True := trivial\n",
        )
        self.write(
            "CslibFrontier/Client.lean",
            "module\nimport CslibFrontier.MidOld\nimport CslibFrontier.Leaf\n\ntheorem t : True := trivial\n",
        )
        git("add", ".")
        git("commit", "-qm", "base")
        git("update-ref", "refs/remotes/origin/main", "HEAD")

        # Staged `git mv`: `MidOld` -> `MidNew`; `Client` updates its import while retaining the
        # already-dead `Leaf`. Must stay pre-existing (non-blocking), not become a new failure.
        git("mv", "CslibFrontier/MidOld.lean", "CslibFrontier/MidNew.lean")
        self.write(
            "CslibFrontier/Client.lean",
            "module\nimport CslibFrontier.MidNew\nimport CslibFrontier.Leaf\n\ntheorem t : True := trivial\n",
        )
        new_staged, pre_staged, _ = cdc.check_against_base(
            self.root, "origin/main", check_pure_imports=True
        )
        self.assertEqual(new_staged, [])
        self.assertEqual(
            [(f.path, f.name) for f in pre_staged],
            [("CslibFrontier/Client.lean", "CslibFrontier.Leaf")],
        )

        # Committed `git mv` behaves identically.
        git("add", "CslibFrontier/Client.lean")
        git("commit", "-qm", "rename MidOld to MidNew")
        new_committed, pre_committed, _ = cdc.check_against_base(
            self.root, "origin/main", check_pure_imports=True
        )
        self.assertEqual(new_committed, [])
        self.assertEqual(
            [(f.path, f.name) for f in pre_committed],
            [("CslibFrontier/Client.lean", "CslibFrontier.Leaf")],
        )

    def test_accented_latin_identifiers_and_strict_name_boundaries(self) -> None:
        # F1: Accented Latin characters (`U+00C0..U+017F` per `Lean.isIdFirst`/`Lean.isIdRest`).
        self.write(
            "CslibFrontier/CovRenyi.lean",
            "module\npublic section\nstructure Rényi where x : Nat\n"
            "def Hölder.Erdős.Gödel.Möbius.Schönhage : Nat := 0\n",
        )
        self.write(
            "CslibFrontier/LeafRenyi.lean",
            "module\npublic import CslibFrontier.CovRenyi\npublic section\n"
            "theorem Rényi.bound (r : Rényi) : r.x = r.x := rfl\n",
        )
        self.write(
            "CslibFrontier/LeafR.lean",
            "module\npublic section\nnamespace R\ntheorem r_lem : True := trivial\nend R\n",
        )
        idx = cdc.ModuleIndex(self.root)
        info = idx.pure_lemma_info("CslibFrontier.LeafRenyi")
        self.assertIsNotNone(info)
        assert info is not None
        self.assertEqual(info.short_names, ("bound",))
        self.assertEqual(info.namespaces, frozenset({"Rényi"}))
        pub_ns = idx.public_namespaces("CslibFrontier.CovRenyi")
        self.assertIn("Rényi", pub_ns)
        self.assertIn("Hölder.Erdős.Gödel.Möbius", pub_ns)
        self.assertNotIn("R", pub_ns)

        # Dot-notation call `mkDist.bound` satisfies `LeafRenyi`.
        self.write(
            "CslibFrontier/CliRenyi.lean",
            "module\nimport CslibFrontier.CovRenyi\nimport CslibFrontier.LeafRenyi\n\n"
            "theorem t (mkDist : Rényi) : mkDist.x = mkDist.x := mkDist.bound\n",
        )
        self.assertEqual(self.scan("CslibFrontier/CliRenyi.lean"), [])

        # `CovRenyi` (`structure Rényi`) must NOT forge namespace `R` to cover `LeafR`.
        self.write(
            "CslibFrontier/CliR.lean",
            "module\nimport CslibFrontier.CovRenyi\nimport CslibFrontier.LeafR\n\n"
            "open R\ntheorem t : True := trivial\n",
        )
        self.assertEqual(self.scan("CslibFrontier/CliR.lean"), [])

        # Strict boundary check rejects truncation even on characters outside `Lean.isIdRest`.
        self.assertIsNone(
            cdc.classify_pure_lemma_module(
                "module\npublic section\ntheorem Rə.bound : True := trivial\n"
            )
        )
        self.assertEqual(
            cdc._extract_public_namespaces(
                "module\npublic section\nstructure Rə where x : Nat\n"
            ),
            frozenset(),
        )

    def test_guillemet_escapes_bail_out_conservatively(self) -> None:
        # F3: `«--»`, `«/-»`, `«-/»`, `«"»`, and `«)»` must not desync masking or depth tracking.
        self.write(
            "CslibFrontier/Leaf.lean",
            "module\npublic section\nnamespace FakeNs\ntheorem leaf_f : True := trivial\nend FakeNs\n",
        )
        # Client with `«--»` hiding `leaf_f`.
        self.write(
            "CslibFrontier/CliGuil.lean",
            "module\nimport CslibFrontier.Leaf\n\ntheorem «--» : True := leaf_f\n",
        )
        self.assertEqual(self.scan("CslibFrontier/CliGuil.lean"), [])

        # Target modules with `«/-»`/`«-/»` or `«"»` hiding `@[simp]`.
        for label, body in (
            (
                "block_comment",
                "theorem a : True := by let «/-» := 0; trivial\n"
                "@[simp] theorem hidden_simp : True := trivial\n"
                "theorem b : True := by let «-/» := 0; trivial\n",
            ),
            (
                "quote",
                'theorem a : True := by let «"» := 0; trivial\n'
                "@[simp] theorem hidden_simp : True := trivial\n"
                'theorem b : True := by let «"» := 0; trivial\n',
            ),
        ):
            with self.subTest(target=label):
                self.assertIsNone(
                    cdc.classify_pure_lemma_module(f"module\npublic section\n{body}")
                )

        # Covering module with `«)»` inside macro quote cannot forge `FakeNs`.
        self.write(
            "CslibFrontier/CovGuil.lean",
            'module\npublic section\nmacro "mk" : command => `(\ndef «)» := 0\n'
            "def FakeNs.y : Nat := 1\n)\n",
        )
        idx = cdc.ModuleIndex(self.root)
        self.assertEqual(idx.public_namespaces("CslibFrontier.CovGuil"), frozenset())

        # `«` inside comments, char literals, or plain strings does NOT suppress checking.
        self.write(
            "CslibFrontier/CliGuilInComment.lean",
            "module\nimport CslibFrontier.Leaf\n\n"
            "-- «--»\n/- «block» -/\ndef c : Char := '«'\ndef s : String := \"«\"\n",
        )
        self.assertEqual(
            [f.name for f in self.scan("CslibFrontier/CliGuilInComment.lean")],
            ["CslibFrontier.Leaf"],
        )

    def test_f4_dynamic_probes_search_options_and_forbidden_commands(self) -> None:
        # `mem_eq` guarded by `mem_frame`, `struct_frame`, `wram_call`.
        self.write(
            "CslibFrontier/MemEqLeaf.lean",
            "module\npublic section\ntheorem MyExec.mem_eq : True := trivial\n",
        )
        for tac in ("mem_frame", "struct_frame", "wram_call"):
            rel = f"CslibFrontier/CliMem_{tac}.lean"
            self.write(rel, f"module\nimport CslibFrontier.MemEqLeaf\n\ntheorem t : True := by {tac}\n")
            self.assertEqual(self.scan(rel), [], f"should keep mem_eq for {tac}")
        self.write(
            "CslibFrontier/CliMemUnused.lean",
            "module\nimport CslibFrontier.MemEqLeaf\n\ntheorem t : True := trivial\n",
        )
        self.assertEqual(
            [f.name for f in self.scan("CslibFrontier/CliMemUnused.lean")],
            ["CslibFrontier.MemEqLeaf"],
        )

        # `regs_eq` guarded by `regs_frame`, `wram_call`.
        self.write(
            "CslibFrontier/RegsEqLeaf.lean",
            "module\npublic section\ntheorem MyExec.regs_eq : True := trivial\n",
        )
        for tac in ("regs_frame", "wram_call"):
            rel = f"CslibFrontier/CliRegs_{tac}.lean"
            self.write(rel, f"module\nimport CslibFrontier.RegsEqLeaf\n\ntheorem t : True := by {tac}\n")
            self.assertEqual(self.scan(rel), [], f"should keep regs_eq for {tac}")

        # `cp_step` guards `CounterProgram.AllBranches` and `CounterProgram.Block`.
        cp_mod = "CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.AllBranches"
        self.write(
            cp_mod.replace(".", "/") + ".lean",
            "module\npublic section\ntheorem oassign : True := trivial\n",
        )
        self.write(
            "CslibFrontier/CliCp.lean",
            f"module\nimport {cp_mod}\n\ntheorem t : True := by cp_step\n",
        )
        self.assertEqual(self.scan("CslibFrontier/CliCp.lean"), [])

        # `grind (suggestions := true)` and arbitrary-receiver `Environment` lookup helpers.
        self.write(
            "CslibFrontier/Leaf.lean",
            "module\npublic section\ntheorem leaf_f : True := trivial\n",
        )
        for label, body in (
            ("grind_sugg", "theorem t : True := by grind (suggestions := true)\n"),
            ("grind_sugg_multi", "theorem t : True := by grind (splits := 3) (suggestions := true)\n"),
            ("e_contains", "def chk (e : Lean.Environment) (n : Lean.Name) : Bool := e.contains n\n"),
            ("e_find", "def chk (e : Lean.Environment) (n : Lean.Name) := e.find? n\n"),
            ("e_constants", "def chk (e : Lean.Environment) := e.constants\n"),
            ("find_const_val", "def chk := findConstVal? `foo\n"),
            ("resolve_global", "def chk := resolveGlobalConstCore `foo\n"),
            ("realize_global", "def chk := realizeGlobalConstNoOverload `foo\n"),
            ("contains_branch", "def chk (e : Lean.Environment) := e.containsOnBranch `foo\n"),
            ("find_async", "def chk (e : Lean.Environment) := e.findAsync? `foo\n"),
        ):
            with self.subTest(guard=label):
                rel = f"CslibFrontier/CliGuard_{label}.lean"
                self.write(rel, f"module\nimport CslibFrontier.Leaf\n\n{body}")
                self.assertEqual(self.scan(rel), [])

        # Inline/indented `initialize_simps_projections?` and `deprecate` rejected in target.
        for label, body in (
            ("init_simps_q_inline", "open Nat in initialize_simps_projections? Foo\ntheorem f : True := trivial\n"),
            ("init_simps_q_indented", "theorem f : True := trivial\n  initialize_simps_projections? Foo\n"),
            ("deprecate_inline", "open Nat in deprecate foo => bar\ntheorem f : True := trivial\n"),
            ("deprecate_indented", "theorem f : True := trivial\n  deprecate foo => bar\n"),
        ):
            with self.subTest(forbidden=label):
                self.assertIsNone(
                    cdc.classify_pure_lemma_module(f"module\npublic section\n{body}")
                )

    def test_f5_import_all_bypasses_and_root_lean_files(self) -> None:
        self.write(
            "CslibFrontier/Leaf.lean",
            "module\npublic section\ntheorem leaf_f : True := trivial\n",
        )
        targets = [f"Mid{i}" for i in range(1, 8)]
        for name in targets:
            self.write(
                f"CslibFrontier/{name}.lean",
                "module\nimport CslibFrontier.Leaf\n\ntheorem t : True := trivial\n",
            )
        self.write(
            "CslibFrontierTests/LeadComment.lean",
            "/- c -/ import all CslibFrontier.Mid1\nexample : True := trivial\n",
        )
        self.write(
            "CslibFrontierTests/MetaComment.lean",
            "module\nmeta /- c -/ import all CslibFrontier.Mid2\nexample : True := trivial\n",
        )
        self.write(
            "CslibFrontierTests/SameLineMod.lean",
            "module import all CslibFrontier.Mid3\nexample : True := trivial\n",
        )
        self.write(
            "CslibFrontierTests/SameLineImp.lean",
            "module\nimport Init import all CslibFrontier.Mid4\nexample : True := trivial\n",
        )
        self.write(
            "CslibFrontierTests/CommentWithInterp.lean",
            'module\nimport /- c -/ all CslibFrontier.Mid5\ndef s : String := s!"{"--"}"\n',
        )
        self.write(
            "CslibFrontierTests/TabImport.lean",
            "module\nimport\tall CslibFrontier.Mid6\nexample : True := trivial\n",
        )
        self.write(
            "CslibFrontierTests.lean",
            "import all CslibFrontier.Mid7\n",
        )
        rels = [f"CslibFrontier/{name}.lean" for name in targets]
        # Non-git scan path.
        self.assertEqual(self.scan(*rels), [])
        # Git grep scan path.
        env = {**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
        subprocess.check_call(["git", "init", "-q"], cwd=self.root, env=env)
        subprocess.check_call(["git", "config", "user.name", "Fixture"], cwd=self.root, env=env)
        subprocess.check_call(["git", "config", "user.email", "f@example.invalid"], cwd=self.root, env=env)
        subprocess.check_call(["git", "add", "."], cwd=self.root, env=env)
        subprocess.check_call(["git", "commit", "-qm", "init"], cwd=self.root, env=env)
        self.assertEqual(self.scan(*rels), [])

    def test_f6_single_partition_pass_and_standalone_tactic_exclusion(self) -> None:
        # F6: No redundant second partition pass when one candidate stays and another drops.
        self.write(
            "CslibFrontier/KeptLeaf.lean",
            "module\npublic import Mathlib.UniqueDep\npublic section\ntheorem k : True := trivial\n",
        )
        self.write(
            "CslibFrontier/DropLeaf.lean",
            "module\npublic import Mathlib.UniqueDep\npublic section\ntheorem d : True := trivial\n",
        )
        self.write(
            "CslibFrontier/KeepOnly.lean",
            "module\npublic import Mathlib.OnlyHere\npublic section\ntheorem ko : True := trivial\n",
        )
        self.write(
            "CslibFrontier/Cli.lean",
            "module\nimport CslibFrontier.KeepOnly\nimport CslibFrontier.KeptLeaf\n"
            "import CslibFrontier.DropLeaf\n\ntheorem t : True := trivial\n",
        )
        orig = cdc._is_pure_import_covered
        calls = 0

        def counting(*args: object, **kwargs: object) -> bool:
            nonlocal calls
            calls += 1
            return orig(*args, **kwargs)  # type: ignore[arg-type]

        with mock.patch.object(cdc, "_is_pure_import_covered", side_effect=counting):
            found = self.scan("CslibFrontier/Cli.lean")
        self.assertEqual(found, [])
        # 3 candidates in single partition pass (1 uncovered `KeepOnly`, 2 covered) + 2 final checks = 5
        # (the old `while changed` loop repeated the partition pass for 7 calls).
        self.assertEqual(calls, 5)

        # Standalone `check_pure_imports=True, check_imports=False` still excludes unused tactic
        # imports from covering a pure-lemma import.
        self.write(
            "CslibFrontier/NeedsRing.lean",
            "module\npublic import Mathlib.Tactic.Ring\npublic section\ntheorem nr : True := trivial\n",
        )
        self.write(
            "CslibFrontier/WithDeadRing.lean",
            "module\nimport Mathlib.Tactic.Ring\nimport CslibFrontier.NeedsRing\n\n"
            "theorem t : True := trivial\n",
        )
        standalone = cdc.scan_tree(
            self.root,
            ["CslibFrontier/WithDeadRing.lean"],
            parallel=False,
            check_private=False,
            check_imports=False,
            check_pure_imports=True,
        )
        self.assertEqual(standalone, [])


class PublicPureLemmaImportTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name)

    def write(self, rel: str, text: str) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def scan(self, *rels: str) -> list[cdc.Finding]:
        return cdc.scan_tree(
            self.root,
            list(rels),
            parallel=False,
            check_private=False,
            check_imports=False,
            check_pure_imports=True,
        )

    def test_proof_only_and_unused_public_pure_lemma_imports(self) -> None:
        self.write(
            "CslibFrontier/Base.lean",
            "module\npublic section\ndef baseVal : Nat := 1\n",
        )
        self.write(
            "CslibFrontier/ProofLeaf.lean",
            "module\npublic import CslibFrontier.Base\npublic section\n"
            "theorem proof_lem : True := trivial\n"
            "lemma eq_lem (n : Nat) : n = n := rfl\n",
        )
        self.write(
            "CslibFrontier/UnusedLeaf.lean",
            "module\npublic import CslibFrontier.Base\npublic section\n"
            "theorem never_used : True := trivial\n",
        )
        self.write(
            "CslibFrontier/Client.lean",
            "module\n"
            "public import CslibFrontier.Base\n"
            "public import CslibFrontier.ProofLeaf\n"
            "public import CslibFrontier.UnusedLeaf\n\n"
            "public section\n"
            "open Nat in\n"
            "@[simp]\n"
            "theorem t1 : True := by\n"
            "  exact proof_lem\n"
            "lemma t2 : ∀ n : Nat, n = n\n"
            "  | 0 => eq_lem 0\n"
            "  | n + 1 => eq_lem (n + 1)\n"
            "example : True := proof_lem\n",
        )
        found = self.scan("CslibFrontier/Client.lean")
        self.assertEqual(
            [(f.line, f.kind, f.name) for f in found],
            [
                (3, "public_pure_import", "CslibFrontier.ProofLeaf"),
                (4, "public_pure_import", "CslibFrontier.UnusedLeaf"),
            ],
        )
        self.assertIn("proof-only public pure-lemma import", found[0].detail)
        self.assertIn("demote to plain `import`", found[0].detail)
        self.assertIn("unused public pure-lemma import", found[1].detail)
        self.assertIn("remove it", found[1].detail)

    def test_signature_def_and_non_proof_references_are_not_flagged(self) -> None:
        self.write(
            "CslibFrontier/Leaf.lean",
            "module\npublic section\ntheorem leaf_lem : True := trivial\n",
        )
        kept_cases = [
            (
                "sig_default_proof",
                "public theorem t (h : True := leaf_lem) : True := h\n",
            ),
            (
                "sig_dependent_term",
                "public theorem t : (Subtype.mk () leaf_lem) = ⟨(), trivial⟩ := rfl\n",
            ),
            (
                "sig_let_term",
                "public theorem t : let h := leaf_lem; h = h := rfl\n",
            ),
            (
                "def_body",
                "public def d : True := leaf_lem\n",
            ),
            (
                "abbrev_body",
                "public abbrev a : True := leaf_lem\n",
            ),
            (
                "instance_body",
                "instance : Nonempty True := ⟨leaf_lem⟩\n",
            ),
            (
                "structure_default",
                "structure S where\n  pf : True := leaf_lem\n",
            ),
            (
                "intervening_custom_cmd",
                "theorem t : True := trivial\n♦ leaf_lem\n",
            ),
            (
                "exotic_signature_end_bailout",
                "theorem broken : True\ntheorem other : True := leaf_lem\n",
            ),
        ]
        for label, body in kept_cases:
            with self.subTest(label=label):
                rel = f"CslibFrontier/Keep_{label}.lean"
                self.write(rel, f"module\npublic import CslibFrontier.Leaf\n\n{body}")
                self.assertEqual(self.scan(rel), [])

    def test_coverage_requires_other_public_non_meta_imports_and_handles_diamonds(self) -> None:
        self.write(
            "CslibFrontier/M1.lean",
            "module\npublic import Mathlib.Shared\npublic section\ntheorem m1_f : True := trivial\n",
        )
        self.write(
            "CslibFrontier/M2.lean",
            "module\npublic import Mathlib.Shared\npublic section\ntheorem m2_f : True := trivial\n",
        )
        self.write(
            "CslibFrontier/M2Extra.lean",
            "module\npublic import Mathlib.Shared\npublic import Mathlib.Extra\n"
            "public section\ntheorem m2e_f : True := trivial\n",
        )
        # Uncovered `Mathlib.Shared`: NOT flagged.
        self.write(
            "CslibFrontier/Uncovered.lean",
            "module\npublic import CslibFrontier.M1\n\ntheorem t : True := m1_f\n",
        )
        self.assertEqual(self.scan("CslibFrontier/Uncovered.lean"), [])

        # Plain private `import Mathlib.Shared` does NOT cover a `public import`!
        self.write(
            "CslibFrontier/PrivDoesNotCover.lean",
            "module\nimport Mathlib.Shared\npublic import CslibFrontier.M1\n\n"
            "theorem t : True := m1_f\n",
        )
        self.assertEqual(self.scan("CslibFrontier/PrivDoesNotCover.lean"), [])

        # `public meta import Mathlib.Shared` does NOT cover a non-meta `public import`!
        self.write(
            "CslibFrontier/MetaDoesNotCover.lean",
            "module\npublic meta import Mathlib.Shared\npublic import CslibFrontier.M1\n\n"
            "theorem t : True := m1_f\n",
        )
        self.assertEqual(self.scan("CslibFrontier/MetaDoesNotCover.lean"), [])

        # Symmetric diamond of two `public import`s without `public import Mathlib.Shared`:
        # neither flagged in either order.
        for label, order in (("12", ("M1", "M2")), ("21", ("M2", "M1"))):
            rel = f"CslibFrontier/PubSym_{label}.lean"
            self.write(
                rel,
                f"module\npublic import CslibFrontier.{order[0]}\n"
                f"public import CslibFrontier.{order[1]}\n\n"
                "theorem t : True := m1_f\n",
            )
            self.assertEqual(self.scan(rel), [])

        # Asymmetric diamond: `M2Extra` stays because `Mathlib.Extra` is uncovered, so `M1` IS
        # flagged deterministically regardless of order.
        for label, order in (("1e", ("M1", "M2Extra")), ("e1", ("M2Extra", "M1"))):
            rel = f"CslibFrontier/PubAsym_{label}.lean"
            self.write(
                rel,
                f"module\npublic import CslibFrontier.{order[0]}\n"
                f"public import CslibFrontier.{order[1]}\n\n"
                "theorem t : True := m1_f\n",
            )
            self.assertEqual(
                [(f.kind, f.name) for f in self.scan(rel)],
                [("public_pure_import", "CslibFrontier.M1")],
            )

    def test_skips_shake_keep_tests_hubs_non_module_import_all_and_dynamic_probes(self) -> None:
        self.write(
            "CslibFrontier/Leaf.lean",
            "module\npublic section\ntheorem encFoo_apply : True := trivial\n",
        )
        skip_cases = [
            (
                "CslibFrontier/KeepLine.lean",
                "module\npublic import CslibFrontier.Leaf  -- shake: keep\n\n"
                "theorem t : True := encFoo_apply\n",
            ),
            (
                "CslibFrontier/KeepDup.lean",
                "module\npublic import CslibFrontier.Leaf\n"
                "public import CslibFrontier.Leaf -- shake: keep\n\n"
                "theorem t : True := trivial\n",
            ),
            (
                "CslibFrontier/KeepAll.lean",
                "module -- shake: keep-all\npublic import CslibFrontier.Leaf\n\n"
                "theorem t : True := trivial\n",
            ),
            (
                "CslibFrontier/Hub.lean",
                "module\npublic import CslibFrontier.Leaf\n",
            ),
            (
                "CslibFrontier/NonMod.lean",
                "public import CslibFrontier.Leaf\n\ntheorem t : True := trivial\n",
            ),
            (
                "CslibFrontierTests/TestFile.lean",
                "module\npublic import CslibFrontier.Leaf\n\nexample : True := trivial\n",
            ),
            (
                "CslibFrontier/DynamicProbeUnused.lean",
                "module\npublic import CslibFrontier.Leaf\n\ntheorem t : True := by growth_poly\n",
            ),
            (
                "CslibFrontier/DynamicProbeAndProofUsed.lean",
                "module\npublic import CslibFrontier.Leaf\n\n"
                "@[expose] public def d : True := by growth_poly\n"
                "theorem t : True := encFoo_apply\n",
            ),
            (
                "CslibFrontier/EnvSearchUnused.lean",
                "module\npublic import CslibFrontier.Leaf\n\ntheorem t : True := by exact?\n",
            ),
            (
                "CslibFrontier/EnvSearchAndProofUsed.lean",
                "module\npublic import CslibFrontier.Leaf\n\n"
                "run_cmd do let env ← Lean.getEnv; pure ()\n"
                "theorem t : True := encFoo_apply\n",
            ),
        ]
        for rel, text in skip_cases:
            with self.subTest(rel=rel):
                self.write(rel, text)
                self.assertEqual(self.scan(rel), [])

        # `import all` target is exempted via `scan_tree` (advisory=True).
        self.write(
            "CslibFrontier/Reexposed.lean",
            "module\npublic import CslibFrontier.Leaf\n\ntheorem t : True := encFoo_apply\n",
        )
        self.write(
            "CslibFrontierTests/AllUser.lean",
            "module\nimport all CslibFrontier.Reexposed\nexample : True := trivial\n",
        )
        self.assertEqual(self.scan("CslibFrontier/Reexposed.lean"), [])

    def test_base_ratchet_github_warnings_and_markdown_summary(self) -> None:
        env = {**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}

        def git(*args: str) -> str:
            return subprocess.check_output(["git", *args], cwd=self.root, env=env, text=True)

        def run_main(*argv: str) -> tuple[int, str, str]:
            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                code = cdc.main(list(argv), root=self.root)
            return code, out.getvalue(), err.getvalue()

        git("init", "-q")
        git("config", "user.name", "Fixture")
        git("config", "user.email", "fixture@example.invalid")
        self.write(
            "CslibFrontier/OldPub.lean",
            "module\npublic section\ntheorem old_pub : True := trivial\n",
        )
        self.write(
            "CslibFrontier/SigToProof.lean",
            "module\npublic section\ntheorem s2p_lem : True := trivial\n",
        )
        self.write(
            "CslibFrontier/PrivUnused.lean",
            "module\npublic section\ntheorem priv_u : True := trivial\n",
        )
        self.write(
            "CslibFrontier/Mod.lean",
            "module\n"
            "public import CslibFrontier.OldPub\n"
            "public import CslibFrontier.SigToProof\n\n"
            "public def keepSig : True := s2p_lem\n"
            "theorem t : True := old_pub\n",
        )
        git("add", ".")
        git("commit", "-qm", "base")
        git("update-ref", "refs/remotes/origin/main", "HEAD")

        # Move `s2p_lem` from `def` into a `theorem` proof body and add an unused private import;
        # `OldPub` was already proof-only at base (pre-existing note).
        self.write(
            "CslibFrontier/Mod.lean",
            "module\n"
            "public import CslibFrontier.OldPub\n"
            "public import CslibFrontier.SigToProof\n"
            "import CslibFrontier.PrivUnused\n\n"
            "public def keepSig : True := trivial\n"
            "theorem t : True := by\n"
            "  have _ := old_pub\n"
            "  exact s2p_lem\n",
        )

        # Blocking default `--base` and `--all` must stay clean (exit 0).
        blk_code, _, blk_err = run_main("--base", "origin/main")
        self.assertEqual((blk_code, blk_err), (0, ""))
        all_code, _, _ = run_main("--all")
        self.assertEqual(all_code, 0)

        # `--pure-imports --base --github` exits 0, reports new findings, notes pre-existing,
        # emits `::warning` annotations, and writes markdown summary with Kind column.
        summary_file = self.root / "summary.md"
        with mock.patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": str(summary_file)}):
            code, out, err = run_main("--pure-imports", "--base", "origin/main", "--github")
        self.assertEqual((code, err), (0, ""))
        self.assertIn("Note: 1 pre-existing unused pure-lemma import(s)", out)
        self.assertIn("CslibFrontier.OldPub", out)
        self.assertIn("advisory: CslibFrontier/Mod.lean:3: proof-only public pure-lemma import", out)
        self.assertIn("advisory: CslibFrontier/Mod.lean:4: unused pure-lemma import", out)
        self.assertIn("title=Public pure-lemma import (advisory)::", out)
        self.assertIn("title=Unused pure-lemma import (advisory)::", out)
        summary = summary_file.read_text(encoding="utf-8")
        self.assertIn("### Unused pure-lemma imports (advisory)", summary)
        self.assertIn("| File | Line | Kind | Import |", summary)
        self.assertIn("`public import`", summary)
        self.assertIn("`CslibFrontier.SigToProof`", summary)
        self.assertIn("`CslibFrontier.PrivUnused`", summary)
        self.assertIn("demote to plain `import`", summary)

        # `--pure-imports --report` reports both counts.
        rep_code, rep_out, _ = run_main("--pure-imports", "--report")
        self.assertEqual(rep_code, 0)
        self.assertIn("1 unused pure-lemma import(s), 2 public pure-lemma import(s).", rep_out)


class DuplicateImportTests(unittest.TestCase):
    def check(self, text: str, rel: str = "CslibFrontier/Demo.lean") -> list[cdc.Finding]:
        return cdc.scan_text(text, rel)

    def test_preserves_valid_lean4_incomparable_and_cross_phase_pairs(self) -> None:
        valid_cases = [
            (
                "public_and_import_all",
                "module\npublic import CslibFrontier.Core\nimport all CslibFrontier.Core\n\n"
                "theorem t : True := trivial\n",
            ),
            (
                "import_all_then_public",
                "module\nimport all CslibFrontier.Core\npublic import CslibFrontier.Core\n\n"
                "theorem t : True := trivial\n",
            ),
            (
                "public_meta_and_meta_import_all",
                "module\npublic meta import CslibFrontier.Core\nmeta import all CslibFrontier.Core\n\n"
                "theorem t : True := trivial\n",
            ),
            (
                "import_and_meta_import",
                "module\nimport CslibFrontier.Core\nmeta import CslibFrontier.Core\n\n"
                "theorem t : True := trivial\n",
            ),
            (
                "public_import_and_meta_import",
                "module\npublic import CslibFrontier.Core\nmeta import CslibFrontier.Core\n\n"
                "theorem t : True := trivial\n",
            ),
            (
                "public_import_and_public_meta_import",
                "module\npublic import CslibFrontier.Core\npublic meta import CslibFrontier.Core\n\n"
                "theorem t : True := trivial\n",
            ),
            (
                "import_all_and_meta_import_all",
                "module\nimport all CslibFrontier.Core\nmeta import all CslibFrontier.Core\n\n"
                "theorem t : True := trivial\n",
            ),
            (
                "public_and_all_and_meta_triple",
                "module\npublic import CslibFrontier.Core\nimport all CslibFrontier.Core\n"
                "meta import CslibFrontier.Core\n\ntheorem t : True := trivial\n",
            ),
        ]
        for label, text in valid_cases:
            with self.subTest(label=label):
                self.assertEqual(self.check(text), [])

    def test_flags_exact_and_same_phase_subsumed_duplicates(self) -> None:
        cases = [
            (
                "exact_plain",
                "module\nimport CslibFrontier.A\nimport CslibFrontier.A\n\ntheorem t : True := trivial\n",
                [(3, "duplicate_import", "CslibFrontier.A")],
                "duplicate `import CslibFrontier.A` (already imported on line 2",
            ),
            (
                "exact_public",
                "module\npublic import CslibFrontier.A\npublic import CslibFrontier.A\n\ntheorem t : True := trivial\n",
                [(3, "duplicate_import", "CslibFrontier.A")],
                "duplicate `public import CslibFrontier.A` (already imported on line 2",
            ),
            (
                "exact_private_and_plain",
                "module\nprivate import CslibFrontier.A\nimport CslibFrontier.A\n\ntheorem t : True := trivial\n",
                [(3, "duplicate_import", "CslibFrontier.A")],
                "duplicate `import CslibFrontier.A` (already imported on line 2",
            ),
            (
                "exact_meta",
                "module\nmeta import CslibFrontier.A\nmeta import CslibFrontier.A\n\ntheorem t : True := trivial\n",
                [(3, "duplicate_import", "CslibFrontier.A")],
                "duplicate `meta import CslibFrontier.A` (already imported on line 2",
            ),
            (
                "public_subsumes_plain_after",
                "module\npublic import CslibFrontier.A\nimport CslibFrontier.A\n\ntheorem t : True := trivial\n",
                [(3, "duplicate_import", "CslibFrontier.A")],
                "redundant `import CslibFrontier.A` is subsumed by `public import CslibFrontier.A` on line 2",
            ),
            (
                "public_subsumes_plain_before",
                "module\nimport CslibFrontier.A\npublic import CslibFrontier.A\n\ntheorem t : True := trivial\n",
                [(2, "duplicate_import", "CslibFrontier.A")],
                "redundant `import CslibFrontier.A` is subsumed by `public import CslibFrontier.A` on line 3",
            ),
            (
                "import_all_subsumes_plain_before",
                "module\nimport CslibFrontier.A\nimport all CslibFrontier.A\n\ntheorem t : True := trivial\n",
                [(2, "duplicate_import", "CslibFrontier.A")],
                "redundant `import CslibFrontier.A` is subsumed by `import all CslibFrontier.A` on line 3",
            ),
            (
                "import_all_subsumes_plain_after",
                "module\nimport all CslibFrontier.A\nimport CslibFrontier.A\n\ntheorem t : True := trivial\n",
                [(3, "duplicate_import", "CslibFrontier.A")],
                "redundant `import CslibFrontier.A` is subsumed by `import all CslibFrontier.A` on line 2",
            ),
            (
                "public_meta_subsumes_meta",
                "module\nmeta import CslibFrontier.A\npublic meta import CslibFrontier.A\n\ntheorem t : True := trivial\n",
                [(2, "duplicate_import", "CslibFrontier.A")],
                "redundant `meta import CslibFrontier.A` is subsumed by `public meta import CslibFrontier.A` on line 3",
            ),
            (
                "meta_all_subsumes_meta",
                "module\nmeta import all CslibFrontier.A\nmeta import CslibFrontier.A\n\ntheorem t : True := trivial\n",
                [(3, "duplicate_import", "CslibFrontier.A")],
                "redundant `meta import CslibFrontier.A` is subsumed by `meta import all CslibFrontier.A` on line 2",
            ),
            (
                "line_wrapped_subsumed",
                "module\npublic import\n  CslibFrontier.A\nimport CslibFrontier.A\n\ntheorem t : True := trivial\n",
                [(4, "duplicate_import", "CslibFrontier.A")],
                "subsumed by `public import CslibFrontier.A` on line 2",
            ),
        ]
        for label, text, expected, snippet in cases:
            with self.subTest(label=label):
                found = self.check(text)
                self.assertEqual([(f.line, f.kind, f.name) for f in found], expected)
                self.assertIn(snippet, found[0].detail)

    def test_format_summary_includes_duplicate_import_count_only_when_nonzero(self) -> None:
        clean_summary = cdc.format_summary([], 5)
        self.assertEqual(
            clean_summary,
            "Scanned 5 file(s): 0 orphaned private declaration(s), 0 unused tactic import(s).",
        )
        dup_finding = cdc.Finding("CslibFrontier/A.lean", 3, "duplicate_import", "M", "dup")
        dup_summary = cdc.format_summary([dup_finding], 5)
        self.assertIn(
            "0 orphaned private declaration(s), 0 unused tactic import(s), 1 duplicate/subsumed import(s).",
            dup_summary,
        )


class LineWrappedHeaderAndOverlapTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name)

    def write(self, rel: str, text: str) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def test_line_wrapped_and_private_imports_parsed_completely(self) -> None:
        self.write(
            "CslibFrontier/Base.lean",
            "module\npublic section\nnamespace Demo\ndef x : Nat := 1\nend Demo\n",
        )
        # Wrapped `public import` inside a pure-lemma module must NOT truncate classification.
        self.write(
            "CslibFrontier/WrappedPure.lean",
            "module\n"
            "public import\n"
            "  CslibFrontier.Base\n"
            "private import Mathlib.Data.Nat.Basic\n\n"
            "public section\n"
            "theorem wrapped_lem : True := trivial\n",
        )
        self.write(
            "CslibFrontier/UnusedLeaf.lean",
            "module\npublic import CslibFrontier.Base\npublic section\ntheorem unused_lem : True := trivial\n",
        )
        # Client with line-wrapped `public import` followed by `private import` and unused pure import.
        self.write(
            "CslibFrontier/Client.lean",
            "module\n"
            "public import\n"
            "  CslibFrontier.Base\n"
            "public import\n"
            "  CslibFrontier.WrappedPure\n"
            "private import CslibFrontier.UnusedLeaf\n\n"
            "theorem t : True := wrapped_lem\n",
        )
        # Line-wrapped import-only hub must still be recognized as a hub (0 findings).
        self.write(
            "CslibFrontier/WrappedHub.lean",
            "module\npublic import\n  CslibFrontier.WrappedPure\n",
        )
        # Both `module\nprelude` and `prelude\nmodule` must be rejected by `_iter_header_imports`.
        self.assertEqual(cdc._iter_header_imports("module\nprelude\npublic import Foo\n")[0], False)
        self.assertEqual(cdc._iter_header_imports("prelude\nmodule\npublic import Foo\n")[0], False)

        idx = cdc.ModuleIndex(self.root)
        wp = idx.pure_lemma_info("CslibFrontier.WrappedPure")
        self.assertIsNotNone(wp)
        assert wp is not None
        self.assertEqual(wp.pub_imports, ("CslibFrontier.Base",))

        found = cdc.scan_tree(
            self.root,
            ["CslibFrontier/Client.lean", "CslibFrontier/WrappedHub.lean"],
            parallel=False,
            check_private=False,
            check_imports=False,
            check_pure_imports=True,
            module_index=idx,
        )
        self.assertEqual(
            [(f.path, f.kind, f.name) for f in found],
            [
                ("CslibFrontier/Client.lean", "public_pure_import", "CslibFrontier.WrappedPure"),
                ("CslibFrontier/Client.lean", "pure_import", "CslibFrontier.UnusedLeaf"),
            ],
        )

    def test_parse_header_stops_before_doc_comments_matching_select_guide(self) -> None:
        # Doc comments (`/-!`, `/--` excluding `/---`) begin the body; they must NOT be skipped
        # when checking for `prelude` or computing `body_off`.
        self.assertEqual(cdc._parse_header("/-! Doc -/\nprelude\n"), (False, False, [], 0))
        self.assertEqual(cdc._parse_header("module\n/-! Doc -/\nprelude\n"), (True, False, [], 6))
        self.assertEqual(cdc._parse_header("module\n/-- Doc -/\nprelude\n"), (True, False, [], 6))
        # Ordinary block comments (`/- ... -/`) and `/---` dividers ARE header comments.
        is_mod, has_pre, imps, body_off = cdc._parse_header("module\n/--- divider ---/\nprelude\n")  # type: ignore[misc]
        self.assertEqual((is_mod, has_pre, imps), (True, True, []))
        self.assertEqual(body_off, len("module\n/--- divider ---/\nprelude"))
        is_mod2, has_pre2, imps2, _ = cdc._parse_header("module\n/- note -/\nprelude\n")  # type: ignore[misc]
        self.assertEqual((is_mod2, has_pre2, imps2), (True, True, []))

    def test_find_matched_pure_refs_nested_and_differential_fuzz_parity(self) -> None:
        cands = {
            "CslibFrontier.M0": cdc.PureLemmaInfo(("lem0",), (), frozenset()),
            "CslibFrontier.A": cdc.PureLemmaInfo(("lemA",), (), frozenset()),
            "CslibFrontier.A.B": cdc.PureLemmaInfo(("lemAB",), (), frozenset()),
            "CslibFrontier.B": cdc.PureLemmaInfo(("lemB",), (), frozenset()),
            "CslibFrontier.Rényi": cdc.PureLemmaInfo(("r_lem!", "q_lem?"), (), frozenset()),
        }

        def exact_ref_matches(body: str) -> set[str]:
            hit: set[str] = set()
            for mod, info in cands.items():
                alts = "|".join(re.escape(n) for n in (*info.short_names, mod))
                pat = re.compile(
                    rf"(?<![{cdc._ADVISORY_ID_LOOKBEHIND}])(?:{alts})(?![{cdc._ADVISORY_ID_REST}])"
                )
                if pat.search(body):
                    hit.add(mod)
            return hit

        targeted = [
            "CslibFrontier.Foo.CslibFrontier.M0",
            "CslibFrontier.CslibFrontier.M0",
            "CslibFrontier.A!CslibFrontier.B",
            "CslibFrontier.A?CslibFrontier.B",
            "CslibFrontier.A.foo!CslibFrontier.B",
            "CslibFrontier.A.B!tail",
            "foo!CslibFrontier.A.B",
            "myCslibFrontier.M0",
            "CslibFrontier.A.CslibFrontier.A.B",
            "x!lem0 y?r_lem! z!q_lem? CslibFrontier.Rényi.extra",
            "CslibFrontier." * 40 + "M0",
        ]
        for snippet in targeted:
            with self.subTest(snippet=snippet):
                self.assertEqual(
                    cdc._find_matched_pure_refs(snippet, cands),
                    exact_ref_matches(snippet),
                )

        # Randomized differential fuzz against the exact reference regex (3,000 trials).
        rng = random.Random(20261208)
        atoms = [
            "CslibFrontier",
            "M0",
            "A",
            "B",
            "Foo",
            "Rényi",
            "lem0",
            "lemA",
            "lemB",
            "r_lem!",
            "q_lem?",
            "x",
            "my",
            "0",
        ]
        seps = [".", "!", "?", " ", "\n", "(", ")", "'", "_"]
        for _ in range(3000):
            pieces: list[str] = []
            for _ in range(rng.randint(2, 10)):
                pieces.append(rng.choice(atoms))
                pieces.append(rng.choice(seps))
            body = "".join(pieces)
            got = cdc._find_matched_pure_refs(body, cands)
            exp = exact_ref_matches(body)
            self.assertEqual(got, exp, msg=f"mismatch on {body!r}")

    def test_duplicate_import_overlap_in_pure_imports(self) -> None:
        self.write(
            "CslibFrontier/PureWithDep.lean",
            "module\npublic import Mathlib.OnlyHere\npublic section\n"
            "namespace PrivOnly\nprivate theorem secret : True := trivial\nend PrivOnly\n"
            "theorem pure_lem : True := trivial\n",
        )
        # `public import PureWithDep` + plain `import PureWithDep` where `PureWithDep` is unused:
        # `kept_fixed` retains `PureWithDep` via `public import`, so plain `import` IS covered and flagged.
        self.write(
            "CslibFrontier/OverlapUnused.lean",
            "module\npublic import CslibFrontier.PureWithDep\nimport CslibFrontier.PureWithDep\n\n"
            "open PrivOnly\ntheorem t : True := trivial\n",
        )
        # Same overlap with `import all` + plain `import`.
        self.write(
            "CslibFrontier/OverlapAll.lean",
            "module\nimport all CslibFrontier.PureWithDep\nimport CslibFrontier.PureWithDep\n\n"
            "theorem t : True := trivial\n",
        )
        # `public import PureWithDep` + `import PureWithDep` where `pure_lem` IS used in a proof
        # and `Mathlib.OnlyHere` is covered by another `public import`: `public_pure_lemma_imports`
        # advises removing (NOT demoting to plain `import`, which would create a duplicate).
        self.write(
            "CslibFrontier/OverlapProofOnly.lean",
            "module\npublic import Mathlib.OnlyHere\npublic import CslibFrontier.PureWithDep\n"
            "import CslibFrontier.PureWithDep\n\ntheorem t : True := pure_lem\n",
        )
        idx = cdc.ModuleIndex(self.root)
        unused_found = cdc.unused_pure_lemma_imports(
            (self.root / "CslibFrontier/OverlapUnused.lean").read_text(),
            "CslibFrontier/OverlapUnused.lean",
            idx,
        )
        self.assertEqual([(f.line, f.name) for f in unused_found], [(3, "CslibFrontier.PureWithDep")])

        all_found = cdc.unused_pure_lemma_imports(
            (self.root / "CslibFrontier/OverlapAll.lean").read_text(),
            "CslibFrontier/OverlapAll.lean",
            idx,
        )
        self.assertEqual([(f.line, f.name) for f in all_found], [(3, "CslibFrontier.PureWithDep")])

        pub_found = cdc.public_pure_lemma_imports(
            (self.root / "CslibFrontier/OverlapProofOnly.lean").read_text(),
            "CslibFrontier/OverlapProofOnly.lean",
            idx,
        )
        self.assertEqual([(f.line, f.name) for f in pub_found], [(3, "CslibFrontier.PureWithDep")])
        self.assertIn("a private import already exists", pub_found[0].detail)
        self.assertNotIn("demote to plain `import`", pub_found[0].detail)


class GitBatchRefAndRenameTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name)
        self.env = {**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
        self.git("init", "-q")
        self.git("config", "user.name", "Fixture")
        self.git("config", "user.email", "fixture@example.invalid")
        self.git("config", "diff.renames", "true")

    def git(self, *args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=self.root, env=self.env, text=True)

    def write(self, rel: str, text: str) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def run_main(self, *argv: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = cdc.main(list(argv), root=self.root)
        return code, out.getvalue(), err.getvalue()

    def test_read_git_batch_unicode_crlf_empty_missing_and_non_blob(self) -> None:
        self.write("CslibFrontier/Unicode.lean", "module\n-- ℕ ≤ → «quoted»\ndef x : ℕ := 0\n")
        self.write("CslibFrontier/Empty.lean", "")
        (self.root / "CslibFrontier/CrLf.lean").write_bytes(b"module\r\ndef a := 1\r\n")
        self.write("CslibFrontier/Space Name.lean", "module\ndef s := 2\n")
        self.git("add", ".")
        self.git("commit", "-qm", "init")
        head = self.git("rev-parse", "HEAD").strip()

        self.assertEqual(cdc._read_git_batch(self.root, []), [])
        specs = [
            f"{head}:CslibFrontier/Unicode.lean",
            f"{head}:CslibFrontier/Empty.lean",
            f"{head}:CslibFrontier/CrLf.lean",
            f"{head}:CslibFrontier/Space Name.lean",
            f"{head}:CslibFrontier/DoesNotExist.lean",
            f"{head}:CslibFrontier",  # tree object -> None
            head,  # commit object -> None
            f"{head}:bad\nspec",  # invalid spec with newline -> None
        ]
        res = cdc._read_git_batch(self.root, specs)
        self.assertEqual(res[0], "module\n-- ℕ ≤ → «quoted»\ndef x : ℕ := 0\n")
        self.assertEqual(res[1], "")
        self.assertEqual(res[2], "module\ndef a := 1\n")
        self.assertEqual(res[3], "module\ndef s := 2\n")
        self.assertIsNone(res[4])
        self.assertIsNone(res[5])
        self.assertIsNone(res[6])
        self.assertIsNone(res[7])

    def test_find_import_all_targets_at_ref_batches_without_git_show(self) -> None:
        self.write("RootFile.lean", "module\nimport all CslibFrontier.RootTarget\n")
        self.write("CslibFrontier/ClientA.lean", "module\nimport all CslibFrontier.TargetA\n")
        self.write("CslibFrontierTests/ClientB.lean", "module\nimport all CslibFrontier.TargetB\n")
        self.git("add", ".")
        self.git("commit", "-qm", "init")
        head = self.git("rev-parse", "HEAD").strip()

        orig_git = cdc.ccf.git
        git_cmds: list[tuple[str, ...]] = []

        def spy_git(root: pathlib.Path, *args: str) -> subprocess.CompletedProcess:
            git_cmds.append(args)
            return orig_git(root, *args)

        with mock.patch.object(cdc.ccf, "git", side_effect=spy_git):
            found = cdc._find_import_all_targets_at_ref(self.root, head, None, advisory=False)
            found_adv = cdc._find_import_all_targets_at_ref(self.root, head, None, advisory=True)
        expected = {"CslibFrontier.RootTarget", "CslibFrontier.TargetA", "CslibFrontier.TargetB"}
        self.assertEqual(found, expected)
        self.assertEqual(found_adv, expected)
        # Must NOT spawn per-file `git show` subprocesses!
        self.assertFalse(any(cmd and cmd[0] == "show" for cmd in git_cmds))

    def test_ref_flag_audits_committed_revision_independent_of_working_tree(self) -> None:
        self.write(
            "CslibFrontier/Leaf.lean",
            "module\npublic section\ntheorem leaf_lem : True := trivial\n",
        )
        self.write(
            "CslibFrontier/Mod.lean",
            "module\npublic import CslibFrontier.Init\n\n"
            "private theorem old_dead : True := trivial\n"
            "theorem live : True := trivial\n",
        )
        self.write(
            "CslibFrontierTests/ModTest.lean",
            "module\nprivate def old_test_dead : Nat := 1\n"
            "private theorem ok_test : True := trivial\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        base_sha = self.git("rev-parse", "HEAD").strip()
        self.git("update-ref", "refs/remotes/origin/main", base_sha)

        self.git("checkout", "-qb", "pr-branch")
        self.write(
            "CslibFrontier/Mod.lean",
            "module\npublic import CslibFrontier.Init\nimport CslibFrontier.Init\n"
            "import CslibFrontier.Leaf\n\n"
            "private theorem old_dead : True := trivial\n"
            "private theorem new_dead : True := trivial\n"
            "theorem live : True := trivial\n",
        )
        self.write(
            "CslibFrontierTests/ModTest.lean",
            "module\nprivate def old_test_dead : Nat := 1\n"
            "private def new_test_dead : Nat := 2\n"
            "private theorem ok_test : True := trivial\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "pr changes")
        pr_sha = self.git("rev-parse", "HEAD").strip()

        # Switch back to base AND dirty the working tree with unrelated dead code.
        self.git("checkout", "-q", base_sha)
        self.write(
            "CslibFrontier/DirtyUnrelated.lean",
            "module\nprivate theorem dirty_only : True := trivial\n",
        )

        # `--base origin/main --ref <pr_sha>` audits ONLY the committed PR, ignoring dirty WT.
        code, out, err = self.run_main("--base", "origin/main", "--ref", pr_sha)
        self.assertEqual(code, 1)
        self.assertIn("old_dead", out)
        self.assertIn("old_test_dead", out)
        self.assertIn("new_dead", err)
        self.assertIn("new_test_dead", err)
        self.assertIn("subsumed by `public import CslibFrontier.Init`", err)
        self.assertNotIn("dirty_only", out + err)

        # `--pure-imports --base origin/main --ref <pr_sha>` also works read-only.
        p_code, p_out, p_err = self.run_main(
            "--pure-imports", "--base", "origin/main", "--ref", pr_sha
        )
        self.assertEqual((p_code, p_err), (0, ""))
        self.assertIn("CslibFrontier.Leaf", p_out)

        # `--report --ref`, `--all --ref`, and `--list --ref` inspect the committed tree.
        rep_code, rep_out, _ = self.run_main("--report", "--ref", pr_sha)
        self.assertEqual(rep_code, 0)
        self.assertIn("new_dead", rep_out)
        self.assertNotIn("dirty_only", rep_out)

        all_code, all_out, _ = self.run_main("--all", "--ref", pr_sha)
        self.assertEqual(all_code, 1)
        self.assertIn("new_test_dead", all_out)

        lst_code, lst_out, _ = self.run_main("--list", "CslibFrontierTests", "--ref", pr_sha)
        self.assertEqual(lst_code, 0)
        self.assertIn("new_test_dead", lst_out)
        self.assertNotIn("new_dead", lst_out)

        # Invalid `--ref` exits non-zero cleanly.
        with self.assertRaises(SystemExit):
            self.run_main("--base", "origin/main", "--ref", "no-such-ref-xyz")

    def test_git_mv_rename_preserves_preexisting_findings_and_catches_new_ones(self) -> None:
        self.write(
            "CslibFrontier/Old.lean",
            "module\npublic import CslibFrontier.Init\nimport CslibFrontier.Init\n"
            "import Mathlib.Tactic.Ring\n\n"
            "private theorem old_dead : True := trivial\n"
            "theorem live_a : True := trivial\n"
            "theorem live_b : True := trivial\n"
            "theorem live_c : True := trivial\n"
            "theorem live_d : True := trivial\n",
        )
        self.write(
            "CslibFrontier/WasAllExempt.lean",
            "module\nprivate theorem hidden_dead : True := trivial\n"
            "theorem keep1 : True := trivial\n"
            "theorem keep2 : True := trivial\n",
        )
        self.write(
            "CslibFrontierTests/AllUser.lean",
            "module\nimport all CslibFrontier.WasAllExempt\nexample : True := trivial\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        base_sha = self.git("rev-parse", "HEAD").strip()
        self.git("update-ref", "refs/remotes/origin/main", base_sha)

        # Pure `git mv` (staged): all 3 pre-existing findings stay non-blocking notes!
        self.git("mv", "CslibFrontier/Old.lean", "CslibFrontier/New.lean")
        code_staged, out_staged, err_staged = self.run_main("--base", "origin/main")
        self.assertEqual((code_staged, err_staged), (0, ""))
        self.assertIn("Note: 3 pre-existing dead-code finding(s)", out_staged)
        self.assertIn("old_dead", out_staged)
        self.assertIn("Mathlib.Tactic.Ring", out_staged)

        # Committed rename + 1 brand-new dead private: pre-existing stays Note, new blocks!
        self.write(
            "CslibFrontier/New.lean",
            "module\npublic import CslibFrontier.Init\nimport CslibFrontier.Init\n"
            "import Mathlib.Tactic.Ring\n\n"
            "private theorem old_dead : True := trivial\n"
            "private theorem brand_new_dead : True := trivial\n"
            "theorem live_a : True := trivial\n"
            "theorem live_b : True := trivial\n"
            "theorem live_c : True := trivial\n"
            "theorem live_d : True := trivial\n",
        )
        self.git("add", "CslibFrontier/New.lean")
        self.git("commit", "-qm", "rename with new dead decl")
        pr_sha = self.git("rev-parse", "HEAD").strip()
        code_new, out_new, err_new = self.run_main("--base", "origin/main", "--ref", pr_sha)
        self.assertEqual(code_new, 1)
        self.assertIn("old_dead", out_new)
        self.assertIn("brand_new_dead", err_new)
        self.assertNotIn("old_dead", err_new)

        # Renaming a file that was `import all`-exempt at base while removing `import all`
        # must expose `hidden_dead` as a NEW blocking error (using base_rel module name!).
        self.git("mv", "CslibFrontier/WasAllExempt.lean", "CslibFrontier/NowUnexempt.lean")
        self.write("CslibFrontierTests/AllUser.lean", "module\nexample : True := trivial\n")
        self.git("add", ".")
        self.git("commit", "-qm", "rename and drop import all")
        pr2_sha = self.git("rev-parse", "HEAD").strip()
        code_ex, _, err_ex = self.run_main("--base", "origin/main", "--ref", pr2_sha)
        self.assertEqual(code_ex, 1)
        self.assertIn("hidden_dead", err_ex)

    def test_duplicate_import_multiset_ratchet_catches_additional_duplicate(self) -> None:
        # Base already has 1 subsumed duplicate of `CslibFrontier.Init`.
        self.write(
            "CslibFrontier/MultiDup.lean",
            "module\npublic import CslibFrontier.Init\nimport CslibFrontier.Init\n\n"
            "theorem live : True := trivial\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "base with one duplicate")
        base_sha = self.git("rev-parse", "HEAD").strip()
        self.git("update-ref", "refs/remotes/origin/main", base_sha)

        # PR adds a SECOND duplicate `import CslibFrontier.Init`: must report 1 pre-existing + 1 new!
        self.write(
            "CslibFrontier/MultiDup.lean",
            "module\npublic import CslibFrontier.Init\nimport CslibFrontier.Init\n"
            "import CslibFrontier.Init\n\n"
            "theorem live : True := trivial\n",
        )
        new_f, pre_f, _ = cdc.check_against_base(self.root, "origin/main")
        self.assertEqual([(f.kind, f.name) for f in pre_f], [("duplicate_import", "CslibFrontier.Init")])
        self.assertEqual([(f.kind, f.name) for f in new_f], [("duplicate_import", "CslibFrontier.Init")])
        code, out, err = self.run_main("--base", "origin/main")
        self.assertEqual(code, 1)
        self.assertIn("Note: 1 pre-existing dead-code finding(s)", out)
        self.assertIn("ERROR: CslibFrontier/MultiDup.lean:4:", err)


class LinearScalingRegressionTests(unittest.TestCase):
    @staticmethod
    def _min_cpu_time(fn: object, repeats: int = 3) -> float:
        best = float("inf")
        for _ in range(repeats):
            t0 = time.process_time()
            fn()  # type: ignore[operator]
            best = min(best, time.process_time() - t0)
        return best

    def test_orphaned_private_decls_scales_linearly_4k_16k_64k(self) -> None:
        for mode in ("dead", "used_at_end", "bang_adversarial"):
            with self.subTest(mode=mode):
                times: list[float] = []
                for k in (100, 400, 1600):
                    if mode == "dead":
                        text = "module\n" + "".join(
                            f"private theorem p_{i} : True := trivial\n" for i in range(k)
                        )
                    elif mode == "used_at_end":
                        text = (
                            "module\n"
                            + "".join(f"private def p_{i} : Nat := {i}\n" for i in range(k))
                            + "def all := "
                            + " + ".join(f"p_{i}" for i in range(k))
                            + "\n"
                        )
                    else:
                        text = (
                            "module\n"
                            + "".join(f"private def p_{i} : Nat := {i}\n" for i in range(k))
                            + "def s := "
                            + ("!a" * (k * 20))
                            + "\n"
                        )
                    found: list[cdc.Finding] = []

                    def run(src: str = text) -> None:
                        nonlocal found
                        found = cdc.orphaned_private_decls(src, "CslibFrontier/Bench.lean")

                    times.append(self._min_cpu_time(run))
                    if mode == "dead":
                        self.assertEqual(len(found), k)
                    elif mode == "used_at_end":
                        self.assertEqual(found, [])
                # Old O(K * N) code took ~3.5s at k=1600 with ~9x 4x-step growth; linear is ~20ms (~4x).
                self.assertLess(times[2], 0.25)
                self.assertLess(times[2] / max(times[1], 1e-4), 7.0)

    def test_pure_lemma_imports_scale_linearly_m_20_80_320(self) -> None:
        for fn_name in ("unused_pure_lemma_imports", "public_pure_lemma_imports"):
            with self.subTest(fn=fn_name):
                times: list[float] = []
                for m in (20, 80, 320):
                    pub_map: dict[str, tuple[str, ...]] = {
                        f"CslibFrontier.B{k}": () for k in range(5)
                    }
                    pure_map: dict[str, cdc.PureLemmaInfo | None] = {
                        f"CslibFrontier.B{k}": None for k in range(5)
                    }
                    pub_ns = {
                        f"CslibFrontier.B{k}": (
                            frozenset({f"Ns{i}" for i in range(m)}) if k == 0 else frozenset()
                        )
                        for k in range(5)
                    }
                    for i in range(m):
                        mod = f"CslibFrontier.L{i}"
                        deps = tuple(f"CslibFrontier.B{k}" for k in range(5))
                        pub_map[mod] = deps
                        pure_map[mod] = cdc.PureLemmaInfo(
                            short_names=(f"lem_{i}",),
                            pub_imports=deps,
                            namespaces=frozenset({f"Ns{i}"}),
                        )
                        pub_ns[mod] = frozenset({f"Ns{i}"})
                    idx = cdc.ModuleIndex(
                        cdc.ROOT, preloaded_pub=pub_map, preloaded_pure=pure_map
                    )
                    idx._pub_ns_cache.update(pub_ns)
                    prefix = "public import " if fn_name == "public_pure_lemma_imports" else "import "
                    hdr = (
                        "module\n"
                        + "".join(f"{prefix}CslibFrontier.B{k}\n" for k in range(5))
                        + "".join(f"{prefix}CslibFrontier.L{i}\n" for i in range(m))
                    )
                    open_line = "open " + " ".join(f"Ns{i}" for i in range(m)) + "\n"
                    text = hdr + "\n" + open_line + "theorem t : True := trivial\n"
                    fn = getattr(cdc, fn_name)
                    found: list[cdc.Finding] = []

                    def run(f: object = fn, src: str = text, mi: cdc.ModuleIndex = idx) -> None:
                        nonlocal found
                        found = f(src, "CslibFrontier/Client.lean", mi)  # type: ignore[operator]

                    times.append(self._min_cpu_time(run))
                    self.assertEqual(len(found), m)
                # Old O(M^2 * C) code took ~170ms at m=320 with ~13x growth; linear is ~8ms (~3.8x).
                self.assertLess(times[2], 0.15)
                self.assertLess(times[2] / max(times[1], 1e-4), 7.0)


if __name__ == "__main__":
    unittest.main()
