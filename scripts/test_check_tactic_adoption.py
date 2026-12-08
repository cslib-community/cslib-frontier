"""Unit tests for scripts/check_tactic_adoption.py."""

from __future__ import annotations

import contextlib
import io
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_tactic_adoption as cta  # noqa: E402

HEADER = "module\n-- upstream: candidate\n\npublic import CslibFrontier.Init\n\npublic section\n\n"


def rules(
    path: str,
    text: str,
    ranges: list[tuple[int, int]] | None = None,
    *,
    exemptions: cta.ClosureExemptions | None = None,
) -> list[str]:
    return [f.rule for f in cta.scan_file(path, text, ranges, exemptions=exemptions)]


class RuleTests(unittest.TestCase):
    def test_polytime_bypass(self) -> None:
        body = (
            "theorem p : True := by\n"
            "  have h1 := ComputableInPolyTime.comp f g\n"
            "  have h2 := ComputableInPolyTime.prod f g\n"
            "  have h3 := ComputableInPolyTime.fst\n"
            "  trivial\n"
        )
        self.assertEqual(rules("CslibFrontier/Crypto/Foo.lean", HEADER + body), ["polytime-bypass"])

        # Only 2 calls does not trigger.
        two_calls = (
            "theorem p : True := by\n"
            "  have h1 := ComputableInPolyTime.comp f g\n"
            "  have h2 := ComputableInPolyTime.snd\n"
            "  trivial\n"
        )
        self.assertEqual(rules("CslibFrontier/Crypto/Foo.lean", HEADER + two_calls), [])

        # Importing PolyTime, PPT, or RealizePPT suppresses.
        with_pt = HEADER + "import CslibFrontier.Tactic.PolyTime\n\n" + body
        with_ppt = HEADER + "import CslibFrontier.Tactic.PPT\n\n" + body
        with_rppt = HEADER + "public import CslibFrontier.Tactic.RealizePPT\n\n" + body
        self.assertEqual(rules("CslibFrontier/Crypto/Foo.lean", with_pt), [])
        self.assertEqual(rules("CslibFrontier/Crypto/Foo.lean", with_ppt), [])
        self.assertEqual(rules("CslibFrontier/Crypto/Foo.lean", with_rppt), [])

        # Self-exempt directories and transitive import closure of PolyTime/RealizePPT.
        for exempt_path in (
            "CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Core.lean",
            "CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/PolyTimeLoops.lean",
            "CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/Oracle/Iteration.lean",
            "CslibFrontier/Tactic/PolyTime.lean",
            "CslibFrontier/Tactic/PolyTime/Extra.lean",
        ):
            with self.subTest(path=exempt_path):
                self.assertEqual(rules(exempt_path, HEADER + body), [])

    def test_cast_linarith_bypass(self) -> None:
        exact_mod = (
            "theorem t (a b : Nat) (h : a ≤ b) : (a : ℝ) ≤ b := by\n"
            "  have h1 : (a : ℝ) ≤ b := by exact_mod_cast h\n"
            "  linarith\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Area/A.lean", HEADER + exact_mod), ["cast-linarith-bypass"]
        )

        # Within 3 lines with nlinarith -> suggests cast_nlinarith.
        exact_mod_3 = (
            "theorem t (a b : Nat) (h : a ≤ b) : (a : ℝ) ≤ b := by\n"
            "  have h1 : (a : ℝ) ≤ b := by exact_mod_cast h\n"
            "  have h2 : True := trivial\n"
            "  have h3 : True := trivial\n"
            "  nlinarith\n"
        )
        hits = cta.scan_file("CslibFrontier/Area/A.lean", HEADER + exact_mod_3)
        self.assertEqual([h.rule for h in hits], ["cast-linarith-bypass"])
        self.assertIn("cast_nlinarith", hits[0].message)

        # 4 lines apart does not trigger.
        exact_mod_4 = (
            "theorem t (a b : Nat) (h : a ≤ b) : (a : ℝ) ≤ b := by\n"
            "  have h1 : (a : ℝ) ≤ b := by exact_mod_cast h\n"
            "  have h2 : True := trivial\n"
            "  have h3 : True := trivial\n"
            "  have h4 : True := trivial\n"
            "  linarith\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + exact_mod_4), [])

        # push_cast immediately before linarith (next line or same line with `;`).
        push_next = "theorem t (x : ℝ) : x ≤ x := by\n  push_cast\n  linarith\n"
        push_same = "theorem t (x : ℝ) : x ≤ x := by\n  push_cast; nlinarith\n"
        push_args = "theorem t (x : ℝ) : x ≤ x := by\n  push_cast [ha]\n  linarith\n"
        push_separated = "theorem t (x : ℝ) : x ≤ x := by\n  push_cast\n  ring_nf\n  linarith\n"
        already_cast = "theorem t (x : ℝ) : x ≤ x := by\n  push_cast\n  cast_linarith\n"
        self.assertEqual(
            rules("CslibFrontier/Area/A.lean", HEADER + push_next), ["cast-linarith-bypass"]
        )
        self.assertEqual(
            rules("CslibFrontier/Area/A.lean", HEADER + push_same), ["cast-linarith-bypass"]
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + push_args), [])
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + push_separated), [])
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + already_cast), [])

        # Non-field (ℤ / ℝ≥0∞), `exact_mod_cast (... by nlinarith)`, `≠`, and `calc` steps are ignored.
        int_only = (
            "theorem t (a b : ℕ) (h : a ≤ b) : (a : ℤ) ≤ b := by\n"
            "  have h1 : (a : ℤ) ≤ b := by exact_mod_cast h\n"
            "  nlinarith\n"
        )
        inline_arg = (
            "theorem t (a b : ℕ) : (a : ℝ≥0∞) ≤ b := by\n"
            "  exact_mod_cast (Nat.sub_le _ _).trans (by nlinarith [h])\n"
        )
        neq_field_simp = (
            "theorem t (M : ℕ) (hM : 0 < M) : (M : ℝ) / M = 1 := by\n"
            "  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'\n"
            "  field_simp; linarith\n"
        )
        calc_step = (
            "theorem t (d m : ℕ) (h : d ≤ m) : (d : ℝ) ≤ 2 * m := by\n"
            "  calc (d : ℝ) ≤ m := by exact_mod_cast h\n"
            "    _ ≤ 2 * m := by linarith\n"
        )
        cast_down = (
            "theorem t (a b : ℕ) (h : (a : ℝ) < b) : a < b := by\n"
            "  have hab : a < b := by exact_mod_cast (show (a : ℝ) < b by linarith)\n"
            "  have h2 : (0 : ℝ) < 1 := by linarith\n"
            "  exact hab\n"
        )
        # Closed deeper subproof `push_cast; rfl` before outer `linarith` (PolynomialWitness:1482).
        nested_push_rfl = (
            "theorem t (n : ℕ) (hdiv_eq : (n : ℝ) ≤ 10) : (n : ℝ) ≤ 20 := by\n"
            "  have h2 : (n : ℝ) = (n : ℝ) := by\n"
            "    simp only [n]; push_cast; rfl\n"
            "  linarith [hdiv_eq]\n"
        )
        # Closed `have ... := by push_cast; ring` before outer `nlinarith` (SAT:1486).
        closed_push_ring = (
            "theorem t (a b : ℕ) (h : (a : ℝ) + b ≤ 5) : ((a + b : ℕ) : ℝ) ≤ 5 := by\n"
            "  have hsum : ((a + b : ℕ) : ℝ) = (a : ℝ) + b := by push_cast; ring\n"
            "  nlinarith [hsum, h]\n"
        )
        # Deeper inline `(by exact_mod_cast ...)` inside `rw [...]` before outer `linarith` (OuterGame:218).
        inline_emc_rw = (
            "theorem t (V n : ℕ) (hV : 0 < V) (hce : (0 : ℝ) ≤ 1) : (0 : ℝ) ≤ 2 := by\n"
            "  have hkv : (1 : ℝ) = 1 := by\n"
            "    rw [Real.logb_mul (by exact_mod_cast hV.ne')\n"
            "      (pow_pos (by exact_mod_cast hV) n).ne']\n"
            "    rfl\n"
            "  exact hce.trans (by rw [hkv]; linarith)\n"
        )
        # `hname` consumed before an inline `(by ...; linarith)` (VisitCount:225-226).
        hname_used_before_inline_lin = (
            "theorem t (d : ℕ) (ρ : ℝ) (hd0 : d ≤ 1) (hρ : 1 < 32 * ρ) : (d : ℝ) < (32 * ρ) ^ 2 := by\n"
            "  · have hd : (d : ℝ) ≤ 1 := by\n"
            "      exact_mod_cast hd0\n"
            "    exact hd.trans_lt (Real.one_lt_rpow (by change 1 < 32 * ρ; linarith) (by positivity))\n"
        )
        # Deeper nested closed `have ... := by exact_mod_cast` before outer `linarith`.
        deeper_closed_have_emc = (
            "theorem t (a b : ℕ) (h : a ≤ b) : (0 : ℝ) ≤ 1 := by\n"
            "  have houter : (0 : ℝ) ≤ 1 := by\n"
            "    have hinner : (a : ℝ) ≤ b := by\n"
            "      exact_mod_cast h\n"
            "    exact zero_le_one\n"
            "  linarith\n"
        )
        for src in (
            int_only,
            inline_arg,
            neq_field_simp,
            calc_step,
            cast_down,
            nested_push_rfl,
            closed_push_ring,
            inline_emc_rw,
            hname_used_before_inline_lin,
            deeper_closed_have_emc,
        ):
            with self.subTest(src=src.splitlines()[1]):
                self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + src), [])

        # Leading bullet `· push_cast` matching effective proof indent still triggers.
        bullet_push = (
            "theorem t (x : ℝ) : x ≤ x := by\n"
            "  · push_cast\n"
            "    linarith\n"
        )
        # Multi-line `have` wrapping across lines before `exact_mod_cast` still triggers.
        multiline_have_emc = (
            "theorem t (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b := by\n"
            "  have hab :\n"
            "      (a : ℝ) ≤ b := by\n"
            "    exact_mod_cast h\n"
            "  linarith\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Area/A.lean", HEADER + bullet_push), ["cast-linarith-bypass"]
        )
        self.assertEqual(
            rules("CslibFrontier/Area/A.lean", HEADER + multiline_have_emc),
            ["cast-linarith-bypass"],
        )

        # Same-line `push_cast; linarith` followed by another `linarith` does not double-report.
        two_goals = (
            "theorem t (x : ℝ) : x ≤ x := by\n"
            "  · push_cast; linarith\n"
            "  · linarith\n"
        )
        self.assertEqual(len(cta.scan_file("CslibFrontier/Area/A.lean", HEADER + two_goals)), 1)

        # Self-exempt file.
        self.assertEqual(rules("CslibFrontier/Tactic/LinarithCast.lean", HEADER + exact_mod), [])

    def test_pmf_bypass(self) -> None:
        swap_code = (
            "theorem t : True := by\n"
            "  rw [PMF.bind_comm]\n"
            "  exact congrArg (PMF.bind p) rfl\n"
        )
        hits = cta.scan_file("CslibFrontier/Crypto/A.lean", HEADER + swap_code)
        self.assertEqual([h.rule for h in hits], ["pmf-bypass"])
        self.assertIn("pmf_swap", hits[0].message)

        only_comm = "theorem t : True := by\n  rw [PMF.bind_comm]\n"
        self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + only_comm), [])

        norm_code = (
            "theorem t : True := by\n"
            "  simp only [PMF.bind_bind,\n"
            "    PMF.bind_map]\n"
        )
        hits2 = cta.scan_file("CslibFrontier/Crypto/A.lean", HEADER + norm_code)
        self.assertEqual([h.rule for h in hits2], ["pmf-bypass"])
        self.assertIn("pmf_norm", hits2[0].message)

        only_one_simp = "theorem t : True := by\n  simp only [PMF.bind_bind]\n"
        self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + only_one_simp), [])

        # Self-exempt closure files.
        self.assertEqual(rules("CslibFrontier/Languages/Probabilistic/Norm.lean", HEADER + norm_code), [])
        self.assertEqual(rules("CslibFrontier/Tactic/PMFSwap.lean", HEADER + swap_code), [])

    def test_finset_card_bypass(self) -> None:
        code = (
            "theorem t : True := by\n"
            "  have h1 := Finset.card_union_add_card_inter s t\n"
            "  have h2 := Finset.card_le_card hsub\n"
            "  omega\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + code), ["finset-card-bypass"])

        one_lemma = (
            "theorem t : True := by\n"
            "  have h1 := Finset.card_le_card hsub\n"
            "  omega\n"
        )
        no_omega = (
            "theorem t : True := by\n"
            "  have h1 := Finset.card_union_add_card_inter s t\n"
            "  have h2 := Finset.card_le_card hsub\n"
            "  exact h1\n"
        )
        across_branch = (
            "theorem t : True := by\n"
            "  · have h1 := Finset.card_le_card hsub\n"
            "    exact h1\n"
            "  · have h2 := Finset.card_union_le s t\n"
            "    omega\n"
        )
        cast_sub_only = (
            "theorem t : True := by\n"
            "  rw [Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hy, Nat.cast_sub (by omega)]\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + one_lemma), [])
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + no_omega), [])
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + across_branch), [])
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + cast_sub_only), [])
        self.assertEqual(rules("CslibFrontier/Tactic/FinsetCard.lean", HEADER + code), [])

    def test_eqvgen_induction(self) -> None:
        code = (
            "theorem t (h : Relation.EqvGen r a b) : f a = f b := by\n"
            "  induction h with\n"
            "  | rel _ _ hr => exact hr\n"
            "  | refl _ => rfl\n"
            "  | symm _ _ _ ih => exact ih.symm\n"
            "  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + code), ["eqvgen-induction"])

        # Non-trivial custom `trans` branch does not trigger.
        nontrivial = (
            "theorem t (h : Relation.EqvGen r a b) : P a b := by\n"
            "  induction h with\n"
            "  | rel _ _ hr => exact hr\n"
            "  | refl _ => rfl\n"
            "  | symm _ _ _ ih => exact ih.symm\n"
            "  | trans a b c hab hbc ih1 ih2 =>\n"
            "    have hb := helper hab\n"
            "    exact (ih1 hb).trans (ih2 hb)\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + nontrivial), [])

        missing_symm = (
            "theorem t (h : Foo a b) : f a = f b := by\n"
            "  induction h with\n"
            "  | rel _ _ hr => exact hr\n"
            "  | refl _ => rfl\n"
            "  | trans _ _ _ ih1 ih2 => exact ih1.trans ih2\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + missing_symm), [])

    def test_function_extend_handroll(self) -> None:
        code = (
            "def f (col : Fin n → C) (c : C) : Option (Fin n) :=\n"
            "  if h : ∃ i : Fin n, col i = c then some h.choose else none\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Area/A.lean", HEADER + code), ["function-extend-handroll"]
        )

        multiline = (
            "def f (col : Fin n → C) (c : C) : Option (Fin n) :=\n"
            "  if h : ∃ i : Fin n,\n"
            "      col i = c then\n"
            "    some h.choose\n"
            "  else none\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Area/A.lean", HEADER + multiline), ["function-extend-handroll"]
        )

        # False-positive shapes rejected by the tightened rule:
        bounded_mem = (
            "def f (ts : Finset Nat) (g : Nat → Nat) (x : Nat) : Nat :=\n"
            "  if h : ∃ t ∈ ts, g t = x then h.choose else 0\n"
        )
        const_rhs = (
            "def f (g : Nat → Nat) : Nat :=\n"
            "  if h : ∃ i, g i = 0 then h.choose else 0\n"
        )
        conjunction = (
            "def f (g : Nat → Nat) (a y : Nat) : Nat :=\n"
            "  if h : ∃ v, a ≤ v ∧ g v = y then Classical.choose h else 0\n"
        )
        uses_proof_h = (
            "def f (e : Fin n → Nat) (q : Nat) : Nat :=\n"
            "  if hq : ∃ i : Fin n, e i = q then a ⟨Classical.choose hq, hmem q hq⟩ else 0\n"
        )
        no_eq = "def f (p : Nat → Prop) : Nat := if h : ∃ n, p n then h.choose else 0\n"
        no_choose = "def f (g : Nat → Nat) (y : Nat) : Bool := if h : ∃ x, g x = y then true else false\n"
        for src in (bounded_mem, const_rhs, conjunction, uses_proof_h, no_eq, no_choose):
            with self.subTest(src=src.splitlines()[0]):
                self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + src), [])

    def test_tactic_mode_def(self) -> None:
        code = (
            "def badDef (n : Nat) : Nat := by\n"
            "  exact n + 1\n"
            "def goodDef (n : Nat) : Nat := n + 1\n"
            "def defaultProof (h : True := by trivial) : Nat := 0\n"
            "abbrev okAbbrev : Nat := by exact 0\n"
            "instance okInst : Nonempty Nat := by exact ⟨0⟩\n"
            "theorem okThm : True := by trivial\n"
            "lemma okLem : True := by trivial\n"
        )
        hits = cta.scan_file("CslibFrontier/Area/A.lean", HEADER + code)
        self.assertEqual([(h.rule, "badDef" in h.message) for h in hits], [("tactic-mode-def", True)])

    def test_added_import_all_requires_reason_comment_or_module_doc(self) -> None:
        undocumented = (
            "module\n"
            "-- upstream: candidate\n"
            "import all CslibFrontier.Foo.AfterUpstream\n"
            "public import CslibFrontier.Init\n"
            "import all CslibFrontier.Foo.Bar\n"
            "public import all CslibFrontier.Foo.Baz\n"
            "-- Reason separated by blank line does not attach.\n"
            "\n"
            "import all CslibFrontier.Foo.BlankGap\n"
            "import CslibFrontier.Foo.Normal\n"
        )
        hits = cta.scan_file("CslibFrontier/Area/A.lean", undocumented)
        self.assertEqual([h.rule for h in hits], ["added-import-all"] * 4)
        self.assertIn("CslibFrontier.Foo.AfterUpstream", hits[0].message)
        self.assertIn("CONTRIBUTING.md", hits[0].message)
        self.assertIn("module docstring", hits[0].message)
        self.assertIn("check_dead_code.py", hits[0].message)
        self.assertIn("@[expose]", hits[0].message)
        self.assertNotIn("widens Lake rebuilds", hits[0].message)

        documented = (
            "module\n"
            "-- upstream: candidate\n"
            "public import CslibFrontier.Init\n"
            "-- Reads private `helper` and unexposed `core` from `Foo.Bar` and `Foo.Baz`.\n"
            "import all CslibFrontier.Foo.Bar\n"
            "import all CslibFrontier.Foo.Baz\n"
            "import all CslibFrontier.Foo.Inline -- unfolds private `step`\n"
            "/- Unfolds unexposed `kernel` in `Foo.Block`. -/\n"
            "import all CslibFrontier.Foo.Block\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", documented), [])

        # Documented in `/-! ... -/` module docstring (internal multi-import & external core).
        doc_multi = (
            "module\n"
            "-- upstream: candidate\n"
            "import all CslibFrontier.Foo.Setup\n"
            "import all CslibFrontier.Foo.Loop\n"
            "import all Init.Data.List.Control\n\n"
            "/-!\n"
            "# Companion module\n\n"
            "The stage contracts of `Setup` and `Loop` are private to those companions; this\n"
            "module reads them through `import all`. Core defines `List.filterM` without\n"
            "exposing its body, so this module imports `Init.Data.List.Control` with\n"
            "`import all`.\n"
            "-/\n\n"
            "public section\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", doc_multi), [])

        # Generic module-docstring reason without naming the module leaf (e.g. `PacketEntry`).
        doc_generic = (
            "module\n"
            "import all CslibFrontier.Foo.CauchyModes\n\n"
            "/-!\n"
            "# Entries\n\n"
            "This file supplies field lemmas of `cauchyModeSplitting` through `import all`,\n"
            "since the definition is not exposed.\n"
            "-/\n\n"
            "public section\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", doc_generic), [])

        # Module docstring naming only downstream consumers does NOT suppress this file's `import all`.
        doc_downstream = (
            "module\n"
            "import all CslibFrontier.Foo.Bar\n\n"
            "/-!\n"
            "# Private helpers\n\n"
            "Private `hyperScore` definition imported via `import all` by `Layout.lean`.\n"
            "-/\n\n"
            "public section\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", doc_downstream), ["added-import-all"])

        doc_downstream_used = (
            "module\n"
            "import all CslibFrontier.Foo.CSR\n\n"
            "/-!\n"
            "# DFS visit\n\n"
            "Proves private `visitRootCode_spec` used by the forward DFS pass through\n"
            "`import all`.\n"
            "-/\n\n"
            "public section\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Area/A.lean", doc_downstream_used), ["added-import-all"]
        )

        # Partial module-docstring explanation: naming only `Foo.Bar` still flags `Foo.Baz`.
        doc_partial = (
            "module\n"
            "import all CslibFrontier.Foo.Bar\n"
            "import all CslibFrontier.Foo.Baz\n\n"
            "/-!\n"
            "# Partial\n\n"
            "This module reads private helpers of `Foo.Bar` through `import all`.\n"
            "-/\n\n"
            "public section\n"
        )
        partial_hits = cta.scan_file("CslibFrontier/Area/A.lean", doc_partial)
        self.assertEqual(len(partial_hits), 1)
        self.assertIn("CslibFrontier.Foo.Baz", partial_hits[0].message)

        # External undocumented `import all` uses external message without `@[expose]` / dead-code note.
        ext_undoc = (
            "module\n"
            "-- upstream: candidate\n"
            "import all Mathlib.Data.Foo\n\n"
            "public section\n"
        )
        ext_hits = cta.scan_file("CslibFrontier/Area/A.lean", ext_undoc)
        self.assertEqual([h.rule for h in ext_hits], ["added-import-all"])
        self.assertIn("Mathlib.Data.Foo", ext_hits[0].message)
        self.assertIn("CONTRIBUTING.md", ext_hits[0].message)
        self.assertIn("module docstring", ext_hits[0].message)
        self.assertNotIn("check_dead_code.py", ext_hits[0].message)
        self.assertNotIn("@[expose]", ext_hits[0].message)

    def test_foundations_mono_type(self) -> None:
        code = (
            "theorem mono_parens (X : Type) : True := trivial\n"
            "theorem mono_braces {Y : Type} : True := trivial\n"
            "theorem poly_star (X : Type*) : True := trivial\n"
            "theorem poly_u (X : Type u) : True := trivial\n"
            "private theorem priv_mono (X : Type) : True := trivial\n"
            "theorem nested_ok (Mem : (Y : Type) → Prop) : True := trivial\n"
            "theorem body_exists : ∃ (C : Type), Nonempty C := ⟨Unit, ⟨()⟩⟩\n"
        )
        hits = cta.scan_file("CslibFrontier/Foundations/FieldTheory/A.lean", HEADER + code)
        self.assertEqual([h.rule for h in hits], ["foundations-mono-type", "foundations-mono-type"])
        self.assertIn("mono_parens", hits[0].message)
        self.assertIn("unless fixed to `Type` by an existing definition", hits[0].message)
        self.assertIn("mono_braces", hits[1].message)

        # Outside Foundations/ -> never triggers.
        self.assertEqual(rules("CslibFrontier/GameTheory/A.lean", HEADER + code), [])

        # Inside module without public section: only `public` declarations trigger.
        no_pub_sec = (
            "module\n"
            "public import CslibFrontier.Init\n"
            "theorem implicit_priv (X : Type) : True := trivial\n"
            "public theorem explicit_pub (X : Type) : True := trivial\n"
        )
        hits2 = cta.scan_file("CslibFrontier/Foundations/A.lean", no_pub_sec)
        self.assertEqual(len(hits2), 1)
        self.assertIn("explicit_pub", hits2[0].message)

    def test_comments_and_strings_are_masked(self) -> None:
        code = (
            "-- import all CslibFrontier.Fake\n"
            "/- def commented : Nat := by\n"
            "  have := ComputableInPolyTime.comp f g\n"
            "  have := ComputableInPolyTime.prod f g\n"
            "  have := ComputableInPolyTime.fst\n"
            "  push_cast\n"
            "  linarith\n"
            "  /- nested comment -/\n"
            "-/\n"
            "/-- Docstring mentioning `PMF.bind_comm`, `congrArg (PMF.bind p)` and\n"
            "    `if h : ∃ x, f x = y then h.choose`. -/\n"
            "def strLiteral : String := \"def fake : Nat := by push_cast; linarith\"\n"
        )
        self.assertEqual(rules("CslibFrontier/Foundations/A.lean", HEADER + code), [])

    def test_scan_file_reports_incomplete_when_masks_raises(self) -> None:
        broken = HEADER + "/- unclosed block comment\n"
        with self.assertRaises(ValueError):
            cta.scan_file("CslibFrontier/Area/Broken.lean", broken)
        incomplete: list[str] = []
        found = cta.scan_file("CslibFrontier/Area/Broken.lean", broken, incomplete=incomplete)
        self.assertEqual(found, [])
        self.assertEqual(len(incomplete), 1)
        self.assertIn("CslibFrontier/Area/Broken.lean", incomplete[0])


class DiffParsingTests(unittest.TestCase):
    def test_c_quoted_non_ascii_and_escaped_paths(self) -> None:
        # Standalone `+++` with Git C-quoted octal UTF-8 escape for `É` (`\303\211`).
        diff_text = (
            '+++ "b/CslibFrontier/\\303\\211gal.lean"\n'
            "@@ -1,0 +2,2 @@\n"
            "+import all CslibFrontier.Foo\n"
            "+theorem t : True := trivial\n"
        )
        self.assertEqual(
            cta._parse_diff(diff_text).ranges_by_file,
            {"CslibFrontier/Égal.lean": [(2, 3)]},
        )

        # Full diff headers with quotes, backslashes, unquoted space+tab, and quoted space+tab.
        diff_full = (
            'diff --git "a/CslibFrontier/a\\"b\\\\c.lean" "b/CslibFrontier/a\\"b\\\\c.lean"\n'
            '--- "a/CslibFrontier/a\\"b\\\\c.lean"\n'
            '+++ "b/CslibFrontier/a\\"b\\\\c.lean"\n'
            "@@ -5 +6 @@\n"
            "+def x : Nat := by exact 0\n"
            "diff --git a/CslibFrontier/Has Space.lean b/CslibFrontier/Has Space.lean\n"
            "--- a/CslibFrontier/Has Space.lean\t\n"
            "+++ b/CslibFrontier/Has Space.lean\t\n"
            "@@ -1,0 +2 @@\n"
            "+import all CslibFrontier.Bar\n"
            'diff --git "a/CslibFrontier/Has \\"Quote\\" and Space.lean" '
            '"b/CslibFrontier/Has \\"Quote\\" and Space.lean"\n'
            '--- "a/CslibFrontier/Has \\"Quote\\" and Space.lean"\t\n'
            '+++ "b/CslibFrontier/Has \\"Quote\\" and Space.lean"\t\n'
            "@@ -3,0 +4,2 @@\n"
            "+def q : Nat := by\n"
            "+  exact 0\n"
        )
        self.assertEqual(
            cta._parse_diff(diff_full).ranges_by_file,
            {
                'CslibFrontier/a"b\\c.lean': [(6, 6)],
                "CslibFrontier/Has Space.lean": [(2, 2)],
                'CslibFrontier/Has "Quote" and Space.lean': [(4, 5)],
            },
        )

    def test_unquote_git_path_strips_trailing_tab_and_timestamp(self) -> None:
        self.assertEqual(
            cta._unquote_git_path('"b/CslibFrontier/Has \\"Quote\\" and Space.lean"\t'),
            'b/CslibFrontier/Has "Quote" and Space.lean',
        )
        self.assertEqual(
            cta._unquote_git_path('"b/CslibFrontier/\\303\\211 gal.lean"\t2026-12-04 00:00:00'),
            "b/CslibFrontier/É gal.lean",
        )

    def test_added_column_zero_plus_plus_does_not_drop_later_hunks(self) -> None:
        diff_text = (
            "diff --git a/CslibFrontier/A.lean b/CslibFrontier/A.lean\n"
            "--- a/CslibFrontier/A.lean\n"
            "+++ b/CslibFrontier/A.lean\n"
            "@@ -2,0 +3,1 @@\n"
            '+++ "b"\n'
            "@@ -12,0 +14,2 @@\n"
            "+def bad : Nat := by\n"
            "+  exact 0\n"
        )
        parsed = cta._parse_diff(diff_text)
        self.assertEqual(
            parsed.ranges_by_file,
            {"CslibFrontier/A.lean": [(3, 3), (14, 15)]},
        )
        self.assertEqual(parsed.hunk_files, frozenset({"CslibFrontier/A.lean"}))


class GitAndCLITests(unittest.TestCase):
    def _init_repo(self, tmp: str) -> tuple[pathlib.Path, object]:
        repo = pathlib.Path(tmp)
        env = {
            "GIT_AUTHOR_NAME": "Test",
            "GIT_AUTHOR_EMAIL": "test@example.com",
            "GIT_COMMITTER_NAME": "Test",
            "GIT_COMMITTER_EMAIL": "test@example.com",
            "GIT_CONFIG_GLOBAL": "/dev/null",
            "PATH": os.environ.get("PATH", ""),
        }

        def git(*args: str) -> str:
            return subprocess.check_output(["git", *args], cwd=repo, env=env, text=True).strip()

        git("init", "-q", "-b", "main")
        (repo / "CslibFrontier" / "Foundations").mkdir(parents=True)
        return repo, git

    def test_base_ref_only_flags_changed_lines_and_github_output(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_repo(tmp)
            target = repo / "CslibFrontier" / "Foundations" / "Sample.lean"
            # Pre-existing finding on main: must NOT be flagged when untouched.
            base_text = (
                HEADER
                + "theorem old_mono (X : Type) : True := trivial\n"
                + "theorem old_cast (x : ℝ) : x ≤ x := by\n  push_cast\n  linarith\n"
            )
            target.write_text(base_text, encoding="utf-8")
            git("add", ".")
            git("-c", "commit.gpgsign=false", "commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            # Add two new findings on a branch while keeping old lines untouched.
            updated = (
                base_text
                + "def new_tactic_def : Nat := by\n  exact 0\n"
                + "theorem new_mono (Y : Type) : True := trivial\n"
            )
            target.write_text(updated, encoding="utf-8")
            git("add", ".")
            git("-c", "commit.gpgsign=false", "commit", "-q", "-m", "topic")
            c2 = git("rev-parse", "HEAD")

            summary = repo / "summary.md"
            old_summary = os.environ.get("GITHUB_STEP_SUMMARY")
            os.environ["GITHUB_STEP_SUMMARY"] = str(summary)
            try:
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = cta.main([
                        "--base", c1, "--ref", c2, "--root", str(repo), "--github", "--limit", "1",
                    ])
                self.assertEqual(rc, 0)
                out = buf.getvalue()
                self.assertIn("2 advisory finding(s) across 1 file(s) scanned", out)
                self.assertIn("Showing first 1.", out)
                self.assertNotIn("old_mono", out)
                self.assertNotIn("old_cast", out)
                notices = [ln for ln in out.splitlines() if ln.startswith("::notice ")]
                self.assertEqual(len(notices), 1)
                self.assertIn("file=CslibFrontier/Foundations/Sample.lean", notices[0])

                sum_text = summary.read_text(encoding="utf-8")
                self.assertIn("### Tactic adoption and hygiene notice (advisory)", sum_text)
                self.assertNotIn("::notice", sum_text)

                # `--report` scans the whole file including pre-existing findings and prints table.
                buf_rep = io.StringIO()
                with contextlib.redirect_stdout(buf_rep):
                    rc_rep = cta.main(["--report", "--ref", c2, "--root", str(repo)])
                self.assertEqual(rc_rep, 0)
                rep_out = buf_rep.getvalue()
                self.assertIn("| Rule | Count |", rep_out)
                self.assertIn("old_mono", rep_out)
                self.assertIn("new_tactic_def", rep_out)
            finally:
                if old_summary is None:
                    os.environ.pop("GITHUB_STEP_SUMMARY", None)
                else:
                    os.environ["GITHUB_STEP_SUMMARY"] = old_summary

    def test_non_ascii_path_detected_in_git_repo(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_repo(tmp)
            egal = repo / "CslibFrontier" / "Égal.lean"
            egal.write_text(HEADER + "theorem base : True := trivial\n", encoding="utf-8")
            git("add", ".")
            git("-c", "commit.gpgsign=false", "commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            # Modify the non-ASCII file by adding an undocumented `import all`.
            egal.write_text(
                "module\n-- upstream: candidate\n\npublic import CslibFrontier.Init\n"
                "import all CslibFrontier.Secret\n\npublic section\n\n"
                "theorem base : True := trivial\n",
                encoding="utf-8",
            )
            # Check working-tree scan against HEAD.
            buf_wt = io.StringIO()
            with contextlib.redirect_stdout(buf_wt):
                rc_wt = cta.main(["--base", c1, "--root", str(repo)])
            self.assertEqual(rc_wt, 0)
            out_wt = buf_wt.getvalue()
            self.assertIn("added-import-all", out_wt)
            self.assertIn("CslibFrontier/Égal.lean", out_wt)
            self.assertNotIn("No `CslibFrontier/` file added or modified", out_wt)

            # Commit and check `--ref` scan too.
            git("add", ".")
            git("-c", "commit.gpgsign=false", "commit", "-q", "-m", "add import all")
            c2 = git("rev-parse", "HEAD")
            buf_ref = io.StringIO()
            with contextlib.redirect_stdout(buf_ref):
                rc_ref = cta.main(["--base", c1, "--ref", c2, "--root", str(repo)])
            self.assertEqual(rc_ref, 0)
            self.assertIn("added-import-all", buf_ref.getvalue())
            self.assertIn("CslibFrontier/Égal.lean", buf_ref.getvalue())

    def test_dynamic_polytime_import_closure_exemption_in_repo(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_repo(tmp)
            tactic_dir = repo / "CslibFrontier" / "Tactic"
            internal_dir = repo / "CslibFrontier" / "Internal"
            tactic_dir.mkdir(parents=True)
            internal_dir.mkdir(parents=True)
            (tactic_dir / "PolyTime.lean").write_text(
                "module\npublic import CslibFrontier.Internal.Helper\n", encoding="utf-8"
            )
            (internal_dir / "Helper.lean").write_text(HEADER, encoding="utf-8")
            git("add", ".")
            git("-c", "commit.gpgsign=false", "commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            # Add >= 3 manual ComputableInPolyTime calls inside Helper.lean (in PolyTime closure).
            (internal_dir / "Helper.lean").write_text(
                HEADER
                + "theorem p : True := by\n"
                + "  have h1 := ComputableInPolyTime.comp f g\n"
                + "  have h2 := ComputableInPolyTime.prod f g\n"
                + "  have h3 := ComputableInPolyTime.fst\n"
                + "  trivial\n",
                encoding="utf-8",
            )
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cta.main(["--base", c1, "--root", str(repo)])
            self.assertEqual(rc, 0)
            self.assertNotIn("polytime-bypass", buf.getvalue())

    def test_incomplete_coverage_on_unparsed_hunks_and_masks_error(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_repo(tmp)
            target = repo / "CslibFrontier" / "Foundations" / "Sample.lean"
            target.write_text(HEADER + "theorem base : True := trivial\n", encoding="utf-8")
            git("add", ".")
            git("-c", "commit.gpgsign=false", "commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            # Case 1: unclosed block comment triggers `masks` ValueError -> incomplete coverage.
            target.write_text(HEADER + "/- unclosed comment\n", encoding="utf-8")
            buf_mask = io.StringIO()
            with contextlib.redirect_stdout(buf_mask):
                rc_mask = cta.main(["--base", c1, "--root", str(repo), "--github"])
            self.assertEqual(rc_mask, 0)
            out_mask = buf_mask.getvalue()
            self.assertIn("Incomplete coverage", out_mask)
            self.assertIn("CslibFrontier/Foundations/Sample.lean", out_mask)
            self.assertIn("::warning title=Tactic adoption (incomplete coverage)::", out_mask)
            self.assertNotIn("No `CslibFrontier/` file added or modified", out_mask)

            # Case 2: modified file lacks parsed hunks (e.g. unparseable diff output).
            target.write_text(HEADER + "theorem base2 : True := trivial\n", encoding="utf-8")
            empty_parsed = cta.ParsedDiff(
                ranges_by_file={},
                hunk_files=frozenset(),
                binary_files=frozenset(),
                mode_only_files=frozenset(),
            )
            buf_hunk = io.StringIO()
            with mock.patch.object(cta, "_parse_diff", return_value=empty_parsed):
                with contextlib.redirect_stdout(buf_hunk):
                    rc_hunk = cta.main(["--base", c1, "--root", str(repo)])
            self.assertEqual(rc_hunk, 0)
            out_hunk = buf_hunk.getvalue()
            self.assertIn("Incomplete coverage", out_hunk)
            self.assertIn("no interpretable patch hunks were parsed", out_hunk)
            self.assertNotIn("No `CslibFrontier/` file added or modified", out_hunk)

    def test_mnemonic_prefix_quoted_space_col0_plus_plus_and_missing_space_path(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_repo(tmp)
            # Enable diff.mnemonicPrefix to verify `--src-prefix=a/ --dst-prefix=b/` overrides it.
            git("config", "diff.mnemonicPrefix", "true")

            col0_file = repo / "CslibFrontier" / "ColZero.lean"
            base_lines = [HEADER + 'def s : String := "a"\n'] + [
                f"theorem pad{i} : True := trivial\n" for i in range(12)
            ]
            col0_file.write_text("".join(base_lines), encoding="utf-8")

            quoted_space = repo / "CslibFrontier" / 'Has "Quote" and Space.lean'
            quoted_space.write_text(HEADER + "theorem base : True := trivial\n", encoding="utf-8")

            plain_space = repo / "CslibFrontier" / "Has Space.lean"
            plain_space.write_text(HEADER + "theorem plain : True := trivial\n", encoding="utf-8")

            git("add", ".")
            git("-c", "commit.gpgsign=false", "commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            # Hunk 1 adds column-0 `++ "b"` (diff emits `+++ "b"`); hunk 2 adds `def bad := by`.
            updated_lines = (
                [HEADER + 'def s : String := "a"\n++ "b"\n']
                + [f"theorem pad{i} : True := trivial\n" for i in range(12)]
                + ["def bad : Nat := by\n  exact 0\n"]
            )
            col0_file.write_text("".join(updated_lines), encoding="utf-8")

            # Modify C-quoted space path so Git emits `+++ "b/..."\t`.
            quoted_space.write_text(
                HEADER + "theorem base : True := trivial\ndef badQ : Nat := by\n  exact 0\n",
                encoding="utf-8",
            )

            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cta.main(["--base", c1, "--root", str(repo)])
            self.assertEqual(rc, 0)
            out = buf.getvalue()
            self.assertNotIn("Incomplete coverage", out)
            self.assertIn("CslibFrontier/ColZero.lean", out)
            self.assertIn("bad", out)
            self.assertIn('CslibFrontier/Has "Quote" and Space.lean', out)
            self.assertIn("badQ", out)

            # `_batch_read_commit_files` must not crash when a missing path contains spaces.
            batch = cta._batch_read_commit_files(
                repo,
                c1,
                ["CslibFrontier/Has Space.lean", "CslibFrontier/Missing Path With Spaces.lean"],
            )
            self.assertIn("CslibFrontier/Has Space.lean", batch)
            self.assertNotIn("CslibFrontier/Missing Path With Spaces.lean", batch)

    def test_advisory_exits_zero_on_bad_base(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, _ = self._init_repo(tmp)
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cta.main(["--base", "no-such-ref", "--root", str(repo)])
            self.assertEqual(rc, 0)
            self.assertIn("skipped: the tool failed", buf.getvalue())


if __name__ == "__main__":
    unittest.main()
