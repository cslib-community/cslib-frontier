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

        # Merely importing PolyTime, PPT, or RealizePPT without invoking `polytime`/`ppt`/`realize_ppt`
        # does NOT suppress `polytime-bypass` (PR #11229 regression).
        with_pt = HEADER + "import CslibFrontier.Tactic.PolyTime\n\n" + body
        with_ppt = HEADER + "import CslibFrontier.Tactic.PPT\n\n" + body
        with_rppt = HEADER + "import CslibFrontier.Tactic.RealizePPT\n\n" + body
        for src in (with_pt, with_ppt, with_rppt):
            hits = cta.scan_file("CslibFrontier/Crypto/Foo.lean", src)
            self.assertEqual([h.rule for h in hits], ["polytime-bypass"])
            self.assertIn("never invoked", hits[0].message)

        # Invoking `polytime`, `ppt`, or `realize_ppt` in tactic position inside the SAME
        # declaration suppresses `polytime-bypass` (including `case`/`next` arms and `first | ...`).
        for call_snippet in (
            "  polytime\n",
            "  · ppt [h]\n",
            "  intro x; realize_ppt\n",
            "  cases x <;> polytime\n",
            "  case h => polytime\n",
            "  · case h => polytime\n",
            "  next => polytime\n",
            "  next x => ppt [h]\n",
            "  first | polytime | trivial\n",
            "  first | rfl | polytime\n",
            "  first\n  | rfl\n  | polytime\n",
        ):
            with_call_in_decl = (
                HEADER
                + "import CslibFrontier.Tactic.PolyTime\n\n"
                + "theorem p : True := by\n"
                + "  have h1 := ComputableInPolyTime.comp f g\n"
                + "  have h2 := ComputableInPolyTime.prod f g\n"
                + "  have h3 := ComputableInPolyTime.fst\n"
                + call_snippet
            )
            with self.subTest(call_snippet=call_snippet.splitlines()[-1]):
                self.assertEqual(rules("CslibFrontier/Crypto/Foo.lean", with_call_in_decl), [])

        # Invoking `polytime` in a DIFFERENT declaration must NOT mask a `theorem`/`lemma` with
        # >= 3 manual combinator calls (no file-wide masking).
        other_decl_poly = with_pt + "theorem q : True := by polytime\n"
        hits_unmasked = cta.scan_file("CslibFrontier/Crypto/Foo.lean", other_decl_poly)
        self.assertEqual([h.rule for h in hits_unmasked], ["polytime-bypass"])
        self.assertIn("in this declaration", hits_unmasked[0].message)
        self.assertNotIn("never invoked", hits_unmasked[0].message)

        # Two separate manual theorems each with >= 3 calls report one finding per declaration.
        two_manual_thms = body + body.replace("theorem p", "lemma p2")
        self.assertEqual(
            rules("CslibFrontier/Crypto/Foo.lean", HEADER + two_manual_thms),
            ["polytime-bypass", "polytime-bypass"],
        )

        # Non-theorem commands (`def`/`abbrev`/`instance`) and files whose calls are spread across
        # separate theorems (< 3 per theorem) do NOT trigger `polytime-bypass`.
        def_with_calls = (
            "def mkProb : Nat := by\n"
            "  have h1 := ComputableInPolyTime.comp f g\n"
            "  have h2 := ComputableInPolyTime.prod f g\n"
            "  have h3 := ComputableInPolyTime.fst\n"
            "  exact 0\n"
        )
        self.assertEqual(
            [r for r in rules("CslibFrontier/Crypto/Foo.lean", HEADER + def_with_calls) if r == "polytime-bypass"],
            [],
        )
        spread_across_thms = (
            "theorem p1 : True := by\n  have h1 := ComputableInPolyTime.comp f g\n  trivial\n"
            "theorem p2 : True := by\n  have h2 := ComputableInPolyTime.prod f g\n  trivial\n"
            "theorem p3 : True := by\n  have h3 := ComputableInPolyTime.fst\n  trivial\n"
        )
        self.assertEqual(rules("CslibFrontier/Crypto/Foo.lean", HEADER + spread_across_thms), [])

        # Non-tactic occurrences (`section polytime`, field `ppt : ...` / `ppt := ...`, term-mode
        # `| ppt => ppt`, lambda `fun ppt => ppt` inside a proof) must NOT suppress `polytime-bypass`.
        non_tactic_mentions = (
            "section polytime\n"
            "structure S where\n"
            "  ppt : Nat\n"
            "def mkS : S where\n"
            "  ppt := 0\n"
            "def matchPpt (x : Nat) : Nat := match x with | ppt => ppt\n"
            "theorem lambdaPpt : True := by\n"
            "  have _ := fun ppt : Nat => ppt\n"
            "  trivial\n"
            "end polytime\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Crypto/Foo.lean", HEADER + non_tactic_mentions + body),
            ["polytime-bypass"],
        )

        # `open ComputableInPolyTime` (command-local `open ... in` and persistent `open`) with
        # unqualified `unary_add'`/`unary_mul'`/`fst`/`snd` and dot `.comp`/`.prod` (PR #12395).
        open_local = (
            "theorem amp : True := by\n"
            "  open ComputableInPolyTime in\n"
            "  have hw : ComputableInPolyTime w encUnary encUnary := unary_add' id' (const 1)\n"
            "  have hk : ComputableInPolyTime k encUnary encUnary :=\n"
            "    unary_mul' (unary_mul' (const 2) (hq.comp hw)) hw\n"
            "  have h1 := fst encUnary encBits\n"
            "  have h2 := snd encUnary encBits\n"
            "  trivial\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Crypto/Amplification.lean", HEADER + open_local),
            ["polytime-bypass"],
        )

        open_persistent = (
            "namespace Demo\n"
            "open ComputableInPolyTime\n"
            "theorem mcsp : ComputableInPolyTime f encIn encBool := by\n"
            "  have h1 := hT.comp (fst _ _).fst'.fst'\n"
            "  exact (snd _ _).prod h1\n"
            "end Demo\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/MCSP/Demo.lean", HEADER + open_persistent),
            ["polytime-bypass"],
        )

        # Dot-notation `.fst'`/`.snd'`/`.unary_*'`/`.binary_*'`/`.bool_*'` inside a
        # `ComputableInPolyTime` command triggers even WITHOUT `open ComputableInPolyTime`.
        dot_primed_no_open = (
            "theorem mcsp_bound : ComputableInPolyTime g encUnary encUnary := by\n"
            "  have hm : ComputableInPolyTime m encUnary encUnary :=\n"
            "    (hc c_R).unary_add' ((hf.unary_add' (hc 2)).unary_mul' (hc d_R))\n"
            "  exact hm\n"
        )
        dot_primed_binary_bool = (
            "theorem arith_bound : ComputableInPolyTime g encNat encBool := by\n"
            "  have h1 : ComputableInPolyTime f1 encNat encNat := .binary_mod' (.binary_sub' hx hq) hq\n"
            "  have h2 : ComputableInPolyTime f2 encNat encNat := h1.binary_add' (hx.binary_mul' hq)\n"
            "  have h3 : ComputableInPolyTime f3 encNat encBool := (h1.binary_lt' h2).bool_and' (h2.binary_le' hq)\n"
            "  exact h3\n"
        )
        dot_primed_extra = (
            "theorem extra_bound : ComputableInPolyTime g encNat encNat := by\n"
            "  have h1 := hx.binary_div' hq\n"
            "  have h2 := h1.binary_gcd' (hx.unary_sub' hq)\n"
            "  exact h2\n"
        )
        # Inline `by open ... ComputableInPolyTime in` and local `open ComputableInPolyTime in`
        # inside a mixed `ComputableInO` command.
        inline_by_open = (
            "theorem inline_open : ComputableInPolyTime f encNat encNat := by open ComputableInPolyTime in\n"
            "  exact binary_mul' (fst encNat encNat) (snd encNat encNat)\n"
        )
        local_open_in_computable_in_o = (
            "theorem shifted (hshift : ComputableInPolyTime shift encA encUnary) :\n"
            "    ∃ e b, ComputableInO f encA encNat t s := by\n"
            "  open ComputableInPolyTime in\n"
            "  have hpow : ComputableInPolyTime g encA encNat := binary_two_pow.comp hshift\n"
            "  obtain ⟨d, _, hmul⟩ := (binary_mul' (fst encNat encNat) (snd encNat encNat)).exists_degree\n"
            "  exact ⟨d, d, hmul.inO⟩\n"
        )
        indented_by_open_same_indent = (
            "theorem indented_by_open : ComputableInPolyTime f encNat encNat :=\n"
            "  by open ComputableInPolyTime in\n"
            "  exact binary_mul' (fst encNat encNat) (snd encNat encNat)\n"
        )
        for label, src in (
            ("dot_primed_no_open", dot_primed_no_open),
            ("dot_primed_binary_bool", dot_primed_binary_bool),
            ("dot_primed_extra", dot_primed_extra),
            ("inline_by_open", inline_by_open),
            ("local_open_in_computable_in_o", local_open_in_computable_in_o),
            ("indented_by_open_same_indent", indented_by_open_same_indent),
        ):
            with self.subTest(label=label):
                self.assertEqual(
                    rules("CslibFrontier/Computability/MCSP/Demo.lean", HEADER + src),
                    ["polytime-bypass"],
                )

        # Inline `by open ComputableInPolyTime in` inside a nested `have` does not leak out
        # (unqualified `fst`/`snd`/`unary_add'` outside the `have` are not counted), and mixed
        # `ComputableInO` commands do not miscount `hO.comp`/`hO.prod` as polytime calls.
        inline_by_open_no_leak = (
            "theorem scoped_inline : ComputableInPolyTime f encNat encNat := by\n"
            "  have h0 : ComputableInPolyTime g encNat encNat := by open ComputableInPolyTime in\n"
            "    exact fst encNat encNat\n"
            "  have a := fst p\n"
            "  have b := snd p\n"
            "  have c := unary_add' u v\n"
            "  exact h0\n"
        )
        # Body-side dot-notation `.comp` / `.prod` / `.cons` in a `ComputableInPolyTime`-returning
        # theorem triggers even without `open ComputableInPolyTime` (`#12632` `PMAC0/Update.lean`),
        # while `Polynomial.comp` lines do not count.
        dot_cp_no_open = (
            "theorem pmac_update (hinner : ComputableInPolyTime g encA encB) :\n"
            "    ComputableInPolyTime f encA encB :=\n"
            "  hinner.comp (hkey.prod (hmask.cons htail))\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/MCSP/Demo.lean", HEADER + dot_cp_no_open),
            ["polytime-bypass"],
        )
        poly_comp_in_body = (
            "theorem poly_body (p q : Polynomial ℕ) : ComputableInPolyTime f encA encB := by\n"
            "  let L : Polynomial ℕ := p.comp (3 + Polynomial.X)\n"
            "  let M : Polynomial ℕ := L.comp (Polynomial.C 2)\n"
            "  let N : Polynomial ℕ := M.comp (Polynomial.X)\n"
            "  exact h_done\n"
        )
        eol_list_prod_before_tactic = (
            "theorem eol_prod : ComputableInPolyTime f encA encB := by\n"
            "  let D1 : ℕ → ℤ := fun n => ((List.range n).map g).prod\n"
            "  have hD1 : True := trivial\n"
            "  let D2 : ℕ → ℤ := fun n => ((List.range n).map g).prod\n"
            "  let D3 : ℕ → ℤ := fun n => ((List.range n).map g).prod\n"
            "  exact h_done\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/MCSP/Demo.lean", HEADER + poly_comp_in_body), []
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/MCSP/Demo.lean", HEADER + eol_list_prod_before_tactic),
            [],
        )
        mixed_o_only_dot_cp = (
            "theorem mixed_o (hshift : ComputableInPolyTime shift encA encUnary) :\n"
            "    ∃ e b, ComputableInO f encA encNat t s := by\n"
            "  open ComputableInPolyTime in\n"
            "  have hpow := binary_two_pow.comp hshift\n"
            "  have hpair := h1.inO.prod (hcount.comp h2.inO)\n"
            "  have htot := h3.inO.comp hpair\n"
            "  exact ⟨1, 1, htot⟩\n"
        )
        for label, src in (
            ("inline_by_open_no_leak", inline_by_open_no_leak),
            ("mixed_o_only_dot_cp", mixed_o_only_dot_cp),
        ):
            with self.subTest(label=label):
                self.assertEqual(
                    rules("CslibFrontier/Computability/MCSP/Demo.lean", HEADER + src), []
                )

        # Negative cases: `ComputableInLogSpace`/`ComputableInSpace` commands, capitalized
        # qualifiers (`Function.comp`, `Finset.prod`), local `prod` binders, and closed namespaces.
        space_not_poly = (
            "open ComputableInLogSpace\n"
            "theorem sp : ComputableInLogSpace f encIn encUnary :=\n"
            "  (hc 1).unary_add' ((hf.unary_add' (hc 2)).unary_mul' (hc 3))\n"
        )
        mixed_space_and_poly = (
            "open ComputableInPolyTime\n"
            "theorem mixed (h : ComputableInPolyTime f enc enc) :\n"
            "    ComputableInSpace g enc enc :=\n"
            "  (h.fst').snd'.unary_add' (fst enc enc)\n"
        )
        non_poly_dot_and_binders = (
            "open ComputableInPolyTime\n"
            "theorem ok (h : ComputableInPolyTime f enc enc) : True := by\n"
            "  have h1 := Function.comp g f\n"
            "  have h2 := Finset.prod s g\n"
            "  have h3 := Finsupp.prod u g\n"
            "  have h4 := List.foldl (fun prod el => prod + el) 0 xs\n"
            "  trivial\n"
        )
        closed_open_ns = (
            "namespace Inner\n"
            "open ComputableInPolyTime\n"
            "end Inner\n"
            "theorem after_ns (h : ComputableInPolyTime f enc enc) : True := by\n"
            "  have a := fst p\n"
            "  have b := snd p\n"
            "  have c := fst q\n"
            "  trivial\n"
        )
        # Command-local top-level `open ... ComputableInPolyTime in` (multi-line or single-line)
        # must NOT leak into subsequent commands in the same section/file.
        local_open_multiline_no_leak = (
            "open ComputableInPolyTime in\n"
            "theorem first_local (h : ComputableInPolyTime f enc enc) : True := by\n"
            "  have _ := fst enc enc\n"
            "  trivial\n"
            "theorem second_unrelated (h : ComputableInPolyTime f enc enc) : True := by\n"
            "  have a := s.prod g\n"
            "  have b := t.prod g\n"
            "  have c := u.comp v\n"
            "  trivial\n"
        )
        local_open_inline_no_leak = (
            "open ComputableInPolyTime in theorem first_inline (h : ComputableInPolyTime f enc enc) : True := by\n"
            "  have _ := snd enc enc\n"
            "  trivial\n"
            "theorem second_inline (h : ComputableInPolyTime f enc enc) : True := by\n"
            "  have a := fst p\n"
            "  have b := snd p\n"
            "  have c := s.prod g\n"
            "  trivial\n"
        )
        # Under persistent `open ComputableInPolyTime`, statement-side `.prod`/`.comp` (e.g.
        # `List.prod` or `Polynomial.comp` before `:=`) must NOT count as manual proof combinators.
        stmt_side_dot_comp_prod = (
            "open ComputableInPolyTime\n"
            "theorem stmt_only (p q r : Polynomial ℕ) (xs : List ℕ) :\n"
            "    ComputableInPolyTime (fun _ => (p.comp q).eval (xs.prod + (q.comp r).eval 0)) enc enc := by\n"
            "  exact h_already_proved\n"
        )
        for label, src in (
            ("space_not_poly", space_not_poly),
            ("mixed_space_and_poly", mixed_space_and_poly),
            ("non_poly_dot_and_binders", non_poly_dot_and_binders),
            ("closed_open_ns", closed_open_ns),
            ("local_open_multiline_no_leak", local_open_multiline_no_leak),
            ("local_open_inline_no_leak", local_open_inline_no_leak),
            ("stmt_side_dot_comp_prod", stmt_side_dot_comp_prod),
        ):
            with self.subTest(label=label):
                self.assertEqual(rules("CslibFrontier/Crypto/Foo.lean", HEADER + src), [])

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

        # Qualified unary_*/binary_*/bool_* combinators trigger too, without backtracking
        # past trailing `'` or matching longer identifiers like `unary_add'foo`.
        self.assertEqual(
            cta._POLYTIME_CALL_RE.search("ComputableInPolyTime.unary_add' f g").group(0),
            "ComputableInPolyTime.unary_add'",
        )
        self.assertEqual(
            cta._POLYTIME_CALL_RE.search("ComputableInPolyTime.fst' x").group(0),
            "ComputableInPolyTime.fst'",
        )
        self.assertIsNone(cta._POLYTIME_CALL_RE.search("ComputableInPolyTime.unary_add'foo f g"))
        qual_arith = (
            "theorem p : True := by\n"
            "  have h1 := ComputableInPolyTime.unary_add' f g\n"
            "  have h2 := ComputableInPolyTime.binary_mul' f g\n"
            "  have h3 := ComputableInPolyTime.bool_and' f g\n"
            "  trivial\n"
        )
        hits_qual = cta.scan_file("CslibFrontier/Crypto/Foo.lean", HEADER + qual_arith)
        self.assertEqual([h.rule for h in hits_qual], ["polytime-bypass"])
        self.assertIn("bool_*", hits_qual[0].message)
        qual_ident_suffix = (
            "theorem p : True := by\n"
            "  have h1 := ComputableInPolyTime.unary_add'foo f g\n"
            "  have h2 := ComputableInPolyTime.fst'bar x\n"
            "  have h3 := ComputableInPolyTime.snd'baz y\n"
            "  trivial\n"
        )
        self.assertEqual(rules("CslibFrontier/Crypto/Foo.lean", HEADER + qual_ident_suffix), [])

        # Unqualified combinators inside `open ComputableInPolyTime in` inside a proof block
        # (e.g. `OneWay/Amplification.lean:633-650`).
        open_in_proof = (
            "theorem p : True := by\n"
            "  have hB : IsPPT encBits B_inv := by\n"
            "    open ComputableInPolyTime in\n"
            "    have hw : ComputableInPolyTime w encUnary encUnary := unary_add' id' (const 1)\n"
            "    have hk : ComputableInPolyTime k encUnary encUnary := unary_mul' (hq.comp hw) hw\n"
            "    have hn := unary_sub.comp ((fst encUnary encBits).prod (const 1))\n"
            "    exact hn\n"
            "  trivial\n"
        )
        hits_open_in = cta.scan_file("CslibFrontier/Crypto/Foo.lean", HEADER + open_in_proof)
        self.assertEqual([h.rule for h in hits_open_in], ["polytime-bypass"])
        self.assertIn("`ComputableInPolyTime` combinator", hits_open_in[0].message)

        # Command-level `open ComputableInPolyTime in` and bullet-level `· open ... in`.
        cmd_open_in = (
            "open ComputableInPolyTime in\n"
            "theorem p : ComputableInPolyTime f encBits encBits := by\n"
            "  exact fromL.comp ((snd encBits encBool).prod (length_bits.comp (fst encBits encBool)))\n"
        )
        bullet_open_in = (
            "theorem p : True := by\n"
            "  · open ComputableInPolyTime in\n"
            "    have h1 : ComputableInPolyTime f encUnary encUnary := unary_add' id' (const 1)\n"
            "    have h2 := unary_mul' (h1.comp h1) h1\n"
            "    trivial\n"
        )
        # Persistent `open Turing.MultiTapeTM ComputableInPolyTime` with `.fst'`/`.snd'` and
        # anonymous `(.snd _ _)`.
        persistent_open = (
            "open Turing.MultiTapeTM ComputableInPolyTime\n"
            "theorem p : ComputableInPolyTime f encBits encBits := by\n"
            "  have h1 := hstate.snd'.fst'\n"
            "  have h2 := (.snd encBits encBits)\n"
            "  exact h1\n"
        )
        # Persistent multiline top-level `open ... \n ... ComputableInPolyTime`
        # (e.g. `EXP/Assignment.lean:75-76`, `BQP/TensorContraction.lean:126-127`).
        multiline_persistent_open = (
            "open Cslib Turing.MultiTapeTM\n"
            "  Turing.MultiTapeTM.ComputableInPolyTime\n"
            "theorem p : ComputableInPolyTime f encBits encBits := by\n"
            "  have h1 := unary_add' id' (const 1)\n"
            "  have h2 := h1.comp (fst encUnary encBits)\n"
            "  exact h2\n"
        )
        # Indented multiline `open ComputableInPolyTime\n  in` triggers inside the proof
        # without leaking as a persistent open into later declarations.
        multiline_local_open = (
            "theorem p : ComputableInPolyTime f encBits encBits := by\n"
            "  open ComputableInPolyTime\n"
            "    in\n"
            "  have h1 := unary_add' id' (const 1)\n"
            "  have h2 := unary_mul' h1 (const 2)\n"
            "  exact h2.comp h1\n"
        )
        for label, src in (
            ("cmd_open_in", cmd_open_in),
            ("bullet_open_in", bullet_open_in),
            ("persistent_open", persistent_open),
            ("multiline_persistent_open", multiline_persistent_open),
            ("multiline_local_open", multiline_local_open),
        ):
            with self.subTest(label=label):
                self.assertEqual(
                    rules("CslibFrontier/Crypto/Foo.lean", HEADER + src), ["polytime-bypass"]
                )

        # False-positive guards for `open ComputableInPolyTime`:
        # 1. `open ComputableInPolyTime` used only with `fun_prop`.
        open_fun_prop = (
            "open Turing.MultiTapeTM ComputableInPolyTime\n"
            "theorem p : ComputableInPolyTime f encBits encBits := by\n"
            "  fun_prop\n"
        )
        # 2. `attribute [local fun_prop]` registration commands do not count.
        attr_only = (
            "open Turing.MultiTapeTM ComputableInPolyTime\n"
            "attribute [local fun_prop] binary_max' binary_min' unary_add'\n"
            "attribute [local fun_prop] ComputableInPolyTime.binary_add' ComputableInPolyTime.binary_mul' ComputableInPolyTime.bool_and'\n"
        )
        # 3. `open ComputableInPolyTime` scoped to a closed `section ... end` does not leak.
        closed_section = (
            "section Poly\n"
            "open ComputableInPolyTime\n"
            "theorem ok : True := trivial\n"
            "end Poly\n"
            "theorem after_end : True := by\n"
            "  have h1 := f.comp g\n"
            "  have h2 := f.prod g\n"
            "  have h3 := unary_add' f g\n"
            "  trivial\n"
        )
        # 4. Non-polytime `.prod` / `.comp` before persistent `open` (e.g. `SparseRazShpilka`).
        before_open = (
            "def polyVal (xs : List Nat) : Nat := xs.prod + xs.prod + xs.prod\n"
            "theorem comp_ok : True := by\n"
            "  have h1 := f.comp g\n"
            "  have h2 := f.comp h\n"
            "  have h3 := g.comp h\n"
            "  trivial\n"
            "open ComputableInPolyTime\n"
            "theorem pt : ComputableInPolyTime f encBits encBits := by fun_prop\n"
        )
        # 5. Nullary `List.prod`, `Prod.fst`/`Prod.snd`, and `Function.comp`/`Circuit.comp` inside `open`.
        non_poly_receivers = (
            "open ComputableInPolyTime\n"
            "theorem p (xs : List ℕ) (pair : ℕ × ℕ) : ComputableInPolyTime f encBits encBits := by\n"
            "  have h1 := xs.prod + xs.prod + xs.prod\n"
            "  have h2 := (pair.fst, pair.snd, Prod.fst pair, Prod.snd pair)\n"
            "  have h3 := Function.comp f g\n"
            "  have h4 := Circuit.comp c d\n"
            "  have h5 := List.prod xs\n"
            "  fun_prop\n"
        )
        # 6. `open scoped ComputableInPolyTime` and `open ... hiding ComputableInPolyTime`.
        open_scoped = (
            "open scoped ComputableInPolyTime\n"
            "theorem p : ComputableInPolyTime f encBits encBits := by\n"
            "  have h1 := unary_add' f g\n"
            "  have h2 := unary_mul' f g\n"
            "  have h3 := f.comp g\n"
            "  fun_prop\n"
        )
        open_hiding = (
            "open Foo hiding ComputableInPolyTime\n"
            "theorem p : ComputableInPolyTime f encBits encBits := by\n"
            "  have h1 := unary_add' f g\n"
            "  have h2 := unary_mul' f g\n"
            "  have h3 := f.comp g\n"
            "  fun_prop\n"
        )
        # 7. Indented `open ComputableInPolyTime in` (single-line or multiline) does not leak.
        local_dedent = (
            "theorem p : ComputableInPolyTime f encBits encBits := by\n"
            "  have h0 : True := by\n"
            "    open ComputableInPolyTime in\n"
            "    have h1 := unary_add' f g\n"
            "    trivial\n"
            "  have h2 := unary_add' f g\n"
            "  have h3 := unary_mul' g h\n"
            "  have h4 := fst encBits encBits\n"
            "  fun_prop\n"
        )
        multiline_local_no_leak = (
            "theorem p : True := by\n"
            "  open ComputableInPolyTime\n"
            "    in\n"
            "  have h1 := unary_add' f g\n"
            "  trivial\n"
            "theorem after_local : ComputableInPolyTime f encBits encBits := by\n"
            "  have h1 := unary_add' f g\n"
            "  have h2 := unary_mul' g h\n"
            "  have h3 := fst encBits encBits\n"
            "  fun_prop\n"
        )
        # 8. Explicit-identifier `open Ns (ComputableInPolyTime)` (single-line or multiline, e.g.
        # `PPT/Composition.lean:44`, `AWPP/Lowness.lean:59-60`) does NOT open the namespace.
        open_explicit_ident = (
            "open Turing.MultiTapeTM (ComputableInPolyTime)\n"
            "theorem p : ComputableInPolyTime f encBits encBits := by\n"
            "  have h1 := unary_add' f g\n"
            "  have h2 := unary_mul' g h\n"
            "  have h3 := fst encBits encBits\n"
            "  fun_prop\n"
        )
        open_explicit_ident_multiline = (
            "open _root_.Turing.MultiTapeTM\n"
            "  (ComputableInPolyTime encBits encUnary)\n"
            "theorem p : ComputableInPolyTime f encBits encBits := by\n"
            "  have h1 := unary_add' f g\n"
            "  have h2 := unary_mul' g h\n"
            "  have h3 := fst encBits encBits\n"
            "  fun_prop\n"
        )
        # 9. Non-polytime dot calls inside `open ComputableInPolyTime`:
        # `encUnary.injective.comp`, `·.comp q`, `Computable.encode.comp`, `s.prod fun ...`,
        # `⟨a, b⟩.fst`, and `x |>.fst`.
        spurious_dot_calls = (
            "open ComputableInPolyTime\n"
            "noncomputable def encA : α ↪ List Bool :=\n"
            "  ⟨fun x => encUnary (idx x), encUnary.injective.comp idx_injective⟩\n"
            "theorem p (s : Finset ℕ) (ps : List (Polynomial ℕ)) (q : Polynomial ℕ) :\n"
            "    ComputableInPolyTime f encBits encBits := by\n"
            "  have h1 := ps.map (·.comp q)\n"
            "  have h2 := Computable.encode.comp g\n"
            "  have h3 := s.prod fun i => i + 1\n"
            "  have h4 := s.prod (fun i => i + 1)\n"
            "  have h5 := ⟨1, 2⟩.fst\n"
            "  have h6 := (1, 2) |>.fst\n"
            "  have h7 := (1, 2) |>.snd\n"
            "  fun_prop\n"
        )
        for label, src in (
            ("open_fun_prop", open_fun_prop),
            ("attr_only", attr_only),
            ("closed_section", closed_section),
            ("before_open", before_open),
            ("non_poly_receivers", non_poly_receivers),
            ("open_scoped", open_scoped),
            ("open_hiding", open_hiding),
            ("local_dedent", local_dedent),
            ("multiline_local_no_leak", multiline_local_no_leak),
            ("open_explicit_ident", open_explicit_ident),
            ("open_explicit_ident_multiline", open_explicit_ident_multiline),
            ("spurious_dot_calls", spurious_dot_calls),
        ):
            with self.subTest(label=label):
                self.assertEqual(rules("CslibFrontier/Crypto/Foo.lean", HEADER + src), [])

        # `changed_ranges`: touching only qualified calls in a file with an earlier unchanged
        # `open ComputableInPolyTime in` reports the qualified-only wording.
        mixed_file = HEADER + open_in_proof + "\n" + qual_arith
        qual_start = next(
            i for i, ln in enumerate(mixed_file.splitlines(), 1)
            if "ComputableInPolyTime.unary_add'" in ln
        )
        hits_qual_only = cta.scan_file(
            "CslibFrontier/Crypto/Foo.lean", mixed_file, [(qual_start, qual_start + 2)]
        )
        self.assertEqual([h.rule for h in hits_qual_only], ["polytime-bypass"])
        self.assertIn("bool_*", hits_qual_only[0].message)

        # `changed_ranges`: only newly added/modified lines count toward the >= 3 threshold.
        full_open = HEADER + open_in_proof
        open_line = next(i for i, ln in enumerate(full_open.splitlines(), 1) if "have hw" in ln)
        self.assertEqual(
            rules("CslibFrontier/Crypto/Foo.lean", full_open, [(open_line, open_line)]), []
        )
        self.assertEqual(
            rules("CslibFrontier/Crypto/Foo.lean", full_open, [(open_line, open_line + 2)]),
            ["polytime-bypass"],
        )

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
        # `hM` / `hW` still referenced later in the same proof scope (LampChart/Coding:651-654).
        lamp_chart_used_later = (
            "theorem t (M : ℕ) (hpos : 0 < M) (ε : ℝ) (hε : ε ≤ 1 / 2) : (0 : ℝ) < M := by\n"
            "  have hM : (0 : ℝ) < M := by exact_mod_cast hpos\n"
            "  have hw := helper ε (by linarith)\n"
            "  exact hM\n"
        )
        # `hpos` needed by a later proof term after `have hedg := by linarith` (RandomWalk:295-298).
        random_walk_used_later = (
            "theorem t (E : ℕ) (hE : 0 < E) : (0 : ℝ) < (2 * E : ℝ)⁻¹ := by\n"
            "  have hpos : (0 : ℝ) < 2 * E := by exact_mod_cast hE\n"
            "  have hedg : (E : ℝ) ≠ 0 := by linarith\n"
            "  exact inv_pos.mpr hpos\n"
        )
        # `hk1` followed by unrelated `ℕ` `have := by nlinarith` and used later (Ironing:1784).
        ironing_used_later = (
            "theorem t (k : ℕ) (hk : 2 ≤ k) : (1 : ℝ) < k := by\n"
            "  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)\n"
            "  have hsq_pos : 1 ≤ k ^ 2 := by nlinarith\n"
            "  exact hk1\n"
        )
        # `(n)linarith only [...]` omitting `hname` (single-line and multi-line).
        linarith_only_omits = (
            "theorem t (n : ℕ) (hn : 1 ≤ n) (L : ℝ) (hL : 0 ≤ L) : 0 ≤ L := by\n"
            "  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn\n"
            "  have hL0 : 0 ≤ L := by linarith only [hL]\n"
            "  exact hL0\n"
        )
        # Multi-line `nlinarith [...]` passing `hT` / `huR` as non-bare proof arguments (GateSweep:585).
        multiline_non_bare_arg = (
            "theorem t (a b : ℕ) (h1 : a ≤ b) : (0 : ℝ) ≤ b := by\n"
            "  have hT : (a : ℝ) ≤ b := by\n"
            "    exact_mod_cast h1\n"
            "  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hT 2,\n"
            "    sub_nonneg.2 hT]\n"
        )
        # `hname` used via dot projection `hpos.le` inside `linarith [...]`.
        dot_proj_in_linarith = (
            "theorem t (n : ℕ) (hn : 0 < n) : (0 : ℝ) ≤ n := by\n"
            "  have hpos : (0 : ℝ) < n := by exact_mod_cast hn\n"
            "  linarith [hpos.le]\n"
        )
        # Inline `(by linarith)` followed on the same line by a later use of `hname`.
        inline_lin_then_hname_same_line = (
            "theorem t (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 < x) : (0 : ℝ) < x * n := by\n"
            "  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn\n"
            "  exact mul_pos (by linarith) hn0\n"
        )
        # Sibling bullet: `have` in first bullet is out of scope in second bullet.
        sibling_bullet_emc = (
            "theorem t (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b ∧ (0 : ℝ) ≤ 1 := by\n"
            "  constructor\n"
            "  · have h1 : (a : ℝ) ≤ b := by exact_mod_cast h\n"
            "    exact h1\n"
            "  · linarith\n"
        )
        # Explicit non-field `have` target (`ℤ`) after field `exact_mod_cast` (Curvature/Fan:457).
        nonfield_have_target = (
            "theorem t (T : ℕ) (hT : 0 < T) (a : ℤ) (ha : 0 ≤ a) : (0 : ℝ) ≤ T := by\n"
            "  have hT' : (0 : ℝ) < T := by exact_mod_cast hT\n"
            "  have k2 : (0 : ℤ) ≤ a := by linarith\n"
            "  positivity\n"
        )
        # Parameterized `have hq (p : I) : ... := by exact_mod_cast ...` (universally quantified).
        param_have_emc = (
            "theorem t (I : Type) (f : I → ℕ) (hf : ∀ p, 1 ≤ f p) (p : I) : (0 : ℝ) < f p := by\n"
            "  have hq (p : I) : (1 : ℝ) ≤ f p := by exact_mod_cast hf p\n"
            "  linarith [hq p]\n"
        )
        # Same-line `push_cast` separated from `linarith` by `rw [...]` (Flat/Rate:235).
        push_rw_inline_lin = (
            "theorem t (x : ℝ) : x ≤ x := by\n"
            "  exact foo (by push_cast; rw [Real.sqrt_sq (by linarith)])\n"
        )
        push_rw_then_lin = (
            "theorem t (x : ℝ) : x ≤ x := by\n"
            "  push_cast; rw [h]; linarith\n"
        )
        # Next-line `push_cast` followed by `exact ... (by linarith)`, `have`, or sibling bullet.
        push_then_exact_inline = (
            "theorem t (x : ℝ) : x ≤ x := by\n"
            "  push_cast\n"
            "  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)\n"
        )
        push_then_unrelated_have = (
            "theorem t (x : ℝ) : x ≤ x := by\n"
            "  push_cast at h17\n"
            "  have hs2 : (0 : ℝ) ≤ 1 := by nlinarith\n"
            "  exact hs2\n"
        )
        push_then_sibling_bullet = (
            "theorem t (x : ℝ) : x ≤ x ∧ x ≤ x := by\n"
            "  · push_cast\n"
            "  · linarith\n"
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
            lamp_chart_used_later,
            random_walk_used_later,
            ironing_used_later,
            linarith_only_omits,
            multiline_non_bare_arg,
            dot_proj_in_linarith,
            inline_lin_then_hname_same_line,
            sibling_bullet_emc,
            nonfield_have_target,
            param_have_emc,
            push_rw_inline_lin,
            push_rw_then_lin,
            push_then_exact_inline,
            push_then_unrelated_have,
            push_then_sibling_bullet,
        ):
            with self.subTest(src=src.splitlines()[1]):
                self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + src), [])

        # Positive cases that MUST still trigger:
        # 1. Leading bullet `· push_cast` matching effective proof indent.
        bullet_push = (
            "theorem t (x : ℝ) : x ≤ x := by\n"
            "  · push_cast\n"
            "    linarith\n"
        )
        # 2. Multi-line `have` wrapping across lines before `exact_mod_cast`.
        multiline_have_emc = (
            "theorem t (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b := by\n"
            "  have hab :\n"
            "      (a : ℝ) ≤ b := by\n"
            "    exact_mod_cast h\n"
            "  linarith\n"
        )
        # 3. Same-line `<;> push_cast <;> linarith` and `push_cast` before `constructor <;> linarith`.
        split_push_lin = (
            "theorem t (x : ℝ) : x ≤ x := by\n"
            "  split_ifs <;> push_cast <;> linarith\n"
        )
        push_constructor_lin = (
            "theorem t (x : ℝ) : x ≤ x ∧ x ≤ x := by\n"
            "  push_cast\n"
            "  constructor <;> linarith\n"
        )
        # 4. Second inline `(by push_cast; linarith)` on a line whose earlier `push_cast`
        # closed with `exact` (even when the earlier call was `push_cast [bar]`).
        second_push_on_line = (
            "theorem t (x : ℝ) : x ≤ x := by\n"
            "  exact foo (by push_cast; exact hx) (by push_cast; linarith)\n"
        )
        second_push_after_args = (
            "theorem t (x : ℝ) : x ≤ x := by\n"
            "  exact foo (by push_cast [bar]; exact hx) (by push_cast; linarith)\n"
        )
        # 5. Multi-line `linarith [\n h1,\n h2]` passing `h1` as a bare element.
        multiline_bare_lin_arg = (
            "theorem t (a b : ℕ) (hab : a ≤ b) : (a : ℝ) ≤ b + 1 := by\n"
            "  have h1 : (a : ℝ) ≤ b := by exact_mod_cast hab\n"
            "  linarith [\n"
            "    h1,\n"
            "    zero_le_one]\n"
        )
        # 6. Sibling bullet reusing the same short name `h` does not suppress the first bullet.
        sibling_reuses_short_name = (
            "theorem t (a b c d : ℕ) (hab : a ≤ b) (hcd : c ≤ d) : (a : ℝ) ≤ b ∧ (c : ℝ) ≤ d := by\n"
            "  constructor\n"
            "  · have h : (a : ℝ) ≤ b := by exact_mod_cast hab\n"
            "    linarith\n"
            "  · have h : (c : ℝ) ≤ d := by exact_mod_cast hcd\n"
            "    exact h\n"
        )
        # 7. Field `have` target containing an inner `: ℕ` cast still triggers.
        field_have_with_inner_nat = (
            "theorem t (n u : ℕ) (hun : u ≤ n) : (u : ℝ) ≤ n := by\n"
            "  have hun' : (u : ℝ) ≤ n := by exact_mod_cast hun\n"
            "  have hkey : (u : ℝ) ≤ ((n - u : ℕ) : ℝ) + u := by nlinarith\n"
            "  linarith\n"
        )
        # 8. Inline `(by linarith [h1 (x), hM])` with inner parens before bare `hM` still triggers.
        inline_lin_inner_parens_bare = (
            "theorem t (n : ℕ) (hn : 0 < n) (x : ℝ) : (0 : ℝ) < n := by\n"
            "  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn\n"
            "  exact foo (by linarith [bar (x), hn0])\n"
        )
        # 9. `ℚ → ℝ` (`Rat.cast`) and `ℝ≥0 → ℝ` (`NNReal.toReal`) casts stay detected.
        rat_cast_emc = (
            "theorem t (q : ℚ) (hq : q < 1) : (q : ℝ) < 2 := by\n"
            "  have hq' : (q : ℝ) < 1 := by exact_mod_cast hq\n"
            "  linarith\n"
        )
        nnreal_cast_emc = (
            "theorem t (x : ℝ≥0) (hx : x ≤ 1) : (x : ℝ) ≤ 2 := by\n"
            "  have hx' : (x : ℝ) ≤ 1 := by exact_mod_cast hx\n"
            "  linarith\n"
        )
        for label, src in (
            ("bullet_push", bullet_push),
            ("multiline_have_emc", multiline_have_emc),
            ("split_push_lin", split_push_lin),
            ("push_constructor_lin", push_constructor_lin),
            ("second_push_on_line", second_push_on_line),
            ("second_push_after_args", second_push_after_args),
            ("multiline_bare_lin_arg", multiline_bare_lin_arg),
            ("sibling_reuses_short_name", sibling_reuses_short_name),
            ("field_have_with_inner_nat", field_have_with_inner_nat),
            ("inline_lin_inner_parens_bare", inline_lin_inner_parens_bare),
            ("rat_cast_emc", rat_cast_emc),
            ("nnreal_cast_emc", nnreal_cast_emc),
        ):
            with self.subTest(label=label):
                self.assertEqual(
                    rules("CslibFrontier/Area/A.lean", HEADER + src), ["cast-linarith-bypass"]
                )

        # Same-line `push_cast; linarith` followed by another `linarith` does not double-report.
        two_goals = (
            "theorem t (x : ℝ) : x ≤ x := by\n"
            "  · push_cast; linarith\n"
            "  · linarith\n"
        )
        self.assertEqual(len(cta.scan_file("CslibFrontier/Area/A.lean", HEADER + two_goals)), 1)

        # Downward/non-field casts (`ℝ → ℕ`, `ENat → ℕ`), multi-step `have ... := by rw; exact_mod_cast`,
        # intervening `field_simp`, and non-field `calc`/`have` (`ℤ`) `push_cast; nlinarith` do not trigger.
        downward_real_to_nat = (
            "theorem t (n : ℕ) (h : (5 : ℝ) ≤ n) : (0 : ℝ) < n := by\n"
            "  have hn : 5 ≤ n := by exact_mod_cast h\n"
            "  linarith\n"
        )
        multistep_have_emc = (
            "theorem t (n : ℕ) (x : ℝ) (h : n ≤ 5) : (n : ℝ) ≤ 6 := by\n"
            "  have h1 : (n : ℝ) ≤ 5 := by\n"
            "    rw [add_zero]\n"
            "    exact_mod_cast h\n"
            "  linarith\n"
        )
        intervening_field_simp = (
            "theorem t (k : ℕ) (x : ℝ) (hk : k ≤ 5) : (k : ℝ) ≤ 6 := by\n"
            "  have hk' : (k : ℝ) ≤ 5 := by exact_mod_cast hk\n"
            "  field_simp\n"
            "  linarith\n"
        )
        nonfield_calc_push_cast = (
            "theorem t (a b : ℕ) (x : ℝ) : (a : ℤ) ≤ b := by\n"
            "  calc (a : ℤ) ≤ (b : ℤ) := by\n"
            "        dsimp only; push_cast; nlinarith\n"
        )
        for label, src in (
            ("downward_real_to_nat", downward_real_to_nat),
            ("multistep_have_emc", multistep_have_emc),
            ("intervening_field_simp", intervening_field_simp),
            ("nonfield_calc_push_cast", nonfield_calc_push_cast),
        ):
            with self.subTest(label=label):
                self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + src), [])

        # Generic `[Field K]` target in `have ... := by exact_mod_cast` still triggers.
        generic_field_emc = (
            "theorem t {K : Type*} [Field K] [LinearOrder K] (n : ℕ) (h : 0 < n) : (0 : K) < n := by\n"
            "  have hn : (0 : K) < n := by exact_mod_cast h\n"
            "  linarith\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Area/A.lean", HEADER + generic_field_emc),
            ["cast-linarith-bypass"],
        )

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

        # Extended `pmf_swap` recall: `PMF.bind_comm` paired within 4 lines in the same branch
        # with `congr 1; funext`/`ext`, `congr 1 with`, multiline `congr 1\n funext`, or
        # `congrArg _ (funext ...)`, in either order.
        for label, snippet in (
            (
                "congr1_semi_funext",
                "theorem t : True := by\n  rw [PMF.bind_comm]\n  congr 1; funext x\n",
            ),
            (
                "congr1_semi_ext",
                "theorem t : True := by\n  rw [PMF.bind_comm]\n  congr 1; ext x\n",
            ),
            (
                "congr1_with",
                "theorem t : True := by\n  conv_rhs => rw [PMF.bind_comm]\n  congr 1 with k : 1\n",
            ),
            (
                "congr1_multiline_funext",
                "theorem t : True := by\n  rw [PMF.bind_comm]\n  congr 1\n  funext x\n",
            ),
            (
                "congr1_multiline_funext_blank_line",
                "theorem t : True := by\n  rw [PMF.bind_comm]\n  congr 1\n\n  funext x\n",
            ),
            (
                "same_case_arm",
                "theorem t : True := by\n  cases h\n  case inl =>\n"
                "    rw [PMF.bind_comm]\n    congr 1; funext x\n",
            ),
            (
                "congr1_before_bind_comm",
                "theorem t : True := by\n  congr 1 with m : 1\n  exact PMF.bind_comm _ _ _\n",
            ),
            (
                "congrArg_hole_funext",
                "theorem t : True := by\n  rw [PMF.bind_comm]\n  refine congrArg _ (funext fun x => ?_)\n",
            ),
            (
                "same_line_congrArg_bind_comm",
                "theorem t : True := by\n  exact congrArg _ (funext fun _ => PMF.bind_comm _ _ _)\n",
            ),
        ):
            with self.subTest(label=label):
                h_ext = cta.scan_file("CslibFrontier/Crypto/A.lean", HEADER + snippet)
                self.assertEqual([h.rule for h in h_ext], ["pmf-bypass"])
                self.assertIn("pmf_swap", h_ext[0].message)

        # Negative controls for `pmf_swap` branch:
        # 1. Lone `PMF.bind_comm`.
        # 2. Command already invoking `pmf_swap` or `pmf_hoist` in tactic position.
        # 3. Cross-`have` boundary (both tactic-mode and term-mode `have`) and branch boundary.
        # 4. Separated by > 4 lines.
        for label, clean in (
            ("only_comm", "theorem t : True := by\n  rw [PMF.bind_comm]\n"),
            (
                "has_pmf_swap",
                "theorem t : True := by\n  rw [PMF.bind_comm]\n  congr 1 with x : 1\n  pmf_swap\n",
            ),
            (
                "has_pmf_hoist",
                "theorem t : True := by\n  pmf_hoist μ\n  rw [PMF.bind_comm]\n  congr 1; funext x\n",
            ),
            (
                "cross_tactic_have",
                "theorem t : True := by\n"
                "  have h1 : True := by\n"
                "    rw [PMF.bind_comm]\n"
                "  congr 1; funext x\n",
            ),
            (
                "cross_term_have",
                "theorem t : True := by\n"
                "  have h1 : True :=\n"
                "    PMF.bind_comm _ _ _\n"
                "  congr 1; funext x\n",
            ),
            (
                "enter_later_have",
                "theorem t : True := by\n"
                "  congr 1; funext x\n"
                "  have h1 := PMF.bind_comm _ _ _\n",
            ),
            (
                "cross_bullet",
                "theorem t : True := by\n"
                "  · rw [PMF.bind_comm]\n"
                "  · congr 1; funext x\n",
            ),
            (
                "cross_case_arm",
                "theorem t : True := by\n"
                "  cases h\n"
                "  case inl =>\n"
                "    rw [PMF.bind_comm]\n"
                "  case inr =>\n"
                "    congr 1; funext x\n",
            ),
            (
                "cross_inline_case_arm",
                "theorem t : True := by\n"
                "  cases h\n"
                "  case inl => rw [PMF.bind_comm]\n"
                "  congr 1; funext x\n",
            ),
            (
                "cross_next_arm",
                "theorem t : True := by\n"
                "  cases h\n"
                "  next =>\n"
                "    rw [PMF.bind_comm]\n"
                "  next =>\n"
                "    congr 1; funext x\n",
            ),
            (
                "congr1_funext_gap_3",
                "theorem t : True := by\n"
                "  rw [PMF.bind_comm]\n"
                "  congr 1\n\n\n  funext x\n",
            ),
            (
                "too_far",
                "theorem t : True := by\n"
                "  rw [PMF.bind_comm]\n"
                "  have a := 1\n"
                "  have b := 2\n"
                "  have c := 3\n"
                "  have d := 4\n"
                "  congr 1; funext x\n",
            ),
        ):
            with self.subTest(label=label):
                self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + clean), [])

        # Non-tactic identifier `pmf_swap` (including at line start in the return type before
        # `by`) must NOT suppress.
        for label, non_tac_swap in (
            (
                "let_binding",
                "theorem t : True := by\n"
                "  let pmf_swap := 0\n"
                "  rw [PMF.bind_comm]\n"
                "  congr 1; funext x\n",
            ),
            (
                "return_type_line_start",
                "theorem t (pmf_swap : Nat → Nat) (a b : Nat) :\n"
                "    pmf_swap a = b := by\n"
                "  rw [PMF.bind_comm]\n"
                "  congr 1; funext x\n",
            ),
        ):
            with self.subTest(label=label):
                self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + non_tac_swap), ["pmf-bypass"])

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
        # `omega` inside `Finset.card_image_of_injective` / `card_image_of_injOn` injectivity
        # side-goal only (CountingSAT:329-331) does not trigger.
        card_image_inj_only = (
            "theorem t : True := by\n"
            "  rw [heq, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,\n"
            "    Finset.card_singleton, Finset.card_image_of_injective _ (fun _ _ h => by omega),\n"
            "    Finset.card_range]\n"
        )
        card_image_injOn_multiline = (
            "theorem t : True := by\n"
            "  rw [Finset.card_union_of_disjoint hd1, Finset.card_insert_of_notMem hnot,\n"
            "    Finset.card_image_of_injOn (\n"
            "      fun a _ b _ h => by\n"
            "        dsimp at h; omega)]\n"
        )
        # Outer `omega` after `Finset.card_image_of_injective` side-goal still triggers,
        # including when `Finset.card_image_of_injective` ends a line before `exact foo (by omega)`.
        card_image_inj_with_outer_omega = (
            "theorem t : True := by\n"
            "  rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,\n"
            "    Finset.card_image_of_injective _ (fun _ _ h => by omega)]\n"
            "  omega\n"
        )
        card_image_inj_next_line_tactic = (
            "theorem t : True := by\n"
            "  have h1 := Finset.card_union_of_disjoint hd1\n"
            "  have h2 := Finset.card_le_card hsub\n"
            "  have h3 := Finset.card_image_of_injective s hf\n"
            "  exact foo (by omega)\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + one_lemma), [])
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + no_omega), [])
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + across_branch), [])
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + cast_sub_only), [])
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + card_image_inj_only), [])
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + card_image_injOn_multiline), [])
        self.assertEqual(
            rules("CslibFrontier/Area/A.lean", HEADER + card_image_inj_with_outer_omega),
            ["finset-card-bypass"],
        )
        self.assertEqual(
            rules("CslibFrontier/Area/A.lean", HEADER + card_image_inj_next_line_tactic),
            ["finset-card-bypass"],
        )
        # Prefix `open Classical in` theorem still triggers; calling `finset_card` in the same
        # declaration suppresses; cross-`have ... := by` block and inline-`by` cross-line leakage
        # are excluded.
        prefixed_fc = "open Classical in\n" + code
        self.assertEqual(
            rules("CslibFrontier/Area/A.lean", HEADER + prefixed_fc), ["finset-card-bypass"]
        )
        with_finset_card = (
            "theorem t : True := by\n"
            "  have h1 := Finset.card_union_add_card_inter s t\n"
            "  have h2 := Finset.card_le_card hsub\n"
            "  finset_card\n"
            "  omega\n"
        )
        cross_have_by = (
            "theorem t : True := by\n"
            "  have hc3 : s.card = 3 := by\n"
            "    rw [Finset.card_insert_of_notMem h1]\n"
            "  have := Finset.card_le_card hsub\n"
            "  omega\n"
        )
        inline_by_leak = (
            "theorem t : True := by\n"
            "  have h1 := f.trans (by have := Finset.card_insert_le a s; omega)\n"
            "  have h2 := g.trans (by have := Finset.card_insert_le b s; omega)\n"
            "  trivial\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + with_finset_card), [])
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + cross_have_by), [])
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + inline_by_leak), [])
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

        # Dot-notation `h.induction with` and term-mode `EqvGen.rec` with boilerplate lambdas.
        dot_ind = (
            "theorem t (h : Relation.EqvGen r a b) : f a = f b := by\n"
            "  h.induction with\n"
            "  | rel _ _ hr => exact hr\n"
            "  | refl _ => rfl\n"
            "  | symm _ _ _ ih => exact ih.symm\n"
            "  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2\n"
        )
        term_rec = (
            "theorem t (h : Relation.EqvGen r a b) : f a = f b :=\n"
            "  Relation.EqvGen.rec (fun _ _ hr => hr) (fun _ => rfl)\n"
            "    (fun _ _ _ ih => ih.symm) (fun _ _ _ _ _ ih1 ih2 => ih1.trans ih2) h\n"
        )
        term_rec_nontrivial = (
            "theorem t (h : Relation.EqvGen r a b) : P a b :=\n"
            "  Relation.EqvGen.rec (fun _ _ hr => hr) (fun _ => rfl)\n"
            "    (fun _ _ _ ih => ih.symm) (fun _ _ _ _ _ ih1 ih2 => combine ih1 ih2) h\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + dot_ind), ["eqvgen-induction"])
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + term_rec), ["eqvgen-induction"])
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + term_rec_nontrivial), [])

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

        # Single-line-below simple `else` expression still triggers.
        multiline_simple_else = (
            "def f (col : Fin n → C) (c : C) : Option (Fin n) :=\n"
            "  if h : ∃ i : Fin n, col i = c then\n"
            "    some h.choose\n"
            "  else\n"
            "    none\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Area/A.lean", HEADER + multiline_simple_else),
            ["function-extend-handroll"],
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
        # Domain type or LHS depending on RHS (`SingleEquationCounting:73`): `Function.extend` is non-dependent.
        dep_domain = (
            "def eqPoly (word : List Bool) : MvPolynomial (Fin word.length) Int :=\n"
            "  if h : ∃ t : Term word.length, encTerm word.length t = word then\n"
            "    h.choose.toPolynomial\n"
            "  else 1\n"
        )
        # Long multi-`let` `then` branch exceeding the `else` window (`Subdivision:896`).
        long_then_no_else_in_window = (
            "def dartBp (p : X) : Finset X :=\n"
            "  if h : ∃ s0 : Unit, edgePoint d s0 = p then\n"
            "    let s0 := Classical.choose h\n"
            + "".join(f"    let v{i} := someLongExpressionNameForPadding s0 {i}\n" for i in range(6))
            + "    {edgePoint d s0}\n"
            "  else ∅\n"
        )
        # Nested `if ... then ... else` inside the `then` branch (`GSP:493`).
        nested_if_in_then = (
            "def bid (σ : Fin k → ι) (j : ι) : ℝ :=\n"
            "  if h : ∃ i : Fin k, σ i = j then\n"
            "    let i := Classical.choose h\n"
            "    if hi : 0 < i.val then f i else v j\n"
            "  else v j\n"
        )
        # `match` inside `then` branch (`ReadOnceBranchingProgram:122`).
        match_in_then = (
            "def tests (p : Fin n × Option Bool) : List Nat :=\n"
            "  if h : ∃ e : Edge, edgeEntry e = p.1 then\n"
            "    match p.2 with\n"
            "    | none => [h.choose.val]\n"
            "    | some _ => []\n"
            "  else []\n"
        )
        # Multi-line `else` block starting with `let ...` (`OneInclusionGraph:297`).
        multiline_let_else = (
            "def predict (S : Fin m → α × Bool) (x : α) : Bool :=\n"
            "  if hmem : ∃ j : Fin m, (S j).1 = x then\n"
            "    (S hmem.choose).2\n"
            "  else\n"
            "    let U := insert x Finset.univ\n"
            "    let R := U.filter fun _ => true\n"
            "    R.Nonempty\n"
        )
        # Multi-line non-`let` `else` block and `else if` chain.
        multiline_expr_else = (
            "def fallback (e : Fin n → Nat) (y : Nat) : Nat :=\n"
            "  if h : ∃ i : Fin n, e i = y then\n"
            "    h.choose.val\n"
            "  else\n"
            "    computeDefault\n"
            "      y\n"
        )
        else_if_chain = (
            "def chained (e : Fin n → Nat) (y : Nat) : Nat :=\n"
            "  if h : ∃ i : Fin n, e i = y then h.choose.val\n"
            "  else if y = 0 then 1 else 2\n"
        )
        # Reversed orientation `y = f x` and dotted target `p.1 = f a` also trigger.
        reversed_dotted = (
            "def f (g : Nat → Nat) (p : Nat × Nat) : Nat :=\n"
            "  if h : ∃ a, p.1 = g a then h.choose + p.2 else 0\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Area/A.lean", HEADER + reversed_dotted),
            ["function-extend-handroll"],
        )

        # `else` branch referencing `h` as a proof term (e.g. `Subtype` proof) must not trigger.
        uses_proof_h_else = (
            "def inv (v : Nat) : { x // ¬ ∃ a, x = g a } ⊕ Nat :=\n"
            "  if h : ∃ a, v = g a then .inr h.choose\n"
            "  else .inl ⟨v, fun a ha => h ⟨a, ha⟩⟩\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + uses_proof_h_else), [])

        for src in (
            bounded_mem,
            const_rhs,
            conjunction,
            uses_proof_h,
            no_eq,
            no_choose,
            dep_domain,
            long_then_no_else_in_window,
            nested_if_in_then,
            match_in_then,
            multiline_let_else,
            multiline_expr_else,
            else_if_chain,
        ):
            with self.subTest(src=src.splitlines()[0]):
                self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + src), [])

    def test_tactic_mode_def(self) -> None:
        code = (
            "def badDef (n : Nat) : Nat := by\n"
            "  exact n + 1\n"
            "def classicalDef (n : Nat) : Nat := by\n"
            "  classical\n"
            "  exact n + 1\n"
            "def classicalInline (n : Nat) : Nat := by classical; exact n\n"
            "def classicalIdent (n : Nat) : Nat := by\n"
            "  exact classical_val n\n"
            "def goodDef (n : Nat) : Nat := n + 1\n"
            "def defaultProof (h : True := by trivial) : Nat := 0\n"
            "abbrev okAbbrev : Nat := by exact 0\n"
            "instance okInst : Nonempty Nat := by exact ⟨0⟩\n"
            "theorem okThm : True := by trivial\n"
            "lemma okLem : True := by trivial\n"
        )
        hits = cta.scan_file("CslibFrontier/Area/A.lean", HEADER + code)
        self.assertEqual(
            [(h.rule, "open Classical in" in h.message) for h in hits],
            [
                ("tactic-mode-def", False),
                ("tactic-mode-def", True),
                ("tactic-mode-def", True),
                ("tactic-mode-def", False),
            ],
        )
        self.assertIn("badDef", hits[0].message)
        self.assertIn("classicalDef", hits[1].message)
        self.assertIn("classicalInline", hits[2].message)
        self.assertIn("classicalIdent", hits[3].message)

        # Leading `omit ... in` and `open scoped ... in` prefixes before `def ... := by`.
        prefixed_defs = (
            "omit [DecidableEq V] in\n"
            "private noncomputable def omittedDef (n : Nat) : Nat := by\n"
            "  classical\n"
            "  exact n\n"
            "open scoped MatrixOrder in\n"
            "def scopedDef (n : Nat) : Nat := by\n"
            "  exact n + 1\n"
        )
        hits_pref = cta.scan_file("CslibFrontier/Area/A.lean", HEADER + prefixed_defs)
        self.assertEqual(
            [(h.rule, "open Classical in" in h.message) for h in hits_pref],
            [("tactic-mode-def", True), ("tactic-mode-def", False)],
        )
        self.assertIn("omittedDef", hits_pref[0].message)
        self.assertIn("scopedDef", hits_pref[1].message)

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

        # Declarations binding a `Type → Type _` functor/monad (e.g. `List.filterM`/`findM?`
        # wrappers where Lean core fixes `m : Type → Type u`) are skipped.
        monad_wrappers = (
            "theorem filterM_pure {α : Type} {m : Type → Type*} [Monad m] (xs : List α) : True := trivial\n"
            "theorem findM?_nil {m : Type → Type u} [Monad m] {α : Type} (p : α → m Bool) : True := trivial\n"
            "theorem map_filterM {α : Type} {m n : Type → Type*} [Monad m] [Monad n] : True := trivial\n"
        )
        self.assertEqual(rules("CslibFrontier/Foundations/Control/Monad/A.lean", HEADER + monad_wrappers), [])

        # Mixed `Type` + `Type*` without a `Type → Type _` binder still flags the `Type` binder.
        mixed_no_ctor = "theorem mixed (X : Type) {Y : Type*} : True := trivial\n"
        self.assertEqual(
            rules("CslibFrontier/Foundations/A.lean", HEADER + mixed_no_ctor),
            ["foundations-mono-type"],
        )

        # `-- mono-type: <reason>` opt-out annotations (inline, directly above, or above attached
        # `/-- ... -/` docstrings and `@[...]` attributes) suppress the advisory, whereas a blank
        # line breaks attachment and unannotated declarations still trigger.
        annotated_file = (
            "-- mono-type: pinned by external API\n"
            "theorem ok_annotated_above {α : Type} : True := trivial\n"
            "theorem ok_annotated_inline {α : Type} : True := trivial -- mono-type: external API\n"
            "-- mono-type: pinned by external API\n"
            "/-- Documented theorem.\n"
            "Second line. -/\n"
            "@[simp]\n"
            "theorem ok_doc_annotated {α : Type} : True := trivial\n"
            "-- mono-type: separated by blank line does not attach\n"
            "\n"
            "theorem bad_blank_gap {α : Type} : True := trivial\n"
            "-- mono-type:\n"
            "theorem bad_empty_reason {α : Type} : True := trivial\n"
        )
        hits_ann = cta.scan_file("CslibFrontier/Foundations/A.lean", HEADER + annotated_file)
        self.assertEqual(
            [h.message.split("`")[1] for h in hits_ann],
            ["theorem bad_blank_gap", "theorem bad_empty_reason"],
        )

        # `Type`-pinned type constructors (`PartyTensor`, `PPExpr`, `DimCalculus`, `HadamardClass`,
        # `Covering`/`CoveredBy`, `ClockedComp`) and dependent `... → Type` families exclude the
        # pinned binders, while non-dependent binders (`localApply_sum`) and scalar/module rings
        # (`[Field K]`, `[AddCommGroup E] [Module K E]`) are still flagged.
        pinned_decls = (
            "structure PartyTensor (I : Type) where\n  val : Nat\n"
            "theorem localApply_prod {κ : Type} {α : κ → I → Type} (x : PartyTensor I) : True := trivial\n"
            "theorem localApply_sum {I : Type*} {α : I → Type} {κ : Type} (x : PartyTensor I) : True := trivial\n"
            "theorem pp_ker {m : Type} (e : PPExpr m) : True := trivial\n"
            "theorem had_mem {Y : Type} (h : HadamardClass Y) : True := trivial\n"
            "theorem cov_mul {κ : Type} (h : D.CoveredBy t b) : True := trivial\n"
            "theorem clk_eval {α : Type} (c : ClockedComp α) : True := trivial\n"
            "theorem scalar_ring {K : Type} [Field K] {I : Type} (x : PartyTensor I) : True := trivial\n"
        )
        hits_pin = cta.scan_file(
            "CslibFrontier/Foundations/LinearAlgebra/Tensor/Party/A.lean", HEADER + pinned_decls
        )
        self.assertEqual(
            [h.message.split("`")[1] for h in hits_pin],
            ["theorem scalar_ring"],
        )
        # Non-dependent `{κ : Type}` without `PartyTensor` in signature (`localApply_sum` shape).
        nondep_family = (
            "theorem localApply_sum {I : Type*} {α β : I → Type} {κ : Type} : True := trivial\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Foundations/LinearAlgebra/A.lean", HEADER + nondep_family),
            ["foundations-mono-type"],
        )

        # Public-section `variable (... : Type)` binders are flagged; private sections of `module`
        # files, `variable ... in def`, functor/monad files (`Type → Type _`), `ClockedComp`
        # sections, and `PartyTensor` index binders are skipped, while scalar-ring `variable`
        # binders in `PartyTensor` sections remain flagged.
        var_pub = (
            "module\n"
            "public import CslibFrontier.Init\n"
            "variable {Priv : Type}\n"
            "public section\n"
            "section PlainSec\n"
            "variable {α β : Type}\n"
            "end PlainSec\n"
            "variable (K : Type) in\n"
            "private theorem priv_in : True := trivial\n"
            "-- mono-type: pinned by API\n"
            "variable {Ann : Type}\n"
            "section PartySec\n"
            "variable {K : Type} [Field K] {I : Type}\n"
            "def p_use : PartyTensor I := sorry\n"
            "end PartySec\n"
            "section ClockSec\n"
            "variable {γ : Type}\n"
            "def c_use : ClockedComp γ := sorry\n"
            "end ClockSec\n"
        )
        hits_var = cta.scan_file("CslibFrontier/Foundations/Data/A.lean", var_pub)
        self.assertEqual([h.rule for h in hits_var], ["foundations-mono-type", "foundations-mono-type"])
        self.assertIn("{α β : Type}", hits_var[0].message)
        self.assertIn("`variable`", hits_var[0].message)
        self.assertIn("{K : Type}", hits_var[1].message)

        # File with `Type → Type _` functor/monad binder suppresses `variable` in `section Pure`.
        var_monad_file = (
            HEADER
            + "section Poly\n"
            + "variable {α : Type} {m : Type → Type w} [Monad m]\n"
            + "end Poly\n"
            + "section Pure\n"
            + "variable {α β : Type}\n"
            + "end Pure\n"
        )
        self.assertEqual(rules("CslibFrontier/Foundations/Data/A.lean", var_monad_file), [])

        # `[Module K E]` marks `E` as an unpinned scalar/module binder in `PartyTensor` decls,
        # whereas dotted heads like `[Module.Finite K E]` must NOT match `Module`, and long
        # malformed `[Module ... 0]` binders must run in linear time without backtracking.
        mod_decls = (
            "theorem mod_scalar {K : Type*} [Field K] {E : Type} [Module K E] (x : PartyTensor I) : True := trivial\n"
            "theorem mod_dotted {K : Type*} [Field K] {E : Type} [Module.Finite K E] (x : PartyTensor I) : True := trivial\n"
        )
        hits_mod = cta.scan_file(
            "CslibFrontier/Foundations/LinearAlgebra/Tensor/Party/A.lean", HEADER + mod_decls
        )
        self.assertEqual(
            [h.message.split("`")[1] for h in hits_mod],
            ["theorem mod_scalar"],
        )
        self.assertEqual(
            cta._mono_type_scalar_vars([
                (0, "[Module K E]"),
                (1, "[Module (R × S) M]"),
                (2, "[Module.Finite K F]"),
                (3, "[Module" + " " * 2000 + "a" * 2000 + " 0]"),
            ]),
            {"E", "M"},
        )

    def test_long_inline_def_by(self) -> None:
        tactics_15 = "".join(f"    have h{i} : True := trivial\n" for i in range(14)) + "    trivial\n"
        tactics_30 = "".join(f"    have h{i} : True := trivial\n" for i in range(29)) + "    trivial\n"
        tactics_29 = "".join(f"    have h{i} : True := trivial\n" for i in range(28)) + "    trivial\n"

        # 1. `def ... where` with two 15-line `by` fields (= 30 lines) triggers.
        where_def = (
            "def longWhere : MyStruct where\n"
            "  val := 0\n"
            "  proof1 := by\n"
            + tactics_15
            + "  proof2 := by\n"
            + tactics_15
        )
        hits = cta.scan_file("CslibFrontier/Area/A.lean", HEADER + where_def)
        self.assertEqual([h.rule for h in hits], ["long-inline-def-by"])
        self.assertIn("def longWhere", hits[0].message)
        self.assertIn("private theorem", hits[0].message)
        self.assertIn("proof_lengths.py", hits[0].message)

        # 2. `def ... := ⟨..., by ...⟩` where tactic body indents less than `else 0, by` (`ctrlGate` layout).
        ctrl_gate_like = (
            "private noncomputable def ctrlGateLike (x : Nat) : Subtype (fun _ : Nat => True) :=\n"
            "  ⟨if x = 0 then\n"
            "      0\n"
            "    else 1, by\n"
            + "".join(f"    have h{i} : True := trivial\n" for i in range(29))
            + "    trivial⟩\n"
        )
        hits_cg = cta.scan_file("CslibFrontier/Area/A.lean", HEADER + ctrl_gate_like)
        self.assertEqual([h.rule for h in hits_cg], ["long-inline-def-by"])
        self.assertIn("def ctrlGateLike", hits_cg[0].message)

        # 3. Named and anonymous `instance` (including `:= by` and `where`) trigger.
        inst_named = (
            "instance instBig : Nonempty Nat := by\n"
            + "".join(f"  have h{i} : True := trivial\n" for i in range(29))
            + "  exact ⟨0⟩\n"
        )
        inst_anon = (
            "instance : MyStruct where\n"
            "  proof := by\n"
            + tactics_30
        )
        hits_named = cta.scan_file("CslibFrontier/Area/A.lean", HEADER + inst_named)
        hits_anon = cta.scan_file("CslibFrontier/Area/A.lean", HEADER + inst_anon)
        self.assertEqual([h.rule for h in hits_named], ["long-inline-def-by"])
        self.assertIn("instance instBig", hits_named[0].message)
        self.assertEqual([h.rule for h in hits_anon], ["long-inline-def-by"])
        self.assertIn("`instance`", hits_anon[0].message)

        # 4. Prefix-wrapped `open Classical in` def triggers.
        prefixed = (
            "open Classical in\n"
            "noncomputable def prefixedDef : MyStruct where\n"
            "  proof := by\n"
            + tactics_30
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + prefixed), ["long-inline-def-by"])

        # 5. Top-level `def ... := by` is flagged ONLY by `tactic-mode-def` (Rule 7), not Rule 10.
        top_tactic_def = (
            "def topTac : Nat := by\n"
            + "".join(f"  have h{i} : True := trivial\n" for i in range(30))
            + "  exact 0\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + top_tactic_def), ["tactic-mode-def"])

        # 6. Exclusions: `meta def`, `meta section`, `termination_by`, `decreasing_by`, < 30 lines,
        # many 1-3 line `by omega` fields, default tactic binder in signature, comments/strings.
        meta_def = (
            "meta def m : MyStruct where\n"
            "  proof := by\n"
            + tactics_30
        )
        meta_sec = (
            "public meta section\n"
            "def inMetaSec : MyStruct where\n"
            "  proof := by\n"
            + tactics_30
            + "end\n"
        )
        rec_term = (
            "def recTerm (n : Nat) : Nat :=\n"
            "  if h : n = 0 then 0 else recTerm (n - 1)\n"
            "termination_by n\n"
            "decreasing_by\n"
            + tactics_30
        )
        rec_dec = (
            "def recDec (n : Nat) : Subtype (fun _ : Nat => True) :=\n"
            "  ⟨0, by\n"
            + tactics_30
            + "  ⟩\n"
            "decreasing_by omega\n"
        )
        under_threshold = (
            "def under30 : MyStruct where\n"
            "  proof := by\n"
            + tactics_29
        )
        many_short_fields = (
            "def shortFields : BigStruct where\n"
            + "".join(
                f"  f{i} := by\n    have a : True := trivial\n    have b : True := trivial\n    trivial\n"
                for i in range(15)
            )
        )
        many_inline_omega = (
            "def inlineOmegas (n : Nat) (hn : 40 < n) : List (Fin n) :=\n"
            "  [" + ",\n   ".join(f"⟨{i}, by omega⟩" for i in range(35)) + "]\n"
        )
        default_sig_by = (
            "def sigBy (h : True := by\n"
            + tactics_30
            + ") : Nat := 0\n"
        )
        by_in_ident_and_comments = (
            "def by_helper : MyStruct where\n"
            "  -- by\n"
            + "".join(f"  -- line {i}\n" for i in range(35))
            + '  s := "by\\n' + "\\n".join(f"line {i}" for i in range(35)) + '"\n'
            + "  val := by_helper_val\n"
        )
        # `rec_dec` embeds 30 tactic lines in the definition body BEFORE `decreasing_by omega`,
        # and `abbrev` with >= 30 embedded tactic lines both trigger (while `rec_term` with 30
        # tactic lines solely inside `decreasing_by` stays excluded).
        long_abbrev = (
            "noncomputable abbrev bigAbbrev : MyStruct :=\n"
            "  ⟨0, by\n"
            + tactics_30
            + "  ⟩\n"
        )
        for label, src in (("rec_dec", rec_dec), ("long_abbrev", long_abbrev)):
            with self.subTest(label=label):
                self.assertEqual(
                    rules("CslibFrontier/Area/A.lean", HEADER + src), ["long-inline-def-by"]
                )

        for label, src in (
            ("meta_def", meta_def),
            ("meta_sec", meta_sec),
            ("rec_term", rec_term),
            ("under_threshold", under_threshold),
            ("many_short_fields", many_short_fields),
            ("many_inline_omega", many_inline_omega),
            ("default_sig_by", default_sig_by),
            ("by_in_ident_and_comments", by_in_ident_and_comments),
        ):
            with self.subTest(label=label):
                self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + src), [])

        # 7. `changed_ranges`: touching only an unrelated term field does not trigger, whereas
        # touching a line inside a long `by` block does.
        full_where = HEADER + where_def
        val_line = next(i for i, ln in enumerate(full_where.splitlines(), 1) if "val := 0" in ln)
        by_body_line = next(i for i, ln in enumerate(full_where.splitlines(), 1) if "have h5" in ln)
        self.assertEqual(rules("CslibFrontier/Area/A.lean", full_where, [(val_line, val_line)]), [])
        self.assertEqual(
            rules("CslibFrontier/Area/A.lean", full_where, [(by_body_line, by_body_line)]),
            ["long-inline-def-by"],
        )

        # 8. Delta-aware `base_text` suppression: pre-existing `long-inline-def-by` whose
        # embedded tactic-line count shrinks or stays unchanged is suppressed, whereas growing
        # or newly introduced ones still fire.
        base_35 = (
            HEADER
            + "def preExisting : MyStruct where\n"
            + "  proof := by\n"
            + "".join(f"    have h{i} : True := trivial\n" for i in range(34))
            + "    trivial\n"
        )
        shrunk_32 = (
            HEADER
            + "def preExisting : MyStruct where\n"
            + "  proof := by\n"
            + "".join(f"    have h{i} : True := trivial\n" for i in range(31))
            + "    trivial\n"
        )
        grown_37 = (
            HEADER
            + "def preExisting : MyStruct where\n"
            + "  proof := by\n"
            + "".join(f"    have h{i} : True := trivial\n" for i in range(36))
            + "    trivial\n"
        )
        line_in_proof = next(
            i for i, ln in enumerate(shrunk_32.splitlines(), 1) if "have h5" in ln
        )
        self.assertEqual(
            cta.scan_file(
                "CslibFrontier/Area/A.lean",
                shrunk_32,
                [(line_in_proof, line_in_proof)],
                base_text=base_35,
            ),
            [],
        )
        self.assertEqual(
            cta.scan_file(
                "CslibFrontier/Area/A.lean",
                base_35,
                [(line_in_proof, line_in_proof)],
                base_text=base_35,
            ),
            [],
        )
        hits_grown = cta.scan_file(
            "CslibFrontier/Area/A.lean",
            grown_37,
            [(line_in_proof, line_in_proof)],
            base_text=base_35,
        )
        self.assertEqual([h.rule for h in hits_grown], ["long-inline-def-by"])
        self.assertIn("up from 35", hits_grown[0].message)
        # In full-scan (`changed_ranges=None`, e.g. `--report`), `base_text` does not suppress.
        self.assertEqual(
            [h.rule for h in cta.scan_file("CslibFrontier/Area/A.lean", shrunk_32, None, base_text=base_35)],
            ["long-inline-def-by"],
        )

        # `mutual ... end` (and `open ... in mutual ... end`) inside a namespace must not pop the
        # enclosing namespace in `_namespace_checkpoints` when matching base vs head keys.
        ns_mutual_base = (
            HEADER
            + "namespace Outer\n"
            + "mutual\n  def helperA : Nat := 0\nend\n"
            + "open Classical in mutual\n  def helperB : Nat := 1\nend\n"
            + "def preExisting : MyStruct where\n  proof := by\n"
            + "".join(f"    have h{i} : True := trivial\n" for i in range(34))
            + "    trivial\n"
            + "end Outer\n"
        )
        ns_mutual_shrunk = (
            HEADER
            + "namespace Outer\n"
            + "def preExisting : MyStruct where\n  proof := by\n"
            + "".join(f"    have h{i} : True := trivial\n" for i in range(31))
            + "    trivial\n"
            + "end Outer\n"
        )
        ln_ns = next(i for i, ln in enumerate(ns_mutual_shrunk.splitlines(), 1) if "have h5" in ln)
        self.assertEqual(
            cta.scan_file(
                "CslibFrontier/Area/A.lean",
                ns_mutual_shrunk,
                [(ln_ns, ln_ns)],
                base_text=ns_mutual_base,
            ),
            [],
        )

    def test_junk_boundary_lemma(self) -> None:
        log_real = (
            "theorem pac_bound (n : Nat) (h : Real.log n ≤ 1) : True := by\n"
            "  simp only [Real.log_zero] at h\n"
            "  trivial\n"
        )
        log_unqual = (
            "theorem regret_le_log (T : Nat) : 0 ≤ 1 + log T := by\n"
            "  simp only [log_zero]\n"
            "  trivial\n"
        )
        logb_real = (
            "lemma parse_bound (k n : Nat) : Real.logb k n ≤ n := by\n"
            "  have h := Real.logb_zero\n"
            "  trivial\n"
        )
        div_thm = (
            "theorem ratio_bound (a d : ℝ) : a / d ≤ 1 := by\n"
            "  rw [div_zero]\n"
            "  norm_num\n"
        )
        nat_div_thm = (
            "theorem nat_ratio_bound (a d : ℕ) : a / d ≤ a := by\n"
            "  rw [Nat.div_zero]\n"
            "  omega\n"
        )
        prefixed_thm = (
            "open Real in\n"
            "theorem prefixed_log (n : Nat) : Real.log n ≤ n := by\n"
            "  simp [Real.log_zero]\n"
        )
        both_thm = (
            "theorem log_and_div (x d : ℝ) : Real.log x / d ≤ 1 := by\n"
            "  rw [Real.log_zero, div_zero]\n"
            "  norm_num\n"
        )
        # Substrings (`both`, `nonzero`, `nonempty`, `nonZero`, `nonEmpty`, `bootstrap`,
        # `subtotal`, `vanilla`) must NOT be exempted by `zero`/`empty`/`bot`/`nil`.
        substring_pos_cases = [
            ("both_substr", "theorem regret_bound_both (a d : ℝ) : a / d ≤ 1 := by rw [div_zero]\n", "`div_zero`"),
            ("nonzero_substr", "theorem nonzero_bound (x : ℝ) : Real.log x ≤ 1 := by rw [Real.log_zero]\n", "`Real.log_zero`"),
            ("nonempty_substr", "theorem nonempty_bound (x : ℝ) : Real.log x ≤ 1 := by rw [Real.log_zero]\n", "`Real.log_zero`"),
            ("nonZero_camel", "theorem nonZero_bound (a d : ℝ) : a / d ≤ 1 := by rw [div_zero]\n", "`div_zero`"),
            ("nonEmpty_camel", "theorem nonEmpty_bound (x : ℝ) : Real.log x ≤ 1 := by rw [Real.log_zero]\n", "`Real.log_zero`"),
            ("bootstrap_substr", "theorem bootstrap_le (a d : ℝ) : a / d ≤ 1 := by rw [div_zero]\n", "`div_zero`"),
            ("subtotal_substr", "theorem subtotal_le (a d : ℝ) : a / d ≤ 1 := by rw [div_zero]\n", "`div_zero`"),
            ("vanilla_substr", "theorem vanilla_le (x : ℝ) : Real.log x ≤ 1 := by rw [Real.log_zero]\n", "`Real.log_zero`"),
        ]
        for label, src, expected_tok in (
            ("log_real", log_real, "`Real.log_zero`"),
            ("log_unqual", log_unqual, "`log_zero`"),
            ("logb_real", logb_real, "`Real.logb_zero`"),
            ("div_thm", div_thm, "`div_zero`"),
            ("nat_div_thm", nat_div_thm, "`Nat.div_zero`"),
            ("prefixed_thm", prefixed_thm, "`Real.log_zero`"),
            *substring_pos_cases,
        ):
            with self.subTest(label=label):
                hits = cta.scan_file("CslibFrontier/Area/A.lean", HEADER + src)
                self.assertEqual([h.rule for h in hits], ["junk-boundary-lemma"])
                self.assertIn(expected_tok, hits[0].message)
                self.assertIn("policy/statements.md", hits[0].message)

        # Combined log_zero + div_zero emits a single finding mentioning both.
        both_hits = cta.scan_file("CslibFrontier/Area/A.lean", HEADER + both_thm)
        self.assertEqual([h.rule for h in both_hits], ["junk-boundary-lemma"])
        self.assertIn("`Real.log_zero` and `div_zero`", both_hits[0].message)

        # Positive controls retained after precision upgrades:
        # - `at h1 ⊢` (targets goal `⊢`)
        # - `at *` (targets goal)
        # - local-only `at hlocal` paired with another goal-targeting `div_zero`
        # - non-literal parenthesized denom `/ (128 * x)` and literal zero denom `/ 0`
        # - `ComputableInPolyTime (fun ... => ... / ...)` in hypothesis alongside non-literal `/`
        extra_pos_cases = [
            (
                "at_local_and_goal",
                "theorem exp_walk (a d : ℝ) : a / d ≤ 1 := by\n"
                "  simp only [div_zero] at h1 ⊢\n  norm_num\n",
            ),
            (
                "at_star",
                "theorem at_star_div (a d : ℝ) : a / d ≤ 1 := by\n"
                "  simp only [div_zero] at *\n  norm_num\n",
            ),
            (
                "mixed_local_and_goal",
                "theorem mixed_at (a d : ℝ) : a / d ≤ 1 := by\n"
                "  have hlocal : True := trivial\n"
                "  rw [div_zero] at hlocal\n"
                "  rw [div_zero]\n  norm_num\n",
            ),
            (
                "paren_nonlit_denom",
                "theorem scaled_denom (n m : ℝ) : n / (128 * m) ≤ 1 := by rw [div_zero]; norm_num\n",
            ),
            (
                "zero_lit_denom",
                "theorem bad_denom (a : ℝ) : a / 0 ≤ 1 := by rw [div_zero]; norm_num\n",
            ),
            (
                "polytime_hyp_plus_real_div",
                "theorem hyp_pt (h : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 / p.2) e1 e2)\n"
                "    (a d : ℝ) : a / d ≤ 1 := by rw [div_zero]; norm_num\n",
            ),
            (
                "at_intro_hyp",
                "theorem intro_div : ∀ a d : ℝ, a / d = 0 → a / d ≤ 1 := by\n"
                "  intro a d h\n  rw [div_zero] at h\n  norm_num\n",
            ),
            (
                "at_intros_hyp",
                "theorem intros_div : ∀ a d : ℝ, a / d = 0 → a / d ≤ 1 := by\n"
                "  intros a d h\n  rw [div_zero] at h\n  norm_num\n",
            ),
            (
                "at_stmt_hyp_non_contra_linarith",
                "theorem non_contra_at (a d x y : ℝ) (h : x + a / d ≤ y) : x ≤ y := by\n"
                "  rcases eq_or_ne d 0 with rfl | hd\n"
                "  · rw [div_zero] at h; linarith\n"
                "  · linarith\n",
            ),
            (
                "closed_earlier_have_with_by_contra",
                "theorem closed_by_contra (a d : ℕ) (h : a / d ≤ 1) : a / d ≤ 2 := by\n"
                "  have haux : a = a := by\n"
                "    by_contra hne\n"
                "    exact hne rfl\n"
                "  rw [Nat.div_zero] at h\n"
                "  omega\n",
            ),
            (
                "sibling_have_ne_zero",
                "theorem sibling_ne_bound (a d x : ℕ) (hx : x ≠ 0) (h : a / d ≤ 1) : a / d ≤ 2 := by\n"
                "  have h1 : x ≠ 0 := hx\n"
                "  rw [Nat.div_zero] at h\n"
                "  omega\n",
            ),
            (
                "bullet_sibling_have_not",
                "theorem bullet_sibling_not (a d : ℕ) (P : Prop) (hP : ¬P) (h : a / d ≤ 1) : a / d ≤ 2 := by\n"
                "  · have h1 : ¬P := hP\n"
                "    rw [Nat.div_zero] at h\n"
                "    omega\n",
            ),
            (
                "opener_token_on_rw_line",
                "theorem opener_on_rw_line (a d x : ℕ) (hx : x ≠ 0) (h : a / d ≤ 1) : a / d ≤ 2 := by\n"
                "  rw [Nat.div_zero, show x ≠ 0 from hx] at h\n"
                "  omega\n",
            ),
            (
                "inline_non_contra_have_inside_by_contra",
                "theorem inline_have_in_by_contra (a d : ℕ) (h : a / d ≤ 1) : a / d ≤ 10 := by\n"
                "  by_contra hc\n"
                "  have hbad : a / d ≤ 10 := by rw [Nat.div_zero] at h; omega\n"
                "  exact hc hbad\n",
            ),
            (
                "multiline_non_contra_have_inside_by_contra",
                "theorem multiline_have_in_by_contra (a d : ℕ) (h : a / d ≤ 1) : a / d ≤ 10 := by\n"
                "  by_contra hc\n"
                "  have hbad :\n"
                "      a / d ≤ 10 := by\n"
                "    rw [Nat.div_zero] at h\n"
                "    omega\n"
                "  exact hc hbad\n",
            ),
            (
                "non_contra_not_lt_mp",
                "theorem non_contra_not_lt (a d : ℝ) (h : ¬ a / d < 0) : 0 ≤ a / d := by\n"
                "  rw [div_zero] at h\n"
                "  exact not_lt.mp h\n",
            ),
            (
                "non_contra_ne_of_lt",
                "theorem non_contra_ne_lt (a d : ℝ) (h : a / d < 1) : a / d ≠ 1 := by\n"
                "  rw [div_zero] at h\n"
                "  have hne := ne_of_lt h\n"
                "  exact hne\n",
            ),
            (
                "semi_chained_later_absurd_no_bleed",
                "theorem no_semi_bleed (a d : ℕ) (h : a / d ≤ 1) (hf : False) : a / d ≤ 2 := by\n"
                "  rw [Nat.div_zero] at h; trivial; exact absurd hf hf\n",
            ),
            (
                "earlier_bullet_exfalso_no_leak",
                "theorem prev_bullet_exfalso (a d : ℝ) (h : a / d ≤ 1) : a / d ≤ 2 := by\n"
                "  by_cases hd0 : d = 0\n"
                "  · exfalso\n"
                "    linarith\n"
                "  · rw [div_zero] at h\n"
                "    linarith\n",
            ),
        ]
        for label, src in extra_pos_cases:
            with self.subTest(label=label):
                self.assertEqual(
                    rules("CslibFrontier/Area/A.lean", HEADER + src), ["junk-boundary-lemma"]
                )

        # Exclusions: private, standalone zero/empty/bot/nil word segments, extended-real
        # `ENNReal.div_zero`/`EReal.div_zero`/`WithTop.div_zero` (`a / 0 = ⊤`), missing statement
        # trigger, Nat.log, slash only in comment, invocation only in comment, `_zero` solely inside
        # `at <local_ident>` (not a stmt binder, no `⊢`/`*`), literal-only denominators (`/ 128`,
        # `/ 1000`, `/ 2`), and `ComputableInPolyTime (fun ... => ... / ...)`.
        neg_cases = [
            ("private_thm", "private " + log_real),
            ("name_zero", "theorem log_at_zero (x : ℝ) : Real.log x ≤ 0 := by rw [Real.log_zero]\n"),
            ("name_Zero", "theorem fooZero (a d : ℝ) : a / d = 0 := by rw [div_zero]\n"),
            ("name_empty", "theorem bar_empty (x : ℝ) : Real.log x = 0 := by rw [Real.log_zero]\n"),
            ("name_bot", "theorem eq_bot (a d : ℝ) : a / d = 0 := by rw [div_zero]\n"),
            ("name_nil", "theorem nil_logb (x : ℝ) : Real.logb 2 x = 0 := by rw [Real.logb_zero]\n"),
            ("ennreal_div_zero", "theorem chi_sq (p q : ℝ≥0∞) : p / q ≤ ⊤ := by rw [ENNReal.div_zero hp]; exact le_rfl\n"),
            ("ereal_div_zero", "theorem ereal_ratio (p q : EReal) : p / q = ⊤ := by rw [EReal.div_zero hp]\n"),
            ("withtop_div_zero", "theorem wt_ratio (p q : WithTop ℝ) : p / q = ⊤ := by rw [WithTop.div_zero]\n"),
            ("no_log_in_stmt", "theorem aux_log (n : Nat) : n = n := by have := Real.log_zero; rfl\n"),
            ("nat_log_only", "theorem nat_log_bound (n : Nat) : Nat.log 2 n ≤ n := by have := Real.log_zero; omega\n"),
            ("no_slash_in_stmt", "theorem no_div /- a / b -/ (a : ℝ) : a = a := by have := div_zero; rfl\n"),
            ("comment_only", "theorem ok_log (x : ℝ) : Real.log x = Real.log x := by\n  -- Real.log_zero\n  rfl\n"),
            (
                "at_local_div_zero",
                "theorem pos_contra (θ : ℝ) (hθ : 0 < θ) : 1 / θ ≤ 1 := by\n"
                "  have hlocal : True := trivial\n"
                "  simp only [Nat.cast_zero,\n    div_zero] at hlocal\n  norm_num\n",
            ),
            (
                "at_local_log_zero",
                "theorem log_contra (n : ℕ) : Real.log n ≤ n := by\n"
                "  have hcd : True := trivial\n"
                "  rw [h0, Real.log_zero] at hcd\n  norm_num\n",
            ),
            (
                "lit_denom_128",
                "theorem lit_128 (n : ℕ) : f n ≤ 2 ^ (n / 128) := by simp only [Nat.div_zero]\n",
            ),
            (
                "lit_denom_1000",
                "theorem lit_1000 (ε : ℝ) : (4217 / 1000 - ε) ≤ 5 := by rw [div_zero]; norm_num\n",
            ),
            (
                "lit_denom_2_typed",
                "theorem lit_2 (x : ℝ) : f (x / (2 : ℝ)) := by simp only [div_zero]\n",
            ),
            (
                "polytime_fun_div",
                "theorem unary_divMod : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 / p.2, p.1 % p.2))\n"
                "    (encProd encUnary encUnary) (encProd encUnary encUnary) := by\n"
                "  simpa only [h0, Nat.div_zero] using h\n",
            ),
            (
                "at_stmt_hyp_contra_omega",
                "theorem guarded_div {n : ℕ} (hs : 1 ≤ f n) : (n : ℝ) / (f n : ℝ) ≤ n := by\n"
                "  have hnu1 : 1 ≤ nu := by\n"
                "    by_contra h0\n"
                "    simp only [f, Nat.div_zero] at hs\n"
                "    omega\n"
                "  linarith\n",
            ),
            (
                "at_stmt_hyp_contra_lt_irrefl",
                "theorem guarded_grid (g k : ℕ) (hk0 : 0 < (k : ℝ) / g) : (k : ℝ) / g ≤ k := by\n"
                "  have hN : g ≠ 0 := by\n"
                "    intro h\n"
                "    rw [h, div_zero] at hk0\n"
                "    exact lt_irrefl _ hk0\n"
                "  linarith\n",
            ),
            (
                "at_stmt_hyp_contra_absurd",
                "theorem guarded_mod (m : ℕ) (hmod : 1 ≤ 1 / (2 * (m : ℝ))) : 1 / (m : ℝ) ≤ 1 := by\n"
                "  have hmpos : (0 : ℝ) < m := by\n"
                "    by_contra h\n"
                "    rw [h0, mul_zero, div_zero] at hmod\n"
                "    exact absurd hmod (not_le.mpr (by positivity))\n"
                "  linarith\n",
            ),
            (
                "at_stmt_hyp_contra_pos_of_ne_zero",
                "theorem guarded_log (H : Finset ℕ) (m : ℕ) (hm : Real.log H.card ≤ m) : True := by\n"
                "  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by\n"
                "    subst h\n"
                "    simp only [Finset.card_empty, Nat.cast_zero, Real.log_zero] at hm; linarith\n"
                "  trivial\n",
            ),
            (
                "at_stmt_hyp_contra_exfalso",
                "theorem guarded_exfalso (a d : ℝ) (h : 0 < a / d) : 0 < d := by\n"
                "  by_cases hd0 : d = 0\n"
                "  · exfalso\n"
                "    rw [hd0, div_zero] at h\n"
                "    linarith\n"
                "  · exact lt_of_le_of_ne (by linarith) (Ne.symm hd0)\n",
            ),
            (
                "at_stmt_hyp_contra_inline_exfalso",
                "theorem guarded_inline_exfalso (a d : ℝ) (h : 0 < a / d) : 0 < d := by\n"
                "  by_cases hd0 : d = 0\n"
                "  · exfalso; rw [hd0, div_zero] at h; linarith\n"
                "  · exact lt_of_le_of_ne (by linarith) (Ne.symm hd0)\n",
            ),
        ]
        for label, src in neg_cases:
            with self.subTest(label=label):
                self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + src), [])

        # Module file without `public section`: bare theorem is private, explicit `public` triggers.
        no_pub_sec = (
            "module\n"
            "public import CslibFrontier.Init\n"
            "theorem implicit_priv (a d : ℝ) : a / d = 0 := by rw [div_zero]\n"
            "public theorem explicit_pub (a d : ℝ) : a / d = 0 := by rw [div_zero]\n"
        )
        hits_mod = cta.scan_file("CslibFrontier/Area/A.lean", no_pub_sec)
        self.assertEqual(len(hits_mod), 1)
        self.assertIn("explicit_pub", hits_mod[0].message)

        # `changed_ranges`: modifying an unrelated line does not fire; modifying statement or
        # `div_zero` line fires.
        multiline_div = HEADER + (
            "theorem ratio_bound (a d : ℝ) : a / d ≤ 1 := by\n"
            "  have h0 : True := trivial\n"
            "  rw [div_zero]\n"
            "  norm_num\n"
        )
        h0_line = next(i for i, ln in enumerate(multiline_div.splitlines(), 1) if "have h0" in ln)
        div_line = next(i for i, ln in enumerate(multiline_div.splitlines(), 1) if "rw [div_zero]" in ln)
        stmt_line = next(i for i, ln in enumerate(multiline_div.splitlines(), 1) if "ratio_bound" in ln)
        self.assertEqual(rules("CslibFrontier/Area/A.lean", multiline_div, [(h0_line, h0_line)]), [])
        self.assertEqual(
            rules("CslibFrontier/Area/A.lean", multiline_div, [(div_line, div_line)]),
            ["junk-boundary-lemma"],
        )
        self.assertEqual(
            rules("CslibFrontier/Area/A.lean", multiline_div, [(stmt_line, stmt_line)]),
            ["junk-boundary-lemma"],
        )

    def test_public_tactic_import(self) -> None:
        tactics = cta._MATHLIB_PURE_PROOF_TACTICS
        self.assertEqual(len(tactics), len(set(tactics)))
        for expected in (
            "Abel",
            "ByContra",
            "Contrapose",
            "DeriveFintype",
            "Group",
            "LinearCombination",
            "Module",
            "Peel",
            "Push",
            "Tauto",
            "WLOG",
        ):
            self.assertIn(expected, tactics)
        all_pub = (
            "module\n"
            "-- upstream: candidate\n"
            + "".join(f"public import Mathlib.Tactic.{t}\n" for t in tactics)
            + "public section\ntheorem t : True := trivial\n"
        )
        hits = cta.scan_file("CslibFrontier/Area/A.lean", all_pub)
        self.assertEqual([h.rule for h in hits], ["public-tactic-import"] * len(tactics))
        for hit, tac in zip(hits, tactics):
            self.assertIn(f"Mathlib.Tactic.{tac}", hit.message)
            self.assertIn("policy/build-and-files.md", hit.message)
            if tac == "DeriveFintype":
                self.assertIn("public import Mathlib.Data.Fintype.Defs", hit.message)
            else:
                self.assertNotIn("Mathlib.Data.Fintype.Defs", hit.message)

        # Pure-proof `CslibFrontier.Tactic.*` modules are also flagged, with `.Init` hints where
        # a companion `.Init` module exists.
        self.assertEqual(
            len(cta._CSLIB_PURE_PROOF_TACTICS), len(set(cta._CSLIB_PURE_PROOF_TACTICS))
        )
        for expected in ("ENNRealToNNReal", "RealizeRand", "TotalDegree"):
            self.assertIn(expected, cta._CSLIB_PURE_PROOF_TACTICS)
        cslib_all_pub = (
            "module\n"
            "-- upstream: candidate\n"
            + "".join(
                f"public import CslibFrontier.Tactic.{t}\n"
                for t in cta._CSLIB_PURE_PROOF_TACTICS
            )
            + "public section\ntheorem t : True := trivial\n"
        )
        cslib_hits = cta.scan_file("CslibFrontier/Area/A.lean", cslib_all_pub)
        self.assertEqual(
            [h.rule for h in cslib_hits],
            ["public-tactic-import"] * len(cta._CSLIB_PURE_PROOF_TACTICS),
        )
        for hit, tac in zip(cslib_hits, cta._CSLIB_PURE_PROOF_TACTICS):
            mod = f"CslibFrontier.Tactic.{tac}"
            self.assertIn(mod, hit.message)
            self.assertIn("policy/build-and-files.md", hit.message)
            init_mod = cta._CSLIB_TACTIC_INIT_COMPANION.get(mod)
            if init_mod is not None:
                self.assertIn(f"public import {init_mod}", hit.message)
            else:
                self.assertNotIn(".Init`", hit.message)

        # Every `CslibFrontier/Tactic/**/*.lean` file on disk is accounted for as either a pure
        # proof tactic in `_CSLIB_PURE_PROOF_TACTICS`, an `.Init` attribute/simp-set companion, or
        # an explicit non-pure attribute/meta-helper module.
        repo_tactic_dir = cta.ROOT / "CslibFrontier" / "Tactic"
        if repo_tactic_dir.is_dir():
            non_pure = frozenset({
                "BindChain",
                "CertificatePreparation",
                "FailureNote",
                "KernelExplain",
                "PositivityLemma",
                "WramOmega.Prove",
            })
            pure_set = frozenset(cta._CSLIB_PURE_PROOF_TACTICS)
            self.assertEqual(pure_set & non_pure, frozenset())
            for tac in cta._CSLIB_PURE_PROOF_TACTICS:
                self.assertFalse(tac.endswith(".Init"), tac)
                mod_file = repo_tactic_dir / (tac.replace(".", "/") + ".lean")
                self.assertTrue(mod_file.is_file(), f"Missing tactic module for allowlist entry: {tac}")
            for tac in non_pure:
                mod_file = repo_tactic_dir / (tac.replace(".", "/") + ".lean")
                self.assertTrue(mod_file.is_file(), f"Missing tactic module for non_pure entry: {tac}")
            for init_mod in cta._CSLIB_TACTIC_INIT_COMPANION.values():
                init_file = cta.ROOT / (init_mod.replace(".", "/") + ".lean")
                self.assertTrue(init_file.is_file(), f"Missing .Init companion: {init_mod}")
            disk_mods = {
                str(p.relative_to(repo_tactic_dir).with_suffix("")).replace("/", ".")
                for p in repo_tactic_dir.rglob("*.lean")
            }
            unclassified = sorted(
                m for m in disk_mods
                if not m.endswith(".Init") and m not in pure_set and m not in non_pure
            )
            self.assertEqual(
                unclassified,
                [],
                "Unclassified CslibFrontier/Tactic/ module(s); add pure proof tactics to "
                "_CSLIB_PURE_PROOF_TACTICS in scripts/check_tactic_adoption.py (or non-pure "
                "attribute/helper modules to non_pure in test_check_tactic_adoption.py).",
            )

        # Exempt inside `CslibFrontier/Tactic/` or any `/Tactic/` subdirectory.
        self.assertEqual(rules("CslibFrontier/Tactic/Foo.lean", all_pub), [])
        self.assertEqual(rules("CslibFrontier/Area/Tactic/Foo.lean", all_pub), [])
        self.assertEqual(rules("CslibFrontier/Tactic/Foo.lean", cslib_all_pub), [])

        # Exempt in tactic/simproc-defining files outside `/Tactic/` (e.g., `WordRAM/SymbolicExec`,
        # `WordRAM/Notation`, `Circuit/Simps`), while `local syntax` does NOT exempt.
        for tactic_def_tail in (
            'syntax (name := myTac) "my_tac" : tactic\n',
            "elab_rules : tactic | `(tactic| foo) => pure ()\n",
            "scoped elab_rules : tactic | `(tactic| foo) => pure ()\n",
            "simproc [my_simps] mySimproc (f _) := fun _ => return .continue\n",
        ):
            with self.subTest(tactic_def=tactic_def_tail.splitlines()[0]):
                tactic_file = (
                    "module\n"
                    "public import CslibFrontier.Tactic.WramOmega\n"
                    "public import CslibFrontier.Tactic.Fits\n"
                    "public section\n"
                    + tactic_def_tail
                )
                self.assertEqual(rules("CslibFrontier/Computability/WordRAM/Custom.lean", tactic_file), [])
        local_tactic_file = (
            "module\n"
            "public import CslibFrontier.Tactic.WramOmega\n"
            "public section\n"
            'local syntax (name := myLocalTac) "my_local_tac" : tactic\n'
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/WordRAM/Custom.lean", local_tactic_file),
            ["public-tactic-import"],
        )

        # Plain import, `public meta import`, unlisted tactic, `.Init` attribute modules,
        # `PositivityLemma`, internal meta helpers, schema/codec commands, comments, and `-- shake: keep`.
        clean = (
            "module\n"
            "import Mathlib.Tactic.Linarith\n"
            "import CslibFrontier.Tactic.LinarithCast\n"
            "import CslibFrontier.Tactic.PolyTime\n"
            "public meta import Mathlib.Tactic.Ring\n"
            "public meta import CslibFrontier.Tactic.WramOmega\n"
            "public import Mathlib.Tactic.Common\n"
            "public import Mathlib.Tactic.Ring.Basic\n"
            "public import CslibFrontier.Tactic.CircuitBound.Init\n"
            "public import CslibFrontier.Tactic.ENNRealToReal.Init\n"
            "public import CslibFrontier.Tactic.FOOperator.Init\n"
            "public import CslibFrontier.Tactic.FinIndex.Init\n"
            "public import CslibFrontier.Tactic.FirstOrder.Init\n"
            "public import CslibFrontier.Tactic.LogSpace.Init\n"
            "public import CslibFrontier.Tactic.PPT.Init\n"
            "public import CslibFrontier.Tactic.PolyTime.Init\n"
            "public import CslibFrontier.Tactic.SuppCases.Init\n"
            "public import CslibFrontier.Tactic.ValidProg.Init\n"
            "public import CslibFrontier.Tactic.WramOmega.Init\n"
            "public import CslibFrontier.Tactic.PositivityLemma\n"
            "public import CslibFrontier.Tactic.BindChain\n"
            "public import CslibFrontier.Tactic.CertificatePreparation\n"
            "public import CslibFrontier.Tactic.FailureNote\n"
            "public import CslibFrontier.Tactic.KernelExplain\n"
            "public import CslibFrontier.Tactic.WramOmega.Prove\n"
            "public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.EncStructure\n"
            "public import CslibFrontier.Computability.WordRAM.Encoding.WordEncStructure\n"
            "public import CslibFrontier.Crypto.Protocols.UC.PortCodec\n"
            "public import Mathlib.Tactic.Linarith  -- shake: keep\n"
            "public import CslibFrontier.Tactic.FinsetCard  -- shake: keep\n"
            "-- public import Mathlib.Tactic.Omega\n"
            "-- public import CslibFrontier.Tactic.EncLen\n"
            "public section\n"
            'def s : String := "public import Mathlib.Tactic.NormNum"\n'
            'def s2 : String := "public import CslibFrontier.Tactic.LinarithCast"\n'
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", clean), [])

        # `-- shake: keep-all` suppresses the whole file.
        keep_all = (
            "module -- shake: keep-all\n"
            "public import Mathlib.Tactic.Linarith\n"
            "public import Mathlib.Tactic.Ring\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", keep_all), [])

        # `changed_ranges`: only newly added/modified `public import` lines trigger.
        two_pub = (
            "module\n"
            "public import Mathlib.Tactic.Linarith\n"
            "public import Mathlib.Tactic.Ring\n"
        )
        range_hits = cta.scan_file("CslibFrontier/Area/A.lean", two_pub, [(3, 3)])
        self.assertEqual(len(range_hits), 1)
        self.assertEqual(range_hits[0].line, 3)
        self.assertIn("Mathlib.Tactic.Ring", range_hits[0].message)

    def test_update_simp_bypass(self) -> None:
        # Chained `rw`/`simp` with >= 2 `Function.update_*` including inline `omega`/`wram_omega`.
        chained = (
            "theorem t : True := by\n"
            "  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]\n"
            "  trivial\n"
        )
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + chained), ["update-simp-bypass"])

        mixed_wram = (
            "theorem t : True := by\n"
            "  rw [Function.update_self, Function.update_of_ne (by dsimp only [a]; wram_omega)]\n"
            "  trivial\n"
        )
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + mixed_wram), ["update-simp-bypass"])

        nat_ne = (
            "theorem t : True := by\n"
            "  simp only [Function.update_of_ne (Nat.ne_of_lt (by omega)), Function.update_self]\n"
            "  trivial\n"
        )
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + nat_ne), ["update-simp-bypass"])

        # Consecutive `rw [Function.update_of_ne (by omega)]` at matching proof indent.
        consec = (
            "theorem t : True := by\n"
            "  · rw [Function.update_of_ne (by omega)]\n"
            "    rw [Function.update_of_ne (by omega)]\n"
            "    trivial\n"
        )
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + consec), ["update-simp-bypass"])

        # Same-line `;`-chained `Function.update_of_ne` rewrites trigger as well (even when the
        # first `rw [...]` contains a nested `(by rw [bar])` proof argument).
        for same_line_chain in (
            "theorem t : True := by\n  rw [Function.update_of_ne (by omega)]; rw [Function.update_of_ne (by omega)]\n",
            "theorem t : True := by\n  rw [Function.update_of_ne (by omega)] at h; rw [Function.update_self] at h\n",
            "theorem t : True := by\n  rw [Function.update_of_ne (by omega), foo (by rw [bar])]; rw [Function.update_of_ne (by omega)]\n",
        ):
            with self.subTest(same_line_chain=same_line_chain.splitlines()[-1]):
                self.assertEqual(
                    rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + same_line_chain),
                    ["update-simp-bypass"],
                )

        # `Function.update_of_ne (by decide)`, `simp (disch := omega) [... Function.update_apply ...]`,
        # and non-`funext` `Function.update_apply` + `split_ifs <;> omega` / `if_neg (by omega)`.
        for snippet in (
            "theorem t : True := by\n  repeat rw [Function.update_of_ne (by omega)]\n",
            "theorem t : True := by\n  split_ifs <;> simp [Function.update_of_ne (by omega)]\n",
            "theorem t : True := by\n  simp only [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Function.update_self]\n",
            "theorem t : True := by\n  simp (disch := omega) only [Function.update_apply, ite_eq_right]\n",
            "theorem t : True := by\n  simp only [Function.update_apply]\n  split_ifs <;> omega\n",
            "theorem t : True := by\n  simp only [m', Function.update_apply]; split_ifs <;> omega\n",
            "theorem t : True := by\n  rw [Function.update_apply]; rw [if_neg (by omega)]\n",
            # Hypothesis-arg >= 3 in one bracket, show ... by decide/contradiction, fun ... by omega,
            # >= 3 same-target `;`-chain, and >= 3 cumulative consecutive same-target lines (or >= 2
            # consecutive lines when at least one has an inline tactic proof).
            "theorem t : True := by\n  simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]\n",
            "theorem t : True := by\n  simp only [Function.update_of_ne hne.1, Function.update_of_ne hne.2.1, Function.update_of_ne hne.2.2]\n",
            "theorem t : True := by\n  simp only [Function.update_of_ne (ne_of_lt_26_le hr (by decide : 26 ≤ z0.val)), Function.update_of_ne (ne_of_lt_26_le hr (by decide : 26 ≤ z1.val)), Function.update_of_ne (ne_of_lt_26_le hr (by decide : 26 ≤ z2.val))]\n",
            "theorem t : True := by\n  simp only [Function.update_of_ne (show i ≠ Reg.low0 by intro h; subst i; contradiction), Function.update_of_ne h0]\n",
            "theorem t : True := by\n  simp only [Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide)]\n",
            "theorem t : True := by\n  rw [Function.update_of_ne (fun h => hxv (Fin.ext (by omega))), Function.update_of_ne hxv]\n",
            "theorem t : True := by\n  rw [Function.update_of_ne h1]; rw [Function.update_of_ne h2]; rw [Function.update_of_ne h3]\n",
            "theorem t : True := by\n  rw [Function.update_of_ne h1]\n  rw [Function.update_of_ne h2]\n  rw [Function.update_of_ne h3]\n",
            "theorem t : True := by\n  rw [Function.update_of_ne h1, Function.update_of_ne h2]\n  simp only [Function.update_of_ne h3]\n",
            "theorem t : True := by\n  rw [Function.update_of_ne h1] at h\n  rw [Function.update_of_ne h2] at h\n  rw [Function.update_of_ne h3] at h\n",
            "theorem t : True := by\n  rw [Function.update_of_ne (by omega)]\n  simp only [Function.update_of_ne h2]\n",
        ):
            with self.subTest(snippet=snippet.splitlines()[-1]):
                self.assertEqual(
                    rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + snippet),
                    ["update-simp-bypass"],
                )

        # Verify `;`-chain messages report exact cumulative lemma counts (`(3 lemmas)`, `(4 lemmas)`).
        for chain_src, expected_count in (
            (
                "theorem t : True := by\n  rw [Function.update_of_ne h1]; rw [Function.update_of_ne h2]; rw [Function.update_of_ne h3]\n",
                "(3 lemmas)",
            ),
            (
                "theorem t : True := by\n  rw [Function.update_self, Function.update_of_ne h1]; rw [Function.update_of_ne h2]; rw [Function.update_of_ne h3]\n",
                "(4 lemmas)",
            ),
            (
                "theorem t : True := by\n  rw [Function.update_of_ne h1, Function.update_of_ne h2]; rw [Function.update_of_ne h3, Function.update_of_ne h4]\n",
                "(4 lemmas)",
            ),
        ):
            with self.subTest(expected_count=expected_count, chain_src=chain_src.splitlines()[-1]):
                hits = cta.scan_file("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + chain_src)
                self.assertEqual([h.rule for h in hits], ["update-simp-bypass"])
                self.assertIn(expected_count, hits[0].message)

        # Negative controls: single `update_of_ne`, `update_self`-only, explicit non-omega hyps,
        # domain lemma taking `(by omega)` sub-arg, separate branches, comma-separated tuple args,
        # nested `(by rw [Function.update_of_ne ...])` inside an outer `rw [...]` (Bug U1),
        # `split_ifs <;>` without inline `omega` (Bug U2), `funext`-preceded `update_apply`,
        # genuine multi-branch `split_ifs` case split (`exacts [by omega, ...]`), 2-line 1+1 bare
        # hyp rewrites, nested/trailing-`;` consecutive lines, trailing `.injective` after `)`,
        # multiline multi-arg calls, different `at` targets, non-arithmetic `fun`/`▸`/multi-arg
        # tree lemmas, and exemptions.
        for clean in (
            "theorem t : True := by\n  rw [Function.update_of_ne (by omega)]\n  trivial\n",
            "theorem t : True := by\n  rw [Function.update_self, Function.update_self]\n  trivial\n",
            "theorem t : True := by\n  simp only [foo, Function.update_of_ne h1, Function.update_of_ne h2]\n",
            "theorem t : True := by\n  rw [Function.update_of_ne (h13 i k (by omega) hk), Function.update_of_ne h2]\n",
            "theorem t : True := by\n  · rw [Function.update_of_ne (by omega)]\n  · rw [Function.update_of_ne (by omega)]\n",
            "theorem t : True := by\n  rw [Function.update_of_ne h1]; rw [Function.update_of_ne h2]\n",
            # 2-line 1+1 hypothesis-arg rewrites stay below the >= 3 non-tactic threshold.
            "theorem t : True := by\n  rw [Data.set_regs, Function.update_of_ne hne]\n  simp only [z, Data.set_regs, Function.update_of_ne (hbank _).symm]\n",
            "theorem t : True := by\n  · rw [Function.update_of_ne hj]\n    simp only [t, Function.update_of_ne hj, ht₀ j]\n",
            "theorem t : True := by\n  rw [Function.update_of_ne h1] at h\n  rw [Function.update_of_ne h2] at h\n",
            # Nested `by rw [...]` or `;`-separated tactics must not form a consecutive-line chain.
            "theorem t : True := by\n  rw [bar (by rw [Function.update_of_ne h1])]\n  rw [Function.update_of_ne h2]\n  rw [Function.update_of_ne h3]\n",
            "theorem t : True := by\n  rw [foo]; rw [Function.update_of_ne h1]\n  rw [Function.update_of_ne h2]\n  rw [Function.update_of_ne h3]\n",
            "theorem t : True := by\n  rw [Function.update_of_ne h1]; intro x\n  rw [Function.update_of_ne h2]\n  rw [Function.update_of_ne h3]\n",
            "theorem t : True := by\n  rw [Function.update_of_ne h1] at h; rw [foo] at g\n  rw [Function.update_of_ne h2] at h\n  rw [Function.update_of_ne h3] at h\n",
            # Different `at` targets across consecutive lines.
            "theorem t : True := by\n  rw [Function.update_of_ne h1] at hk\n  rw [Function.update_of_ne h2]\n  rw [Function.update_of_ne h3]\n",
            "theorem t : True := by\n  rw [Function.update_of_ne h1] at h1\n  rw [Function.update_of_ne h2] at h2\n  rw [Function.update_of_ne h3] at h3\n",
            # Trailing `.injective` after `)` and multiline multi-arg calls must be excluded.
            "theorem t : True := by\n  simp only [Function.update_of_ne (f x).injective, Function.update_of_ne (g x).injective.ne h, Function.update_of_ne h.injective]\n",
            (
                "theorem t : True := by\n"
                "  simp only [\n"
                "    Function.update_of_ne hdesc\n"
                "      a b c,\n"
                "    Function.update_of_ne h1,\n"
                "    Function.update_of_ne h2]\n"
            ),
            (
                "theorem t : True := by\n"
                "  simp only [\n"
                "    Function.update_of_ne (f x)\n"
                "      a b,\n"
                "    Function.update_of_ne h1,\n"
                "    Function.update_of_ne h2]\n"
            ),
            "theorem t : True := by\n  simp only [Function.update_of_ne (show i ≠ f 0 from fun h => hf ⟨0, h⟩), Function.update_of_ne (show i ≠ f 1 from fun h => hf ⟨1, h⟩), Function.update_of_ne (show i ≠ f 2 from fun h => hf ⟨2, h⟩)]\n",
            "theorem t : True := by\n  simp [Function.update_of_ne (hdesc T hT x hx T_u hmem), Function.update_of_ne (heq ▸ hdesc T hT x hx Rm hRm), Function.update_of_ne (heq2 ▸ hdesc T hT x hx Rr hRr)]\n",
            "theorem t : True := by\n  simp only [Function.update_of_ne hn, Function.update_of_ne (ports.injective.ne (by decide : (2 : Fin 3) ≠ 1)), Function.update_self]\n",
            "theorem t : True := by\n  · simp only [Function.update_of_ne hi, blockOf]\n    rw [Function.update_of_ne fun he => hi (by simpa using (blockEquiv h).injective he)]\n",
            "theorem t : True := by\n  exact ⟨by rw [Function.update_of_ne (by omega)], by rw [Function.update_of_ne (by omega)]⟩\n",
            (
                "theorem t : True := by\n"
                "  rw [step, ih (fun j => by\n"
                "      rw [Function.update_of_ne (by omega)])\n"
                "    (by rw [Function.update_of_ne (by omega)])]\n"
            ),
            "theorem t : True := by\n  split_ifs <;> simp [Function.update_of_ne hi, Function.update_of_ne hj]\n",
            "theorem t : True := by\n  split_ifs <;> simp [Function.update_of_ne hne]\n",
            "theorem t : True := by\n  funext i\n  simp only [Function.update_apply]\n  split_ifs <;> omega\n",
            "theorem t : True := by\n  rw [Function.update_apply]\n  split_ifs with hzx\n  exacts [by omega, h.lt z]\n",
            "theorem t : True := by\n  rw [Function.update_apply]; exact my_split_ifs_helper (by omega)\n",
        ):
            with self.subTest(clean=clean.splitlines()[1]):
                self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + clean), [])

        ex = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            update_simp=frozenset({"CslibFrontier/Algorithms/WordRAM/A.lean"}),
        )
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + chained, exemptions=ex), []
        )
        self.assertEqual(rules("CslibFrontier/Tactic/Other.lean", HEADER + chained), [])
        # `changed_ranges` outside the rewrite line must not trigger.
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + chained, [(1, 1)]), []
        )

    def test_enc_len_bypass(self) -> None:
        # Same-line, multi-line next-line, `at h ⊢`, `rw`, `;`-chained step before next-line
        # `omega`, bullet before next-line `omega`, inline `exact ⟨..., by ...; omega⟩`, and
        # leaf+List.length_replicate.
        for snippet in (
            "theorem t : True := by\n  simp only [length_encProd]; omega\n",
            "theorem t : True := by\n  simp only [eFoo, length_encProd, encUnary_apply]\n  omega\n",
            "theorem t : True := by\n  simp only [length_encProd] at h ⊢\n  omega\n",
            "theorem t : True := by\n  rw [length_delimit]; omega\n",
            "theorem t : True := by\n  simp only [encBits_apply, List.length_replicate]\n  omega\n",
            "theorem t : True := by\n  simp only [encSum_inl, encSilentOption_some, encList_cons]; omega\n",
            "theorem t : True := by\n  rw [h0]; simp only [length_encProd]\n  omega\n",
            "theorem t : True := by\n  rw [h (by omega)]; simp only [length_encProd]\n  omega\n",
            "theorem t : True := by\n  · simp only [length_encProd]\n    omega\n",
            "theorem t : True := by\n  exact ⟨hp, by simp only [length_encProd]; omega⟩\n",
        ):
            with self.subTest(snippet=snippet.splitlines()[1]):
                self.assertEqual(
                    rules("CslibFrontier/Crypto/A.lean", HEADER + snippet),
                    ["enc-len-bypass"],
                )

        # Deduplicate multiple matches on the same physical line (`WorkTranscript/Control.lean:178`).
        same_line_two = (
            "theorem t : True := by\n"
            "  exact ⟨by simp only [length_encProd]; omega, by simp only [length_delimit]; omega⟩\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Crypto/A.lean", HEADER + same_line_two),
            ["enc-len-bypass"],
        )

        # Bare `simp [...]`, `lia`, `linarith`, `encOption_some`, and `length_encSum` also trigger.
        for extra_pos in (
            "theorem t : True := by\n  simp [length_encProd]; omega\n",
            "theorem t : True := by\n  simp only [length_encProd]\n  lia\n",
            "theorem t : True := by\n  simp only [length_encProd]\n  linarith\n",
            "theorem t : True := by\n  simp only [encOption_some, List.length_cons]\n  omega\n",
            "theorem t : True := by\n  simp only [length_encSum]\n  omega\n",
        ):
            with self.subTest(extra_pos=extra_pos.splitlines()[1]):
                self.assertEqual(
                    rules("CslibFrontier/Crypto/A.lean", HEADER + extra_pos), ["enc-len-bypass"]
                )

        # Negative controls: `nlinarith` (non-linear, outside `enc_len`), non-`enc_len`
        # `List.length_reverse`, intervening tactic before `omega`, mismatched indentation,
        # sibling bullet / `all_goals` bullet (`LocalLookup.lean:191-192`), inline `have ... := by`
        # followed by outer next-line `omega`, and closure/Tactic exemptions.
        for clean in (
            "theorem t : True := by\n  simp only [length_encProd]\n  nlinarith\n",
            "theorem t : True := by\n  simp only [encBits_apply, List.length_reverse]; omega\n",
            "theorem t : True := by\n  simp only [length_encProd]\n  ring_nf\n  omega\n",
            "theorem t : True := by\n  · simp only [length_encProd]\n  omega\n",
            "theorem t : True := by\n  · simp only [length_encProd]\n  · omega\n",
            "theorem t : True := by\n  all_goals\n    simp only [length_delimit] at hlen ⊢\n  · omega\n",
            "theorem t : True := by\n    simp only [length_encProd]\n  · omega\n",
            "theorem t : True := by\n  have h : 1 = 1 := by simp only [length_encProd]\n  omega\n",
            "theorem t : True := by\n  have h : 1 = 1 := by rw [foo]; simp only [length_encProd]\n  omega\n",
        ):
            with self.subTest(clean=clean.splitlines()[1]):
                self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + clean), [])

        ex = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            enc_len=frozenset({"CslibFrontier/Crypto/A.lean"}),
        )
        sample = HEADER + "theorem t : True := by\n  simp only [length_encProd]; omega\n"
        self.assertEqual(rules("CslibFrontier/Crypto/A.lean", sample, exemptions=ex), [])
        self.assertEqual(rules("CslibFrontier/Tactic/Other.lean", sample), [])
        self.assertEqual(rules("CslibFrontier/Crypto/A.lean", sample, [(1, 1)]), [])

    def test_supp_cases_bypass(self) -> None:
        # Case A: `simp only` / `rw` with >= 2 `supp_norm` lemmas at a single hypothesis.
        simp_at = (
            "theorem t : True := by\n"
            "  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff,\n"
            "    PMF.mem_support_pure_iff] at h\n"
            "  trivial\n"
        )
        self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + simp_at), ["supp-cases-bypass"])

        rw_at = (
            "theorem t : True := by\n"
            "  rw [OracleComp.mem_supportWith_bind_iff, OracleComp.mem_supportWith_map_iff] at h\n"
            "  trivial\n"
        )
        self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + rw_at), ["supp-cases-bypass"])

        multi_hyp_at = (
            "theorem t : True := by\n"
            "  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h1 h2\n"
            "  trivial\n"
        )
        multi_hits = cta.scan_file("CslibFrontier/Crypto/A.lean", HEADER + multi_hyp_at)
        self.assertEqual([h.rule for h in multi_hits], ["supp-cases-bypass"])
        self.assertIn("`h1`, `h2`", multi_hits[0].message)

        # Case B: >= 2 forward `.mp`/`.1` inversions within 10 lines in the same proof scope
        # (including nested parentheses in arguments).
        chain_mp = (
            "theorem t : True := by\n"
            "  obtain ⟨a, ha, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h1\n"
            "  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha\n"
            "  trivial\n"
        )
        self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + chain_mp), ["supp-cases-bypass"])

        nested_paren_mp = (
            "theorem t : True := by\n"
            "  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_bind_iff (f x) g y).mp h1\n"
            "  obtain ⟨rfl⟩ := (PMF.mem_support_pure_iff (a := b) (a' := a)).mp ha\n"
            "  trivial\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Crypto/A.lean", HEADER + nested_paren_mp), ["supp-cases-bypass"]
        )

        # 3 matches on one line inside a nested `have ... := by` must still clear on dedent so
        # an unrelated `.mp` in the outer scope does NOT emit a second false finding.
        three_on_one_then_dedent = (
            "theorem t : True := by\n"
            "  have hinner : True := by\n"
            "    have _ := (OracleComp.mem_supportWith_map_iff.mp h1, OracleComp.mem_supportWith_map_iff.mp h2, OracleComp.mem_supportWith_map_iff.mp h3)\n"
            "    trivial\n"
            "  obtain ⟨a, ha, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp houter\n"
            "  trivial\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Crypto/A.lean", HEADER + three_on_one_then_dedent),
            ["supp-cases-bypass"],
        )

        # Negative controls:
        # 1. `.mpr` with `z.1` or parenthesized `(g z).1` inside parentheses must NOT match `.mp`/`.1`.
        # 2. Goal-rewriting `at *` and `at h ⊢` are not pure-hypothesis `supp_cases`.
        # 3. Single `supp_norm` lemma in `simp only` or single `.mp` per lambda/branch/subproof
        #    (never crossing `have`, `by`-subproof, or `intro`/`refine`/`apply`/`exact` boundaries).
        for clean in (
            (
                "theorem t : True := by\n"
                "  have h1 := (PMF.mem_support_map_iff Prod.fst _ z.1).mpr ⟨z, hz, rfl⟩\n"
                "  have h2 := (PMF.mem_support_map_iff Prod.snd _ z.1).mpr ⟨z, hz, rfl⟩\n"
                "  trivial\n"
            ),
            (
                "theorem t : True := by\n"
                "  have h1 := (PMF.mem_support_map_iff Prod.fst _ (g z).1).mpr ⟨z, hz, rfl⟩\n"
                "  have h2 := (PMF.mem_support_map_iff Prod.snd _ (g z).1).mpr ⟨z, hz, rfl⟩\n"
                "  trivial\n"
            ),
            (
                "theorem t : True := by\n"
                "  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at *\n"
                "  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h ⊢\n"
                "  trivial\n"
            ),
            (
                "theorem t : True := by\n"
                "  simp only [PMF.mem_support_bind_iff] at h\n"
                "  trivial\n"
            ),
            (
                "theorem t : True := by\n"
                "  · obtain ⟨a, ha, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h1\n"
                "    trivial\n"
                "  · obtain ⟨b, hb, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h2\n"
                "    trivial\n"
            ),
            (
                "theorem t : True := by\n"
                "  refine foo\n"
                "    (fun _ hy => by\n"
                "      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy\n"
                "      trivial)\n"
                "    (fun _ hy => by\n"
                "      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy\n"
                "      trivial)\n"
            ),
            (
                "theorem t : True := by\n"
                "  have h1 : P := by\n"
                "    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_bind_iff _ _ _).mp h0\n"
                "    exact ha\n"
                "  have h2 : Q := by\n"
                "    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h0\n"
                "    exact hb\n"
                "  trivial\n"
            ),
            (
                "theorem t : True := by\n"
                "  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_bind_iff _ _ _).mp h0\n"
                "  apply foo\n"
                "  intro h1\n"
                "  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h1\n"
                "  trivial\n"
            ),
            (
                "theorem t : True := by\n"
                "  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_bind_iff _ _ _).mp h0\n"
                "  refine bar ?_\n"
                "  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h1\n"
                "  trivial\n"
            ),
        ):
            with self.subTest(clean=clean.splitlines()[1]):
                self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + clean), [])

        ex = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            supp_cases=frozenset({"CslibFrontier/Crypto/A.lean"}),
        )
        self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + simp_at, exemptions=ex), [])
        self.assertEqual(rules("CslibFrontier/Tactic/Other.lean", HEADER + simp_at), [])
        self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + simp_at, [(1, 1)]), [])

    def test_wram_omega_bypass(self) -> None:
        # 1. `Fits` unfolded immediately before `omega` in a WordRAM file (suggests `fits` outside
        #    `Fits` closure, and only `wram_omega` inside `Fits` closure).
        fits_src = HEADER + "theorem t : True := by\n  unfold Fits\n  omega\n"
        hits_fits = cta.scan_file("CslibFrontier/Algorithms/WordRAM/A.lean", fits_src)
        self.assertEqual([h.rule for h in hits_fits], ["wram-omega-bypass"])
        self.assertIn("`fits`", hits_fits[0].message)
        ex_fits = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            fits=frozenset({"CslibFrontier/Algorithms/WordRAM/A.lean"}),
        )
        hits_no_fits = cta.scan_file(
            "CslibFrontier/Algorithms/WordRAM/A.lean", fits_src, exemptions=ex_fits
        )
        self.assertEqual([h.rule for h in hits_no_fits], ["wram-omega-bypass"])
        self.assertNotIn("`fits`", hits_no_fits[0].message)
        self.assertIn("`wram_omega`", hits_no_fits[0].message)

        # 2. Locally `@[wram_arith]`-tagged definition unfolded before `omega` (same-line,
        #    multi-line, and `attribute [wram_arith]`, even outside `WordRAM/`).
        local_wa = (
            "@[wram_arith] def wordBound (n : Nat) : Nat := n + 1\n"
            "@[wram_arith]\nprivate def layoutOff (n : Nat) : Nat := n + 2\n"
            "attribute [wram_arith] space\n"
            "theorem t1 : True := by\n  unfold wordBound; omega\n"
            "theorem t2 : True := by\n  dsimp only [layoutOff]; omega\n"
            "theorem t3 : True := by\n  simp only [space]\n  omega\n"
        )
        self.assertEqual(
            rules("CslibFrontier/DataStructure/Heap.lean", HEADER + local_wa),
            ["wram-omega-bypass", "wram-omega-bypass", "wram-omega-bypass"],
        )

        # 3. >= 2 non-stdlib, non-local-`let`/`set`/`intro` definitions unfolded in a `WordRAM/`
        #    file immediately before `omega` (including `<;> omega`, function call `set baseAddr (val)`
        #    not treated as a `set` binding, later-branch `let` not retroactively suppressing an
        #    earlier branch, and type annotation in `intro (h : off1)` not suppressing `off1`).
        multi_unfold = (
            "theorem t1 : True := by\n  unfold baseA baseB at *; omega\n"
            "theorem t2 : True := by\n  dsimp only [off1, off2]\n  omega\n"
            "theorem t3 : True := by\n  unfold baseA baseB <;> omega\n"
            "theorem t4 : True := by\n  let ep := 0\n  dsimp only [ep, off1, off2]; omega\n"
            "theorem t5 : True := by\n  have _ := set baseAddr (val)\n  dsimp only [baseAddr, off2]; omega\n"
            "theorem t6 : True := by\n  · dsimp only [offA, offB]; omega\n  · let offA := 0; omega\n"
            "theorem t7 : True := by\n  intro (h : off1)\n  dsimp only [off1, off2]; omega\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + multi_unfold),
            ["wram-omega-bypass"] * 7,
        )

        # Negative controls: `try dsimp only [Fits]`, intervening tactic before `omega`, sibling
        # bullet `· omega`, braced `{ unfold Fits }; omega`, attribute erasure `[-wram_arith]`,
        # single def with `at hj`, stdlib lemma paired with 1 def (`Nat.sub_zero`),
        # `simp only [local_wa, Nat.log_one_right]; omega` (`BinaryHeap/Memory.lean:616`),
        # inline `have ... := by unfold Fits` before outer next-line `omega`, local `let`/`set`
        # bindings (Bug W1, `PrecompEval.lean`), and multi-def unfold outside `WordRAM`.
        for clean_path, clean in (
            (
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                "theorem t : True := by\n  try dsimp only [Fits]\n  omega\n",
            ),
            (
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                "theorem t : True := by\n  unfold Fits; wram_simp; omega\n",
            ),
            (
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                "theorem t : True := by\n  · unfold Fits\n  · omega\n",
            ),
            (
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                "theorem t : True := by\n  all_goals\n    unfold Fits\n  · omega\n",
            ),
            (
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                "theorem t : True := by\n  { unfold Fits }; omega\n",
            ),
            (
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                "theorem t : True := by\n  have h : 1 = 1 := by unfold Fits\n  omega\n",
            ),
            (
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                "theorem t : True := by\n  let ep := s.frontier; let sz := 2 + e\n"
                "  dsimp only [ep, sz]; omega\n",
            ),
            (
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                "theorem t : True := by\n  set base : Nat := s.frontier\n"
                "  dsimp only [base, layoutOff]; omega\n",
            ),
            (
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                "theorem t : True := by\n  intro vlo vhi\n"
                "  dsimp only [vlo, vhi]; omega\n",
            ),
            (
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                "theorem t : True := by\n  rintro ⟨a, b⟩\n"
                "  dsimp only [a, b]; omega\n",
            ),
            (
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                "theorem t : True := by\n  intros a b\n"
                "  dsimp only [a, b]; omega\n",
            ),
            (
                "CslibFrontier/DataStructure/Heap.lean",
                "attribute [-wram_arith] space\n"
                "theorem t : True := by\n  unfold space; omega\n",
            ),
            (
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                "theorem t : True := by\n  unfold MetadataRegister at hj; omega\n",
            ),
            (
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                "theorem t : True := by\n  dsimp only [auctionInit, Nat.sub_zero]; omega\n",
            ),
            (
                "CslibFrontier/DataStructure/Heap.lean",
                "@[wram_arith] def opCost (n : Nat) : Nat := n\n"
                "theorem t : True := by\n  simp only [opCost, Nat.log_one_right]; omega\n",
            ),
            (
                "CslibFrontier/Crypto/A.lean",
                "theorem t : True := by\n  unfold foo bar; omega\n",
            ),
        ):
            with self.subTest(clean=clean.splitlines()[-1]):
                self.assertEqual(rules(clean_path, HEADER + clean), [])

        ex_wram = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            wram_omega=frozenset({"CslibFrontier/Algorithms/WordRAM/A.lean"}),
        )
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", fits_src, exemptions=ex_wram), []
        )
        self.assertEqual(rules("CslibFrontier/Tactic/Other.lean", fits_src), [])
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", fits_src, [(1, 1)]), [])

    def test_realize_ppt_bypass(self) -> None:
        # >= 3 combinator calls in a single `theorem`/`lemma` declaration triggers.
        one_cmd_three = (
            "theorem t : IsOraclePPTOn e1 e2 f := by\n"
            "  have hq := IsOraclePPTOn.query_take () hreq hcap\n"
            "  have hb := hq.bind_with hcont\n"
            "  exact hb.map_with hpost\n"
        )
        hits = cta.scan_file("CslibFrontier/Crypto/A.lean", HEADER + one_cmd_three)
        self.assertEqual([h.rule for h in hits], ["realize-ppt-bypass"])
        self.assertIn("`t`", hits[0].message)

        # Term-mode declaration chaining >= 3 calls also triggers.
        term_mode_three = (
            "theorem t : IsPPTOn e1 e2 f :=\n"
            "  (h1.preprocess hprep).bind_with (h2.map_with hpost)\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Crypto/A.lean", HEADER + term_mode_three),
            ["realize-ppt-bypass"],
        )

        # Merely importing `RealizePPT` without invoking `realize_ppt` still flags with "never invoked".
        imported_unused = HEADER + "import CslibFrontier.Tactic.RealizePPT\n\n" + one_cmd_three
        hits_imp = cta.scan_file("CslibFrontier/Crypto/A.lean", imported_unused)
        self.assertEqual([h.rule for h in hits_imp], ["realize-ppt-bypass"])
        self.assertIn("never invoked", hits_imp[0].message)

        # Invoking `realize_ppt` in tactic position inside the SAME declaration suppresses.
        for call_snippet in (
            "  realize_ppt\n",
            "  · realize_ppt\n",
            "  first | rfl | realize_ppt\n",
        ):
            in_decl = (
                HEADER
                + "import CslibFrontier.Tactic.RealizePPT\n\n"
                + "theorem t : IsOraclePPTOn e1 e2 f := by\n"
                + "  have hq := IsOraclePPTOn.query_take () hreq hcap\n"
                + "  have hb := hq.bind_with hcont\n"
                + "  have hm := hb.map_with hpost\n"
                + call_snippet
            )
            with self.subTest(call_snippet=call_snippet.strip()):
                self.assertEqual(rules("CslibFrontier/Crypto/A.lean", in_decl), [])

        # Invoking `realize_ppt` in a DIFFERENT declaration must NOT mask a declaration with >= 3 calls.
        hits_unmasked = cta.scan_file(
            "CslibFrontier/Crypto/A.lean", imported_unused + "theorem ok : True := by realize_ppt\n"
        )
        self.assertEqual([h.rule for h in hits_unmasked], ["realize-ppt-bypass"])
        self.assertIn("in this declaration", hits_unmasked[0].message)
        self.assertNotIn("never invoked", hits_unmasked[0].message)

        # Non-tactic mention of `realize_ppt` must NOT suppress.
        non_tactic = "def realize_ppt : Nat := 0\n"
        self.assertEqual(
            rules("CslibFrontier/Crypto/A.lean", HEADER + non_tactic + one_cmd_three),
            ["realize-ppt-bypass"],
        )

        # Negative controls:
        # 1. Only 2 calls in one declaration, or 3 calls spread 1+1+1 across declarations.
        # 2. `def` with 3 calls (per-theorem/lemma only).
        # 3. `iterateWith_of_bounded_growth` and `mapM_with_of_bounded_output` wrappers.
        # 4. `CountingFunction.preprocess` non-PPT dot-prefix.
        # 5. `IsTidyOraclePPTOn` is not lowered by `realize_ppt` (`LasVegas.lean`).
        # 6. `attribute` commands and non-PPT dot `.preprocess`.
        # 7. `Computes(Oracle)InTimeOn.preprocess` and theorems targeting `Computes(Oracle)InTimeOn`
        #    with `IsPPTOn` in a hypothesis (Bug R1).
        for clean in (
            (
                "theorem two_only : IsOraclePPTOn e1 e2 f := by\n"
                "  have hq := IsOraclePPTOn.query_take () hreq hcap\n"
                "  exact hq.map_with hpost\n"
            ),
            (
                "theorem t1 : IsPPTOn e1 e2 f := by\n  exact h1.preprocess hprep\n"
                "theorem t2 : IsPPTOn e1 e2 g := by\n  exact h2.bind_with hcont\n"
                "theorem t3 : IsPPTOn e1 e2 k := by\n  exact ComputableInPolyTime.isPPTOn hf\n"
            ),
            (
                "def mkScheme : S where\n"
                "  a := h1.bind_with h2\n"
                "  b := h3.map_with h4\n"
                "  c := ComputableInPolyTime.isPPTOn hf\n"
            ),
            (
                "theorem iter_wrap : IsOraclePPTOn e1 e2 f := by\n"
                "  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth hstep\n"
                "    (h0.preprocess hprep)\n"
                "  exact hloop.bind_with (hB.preprocess hpost).isOraclePPTOn\n"
            ),
            (
                "theorem mapm_wrap : IsOraclePPTOn e1 e2 f := by\n"
                "  have hreads := IsOraclePPTOn.mapM_with_of_bounded_output\n"
                "    (IsOraclePPTOn.query_take_with h1 h2 h3)\n"
                "  exact (hreads.preprocess h4).map_with h5\n"
            ),
            (
                "theorem count_fn (h : IsPPTOn e1 e2 f) : True := by\n"
                "  have a := CountingFunction.preprocess hf h1\n"
                "  have b := CountingFunction.preprocess hg h2\n"
                "  have c := CountingFunction.preprocess hk h3\n"
                "  trivial\n"
            ),
            (
                "theorem tidy : IsTidyOraclePPTOn e1 e2 f :=\n"
                "  (h.isOraclePPTOn.preprocess hp).map_with hq\n"
            ),
            (
                "attribute [simp] IsPPTOn.bind_with IsPPTOn.map_with IsPPTOn.preprocess\n"
                "theorem non_ppt : True := by\n"
                "  have := x.preprocess y; have := x.map_with z; have := x.bind_with w; trivial\n"
            ),
            (
                "theorem time_bound (h1 : IsPPTOn e1 e2 f) :\n"
                "    ComputesOracleInTimeOn e1 e2 g t := by\n"
                "  have a := hrun.preprocess hn\n"
                "  exact a.bind_with (hb.map_with hc)\n"
            ),
            (
                "theorem ppt_from_time : IsOraclePPTOn e1 e2 f := by\n"
                "  have a := ComputesOracleInTimeOn.preprocess hrun hn\n"
                "  have b := ComputesInTimeOn.bind_with a hb\n"
                "  exact (ComputesInTimeOn.map_with b hc).isOraclePPTOn hpoly\n"
            ),
        ):
            with self.subTest(clean=clean.splitlines()[0]):
                self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + clean), [])

        ex_ppt = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            realize_ppt=frozenset({"CslibFrontier/Crypto/A.lean"}),
        )
        self.assertEqual(
            rules("CslibFrontier/Crypto/A.lean", HEADER + one_cmd_three, exemptions=ex_ppt), []
        )
        self.assertEqual(rules("CslibFrontier/Tactic/Other.lean", HEADER + one_cmd_three), [])
        # `changed_ranges` covering only 2 of the 3 calls in one declaration must not trigger.
        self.assertEqual(
            rules("CslibFrontier/Crypto/A.lean", HEADER + one_cmd_three, [(8, 9)]), []
        )

    def test_negligible_bypass(self) -> None:
        # Upper-bound + closure combinator (`negligible_of_le`, `negligible_of_eventually_le`,
        # local `have hsum := ...` above `negligible_of_le`, or `>= 2` explicit combinators).
        for snippet in (
            "theorem t : Negligible f := by\n  exact negligible_of_le (h1.add h2) hle\n",
            "theorem t : Negligible f := by\n  refine negligible_of_eventually_le (h1.polynomiallyBounded_mul hQ) ?_\n  trivial\n",
            "theorem t : Negligible f := by\n  have hsum := (h1.add h2).const_mul 2\n  exact negligible_of_le hsum hle\n",
            "theorem t : Negligible f := by\n  have h1 := hA.polynomiallyBounded_mul hQ\n  exact h1.const_mul 2\n",
            "theorem t : Negligible f := by\n  exact (Negligible.add_fun h1 h2).add_fun h3\n",
            "theorem t : Negligible f := by\n  exact negligible_of_le (negligible_inv_two_pow_of_polynomiallyLowerBounded hp) hle\n",
            "theorem t : Negligible f := by\n  exact negligible_of_le negligible_seven_div_two_pow hle\n",
        ):
            with self.subTest(snippet=snippet.splitlines()[1]):
                self.assertEqual(
                    rules("CslibFrontier/Crypto/A.lean", HEADER + snippet),
                    ["negligible-bypass"],
                )

        # Bare import of `CslibFrontier.Tactic.Negligible` without invoking `negligible` still flags.
        sample = "theorem t : Negligible f := by\n  exact negligible_of_le (h1.add h2) hle\n"
        imp_unused = HEADER + "import CslibFrontier.Tactic.Negligible\n\n" + sample
        hits_imp = cta.scan_file("CslibFrontier/Crypto/A.lean", imp_unused)
        self.assertEqual([h.rule for h in hits_imp], ["negligible-bypass"])
        self.assertIn("never invoked", hits_imp[0].message)

        # Per-declaration suppression: invoking `negligible` in another declaration does NOT mask
        # a manual declaration, while invoking `negligible` in the same declaration DOES suppress.
        hits_other = cta.scan_file(
            "CslibFrontier/Crypto/A.lean", imp_unused + "theorem ok : True := by negligible\n"
        )
        self.assertEqual([h.rule for h in hits_other], ["negligible-bypass"])
        self.assertIn("in this declaration", hits_other[0].message)
        self.assertEqual(
            rules(
                "CslibFrontier/Crypto/A.lean",
                HEADER + "theorem t : Negligible f := by\n  have := negligible_of_le (h1.add h2) hle\n  negligible\n",
            ),
            [],
        )
        self.assertEqual(
            rules("CslibFrontier/Crypto/A.lean", HEADER + "def negligible : Nat := 0\n" + sample),
            ["negligible-bypass"],
        )

        # Negative controls:
        # 1. `not_negligible_` contradiction proof (`Pairing/Assumptions.lean:511`).
        # 2. Bare `negligible_of_le hneg hle` with `PolynomiallyBounded.id.add` either before
        #    (`Crypto/Game/Concrete.lean:624`) or after (`GeneratorReindex.lean:188`,
        #    `OneWay/Weak.lean:508`), and non-`@[fun_prop]` `comp_of_polynomial_bound`.
        # 3. Cross-statement / cross-subproof separation (`BlumGoldwasser:417`, `UHF/Cascade:115`,
        #    `CamenischLysyanskayaSig:645`, unrelated `have` binding).
        # 4. `Crypto/Negligible*` prefix, `Negligible` closure, `Tactic/`, and `changed_ranges`.
        for clean in (
            (
                "theorem t : ¬ Negligible f := by\n"
                "  exact not_negligible_const (c := 1 / 2) (by norm_num) (negligible_of_le (h1.add h2) hle)\n"
            ),
            (
                "theorem t : Negligible f := by\n"
                "  have hQ : PolynomiallyBounded Q := hQ0.comp (PolynomiallyBounded.id.add haux)\n"
                "  exact negligible_of_le (hneg Q hQ) hle\n"
            ),
            (
                "theorem t : Negligible f := by\n"
                "  refine negligible_of_eventually_le (hε.comp_of_polynomial_bound hT\n"
                "    (hlength.polynomiallyBounded.comp (PolynomiallyBounded.id.add (.const 1))) hle) ?_\n"
                "  trivial\n"
            ),
            (
                "theorem t : Negligible f := by\n"
                "  have h1 := Negligible.comp_of_polynomial_bound hε hT hp hle\n"
                "  exact Negligible.comp_of_polynomial_bound h1 hT hp hle\n"
            ),
            (
                "theorem t : Negligible f := by\n"
                "  have hsum : ∀ m, Negligible (g m) := by\n"
                "    intro m\n"
                "    induction m with\n"
                "    | zero => simp [negligible_zero]\n"
                "    | succ m ih => exact ih.add (hstep m)\n"
                "  exact negligible_of_le (hsum k) hle\n"
            ),
            (
                "theorem t : Negligible f := by\n"
                "  have hSecure := foo negligible_inv_two_pow\n"
                "  apply Game.Indistinguishable.of_negligible_succProbability\n"
                "  intro guess hGuess\n"
                "  apply negligible_of_eventually_le (hSecure.negligible guess hGuess)\n"
                "  trivial\n"
            ),
            (
                "theorem t : Negligible f := by\n"
                "  have hsq : Negligible g := negligible_of_le hA hle1\n"
                "  exact hsq.sqrt\n"
            ),
            (
                "theorem t : Negligible f := by\n"
                "  have hunrel := h1.add h2\n"
                "  exact negligible_of_le hother hle\n"
            ),
        ):
            with self.subTest(clean=clean.splitlines()[1]):
                self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + clean), [])

        # `changed_ranges` for upper-bound + combinator: editing only an unrelated trailing line
        # after `negligible_of_le` must NOT flag, while editing only the `pre_win` combinator line
        # above `negligible_of_le` MUST flag.
        scoped_neg = HEADER + (
            "theorem t : Negligible f := by\n"
            "  have hsum := h1.add h2\n"
            "  refine negligible_of_le hsum ?_\n"
            "  intro n\n"
            "  exact hle n\n"
        )
        comb_ln = next(i for i, ln in enumerate(scoped_neg.splitlines(), 1) if "h1.add h2" in ln)
        bound_ln = next(i for i, ln in enumerate(scoped_neg.splitlines(), 1) if "negligible_of_le" in ln)
        tail_ln = next(i for i, ln in enumerate(scoped_neg.splitlines(), 1) if "exact hle n" in ln)
        self.assertEqual(rules("CslibFrontier/Crypto/A.lean", scoped_neg, [(tail_ln, tail_ln)]), [])
        self.assertEqual(
            rules("CslibFrontier/Crypto/A.lean", scoped_neg, [(comb_ln, comb_ln)]),
            ["negligible-bypass"],
        )
        self.assertEqual(
            rules("CslibFrontier/Crypto/A.lean", scoped_neg, [(bound_ln, bound_ln)]),
            ["negligible-bypass"],
        )

        self.assertEqual(rules("CslibFrontier/Crypto/Negligible/Extra.lean", HEADER + sample), [])
        ex_neg = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            negligible=frozenset({"CslibFrontier/Crypto/A.lean"}),
        )
        self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + sample, exemptions=ex_neg), [])
        self.assertEqual(rules("CslibFrontier/Tactic/Other.lean", HEADER + sample), [])
        self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + sample, [(1, 1)]), [])

    def test_ennreal_to_real_bypass(self) -> None:
        # Case A: >= 3 distinct push-throughs OR >= 2 including a side-condition-bearing lemma.
        for snippet in (
            "theorem t : True := by\n  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]\n",
            "theorem t : True := by\n  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul]\n",
            "theorem t : True := by\n  simp only [ENNReal.toReal_sum hfin, ENNReal.toReal_ofReal hnn]\n",
        ):
            with self.subTest(snippet=snippet.splitlines()[1]):
                self.assertEqual(
                    rules("CslibFrontier/Probability/A.lean", HEADER + snippet),
                    ["ennreal-to-real-bypass"],
                )

        # Case B: bridge lemma paired within 8 lines in the same branch with push-through or compound ne_top.
        bridge_and_push = (
            "theorem t : True := by\n"
            "  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) h\n"
            "  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul] at hreal\n"
        )
        # Adjacent bridge + push should NOT double-report (deduplicated within 3 lines).
        hits_bp = cta.scan_file("CslibFrontier/Probability/A.lean", HEADER + bridge_and_push)
        self.assertEqual([h.rule for h in hits_bp], ["ennreal-to-real-bypass"])

        bridge_only_netop = (
            "theorem t : True := by\n"
            "  exact ENNReal.toReal_mono (ENNReal.mul_ne_top h1 h2) h\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Probability/A.lean", HEADER + bridge_only_netop),
            ["ennreal-to-real-bypass"],
        )

        # Positive scope preservation:
        # 1. Legitimate term-mode `have hreal : ... :=\n  ENNReal.toReal_mono ...\n` followed by
        #    `simpa [ENNReal.toReal_sum] using hreal` (`ChaitinOmega.lean:1549`).
        # 2. Multi-line `· rw [← ENNReal.toReal_le_toReal ...,\n    ENNReal.toReal_ofReal ...]`
        #    inside a bullet branch (`FacilityLocation/Basic.lean:201`).
        for pos_scope in (
            (
                "theorem t : True := by\n"
                "  have hreal : a.toReal ≤ b.toReal :=\n"
                "    ENNReal.toReal_mono (by simp) hmeas\n"
                "  simpa [ENNReal.toReal_sum] using hreal\n"
            ),
            (
                "theorem t : True := by\n"
                "  · rw [← ENNReal.toReal_le_toReal h1 h2,\n"
                "      ENNReal.toReal_ofReal hnn]\n"
            ),
        ):
            with self.subTest(pos_scope=pos_scope.splitlines()[1]):
                self.assertEqual(
                    rules("CslibFrontier/Probability/A.lean", HEADER + pos_scope),
                    ["ennreal-to-real-bypass"],
                )

        # Negative controls:
        # 1. Only 2 side-condition-free lemmas (`ENNReal.toReal_inv`, `ENNReal.toReal_natCast` — `EvenMansour.lean`).
        # 2. `ENNReal.toReal_mono (PMF.apply_ne_top _ _) h` separated from `toReal` by a `calc` step (`SchoeningMachine.lean`).
        # 3. Cross-dedent sibling `have ... := by` blocks (`DirectSum.lean:287`, `AdaptiveSigningSimulation.lean:358`),
        #    `calc` final step exiting to a dedented `have` (`FractionalBlockSensitivity.lean:328`),
        #    and entering a nested `have ... := by` block (`MinEntropy/Flat.lean:201`).
        # 4. Proof already using `ennreal_to_real`, `ENNRealToReal` closure, `Tactic/`, and `changed_ranges`.
        for clean in (
            "theorem t : True := by\n  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]\n",
            (
                "theorem t : True := by\n"
                "  calc a = b := by rw [ENNReal.toReal_mul]\n"
                "    _ ≤ c := by exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) h\n"
            ),
            (
                "theorem t : True := by\n"
                "  have h1 : True := by\n"
                "    simp [ENNReal.toReal_inv]\n"
                "  have h2 : True :=\n"
                "    (ENNReal.ofReal_le_iff_le_toReal hfin).mp h\n"
                "  trivial\n"
            ),
            (
                "theorem t : True := by\n"
                "  have hvi : True := by\n"
                "    calc a ≤ b := h1\n"
                "      _ ≤ c := ENNReal.toReal_mono hε h2\n"
                "  have hfin : x ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => h3\n"
                "  trivial\n"
            ),
            (
                "theorem t : True := by\n"
                "  rw [← ENNReal.toReal_eq_toReal_iff' h1 h2]\n"
                "  have hterm : True := by\n"
                "    rw [ENNReal.toReal_ofReal hnn]\n"
                "  trivial\n"
            ),
            (
                "theorem t : True := by\n"
                "  ennreal_to_real\n"
                "  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul]\n"
            ),
        ):
            with self.subTest(clean=clean.splitlines()[1]):
                self.assertEqual(rules("CslibFrontier/Probability/A.lean", HEADER + clean), [])

        ex_enn = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            ennreal_to_real=frozenset({"CslibFrontier/Probability/A.lean"}),
        )
        self.assertEqual(
            rules("CslibFrontier/Probability/A.lean", HEADER + bridge_only_netop, exemptions=ex_enn),
            [],
        )
        self.assertEqual(rules("CslibFrontier/Tactic/Other.lean", HEADER + bridge_only_netop), [])
        self.assertEqual(
            rules("CslibFrontier/Probability/A.lean", HEADER + bridge_only_netop, [(1, 1)]), []
        )

    def test_game_hop_bypass(self) -> None:
        # Chained triangle steps -> `game_trans`.
        tri_chain = (
            "theorem t : True := by\n"
            "  refine (Game.advantage_triangle _ _ _).trans (add_le_add le_rfl ?_)\n"
            "  exact Game.advantage_triangle _ _ _\n"
        )
        hits_tri = cta.scan_file("CslibFrontier/Crypto/A.lean", HEADER + tri_chain)
        self.assertEqual([h.rule for h in hits_tri], ["game-hop-bypass"])
        self.assertIn("`game_trans`", hits_tri[0].message)

        # Single triangle step paired with `Game.advantage_comm` / `NNReal.coe_le_coe` within 6 lines
        # (including wrapped continuation line inside `rw [...]` — `DecodeThenExtract.lean:498`).
        for tri_sup in (
            (
                "theorem t : True := by\n"
                "  have h := NNReal.coe_le_coe.mpr (Game.advantage_triangle g1 g2 g3)\n"
                "  trivial\n"
            ),
            (
                "theorem t : True := by\n"
                "  rw [h1,\n"
                "    Game.advantage_comm g2]\n"
                "  exact Game.advantage_triangle _ _ _\n"
            ),
        ):
            with self.subTest(tri_sup=tri_sup.splitlines()[1]):
                self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + tri_sup), ["game-hop-bypass"])

        # Chained bind-peeling steps -> `peel_binds`.
        peel_chain = (
            "theorem t : True := by\n"
            "  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_\n"
            "  refine Game.advantage_bind_le_nnreal (law d) _ _ fun x => ?_\n"
            "  trivial\n"
        )
        hits_peel = cta.scan_file("CslibFrontier/Crypto/A.lean", HEADER + peel_chain)
        self.assertEqual([h.rule for h in hits_peel], ["game-hop-bypass"])
        self.assertIn("`peel_binds`", hits_peel[0].message)

        # Decoupling: `peel_binds` still fires when `game_trans` is used in the same theorem
        # (`ThresholdPRF.lean:527`, `DiffieHellman.lean:712`), `game_trans` still fires when
        # `peel_binds` is used, and both fire on distinct lines when both are bypassed.
        peel_with_game_trans = (
            "theorem t : True := by\n"
            "  have hrand : True := by\n"
            "    refine Game.advantage_bind_le_nnreal _ _ _ fun a => ?_\n"
            "    refine Game.advantage_bind_le_nnreal _ _ _ fun b => ?_\n"
            "    trivial\n"
            "  game_trans using [le_rfl, hrand]\n"
        )
        hits_p_gt = cta.scan_file("CslibFrontier/Crypto/A.lean", HEADER + peel_with_game_trans)
        self.assertEqual([h.rule for h in hits_p_gt], ["game-hop-bypass"])
        self.assertIn("`peel_binds`", hits_p_gt[0].message)

        tri_with_peel_binds = (
            "theorem t : True := by\n"
            "  have hb : True := by\n"
            "    peel_binds\n"
            "    trivial\n"
            "  refine (Game.advantage_triangle _ _ _).trans (add_le_add le_rfl ?_)\n"
            "  exact Game.advantage_triangle _ _ _\n"
        )
        hits_t_pb = cta.scan_file("CslibFrontier/Crypto/A.lean", HEADER + tri_with_peel_binds)
        self.assertEqual([h.rule for h in hits_t_pb], ["game-hop-bypass"])
        self.assertIn("`game_trans`", hits_t_pb[0].message)

        both_tri_and_peel = (
            "theorem t : True := by\n"
            "  have h1 : True := by\n"
            "    refine Game.advantage_bind_le_nnreal _ _ _ fun a => ?_\n"
            "    refine Game.advantage_bind_le_nnreal _ _ _ fun b => ?_\n"
            "    trivial\n"
            "  refine (Game.advantage_triangle _ _ _).trans (add_le_add le_rfl ?_)\n"
            "  exact Game.advantage_triangle _ _ _\n"
        )
        hits_both = cta.scan_file("CslibFrontier/Crypto/A.lean", HEADER + both_tri_and_peel)
        self.assertEqual([h.rule for h in hits_both], ["game-hop-bypass", "game-hop-bypass"])
        self.assertTrue(any("`peel_binds`" in h.message for h in hits_both))
        self.assertTrue(any("`game_trans`" in h.message for h in hits_both))

        # Nested 2-step `have h3` after a 1-step `have h2` reports `h3`'s lines, not `h2`..`h3`
        # (`DiffieHellman.lean:709-715`).
        nested_after_single_have = HEADER + (
            "theorem t : True := by\n"
            "  have h2 := Game.advantage_bind_le_nnreal u _ _ fun r => h_one r\n"
            "  have h3 := Game.advantage_bind_le_nnreal u _ _ fun r =>\n"
            "    Game.advantage_bind_le_nnreal u _ _ fun s => h_two r s\n"
            "  game_trans using [h2, h3]\n"
        )
        h3_line = next(i for i, ln in enumerate(nested_after_single_have.splitlines(), 1) if "have h3" in ln)
        hits_dh = cta.scan_file("CslibFrontier/Crypto/A.lean", nested_after_single_have)
        self.assertEqual([(h.rule, h.line) for h in hits_dh], [("game-hop-bypass", h3_line)])
        self.assertIn(f"lines {h3_line}-{h3_line + 1}", hits_dh[0].message)

        # Negative controls:
        # 1. Single `Game.advantage_triangle` without same-scope coercion/comm plumbing (including
        #    `Game.advantage_comm` inside a preceding `have ... := by` subproof — `RerandomizableAsymptotic.lean:1340`).
        # 2. Two single bind-peeling steps in DIFFERENT `have` subproofs — both tactic-mode
        #    (`DDHProb.lean:209`) and term-mode (`BellareMicaliOT/Security.lean:658-662`).
        # 3. Proof already invoking `game_trans` / `peel_binds`, `GameHop` closure, `Tactic/`, `changed_ranges`.
        for clean in (
            "theorem t : True := by\n  exact Game.advantage_triangle g1 g2 g3\n",
            (
                "theorem t : True := by\n"
                "  have h01 : True := by\n"
                "    rw [Game.advantage_comm]\n"
                "    trivial\n"
                "  exact Game.advantage_triangle _ _ _\n"
            ),
            (
                "theorem t : True := by\n"
                "  have h1 : True := by\n"
                "    exact Game.advantage_bind_le_nnreal _ _ _ fun y => hy\n"
                "  have h2 : True := by\n"
                "    exact Game.advantage_bind_le_nnreal _ _ _ fun z => hz\n"
                "  trivial\n"
            ),
            (
                "theorem t : True := by\n"
                "  have h1 : Game.advantage G1 G2 ≤ ε₁ :=\n"
                "    Game.advantage_bind_le_nnreal (setup n) _ _ fun d => h1d d\n"
                "  have h2 : Game.advantage G3 G4 ≤ ε₂ :=\n"
                "    Game.advantage_bind_le_nnreal (setup n) _ _ fun d => h2d d\n"
                "  game_trans [G2, G3] using [h1, le_rfl, h2]\n"
            ),
            (
                "theorem t : True := by\n"
                "  game_trans [g2]\n"
                "  exact Game.advantage_triangle _ _ _\n"
            ),
            (
                "theorem t : True := by\n"
                "  peel_binds\n"
                "  refine Game.advantage_bind_le_nnreal _ _ _ fun a => ?_\n"
                "  exact Game.advantage_bind_le_nnreal _ _ _ fun b => hb\n"
            ),
            (
                "theorem t : True := by\n"
                "  cases h\n"
                "  case inl =>\n"
                "    exact Game.advantage_bind_le_nnreal _ _ _ fun a => ha\n"
                "  case inr =>\n"
                "    exact Game.advantage_bind_le_nnreal _ _ _ fun b => hb\n"
            ),
            (
                "theorem t : True := by\n"
                "  cases h\n"
                "  next =>\n"
                "    exact Game.advantage_bind_le_nnreal _ _ _ fun a => ha\n"
                "  next =>\n"
                "    exact Game.advantage_bind_le_nnreal _ _ _ fun b => hb\n"
            ),
        ):
            with self.subTest(clean=clean.splitlines()[1]):
                self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + clean), [])

        ex_gh = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            game_hop=frozenset({"CslibFrontier/Crypto/A.lean"}),
        )
        self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + tri_chain, exemptions=ex_gh), [])
        self.assertEqual(rules("CslibFrontier/Tactic/Other.lean", HEADER + tri_chain), [])
        self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + tri_chain, [(1, 1)]), [])

    def test_logspace_bypass(self) -> None:
        # 1. `ComputableInLogSpace` manual combinators -> suggests `logspace`.
        ls_body = (
            "theorem t : ComputableInLogSpace f e1 e2 := by\n"
            "  exact ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _) (ComputableInLogSpace.snd _ _)\n"
        )
        hits_ls = cta.scan_file("CslibFrontier/Computability/Circuit/A.lean", HEADER + ls_body)
        self.assertEqual([h.rule for h in hits_ls], ["logspace-bypass"])
        self.assertIn("`logspace`", hits_ls[0].message)

        # Bare import of `LogSpace` without invoking `logspace` still flags ("never invoked"), and
        # invoking `logspace` in ANOTHER theorem still flags `t` ("in this declaration") — only
        # invoking `logspace` inside `t` itself suppresses `t`.
        ls_imp = HEADER + "import CslibFrontier.Tactic.LogSpace\n\n" + ls_body
        hits_ls_imp = cta.scan_file("CslibFrontier/Computability/Circuit/A.lean", ls_imp)
        self.assertEqual([h.rule for h in hits_ls_imp], ["logspace-bypass"])
        self.assertIn("never invoked", hits_ls_imp[0].message)
        hits_ls_other = cta.scan_file(
            "CslibFrontier/Computability/Circuit/A.lean",
            ls_imp + "theorem ok : True := by logspace\n",
        )
        self.assertEqual([h.rule for h in hits_ls_other], ["logspace-bypass"])
        self.assertIn("in this declaration", hits_ls_other[0].message)
        ls_uses_tactic = (
            "theorem t : ComputableInLogSpace f e1 e2 := by\n"
            "  have _ := ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _) (ComputableInLogSpace.snd _ _)\n"
            "  logspace\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/Circuit/A.lean", HEADER + ls_uses_tactic), []
        )

        # `ComputableInSpace` theorem merely coercing `ComputableInLogSpace.*` via `.inSpace_context`
        # must NOT trigger the `logspace` sub-check (`InSpace/Context.lean`).
        ls_in_space_goal = (
            "theorem t : ComputableInSpace f e1 e2 S := by\n"
            "  have h1 := (ComputableInLogSpace.fst e1 e2).inSpace_context\n"
            "  have h2 := (ComputableInLogSpace.snd e1 e2).inSpace_context\n"
            "  have h3 := (ComputableInLogSpace.id (encIn := e1)).inSpace_context\n"
            "  trivial\n"
        )
        self.assertEqual(rules("CslibFrontier/Computability/Circuit/A.lean", HEADER + ls_in_space_goal), [])

        # 2. `ComputableInSpace` manual `budget_*` combinators -> suggests `space`.
        sp_body = (
            "theorem t : ComputableInSpace f e1 e2 S := by\n"
            "  have h1 := budget_const 0\n"
            "  have h2 := budget_prod h1 (budget_id (.refl _))\n"
            "  exact budget_comp_linear g h2\n"
        )
        hits_sp = cta.scan_file("CslibFrontier/Computability/Circuit/A.lean", HEADER + sp_body)
        self.assertEqual([h.rule for h in hits_sp], ["logspace-bypass"])
        self.assertIn("`space`", hits_sp[0].message)

        # Broadened `budget_*` combinators (`budget_natAdd`, `budget_natMul`, `budget_finite`).
        sp_broad = (
            "theorem t : ComputableInSpace f e1 e2 S :=\n"
            "  budget_natAdd (budget_natMul h1 (budget_const 2)) (budget_finite g h2)\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/Circuit/A.lean", HEADER + sp_broad),
            ["logspace-bypass"],
        )

        # Invoking `space` in ANOTHER theorem does not suppress `t` ("in this declaration"), while
        # invoking `space` inside the same declaration (including `⟨by space, by space⟩`) suppresses;
        # a local variable `space` in equations or tuple/list literals must NOT suppress!
        sp_var = (
            "theorem var_eq : True := by\n"
            "  let space := 1\n"
            "  have h : space = 1 := rfl\n"
            "  have h2 :\n"
            "      space = 1 := by\n"
            "    dsimp only [space]\n"
            "  have h3 := [space, 2]\n"
            "  have h4 := ⟨1,\n"
            "    space,\n"
            "    2⟩\n"
            "  trivial\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/Circuit/A.lean", HEADER + sp_var + sp_body),
            ["logspace-bypass"],
        )
        hits_sp_other = cta.scan_file(
            "CslibFrontier/Computability/Circuit/A.lean",
            HEADER + sp_body + "theorem ok : True := by space [foo]\n",
        )
        self.assertEqual([h.rule for h in hits_sp_other], ["logspace-bypass"])
        self.assertIn("in this declaration", hits_sp_other[0].message)
        for sp_self in (
            (
                "theorem t : ComputableInSpace f e1 e2 S := by\n"
                "  have h1 := budget_const 0\n"
                "  have h2 := budget_prod h1 (budget_id (.refl _))\n"
                "  space [h2]\n"
            ),
            (
                "theorem ok_and : ComputableInSpace f e1 e2 S ∧ True :=\n"
                "  ⟨by have _ := budget_prod (budget_const 0) (budget_id (.refl _)); space, by space⟩\n"
            ),
            (
                "theorem ok_seq : ComputableInSpace f e1 e2 S ∧ True :=\n"
                "  ⟨by intro x; have _ := budget_prod (budget_const 0) (budget_id (.refl _)); try space, trivial⟩\n"
            ),
        ):
            with self.subTest(sp_self=sp_self.splitlines()[0]):
                self.assertEqual(
                    rules("CslibFrontier/Computability/Circuit/A.lean", HEADER + sp_self), []
                )

        # Closure, prefix, and `changed_ranges` exemptions.
        ex_ls_sp = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            logspace=frozenset({"CslibFrontier/Computability/Circuit/A.lean"}),
            space=frozenset({"CslibFrontier/Computability/Circuit/A.lean"}),
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/Circuit/A.lean", HEADER + ls_body + sp_body, exemptions=ex_ls_sp),
            [],
        )
        self.assertEqual(
            rules(
                "CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/InSpace/Foo.lean",
                HEADER + ls_body + sp_body,
            ),
            [],
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/Circuit/A.lean", HEADER + sp_body, [(1, 1)]), []
        )

    def test_fits_bypass(self) -> None:
        # Positive: Fits.of_le and hfit/hw.of_le with linear arithmetic arguments.
        pos_fits = (
            "theorem t (hfit : Fits w n) : Fits w m := by\n"
            "  exact Fits.of_le hfit (by omega)\n"
        )
        pos_hfit = (
            "theorem t (hfit_top : Fits w n) : Fits w m := by\n"
            "  have h : Fits w m := hfit_top.of_le (Nat.le_add_right m k)\n"
            "  exact h\n"
        )
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + pos_fits), ["fits-bypass"])
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + pos_hfit), ["fits-bypass"])

        # Additional positive linear bounds: top-level `by decide`, `show ... by omega`,
        # `Nat.le_of_lt` on bare hyp / `Nat.mod_lt` / `.isLt`, and `Fits.of_le` with paren 1st arg.
        for pos_line in (
            "  exact hfit.of_le (by decide)\n",
            "  exact hfit.of_le <| by omega\n",
            "  exact hfit.of_le (show m ≤ n by omega)\n",
            "  exact hfit.of_le (Nat.le_of_lt hlt)\n",
            "  exact hfit.of_le (Nat.le_of_lt (hlt))\n",
            "  exact hfit.of_le (Nat.le_of_lt <| hlt)\n",
            "  exact hfit.of_le (Nat.le_of_lt (Nat.mod_lt _ (by decide)))\n",
            "  exact hfit.of_le (Nat.le_of_lt (idxFn x).isLt)\n",
            "  exact hfit.of_le (Nat.le_of_lt ((foo x).isLt))\n",
            "  exact Fits.of_le (h.1.fits_succ h.2) (Nat.le_add_left 1 _)\n",
        ):
            pos_src = "theorem t (hfit : Fits w n) : Fits w m := by\n" + pos_line
            with self.subTest(pos_line=pos_line.strip()):
                self.assertEqual(
                    rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + pos_src),
                    ["fits-bypass"],
                )

        # Negative: nonlinear / definition-unfolding arguments, nested external lemma calls
        # (`Nat.one_le_pow`, `Nat.pow_pos`, `Nat.le_of_lt (address_lt ...)`, `le_wordBound_linear`),
        # and sibling tuple/argument bleeding are excluded.
        for neg_arg in (
            "by nlinarith",
            "Nat.mul_le_mul_left _ (by omega)",
            "Nat.pow_le_pow_right (by omega) hle",
            "Nat.one_le_pow e 3 (by decide)",
            "Nat.pow_pos (by decide)",
            "Nat.le_of_lt (address_lt b (coords k e))",
            "Nat.le_of_lt (matAddr_lt_end hstr u v)",
            "G.le_wordBound_linear (by omega)",
            "Nat.add_le_add_left (compactedItemWords_mono (Nat.le_succ n)) 4",
            "Nat.add_le_add (hold_le _ h1) (hbest_le _ h2)",
            "by cases b <;> decide",
            "by unfold myBound; omega",
            "by dsimp only [outAddr]; omega",
            "by simp only [foo]; omega",
        ):
            neg = (
                "theorem t (hfit : Fits w n) : Fits w m := by\n"
                f"  exact hfit.of_le ({neg_arg})\n"
            )
            self.assertEqual(
                [r for r in rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + neg) if r == "fits-bypass"],
                [],
                f"unexpected fits-bypass for {neg_arg}",
            )
        # Skipping an earlier external-lemma `.of_le` reports the later genuine linear `.of_le`
        # (`MatroidIntersection/Matrix.lean:141->143`).
        skip_fp_hit_tp = HEADER + (
            "theorem t (hw : Fits w n) : Fits w m := by\n"
            "  have hfit := hw.of_le (Nat.le_of_lt (address_lt b x))\n"
            "  exact hfit.of_le (by omega)\n"
        )
        tp_ln = next(i for i, ln in enumerate(skip_fp_hit_tp.splitlines(), 1) if "by omega" in ln)
        res_skip = cta.scan_file("CslibFrontier/Algorithms/WordRAM/A.lean", skip_fp_hit_tp)
        self.assertEqual([(f.rule, f.line) for f in res_skip], [("fits-bypass", tp_ln)])
        for neg_tuple in (
            "  refine ⟨hfit.of_le ?_, Memory.FramedTriple.pure ⟨?_, rfl⟩⟩\n",
            "  exact ⟨hfit.of_le h, by omega⟩\n",
            "  exact foo (hfit.of_le h) (by omega)\n",
        ):
            neg_t = "theorem t (hfit : Fits w n) : True := by\n" + neg_tuple
            self.assertEqual(
                rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + neg_t),
                [],
                f"unexpected fits-bypass for {neg_tuple.strip()}",
            )
        # Sibling non-linear `.of_le` followed on the same line by a linear `.of_le` reports the
        # linear one, not the earlier `region_omega` call.
        mixed_line = (
            "theorem t (hws hfit_diff : Fits w n) : True := by\n"
            "  exact ⟨hws.of_le (by region_omega), hfit_diff.of_le (by omega)⟩\n"
        )
        found_mixed = cta.scan_file("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + mixed_line)
        self.assertEqual([f.rule for f in found_mixed], ["fits-bypass"])
        self.assertIn("`hfit_diff.of_le`", found_mixed[0].message)

        # Body already calling `fits` in tactic position is exempted; `rw [fits]` is NOT a tactic call.
        with_fits = (
            "theorem t (hfit : Fits w n) : Fits w m ∧ Fits w k := by\n"
            "  constructor\n"
            "  · exact hfit.of_le (by omega)\n"
            "  · fits\n"
        )
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + with_fits), [])
        rw_fits_ident = (
            "theorem t (hfit : Fits w n) : Fits w m := by\n"
            "  rw [fits]\n"
            "  exact hfit.of_le (by omega)\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + rw_fits_ident),
            ["fits-bypass"],
        )

        # Closure exemption, `Tactic/` exemption, and exact `changed_ranges` targeting (including
        # untouched earlier call not shadowing a later edited call).
        ex_fits = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            fits=frozenset({"CslibFrontier/Algorithms/WordRAM/A.lean"}),
        )
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + pos_fits, exemptions=ex_fits),
            [],
        )
        self.assertEqual(rules("CslibFrontier/Tactic/Helper.lean", HEADER + pos_fits), [])
        two_calls = HEADER + (
            "theorem t (hfit : Fits w n) : Fits w a ∧ Fits w b := by\n"  # line 8
            "  have h1 := hfit.of_le (by omega)\n"                        # line 9
            "  have hpad : True := trivial\n"                             # line 10
            "  have h2 := hfit.of_le (by omega)\n"                        # line 11
            "  exact ⟨h1, h2⟩\n"                                          # line 12
        )
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", two_calls, [(10, 10)]), [])
        res_late = cta.scan_file("CslibFrontier/Algorithms/WordRAM/A.lean", two_calls, [(11, 11)])
        self.assertEqual([(f.rule, f.line) for f in res_late], [("fits-bypass", 11)])

        # Shared strict tactic-call matcher distinguishes bare `[` between `space` and `fits`.
        self.assertIsNotNone(cta._SP_TACTIC_CALL_RE.search("  [space; rfl]"))
        self.assertIsNone(cta._FITS_TACTIC_CALL_RE.search("  [fits; rfl]"))
        self.assertIsNone(cta._FITS_TACTIC_CALL_RE.search("  simp only [fits]"))
        self.assertIsNotNone(cta._FITS_TACTIC_CALL_RE.search("  by fits"))
        self.assertIsNotNone(cta._FITS_TACTIC_CALL_RE.search("  fits [h]"))

        # `_strip_outer_parens` strips only enclosing outer pairs (not `(a) + (b)` or unclosed)
        # and stays strictly linear on deeply nested inputs.
        self.assertEqual(cta._strip_outer_parens("((by omega))"), "by omega")
        self.assertEqual(cta._strip_outer_parens("(a) + (b)"), "(a) + (b)")
        self.assertEqual(cta._strip_outer_parens("((a) + (b))"), "(a) + (b)")
        self.assertEqual(cta._strip_outer_parens("((by omega)"), "((by omega)")
        self.assertEqual(cta._strip_outer_parens("(" * 500 + "by omega" + ")" * 500), "by omega")

    def test_stride_omega_bypass(self) -> None:
        # Pattern A1: Nat.mul_le_mul* + Nat.succ_mul within 4 lines in same branch.
        p_succ = (
            "theorem t (h : a < b) : a * s + s ≤ b * s := by\n"
            "  have h1 := Nat.mul_le_mul_right s h\n"
            "  rw [Nat.succ_mul] at h1\n"
            "  exact h1\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + p_succ),
            ["stride-omega-bypass"],
        )

        # Pattern A2: `have` with Nat.mul_le_mul* + following `omega` (next line and same-line `; omega`).
        p_have_next = (
            "theorem t (h : a ≤ b) : a * s + 1 ≤ b * s + 1 := by\n"
            "  have h1 := Nat.mul_le_mul_right s h\n"
            "  omega\n"
        )
        p_have_same = (
            "theorem t (h : a ≤ b) : a * s + 1 ≤ b * s + 1 := by\n"
            "  have h1 := Nat.mul_le_mul_right s h; omega\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + p_have_next),
            ["stride-omega-bypass"],
        )
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + p_have_same),
            ["stride-omega-bypass"],
        )

        # Pattern B: variable-divisor div/mod reconstruction paired with div/mod support
        # or forward closing tactic-level `omega`.
        p_divmod = (
            "theorem t (h : r < s) : (a * s + r) / s = a := by\n"
            "  rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt h, Nat.add_zero]\n"
        )
        p_divmod_om = (
            "theorem t (r₁ r₂ k : ℕ) : r₁ = r₂ := by\n"
            "  have h1 := Nat.div_add_mod r₁ (k + 1)\n"
            "  have h2 := Nat.div_add_mod r₂ (k + 1)\n"
            "  omega\n"
        )
        p_divmod_same_om = (
            "theorem t (u C : ℕ) : u = u := by\n"
            "  have h1 := Nat.div_add_mod u C; omega\n"
        )
        p_divmod_prime = (
            "theorem t (u C : ℕ) : u = u := by\n"
            "  have h1 := Nat.div_add_mod' u C\n"
            "  omega\n"
        )
        p_shared_op = (
            "theorem t : True := by\n"
            "  have hmul : s * (v + 1) ≤ s * p := Nat.mul_le_mul_left s (by omega)\n"
            "  have hstep : s * (v + 1) = s * v + s := Nat.mul_succ s v\n"
            "  trivial\n"
        )
        for pos_name, pos_src in (
            ("divmod_sup", p_divmod),
            ("divmod_om", p_divmod_om),
            ("divmod_same_om", p_divmod_same_om),
            ("divmod_prime", p_divmod_prime),
            ("shared_op_a1", p_shared_op),
        ):
            self.assertEqual(
                rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + pos_src),
                ["stride-omega-bypass"],
                pos_name,
            )

        # Negative controls: non-WordRAM path, `nlinarith`/`ring`/`Nat.clog`/`Nat.iterLog`/
        # `Nat.pow_le_pow*`/`ℝ`, bare two-sided `Nat.mul_le_mul`, `^` on mul/have line, `fits` on
        # line, inline/multiline `(by omega)` or following unrelated `have ... := by omega`, sibling
        # branch dedent, 1-line term-mode `Fin` div/mod destructuring, non-arithmetic `simpa`
        # rewrites, inline `(by rw [..., Nat.div_add_mod'])`, body invoking `stride_omega`, closure.
        self.assertEqual(rules("CslibFrontier/Algorithms/Other/A.lean", HEADER + p_succ), [])
        for excl in (
            "nlinarith",
            "ring",
            "Nat.clog 2 n",
            "Nat.iterLog 2 n",
            "Nat.iterClog 2 n",
            "Nat.pow_le_pow_right h1 h2",
            "Nat.pow_lt_pow_right h1 h2",
            "Real.log n",
            "x : ℝ",
        ):
            neg_excl = (
                f"theorem t ({excl if ':' in excl else 'h : True'}) : True := by\n"
                + ("" if ":" in excl else f"  have _ := {excl}\n")
                + "  have h1 := Nat.mul_le_mul_right s h\n"
                + "  rw [Nat.succ_mul] at h1\n"
                + "  trivial\n"
            )
            self.assertEqual(
                rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + neg_excl), [], excl
            )
        neg_twosided = (
            "theorem t (h1 : a ≤ c) (h2 : b ≤ d) : a * b ≤ c * d := by\n"
            "  have h := Nat.mul_le_mul h1 h2\n"
            "  omega\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + neg_twosided), []
        )
        neg_pow = (
            "theorem t (h : a ≤ b) : True := by\n"
            "  have h1 := Nat.mul_le_mul_right (2 ^ k) h\n"
            "  omega\n"
        )
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + neg_pow), [])
        neg_pow_prev = (
            "theorem t (h : a ≤ b) : True := by\n"
            "  have h1 : a * 2 ^ k ≤ b * 2 ^ k :=\n"
            "    Nat.mul_le_mul_right _ h\n"
            "  omega\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + neg_pow_prev), []
        )
        for neg_om_body in (
            "  have h1 := Nat.mul_le_mul_right s (by omega)\n  exact h1\n",
            "  have h1 := Nat.mul_le_mul_right s\n    (by omega)\n  exact h1\n",
            "  have h1 := Nat.mul_le_mul_right s h\n  have h2 : x < y := by omega\n  exact h1\n",
            "  have h1 := Nat.mul_le_mul_right s h\n  suffices h2 : x < y by simp; omega\n  exact h1\n",
            "  have h1 := foo (Nat.mul_le_mul_right s h) (by simp; omega)\n  exact h1\n",
        ):
            neg_inline_om = "theorem t : True := by\n" + neg_om_body
            self.assertEqual(
                rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + neg_inline_om),
                [],
                neg_om_body.strip(),
            )
        nested_stride_om = HEADER + (
            "theorem t (h : a ≤ b) : n ≤ n + 2 := by\n"           # line 8
            "  have hm := Nat.mul_le_mul_right s h\n"             # line 9
            "  have unrelated : n ≤ n + 2 := by omega\n"          # line 10
            "  exact unrelated\n"                                 # line 11
        )
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", nested_stride_om, [(10, 10)]), []
        )

        # Cross-goal pairing (`refine`, unbulleted `constructor`, `exact`) and sibling tuple fields
        # must not pair Patterns A1, A2, or B (changed-line and full-file regressions).
        pack_a2 = HEADER + (
            "theorem relevantFactUnrelatedOmega (a b k n : ℕ) (hab : a ≤ b) (P : Prop)\n"  # 8
            "    (pack : a * k ≤ b * k → n < n + 2 → P) : P := by\n"                      # 9
            "  have hm := Nat.mul_le_mul_right k hab\n"                                    # 10
            "  refine pack hm ?_\n"                                                        # 11
            "  omega\n"                                                                    # 12
        )
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", pack_a2, [(12, 12)]), [])
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", pack_a2), [])

        pack_a1 = HEADER + (
            "theorem relevantFactUnrelatedSuccMul (a b k n : ℕ) (hab : a ≤ b) (P : Prop)\n"  # 8
            "    (pack : a * k ≤ b * k → (n + 1) * 3 = n * 3 + 3 → P) : P := by\n"          # 9
            "  have hm := Nat.mul_le_mul_right k hab\n"                                      # 10
            "  refine pack hm ?_\n"                                                          # 11
            "  exact Nat.succ_mul n 3\n"                                                     # 12
        )
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", pack_a1, [(12, 12)]), [])
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", pack_a1), [])

        indep_a1 = HEADER + (
            "theorem indepHaveA1 (a b k n : ℕ) (hab : a ≤ b) : True := by\n"  # 8
            "  have hm := Nat.mul_le_mul_right k hab\n"                        # 9
            "  have hs := Nat.succ_mul n 3\n"                                  # 10
            "  trivial\n"                                                      # 11
        )
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", indep_a1, [(10, 10)]), [])
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", indep_a1), [])

        tuple_fields_a1 = HEADER + (
            "theorem tupleFields : True := by\n"                                              # 8
            "  refine ⟨h1, ⟨h2,\n"                                                            # 9
            "    (Nat.mul_le_mul_left _ hcap0).trans hcap1,\n"                                # 10
            "    hfit.of_le (by rw [Nat.add_one_mul]; omega)⟩, by omega⟩\n"                   # 11
        )
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", tuple_fields_a1, [(11, 11)]), []
        )
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", tuple_fields_a1), [])

        unbulleted_ctor = HEADER + (
            "theorem ctorCrossGoal (hab : a ≤ b) : a * k ≤ b * k ∧ n < n + 2 := by\n"  # 8
            "  have hm := Nat.mul_le_mul_right k hab\n"                                 # 9
            "  constructor\n"                                                           # 10
            "  exact hm\n"                                                              # 11
            "  omega\n"                                                                 # 12
        )
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", unbulleted_ctor, [(12, 12)]), []
        )
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", unbulleted_ctor), [])

        pack_b = HEADER + (
            "theorem divModCrossRefine (a s n : ℕ) (P : Prop)\n"                  # 8
            "    (pack : s * (a / s) + a % s = a → n < n + 2 → P) : P := by\n"    # 9
            "  have hd := Nat.div_add_mod a s\n"                                  # 10
            "  refine pack hd ?_\n"                                               # 11
            "  omega\n"                                                           # 12
        )
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", pack_b, [(12, 12)]), [])
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", pack_b), [])

        # Pattern B (`divmod`) must not pair with nested `have ... := by omega`, inline
        # `(by omega)`, or backward `omega`.
        divmod_nested_om = HEADER + (
            "theorem t (a s n : ℕ) : True := by\n"        # 8
            "  have hd := Nat.div_add_mod a s\n"          # 9
            "  have unrelated : n < n + 2 := by omega\n"  # 10
            "  trivial\n"                                 # 11
        )
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", divmod_nested_om, [(10, 10)]), []
        )
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", divmod_nested_om), [])

        divmod_backward_om = HEADER + (
            "theorem t (u r C : ℕ) : u = u := by\n"
            "  have hsub : r < C := by omega\n"
            "  have hdiv := Nat.div_add_mod u C\n"
            "  linarith\n"
        )
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", divmod_backward_om), [])

        divmod_inline_om = HEADER + (
            "theorem t (h : a ≤ b) : True := by\n"
            "  have hgt := (Nat.le_div_iff_mul_le hpos).mpr h\n"
            "  exact ⟨by simp; omega⟩\n"
        )
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", divmod_inline_om), [])

        # Tightened `div/mod` sub-branch negatives: 1-line term-mode `Fin` destructuring,
        # non-arithmetic `simpa`/`simp` rewrites (including multiline inside pattern arms),
        # and inline `(by rw [..., Nat.div_add_mod'])` before unrelated outer `omega`.
        for neg_dm_name, neg_dm_body in (
            (
                "term_have_fin_destructure",
                "theorem t (i n : ℕ) (hi : i < n * n) (hn : 0 < n) : True := by\n"
                "  have hu : i / n < n := Nat.div_lt_of_lt_mul hi\n"
                "  have hv : i % n < n := Nat.mod_lt i hn\n"
                "  trivial\n",
            ),
            (
                "let_fin_destructure",
                "theorem t (i n : ℕ) (hi : i < n * n) (hn : 0 < n) : True := by\n"
                "  let u : Fin n := ⟨i / n, Nat.div_lt_of_lt_mul hi⟩\n"
                "  let v : Fin n := ⟨i % n, Nat.mod_lt i hn⟩\n"
                "  trivial\n",
            ),
            (
                "simpa_mul_comm_div_add_mod",
                "theorem t (i H : ℕ) : i = (i / H) * H + i % H := by\n"
                "  simpa only [Nat.mul_comm] using (Nat.div_add_mod i H).symm\n",
            ),
            (
                "multiline_simpa_in_match_arm",
                "theorem t (i j : Fin 3) : True := by\n"
                "  cases v with\n"
                "  | z i j =>\n"
                "    simpa [pack,\n"
                "      Nat.add_mul_div_left, Nat.div_eq_of_lt hi] using ih\n",
            ),
            (
                "inline_by_rw_div_add_mod_prime",
                "theorem t (a b c : ℕ) : a < a + 1 := by\n"
                "  have h := foo\n"
                "    (by rw [h1, Nat.div_add_mod'])\n"
                "  omega\n",
            ),
        ):
            self.assertEqual(
                rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + neg_dm_body),
                [],
                neg_dm_name,
            )

        # Same-line `; omega` must reject depth-0 `have`/`by`/goal-changing tactics before `; omega`.
        same_line_have_by = HEADER + (
            "theorem t (hab : a ≤ b) : True := by\n"
            "  have hm := Nat.mul_le_mul_right k hab; have h2 : n < n + 2 := by simp; omega\n"
            "  trivial\n"
        )
        same_line_refine = HEADER + (
            "theorem t (hab : a ≤ b) : P := by\n"
            "  have hm := Nat.mul_le_mul_right k hab; refine pack hm ?_; omega\n"
        )
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", same_line_have_by), [])
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", same_line_refine), [])
        neg_sibling = (
            "theorem t : True ∧ True := by\n"
            "  constructor\n"
            "  · have h1 := Nat.mul_le_mul_right s h\n"
            "    exact h1\n"
            "  · omega\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + neg_sibling), []
        )
        with_tactic = (
            "theorem t : True := by\n"
            "  have h1 := Nat.mul_le_mul_right s h\n"
            "  rw [Nat.succ_mul] at h1\n"
            "  stride_omega\n"
        )
        self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + with_tactic), [])
        ex_st = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            stride_omega=frozenset({"CslibFrontier/Algorithms/WordRAM/A.lean"}),
        )
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + p_succ, exemptions=ex_st),
            [],
        )

        # Exact `changed_ranges`: touching only partner line catches it; touching unrelated line skips it.
        full_st = HEADER + (
            "theorem t (h : a < b) : a * s + s ≤ b * s := by\n"  # line 8
            "  have h1 := Nat.mul_le_mul_right s h\n"            # line 9
            "  rw [Nat.succ_mul] at h1\n"                        # line 10
            "  exact h1\n"                                       # line 11
        )
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", full_st, [(10, 10)]),
            ["stride-omega-bypass"],
        )
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", full_st, [(11, 11)]),
            [],
        )

    def test_growth_poly_bypass(self) -> None:
        # Positive 1: >= 2 PolyBounded.* combinators.
        pos_two = (
            "theorem t : PolyBounded sz (fun x => sz x + 1) := by\n"
            "  exact PolyBounded.add PolyBounded.self (PolyBounded.const 1)\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/Area/A.lean", HEADER + pos_two),
            ["growth-poly-bypass"],
        )

        # Positive 2: 1 PolyBounded.* chained with a dot combinator in the same branch.
        pos_dot = (
            "theorem t : PolyBounded sz (fun x => sz x * sz x) := by\n"
            "  exact PolyBounded.self.mul PolyBounded.self\n"
        )
        pos_dot_single = (
            "theorem t (h : PolyBounded sz f) : PolyBounded sz (fun x => sz x + f x) := by\n"
            "  exact PolyBounded.self.add h\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/Area/A.lean", HEADER + pos_dot),
            ["growth-poly-bypass"],
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/Area/A.lean", HEADER + pos_dot_single),
            ["growth-poly-bypass"],
        )

        # Bare import without calling `growth_poly` mentions unused import.
        bare_imp = (
            "module\n"
            "public import CslibFrontier.Computability.Machines.Turing.MultiTape."
            "ResourceBounds.Polynomial.Automation\n\n"
            "public section\n"
            + pos_two
        )
        found_imp = cta.scan_file("CslibFrontier/Computability/Area/A.lean", bare_imp)
        self.assertEqual([f.rule for f in found_imp], ["growth-poly-bypass"])
        self.assertIn("never invoked", found_imp[0].message)

        # Negative: single leaf PolyBounded.self, uppercase module paths (Nat.pow / Function.comp),
        # dot combinator across sibling branch, file using `growth_poly`, prefix exemption,
        # closure exemption, unrelated `changed_ranges`.
        for neg_single in (
            "theorem t : PolyBounded sz sz := by\n  exact PolyBounded.self\n",
            "theorem t : PolyBounded sz (fun _ => Nat.pow 2 k) := by\n  exact PolyBounded.const (Nat.pow 2 k)\n",
            "theorem t : PolyBounded sz f := by\n  exact PolyBounded.of_le h (by simp [Function.comp])\n",
        ):
            self.assertEqual(
                rules("CslibFrontier/Computability/Area/A.lean", HEADER + neg_single),
                [],
                neg_single.strip(),
            )
        neg_cross = (
            "theorem t : PolyBounded sz sz ∧ True := by\n"
            "  constructor\n"
            "  · exact PolyBounded.self\n"
            "  · exact h.mul k\n"
        )
        self.assertEqual(rules("CslibFrontier/Computability/Area/A.lean", HEADER + neg_cross), [])
        with_gp = pos_two + "theorem t2 : PolyBounded sz sz := by growth_poly\n"
        self.assertEqual(rules("CslibFrontier/Computability/Area/A.lean", HEADER + with_gp), [])
        self.assertEqual(
            rules(
                "CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds/Polynomial/Foo.lean",
                HEADER + pos_two,
            ),
            [],
        )
        ex_gp = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            growth_poly=frozenset({"CslibFrontier/Computability/Area/A.lean"}),
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/Area/A.lean", HEADER + pos_two, exemptions=ex_gp),
            [],
        )
        full_gp = HEADER + (
            "theorem t (h : PolyBounded sz f) : PolyBounded sz g := by\n"  # line 8
            "  have h1 := PolyBounded.self\n"                              # line 9
            "  have h2 := h1.add h\n"                                      # line 10
            "  exact h2\n"                                                 # line 11
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/Area/A.lean", full_gp, [(10, 10)]),
            ["growth-poly-bypass"],
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/Area/A.lean", full_gp, [(11, 11)]),
            [],
        )

    def test_compute_degree_bypass(self) -> None:
        poly_hdr = HEADER + "open Polynomial\n\n"
        # Positive: combining univariate natDegree_*_le / *_le_of_(degree_)le / C_mul_X_pow_le
        # paired with another degree lemma in the same proof branch.
        for pos_name, pos_cd in (
            (
                "add_and_C_mul",
                "theorem t (p q : R[X]) : (p + C a * q).natDegree ≤ d := by\n"
                "  refine (natDegree_add_le _ _).trans (max_le hp ?_)\n"
                "  exact (natDegree_C_mul_le a q).trans hq\n",
            ),
            (
                "add_le_of_degree_le_and_C_mul_X_pow_le",
                "theorem t (p : R[X]) : (p + C a * X ^ k).natDegree ≤ k := by\n"
                "  exact natDegree_add_le_of_degree_le hp (natDegree_C_mul_X_pow_le k a)\n",
            ),
            (
                "sub_le_of_le",
                "theorem t (a : R) : (C a - C b * X).natDegree ≤ 1 := by\n"
                "  exact natDegree_sub_le_of_le ((natDegree_C _).le.trans zero_le_one)\n"
                "    ((natDegree_C_mul_le _ _).trans natDegree_X_le)\n",
            ),
            (
                "clean_have_inside_sum_theorem",
                "theorem t (p : Fin n → R[X]) : (∑ i, p i).natDegree ≤ d := by\n"
                "  have hlin : (C a * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le\n"
                "  exact sorry\n",
            ),
        ):
            self.assertEqual(
                rules("CslibFrontier/Foundations/Algebra/A.lean", poly_hdr + pos_cd),
                ["compute-degree-bypass"],
                pos_name,
            )

        # Negative: non-Polynomial file, MvPolynomial/MLPoly decl, only 1 lemma (plus natDegree_zero),
        # Finset.sum/Finset.prod/∑/∏, strict `<`, unsupported `comp_le`, cross-`have`, sibling
        # branch separation, body calling `compute_degree` / `compute_degree!`.
        non_poly_decl = (
            "theorem t (p q : CustomExpr) : True := by\n"
            "  exact (natDegree_add_le p q).trans (max_le hp (natDegree_C_mul_le a q))\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Foundations/Algebra/A.lean", HEADER + non_poly_decl), []
        )
        neg_mv = (
            "theorem t (p : MvPolynomial σ R) : True := by\n"
            "  exact (natDegree_add_le _ _).trans (max_le hp natDegree_mul_le)\n"
        )
        self.assertEqual(rules("CslibFrontier/Foundations/Algebra/A.lean", poly_hdr + neg_mv), [])
        neg_zero = (
            "theorem t (p : R[X]) : True := by\n"
            "  have h1 := natDegree_add_le p 0\n"
            "  rw [natDegree_zero] at h1\n"
            "  trivial\n"
        )
        self.assertEqual(rules("CslibFrontier/Foundations/Algebra/A.lean", poly_hdr + neg_zero), [])
        # Finset.sum / Finset.prod, strict `<`, `comp_le`, and cross-`have` are excluded.
        for neg_name, neg_body in (
            (
                "degree_sum_le",
                "theorem t (p : R[X]) : True := by\n"
                "  exact (degree_sum_le s f).trans (Finset.sup_le fun _ _ => degree_C_mul_X_pow_le n a)\n",
            ),
            (
                "natDegree_prod_le",
                "theorem t (p : R[X]) : True := by\n"
                "  refine (natDegree_prod_le s f).trans ?_\n"
                "  exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le a)\n",
            ),
            (
                "finset_sum_in_sig",
                "theorem t (s : Finset ℕ) (f : ℕ → R[X]) : (∑ i ∈ s, C (c i) * f i).natDegree ≤ d := by\n"
                "  exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)\n",
            ),
            (
                "strict_lt_trans_lt",
                "theorem t (p q : R[X]) : (p + X ^ n).degree < q.degree := by\n"
                "  exact (degree_add_le _ _).trans_lt (max_lt hp ((degree_X_pow_le n).trans_lt hq))\n",
            ),
            (
                "strict_lt_of_le_of_lt",
                "theorem t (p : R[X]) : (p - 1).degree < q.degree := by\n"
                "  refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt hp ?_)\n"
                "  exact lt_of_le_of_lt degree_one_le hq\n",
            ),
            (
                "unsupported_comp_le",
                "theorem t (p q : R[X]) : (p.comp q).natDegree ≤ d := by\n"
                "  refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)\n"
                "  exact natDegree_X_le\n",
            ),
            (
                "cross_have_separation",
                "theorem t (p q : R[X]) : True := by\n"
                "  rw [natDegree_mul hq hx, natDegree_X_sub_C] at hmul\n"
                "  have hsub : (p - C c).natDegree ≤ d := (natDegree_sub_le p _).trans (by simp [hp])\n"
                "  omega\n",
            ),
        ):
            self.assertEqual(
                rules("CslibFrontier/Foundations/Algebra/A.lean", poly_hdr + neg_body),
                [],
                neg_name,
            )
        neg_branch = (
            "theorem t (p q : R[X]) : True ∧ True := by\n"
            "  constructor\n"
            "  · exact natDegree_add_le p q\n"
            "  · exact natDegree_C_le a\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Foundations/Algebra/A.lean", poly_hdr + neg_branch), []
        )
        for call in ("compute_degree", "compute_degree!"):
            with_cd = (
                "theorem t (p q : R[X]) : (p + C a * q).natDegree ≤ d := by\n"
                "  refine (natDegree_add_le _ _).trans (max_le hp ?_)\n"
                "  have := natDegree_C_mul_le a q\n"
                f"  {call}\n"
            )
            self.assertEqual(
                rules("CslibFrontier/Foundations/Algebra/A.lean", poly_hdr + with_cd), [], call
            )

        # Exact `changed_ranges`.
        full_cd = poly_hdr + (
            "theorem t (p q : R[X]) : (p + C a * q).natDegree ≤ d := by\n"  # line 10
            "  refine (natDegree_add_le p _).trans (max_le hp ?_)\n"          # line 11
            "  exact (natDegree_C_mul_le a q).trans hq\n"                     # line 12
            "  -- trailing line\n"                                            # line 13
        )
        self.assertEqual(
            rules("CslibFrontier/Foundations/Algebra/A.lean", full_cd, [(12, 12)]),
            ["compute-degree-bypass"],
        )
        self.assertEqual(
            rules("CslibFrontier/Foundations/Algebra/A.lean", full_cd, [(13, 13)]),
            [],
        )

    def test_valid_prog_bypass(self) -> None:
        # Positive 1: >= 2 non-pure memoryCost_* in simp only / rw (suggests `prog_cost`).
        pos_pc = (
            "theorem t : memoryCost p s ≤ 5 := by\n"
            "  simp only [memoryCost_bind', memoryCost_read, memoryCost_pure]\n"
            "  omega\n"
        )
        f_pc = cta.scan_file("CslibFrontier/DataStructure/A.lean", HEADER + pos_pc)
        self.assertEqual([f.rule for f in f_pc], ["valid-prog-bypass"])
        self.assertIn("`prog_cost`", f_pc[0].message)

        # Positive 2: 1 non-pure + memoryCost_pure immediately before omega.
        pos_pc_om = (
            "theorem t : memoryCost p s ≤ 2 := by\n"
            "  simp only [memoryCost_bind', memoryCost_pure]\n"
            "  omega\n"
        )
        self.assertEqual(
            rules("CslibFrontier/DataStructure/A.lean", HEADER + pos_pc_om),
            ["valid-prog-bypass"],
        )

        # Positive 3: >= 3 ValidProg.* combinators (suggests `valid_prog`).
        pos_vp = (
            "theorem t : ValidProg w F s p := by\n"
            "  refine ValidProg.bind (ValidProg.read h) fun _ =>\n"
            "    ValidProg.bind (ValidProg.write h1 h2) fun _ => ValidProg.pure\n"
        )
        f_vp = cta.scan_file("CslibFrontier/DataStructure/A.lean", HEADER + pos_vp)
        self.assertEqual([f.rule for f in f_vp], ["valid-prog-bypass"])
        self.assertIn("`valid_prog`", f_vp[0].message)

        # Bare import without calling `valid_prog`/`prog_cost` mentions unused import.
        bare_imp = (
            "module\nimport CslibFrontier.Tactic.ValidProg\n\npublic section\n" + pos_vp
        )
        f_imp = cta.scan_file("CslibFrontier/DataStructure/A.lean", bare_imp)
        self.assertEqual([f.rule for f in f_imp], ["valid-prog-bypass"])
        self.assertIn("never invoked", f_imp[0].message)

        # Negative: 1 non-pure + memoryCost_pure WITHOUT omega, `at <hyp>` rewrites (unsupported by
        # `prog_cost`), < 3 ValidProg.*, file invoking `valid_prog`/`prog_cost`, closure exemption,
        # unrelated `changed_ranges`.
        for neg_pc in (
            "theorem t : memoryCost p s = memoryCost q s' := by\n"
            "  simp only [memoryCost_bind', memoryCost_pure]\n"
            "  exact h\n",
            "theorem t : True := by\n"
            "  rw [memoryCost_bind', memoryCost_read, memoryCost_pure] at hbound\n"
            "  trivial\n",
            "theorem t : True := by\n"
            "  simp only [memoryCost_bind', memoryCost_pure] at h\n"
            "  omega\n",
        ):
            self.assertEqual(
                rules("CslibFrontier/DataStructure/A.lean", HEADER + neg_pc), [], neg_pc.strip()
            )
        neg_two_vp = (
            "theorem t : ValidProg w F s p := by\n"
            "  exact ValidProg.bind (ValidProg.read h) fun _ => hrest\n"
        )
        self.assertEqual(rules("CslibFrontier/DataStructure/A.lean", HEADER + neg_two_vp), [])
        for call in ("valid_prog", "prog_cost"):
            with_call = pos_vp + f"theorem t2 : True := by {call}\n"
            self.assertEqual(
                rules("CslibFrontier/DataStructure/A.lean", HEADER + with_call), [], call
            )
        ex_vp = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            valid_prog=frozenset({"CslibFrontier/DataStructure/A.lean"}),
        )
        self.assertEqual(
            rules("CslibFrontier/DataStructure/A.lean", HEADER + pos_pc, exemptions=ex_vp),
            [],
        )
        full_vp = HEADER + (
            "theorem t : memoryCost p s ≤ 2 := by\n"              # line 8
            "  simp only [memoryCost_bind', memoryCost_pure]\n"   # line 9
            "  omega\n"                                           # line 10
        )
        self.assertEqual(
            rules("CslibFrontier/DataStructure/A.lean", full_vp, [(10, 10)]),
            ["valid-prog-bypass"],
        )
        self.assertEqual(
            rules("CslibFrontier/DataStructure/A.lean", full_vp, [(8, 8)]),
            [],
        )
        # Nested `have ... := by simp only [...]` must not pair with an unrelated outer `omega`.
        nested_pc_scope = HEADER + (
            "theorem nestedProgCostScopeProbe (n : ℕ) : n < n + 2 := by\n"               # line 8
            "  have h : Realization.memoryCost (pure () >>= fun _ => pure ()) s = 0 := "
            "by simp only [Realization.memoryCost_bind, Realization.memoryCost_pure, "
            "Nat.zero_add]\n"                                                            # line 9
            "  omega\n"                                                                  # line 10
        )
        self.assertEqual(
            rules("CslibFrontier/DataStructure/A.lean", nested_pc_scope), []
        )
        self.assertEqual(
            rules("CslibFrontier/DataStructure/A.lean", nested_pc_scope, [(10, 10)]), []
        )

    def test_circuit_bound_bypass(self) -> None:
        # Positive 1: >= 2 circuit depth/size bound lemmas (with >= 1 qualified).
        pos_two = (
            "theorem t : c.depth ≤ d := by\n"
            "  refine (Circuit.depth_comp_le _ _).trans ?_\n"
            "  exact Nat.add_le_add (Circuit.depth_append_le _ _) h\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/Circuit/A.lean", HEADER + pos_two),
            ["circuit-bound-bypass"],
        )

        # Positive 2: 1 qualified Circuit/Formula/Unbounded *_le paired with max_le / wiring /
        # oneGate, plus `depthWith_*` variants.
        for pos_name, pos_cb in (
            (
                "append_and_max_le",
                "theorem t : c.depth ≤ d := by\n"
                "  refine (Circuit.depth_append_le _ _).trans ?_\n"
                "  exact max_le h1 h2\n",
            ),
            (
                "comp_and_depth_oneGate",
                "theorem t : c.depth ≤ d + 1 := by\n"
                "  exact (Circuit.depth_comp_le _ _).trans (by rw [Circuit.depth_oneGate]; omega)\n",
            ),
            (
                "depthWith_comp_and_pi",
                "theorem t : c.depthWith w ≤ d := by\n"
                "  refine (Circuit.depthWith_comp_le w _ _).trans ?_\n"
                "  have hpi := Circuit.depthWith_pi_le w f hf\n"
                "  omega\n",
            ),
            (
                "depthWith_comp_and_oneGate",
                "theorem t : c.depthWith w ≤ d := by\n"
                "  refine (Circuit.depthWith_comp_le w _ _).trans ?_\n"
                "  simp only [Circuit.depthWith_oneGate]; omega\n",
            ),
        ):
            self.assertEqual(
                rules("CslibFrontier/Computability/Circuit/A.lean", HEADER + pos_cb),
                ["circuit-bound-bypass"],
                pos_name,
            )

        # Negative: equality signature (no `≤`), unqualified custom lemmas only, non-`@[circuit_bound]`
        # `Circuit.depth_simulate_le`, single `Formula.depth_toCircuit_le` (no self-pairing),
        # sibling branch separation, body invoking `circuit_bound`, closure exemption, unrelated
        # `changed_ranges`.
        neg_eq = (
            "theorem t : c.depth = d := by\n"
            "  have h1 := Circuit.depth_comp_le a b\n"
            "  have h2 := Circuit.depth_append_le a b\n"
            "  omega\n"
        )
        self.assertEqual(rules("CslibFrontier/Computability/Circuit/A.lean", HEADER + neg_eq), [])
        neg_unqual = (
            "theorem t : c.depth ≤ d := by\n"
            "  have h1 := depth_fooCircuit_le a\n"
            "  have h2 := depth_barCircuit_le b\n"
            "  omega\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/Circuit/A.lean", HEADER + neg_unqual), []
        )
        neg_simulate = (
            "theorem t : c.depth ≤ d := by\n"
            "  refine (Circuit.depth_simulate_le _ _ _).trans ?_\n"
            "  exact Nat.add_le_add (Circuit.depth_simulate_le _ _ _) h\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/Circuit/A.lean", HEADER + neg_simulate), []
        )
        neg_self_pair = (
            "theorem t : f.toCircuit.depth ≤ d := by\n"
            "  exact (Formula.depth_toCircuit_le f).trans h\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/Circuit/A.lean", HEADER + neg_self_pair), []
        )
        neg_branch = (
            "theorem t : c.depth ≤ d ∧ c'.depth ≤ d := by\n"
            "  constructor\n"
            "  · exact Circuit.depth_comp_le a b\n"
            "  · exact max_le h1 h2\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/Circuit/A.lean", HEADER + neg_branch), []
        )
        with_cb = pos_two + "  circuit_bound\n"
        self.assertEqual(rules("CslibFrontier/Computability/Circuit/A.lean", HEADER + with_cb), [])
        ex_cb = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            circuit_bound=frozenset({"CslibFrontier/Computability/Circuit/A.lean"}),
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/Circuit/A.lean", HEADER + pos_two, exemptions=ex_cb),
            [],
        )
        full_cb = HEADER + (
            "theorem t : c.depth ≤ d := by\n"                # line 8
            "  have hpad : True := trivial\n"                # line 9
            "  refine (Circuit.depth_append_le _ _).trans ?_\n"  # line 10
            "  exact max_le h1 h2\n"                         # line 11
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/Circuit/A.lean", full_cb, [(11, 11)]),
            ["circuit-bound-bypass"],
        )
        self.assertEqual(
            rules("CslibFrontier/Computability/Circuit/A.lean", full_cb, [(9, 9)]),
            [],
        )

    def test_fin_index_bypass(self) -> None:
        # Positive: simp only / rw with >= 2 fin_index_simps (incl. core) immediately before omega.
        pos_fi = (
            "theorem t (i j : Fin n) : Fin.castAdd m i ≠ Fin.natAdd n j := by\n"
            "  simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]\n"
            "  omega\n"
        )
        pos_fi_rw = (
            "theorem t (i : Fin n) : Fin.castAdd m i < Fin.natAdd n j := by\n"
            "  rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + pos_fi), ["fin-index-bypass"])
        self.assertEqual(
            rules("CslibFrontier/Area/A.lean", HEADER + pos_fi_rw), ["fin-index-bypass"]
        )

        # Bare import without calling `fin_index` mentions unused import.
        bare_imp = (
            "module\nimport CslibFrontier.Tactic.FinIndex\n\npublic section\n" + pos_fi
        )
        f_imp = cta.scan_file("CslibFrontier/Area/A.lean", bare_imp)
        self.assertEqual([f.rule for f in f_imp], ["fin-index-bypass"])
        self.assertIn("never invoked", f_imp[0].message)

        # Negative: no core Fin lemma (only val_zero/val_one), excluded Finset/reduceCtorEq/val_neg',
        # not followed by omega, file invoking `fin_index`, closure exemption, unrelated ranges.
        neg_nocore = (
            "theorem t : True := by\n"
            "  simp only [Fin.val_zero, Fin.val_one]\n"
            "  omega\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + neg_nocore), [])
        # Bare `simp [Fin.val_*]; omega` also triggers; `Formula.realize_` and `-Fin.val_*` erase
        # are excluded; invoking `fin_index` in another theorem still flags `t` ("in this
        # declaration"), while invoking `fin_index` inside `t` suppresses.
        for bare_fi in (
            "theorem t (i : Fin n) : True := by\n  simp [Fin.val_natAdd, Fin.val_castAdd]; omega\n",
            "theorem t (i : Fin n) : True := by\n  simp [Fin.val_succ]; omega\n",
        ):
            with self.subTest(bare_fi=bare_fi.splitlines()[1]):
                self.assertEqual(
                    rules("CslibFrontier/Area/A.lean", HEADER + bare_fi), ["fin-index-bypass"]
                )
        for excl in (
            "Finset.mem_univ",
            "reduceCtorEq",
            "Fin.val_neg'",
            "List.length_cons",
            "Formula.realize_inf",
        ):
            neg_excl = (
                "theorem t : True := by\n"
                f"  simp only [Fin.ext_iff, Fin.val_castAdd, {excl}]\n"
                "  omega\n"
            )
            self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + neg_excl), [], excl)
        for label, neg_bare in (
            (
                "erase_eq_zero",
                "theorem t : True := by\n  simp [-Fin.val_eq_zero_iff, Fin.ext_iff]\n  omega\n",
            ),
            (
                "erase_val_natAdd",
                "theorem t : True := by\n  simp [-Fin.val_natAdd, Fin.val_castAdd]; omega\n",
            ),
            (
                "simp_only_erase_val_natAdd",
                "theorem t : True := by\n  simp only [-Fin.val_natAdd, Fin.val_castAdd]; omega\n",
            ),
            (
                "bare_simp_mixed_domain",
                "theorem t : True := by\n  simp [myCustomDef, Fin.ext_iff, Fin.val_natAdd]; omega\n",
            ),
        ):
            with self.subTest(label=label):
                self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + neg_bare), [])
        neg_no_om = (
            "theorem t : True := by\n"
            "  simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]\n"
            "  exact h\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + neg_no_om), [])
        with_fi_other = pos_fi + "theorem t2 : i = i := by fin_index\n"
        hits_fi_other = cta.scan_file("CslibFrontier/Area/A.lean", HEADER + with_fi_other)
        self.assertEqual([h.rule for h in hits_fi_other], ["fin-index-bypass"])
        self.assertIn("in this declaration", hits_fi_other[0].message)
        with_fi_self = (
            "theorem t (i j : Fin n) : True := by\n"
            "  have _ : i = i := by fin_index\n"
            "  simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]\n"
            "  omega\n"
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", HEADER + with_fi_self), [])
        ex_fi = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            fin_index=frozenset({"CslibFrontier/Area/A.lean"}),
        )
        self.assertEqual(
            rules("CslibFrontier/Area/A.lean", HEADER + pos_fi, exemptions=ex_fi), []
        )
        full_fi = HEADER + (
            "theorem t (i j : Fin n) : True := by\n"                           # line 8
            "  simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]\n"     # line 9
            "  omega\n"                                                        # line 10
        )
        self.assertEqual(
            rules("CslibFrontier/Area/A.lean", full_fi, [(10, 10)]), ["fin-index-bypass"]
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", full_fi, [(8, 8)]), [])
        # Nested `have ... := by simp only [...]` must not pair with an unrelated outer `omega`.
        nested_fin_scope = HEADER + (
            "theorem nestedFinScopeProbe (n : ℕ) (i : Fin 1) : n < n + 2 := by\n"        # line 8
            "  have h : ((i.castLE (show 1 ≤ 2 from by decide)).succ : Fin 3).val = "
            "i.val + 1 := by simp only [Fin.val_castLE, Fin.val_succ]\n"                 # line 9
            "  omega\n"                                                                  # line 10
        )
        self.assertEqual(rules("CslibFrontier/Area/A.lean", nested_fin_scope), [])
        self.assertEqual(rules("CslibFrontier/Area/A.lean", nested_fin_scope, [(10, 10)]), [])

    def test_ennreal_to_nnreal_bypass(self) -> None:
        # Case A: >= 3 distinct `toNNReal_*` push-throughs, or >= 2 including a side-condition lemma.
        push3 = (
            "theorem t : True := by\n"
            "  simp only [ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]\n"
            "  trivial\n"
        )
        push2_side = (
            "theorem t : True := by\n"
            "  rw [← ENNReal.toNNReal_add ha hb, ENNReal.toNNReal_one]\n"
            "  trivial\n"
        )
        # Case B: `≤`/`=` bridge paired within 8 lines with push-through or compound `ne_top`.
        bridge_push = (
            "theorem t : True := by\n"
            "  have h := ENNReal.toNNReal_mono hf hsum\n"
            "  rwa [ENNReal.toNNReal_add hg hE, ENNReal.toNNReal_mul] at h\n"
        )
        bridge_netop = (
            "theorem t : True := by\n"
            "  refine ENNReal.toNNReal_mono (ENNReal.mul_ne_top ha hb) h\n"
        )
        for label, src in (
            ("push3", push3),
            ("push2_side", push2_side),
            ("bridge_push", bridge_push),
            ("bridge_netop", bridge_netop),
        ):
            with self.subTest(label=label):
                self.assertEqual(
                    rules("CslibFrontier/Crypto/A.lean", HEADER + src),
                    ["ennreal-to-nnreal-bypass"],
                )

        # Negative controls: 2 trivial push-throughs without side-condition, strict `<` bridge
        # (`toNNReal_lt_toNNReal`), already invoking `ennreal_to_nnreal`, closure/Tactic/ranges.
        for clean in (
            "theorem t : True := by\n  rw [ENNReal.toNNReal_zero, ENNReal.toNNReal_one]\n",
            "theorem t : True := by\n  have h := ENNReal.toNNReal_lt_toNNReal ha hb\n  rw [ENNReal.toNNReal_add ha hb]\n",
            "theorem t : True := by\n  rw [ENNReal.toNNReal_add ha hb, ENNReal.toNNReal_one]\n  ennreal_to_nnreal\n",
        ):
            with self.subTest(clean=clean.splitlines()[1]):
                self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + clean), [])

        ex_nn = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            ennreal_to_nnreal=frozenset({"CslibFrontier/Crypto/A.lean"}),
        )
        self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + push3, exemptions=ex_nn), [])
        self.assertEqual(rules("CslibFrontier/Tactic/Other.lean", HEADER + push3), [])
        self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + push3, [(1, 1)]), [])

    def test_total_degree_bypass(self) -> None:
        mv_hdr = HEADER + "open MvPolynomial\n"
        pos_sum_mon = (
            "theorem t (p : MvPolynomial σ K) : p.totalDegree ≤ d := by\n"
            "  refine totalDegree_finsetSum_le fun a _ => ?_\n"
            "  exact (totalDegree_monomial_le a _).trans ha\n"
        )
        pos_qual = (
            "theorem t (p q : MvPolynomial σ K) : (p + C c * q).totalDegree ≤ d := by\n"
            "  exact (MvPolynomial.totalDegree_add _ _).trans (max_le hp\n"
            "    ((MvPolynomial.totalDegree_C_mul_le _ _).trans hq))\n"
        )
        for label, src in (("pos_sum_mon", pos_sum_mon), ("pos_qual", pos_qual)):
            with self.subTest(label=label):
                self.assertEqual(
                    rules("CslibFrontier/Foundations/A.lean", mv_hdr + src),
                    ["total-degree-bypass"],
                )

        # Negative controls: non-`MvPolynomial.` dotted receiver (`r.totalDegree_mul_le`),
        # strict `<` target, only one distinct lemma repeated, already invoking `total_degree`,
        # non-`MvPolynomial` file, closure/Tactic/ranges.
        for label, src in (
            (
                "dotted_receiver",
                mv_hdr
                + "theorem t : r.deg ≤ d := by\n"
                + "  exact (r.totalDegree_add_le hp hq).trans (r.totalDegree_mul_le _ _)\n",
            ),
            (
                "strict_lt",
                mv_hdr
                + "theorem t (p q : MvPolynomial σ K) : (p + q).totalDegree < d := by\n"
                + "  exact (totalDegree_add _ _).trans_lt (max_lt ((totalDegree_mul _ _).trans_lt h1) h2)\n",
            ),
            (
                "single_distinct_lemma",
                mv_hdr
                + "theorem t (p q r : MvPolynomial σ K) : (p + q + r).totalDegree ≤ d := by\n"
                + "  exact (totalDegree_add _ _).trans (max_le (totalDegree_add _ _) hr)\n",
            ),
            (
                "uses_tactic",
                mv_hdr
                + "theorem t (p : MvPolynomial σ K) : p.totalDegree ≤ d := by\n"
                + "  have _ := totalDegree_finsetSum_le fun _ _ => totalDegree_monomial_le _ _\n"
                + "  total_degree\n",
            ),
            (
                "non_mvpoly_file",
                HEADER
                + "theorem t : a ≤ d := by\n"
                + "  exact (totalDegree_add _ _).trans (totalDegree_mul _ _)\n",
            ),
        ):
            with self.subTest(label=label):
                self.assertEqual(rules("CslibFrontier/Foundations/A.lean", src), [])

        ex_td = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            total_degree=frozenset({"CslibFrontier/Foundations/A.lean"}),
        )
        self.assertEqual(
            rules("CslibFrontier/Foundations/A.lean", mv_hdr + pos_sum_mon, exemptions=ex_td), []
        )
        self.assertEqual(rules("CslibFrontier/Tactic/Other.lean", mv_hdr + pos_sum_mon), [])
        self.assertEqual(
            rules("CslibFrontier/Foundations/A.lean", mv_hdr + pos_sum_mon, [(1, 1)]), []
        )

    def test_uniform_relabel_bypass(self) -> None:
        # Case A (`relabel_uniform`): `uniformOfFintype_*` paired with `PMF`/equiv/congr plumbing.
        relabel_bind_map = (
            "theorem t : True := by\n"
            "  rw [← PMF.uniformOfFintype_map_equiv e, PMF.bind_map]\n"
            "  rfl\n"
        )
        relabel_map_comp = (
            "theorem t : True := by\n"
            "  conv_lhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.subLeft m), PMF.map_comp]\n"
            "  congr 1; funext r\n"
            "  rfl\n"
        )
        relabel_exact_prod = (
            "theorem t : True := by\n"
            "  rw [PMF.uniformOfFintype_prod]\n"
            "  exact (PMF.uniformOfFintype_map_equiv (Fin.appendEquiv n m)).symm\n"
        )
        relabel_exact_congr_arg = (
            "theorem t : True := by\n"
            "  exact congrArg _ (funext fun τ => PMF.uniformOfFintype_bind_equiv e fun ρ => f τ ρ)\n"
        )
        relabel_exact_prev_congr_arg = (
            "theorem t : True := by\n"
            "  refine congrArg _ (funext fun guess => ?_)\n"
            "  exact PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hbij)\n"
        )
        # Case B (`drop_uniform`): reverse `← PMF.bind_const` with `conv`/`congr 1`, or
        # `(congrArg ... (funext ...)).trans (PMF.bind_const _ _)`.
        drop_conv = (
            "theorem t : True := by\n"
            "  conv_rhs => rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod q)) (PMF.pure false)]\n"
            "  congr 1; funext x\n"
            "  rfl\n"
        )
        drop_trans = (
            "theorem t : True := by\n"
            "  refine (congrArg (PMF.bind _) (funext fun r => ?_)).trans (PMF.bind_const _ _)\n"
            "  rfl\n"
        )
        for label, src, expected_tok in (
            ("relabel_bind_map", relabel_bind_map, "`relabel_uniform`"),
            ("relabel_map_comp", relabel_map_comp, "`relabel_uniform`"),
            ("relabel_exact_prod", relabel_exact_prod, "`relabel_uniform`"),
            ("relabel_exact_congr_arg", relabel_exact_congr_arg, "`relabel_uniform`"),
            ("relabel_exact_prev_congr_arg", relabel_exact_prev_congr_arg, "`relabel_uniform`"),
            ("drop_conv", drop_conv, "`drop_uniform`"),
            ("drop_trans", drop_trans, "`drop_uniform`"),
        ):
            with self.subTest(label=label):
                hits = cta.scan_file("CslibFrontier/Crypto/A.lean", HEADER + src)
                self.assertEqual([h.rule for h in hits], ["uniform-relabel-bypass"])
                self.assertIn(expected_tok, hits[0].message)

        # Negative controls: 1-line `exact uniformOfFintype_map_equiv e`, `at hyp` rewrite (both on
        # the trigger and on plumbing lines), standalone `exact` after unrelated `PMF.map_comp` or
        # outer `congr 1 with`, non-bijective projection/surjection
        # (`uniformOfFintype_prod_map_snd`/`map_addHom`), bare `show ... from funext ...,
        # PMF.bind_const`, already invoking tactic, exemptions.
        for label, clean in (
            ("one_line_equiv", "theorem t : True := by\n  exact PMF.uniformOfFintype_map_equiv e\n"),
            (
                "at_hyp_only",
                "theorem t : True := by\n"
                "  rw [← PMF.uniformOfFintype_map_equiv e] at law\n"
                "  simp only [PMF.bind_map] at law\n",
            ),
            (
                "at_hyp_plumb_with_exact",
                "theorem t : True := by\n"
                "  rw [PMF.map_comp] at hm\n"
                "  exact hm.trans (PMF.uniformOfFintype_map_equiv e1)\n",
            ),
            (
                "at_hyp_plumb_with_rw",
                "theorem t : True := by\n"
                "  rw [PMF.map_comp] at hm\n"
                "  rw [← PMF.uniformOfFintype_map_equiv e1]\n",
            ),
            (
                "exact_after_outer_congr_with",
                "theorem t : True := by\n"
                "  pmf_hoist (occ := 2) (PMF.uniformOfFintype (Fin n → ZMod q))\n"
                "  congr 1 with x : 1\n"
                "  exact Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addRight x) f\n",
            ),
            (
                "exact_after_map_comp",
                "theorem t : True := by\n"
                "  rw [← PMF.map_comp, uniformList_ofList]\n"
                "  exact PMF.uniformOfFintype_map_equiv blocksEquiv\n",
            ),
            (
                "exact_after_distant_prodCongr_and_have",
                "theorem t : True := by\n"
                "  let E := Equiv.prodCongr e1 e2\n"
                "  have h : f = E ∘ g := by\n"
                "    funext x\n"
                "    rfl\n"
                "  rw [h, ← PMF.map_comp, uniformList_map_listRow_equiv]\n"
                "  exact PMF.uniformOfFintype_map_equiv E\n",
            ),
            (
                "nonbij_prod_snd",
                "theorem t : True := by\n"
                "  rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv, PMF.uniformOfFintype_prod_map_snd]\n",
            ),
            (
                "nonbij_addHom",
                "theorem t : True := by\n"
                "  rw [← PMF.map_comp, uniformOfFintype_map_addHom h surj, PMF.uniformOfFintype_map_equiv]\n",
            ),
            (
                "bare_show_funext_bind_const",
                "theorem t : True := by\n"
                "  rw [show f = fun _ => g from funext fun _ => rfl, PMF.bind_const]\n",
            ),
            (
                "uses_relabel_uniform",
                "theorem t : True := by\n"
                "  have _ := PMF.uniformOfFintype_map_equiv e\n"
                "  rw [PMF.bind_map]\n"
                "  relabel_uniform e\n",
            ),
            (
                "uses_drop_uniform",
                "theorem t : True := by\n"
                "  conv_rhs => rw [← PMF.bind_const p q]\n"
                "  drop_uniform with x\n",
            ),
        ):
            with self.subTest(label=label):
                self.assertEqual(rules("CslibFrontier/Crypto/A.lean", HEADER + clean), [])

        ex_ur = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            uniform_relabel=frozenset({"CslibFrontier/Crypto/A.lean"}),
        )
        self.assertEqual(
            rules("CslibFrontier/Crypto/A.lean", HEADER + relabel_bind_map, exemptions=ex_ur), []
        )
        self.assertEqual(rules("CslibFrontier/Tactic/Other.lean", HEADER + relabel_bind_map), [])
        self.assertEqual(
            rules("CslibFrontier/Crypto/A.lean", HEADER + relabel_bind_map, [(1, 1)]), []
        )

    def test_wram_framed_bypass(self) -> None:
        # Case A (`framed_triple`): >= 3 `FramedTriple` steps with >= 2 non-`pure`.
        pos_ft = (
            "theorem t : True := by\n"
            "  refine Memory.FramedTriple.read_bind (by omega) ?_\n"
            "  refine Memory.FramedTriple.write_bind_of_mem (by omega) hf hmem ?_\n"
            "  exact Memory.FramedTriple.pure trivial\n"
        )
        # Case B (`wram_call`): >= 2 `WP.*`/`rename_post` calls with >= 1 contract consumer.
        pos_call = (
            "theorem t : True := by\n"
            "  refine WP.seq (WP.of_execWithin h1 ?_)\n"
            "  exact WP.of_spec h2 ?_\n"
        )
        # Case C (`wram_fold`): list induction `| nil`/`| cons` + `loop_iter`/`loop_exit`.
        pos_fold = (
            "theorem t (xs : List ℕ) : True := by\n"
            "  induction xs generalizing x with\n"
            "  | nil => exact ⟨x, ExecWithin.loop_exit hstop, rfl⟩\n"
            "  | cons a ts ih => exact ExecWithin.loop_iter hgo (ih _)\n"
        )
        for label, src, expected_tok in (
            ("pos_ft", pos_ft, "`framed_triple`"),
            ("pos_call", pos_call, "`wram_call`"),
            ("pos_fold", pos_fold, "`wram_fold`"),
        ):
            with self.subTest(label=label):
                hits = cta.scan_file("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + src)
                self.assertEqual([h.rule for h in hits], ["wram-framed-bypass"])
                self.assertIn(expected_tok, hits[0].message)

        # Negative controls: 3× `FramedTriple.pure` (no >= 2 non-pure), `WP.seq` only (no contract
        # consumer), `PointerMachine` / `Program.ExecWithin`, `WordRAM/Signed/`, non-WordRAM path,
        # `WP.loop_list`, already invoking tactic, closure/Tactic/ranges.
        for label, path, clean in (
            (
                "all_pure_ft",
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                "theorem t : True := by\n"
                "  have _ := FramedTriple.pure h1\n"
                "  have _ := FramedTriple.pure h2\n"
                "  exact FramedTriple.pure h3\n",
            ),
            (
                "wp_seq_only",
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                "theorem t : True := by\n  refine WP.seq (WP.seq h1)\n",
            ),
            (
                "pointer_machine",
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                "theorem t (h : Program.ExecWithin w p x y t) : True := by\n"
                "  refine WP.of_spec h1 (WP.of_spec h2 ?_)\n",
            ),
            (
                "signed_dir",
                "CslibFrontier/Computability/WordRAM/Signed/Add.lean",
                pos_call,
            ),
            (
                "non_wram_path",
                "CslibFrontier/Algorithms/Graph/A.lean",
                pos_ft,
            ),
            (
                "uses_framed_triple",
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                pos_ft + "  framed_triple\n",
            ),
            (
                "uses_wram_call",
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                pos_call + "  wram_call h3\n",
            ),
            (
                "uses_wram_fold",
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                pos_fold + "  wram_fold\n",
            ),
            (
                "uses_wp_loop_list",
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                pos_fold + "  exact WP.loop_list\n",
            ),
        ):
            with self.subTest(label=label):
                self.assertEqual(rules(path, HEADER + clean), [])

        ex_wf = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            wram_framed_triple=frozenset({"CslibFrontier/Algorithms/WordRAM/A.lean"}),
            wram_call=frozenset({"CslibFrontier/Algorithms/WordRAM/A.lean"}),
            wram_fold=frozenset({"CslibFrontier/Algorithms/WordRAM/A.lean"}),
        )
        for src in (pos_ft, pos_call, pos_fold):
            self.assertEqual(
                rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + src, exemptions=ex_wf), []
            )
            self.assertEqual(rules("CslibFrontier/Tactic/WordRAM/Other.lean", HEADER + src), [])
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + pos_ft, [(1, 1)]), []
        )

    def test_framed_triple_unpack_bypass(self) -> None:
        # Unpack + repack (`mp` + `mpr`), multiline parenthesized `(...).mp`/`.mpr`, unpack-only
        # inside `Safe ∧ FramedTriple`, `rw [framedTriple_iff*] at h`, and postcondition `↔`.
        unpack_repack = (
            "theorem t (h₁ : Memory.FramedTriple w s p₁ c₁ S₁ P) :\n"
            "    Memory.FramedTriple w s (p₁ >>= p₂) (c₁ + c₂) S Q := by\n"
            "  obtain ⟨hv, hc, hm, hp⟩ := framedTriple_iff_realization.mp h₁\n"
            "  exact framedTriple_iff_realization.mpr ⟨hv, hc, hm, hp⟩\n"
        )
        paren_multiline = (
            "theorem t (h₁ : Memory.FramedTriple w s p c S P) :\n"
            "    Memory.FramedTriple w s p c S Q := by\n"
            "  obtain ⟨hv, hc, hm, hp⟩ := (framedTriple_iff_realization\n"
            "    (S := S)).mp h₁\n"
            "  exact ((framedTriple_iff_realization\n"
            "    (S := S) (Q := Q)).mpr ⟨hv, hc, hm, hp⟩)\n"
        )
        unpack_only = (
            "theorem t (h₁ : Memory.FramedTriple w s p c S P) :\n"
            "    Safe w s ∧ Memory.FramedTriple w s p c S Q := by\n"
            "  have hp := (Memory.framedTriple_iff.1 h₁).2.2.2\n"
            "  exact ⟨hsafe hp, h₁⟩\n"
        )
        rw_at_hyp = (
            "theorem t (h₁ : Memory.FramedTriple w s p c S P) :\n"
            "    Memory.FramedTriple w s p c S Q := by\n"
            "  rw [framedTriple_iff_realization] at h₁\n"
            "  exact h₁\n"
        )
        post_iff = (
            "theorem t (h₁ : Memory.FramedTriple w s p c S P) :\n"
            "    Safe w s ∧ Memory.FramedTriple w s p c S (fun r t => r = 1 ↔ P t) ∧\n"
            "    ∀ x : Fin n, x.val = 1 ↔ x = 1 := by\n"
            "  obtain ⟨hv, hc, hm, hp⟩ := framedTriple_iff_realization.mp h₁\n"
            "  exact ⟨hsafe, framedTriple_iff_realization.mpr ⟨hv, hc, hm, hp⟩, hiff⟩\n"
        )
        arrow_premise_then_ft = (
            "theorem t :\n"
            "    a < b → Memory.FramedTriple w s p c S fun r t => r = 1 → P t := by\n"
            "  intro _\n"
            "  obtain ⟨hv, hc, hm, hp⟩ := framedTriple_iff_realization.mp h₁\n"
            "  exact framedTriple_iff_realization.mpr ⟨hv, hc, hm, hp⟩\n"
        )
        for label, src, want_repack in (
            ("unpack_repack", unpack_repack, True),
            ("paren_multiline", paren_multiline, True),
            ("unpack_only", unpack_only, False),
            ("rw_at_hyp", rw_at_hyp, False),
            ("post_iff", post_iff, True),
            ("arrow_premise_then_ft", arrow_premise_then_ft, True),
        ):
            with self.subTest(label=label):
                hits = cta.scan_file("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + src)
                self.assertEqual([h.rule for h in hits], ["framed-triple-unpack-bypass"])
                if want_repack:
                    self.assertIn("unpack+repack", hits[0].message)
                else:
                    self.assertNotIn("unpack+repack", hits[0].message)

        # Negative controls: one-way `.mpr` bridge from raw specs, goal-only `rw [framedTriple_iff]`,
        # top-level `↔` equivalence lemmas, named and unnamed-`→` non-`FramedTriple`-returning
        # consumer bridges, nested `.mpr` inside `rw [...] at h`, overlap with Rule 32
        # `wram-framed-bypass` (emits ONLY `wram-framed-bypass`), exemptions & ranges.
        for label, clean in (
            (
                "mpr_only_bridge",
                "theorem framedTriple_of_spec (hv : ValidHistory w s p) (hc : cost ≤ c) :\n"
                "    Memory.FramedTriple w s p c S Q :=\n"
                "  framedTriple_iff_realization.mpr ⟨hv, hc, hmod, hq⟩\n",
            ),
            (
                "goal_only_rw",
                "theorem framedTriple_writeBitSlice : Memory.FramedTriple w s p 4 S Q := by\n"
                "  rw [framedTriple_iff_realization]\n"
                "  exact ⟨hv, hc, hmod, hq⟩\n",
            ),
            (
                "top_level_iff",
                "theorem msfStage_iff : (P ∧ ValidHistory w s p) ↔ P ∧ Memory.FramedTriple w s p c S Q := by\n"
                "  constructor\n"
                "  · intro h; exact ⟨h.1, framedTriple_iff_realization.mpr h.2⟩\n"
                "  · intro h; exact ⟨h.1, framedTriple_iff_realization.mp h.2⟩\n",
            ),
            (
                "forall_top_level_iff",
                "theorem ft_equiv : ∀ s, Memory.FramedTriple w s p c S Q ↔ ValidHistory w s p := by\n"
                "  intro s; exact ⟨fun h => (framedTriple_iff_realization.mp h).1, fun h => framedTriple_iff_realization.mpr h⟩\n",
            ),
            (
                "non_ft_consumer",
                "theorem realizes_foo (hft : Memory.FramedTriple w s p c S Q) :\n"
                "    RealizesBounded .exact p enc enc Pre Cost := by\n"
                "  obtain ⟨hv, hc, hm, hq⟩ := framedTriple_iff_realization.mp hft\n"
                "  exact ⟨hv, hc, hq⟩\n",
            ),
            (
                "unnamed_arrow_consumer",
                "theorem realizes_bar :\n"
                "    Memory.WellFormed w s → Memory.FramedTriple w s p c S Q →\n"
                "    RealizesBounded .exact p enc enc Pre Cost := by\n"
                "  intro _ hft\n"
                "  obtain ⟨hv, hc, hm, hq⟩ := framedTriple_iff_realization.mp hft\n"
                "  exact ⟨hv, hc, hq⟩\n",
            ),
            (
                "forall_unnamed_arrow_consumer",
                "theorem realizes_baz :\n"
                "    ∀ s, Memory.FramedTriple w s p c S Q → RealizesBounded .exact p enc enc Pre Cost := by\n"
                "  intro s hft\n"
                "  obtain ⟨hv, hc, hm, hq⟩ := framedTriple_iff_realization.mp hft\n"
                "  exact ⟨hv, hc, hq⟩\n",
            ),
            (
                "nested_mpr_in_rw_at_hyp",
                "theorem bridge_with_rw_at : Memory.FramedTriple w s p c S Q := by\n"
                "  rw [helper (framedTriple_iff_realization.mpr hraw)] at h2\n"
                "  exact framedTriple_iff_realization.mpr ⟨hv, hc, hmod, h2⟩\n",
            ),
            (
                "bare_mpr_in_rw_at_hyp",
                "theorem bridge_with_mpr_rw_at : Memory.FramedTriple w s p c S Q := by\n"
                "  rw [framedTriple_iff_realization.mpr hraw] at h2\n"
                "  exact framedTriple_iff_realization.mpr ⟨hv, hc, hmod, h2⟩\n",
            ),
            (
                "helper_arg_iff_in_rw_at_hyp",
                "theorem bridge_with_helper_iff : Memory.FramedTriple w s p c S Q := by\n"
                "  rw [helper framedTriple_iff_realization] at h2\n"
                "  exact framedTriple_iff_realization.mpr ⟨hv, hc, hmod, h2⟩\n",
            ),
        ):
            with self.subTest(label=label):
                self.assertEqual(rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + clean), [])

        # Overlap suppression with Rule 32 `wram-framed-bypass`: only `wram-framed-bypass` fires.
        overlap = (
            "theorem t (h₁ : Memory.FramedTriple w s p c S P) :\n"
            "    Memory.FramedTriple w s p c S Q := by\n"
            "  obtain ⟨_, _, _, hp⟩ := framedTriple_iff_realization.mp h₁\n"
            "  refine Memory.FramedTriple.read_bind (by omega) ?_\n"
            "  refine Memory.FramedTriple.write_bind_of_mem (by omega) hf hmem ?_\n"
            "  exact Memory.FramedTriple.pure hp\n"
        )
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + overlap),
            ["wram-framed-bypass"],
        )

        ex_ft = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
            wram_framed_triple=frozenset({"CslibFrontier/Algorithms/WordRAM/A.lean"}),
        )
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + unpack_repack, exemptions=ex_ft),
            [],
        )
        self.assertEqual(rules("CslibFrontier/Tactic/Other.lean", HEADER + unpack_repack), [])
        self.assertEqual(
            rules("CslibFrontier/Algorithms/WordRAM/A.lean", HEADER + unpack_repack, [(1, 1)]), []
        )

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

    def test_dynamic_wave_a_closure_exemptions_in_repo(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_repo(tmp)
            tactic_dir = repo / "CslibFrontier" / "Tactic"
            internal_dir = repo / "CslibFrontier" / "Internal"
            tactic_dir.mkdir(parents=True)
            internal_dir.mkdir(parents=True)
            tactic_stubs = {
                "UpdateSimp.lean": "CslibFrontier.Internal.UpdHelper",
                "EncLen.lean": "CslibFrontier.Internal.EncHelper",
                "SuppCases.lean": "CslibFrontier.Internal.SuppHelper",
                "WramOmega.lean": "CslibFrontier.Internal.WramHelper",
                "Fits.lean": "CslibFrontier.Internal.FitsHelper",
                "RealizePPT.lean": "CslibFrontier.Internal.PptHelper",
            }
            for fname, dep_mod in tactic_stubs.items():
                (tactic_dir / fname).write_text(
                    f"module\npublic import {dep_mod}\n", encoding="utf-8"
                )
            helper_bodies = {
                "UpdHelper.lean": (
                    "theorem t : True := by\n"
                    "  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]\n"
                    "  trivial\n"
                ),
                "EncHelper.lean": (
                    "theorem t : True := by\n"
                    "  simp only [length_encProd]; omega\n"
                ),
                "SuppHelper.lean": (
                    "theorem t : True := by\n"
                    "  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h\n"
                    "  trivial\n"
                ),
                "WramHelper.lean": (
                    "@[wram_arith] def b (n : Nat) : Nat := n\n"
                    "theorem t : True := by\n"
                    "  unfold b; omega\n"
                ),
                "FitsHelper.lean": (
                    "-- WordRAM helper inside Fits closure (not WramOmega closure)\n"
                    "def _wramTag := WordRAM\n"
                    "theorem t : True := by\n"
                    "  unfold Fits; omega\n"
                ),
                "PptHelper.lean": (
                    "theorem t : IsOraclePPTOn e1 e2 f := by\n"
                    "  have hq := IsOraclePPTOn.query_take () hreq hcap\n"
                    "  have hb := hq.bind_with hcont\n"
                    "  exact hb.map_with hpost\n"
                ),
            }
            for hname in helper_bodies:
                (internal_dir / hname).write_text(HEADER, encoding="utf-8")
            git("add", ".")
            git("-c", "commit.gpgsign=false", "commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            for hname, body in helper_bodies.items():
                (internal_dir / hname).write_text(HEADER + body, encoding="utf-8")
            git("add", ".")
            git("-c", "commit.gpgsign=false", "commit", "-q", "-m", "add helpers")
            c2 = git("rev-parse", "HEAD")

            for extra_args in ([], ["--ref", c2]):
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = cta.main(["--base", c1, "--root", str(repo), *extra_args])
                self.assertEqual(rc, 0)
                out = buf.getvalue()
                for rule in (
                    "update-simp-bypass",
                    "enc-len-bypass",
                    "supp-cases-bypass",
                    "realize-ppt-bypass",
                ):
                    self.assertNotIn(rule, out)
                # WramHelper is exempted from `wram-omega-bypass`, while FitsHelper (inside Fits
                # closure only) still gets `wram-omega-bypass` recommending `wram_omega` without `fits`.
                self.assertNotIn("WramHelper.lean", out)
                self.assertIn("FitsHelper.lean", out)
                self.assertNotIn("consider `fits`", out)

    def test_dynamic_wave_b_closure_exemptions_in_repo(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_repo(tmp)
            tactic_dir = repo / "CslibFrontier" / "Tactic"
            internal_dir = repo / "CslibFrontier" / "Internal"
            tactic_dir.mkdir(parents=True)
            internal_dir.mkdir(parents=True)
            tactic_stubs = {
                "Negligible.lean": "CslibFrontier.Internal.NegHelper",
                "ENNRealToReal.lean": "CslibFrontier.Internal.EnnHelper",
                "GameHop.lean": "CslibFrontier.Internal.GhHelper",
                "LogSpace.lean": "CslibFrontier.Internal.LsHelper",
                "Space.lean": "CslibFrontier.Internal.SpHelper",
            }
            for fname, dep_mod in tactic_stubs.items():
                (tactic_dir / fname).write_text(
                    f"module\npublic import {dep_mod}\n", encoding="utf-8"
                )
            helper_bodies = {
                "NegHelper.lean": (
                    "theorem t : Negligible f := by\n"
                    "  exact negligible_of_le (h1.add h2) hle\n"
                ),
                "EnnHelper.lean": (
                    "theorem t : True := by\n"
                    "  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul]\n"
                ),
                "GhHelper.lean": (
                    "theorem t : True := by\n"
                    "  refine (Game.advantage_triangle _ _ _).trans (add_le_add le_rfl ?_)\n"
                    "  exact Game.advantage_triangle _ _ _\n"
                ),
                "LsHelper.lean": (
                    "theorem t : ComputableInLogSpace f e1 e2 := by\n"
                    "  exact ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _) (ComputableInLogSpace.snd _ _)\n"
                ),
                "SpHelper.lean": (
                    "theorem t : ComputableInSpace f e1 e2 S := by\n"
                    "  have h1 := budget_const 0\n"
                    "  have h2 := budget_prod h1 (budget_id (.refl _))\n"
                    "  exact budget_comp_linear g h2\n"
                ),
            }
            for hname in helper_bodies:
                (internal_dir / hname).write_text(HEADER, encoding="utf-8")
            git("add", ".")
            git("-c", "commit.gpgsign=false", "commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            for hname, body in helper_bodies.items():
                (internal_dir / hname).write_text(HEADER + body, encoding="utf-8")
            git("add", ".")
            git("-c", "commit.gpgsign=false", "commit", "-q", "-m", "add wave b helpers")
            c2 = git("rev-parse", "HEAD")

            for extra_args in ([], ["--ref", c2]):
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = cta.main(["--base", c1, "--root", str(repo), *extra_args])
                self.assertEqual(rc, 0)
                out = buf.getvalue()
                for rule in (
                    "negligible-bypass",
                    "ennreal-to-real-bypass",
                    "game-hop-bypass",
                    "logspace-bypass",
                ):
                    self.assertNotIn(rule, out)

    def test_dynamic_wave_c_closure_exemptions_in_repo(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_repo(tmp)
            tactic_dir = repo / "CslibFrontier" / "Tactic"
            poly_dir = (
                repo / "CslibFrontier" / "Computability" / "Machines" / "Turing"
                / "MultiTape" / "ResourceBounds" / "Polynomial"
            )
            circ_dir = repo / "CslibFrontier" / "Computability" / "Circuit"
            internal_wram = repo / "CslibFrontier" / "Internal" / "WordRAM"
            internal_dir = repo / "CslibFrontier" / "Internal"
            for d in (tactic_dir, poly_dir, circ_dir, internal_wram, internal_dir):
                d.mkdir(parents=True, exist_ok=True)

            (tactic_dir / "Fits.lean").write_text(
                "module\npublic import CslibFrontier.Internal.FitsBypassHelper\n", encoding="utf-8"
            )
            (tactic_dir / "StrideOmega.lean").write_text(
                "module\npublic import CslibFrontier.Internal.WordRAM.StrideHelper\n",
                encoding="utf-8",
            )
            (poly_dir / "Automation.lean").write_text(
                "module\npublic import CslibFrontier.Internal.GpHelper\n", encoding="utf-8"
            )
            (tactic_dir / "ValidProg.lean").write_text(
                "module\npublic import CslibFrontier.Internal.VpHelper\n", encoding="utf-8"
            )
            (tactic_dir / "CircuitBound.lean").write_text(
                "module\npublic import CslibFrontier.Internal.CbHelper\n", encoding="utf-8"
            )
            (circ_dir / "Simps.lean").write_text(
                "module\npublic import CslibFrontier.Internal.CbSimpsHelper\n", encoding="utf-8"
            )
            (tactic_dir / "FinIndex.lean").write_text(
                "module\npublic import CslibFrontier.Internal.FiHelper\n", encoding="utf-8"
            )

            helper_files = {
                internal_dir / "FitsBypassHelper.lean": (
                    "theorem t (hfit : Fits w n) : Fits w m := by\n"
                    "  exact Fits.of_le hfit (by omega)\n"
                ),
                internal_wram / "StrideHelper.lean": (
                    "theorem t (h : a < b) : a * s + s ≤ b * s := by\n"
                    "  have h1 := Nat.mul_le_mul_right s h\n"
                    "  rw [Nat.succ_mul] at h1\n"
                    "  exact h1\n"
                ),
                internal_dir / "GpHelper.lean": (
                    "theorem t : PolyBounded sz (fun x => sz x + 1) := by\n"
                    "  exact PolyBounded.add PolyBounded.self (PolyBounded.const 1)\n"
                ),
                internal_dir / "VpHelper.lean": (
                    "theorem t : memoryCost p s ≤ 5 := by\n"
                    "  simp only [memoryCost_bind', memoryCost_read, memoryCost_pure]\n"
                    "  omega\n"
                ),
                internal_dir / "CbHelper.lean": (
                    "theorem t : c.depth ≤ d := by\n"
                    "  refine (Circuit.depth_append_le _ _).trans ?_\n"
                    "  exact max_le h1 h2\n"
                ),
                internal_dir / "CbSimpsHelper.lean": (
                    "theorem t : c.depth ≤ d := by\n"
                    "  refine (Circuit.depth_comp_le _ _).trans ?_\n"
                    "  exact max_le h1 h2\n"
                ),
                internal_dir / "FiHelper.lean": (
                    "theorem t : True := by\n"
                    "  simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]\n"
                    "  omega\n"
                ),
            }
            for hpath in helper_files:
                hpath.write_text(HEADER, encoding="utf-8")
            git("add", ".")
            git("-c", "commit.gpgsign=false", "commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            for hpath, body in helper_files.items():
                hpath.write_text(HEADER + body, encoding="utf-8")
            git("add", ".")
            git("-c", "commit.gpgsign=false", "commit", "-q", "-m", "add wave c helpers")
            c2 = git("rev-parse", "HEAD")

            for extra_args in ([], ["--ref", c2]):
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = cta.main(["--base", c1, "--root", str(repo), *extra_args])
                self.assertEqual(rc, 0)
                out = buf.getvalue()
                for rule in (
                    "fits-bypass",
                    "stride-omega-bypass",
                    "growth-poly-bypass",
                    "valid-prog-bypass",
                    "circuit-bound-bypass",
                    "fin-index-bypass",
                ):
                    self.assertNotIn(rule, out)

    def test_dynamic_wave_d_closure_exemptions_in_repo(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_repo(tmp)
            tactic_dir = repo / "CslibFrontier" / "Tactic"
            real_dir = repo / "CslibFrontier" / "Computability" / "WordRAM" / "Realization"
            sym_dir = repo / "CslibFrontier" / "Computability" / "WordRAM" / "SymbolicExec"
            internal_dir = repo / "CslibFrontier" / "Internal"
            internal_wram = internal_dir / "WordRAM"
            for d in (tactic_dir, real_dir, sym_dir, internal_dir, internal_wram):
                d.mkdir(parents=True, exist_ok=True)

            (tactic_dir / "ENNRealToNNReal.lean").write_text(
                "module\npublic import CslibFrontier.Internal.EnnNnHelper\n", encoding="utf-8"
            )
            (tactic_dir / "TotalDegree.lean").write_text(
                "module\npublic import CslibFrontier.Internal.TdHelper\n", encoding="utf-8"
            )
            (tactic_dir / "UniformRelabel.lean").write_text(
                "module\npublic import CslibFrontier.Internal.UrHelper\n", encoding="utf-8"
            )
            (real_dir / "FramedLoop.lean").write_text(
                "module\npublic import CslibFrontier.Internal.WordRAM.FtHelper\n",
                encoding="utf-8",
            )
            (sym_dir / "Call.lean").write_text(
                "module\npublic import CslibFrontier.Internal.WordRAM.CallHelper\n",
                encoding="utf-8",
            )
            (sym_dir / "Havoc.lean").write_text(
                "module\npublic import CslibFrontier.Internal.WordRAM.HavocHelper\n",
                encoding="utf-8",
            )
            (sym_dir / "ListLoop.lean").write_text(
                "module\npublic import CslibFrontier.Internal.WordRAM.FoldHelper\n",
                encoding="utf-8",
            )

            helper_files = {
                internal_dir / "EnnNnHelper.lean": (
                    "theorem t : True := by\n"
                    "  simp only [ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]\n"
                ),
                internal_dir / "TdHelper.lean": (
                    "open MvPolynomial\n"
                    "theorem t (p : MvPolynomial σ K) : p.totalDegree ≤ d := by\n"
                    "  refine totalDegree_finsetSum_le fun a _ => (totalDegree_monomial_le a _).trans ha\n"
                ),
                internal_dir / "UrHelper.lean": (
                    "theorem t : True := by\n"
                    "  rw [← PMF.uniformOfFintype_map_equiv e, PMF.bind_map]\n"
                ),
                internal_wram / "FtHelper.lean": (
                    "theorem t : True := by\n"
                    "  refine Memory.FramedTriple.read_bind (by omega) ?_\n"
                    "  refine Memory.FramedTriple.write_bind_of_mem (by omega) hf hmem ?_\n"
                    "  exact Memory.FramedTriple.pure trivial\n"
                ),
                internal_wram / "CallHelper.lean": (
                    "theorem t : True := by\n"
                    "  refine WP.seq (WP.of_execWithin h1 (WP.of_spec h2 ?_))\n"
                ),
                internal_wram / "HavocHelper.lean": (
                    "theorem t : True := by\n"
                    "  refine WP.of_spec h1 (WP.of_spec h2 ?_)\n"
                ),
                internal_wram / "FoldHelper.lean": (
                    "theorem t (xs : List ℕ) : True := by\n"
                    "  induction xs generalizing x with\n"
                    "  | nil => exact ⟨x, ExecWithin.loop_exit hstop, rfl⟩\n"
                    "  | cons a ts ih => exact ExecWithin.loop_iter hgo (ih _)\n"
                ),
            }
            for hpath in helper_files:
                hpath.write_text(HEADER, encoding="utf-8")
            git("add", ".")
            git("-c", "commit.gpgsign=false", "commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            for hpath, body in helper_files.items():
                hpath.write_text(HEADER + body, encoding="utf-8")
            git("add", ".")
            git("-c", "commit.gpgsign=false", "commit", "-q", "-m", "add wave d helpers")
            c2 = git("rev-parse", "HEAD")

            for extra_args in ([], ["--ref", c2]):
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = cta.main(["--base", c1, "--root", str(repo), *extra_args])
                self.assertEqual(rc, 0)
                out = buf.getvalue()
                for rule in (
                    "ennreal-to-nnreal-bypass",
                    "total-degree-bypass",
                    "uniform-relabel-bypass",
                    "wram-framed-bypass",
                ):
                    self.assertNotIn(rule, out)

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

    def test_long_inline_def_by_delta_in_git_repo(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_repo(tmp)
            target = repo / "CslibFrontier" / "Area" / "LongBy.lean"
            target.parent.mkdir(parents=True, exist_ok=True)

            def mk_tactics(n: int) -> str:
                return "".join(f"    have h{i} : True := trivial\n" for i in range(n - 1)) + "    trivial\n"

            base_text = (
                HEADER
                + "def shrinkDef : MyStruct where\n  proof := by\n"
                + mk_tactics(35)
                + "def sameDef : MyStruct where\n  proof := by\n"
                + mk_tactics(32)
                + "def growDef : MyStruct where\n  proof := by\n"
                + mk_tactics(31)
                + "instance : AnonShrink where\n  proof := by\n"
                + mk_tactics(34)
                + "instance : AnonGrow where\n  proof := by\n"
                + mk_tactics(31)
            )
            target.write_text(base_text, encoding="utf-8")
            git("add", ".")
            git("-c", "commit.gpgsign=false", "commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            # Shrink `shrinkDef` (35 -> 32) and `AnonShrink` (34 -> 31), tweak `sameDef` at same
            # length (32 -> 32), grow `growDef` (31 -> 33) and `AnonGrow` (31 -> 33), and add `newDef`.
            updated = (
                HEADER
                + "def shrinkDef : MyStruct where\n  proof := by\n"
                + mk_tactics(32)
                + "def sameDef : MyStruct where\n  proof := by\n"
                + "    have h0_renamed : True := trivial\n"
                + "".join(f"    have h{i} : True := trivial\n" for i in range(1, 31))
                + "    trivial\n"
                + "def growDef : MyStruct where\n  proof := by\n"
                + mk_tactics(33)
                + "instance : AnonShrink where\n  proof := by\n"
                + mk_tactics(31)
                + "instance : AnonGrow where\n  proof := by\n"
                + mk_tactics(33)
                + "def newDef : MyStruct where\n  proof := by\n"
                + mk_tactics(30)
            )
            target.write_text(updated, encoding="utf-8")

            # Working-tree `--base` diff mode: only `growDef`, `AnonGrow`, and `newDef` fire.
            buf_wt = io.StringIO()
            with contextlib.redirect_stdout(buf_wt):
                rc_wt = cta.main(["--base", c1, "--root", str(repo)])
            self.assertEqual(rc_wt, 0)
            out_wt = buf_wt.getvalue()
            self.assertIn("3 advisory finding(s)", out_wt)
            self.assertNotIn("shrinkDef", out_wt)
            self.assertNotIn("sameDef", out_wt)
            self.assertIn("def growDef", out_wt)
            self.assertIn("`instance`", out_wt)
            self.assertIn("def newDef", out_wt)

            # Committed `--ref` `--base` diff mode matches working-tree behavior.
            git("add", ".")
            git("-c", "commit.gpgsign=false", "commit", "-q", "-m", "update")
            c2 = git("rev-parse", "HEAD")
            buf_ref = io.StringIO()
            with contextlib.redirect_stdout(buf_ref):
                rc_ref = cta.main(["--base", c1, "--ref", c2, "--root", str(repo)])
            self.assertEqual(rc_ref, 0)
            out_ref = buf_ref.getvalue()
            self.assertIn("3 advisory finding(s)", out_ref)
            self.assertNotIn("shrinkDef", out_ref)
            self.assertNotIn("sameDef", out_ref)
            self.assertIn("def growDef", out_ref)
            self.assertIn("def newDef", out_ref)

            # `--report` mode still reports all 6 `long-inline-def-by` declarations unchanged.
            buf_rep = io.StringIO()
            with contextlib.redirect_stdout(buf_rep):
                rc_rep = cta.main(["--report", "--ref", c2, "--root", str(repo)])
            self.assertEqual(rc_rep, 0)
            out_rep = buf_rep.getvalue()
            self.assertIn("6 advisory finding(s)", out_rep)
            self.assertIn("shrinkDef", out_rep)
            self.assertIn("sameDef", out_rep)

    def test_line_scope_index_and_linear_helpers(self) -> None:
        # `_build_line_scope_index` must agree bit-for-bit with `_tactic_block_indent` and
        # `_enclosing_stmt_head` across `by`, `calc`, bullets, `|`, `case`/`next`, wrapped lines,
        # and comment-masked whitespace lines.
        tricky = (
            "theorem t : True := by\n"
            "  -- comment line becomes spaces\n"
            "  have h1 : True :=\n"
            "    trivial\n"
            "  calc a = b := by rfl\n"
            "    _ = c := by\n"
            "      rfl\n"
            "  cases h\n"
            "  case inl =>\n"
            "    · foo\n"
            "        bar\n"
            "  case inr => baz\n"
            "  next =>\n"
            "    qux\n"
            "  exact trivial\n"
        )
        _, syn = cta.masks(tricky)
        lines = syn.splitlines()
        idx = cta._build_line_scope_index(lines)
        for ln in range(1, len(lines) + 1):
            self.assertEqual(
                idx.block_indent[ln],
                cta._tactic_block_indent(lines, ln),
                f"block_indent mismatch at line {ln}: {lines[ln - 1]!r}",
            )
            self.assertEqual(
                idx.stmt_head[ln],
                cta._enclosing_stmt_head(lines, ln),
                f"stmt_head mismatch at line {ln}: {lines[ln - 1]!r}",
            )

        # `_in_sorted_spans` boundary checks (half-open `[start, end)`).
        spans = [(2, 5), (10, 12)]
        self.assertFalse(cta._in_sorted_spans([], 0))
        for pos, expected in (
            (0, False), (1, False), (2, True), (4, True), (5, False),
            (9, False), (10, True), (11, True), (12, False), (20, False),
        ):
            self.assertEqual(cta._in_sorted_spans(spans, pos), expected, f"pos={pos}")

        # Nested `rw [foo (by rw [div_zero] at hlocal), div_zero] at h`: inner `div_zero` is
        # suppressed (`hlocal`), outer `div_zero` at statement hyp `h` still fires; and
        # conversely, inner `div_zero` at statement hyp `h` inside an outer `at hlocal` still fires
        # because its bracket depth exceeds the outer `[...]` span's depth.
        for label, nested_junk, expected in (
            (
                "outer_stmt_inner_local",
                HEADER + (
                    "theorem nested_rw1 (a d : ℝ) (h : a / d ≤ 1) : a / d ≤ 2 := by\n"
                    "  have hlocal : True := trivial\n"
                    "  rw [foo (by rw [div_zero] at hlocal), div_zero] at h\n"
                    "  linarith\n"
                ),
                ["junk-boundary-lemma"],
            ),
            (
                "outer_local_inner_stmt",
                HEADER + (
                    "theorem nested_rw2 (a d : ℝ) (h : a / d ≤ 1) : a / d ≤ 2 := by\n"
                    "  have hlocal : True := trivial\n"
                    "  rw [foo (by rw [div_zero] at h; linarith), bar] at hlocal\n"
                    "  linarith\n"
                ),
                ["junk-boundary-lemma"],
            ),
            (
                "outer_local_inner_local",
                HEADER + (
                    "theorem nested_rw3 (a d : ℝ) (h : a / d ≤ 1) : a / d ≤ 2 := by\n"
                    "  have hlocal1 : True := trivial\n"
                    "  have hlocal2 : True := trivial\n"
                    "  rw [foo (by rw [div_zero] at hlocal1), div_zero] at hlocal2\n"
                    "  linarith\n"
                ),
                [],
            ),
        ):
            with self.subTest(label=label):
                self.assertEqual(
                    rules("CslibFrontier/Area/A.lean", nested_junk),
                    expected,
                )

        # Repeated non-matching pair shapes must return exact findings cleanly without blowup.
        empty_ex = cta.ClosureExemptions(
            polytime=frozenset(), pmf_swap=frozenset(), pmf_norm=frozenset(),
            finset_card=frozenset(), cast_linarith=frozenset(),
        )
        rep_pmf = (
            HEADER
            + "theorem t : True := by\n"
            + "  congr 1\n  funext x\n" * 60
            + "  have h := PMF.bind_comm\n"
        )
        self.assertEqual(cta.scan_file("CslibFrontier/Crypto/A.lean", rep_pmf, exemptions=empty_ex), [])
        rep_gh = (
            HEADER
            + "theorem t : True := by\n"
            + "  have h := Game.advantage_bind_le_nnreal _ _ _ f\n" * 60
        )
        self.assertEqual(cta.scan_file("CslibFrontier/Crypto/A.lean", rep_gh, exemptions=empty_ex), [])
        rep_junk = (
            HEADER
            + "theorem j (a d : ℕ) (h : a / d ≤ 1) : a / d ≤ 2 := by\n  "
            + "rw [Nat.div_zero] at h; omega; " * 60
            + "omega\n"
        )
        self.assertEqual(
            [f.rule for f in cta.scan_file("CslibFrontier/Area/A.lean", rep_junk, exemptions=empty_ex)],
            ["junk-boundary-lemma"],
        )
        # Nested/repeated shapes for enc-len, fin-index, update-simp, cast-linarith, ennreal,
        # uniform-relabel, long-inline-def-by, and finset-card must stay exact and linear.
        rep_enc = (
            HEADER
            + "theorem t : True := by\n  "
            + "simp [length_encProd]; " * 60
            + "exact h\n  omega\n"
        )
        self.assertEqual(cta.scan_file("CslibFrontier/Crypto/A.lean", rep_enc, exemptions=empty_ex), [])
        rep_fin = (
            HEADER
            + "theorem t : True := by\n  "
            + "simp [Fin.val_succ]; " * 60
            + "exact h\n  omega\n"
        )
        self.assertEqual(cta.scan_file("CslibFrontier/Area/A.lean", rep_fin, exemptions=empty_ex), [])
        rep_upd = (
            HEADER
            + "theorem t : True := by\n"
            + "\n" * 60
            + "  "
            + "rw [Function.update_apply]; " * 60
            + "exact h\n"
        )
        self.assertEqual(cta.scan_file("CslibFrontier/Algorithms/WordRAM/A.lean", rep_upd, exemptions=empty_ex), [])
        rep_field = (
            HEADER
            + "theorem t "
            + " ".join(f"{{K{i} : Type}} [Field K{i}]" for i in range(40))
            + " : True := by\n"
            + "".join(f"  have h{i} : (0 : ℕ) ≤ 1 := by exact_mod_cast h0\n" for i in range(40))
            + "  linarith\n"
        )
        self.assertEqual(cta.scan_file("CslibFrontier/Area/A.lean", rep_field, exemptions=empty_ex), [])
        rep_enn = (
            HEADER
            + "theorem t : True := by\n  "
            + "have _ := ENNReal.toNNReal_mono; have _ := ENNReal.toNNReal_add; " * 40
            + "trivial\n"
        )
        self.assertEqual(
            cta.scan_file("CslibFrontier/Crypto/A.lean", rep_enn, [(1, 1)], exemptions=empty_ex),
            [],
        )
        # Backtracking regressions: `first | t0 | ... | t31` across Rules 29-32 (both unguarded
        # direct regex and end-to-end `scan_file`), masked-comment `.prod` in Rule 1, and
        # masked-comment `rw [Function.update_self] at ...` in Rule 13 must stay O(n).
        first_chain = "first " + " ".join(f"| t{i}" for i in range(32))
        self.assertIsNone(cta._ENN_NN_TACTIC_CALL_RE.search(first_chain))
        self.assertIsNotNone(
            cta._ENN_NN_TACTIC_CALL_RE.search(first_chain + " | ennreal_to_nnreal")
        )
        self.assertIsNone(cta._ENN_NN_TACTIC_CALL_RE.search("first | " * 200 + "!"))
        for rel_p, body_extra in (
            (
                "CslibFrontier/Crypto/A.lean",
                f"theorem t : True := by\n  have _ := ENNReal.toNNReal_one\n  {first_chain}\n",
            ),
            (
                "CslibFrontier/Foundations/A.lean",
                f"open MvPolynomial\ntheorem t : 0 ≤ 1 := by\n  have _ := totalDegree_add\n  {first_chain}\n",
            ),
            (
                "CslibFrontier/Crypto/A.lean",
                f"theorem t : True := by\n  have _ := PMF.uniformOfFintype_map_equiv\n  have _ := PMF.bind_const\n  {first_chain}\n",
            ),
            (
                "CslibFrontier/Algorithms/WordRAM/A.lean",
                f"theorem t : True := by\n  have _ := FramedTriple.pure\n  have _ := WP.seq\n  have _ := ExecWithin.loop_iter\n  have _ := ExecWithin.loop_exit\n  {first_chain}\n",
            ),
        ):
            self.assertEqual(cta.scan_file(rel_p, HEADER + body_extra, exemptions=empty_ex), [])
        comment_prod = (
            HEADER
            + "theorem t : ComputableInPolyTime f encA encB := by\n"
            + f"  exact h.prod /-{'a' * 16000}-/ g\n"
        )
        self.assertEqual(cta.scan_file("CslibFrontier/Crypto/A.lean", comment_prod, exemptions=empty_ex), [])
        comment_upd_at = (
            HEADER
            + "theorem t : True := by\n"
            + f"  rw [Function.update_self] at /-{'a' * 16000}-/ h rw [Function.update_self]\n"
        )
        self.assertEqual(
            cta.scan_file("CslibFrontier/Algorithms/WordRAM/A.lean", comment_upd_at, exemptions=empty_ex),
            [],
        )
        self.assertIsNone(cta._UPD_SAME_LINE_SEMI_RE.match(" at " + " " * 16000 + "!"))
        # Adversarial nested/repeated inputs for extended Rule 13 (`update-simp-bypass`) and
        # Rule 33 (`framed-triple-unpack-bypass`) must remain strictly O(n).
        nested_upd = (
            HEADER
            + "theorem t : True := by\n  rw ["
            + "Function.update_of_ne (" * 400
            + "by omega"
            + ")" * 400
            + "]\n"
        )
        self.assertEqual(
            cta.scan_file("CslibFrontier/Algorithms/WordRAM/A.lean", nested_upd, [(1, 1)], exemptions=empty_ex),
            [],
        )
        nested_ft = (
            HEADER
            + "theorem t : Memory.FramedTriple w s p c S Q := by\n  exact "
            + "(" * 2000
            + "framedTriple_iff_realization"
            + ")" * 2000
            + ".mp h\n"
        )
        self.assertEqual(
            [f.rule for f in cta.scan_file("CslibFrontier/Algorithms/WordRAM/A.lean", nested_ft, exemptions=empty_ex)],
            ["framed-triple-unpack-bypass"],
        )
        rep_ft_iff = (
            HEADER
            + "theorem t : Memory.FramedTriple w s p c S Q := by\n  exact "
            + "(framedTriple_iff_realization " * 400
            + ")" * 400
            + "\n"
        )
        self.assertEqual(
            cta.scan_file("CslibFrontier/Algorithms/WordRAM/A.lean", rep_ft_iff, exemptions=empty_ex),
            [],
        )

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
