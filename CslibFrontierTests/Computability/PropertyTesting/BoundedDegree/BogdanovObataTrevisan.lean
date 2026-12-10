/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PropertyTesting.BoundedDegree.BogdanovObataTrevisan
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for Bogdanov–Obata–Trevisan Bounded-Degree `3-LIN₂` and `3-CNF` Lower-Bound Stages

Concrete client tests verifying:
* Public API strictly free of `Real` and `Complex` (`assert_not_exists Real`,
  `assert_not_exists Complex` in a `module` client);
* Concrete positive `IsStrictHalfExpander` witness (`twoEqHypergraph : Fin 2 → Finset (Fin 5)`) and
  negative `K₄` sharpness boundary witness (`k4Incidence` achieves weak `3 / 2` expansion yet fails
  strict `> 3 / 2` expansion and admits an unsatisfiable RHS);
* Concrete gauge-indistinguishability boundary witness: exact acceptance counts match (`= 16`)
  below the expansion threshold (`twoEqHypergraph`, depth `2`), while a depth-`4` tree distinguishes
  the shifted gauge on the non-expanding `K₄` incidence hypergraph (`64 ≠ 0`);
* Concrete `Cslib.Logic.PL.xorCNF` satisfiability/unsatisfiability check;
* Non-vacuous, positive-depth (`d = 2`) instantiations of `bot_threeLin_adaptive_lower` (over `ℤ`)
  and `bot_threeCNF_adaptive_lower` (over `ℚ`) at `n = 2 ^ 41`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.PropertyTesting.BoundedDegree.Tests.BogdanovObataTrevisan

open Finset
open Cslib.PropertyTesting.BoundedDegree

/-- Concrete positive and negative expansion checks: `twoEqHypergraph = ![{0, 1, 2}, {2, 3, 4}]`
is a `(2, > 3 / 2)` expander with exactly `2 ^ (5 - 2) = 8` solutions for `b = ![true, false]`,
whereas `k4Incidence` achieves weak `3 * #S ≤ 2 * #(S.biUnion k4Incidence)` yet fails strict
`IsStrictHalfExpander` at `r = 4` and has an unsatisfiable RHS. -/
example :
    let twoEqHypergraph : Fin 2 → Finset (Fin 5) := ![{0, 1, 2}, {2, 3, 4}]
    let k4Incidence : Fin 4 → Finset (Fin 6) := ![{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}]
    IsStrictHalfExpander twoEqHypergraph 3 2 ∧
    (∀ e : Fin 4, #(k4Incidence e) = 3) ∧
    (∀ S : Finset (Fin 4), S.Nonempty → 3 * #S ≤ 2 * #(S.biUnion k4Incidence)) ∧
    ¬ IsStrictHalfExpander k4Incidence 3 4 ∧
    #{x : Fin 5 → Bool | ∀ e ∈ (univ : Finset (Fin 2)),
      Cslib.parityOn (twoEqHypergraph e) x = (![true, false] : Fin 2 → Bool) e} = 8 ∧
    (∃ b : Fin 4 → Bool, ∀ x : Fin 6 → Bool, ∃ e : Fin 4,
      Cslib.parityOn (k4Incidence e) x ≠ b e) := by
  intro twoEqHypergraph k4Incidence
  have hExp : IsStrictHalfExpander twoEqHypergraph 3 2 := ⟨by decide, by decide⟩
  have hmain := linearIndependent_and_solutions_of_leftExpander hExp univ (by decide)
  refine ⟨hExp, by decide, by decide, ?_, ?_, ![true, false, false, false], fun x => ?_⟩
  · intro hbad
    have hlt := hbad.2 univ univ_nonempty (by decide)
    have h12 : 3 * #(univ : Finset (Fin 4)) = 12 := by decide
    have h6 : #((univ : Finset (Fin 4)).biUnion k4Incidence) = 6 := by decide
    omega
  · have hsol := hmain.2 ![true, false]
    simp only [card_univ, Fintype.card_fin] at hsol
    exact hsol.trans (by decide)
  · by_contra h
    push Not at h
    have htriple (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
        Cslib.parityOn ({a, b, c} : Finset (Fin 6)) x = (x a ^^ x b ^^ x c) := by
      rw [Cslib.parityOn_eq_sum]
      simp [hab, hac, hbc, Bool.add_eq_xor]
    have h0 : (x 0 ^^ x 1 ^^ x 2) = true := by
      have he := h 0; simp only [k4Incidence, Matrix.cons_val_zero] at he
      rwa [htriple 0 1 2 (by decide) (by decide) (by decide)] at he
    have h1 : (x 0 ^^ x 3 ^^ x 4) = false := by
      have he := h 1; simp only [k4Incidence, Matrix.cons_val_one, Matrix.cons_val_zero] at he
      rwa [htriple 0 3 4 (by decide) (by decide) (by decide)] at he
    have h2 : (x 1 ^^ x 3 ^^ x 5) = false := by
      have he := h 2
      simp only [k4Incidence, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at he
      rwa [htriple 1 3 5 (by decide) (by decide) (by decide)] at he
    have h3 : (x 2 ^^ x 4 ^^ x 5) = false := by
      have he := h 3
      simp only [k4Incidence, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at he
      rwa [htriple 2 4 5 (by decide) (by decide) (by decide)] at he
    have hxor : ((x 0 ^^ x 1 ^^ x 2) ^^ (x 0 ^^ x 3 ^^ x 4) ^^
        (x 1 ^^ x 3 ^^ x 5) ^^ (x 2 ^^ x 4 ^^ x 5)) = false := by
      cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> cases x 5 <;> rfl
    rw [h0, h1, h2, h3] at hxor
    exact Bool.noConfusion hxor

/-- Concrete gauge-indistinguishability boundary witness: on `twoEqHypergraph`, a depth-`2` parity
`DecisionTree` and a `1`-query port-incidence `FreeM` program each accept on exactly `16` of the
`32` gauges under both planted and shifted RHSs, whereas on non-expanding `k4Incidence` the
depth-`4` all-XOR tree separates the planted gauge (`0` accepts) from `b = ![true, false, false,
false]` (`64` accepts). -/
example :
    let twoEqHypergraph : Fin 2 → Finset (Fin 5) := ![{0, 1, 2}, {2, 3, 4}]
    let k4Incidence : Fin 4 → Finset (Fin 6) := ![{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}]
    let b : Fin 2 → Bool := ![true, false]
    let dt : Cslib.DecisionTree (Fin 2) Bool :=
      .node 0 (.node 1 (.leaf false) (.leaf true)) (.node 1 (.leaf true) (.leaf false))
    let inc : Fin 5 → Fin 2 → Option (Fin 2) := fun j p =>
      if j = 2 then some p
      else if p = 0 then (if j.val < 2 then some 0 else some 1)
      else none
    let pt : (PFunctor.monomial (Fin 5) (Fin 2 → Option (Fin 2 × Bool))).FreeM Bool :=
      .liftBind 2 fun ans => .pure (match ans 0 with | some (_, v) => v | none => false)
    let k4Tree : Cslib.DecisionTree (Fin 4) Bool :=
      .node 0
        (.node 1 (.node 2 (.node 3 (.leaf false) (.leaf true)) (.node 3 (.leaf true) (.leaf false)))
          (.node 2 (.node 3 (.leaf true) (.leaf false)) (.node 3 (.leaf false) (.leaf true))))
        (.node 1 (.node 2 (.node 3 (.leaf true) (.leaf false)) (.node 3 (.leaf false) (.leaf true)))
          (.node 2 (.node 3 (.leaf false) (.leaf true)) (.node 3 (.leaf true) (.leaf false))))
    #{z : Fin 5 → Bool | dt.eval (fun e => b e ^^ Cslib.parityOn (twoEqHypergraph e) z) = true} =
      16 ∧
    #{z : Fin 5 → Bool | pt.eval (fun j p =>
        (inc j p).map fun e => (e, b e ^^ Cslib.parityOn (twoEqHypergraph e) z)) = true} = 16 ∧
    #{z : Fin 6 → Bool | k4Tree.eval (fun e => Cslib.parityOn (k4Incidence e) z) = true} = 0 ∧
    #{z : Fin 6 → Bool |
      k4Tree.eval (fun e => (![true, false, false, false] : Fin 4 → Bool) e ^^
        Cslib.parityOn (k4Incidence e) z) = true} = 64 := by
  intro twoEqHypergraph k4Incidence b dt inc pt k4Tree
  have hExp : IsStrictHalfExpander twoEqHypergraph 3 2 := ⟨by decide, by decide⟩
  have hdt := decisionTree_gauge_indistinguishable hExp b dt (by decide)
  have hpt := incidence_gauge_indistinguishable hExp b pt (d := 1) (fun _ => le_rfl) (by decide) inc
  refine ⟨hdt.trans (by decide), hpt.trans (by decide), by decide, by decide⟩

/-- Concrete `Cslib.Logic.PL.xorCNF` check on `twoEqHypergraph`: `x = ![true, false, false, false,
false]` satisfies `xorCNF twoEqHypergraph ![true, false]` (`countUnsat = 0`), while the all-`false`
assignment falsifies equation `0` (`0 < countUnsat`). -/
example :
    let twoEqHypergraph : Fin 2 → Finset (Fin 5) := ![{0, 1, 2}, {2, 3, 4}]
    let φ := Cslib.Logic.PL.xorCNF twoEqHypergraph ![true, false]
    φ.Satisfiable ∧
    0 < φ.countUnsat (fun _ => false) := by
  intro twoEqHypergraph φ
  refine ⟨⟨![true, false, false, false, false], ?_⟩, ?_⟩
  · dsimp only [φ]
    rw [Cslib.Logic.PL.xorCNF, Cslib.Logic.PL.CNF.eval_flatMap_eq_true_iff]
    intro e _
    rw [Cslib.Logic.PL.CNF.eval_parityOnEq_eq_true_iff]
    revert e
    decide
  · by_contra h0
    dsimp only [φ] at h0
    have hzero :
        (Cslib.Logic.PL.xorCNF twoEqHypergraph ![true, false]).countUnsat (fun _ => false) = 0 := by
      omega
    have hev := Cslib.Logic.PL.CNF.countUnsat_eq_zero_iff.1 hzero
    rw [Cslib.Logic.PL.xorCNF, Cslib.Logic.PL.CNF.eval_flatMap_eq_true_iff] at hev
    have h0' := (Cslib.Logic.PL.CNF.eval_parityOnEq_eq_true_iff (twoEqHypergraph 0)
      ((![true, false] : Fin 2 → Bool) 0) (fun _ => false)).1 (hev 0 (by simp))
    exact absurd h0' (by decide)

/-- Non-vacuous, sharp positive-depth (`d = 2`) instantiation of `bot_threeLin_adaptive_lower` at
`n = 2 ^ 41` over `ℤ`: rules out all adaptive testers of depth `≤ 2` (`2 ^ 40 * 2 = 2 ^ 41`). -/
example :
    ∃ (m : ℕ) (H : Fin m → Finset (Fin (2 ^ 41))),
      3 * 2 ^ 41 ≤ m ∧ m ≤ 4 * 2 ^ 41 ∧
      IsSevenFourthsExpander H 2 12 ∧
      ∀ {S : Type} (supp : Finset S) (w : S → ℤ) (t : S → Cslib.DecisionTree (Fin m) Bool),
        (∀ s ∈ supp, (t s).depth ≤ 2) →
        ¬ ((∀ c : Fin m → Bool, (∃ x, ∀ e, Cslib.parityOn (H e) x = c e) →
              (2 : ℤ) ≤ 3 * ∑ s ∈ supp, if (t s).eval c = true then w s else 0) ∧
           (∀ c : Fin m → Bool, (∀ x, m ≤ 10 * #{e : Fin m | c e ≠ Cslib.parityOn (H e) x}) →
              3 * (∑ s ∈ supp, if (t s).eval c = true then w s else 0) ≤ 1)) := by
  have hdiv : 2 ^ 41 / 2 ^ 40 = 2 := by norm_num
  obtain ⟨m, H, _, hm_lo, hm_hi, hH, _, hlb⟩ :=
    bot_threeLin_adaptive_lower (K := ℤ) (n := 2 ^ 41) le_rfl
  have hH2 : IsSevenFourthsExpander H 2 12 :=
    ⟨hH.1, hH.2.1, fun S hSne hSr => hH.2.2 S hSne (by omega)⟩
  exact ⟨m, H, hm_lo, hm_hi, hH2, fun supp w t hd ⟨hcomp, hsound⟩ =>
    by have := hlb 2 supp w t hd hcomp hsound; omega⟩

/-- Non-vacuous, sharp positive-depth (`d_q = 2`) instantiation of `bot_threeCNF_adaptive_lower`
at `n = 2 ^ 41` over `ℚ`: certifies `12 * 2 ^ 41 ≤ φ_far.length ≤ 16 * 2 ^ 41` and rules out all
adaptive `PFunctor.FreeM` clause testers making `≤ 2` queries. -/
example :
    ∃ (φ_far : Cslib.Logic.PL.CNF (Fin (2 ^ 41))),
      12 * 2 ^ 41 ≤ φ_far.length ∧ φ_far.length ≤ 16 * 2 ^ 41 ∧
      (∀ c ∈ φ_far, c.length = 3) ∧ (∀ j : Fin (2 ^ 41), φ_far.occurrences j ≤ 48) ∧
      (∀ x : Fin (2 ^ 41) → Bool, φ_far.length ≤ 40 * φ_far.countUnsat x) ∧
      ∀ {S : Type} (supp : Finset S) (w : S → ℚ)
        (t : S → (PFunctor.monomial (Fin φ_far.length)
          (Fin 3 → Cslib.Logic.PL.Literal (Fin (2 ^ 41)))).FreeM Bool),
        (∀ s ∈ supp, ∀ O, (t s).countQueries O ≤ 2) →
        ¬ ((∀ (ψ : Cslib.Logic.PL.CNF (Fin (2 ^ 41))) (hψlen : ψ.length = φ_far.length),
              ψ.Satisfiable →
              ∀ (hψ3 : ∀ c ∈ ψ, c.length = 3), (∀ j, ψ.occurrences j ≤ 48) →
              (2 : ℚ) ≤ 3 * ∑ s ∈ supp, if (t s).eval (fun (i : Fin φ_far.length) (j : Fin 3) =>
                (ψ[i.val]'(i.isLt.trans_eq hψlen.symm))[j.val]'(j.isLt.trans_eq
                  (hψ3 (ψ[i.val]'(i.isLt.trans_eq hψlen.symm))
                    (List.getElem_mem (i.isLt.trans_eq hψlen.symm))).symm))
                = true then w s else 0) ∧
            (∀ (ψ : Cslib.Logic.PL.CNF (Fin (2 ^ 41))) (hψlen : ψ.length = φ_far.length)
              (hψ3 : ∀ c ∈ ψ, c.length = 3), (∀ j, ψ.occurrences j ≤ 48) →
              (∀ x, ψ.length ≤ 40 * ψ.countUnsat x) →
              3 * (∑ s ∈ supp, if (t s).eval (fun (i : Fin φ_far.length) (j : Fin 3) =>
                (ψ[i.val]'(i.isLt.trans_eq hψlen.symm))[j.val]'(j.isLt.trans_eq
                  (hψ3 (ψ[i.val]'(i.isLt.trans_eq hψlen.symm))
                    (List.getElem_mem (i.isLt.trans_eq hψlen.symm))).symm))
                = true then w s else 0) ≤ 1)) := by
  have hdiv : 2 ^ 41 / 2 ^ 40 = 2 := by norm_num
  obtain ⟨φ_far, hlo, hhi, hc3, hocc, hfar, hlb⟩ :=
    bot_threeCNF_adaptive_lower (K := ℚ) (n := 2 ^ 41) le_rfl
  exact ⟨φ_far, hlo, hhi, hc3, hocc, hfar, fun supp w t hd =>
    hlb 2 (by omega) supp w t hd⟩

end Cslib.PropertyTesting.BoundedDegree.Tests.BogdanovObataTrevisan
