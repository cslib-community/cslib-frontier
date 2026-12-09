/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PropertyTesting.BoundedDegree.BogdanovObataTrevisan

/-!
# Tests for Strictly Zero-`Real` Bogdanov–Obata–Trevisan `Ω(n)` `3-LIN₂` and `3-CNF` Lower Bounds

Concrete client tests verifying:
* Strict `0 ℝ / 0 ℂ` hygiene (`assert_not_exists Real`, `assert_not_exists Complex`);
* Concrete `Cslib.Complexity.QueryDecisionTree` evaluation and depth;
* Concrete positive `IsStrictHalfExpander` witness (`H₂ : Fin 2 → Finset (Fin 5)`) and negative
  sharpness witness (`k4Incidence_sharpness` fails strict `> 3 / 2` expansion and has an
  unsatisfiable RHS);
* Concrete `decisionTree_gauge_indistinguishable` and `incidence_gauge_indistinguishable`
  instantiations;
* Concrete `Cslib.Logic.PL.xorCNF` evaluation and `exists_boundedDegree_expander_unsat` at
  `n = 2 ^ 41`;
* Concrete `bot_threeLin_adaptive_lower` (`3 * 2 ^ 41 ≤ m ≤ 4 * 2 ^ 41`, positive depth `≤ 1`
  over `ℤ`) and `bot_threeCNF_adaptive_lower` (`12 * 2 ^ 41 ≤ φ_far.length ≤ 16 * 2 ^ 41`,
  positive depth `≤ 2` over `ℚ`).
-/

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.PropertyTesting.BoundedDegree.Tests.BogdanovObataTrevisan

open Finset Cslib.Complexity
open Cslib.PropertyTesting.BoundedDegree

/-! ### 1. Concrete `QueryDecisionTree` evaluation and depth -/

/-- A concrete depth-2 `QueryDecisionTree` over `Fin 2` returning the XOR of its two queried
bits has depth `2` and evaluates to `O 0 ^^ O 1` on concrete oracles. -/
example :
    let xorQueryTree : QueryDecisionTree (Fin 2) Bool Bool :=
      .branch 0 fun a => .branch 1 fun b => .leaf (a ^^ b)
    xorQueryTree.depth = 2 ∧
    xorQueryTree.eval ![true, false] = true ∧
    xorQueryTree.eval ![true, true] = false :=
  ⟨by decide, by decide, by decide⟩

/-! ### 2. Concrete positive `IsStrictHalfExpander` and negative `K₄` sharpness witnesses -/

/-- Concrete positive and negative expansion checks: `twoEqHypergraph = ![{0, 1, 2}, {2, 3, 4}]`
is a `(2, > 3 / 2)` expander with exactly `2 ^ (5 - 2) = 8` solutions for `b = ![true, false]`,
whereas `k4Incidence` satisfies the boundary `3 * #S ≤ 2 * #(S.biUnion k4Incidence)` yet fails
strict `IsStrictHalfExpander` at `r = 4` and has an unsatisfiable RHS. -/
example :
    let twoEqHypergraph : Fin 2 → Finset (Fin 5) := ![{0, 1, 2}, {2, 3, 4}]
    IsStrictHalfExpander twoEqHypergraph 3 2 ∧
    ¬ IsStrictHalfExpander k4Incidence 3 4 ∧
    #{x : Fin 5 → Bool | ∀ e ∈ (univ : Finset (Fin 2)),
      Cslib.parityOn (twoEqHypergraph e) x = (![true, false] : Fin 2 → Bool) e} = 8 ∧
    (∃ b : Fin 4 → Bool, ∀ x : Fin 6 → Bool, ∃ e : Fin 4,
      Cslib.parityOn (k4Incidence e) x ≠ b e) := by
  intro twoEqHypergraph
  have hExp : IsStrictHalfExpander twoEqHypergraph 3 2 := ⟨by decide, by decide⟩
  have hmain := linearIndependent_and_solutions_of_leftExpander hExp univ (by decide)
  refine ⟨hExp, ?_, ?_, k4Incidence_sharpness.2.2⟩
  · intro hbad
    have hlt := hbad.2 univ univ_nonempty (by decide)
    have h12 : 3 * #(univ : Finset (Fin 4)) = 12 := by decide
    have h6 : #((univ : Finset (Fin 4)).biUnion k4Incidence) = 6 := by decide
    omega
  · have hsol := hmain.2 ![true, false]
    simp only [card_univ, Fintype.card_fin] at hsol
    exact hsol.trans (by decide)

/-! ### 3. Concrete zero-TV gauge indistinguishability (`DecisionTree` & `QueryDecisionTree`) -/

/-- Concrete `decisionTree_gauge_indistinguishable` and `incidence_gauge_indistinguishable`
instantiations on `twoEqHypergraph` for both a depth-2 `DecisionTree` and a depth-1 degree-`2`
incidence `QueryDecisionTree`. -/
example :
    let twoEqHypergraph : Fin 2 → Finset (Fin 5) := ![{0, 1, 2}, {2, 3, 4}]
    let b : Fin 2 → Bool := ![true, false]
    let dt : Cslib.DecisionTree (Fin 2) Bool :=
      .node 0 (.node 1 (.leaf false) (.leaf true)) (.node 1 (.leaf true) (.leaf false))
    let inc : Fin 5 → Fin 2 → Option (Fin 2) := fun j p =>
      if j = 2 then some p
      else if p = 0 then (if j.val < 2 then some 0 else some 1)
      else none
    let qt : QueryDecisionTree (Fin 5) (Fin 2 → Option (Fin 2 × Bool)) Bool :=
      .branch 2 fun ans => .leaf (match ans 0 with | some (_, v) => v | none => false)
    #{z : Fin 5 → Bool | dt.eval (fun e => b e ^^ Cslib.parityOn (twoEqHypergraph e) z) = true} =
      #{z : Fin 5 → Bool | dt.eval (fun e => Cslib.parityOn (twoEqHypergraph e) z) = true} ∧
    #{z : Fin 5 → Bool | qt.eval (fun j p =>
        (inc j p).map fun e => (e, b e ^^ Cslib.parityOn (twoEqHypergraph e) z)) = true} =
      #{z : Fin 5 → Bool | qt.eval (fun j p =>
        (inc j p).map fun e => (e, Cslib.parityOn (twoEqHypergraph e) z)) = true} := by
  intro twoEqHypergraph b dt inc qt
  have hExp : IsStrictHalfExpander twoEqHypergraph 3 2 := ⟨by decide, by decide⟩
  exact ⟨decisionTree_gauge_indistinguishable hExp b dt (by decide),
    incidence_gauge_indistinguishable hExp b qt (by decide) inc⟩

/-! ### 4. Concrete `xorCNF` and positive-depth lower bounds at `n = 2 ^ 41` -/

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

/-- Non-vacuous, positive-depth instantiation of `bot_threeLin_adaptive_lower` at `n = 2 ^ 41`
over `ℤ`: certifies `3 * 2 ^ 41 ≤ m ∧ m ≤ 4 * 2 ^ 41` and rules out all adaptive testers of depth
`≤ 1` (`2 ^ 40 * (1 + 1) = 2 ^ 41`). -/
example :
    ∃ (m : ℕ) (H : Fin m → Finset (Fin (2 ^ 41))) (b : Fin m → Bool),
      3 * 2 ^ 41 ≤ m ∧ m ≤ 4 * 2 ^ 41 ∧
      IsSevenFourthsExpander H 2 12 ∧
      (Cslib.Logic.PL.xorCNF H b).length = 4 * m ∧
      (∀ j : Fin (2 ^ 41), (Cslib.Logic.PL.xorCNF H b).occurrences j ≤ 48) ∧
      ∀ {S : Type} (supp : Finset S) (w : S → ℤ) (t : S → Cslib.DecisionTree (Fin m) Bool),
        (∀ s ∈ supp, (t s).depth ≤ 1) →
        ¬ ((∀ c : Fin m → Bool, (∃ x, ∀ e, Cslib.parityOn (H e) x = c e) →
              (2 : ℤ) ≤ 3 * ∑ s ∈ supp, if (t s).eval c = true then w s else 0) ∧
           (∀ c : Fin m → Bool, (∀ x, m ≤ 10 * #{e : Fin m | c e ≠ Cslib.parityOn (H e) x}) →
              3 * (∑ s ∈ supp, if (t s).eval c = true then w s else 0) ≤ 1)) := by
  have hdiv : 2 ^ 41 / 2 ^ 40 = 2 := by norm_num
  obtain ⟨m, H, b, hm_lo, hm_hi, hH, _, hb, hlen, _, hocc, _⟩ :=
    exists_boundedDegree_expander_unsat (n := 2 ^ 41) le_rfl
  have hH2 : IsSevenFourthsExpander H 2 12 :=
    ⟨hH.1, hH.2.1, fun S hSne hSr => hH.2.2 S hSne (by omega)⟩
  refine ⟨m, H, b, hm_lo, hm_hi, hH2, hlen, hocc,
    fun supp w t hd ⟨hcomp, hsound⟩ => ?_⟩
  have hlt := bot_threeLin_adaptive_lower (K := ℤ) (n := 2 ^ 41) (d := 1)
    H b hH hb supp w t hd hcomp hsound
  omega

/-- Non-vacuous, positive-depth instantiation of `bot_threeCNF_adaptive_lower` at `n = 2 ^ 41`
over `ℚ`: certifies `12 * 2 ^ 41 ≤ φ_far.length ∧ φ_far.length ≤ 16 * 2 ^ 41` and rules out all
adaptive `QueryDecisionTree` clause testers of depth `≤ 2` (`2 ^ 41 / 2 ^ 40 = 2`). -/
example :
    ∃ (φ_far : Cslib.Logic.PL.CNF (Fin (2 ^ 41))),
      12 * 2 ^ 41 ≤ φ_far.length ∧ φ_far.length ≤ 16 * 2 ^ 41 ∧
      (∀ c ∈ φ_far, c.length = 3) ∧ (∀ j : Fin (2 ^ 41), φ_far.occurrences j ≤ 48) ∧
      (∀ x : Fin (2 ^ 41) → Bool, φ_far.length ≤ 40 * φ_far.countUnsat x) ∧
      ∀ {S : Type} (supp : Finset S) (w : S → ℚ)
        (t : S → QueryDecisionTree (Fin φ_far.length)
          (Fin 3 → Cslib.Logic.PL.Literal (Fin (2 ^ 41))) Bool),
        (∀ s ∈ supp, (t s).depth ≤ 2) →
        ¬ ((∀ (ψ : Cslib.Logic.PL.CNF (Fin (2 ^ 41))) (hψlen : ψ.length = φ_far.length),
              ψ.Satisfiable →
              ∀ (hψ3 : ∀ c ∈ ψ, c.length = 3), (∀ j, ψ.occurrences j ≤ 48) →
              (2 : ℚ) ≤ 3 * ∑ s ∈ supp, if (t s).eval (fun i j =>
                (ψ[i.val]'(i.isLt.trans_eq hψlen.symm))[j.val]'(j.isLt.trans_eq
                  (hψ3 (ψ[i.val]'(i.isLt.trans_eq hψlen.symm))
                    (List.getElem_mem (i.isLt.trans_eq hψlen.symm))).symm))
                = true then w s else 0) ∧
            (∀ (ψ : Cslib.Logic.PL.CNF (Fin (2 ^ 41))) (hψlen : ψ.length = φ_far.length)
              (hψ3 : ∀ c ∈ ψ, c.length = 3), (∀ j, ψ.occurrences j ≤ 48) →
              (∀ x, ψ.length ≤ 40 * ψ.countUnsat x) →
              3 * (∑ s ∈ supp, if (t s).eval (fun i j =>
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
