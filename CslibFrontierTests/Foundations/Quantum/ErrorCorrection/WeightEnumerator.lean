/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.ErrorCorrection.WeightEnumerator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Client Witnesses for `WeightEnumerator`

Concrete finite-dimensional witnesses exercising `Polynomial.krawtchoukPoly`,
`trace_weylHeisenberg`, `shorLaflammeA`, `shorLaflammeB`, `quantumMacWilliams_krawtchouk`,
`quantumMacWilliams_transform`, `shorLaflamme_ineq`, and `hasDistance_iff_weightEnumerator_eq` on
the trivial `[[1, 2, 1]]` code.
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.ErrorCorrection.WeightEnumerator

open Cslib.Quantum.ErrorCorrection Matrix Finset

/-- Concrete values of the `4`-ary Krawtchouk polynomial `K_k(1; 2, 4)` matching
`(x + 3 y)(x - y) = x^2 + 2 x y - 3 y^2`. -/
theorem krawtchoukPoly_four_two_one :
    (Polynomial.krawtchoukPoly ℝ 4 2 0).eval (1 : ℝ) = 1 ∧
      (Polynomial.krawtchoukPoly ℝ 4 2 1).eval (1 : ℝ) = 2 ∧
      (Polynomial.krawtchoukPoly ℝ 4 2 2).eval (1 : ℝ) = -3 := by
  have h1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
  rw [h1, Polynomial.eval_krawtchoukPoly_natCast (4 : ℝ) (by omega : (1 : ℕ) ≤ 2) 0,
    Polynomial.eval_krawtchoukPoly_natCast (4 : ℝ) (by omega : (1 : ℕ) ≤ 2) 1,
    Polynomial.eval_krawtchoukPoly_natCast (4 : ℝ) (by omega : (1 : ℕ) ≤ 2) 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- On the trivial `[[1, 2, 1]]` full-space qubit code `P = 1`, we have `A_0 = B_0 = 1`,
`A_1 = 0`, `B_1 = 3`, strict Shor-Laflamme inequality `A_1 < B_1`, `HasDistance 1 1`, and
`¬ HasDistance 1 2` via `hasDistance_iff_weightEnumerator_eq`. -/
theorem trivial_one_qubit_code_witness :
    let P : QuditOp 1 2 := 1
    shorLaflammeA P 0 = 1 ∧ shorLaflammeB P 0 = 1 ∧
      shorLaflammeA P 1 = 0 ∧ shorLaflammeB P 1 = 3 ∧
      HasDistance P 1 ∧ ¬ HasDistance P 2 := by
  intro P
  have hP : IsCodeProjector P := ⟨isHermitian_one, Matrix.one_mul 1⟩
  have hdim : codeDim P = 2 := by
    have htr : (codeDim P : ℂ) = 2 := by
      rw [← hP.trace_eq_codeDim]
      simp [P]
    exact_mod_cast htr
  have hK : 0 < codeDim P := by omega
  have hA0 : shorLaflammeA P 0 = 1 := shorLaflammeA_zero hP hK
  have hB0 : shorLaflammeB P 0 = 1 := shorLaflammeB_zero hP hK
  have hA1 : shorLaflammeA P 1 = 0 := by
    rw [shorLaflammeA]
    have hsum : ∑ σ ∈ Finset.univ.filter (fun σ : Fin 1 → Fin 2 × Fin 2 => errorWeight σ = 1),
        ‖(weylHeisenbergN 1 2 σ * P).trace‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun σ hσ => ?_
      have hwt : errorWeight σ = 1 := (Finset.mem_filter.mp hσ).right
      have hne0 : σ 0 ≠ (0, 0) := by
        intro h0
        have hzero : σ = fun _ => (0, 0) := by
          funext i
          fin_cases i
          exact h0
        have := (errorWeight_eq_zero_iff σ).mpr hzero
        omega
      have htr : (weylHeisenbergN 1 2 σ * P).trace = 0 := by
        rw [Matrix.mul_one]
        have htr1 : (weylHeisenbergN 1 2 σ).trace =
            (weylHeisenberg 2 (σ 0).1 (σ 0).2).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, weylHeisenbergN, transversalMatrix,
            Fin.prod_univ_one]
          refine Finset.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) (fun _ => by simp)
            (fun x _ => rfl)
        rw [htr1, trace_weylHeisenberg]
        have hnot : ¬ ((σ 0).1 = 0 ∧ (σ 0).2 = 0) := fun ⟨h1, h2⟩ => hne0 (Prod.ext h1 h2)
        simp only [hnot, ite_false]
      simp [htr]
    rw [hsum, mul_zero]
  have hB1 : shorLaflammeB P 1 = 3 := by
    rw [quantumMacWilliams_krawtchouk hP hK 1]
    simp only [hdim, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hA0, hA1,
      Polynomial.krawtchoukPoly_one, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    norm_num
  have hd1 : HasDistance P 1 :=
    (hasDistance_iff_weightEnumerator_eq hP hK).mpr fun j hj => by
      have hj0 : j = 0 := by omega
      rw [hj0, hA0, hB0]
  have hnd2 : ¬ HasDistance P 2 := by
    intro hd2
    have h1 := (hasDistance_iff_weightEnumerator_eq hP hK).mp hd2 1 (by omega)
    rw [hA1, hB1] at h1
    norm_num at h1
  exact ⟨hA0, hB0, hA1, hB1, hd1, hnd2⟩

/-- Bivariate Shor-Laflamme polynomial transform on `P = 1 : QuditOp 1 2`:
`B(x, y) = x + 3 y` from `quantumMacWilliams_transform`. -/
theorem trivial_one_qubit_bivariate_transform (x y : ℝ) :
    shorLaflammeBPoly (1 : QuditOp 1 2) x y = x + 3 * y := by
  have hP : IsCodeProjector (1 : QuditOp 1 2) := ⟨isHermitian_one, Matrix.one_mul 1⟩
  have hdim : codeDim (1 : QuditOp 1 2) = 2 := by
    have htr : (codeDim (1 : QuditOp 1 2) : ℂ) = 2 := by
      rw [← hP.trace_eq_codeDim]
      simp
    exact_mod_cast htr
  have hK : 0 < codeDim (1 : QuditOp 1 2) := by omega
  obtain ⟨hA0, _, hA1, _, _, _⟩ := trivial_one_qubit_code_witness
  rw [quantumMacWilliams_transform hP hK x y, shorLaflammeAPoly]
  simp only [hdim, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hA0, hA1]
  ring

end CslibFrontierTests.Foundations.Quantum.ErrorCorrection.WeightEnumerator
