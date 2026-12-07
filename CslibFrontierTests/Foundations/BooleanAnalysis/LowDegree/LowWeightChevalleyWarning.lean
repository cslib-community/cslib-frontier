/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.LowWeightChevalleyWarning

/-!
# Tests for Warning's Second Theorem and Low-Weight Chevalley–Warning over `𝔽₂`

Exercises prime-field Warning's second theorem (over `ZMod 3` and on the Boolean cube), the
Croot–Lev–Pach shift-matrix rank bound, and the low-weight Chevalley–Warning theorem around both `0`
and a nonzero solution `x₀`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.BooleanAnalysis.LowDegree.LowWeightChevalleyWarning

open Cslib Cslib.BitString Finset

/-- Prime-field Warning's second theorem over `ZMod 3`: a homogeneous quadratic
`X 0 * X 1` in `3` variables has at least `3 ^ (3 - 2) = 3` zeros in `Fin 3 → ZMod 3`. -/
example :
    3 ≤ #{v : Fin 3 → ZMod 3 | MvPolynomial.eval v (MvPolynomial.X 0 * MvPolynomial.X 1) = 0} := by
  let F : Unit → MvPolynomial (Fin 3) (ZMod 3) := fun _ => MvPolynomial.X 0 * MvPolynomial.X 1
  have hdeg : (∑ u : Unit, (F u).totalDegree) ≤ 2 := by
    simp only [F, Fintype.univ_punit, sum_singleton]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have hw := MvPolynomial.pow_sub_le_card_solutions_zmod F (x₀ := 0) (by simp [F])
  have h3 : 3 ≤ 3 ^ (Fintype.card (Fin 3) - ∑ u : Unit, (F u).totalDegree) :=
    (show 3 = 3 ^ 1 by norm_num).trans_le
      (Nat.pow_le_pow_right (by decide) (by rw [Fintype.card_fin]; omega))
  simpa [F] using h3.trans hw

/-- Shift-matrix rank of a single Boolean coordinate `x ↦ bitVal (ZMod 2) (x 0)` on `Fin 3 → Bool`
is at most `2 * #{S : Finset (Fin 3) | #S ≤ 0} = 2`. -/
example :
    Matrix.rank
      (Matrix.of fun x y : Fin 3 → Bool =>
        evalBitVal (MvPolynomial.X (0 : Fin 3)) (x + y)) ≤ 2 := by
  have h := rank_evalBitVal_addMatrix_le (r := 1) (MvPolynomial.X (R := ZMod 2) (0 : Fin 3))
    (by simp [MvPolynomial.totalDegree_X])
  have h0 : #{S : Finset (Fin 3) | #S ≤ 0} = 1 := by decide
  rw [show 1 / 2 = 0 from rfl, h0, mul_one] at h
  exact h

/-- Low-weight Chevalley–Warning with purely linear equations (`nonlinearDegree = 0`): one
homogeneous linear equation `∑ i, X i = 0` on `Fin 8 → Bool` has `D = 1`, `Δ = 0`, and
`2 ^ 2 * C(8, ≤ 0) = 4 < 9 = C(8, ≤ 1)`, so it admits a nonzero solution of Hamming weight at most
`2`, as well as a solution distinct from `fun _ => true` at Hamming distance at most `2`. -/
private noncomputable def paritySys : Unit → MvPolynomial (Fin 8) (ZMod 2) :=
  fun _ => ∑ i : Fin 8, MvPolynomial.X i

private theorem paritySys_degrees :
    cumulativeDegree paritySys ≤ 1 ∧ nonlinearDegree paritySys = 0 := by
  have hd : (paritySys ()).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun _ _ => by simp [MvPolynomial.totalDegree_X])
  refine ⟨by simpa [cumulativeDegree] using hd, ?_⟩
  simp only [nonlinearDegree, Fintype.univ_punit]
  exact sum_eq_zero fun _ hu => absurd (mem_filter.mp hu).2 (not_lt.mpr hd)

example :
    (∃ x : Fin 8 → Bool, x ≠ 0 ∧ IsCommonSolution paritySys x ∧ hammingNorm x ≤ 2) ∧
    (∃ x : Fin 8 → Bool, x ≠ (fun _ => true) ∧ IsCommonSolution paritySys x ∧
      hammingDist x (fun _ => true) ≤ 2) := by
  obtain ⟨hD, hΔ⟩ := paritySys_degrees
  have hball0 : #{S : Finset (Fin 8) | #S ≤ 0} = 1 := by decide
  have hball1 : #{S : Finset (Fin 8) | #S ≤ 1} = 9 := by
    rw [show ({S : Finset (Fin 8) | #S ≤ 1} : Finset _) =
      insert ∅ (univ.image fun i : Fin 8 => ({i} : Finset (Fin 8))) by
        ext S
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image,
          Nat.le_one_iff_eq_zero_or_eq_one, card_eq_zero, card_eq_one, eq_comm (b := S)]]
    rw [card_insert_of_notMem (by simp), card_image_of_injective _ Finset.singleton_injective,
      card_univ, Fintype.card_fin]
  have hw : 2 ^ (cumulativeDegree paritySys + 1) *
      #{S : Finset (Fin 8) | #S ≤ nonlinearDegree paritySys / 2} <
      #{S : Finset (Fin 8) | #S ≤ 2 / 2} := by
    rw [hΔ, show 0 / 2 = 0 from rfl, show 2 / 2 = 1 from rfl, hball0, hball1, mul_one]
    exact (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hD)).trans_lt (by decide)
  have hlt : cumulativeDegree paritySys < Fintype.card (Fin 8) := by
    rw [Fintype.card_fin]; omega
  have h0 : IsCommonSolution paritySys 0 := fun _ => by
    simp [paritySys, evalBitVal, show (0 : Bool) = false from rfl, bitVal]
  have h1 : IsCommonSolution paritySys (fun _ => true) := fun _ => by
    simp only [paritySys, evalBitVal, map_sum, MvPolynomial.eval_X, bitVal, sum_const, card_univ,
      Fintype.card_fin]
    decide
  exact ⟨exists_commonSolution_hammingNorm_le paritySys h0 hlt hw,
    exists_commonSolution_hammingDist_le paritySys h1 hlt hw⟩

end CslibFrontierTests.Foundations.BooleanAnalysis.LowDegree.LowWeightChevalleyWarning
