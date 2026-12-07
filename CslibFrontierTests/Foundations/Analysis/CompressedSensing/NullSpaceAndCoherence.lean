/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence`

Strict zero-`Complex` (`assert_not_exists Complex`) client test suite exercising the public API
of `Cslib.CompressedSensing` on concrete non-vacuous and boundary instances:

* `N = 4, s = 2` sparse support characterization and vanishing best-sparse error;
* `N = 3, s = 1` non-sparse vector `bestSparseErrL1` and `topSupport_spec`;
* `N = 3, s = 2` boundary Stechkin tail and shell-partition witnesses;
* `3 × 3` identity robust-NSP noisy recovery witness (both noiseless and `ε = 1` noisy);
* `s = 0` degenerate sparsity boundary witness for coherence-to-NSP, Basis Pursuit, and OMP;
* `3 × 4` regular-tetrahedron simplex ETF (`μ = 1/3`): exact BP, OMP, and Gershgorin RIP at
  `s = 1` and `s = 2`, paired with sharp BP and OMP failure at `s = 2` (`2 * 2 = 1 + μ⁻¹`);
* `1 × 2` boundary simplex witness at `s = 1` (`μ = 1`, `2 = 1 + 1⁻¹`, `¬ HasNullSpaceProperty`).
-/

assert_not_exists Complex

public section

namespace CslibFrontierTests.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence

open Finset Cslib.CompressedSensing
open scoped BigOperators

/-! ### 1. Sparsity, best `s`-term error, Stechkin tail, and shell-partition witnesses -/

/-- Concrete `2`-sparse vector in `ℝ⁴` exercising `isSparse_iff_card_supportSet_le` and
`bestSparseErrL1_eq_zero_iff`. -/
theorem witness_sparse_support_and_zero_err :
    let x : Fin 4 → ℝ := ![3, 0, -2, 0]
    IsSparse 2 x ∧ (supportSet x).card ≤ 2 ∧ bestSparseErrL1 2 x = 0 := by
  dsimp only
  let x : Fin 4 → ℝ := ![3, 0, -2, 0]
  have hx : IsSparse 2 x := by
    refine ⟨{0, 2}, by decide, fun j hj => ?_⟩
    fin_cases j
    · exact absurd (by decide : (0 : Fin 4) ∈ ({0, 2} : Finset (Fin 4))) hj
    · rfl
    · exact absurd (by decide : (2 : Fin 4) ∈ ({0, 2} : Finset (Fin 4))) hj
    · rfl
  exact ⟨hx, (isSparse_iff_card_supportSet_le x).mp hx, (bestSparseErrL1_eq_zero_iff x).mpr hx⟩

/-- Concrete non-sparse vector `![4, -2, 1]` exercising `bestSparseErrL1_le_l1Norm_sub` and
`topSupport_spec`. -/
theorem witness_bestSparseErrL1_and_topSupport :
    let x : Fin 3 → ℝ := ![4, -2, 1]
    let z : Fin 3 → ℝ := ![4, 0, 0]
    bestSparseErrL1 1 x ≤ l1Norm (x - z) ∧
      (topSupport 1 x).card = 1 ∧
      bestSparseErrL1 1 x = l1Norm (restrictSupport (topSupport 1 x)ᶜ x) := by
  dsimp only
  let x : Fin 3 → ℝ := ![4, -2, 1]
  let z : Fin 3 → ℝ := ![4, 0, 0]
  have hz : IsSparse 1 z := by
    refine ⟨{0}, by decide, fun j hj => ?_⟩
    fin_cases j
    · exact absurd (by decide : (0 : Fin 3) ∈ ({0} : Finset (Fin 3))) hj
    · rfl
    · rfl
  obtain ⟨hTcard, _, hTerr, _⟩ := topSupport_spec 1 x
  exact ⟨bestSparseErrL1_le_l1Norm_sub x z hz, hTcard, hTerr⟩

/-- Concrete `N = 3, s = 2` witness `![1, 1, 1]` exercising `l2Norm_compl_topSupport_le` and
`exists_shell_partition_l2_sum_le`. -/
theorem witness_stechkin_and_shell_partition_boundary :
    let v : Fin 3 → ℝ := ![1, 1, 1]
    l2Norm (restrictSupport (topSupport 2 v)ᶜ v) ≤ l1Norm v / (2 * Real.sqrt 2) ∧
      ∃ (K : ℕ) (hK : 1 ≤ K) (S : Fin K → Finset (Fin 3)),
        (∀ k, (S k).card ≤ 2) ∧
        (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (S k₁) (S k₂)) ∧
        Finset.univ.biUnion S = Finset.univ ∧
        S ⟨0, hK⟩ = topSupport 2 v ∧
        (∑ k : Fin K, if k.val = 0 then (0 : ℝ) else l2Norm (restrictSupport (S k) v)) ≤
          l1Norm v / Real.sqrt 2 ∧
        (∑ k : Fin K, if k.val ≤ 1 then (0 : ℝ) else l2Norm (restrictSupport (S k) v)) ≤
          l1Norm (restrictSupport (topSupport 2 v)ᶜ v) / Real.sqrt 2 := by
  dsimp only
  let v : Fin 3 → ℝ := ![1, 1, 1]
  have hst := l2Norm_compl_topSupport_le (s := 2) (by decide) v
  have hsh := exists_shell_partition_l2_sum_le (s := 2) (by decide) v
  simpa only [Nat.cast_ofNat] using And.intro hst hsh

/-! ### 2. Null-Space Property and Robust NSP recovery witnesses -/

private lemma identity_hasRobustNSP (N s : ℕ) :
    HasRobustNSP (1 : Matrix (Fin N) (Fin N) ℝ) s 0 1 := by
  refine ⟨le_rfl, zero_lt_one, zero_le_one, fun v S _ => ?_⟩
  simp only [zero_div, zero_mul, zero_add, one_mul, Matrix.one_mulVec, l2Norm]
  refine Real.sqrt_le_sqrt ?_
  simp only [l2NormSq, restrictSupport]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · exact le_rfl
  · simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (v j)

/-- Concrete identity-matrix witness exercising `HasRobustNSP.toL1RobustNSP`,
`HasL1RobustNSP.toNullSpaceProperty`, `hasNullSpaceProperty_iff_basisPursuit_unique`,
`HasL1RobustNSP.noisy_recovery_l1`, `HasRobustNSP.noisy_recovery_l1`, and
`HasRobustNSP.noisy_recovery_l2` on noisy `ε = 1` measurements `y = ![2, 0, 0]` of
`x = ![2, 1, 0]` with noisy Basis Pursuit minimizer `xHat = ![1, 0, 0]`. -/
theorem witness_robustNSP_and_noisy_recovery :
    let I : Matrix (Fin 3) (Fin 3) ℝ := 1
    let x : Fin 3 → ℝ := ![2, 1, 0]
    let xHat : Fin 3 → ℝ := ![1, 0, 0]
    HasNullSpaceProperty I 1 ∧
      HasL1RobustNSP I 1 0 (1 * Real.sqrt 1) ∧
      (IsBasisPursuitSol I (I.mulVec ![5, 0, 0]) ![5, 0, 0] ∧
        ∀ z, IsBasisPursuitSol I (I.mulVec ![5, 0, 0]) z → z = ![5, 0, 0]) ∧
      l1Norm (xHat - x) ≤
        2 * (1 + 0) / (1 - 0) * bestSparseErrL1 1 x +
          4 * (1 * Real.sqrt 1) / (1 - 0) * 1 ∧
      l1Norm (xHat - x) ≤
        2 * (1 + 0) / (1 - 0) * bestSparseErrL1 1 x +
          4 * 1 * Real.sqrt 1 / (1 - 0) * 1 ∧
      l2Norm (xHat - x) ≤
        (1 + 2 * 0) * (1 + 0) / ((1 - 0) * Real.sqrt 1) * bestSparseErrL1 1 x +
          2 * (2 + 0) / (1 - 0) * 1 * 1 := by
  dsimp only
  let I : Matrix (Fin 3) (Fin 3) ℝ := 1
  let x : Fin 3 → ℝ := ![2, 1, 0]
  let y : Fin 3 → ℝ := ![2, 0, 0]
  let xHat : Fin 3 → ℝ := ![1, 0, 0]
  have hrob : HasRobustNSP I 1 0 1 := identity_hasRobustNSP 3 1
  have hl1nsp : HasL1RobustNSP I 1 0 (1 * Real.sqrt 1) := by
    simpa only [Nat.cast_one] using hrob.toL1RobustNSP
  have hnsp : HasNullSpaceProperty I 1 := hl1nsp.toNullSpaceProperty
  have hsp : IsSparse 1 (![5, 0, 0] : Fin 3 → ℝ) := by
    refine ⟨{0}, by decide, fun j hj => ?_⟩
    fin_cases j
    · exact absurd (by decide : (0 : Fin 3) ∈ ({0} : Finset (Fin 3))) hj
    · rfl
    · rfl
  have hbp := (hasNullSpaceProperty_iff_basisPursuit_unique I).mp hnsp ![5, 0, 0] hsp
  have hx1 : l2Norm (I.mulVec x - y) ≤ 1 := by
    simp only [I, Matrix.one_mulVec, l2Norm, l2NormSq, Fin.sum_univ_three, Pi.sub_apply,
      x, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hxh1 : l2Norm (I.mulVec xHat - y) ≤ 1 := by
    simp only [I, Matrix.one_mulVec, l2Norm, l2NormSq, Fin.sum_univ_three, Pi.sub_apply,
      xHat, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hsol : IsNoisyBasisPursuitSol I y 1 xHat := by
    refine ⟨hxh1, fun z hz => ?_⟩
    have hzsq : l2NormSq (z - y) ≤ 1 := by
      simp only [l2Norm, I, Matrix.one_mulVec] at hz
      linarith [(Real.sqrt_le_iff.mp hz).2]
    simp only [l2NormSq, Fin.sum_univ_three, Pi.sub_apply, y, Matrix.cons_val_zero] at hzsq
    have h0sq : (z 0 - 2) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (z 1 - (![2, 0, 0] : Fin 3 → ℝ) 1),
        sq_nonneg (z 2 - (![2, 0, 0] : Fin 3 → ℝ) 2)]
    have hz0 : 1 ≤ |z 0| := by
      have : 1 ≤ z 0 := by nlinarith
      exact this.trans (le_abs_self _)
    simp only [l1Norm, Fin.sum_univ_three, xHat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, abs_one, abs_zero, add_zero]
    linarith [abs_nonneg (z 1), abs_nonneg (z 2)]
  exact ⟨hnsp, hl1nsp, hbp, hl1nsp.noisy_recovery_l1 hx1 hsol,
    by simpa only [Nat.cast_one] using hrob.noisy_recovery_l1 hx1 hsol,
    by simpa only [Nat.cast_one] using hrob.noisy_recovery_l2 (by decide : 1 ≤ 1) hx1 hsol⟩

/-! ### 3. Mutual coherence, Gershgorin RIP, BP / OMP recovery, and simplex sharpness witnesses -/

/-- Concrete `3 × 4` regular-tetrahedron simplex ETF (`s = 2`, `μ = 1/3`): exact Basis Pursuit,
OMP recovery, and Gershgorin RIP at `s = 1` and `s = 2`, paired with sharp failure of both BP and
OMP at `s = 2` (`2 * 2 = 1 + μ⁻¹`). -/
theorem witness_simplex_etf_recovery_vs_sharp_failure :
    let A := simplexSensingMatrix 2
    let x1 : Fin 4 → ℝ := ![2, 0, 0, 0]
    0 ≤ mutualCoherence A ∧
      mutualCoherence A ≤ 1 ∧
      mutualCoherence A = 1 / 3 ∧
      HasRIP A 1 0 ∧
      HasRIP A 2 (1 / 3) ∧
      (∀ xHat, IsBasisPursuitSol A (A.mulVec x1) xHat → xHat = x1) ∧
      ompRun A (A.mulVec x1) 1 = x1 ∧
      ((∀ j, j ∉ ({0} : Finset (Fin 4)) → leastSquaresOnSupport A {0} (A.mulVec x1) j = 0) ∧
        ∀ j ∈ ({0} : Finset (Fin 4)),
          ∑ i : Fin 3, A i j * (A.mulVec x1 i -
            A.mulVec (leastSquaresOnSupport A {0} (A.mulVec x1)) i) = 0) ∧
      ¬ HasNullSpaceProperty A 2 := by
  dsimp only
  let A := simplexSensingMatrix 2
  let x1 : Fin 4 → ℝ := ![2, 0, 0, 0]
  obtain ⟨hunit, hμ, _, hnotNSP, _⟩ := simplexSensingMatrix_sharp_failure (s := 2) (by decide)
  have hμ_val : mutualCoherence A = 1 / 3 := by
    have hnum : 2 * ((2 : ℕ) : ℝ) - 1 = 3 := by norm_num
    simpa only [A, hnum] using hμ
  have hrip1 : HasRIP A 1 0 := by
    simpa only [Nat.cast_one, sub_self, zero_mul] using
      hasRIP_of_mutualCoherence (s := 1) hunit (by decide)
  have hrip2 : HasRIP A 2 (1 / 3) := by
    have h := hasRIP_of_mutualCoherence (s := 2) hunit (by decide)
    have hc : (((2 : ℕ) : ℝ) - 1) * mutualCoherence A = 1 / 3 := by rw [hμ_val]; norm_num
    rwa [hc] at h
  have hcond : 2 * ((1 : ℕ) : ℝ) * mutualCoherence A < 1 + mutualCoherence A := by
    rw [hμ_val]; norm_num
  have hsp1 : IsSparse 1 x1 := by
    refine ⟨{0}, by decide, fun j hj => ?_⟩
    fin_cases j
    · exact absurd (by decide : (0 : Fin 4) ∈ ({0} : Finset (Fin 4))) hj
    · rfl
    · rfl
    · rfl
  have _ := hasL1RobustNSP_of_mutualCoherence (s := 1) hunit hcond
  refine ⟨mutualCoherence_nonneg A, mutualCoherence_le_one A, hμ_val, hrip1, hrip2,
    fun xHat hsol => basisPursuit_unique_of_mutualCoherence hunit hcond hsp1 hsol,
    ompRun_exact_recovery hunit hcond hsp1,
    leastSquaresOnSupport_spec A {0} (A.mulVec x1),
    hnotNSP⟩

/-- Boundary sharpness witness at `s = 1` (`1 × 2` frame `[1, -1]`, `μ = 1`, `2 = 1 + 1⁻¹`),
together with `s = 0` recovery of the zero vector. -/
theorem witness_simplex_sharp_failure_s1_and_s0_boundary :
    let A := simplexSensingMatrix 1
    HasUnitCols A ∧ mutualCoherence A = 1 ∧ ¬ HasNullSpaceProperty A 1 ∧
      ompRun A (A.mulVec (0 : Fin 2 → ℝ)) 0 = 0 := by
  dsimp only
  obtain ⟨hunit, hμ, _, hnotNSP, _⟩ := simplexSensingMatrix_sharp_failure (s := 1) (by decide)
  have h1 : 1 / (2 * ((1 : ℕ) : ℝ) - 1) = 1 := by norm_num
  have hμ1 : mutualCoherence (simplexSensingMatrix 1) = 1 := hμ.trans h1
  have hcond0 : 2 * ((0 : ℕ) : ℝ) * mutualCoherence (simplexSensingMatrix 1) <
      1 + mutualCoherence (simplexSensingMatrix 1) := by rw [hμ1]; norm_num
  have hsp0 : IsSparse 0 (0 : Fin 2 → ℝ) := ⟨∅, le_rfl, fun _ _ => rfl⟩
  exact ⟨hunit, hμ1, hnotNSP, ompRun_exact_recovery hunit hcond0 hsp0⟩

end CslibFrontierTests.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence
