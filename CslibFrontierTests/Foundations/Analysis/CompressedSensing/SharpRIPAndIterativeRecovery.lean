/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Analysis.CompressedSensing.SharpRIPAndIterativeRecovery
public import CslibFrontier.Init
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for `CslibFrontier.Foundations.Analysis.CompressedSensing.SharpRIPAndIterativeRecovery`

Strict zero-`Complex` (`assert_not_exists Complex`) witness suite exercising all 11 public
theorems of `SharpRIPAndIterativeRecovery` on concrete non-vacuous instances:
* `3 × 4` simplex ETF (`δ₂ = 1 / 3 < 1 / √2`) exercising `HasRIP.mono`,
  `HasRIP.restricted_adj_sub_le`, `HasRIP.restricted_adj_noise_le`, `cai_zhang_rip_robustNSP`,
  `cai_zhang_exact_basisPursuit`, and `cai_zhang_noisy_basisPursuit_l2` (plus the `s = 0`
  boundary for `cai_zhang_rip_robustNSP`);
* fractional vector `![1, 1/2, -1/2, 0] ∈ B₁(2) ∩ B_∞(1)` and the `k = 0` boundary exercising
  `exists_sparse_polytope_convex_comb`;
* `3 × 4` (`s = 1`) and `7 × 8` (`s = 2`) Davies–Gribonval exact `1 / √2` and strict
  `1 / √2 + 1 / 10` failure witnesses;
* non-orthogonal `5 × 6` `IHT` contraction (`δ₃ = 2 / 5 < 1 / 2`) at `t = 3` and `11 × 12`
  `CoSaMP` contraction (`δ₄ = 3 / 11`, `2 δ₄² + 3 δ₄ < 1`) at `t = 2`.
-/

assert_not_exists Complex

public section

namespace CslibFrontierTests.Foundations.Analysis.CompressedSensing.SharpRIPAndIterativeRecovery

open Finset Cslib.CompressedSensing
open scoped BigOperators

private lemma simplex2_hasRIP2 : HasRIP (simplexSensingMatrix 2) 2 (1 / 3) := by
  set A := simplexSensingMatrix 2
  obtain ⟨hunit, hμ, _, _, _⟩ := simplexSensingMatrix_sharp_failure (s := 2) (by decide)
  have hμ_val : mutualCoherence A = 1 / 3 := by
    have hnum : 2 * ((2 : ℕ) : ℝ) - 1 = 3 := by norm_num
    simpa only [A, hnum] using hμ
  have h := hasRIP_of_mutualCoherence (s := 2) hunit (by decide)
  have hc : ((2 : ℕ) - 1 : ℝ) * mutualCoherence A = 1 / 3 := by
    rw [hμ_val]
    norm_num
  change HasRIP A 2 (((2 : ℕ) - 1 : ℝ) * mutualCoherence A) at h
  rwa [hc] at h

private lemma one_third_lt_inv_sqrt_two : (1 / 3 : ℝ) < 1 / Real.sqrt 2 := by
  have hrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [lt_div_iff₀ hrt]
  have hlt : Real.sqrt 2 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-! ### 1. RIP monotonicity, restricted-adjoint bounds, and Cai–Zhang `1 / √2` recovery -/

/-- Concrete `3 × 4` simplex ETF (`δ₂ = 1 / 3`) exercising `HasRIP.mono`,
`HasRIP.restricted_adj_sub_le`, and `HasRIP.restricted_adj_noise_le`. -/
theorem witness_restricted_adjoint_etf :
    let A := simplexSensingMatrix 2
    let x : Fin 4 → ℝ := ![2, 0, 0, 0]
    let e : Fin 3 → ℝ := ![1, 0, 0]
    HasRIP A 1 (1 / 2) ∧
      l2Norm (restrictSupport {0, 1} (x - A.transpose.mulVec (A.mulVec x))) ≤
        (1 / 3) * l2Norm x ∧
      l2Norm (restrictSupport {0, 1} (A.transpose.mulVec e)) ≤
        Real.sqrt (1 + 1 / 3) * l2Norm e := by
  dsimp only
  let A := simplexSensingMatrix 2
  let x : Fin 4 → ℝ := ![2, 0, 0, 0]
  let e : Fin 3 → ℝ := ![1, 0, 0]
  have hrip2 := simplex2_hasRIP2
  have hW : ∃ W : Finset (Fin 4), W.card ≤ 2 ∧ ({0, 1} : Finset (Fin 4)) ⊆ W ∧
      ∀ j : Fin 4, j ∉ W → x j = 0 := by
    refine ⟨{0, 1}, by decide, Finset.Subset.refl _, fun j hj => ?_⟩
    match j with
    | ⟨0, _⟩ => exact absurd (by decide : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))) hj
    | ⟨1, _⟩ => exact absurd (by decide : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))) hj
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  exact ⟨hrip2.mono (by decide) (by norm_num),
    hrip2.restricted_adj_sub_le {0, 1} x hW,
    hrip2.restricted_adj_noise_le (by decide) e⟩

/-- Concrete `3 × 4` simplex ETF (`δ₂ = 1 / 3 < 1 / √2`) exercising `cai_zhang_rip_robustNSP`
(at `s = 0` and `s = 1`), `cai_zhang_exact_basisPursuit`, and `cai_zhang_noisy_basisPursuit_l2`. -/
theorem witness_cai_zhang_etf :
    let A := simplexSensingMatrix 2
    let x : Fin 4 → ℝ := ![2, 0, 0, 0]
    HasRobustNSP A 0 (caiZhangRho (1 / 3)) (caiZhangTau (1 / 3)) ∧
      HasRobustNSP A 1 (caiZhangRho (1 / 3)) (caiZhangTau (1 / 3)) ∧
      (∀ xHat, IsBasisPursuitSol A (A.mulVec x) xHat → xHat = x) ∧
      (∀ xHat, IsNoisyBasisPursuitSol A (A.mulVec x) 0 xHat →
        let ρ := caiZhangRho (1 / 3)
        let τ := caiZhangTau (1 / 3)
        l2Norm (xHat - x) ≤
          (1 + 2 * ρ) * (1 + ρ) / ((1 - ρ) * Real.sqrt 1) * bestSparseErrL1 1 x +
            2 * (2 + ρ) / (1 - ρ) * τ * 0 ∧
        l1Norm (xHat - x) ≤
          2 * (1 + ρ) / (1 - ρ) * bestSparseErrL1 1 x +
            4 * τ * Real.sqrt 1 / (1 - ρ) * 0) := by
  dsimp only
  let A := simplexSensingMatrix 2
  let x : Fin 4 → ℝ := ![2, 0, 0, 0]
  have hrip2 := simplex2_hasRIP2
  have hδlt := one_third_lt_inv_sqrt_two
  have hsp1 : IsSparse 1 x := by
    refine ⟨{0}, by decide, fun j hj => ?_⟩
    match j with
    | ⟨0, _⟩ => exact absurd (by decide : (0 : Fin 4) ∈ ({0} : Finset (Fin 4))) hj
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  have hx0 : l2Norm (A.mulVec x - A.mulVec x) ≤ 0 := by
    rw [sub_self, (l2Norm_eq_zero_iff 0).mpr rfl]
  refine ⟨cai_zhang_rip_robustNSP (s := 0) (hrip2.mono (by decide) le_rfl) hδlt,
    cai_zhang_rip_robustNSP (s := 1) hrip2 hδlt,
    fun xHat hsol => cai_zhang_exact_basisPursuit (s := 1) hrip2 hδlt hsp1 hsol,
    fun xHat hsol => ?_⟩
  simpa only [Nat.cast_one] using
    cai_zhang_noisy_basisPursuit_l2 (s := 1) (by decide) hrip2 hδlt hx0 hsol

/-! ### 2. Sparse polytope decomposition witnesses (`k = 2` fractional and `k = 0` boundary) -/

/-- Concrete fractional vector `![1, 1 / 2, -1 / 2, 0] ∈ B₁(2) ∩ B_∞(1)` exercising
`exists_sparse_polytope_convex_comb`. -/
theorem witness_sparse_polytope_convex_comb :
    let v : Fin 4 → ℝ := ![1, 1 / 2, -1 / 2, 0]
    ∃ (L : ℕ) (lam : Fin L → ℝ) (u : Fin L → Fin 4 → ℝ),
      (∀ ℓ, 0 ≤ lam ℓ) ∧
      (∑ ℓ : Fin L, lam ℓ) = 1 ∧
      (∑ ℓ : Fin L, lam ℓ • u ℓ) = v ∧
      ∀ ℓ : Fin L,
        IsSparse 2 (u ℓ) ∧
          (∀ j : Fin 4, u ℓ j = 0 ∨ u ℓ j = 1 ∨ u ℓ j = -1) ∧
          l2NormSq (u ℓ) ≤ 2 := by
  dsimp only
  let v : Fin 4 → ℝ := ![1, 1 / 2, -1 / 2, 0]
  have hl1 : l1Norm v ≤ ((2 : ℕ) : ℝ) * 1 := by
    simp only [l1Norm, Fin.sum_univ_four, v]
    norm_num
  have hlinf : ∀ j : Fin 4, |v j| ≤ 1 := fun j => by
    match j with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp only [v]
      norm_num
  obtain ⟨L, lam, u, h0, h1, hsum, hok⟩ :=
    exists_sparse_polytope_convex_comb (k := 2) (β := 1)
      Finset.univ v (fun j hj => absurd (Finset.mem_univ j) hj) hl1 hlinf
  refine ⟨L, lam, u, h0, h1, hsum, fun ℓ => ?_⟩
  obtain ⟨hsp, _, hval, hl2⟩ := hok ℓ
  exact ⟨hsp, hval, by simpa only [Nat.cast_ofNat, one_pow, mul_one] using hl2⟩

/-- Degenerate `k = 0` boundary witness for `exists_sparse_polytope_convex_comb`. -/
theorem witness_sparse_polytope_zero :
    ∃ (L : ℕ) (lam : Fin L → ℝ) (u : Fin L → Fin 2 → ℝ),
      (∀ ℓ, 0 ≤ lam ℓ) ∧ (∑ ℓ : Fin L, lam ℓ) = 1 ∧
      (∑ ℓ : Fin L, lam ℓ • u ℓ) = 0 ∧ ∀ ℓ, IsSparse 0 (u ℓ) := by
  have hl1 : l1Norm (0 : Fin 2 → ℝ) ≤ ((0 : ℕ) : ℝ) * 1 := by
    rw [(l1Norm_eq_zero_iff 0).mpr rfl]
    norm_num
  obtain ⟨L, lam, u, h0, h1, hsum, hok⟩ :=
    exists_sparse_polytope_convex_comb (k := 0) (β := 1) Finset.univ (0 : Fin 2 → ℝ)
      (fun _ _ => rfl) hl1 (fun _ => by simp only [Pi.zero_apply, abs_zero]; norm_num)
  exact ⟨L, lam, u, h0, h1, hsum, fun ℓ => (hok ℓ).1⟩

/-! ### 3. Davies–Gribonval exact `1 / √2` and perturbed `1 / √2 + ε` counterexample witnesses -/

/-- Concrete `s = 1` (`3 × 4`) and `s = 2` (`7 × 8`) exact `δ_{2s} = 1 / √2` and strict
`δ_{2s} = 1 / √2 + 1 / 10` counterexamples exercising `daviesGribonvalMatrix_sharp_failure` and
`daviesGribonvalPerturbed_strict_failure`. -/
theorem witness_davies_gribonval_counterexamples :
    (HasRIP (daviesGribonvalMatrix 1) 2 (1 / Real.sqrt 2) ∧
      (∀ δ : ℝ, δ < 1 / Real.sqrt 2 → ¬ HasRIP (daviesGribonvalMatrix 1) 2 δ) ∧
      ¬ HasNullSpaceProperty (daviesGribonvalMatrix 1) 1) ∧
    (HasRIP (daviesGribonvalMatrix 2) 4 (1 / Real.sqrt 2) ∧
      (∀ δ : ℝ, δ < 1 / Real.sqrt 2 → ¬ HasRIP (daviesGribonvalMatrix 2) 4 δ) ∧
      ¬ HasNullSpaceProperty (daviesGribonvalMatrix 2) 2) ∧
    (HasRIP (daviesGribonvalShifted 1 (min 1 ((1 / 10 : ℝ) / 4))) 2 (1 / Real.sqrt 2 + 1 / 10) ∧
      ∃ x z : Fin 4 → ℝ,
        IsSparse 1 x ∧ x ≠ 0 ∧
          (daviesGribonvalShifted 1 (min 1 ((1 / 10 : ℝ) / 4))).mulVec z =
            (daviesGribonvalShifted 1 (min 1 ((1 / 10 : ℝ) / 4))).mulVec x ∧
          l1Norm z < l1Norm x ∧
          ¬ IsBasisPursuitSol (daviesGribonvalShifted 1 (min 1 ((1 / 10 : ℝ) / 4)))
            ((daviesGribonvalShifted 1 (min 1 ((1 / 10 : ℝ) / 4))).mulVec x) x) := by
  obtain ⟨hrip1, htight1, hnot1, _⟩ := daviesGribonvalMatrix_sharp_failure (s := 1) (by decide)
  obtain ⟨hrip2, htight2, hnot2, _⟩ := daviesGribonvalMatrix_sharp_failure (s := 2) (by decide)
  obtain ⟨hripP, x, z, hsp, hne, hAz, hlt, hnotBP⟩ :=
    daviesGribonvalPerturbed_strict_failure (s := 1) (by decide) (by norm_num : (0 : ℝ) < 1 / 10)
  exact ⟨⟨hrip1, htight1, hnot1⟩, ⟨hrip2, htight2, hnot2⟩,
    ⟨hripP, x, z, hsp, hne, hAz, hlt, hnotBP⟩⟩

/-! ### 4. Non-orthogonal IHT and CoSaMP finite-step geometric contraction witnesses -/

/-- Non-orthogonal `5 × 6` simplex ETF (`δ₃ = 2 / 5 < 1 / 2`) exercising `ihtIter_contraction`
at `t = 3`. -/
theorem witness_iht_contraction :
    let A₃ := simplexSensingMatrix 3
    let x₃ : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
    IsSparse 1 (ihtIter A₃ (A₃.mulVec x₃) 1 3) ∧
      l2Norm (ihtIter A₃ (A₃.mulVec x₃) 1 3 - x₃) ≤
        (2 * (2 / 5 : ℝ)) ^ 3 * l2Norm x₃ +
          2 * Real.sqrt (1 + 2 / 5) / (1 - 2 * (2 / 5)) * 0 := by
  dsimp only
  let A₃ := simplexSensingMatrix 3
  let x₃ : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
  obtain ⟨hunit3, hμ3, _, _, _⟩ := simplexSensingMatrix_sharp_failure (s := 3) (by decide)
  have hrip3 : HasRIP A₃ 3 (2 / 5) := by
    have h := hasRIP_of_mutualCoherence (s := 3) hunit3 (by decide)
    have hc : ((3 : ℕ) - 1 : ℝ) * mutualCoherence A₃ = 2 / 5 := by
      rw [hμ3]
      norm_num
    change HasRIP A₃ 3 (((3 : ℕ) - 1 : ℝ) * mutualCoherence A₃) at h
    rwa [hc] at h
  have hsp3 : IsSparse 1 x₃ := by
    refine ⟨{0}, by decide, fun j hj => ?_⟩
    match j with
    | ⟨0, _⟩ => exact absurd (by decide : (0 : Fin 6) ∈ ({0} : Finset (Fin 6))) hj
    | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
  have he3 : l2Norm (A₃.mulVec x₃ - A₃.mulVec x₃) ≤ 0 := by
    rw [sub_self, (l2Norm_eq_zero_iff 0).mpr rfl]
  exact ihtIter_contraction (s := 1) hrip3 (by norm_num) hsp3 he3 3

/-- Non-orthogonal `11 × 12` simplex ETF (`δ₄ = 3 / 11`, `2 δ₄² + 3 δ₄ < 1`) exercising
`cosampIter_contraction` at `t = 2`. -/
theorem witness_cosamp_contraction :
    let A₆ := simplexSensingMatrix 6
    let x₆ : Fin 12 → ℝ := fun j => if j = 0 then 1 else 0
    IsSparse 1 (cosampIter A₆ (A₆.mulVec x₆) 1 2) ∧
      0 ≤ cosampRho (3 / 11) ∧ cosampRho (3 / 11) < 1 ∧
      l2Norm (cosampIter A₆ (A₆.mulVec x₆) 1 2 - x₆) ≤
        (cosampRho (3 / 11)) ^ 2 * l2Norm x₆ +
          cosampNoiseStep (3 / 11) / (1 - cosampRho (3 / 11)) * 0 := by
  dsimp only
  let A₆ := simplexSensingMatrix 6
  let x₆ : Fin 12 → ℝ := fun j => if j = 0 then 1 else 0
  obtain ⟨hunit6, hμ6, _, _, _⟩ := simplexSensingMatrix_sharp_failure (s := 6) (by decide)
  have hrip4 : HasRIP A₆ 4 (3 / 11) := by
    have h := hasRIP_of_mutualCoherence (s := 4) hunit6 (by decide)
    have hc : ((4 : ℕ) - 1 : ℝ) * mutualCoherence A₆ = 3 / 11 := by
      rw [hμ6]
      norm_num
    change HasRIP A₆ 4 (((4 : ℕ) - 1 : ℝ) * mutualCoherence A₆) at h
    rwa [hc] at h
  have hsp6 : IsSparse 1 x₆ :=
    ⟨{0}, by decide, fun j hj => by
      have hne : j ≠ 0 := fun h => hj (by rw [h]; exact Finset.mem_singleton_self 0)
      simp only [x₆, ite_eq_right hne]⟩
  have he6 : l2Norm (A₆.mulVec x₆ - A₆.mulVec x₆) ≤ 0 := by
    rw [sub_self, (l2Norm_eq_zero_iff 0).mpr rfl]
  exact cosampIter_contraction (s := 1) hrip4 (by norm_num) hsp6 he6 2

end CslibFrontierTests.Foundations.Analysis.CompressedSensing.SharpRIPAndIterativeRecovery
