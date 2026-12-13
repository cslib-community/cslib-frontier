/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NoiseAdjustment
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coarse Exploration, Approximate Square Roots, and Definite-Operator Obstruction

Mathematical bridge from the single-step noise-adjustment primitives of
`CslibFrontier.Foundations.LinearAlgebra.Matrix.NoiseAdjustment` to the multi-epoch exploration
loop and definite-operator analysis of [AnthropicLattices2026P04], Sections 4, 5.2, and 7.1
(Definition 4.1, remark after Definition 4.2, Algorithm 5.5, Proposition 5.6, and Lemma 7.1,
pp. 17–18, 20–23, 27–28):

1. **Approximate matrix square roots (§4 Definition 4.1 and p. 18):** `Matrix.IsApproxSqrt α N Φ`
   records `α • N ≤ Φ * Φᵀ ≤ N`. Every positive-definite `N` admits `CFC.sqrt N` as an exact
   invertible witness (`Matrix.PosDef.isApproxSqrt_sqrt`), and for `0 < α` any approximate square
   root is automatically invertible (`Matrix.IsApproxSqrt.isUnit_det`) and satisfies
   `α • 1 ≤ Φᵀ * N⁻¹ * Φ ≤ 1` (`Matrix.IsApproxSqrt.inv_conj_bounds`), discharging the conditioning
   hypothesis of `Matrix.PosDef.log_det_rankOne_gain_linear`.
2. **Definite-operator obstruction to still directions (§7.1 Lemma 7.1, p. 27):** when `B` admits a
   first-order PSD expansion `Matrix.HasFirstOrderExpansion B Θ C` (`0 < C`) and `Θ` is
   `±γ`-definite, every unit vector `z` exhibits variation at least `γ² / (4 C)` at step size
   `γ / (2 C)` (`Matrix.HasFirstOrderExpansion.le_abs_rankOne_of_definite`), ruling out `2ε`-still
   unit directions whenever `γ = 3 / 4 * τ` and `ε ≤ τ² / (32 C)`
   (`Matrix.HasFirstOrderExpansion.not_still_of_definite`).
3. **Dyadic step sizing and single-step synthesis (§5.2 Algorithm 5.5 Steps 3–4, pp. 22–23):**
   `Matrix.dyadicStepBelow` selects a power of two `c ∈ (x / 2, x]` (`Matrix.dyadicStepBelow_pos`,
   `Matrix.dyadicStepBelow_bounds`). Combining finite-difference operator recovery with spectral
   stability yields `(3 / 4) τ`-definiteness of `Θ` from `τ`-definiteness of the polarization
   estimator (`Matrix.HasFirstOrderExpansion.definite_of_estimator_definite`), while a flat-step
   dyadic update simultaneously bounds function drift by `2.35 ω τ` and increases `log det N` by at
   least `0.4 ω` (`Matrix.HasFirstOrderExpansion.flatStep_bounds`).
4. **Multi-epoch exploration traces and Paper 4 parameter budget (§5.2 Proposition 5.6(b),
   pp. 22–23):** `Matrix.ExplorationTrace` tracks rank drops (basis trims), flat-direction noise
   additions inside a potential window `W`, and general PSD updates across epochs, proving the
   global round bound `n * (1 + W / g)`, cumulative drift bound `δStep * c + (n - f) * ε`, and
   advantage preservation (`Matrix.ExplorationTrace.count_and_drift_le`,
   `Matrix.ExplorationTrace.adv_gt_of_budget`). `Matrix.paper4_operator_and_step_calibration` and
   `Matrix.paper4_round_and_drift_budget` verify all seven concrete parameter inequalities of
   Algorithm 5.5 and Proposition 5.6(b).

## Main definitions

* `Matrix.IsApproxSqrt`: approximate square-root predicate `α • N ≤ Φ * Φᵀ ∧ Φ * Φᵀ ≤ N`.
* `Matrix.dyadicStepBelow`: largest power of two `2 ^ ⌊log₂ x⌋` not exceeding `x`.
* `Matrix.ExplorationState`: abstract round state `(rank, pot, potLower, baseVal)`.
* `Matrix.ExplorationTrace`: multi-epoch inductive trace of flat steps, rank trims, and PSD noise.

## Main results

* `Matrix.PosDef.isApproxSqrt_sqrt`, `Matrix.IsApproxSqrt.isUnit_det`,
  `Matrix.IsApproxSqrt.inv_conj_bounds`: existence, automatic invertibility, and inverse
  conjugation bounds `α • 1 ≤ Φᵀ * N⁻¹ * Φ ≤ 1` for approximate square roots.
* `Matrix.HasFirstOrderExpansion.le_abs_rankOne_of_definite`,
  `Matrix.HasFirstOrderExpansion.not_still_of_definite`: lower bound on rank-one variation under
  definiteness and obstruction to `2ε`-still unit directions (Lemma 7.1 core).
* `Matrix.dyadicStepBelow_pos`, `Matrix.dyadicStepBelow_bounds`,
  `Matrix.HasFirstOrderExpansion.definite_of_estimator_definite`,
  `Matrix.HasFirstOrderExpansion.flatStep_bounds`: dyadic step sizing, definite-termination
  transfer (Proposition 5.6(a)), and single-step drift + determinant gain.
* `Matrix.ExplorationTrace.abs_baseVal_sub_le`, `Matrix.ExplorationTrace.count_and_drift_le`,
  `Matrix.ExplorationTrace.adv_gt_of_budget`, `Matrix.paper4_operator_and_step_calibration`,
  `Matrix.paper4_round_and_drift_budget`: multi-epoch round/drift bounds, advantage preservation,
  and concrete Paper 4 §5.2 parameter calibration (Proposition 5.6(b)).

## References

* [Anthropic, *Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction
  to decision LWE in dimension kn with exponential modulus*][AnthropicLattices2026P04], Section 4
  (Definition 4.1 and remark after Definition 4.2, pp. 17–18), Section 5.2 (Algorithm 5.5 and
  Proposition 5.6, pp. 20–23), and Section 7.1 (Lemma 7.1, pp. 27–28).
-/

public section

open scoped MatrixOrder

namespace Matrix

/-! ### 1. Approximate Matrix Square Roots and Inverse Conjugation Bounds -/

section ApproxSqrt

/-- `Φ` is an `α`-approximate square root of `N` when `α • N ≤ Φ * Φᵀ ≤ N`
([AnthropicLattices2026P04], Definition 4.1, p. 17, where `α = 0.99`). -/
@[expose] def IsApproxSqrt {ι : Type*} [Fintype ι] (α : ℝ) (N Φ : Matrix ι ι ℝ) : Prop :=
  α • N ≤ Φ * Φᵀ ∧ Φ * Φᵀ ≤ N

/-- For every real positive-definite matrix `N` and `α ≤ 1`, the principal square root `CFC.sqrt N`
is invertible and satisfies `IsApproxSqrt α N (CFC.sqrt N)` ([AnthropicLattices2026P04],
Section 4, p. 18). -/
theorem PosDef.isApproxSqrt_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ}
    (hN : N.PosDef) {α : ℝ} (hα : α ≤ 1) :
    IsUnit (CFC.sqrt N).det ∧ IsApproxSqrt α N (CFC.sqrt N) := by
  have hCpd : (CFC.sqrt N).PosDef := IsStrictlyPositive.posDef hN.isStrictlyPositive.sqrt
  have hsq : CFC.sqrt N * CFC.sqrt N = N := CFC.sqrt_mul_sqrt_self N hN.posSemidef.nonneg
  have hsymm : (CFC.sqrt N)ᵀ = CFC.sqrt N := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hCpd.isHermitian.eq
  have hprod : CFC.sqrt N * (CFC.sqrt N)ᵀ = N := by rw [hsymm, hsq]
  refine ⟨hCpd.det_pos.ne'.isUnit, ?_, hprod.le⟩
  rw [hprod, Matrix.le_iff]
  have hsub : N - α • N = (1 - α) • N := by rw [sub_smul, one_smul]
  rw [hsub]
  exact hN.posSemidef.smul (sub_nonneg.mpr hα)

private theorem isHermitian_le_eigenvalues_of_smul_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {τ : ℝ}
    (h : τ • (1 : Matrix ι ι ℝ) ≤ A) (i : ι) : τ ≤ hA.eigenvalues i := by
  rw [← Algebra.algebraMap_eq_smul_one,
    algebraMap_le_iff_le_spectrum (ha := hA.isSelfAdjoint),
    hA.spectrum_real_eq_range_eigenvalues, Set.forall_mem_range] at h
  exact h i

/-- Every `α`-approximate square root (`0 < α`) of a positive-definite matrix is invertible. -/
theorem IsApproxSqrt.isUnit_det {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ℝ}
    {N Φ : Matrix ι ι ℝ} (hN : N.PosDef) (hα : 0 < α) (h : IsApproxSqrt α N Φ) :
    IsUnit Φ.det := by
  have hprod : (Φ * Φᵀ).PosDef := by
    have hsum : α • N + (Φ * Φᵀ - α • N) = Φ * Φᵀ := add_sub_cancel _ _
    rw [← hsum]
    exact (hN.smul hα).add_posSemidef (Matrix.le_iff.mp h.1)
  have hdet : 0 < Φ.det * Φ.det := by
    simpa only [det_mul, det_transpose] using hprod.det_pos
  exact isUnit_iff_ne_zero.mpr fun h0 => by simp [h0] at hdet

/-- Inverse-conjugation bounds for an approximate square root: if `N.PosDef`, `0 < α`, and
`α • N ≤ Φ * Φᵀ ≤ N`, then `α • 1 ≤ Φᵀ * N⁻¹ * Φ ≤ 1`. -/
theorem IsApproxSqrt.inv_conj_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ℝ}
    {N Φ : Matrix ι ι ℝ} (hN : N.PosDef) (hα : 0 < α) (h : IsApproxSqrt α N Φ) :
    α • (1 : Matrix ι ι ℝ) ≤ Φᵀ * N⁻¹ * Φ ∧ Φᵀ * N⁻¹ * Φ ≤ 1 := by
  have hΦ : IsUnit Φ.det := h.isUnit_det hN hα
  have hΦinv_det : IsUnit Φ⁻¹.det := by
    rw [det_nonsing_inv]
    exact hΦ.ringInverse
  let M : Matrix ι ι ℝ := Φ⁻¹ * N * Φ⁻¹ᵀ
  have hM : M.PosDef := by
    have hΦinv_unit : IsUnit Φ⁻¹ := (Matrix.isUnit_iff_isUnit_det Φ⁻¹).mpr hΦinv_det
    simpa only [M, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose] using
      (IsUnit.posDef_star_right_conjugate_iff hΦinv_unit).mpr hN
  have hMinv : M⁻¹ = Φᵀ * N⁻¹ * Φ := by
    refine Matrix.inv_eq_right_inv ?_
    have h1 : Φ⁻¹ᵀ * Φᵀ = 1 := by
      rw [← transpose_mul, mul_nonsing_inv _ hΦ, transpose_one]
    calc M * (Φᵀ * N⁻¹ * Φ)
        = Φ⁻¹ * N * (Φ⁻¹ᵀ * Φᵀ) * N⁻¹ * Φ := by simp only [M, Matrix.mul_assoc]
      _ = Φ⁻¹ * (N * N⁻¹) * Φ := by
            rw [h1, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [mul_nonsing_inv _ hN.det_pos.ne'.isUnit, Matrix.mul_one, nonsing_inv_mul _ hΦ]
  have hΦmul : Φ⁻¹ * (Φ * Φᵀ) * Φ⁻¹ᵀ = 1 := by
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hΦ, Matrix.one_mul, ← transpose_mul,
      nonsing_inv_mul _ hΦ, transpose_one]
  have h1le : (1 : ℝ) • (1 : Matrix ι ι ℝ) ≤ M := by
    rw [one_smul, ← hΦmul, Matrix.le_iff]
    have hsub : M - Φ⁻¹ * (Φ * Φᵀ) * Φ⁻¹ᵀ = Φ⁻¹ * (N - Φ * Φᵀ) * Φ⁻¹ᴴ := by
      simp only [M, Matrix.mul_sub, Matrix.sub_mul, conjTranspose_eq_transpose_of_trivial]
    rw [hsub]
    exact (Matrix.le_iff.mp h.2).mul_mul_conjTranspose_same Φ⁻¹
  have hMle : M ≤ α⁻¹ • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.le_iff]
    have hsub : α⁻¹ • (1 : Matrix ι ι ℝ) - M = α⁻¹ • (Φ⁻¹ * (Φ * Φᵀ - α • N) * Φ⁻¹ᴴ) := by
      rw [← hΦmul]
      simp only [M, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
        smul_smul, inv_mul_cancel₀ hα.ne', one_smul, conjTranspose_eq_transpose_of_trivial]
    rw [hsub]
    exact ((Matrix.le_iff.mp h.1).mul_mul_conjTranspose_same Φ⁻¹).smul (inv_pos.mpr hα).le
  have hMeig_ge : ∀ i, 1 ≤ hM.isHermitian.eigenvalues i :=
    isHermitian_le_eigenvalues_of_smul_one_le hM.isHermitian h1le
  have hMeig_le : ∀ i, hM.isHermitian.eigenvalues i ≤ α⁻¹ :=
    hM.isHermitian.le_smul_one_iff_eigenvalues_le.mp hMle
  have hMc : M⁻¹ = cfc (fun x : ℝ => x⁻¹) M := by
    have hid : cfc (fun x : ℝ => x) M = M := cfc_id' ℝ M (ha := hM.isHermitian.isSelfAdjoint)
    simpa only [hid] using hM.isHermitian.inv_cfc (f := fun x : ℝ => x)
      fun i => (hM.eigenvalues_pos i).ne'
  have h1c : (1 : Matrix ι ι ℝ) = cfc (fun _ : ℝ => (1 : ℝ)) M :=
    (cfc_const_one ℝ M (ha := hM.isHermitian.isSelfAdjoint)).symm
  have hαc : α • (1 : Matrix ι ι ℝ) = cfc (fun _ : ℝ => α) M := by
    rw [← Algebra.algebraMap_eq_smul_one, cfc_const α M (ha := hM.isHermitian.isSelfAdjoint)]
  rw [← hMinv, hMc]
  refine ⟨?_, ?_⟩
  · rw [hαc, hM.isHermitian.cfc_le_cfc_iff]
    intro i
    exact (le_inv_comm₀ hα (hM.eigenvalues_pos i)).mpr (hMeig_le i)
  · rw [h1c, hM.isHermitian.cfc_le_cfc_iff]
    intro i
    exact inv_le_one_of_one_le₀ (hMeig_ge i)

end ApproxSqrt

/-! ### 2. Definite-Operator Variation Bound and Obstruction to Still Directions -/

section DefiniteObstruction

/-- Lower bound on rank-one variation under a definite first-order operator
([AnthropicLattices2026P04], Section 7.1, Lemma 7.1 core, p. 27): if `B` admits a first-order PSD
expansion with symmetric operator `Θ` and constant `C > 0`, and `Θ` is `±γ`-definite (`0 ≤ γ`),
then every unit vector `z` achieves variation at least `γ² / (4 C)` at step size `γ / (2 C)`. -/
theorem HasFirstOrderExpansion.le_abs_rankOne_of_definite {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ → ℝ} {Θ : Matrix ι ι ℝ} {C γ : ℝ}
    (hB : HasFirstOrderExpansion B Θ C) (hC : 0 < C) (hγ : 0 ≤ γ)
    (hdef : γ • (1 : Matrix ι ι ℝ) ≤ Θ ∨ Θ ≤ -(γ • (1 : Matrix ι ι ℝ)))
    {z : ι → ℝ} (hz : z ⬝ᵥ z = 1) :
    γ ^ 2 / (4 * C) ≤ |B ((γ / (2 * C)) • vecMulVec z z) - B 0| := by
  have hlarge : γ ≤ |z ⬝ᵥ (Θ *ᵥ z)| := by
    rcases hdef with hpos | hneg
    · have hpsd := (Matrix.le_iff.mp hpos).dotProduct_mulVec_nonneg z
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, hz, mul_one] at hpsd
      exact le_abs.mpr (Or.inl (by linarith))
    · have hpsd := (Matrix.le_iff.mp hneg).dotProduct_mulVec_nonneg z
      simp only [star_trivial, sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_neg, dotProduct_smul, smul_eq_mul, hz, mul_one] at hpsd
      exact le_abs.mpr (Or.inr (by linarith))
  set ξ : ℝ := γ / (2 * C)
  have hξ : 0 ≤ ξ := by positivity
  have hrem := hB.rankOne hξ z
  rw [hz, mul_one] at hrem
  have htri : |ξ * (z ⬝ᵥ (Θ *ᵥ z))| - |B (ξ • vecMulVec z z) - B 0| ≤ C * ξ ^ 2 := by
    have hcomm : |ξ * (z ⬝ᵥ (Θ *ᵥ z)) - (B (ξ • vecMulVec z z) - B 0)| ≤ C * ξ ^ 2 := by
      rwa [abs_sub_comm]
    exact (abs_sub_abs_le_abs_sub _ _).trans hcomm
  have hlin : γ ^ 2 / (2 * C) ≤ |ξ * (z ⬝ᵥ (Θ *ᵥ z))| := by
    rw [abs_mul, abs_of_nonneg hξ]
    calc γ ^ 2 / (2 * C) = ξ * γ := by
            simp only [ξ]
            ring
      _ ≤ ξ * |z ⬝ᵥ (Θ *ᵥ z)| := mul_le_mul_of_nonneg_left hlarge hξ
  have hquad : C * ξ ^ 2 = γ ^ 2 / (4 * C) := by
    simp only [ξ]
    field_simp
    ring
  have hhalf : γ ^ 2 / (2 * C) - γ ^ 2 / (4 * C) = γ ^ 2 / (4 * C) := by ring
  linarith

/-- Obstruction to `2ε`-still unit directions under `(3 / 4) τ`-definiteness
([AnthropicLattices2026P04], Lemma 7.1, p. 27): if `HasFirstOrderExpansion B Θ C` (`0 < C`),
`0 < τ`, `ε ≤ τ² / (32 C)`, and `Θ` is `±(3 / 4) τ`-definite, then no unit vector `z` satisfies
`|B (ξ z zᵀ) - B 0| ≤ 2 ε` for all `ξ ≥ 0`. -/
theorem HasFirstOrderExpansion.not_still_of_definite {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ → ℝ} {Θ : Matrix ι ι ℝ} {C τ ε : ℝ}
    (hB : HasFirstOrderExpansion B Θ C) (hC : 0 < C) (hτ : 0 < τ)
    (hε : ε ≤ τ ^ 2 / (32 * C))
    (hdef : (3 / 4 * τ) • (1 : Matrix ι ι ℝ) ≤ Θ ∨ Θ ≤ -((3 / 4 * τ) • (1 : Matrix ι ι ℝ))) :
    ¬∃ z : ι → ℝ, z ⬝ᵥ z = 1 ∧ ∀ ξ : ℝ, 0 ≤ ξ → |B (ξ • vecMulVec z z) - B 0| ≤ 2 * ε := by
  rintro ⟨z, hz, hstill⟩
  have hvar := hB.le_abs_rankOne_of_definite hC (by positivity) hdef hz
  have hup := hstill ((3 / 4 * τ) / (2 * C)) (by positivity)
  have hgap : 2 * ε < (3 / 4 * τ) ^ 2 / (4 * C) := by
    have hpos : 0 < τ ^ 2 / C := by positivity
    calc 2 * ε ≤ 2 * (τ ^ 2 / (32 * C)) := by linarith
      _ = 1 / 16 * (τ ^ 2 / C) := by ring
      _ < 9 / 64 * (τ ^ 2 / C) := by linarith
      _ = (3 / 4 * τ) ^ 2 / (4 * C) := by ring
  linarith

end DefiniteObstruction

/-! ### 3. Dyadic Step Sizing and Single-Step Noise-Adjustment Synthesis -/

section SingleStep

/-- Largest power of two `2 ^ ⌊log₂ x⌋` not exceeding `x` (used in [AnthropicLattices2026P04],
Algorithm 5.5 Step 4, p. 22, to select `c ∈ (ω / (2 ‖z‖²), ω / ‖z‖²]`). -/
@[expose] noncomputable def dyadicStepBelow (x : ℝ) : ℝ :=
  (2 : ℝ) ^ ⌊Real.logb 2 x⌋

/-- `dyadicStepBelow x` is strictly positive for all `x`. -/
theorem dyadicStepBelow_pos (x : ℝ) : 0 < dyadicStepBelow x :=
  zpow_pos two_pos _

/-- For every `x > 0`, `dyadicStepBelow x` lies in `(x / 2, x]`. -/
theorem dyadicStepBelow_bounds {x : ℝ} (hx : 0 < x) :
    x / 2 < dyadicStepBelow x ∧ dyadicStepBelow x ≤ x := by
  have h2 : (1 : ℝ) < 2 := one_lt_two
  have hlog : (2 : ℝ) ^ Real.logb 2 x = x := Real.rpow_logb two_pos h2.ne' hx
  constructor
  · calc x / 2 = (2 : ℝ) ^ (Real.logb 2 x - 1) := by
          rw [Real.rpow_sub two_pos, hlog, Real.rpow_one]
      _ < (2 : ℝ) ^ (⌊Real.logb 2 x⌋ : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt h2 (by linarith [Int.lt_floor_add_one (Real.logb 2 x)])
      _ = dyadicStepBelow x := Real.rpow_intCast 2 _
  · calc dyadicStepBelow x = (2 : ℝ) ^ (⌊Real.logb 2 x⌋ : ℝ) := (Real.rpow_intCast 2 _).symm
      _ ≤ (2 : ℝ) ^ Real.logb 2 x :=
          Real.rpow_le_rpow_of_exponent_le h2.le (Int.floor_le _)
      _ = x := hlog

/-- Definite-termination transfer ([AnthropicLattices2026P04], Proposition 5.6(a), p. 22): when the
finite-difference error bound `|ι| * (6 C δ + 6 ε / δ)` is at most `τ / 4` and the polarization
estimator `Θ̂` is `±τ`-definite, the true symmetric operator `Θ` is `±(3 / 4) τ`-definite. -/
theorem HasFirstOrderExpansion.definite_of_estimator_definite {ι : Type*} [Fintype ι]
    [LinearOrder ι] {B : Matrix ι ι ℝ → ℝ} {Θ : Matrix ι ι ℝ} {C δ ε b₀ τ : ℝ}
    (hB : HasFirstOrderExpansion B Θ C) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hb₀ : |b₀ - B 0| ≤ 2 * ε) {b : ι → ι → ℝ}
    (hb : ∀ i j : ι, i ≤ j →
      |b i j - B (δ • vecMulVec (unitSum i j) (unitSum i j))| ≤ 2 * ε)
    (herr : (Fintype.card ι : ℝ) * (6 * C * δ + 6 * ε / δ) ≤ τ / 4)
    (hdef : let Θhat := symmEstimator fun i j => (b i j - b₀) / δ
      τ • (1 : Matrix ι ι ℝ) ≤ Θhat ∨ Θhat ≤ -(τ • (1 : Matrix ι ι ℝ))) :
    (3 / 4 * τ) • (1 : Matrix ι ι ℝ) ≤ Θ ∨ Θ ≤ -((3 / 4 * τ) • (1 : Matrix ι ι ℝ)) := by
  have hop := (hB.opNorm_symmEstimator_sub_le hC hδ hb₀ hb).2.trans herr
  have hcoef : τ - τ / 4 = 3 / 4 * τ := by ring
  rcases hdef with hpos | hneg
  · left
    simpa only [hcoef] using hB.1.smul_one_le_of_opNorm_sub_le hop hpos
  · right
    simpa only [hcoef] using hB.1.le_neg_smul_one_of_opNorm_sub_le hop hneg

/-- Complete single-step noise adjustment ([AnthropicLattices2026P04], Algorithm 5.5 Step 4 &
Proposition 5.6 Steps 1 and 3, pp. 22–23): given a `0.99`-approximate square root `Φ` of `N`, an
estimate `Θ̂` within `τ / 4` of `Θ`, a flat direction `z ≠ 0` with `|zᵀ Θ̂ z| ≤ 1.1 τ ‖z‖²`, and
`0 < ω ≤ 1 / 10` with `C ω ≤ τ`, the dyadic step `c = dyadicStepBelow (ω / ‖z‖²)` satisfies
`ω / 2 < c ‖z‖² ≤ ω`, drifts `B` by at most `2.35 ω τ`, and increases `log det N` by at least
`0.4 ω`. -/
theorem HasFirstOrderExpansion.flatStep_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ → ℝ} {Θ Θhat N Φ : Matrix ι ι ℝ} {C τ ω : ℝ}
    (hB : HasFirstOrderExpansion B Θ C) (hC : 0 ≤ C) (hN : N.PosDef)
    (hΦ : IsApproxSqrt 0.99 N Φ) (herr : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Θhat - Θ)‖ ≤ τ / 4)
    (hω0 : 0 < ω) (hω1 : ω ≤ 1 / 10) (hCω : C * ω ≤ τ)
    {z : ι → ℝ} (hz0 : z ≠ 0) (hflat : |z ⬝ᵥ (Θhat *ᵥ z)| ≤ 1.1 * τ * (z ⬝ᵥ z)) :
    let c := dyadicStepBelow (ω / (z ⬝ᵥ z))
    0 < c ∧ ω / 2 < c * (z ⬝ᵥ z) ∧ c * (z ⬝ᵥ z) ≤ ω ∧
      |B (c • vecMulVec z z) - B 0| ≤ 2.35 * ω * τ ∧
      Real.log N.det + 0.4 * ω ≤ Real.log (N + Φ * (c • vecMulVec z z) * Φᵀ).det := by
  intro c
  have hτ : 0 ≤ τ := (mul_nonneg hC hω0.le).trans hCω
  have hzz_pos : 0 < z ⬝ᵥ z := by
    have hnn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 => hz0 ?_)
    funext i
    have hi : z i * z i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (z k)).mp h0 i
        (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  have hc_pos : 0 < c := dyadicStepBelow_pos _
  obtain ⟨hc_lo, hc_hi⟩ := dyadicStepBelow_bounds (div_pos hω0 hzz_pos)
  have hcz_lo : ω / 2 < c * (z ⬝ᵥ z) := by
    rw [div_div, div_lt_iff₀ (by positivity)] at hc_lo
    linarith
  have hcz_hi : c * (z ⬝ᵥ z) ≤ ω := (le_div_iff₀ hzz_pos).mp hc_hi
  have hdrift : |B (c • vecMulVec z z) - B 0| ≤ 2.35 * ω * τ := by
    have hstep := hB.abs_noiseStep_sub_le hC herr (by linarith) hflat hc_pos.le hcz_hi
    calc |B (c • vecMulVec z z) - B 0|
        ≤ (1.1 * τ + τ / 4) * ω + C * ω ^ 2 := hstep
      _ = 1.35 * ω * τ + ω * (C * ω) := by ring
      _ ≤ 1.35 * ω * τ + ω * τ := by
            gcongr
      _ = 2.35 * ω * τ := by ring
  have hinv := (hΦ.inv_conj_bounds hN (by norm_num)).1
  have hgain := hN.log_det_rankOne_gain_linear hinv hc_pos.le hω0.le hω1 hcz_lo.le
  exact ⟨hc_pos, hcz_lo, hcz_hi, hdrift, hgain⟩

end SingleStep

/-! ### 4. Multi-Epoch Exploration Trace and Paper 4 Parameter Calibration -/

section ExplorationTrace

/-- Abstract state tracked across rounds of Algorithm 5.5 ([AnthropicLattices2026P04],
Section 5.2, pp. 21–23): active sublattice rank `rank`, logarithmic determinant potential `pot`,
epoch lower bound `potLower`, and baseline acceptance value `baseVal`. -/
structure ExplorationState where
  /-- Current sublattice rank `f ∈ {1, …, n}`. -/
  rank : ℕ
  /-- Current potential `log det N`. -/
  pot : ℝ
  /-- Lower bound on `pot` valid throughout the current fixed-sublattice epoch. -/
  potLower : ℝ
  /-- Current baseline value `B(0)`. -/
  baseVal : ℝ

/-- Multi-epoch exploration trace for Algorithm 5.5 ([AnthropicLattices2026P04], Proposition 5.6(b),
pp. 22–23), accumulating the number of flat-direction noise additions `c` and the cumulative drift
budget `d` across rank trims (`trim`), flat-direction updates inside potential window `W`
(`flatStep`), and monotone PSD noise additions (`psdNoise`). -/
inductive ExplorationTrace (n : ℕ) (W g δStep ε : ℝ) :
    ExplorationState → ExplorationState → ℕ → ℝ → Prop
  | refl (s : ExplorationState) (hrank : 1 ≤ s.rank ∧ s.rank ≤ n) (hlow : s.potLower ≤ s.pot) :
      ExplorationTrace n W g δStep ε s s 0 0
  | flatStep {s₀ s t : ExplorationState} {c : ℕ} {d : ℝ}
      (h : ExplorationTrace n W g δStep ε s₀ s c d)
      (hrank : t.rank = s.rank) (hlow : t.potLower = s.potLower)
      (hwin : s.pot - s.potLower ≤ W) (hgain : s.pot + g ≤ t.pot)
      (hdrift : |t.baseVal - s.baseVal| ≤ δStep) :
      ExplorationTrace n W g δStep ε s₀ t (c + 1) (d + |t.baseVal - s.baseVal|)
  | trim {s₀ s t : ExplorationState} {c : ℕ} {d : ℝ}
      (h : ExplorationTrace n W g δStep ε s₀ s c d)
      (hpos : 1 ≤ t.rank) (hdrop : t.rank < s.rank)
      (hlow : t.potLower ≤ t.pot) (hdrift : |t.baseVal - s.baseVal| ≤ ε) :
      ExplorationTrace n W g δStep ε s₀ t c (d + |t.baseVal - s.baseVal|)
  | psdNoise {s₀ s t : ExplorationState} {c : ℕ} {d : ℝ}
      (h : ExplorationTrace n W g δStep ε s₀ s c d)
      (hrank : t.rank = s.rank) (hlow : t.potLower = s.potLower)
      (hmono : s.pot ≤ t.pot) (hbase : t.baseVal = s.baseVal) :
      ExplorationTrace n W g δStep ε s₀ t c d

/-- Baseline drift along any exploration trace is bounded unconditionally by its accumulated
drift budget `d`. -/
theorem ExplorationTrace.abs_baseVal_sub_le {n : ℕ} {W g δStep ε : ℝ}
    {s₀ s : ExplorationState} {c : ℕ} {d : ℝ} (ht : ExplorationTrace n W g δStep ε s₀ s c d) :
    |s.baseVal - s₀.baseVal| ≤ d := by
  induction ht with
  | refl => simp
  | flatStep _ _ _ _ _ _ ih => exact (abs_sub_le _ _ _).trans (by linarith)
  | trim _ _ _ _ _ ih => exact (abs_sub_le _ _ _).trans (by linarith)
  | psdNoise _ _ _ _ hbase_eq ih => exact hbase_eq ▸ ih

private theorem ExplorationTrace.exists_epoch_inv {n : ℕ} {W g δStep ε : ℝ}
    (hW : 0 ≤ W) (hg : 0 < g) (hε : 0 ≤ ε)
    {s₀ s : ExplorationState} {c : ℕ} {d : ℝ} (ht : ExplorationTrace n W g δStep ε s₀ s c d) :
    ∃ c₁ : ℝ, 1 ≤ s.rank ∧ s.rank ≤ n ∧ c₁ ≤ 1 + W / g ∧ g * c₁ ≤ s.pot - s.potLower ∧
      (c : ℝ) ≤ ((n : ℝ) - s.rank) * (1 + W / g) + c₁ ∧
      d ≤ δStep * c + ((n : ℝ) - s.rank) * ε := by
  have hstay : 1 ≤ 1 + W / g := le_add_of_nonneg_right (div_nonneg hW hg.le)
  induction ht with
  | refl hrank hlow =>
    have hnr : (0 : ℝ) ≤ (n : ℝ) - s₀.rank := sub_nonneg.mpr (Nat.cast_le.mpr hrank.2)
    refine ⟨0, hrank.1, hrank.2, by linarith, by linarith, ?_, ?_⟩
    · simp only [Nat.cast_zero, add_zero]
      exact mul_nonneg hnr (by linarith)
    · simp only [Nat.cast_zero, mul_zero, zero_add]
      exact mul_nonneg hnr hε
  | flatStep _ hrank hlow hwin hgain hdrift ih =>
    obtain ⟨c₁, hr1, hr2, hc1, hpot, hcnt, hchg⟩ := ih
    have hc1_le : c₁ ≤ W / g := (le_div_iff₀' hg).mpr (hpot.trans hwin)
    refine ⟨c₁ + 1, hrank ▸ hr1, hrank ▸ hr2, by linarith, ?_, ?_, ?_⟩
    · rw [hlow]
      linarith
    · rw [hrank, Nat.cast_add, Nat.cast_one]
      linarith
    · rw [hrank, Nat.cast_add, Nat.cast_one]
      linarith
  | @trim s t _ _ _ hpos hdrop hlow hdrift ih =>
    obtain ⟨c₁, _, hr2, hc1, _, hcnt, hchg⟩ := ih
    have hle : (t.rank : ℝ) + 1 ≤ s.rank := by
      simpa only [Nat.cast_succ] using Nat.cast_le (α := ℝ).mpr hdrop
    refine ⟨0, hpos, hdrop.le.trans hr2, by linarith, by linarith, ?_, ?_⟩
    · nlinarith
    · nlinarith
  | psdNoise _ hrank hlow hmono _ ih =>
    obtain ⟨c₁, hr1, hr2, hc1, hpot, hcnt, hchg⟩ := ih
    exact ⟨c₁, hrank ▸ hr1, hrank ▸ hr2, hc1, by linarith, hrank ▸ hcnt, hrank ▸ hchg⟩

/-- Global round and drift bounds along any multi-epoch exploration trace
([AnthropicLattices2026P04], Proposition 5.6(b), Steps 3–4, p. 23): total flat-direction noise
additions satisfy `c ≤ n * (1 + W / g)` and total baseline drift satisfies
`|s.baseVal - s₀.baseVal| ≤ d ≤ δStep * c + (n - s.rank) * ε`. -/
theorem ExplorationTrace.count_and_drift_le {n : ℕ} {W g δStep ε : ℝ}
    (hW : 0 ≤ W) (hg : 0 < g) (hε : 0 ≤ ε)
    {s₀ s : ExplorationState} {c : ℕ} {d : ℝ} (ht : ExplorationTrace n W g δStep ε s₀ s c d) :
    1 ≤ s.rank ∧ s.rank ≤ n ∧ (c : ℝ) ≤ (n : ℝ) * (1 + W / g) ∧
      d ≤ δStep * c + ((n : ℝ) - s.rank) * ε ∧ |s.baseVal - s₀.baseVal| ≤ d := by
  obtain ⟨c₁, hr1, hr2, hc1, _, hcnt, hchg⟩ := ht.exists_epoch_inv hW hg hε
  have hstay : 0 ≤ 1 + W / g := by positivity
  have hr1' : (1 : ℝ) ≤ s.rank := by exact_mod_cast hr1
  exact ⟨hr1, hr2, by nlinarith, hchg, ht.abs_baseVal_sub_le⟩

/-- Advantage preservation along an exploration trace ([AnthropicLattices2026P04],
Proposition 5.6(b), p. 23): if the initial advantage is at least `(3 / 4) θ`, cumulative drift
satisfies `d < θ / 4`, and `ε < θ / 2`, then every reachable state retains advantage strictly
greater than `ε`. -/
theorem ExplorationTrace.adv_gt_of_budget {n : ℕ} {W g δStep ε θ bInf : ℝ}
    {s₀ s : ExplorationState} {c : ℕ} {d : ℝ} (ht : ExplorationTrace n W g δStep ε s₀ s c d)
    (hadv₀ : 3 / 4 * θ ≤ |s₀.baseVal - bInf|) (hdrift : d < θ / 4) (hεθ : ε < θ / 2) :
    ε < |s.baseVal - bInf| := by
  have hbase := ht.abs_baseVal_sub_le
  have htri : |s₀.baseVal - bInf| ≤ |s.baseVal - s₀.baseVal| + |s.baseVal - bInf| := by
    rw [abs_sub_comm s.baseVal s₀.baseVal]
    exact abs_sub_le s₀.baseVal s.baseVal bInf
  linarith

private theorem log_ratio_le_M {k n : ℕ} {α M : ℝ} (hkn : 1 ≤ k * n) (hα0 : 0 < α) (hα1 : α < 1)
    (hM : 2 ^ 30 * ((k : ℝ) * n * Real.logb 2 (4 / α)) ≤ M) :
    2 ^ 31 * (n : ℝ) ≤ M ∧ (2 ^ 31 : ℝ) ≤ M ∧
      Real.log (51 * Real.sqrt ((k : ℝ) * n) / α) ≤ M := by
  have hkn_real : (1 : ℝ) ≤ (k : ℝ) * n := by exact_mod_cast hkn
  have hk1 : (1 : ℝ) ≤ k := by
    have hkpos : 0 < k := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le Nat.zero_lt_one hkn)
    exact_mod_cast hkpos
  have h4α_ge : (4 : ℝ) ≤ 4 / α := by
    rw [le_div_iff₀ hα0]
    nlinarith
  have hlog2_ge : 2 ≤ Real.logb 2 (4 / α) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    norm_num
    exact h4α_ge
  have hkn_M : 2 ^ 31 * ((k : ℝ) * n) ≤ M := by
    calc 2 ^ 31 * ((k : ℝ) * n) = 2 ^ 30 * ((k : ℝ) * n * 2) := by ring
      _ ≤ 2 ^ 30 * ((k : ℝ) * n * Real.logb 2 (4 / α)) := by gcongr
      _ ≤ M := hM
  have hlog_le_logb : Real.log (4 / α) ≤ Real.logb 2 (4 / α) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
    have hlog_nn : 0 ≤ Real.log (4 / α) := Real.log_nonneg (by linarith)
    have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    nlinarith
  have hsqrt_le : Real.sqrt ((k : ℝ) * n) ≤ (k : ℝ) * n :=
    Real.sqrt_le_self_iff.mpr (Or.inr hkn_real)
  have hlog_bound : Real.log (51 * Real.sqrt ((k : ℝ) * n) / α) ≤ M := by
    have hsplit : 51 * Real.sqrt ((k : ℝ) * n) / α =
        (51 / 4 * Real.sqrt ((k : ℝ) * n)) * (4 / α) := by
      ring
    rw [hsplit, Real.log_mul (by positivity) (by positivity)]
    have hlog1 : Real.log (51 / 4 * Real.sqrt ((k : ℝ) * n)) ≤ 51 / 4 * ((k : ℝ) * n) := by
      have hsub := Real.log_le_sub_one_of_pos
        (show 0 < 51 / 4 * Real.sqrt ((k : ℝ) * n) by positivity)
      linarith
    calc Real.log (51 / 4 * Real.sqrt ((k : ℝ) * n)) + Real.log (4 / α)
        ≤ 51 / 4 * ((k : ℝ) * n) + Real.logb 2 (4 / α) := add_le_add hlog1 hlog_le_logb
      _ ≤ 2 ^ 30 * ((k : ℝ) * n * Real.logb 2 (4 / α)) := by nlinarith
      _ ≤ M := hM
  exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) n], by nlinarith, hlog_bound⟩

/-- Concrete Paper 4 §5.2 operator-recovery and single-step calibration
([AnthropicLattices2026P04], Proposition 5.6 Step 1 and Step 3, pp. 22–23): under `1 ≤ k * n`,
`0 < α < 1`, `0 < θ ≤ 1 / 2`, `2^30 * k * n * log₂(4 / α) ≤ M`, and `ε ≤ θ² / M^14`, setting
`ω = θ / M^6`, `τ = θ / M^4`, and `δ = θ / M^8` yields `0 < ω ≤ 1 / 10`,
`n * (6 M² δ + 6 ε / δ) ≤ τ / 4`, and `M² ω ≤ τ`. -/
theorem paper4_operator_and_step_calibration {k n : ℕ} {α θ M ε : ℝ}
    (hkn : 1 ≤ k * n) (hα0 : 0 < α) (hα1 : α < 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hM : 2 ^ 30 * ((k : ℝ) * n * Real.logb 2 (4 / α)) ≤ M) (hε : ε ≤ θ ^ 2 / M ^ 14) :
    let ω := θ / M ^ 6
    let τ := θ / M ^ 4
    let δ := θ / M ^ 8
    0 < ω ∧ ω ≤ 1 / 10 ∧ (n : ℝ) * (6 * M ^ 2 * δ + 6 * ε / δ) ≤ τ / 4 ∧ M ^ 2 * ω ≤ τ := by
  intro ω τ δ
  obtain ⟨hn_M, hM_ge, _⟩ := log_ratio_le_M hkn hα0 hα1 hM
  have hM_pos : 0 < M := by linarith
  have hω0 : 0 < ω := by positivity
  have hω1 : ω ≤ 1 / 10 := by
    rw [div_le_iff₀ (by positivity)]
    have hM6 : (10 : ℝ) ≤ M ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num) hM_ge 6]
    nlinarith
  have hrec : (n : ℝ) * (6 * M ^ 2 * δ + 6 * ε / δ) ≤ τ / 4 := by
    have hε_div : 6 * ε / δ ≤ 6 * θ / M ^ 6 := by
      have h1 : 6 * ε / δ ≤ 6 * (θ ^ 2 / M ^ 14) / (θ / M ^ 8) := by gcongr
      calc 6 * ε / δ ≤ 6 * (θ ^ 2 / M ^ 14) / (θ / M ^ 8) := h1
        _ = 6 * θ / M ^ 6 := by field_simp
    have hsum : 6 * M ^ 2 * δ + 6 * ε / δ ≤ 12 * θ / M ^ 6 := by
      have hterm : 6 * M ^ 2 * δ = 6 * θ / M ^ 6 := by
        simp only [δ]
        field_simp
      have hadd : 6 * θ / M ^ 6 + 6 * θ / M ^ 6 = 12 * θ / M ^ 6 := by ring
      linarith
    have hn_le : (n : ℝ) ≤ M / 48 := by linarith
    have hM54 : M ^ 4 ≤ M ^ 5 := pow_le_pow_right₀ (by linarith) (by decide)
    calc (n : ℝ) * (6 * M ^ 2 * δ + 6 * ε / δ)
        ≤ (n : ℝ) * (12 * θ / M ^ 6) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg n)
      _ ≤ (M / 48) * (12 * θ / M ^ 6) := mul_le_mul_of_nonneg_right hn_le (by positivity)
      _ = θ / (4 * M ^ 5) := by
            field_simp
            ring
      _ ≤ θ / (4 * M ^ 4) := by gcongr
      _ = τ / 4 := by
            simp only [τ]
            ring
  have hCω : M ^ 2 * ω ≤ τ := by
    simp only [ω, τ]
    field_simp
    rfl
  exact ⟨hω0, hω1, hrec, hCω⟩

/-- Concrete Paper 4 §5.2 round-count and cumulative drift budget ([AnthropicLattices2026P04],
Proposition 5.6 Steps 3–4, p. 23): under the same parameter assumptions as
`paper4_operator_and_step_calibration`, the multi-epoch round bound `n * (1 + W / (0.4 ω))` is
strictly below `M⁹ / θ`, the cumulative drift `2.35 ω τ * (M⁹ / θ) + n ε` is strictly below
`θ / 4`, and `ε < θ / 2`. -/
theorem paper4_round_and_drift_budget {k n : ℕ} {α θ M ε : ℝ}
    (hkn : 1 ≤ k * n) (hα0 : 0 < α) (hα1 : α < 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hM : 2 ^ 30 * ((k : ℝ) * n * Real.logb 2 (4 / α)) ≤ M) (hε : ε ≤ θ ^ 2 / M ^ 14) :
    let ω := θ / M ^ 6
    let τ := θ / M ^ 4
    let W := 2 * (n : ℝ) * Real.log (51 * Real.sqrt ((k : ℝ) * n) / α) + (n : ℝ) ^ 2
    (n : ℝ) * (1 + W / (0.4 * ω)) < M ^ 9 / θ ∧
      2.35 * ω * τ * (M ^ 9 / θ) + (n : ℝ) * ε < θ / 4 ∧
      ε < θ / 2 := by
  intro ω τ W
  obtain ⟨hn_M, hM_ge, hlog_M⟩ := log_ratio_le_M hkn hα0 hα1 hM
  have hM_pos : 0 < M := by linarith
  have hstay : (n : ℝ) * (1 + W / (0.4 * ω)) < M ^ 9 / θ := by
    have hW_le : W ≤ 3 * (n : ℝ) * M := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hnW : (n : ℝ) * W ≤ M ^ 3 / 10 := by
      have hn2 : (n : ℝ) ^ 2 ≤ M ^ 2 / 2 ^ 62 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 : (n : ℝ) * W ≤ 3 * (n : ℝ) ^ 2 * M := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [pow_pos hM_pos 3]
    have hterm1 : (n : ℝ) < M ^ 9 / (2 * θ) := by
      have hM9 : M ^ 2 ≤ M ^ 9 := pow_le_pow_right₀ (by linarith) (by decide)
      exact (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
    have hterm2 : (n : ℝ) * W / (0.4 * ω) ≤ M ^ 9 / (4 * θ) := by
      calc (n : ℝ) * W / (0.4 * ω)
          ≤ (M ^ 3 / 10) / (0.4 * (θ / M ^ 6)) := by gcongr
        _ = M ^ 9 / (4 * θ) := by
              field_simp
              ring
    have hpos : 0 < M ^ 9 / θ := by positivity
    have hsplit : (n : ℝ) * (1 + W / (0.4 * ω)) = (n : ℝ) + (n : ℝ) * W / (0.4 * ω) := by ring
    have hfrac : M ^ 9 / (2 * θ) + M ^ 9 / (4 * θ) = 3 / 4 * (M ^ 9 / θ) := by ring
    linarith
  have hdrift : 2.35 * ω * τ * (M ^ 9 / θ) + (n : ℝ) * ε < θ / 4 := by
    have h1 : 2.35 * ω * τ * (M ^ 9 / θ) = 2.35 * θ / M := by
      simp only [ω, τ]
      field_simp
    have h2 : (n : ℝ) * ε ≤ θ / M := by
      have hne : (n : ℝ) * ε ≤ M * (θ ^ 2 / M ^ 14) := by
        rcases le_total 0 ε with hε0 | hε0
        · exact mul_le_mul (by linarith) hε hε0 hM_pos.le
        · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hε0).trans (by positivity)
      have hM13 : M ≤ M ^ 13 := le_self_pow₀ (by linarith) (by decide)
      have h2' : M * (θ ^ 2 / M ^ 14) ≤ θ / M ^ 13 := by
        have : M * (θ ^ 2 / M ^ 14) = θ * θ / M ^ 13 := by field_simp
        rw [this]
        gcongr
        nlinarith
      exact (hne.trans h2').trans (div_le_div_of_nonneg_left hθ0.le hM_pos hM13)
    have h3 : (2.35 * θ + θ) / M < θ / 4 :=
      (div_lt_div_iff₀ hM_pos (by norm_num)).mpr (by nlinarith)
    linarith [show 2.35 * θ / M + θ / M = (2.35 * θ + θ) / M by ring]
  have hε_lt : ε < θ / 2 := by
    have hM14 : (2 : ℝ) < M ^ 14 := lt_of_lt_of_le (by norm_num)
      (hM_ge.trans (le_self_pow₀ (by linarith) (by decide)))
    have : θ ^ 2 / M ^ 14 < θ ^ 2 / 2 :=
      div_lt_div_of_pos_left (by positivity) (by norm_num) hM14
    nlinarith
  exact ⟨hstay, hdrift, hε_lt⟩

end ExplorationTrace

/-! ### 5. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness on `Fin 2`:
1. `CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ)` is an invertible `0.99`-approximate square root whose
   inverse conjugation lies in `[0.99 • 1, 1]`.
2. For `B Δ = tr (2 • 1 * Δ)` (`HasFirstOrderExpansion B (2 • 1) 1`), `2 • 1` is `±2`-definite and
   achieves variation `≥ 1` at step size `1` (`le_abs_rankOne_of_definite`), ruling out
   `2 * (1 / 100)`-still unit directions.
3. A two-step `ExplorationTrace` (one `flatStep` + one `trim`) satisfies `count_and_drift_le` and
   preserves advantage above `ε = 1 / 10`. -/
private example :
    (IsUnit (CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ∧
      IsApproxSqrt 0.99 (1 : Matrix (Fin 2) (Fin 2) ℝ) (CFC.sqrt 1) ∧
      (0.99 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        (CFC.sqrt 1)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * CFC.sqrt 1) ∧
    (¬∃ z : Fin 2 → ℝ, z ⬝ᵥ z = 1 ∧
      ∀ ξ : ℝ, 0 ≤ ξ →
        |(((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (ξ • vecMulVec z z)).trace -
          (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * 0).trace| ≤ 2 * (1 / 100)) ∧
    (1 / 2 < dyadicStepBelow (1 : ℝ) ∧ dyadicStepBelow (1 : ℝ) ≤ 1) ∧
    (let s₀ : ExplorationState := ⟨2, 0, 0, 1⟩
     let s₂ : ExplorationState := ⟨1, 0, 0, 0.9⟩
     ExplorationTrace 2 1 0.4 0.1 0.1 s₀ s₂ 1 (0 + |0.95 - 1| + |0.9 - 0.95|) ∧
       (0.1 : ℝ) < |s₂.baseVal - 0|) := by
  refine ⟨?_, ?_, dyadicStepBelow_bounds one_pos, ?_⟩
  · obtain ⟨hdet, happrox⟩ := PosDef.one.isApproxSqrt_sqrt (ι := Fin 2) (α := 0.99) (by norm_num)
    exact ⟨hdet, happrox, (happrox.inv_conj_bounds PosDef.one (by norm_num)).1⟩
  · have hB : HasFirstOrderExpansion
        (fun Δ : Matrix (Fin 2) (Fin 2) ℝ => (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Δ).trace)
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 := by
      refine ⟨isSymm_one.smul 2, fun Δ _ => ?_⟩
      simp only [Matrix.mul_zero, trace_zero, sub_zero, sub_self, abs_zero]
      positivity
    have hdef : (3 / 4 * (2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.le_iff, ← sub_smul]
      exact PosSemidef.one.smul (by norm_num)
    exact hB.not_still_of_definite one_pos two_pos (by norm_num) (Or.inl hdef)
  · dsimp only
    let s₀ : ExplorationState := ⟨2, 0, 0, 1⟩
    let s₁ : ExplorationState := ⟨2, 0.4, 0, 0.95⟩
    let s₂ : ExplorationState := ⟨1, 0, 0, 0.9⟩
    have h0 : ExplorationTrace 2 1 0.4 0.1 0.1 s₀ s₀ 0 0 :=
      ExplorationTrace.refl s₀ ⟨by decide, le_rfl⟩ le_rfl
    have h1 : ExplorationTrace 2 1 0.4 0.1 0.1 s₀ s₁ 1 (0 + |0.95 - 1|) :=
      h0.flatStep rfl rfl (by norm_num [s₀]) (by norm_num [s₀, s₁]) (by norm_num [s₀, s₁])
    have h2 : ExplorationTrace 2 1 0.4 0.1 0.1 s₀ s₂ 1 (0 + |0.95 - 1| + |0.9 - 0.95|) :=
      h1.trim (by decide) (by decide) le_rfl (by norm_num [s₁, s₂])
    refine ⟨h2, h2.adv_gt_of_budget (θ := 1) (bInf := 0) (by norm_num [s₀]) (by norm_num)
      (by norm_num)⟩

end Matrix
