/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.StableInfluence
public import CslibFrontier.Foundations.Probability.Gaussian.QuadrantFourthDeriv
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Direct discrete proof of Majority is Stablest with polynomial influence dependence

This module proves **original** direct discrete **Two-Function Borell** and
**Majority is Stablest** theorems on the Boolean hypercube `ι → Bool` for all correlations
`ρ ∈ (-1, 1) \ {0}`, eliminating both the Gaussian invariance principle and the exponential-in-`1/ε`
(logarithmic-in-`τ`) smoothing loss of [MosselODonnellOleszkiewicz2010] and [ODonnell2014, §11.7].

## Proof mechanism

Given `f, g : (ι → Bool) → [0, 1]` and `ρ ∈ (0, 1)`, regularize to
`f_η = (1 - 2η) f + η ∈ [η, 1 - η]` and `g_η = (1 - 2η) g + η ∈ [η, 1 - η]` for `η ∈ (0, 1 / 8]`,
and peel coordinates one at a time via the Doob martingale averages
`f₀(x') = (f(false :: x') + f(true :: x')) / 2` and `d₀(x') = (f(false :: x') - f(true :: x')) / 2`.
Each peeling step contributes the correlated expectation of the 2-point discrete Borell defect
`Δ_ρ(f₀, g₀; d₀, e₀)` (`ProbabilityTheory.twoPointBorellDefect`), whose variance decomposes
orthogonally as `Var[f] = Var[f₀] + 𝔼[d₀²]` with `𝔼[d₀²] = Inf_0[f]` and
`Inf_j[f₀] ≤ Inf_{j+1}[f]`.

Applying the mixed-exponent pointwise bounds of
`CslibFrontier.Foundations.Probability.Gaussian.QuadrantFourthDeriv`
(`twoPointBorellDefect_le_mixed_rpow` at `p_* = 2 / (1 + ρ)`, or
`twoPointBorellDefect_le_mixed_zeroKappa` at `θ₁ = (1 - ρ²) / (3 (1 + ρ²))`) lets the
**Weak Two-Function Hypercontractivity Theorem**
(`Cslib.BitString.expect_mul_noiseOp_le_lpNorm_mul_lpNorm`) consume the correlation `ρ` directly on
the discrete cube, collapsing the `L^{1 + ρ}` norm of `|d₀|^{p_*}` identically to
`(𝔼[d₀²])^{1/(1+ρ)}`.
Optimizing `η ∈ (0, 1 / 8]` yields explicit polynomial dependence `O_ρ(τ^{(1 - ρ)/(6 - 2ρ)})` with
polynomial `(1 - ρ)^{-1/4}` prefactor as `ρ → 1⁻` (Theorem 1), a vanishing `O(ρ^{3/8})` prefactor
as `ρ → 0⁺` (Theorem 2), the matching negative-correlation MAX-CUT lower bounds (Corollary 3), and
explicit polynomial `τ(ρ, ε) = poly_ρ(ε)` for `(1 - δ)`-stable influences (Corollary 4).

## Main definitions

* `Cslib.BitString.discreteMajorityIsStablestDelta`,
  `Cslib.BitString.discreteMajorityIsStablestTau`: explicit positive parameters `δ` and polynomial
  `τ = Θ_ρ(ε^{(6 - 2ρ)/(1 - ρ)})` for noisy-influence Majority is Stablest on `0 < ρ < 1`, `ε > 0`.

## Main results

* `Cslib.BitString.discreteTwoFunctionBorell_poly`: direct discrete two-function Borell bound
  with polynomial dependence on the common influence `τ_{f, g} = max_i √(Inf_i[f] Inf_i[g])`.
* `Cslib.BitString.discreteMajorityIsStablest_poly`,
  `Cslib.BitString.discreteMajorityIsStablest_balanced_poly`: single-function `[0, 1]` and balanced
  `[-1, 1]` polynomial Majority is Stablest bounds for `0 < ρ < 1`.
* `Cslib.BitString.discreteMajorityIsStablest_zeroKappa`: zero-`κ` bound with vanishing
  `O(ρ^{3/8})` prefactor as `ρ → 0⁺`.
* `Cslib.BitString.discreteMajorityIsStablest_neg_rho_poly`,
  `Cslib.BitString.discreteMajorityIsStablest_neg_rho_zeroKappa`: negative-correlation MAX-CUT
  lower bounds for `-1 < ρ < 0`.
* `Cslib.BitString.discreteMajorityIsStablest_stableInfluence_poly`,
  `Cslib.BitString.discreteMajorityIsStablest_neg_rho_stableInfluence_poly`: explicit
  polynomial-in-`ε` Majority is Stablest for `(1 - δ)`-stable influences on `0 < |ρ| < 1`.

## References

* [E. Mossel, R. O'Donnell, and K. Oleszkiewicz, *Noise stability of functions with low influences:
  Invariance and optimality*][MosselODonnellOleszkiewicz2010]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset ProbabilityTheory Real Set
open scoped BigOperators

/-! ### Elementary inequalities and `η`-optimization -/

private theorem expect_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) : 𝔼 x, f x ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.expect_nonneg fun x _ => (hf x).1,
    (Finset.expect_le_expect fun x _ => (hf x).2).trans_eq (Fintype.expect_const 1)⟩

private theorem variance_le_quarter_of_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    𝔼 x, (f x - 𝔼 y, f y) ^ 2 ≤ 1 / 4 := by
  have hm := expect_mem_Icc hf
  have hsq : 𝔼 x, f x ^ 2 ≤ 𝔼 x, f x :=
    Finset.expect_le_expect fun x _ => by nlinarith [(hf x).1, (hf x).2]
  have hvar : 𝔼 x, (f x - 𝔼 y, f y) ^ 2 = (𝔼 x, f x ^ 2) - (𝔼 x, f x) ^ 2 := by
    have h1 : (fun x : ι → Bool => (f x - 𝔼 y, f y) ^ 2) =
        fun x => f x ^ 2 - 2 * (𝔼 y, f y) * f x + (𝔼 y, f y) ^ 2 := by
      funext x; ring
    rw [h1, expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const]
    ring
  rw [hvar]
  nlinarith [sq_nonneg ((𝔼 x, f x) - 1 / 2)]

/-- Trivial upper bound `𝔼_{(x,y)~_ρ}[Λ_ρ(f x, g y)] - Λ_ρ(𝔼 f, 𝔼 g) ≤ 1 / 4` for `[0, 1]`-valued
functions and `0 ≤ ρ ≤ 1`. -/
private theorem correlated_gaussianQuadrant_sub_le_quarter {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {f g : (ι → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) ≤ 1 / 4 := by
  have hρa : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1⟩
  have hp0 : 0 ≤ (1 - ρ) / 2 := by linarith
  have hp1 : (1 - ρ) / 2 ≤ 1 := by linarith
  have hle_f : (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P =>
      gaussianQuadrant ρ (f x) (g (x + P))) ≤ 𝔼 x, f x := by
    refine Finset.expect_le_expect fun x _ => ?_
    calc bernoulliAverage ((1 - ρ) / 2) (fun P => gaussianQuadrant ρ (f x) (g (x + P)))
        ≤ bernoulliAverage ((1 - ρ) / 2) (fun _ => f x) :=
          bernoulliAverage_mono hp0 hp1 fun P =>
            (gaussianQuadrant_le_min hρa (hf x).1 (hf x).2 (hg (x + P)).1 (hg (x + P)).2).trans
              (min_le_left _ _)
      _ = f x := bernoulliAverage_const _ _
  have hle_g : (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P =>
      gaussianQuadrant ρ (f x) (g (x + P))) ≤ 𝔼 x, g x := by
    calc (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P)))
        ≤ 𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => g (x + P) :=
          Finset.expect_le_expect fun x _ => bernoulliAverage_mono hp0 hp1 fun P =>
            (gaussianQuadrant_le_min hρa (hf x).1 (hf x).2 (hg (x + P)).1 (hg (x + P)).2).trans
              (min_le_right _ _)
      _ = bernoulliAverage ((1 - ρ) / 2) fun P => 𝔼 x, g (x + P) :=
          (bernoulliAverage_expect_comm _ _ _).symm
      _ = bernoulliAverage ((1 - ρ) / 2) fun _ => 𝔼 x, g x := by
          congr 1; funext P; exact Fintype.expect_equiv (Equiv.addRight P) _ _ fun _ => rfl
      _ = 𝔼 x, g x := bernoulliAverage_const _ _
  have hmf := expect_mem_Icc hf
  have hmg := expect_mem_Icc hg
  have hmul : (𝔼 x, f x) * (𝔼 x, g x) ≤ gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) :=
    mul_le_gaussianQuadrant hρ0 hρ1 hmf.1 hmf.2 hmg.1 hmg.2
  have hmin : min (𝔼 x, f x) (𝔼 x, g x) - (𝔼 x, f x) * (𝔼 x, g x) ≤ 1 / 4 := by
    rcases le_total (𝔼 x, f x) (𝔼 x, g x) with h | h
    · rw [min_eq_left h]
      nlinarith [hmf.1, hmf.2, hmg.1, hmg.2, sq_nonneg ((𝔼 x, f x) - 1 / 2)]
    · rw [min_eq_right h]
      nlinarith [hmf.1, hmf.2, hmg.1, hmg.2, sq_nonneg ((𝔼 x, g x) - 1 / 2)]
  have hle_min : (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P =>
      gaussianQuadrant ρ (f x) (g (x + P))) ≤ min (𝔼 x, f x) (𝔼 x, g x) :=
    le_min hle_f hle_g
  linarith

/-- Optimizing `E ≤ c η + B η^{-α}` over `η ∈ (0, 1 / 8]` when `E ≤ 1 / 4`, `2 ≤ c`, `0 < α`,
`0 ≤ B`: yields `E ≤ 2 c (B / c)^{1 / (1 + α)}`. -/
private theorem optimize_eta_bound {E c B α : ℝ} (hc : 2 ≤ c) (hα : 0 < α) (hB : 0 ≤ B)
    (hE_triv : E ≤ 1 / 4)
    (hbound : ∀ η : ℝ, 0 < η → η ≤ 1 / 8 → E ≤ c * η + B * η ^ (-α)) :
    E ≤ 2 * c * (B / c) ^ (1 / (1 + α)) := by
  have hc_pos : 0 < c := by linarith
  have h1α : 0 < 1 + α := by linarith
  rcases hB.eq_or_lt with rfl | hB_pos
  · rw [zero_div, Real.zero_rpow (one_div_ne_zero h1α.ne'), mul_zero]
    by_contra hgt
    push Not at hgt
    set η := min (1 / 8) (E / (2 * c))
    have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hgt (by positivity))
    have hη8 : η ≤ 1 / 8 := min_le_left _ _
    have hηE : η ≤ E / (2 * c) := min_le_right _ _
    have h1 := hbound η hη_pos hη8
    rw [zero_mul, add_zero] at h1
    have h2 : c * η ≤ E / 2 := by
      calc c * η ≤ c * (E / (2 * c)) := mul_le_mul_of_nonneg_left hηE hc_pos.le
        _ = E / 2 := by field_simp [hc_pos.ne']
    linarith
  · set η := (B / c) ^ (1 / (1 + α))
    have hη_pos : 0 < η := Real.rpow_pos_of_pos (div_pos hB_pos hc_pos) _
    by_cases hη8 : η ≤ 1 / 8
    · have h1 := hbound η hη_pos hη8
      have hterm : B * η ^ (-α) = c * η := by
        simp only [η]
        have hbc : 0 < B / c := div_pos hB_pos hc_pos
        calc B * ((B / c) ^ (1 / (1 + α))) ^ (-α)
            = c * ((B / c) ^ (1 : ℝ) * (B / c) ^ (1 / (1 + α) * -α)) := by
              rw [← Real.rpow_mul hbc.le, Real.rpow_one]
              field_simp [hc_pos.ne']
          _ = c * (B / c) ^ (1 + 1 / (1 + α) * -α) := by rw [← Real.rpow_add hbc]
          _ = c * (B / c) ^ (1 / (1 + α)) := by
              congr 2
              field_simp [h1α.ne']
              ring
      linarith
    · push Not at hη8
      have : 1 / 2 < 2 * c * η := by nlinarith
      linarith

/-- Pointwise comparison `𝔼_x f x T_ρ g x ≤ 𝔼_{(x,y)~_ρ}[Λ_ρ(f x, g y)]` for `0 ≤ ρ ≤ 1` and
`f, g ∈ [0, 1]`. -/
private theorem expect_mul_noiseOp_le_correlated_gaussianQuadrant {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {f g : (ι → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    𝔼 x, f x * noiseOp ρ g x ≤
      𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P)) := by
  refine Finset.expect_le_expect fun x _ => ?_
  rw [noiseOp, ← bernoulliAverage_const_mul]
  exact bernoulliAverage_mono (by linarith) (by linarith) fun P =>
    mul_le_gaussianQuadrant hρ0 hρ1 (hf x).1 (hf x).2 (hg (x + P)).1 (hg (x + P)).2

/-- Boundary regularization shift: for `η ∈ (0, 1 / 8]` and `f, g ∈ [0, 1]`, setting
`f_η = (1 - 2η) f + η` and `g_η = (1 - 2η) g + η` costs at most `4η` (or `2η` when
`𝔼 f = 𝔼 g = 1 / 2`). -/
private theorem boundary_reg_shift {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ η : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hη0 : 0 ≤ η) (hη2 : η ≤ 1 / 2)
    {f g : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    let fη : (ι → Bool) → ℝ := fun x => (1 - 2 * η) * f x + η
    let gη : (ι → Bool) → ℝ := fun x => (1 - 2 * η) * g x + η
    (∀ x, fη x ∈ Icc η (1 - η)) ∧ (∀ x, gη x ∈ Icc η (1 - η)) ∧
      (𝔼 x, (fη x - 𝔼 y, fη y) ^ 2) = (1 - 2 * η) ^ 2 * (𝔼 x, (f x - 𝔼 y, f y) ^ 2) ∧
      (𝔼 x, (gη x - 𝔼 y, gη y) ^ 2) = (1 - 2 * η) ^ 2 * (𝔼 x, (g x - 𝔼 y, g y) ^ 2) ∧
      (∀ i, influence i fη = (1 - 2 * η) ^ 2 * influence i f) ∧
      (∀ i, influence i gη = (1 - 2 * η) ^ 2 * influence i g) ∧
      ((𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
        gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) ≤
        (if (𝔼 x, f x) = 1 / 2 ∧ (𝔼 x, g x) = 1 / 2 then 2 * η else 4 * η) +
        ((𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (fη x) (gη (x + P))) -
          gaussianQuadrant ρ (𝔼 x, fη x) (𝔼 x, gη x))) := by
  intro fη gη
  have hρa : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1⟩
  have hmem : ∀ (h : (ι → Bool) → ℝ), (∀ x, h x ∈ Icc (0 : ℝ) 1) →
      ∀ x, (1 - 2 * η) * h x + η ∈ Icc η (1 - η) := fun h hh x =>
    ⟨by nlinarith [(hh x).1], by nlinarith [(hh x).2]⟩
  have hmean : ∀ h : (ι → Bool) → ℝ, 𝔼 x, ((1 - 2 * η) * h x + η) = (1 - 2 * η) * (𝔼 x, h x) + η :=
    fun h => by rw [expect_add_distrib, ← mul_expect, Fintype.expect_const]
  have hvar : ∀ h : (ι → Bool) → ℝ,
      𝔼 x, (((1 - 2 * η) * h x + η) - 𝔼 y, ((1 - 2 * η) * h y + η)) ^ 2 =
        (1 - 2 * η) ^ 2 * 𝔼 x, (h x - 𝔼 y, h y) ^ 2 := fun h => by
    simp only [hmean h]
    conv_rhs => rw [mul_expect]
    exact Finset.expect_congr rfl fun x _ => by ring
  have hinf : ∀ (h : (ι → Bool) → ℝ) (i : ι),
      influence i (fun x => (1 - 2 * η) * h x + η) = (1 - 2 * η) ^ 2 * influence i h := by
    intro h i
    simp only [influence, derivative, mul_expect]
    exact Finset.expect_congr rfl fun x _ => by ring
  have hpt : ∀ x P : ι → Bool,
      gaussianQuadrant ρ (f x) (g (x + P)) - gaussianQuadrant ρ (fη x) (gη (x + P)) ≤ 2 * η := by
    intro x P
    have h1 := abs_gaussianQuadrant_sub_le hρa (f x) (g (x + P)) (fη x) (gη (x + P))
    have ha : |f x - fη x| ≤ η := by
      have heq : f x - fη x = η * (2 * f x - 1) := by simp only [fη]; ring
      rw [heq, abs_mul, abs_of_nonneg hη0]
      have : |2 * f x - 1| ≤ 1 := abs_le.2 ⟨by linarith [(hf x).1], by linarith [(hf x).2]⟩
      nlinarith
    have hb : |g (x + P) - gη (x + P)| ≤ η := by
      have heq : g (x + P) - gη (x + P) = η * (2 * g (x + P) - 1) := by simp only [gη]; ring
      rw [heq, abs_mul, abs_of_nonneg hη0]
      have : |2 * g (x + P) - 1| ≤ 1 :=
        abs_le.2 ⟨by linarith [(hg (x + P)).1], by linarith [(hg (x + P)).2]⟩
      nlinarith
    linarith [(abs_le.1 h1).2]
  have hexp_diff :
      (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
        (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (fη x) (gη (x + P))) ≤
      2 * η := by
    rw [← expect_sub_distrib]
    refine (Finset.expect_le_expect fun x _ => ?_).trans_eq (Fintype.expect_const _)
    rw [← bernoulliAverage_sub]
    exact (bernoulliAverage_mono (by linarith) (by linarith) (hpt x)).trans_eq
      (bernoulliAverage_const _ _)
  have hmean_diff :
      gaussianQuadrant ρ (𝔼 x, fη x) (𝔼 x, gη x) - gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) ≤
        if (𝔼 x, f x) = 1 / 2 ∧ (𝔼 x, g x) = 1 / 2 then 0 else 2 * η := by
    split_ifs with hbal
    · rw [hmean f, hmean g, hbal.1, hbal.2]
      have he : (1 - 2 * η) * (1 / 2) + η = 1 / 2 := by ring
      rw [he, sub_self]
    · have h1 := abs_gaussianQuadrant_sub_le hρa (𝔼 x, fη x) (𝔼 x, gη x) (𝔼 x, f x) (𝔼 x, g x)
      have hdist : ∀ h : (ι → Bool) → ℝ, (∀ x, h x ∈ Icc (0 : ℝ) 1) →
          |(𝔼 x, ((1 - 2 * η) * h x + η)) - (𝔼 x, h x)| ≤ η := fun h hh => by
        have hmh := expect_mem_Icc hh
        rw [hmean h]
        have heq : (1 - 2 * η) * (𝔼 x, h x) + η - (𝔼 x, h x) = η * (1 - 2 * (𝔼 x, h x)) := by ring
        rw [heq, abs_mul, abs_of_nonneg hη0]
        have : |1 - 2 * (𝔼 x, h x)| ≤ 1 := abs_le.2 ⟨by linarith [hmh.2], by linarith [hmh.1]⟩
        nlinarith
      have ha : |(𝔼 x, fη x) - (𝔼 x, f x)| ≤ η := hdist f hf
      have hb : |(𝔼 x, gη x) - (𝔼 x, g x)| ≤ η := hdist g hg
      linarith [(abs_le.1 h1).2]
  refine ⟨hmem f hf, hmem g hg, hvar f, hvar g, hinf f, hinf g, ?_⟩
  split_ifs at hmean_diff ⊢ <;> linarith

/-! ### Coordinate peeling and Doob martingale telescoping on `Fin n → Bool` -/

private theorem fin_cons_add_fin_cons {n : ℕ} (b p : Bool) (x P : Fin n → Bool) :
    (Fin.cons (α := fun _ => Bool) b x) + (Fin.cons (α := fun _ => Bool) p P) =
      Fin.cons (α := fun _ => Bool) (b ^^ p) (x + P) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [Pi.add_apply, Bool.add_eq_xor]
  · intro j
    simp [Pi.add_apply, Bool.add_eq_xor]

private theorem update_fin_cons_zero {n : ℕ} (b b' : Bool) (x : Fin n → Bool) :
    Function.update (Fin.cons (α := fun _ => Bool) b x) 0 b' =
      Fin.cons (α := fun _ => Bool) b' x := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    simp

private theorem update_fin_cons_succ {n : ℕ} (b b' : Bool) (j : Fin n) (x : Fin n → Bool) :
    Function.update (Fin.cons (α := fun _ => Bool) b x) j.succ b' =
      Fin.cons (α := fun _ => Bool) b (Function.update x j b') := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
  · intro k
    by_cases h : k = j
    · subst h; simp
    · simp [Function.update_of_ne h, Function.update_of_ne (Fin.succ_injective _ |>.ne h)]

private noncomputable def peelAvg {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x' => (f (Fin.cons false x') + f (Fin.cons true x')) / 2

private noncomputable def peelDiff {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x' => (f (Fin.cons false x') - f (Fin.cons true x')) / 2

/-- **One-step Doob peeling identity**: peeling coordinate `0` of `Fin (n + 1) → Bool` decomposes
the correlated quadrant expectation into the `Fin n` expectation of `(peelAvg f, peelAvg g)` plus
the correlated expectation of the 2-point Borell defect `Δ_ρ(peelAvg f, peelAvg g; peelDiff f,
peelDiff g)`. -/
private theorem correlated_gaussianQuadrant_peel {n : ℕ} (ρ : ℝ)
    (f g : (Fin (n + 1) → Bool) → ℝ) :
    (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
      (𝔼 x', bernoulliAverage ((1 - ρ) / 2) fun P' =>
        gaussianQuadrant ρ (peelAvg f x') (peelAvg g (x' + P'))) =
    𝔼 x', bernoulliAverage ((1 - ρ) / 2) fun P' =>
      twoPointBorellDefect ρ (peelAvg f x') (peelAvg g (x' + P'))
        (peelDiff f x') (peelDiff g (x' + P')) := by
  rw [Fin.expect_univ_cons_bool]
  simp_rw [bernoulliAverage_cons, fin_cons_add_fin_cons, Bool.false_xor, Bool.true_xor,
    Bool.not_false, Bool.not_true]
  rw [← expect_add_distrib, expect_div, ← expect_sub_distrib]
  refine Finset.expect_congr rfl fun x' _ => ?_
  simp only [← bernoulliAverage_const_mul, ← bernoulliAverage_add, div_eq_inv_mul,
    ← bernoulliAverage_sub]
  congr 1
  funext P'
  have hf_f : f (Fin.cons false x') = peelAvg f x' + peelDiff f x' := by
    simp only [peelAvg, peelDiff]; ring
  have hf_t : f (Fin.cons true x') = peelAvg f x' - peelDiff f x' := by
    simp only [peelAvg, peelDiff]; ring
  have hg_f : g (Fin.cons false (x' + P')) = peelAvg g (x' + P') + peelDiff g (x' + P') := by
    simp only [peelAvg, peelDiff]; ring
  have hg_t : g (Fin.cons true (x' + P')) = peelAvg g (x' + P') - peelDiff g (x' + P') := by
    simp only [peelAvg, peelDiff]; ring
  rw [hf_f, hf_t, hg_f, hg_t]
  unfold twoPointBorellDefect
  ring

private theorem correlated_gaussianQuadrant_sub_peel {n : ℕ} (ρ : ℝ)
    (f g : (Fin (n + 1) → Bool) → ℝ) :
    (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) =
    (𝔼 x', bernoulliAverage ((1 - ρ) / 2) fun P' =>
      twoPointBorellDefect ρ (peelAvg f x') (peelAvg g (x' + P'))
        (peelDiff f x') (peelDiff g (x' + P'))) +
    ((𝔼 x', bernoulliAverage ((1 - ρ) / 2) fun P' =>
      gaussianQuadrant ρ (peelAvg f x') (peelAvg g (x' + P'))) -
      gaussianQuadrant ρ (𝔼 x', peelAvg f x') (𝔼 x', peelAvg g x')) := by
  have hm (h : (Fin (n + 1) → Bool) → ℝ) : (𝔼 x', peelAvg h x') = 𝔼 x, h x := by
    simp only [peelAvg]; rw [Fin.expect_univ_cons_bool, ← expect_add_distrib, expect_div]
  rw [← hm f, ← hm g, ← correlated_gaussianQuadrant_peel ρ f g]
  ring

/-- Peeling coordinate `0` preserves range, preserves mean, splits variance orthogonally as
`Var[f] = Var[peelAvg f] + 𝔼[(peelDiff f)²]` with `𝔼[(peelDiff f)²] = Inf_0[f]`, and decreases
remaining influences `Inf_j[peelAvg f] ≤ Inf_{j+1}[f]`. -/
private theorem peel_stats {n : ℕ} {a b : ℝ} {f : (Fin (n + 1) → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Icc a b) :
    (∀ x', peelAvg f x' ∈ Icc a b) ∧
      (∀ x', peelAvg f x' + peelDiff f x' ∈ Icc a b ∧ peelAvg f x' - peelDiff f x' ∈ Icc a b) ∧
      (𝔼 x', peelAvg f x') = (𝔼 x, f x) ∧
      (𝔼 x', peelDiff f x' ^ 2) = influence 0 f ∧
      (𝔼 x, (f x - 𝔼 y, f y) ^ 2) =
        (𝔼 x', (peelAvg f x' - 𝔼 y', peelAvg f y') ^ 2) + 𝔼 x', peelDiff f x' ^ 2 ∧
      (∀ j : Fin n, influence j (peelAvg f) ≤ influence j.succ f) := by
  have hmean : (𝔼 x', peelAvg f x') = 𝔼 x, f x := by
    simp only [peelAvg]; rw [Fin.expect_univ_cons_bool, ← expect_add_distrib, expect_div]
  have hinf0 : (𝔼 x', peelDiff f x' ^ 2) = influence 0 f := by
    rw [influence, Fin.expect_univ_cons_bool]
    have hderiv (b' : Bool) (x' : Fin n → Bool) :
        derivative 0 f (Fin.cons b' x') = peelDiff f x' := by
      simp only [derivative, update_fin_cons_zero, peelDiff]
    simp only [hderiv]
    ring
  have hvar : (𝔼 x, (f x - 𝔼 y, f y) ^ 2) =
      (𝔼 x', (peelAvg f x' - 𝔼 y', peelAvg f y') ^ 2) + 𝔼 x', peelDiff f x' ^ 2 := by
    rw [← hmean]
    set μ := 𝔼 y', peelAvg f y'
    rw [Fin.expect_univ_cons_bool, ← expect_add_distrib, expect_div, ← expect_add_distrib]
    refine Finset.expect_congr rfl fun x' _ => ?_
    have hf_f : f (Fin.cons false x') = peelAvg f x' + peelDiff f x' := by
      simp only [peelAvg, peelDiff]; ring
    have hf_t : f (Fin.cons true x') = peelAvg f x' - peelDiff f x' := by
      simp only [peelAvg, peelDiff]; ring
    rw [hf_f, hf_t]
    ring
  have hinf_succ : ∀ j : Fin n, influence j (peelAvg f) ≤ influence j.succ f := fun j => by
    rw [influence, influence, Fin.expect_univ_cons_bool, ← expect_add_distrib, expect_div]
    refine Finset.expect_le_expect fun x' _ => ?_
    have hdj : derivative j (peelAvg f) x' =
        (derivative j.succ f (Fin.cons false x') + derivative j.succ f (Fin.cons true x')) / 2 := by
      simp only [derivative, peelAvg, update_fin_cons_succ]
      ring
    rw [hdj]
    nlinarith [sq_nonneg (derivative j.succ f (Fin.cons false x') -
      derivative j.succ f (Fin.cons true x'))]
  refine ⟨fun x' => ⟨by
        simp only [peelAvg]
        linarith [(hf (Fin.cons false x')).1, (hf (Fin.cons true x')).1],
      by
        simp only [peelAvg]
        linarith [(hf (Fin.cons false x')).2, (hf (Fin.cons true x')).2]⟩,
    fun x' => ⟨by
        have heq : peelAvg f x' + peelDiff f x' = f (Fin.cons false x') := by
          simp only [peelAvg, peelDiff]; ring
        rw [heq]; exact hf _,
      by
        have heq : peelAvg f x' - peelDiff f x' = f (Fin.cons true x') := by
          simp only [peelAvg, peelDiff]; ring
        rw [heq]; exact hf _⟩,
    hmean, hinf0, hvar, hinf_succ⟩

/-- Exact `L²` hypercontractive collapse at `p_* = 2 / (1 + ρ)`:
`𝔼_x |d x|^{p_*} T_ρ(|e|^{p_*})(x) ≤ (𝔼 d²)^{1/(1+ρ)} (𝔼 e²)^{1/(1+ρ)}`. -/
private theorem expect_rpow_noiseOp_rpow_le_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (d e : (ι → Bool) → ℝ) :
    𝔼 x, |d x| ^ (2 / (1 + ρ)) * noiseOp ρ (fun y => |e y| ^ (2 / (1 + ρ))) x ≤
      (𝔼 x, d x ^ 2) ^ (1 / (1 + ρ)) * (𝔼 y, e y ^ 2) ^ (1 / (1 + ρ)) := by
  have h1p : 0 < 1 + ρ := by linarith
  have hhc := expect_mul_noiseOp_le_lpNorm_mul_lpNorm (r := ρ) (s := ρ) (ρ := ρ)
    hρ0.le hρ1.le hρ0.le hρ1.le hρ0.le (Real.sqrt_mul_self hρ0.le).ge
    (fun x => |d x| ^ (2 / (1 + ρ))) (fun y => |e y| ^ (2 / (1 + ρ)))
  have hlp : ∀ h : (ι → Bool) → ℝ,
      lpNorm (1 + ρ) (fun x => |h x| ^ (2 / (1 + ρ))) = (𝔼 x, h x ^ 2) ^ (1 / (1 + ρ)) := by
    intro h
    rw [lpNorm_of_nonneg _ (fun x => Real.rpow_nonneg (abs_nonneg _) _), one_div]
    congr 1
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [← Real.rpow_mul (abs_nonneg (h x)), div_mul_cancel₀ 2 h1p.ne', Real.rpow_two, sq_abs]
  rwa [hlp d, hlp e] at hhc

/-- Asymmetric hypercontractive collapse for the zero-`κ` theorem (`θ₁ = (1 - ρ²) / (3 (1 + ρ²))`):
`𝔼_x |d x|^{1+3θ₁} T_ρ(|e|^{1-θ₁})(x) ≤ (𝔼 d²)^{(1+3θ₁)/2} (𝔼 e²)^{(1-θ₁)/2}`. -/
private theorem expect_rpow_noiseOp_rpow_le_sq_zeroKappa {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (d e : (ι → Bool) → ℝ) :
    let θ₁ := (1 - ρ ^ 2) / (3 * (1 + ρ ^ 2))
    𝔼 x, |d x| ^ (1 + 3 * θ₁) * noiseOp ρ (fun y => |e y| ^ (1 - θ₁)) x ≤
      (𝔼 x, d x ^ 2) ^ ((1 + 3 * θ₁) / 2) * (𝔼 y, e y ^ 2) ^ ((1 - θ₁) / 2) := by
  intro θ₁
  have h1ρ2 : 0 < 1 + ρ ^ 2 := by positivity
  have hθ0 : 0 < θ₁ := div_pos (by nlinarith) (by positivity)
  have hθ1 : θ₁ < 1 / 3 := by
    simp only [θ₁]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h1mθ : 0 < 1 - θ₁ := by linarith
  have hprod_id : (1 + 3 * θ₁) * (1 + ρ ^ 2) = 2 := by
    simp only [θ₁]; field_simp [h1ρ2.ne']; ring
  have hhc := expect_mul_noiseOp_le_lpNorm_mul_lpNorm (r := ρ ^ 2) (s := 1) (ρ := ρ)
    (sq_nonneg ρ) (by nlinarith) zero_le_one le_rfl hρ0.le
    (by rw [mul_one, Real.sqrt_sq hρ0.le])
    (fun x => |d x| ^ (1 + 3 * θ₁)) (fun y => |e y| ^ (1 - θ₁))
  have hlp1 : lpNorm (1 + ρ ^ 2) (fun x => |d x| ^ (1 + 3 * θ₁)) =
      (𝔼 x, d x ^ 2) ^ ((1 + 3 * θ₁) / 2) := by
    rw [lpNorm_of_nonneg _ (fun x => Real.rpow_nonneg (abs_nonneg _) _)]
    have hexp : (1 + ρ ^ 2)⁻¹ = (1 + 3 * θ₁) / 2 := by
      have : (1 + 3 * θ₁) / 2 * (1 + ρ ^ 2) = 1 := by linarith
      exact inv_eq_of_mul_eq_one_left this
    rw [hexp]
    congr 1
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [← Real.rpow_mul (abs_nonneg (d x)), hprod_id, Real.rpow_two, sq_abs]
  have hlp2 : lpNorm (1 + 1) (fun y => |e y| ^ (1 - θ₁)) ≤ (𝔼 y, e y ^ 2) ^ ((1 - θ₁) / 2) := by
    have he2 : lpNorm (1 + 1) (fun y => |e y| ^ (1 - θ₁)) =
        (lpNorm (2 * (1 - θ₁)) e) ^ (1 - θ₁) := by
      rw [one_add_one_eq_two, lpNorm_of_nonneg _ (fun y => Real.rpow_nonneg (abs_nonneg _) _),
        lpNorm, ← Real.rpow_mul (expect_abs_rpow_nonneg _ e)]
      have hexp : (2 * (1 - θ₁))⁻¹ * (1 - θ₁) = (2 : ℝ)⁻¹ := by
        field_simp [h1mθ.ne']
      rw [hexp]
      congr 1
      refine Finset.expect_congr rfl fun y _ => ?_
      rw [← Real.rpow_mul (abs_nonneg (e y)), mul_comm]
    rw [he2]
    have hmono := lpNorm_le_lpNorm_of_exponent_le (p := 2 * (1 - θ₁)) (q := 2)
      (by linarith) (by linarith) e
    have hpow := Real.rpow_le_rpow (lpNorm_nonneg _ e) hmono h1mθ.le
    refine hpow.trans_eq ?_
    rw [lpNorm_two, Real.sqrt_eq_rpow, ← Real.rpow_mul (expect_nonneg fun _ _ => sq_nonneg _)]
    congr 1; ring
  exact hhc.trans (by rw [hlp1]; exact mul_le_mul_of_nonneg_left hlp2 (by positivity))

private theorem variance_fin_zero (f : (Fin 0 → Bool) → ℝ) :
    (𝔼 x, (f x - 𝔼 y, f y) ^ 2) = 0 := by
  have hconst (x : Fin 0 → Bool) : f x = 𝔼 y, f y := by
    have h : (fun y : Fin 0 → Bool => f y) = fun _ => f x :=
      funext fun y => congrArg f (Subsingleton.elim y x)
    rw [h, Fintype.expect_const]
  exact (Finset.expect_congr rfl fun x _ => by
    rw [hconst x, sub_self, zero_pow two_ne_zero]).trans (Fintype.expect_const 0)

private theorem correlated_gaussianQuadrant_fin_zero (ρ : ℝ) (f g : (Fin 0 → Bool) → ℝ) :
    (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) = 0 := by
  let x₀ : Fin 0 → Bool := Fin.elim0
  have hconst_f : (𝔼 x, f x) = f x₀ := by
    have h : f = fun _ => f x₀ := funext fun x => congrArg f (Subsingleton.elim x x₀)
    rw [h, Fintype.expect_const]
  have hconst_g : (𝔼 x, g x) = g x₀ := by
    have h : g = fun _ => g x₀ := funext fun x => congrArg g (Subsingleton.elim x x₀)
    rw [h, Fintype.expect_const]
  have hterm : (fun x : Fin 0 → Bool => bernoulliAverage ((1 - ρ) / 2) fun P =>
      gaussianQuadrant ρ (f x) (g (x + P))) = fun _ => gaussianQuadrant ρ (f x₀) (g x₀) := by
    funext x
    have hsub : (fun P : Fin 0 → Bool => gaussianQuadrant ρ (f x) (g (x + P))) =
        fun _ => gaussianQuadrant ρ (f x₀) (g x₀) :=
      funext fun P => by rw [Subsingleton.elim x x₀, Subsingleton.elim (x₀ + P) x₀]
    rw [hsub, bernoulliAverage_const]
  rw [hterm, Fintype.expect_const, hconst_f, hconst_g, sub_self]

/-- Inductive Doob martingale bound for Theorem 1 on `Fin n → Bool` with values in `[η, 1 - η]`. -/
private theorem discreteTwoFunctionBorell_eta_fin {ρ η : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) :
    ∀ (n : ℕ) (f g : (Fin n → Bool) → ℝ),
      (∀ x, f x ∈ Icc η (1 - η)) → (∀ x, g x ∈ Icc η (1 - η)) →
      ∃ (vf vg : Fin n → ℝ),
        (∀ i, 0 ≤ vf i ∧ vf i ≤ influence i f) ∧
        (∀ i, 0 ≤ vg i ∧ vg i ≤ influence i g) ∧
        (∑ i, vf i = 𝔼 x, (f x - 𝔼 y, f y) ^ 2) ∧
        (∑ i, vg i = 𝔼 x, (g x - 𝔼 y, g y) ^ 2) ∧
        (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
          gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) ≤
          discreteBorellConst ρ * η ^ (-((5 - 3 * ρ) / (1 + ρ))) *
            ∑ i, vf i ^ (1 / (1 + ρ)) * vg i ^ (1 / (1 + ρ)) := by
  intro n
  induction n with
  | zero =>
    intro f g _ _
    refine ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      by simp only [Fin.sum_univ_zero, variance_fin_zero],
      by simp only [Fin.sum_univ_zero, variance_fin_zero],
      by simp only [Fin.sum_univ_zero, mul_zero, correlated_gaussianQuadrant_fin_zero, le_rfl]⟩
  | succ n ih =>
    intro f g hf hg
    obtain ⟨hf₀, hfd, _, hinf0_f, hvar_f, hinf_f⟩ := peel_stats hf
    obtain ⟨hg₀, hge, _, hinf0_g, hvar_g, hinf_g⟩ := peel_stats hg
    obtain ⟨vf', vg', hvf', hvg', hsum_f', hsum_g', hstep_ih⟩ := ih (peelAvg f) (peelAvg g) hf₀ hg₀
    set C := discreteBorellConst ρ * η ^ (-((5 - 3 * ρ) / (1 + ρ)))
    have hC_nonneg : 0 ≤ C := mul_nonneg (discreteBorellConst_pos hρ0 hρ1).le (by positivity)
    have hone_step :
        (𝔼 x', bernoulliAverage ((1 - ρ) / 2) fun P' =>
            twoPointBorellDefect ρ (peelAvg f x') (peelAvg g (x' + P'))
              (peelDiff f x') (peelDiff g (x' + P'))) ≤
          C * ((𝔼 x', peelDiff f x' ^ 2) ^ (1 / (1 + ρ)) *
            (𝔼 y', peelDiff g y' ^ 2) ^ (1 / (1 + ρ))) := by
      have hpt : ∀ x' : Fin n → Bool,
          (bernoulliAverage ((1 - ρ) / 2) fun P' =>
              twoPointBorellDefect ρ (peelAvg f x') (peelAvg g (x' + P'))
                (peelDiff f x') (peelDiff g (x' + P'))) ≤
            C * (|peelDiff f x'| ^ (2 / (1 + ρ)) *
              noiseOp ρ (fun y' => |peelDiff g y'| ^ (2 / (1 + ρ))) x') := fun x' => by
        calc _ ≤ bernoulliAverage ((1 - ρ) / 2) fun P' =>
                C * |peelDiff f x'| ^ (2 / (1 + ρ)) *
                  |peelDiff g (x' + P')| ^ (2 / (1 + ρ)) :=
              bernoulliAverage_mono (by linarith) (by linarith) fun P' =>
                twoPointBorellDefect_le_mixed_rpow hρ0 hρ1 hη0 hη8
                  (hfd x').1 (hfd x').2 (hge (x' + P')).1 (hge (x' + P')).2
          _ = C * |peelDiff f x'| ^ (2 / (1 + ρ)) *
                noiseOp ρ (fun y' => |peelDiff g y'| ^ (2 / (1 + ρ))) x' := by
              rw [bernoulliAverage_const_mul]; rfl
          _ = _ := by ring
      calc _ ≤ 𝔼 x', C * (|peelDiff f x'| ^ (2 / (1 + ρ)) *
              noiseOp ρ (fun y' => |peelDiff g y'| ^ (2 / (1 + ρ))) x') :=
            Finset.expect_le_expect fun x' _ => hpt x'
        _ = C * 𝔼 x', |peelDiff f x'| ^ (2 / (1 + ρ)) *
              noiseOp ρ (fun y' => |peelDiff g y'| ^ (2 / (1 + ρ))) x' := (mul_expect _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (expect_rpow_noiseOp_rpow_le_sq hρ0 hρ1 (peelDiff f) (peelDiff g)) hC_nonneg
    refine ⟨Fin.cons (𝔼 x', peelDiff f x' ^ 2) vf', Fin.cons (𝔼 y', peelDiff g y' ^ 2) vg',
      fun i => Fin.cases ⟨expect_nonneg fun _ _ => sq_nonneg _, hinf0_f.le⟩
        (fun j => ⟨(hvf' j).1, (hvf' j).2.trans (hinf_f j)⟩) i,
      fun i => Fin.cases ⟨expect_nonneg fun _ _ => sq_nonneg _, hinf0_g.le⟩
        (fun j => ⟨(hvg' j).1, (hvg' j).2.trans (hinf_g j)⟩) i,
      by simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hsum_f', hvar_f]; ring,
      by simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hsum_g', hvar_g]; ring, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [correlated_gaussianQuadrant_sub_peel ρ f g, mul_add]
    exact add_le_add hone_step hstep_ih

/-- One-step hypercontractive defect bound for Theorem 2 (zero-`κ`) when `g = f` or
`g(y) = 1 - f(!y)`. -/
private theorem zeroKappa_peel_one_step {n : ℕ} {ρ η : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) {f g : (Fin (n + 1) → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Icc η (1 - η)) (hg : ∀ x, g x ∈ Icc η (1 - η))
    (he_sq_eq : (𝔼 y', peelDiff g y' ^ 2) = 𝔼 x', peelDiff f x' ^ 2) :
    let θ₁ := (1 - ρ ^ 2) / (3 * (1 + ρ ^ 2))
    (𝔼 x', bernoulliAverage ((1 - ρ) / 2) fun P' =>
        twoPointBorellDefect ρ (peelAvg f x') (peelAvg g (x' + P'))
          (peelDiff f x') (peelDiff g (x' + P'))) ≤
      (2 : ℝ) ^ θ₁ * (ρ / (√(1 - ρ ^ 2) ^ (1 + 4 * θ₁) * η ^ (1 + 2 * θ₁))) *
        (𝔼 x', peelDiff f x' ^ 2) ^ (1 + θ₁) := by
  intro θ₁
  have hfd := (peel_stats hf).2.1
  have hge := (peel_stats hg).2.1
  set C0 := (2 : ℝ) ^ (-(1 - θ₁)) * (ρ / (√(1 - ρ ^ 2) ^ (1 + 4 * θ₁) * η ^ (1 + 2 * θ₁)))
  set C1 := (2 : ℝ) ^ θ₁ * (ρ / (√(1 - ρ ^ 2) ^ (1 + 4 * θ₁) * η ^ (1 + 2 * θ₁)))
  have hs : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith)
  have hC0_nonneg : 0 ≤ C0 := by positivity
  have h2C0 : C0 * 2 = C1 := by
    have hpow : (2 : ℝ) ^ (-(1 - θ₁)) * 2 = (2 : ℝ) ^ θ₁ := by
      conv_lhs => rhs; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add two_pos]; congr 1; ring
    simp only [C0, C1]; rw [← hpow]; ring
  have hterm1 :
      𝔼 x', |peelDiff f x'| ^ (1 + 3 * θ₁) *
        noiseOp ρ (fun y' => |peelDiff g y'| ^ (1 - θ₁)) x' ≤
      (𝔼 x', peelDiff f x' ^ 2) ^ ((1 + 3 * θ₁) / 2) *
        (𝔼 y', peelDiff g y' ^ 2) ^ ((1 - θ₁) / 2) :=
    expect_rpow_noiseOp_rpow_le_sq_zeroKappa hρ0 hρ1 (peelDiff f) (peelDiff g)
  have hterm2 :
      𝔼 x', |peelDiff f x'| ^ (1 - θ₁) *
        noiseOp ρ (fun y' => |peelDiff g y'| ^ (1 + 3 * θ₁)) x' ≤
      (𝔼 y', peelDiff g y' ^ 2) ^ ((1 + 3 * θ₁) / 2) *
        (𝔼 x', peelDiff f x' ^ 2) ^ ((1 - θ₁) / 2) := by
    rw [expect_mul_noiseOp_comm]
    simpa only [mul_comm (noiseOp ρ _ _)] using
      expect_rpow_noiseOp_rpow_le_sq_zeroKappa hρ0 hρ1 (peelDiff g) (peelDiff f)
  have hpow_comb : (𝔼 x', peelDiff f x' ^ 2) ^ ((1 + 3 * θ₁) / 2) *
      (𝔼 x', peelDiff f x' ^ 2) ^ ((1 - θ₁) / 2) = (𝔼 x', peelDiff f x' ^ 2) ^ (1 + θ₁) := by
    have h0 : 0 ≤ 𝔼 x', peelDiff f x' ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
    have hθ0 : 0 < θ₁ := div_pos (by nlinarith) (by positivity)
    have hθ1 : θ₁ < 1 / 3 := by
      simp only [θ₁]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    rcases h0.eq_or_lt with hzero | hpos
    · rw [← hzero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith),
        Real.zero_rpow (by linarith), zero_mul]
    · rw [← Real.rpow_add hpos]; congr 1; ring
  have hpt : ∀ x' : Fin n → Bool,
      (bernoulliAverage ((1 - ρ) / 2) fun P' =>
          twoPointBorellDefect ρ (peelAvg f x') (peelAvg g (x' + P'))
            (peelDiff f x') (peelDiff g (x' + P'))) ≤
        C0 * (|peelDiff f x'| ^ (1 + 3 * θ₁) *
            noiseOp ρ (fun y' => |peelDiff g y'| ^ (1 - θ₁)) x' +
          |peelDiff f x'| ^ (1 - θ₁) *
            noiseOp ρ (fun y' => |peelDiff g y'| ^ (1 + 3 * θ₁)) x') := fun x' => by
    calc _ ≤ bernoulliAverage ((1 - ρ) / 2) fun P' =>
            C0 * (|peelDiff f x'| ^ (1 + 3 * θ₁) * |peelDiff g (x' + P')| ^ (1 - θ₁) +
              |peelDiff f x'| ^ (1 - θ₁) * |peelDiff g (x' + P')| ^ (1 + 3 * θ₁)) :=
          bernoulliAverage_mono (by linarith) (by linarith) fun P' =>
            twoPointBorellDefect_le_mixed_zeroKappa hρ0 hρ1 hη0 hη8
              (hfd x').1 (hfd x').2 (hge (x' + P')).1 (hge (x' + P')).2
      _ = _ := by
          rw [bernoulliAverage_const_mul, bernoulliAverage_add,
            bernoulliAverage_const_mul, bernoulliAverage_const_mul]; rfl
  calc _ ≤ 𝔼 x', C0 * (|peelDiff f x'| ^ (1 + 3 * θ₁) *
          noiseOp ρ (fun y' => |peelDiff g y'| ^ (1 - θ₁)) x' +
        |peelDiff f x'| ^ (1 - θ₁) *
          noiseOp ρ (fun y' => |peelDiff g y'| ^ (1 + 3 * θ₁)) x') :=
        Finset.expect_le_expect fun x' _ => hpt x'
    _ = C0 * ((𝔼 x', |peelDiff f x'| ^ (1 + 3 * θ₁) *
            noiseOp ρ (fun y' => |peelDiff g y'| ^ (1 - θ₁)) x') +
          𝔼 x', |peelDiff f x'| ^ (1 - θ₁) *
            noiseOp ρ (fun y' => |peelDiff g y'| ^ (1 + 3 * θ₁)) x') := by
        rw [← mul_expect, expect_add_distrib]
    _ ≤ C0 * ((𝔼 x', peelDiff f x' ^ 2) ^ (1 + θ₁) + (𝔼 x', peelDiff f x' ^ 2) ^ (1 + θ₁)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC0_nonneg
        rw [he_sq_eq, hpow_comb] at hterm1 hterm2
        exact add_le_add hterm1 hterm2
    _ = C1 * (𝔼 x', peelDiff f x' ^ 2) ^ (1 + θ₁) := by rw [← two_mul, ← mul_assoc, h2C0]

/-- Inductive Doob martingale bound for Theorem 2 (zero-`κ`) on `Fin n → Bool` with values in
`[η, 1 - η]`, for any pair `(f, g)` (specialized to both `g = f` and `g(y) = 1 - f(!y)`). -/
private theorem discreteZeroKappa_eta_fin {ρ η : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) :
    let θ₁ := (1 - ρ ^ 2) / (3 * (1 + ρ ^ 2))
    ∀ (n : ℕ) (f g : (Fin n → Bool) → ℝ),
      (∀ x, f x ∈ Icc η (1 - η)) → (∀ x, g x ∈ Icc η (1 - η)) →
      ((g = f) ∨ (g = fun y => 1 - f (fun i => !y i))) →
      ∃ vf : Fin n → ℝ,
        (∀ i, 0 ≤ vf i ∧ vf i ≤ influence i f) ∧
        (∑ i, vf i = 𝔼 x, (f x - 𝔼 y, f y) ^ 2) ∧
        (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
          gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) ≤
          (2 : ℝ) ^ θ₁ * (ρ / (√(1 - ρ ^ 2) ^ (1 + 4 * θ₁) * η ^ (1 + 2 * θ₁))) *
            ∑ i, vf i ^ (1 + θ₁) := by
  intro θ₁ n
  induction n with
  | zero =>
    intro f g _ _ _
    refine ⟨Fin.elim0, fun i => Fin.elim0 i,
      by simp only [Fin.sum_univ_zero, variance_fin_zero],
      by simp only [Fin.sum_univ_zero, mul_zero, correlated_gaussianQuadrant_fin_zero, le_rfl]⟩
  | succ n ih =>
    intro f g hf hg hrel
    obtain ⟨hf₀, _, _, hinf0_f, hvar_f, hinf_f⟩ := peel_stats hf
    have hg₀ := (peel_stats hg).1
    have hcons_not (b : Bool) (y' : Fin n → Bool) :
        (fun i : Fin (n + 1) => !(Fin.cons (α := fun _ => Bool) b y' i)) =
          Fin.cons (α := fun _ => Bool) (!b) (fun i => !y' i) := by
      funext i; refine Fin.cases ?_ ?_ i <;> simp
    have hrel₀ : peelAvg g = peelAvg f ∨
        peelAvg g = fun y' => 1 - peelAvg f (fun i => !y' i) := by
      rcases hrel with rfl | rfl
      · exact Or.inl rfl
      · right; funext y'
        simp only [peelAvg, hcons_not false y', hcons_not true y', Bool.not_false, Bool.not_true]
        ring
    have he_sq_eq : (𝔼 y', peelDiff g y' ^ 2) = 𝔼 x', peelDiff f x' ^ 2 := by
      rcases hrel with rfl | rfl
      · rfl
      · have he_eq (y' : Fin n → Bool) :
            peelDiff (fun y => 1 - f (fun i => !y i)) y' = peelDiff f (fun i => !y' i) := by
          simp only [peelDiff, hcons_not false y', hcons_not true y', Bool.not_false, Bool.not_true]
          ring
        simp_rw [he_eq]
        exact Fintype.expect_comp_not fun x' => peelDiff f x' ^ 2
    obtain ⟨vf', hvf', hsum_f', hstep_ih⟩ := ih (peelAvg f) (peelAvg g) hf₀ hg₀ hrel₀
    have hone_step := zeroKappa_peel_one_step hρ0 hρ1 hη0 hη8 hf hg he_sq_eq
    refine ⟨Fin.cons (𝔼 x', peelDiff f x' ^ 2) vf',
      fun i => Fin.cases ⟨expect_nonneg fun _ _ => sq_nonneg _, hinf0_f.le⟩
        (fun j => ⟨(hvf' j).1, (hvf' j).2.trans (hinf_f j)⟩) i,
      by simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hsum_f', hvar_f]; ring, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [correlated_gaussianQuadrant_sub_peel ρ f g, mul_add]
    exact add_le_add hone_step hstep_ih

/-- Transporting the correlated quadrant expectation along a coordinate equivalence `ι ≃ κ`. -/
private theorem correlated_gaussianQuadrant_comp_arrowCongr {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (ρ : ℝ)
    (f g : (κ → Bool) → ℝ) :
    (𝔼 x : ι → Bool, bernoulliAverage ((1 - ρ) / 2) fun P : ι → Bool =>
        gaussianQuadrant ρ (f fun j => x (e.symm j)) (g fun j => (x + P) (e.symm j))) =
      𝔼 x : κ → Bool, bernoulliAverage ((1 - ρ) / 2) fun P =>
        gaussianQuadrant ρ (f x) (g (x + P)) := by
  have hinner (x : ι → Bool) :
      (bernoulliAverage ((1 - ρ) / 2) fun P : ι → Bool =>
          gaussianQuadrant ρ (f fun j => x (e.symm j)) (g fun j => (x + P) (e.symm j))) =
        bernoulliAverage ((1 - ρ) / 2) fun Q : κ → Bool =>
          gaussianQuadrant ρ (f fun j => x (e.symm j)) (g ((fun j => x (e.symm j)) + Q)) :=
    bernoulliAverage_reindex e ((1 - ρ) / 2) fun Q =>
      gaussianQuadrant ρ (f fun j => x (e.symm j)) (g ((fun j => x (e.symm j)) + Q))
  simp_rw [hinner]
  exact Fintype.expect_comp_arrowCongr e fun y =>
    bernoulliAverage ((1 - ρ) / 2) fun Q => gaussianQuadrant ρ (f y) (g (y + Q))

/-- Boundary regularization transferred to `Fin (Fintype.card ι) → Bool`. -/
private theorem boundary_reg_shift_fin {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ η : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hη0 : 0 ≤ η) (hη2 : η ≤ 1 / 2)
    {f g : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    let e := (Fintype.equivFin ι).symm
    let f' : (Fin (Fintype.card ι) → Bool) → ℝ :=
      fun x => (1 - 2 * η) * f (fun j => x (e.symm j)) + η
    let g' : (Fin (Fintype.card ι) → Bool) → ℝ :=
      fun x => (1 - 2 * η) * g (fun j => x (e.symm j)) + η
    (∀ x, f' x ∈ Icc η (1 - η)) ∧ (∀ x, g' x ∈ Icc η (1 - η)) ∧
      (𝔼 x, (f' x - 𝔼 y, f' y) ^ 2) = (1 - 2 * η) ^ 2 * (𝔼 x, (f x - 𝔼 y, f y) ^ 2) ∧
      (𝔼 x, (g' x - 𝔼 y, g' y) ^ 2) = (1 - 2 * η) ^ 2 * (𝔼 x, (g x - 𝔼 y, g y) ^ 2) ∧
      (∀ i, influence i f' = (1 - 2 * η) ^ 2 * influence (e i) f) ∧
      (∀ i, influence i g' = (1 - 2 * η) ^ 2 * influence (e i) g) ∧
      ((𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
        gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) ≤
        (if (𝔼 x, f x) = 1 / 2 ∧ (𝔼 x, g x) = 1 / 2 then 2 * η else 4 * η) +
        ((𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f' x) (g' (x + P))) -
          gaussianQuadrant ρ (𝔼 x, f' x) (𝔼 x, g' x))) := by
  intro e f' g'
  obtain ⟨hfη, hgη, hvfη, hvgη, hinf_fη, hinf_gη, hshift⟩ :=
    boundary_reg_shift hρ0 hρ1 hη0 hη2 hf hg
  set fη : (ι → Bool) → ℝ := fun x => (1 - 2 * η) * f x + η
  set gη : (ι → Bool) → ℝ := fun x => (1 - 2 * η) * g x + η
  have hmean_f' : (𝔼 x, f' x) = 𝔼 x, fη x := Fintype.expect_comp_arrowCongr e fη
  have hmean_g' : (𝔼 x, g' x) = 𝔼 x, gη x := Fintype.expect_comp_arrowCongr e gη
  refine ⟨fun x => hfη _, fun x => hgη _,
    by
      rw [hmean_f']
      exact (Fintype.expect_comp_arrowCongr e fun y => (fη y - 𝔼 z, fη z) ^ 2).trans hvfη,
    by
      rw [hmean_g']
      exact (Fintype.expect_comp_arrowCongr e fun y => (gη y - 𝔼 z, gη z) ^ 2).trans hvgη,
    fun i => (influence_comp_arrowCongr e i fη).trans (hinf_fη (e i)),
    fun i => (influence_comp_arrowCongr e i gη).trans (hinf_gη (e i)), ?_⟩
  rwa [correlated_gaussianQuadrant_comp_arrowCongr e ρ fη gη, hmean_f', hmean_g']

/-! ### Theorem 1: Direct Discrete Two-Function Borell & Majority is Stablest -/

/-- Fixed-`η` two-function Borell bound prior to optimizing over `η ∈ (0, 1 / 8]`, retaining the
sharpened `2η` boundary shift when `𝔼 f = 𝔼 g = 1 / 2`. -/
private theorem discreteTwoFunctionBorell_eta_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ τ η : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hτ0 : 0 ≤ τ) (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    {f g : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, √(influence i f * influence i g) ≤ τ) :
    (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) ≤
    (if (𝔼 x, f x) = 1 / 2 ∧ (𝔼 x, g x) = 1 / 2 then 2 * η else 4 * η) +
      discreteBorellConst ρ *
        √((𝔼 x, (f x - 𝔼 y, f y) ^ 2) * (𝔼 x, (g x - 𝔼 y, g y) ^ 2)) *
        τ ^ ((1 - ρ) / (1 + ρ)) * η ^ (-((5 - 3 * ρ) / (1 + ρ))) := by
  have h1p : 0 < 1 + ρ := by linarith
  have h1m : 0 < 1 - ρ := sub_pos.2 hρ1
  set Vf := 𝔼 x, (f x - 𝔼 y, f y) ^ 2
  set Vg := 𝔼 x, (g x - 𝔼 y, g y) ^ 2
  have hVf : 0 ≤ Vf := expect_nonneg fun _ _ => sq_nonneg _
  have hVg : 0 ≤ Vg := expect_nonneg fun _ _ => sq_nonneg _
  obtain ⟨hf', hg', hvar_f', hvar_g', hinf_f', hinf_g', hshift⟩ :=
    boundary_reg_shift_fin hρ0.le hρ1.le hη0.le (by linarith) hf hg
  set e := (Fintype.equivFin ι).symm
  obtain ⟨vf, vg, hvf, hvg, hsum_f, hsum_g, hfin⟩ :=
    discreteTwoFunctionBorell_eta_fin hρ0 hρ1 hη0 hη8 (Fintype.card ι) _ _ hf' hg'
  have hle1 : (1 - 2 * η) ^ 2 ≤ 1 := by nlinarith
  have hsum_le : ∑ i, vf i ^ (1 / (1 + ρ)) * vg i ^ (1 / (1 + ρ)) ≤
      τ ^ ((1 - ρ) / (1 + ρ)) * √(Vf * Vg) := by
    have hterm : ∀ i : Fin (Fintype.card ι),
        vf i ^ (1 / (1 + ρ)) * vg i ^ (1 / (1 + ρ)) ≤
          τ ^ ((1 - ρ) / (1 + ρ)) * (√(vf i) * √(vg i)) := fun i => by
      have hvi0 := (hvf i).1
      have hgi0 := (hvg i).1
      have hprod0 := mul_nonneg hvi0 hgi0
      have h4 : vf i ≤ influence (e i) f :=
        ((hvf i).2.trans_eq (hinf_f' i)).trans (mul_le_of_le_one_left (influence_nonneg _ _) hle1)
      have h5 : vg i ≤ influence (e i) g :=
        ((hvg i).2.trans_eq (hinf_g' i)).trans (mul_le_of_le_one_left (influence_nonneg _ _) hle1)
      have hsqrt_le : √(vf i * vg i) ≤ τ :=
        (Real.sqrt_le_sqrt (mul_le_mul h4 h5 hgi0 (influence_nonneg _ _))).trans (hinf (e i))
      have hrew : vf i ^ (1 / (1 + ρ)) * vg i ^ (1 / (1 + ρ)) =
          √(vf i * vg i) ^ ((1 - ρ) / (1 + ρ)) * (√(vf i) * √(vg i)) := by
        rw [← Real.mul_rpow hvi0 hgi0, ← Real.sqrt_mul hvi0, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hprod0]
        rcases hprod0.eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow (one_div_ne_zero h1p.ne'),
            Real.zero_rpow (by positivity), zero_mul]
        · rw [← Real.rpow_add hpos]; congr 1; field_simp [h1p.ne']; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (sqrt_nonneg _) hsqrt_le (div_nonneg h1m.le h1p.le))
        (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    have hcs : ∑ i, √(vf i) * √(vg i) ≤ √(Vf * Vg) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => √(vf i)) (fun i => √(vg i))
      have hs1 : ∑ i, √(vf i) ^ 2 = (1 - 2 * η) ^ 2 * Vf := by
        simp_rw [Real.sq_sqrt (hvf _).1]; exact hsum_f.trans hvar_f'
      have hs2 : ∑ i, √(vg i) ^ 2 = (1 - 2 * η) ^ 2 * Vg := by
        simp_rw [Real.sq_sqrt (hvg _).1]; exact hsum_g.trans hvar_g'
      rw [hs1, hs2] at hsq
      have hle2 : ((1 - 2 * η) ^ 2 * Vf) * ((1 - 2 * η) ^ 2 * Vg) ≤ Vf * Vg := by
        rw [show ((1 - 2 * η) ^ 2 * Vf) * ((1 - 2 * η) ^ 2 * Vg) =
            ((1 - 2 * η) ^ 2) ^ 2 * (Vf * Vg) by ring]
        exact mul_le_of_le_one_left (mul_nonneg hVf hVg) (by nlinarith)
      exact Real.le_sqrt_of_sq_le (hsq.trans hle2)
    calc _ ≤ ∑ i, τ ^ ((1 - ρ) / (1 + ρ)) * (√(vf i) * √(vg i)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = τ ^ ((1 - ρ) / (1 + ρ)) * ∑ i, √(vf i) * √(vg i) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg hτ0 _)
  have hfin' := hfin.trans (mul_le_mul_of_nonneg_left hsum_le
    (mul_nonneg (discreteBorellConst_pos hρ0 hρ1).le (by positivity)))
  linarith

/-- **Theorem 1 (Direct Discrete Two-Function Borell — Polynomial in Common Influence `τ`)**:
for every `0 < ρ < 1`, every finite cube `ι → Bool`, and all `f, g : (ι → Bool) → [0, 1]` with
common influence `√(Inf_i[f] Inf_i[g]) ≤ τ`,
`𝔼_x f x · T_ρ g x ≤ 𝔼_{(x, y) ~_ρ}[Λ_ρ(f x, g y)] ≤ Λ_ρ(𝔼 f, 𝔼 g) +`
`8 (A₂*(ρ) √(Var[f] Var[g]) / 4)^{(1+ρ)/(6-2ρ)} τ^{(1-ρ)/(6-2ρ)}`
with zero invariance smoothing loss. -/
theorem discreteTwoFunctionBorell_poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ τ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hτ0 : 0 ≤ τ)
    {f g : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, √(influence i f * influence i g) ≤ τ) :
    𝔼 x, f x * noiseOp ρ g x ≤
      (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) ∧
    (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) ≤
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) +
        8 * (discreteBorellConst ρ *
            √((𝔼 x, (f x - 𝔼 y, f y) ^ 2) * (𝔼 x, (g x - 𝔼 y, g y) ^ 2)) / 4) ^
          ((1 + ρ) / (6 - 2 * ρ)) * τ ^ ((1 - ρ) / (6 - 2 * ρ)) := by
  refine ⟨expect_mul_noiseOp_le_correlated_gaussianQuadrant hρ0.le hρ1.le hf hg, ?_⟩
  have h1p : 0 < 1 + ρ := by linarith
  have h6 : 0 < 6 - 2 * ρ := by linarith
  have hα : 0 < (5 - 3 * ρ) / (1 + ρ) := div_pos (by linarith) h1p
  set Vf := 𝔼 x, (f x - 𝔼 y, f y) ^ 2
  set Vg := 𝔼 x, (g x - 𝔼 y, g y) ^ 2
  set B := discreteBorellConst ρ * √(Vf * Vg) * τ ^ ((1 - ρ) / (1 + ρ))
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (discreteBorellConst_pos hρ0 hρ1).le (sqrt_nonneg _))
    (Real.rpow_nonneg hτ0 _)
  have hopt := optimize_eta_bound (c := 4) (by norm_num) hα hB
    (correlated_gaussianQuadrant_sub_le_quarter hρ0.le hρ1.le hf hg) fun η hη0 hη8 => by
    have hb := discreteTwoFunctionBorell_eta_bound hρ0 hρ1 hτ0 hη0 hη8 hf hg hinf
    have hite : (if (𝔼 x, f x) = 1 / 2 ∧ (𝔼 x, g x) = 1 / 2 then 2 * η else 4 * η) ≤ 4 * η := by
      split_ifs <;> linarith
    linarith
  have hexp_eq : 1 / (1 + (5 - 3 * ρ) / (1 + ρ)) = (1 + ρ) / (6 - 2 * ρ) := by
    field_simp [h1p.ne', h6.ne']; ring
  have hsplit_B : (B / 4) ^ ((1 + ρ) / (6 - 2 * ρ)) =
      (discreteBorellConst ρ * √(Vf * Vg) / 4) ^ ((1 + ρ) / (6 - 2 * ρ)) *
        τ ^ ((1 - ρ) / (6 - 2 * ρ)) := by
    rw [show B / 4 = (discreteBorellConst ρ * √(Vf * Vg) / 4) * τ ^ ((1 - ρ) / (1 + ρ)) by
        simp only [B]; ring,
      Real.mul_rpow (div_nonneg (mul_nonneg (discreteBorellConst_pos hρ0 hρ1).le (sqrt_nonneg _))
        (by norm_num)) (Real.rpow_nonneg hτ0 _), ← Real.rpow_mul hτ0]
    congr 2; field_simp [h1p.ne', h6.ne']
  rw [hexp_eq, hsplit_B] at hopt
  linarith

/-- **Theorem 1 (Single-function `[0, 1]`-valued Majority is Stablest — Polynomial in `τ`)**:
for `0 < ρ < 1`, `0 ≤ τ`, and `f : (ι → Bool) → [0, 1]` with `∀ i, Inf_i[f] ≤ τ`,
`Stab_ρ[f] ≤ Λ_ρ(𝔼 f, 𝔼 f) + 8 (A₂*(ρ) / 16)^{(1+ρ)/(6-2ρ)} τ^{(1-ρ)/(6-2ρ)}`. -/
theorem discreteMajorityIsStablest_poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ τ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hτ0 : 0 ≤ τ)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, influence i f ≤ τ) :
    noiseStability ρ f ≤
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) +
        8 * (discreteBorellConst ρ / 16) ^ ((1 + ρ) / (6 - 2 * ρ)) *
          τ ^ ((1 - ρ) / (6 - 2 * ρ)) := by
  have h1p : 0 < 1 + ρ := by linarith
  have h6 : 0 < 6 - 2 * ρ := by linarith
  have htwo := discreteTwoFunctionBorell_poly hρ0 hρ1 hτ0 hf hf fun i => by
    rw [Real.sqrt_mul_self (influence_nonneg i f)]
    exact hinf i
  have hstab : noiseStability ρ f ≤
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) +
        8 * (discreteBorellConst ρ *
            √((𝔼 x, (f x - 𝔼 y, f y) ^ 2) * (𝔼 x, (f x - 𝔼 y, f y) ^ 2)) / 4) ^
          ((1 + ρ) / (6 - 2 * ρ)) * τ ^ ((1 - ρ) / (6 - 2 * ρ)) :=
    htwo.1.trans htwo.2
  have hvar : √((𝔼 x, (f x - 𝔼 y, f y) ^ 2) * (𝔼 x, (f x - 𝔼 y, f y) ^ 2)) ≤ 1 / 4 := by
    rw [Real.sqrt_mul_self (expect_nonneg fun _ _ => sq_nonneg _)]
    exact variance_le_quarter_of_mem_Icc hf
  refine hstab.trans ?_
  have hle : discreteBorellConst ρ *
      √((𝔼 x, (f x - 𝔼 y, f y) ^ 2) * (𝔼 x, (f x - 𝔼 y, f y) ^ 2)) / 4 ≤
      discreteBorellConst ρ / 16 := by
    have hA := (discreteBorellConst_pos hρ0 hρ1).le
    nlinarith
  have hpow := Real.rpow_le_rpow
    (div_nonneg (mul_nonneg (discreteBorellConst_pos hρ0 hρ1).le (sqrt_nonneg _)) (by norm_num))
    hle (div_nonneg h1p.le h6.le)
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 8))
    (Real.rpow_nonneg hτ0 ((1 - ρ) / (6 - 2 * ρ)))
  linarith

/-- **Theorem 1 (Balanced `[-1, 1]`-valued Majority is Stablest with sharpened balanced constant)**:
for `0 < ρ < 1`, `0 ≤ τ`, and balanced `F : (ι → Bool) → [-1, 1]` (`𝔼 F = 0`) with
`∀ i, Inf_i[F] ≤ τ`,
`Stab_ρ[F] ≤ (2 / π) arcsin ρ + 16 (A₂*(ρ) / 8)^{(1+ρ)/(6-2ρ)} (τ / 4)^{(1-ρ)/(6-2ρ)}`. -/
theorem discreteMajorityIsStablest_balanced_poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ τ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hτ0 : 0 ≤ τ)
    {F : (ι → Bool) → ℝ} (hF : ∀ x, F x ∈ Icc (-1 : ℝ) 1) (hmean : (𝔼 x, F x) = 0)
    (hinf : ∀ i, influence i F ≤ τ) :
    noiseStability ρ F ≤
      2 / π * arcsin ρ +
        16 * (discreteBorellConst ρ / 8) ^ ((1 + ρ) / (6 - 2 * ρ)) *
          (τ / 4) ^ ((1 - ρ) / (6 - 2 * ρ)) := by
  have h1p : 0 < 1 + ρ := by linarith
  have h1m : 0 < 1 - ρ := sub_pos.2 hρ1
  have h6 : 0 < 6 - 2 * ρ := by linarith
  have hα : 0 < (5 - 3 * ρ) / (1 + ρ) := div_pos (by linarith) h1p
  set f : (ι → Bool) → ℝ := fun x => (1 + F x) / 2
  have hf : ∀ x, f x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨by simp only [f]; linarith [(hF x).1], by simp only [f]; linarith [(hF x).2]⟩
  have hmean_f : (𝔼 x, f x) = 1 / 2 := by
    simp only [f]
    rw [← expect_div, expect_add_distrib, Fintype.expect_const, hmean, add_zero]
  have hinf_f : ∀ i, influence i f ≤ τ / 4 := fun i => by
    have heq : influence i f = influence i F / 4 := by
      simp only [influence, derivative, f]
      rw [expect_div]
      exact Finset.expect_congr rfl fun x _ => by ring
    rw [heq]; linarith [hinf i]
  have hstab_eq : noiseStability ρ F = 4 * noiseStability ρ f - 1 := by
    have hF_eq : F = fun x => 2 * f x - 1 := by funext x; simp only [f]; ring
    rw [hF_eq, noiseStability, noiseStability]
    have hT : ∀ x, noiseOp ρ (fun y => 2 * f y - 1) x = 2 * noiseOp ρ f x - 1 := fun x => by
      rw [noiseOp_sub, noiseOp_const_mul, noiseOp_const]
    simp_rw [hT]
    have hstep : (fun x => (2 * f x - 1) * (2 * noiseOp ρ f x - 1)) =
        fun x => 4 * (f x * noiseOp ρ f x) - 2 * f x - 2 * noiseOp ρ f x + 1 := by
      funext x; ring
    rw [hstep, expect_add_distrib, expect_sub_distrib, expect_sub_distrib,
      ← mul_expect, ← mul_expect, ← mul_expect, Fintype.expect_const]
    have hET : (𝔼 x, noiseOp ρ f x) = 𝔼 x, f x := by
      rw [← fourierCoeff_empty (f := noiseOp ρ f), fourierCoeff_noiseOp, Finset.card_empty,
        pow_zero, one_mul, fourierCoeff_empty]
    rw [hET, hmean_f]
    ring
  -- Use the balanced `2η` boundary-regularization shift.
  set B := discreteBorellConst ρ * (1 / 4) * (τ / 4) ^ ((1 - ρ) / (1 + ρ))
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (discreteBorellConst_pos hρ0 hρ1).le (by norm_num))
    (Real.rpow_nonneg (by linarith) _)
  have hopt := optimize_eta_bound (c := 2) le_rfl hα hB
    (correlated_gaussianQuadrant_sub_le_quarter hρ0.le hρ1.le hf hf) fun η hη0 hη8 => by
    have hb := discreteTwoFunctionBorell_eta_bound hρ0 hρ1 (by linarith : 0 ≤ τ / 4) hη0 hη8 hf hf
      fun i => by rw [Real.sqrt_mul_self (influence_nonneg i f)]; exact hinf_f i
    split_ifs at hb with hbal
    swap
    · exact (hbal ⟨hmean_f, hmean_f⟩).elim
    have hvar_f : √((𝔼 x, (f x - 𝔼 y, f y) ^ 2) * (𝔼 x, (f x - 𝔼 y, f y) ^ 2)) ≤ 1 / 4 := by
      rw [Real.sqrt_mul_self (expect_nonneg fun _ _ => sq_nonneg _)]
      exact variance_le_quarter_of_mem_Icc hf
    have hA : 0 ≤ discreteBorellConst ρ := (discreteBorellConst_pos hρ0 hρ1).le
    have htau : 0 ≤ (τ / 4) ^ ((1 - ρ) / (1 + ρ)) * η ^ (-((5 - 3 * ρ) / (1 + ρ))) := by
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (by positivity)
    have hmul : discreteBorellConst ρ *
          √((𝔼 x, (f x - 𝔼 y, f y) ^ 2) * (𝔼 x, (f x - 𝔼 y, f y) ^ 2)) *
          (τ / 4) ^ ((1 - ρ) / (1 + ρ)) * η ^ (-((5 - 3 * ρ) / (1 + ρ))) ≤
        B * η ^ (-((5 - 3 * ρ) / (1 + ρ))) := by
      have h1 : discreteBorellConst ρ *
            √((𝔼 x, (f x - 𝔼 y, f y) ^ 2) * (𝔼 x, (f x - 𝔼 y, f y) ^ 2)) ≤
          discreteBorellConst ρ * (1 / 4) := mul_le_mul_of_nonneg_left hvar_f hA
      calc _ = (discreteBorellConst ρ *
              √((𝔼 x, (f x - 𝔼 y, f y) ^ 2) * (𝔼 x, (f x - 𝔼 y, f y) ^ 2))) *
              ((τ / 4) ^ ((1 - ρ) / (1 + ρ)) * η ^ (-((5 - 3 * ρ) / (1 + ρ)))) := by ring
        _ ≤ (discreteBorellConst ρ * (1 / 4)) *
              ((τ / 4) ^ ((1 - ρ) / (1 + ρ)) * η ^ (-((5 - 3 * ρ) / (1 + ρ)))) :=
            mul_le_mul_of_nonneg_right h1 htau
        _ = B * η ^ (-((5 - 3 * ρ) / (1 + ρ))) := by simp only [B]; ring
    linarith
  have hexp_eq : 1 / (1 + (5 - 3 * ρ) / (1 + ρ)) = (1 + ρ) / (6 - 2 * ρ) := by
    field_simp [h1p.ne', h6.ne']; ring
  have hsplit_B : (B / 2) ^ ((1 + ρ) / (6 - 2 * ρ)) =
      (discreteBorellConst ρ / 8) ^ ((1 + ρ) / (6 - 2 * ρ)) *
        (τ / 4) ^ ((1 - ρ) / (6 - 2 * ρ)) := by
    rw [show B / 2 = (discreteBorellConst ρ / 8) * (τ / 4) ^ ((1 - ρ) / (1 + ρ)) by
        simp only [B]; ring,
      Real.mul_rpow (div_nonneg (discreteBorellConst_pos hρ0 hρ1).le (by norm_num))
        (Real.rpow_nonneg (by linarith) _), ← Real.rpow_mul (by linarith)]
    congr 2; field_simp [h1p.ne', h6.ne']
  rw [hexp_eq, hsplit_B] at hopt
  have hcorr_le :
      (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (f (x + P))) ≤
        gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) +
          4 * (discreteBorellConst ρ / 8) ^ ((1 + ρ) / (6 - 2 * ρ)) *
            (τ / 4) ^ ((1 - ρ) / (6 - 2 * ρ)) := by linarith [hopt]
  have hle_f := (expect_mul_noiseOp_le_correlated_gaussianQuadrant hρ0.le hρ1.le hf hf).trans
    hcorr_le
  have hquad_half : 4 * gaussianQuadrant ρ (1 / 2) (1 / 2) - 1 = 2 / π * arcsin ρ := by
    rw [gaussianQuadrant_half_half (abs_le.2 ⟨by linarith, hρ1.le⟩),
      arccos_eq_pi_div_two_sub_arcsin]
    field_simp [pi_ne_zero]; ring
  rw [hstab_eq]
  rw [hmean_f] at hle_f
  change noiseStability ρ f ≤ _ at hle_f
  linarith [hquad_half]

/-! ### Theorem 2: Zero-`κ` Direct Discrete Bound (Clean `ρ → 0⁺` Behavior) -/

/-- Fixed-`η` zero-`κ` bound prior to optimizing over `η ∈ (0, 1 / 8]`. -/
private theorem discreteZeroKappa_eta_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ τ η : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hτ0 : 0 ≤ τ) (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    {f g : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (hrel : g = f ∨ g = fun y => 1 - f (fun i => !y i)) (hinf : ∀ i, influence i f ≤ τ) :
    let θ₁ := (1 - ρ ^ 2) / (3 * (1 + ρ ^ 2))
    (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) ≤
    4 * η + ((2 : ℝ) ^ θ₁ * ρ * (𝔼 x, (f x - 𝔼 y, f y) ^ 2) /
      (1 - ρ ^ 2) ^ ((1 + 4 * θ₁) / 2) * τ ^ θ₁) * η ^ (-(1 + 2 * θ₁)) := by
  intro θ₁
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hθ0 : 0 < θ₁ := div_pos h1ρ2 (by positivity)
  set Vf := 𝔼 x, (f x - 𝔼 y, f y) ^ 2
  have hVf : 0 ≤ Vf := expect_nonneg fun _ _ => sq_nonneg _
  obtain ⟨hf', hg', hvar_f', _, hinf_f', _, hshift⟩ :=
    boundary_reg_shift_fin hρ0.le hρ1.le hη0.le (by linarith) hf hg
  set e := (Fintype.equivFin ι).symm
  have hrel' : (fun x : Fin (Fintype.card ι) → Bool =>
        (1 - 2 * η) * g (fun j => x (e.symm j)) + η) =
      (fun x => (1 - 2 * η) * f (fun j => x (e.symm j)) + η) ∨
      (fun x : Fin (Fintype.card ι) → Bool =>
        (1 - 2 * η) * g (fun j => x (e.symm j)) + η) =
      fun y => 1 - ((1 - 2 * η) * f (fun j => !y (e.symm j)) + η) := by
    rcases hrel with rfl | rfl
    · exact Or.inl rfl
    · right; funext y; ring
  obtain ⟨vf, hvf, hsum_f, hfin⟩ :=
    discreteZeroKappa_eta_fin hρ0 hρ1 hη0 hη8 (Fintype.card ι) _ _ hf' hg' hrel'
  have hsum_le : ∑ i, vf i ^ (1 + θ₁) ≤ Vf * τ ^ θ₁ := by
    have hterm : ∀ i : Fin (Fintype.card ι), vf i ^ (1 + θ₁) ≤ vf i * τ ^ θ₁ := fun i => by
      have hvi0 := (hvf i).1
      have hle : vf i ≤ τ :=
        (((hvf i).2.trans_eq (hinf_f' i)).trans
          (mul_le_of_le_one_left (influence_nonneg _ _) (by nlinarith))).trans (hinf (e i))
      rcases hvi0.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
      · rw [Real.rpow_add hpos, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le hle hθ0.le) hpos.le
    calc _ ≤ ∑ i, vf i * τ ^ θ₁ := Finset.sum_le_sum fun i _ => hterm i
      _ = (1 - 2 * η) ^ 2 * Vf * τ ^ θ₁ := by rw [← sum_mul, hsum_f, hvar_f']
      _ ≤ Vf * τ ^ θ₁ :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hVf (by nlinarith))
            (Real.rpow_nonneg hτ0 _)
  have hs_pow : √(1 - ρ ^ 2) ^ (1 + 4 * θ₁) = (1 - ρ ^ 2) ^ ((1 + 4 * θ₁) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h1ρ2.le]; congr 1; ring
  have hfin_rhs :
      (2 : ℝ) ^ θ₁ * (ρ / (√(1 - ρ ^ 2) ^ (1 + 4 * θ₁) * η ^ (1 + 2 * θ₁))) * (Vf * τ ^ θ₁) =
      ((2 : ℝ) ^ θ₁ * ρ * Vf / (1 - ρ ^ 2) ^ ((1 + 4 * θ₁) / 2) * τ ^ θ₁) *
        η ^ (-(1 + 2 * θ₁)) := by
    rw [hs_pow, Real.rpow_neg hη0.le]
    have hdn : (1 - ρ ^ 2) ^ ((1 + 4 * θ₁) / 2) ≠ 0 := by positivity
    have hηn : η ^ (1 + 2 * θ₁) ≠ 0 := by positivity
    field_simp [hdn, hηn]
  have hfin' := hfin.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq hfin_rhs)
  have hite : (if (𝔼 x, f x) = 1 / 2 ∧ (𝔼 x, g x) = 1 / 2 then 2 * η else 4 * η) ≤ 4 * η := by
    split_ifs <;> linarith
  dsimp only at hshift
  linarith

/-- Internal shared proof of Theorem 2 for both `g = f` and `g(y) = 1 - f(!y)`. -/
private theorem discreteZeroKappa_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ τ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hτ0 : 0 ≤ τ)
    {f g : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (hrel : g = f ∨ g = fun y => 1 - f (fun i => !y i))
    (hinf : ∀ i, influence i f ≤ τ) :
    let θ₁ := (1 - ρ ^ 2) / (3 * (1 + ρ ^ 2))
    (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) ≤
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) +
        8 * ((2 : ℝ) ^ (θ₁ - 2) * ρ * (𝔼 x, (f x - 𝔼 y, f y) ^ 2) /
            (1 - ρ ^ 2) ^ ((1 + 4 * θ₁) / 2)) ^ (1 / (2 * (1 + θ₁))) *
          τ ^ ((1 - ρ ^ 2) / (4 * (2 + ρ ^ 2))) := by
  intro θ₁
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hθ0 : 0 < θ₁ := div_pos h1ρ2 (by positivity)
  have hα : 0 < 1 + 2 * θ₁ := by linarith
  set Vf := 𝔼 x, (f x - 𝔼 y, f y) ^ 2
  have hVf : 0 ≤ Vf := expect_nonneg fun _ _ => sq_nonneg _
  set B₁ := (2 : ℝ) ^ θ₁ * ρ * Vf / (1 - ρ ^ 2) ^ ((1 + 4 * θ₁) / 2) * τ ^ θ₁
  have hB₁ : 0 ≤ B₁ := by positivity
  have hopt := optimize_eta_bound (c := 4) (by norm_num) hα hB₁
    (correlated_gaussianQuadrant_sub_le_quarter hρ0.le hρ1.le hf hg)
    fun η hη0 hη8 => discreteZeroKappa_eta_bound hρ0 hρ1 hτ0 hη0 hη8 hf hg hrel hinf
  have hexp1 : 1 / (1 + (1 + 2 * θ₁)) = 1 / (2 * (1 + θ₁)) := by congr 1; ring
  have hexp2 : θ₁ * (1 / (2 * (1 + θ₁))) = (1 - ρ ^ 2) / (4 * (2 + ρ ^ 2)) := by
    have h1p2 : 0 < 1 + ρ ^ 2 := by positivity
    have h2p : 0 < 2 + ρ ^ 2 := by positivity
    simp only [θ₁]
    rw [show 1 + (1 - ρ ^ 2) / (3 * (1 + ρ ^ 2)) = (4 + 2 * ρ ^ 2) / (3 * (1 + ρ ^ 2)) by
      field_simp [h1p2.ne']; ring]
    field_simp [h1p2.ne', h2p.ne']; ring
  have hB1_div : B₁ / 4 =
      ((2 : ℝ) ^ (θ₁ - 2) * ρ * Vf / (1 - ρ ^ 2) ^ ((1 + 4 * θ₁) / 2)) * τ ^ θ₁ := by
    have h2sub : (2 : ℝ) ^ θ₁ / 4 = (2 : ℝ) ^ (θ₁ - 2) := by
      rw [Real.rpow_sub two_pos, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    simp only [B₁]; rw [← h2sub]; ring
  rw [hexp1, hB1_div, Real.mul_rpow (by positivity) (Real.rpow_nonneg hτ0 _),
    ← Real.rpow_mul hτ0, hexp2] at hopt
  linarith

/-- **Theorem 2 (4-Line Zero-`κ` Direct Discrete Majority is Stablest — Clean `ρ → 0⁺` Behavior)**:
for `0 < ρ < 1`, `0 ≤ τ`, and `f : (ι → Bool) → [0, 1]` with `∀ i, Inf_i[f] ≤ τ`, setting
`θ₁ = (1 - ρ²) / (3 (1 + ρ²))`,
`Stab_ρ[f] ≤ 𝔼_{(x,y)~_ρ}[Λ_ρ(f x, f y)] ≤ Λ_ρ(𝔼 f, 𝔼 f) +`
`8 (2^{θ₁ - 2} ρ Var[f] / (1 - ρ²)^{(1 + 4θ₁)/2})^{1 / (2(1 + θ₁))} τ^{(1 - ρ²)/(4(2 + ρ²))}`.
As `ρ → 0⁺`, the prefactor vanishes as `O(ρ^{3/8})` and the exponent approaches `1 / 8`. -/
theorem discreteMajorityIsStablest_zeroKappa {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ τ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hτ0 : 0 ≤ τ)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, influence i f ≤ τ) :
    let θ₁ := (1 - ρ ^ 2) / (3 * (1 + ρ ^ 2))
    noiseStability ρ f ≤
      (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (f (x + P))) ∧
    (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (f (x + P))) ≤
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) +
        8 * ((2 : ℝ) ^ (θ₁ - 2) * ρ * (𝔼 x, (f x - 𝔼 y, f y) ^ 2) /
            (1 - ρ ^ 2) ^ ((1 + 4 * θ₁) / 2)) ^ (1 / (2 * (1 + θ₁))) *
          τ ^ ((1 - ρ ^ 2) / (4 * (2 + ρ ^ 2))) :=
  ⟨expect_mul_noiseOp_le_correlated_gaussianQuadrant hρ0.le hρ1.le hf hf,
    discreteZeroKappa_aux hρ0 hρ1 hτ0 hf hf (Or.inl rfl) hinf⟩

/-! ### Corollary 3: Negative Correlation `ρ ∈ (-1, 0)` (MAX-CUT Regime) -/

/-- Negating the correlation flips `g(y) = 1 - f(!y)`:
`Stab_{-r}[f] = 𝔼 f - 𝔼_x f x · T_r g x`, with `𝔼 g = 1 - 𝔼 f`, `Var[g] = Var[f]`, and
`Inf_i[g] = Inf_i[f]`. -/
private theorem neg_rho_reduction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (f : (ι → Bool) → ℝ) :
    let g : (ι → Bool) → ℝ := fun y => 1 - f (fun i => !y i)
    noiseStability (-r) f = (𝔼 x, f x) - 𝔼 x, f x * noiseOp r g x ∧
      (𝔼 x, g x) = 1 - (𝔼 x, f x) ∧
      (𝔼 x, (g x - 𝔼 y, g y) ^ 2) = 𝔼 x, (f x - 𝔼 y, f y) ^ 2 ∧
      (∀ i, influence i g = influence i f) := by
  intro g
  have hT : ∀ x, noiseOp (-r) f x = 1 - noiseOp r g x := by
    intro x
    unfold noiseOp
    have hrate : (1 - -r) / 2 = 1 - (1 - r) / 2 := by ring
    rw [hrate, bernoulliAverage_one_sub]
    have hpt : (fun P : ι → Bool => f (x + fun i => !P i)) = fun P => 1 - g (x + P) := by
      funext P
      have hnot : (x + fun i => !P i) = fun i => !(x + P) i := by
        funext i
        change (x i ^^ !P i) = !(x i ^^ P i)
        cases x i <;> cases P i <;> rfl
      simp only [g, hnot, sub_sub_cancel]
    rw [hpt, bernoulliAverage_sub, bernoulliAverage_const]
  have hstab : noiseStability (-r) f = (𝔼 x, f x) - 𝔼 x, f x * noiseOp r g x := by
    rw [noiseStability]
    simp_rw [hT, mul_sub, mul_one]
    rw [expect_sub_distrib]
  have hmean : (𝔼 x, g x) = 1 - 𝔼 x, f x := by
    simp only [g, expect_sub_distrib, Fintype.expect_const, Fintype.expect_comp_not]
  have hvar : (𝔼 x, (g x - 𝔼 y, g y) ^ 2) = 𝔼 x, (f x - 𝔼 y, f y) ^ 2 := by
    rw [hmean]
    have heq : (fun x : ι → Bool => (g x - (1 - 𝔼 y, f y)) ^ 2) =
        fun x => (f (fun i => !x i) - 𝔼 y, f y) ^ 2 := by
      funext x; simp only [g]; ring
    rw [heq]
    exact Fintype.expect_comp_not fun x => (f x - 𝔼 y, f y) ^ 2
  have hinf : ∀ i, influence i g = influence i f := fun i => by
    simp only [influence]
    have hd : ∀ x : ι → Bool, derivative i g x = derivative i f (fun j => !x j) := by
      intro x
      have hu1 : (fun j => !(Function.update x i false j)) =
          Function.update (fun j => !x j) i true := by
        funext j
        by_cases h : j = i
        · subst h; simp
        · simp [Function.update_of_ne h]
      have hu2 : (fun j => !(Function.update x i true j)) =
          Function.update (fun j => !x j) i false := by
        funext j
        by_cases h : j = i
        · subst h; simp
        · simp [Function.update_of_ne h]
      simp only [derivative, g, hu1, hu2]
      ring
    simp_rw [hd]
    exact Fintype.expect_comp_not fun x => derivative i f x ^ 2
  exact ⟨hstab, hmean, hvar, hinf⟩

private theorem one_sub_comp_not_mem_Icc {ι : Type*} {f : (ι → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (y : ι → Bool) :
    1 - f (fun i => !y i) ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (hf (fun i => !y i)).2, by linarith [(hf (fun i => !y i)).1]⟩

private theorem neg_rho_lower_of_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ B : ℝ} (hρm : -1 < ρ) (hρ0 : ρ < 0) {f : (ι → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hle : (𝔼 x, f x * noiseOp (-ρ) (fun y => 1 - f (fun i => !y i)) x) ≤
      gaussianQuadrant (-ρ) (𝔼 x, f x) (1 - 𝔼 x, f x) + B) :
    gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) - B ≤ noiseStability ρ f := by
  have hr1 : -ρ < 1 := by linarith
  have hmf := expect_mem_Icc hf
  obtain ⟨hstab, _, _, _⟩ := neg_rho_reduction (-ρ) f
  have hrefl : gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) =
      (𝔼 x, f x) - gaussianQuadrant (-ρ) (𝔼 x, f x) (1 - 𝔼 x, f x) := by
    conv_lhs => rw [show ρ = -(-ρ) by ring]
    exact gaussianQuadrant_neg (abs_le.2 ⟨by linarith, hr1.le⟩) hmf.1 hmf.2 _
  rw [neg_neg] at hstab
  rw [hrefl, hstab]
  linarith

/-- **Corollary 3a (Negative Correlation `-1 < ρ < 0` — Theorem 1 MAX-CUT Bound)**:
writing `r = -ρ ∈ (0, 1)`, for every `f : (ι → Bool) → [0, 1]` with `∀ i, Inf_i[f] ≤ τ`,
`Stab_ρ[f] ≥ Λ_ρ(𝔼 f, 𝔼 f) - 8 (A₂*(r) Var[f] / 4)^{(1+r)/(6-2r)} τ^{(1-r)/(6-2r)}`. -/
theorem discreteMajorityIsStablest_neg_rho_poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ τ : ℝ} (hρm : -1 < ρ) (hρ0 : ρ < 0) (hτ0 : 0 ≤ τ)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, influence i f ≤ τ) :
    let r := -ρ
    gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) -
        8 * (discreteBorellConst r * (𝔼 x, (f x - 𝔼 y, f y) ^ 2) / 4) ^
          ((1 + r) / (6 - 2 * r)) * τ ^ ((1 - r) / (6 - 2 * r)) ≤
      noiseStability ρ f := by
  intro r
  obtain ⟨_, hmean, hvar, hinf_g⟩ := neg_rho_reduction r f
  have htwo := discreteTwoFunctionBorell_poly (neg_pos.2 hρ0) (by linarith : r < 1) hτ0 hf
    (one_sub_comp_not_mem_Icc hf) fun i => by
      rw [hinf_g i, Real.sqrt_mul_self (influence_nonneg i f)]; exact hinf i
  have hle := htwo.1.trans htwo.2
  rw [hvar, hmean, Real.sqrt_mul_self (expect_nonneg fun _ _ => sq_nonneg _)] at hle
  exact neg_rho_lower_of_upper hρm hρ0 hf hle

/-- **Corollary 3b (Negative Correlation `-1 < ρ < 0` — Theorem 2 Zero-`κ` Bound)**:
writing `r = -ρ ∈ (0, 1)` and `θ₁ = (1 - r²) / (3 (1 + r²))`, the matching zero-`κ` lower bound
holds for negative `ρ` (using the two-function zero-`κ` bound on `(f, 1 - f ∘ !)`). -/
theorem discreteMajorityIsStablest_neg_rho_zeroKappa {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ τ : ℝ} (hρm : -1 < ρ) (hρ0 : ρ < 0) (hτ0 : 0 ≤ τ)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, influence i f ≤ τ) :
    let r := -ρ
    let θ₁ := (1 - r ^ 2) / (3 * (1 + r ^ 2))
    gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) -
        8 * ((2 : ℝ) ^ (θ₁ - 2) * r * (𝔼 x, (f x - 𝔼 y, f y) ^ 2) /
            (1 - r ^ 2) ^ ((1 + 4 * θ₁) / 2)) ^ (1 / (2 * (1 + θ₁))) *
          τ ^ ((1 - r ^ 2) / (4 * (2 + r ^ 2))) ≤
      noiseStability ρ f := by
  intro r θ₁
  have hr0 : 0 < r := neg_pos.2 hρ0
  have hr1 : r < 1 := by simp only [r]; linarith
  set g : (ι → Bool) → ℝ := fun y => 1 - f (fun i => !y i)
  have hg : ∀ y, g y ∈ Icc (0 : ℝ) 1 := one_sub_comp_not_mem_Icc hf
  obtain ⟨_, hmean, _, _⟩ := neg_rho_reduction r f
  have hle := (expect_mul_noiseOp_le_correlated_gaussianQuadrant hr0.le hr1.le hf hg).trans
    (discreteZeroKappa_aux hr0 hr1 hτ0 hf hg (Or.inr rfl) hinf)
  rw [hmean] at hle
  exact neg_rho_lower_of_upper hρm hρ0 hf hle

/-! ### Corollary 4: Explicit Polynomial-in-`ε` Noisy-Influence Majority is Stablest -/

/-- Explicit smoothing parameter `δ(ρ, ε) = min (1 / 2) (2 e (1 - ρ) ε)` for the polynomial-in-`ε`
noisy-influence Majority is Stablest theorem. -/
@[expose] noncomputable def discreteMajorityIsStablestDelta (ρ ε : ℝ) : ℝ :=
  min (1 / 2) (2 * Real.exp 1 * (1 - ρ) * ε)

/-- Explicit **polynomial-in-`ε`** stable-influence threshold
`τ(ρ, ε) = (ε / 16)^{(6 - 2ρ)/(1 - ρ)} (16 / A₂*(ρ))^{(1 + ρ)/(1 - ρ)}` for `0 < ρ < 1`, `ε > 0`.
-/
@[expose] noncomputable def discreteMajorityIsStablestTau (ρ ε : ℝ) : ℝ :=
  (ε / 16) ^ ((6 - 2 * ρ) / (1 - ρ)) * (16 / discreteBorellConst ρ) ^ ((1 + ρ) / (1 - ρ))

theorem discreteMajorityIsStablestDelta_pos {ρ ε : ℝ} (hρ1 : ρ < 1) (hε : 0 < ε) :
    0 < discreteMajorityIsStablestDelta ρ ε := by
  unfold discreteMajorityIsStablestDelta
  have : 0 < 1 - ρ := sub_pos.2 hρ1
  exact lt_min (by norm_num) (by positivity)

theorem discreteMajorityIsStablestDelta_le_half (ρ ε : ℝ) :
    discreteMajorityIsStablestDelta ρ ε ≤ 1 / 2 :=
  min_le_left _ _

theorem discreteMajorityIsStablestTau_pos {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    0 < discreteMajorityIsStablestTau ρ ε := by
  unfold discreteMajorityIsStablestTau
  have hA := discreteBorellConst_pos hρ0 hρ1
  positivity

/-- Elementary bound `k r^k ≤ 1 / (e (1 - r))` for `0 < r < 1` and `k : ℕ`. -/
private theorem natCast_mul_pow_le_inv_exp_one_sub {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    (k : ℝ) * r ^ k ≤ 1 / (Real.exp 1 * (1 - r)) := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hr_exp : r ≤ rexp (-(1 - r)) := by
    have := add_one_le_exp (-(1 - r))
    linarith
  have hpow : r ^ k ≤ rexp (-((k : ℝ) * (1 - r))) := by
    calc r ^ k ≤ rexp (-(1 - r)) ^ k := pow_le_pow_left₀ hr0.le hr_exp k
      _ = rexp ((k : ℝ) * -(1 - r)) := (Real.exp_natCast_mul k (-(1 - r))).symm
      _ = rexp (-((k : ℝ) * (1 - r))) := by congr 1; ring
  have hu : ((k : ℝ) * (1 - r)) * rexp (-((k : ℝ) * (1 - r))) ≤ rexp (-1) := by
    set u := (k : ℝ) * (1 - r)
    have h1 : u ≤ rexp (u - 1) := by linarith [add_one_le_exp (u - 1)]
    have h2 : u * rexp (-u) ≤ rexp (u - 1) * rexp (-u) :=
      mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    refine h2.trans_eq ?_
    rw [← Real.exp_add]
    congr 1; ring
  rw [le_div_iff₀ (mul_pos (exp_pos 1) h1r)]
  have hle : ((k : ℝ) * r ^ k) * (1 - r) ≤ rexp (-1) := by
    calc ((k : ℝ) * r ^ k) * (1 - r) = ((k : ℝ) * (1 - r)) * r ^ k := by ring
      _ ≤ ((k : ℝ) * (1 - r)) * rexp (-((k : ℝ) * (1 - r))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ rexp (-1) := hu
  calc (k : ℝ) * r ^ k * (rexp 1 * (1 - r))
      = rexp 1 * (((k : ℝ) * r ^ k) * (1 - r)) := by ring
    _ ≤ rexp 1 * rexp (-1) := mul_le_mul_of_nonneg_left hle (exp_pos 1).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Smoothing loss bound `|Stab_ρ[f] - Stab_ρ[T_{√(1 - δ)} f]| ≤ δ / (4 e (1 - |ρ|))` for
`0 < |ρ| < 1`, `0 ≤ δ ≤ 1`, and `f ∈ [0, 1]`. -/
private theorem abs_noiseStability_sub_sqrt_noiseOp_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ δ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : |ρ| < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    |noiseStability ρ f - noiseStability ρ (noiseOp (√(1 - δ)) f)| ≤
      δ / (4 * Real.exp 1 * (1 - |ρ|)) := by
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.2 hδ1
  have hr0 : 0 < |ρ| := abs_pos.2 hρ0
  have h1r : 0 < 1 - |ρ| := sub_pos.2 hρ1
  rw [noiseStability_eq_sum, noiseStability_eq_sum, ← sum_sub_distrib]
  have hterm : ∀ S : Finset ι,
      ρ ^ #S * fourierCoeff f S ^ 2 - ρ ^ #S * fourierCoeff (noiseOp (√(1 - δ)) f) S ^ 2 =
        if S = ∅ then 0 else ρ ^ #S * (1 - (1 - δ) ^ #S) * fourierCoeff f S ^ 2 := by
    intro S
    rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm #S 2, pow_mul, Real.sq_sqrt h1δ]
    split_ifs with hS
    · simp [hS]
    · ring
  simp_rw [hterm]
  rw [← sum_filter_add_sum_filter_not (univ : Finset (Finset ι)) (fun S => S = ∅)]
  have h0 : ∑ S with S = ∅, (if S = ∅ then (0 : ℝ) else
      ρ ^ #S * (1 - (1 - δ) ^ #S) * fourierCoeff f S ^ 2) = 0 :=
    sum_eq_zero fun S hS => by simp only [(mem_filter.1 hS).2, ↓reduceIte]
  rw [h0, zero_add]
  have hne_sum :
      |∑ S with ¬S = ∅, (if S = ∅ then (0 : ℝ) else
          ρ ^ #S * (1 - (1 - δ) ^ #S) * fourierCoeff f S ^ 2)| ≤
        ∑ S with S ≠ ∅, |ρ| ^ #S * (1 - (1 - δ) ^ #S) * fourierCoeff f S ^ 2 := by
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    refine sum_congr rfl fun S hS => ?_
    have hne : S ≠ ∅ := (mem_filter.1 hS).2
    simp only [hne, ↓reduceIte]
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (fourierCoeff f S)),
      abs_of_nonneg (sub_nonneg.2 (pow_le_one₀ h1δ (by linarith)))]
  have hvar : ∑ S with S ≠ ∅, fourierCoeff f S ^ 2 ≤ 1 / 4 := by
    rw [← expect_sub_expect_sq_eq_sum_fourierCoeff_sq]
    exact variance_le_quarter_of_mem_Icc hf
  refine hne_sum.trans ?_
  calc ∑ S with S ≠ ∅, |ρ| ^ #S * (1 - (1 - δ) ^ #S) * fourierCoeff f S ^ 2
      ≤ ∑ S with S ≠ ∅, (δ / (Real.exp 1 * (1 - |ρ|))) * fourierCoeff f S ^ 2 := by
        refine sum_le_sum fun S _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h1 : 1 - (1 - δ) ^ #S ≤ (#S : ℝ) * δ := by
          have := one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ 1 - δ) #S
          linarith
        have h2 := natCast_mul_pow_le_inv_exp_one_sub hr0 hρ1 #S
        calc |ρ| ^ #S * (1 - (1 - δ) ^ #S)
            ≤ |ρ| ^ #S * ((#S : ℝ) * δ) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0.le _)
          _ = δ * ((#S : ℝ) * |ρ| ^ #S) := by ring
          _ ≤ δ * (1 / (Real.exp 1 * (1 - |ρ|))) := mul_le_mul_of_nonneg_left h2 hδ0
          _ = δ / (Real.exp 1 * (1 - |ρ|)) := by ring
    _ = (δ / (Real.exp 1 * (1 - |ρ|))) * ∑ S with S ≠ ∅, fourierCoeff f S ^ 2 :=
        (mul_sum _ _ _).symm
    _ ≤ (δ / (Real.exp 1 * (1 - |ρ|))) * (1 / 4) :=
        mul_le_mul_of_nonneg_left hvar (div_nonneg hδ0 (mul_pos (exp_pos 1) h1r).le)
    _ = δ / (4 * Real.exp 1 * (1 - |ρ|)) := by rw [div_mul_div_comm, mul_one]; congr 1; ring

private theorem noiseOp_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (x : ι → Bool) :
    noiseOp σ f x ∈ Icc (0 : ℝ) 1 :=
  ⟨noiseOp_nonneg (by linarith) hσ1 (fun y => (hf y).1) x, by
    linarith [noiseOp_nonneg (by linarith : -1 ≤ σ) hσ1 (fun y => sub_nonneg.2 (hf y).2) x,
      noiseOp_sub σ (fun _ => (1 : ℝ)) f x, noiseOp_const σ (1 : ℝ) x]⟩

private theorem influence_sqrt_noiseOp_le_stableInfluence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : ι) (f : (ι → Bool) → ℝ) :
    influence i (noiseOp (√(1 - δ)) f) ≤ stableInfluence (1 - δ) i f := by
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.2 hδ1
  rw [influence_eq_sum_fourierCoeff_sq, stableInfluence_eq_sum]
  refine sum_le_sum fun S hS => ?_
  rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm #S 2, pow_mul, Real.sq_sqrt h1δ]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact pow_le_pow_of_le_one h1δ (by linarith) (Nat.sub_le #S 1)

private theorem discreteTau_eval_eq_half {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    8 * (discreteBorellConst ρ / 16) ^ ((1 + ρ) / (6 - 2 * ρ)) *
      (discreteMajorityIsStablestTau ρ ε) ^ ((1 - ρ) / (6 - 2 * ρ)) = ε / 2 := by
  have h1p : 0 < 1 + ρ := by linarith
  have h1m : 0 < 1 - ρ := sub_pos.2 hρ1
  have h6 : 0 < 6 - 2 * ρ := by linarith
  have hA := discreteBorellConst_pos hρ0 hρ1
  unfold discreteMajorityIsStablestTau
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
  have he1 : (6 - 2 * ρ) / (1 - ρ) * ((1 - ρ) / (6 - 2 * ρ)) = 1 := by
    field_simp [h1m.ne', h6.ne']
  have he2 : (1 + ρ) / (1 - ρ) * ((1 - ρ) / (6 - 2 * ρ)) = (1 + ρ) / (6 - 2 * ρ) := by
    field_simp [h1m.ne', h6.ne']
  rw [he1, he2, Real.rpow_one]
  have hcancel : (discreteBorellConst ρ / 16) ^ ((1 + ρ) / (6 - 2 * ρ)) *
      (16 / discreteBorellConst ρ) ^ ((1 + ρ) / (6 - 2 * ρ)) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have h1 : discreteBorellConst ρ / 16 * (16 / discreteBorellConst ρ) = 1 := by
      field_simp [hA.ne']
    rw [h1, Real.one_rpow]
  calc 8 * (discreteBorellConst ρ / 16) ^ ((1 + ρ) / (6 - 2 * ρ)) *
        (ε / 16 * (16 / discreteBorellConst ρ) ^ ((1 + ρ) / (6 - 2 * ρ)))
      = 8 * (ε / 16) * ((discreteBorellConst ρ / 16) ^ ((1 + ρ) / (6 - 2 * ρ)) *
          (16 / discreteBorellConst ρ) ^ ((1 + ρ) / (6 - 2 * ρ))) := by ring
    _ = ε / 2 := by rw [hcancel]; ring

private theorem stableInfluence_smoothing_data {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ ε : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : |ρ| < 1) (hε : 0 < ε)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, stableInfluence (1 - discreteMajorityIsStablestDelta |ρ| ε) i f ≤
      discreteMajorityIsStablestTau |ρ| ε) :
    let g := noiseOp (√(1 - discreteMajorityIsStablestDelta |ρ| ε)) f
    (∀ x, g x ∈ Icc (0 : ℝ) 1) ∧
      (𝔼 x, g x) = (𝔼 x, f x) ∧
      |noiseStability ρ f - noiseStability ρ g| ≤ ε / 2 ∧
      (∀ i, influence i g ≤ discreteMajorityIsStablestTau |ρ| ε) := by
  intro g
  set δ := discreteMajorityIsStablestDelta |ρ| ε
  have hδ0 : 0 < δ := discreteMajorityIsStablestDelta_pos hρ1 hε
  have hδ1 : δ ≤ 1 := (discreteMajorityIsStablestDelta_le_half |ρ| ε).trans (by norm_num)
  have hδ_le : δ ≤ 2 * Real.exp 1 * (1 - |ρ|) * ε := min_le_right _ _
  have hloss := abs_noiseStability_sub_sqrt_noiseOp_le hρ0 hρ1 hδ0.le hδ1 hf
  have hloss_half : |noiseStability ρ f - noiseStability ρ g| ≤ ε / 2 := by
    refine hloss.trans ?_
    have hden : 0 < 4 * Real.exp 1 * (1 - |ρ|) :=
      mul_pos (mul_pos (by norm_num) (exp_pos 1)) (sub_pos.2 hρ1)
    rw [div_le_iff₀ hden]; linarith
  refine ⟨fun x => noiseOp_mem_Icc (sqrt_nonneg _) (Real.sqrt_le_one.2 (by linarith)) hf x, ?_,
    hloss_half, fun i => (influence_sqrt_noiseOp_le_stableInfluence hδ0.le hδ1 i f).trans (hinf i)⟩
  rw [← fourierCoeff_empty (f := g), fourierCoeff_noiseOp, Finset.card_empty, pow_zero, one_mul,
    fourierCoeff_empty]

/-- **Corollary 4a (Polynomial-in-`ε` Noisy-Influence Majority is Stablest, `0 < ρ < 1`)**:
with `δ = min (1 / 2) (2 e (1 - ρ) ε)` and explicit polynomial
`τ(ρ, ε) = (ε / 16)^{(6 - 2ρ)/(1 - ρ)} (16 / A₂*(ρ))^{(1 + ρ)/(1 - ρ)}`,
every `f : (ι → Bool) → [0, 1]` with `∀ i, Inf_i^{(1 - δ)}[f] ≤ τ(ρ, ε)` satisfies
`Stab_ρ[f] ≤ Λ_ρ(𝔼 f, 𝔼 f) + ε`. -/
theorem discreteMajorityIsStablest_stableInfluence_poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, stableInfluence (1 - discreteMajorityIsStablestDelta ρ ε) i f ≤
      discreteMajorityIsStablestTau ρ ε) :
    noiseStability ρ f ≤ gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) + ε := by
  have habs : |ρ| = ρ := abs_of_pos hρ0
  obtain ⟨hg, hmean_g, hloss, hinf_g⟩ := stableInfluence_smoothing_data hρ0.ne'
    (by rwa [habs]) hε hf (by simpa only [habs] using hinf)
  simp only [habs] at hg hmean_g hloss hinf_g
  have hmain := discreteMajorityIsStablest_poly hρ0 hρ1
    (discreteMajorityIsStablestTau_pos hρ0 hρ1 hε).le hg hinf_g
  rw [hmean_g, discreteTau_eval_eq_half hρ0 hρ1 hε] at hmain
  linarith [(abs_le.1 hloss).2]

/-- **Corollary 4b (Polynomial-in-`ε` Noisy-Influence Majority is Stablest, `-1 < ρ < 0`)**:
writing `r = -ρ ∈ (0, 1)`, every `f : (ι → Bool) → [0, 1]` with
`∀ i, Inf_i^{(1 - δ(r, ε))}[f] ≤ τ(r, ε)` satisfies `Stab_ρ[f] ≥ Λ_ρ(𝔼 f, 𝔼 f) - ε`. -/
theorem discreteMajorityIsStablest_neg_rho_stableInfluence_poly {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ρ ε : ℝ} (hρm : -1 < ρ) (hρ0 : ρ < 0) (hε : 0 < ε)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, stableInfluence (1 - discreteMajorityIsStablestDelta (-ρ) ε) i f ≤
      discreteMajorityIsStablestTau (-ρ) ε) :
    gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) - ε ≤ noiseStability ρ f := by
  set r := -ρ
  have hr0 : 0 < r := by simp only [r]; linarith
  have hr1 : r < 1 := by simp only [r]; linarith
  have habs : |ρ| = r := abs_of_neg hρ0
  obtain ⟨hg, hmean_g, hloss, hinf_g⟩ := stableInfluence_smoothing_data hρ0.ne
    (by rwa [habs]) hε hf (by simpa only [habs] using hinf)
  simp only [habs] at hg hmean_g hloss hinf_g
  have hneg := discreteMajorityIsStablest_neg_rho_poly hρm hρ0
    (discreteMajorityIsStablestTau_pos hr0 hr1 hε).le hg hinf_g
  set g := noiseOp (√(1 - discreteMajorityIsStablestDelta r ε)) f
  have hvar_g : 𝔼 x, (g x - 𝔼 y, g y) ^ 2 ≤ 1 / 4 := variance_le_quarter_of_mem_Icc hg
  have hvar_bound :
      8 * (discreteBorellConst r * (𝔼 x, (g x - 𝔼 y, g y) ^ 2) / 4) ^ ((1 + r) / (6 - 2 * r)) *
        discreteMajorityIsStablestTau r ε ^ ((1 - r) / (6 - 2 * r)) ≤ ε / 2 := by
    have hA := (discreteBorellConst_pos hr0 hr1).le
    have hpow := Real.rpow_le_rpow
      (div_nonneg (mul_nonneg hA (expect_nonneg fun _ _ => sq_nonneg _)) (by norm_num))
      (by nlinarith : discreteBorellConst r * (𝔼 x, (g x - 𝔼 y, g y) ^ 2) / 4 ≤
        discreteBorellConst r / 16)
      (div_nonneg (by linarith : 0 ≤ 1 + r) (by linarith : 0 ≤ 6 - 2 * r))
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 8))
      (Real.rpow_nonneg (discreteMajorityIsStablestTau_pos hr0 hr1 hε).le _)).trans_eq
      (discreteTau_eval_eq_half hr0 hr1 hε)
  dsimp only at hneg
  rw [hmean_g] at hneg hvar_bound
  linarith [(abs_le.1 hloss).1]

end Cslib.BitString
