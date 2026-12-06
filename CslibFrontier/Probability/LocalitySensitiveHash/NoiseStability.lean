/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Probability.LocalitySensitiveHash
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Analysis.LpNorm
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
import CslibFrontier.Probability.PMF
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-bucket noise-stability inequalities for locality-sensitive hashing

This module develops the Fourier-analytic and hypercontractive core for the O'Donnell–Wu–Zhou
[ODonnellWuZhou2014] and Motwani–Naor–Panigrahy [MotwaniNaorPanigrahy2007] lower bounds on
locality-sensitive hashing over the Boolean hypercube `ι → Bool`:

1. **Correlated collision probabilities (`correlatedCollisionProb`, `avgCorrelatedCollisionProb`):**
   For a deterministic hash `h : (ι → Bool) → Y`, `correlatedCollisionProb ρ h` is the collision
   probability of `h` on a `ρ`-correlated random pair `(x, x + z)`, where `x` is uniform on
   `ι → Bool` and `z` flips each bit independently with probability `(1 - ρ) / 2`. It equals the
   sum of the noise stabilities `∑ b ∈ image h, Stab_ρ[1_{h = b}]`
   (`correlatedCollisionProb_eq_sum_noiseStability`), hence
   `∑ b ∈ image h, ∑ S, ρ ^ #S * (1_{h = b})^(S) ^ 2` (`correlatedCollisionProb_eq_sum_fourier`),
   with total Fourier weight `1` by Parseval (`correlatedCollisionProb_one`). For a randomized
   keyed family `(seed, hash)` over an arbitrary (possibly infinite) seed space `κ`,
   `avgCorrelatedCollisionProb seed hash ρ` equals the `seed`-weighted `tsum` of
   `correlatedCollisionProb ρ (hash k)` (`avgCorrelatedCollisionProb_eq_tsum`).
2. **Log-convexity of multi-bucket noise stability (`correlatedCollisionProb_le_rpow`,
   `avgCorrelatedCollisionProb_le_rpow`):**
   For `0 < ρ₂ < 1` and `ρ₂ ≤ ρ₁ ≤ 1`, writing `θ = log ρ₁ / log ρ₂ ∈ [0, 1]` so `ρ₁ = ρ₂ ^ θ`,
   concavity of `t ↦ t ^ θ` on `[0, ∞)` applied to both the Fourier weights and the seed
   distribution yields
   `avgCorrelatedCollisionProb seed hash ρ₁ ≤ (avgCorrelatedCollisionProb seed hash ρ₂) ^ θ`
   [ODonnellWuZhou2014].
3. **Hypercontractive bound at `ρ₂ = 0` (`correlatedCollisionProb_le_zero_rpow`,
   `avgCorrelatedCollisionProb_le_zero_rpow`):**
   Applying `(1 + ρ, 2)`-hypercontractivity (`Cslib.BitString.noiseStability_le_lpNorm_sq`) to each
   bucket indicator `1_{h = b}` gives `Stab_ρ[1_{h = b}] ≤ μ_b ^ (2 / (1 + ρ))`, and concavity of
   `t ↦ t ^ θ` yields
   `avgCorrelatedCollisionProb seed hash ρ ≤ (avgCorrelatedCollisionProb seed hash 0) ^ θ`
   with `θ = (1 - ρ) / (1 + ρ)` for all `0 ≤ ρ ≤ 1` [MotwaniNaorPanigrahy2007]
   [ODonnellWuZhou2014].

## Main definitions

* `Cslib.Probability.correlatedCollisionProb`: collision probability of a deterministic hash on a
  `ρ`-correlated pair in `ι → Bool`.
* `Cslib.Probability.avgCorrelatedCollisionProb`: average collision probability of a keyed hash
  family on a `ρ`-correlated pair in `ι → Bool`.

## Main results

* `Cslib.Probability.correlatedCollisionProb_eq_sum_noiseStability`,
  `Cslib.Probability.correlatedCollisionProb_eq_sum_fourier`,
  `Cslib.Probability.correlatedCollisionProb_one`,
  `Cslib.Probability.correlatedCollisionProb_zero`: bucket and Fourier formulas.
* `Cslib.Probability.avgCorrelatedCollisionProb_eq_tsum`: exact expectation decomposition over any
  seed `PMF`.
* `Cslib.Probability.log_div_log_mem_Icc`, `Cslib.Probability.correlatedCollisionProb_le_rpow`,
  `Cslib.Probability.avgCorrelatedCollisionProb_le_rpow`: log-convexity of multi-bucket noise
  stability [ODonnellWuZhou2014].
* `Cslib.Probability.correlatedCollisionProb_le_zero_rpow`,
  `Cslib.Probability.avgCorrelatedCollisionProb_le_zero_rpow`: hypercontractive collision bound at
  `ρ₂ = 0` [MotwaniNaorPanigrahy2007] [ODonnellWuZhou2014].

## References

* [R. O'Donnell, Y. Wu, and Y. Zhou, *Optimal Lower Bounds for Locality-Sensitive Hashing (Except
  When q is Tiny)*][ODonnellWuZhou2014]
* [R. Motwani, A. Naor, and R. Panigrahy, *Lower Bounds on Locality Sensitive
  Hashing*][MotwaniNaorPanigrahy2007]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.Probability

open Finset Real Cslib.BitString
open scoped BigOperators

/-! ### Section 1: Tangent-line Jensen inequality for `PMF`-weighted `tsum` -/

/-- Tangent-line upper bound for `t ↦ t ^ θ` (`0 ≤ θ ≤ 1`) at any base point `a > 0`:
`t ^ θ ≤ (1 - θ) * a ^ θ + θ * a ^ (θ - 1) * t` for all `t ≥ 0`. -/
private theorem rpow_le_tangent {θ a t : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ha : 0 < a) (ht : 0 ≤ t) :
    t ^ θ ≤ (1 - θ) * a ^ θ + θ * a ^ (θ - 1) * t := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have ham := Real.geom_mean_le_arith_mean2_weighted hθ0 h1θ (div_nonneg ht ha.le) zero_le_one
    (add_sub_cancel θ 1)
  rw [Real.one_rpow, mul_one, mul_one] at ham
  have hmul := mul_le_mul_of_nonneg_left ham (Real.rpow_pos_of_pos ha θ).le
  have hL : a ^ θ * (t / a) ^ θ = t ^ θ := by
    rw [Real.div_rpow ht ha.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos ha θ).ne']
  have hR : a ^ θ * (θ * (t / a) + (1 - θ)) = (1 - θ) * a ^ θ + θ * a ^ (θ - 1) * t := by
    rw [Real.rpow_sub ha, Real.rpow_one]
    field_simp
    ring
  rwa [hL, hR] at hmul

/-- `PMF`-weighted `tsum` Jensen inequality for `t ↦ t ^ θ` (`0 ≤ θ ≤ 1`) over any bounded
nonnegative function `f : κ → ℝ` (`0 ≤ f k ≤ 1`). -/
private theorem tsum_pmf_mul_rpow_le_rpow_tsum {κ : Type*} (seed : PMF κ) {f : κ → ℝ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hf0 : ∀ k, 0 ≤ f k) (hf1 : ∀ k, f k ≤ 1) :
    ∑' k, (seed k).toReal * (f k) ^ θ ≤ (∑' k, (seed k).toReal * f k) ^ θ := by
  have hsum_seed : Summable fun k => (seed k).toReal := PMF.summable_toReal seed
  have htsum_one : ∑' k, (seed k).toReal = 1 := PMF.tsum_toReal seed
  have hsum_f : Summable fun k => (seed k).toReal * f k :=
    hsum_seed.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (hf0 k))
      (fun k => mul_le_of_le_one_right ENNReal.toReal_nonneg (hf1 k))
  have hfθ1 : ∀ k, (f k) ^ θ ≤ 1 := fun k => Real.rpow_le_one (hf0 k) (hf1 k) hθ0
  have hsum_fθ : Summable fun k => (seed k).toReal * (f k) ^ θ :=
    hsum_seed.of_nonneg_of_le
      (fun k => mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hf0 k) θ))
      (fun k => mul_le_of_le_one_right ENNReal.toReal_nonneg (hfθ1 k))
  set a : ℝ := ∑' k, (seed k).toReal * f k with ha_def
  have ha0 : 0 ≤ a := tsum_nonneg fun k => mul_nonneg ENNReal.toReal_nonneg (hf0 k)
  rcases hθ0.eq_or_lt with rfl | hθ_pos
  · simp [htsum_one]
  rcases ha0.eq_or_lt with ha_eq | ha_pos
  · have hzero : ∀ k, (seed k).toReal * (f k) ^ θ = 0 := by
      intro k
      have hkf : (seed k).toReal * f k = 0 := by
        have hle : (seed k).toReal * f k ≤ a :=
          hsum_f.le_tsum k (fun j _ => mul_nonneg ENNReal.toReal_nonneg (hf0 j))
        have hnn : 0 ≤ (seed k).toReal * f k := mul_nonneg ENNReal.toReal_nonneg (hf0 k)
        linarith
      rcases mul_eq_zero.mp hkf with hs | hf
      · simp [hs]
      · rw [hf, Real.zero_rpow hθ_pos.ne', mul_zero]
    rw [show (fun k => (seed k).toReal * (f k) ^ θ) = fun _ => 0 from funext hzero, tsum_zero,
      ← ha_eq, Real.zero_rpow hθ_pos.ne']
  · have hsum_t2 : Summable fun k => (seed k).toReal * (θ * a ^ (θ - 1) * f k) :=
      (hsum_f.mul_left (θ * a ^ (θ - 1))).congr fun k => by ring
    have hsum_rhs : Summable fun k =>
        (seed k).toReal * ((1 - θ) * a ^ θ) + (seed k).toReal * (θ * a ^ (θ - 1) * f k) :=
      (hsum_seed.mul_right _).add hsum_t2
    have hle : ∀ k, (seed k).toReal * (f k) ^ θ ≤
        (seed k).toReal * ((1 - θ) * a ^ θ) + (seed k).toReal * (θ * a ^ (θ - 1) * f k) := by
      intro k
      calc (seed k).toReal * (f k) ^ θ
          ≤ (seed k).toReal * ((1 - θ) * a ^ θ + θ * a ^ (θ - 1) * f k) :=
            mul_le_mul_of_nonneg_left (rpow_le_tangent hθ0 hθ1 ha_pos (hf0 k))
              ENNReal.toReal_nonneg
        _ = _ := mul_add _ _ _
    have hrearr : (fun k => (seed k).toReal * (θ * a ^ (θ - 1) * f k)) =
        fun k => θ * a ^ (θ - 1) * ((seed k).toReal * f k) := funext fun k => by ring
    calc ∑' k, (seed k).toReal * (f k) ^ θ
        ≤ ∑' k, ((seed k).toReal * ((1 - θ) * a ^ θ) +
            (seed k).toReal * (θ * a ^ (θ - 1) * f k)) :=
          hsum_fθ.tsum_le_tsum hle hsum_rhs
      _ = (∑' k, (seed k).toReal * ((1 - θ) * a ^ θ)) +
            (∑' k, (seed k).toReal * (θ * a ^ (θ - 1) * f k)) :=
          (hsum_seed.mul_right _).tsum_add hsum_t2
      _ = (1 - θ) * a ^ θ * (∑' k, (seed k).toReal) +
            θ * a ^ (θ - 1) * (∑' k, (seed k).toReal * f k) := by
          rw [tsum_mul_right, hrearr, tsum_mul_left]
          ring
      _ = (1 - θ) * a ^ θ + θ * a ^ (θ - 1) * a := by rw [htsum_one, mul_one, ← ha_def]
      _ = a ^ θ := by
          rw [Real.rpow_sub ha_pos, Real.rpow_one, mul_assoc, div_mul_cancel₀ _ ha_pos.ne']
          ring

/-! ### Section 2: Correlated collision probabilities and Fourier decomposition -/

/-- The collision probability of a deterministic hash `h : (ι → Bool) → Y` on a `ρ`-correlated
random pair `(x, x + z)` over `ι → Bool` (`x` uniform, each bit of `z` flipped independently with
probability `(1 - ρ) / 2`). -/
@[expose] noncomputable def correlatedCollisionProb {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Y] (ρ : ℝ) (h : (ι → Bool) → Y) : ℝ :=
  𝔼 x : ι → Bool, bernoulliAverage ((1 - ρ) / 2) fun z => if h x = h (x + z) then 1 else 0

/-- The average collision probability of a keyed hash family `(seed, hash)` on a `ρ`-correlated
random pair `(x, x + z)` over `ι → Bool`. -/
@[expose] noncomputable def avgCorrelatedCollisionProb {κ ι Y : Type*} [Fintype ι] [DecidableEq ι]
    (seed : PMF κ) (hash : κ → (ι → Bool) → Y) (ρ : ℝ) : ℝ :=
  𝔼 x : ι → Bool, bernoulliAverage ((1 - ρ) / 2) fun z => collisionProb seed hash x (x + z)

/-- Bucket-indicator decomposition: `correlatedCollisionProb ρ h` equals the sum of the noise
stabilities of the bucket indicators `1_{h = b}` over all `b ∈ image h`. -/
theorem correlatedCollisionProb_eq_sum_noiseStability {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Y] (ρ : ℝ) (h : (ι → Bool) → Y) :
    correlatedCollisionProb ρ h =
      ∑ b ∈ Finset.univ.image h, noiseStability ρ fun x => if h x = b then 1 else 0 := by
  have hpoint (x z : ι → Bool) :
      (if h x = h (x + z) then (1 : ℝ) else 0) =
        ∑ b ∈ Finset.univ.image h,
          (if h x = b then (1 : ℝ) else 0) * (if h (x + z) = b then 1 else 0) := by
    have hx : h x ∈ Finset.univ.image h := Finset.mem_image_of_mem h (Finset.mem_univ x)
    rw [Finset.sum_eq_single (h x)]
    · by_cases hxz : h x = h (x + z) <;> simp [hxz, eq_comm]
    · intro b _ hb
      have hne : h x ≠ b := hb.symm
      simp [hne]
    · intro hnot
      exact (hnot hx).elim
  simp only [correlatedCollisionProb, noiseStability, noiseOp]
  simp_rw [hpoint, bernoulliAverage_sum, ← bernoulliAverage_const_mul, expect_sum_comm]

/-- Fourier-weight formula: `correlatedCollisionProb ρ h` is the `ρ ^ #S`-weighted sum of squared
Fourier coefficients across all buckets `b ∈ image h`. -/
theorem correlatedCollisionProb_eq_sum_fourier {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Y] (ρ : ℝ) (h : (ι → Bool) → Y) :
    correlatedCollisionProb ρ h =
      ∑ b ∈ Finset.univ.image h, ∑ S : Finset ι,
        ρ ^ #S * fourierCoeff (fun x => if h x = b then 1 else 0) S ^ 2 := by
  rw [correlatedCollisionProb_eq_sum_noiseStability]
  exact Finset.sum_congr rfl fun b _ => noiseStability_eq_sum ρ _

/-- At `ρ = 1`, `correlatedCollisionProb 1 h = 1`. -/
theorem correlatedCollisionProb_one {ι Y : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Y]
    (h : (ι → Bool) → Y) : correlatedCollisionProb 1 h = 1 := by
  have hadd (x : ι → Bool) : x + (fun _ => false) = x := by
    funext i
    change x i + false = x i
    cases x i <;> decide
  simp [correlatedCollisionProb, bernoulliAverage_zero, hadd]

/-- At `ρ = 0`, `correlatedCollisionProb 0 h` is the sum of squared bucket measures. -/
theorem correlatedCollisionProb_zero {ι Y : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Y]
    (h : (ι → Bool) → Y) :
    correlatedCollisionProb 0 h =
      ∑ b ∈ Finset.univ.image h, (𝔼 x : ι → Bool, if h x = b then (1 : ℝ) else 0) ^ 2 := by
  rw [correlatedCollisionProb_eq_sum_noiseStability]
  exact Finset.sum_congr rfl fun b _ => noiseStability_zero _

/-- Total squared Fourier mass across all buckets equals `1` (Parseval). -/
private theorem sum_bucket_fourier_sq_eq_one {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Y] (h : (ι → Bool) → Y) :
    ∑ b ∈ Finset.univ.image h, ∑ S : Finset ι,
      fourierCoeff (fun x => if h x = b then 1 else 0) S ^ 2 = 1 := by
  have h1 := correlatedCollisionProb_eq_sum_fourier 1 h
  rw [correlatedCollisionProb_one] at h1
  simpa using h1.symm

/-- For `0 ≤ ρ`, `0 ≤ correlatedCollisionProb ρ h`. -/
theorem correlatedCollisionProb_nonneg {ι Y : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Y]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (h : (ι → Bool) → Y) :
    0 ≤ correlatedCollisionProb ρ h := by
  rw [correlatedCollisionProb_eq_sum_noiseStability]
  exact Finset.sum_nonneg fun b _ => noiseStability_nonneg hρ _

/-- For `|ρ| ≤ 1`, `correlatedCollisionProb ρ h ≤ 1`. -/
theorem correlatedCollisionProb_le_one {ι Y : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Y]
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (h : (ι → Bool) → Y) :
    correlatedCollisionProb ρ h ≤ 1 := by
  calc correlatedCollisionProb ρ h
      = ∑ b ∈ Finset.univ.image h, ∑ S : Finset ι,
          ρ ^ #S * fourierCoeff (fun x => if h x = b then 1 else 0) S ^ 2 :=
        correlatedCollisionProb_eq_sum_fourier ρ h
    _ ≤ ∑ b ∈ Finset.univ.image h, ∑ S : Finset ι,
          fourierCoeff (fun x => if h x = b then 1 else 0) S ^ 2 :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun S _ =>
          mul_le_of_le_one_left (sq_nonneg _)
            ((le_abs_self _).trans (abs_pow ρ #S ▸ pow_le_one₀ (abs_nonneg ρ) hρ))
    _ = 1 := sum_bucket_fourier_sq_eq_one h

/-- `avgCorrelatedCollisionProb` equals the `seed`-weighted `tsum` of `correlatedCollisionProb`. -/
theorem avgCorrelatedCollisionProb_eq_tsum {κ ι Y : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Y] (seed : PMF κ) (hash : κ → (ι → Bool) → Y) (ρ : ℝ) :
    avgCorrelatedCollisionProb seed hash ρ =
      ∑' k, (seed k).toReal * correlatedCollisionProb ρ (hash k) := by
  have hsum_seed : Summable fun k => (seed k).toReal := PMF.summable_toReal seed
  have hcol (x y : ι → Bool) :
      collisionProb seed hash x y =
        ∑' k, (seed k).toReal * (if hash k x = hash k y then (1 : ℝ) else 0) := by
    rw [collisionProb, PMF.toOuterMeasure_apply,
      ENNReal.tsum_toReal_eq fun k => by
        by_cases hxy : hash k x = hash k y <;> simp [Set.indicator, hxy, PMF.apply_ne_top]]
    refine tsum_congr fun k => ?_
    by_cases hxy : hash k x = hash k y <;> simp [Set.indicator, hxy]
  have hsum_ind (x y : ι → Bool) :
      Summable fun k => (seed k).toReal * (if hash k x = hash k y then (1 : ℝ) else 0) :=
    hsum_seed.of_nonneg_of_le
      (fun k => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
      (fun k => mul_le_of_le_one_right ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
  have hbern (x : ι → Bool) :
      bernoulliAverage ((1 - ρ) / 2) (fun z => collisionProb seed hash x (x + z)) =
        ∑' k, (seed k).toReal *
          bernoulliAverage ((1 - ρ) / 2) (fun z => if hash k x = hash k (x + z) then 1 else 0) := by
    simp only [bernoulliAverage, hcol]
    have hmul : ∀ z : ι → Bool,
        bernoulliWeight ((1 - ρ) / 2) z *
          (∑' k, (seed k).toReal * (if hash k x = hash k (x + z) then (1 : ℝ) else 0)) =
        ∑' k, (seed k).toReal *
          (bernoulliWeight ((1 - ρ) / 2) z * (if hash k x = hash k (x + z) then 1 else 0)) := by
      intro z
      rw [← tsum_mul_left]
      exact tsum_congr fun k => by ring
    simp_rw [hmul]
    rw [← Summable.tsum_finsetSum (fun z _ =>
      ((hsum_ind x (x + z)).mul_left (bernoulliWeight ((1 - ρ) / 2) z)).congr fun k => by ring)]
    exact tsum_congr fun k => by rw [← Finset.mul_sum]
  have hsum_bern (x : ι → Bool) :
      Summable fun k => (seed k).toReal *
        bernoulliAverage ((1 - ρ) / 2) (fun z => if hash k x = hash k (x + z) then 1 else 0) := by
    have h : Summable fun k => ∑ z : ι → Bool,
        bernoulliWeight ((1 - ρ) / 2) z *
          ((seed k).toReal * (if hash k x = hash k (x + z) then (1 : ℝ) else 0)) :=
      summable_sum fun z _ => (hsum_ind x (x + z)).mul_left _
    refine h.congr fun k => ?_
    simp only [bernoulliAverage, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp only [avgCorrelatedCollisionProb, correlatedCollisionProb, hbern,
    Finset.expect_eq_sum_div_card]
  rw [← Summable.tsum_finsetSum (fun x _ => hsum_bern x), ← tsum_div_const]
  exact tsum_congr fun k => by rw [← Finset.mul_sum, mul_div_assoc]

/-! ### Section 3: O'Donnell–Wu–Zhou log-convexity of multi-bucket noise stability -/

/-- **Log-convexity of multi-bucket noise stability (deterministic hash)** [ODonnellWuZhou2014]:
for `0 < ρ₂ < 1` and `ρ₂ ≤ ρ₁ ≤ 1`, writing `θ = log ρ₁ / log ρ₂ ∈ [0, 1]`,
`correlatedCollisionProb ρ₁ h ≤ (correlatedCollisionProb ρ₂ h) ^ θ`. -/
theorem correlatedCollisionProb_le_rpow {ι Y : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Y]
    {ρ₁ ρ₂ : ℝ} (hρ₂_pos : 0 < ρ₂) (hρ₂_lt : ρ₂ < 1) (hρ₁₂ : ρ₂ ≤ ρ₁) (hρ₁_le : ρ₁ ≤ 1)
    (h : (ι → Bool) → Y) :
    correlatedCollisionProb ρ₁ h ≤
      (correlatedCollisionProb ρ₂ h) ^ (Real.log ρ₁ / Real.log ρ₂) := by
  have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le hρ₂_pos hρ₁₂
  have hlog2_neg : Real.log ρ₂ < 0 := Real.log_neg hρ₂_pos hρ₂_lt
  have hlog1_nonpos : Real.log ρ₁ ≤ 0 := Real.log_nonpos hρ₁_pos.le hρ₁_le
  have hlog_le : Real.log ρ₂ ≤ Real.log ρ₁ := Real.log_le_log hρ₂_pos hρ₁₂
  set θ : ℝ := Real.log ρ₁ / Real.log ρ₂ with hθ_def
  have hθ0 : 0 ≤ θ := div_nonneg_of_nonpos hlog1_nonpos hlog2_neg.le
  have hθ1 : θ ≤ 1 := by
    rw [hθ_def, div_le_one_of_neg hlog2_neg]
    exact hlog_le
  have hpow_eq : ∀ n : ℕ, ρ₁ ^ n = (ρ₂ ^ n) ^ θ := by
    intro n
    rw [← Real.rpow_natCast ρ₂ n, ← Real.rpow_mul hρ₂_pos.le, mul_comm (n : ℝ) θ,
      Real.rpow_mul hρ₂_pos.le, Real.rpow_natCast]
    congr 1
    rw [Real.rpow_def_of_pos hρ₂_pos, hθ_def, mul_div_cancel₀ _ hlog2_neg.ne, Real.exp_log hρ₁_pos]
  let S_idx : Finset (Y × Finset ι) := (Finset.univ.image h) ×ˢ (Finset.univ : Finset (Finset ι))
  let w : Y × Finset ι → ℝ :=
    fun p => fourierCoeff (fun x => if h x = p.1 then 1 else 0) p.2 ^ 2
  let f : Y × Finset ι → ℝ := fun p => ρ₂ ^ #p.2
  have hw_nn : ∀ p ∈ S_idx, 0 ≤ w p := fun p _ => sq_nonneg _
  have hw_sum : ∑ p ∈ S_idx, w p = 1 := by
    rw [Finset.sum_product]
    exact sum_bucket_fourier_sq_eq_one h
  have hf_nn : ∀ p ∈ S_idx, f p ∈ Set.Ici (0 : ℝ) := fun p _ => pow_nonneg hρ₂_pos.le _
  have hLHS : correlatedCollisionProb ρ₁ h = ∑ p ∈ S_idx, w p * (f p) ^ θ := by
    rw [correlatedCollisionProb_eq_sum_fourier, Finset.sum_product]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun S _ => ?_
    simp only [w, f, hpow_eq #S, mul_comm]
  have hRHS : correlatedCollisionProb ρ₂ h = ∑ p ∈ S_idx, w p * f p := by
    rw [correlatedCollisionProb_eq_sum_fourier, Finset.sum_product]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun S _ => ?_
    simp only [w, f, mul_comm]
  rw [hLHS, hRHS]
  simpa only [smul_eq_mul] using (Real.concaveOn_rpow hθ0 hθ1).le_map_sum hw_nn hw_sum hf_nn

/-- Lift a deterministic `correlatedCollisionProb ρ₁ h ≤ (correlatedCollisionProb ρ₂ h) ^ θ` bound
to any randomized keyed hash family `(seed, hash)` via `tsum_pmf_mul_rpow_le_rpow_tsum`. -/
private theorem avgCorrelatedCollisionProb_le_rpow_of_pointwise {κ ι Y : Type*}
    [Fintype ι] [DecidableEq ι] (seed : PMF κ) (hash : κ → (ι → Bool) → Y)
    {ρ₁ ρ₂ θ : ℝ} (hρ₁0 : 0 ≤ ρ₁) (hρ₁1 : ρ₁ ≤ 1) (hρ₂0 : 0 ≤ ρ₂) (hρ₂1 : ρ₂ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpt : ∀ [DecidableEq Y] (k : κ),
      correlatedCollisionProb ρ₁ (hash k) ≤ (correlatedCollisionProb ρ₂ (hash k)) ^ θ) :
    avgCorrelatedCollisionProb seed hash ρ₁ ≤
      (avgCorrelatedCollisionProb seed hash ρ₂) ^ θ := by
  classical
  rw [avgCorrelatedCollisionProb_eq_tsum seed hash ρ₁,
    avgCorrelatedCollisionProb_eq_tsum seed hash ρ₂]
  have hsum_seed : Summable fun k => (seed k).toReal := PMF.summable_toReal seed
  have hf0 : ∀ k, 0 ≤ correlatedCollisionProb ρ₂ (hash k) :=
    fun k => correlatedCollisionProb_nonneg hρ₂0 (hash k)
  have hf1 : ∀ k, correlatedCollisionProb ρ₂ (hash k) ≤ 1 :=
    fun k => correlatedCollisionProb_le_one (abs_le.mpr ⟨by linarith, hρ₂1⟩) (hash k)
  have hsum1 : Summable fun k => (seed k).toReal * correlatedCollisionProb ρ₁ (hash k) :=
    hsum_seed.of_nonneg_of_le
      (fun k => mul_nonneg ENNReal.toReal_nonneg (correlatedCollisionProb_nonneg hρ₁0 _))
      (fun k => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (correlatedCollisionProb_le_one (abs_le.mpr ⟨by linarith, hρ₁1⟩) _))
  have hsum2 : Summable fun k => (seed k).toReal * (correlatedCollisionProb ρ₂ (hash k)) ^ θ :=
    hsum_seed.of_nonneg_of_le
      (fun k => mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hf0 k) θ))
      (fun k => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Real.rpow_le_one (hf0 k) (hf1 k) hθ0))
  calc ∑' k, (seed k).toReal * correlatedCollisionProb ρ₁ (hash k)
      ≤ ∑' k, (seed k).toReal * (correlatedCollisionProb ρ₂ (hash k)) ^ θ :=
        hsum1.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (hpt k) ENNReal.toReal_nonneg) hsum2
    _ ≤ (∑' k, (seed k).toReal * correlatedCollisionProb ρ₂ (hash k)) ^ θ :=
        tsum_pmf_mul_rpow_le_rpow_tsum seed hθ0 hθ1 hf0 hf1

/-- For `0 < ρ₂ < 1` and `ρ₂ ≤ ρ₁ ≤ 1`, the ratio `log ρ₁ / log ρ₂` lies in `[0, 1]`. -/
theorem log_div_log_mem_Icc {ρ₁ ρ₂ : ℝ} (hρ₂_pos : 0 < ρ₂) (hρ₂_lt : ρ₂ < 1)
    (hρ₁₂ : ρ₂ ≤ ρ₁) (hρ₁_le : ρ₁ ≤ 1) :
    0 ≤ Real.log ρ₁ / Real.log ρ₂ ∧ Real.log ρ₁ / Real.log ρ₂ ≤ 1 := by
  have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le hρ₂_pos hρ₁₂
  have hlog2_neg : Real.log ρ₂ < 0 := Real.log_neg hρ₂_pos hρ₂_lt
  have hlog1_nonpos : Real.log ρ₁ ≤ 0 := Real.log_nonpos hρ₁_pos.le hρ₁_le
  exact ⟨div_nonneg_of_nonpos hlog1_nonpos hlog2_neg.le,
    (div_le_one_of_neg hlog2_neg).mpr (Real.log_le_log hρ₂_pos hρ₁₂)⟩

/-- **Log-convexity of multi-bucket noise stability (randomized keyed hash family)**
[ODonnellWuZhou2014]: for any seed distribution `seed : PMF κ`, any hash family
`hash : κ → (ι → Bool) → Y`, and `0 < ρ₂ < 1`, `ρ₂ ≤ ρ₁ ≤ 1`,
`avgCorrelatedCollisionProb seed hash ρ₁ ≤`
`(avgCorrelatedCollisionProb seed hash ρ₂) ^ (log ρ₁ / log ρ₂)`. -/
theorem avgCorrelatedCollisionProb_le_rpow {κ ι Y : Type*} [Fintype ι] [DecidableEq ι]
    (seed : PMF κ) (hash : κ → (ι → Bool) → Y)
    {ρ₁ ρ₂ : ℝ} (hρ₂_pos : 0 < ρ₂) (hρ₂_lt : ρ₂ < 1) (hρ₁₂ : ρ₂ ≤ ρ₁) (hρ₁_le : ρ₁ ≤ 1) :
    avgCorrelatedCollisionProb seed hash ρ₁ ≤
      (avgCorrelatedCollisionProb seed hash ρ₂) ^ (Real.log ρ₁ / Real.log ρ₂) := by
  obtain ⟨hθ0, hθ1⟩ := log_div_log_mem_Icc hρ₂_pos hρ₂_lt hρ₁₂ hρ₁_le
  exact avgCorrelatedCollisionProb_le_rpow_of_pointwise seed hash
    (lt_of_lt_of_le hρ₂_pos hρ₁₂).le hρ₁_le hρ₂_pos.le hρ₂_lt.le hθ0 hθ1 fun k =>
      correlatedCollisionProb_le_rpow hρ₂_pos hρ₂_lt hρ₁₂ hρ₁_le (hash k)

/-! ### Section 4: Hypercontractive bound at `ρ₂ = 0` -/

/-- **Hypercontractive multi-bucket collision bound at `ρ₂ = 0` (deterministic hash)**
[MotwaniNaorPanigrahy2007] [ODonnellWuZhou2014]: for `0 ≤ ρ ≤ 1`,
`correlatedCollisionProb ρ h ≤ (correlatedCollisionProb 0 h) ^ ((1 - ρ) / (1 + ρ))`. -/
theorem correlatedCollisionProb_le_zero_rpow {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Y] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (h : (ι → Bool) → Y) :
    correlatedCollisionProb ρ h ≤ (correlatedCollisionProb 0 h) ^ ((1 - ρ) / (1 + ρ)) := by
  set θ : ℝ := (1 - ρ) / (1 + ρ) with hθ_def
  have h1ρ : 0 < 1 + ρ := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hρ1) h1ρ.le
  have hθ1 : θ ≤ 1 := by
    rw [hθ_def, div_le_one h1ρ]
    linarith
  let R : Finset Y := Finset.univ.image h
  let μ : Y → ℝ := fun b => 𝔼 x : ι → Bool, if h x = b then (1 : ℝ) else 0
  have hμ_nn : ∀ b ∈ R, 0 ≤ μ b := fun b _ =>
    Finset.expect_nonneg fun x _ => by split_ifs <;> norm_num
  have hμ_sum : ∑ b ∈ R, μ b = 1 := by
    rw [← expect_sum_comm]
    have hpt (x : ι → Bool) : ∑ b ∈ R, (if h x = b then (1 : ℝ) else 0) = 1 := by
      have hx : h x ∈ R := Finset.mem_image_of_mem h (Finset.mem_univ x)
      rw [Finset.sum_eq_single (h x)]
      · simp
      · intro b _ hb
        simp [hb.symm]
      · intro hnot
        exact (hnot hx).elim
    simp only [hpt, Fintype.expect_const]
  have hbucket (b : Y) :
      noiseStability ρ (fun x => if h x = b then 1 else 0) ≤ μ b * (μ b) ^ θ := by
    let A : Set (ι → Bool) := {x | h x = b}
    have hA : A.indicator (1 : (ι → Bool) → ℝ) = fun x => if h x = b then 1 else 0 :=
      funext fun x => by simp [A, Set.indicator_apply]
    have hhc := noiseStability_le_lpNorm_sq hρ0 hρ1 (fun x => if h x = b then 1 else 0)
    have hμ0 : 0 ≤ μ b := Finset.expect_nonneg fun x _ => by split_ifs <;> norm_num
    rw [← hA, Cslib.lpNorm_indicator_one h1ρ.ne' A, hA,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hμ0] at hhc
    have hexp : (1 + ρ)⁻¹ * (2 : ℕ) = 1 + θ := by
      rw [hθ_def]
      push_cast
      field_simp
      ring
    have hpow : (μ b) ^ ((1 + ρ)⁻¹ * (2 : ℕ)) = μ b * (μ b) ^ θ := by
      rcases hμ0.eq_or_lt with hzero | hpos
      · rw [← hzero, Real.zero_rpow (by positivity), zero_mul]
      · rw [hexp, Real.rpow_add hpos, Real.rpow_one]
    exact hhc.trans_eq hpow
  calc correlatedCollisionProb ρ h
      = ∑ b ∈ R, noiseStability ρ (fun x => if h x = b then 1 else 0) :=
        correlatedCollisionProb_eq_sum_noiseStability ρ h
    _ ≤ ∑ b ∈ R, μ b * (μ b) ^ θ := Finset.sum_le_sum fun b _ => hbucket b
    _ ≤ (∑ b ∈ R, μ b * μ b) ^ θ := by
        simpa only [smul_eq_mul] using
          (Real.concaveOn_rpow hθ0 hθ1).le_map_sum hμ_nn hμ_sum (fun b hb => hμ_nn b hb)
    _ = (correlatedCollisionProb 0 h) ^ θ := by
        rw [correlatedCollisionProb_zero]
        congr 1
        exact Finset.sum_congr rfl fun b _ => (sq (μ b)).symm

/-- **Hypercontractive multi-bucket collision bound at `ρ₂ = 0` (randomized keyed hash family)**
[MotwaniNaorPanigrahy2007] [ODonnellWuZhou2014]: for any seed distribution `seed : PMF κ`, any
hash family `hash : κ → (ι → Bool) → Y`, and `0 ≤ ρ ≤ 1`,
`avgCorrelatedCollisionProb seed hash ρ ≤`
`(avgCorrelatedCollisionProb seed hash 0) ^ ((1 - ρ) / (1 + ρ))`. -/
theorem avgCorrelatedCollisionProb_le_zero_rpow {κ ι Y : Type*} [Fintype ι] [DecidableEq ι]
    (seed : PMF κ) (hash : κ → (ι → Bool) → Y) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    avgCorrelatedCollisionProb seed hash ρ ≤
      (avgCorrelatedCollisionProb seed hash 0) ^ ((1 - ρ) / (1 + ρ)) := by
  have h1ρ : 0 < 1 + ρ := by linarith
  have hθ0 : 0 ≤ (1 - ρ) / (1 + ρ) := div_nonneg (sub_nonneg.mpr hρ1) h1ρ.le
  have hθ1 : (1 - ρ) / (1 + ρ) ≤ 1 := by
    rw [div_le_one h1ρ]
    linarith
  exact avgCorrelatedCollisionProb_le_rpow_of_pointwise seed hash hρ0 hρ1 le_rfl zero_le_one
    hθ0 hθ1 fun k => correlatedCollisionProb_le_zero_rpow hρ0 hρ1 (hash k)

end Cslib.Probability
