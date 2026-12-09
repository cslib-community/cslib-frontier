/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.BiasedFourier
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `p`-biased bilinear and `2`-to-`4` global hypercontractivity

This module proves sharp bilinear `2`-to-`4` and `r`-global `2`-to-`4` `p`-biased
hypercontractive inequalities on the Boolean cube `(ι → Bool, μ_p)`, hooking directly onto the
canonical `p`-biased Fourier basis (`Cslib.BitString.biasedBasis`, `Cslib.BitString.biasedChi`,
`Cslib.BitString.biasedFourierCoeff`) and coordinate derivative (`Cslib.BitString.derivative`)
[ODonnell2014]. The companion module
`CslibFrontier.Foundations.BooleanAnalysis.BiasedMultilinearHypercontractivity` extends this
infrastructure to multilinear and `r`-global `2`-to-`2m` inequalities.

## Main definitions

* `Cslib.BitString.biasedSkew`: the skewness `λ_p = (2 p - 1) / √(p (1 - p))` of `biasedBasis p`.
* `Cslib.BitString.biasedMaxAbs`: the extremal basis amplitude
  `M_p = √((1 - min p (1 - p)) / min p (1 - p))`.
* `Cslib.BitString.biasedNoiseOp`: the `p`-biased noise operator
  `(T_ρ f)(x) = ∑_S ρ ^ |S| f̂_p(S) φ_S(x)`.
* `Cslib.BitString.iteratedDiff`: the iterated coordinate difference operator `Δ_S f`.
* `Cslib.BitString.biasedLpNorm`: the `p`-biased `L^k` norm `(𝔼_p[|f| ^ k]) ^ (1 / k)`.
* `Cslib.BitString.IsGlobal`: the `r`-globality condition
  `𝔼_p[(Δ_S f)²] ≤ r ^ (2 |S|) 𝔼_p[f²]` for every `S`.
* `Cslib.BitString.biasedSplitZero`, `Cslib.BitString.biasedSplitOne`: coordinate-`0` `p`-biased
  conditional mean and biased slope decomposition.
* `Cslib.BitString.twoParamGamma`, `Cslib.BitString.twoParamBeta`,
  `Cslib.BitString.zeroSlackBeta`, `Cslib.BitString.optBilinearBeta`: bilinear `2`-to-`4` kernel
  constants.
* `Cslib.BitString.biasedExtremizer`: the tensor-product extremizer attaining equality in the
  zero-slack bilinear `2`-to-`4` inequality.

## Main results

* `Cslib.BitString.pq_pow_mul_bernoulliAverage_iteratedDiff_sq`: spectral identity
  `(p (1 - p)) ^ |T| 𝔼_p[(Δ_T f)²] = ∑_{S ⊇ T} f̂_p(S)²`.
* `Cslib.BitString.two_param_bilinear_two_to_four`: two-parameter bilinear `2`-to-`4` kernel
  inequality for all `ρ` and `t > 0`.
* `Cslib.BitString.zero_slack_bilinear_two_to_four`,
  `Cslib.BitString.zero_slack_bilinear_eq_iteratedDiff_sum`,
  `Cslib.BitString.zero_slack_bilinear_eq_extremizer`: zero-slack bilinear `2`-to-`4` inequality
  for `0 < ρ < 1 / √3` with exact product extremizer.
* `Cslib.BitString.optBilinear_two_to_four`, `Cslib.BitString.optBilinearBeta_minimal`:
  optimal nonnegative bilinear `2`-to-`4` constant `β_*(p, ρ)` and its strict minimality.
* `Cslib.BitString.global_two_to_four_of_quartic`,
  `Cslib.BitString.global_two_to_four_inv_add_sqrt_three`,
  `Cslib.BitString.global_two_to_four_inv_add_sqrt_two`: `r`-global `2`-to-`4` hypercontractivity.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

section Moments

variable {p : ℝ}

/-- The skewness `(2 p - 1) / √(p (1 - p))` of `biasedBasis p` under the `p`-biased bit law. -/
@[expose] noncomputable def biasedSkew (p : ℝ) : ℝ :=
  (2 * p - 1) / √(p * (1 - p))

/-- The maximum absolute value `M_p = √((1 - p_*) / p_*)` of `biasedBasis p`, where
`p_* = min p (1 - p)`. -/
@[expose] noncomputable def biasedMaxAbs (p : ℝ) : ℝ :=
  √((1 - min p (1 - p)) / min p (1 - p))

/-- Pointwise quadratic identity for the `p`-biased basis function:
`φ(b)² = 1 + λ_p φ(b)`. -/
theorem biasedBasis_sq_eq (hp : 0 < p) (hp1 : p < 1) (b : Bool) :
    biasedBasis p b ^ 2 = 1 + biasedSkew p * biasedBasis p b := by
  have hq : 0 < 1 - p := by linarith
  have hsp : 0 < √p := Real.sqrt_pos.2 hp
  have hsq' : 0 < √(1 - p) := Real.sqrt_pos.2 hq
  cases b
  · rw [biasedBasis_false hp hp1, biasedSkew, Real.sq_sqrt (div_nonneg hp.le hq.le),
      Real.sqrt_div hp.le, Real.sqrt_mul hp.le]
    field_simp
    rw [Real.sq_sqrt hq.le]
    ring
  · rw [biasedBasis_true hp hp1, biasedSkew, neg_sq, Real.sq_sqrt (div_nonneg hq.le hp.le),
      Real.sqrt_div hq.le, Real.sqrt_mul hp.le]
    field_simp
    rw [Real.sq_sqrt hp.le]
    ring

/-- The third moment of `biasedBasis p` equals `biasedSkew p`. -/
theorem biasedBasis_cube_mean (hp : 0 < p) (hp1 : p < 1) :
    (1 - p) * biasedBasis p false ^ 3 + p * biasedBasis p true ^ 3 = biasedSkew p := by
  have h1 := biasedBasis_mean p
  have h2 := biasedBasis_sq_mean hp hp1
  have hcube (b : Bool) : biasedBasis p b ^ 3 =
      biasedBasis p b + biasedSkew p * biasedBasis p b ^ 2 := by
    conv_lhs => rw [pow_succ, biasedBasis_sq_eq hp hp1 b]
    ring
  rw [hcube false, hcube true]
  calc (1 - p) * (biasedBasis p false + biasedSkew p * biasedBasis p false ^ 2) +
        p * (biasedBasis p true + biasedSkew p * biasedBasis p true ^ 2)
      = ((1 - p) * biasedBasis p false + p * biasedBasis p true) +
        biasedSkew p * ((1 - p) * biasedBasis p false ^ 2 + p * biasedBasis p true ^ 2) := by ring
    _ = biasedSkew p := by rw [h1, h2]; ring

/-- The fourth moment of `biasedBasis p` equals `1 + biasedSkew p ^ 2`. -/
theorem biasedBasis_pow_four_mean (hp : 0 < p) (hp1 : p < 1) :
    (1 - p) * biasedBasis p false ^ 4 + p * biasedBasis p true ^ 4 = 1 + biasedSkew p ^ 2 := by
  have h1 := biasedBasis_mean p
  have h2 := biasedBasis_sq_mean hp hp1
  have hf := biasedBasis_sq_eq hp hp1 false
  have ht := biasedBasis_sq_eq hp hp1 true
  have h4f : biasedBasis p false ^ 4 = (1 + biasedSkew p * biasedBasis p false) ^ 2 := by
    rw [← hf]; ring
  have h4t : biasedBasis p true ^ 4 = (1 + biasedSkew p * biasedBasis p true) ^ 2 := by
    rw [← ht]; ring
  rw [h4f, h4t]
  calc (1 - p) * (1 + biasedSkew p * biasedBasis p false) ^ 2 +
        p * (1 + biasedSkew p * biasedBasis p true) ^ 2
      = 1 + 2 * biasedSkew p * ((1 - p) * biasedBasis p false + p * biasedBasis p true) +
        biasedSkew p ^ 2 * ((1 - p) * biasedBasis p false ^ 2 + p * biasedBasis p true ^ 2) := by
          ring
    _ = 1 + biasedSkew p ^ 2 := by rw [h1, h2]; ring

/-- The square of `biasedSkew p` multiplied by `p (1 - p)` is `(1 - 2 p)²`. -/
theorem pq_mul_biasedSkew_sq (hp : 0 < p) (hp1 : p < 1) :
    p * (1 - p) * biasedSkew p ^ 2 = (1 - 2 * p) ^ 2 := by
  have hpq : 0 < p * (1 - p) := mul_pos hp (by linarith)
  rw [biasedSkew, div_pow, Real.sq_sqrt hpq.le]
  field_simp [hpq.ne']
  ring

/-- `biasedMaxAbs p ≥ 1` for `0 < p < 1`. -/
theorem one_le_biasedMaxAbs (hp : 0 < p) (hp1 : p < 1) : 1 ≤ biasedMaxAbs p := by
  rw [biasedMaxAbs]
  refine Real.one_le_sqrt.2 ?_
  have hm : 0 < min p (1 - p) := lt_min hp (by linarith)
  have hm2 : min p (1 - p) ≤ 1 - min p (1 - p) := by
    rcases le_total p (1 - p) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  exact (one_le_div hm).2 hm2

/-- Pointwise bound `|biasedBasis p b| ≤ biasedMaxAbs p`. -/
theorem abs_biasedBasis_le (hp : 0 < p) (hp1 : p < 1) (b : Bool) :
    |biasedBasis p b| ≤ biasedMaxAbs p := by
  have hq : 0 < 1 - p := by linarith
  rw [biasedMaxAbs]
  rcases le_total p (1 - p) with h | h
  · rw [min_eq_left h]
    cases b
    · rw [biasedBasis_false hp hp1, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_div_iff₀ hq hp]
      nlinarith
    · rw [biasedBasis_true hp hp1, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  · rw [min_eq_right h, sub_sub_cancel]
    cases b
    · rw [biasedBasis_false hp hp1, abs_of_nonneg (Real.sqrt_nonneg _)]
    · rw [biasedBasis_true hp hp1, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_div_iff₀ hp hq]
      nlinarith

/-- Moment bound `|𝔼[φ^k]| ≤ M_p^(k - 2)` for every integer `k ≥ 2`. -/
theorem abs_biasedBasis_pow_mean_le (hp : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 2 ≤ k) :
    |(1 - p) * biasedBasis p false ^ k + p * biasedBasis p true ^ k| ≤
      biasedMaxAbs p ^ (k - 2) := by
  have hq : 0 ≤ 1 - p := by linarith
  have hdecomp (b : Bool) : |biasedBasis p b ^ k| ≤
      biasedBasis p b ^ 2 * biasedMaxAbs p ^ (k - 2) := by
    have hk' : k = 2 + (k - 2) := by omega
    rw [abs_pow]
    conv_lhs => rw [hk']
    rw [pow_add, sq_abs]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_biasedBasis_le hp hp1 b) (k - 2)) (sq_nonneg _)
  calc |(1 - p) * biasedBasis p false ^ k + p * biasedBasis p true ^ k|
      ≤ |(1 - p) * biasedBasis p false ^ k| + |p * biasedBasis p true ^ k| := abs_add_le _ _
    _ = (1 - p) * |biasedBasis p false ^ k| + p * |biasedBasis p true ^ k| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg hp.le]
    _ ≤ (1 - p) * (biasedBasis p false ^ 2 * biasedMaxAbs p ^ (k - 2)) +
        p * (biasedBasis p true ^ 2 * biasedMaxAbs p ^ (k - 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hdecomp false) hq)
            (mul_le_mul_of_nonneg_left (hdecomp true) hp.le)
    _ = ((1 - p) * biasedBasis p false ^ 2 + p * biasedBasis p true ^ 2) *
        biasedMaxAbs p ^ (k - 2) := by ring
    _ = biasedMaxAbs p ^ (k - 2) := by rw [biasedBasis_sq_mean hp hp1, one_mul]

/-- Exact identity `M_p² p (1 - p) = (1 - min p (1 - p))² < 1`. -/
theorem biasedMaxAbs_sq_mul_pq (hp : 0 < p) (hp1 : p < 1) :
    biasedMaxAbs p ^ 2 * (p * (1 - p)) = (1 - min p (1 - p)) ^ 2 := by
  have hm : 0 < min p (1 - p) := lt_min hp (by linarith)
  have hm1 : 0 ≤ 1 - min p (1 - p) := by
    rcases le_total p (1 - p) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  rw [biasedMaxAbs, Real.sq_sqrt (div_nonneg hm1 hm.le)]
  rcases le_total p (1 - p) with h | h
  · rw [min_eq_left h]; field_simp [hp.ne']
  · rw [min_eq_right h, sub_sub_cancel]; field_simp [(show 1 - p ≠ 0 by linarith)]

/-- Strict bound `M_p² p (1 - p) < 1` for `0 < p < 1`. -/
theorem biasedMaxAbs_sq_mul_pq_lt_one (hp : 0 < p) (hp1 : p < 1) :
    biasedMaxAbs p ^ 2 * (p * (1 - p)) < 1 := by
  rw [biasedMaxAbs_sq_mul_pq hp hp1]
  have hm : 0 < min p (1 - p) := lt_min hp (by linarith)
  have hm1 : 0 < 1 - min p (1 - p) := by
    rcases le_total p (1 - p) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  nlinarith

end Moments

section Operators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonnegativity of `bernoulliAverage` for nonnegative functions when `0 ≤ p ≤ 1`. -/
theorem bernoulliAverage_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ bernoulliAverage p f := by
  simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp hp1 hf

/-- The `p`-biased noise operator `(T_ρ f)(x) = ∑_S ρ ^ |S| f̂_p(S) φ_S(x)`. -/
@[expose] noncomputable def biasedNoiseOp (p ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ S, ρ ^ S.card * biasedFourierCoeff p f S * biasedChi p S x

/-- At `p = 1 / 2`, `biasedNoiseOp` coincides with the uniform noise operator `noiseOp`. -/
theorem biasedNoiseOp_one_half (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    biasedNoiseOp (1 / 2) ρ f x = noiseOp ρ f x := by
  rw [biasedNoiseOp, noiseOp_eq_sum]
  exact sum_congr rfl fun S _ => by rw [biasedFourierCoeff_one_half, biasedChi_one_half]

/-- At `ρ = 0`, the `p`-biased noise operator returns the constant `p`-biased expectation. -/
theorem biasedNoiseOp_zero (p : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    biasedNoiseOp p 0 f x = bernoulliAverage p f := by
  rw [biasedNoiseOp, sum_eq_single ∅]
  · simp only [card_empty, pow_zero, one_mul, biasedFourierCoeff_empty, biasedChi_empty, mul_one]
  · intro S _ hS
    have hcard : S.card ≠ 0 := Finset.card_ne_zero.2 (Finset.ne_empty_iff_nonempty.1 hS)
    simp only [zero_pow hcard, zero_mul]
  · intro h; exact absurd (mem_univ ∅) h

/-- The `p`-biased Fourier coefficients of `biasedNoiseOp p ρ f` are damped by `ρ ^ |S|`. -/
theorem biasedFourierCoeff_biasedNoiseOp {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (ρ : ℝ)
    (f : (ι → Bool) → ℝ) (S : Finset ι) :
    biasedFourierCoeff p (biasedNoiseOp p ρ f) S = ρ ^ S.card * biasedFourierCoeff p f S := by
  conv_lhs => unfold biasedFourierCoeff biasedNoiseOp
  simp_rw [sum_mul, mul_assoc]
  rw [bernoulliAverage_sum]
  simp_rw [bernoulliAverage_const_mul, bernoulliAverage_biasedChi_mul_biasedChi hp hp1]
  rw [sum_eq_single S]
  · simp only [↓reduceIte, mul_one]
  · intro T _ hTS
    simp only [hTS, ↓reduceIte, mul_zero]
  · intro h; exact absurd (mem_univ S) h

/-- The `p`-biased `L^k` norm `(𝔼_p[|f| ^ k]) ^ (1 / k)`. -/
@[expose] noncomputable def biasedLpNorm (p : ℝ) (k : ℕ) (f : (ι → Bool) → ℝ) : ℝ :=
  (bernoulliAverage p fun x => |f x| ^ k) ^ ((k : ℝ)⁻¹)

/-- The `p`-biased `L^2` norm squared equals `𝔼_p[f²]`. -/
theorem biasedLpNorm_two_sq {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (f : (ι → Bool) → ℝ) :
    biasedLpNorm p 2 f ^ 2 = bernoulliAverage p fun x => f x ^ 2 := by
  have hnn : 0 ≤ bernoulliAverage p fun x => f x ^ 2 :=
    bernoulliAverage_nonneg hp hp1 fun x => sq_nonneg (f x)
  rw [biasedLpNorm]
  have habs : (fun x => |f x| ^ (2 : ℕ)) = fun x => f x ^ 2 := by
    funext x; exact sq_abs (f x)
  rw [habs, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

/-- Nonnegativity of `biasedLpNorm`. -/
theorem biasedLpNorm_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) (f : (ι → Bool) → ℝ) :
    0 ≤ biasedLpNorm p k f :=
  Real.rpow_nonneg (bernoulliAverage_nonneg hp hp1 fun _ => pow_nonneg (abs_nonneg _) k) _

/-- Even-moment monotonicity lifts `𝔼_p[g ^ (2 m)] ≤ (𝔼_p[f²]) ^ m` to
`biasedLpNorm p (2 * m) g ≤ biasedLpNorm p 2 f`. -/
theorem biasedLpNorm_even_le_two {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    {f g : (ι → Bool) → ℝ}
    (h : bernoulliAverage p (fun x => g x ^ (2 * m)) ≤
      bernoulliAverage p (fun x => f x ^ 2) ^ m) :
    biasedLpNorm p (2 * m) g ≤ biasedLpNorm p 2 f := by
  have hf : 0 ≤ bernoulliAverage p (fun x => f x ^ 2) :=
    bernoulliAverage_nonneg hp hp1 fun x => sq_nonneg (f x)
  have habs : (fun x => |g x| ^ (2 * m)) = fun x => g x ^ (2 * m) := by
    funext x; rw [pow_mul, sq_abs, ← pow_mul]
  have habs2 : (fun x => |f x| ^ (2 : ℕ)) = fun x => f x ^ 2 := by
    funext x; exact sq_abs (f x)
  rw [biasedLpNorm, biasedLpNorm, habs, habs2]
  have hg : 0 ≤ bernoulliAverage p (fun x => g x ^ (2 * m)) :=
    bernoulliAverage_nonneg hp hp1 fun x => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  have hm0 : (0 : ℝ) < (2 * m : ℕ) := by positivity
  calc (bernoulliAverage p fun x => g x ^ (2 * m)) ^ (((2 * m : ℕ) : ℝ)⁻¹)
      ≤ (bernoulliAverage p (fun x => f x ^ 2) ^ m) ^ (((2 * m : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow hg h (inv_nonneg.2 hm0.le)
    _ = (bernoulliAverage p fun x => f x ^ 2) ^ (((2 : ℕ) : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hf]
        congr 1
        have hm' : (m : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hm']

/-- Iterated discrete coordinate difference `Δ_S f(x) = ∑_{T ⊆ S} (-1)^{|S| - |T|} f(x^{S → T})`,
where `x^{S → T}` sets coordinate `i ∈ S` to `true` iff `i ∈ T`. -/
@[expose] noncomputable def iteratedDiff (S : Finset ι) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
    f fun i => if i ∈ S then decide (i ∈ T) else x i

omit [Fintype ι] in
/-- The empty iterated difference is the function itself. -/
@[simp] theorem iteratedDiff_empty (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    iteratedDiff ∅ f x = f x := by
  simp [iteratedDiff]

omit [Fintype ι] in
/-- The singleton iterated difference is `f(x^{i → true}) - f(x^{i → false})`. -/
theorem iteratedDiff_singleton (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    iteratedDiff {i} f x = f (update x i true) - f (update x i false) := by
  have hp : ({i} : Finset ι).powerset = {∅, {i}} := by
    ext T; simp [Finset.subset_singleton_iff]
  rw [iteratedDiff, hp, sum_pair (Finset.singleton_nonempty i).ne_empty.symm]
  have h0 : (fun j => if j ∈ ({i} : Finset ι) then decide (j ∈ (∅ : Finset ι)) else x j) =
      update x i false := by
    funext j; by_cases hj : j = i <;> simp [hj, update]
  have h1 : (fun j => if j ∈ ({i} : Finset ι) then decide (j ∈ ({i} : Finset ι)) else x j) =
      update x i true := by
    funext j; by_cases hj : j = i <;> simp [hj, update]
  rw [h0, h1]
  simp only [card_singleton, card_empty, Nat.sub_zero, Nat.sub_self, pow_one, pow_zero]
  ring

omit [Fintype ι] in
/-- Direct bridge to canonical `Cslib.BitString.derivative`:
`Δ_{i} f(x) = -2 · D_i f(x)`. -/
theorem iteratedDiff_singleton_eq_neg_two_mul_derivative (i : ι) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) :
    iteratedDiff {i} f x = -2 * derivative i f x := by
  rw [iteratedDiff_singleton, derivative]
  ring

omit [Fintype ι] in
/-- Inserting a fresh coordinate `i ∉ S` composes `iteratedDiff S` with `iteratedDiff {i}`. -/
theorem iteratedDiff_insert {i : ι} {S : Finset ι} (hi : i ∉ S) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) :
    iteratedDiff (insert i S) f x = iteratedDiff S (iteratedDiff {i} f) x := by
  change ∑ T ∈ (insert i S).powerset, (-1 : ℝ) ^ ((insert i S).card - T.card) *
      f (fun j => if j ∈ insert i S then decide (j ∈ T) else x j) =
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
      iteratedDiff {i} f (fun j => if j ∈ S then decide (j ∈ T) else x j)
  rw [Finset.powerset_insert, sum_union]
  · rw [sum_image (by
      intro T₁ hT₁ T₂ hT₂ heq
      have hi1 : i ∉ T₁ := fun h => hi (mem_powerset.1 hT₁ h)
      have hi2 : i ∉ T₂ := fun h => hi (mem_powerset.1 hT₂ h)
      have := congrArg (fun U => U.erase i) heq
      simpa [erase_insert hi1, erase_insert hi2] using this)]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun T hT => ?_
    have hiT : i ∉ T := fun h => hi (mem_powerset.1 hT h)
    have hcard : T.card ≤ S.card := card_le_card (mem_powerset.1 hT)
    have hsub1 : (insert i S).card - T.card = S.card - T.card + 1 := by
      rw [card_insert_of_notMem hi]; omega
    have hsub2 : (insert i S).card - (insert i T).card = S.card - T.card := by
      rw [card_insert_of_notMem hi, card_insert_of_notMem hiT]; omega
    have hupd0 : (fun j => if j ∈ insert i S then decide (j ∈ T) else x j) =
        update (fun j => if j ∈ S then decide (j ∈ T) else x j) i false := by
      funext j; by_cases hj : j = i
      · subst hj; simp [hiT]
      · simp [hj]
    have hupd1 : (fun j => if j ∈ insert i S then decide (j ∈ insert i T) else x j) =
        update (fun j => if j ∈ S then decide (j ∈ T) else x j) i true := by
      funext j; by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hsub1, hsub2, hupd0, hupd1, pow_succ, iteratedDiff_singleton]
    ring
  · rw [disjoint_left]
    intro U hU hU'
    rcases mem_image.1 hU' with ⟨T, _, rfl⟩
    exact hi (mem_powerset.1 hU (mem_insert_self i T))

omit [Fintype ι] in
/-- Linearity of `iteratedDiff` on finite sums. -/
theorem iteratedDiff_sum {κ : Type*} (U : Finset κ) (S : Finset ι)
    (F : κ → (ι → Bool) → ℝ) (x : ι → Bool) :
    iteratedDiff S (fun y => ∑ k ∈ U, F k y) x = ∑ k ∈ U, iteratedDiff S (F k) x := by
  simp only [iteratedDiff, mul_sum]
  exact sum_comm

omit [Fintype ι] in
/-- Scalar multiplication commutes with `iteratedDiff`. -/
theorem iteratedDiff_const_mul (S : Finset ι) (c : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    iteratedDiff S (fun y => c * f y) x = c * iteratedDiff S f x := by
  simp only [iteratedDiff, mul_sum]
  exact sum_congr rfl fun T _ => by ring

omit [Fintype ι] in
/-- Action of a single coordinate difference on a biased character. -/
theorem iteratedDiff_singleton_biasedChi {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (i : ι)
    (S : Finset ι) (x : ι → Bool) :
    iteratedDiff {i} (biasedChi p S) x =
      if i ∈ S then -(√(p * (1 - p)))⁻¹ * biasedChi p (S.erase i) x else 0 := by
  have hq : 0 < 1 - p := by linarith
  have hsp : 0 < √p := Real.sqrt_pos.2 hp
  have hsq : 0 < √(1 - p) := Real.sqrt_pos.2 hq
  rw [iteratedDiff_singleton]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    have hprod (b : Bool) : biasedChi p S (update x i b) =
        biasedBasis p b * biasedChi p (S.erase i) x := by
      unfold biasedChi
      rw [← mul_prod_erase S _ hi, update_self]
      congr 1
      exact prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
    rw [hprod true, hprod false, ← sub_mul]
    congr 1
    rw [biasedBasis_true hp hp1, biasedBasis_false hp hp1, Real.sqrt_div hq.le,
      Real.sqrt_div hp.le, Real.sqrt_mul hp.le]
    field_simp
    rw [Real.sq_sqrt hq.le, Real.sq_sqrt hp.le]
    ring
  · simp only [hi, ↓reduceIte]
    have hprod (b : Bool) : biasedChi p S (update x i b) = biasedChi p S x := by
      unfold biasedChi
      refine prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      rw [update_of_ne hne]
    rw [hprod true, hprod false, sub_self]

omit [Fintype ι] in
/-- Action of `iteratedDiff T` on a biased character `biasedChi p S`. -/
theorem iteratedDiff_biasedChi {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (T S : Finset ι)
    (x : ι → Bool) :
    iteratedDiff T (biasedChi p S) x =
      if T ⊆ S then (-(√(p * (1 - p)))⁻¹) ^ T.card * biasedChi p (S \ T) x else 0 := by
  induction T using Finset.induction_on generalizing S x with
  | empty => simp
  | @insert i T hi ih =>
    rw [iteratedDiff_insert hi]
    have hfun : iteratedDiff {i} (biasedChi p S) =
        fun y => if i ∈ S then -(√(p * (1 - p)))⁻¹ * biasedChi p (S.erase i) y else 0 := by
      funext y; exact iteratedDiff_singleton_biasedChi hp hp1 i S y
    rw [hfun]
    by_cases hiS : i ∈ S
    · simp only [hiS, ↓reduceIte]
      rw [iteratedDiff_const_mul, ih (S.erase i) x]
      have hsub : insert i T ⊆ S ↔ T ⊆ S.erase i := by
        rw [insert_subset_iff, subset_erase]; exact ⟨fun h => ⟨h.2, hi⟩, fun h => ⟨hiS, h.1⟩⟩
      have hsdiff : S.erase i \ T = S \ insert i T := by
        ext j; simp only [mem_sdiff, mem_erase, mem_insert]; tauto
      by_cases hTS : T ⊆ S.erase i
      · simp only [hTS, hsub.2 hTS, ↓reduceIte, card_insert_of_notMem hi, pow_succ', hsdiff]
        ring
      · have hnot : ¬ insert i T ⊆ S := fun h => hTS (hsub.1 h)
        simp only [hTS, hnot, ↓reduceIte, mul_zero]
    · simp only [hiS, ↓reduceIte]
      have hzero : iteratedDiff T (fun _ => (0 : ℝ)) x = 0 := by simp [iteratedDiff]
      have hnot : ¬ insert i T ⊆ S := fun h => hiS (h (mem_insert_self i T))
      simp only [hzero, hnot, ↓reduceIte]

/-- Spectral expansion of `iteratedDiff T f` in the `p`-biased Fourier basis. -/
theorem iteratedDiff_eq_sum_biasedFourierCoeff {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (T : Finset ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    iteratedDiff T f x = (-(√(p * (1 - p)))⁻¹) ^ T.card *
      ∑ S with T ⊆ S, biasedFourierCoeff p f S * biasedChi p (S \ T) x := by
  have hf : f = fun y => ∑ S, biasedFourierCoeff p f S * biasedChi p S y := by
    funext y; exact (sum_biasedFourierCoeff_mul_biasedChi hp hp1 f y).symm
  conv_lhs => rw [hf]
  rw [iteratedDiff_sum, mul_sum]
  have hterm (S : Finset ι) :
      iteratedDiff T (fun y => biasedFourierCoeff p f S * biasedChi p S y) x =
        if T ⊆ S then (-(√(p * (1 - p)))⁻¹) ^ T.card *
          (biasedFourierCoeff p f S * biasedChi p (S \ T) x) else 0 := by
    rw [iteratedDiff_const_mul, iteratedDiff_biasedChi hp hp1]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Exact spectral identity for `p`-biased iterated differences:
`(p (1 - p)) ^ |T| 𝔼_p[(Δ_T f)²] = ∑_{S ⊇ T} f̂_p(S)²`. -/
theorem pq_pow_mul_bernoulliAverage_iteratedDiff_sq {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (T : Finset ι) (f : (ι → Bool) → ℝ) :
    (p * (1 - p)) ^ T.card * bernoulliAverage p (fun x => iteratedDiff T f x ^ 2) =
      ∑ S with T ⊆ S, biasedFourierCoeff p f S ^ 2 := by
  have hpq : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have hsq : (-(√(p * (1 - p)))⁻¹) ^ (2 * T.card) * (p * (1 - p)) ^ T.card = 1 := by
    rw [pow_mul, neg_sq, inv_pow, Real.sq_sqrt hpq.le, ← mul_pow, inv_mul_cancel₀ hpq.ne', one_pow]
  have hexp (x : ι → Bool) : iteratedDiff T f x ^ 2 =
      (-(√(p * (1 - p)))⁻¹) ^ (2 * T.card) *
        (∑ S with T ⊆ S, biasedFourierCoeff p f S * biasedChi p (S \ T) x) ^ 2 := by
    rw [iteratedDiff_eq_sum_biasedFourierCoeff hp hp1, mul_pow, ← pow_mul, mul_comm T.card 2]
  simp_rw [hexp]
  rw [bernoulliAverage_const_mul, ← mul_assoc, mul_comm ((p * (1 - p)) ^ T.card), hsq, one_mul]
  let g : (ι → Bool) → ℝ :=
    fun x => ∑ S with T ⊆ S, biasedFourierCoeff p f S * biasedChi p (S \ T) x
  change bernoulliAverage p (fun x => g x ^ 2) = _
  rw [bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp hp1]
  have hcoeff (U : Finset ι) : biasedFourierCoeff p g U =
      if Disjoint T U then biasedFourierCoeff p f (U ∪ T) else 0 := by
    unfold biasedFourierCoeff g
    simp_rw [sum_mul, mul_assoc]
    rw [bernoulliAverage_sum]
    simp_rw [bernoulliAverage_const_mul, bernoulliAverage_biasedChi_mul_biasedChi hp hp1]
    by_cases hdisj : Disjoint T U
    · simp only [hdisj, ↓reduceIte]
      rw [sum_eq_single (U ∪ T)]
      · have hsdiff : (U ∪ T) \ T = U := Finset.union_sdiff_cancel_right hdisj.symm
        rw [hsdiff]; simp only [↓reduceIte, mul_one]; rfl
      · intro S hS hne
        have hTS : T ⊆ S := (mem_filter.1 hS).2
        have hneq : S \ T ≠ U := fun heq => hne (by rw [← heq, Finset.sdiff_union_of_subset hTS])
        simp only [hneq, ↓reduceIte, mul_zero]
      · intro h; exact absurd (mem_filter.2 ⟨mem_univ _, Finset.subset_union_right⟩) h
    · simp only [hdisj, ↓reduceIte]
      refine sum_eq_zero fun S _ => ?_
      have hneq : S \ T ≠ U := fun heq => hdisj (heq ▸ Finset.disjoint_sdiff)
      simp only [hneq, ↓reduceIte, mul_zero]
  simp_rw [hcoeff]
  rw [show (∑ U : Finset ι, (if Disjoint T U then biasedFourierCoeff p f (U ∪ T) else 0) ^ 2) =
      ∑ U with Disjoint T U, biasedFourierCoeff p f (U ∪ T) ^ 2 by
    simp only [ite_pow, zero_pow two_ne_zero, sum_ite, sum_const_zero, add_zero]]
  refine Finset.sum_nbij (fun U => U ∪ T) ?_ ?_ ?_ ?_
  · intro U _; exact mem_filter.2 ⟨mem_univ _, Finset.subset_union_right⟩
  · intro U₁ hU₁ U₂ hU₂ heq
    have h1 := Finset.union_sdiff_cancel_right (mem_filter.1 hU₁).2.symm
    have h2 := Finset.union_sdiff_cancel_right (mem_filter.1 hU₂).2.symm
    change U₁ ∪ T = U₂ ∪ T at heq
    rw [← h1, ← h2, heq]
  · intro S hS
    refine ⟨S \ T, mem_filter.2 ⟨mem_univ _, Finset.disjoint_sdiff⟩,
      Finset.sdiff_union_of_subset (mem_filter.1 hS).2⟩
  · intro _ _; rfl

/-- A function `f` is `r`-global under `μ_p` if `𝔼_p[(Δ_S f)²] ≤ r^(2|S|) 𝔼_p[f²]` for all `S`. -/
@[expose] def IsGlobal (p r : ℝ) (f : (ι → Bool) → ℝ) : Prop :=
  ∀ S : Finset ι,
    bernoulliAverage p (fun x => iteratedDiff S f x ^ 2) ≤
      r ^ (2 * S.card) * bernoulliAverage p (fun x => f x ^ 2)

/-- Equivalent spectral bound for `r`-global functions:
`∑_{S ⊇ T} f̂_p(S)² ≤ (p (1 - p) r²) ^ |T| 𝔼_p[f²]`. -/
theorem sum_biasedFourierCoeff_sq_le_of_isGlobal {p r : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {f : (ι → Bool) → ℝ} (hf : IsGlobal p r f) (T : Finset ι) :
    ∑ S with T ⊆ S, biasedFourierCoeff p f S ^ 2 ≤
      (p * (1 - p) * r ^ 2) ^ T.card * bernoulliAverage p (fun x => f x ^ 2) := by
  rw [← pq_pow_mul_bernoulliAverage_iteratedDiff_sq hp hp1]
  have hpq : 0 ≤ (p * (1 - p)) ^ T.card := pow_nonneg (mul_pos hp (by linarith)).le _
  calc (p * (1 - p)) ^ T.card * bernoulliAverage p (fun x => iteratedDiff T f x ^ 2)
      ≤ (p * (1 - p)) ^ T.card * (r ^ (2 * T.card) * bernoulliAverage p (fun x => f x ^ 2)) :=
        mul_le_mul_of_nonneg_left (hf T) hpq
    _ = (p * (1 - p) * r ^ 2) ^ T.card * bernoulliAverage p (fun x => f x ^ 2) := by
        rw [show r ^ (2 * T.card) = (r ^ 2) ^ T.card by rw [← pow_mul], ← mul_assoc, ← mul_pow]

end Operators

section CoordinateSplit

/-- The `0`-th coordinate conditional mean `f₀(x') = (1 - p) f(false, x') + p f(true, x')`. -/
@[expose] def biasedSplitZero {n : ℕ} (p : ℝ) (f : (Fin (n + 1) → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  (1 - p) * f (Fin.cons false x) + p * f (Fin.cons true x)

/-- The `0`-th coordinate biased slope `f₁(x') = √(p (1 - p)) (f(false, x') - f(true, x'))`. -/
@[expose] noncomputable def biasedSplitOne {n : ℕ} (p : ℝ) (f : (Fin (n + 1) → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  √(p * (1 - p)) * (f (Fin.cons false x) - f (Fin.cons true x))

/-- Pointwise decomposition `f(b, x') = f₀(x') + φ(b) f₁(x')`. -/
theorem biasedSplit_decomp {n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (f : (Fin (n + 1) → Bool) → ℝ) (b : Bool) (x : Fin n → Bool) :
    f (Fin.cons b x) = biasedSplitZero p f x + biasedBasis p b * biasedSplitOne p f x := by
  have hq : 0 < 1 - p := by linarith
  have hsp : 0 < √p := Real.sqrt_pos.2 hp
  have hsq : 0 < √(1 - p) := Real.sqrt_pos.2 hq
  unfold biasedSplitZero biasedSplitOne
  cases b
  · rw [biasedBasis_false hp hp1, Real.sqrt_div hp.le, Real.sqrt_mul hp.le]
    have hmul : √p / √(1 - p) * (√p * √(1 - p)) = p := by
      field_simp; exact Real.sq_sqrt hp.le
    calc f (Fin.cons false x)
        = (1 - p) * f (Fin.cons false x) + p * f (Fin.cons true x) +
          p * (f (Fin.cons false x) - f (Fin.cons true x)) := by ring
      _ = (1 - p) * f (Fin.cons false x) + p * f (Fin.cons true x) +
          √p / √(1 - p) * (√p * √(1 - p) * (f (Fin.cons false x) - f (Fin.cons true x))) := by
            rw [← mul_assoc, hmul]
  · rw [biasedBasis_true hp hp1, Real.sqrt_div hq.le, Real.sqrt_mul hp.le]
    have hmul : -(√(1 - p) / √p) * (√p * √(1 - p)) = -(1 - p) := by
      field_simp; rw [Real.sq_sqrt hq.le]
    calc f (Fin.cons true x)
        = (1 - p) * f (Fin.cons false x) + p * f (Fin.cons true x) +
          -(1 - p) * (f (Fin.cons false x) - f (Fin.cons true x)) := by ring
      _ = (1 - p) * f (Fin.cons false x) + p * f (Fin.cons true x) +
          -(√(1 - p) / √p) * (√p * √(1 - p) * (f (Fin.cons false x) - f (Fin.cons true x))) := by
            rw [← mul_assoc, hmul]

/-- Lifting a subset of `Fin n` to `Fin (n + 1)` without coordinate `0`. -/
private def liftSet {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  S.map (Fin.succEmb n)

/-- Lifting a subset of `Fin n` to `Fin (n + 1)` with coordinate `0` inserted. -/
private def consSet {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert 0 (liftSet S)

private theorem zero_notMem_liftSet {n : ℕ} (S : Finset (Fin n)) :
    (0 : Fin (n + 1)) ∉ liftSet S := by
  simp [liftSet]

private theorem mem_liftSet_succ {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    j.succ ∈ liftSet S ↔ j ∈ S := by
  simp only [liftSet, Finset.mem_map]
  exact ⟨fun ⟨a, ha, h⟩ => Fin.succ_injective _ h ▸ ha, fun hj => ⟨j, hj, rfl⟩⟩

private theorem mem_consSet_succ {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    j.succ ∈ consSet S ↔ j ∈ S := by
  simp only [consSet, Finset.mem_insert, Fin.succ_ne_zero, false_or, mem_liftSet_succ]

private noncomputable def dropZero {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  S.preimage Fin.succ (Fin.succ_injective n).injOn

private theorem mem_dropZero {n : ℕ} (S : Finset (Fin (n + 1))) (j : Fin n) :
    j ∈ dropZero S ↔ j.succ ∈ S :=
  Finset.mem_preimage

private theorem biasedChi_liftSet {n : ℕ} (p : ℝ) (S : Finset (Fin n)) (b : Bool)
    (x : Fin n → Bool) :
    biasedChi p (liftSet S) (Fin.cons b x) = biasedChi p S x := by
  simp [biasedChi, liftSet]

private theorem biasedChi_consSet {n : ℕ} (p : ℝ) (S : Finset (Fin n)) (b : Bool)
    (x : Fin n → Bool) :
    biasedChi p (consSet S) (Fin.cons b x) = biasedBasis p b * biasedChi p S x := by
  rw [consSet, biasedChi, prod_insert (zero_notMem_liftSet S), Fin.cons_zero]
  exact congrArg (biasedBasis p b * ·) (biasedChi_liftSet p S b x)

/-- Fourier coefficients of `biasedSplitZero p f` are the coefficients of `f` on subsets
avoiding coordinate `0`. -/
theorem biasedFourierCoeff_biasedSplitZero {n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (f : (Fin (n + 1) → Bool) → ℝ) (S : Finset (Fin n)) :
    biasedFourierCoeff p (biasedSplitZero p f) S =
      biasedFourierCoeff p f (S.map (Fin.succEmb n)) := by
  symm
  unfold biasedFourierCoeff
  rw [bernoulliAverage_cons]
  simp_rw [biasedSplit_decomp hp hp1 f, show S.map (Fin.succEmb n) = liftSet S from rfl,
    biasedChi_liftSet]
  simp_rw [add_mul, mul_assoc, bernoulliAverage_add, bernoulliAverage_const_mul]
  have h0 := biasedBasis_mean p
  set a0 := bernoulliAverage p (fun x => biasedSplitZero p f x * biasedChi p S x)
  set a1 := bernoulliAverage p (fun x => biasedSplitOne p f x * biasedChi p S x)
  calc (1 - p) * (a0 + biasedBasis p false * a1) + p * (a0 + biasedBasis p true * a1)
      = a0 + ((1 - p) * biasedBasis p false + p * biasedBasis p true) * a1 := by ring
    _ = a0 := by rw [h0]; ring

/-- Fourier coefficients of `biasedSplitOne p f` are the coefficients of `f` on subsets
containing coordinate `0`. -/
theorem biasedFourierCoeff_biasedSplitOne {n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (f : (Fin (n + 1) → Bool) → ℝ) (S : Finset (Fin n)) :
    biasedFourierCoeff p (biasedSplitOne p f) S =
      biasedFourierCoeff p f (insert 0 (S.map (Fin.succEmb n))) := by
  symm
  unfold biasedFourierCoeff
  rw [bernoulliAverage_cons]
  simp_rw [biasedSplit_decomp hp hp1 f, show insert 0 (S.map (Fin.succEmb n)) = consSet S from rfl,
    biasedChi_consSet]
  have hrew (b : Bool) (x : Fin n → Bool) :
      (biasedSplitZero p f x + biasedBasis p b * biasedSplitOne p f x) *
        (biasedBasis p b * biasedChi p S x) =
      biasedBasis p b * (biasedSplitZero p f x * biasedChi p S x) +
        biasedBasis p b ^ 2 * (biasedSplitOne p f x * biasedChi p S x) := by ring
  simp_rw [hrew, bernoulliAverage_add, bernoulliAverage_const_mul]
  have h0 := biasedBasis_mean p
  have h2 := biasedBasis_sq_mean hp hp1
  set a0 := bernoulliAverage p (fun x => biasedSplitZero p f x * biasedChi p S x)
  set a1 := bernoulliAverage p (fun x => biasedSplitOne p f x * biasedChi p S x)
  calc (1 - p) * (biasedBasis p false * a0 + biasedBasis p false ^ 2 * a1) +
        p * (biasedBasis p true * a0 + biasedBasis p true ^ 2 * a1)
      = ((1 - p) * biasedBasis p false + p * biasedBasis p true) * a0 +
        ((1 - p) * biasedBasis p false ^ 2 + p * biasedBasis p true ^ 2) * a1 := by ring
    _ = a1 := by rw [h0, h2]; ring

/-- Splitting a sum over `Finset (Fin (n + 1))` by membership of `0`. -/
private theorem sum_finset_fin_succ {n : ℕ} (F : Finset (Fin (n + 1)) → ℝ) :
    ∑ S : Finset (Fin (n + 1)), F S =
      ∑ S' : Finset (Fin n), F (liftSet S') + ∑ S' : Finset (Fin n), F (consSet S') := by
  rw [← Finset.sum_filter_add_sum_filter_not univ
    (fun S : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∉ S)]
  congr 1
  · refine Finset.sum_nbij dropZero (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : (0 : Fin (n + 1)) ∉ S₁ := (mem_filter.1 hS₁).2
      have h2 : (0 : Fin (n + 1)) ∉ S₂ := (mem_filter.1 hS₂).2
      ext i
      refine Fin.cases (by simp [h1, h2]) (fun j => ?_) i
      have hpre := Finset.ext_iff.1 heq j
      rwa [mem_dropZero, mem_dropZero] at hpre
    · intro S' _
      refine ⟨liftSet S', mem_filter.2 ⟨mem_univ _, zero_notMem_liftSet S'⟩, ?_⟩
      ext j; rw [mem_dropZero, mem_liftSet_succ]
    · intro S hS
      have h0 : (0 : Fin (n + 1)) ∉ S := (mem_filter.1 hS).2
      congr 1; ext i
      refine Fin.cases (by simp [h0, zero_notMem_liftSet]) (fun j => ?_) i
      rw [mem_liftSet_succ, mem_dropZero]
  · refine Finset.sum_nbij dropZero (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : (0 : Fin (n + 1)) ∈ S₁ := not_not.1 (mem_filter.1 hS₁).2
      have h2 : (0 : Fin (n + 1)) ∈ S₂ := not_not.1 (mem_filter.1 hS₂).2
      ext i
      refine Fin.cases (by simp [h1, h2]) (fun j => ?_) i
      have hpre := Finset.ext_iff.1 heq j
      rwa [mem_dropZero, mem_dropZero] at hpre
    · intro S' _
      refine ⟨consSet S', mem_filter.2 ⟨mem_univ _, not_not.2 (mem_insert_self 0 _)⟩, ?_⟩
      ext j; rw [mem_dropZero, mem_consSet_succ]
    · intro S hS
      have h0 : (0 : Fin (n + 1)) ∈ S := not_not.1 (mem_filter.1 hS).2
      congr 1; ext i
      refine Fin.cases (by simp [h0, consSet]) (fun j => ?_) i
      rw [mem_consSet_succ, mem_dropZero]

/-- Splitting `biasedNoiseOp` along coordinate `0`. -/
private theorem biasedNoiseOp_cons {n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (ρ : ℝ)
    (f : (Fin (n + 1) → Bool) → ℝ) (b : Bool) (x : Fin n → Bool) :
    biasedNoiseOp p ρ f (Fin.cons b x) =
      biasedNoiseOp p ρ (biasedSplitZero p f) x +
        ρ * biasedBasis p b * biasedNoiseOp p ρ (biasedSplitOne p f) x := by
  unfold biasedNoiseOp
  rw [sum_finset_fin_succ]
  congr 1
  · refine sum_congr rfl fun S' _ => ?_
    rw [liftSet, ← biasedFourierCoeff_biasedSplitZero hp hp1,
      show S'.map (Fin.succEmb n) = liftSet S' from rfl, biasedChi_liftSet]
    simp [liftSet]
  · rw [mul_sum]
    refine sum_congr rfl fun S' _ => ?_
    rw [consSet, liftSet, ← biasedFourierCoeff_biasedSplitOne hp hp1,
      show insert 0 (S'.map (Fin.succEmb n)) = consSet S' from rfl, biasedChi_consSet, consSet,
      card_insert_of_notMem (zero_notMem_liftSet S'), liftSet, card_map, pow_succ]
    ring

end CoordinateSplit

section BilinearTwoToFour

/-- The symmetric-difference weight `γ(ρ, t) = (3 + t⁻¹) ρ²` in the two-parameter bilinear
`2`-to-`4` kernel. -/
@[expose] noncomputable def twoParamGamma (ρ t : ℝ) : ℝ :=
  (3 + t⁻¹) * ρ ^ 2

/-- The intersection weight `β(ρ, p, t) = (1 + (1 + 2 t) λ_p²) ρ⁴` in the two-parameter bilinear
`2`-to-`4` kernel. -/
@[expose] noncomputable def twoParamBeta (p ρ t : ℝ) : ℝ :=
  (1 + (1 + 2 * t) * biasedSkew p ^ 2) * ρ ^ 4

/-- The zero-slack intersection weight `β*(ρ, p) = ρ⁴ (1 + (1 - ρ²) / (1 - 3 ρ²) · λ_p²)`. -/
@[expose] noncomputable def zeroSlackBeta (p ρ : ℝ) : ℝ :=
  ρ ^ 4 * (1 + (1 - ρ ^ 2) / (1 - 3 * ρ ^ 2) * biasedSkew p ^ 2)

/-- The optimal nonnegative constant
`β_*(p, ρ) = max(0, ρ⁴ (1 - ρ²) / (1 - 3 ρ²) · (1 - 2 p)² - (1 - ρ⁴) p (1 - p))`. -/
@[expose] noncomputable def optBilinearBeta (p ρ : ℝ) : ℝ :=
  max 0 (ρ ^ 4 * (1 - ρ ^ 2) / (1 - 3 * ρ ^ 2) * (1 - 2 * p) ^ 2 - (1 - ρ ^ 4) * (p * (1 - p)))

/-- The tensor-product extremizer `F_n(x) = ∏_i (1 + c_* φ_i(x))` with
`c_* = (1 - 3 ρ²) / (λ_p ρ³)` attaining exact equality in the zero-slack bilinear inequality. -/
@[expose] noncomputable def biasedExtremizer {ι : Type*} [Fintype ι] (p ρ : ℝ)
    (x : ι → Bool) : ℝ :=
  ∏ i : ι, (1 + (1 - 3 * ρ ^ 2) / (biasedSkew p * ρ ^ 3) * biasedBasis p (x i))

/-- Exact one-coordinate expansion of `𝔼_φ[(A + φ B)² (C + φ D)²]`. -/
private theorem one_coord_fourth_expect {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (A B C D : ℝ) :
    (1 - p) * ((A + biasedBasis p false * B) ^ 2 * (C + biasedBasis p false * D) ^ 2) +
      p * ((A + biasedBasis p true * B) ^ 2 * (C + biasedBasis p true * D) ^ 2) =
      A ^ 2 * C ^ 2 + A ^ 2 * D ^ 2 + B ^ 2 * C ^ 2 + 4 * A * B * C * D +
        2 * biasedSkew p * (A * B * D ^ 2 + B ^ 2 * C * D) +
        (1 + biasedSkew p ^ 2) * B ^ 2 * D ^ 2 := by
  have h1 := biasedBasis_mean p
  have h2 := biasedBasis_sq_mean hp hp1
  have h3 := biasedBasis_cube_mean hp hp1
  have h4 := biasedBasis_pow_four_mean hp hp1
  have hexp (b : Bool) :
      (A + biasedBasis p b * B) ^ 2 * (C + biasedBasis p b * D) ^ 2 =
        A ^ 2 * C ^ 2 +
        biasedBasis p b * (2 * A ^ 2 * C * D + 2 * A * B * C ^ 2) +
        biasedBasis p b ^ 2 * (A ^ 2 * D ^ 2 + 4 * A * B * C * D + B ^ 2 * C ^ 2) +
        biasedBasis p b ^ 3 * (2 * A * B * D ^ 2 + 2 * B ^ 2 * C * D) +
        biasedBasis p b ^ 4 * (B ^ 2 * D ^ 2) := by ring
  rw [hexp false, hexp true]
  calc (1 - p) * _ + p * _
      = A ^ 2 * C ^ 2 +
        ((1 - p) * biasedBasis p false + p * biasedBasis p true) *
          (2 * A ^ 2 * C * D + 2 * A * B * C ^ 2) +
        ((1 - p) * biasedBasis p false ^ 2 + p * biasedBasis p true ^ 2) *
          (A ^ 2 * D ^ 2 + 4 * A * B * C * D + B ^ 2 * C ^ 2) +
        ((1 - p) * biasedBasis p false ^ 3 + p * biasedBasis p true ^ 3) *
          (2 * A * B * D ^ 2 + 2 * B ^ 2 * C * D) +
        ((1 - p) * biasedBasis p false ^ 4 + p * biasedBasis p true ^ 4) *
          (B ^ 2 * D ^ 2) := by ring
    _ = _ := by rw [h1, h2, h3, h4]; ring

/-- Elementary three-square bound for a single coordinate in the two-parameter `2`-to-`4` kernel. -/
private theorem one_coord_two_param_bound {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {t : ℝ} (ht : 0 < t)
    (A B C D : ℝ) :
    (1 - p) * ((A + biasedBasis p false * B) ^ 2 * (C + biasedBasis p false * D) ^ 2) +
      p * ((A + biasedBasis p true * B) ^ 2 * (C + biasedBasis p true * D) ^ 2) ≤
      A ^ 2 * C ^ 2 + (3 + t⁻¹) * (A ^ 2 * D ^ 2 + B ^ 2 * C ^ 2) +
        (1 + (1 + 2 * t) * biasedSkew p ^ 2) * B ^ 2 * D ^ 2 := by
  rw [one_coord_fourth_expect hp hp1]
  set lam := biasedSkew p
  have hsq1 : 0 ≤ 2 * (A * D - B * C) ^ 2 := by positivity
  have hsq2 : 0 ≤ t⁻¹ * (A * D - t * lam * B * D) ^ 2 := by positivity
  have hsq3 : 0 ≤ t⁻¹ * (B * C - t * lam * B * D) ^ 2 := by positivity
  have hdiff :
      (A ^ 2 * C ^ 2 + (3 + t⁻¹) * (A ^ 2 * D ^ 2 + B ^ 2 * C ^ 2) +
          (1 + (1 + 2 * t) * lam ^ 2) * B ^ 2 * D ^ 2) -
        (A ^ 2 * C ^ 2 + A ^ 2 * D ^ 2 + B ^ 2 * C ^ 2 + 4 * A * B * C * D +
          2 * lam * (A * B * D ^ 2 + B ^ 2 * C * D) + (1 + lam ^ 2) * B ^ 2 * D ^ 2) =
      2 * (A * D - B * C) ^ 2 + t⁻¹ * (A * D - t * lam * B * D) ^ 2 +
        t⁻¹ * (B * C - t * lam * B * D) ^ 2 := by
    field_simp [ht.ne']
    ring
  linarith

private theorem finset_map_symmDiff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (U V : Finset α) :
    symmDiff (U.map e) (V.map e) = (symmDiff U V).map e := by
  ext b
  simp only [Finset.mem_symmDiff, Finset.mem_map]
  constructor
  · rintro (⟨⟨a, ha, rfl⟩, hnot⟩ | ⟨⟨a, ha, rfl⟩, hnot⟩)
    · exact ⟨a, Or.inl ⟨ha, fun hv => hnot ⟨a, hv, rfl⟩⟩, rfl⟩
    · exact ⟨a, Or.inr ⟨ha, fun hu => hnot ⟨a, hu, rfl⟩⟩, rfl⟩
  · rintro ⟨a, (⟨ha, hnot⟩ | ⟨ha, hnot⟩), rfl⟩
    · exact Or.inl ⟨⟨a, ha, rfl⟩, fun ⟨a', ha', heq⟩ => hnot (e.injective heq ▸ ha')⟩
    · exact Or.inr ⟨⟨a, ha, rfl⟩, fun ⟨a', ha', heq⟩ => hnot (e.injective heq ▸ ha')⟩

private theorem card_lift_lift {n : ℕ} (U' V' : Finset (Fin n)) :
    (liftSet U' ∩ liftSet V').card = (U' ∩ V').card ∧
    (symmDiff (liftSet U') (liftSet V')).card = (symmDiff U' V').card := by
  rw [liftSet, liftSet, ← Finset.map_inter, finset_map_symmDiff, card_map, card_map]
  exact ⟨rfl, rfl⟩

private theorem card_lift_cons {n : ℕ} (U' V' : Finset (Fin n)) :
    (liftSet U' ∩ consSet V').card = (U' ∩ V').card ∧
    (symmDiff (liftSet U') (consSet V')).card = (symmDiff U' V').card + 1 := by
  have h0U := zero_notMem_liftSet U'
  have h0V := zero_notMem_liftSet V'
  have hint : liftSet U' ∩ consSet V' = liftSet U' ∩ liftSet V' := by
    ext i; simp only [consSet, mem_inter, mem_insert]
    exact ⟨fun ⟨hu, hv⟩ => ⟨hu, hv.resolve_left (fun h => h0U (h ▸ hu))⟩,
      fun ⟨hu, hv⟩ => ⟨hu, Or.inr hv⟩⟩
  have hsd : symmDiff (liftSet U') (consSet V') =
      insert 0 (symmDiff (liftSet U') (liftSet V')) := by
    ext i; simp only [consSet, Finset.mem_symmDiff, mem_insert]
    by_cases hi : i = 0
    · subst hi; simp [h0U, h0V]
    · simp [hi]
  have h0sd : (0 : Fin (n + 1)) ∉ symmDiff (liftSet U') (liftSet V') := by
    simp [Finset.mem_symmDiff, h0U, h0V]
  rw [hint, hsd, card_insert_of_notMem h0sd, (card_lift_lift U' V').1, (card_lift_lift U' V').2]
  exact ⟨rfl, rfl⟩

private theorem card_cons_cons {n : ℕ} (U' V' : Finset (Fin n)) :
    (consSet U' ∩ consSet V').card = (U' ∩ V').card + 1 ∧
    (symmDiff (consSet U') (consSet V')).card = (symmDiff U' V').card := by
  have h0U := zero_notMem_liftSet U'
  have h0V := zero_notMem_liftSet V'
  have hint : consSet U' ∩ consSet V' = insert 0 (liftSet U' ∩ liftSet V') := by
    ext i; simp only [consSet, mem_inter, mem_insert]; tauto
  have hsd : symmDiff (consSet U') (consSet V') = symmDiff (liftSet U') (liftSet V') := by
    ext i; simp only [consSet, Finset.mem_symmDiff, mem_insert]
    by_cases hi : i = 0
    · subst hi; simp [h0U, h0V]
    · simp [hi]
  have h0i : (0 : Fin (n + 1)) ∉ liftSet U' ∩ liftSet V' := fun h => h0U (mem_inter.1 h).1
  rw [hint, card_insert_of_notMem h0i, hsd, (card_lift_lift U' V').1, (card_lift_lift U' V').2]
  exact ⟨rfl, rfl⟩

/-- One-coordinate step for the two-parameter bilinear `2`-to-`4` kernel on `Fin (n + 1)`. -/
private theorem two_param_bilinear_step {n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {ρ t : ℝ} (ht : 0 < t) (g h : (Fin (n + 1) → Bool) → ℝ) :
    bernoulliAverage p (fun x => biasedNoiseOp p ρ g x ^ 2 * biasedNoiseOp p ρ h x ^ 2) ≤
      bernoulliAverage p (fun x => biasedNoiseOp p ρ (biasedSplitZero p g) x ^ 2 *
        biasedNoiseOp p ρ (biasedSplitZero p h) x ^ 2) +
      twoParamGamma ρ t * bernoulliAverage p (fun x =>
        biasedNoiseOp p ρ (biasedSplitZero p g) x ^ 2 *
        biasedNoiseOp p ρ (biasedSplitOne p h) x ^ 2) +
      twoParamGamma ρ t * bernoulliAverage p (fun x =>
        biasedNoiseOp p ρ (biasedSplitOne p g) x ^ 2 *
        biasedNoiseOp p ρ (biasedSplitZero p h) x ^ 2) +
      twoParamBeta p ρ t * bernoulliAverage p (fun x =>
        biasedNoiseOp p ρ (biasedSplitOne p g) x ^ 2 *
        biasedNoiseOp p ρ (biasedSplitOne p h) x ^ 2) := by
  rw [bernoulliAverage_cons]
  simp_rw [biasedNoiseOp_cons hp hp1]
  rw [← bernoulliAverage_const_mul, ← bernoulliAverage_const_mul, ← bernoulliAverage_add]
  rw [← bernoulliAverage_const_mul, ← bernoulliAverage_const_mul, ← bernoulliAverage_const_mul,
    ← bernoulliAverage_add, ← bernoulliAverage_add, ← bernoulliAverage_add]
  refine bernoulliAverage_mono hp.le hp1.le fun x => ?_
  set g0 := biasedNoiseOp p ρ (biasedSplitZero p g) x
  set g1 := biasedNoiseOp p ρ (biasedSplitOne p g) x
  set h0 := biasedNoiseOp p ρ (biasedSplitZero p h) x
  set h1 := biasedNoiseOp p ρ (biasedSplitOne p h) x
  have h1d := one_coord_two_param_bound hp hp1 ht g0 (ρ * g1) h0 (ρ * h1)
  have hlhs :
      (1 - p) * ((g0 + ρ * biasedBasis p false * g1) ^ 2 *
        (h0 + ρ * biasedBasis p false * h1) ^ 2) +
      p * ((g0 + ρ * biasedBasis p true * g1) ^ 2 *
        (h0 + ρ * biasedBasis p true * h1) ^ 2) =
      (1 - p) * ((g0 + biasedBasis p false * (ρ * g1)) ^ 2 *
        (h0 + biasedBasis p false * (ρ * h1)) ^ 2) +
      p * ((g0 + biasedBasis p true * (ρ * g1)) ^ 2 *
        (h0 + biasedBasis p true * (ρ * h1)) ^ 2) := by ring
  rw [hlhs]
  refine h1d.trans (le_of_eq ?_)
  simp only [twoParamGamma, twoParamBeta]
  ring

/-- Splits the bilinear kernel sum on `Fin (n + 1)` into four sub-sums on `Fin n`. -/
private theorem two_param_bilinear_sum_split {n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (β γ : ℝ) (g h : (Fin (n + 1) → Bool) → ℝ) :
    ∑ U : Finset (Fin (n + 1)), ∑ V : Finset (Fin (n + 1)),
        β ^ (U ∩ V).card * γ ^ (symmDiff U V).card *
          biasedFourierCoeff p g U ^ 2 * biasedFourierCoeff p h V ^ 2 =
      (∑ U', ∑ V', β ^ #(U' ∩ V') * γ ^ #(symmDiff U' V') *
          biasedFourierCoeff p (biasedSplitZero p g) U' ^ 2 *
          biasedFourierCoeff p (biasedSplitZero p h) V' ^ 2) +
      γ * (∑ U', ∑ V', β ^ #(U' ∩ V') * γ ^ #(symmDiff U' V') *
          biasedFourierCoeff p (biasedSplitZero p g) U' ^ 2 *
          biasedFourierCoeff p (biasedSplitOne p h) V' ^ 2) +
      γ * (∑ U', ∑ V', β ^ #(U' ∩ V') * γ ^ #(symmDiff U' V') *
          biasedFourierCoeff p (biasedSplitOne p g) U' ^ 2 *
          biasedFourierCoeff p (biasedSplitZero p h) V' ^ 2) +
      β * (∑ U', ∑ V', β ^ #(U' ∩ V') * γ ^ #(symmDiff U' V') *
          biasedFourierCoeff p (biasedSplitOne p g) U' ^ 2 *
          biasedFourierCoeff p (biasedSplitOne p h) V' ^ 2) := by
  rw [sum_finset_fin_succ]
  simp_rw [sum_finset_fin_succ]
  rw [sum_add_distrib, sum_add_distrib]
  simp only [mul_sum]
  have h0g (U' : Finset (Fin n)) := biasedFourierCoeff_biasedSplitZero hp hp1 g U'
  have h0h (V' : Finset (Fin n)) := biasedFourierCoeff_biasedSplitZero hp hp1 h V'
  have h1g (U' : Finset (Fin n)) := biasedFourierCoeff_biasedSplitOne hp hp1 g U'
  have h1h (V' : Finset (Fin n)) := biasedFourierCoeff_biasedSplitOne hp hp1 h V'
  have h1 : (∑ U', ∑ V', β ^ #(liftSet U' ∩ liftSet V') *
      γ ^ #(symmDiff (liftSet U') (liftSet V')) *
      biasedFourierCoeff p g (liftSet U') ^ 2 * biasedFourierCoeff p h (liftSet V') ^ 2) =
      ∑ U', ∑ V', β ^ #(U' ∩ V') * γ ^ #(symmDiff U' V') *
      biasedFourierCoeff p (biasedSplitZero p g) U' ^ 2 *
      biasedFourierCoeff p (biasedSplitZero p h) V' ^ 2 :=
    sum_congr rfl fun U' _ => sum_congr rfl fun V' _ => by
      rw [(card_lift_lift U' V').1, (card_lift_lift U' V').2, liftSet, liftSet, ← h0g, ← h0h]
  have h2 : (∑ U', ∑ V', β ^ #(liftSet U' ∩ consSet V') *
      γ ^ #(symmDiff (liftSet U') (consSet V')) *
      biasedFourierCoeff p g (liftSet U') ^ 2 * biasedFourierCoeff p h (consSet V') ^ 2) =
      ∑ U', ∑ V', γ * (β ^ #(U' ∩ V') * γ ^ #(symmDiff U' V') *
      biasedFourierCoeff p (biasedSplitZero p g) U' ^ 2 *
      biasedFourierCoeff p (biasedSplitOne p h) V' ^ 2) :=
    sum_congr rfl fun U' _ => sum_congr rfl fun V' _ => by
      rw [(card_lift_cons U' V').1, (card_lift_cons U' V').2, pow_succ, consSet, liftSet, liftSet,
        ← h0g, ← h1h]; ring
  have h3 : (∑ U', ∑ V', β ^ #(consSet U' ∩ liftSet V') *
      γ ^ #(symmDiff (consSet U') (liftSet V')) *
      biasedFourierCoeff p g (consSet U') ^ 2 * biasedFourierCoeff p h (liftSet V') ^ 2) =
      ∑ U', ∑ V', γ * (β ^ #(U' ∩ V') * γ ^ #(symmDiff U' V') *
      biasedFourierCoeff p (biasedSplitOne p g) U' ^ 2 *
      biasedFourierCoeff p (biasedSplitZero p h) V' ^ 2) :=
    sum_congr rfl fun U' _ => sum_congr rfl fun V' _ => by
      rw [inter_comm, symmDiff_comm, (card_lift_cons V' U').1, (card_lift_cons V' U').2,
        inter_comm, symmDiff_comm, pow_succ, consSet, liftSet, liftSet, ← h1g, ← h0h]; ring
  have h4 : (∑ U', ∑ V', β ^ #(consSet U' ∩ consSet V') *
      γ ^ #(symmDiff (consSet U') (consSet V')) *
      biasedFourierCoeff p g (consSet U') ^ 2 * biasedFourierCoeff p h (consSet V') ^ 2) =
      ∑ U', ∑ V', β * (β ^ #(U' ∩ V') * γ ^ #(symmDiff U' V') *
      biasedFourierCoeff p (biasedSplitOne p g) U' ^ 2 *
      biasedFourierCoeff p (biasedSplitOne p h) V' ^ 2) :=
    sum_congr rfl fun U' _ => sum_congr rfl fun V' _ => by
      rw [(card_cons_cons U' V').1, (card_cons_cons U' V').2, pow_succ, consSet, consSet,
        liftSet, liftSet, ← h1g, ← h1h]; ring
  rw [h1, h2, h3, h4]
  ring

/-- Induction on `Fin n` for the two-parameter bilinear `2`-to-`4` kernel inequality. -/
private theorem two_param_bilinear_fin {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {ρ t : ℝ} (ht : 0 < t) :
    ∀ (n : ℕ) (g h : (Fin n → Bool) → ℝ),
      bernoulliAverage p (fun x => biasedNoiseOp p ρ g x ^ 2 * biasedNoiseOp p ρ h x ^ 2) ≤
        ∑ U : Finset (Fin n), ∑ V : Finset (Fin n),
          twoParamBeta p ρ t ^ (U ∩ V).card * twoParamGamma ρ t ^ (symmDiff U V).card *
            biasedFourierCoeff p g U ^ 2 * biasedFourierCoeff p h V ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro g h
    have huniv : (univ : Finset (Finset (Fin 0))) = {∅} := by decide
    have hfun : (univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp only [mem_univ, mem_singleton, true_iff]; exact Subsingleton.elim x Fin.elim0
    rw [huniv, sum_singleton, sum_singleton]
    simp only [inter_self, symmDiff_self, Finset.bot_eq_empty, card_empty, pow_zero, one_mul,
      biasedFourierCoeff_empty, bernoulliAverage, hfun, sum_singleton, bernoulliWeight,
      Finset.univ_eq_empty, prod_empty, biasedNoiseOp, huniv, biasedChi_empty, mul_one]
    exact le_rfl
  | succ n ih =>
    intro g h
    set γ := twoParamGamma ρ t
    set β := twoParamBeta p ρ t
    have hγ : 0 ≤ γ := by unfold γ twoParamGamma; positivity
    have hβ : 0 ≤ β := by unfold β twoParamBeta; positivity
    have hcomb := (two_param_bilinear_step hp hp1 ht g h).trans (add_le_add
      (add_le_add (add_le_add (ih (biasedSplitZero p g) (biasedSplitZero p h))
        (mul_le_mul_of_nonneg_left (ih (biasedSplitZero p g) (biasedSplitOne p h)) hγ))
        (mul_le_mul_of_nonneg_left (ih (biasedSplitOne p g) (biasedSplitZero p h)) hγ))
      (mul_le_mul_of_nonneg_left (ih (biasedSplitOne p g) (biasedSplitOne p h)) hβ))
    exact hcomb.trans (le_of_eq (two_param_bilinear_sum_split hp hp1 β γ g h).symm)

/-- Coordinate reindexing identity for biased characters. -/
private theorem biasedChi_reindex {ι κ : Type*}
    (e : ι ≃ κ) (p : ℝ) (S : Finset κ) (x : ι → Bool) :
    biasedChi p (S.map e.symm.toEmbedding) x = biasedChi p S (fun j => x (e.symm j)) := by
  simp [biasedChi]

/-- Coordinate reindexing identity for biased Fourier coefficients. -/
theorem biasedFourierCoeff_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (p : ℝ) (f : (κ → Bool) → ℝ) (S : Finset κ) :
    biasedFourierCoeff p (fun x : ι → Bool => f (fun j => x (e.symm j)))
      (S.map e.symm.toEmbedding) = biasedFourierCoeff p f S := by
  unfold biasedFourierCoeff
  simp_rw [biasedChi_reindex]
  exact bernoulliAverage_reindex e p (fun y => f y * biasedChi p S y)

/-- Coordinate reindexing identity for the `p`-biased noise operator. -/
private theorem biasedNoiseOp_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (p ρ : ℝ) (f : (κ → Bool) → ℝ)
    (x : ι → Bool) :
    biasedNoiseOp p ρ (fun y : ι → Bool => f (fun j => y (e.symm j))) x =
      biasedNoiseOp p ρ f (fun j => x (e.symm j)) := by
  unfold biasedNoiseOp
  refine Finset.sum_nbij (fun U => U.map e.toEmbedding) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro U₁ _ U₂ _ heq
    ext i
    have := Finset.ext_iff.1 heq (e i)
    simpa using this
  · intro S _
    refine ⟨S.map e.symm.toEmbedding, mem_univ _, ?_⟩
    ext j; simp
  · intro U _
    have hU : (U.map e.toEmbedding).map e.symm.toEmbedding = U := by ext i; simp
    have hfc := biasedFourierCoeff_reindex e p f (U.map e.toEmbedding)
    have hchi := biasedChi_reindex e p (U.map e.toEmbedding) x
    rw [hU] at hfc hchi
    rw [hfc, hchi, card_map]

/-- **Two-parameter bilinear `2`-to-`4` `p`-biased kernel inequality**: for every `0 < p < 1`,
`ρ : ℝ`, `t > 0`, and `g, h : (ι → Bool) → ℝ`,
`𝔼_p[(T_ρ g)² (T_ρ h)²] ≤ ∑_{U, V} β(ρ, p, t)^|U ∩ V| γ(ρ, t)^|U Δ V| ĝ_p(U)² ĥ_p(V)²`. -/
theorem two_param_bilinear_two_to_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {ρ t : ℝ} (ht : 0 < t) (g h : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => biasedNoiseOp p ρ g x ^ 2 * biasedNoiseOp p ρ h x ^ 2) ≤
      ∑ U : Finset ι, ∑ V : Finset ι,
        twoParamBeta p ρ t ^ (U ∩ V).card * twoParamGamma ρ t ^ (symmDiff U V).card *
          biasedFourierCoeff p g U ^ 2 * biasedFourierCoeff p h V ^ 2 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let g' : (Fin (Fintype.card ι) → Bool) → ℝ := fun x => g (fun j => x (e.symm j))
  let h' : (Fin (Fintype.card ι) → Bool) → ℝ := fun x => h (fun j => x (e.symm j))
  have hlhs : bernoulliAverage p (fun x => biasedNoiseOp p ρ g x ^ 2 * biasedNoiseOp p ρ h x ^ 2) =
      bernoulliAverage p (fun x => biasedNoiseOp p ρ g' x ^ 2 * biasedNoiseOp p ρ h' x ^ 2) := by
    rw [← bernoulliAverage_reindex e p]
    congr 1; funext x
    rw [biasedNoiseOp_reindex e, biasedNoiseOp_reindex e]
  rw [hlhs]
  refine (two_param_bilinear_fin hp hp1 ht (Fintype.card ι) g' h').trans (le_of_eq ?_)
  refine Finset.sum_nbij (fun U => U.map e.toEmbedding) (fun _ _ => mem_univ _)
    (fun U₁ _ U₂ _ heq => by ext i; simpa using Finset.ext_iff.1 heq (e i))
    (fun S _ => ⟨S.map e.symm.toEmbedding, mem_univ _, by ext j; simp⟩) (fun U _ => ?_)
  refine Finset.sum_nbij (fun V => V.map e.toEmbedding) (fun _ _ => mem_univ _)
    (fun V₁ _ V₂ _ heq => by ext i; simpa using Finset.ext_iff.1 heq (e i))
    (fun T _ => ⟨T.map e.symm.toEmbedding, mem_univ _, by ext j; simp⟩) (fun V _ => ?_)
  have hU : (U.map e.toEmbedding).map e.symm.toEmbedding = U := by ext i; simp
  have hV : (V.map e.toEmbedding).map e.symm.toEmbedding = V := by ext i; simp
  have hfg := biasedFourierCoeff_reindex e p g (U.map e.toEmbedding)
  have hfh := biasedFourierCoeff_reindex e p h (V.map e.toEmbedding)
  rw [hU] at hfg; rw [hV] at hfh
  rw [← Finset.map_inter, finset_map_symmDiff, card_map, card_map, hfg, hfh]

/-- **Zero-slack bilinear `2`-to-`4` `p`-biased inequality**: for `0 < p < 1` and
`0 < ρ` with `3 ρ² < 1`,
`𝔼_p[(T_ρ g)² (T_ρ h)²] ≤ ∑_{U, V} β*(ρ, p)^|U ∩ V| ĝ_p(U)² ĥ_p(V)²`. -/
theorem zero_slack_bilinear_two_to_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ0 : 0 < ρ) (hρ : 3 * ρ ^ 2 < 1)
    (g h : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => biasedNoiseOp p ρ g x ^ 2 * biasedNoiseOp p ρ h x ^ 2) ≤
      ∑ U : Finset ι, ∑ V : Finset ι,
        zeroSlackBeta p ρ ^ (U ∩ V).card *
          biasedFourierCoeff p g U ^ 2 * biasedFourierCoeff p h V ^ 2 := by
  have h13 : 0 < 1 - 3 * ρ ^ 2 := by linarith
  have ht : 0 < ρ ^ 2 / (1 - 3 * ρ ^ 2) := div_pos (sq_pos_of_pos hρ0) h13
  have hγ : twoParamGamma ρ (ρ ^ 2 / (1 - 3 * ρ ^ 2)) = 1 := by
    rw [twoParamGamma, inv_div]
    have hρ2 : ρ ^ 2 ≠ 0 := (sq_pos_of_pos hρ0).ne'
    field_simp [hρ2, h13.ne']
    ring
  have hβ : twoParamBeta p ρ (ρ ^ 2 / (1 - 3 * ρ ^ 2)) = zeroSlackBeta p ρ := by
    have hfrac : 1 + 2 * (ρ ^ 2 / (1 - 3 * ρ ^ 2)) = (1 - ρ ^ 2) / (1 - 3 * ρ ^ 2) := by
      rw [eq_div_iff h13.ne', add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h13.ne']; ring
    rw [twoParamBeta, zeroSlackBeta, hfrac]; ring
  have hmain := two_param_bilinear_two_to_four hp hp1 (ρ := ρ) ht g h
  rw [hγ, hβ] at hmain
  simpa only [one_pow, mul_one] using hmain

/-- Bilinear binomial swap
`∑_{U, V} (1 + δ)^|U ∩ V| u_U v_V = ∑_S δ^|S| (∑_{U ⊇ S} u_U)(∑_{V ⊇ S} v_V)`. -/
private theorem sum_one_add_pow_inter_swap_bilinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : ℝ) (u v : Finset ι → ℝ) :
    ∑ U : Finset ι, ∑ V : Finset ι, (1 + δ) ^ (U ∩ V).card * u U * v V =
      ∑ S : Finset ι, δ ^ S.card * (∑ U with S ⊆ U, u U) * (∑ V with S ⊆ V, v V) := by
  have hpow (A : Finset ι) : (1 + δ) ^ A.card = ∑ S ∈ A.powerset, δ ^ S.card := by
    have h1 : (1 + δ) ^ A.card = ∏ _i ∈ A, (δ + 1) := by rw [add_comm, Finset.prod_const]
    rw [h1, Finset.prod_add]
    exact sum_congr rfl fun S _ => by simp only [prod_const, one_pow, mul_one]
  calc ∑ U : Finset ι, ∑ V : Finset ι, (1 + δ) ^ (U ∩ V).card * u U * v V
      = ∑ U : Finset ι, ∑ V : Finset ι, ∑ S : Finset ι,
          if S ⊆ U ∩ V then δ ^ S.card * u U * v V else 0 := by
        refine sum_congr rfl fun U _ => sum_congr rfl fun V _ => ?_
        rw [hpow, sum_mul, sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        exact sum_congr (by ext S; simp) (fun S _ => rfl)
    _ = ∑ S : Finset ι, δ ^ S.card * (∑ U with S ⊆ U, u U) * (∑ V with S ⊆ V, v V) := by
        rw [sum_comm]
        conv_lhs => arg 2; ext V; rw [sum_comm]
        rw [sum_comm]
        refine sum_congr rfl fun S _ => ?_
        have hstep : ∑ V : Finset ι, ∑ U : Finset ι,
              (if S ⊆ U ∩ V then δ ^ S.card * u U * v V else 0) =
            ∑ V : Finset ι, if S ⊆ V then ∑ U : Finset ι,
              if S ⊆ U then δ ^ S.card * u U * v V else 0 else 0 := by
          refine sum_congr rfl fun V _ => ?_
          by_cases hSV : S ⊆ V
          · simp only [hSV, ↓reduceIte]
            exact sum_congr rfl fun U _ => by simp [Finset.subset_inter_iff, hSV]
          · simp only [hSV, ↓reduceIte]
            exact sum_eq_zero fun U _ => by
              have : ¬ S ⊆ U ∩ V := fun h => hSV (h.trans Finset.inter_subset_right)
              simp only [this, ↓reduceIte]
        rw [hstep, Finset.sum_ite, Finset.sum_const_zero, add_zero, mul_sum]
        refine sum_congr rfl fun V _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, mul_sum, sum_mul]

/-- Exact rewriting of the zero-slack bilinear kernel in terms of iterated coordinate
differences. -/
theorem zero_slack_bilinear_eq_iteratedDiff_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (β : ℝ) (g h : (ι → Bool) → ℝ) :
    ∑ U : Finset ι, ∑ V : Finset ι,
        β ^ (U ∩ V).card * biasedFourierCoeff p g U ^ 2 * biasedFourierCoeff p h V ^ 2 =
      ∑ S : Finset ι, (β - 1) ^ S.card *
        ((p * (1 - p)) ^ S.card * bernoulliAverage p (fun x => iteratedDiff S g x ^ 2)) *
        ((p * (1 - p)) ^ S.card * bernoulliAverage p (fun x => iteratedDiff S h x ^ 2)) := by
  have hswap := sum_one_add_pow_inter_swap_bilinear (β - 1)
    (fun U => biasedFourierCoeff p g U ^ 2) (fun V => biasedFourierCoeff p h V ^ 2)
  rw [add_sub_cancel] at hswap
  rw [hswap]
  refine sum_congr rfl fun S _ => ?_
  rw [pq_pow_mul_bernoulliAverage_iteratedDiff_sq hp hp1,
    pq_pow_mul_bernoulliAverage_iteratedDiff_sq hp hp1]

/-- Expansion of a product function `∏_i (1 + c φ_i)` in the `p`-biased Fourier basis. -/
private theorem prod_one_add_mul_biasedBasis {ι : Type*} [Fintype ι]
    (p c : ℝ) (x : ι → Bool) :
    (∏ i : ι, (1 + c * biasedBasis p (x i))) = ∑ S : Finset ι, c ^ S.card * biasedChi p S x := by
  rw [Finset.prod_one_add, Finset.powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  rw [biasedChi, Finset.prod_mul_distrib, Finset.prod_const]

/-- Fourier coefficients of the product function `∏_i (1 + c φ_i)`. -/
private theorem biasedFourierCoeff_prod_one_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (c : ℝ) (S : Finset ι) :
    biasedFourierCoeff p (fun x : ι → Bool => ∏ i : ι, (1 + c * biasedBasis p (x i))) S =
      c ^ S.card := by
  unfold biasedFourierCoeff
  simp_rw [prod_one_add_mul_biasedBasis, sum_mul, mul_assoc]
  rw [bernoulliAverage_sum]
  simp_rw [bernoulliAverage_const_mul, bernoulliAverage_biasedChi_mul_biasedChi hp hp1]
  rw [sum_eq_single S]
  · simp only [↓reduceIte, mul_one]
  · intro T _ hTS; simp only [hTS, ↓reduceIte, mul_zero]
  · intro h; exact absurd (mem_univ S) h

/-- Noise operator applied to the product function `∏_i (1 + c φ_i)`. -/
private theorem biasedNoiseOp_prod_one_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (ρ c : ℝ) (x : ι → Bool) :
    biasedNoiseOp p ρ (fun y : ι → Bool => ∏ i : ι, (1 + c * biasedBasis p (y i))) x =
      ∏ i : ι, (1 + (ρ * c) * biasedBasis p (x i)) := by
  rw [biasedNoiseOp, prod_one_add_mul_biasedBasis]
  refine sum_congr rfl fun S _ => ?_
  rw [biasedFourierCoeff_prod_one_add hp hp1, mul_pow]

/-- Exact factorization of `∑_{U, V ⊆ A} β^|U ∩ V| c^(2|U| + 2|V|)` over a finite set `A`. -/
private theorem sum_powerset_beta_inter {ι : Type*} [DecidableEq ι] (β c : ℝ) (A : Finset ι) :
    ∑ U ∈ A.powerset, ∑ V ∈ A.powerset, β ^ (U ∩ V).card * (c ^ U.card) ^ 2 * (c ^ V.card) ^ 2 =
      (1 + 2 * c ^ 2 + β * c ^ 4) ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have hdisj : Disjoint A.powerset (A.powerset.image (insert a)) := by
      rw [disjoint_left]
      intro U hU hU'
      rcases mem_image.1 hU' with ⟨T, _, rfl⟩
      exact ha (mem_powerset.1 hU (mem_insert_self a T))
    have hinj : Set.InjOn (insert a) (A.powerset : Set (Finset ι)) := by
      intro U hU V hV heq
      have h1 : a ∉ U := fun h => ha (mem_powerset.1 hU h)
      have h2 : a ∉ V := fun h => ha (mem_powerset.1 hV h)
      have := congrArg (fun S => S.erase a) heq
      simpa [erase_insert h1, erase_insert h2] using this
    rw [Finset.powerset_insert, sum_union hdisj, sum_image hinj]
    simp_rw [sum_union hdisj, sum_image hinj, sum_add_distrib]
    have hinter (U V : Finset ι) (hU : a ∉ U) : U ∩ insert a V = U ∩ V := by
      ext i; simp only [mem_inter, mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.resolve_left (fun h => hU (h ▸ h1))⟩,
        fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
    have h1 : (∑ U ∈ A.powerset, ∑ V ∈ A.powerset,
        β ^ (U ∩ insert a V).card * (c ^ U.card) ^ 2 * (c ^ (insert a V).card) ^ 2) =
        c ^ 2 * (1 + 2 * c ^ 2 + β * c ^ 4) ^ A.card := by
      rw [← ih, mul_sum]
      refine sum_congr rfl fun U hU => ?_
      rw [mul_sum]
      refine sum_congr rfl fun V hV => ?_
      rw [hinter U V (fun h => ha (mem_powerset.1 hU h)),
        card_insert_of_notMem (fun h => ha (mem_powerset.1 hV h)), pow_succ]; ring
    have h2 : (∑ U ∈ A.powerset, ∑ V ∈ A.powerset,
        β ^ (insert a U ∩ V).card * (c ^ (insert a U).card) ^ 2 * (c ^ V.card) ^ 2) =
        c ^ 2 * (1 + 2 * c ^ 2 + β * c ^ 4) ^ A.card := by
      rw [sum_comm]
      refine (sum_congr rfl fun V _ => sum_congr rfl fun U _ => ?_).trans h1
      rw [inter_comm]; ring
    have h3 : (∑ U ∈ A.powerset, ∑ V ∈ A.powerset,
        β ^ (insert a U ∩ insert a V).card * (c ^ (insert a U).card) ^ 2 *
          (c ^ (insert a V).card) ^ 2) =
        β * c ^ 4 * (1 + 2 * c ^ 2 + β * c ^ 4) ^ A.card := by
      rw [← ih, mul_sum]
      refine sum_congr rfl fun U hU => ?_
      rw [mul_sum]
      refine sum_congr rfl fun V hV => ?_
      have haU : a ∉ U := fun h => ha (mem_powerset.1 hU h)
      have haV : a ∉ V := fun h => ha (mem_powerset.1 hV h)
      have haUV : a ∉ U ∩ V := fun h => haU (mem_inter.1 h).1
      have hins : insert a U ∩ insert a V = insert a (U ∩ V) := by
        ext i; simp only [mem_inter, mem_insert]; tauto
      rw [hins, card_insert_of_notMem haUV, card_insert_of_notMem haU,
        card_insert_of_notMem haV, pow_succ, pow_succ, pow_succ]; ring
    rw [ih, h1, h2, h3, card_insert_of_notMem ha, pow_succ]; ring

/-- Single-coordinate equality for the zero-slack bilinear extremizer. -/
private theorem zero_slack_one_coord_extremizer {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hphalf : p ≠ 1 / 2) (hρ0 : 0 < ρ) (hρ : 3 * ρ ^ 2 < 1) :
    let c := (1 - 3 * ρ ^ 2) / (biasedSkew p * ρ ^ 3)
    (1 - p) * (1 + ρ * c * biasedBasis p false) ^ 4 +
      p * (1 + ρ * c * biasedBasis p true) ^ 4 =
      1 + 2 * c ^ 2 + zeroSlackBeta p ρ * c ^ 4 := by
  intro c
  have h13 : 0 < 1 - 3 * ρ ^ 2 := by linarith
  have hlam : biasedSkew p ≠ 0 := by
    rw [biasedSkew]
    exact div_ne_zero (fun h => hphalf (by linarith))
      (Real.sqrt_pos.2 (mul_pos hp (by linarith))).ne'
  have hρ3 : ρ ^ 3 ≠ 0 := (pow_pos hρ0 3).ne'
  have h4 := one_coord_fourth_expect hp hp1 1 (ρ * c) 1 (ρ * c)
  have hleft :
      (1 - p) * ((1 + biasedBasis p false * (ρ * c)) ^ 2 *
        (1 + biasedBasis p false * (ρ * c)) ^ 2) +
        p * ((1 + biasedBasis p true * (ρ * c)) ^ 2 *
        (1 + biasedBasis p true * (ρ * c)) ^ 2) =
      (1 - p) * (1 + ρ * c * biasedBasis p false) ^ 4 +
        p * (1 + ρ * c * biasedBasis p true) ^ 4 := by ring
  rw [← hleft, h4, zeroSlackBeta]
  have hlamc : biasedSkew p * ρ ^ 3 * c = 1 - 3 * ρ ^ 2 := by
    unfold c; field_simp [hlam, hρ3]
  have hdiff :
      (1 + 2 * c ^ 2 + ρ ^ 4 * (1 + (1 - ρ ^ 2) / (1 - 3 * ρ ^ 2) * biasedSkew p ^ 2) * c ^ 4) -
      (1 ^ 2 * 1 ^ 2 + 1 ^ 2 * (ρ * c) ^ 2 + (ρ * c) ^ 2 * 1 ^ 2 +
        4 * 1 * (ρ * c) * 1 * (ρ * c) +
        2 * biasedSkew p * (1 * (ρ * c) * (ρ * c) ^ 2 + (ρ * c) ^ 2 * 1 * (ρ * c)) +
        (1 + biasedSkew p ^ 2) * (ρ * c) ^ 2 * (ρ * c) ^ 2) =
      2 * c ^ 2 / (1 - 3 * ρ ^ 2) * ((1 - 3 * ρ ^ 2) - biasedSkew p * ρ ^ 3 * c) ^ 2 := by
    refine mul_right_cancel₀ h13.ne' ?_
    calc _ * (1 - 3 * ρ ^ 2)
        = (1 + 2 * c ^ 2 + ρ ^ 4 * c ^ 4) * (1 - 3 * ρ ^ 2) +
            ρ ^ 4 * ((1 - ρ ^ 2) / (1 - 3 * ρ ^ 2) * (1 - 3 * ρ ^ 2)) *
              biasedSkew p ^ 2 * c ^ 4 -
          (1 ^ 2 * 1 ^ 2 + 1 ^ 2 * (ρ * c) ^ 2 + (ρ * c) ^ 2 * 1 ^ 2 +
            4 * 1 * (ρ * c) * 1 * (ρ * c) +
            2 * biasedSkew p * (1 * (ρ * c) * (ρ * c) ^ 2 + (ρ * c) ^ 2 * 1 * (ρ * c)) +
            (1 + biasedSkew p ^ 2) * (ρ * c) ^ 2 * (ρ * c) ^ 2) * (1 - 3 * ρ ^ 2) := by ring
      _ = (2 * c ^ 2 / (1 - 3 * ρ ^ 2) * (1 - 3 * ρ ^ 2)) *
            ((1 - 3 * ρ ^ 2) - biasedSkew p * ρ ^ 3 * c) ^ 2 := by
          rw [div_mul_cancel₀ _ h13.ne', div_mul_cancel₀ _ h13.ne']; ring
      _ = _ := by ring
  rw [hlamc, sub_self, zero_pow two_ne_zero, mul_zero] at hdiff
  linarith

/-- **Exact equality on `biasedExtremizer`**: when `0 < p < 1`, `p ≠ 1 / 2`, and `0 < ρ` with
`3 ρ² < 1`, the tensor-product extremizer attains equality in the zero-slack bilinear inequality. -/
theorem zero_slack_bilinear_eq_extremizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hphalf : p ≠ 1 / 2)
    (hρ0 : 0 < ρ) (hρ : 3 * ρ ^ 2 < 1) :
    bernoulliAverage p (fun x : ι → Bool => biasedNoiseOp p ρ (biasedExtremizer p ρ) x ^ 4) =
      ∑ U : Finset ι, ∑ V : Finset ι,
        zeroSlackBeta p ρ ^ (U ∩ V).card *
          biasedFourierCoeff p (biasedExtremizer p ρ) U ^ 2 *
          biasedFourierCoeff p (biasedExtremizer p ρ) V ^ 2 := by
  set c := (1 - 3 * ρ ^ 2) / (biasedSkew p * ρ ^ 3)
  have hbase := zero_slack_one_coord_extremizer hp hp1 hphalf hρ0 hρ
  have hext : biasedExtremizer p ρ = fun x : ι → Bool => ∏ i : ι, (1 + c * biasedBasis p (x i)) :=
    rfl
  have hlhs :
      bernoulliAverage p (fun x : ι → Bool => biasedNoiseOp p ρ (biasedExtremizer p ρ) x ^ 4) =
      ((1 - p) * (1 + ρ * c * biasedBasis p false) ^ 4 +
        p * (1 + ρ * c * biasedBasis p true) ^ 4) ^ Fintype.card ι := by
    have hfn : (fun x : ι → Bool => biasedNoiseOp p ρ (biasedExtremizer p ρ) x ^ 4) =
        fun x : ι → Bool => ∏ i : ι, (1 + ρ * c * biasedBasis p (x i)) ^ 4 := by
      funext x
      rw [hext, biasedNoiseOp_prod_one_add hp hp1, Finset.prod_pow]
    rw [hfn, bernoulliAverage_prod p (fun _ b => (1 + ρ * c * biasedBasis p b) ^ 4),
      Finset.prod_const, Finset.card_univ]
  have hrhs : ∑ U : Finset ι, ∑ V : Finset ι,
      zeroSlackBeta p ρ ^ (U ∩ V).card *
        biasedFourierCoeff p (biasedExtremizer p ρ) U ^ 2 *
        biasedFourierCoeff p (biasedExtremizer p ρ) V ^ 2 =
      (1 + 2 * c ^ 2 + zeroSlackBeta p ρ * c ^ 4) ^ Fintype.card ι := by
    rw [hext]
    simp_rw [biasedFourierCoeff_prod_one_add hp hp1]
    have hp' := sum_powerset_beta_inter (zeroSlackBeta p ρ) c (univ : Finset ι)
    simpa only [Finset.powerset_univ, Finset.card_univ] using hp'
  rw [hlhs, hrhs, hbase]

/-- Exact relation between `zeroSlackBeta p ρ - 1` and the unclamped `optBilinearBeta`. -/
private theorem zeroSlackBeta_sub_one_mul_pq {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hρ : 3 * ρ ^ 2 < 1) :
    (zeroSlackBeta p ρ - 1) * (p * (1 - p)) =
      ρ ^ 4 * (1 - ρ ^ 2) / (1 - 3 * ρ ^ 2) * (1 - 2 * p) ^ 2 -
        (1 - ρ ^ 4) * (p * (1 - p)) := by
  have h13 : 1 - 3 * ρ ^ 2 ≠ 0 := by linarith
  have hsk := pq_mul_biasedSkew_sq hp hp1
  rw [zeroSlackBeta]
  calc (ρ ^ 4 * (1 + (1 - ρ ^ 2) / (1 - 3 * ρ ^ 2) * biasedSkew p ^ 2) - 1) * (p * (1 - p))
      = ρ ^ 4 * (1 - ρ ^ 2) / (1 - 3 * ρ ^ 2) * (p * (1 - p) * biasedSkew p ^ 2) -
        (1 - ρ ^ 4) * (p * (1 - p)) := by field_simp [h13]; ring
    _ = _ := by rw [hsk]

/-- **Optimal nonnegative bilinear `2`-to-`4` `p`-biased inequality**: for `0 < p < 1`,
`0 < ρ`, `3 ρ² < 1`, and all `f₁, f₂`,
`𝔼_p[(T_ρ f₁)² (T_ρ f₂)²] ≤ ∑_S β_*(p, ρ)^|S| (p(1-p))^|S| 𝔼_p[(Δ_S f₁)²] 𝔼_p[(Δ_S f₂)²]`. -/
theorem optBilinear_two_to_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ0 : 0 < ρ) (hρ : 3 * ρ ^ 2 < 1)
    (f₁ f₂ : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => biasedNoiseOp p ρ f₁ x ^ 2 * biasedNoiseOp p ρ f₂ x ^ 2) ≤
      ∑ S : Finset ι, optBilinearBeta p ρ ^ S.card * (p * (1 - p)) ^ S.card *
        bernoulliAverage p (fun x => iteratedDiff S f₁ x ^ 2) *
        bernoulliAverage p (fun x => iteratedDiff S f₂ x ^ 2) := by
  have hpq : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have hbase := zero_slack_bilinear_two_to_four hp hp1 hρ0 hρ f₁ f₂
  set raw := ρ ^ 4 * (1 - ρ ^ 2) / (1 - 3 * ρ ^ 2) * (1 - 2 * p) ^ 2 - (1 - ρ ^ 4) * (p * (1 - p))
  have hrel : (zeroSlackBeta p ρ - 1) * (p * (1 - p)) = raw :=
    zeroSlackBeta_sub_one_mul_pq hp hp1 hρ
  by_cases hraw : 0 ≤ raw
  · have hopt : optBilinearBeta p ρ = raw := max_eq_right hraw
    rw [zero_slack_bilinear_eq_iteratedDiff_sum hp hp1] at hbase
    refine hbase.trans (le_of_eq (sum_congr rfl fun S _ => ?_))
    rw [hopt, ← hrel, mul_pow (zeroSlackBeta p ρ - 1)]; ring
  · push Not at hraw
    have hopt : optBilinearBeta p ρ = 0 := max_eq_left hraw.le
    have hβle : zeroSlackBeta p ρ ≤ 1 := by
      have : (zeroSlackBeta p ρ - 1) * (p * (1 - p)) < 0 := hrel.symm ▸ hraw
      nlinarith
    have hβnn : 0 ≤ zeroSlackBeta p ρ := by
      rw [zeroSlackBeta]; have h13 : 0 < 1 - 3 * ρ ^ 2 := by linarith
      have h12 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
      positivity
    have hle1 : ∑ U : Finset ι, ∑ V : Finset ι,
        zeroSlackBeta p ρ ^ (U ∩ V).card * biasedFourierCoeff p f₁ U ^ 2 *
          biasedFourierCoeff p f₂ V ^ 2 ≤
        bernoulliAverage p (fun x => f₁ x ^ 2) * bernoulliAverage p (fun x => f₂ x ^ 2) := by
      rw [bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp hp1,
        bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp hp1, sum_mul]
      refine sum_le_sum fun U _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun V _ => ?_
      have hp1' : zeroSlackBeta p ρ ^ (U ∩ V).card ≤ 1 := pow_le_one₀ hβnn hβle
      have hsq : 0 ≤ biasedFourierCoeff p f₁ U ^ 2 * biasedFourierCoeff p f₂ V ^ 2 := by positivity
      calc zeroSlackBeta p ρ ^ (U ∩ V).card * biasedFourierCoeff p f₁ U ^ 2 *
            biasedFourierCoeff p f₂ V ^ 2
          = zeroSlackBeta p ρ ^ (U ∩ V).card *
              (biasedFourierCoeff p f₁ U ^ 2 * biasedFourierCoeff p f₂ V ^ 2) := by ring
        _ ≤ 1 * (biasedFourierCoeff p f₁ U ^ 2 * biasedFourierCoeff p f₂ V ^ 2) :=
              mul_le_mul_of_nonneg_right hp1' hsq
        _ = biasedFourierCoeff p f₁ U ^ 2 * biasedFourierCoeff p f₂ V ^ 2 := one_mul _
    refine (hbase.trans hle1).trans (le_of_eq ?_)
    rw [hopt, sum_eq_single ∅]
    · simp
    · intro S _ hS
      have hc : S.card ≠ 0 := Finset.card_ne_zero.2 (Finset.ne_empty_iff_nonempty.1 hS)
      simp [zero_pow hc]
    · intro h; exact absurd (mem_univ ∅) h

/-- Positivity of the singleton difference energy of `biasedExtremizer`. -/
private theorem extremizer_singleton_diff_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hphalf : p ≠ 1 / 2)
    (hρ0 : 0 < ρ) (hρ : 3 * ρ ^ 2 < 1) (i₀ : ι) :
    0 < (p * (1 - p)) ^ ({i₀} : Finset ι).card *
        bernoulliAverage p (fun x => iteratedDiff {i₀} (biasedExtremizer p ρ) x ^ 2) *
        bernoulliAverage p (fun x => iteratedDiff {i₀} (biasedExtremizer p ρ) x ^ 2) := by
  have hpq : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have h13 : 0 < 1 - 3 * ρ ^ 2 := by linarith
  have hdiff_pos : 0 < (p * (1 - p)) ^ ({i₀} : Finset ι).card *
      bernoulliAverage p (fun x => iteratedDiff {i₀} (biasedExtremizer p ρ) x ^ 2) := by
    rw [pq_pow_mul_bernoulliAverage_iteratedDiff_sq hp hp1]
    have hmem : ({i₀} : Finset ι) ∈ univ.filter (fun S : Finset ι => {i₀} ⊆ S) :=
      mem_filter.2 ⟨mem_univ _, Subset.rfl⟩
    have hc0 : (1 - 3 * ρ ^ 2) / (biasedSkew p * ρ ^ 3) ≠ 0 := by
      have hlam : biasedSkew p ≠ 0 := by
        rw [biasedSkew]
        exact div_ne_zero (fun h => hphalf (by linarith)) (Real.sqrt_pos.2 hpq).ne'
      exact div_ne_zero h13.ne' (mul_ne_zero hlam (pow_pos hρ0 3).ne')
    have hterm_pos : 0 < biasedFourierCoeff p (biasedExtremizer p ρ) {i₀} ^ 2 := by
      have hFdef : biasedExtremizer (ι := ι) p ρ = fun x : ι → Bool =>
          ∏ i : ι, (1 + (1 - 3 * ρ ^ 2) / (biasedSkew p * ρ ^ 3) * biasedBasis p (x i)) := rfl
      rw [hFdef, biasedFourierCoeff_prod_one_add hp hp1]
      exact sq_pos_of_ne_zero (pow_ne_zero _ hc0)
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun S _ => sq_nonneg _) hmem)
  have hdiff_pos' : 0 < bernoulliAverage p
      (fun x => iteratedDiff {i₀} (biasedExtremizer p ρ) x ^ 2) := by
    have hpp : 0 < (p * (1 - p)) ^ ({i₀} : Finset ι).card := pow_pos hpq _
    nlinarith
  exact mul_pos hdiff_pos hdiff_pos'

/-- **Strict minimality of `optBilinearBeta p ρ`**: on any nonempty coordinate set `ι`, no
nonnegative constant `β < optBilinearBeta p ρ` can satisfy the bilinear `2`-to-`4` inequality. -/
theorem optBilinearBeta_minimal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {p ρ β : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ0 : 0 < ρ) (hρ : 3 * ρ ^ 2 < 1)
    (hβ0 : 0 ≤ β)
    (hvalid : ∀ f₁ f₂ : (ι → Bool) → ℝ,
      bernoulliAverage p (fun x => biasedNoiseOp p ρ f₁ x ^ 2 * biasedNoiseOp p ρ f₂ x ^ 2) ≤
        ∑ S : Finset ι, β ^ S.card * (p * (1 - p)) ^ S.card *
          bernoulliAverage p (fun x => iteratedDiff S f₁ x ^ 2) *
          bernoulliAverage p (fun x => iteratedDiff S f₂ x ^ 2)) :
    optBilinearBeta p ρ ≤ β := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < optBilinearBeta p ρ := hβ0.trans_lt hlt
  set raw := ρ ^ 4 * (1 - ρ ^ 2) / (1 - 3 * ρ ^ 2) * (1 - 2 * p) ^ 2 - (1 - ρ ^ 4) * (p * (1 - p))
  have hopt_raw : optBilinearBeta p ρ = raw := by
    unfold optBilinearBeta at hpos ⊢
    exact max_eq_right (le_of_lt (lt_of_not_ge fun h => by
      rw [max_eq_left h] at hpos; exact lt_irrefl 0 hpos))
  have hraw_pos : 0 < raw := hopt_raw ▸ hpos
  have hpq : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have hphalf : p ≠ 1 / 2 := by
    intro heq
    have h14 : 0 < (1 - ρ ^ 4) * (p * (1 - p)) := by
      have : ρ ^ 4 < 1 := by nlinarith [sq_nonneg ρ]
      exact mul_pos (by linarith) hpq
    have hraw_val : raw = -(1 - ρ ^ 4) * (p * (1 - p)) := by unfold raw; rw [heq]; ring
    linarith
  let F : (ι → Bool) → ℝ := biasedExtremizer p ρ
  have heq := zero_slack_bilinear_eq_extremizer (ι := ι) hp hp1 hphalf hρ0 hρ
  rw [zero_slack_bilinear_eq_iteratedDiff_sum hp hp1] at heq
  have hrel : (zeroSlackBeta p ρ - 1) * (p * (1 - p)) = optBilinearBeta p ρ := by
    rw [hopt_raw]; exact zeroSlackBeta_sub_one_mul_pq hp hp1 hρ
  have hF_eval :
      bernoulliAverage p (fun x => biasedNoiseOp p ρ F x ^ 2 * biasedNoiseOp p ρ F x ^ 2) =
      ∑ S : Finset ι, optBilinearBeta p ρ ^ S.card * (p * (1 - p)) ^ S.card *
        bernoulliAverage p (fun x => iteratedDiff S F x ^ 2) *
        bernoulliAverage p (fun x => iteratedDiff S F x ^ 2) := by
    have h4 : (fun x => biasedNoiseOp p ρ F x ^ 2 * biasedNoiseOp p ρ F x ^ 2) =
        fun x => biasedNoiseOp p ρ F x ^ 4 := by funext x; ring
    rw [h4, heq]
    refine sum_congr rfl fun S _ => ?_
    rw [← hrel, mul_pow (zeroSlackBeta p ρ - 1)]; ring
  have hspec := hvalid F F
  rw [hF_eval] at hspec
  have hstrict : ∑ S : Finset ι, β ^ S.card * (p * (1 - p)) ^ S.card *
        bernoulliAverage p (fun x => iteratedDiff S F x ^ 2) *
        bernoulliAverage p (fun x => iteratedDiff S F x ^ 2) <
      ∑ S : Finset ι, optBilinearBeta p ρ ^ S.card * (p * (1 - p)) ^ S.card *
        bernoulliAverage p (fun x => iteratedDiff S F x ^ 2) *
        bernoulliAverage p (fun x => iteratedDiff S F x ^ 2) := by
    refine Finset.sum_lt_sum ?_ ?_
    · intro S _
      have h1 : β ^ S.card ≤ optBilinearBeta p ρ ^ S.card := pow_le_pow_left₀ hβ0 hlt.le _
      have h2 : 0 ≤ (p * (1 - p)) ^ S.card *
          bernoulliAverage p (fun x => iteratedDiff S F x ^ 2) *
          bernoulliAverage p (fun x => iteratedDiff S F x ^ 2) := by
        have hd := bernoulliAverage_nonneg (ι := ι) hp.le hp1.le
          (fun x => sq_nonneg (iteratedDiff S F x))
        positivity
      nlinarith
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      refine ⟨{i₀}, mem_univ _, ?_⟩
      have hprod_pos := extremizer_singleton_diff_pos hp hp1 hphalf hρ0 hρ i₀
      simp only [card_singleton, pow_one] at hprod_pos ⊢
      have hmul_lt := mul_lt_mul_of_pos_right hlt hprod_pos
      linarith
  linarith

/-- Rewrites the two-parameter bilinear kernel by factoring `γ^(|U| + |V|) (β / γ²)^|U ∩ V|`. -/
private theorem two_param_kernel_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ t : ℝ} (hρ0 : 0 < ρ) (ht : 0 < t) (f : (ι → Bool) → ℝ) :
    ∑ U : Finset ι, ∑ V : Finset ι,
        twoParamBeta p ρ t ^ (U ∩ V).card * twoParamGamma ρ t ^ (symmDiff U V).card *
          biasedFourierCoeff p f U ^ 2 * biasedFourierCoeff p f V ^ 2 =
      ∑ U : Finset ι, ∑ V : Finset ι,
        (twoParamBeta p ρ t / twoParamGamma ρ t ^ 2) ^ (U ∩ V).card *
          (twoParamGamma ρ t ^ U.card * biasedFourierCoeff p f U ^ 2) *
          (twoParamGamma ρ t ^ V.card * biasedFourierCoeff p f V ^ 2) := by
  set γ := twoParamGamma ρ t
  set β := twoParamBeta p ρ t
  have hγpos : 0 < γ := by unfold γ twoParamGamma; positivity
  refine sum_congr rfl fun U _ => sum_congr rfl fun V _ => ?_
  have hcard : (symmDiff U V).card + 2 * (U ∩ V).card = U.card + V.card := by
    have hsd : symmDiff U V = (U \ V) ∪ (V \ U) := rfl
    have h1 := Finset.card_sdiff_add_card_inter U V
    have h2 := Finset.card_sdiff_add_card_inter V U
    rw [Finset.inter_comm V U] at h2
    have hdisj : Disjoint (U \ V) (V \ U) :=
      Finset.disjoint_left.2 fun a ha hb => (Finset.mem_sdiff.1 ha).2 (Finset.mem_sdiff.1 hb).1
    rw [hsd, Finset.card_union_of_disjoint hdisj]
    omega
  have hpow : γ ^ (U.card + V.card) = γ ^ (symmDiff U V).card * (γ ^ 2) ^ (U ∩ V).card := by
    rw [← hcard, pow_add, pow_mul]
  rw [div_pow, ← pow_mul]
  have hγne : (γ ^ 2) ^ (U ∩ V).card ≠ 0 := (pow_pos (sq_pos_of_pos hγpos) _).ne'
  calc β ^ (U ∩ V).card * γ ^ (symmDiff U V).card *
        biasedFourierCoeff p f U ^ 2 * biasedFourierCoeff p f V ^ 2
      = β ^ (U ∩ V).card / γ ^ (2 * (U ∩ V).card) *
        (γ ^ (symmDiff U V).card * (γ ^ 2) ^ (U ∩ V).card) *
        biasedFourierCoeff p f U ^ 2 * biasedFourierCoeff p f V ^ 2 := by
          rw [pow_mul]; field_simp [hγne]
    _ = β ^ (U ∩ V).card / γ ^ (2 * (U ∩ V).card) * (γ ^ U.card * γ ^ V.card) *
        biasedFourierCoeff p f U ^ 2 * biasedFourierCoeff p f V ^ 2 := by rw [← hpow, pow_add]
    _ = _ := by ring

/-- Expanding `(1 + δ)^|U ∩ V|` swaps the double sum over `(U, V)` into a sum over `S`. -/
private theorem sum_one_add_pow_inter_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : ℝ) (w : Finset ι → ℝ) :
    ∑ U : Finset ι, ∑ V : Finset ι, (1 + δ) ^ (U ∩ V).card * w U * w V =
      ∑ S : Finset ι, δ ^ S.card * (∑ U with S ⊆ U, w U) ^ 2 := by
  rw [sum_one_add_pow_inter_swap_bilinear]
  exact sum_congr rfl fun S _ => by ring

/-- Global tail bound with a damping factor `γ ∈ (0, 1]`. -/
private theorem sum_pow_mul_biasedFourierCoeff_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p r γ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hγpos : 0 < γ) (hγ1 : γ ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : IsGlobal p r f) (S : Finset ι) :
    ∑ U with S ⊆ U, γ ^ U.card * biasedFourierCoeff p f U ^ 2 ≤
      (γ * (p * (1 - p) * r ^ 2)) ^ S.card * bernoulliAverage p (fun x => f x ^ 2) := by
  calc ∑ U with S ⊆ U, γ ^ U.card * biasedFourierCoeff p f U ^ 2
      ≤ ∑ U with S ⊆ U, γ ^ S.card * biasedFourierCoeff p f U ^ 2 :=
        sum_le_sum fun U hU => mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hγpos.le hγ1 (card_le_card (mem_filter.1 hU).2)) (sq_nonneg _)
    _ = γ ^ S.card * ∑ U with S ⊆ U, biasedFourierCoeff p f U ^ 2 := (mul_sum ..).symm
    _ ≤ γ ^ S.card * ((p * (1 - p) * r ^ 2) ^ S.card * bernoulliAverage p (fun x => f x ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_biasedFourierCoeff_sq_le_of_isGlobal hp hp1 hf S)
          (pow_nonneg hγpos.le _)
    _ = (γ * (p * (1 - p) * r ^ 2)) ^ S.card * bernoulliAverage p (fun x => f x ^ 2) := by
        rw [← mul_assoc, ← mul_pow]

/-- Peeling bound for `r`-global functions when `β > γ²`. -/
private theorem global_two_to_four_peel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p r γ δ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hγpos : 0 < γ) (hγ1 : γ ≤ 1) (hδpos : 0 < δ)
    {f : (ι → Bool) → ℝ} (hf : IsGlobal p r f) :
    ∑ S : Finset ι, δ ^ S.card *
        (∑ U with S ⊆ U, γ ^ U.card * biasedFourierCoeff p f U ^ 2) ^ 2 ≤
      bernoulliAverage p (fun x => f x ^ 2) *
        ∑ U : Finset ι, (γ * (1 + δ * γ * (p * (1 - p) * r ^ 2))) ^ U.card *
          biasedFourierCoeff p f U ^ 2 := by
  calc ∑ S : Finset ι, δ ^ S.card *
          (∑ U with S ⊆ U, γ ^ U.card * biasedFourierCoeff p f U ^ 2) ^ 2
      ≤ ∑ S : Finset ι, δ ^ S.card *
          ((γ * (p * (1 - p) * r ^ 2)) ^ S.card * bernoulliAverage p (fun x => f x ^ 2)) *
          (∑ U with S ⊆ U, γ ^ U.card * biasedFourierCoeff p f U ^ 2) := by
        refine sum_le_sum fun S _ => ?_
        rw [sq, ← mul_assoc]
        have hnn : 0 ≤ ∑ U with S ⊆ U, γ ^ U.card * biasedFourierCoeff p f U ^ 2 :=
          sum_nonneg fun U _ => by positivity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (sum_pow_mul_biasedFourierCoeff_sq_le hp hp1 hγpos hγ1 hf S) (pow_nonneg hδpos.le _))
          hnn
    _ = bernoulliAverage p (fun x => f x ^ 2) *
          ∑ S : Finset ι, ∑ U : Finset ι,
            if S ⊆ U then (δ * γ * (p * (1 - p) * r ^ 2)) ^ S.card *
              (γ ^ U.card * biasedFourierCoeff p f U ^ 2) else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun S _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hmul : δ ^ S.card * (γ * (p * (1 - p) * r ^ 2)) ^ S.card =
            (δ * γ * (p * (1 - p) * r ^ 2)) ^ S.card := by
          rw [← mul_pow]; congr 1; ring
        calc δ ^ S.card * ((γ * (p * (1 - p) * r ^ 2)) ^ S.card *
              bernoulliAverage p (fun x => f x ^ 2)) *
              ∑ U with S ⊆ U, γ ^ U.card * biasedFourierCoeff p f U ^ 2
            = bernoulliAverage p (fun x => f x ^ 2) *
              ((δ ^ S.card * (γ * (p * (1 - p) * r ^ 2)) ^ S.card) *
                ∑ U with S ⊆ U, γ ^ U.card * biasedFourierCoeff p f U ^ 2) := by ring
          _ = bernoulliAverage p (fun x => f x ^ 2) *
              ((δ * γ * (p * (1 - p) * r ^ 2)) ^ S.card *
                ∑ U with S ⊆ U, γ ^ U.card * biasedFourierCoeff p f U ^ 2) := by rw [hmul]
          _ = bernoulliAverage p (fun x => f x ^ 2) *
              ∑ U with S ⊆ U, (δ * γ * (p * (1 - p) * r ^ 2)) ^ S.card *
                (γ ^ U.card * biasedFourierCoeff p f U ^ 2) := by rw [mul_sum]
    _ = bernoulliAverage p (fun x => f x ^ 2) *
          ∑ U : Finset ι, (γ * (1 + δ * γ * (p * (1 - p) * r ^ 2))) ^ U.card *
            biasedFourierCoeff p f U ^ 2 := by
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun U _ => ?_
        have hbin : ∑ S : Finset ι,
            (if S ⊆ U then (δ * γ * (p * (1 - p) * r ^ 2)) ^ S.card else 0) =
            (1 + δ * γ * (p * (1 - p) * r ^ 2)) ^ U.card := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          have hfil : univ.filter (fun S : Finset ι => S ⊆ U) = U.powerset := by ext S; simp
          rw [hfil, show (1 + δ * γ * (p * (1 - p) * r ^ 2)) ^ U.card =
              ∏ _i ∈ U, (δ * γ * (p * (1 - p) * r ^ 2) + 1) by rw [add_comm, Finset.prod_const],
            Finset.prod_add]
          exact sum_congr rfl fun S _ => by simp only [prod_const, one_pow, mul_one]
        calc ∑ S : Finset ι, (if S ⊆ U then (δ * γ * (p * (1 - p) * r ^ 2)) ^ S.card *
                (γ ^ U.card * biasedFourierCoeff p f U ^ 2) else 0)
            = (∑ S : Finset ι, if S ⊆ U then (δ * γ * (p * (1 - p) * r ^ 2)) ^ S.card else 0) *
                (γ ^ U.card * biasedFourierCoeff p f U ^ 2) := by
              rw [sum_mul]; exact sum_congr rfl fun S _ => by split_ifs <;> ring
          _ = _ := by rw [hbin, mul_pow]; ring

/-- Core `2`-to-`4` reduction for an `r`-global function given any `t > 0` satisfying
`γ(ρ, t) ≤ 1` and `γ(ρ, t) + max(0, β(ρ, p, t) - γ(ρ, t)²) p (1 - p) r² ≤ 1`. -/
private theorem global_two_to_four_of_param {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ r t : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ0 : 0 < ρ) (ht : 0 < t)
    {f : (ι → Bool) → ℝ} (hf : IsGlobal p r f)
    (hγ1 : twoParamGamma ρ t ≤ 1)
    (hcrit : twoParamGamma ρ t +
      max 0 (twoParamBeta p ρ t - twoParamGamma ρ t ^ 2) * (p * (1 - p) * r ^ 2) ≤ 1) :
    bernoulliAverage p (fun x => biasedNoiseOp p ρ f x ^ 4) ≤
      bernoulliAverage p (fun x => f x ^ 2) ^ 2 := by
  set γ := twoParamGamma ρ t
  set β := twoParamBeta p ρ t
  have hγpos : 0 < γ := by unfold γ twoParamGamma; positivity
  have hβpos : 0 < β := by
    unfold β twoParamBeta
    have : 0 < 1 + (1 + 2 * t) * biasedSkew p ^ 2 := by positivity
    positivity
  have hmain := two_param_bilinear_two_to_four hp hp1 (ρ := ρ) ht f f
  have h4 : (fun x => biasedNoiseOp p ρ f x ^ 4) =
      fun x => biasedNoiseOp p ρ f x ^ 2 * biasedNoiseOp p ρ f x ^ 2 := by funext x; ring
  rw [h4]
  refine hmain.trans ((two_param_kernel_factor hρ0 ht f) ▸ ?_)
  by_cases hβγ : β ≤ γ ^ 2
  · have hratio : β / γ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hγpos)).2 hβγ
    calc ∑ U, ∑ V, (β / γ ^ 2) ^ (U ∩ V).card * (γ ^ U.card * biasedFourierCoeff p f U ^ 2) *
            (γ ^ V.card * biasedFourierCoeff p f V ^ 2)
        ≤ ∑ U, ∑ V, biasedFourierCoeff p f U ^ 2 * biasedFourierCoeff p f V ^ 2 := by
          refine sum_le_sum fun U _ => sum_le_sum fun V _ => ?_
          have h1 : (β / γ ^ 2) ^ (U ∩ V).card ≤ 1 := pow_le_one₀ (by positivity) hratio
          have h2 : γ ^ U.card ≤ 1 := pow_le_one₀ hγpos.le hγ1
          have h3 : γ ^ V.card ≤ 1 := pow_le_one₀ hγpos.le hγ1
          have hm1 : γ ^ U.card * biasedFourierCoeff p f U ^ 2 ≤ biasedFourierCoeff p f U ^ 2 :=
            mul_le_of_le_one_left (sq_nonneg _) h2
          have hm2 : γ ^ V.card * biasedFourierCoeff p f V ^ 2 ≤ biasedFourierCoeff p f V ^ 2 :=
            mul_le_of_le_one_left (sq_nonneg _) h3
          have hposUV : 0 ≤ (γ ^ U.card * biasedFourierCoeff p f U ^ 2) *
              (γ ^ V.card * biasedFourierCoeff p f V ^ 2) := by positivity
          calc (β / γ ^ 2) ^ (U ∩ V).card * (γ ^ U.card * biasedFourierCoeff p f U ^ 2) *
                (γ ^ V.card * biasedFourierCoeff p f V ^ 2)
              ≤ (γ ^ U.card * biasedFourierCoeff p f U ^ 2) *
                (γ ^ V.card * biasedFourierCoeff p f V ^ 2) := by nlinarith
            _ ≤ biasedFourierCoeff p f U ^ 2 * biasedFourierCoeff p f V ^ 2 :=
                mul_le_mul hm1 hm2 (by positivity) (sq_nonneg _)
      _ = bernoulliAverage p (fun x => f x ^ 2) ^ 2 := by
          rw [bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp hp1, sq, sum_mul]
          exact sum_congr rfl fun U _ => (mul_sum ..).symm
  · push Not at hβγ
    set δ := β / γ ^ 2 - 1
    have hδpos : 0 < δ := sub_pos.2 ((one_lt_div (sq_pos_of_pos hγpos)).2 hβγ)
    have h1δ : β / γ ^ 2 = 1 + δ := by unfold δ; ring
    rw [h1δ, sum_one_add_pow_inter_swap δ (fun U => γ ^ U.card * biasedFourierCoeff p f U ^ 2)]
    refine (global_two_to_four_peel hp hp1 hγpos hγ1 hδpos hf).trans ?_
    have hbase_le : γ * (1 + δ * γ * (p * (1 - p) * r ^ 2)) ≤ 1 := by
      have hmax : max 0 (β - γ ^ 2) = β - γ ^ 2 := max_eq_right (sub_nonneg.2 hβγ.le)
      rw [hmax] at hcrit
      have hident : γ * (1 + δ * γ * (p * (1 - p) * r ^ 2)) =
          γ + (β - γ ^ 2) * (p * (1 - p) * r ^ 2) := by unfold δ; field_simp [hγpos.ne']
      linarith
    have hbase_nn : 0 ≤ γ * (1 + δ * γ * (p * (1 - p) * r ^ 2)) := by
      have : 0 ≤ p * (1 - p) * r ^ 2 := by
        nlinarith [mul_pos hp (by linarith : 0 < 1 - p), sq_nonneg r]
      positivity
    conv_rhs => rw [sq]
    refine mul_le_mul_of_nonneg_left ?_
      (bernoulliAverage_nonneg (ι := ι) hp.le hp1.le fun x => sq_nonneg (f x))
    rw [bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp hp1]
    exact sum_le_sum fun U _ => mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hbase_nn hbase_le)

/-- Helper for `global_two_to_four_of_quartic` when `p ≠ 1 / 2` and `ρ > 0`. -/
private theorem global_two_to_four_quartic_unbalanced {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hphalf : p ≠ 1 / 2) (hr : 0 < r) (hρ0 : 0 < ρ)
    (hquart : 3 * ρ ^ 2 + 2 * √2 * |1 - 2 * p| * r * ρ ^ 3 +
      (1 - 3 * (p * (1 - p))) * r ^ 2 * ρ ^ 4 ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : IsGlobal p r f) :
    bernoulliAverage p (fun x => biasedNoiseOp p ρ f x ^ 4) ≤
      bernoulliAverage p (fun x => f x ^ 2) ^ 2 := by
  have hpq : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have hβid (t : ℝ) : p * (1 - p) * twoParamBeta p ρ t =
      ρ ^ 4 * (1 - 3 * (p * (1 - p)) + 2 * t * (1 - 2 * p) ^ 2) := by
    rw [twoParamBeta]
    have hsk := pq_mul_biasedSkew_sq hp hp1
    calc p * (1 - p) * ((1 + (1 + 2 * t) * biasedSkew p ^ 2) * ρ ^ 4)
        = ρ ^ 4 * (p * (1 - p) + (1 + 2 * t) * (p * (1 - p) * biasedSkew p ^ 2)) := by ring
      _ = ρ ^ 4 * (p * (1 - p) + (1 + 2 * t) * (1 - 2 * p) ^ 2) := by rw [hsk]
      _ = _ := by ring
  have ha : 0 < |1 - 2 * p| := abs_pos.2 (by intro h; apply hphalf; linarith)
  set t := (√2 * |1 - 2 * p| * r * ρ)⁻¹
  have ht : 0 < t := inv_pos.2 (by positivity)
  have hγ : twoParamGamma ρ t = 3 * ρ ^ 2 + √2 * |1 - 2 * p| * r * ρ ^ 3 := by
    rw [twoParamGamma]; unfold t; rw [inv_inv]; ring
  have hsum : twoParamGamma ρ t + twoParamBeta p ρ t * (p * (1 - p) * r ^ 2) =
      3 * ρ ^ 2 + 2 * √2 * |1 - 2 * p| * r * ρ ^ 3 +
        (1 - 3 * (p * (1 - p))) * r ^ 2 * ρ ^ 4 := by
    have hmid : twoParamBeta p ρ t * (p * (1 - p) * r ^ 2) =
        (p * (1 - p) * twoParamBeta p ρ t) * r ^ 2 := by ring
    have hsqa : (1 - 2 * p) ^ 2 = |1 - 2 * p| ^ 2 := (sq_abs _).symm
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : √2 * |1 - 2 * p| * r * ρ ≠ 0 := by positivity
    have hterm : ρ ^ 4 * (2 * t * (1 - 2 * p) ^ 2) * r ^ 2 = √2 * |1 - 2 * p| * r * ρ ^ 3 := by
      unfold t; rw [hsqa]
      refine mul_right_cancel₀ hne ?_
      calc ρ ^ 4 * (2 * (√2 * |1 - 2 * p| * r * ρ)⁻¹ * |1 - 2 * p| ^ 2) * r ^ 2 *
              (√2 * |1 - 2 * p| * r * ρ)
          = 2 * ((√2 * |1 - 2 * p| * r * ρ)⁻¹ * (√2 * |1 - 2 * p| * r * ρ)) *
              (|1 - 2 * p| ^ 2 * r ^ 2 * ρ ^ 4) := by ring
        _ = 2 * (|1 - 2 * p| ^ 2 * r ^ 2 * ρ ^ 4) := by rw [inv_mul_cancel₀ hne, mul_one]
        _ = √2 ^ 2 * (|1 - 2 * p| ^ 2 * r ^ 2 * ρ ^ 4) := by rw [h2]
        _ = √2 * |1 - 2 * p| * r * ρ ^ 3 * (√2 * |1 - 2 * p| * r * ρ) := by ring
    rw [hγ, hmid, hβid t]
    calc 3 * ρ ^ 2 + √2 * |1 - 2 * p| * r * ρ ^ 3 +
          ρ ^ 4 * (1 - 3 * (p * (1 - p)) + 2 * t * (1 - 2 * p) ^ 2) * r ^ 2
        = 3 * ρ ^ 2 + √2 * |1 - 2 * p| * r * ρ ^ 3 +
          (1 - 3 * (p * (1 - p))) * r ^ 2 * ρ ^ 4 +
          ρ ^ 4 * (2 * t * (1 - 2 * p) ^ 2) * r ^ 2 := by ring
      _ = _ := by rw [hterm]; ring
  have hβnn : 0 ≤ twoParamBeta p ρ t := by rw [twoParamBeta]; positivity
  have hγ1 : twoParamGamma ρ t ≤ 1 := by
    have hpos : 0 ≤ twoParamBeta p ρ t * (p * (1 - p) * r ^ 2) := by positivity
    linarith
  have hmax_le : max 0 (twoParamBeta p ρ t - twoParamGamma ρ t ^ 2) ≤ twoParamBeta p ρ t :=
    max_le hβnn (sub_le_self _ (sq_nonneg _))
  refine global_two_to_four_of_param hp hp1 hρ0 ht hf hγ1 ?_
  have hmul : max 0 (twoParamBeta p ρ t - twoParamGamma ρ t ^ 2) * (p * (1 - p) * r ^ 2) ≤
      twoParamBeta p ρ t * (p * (1 - p) * r ^ 2) :=
    mul_le_mul_of_nonneg_right hmax_le (by positivity)
  linarith

/-- **Quartic criterion for `r`-global `2`-to-`4` `p`-biased hypercontractivity**: if `f` is
`r`-global (`r > 0`) and `ρ ≥ 0` satisfies
`3 ρ² + 2 √2 |1 - 2 p| r ρ³ + (1 - 3 p (1 - p)) r² ρ⁴ ≤ 1`, then
`𝔼_p[(T_ρ f)⁴] ≤ (𝔼_p[f²])²`. -/
theorem global_two_to_four_of_quartic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hρ : 0 ≤ ρ)
    (hquart : 3 * ρ ^ 2 + 2 * √2 * |1 - 2 * p| * r * ρ ^ 3 +
      (1 - 3 * (p * (1 - p))) * r ^ 2 * ρ ^ 4 ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : IsGlobal p r f) :
    bernoulliAverage p (fun x => biasedNoiseOp p ρ f x ^ 4) ≤
      bernoulliAverage p (fun x => f x ^ 2) ^ 2 := by
  rcases hρ.eq_or_lt with rfl | hρ0
  · simp_rw [biasedNoiseOp_zero]
    rw [bernoulliAverage_const, bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp hp1,
      ← biasedFourierCoeff_empty p f]
    have hle : biasedFourierCoeff p f ∅ ^ 2 ≤ ∑ S : Finset ι, biasedFourierCoeff p f S ^ 2 :=
      Finset.single_le_sum (fun S _ => sq_nonneg _) (mem_univ ∅)
    nlinarith [sq_nonneg (biasedFourierCoeff p f ∅)]
  · by_cases hphalf : p = 1 / 2
    · have h13pq : 0 < 1 - 3 * (p * (1 - p)) := by nlinarith [sq_nonneg (2 * p - 1)]
      have h3ρ : 3 * ρ ^ 2 < 1 := by
        have hpos4 : 0 < (1 - 3 * (p * (1 - p))) * r ^ 2 * ρ ^ 4 := by positivity
        have h3 : |1 - 2 * p| = 0 := by rw [hphalf]; norm_num
        rw [h3] at hquart; linarith
      set t := ρ ^ 2 / (1 - 3 * ρ ^ 2)
      have ht : 0 < t := div_pos (sq_pos_of_pos hρ0) (by linarith)
      have hγ : twoParamGamma ρ t = 1 := by
        rw [twoParamGamma]; unfold t
        have h13 : 1 - 3 * ρ ^ 2 ≠ 0 := by linarith
        field_simp [(sq_pos_of_pos hρ0).ne', h13]; ring
      have hβ : twoParamBeta p ρ t ≤ 1 := by
        rw [twoParamBeta, biasedSkew, hphalf]
        have h0 : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
        rw [h0, zero_div, zero_pow two_ne_zero, mul_zero, add_zero, one_mul]
        nlinarith [sq_nonneg ρ]
      refine global_two_to_four_of_param hp hp1 hρ0 ht hf hγ.le ?_
      rw [hγ, one_pow, max_eq_left (sub_nonpos.2 hβ), zero_mul, add_zero]
    · exact global_two_to_four_quartic_unbalanced hp hp1 hphalf hr hρ0 hquart hf

/-- `L^4`-to-`L^2` norm form of `global_two_to_four_of_quartic`. -/
theorem biasedLpNorm_four_le_of_quartic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hρ : 0 ≤ ρ)
    (hquart : 3 * ρ ^ 2 + 2 * √2 * |1 - 2 * p| * r * ρ ^ 3 +
      (1 - 3 * (p * (1 - p))) * r ^ 2 * ρ ^ 4 ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : IsGlobal p r f) :
    biasedLpNorm p 4 (biasedNoiseOp p ρ f) ≤ biasedLpNorm p 2 f :=
  biasedLpNorm_even_le_two hp.le hp1.le (m := 2) (by norm_num)
    (global_two_to_four_of_quartic hp hp1 hr hρ hquart hf)

/-- Shared quartic verification for `ρ = 1 / (√r + c)` (`c > 0`). -/
private theorem global_two_to_four_inv_add_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p r c : ℝ} (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hc : 0 < c)
    (hpoly : 3 * (√r + c) ^ 2 + 2 * √2 * √r ^ 2 * (√r + c) + √r ^ 4 ≤ (√r + c) ^ 4)
    {f : (ι → Bool) → ℝ} (hf : IsGlobal p r f) :
    biasedLpNorm p 4 (biasedNoiseOp p (1 / (√r + c)) f) ≤ biasedLpNorm p 2 f := by
  set s := √r
  have hs : 0 < s := Real.sqrt_pos.2 hr
  have hr_eq : r = s ^ 2 := (Real.sq_sqrt hr.le).symm
  have hden : 0 < s + c := by positivity
  refine biasedLpNorm_four_le_of_quartic hp hp1 hr (by positivity) ?_ hf
  have ha : |1 - 2 * p| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hpq : 1 - 3 * (p * (1 - p)) ≤ 1 := by nlinarith [mul_pos hp (by linarith : 0 < 1 - p)]
  have hstep1 : 3 * (1 / (s + c)) ^ 2 + 2 * √2 * |1 - 2 * p| * r * (1 / (s + c)) ^ 3 +
      (1 - 3 * (p * (1 - p))) * r ^ 2 * (1 / (s + c)) ^ 4 ≤
      3 * (1 / (s + c)) ^ 2 + 2 * √2 * r * (1 / (s + c)) ^ 3 + r ^ 2 * (1 / (s + c)) ^ 4 := by
    have t1 : 2 * √2 * |1 - 2 * p| * r * (1 / (s + c)) ^ 3 ≤
        2 * √2 * r * (1 / (s + c)) ^ 3 := by
      have : 0 ≤ 2 * √2 * r * (1 / (s + c)) ^ 3 := by positivity
      nlinarith
    have t2 : (1 - 3 * (p * (1 - p))) * r ^ 2 * (1 / (s + c)) ^ 4 ≤
        r ^ 2 * (1 / (s + c)) ^ 4 := by
      have : 0 ≤ r ^ 2 * (1 / (s + c)) ^ 4 := by positivity
      nlinarith
    linarith
  refine hstep1.trans ?_
  rw [hr_eq]
  rw [show 3 * (1 / (s + c)) ^ 2 + 2 * √2 * s ^ 2 * (1 / (s + c)) ^ 3 +
      (s ^ 2) ^ 2 * (1 / (s + c)) ^ 4 =
      (3 * (s + c) ^ 2 + 2 * √2 * s ^ 2 * (s + c) + s ^ 4) / (s + c) ^ 4 by
    field_simp [hden.ne']]
  exact (div_le_one (pow_pos hden 4)).2 hpoly

/-- **Explicit `r`-global `2`-to-`4` hypercontractivity at `ρ = 1 / (√r + √3)`** for all `r > 0`. -/
theorem global_two_to_four_inv_add_sqrt_three {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r)
    {f : (ι → Bool) → ℝ} (hf : IsGlobal p r f) :
    biasedLpNorm p 4 (biasedNoiseOp p (1 / (√r + √3)) f) ≤ biasedLpNorm p 2 f := by
  refine global_two_to_four_inv_add_const hp hp1 hr (Real.sqrt_pos.2 (by norm_num)) ?_ hf
  set s := √r
  have hs : 0 < s := Real.sqrt_pos.2 hr
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc1 : 0 ≤ 4 * √3 - 2 * √2 := by
    have : (2 * √2) ^ 2 ≤ (4 * √3) ^ 2 := by nlinarith [h2, h3]
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  have hc2 : 0 ≤ 15 - 2 * √2 * √3 := by
    have : (2 * √2 * √3) ^ 2 ≤ 15 ^ 2 := by nlinarith [h2, h3]
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  have hpoly : (s + √3) ^ 4 - (3 * (s + √3) ^ 2 + 2 * √2 * s ^ 2 * (s + √3) + s ^ 4) =
      (4 * √3 - 2 * √2) * s ^ 3 + (15 - 2 * √2 * √3) * s ^ 2 + 6 * √3 * s := by
    have h3c : √3 ^ 3 = 3 * √3 := by rw [pow_succ, h3]
    have h3q : √3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h3]; norm_num
    nlinarith [h3, h3c, h3q]
  have hpos_poly : 0 ≤ (4 * √3 - 2 * √2) * s ^ 3 + (15 - 2 * √2 * √3) * s ^ 2 + 6 * √3 * s := by
    positivity
  linarith

/-- **Explicit `r`-global `2`-to-`4` hypercontractivity at `ρ = 1 / (√r + √2)`** for all `r ≥ 1`. -/
theorem global_two_to_four_inv_add_sqrt_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hr : 1 ≤ r)
    {f : (ι → Bool) → ℝ} (hf : IsGlobal p r f) :
    biasedLpNorm p 4 (biasedNoiseOp p (1 / (√r + √2)) f) ≤ biasedLpNorm p 2 f := by
  refine global_two_to_four_inv_add_const hp hp1 (by linarith) (Real.sqrt_pos.2 (by norm_num)) ?_ hf
  set s := √r
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hr
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpoly : (s + √2) ^ 4 - (3 * (s + √2) ^ 2 + 2 * √2 * s ^ 2 * (s + √2) + s ^ 4) =
      2 * √2 * s ^ 3 + 5 * s ^ 2 + 2 * √2 * s - 2 := by
    have h2c : √2 ^ 3 = 2 * √2 := by rw [pow_succ, h2]
    have h2q : √2 ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]; norm_num
    nlinarith [h2, h2c, h2q]
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have h1 : 0 ≤ 2 * √2 * s ^ 3 := by positivity
  have h3 : 0 ≤ 2 * √2 * s := by positivity
  linarith

end BilinearTwoToFour

end Cslib.BitString
