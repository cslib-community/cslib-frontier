/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
public import CslibFrontier.Foundations.BooleanAnalysis.SpreadFourierTail.Peeling
public import CslibFrontier.Probability.Fooling.Sandwiching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Support-Spread `k`-Jump Fourier-Tail Moments, 2-Line Bonami–Beckner, and `IsGapSandwiched`

Unconditionally combines the biased `(ℓ, p)`-peeling moment bounds from
`CslibFrontier.Foundations.BooleanAnalysis.SpreadFourierTail.Peeling` with a direct 2-line
Bonami–Beckner hypercontractivity bound [Bonami1970] [ODonnell2014] at `q = 1/2`, universal
level-1 weight and `τ`-regularity bounds, and additive-degree `IsGapSandwiched` linearization
for thresholds of `r`-support-spread width-`≤ w` signed conjunction families:

1. **Direct 2-line Bonami–Beckner at `q = 1/2` (`expect_fourierTail_half_pow_le_directBBSum`):**
   Applying `BitString.lpNorm_noiseOp_le_lpNorm_two` once to
   `noiseOp √(2m - 1) (fourierTail F (1 / 2) k)` (via `BitString.noiseOp_noiseOp` and
   `BitString.expect_sq_eq_sum_fourierCoeff_sq`) together with the `L^∞ · L¹` spectral bound
   `fourierTail_half_level_l2` yields
   `𝔼 x, fourierTail F (1 / 2) k x ^ (2 * m) ≤ directBBSum w k m r ^ m`,
   where `directBBSum w k m r = ∑ s ∈ Icc k w, C(w, s) * ((2m - 1) / r) ^ s`.
   At `w = k = 2`, this collapses to `((2m - 1) / r) ^ (2m)` for every `r > 0` and `m ≥ 1`
   (`expect_fourierTail_half_pow_le_two_two`).
2. **Universal level-1 weight and `τ`-regularity bounds:**
   For every `r`-support-spread width-`≤ w` family at `q = 1/2`, the degree-1 Fourier weight
   `levelOneWeight F` satisfies `levelOneWeight F ≤ w / r` (`levelOneWeight_le_div_r`) and,
   whenever every linear coefficient is bounded by `τ * √(levelOneWeight F)`,
   `levelOneWeight F ≤ τ ^ 2 * w ^ 2` (`levelOneWeight_le_of_regular`).
3. **Additive-degree `IsGapSandwiched` linearization (`isGapSandwiched_linearized`,
   `isGapSandwiched_normalizedEval_linearized`):**
   Given degree-`d` sandwiches `L₀, U₀` bracketing the `±γ`-shifted low-degree part
   `fourierLow F (1 / 2) k`, subtracting/adding `(fourierTail F (1 / 2) k / γ) ^ (2 * m)` yields
   `IsGapSandwiched (max d (2 * m * w)) (δ + 2 * directBBSum w k m r ^ m / γ ^ (2 * m))` for the
   full threshold `fun x => if θ ≤ normalizedEval F (1 / 2) x then 1 else 0`.
4. **Unified unconditional frontier theorem (`spread_fourier_tail_moments_and_sandwich`):**
   Bundles all biased peeling bounds (`q ≤ 1/2`, `q > 1/2`, monotone `q > 1/2`, anti-monotone
   `q < 1/2`), direct 2-line Bonami–Beckner at `q = 1/2`, and additive-degree `IsGapSandwiched`
   linearization with zero unproven hypotheses.

## Main definitions

* `Cslib.BitString.directBBSum`: direct Bonami–Beckner spectral sum
  `∑ s ∈ Icc k w, C(w, s) * ((2m - 1) / r) ^ s`.
* `Cslib.BitString.levelOneWeight`: degree-1 Fourier weight `W_1` at `q = 1/2`.

## Main results

* `Cslib.BitString.fourierCoeff_fourierTail_half`, `Cslib.BitString.fourierTail_half_level_l2`:
  exact `q = 1/2` Fourier coefficients and weighted level-`L²` spectral bound.
* `Cslib.BitString.expect_fourierTail_half_pow_le_directBBSum`,
  `Cslib.BitString.expect_fourierTail_half_pow_le_two_two`: direct 2-line Bonami–Beckner `2m`-th
  moment bound at `q = 1/2` and its exact `w = k = 2` form.
* `Cslib.BitString.levelOneWeight_le_div_r`, `Cslib.BitString.levelOneWeight_le_of_regular`:
  universal `W_1 ≤ min(w / r, τ^2 * w^2)` bounds at `q = 1/2`.
* `Cslib.BitString.isGapSandwiched_linearized`,
  `Cslib.BitString.isGapSandwiched_normalizedEval_linearized`: additive-degree `IsGapSandwiched`
  linearization.
* `Cslib.BitString.spread_fourier_tail_moments_and_sandwich`: unified unconditional theorem
  covering all `q ∈ (0, 1)` peeling regimes, direct 2-line BB, and `IsGapSandwiched`.

## References

* [A. Bonami, *Étude des coefficients de Fourier des fonctions de `L^p(G)`*][Bonami1970]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

noncomputable section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι] {M w : ℕ} {r : ℝ}

/-- Direct Bonami–Beckner spectral sum `∑_{s=k}^w C(w, s) ((2m - 1) / r)^s` at `q = 1/2`. -/
@[expose] def directBBSum (w k m : ℕ) (r : ℝ) : ℝ :=
  ∑ s ∈ Icc k w, (w.choose s : ℝ) * ((2 * m - 1 : ℝ) / r) ^ s

/-- Exact closed form of `directBBSum` at `w = k = 2`: `((2m - 1) / r) ^ 2`. -/
theorem directBBSum_two_two (m : ℕ) (r : ℝ) :
    directBBSum 2 2 m r = ((2 * m - 1 : ℝ) / r) ^ 2 := by
  simp only [directBBSum, Icc_self, sum_singleton, Nat.choose_self, Nat.cast_one, one_mul]

omit [DecidableEq ι] in
/-- At `q = 1/2`, `∏ v ∈ S, biasedXi (1 / 2) (x v) = (-1) ^ #S * chi ℝ S x`. -/
theorem prod_biasedXi_half (S : Finset ι) (x : ι → Bool) :
    ∏ v ∈ S, biasedXi (1 / 2) (x v) = (-1 : ℝ) ^ #S * chi ℝ S x := by
  rw [chi, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  cases x v <;> norm_num [biasedXi]

/-- Exact formula for the Fourier coefficient of `fourierTail F (1 / 2) k` on `S`. -/
theorem fourierCoeff_fourierTail_half [Fintype ι] {k : ℕ} (F : SpreadFamily ι M w r)
    (S : Finset ι) :
    fourierCoeff (fourierTail F (1 / 2) k) S =
      if k ≤ #S then
        ∑ i ∈ univ.filter (fun i => S ⊆ (F.clauses i).supp),
          (F.clauses i).coeff * (-1 : ℝ) ^ #(S ∩ (F.clauses i).neg) * (-1 : ℝ) ^ #S
      else 0 := by
  have hfun : fourierTail F (1 / 2) k = fun x =>
      ∑ T : Finset ι,
        (if k ≤ #T then
          ∑ i ∈ univ.filter (fun i => T ⊆ (F.clauses i).supp),
            (F.clauses i).coeff * (-1 : ℝ) ^ #(T ∩ (F.clauses i).neg) * (-1 : ℝ) ^ #T
        else 0) * chi ℝ T x := by
    funext x; unfold fourierTail
    have hqhalf : -((1 / 2 : ℝ) / (1 - 1 / 2)) = -1 := by norm_num
    simp_rw [hqhalf, prod_biasedXi_half]
    calc ∑ i, (F.clauses i).coeff * ∑ T ∈ (F.clauses i).supp.powerset.filter (k ≤ #·),
          (-1 : ℝ) ^ #(T ∩ (F.clauses i).neg) * ((-1 : ℝ) ^ #T * chi ℝ T x)
        = ∑ i, ∑ T : Finset ι,
            (if T ⊆ (F.clauses i).supp ∧ k ≤ #T then
              (F.clauses i).coeff * (-1 : ℝ) ^ #(T ∩ (F.clauses i).neg) *
                (-1 : ℝ) ^ #T * chi ℝ T x
            else 0) := by
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum, ← sum_filter]
          refine sum_congr (by ext T; simp only [mem_filter, mem_powerset, mem_univ, true_and])
            fun T _ => by ring
      _ = ∑ T : Finset ι, ∑ i,
            (if T ⊆ (F.clauses i).supp ∧ k ≤ #T then
              (F.clauses i).coeff * (-1 : ℝ) ^ #(T ∩ (F.clauses i).neg) *
                (-1 : ℝ) ^ #T * chi ℝ T x
            else 0) := sum_comm
      _ = _ := by
          refine sum_congr rfl fun T _ => ?_
          by_cases hk : k ≤ #T
          · rw [ite_eq_left hk, sum_mul, ← sum_filter]
            refine sum_congr (by ext i; simp only [mem_filter, mem_univ, true_and, hk, and_true])
              fun _ _ => rfl
          · rw [ite_eq_right hk, zero_mul]
            exact sum_eq_zero fun i _ => by simp only [hk, and_false, ↓reduceIte]
  rw [hfun, fourierCoeff_sum_mul_chi]

/-- Pointwise bound on `|fourierCoeff (fourierTail F (1 / 2) k) S|` by incident clause weights. -/
private theorem abs_fourierCoeff_fourierTail_half_le [Fintype ι] {k : ℕ}
    (F : SpreadFamily ι M w r) (S : Finset ι) :
    |fourierCoeff (fourierTail F (1 / 2) k) S| ≤
      if k ≤ #S then
        ∑ i ∈ univ.filter (fun i => S ⊆ (F.clauses i).supp), |(F.clauses i).coeff|
      else 0 := by
  rw [fourierCoeff_fourierTail_half]
  split_ifs
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, le_rfl]
  · simp only [abs_zero, le_rfl]

/-- Level-`s` `L²` Fourier weight bound at `q = 1/2`: `∑_{#S = s} f̂(S)^2 ≤ C(w, s) * r⁻¹^s`. -/
theorem fourierTail_half_level_sq_le [Fintype ι] {k s : ℕ} (F : SpreadFamily ι M w r)
    (hks : k ≤ s) :
    ∑ S ∈ univ.filter (fun S : Finset ι => #S = s),
        fourierCoeff (fourierTail F (1 / 2) k) S ^ 2 ≤
      (w.choose s : ℝ) * r⁻¹ ^ s := by
  have hr0 : 0 ≤ r⁻¹ ^ s := pow_nonneg (inv_nonneg.2 F.r_pos.le) s
  have hswap :
      ∑ S ∈ univ.filter (fun S : Finset ι => #S = s),
        ∑ i ∈ univ.filter (fun i => S ⊆ (F.clauses i).supp), |(F.clauses i).coeff| =
      ∑ i, |(F.clauses i).coeff| * (#((F.clauses i).supp.powersetCard s) : ℝ) := by
    calc _ = ∑ S ∈ univ.filter (fun S : Finset ι => #S = s),
          ∑ i, (if S ⊆ (F.clauses i).supp then |(F.clauses i).coeff| else 0) :=
          sum_congr rfl fun S _ => by rw [← sum_filter]
      _ = ∑ i, ∑ S ∈ univ.filter (fun S : Finset ι => #S = s),
            (if S ⊆ (F.clauses i).supp then |(F.clauses i).coeff| else 0) := sum_comm
      _ = ∑ i, ∑ _ ∈ (F.clauses i).supp.powersetCard s, |(F.clauses i).coeff| := by
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_filter]
          refine sum_congr ?_ fun _ _ => rfl
          ext S; simp only [mem_filter, mem_univ, true_and, mem_powersetCard, and_comm]
      _ = _ := sum_congr rfl fun i _ => by rw [sum_const, nsmul_eq_mul, mul_comm]
  calc ∑ S ∈ univ.filter (fun S : Finset ι => #S = s),
        fourierCoeff (fourierTail F (1 / 2) k) S ^ 2
      ≤ ∑ S ∈ univ.filter (fun S : Finset ι => #S = s),
          r⁻¹ ^ s * ∑ i ∈ univ.filter (fun i => S ⊆ (F.clauses i).supp), |(F.clauses i).coeff| := by
        refine sum_le_sum fun S hS => ?_
        have hScard : #S = s := (mem_filter.1 hS).2
        have h1 : |fourierCoeff (fourierTail F (1 / 2) k) S| ≤
            ∑ i ∈ univ.filter (fun i => S ⊆ (F.clauses i).supp), |(F.clauses i).coeff| :=
          (abs_fourierCoeff_fourierTail_half_le F S).trans_eq (ite_eq_left (hScard.symm ▸ hks))
        rw [← sq_abs, sq]
        exact mul_le_mul (h1.trans (hScard ▸ F.spread S)) h1 (abs_nonneg _) hr0
    _ = r⁻¹ ^ s * ∑ i, |(F.clauses i).coeff| * (#((F.clauses i).supp.powersetCard s) : ℝ) := by
        rw [← mul_sum, hswap]
    _ ≤ r⁻¹ ^ s * ((w.choose s : ℝ) * 1) := by
        refine mul_le_mul_of_nonneg_left ?_ hr0
        calc ∑ i, |(F.clauses i).coeff| * (#((F.clauses i).supp.powersetCard s) : ℝ)
            ≤ ∑ i, |(F.clauses i).coeff| * (w.choose s : ℝ) := by
              refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              rw [card_powersetCard]
              exact_mod_cast Nat.choose_le_choose s (F.width_le i)
          _ = (w.choose s : ℝ) * ∑ i, |(F.clauses i).coeff| := by rw [← sum_mul, mul_comm]
          _ ≤ (w.choose s : ℝ) * 1 := mul_le_mul_of_nonneg_left F.l1_le_one (Nat.cast_nonneg _)
    _ = (w.choose s : ℝ) * r⁻¹ ^ s := by ring

/-- Weighted `L²` spectral bound for `fourierTail F (1 / 2) k`:
`∑ S, (2m - 1)^#S * fourierCoeff^2 ≤ directBBSum w k m r`. -/
theorem fourierTail_half_level_l2 [Fintype ι] {k m : ℕ} (F : SpreadFamily ι M w r) (hm : 1 ≤ m) :
    ∑ S, ((2 * m : ℝ) - 1) ^ #S * fourierCoeff (fourierTail F (1 / 2) k) S ^ 2 ≤
      directBBSum w k m r := by
  have hm1 : (0 : ℝ) ≤ 2 * m - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hzero : ∀ S : Finset ι, #S ∉ Icc k w → fourierCoeff (fourierTail F (1 / 2) k) S = 0 := by
    intro S hnot
    simp only [mem_Icc, not_and_or, not_le] at hnot
    rw [fourierCoeff_fourierTail_half]
    rcases hnot with hlt | hgt
    · exact ite_eq_right (not_le.2 hlt)
    · split_ifs
      · refine sum_eq_zero fun i hi => ?_
        have := (card_le_card (mem_filter.1 hi).2).trans (F.width_le i)
        omega
      · rfl
  have hfilt :
      ∑ S : Finset ι, ((2 * m : ℝ) - 1) ^ #S * fourierCoeff (fourierTail F (1 / 2) k) S ^ 2 =
      ∑ S ∈ univ.filter (fun S : Finset ι => #S ∈ Icc k w),
        ((2 * m : ℝ) - 1) ^ #S * fourierCoeff (fourierTail F (1 / 2) k) S ^ 2 := by
    refine (sum_subset (subset_univ _) fun S _ hnot => ?_).symm
    simp only [mem_filter, mem_univ, true_and] at hnot
    rw [hzero S hnot]; ring
  rw [hfilt, ← sum_fiberwise_of_maps_to (g := fun S : Finset ι => #S)
    (t := Icc k w) (fun S hS => (mem_filter.1 hS).2), directBBSum]
  refine sum_le_sum fun s hs => ?_
  have hdom : (univ.filter (fun S : Finset ι => #S ∈ Icc k w)).filter (fun S => #S = s) =
      univ.filter (fun S : Finset ι => #S = s) := by
    ext S; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]; intro h; rwa [h]
  rw [hdom, sum_congr rfl fun S hS => by rw [(mem_filter.1 hS).2], ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (fourierTail_half_level_sq_le F (mem_Icc.1 hs).1)
    (pow_nonneg hm1 s)).trans_eq ?_
  rw [div_eq_mul_inv, mul_pow]; ring

/-- **Direct 2-line Bonami–Beckner moment bound at `q = 1/2`** [Bonami1970]:
`𝔼 x, fourierTail F (1 / 2) k x ^ (2 * m) ≤ directBBSum w k m r ^ m`. -/
theorem expect_fourierTail_half_pow_le_directBBSum [Fintype ι] {k m : ℕ}
    (F : SpreadFamily ι M w r) (hm : 1 ≤ m) :
    𝔼 x, fourierTail F (1 / 2) k x ^ (2 * m) ≤ directBBSum w k m r ^ m := by
  have hm2 : (2 : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast show 2 ≤ 2 * m by omega
  let σ := √(((2 * m : ℕ) : ℝ) - 1)
  have hσ : 0 < σ := Real.sqrt_pos.2 (by linarith)
  have h0 := lpNorm_noiseOp_le_lpNorm_two hm2 (inv_nonneg.2 hσ.le) le_rfl
    (noiseOp σ (fourierTail F (1 / 2) k))
  rw [noiseOp_noiseOp, inv_mul_cancel₀ hσ.ne', noiseOp_one] at h0
  have hpw := pow_le_pow_left₀ (lpNorm_nonneg _ _) h0 (2 * m)
  rw [← Real.rpow_natCast, lpNorm_rpow (by positivity), pow_mul, lpNorm_two_sq,
    expect_sq_eq_sum_fourierCoeff_sq] at hpw
  exact (expect_congr rfl fun _ _ => by
    rw [Real.rpow_natCast, pow_mul, ← sq_abs, ← pow_mul]).trans_le
    (hpw.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _)
      ((sum_congr rfl fun S _ => by
        rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm #S, pow_mul,
          Real.sq_sqrt (by linarith)]
        push_cast; rfl).trans_le (fourierTail_half_level_l2 F hm)) m))

/-- Exact `w = k = 2` Bonami–Beckner corollary: for all `r > 0` and `m ≥ 1`,
`𝔼 x, fourierTail F (1 / 2) 2 x ^ (2 * m) ≤ ((2m - 1) / r) ^ (2m)`. -/
theorem expect_fourierTail_half_pow_le_two_two [Fintype ι] {m : ℕ}
    (F : SpreadFamily ι M 2 r) (hm : 1 ≤ m) :
    𝔼 x, fourierTail F (1 / 2) 2 x ^ (2 * m) ≤ ((2 * m - 1 : ℝ) / r) ^ (2 * m) := by
  have h := expect_fourierTail_half_pow_le_directBBSum (k := 2) F hm
  rw [directBBSum_two_two, ← pow_mul] at h
  exact h

/-! ### Universal `q = 1/2` level-1 weight and `τ`-regularity bounds -/

/-- Degree-1 Fourier weight `W_1 = ∑_v f̂({v})^2` of `fourierTail F (1 / 2) 1`. -/
@[expose] def levelOneWeight [Fintype ι] (F : SpreadFamily ι M w r) : ℝ :=
  ∑ v : ι, fourierCoeff (fourierTail F (1 / 2) 1) {v} ^ 2

/-- Universal `L¹` bound on degree-1 Fourier coefficients at `q = 1/2`: `∑_v |f̂({v})| ≤ w`. -/
theorem sum_abs_levelOneCoeff_le [Fintype ι] (F : SpreadFamily ι M w r) :
    ∑ v : ι, |fourierCoeff (fourierTail F (1 / 2) 1) {v}| ≤ (w : ℝ) := by
  have hswap :
      ∑ v : ι, ∑ i ∈ univ.filter (fun i => ({v} : Finset ι) ⊆ (F.clauses i).supp),
          |(F.clauses i).coeff| =
      ∑ i, |(F.clauses i).coeff| * (#(F.clauses i).supp : ℝ) := by
    calc _ = ∑ v : ι, ∑ i, (if v ∈ (F.clauses i).supp then |(F.clauses i).coeff| else 0) :=
            sum_congr rfl fun v _ => by
              rw [← sum_filter]; exact sum_congr (by ext i; simp only [mem_filter, mem_univ,
                true_and, singleton_subset_iff]) fun _ _ => rfl
      _ = ∑ i, ∑ v : ι, (if v ∈ (F.clauses i).supp then |(F.clauses i).coeff| else 0) := sum_comm
      _ = ∑ i, ∑ _ ∈ (F.clauses i).supp, |(F.clauses i).coeff| :=
            sum_congr rfl fun i _ => by
              rw [← sum_filter]; exact sum_congr (by ext v; simp only [mem_filter, mem_univ,
                true_and]) fun _ _ => rfl
      _ = _ := sum_congr rfl fun i _ => by rw [sum_const, nsmul_eq_mul, mul_comm]
  calc ∑ v : ι, |fourierCoeff (fourierTail F (1 / 2) 1) {v}|
      ≤ ∑ v : ι, ∑ i ∈ univ.filter (fun i => ({v} : Finset ι) ⊆ (F.clauses i).supp),
          |(F.clauses i).coeff| := sum_le_sum fun v _ =>
        (abs_fourierCoeff_fourierTail_half_le F {v}).trans_eq
          (ite_eq_left (by simp only [card_singleton, le_rfl]))
    _ = ∑ i, |(F.clauses i).coeff| * (#(F.clauses i).supp : ℝ) := hswap
    _ ≤ ∑ i, |(F.clauses i).coeff| * (w : ℝ) := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (Nat.cast_le.2 (F.width_le i)) (abs_nonneg _)
    _ = (w : ℝ) * ∑ i, |(F.clauses i).coeff| := by rw [← sum_mul, mul_comm]
    _ ≤ (w : ℝ) * 1 := mul_le_mul_of_nonneg_left F.l1_le_one (Nat.cast_nonneg _)
    _ = (w : ℝ) := mul_one _

/-- Universal level-1 weight upper bound `W_1 ≤ w / r` at `q = 1/2`. -/
theorem levelOneWeight_le_div_r [Fintype ι] (F : SpreadFamily ι M w r) :
    levelOneWeight F ≤ (w : ℝ) / r := by
  have hr0 : 0 ≤ r⁻¹ := inv_nonneg.2 F.r_pos.le
  calc levelOneWeight F
      ≤ ∑ v : ι, r⁻¹ * |fourierCoeff (fourierTail F (1 / 2) 1) {v}| := by
        refine sum_le_sum fun v _ => ?_
        have hv : |fourierCoeff (fourierTail F (1 / 2) 1) {v}| ≤ r⁻¹ := by
          have h1 := (abs_fourierCoeff_fourierTail_half_le (k := 1) F {v}).trans_eq
            (ite_eq_left (by simp only [card_singleton, le_rfl]))
          exact h1.trans (by simpa only [card_singleton, pow_one] using F.spread {v})
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
    _ = r⁻¹ * ∑ v : ι, |fourierCoeff (fourierTail F (1 / 2) 1) {v}| := (mul_sum _ _ _).symm
    _ ≤ r⁻¹ * (w : ℝ) := mul_le_mul_of_nonneg_left (sum_abs_levelOneCoeff_le F) hr0
    _ = (w : ℝ) / r := by rw [div_eq_mul_inv, mul_comm]

/-- Universal `τ`-regularity bound on `W_1`: if `|f̂({v})| ≤ τ * √W_1` for every `v`,
then `W_1 ≤ τ ^ 2 * w ^ 2`. -/
theorem levelOneWeight_le_of_regular [Fintype ι] (F : SpreadFamily ι M w r) {τ : ℝ} (hτ : 0 ≤ τ)
    (hreg : ∀ v : ι, |fourierCoeff (fourierTail F (1 / 2) 1) {v}| ≤ τ * √(levelOneWeight F)) :
    levelOneWeight F ≤ τ ^ 2 * (w : ℝ) ^ 2 := by
  have hW0 : 0 ≤ levelOneWeight F := sum_nonneg fun _ _ => sq_nonneg _
  have hmul : levelOneWeight F ≤ τ * √(levelOneWeight F) * (w : ℝ) := by
    calc levelOneWeight F
        ≤ ∑ v : ι, (τ * √(levelOneWeight F)) * |fourierCoeff (fourierTail F (1 / 2) 1) {v}| := by
          refine sum_le_sum fun v _ => ?_
          rw [← sq_abs, sq]
          exact mul_le_mul_of_nonneg_right (hreg v) (abs_nonneg _)
      _ = (τ * √(levelOneWeight F)) * ∑ v : ι, |fourierCoeff (fourierTail F (1 / 2) 1) {v}| :=
          (mul_sum _ _ _).symm
      _ ≤ (τ * √(levelOneWeight F)) * (w : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_abs_levelOneCoeff_le F)
            (mul_nonneg hτ (Real.sqrt_nonneg _))
  rcases hW0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have hsq_pos : 0 < √(levelOneWeight F) := Real.sqrt_pos.2 hpos
    have hsqrt : √(levelOneWeight F) ≤ τ * (w : ℝ) := by
      have h1 : √(levelOneWeight F) * √(levelOneWeight F) ≤ (τ * (w : ℝ)) * √(levelOneWeight F) :=
        by rw [Real.mul_self_sqrt hW0]; linarith
      exact le_of_mul_le_mul_right h1 hsq_pos
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rw [Real.sq_sqrt hW0, mul_pow] at hsq
    exact hsq

/-! ### Additive-degree `IsGapSandwiched` linearization and unified frontier theorem -/

/-- `fourierTail F (1 / 2) k` has polynomial degree at most `w`. -/
theorem fourierTail_half_mem_lowDegree {k : ℕ} (F : SpreadFamily ι M w r) :
    fourierTail F (1 / 2) k ∈ lowDegree ℝ ι w := by
  have hfun : fourierTail F (1 / 2) k =
      ∑ i, (F.clauses i).coeff •
        ∑ S ∈ (F.clauses i).supp.powerset.filter (k ≤ #·),
          (((-1 : ℝ) ^ #(S ∩ (F.clauses i).neg) * (-1 : ℝ) ^ #S) • chi ℝ S) := by
    funext x; unfold fourierTail
    have hqhalf : -((1 / 2 : ℝ) / (1 - 1 / 2)) = -1 := by norm_num
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hqhalf, prod_biasedXi_half]
    exact sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun S _ => by ring)
  rw [hfun]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun S hS =>
    Submodule.smul_mem _ _ ?_)
  have hSw : #S ≤ w := (card_le_card (mem_powerset.1 (mem_filter.1 hS).1)).trans (F.width_le i)
  exact lowDegree_mono hSw (chi_mem_lowDegree S)

/-- Pointwise penalty bracketing for `1[pLow + tail ≥ θ]` via `(tail / γ)^(2m)`. -/
private theorem penalty_bracket_pointwise {m : ℕ} {θ γ p t l u : ℝ} (hγ : 0 < γ)
    (hL : l ≤ if θ + γ ≤ p then 1 else 0) (hU : (if θ - γ ≤ p then 1 else 0) ≤ u) :
    l - (t / γ) ^ (2 * m) ≤ (if θ ≤ p + t then 1 else 0) ∧
    (if θ ≤ p + t then 1 else 0) ≤ u + (t / γ) ^ (2 * m) := by
  have hpen0 : 0 ≤ (t / γ) ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  have hL1 : l ≤ 1 := hL.trans (by split_ifs <;> norm_num)
  have hU0 : 0 ≤ u := (by split_ifs <;> norm_num : (0 : ℝ) ≤ _).trans hU
  by_cases hbig : γ ≤ |t|
  · have hge1 : 1 ≤ (t / γ) ^ (2 * m) := by
      have h1 : 1 ≤ |t / γ| := by rw [abs_div, abs_of_pos hγ]; exact (one_le_div hγ).2 hbig
      have hsq : 1 ≤ (t / γ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (t / γ)]
      rw [pow_mul]; exact one_le_pow₀ hsq
    split_ifs <;> constructor <;> linarith
  · rcases abs_lt.1 (lt_of_not_ge hbig) with ⟨hlo, hhi⟩
    split_ifs with hcond
    · have hU1 : 1 ≤ u := by rwa [ite_eq_left (by linarith : θ - γ ≤ p)] at hU
      exact ⟨by linarith, by linarith⟩
    · have hL0 : l ≤ 0 := by rwa [ite_eq_right (by linarith : ¬ (θ + γ ≤ p))] at hL
      exact ⟨by linarith, by linarith⟩

/-- Additive-degree `IsGapSandwiched` linearization from `directBBSum` at `q = 1/2`. -/
theorem isGapSandwiched_linearized [Fintype ι] {k m d : ℕ} {θ γ δ : ℝ}
    (F : SpreadFamily ι M w r) (hm : 1 ≤ m) (hγ : 0 < γ)
    (pLow L₀ U₀ : (ι → Bool) → ℝ)
    (hL₀_deg : L₀ ∈ lowDegree ℝ ι d) (hU₀_deg : U₀ ∈ lowDegree ℝ ι d)
    (hL₀_le : ∀ x, L₀ x ≤ if θ + γ ≤ pLow x then 1 else 0)
    (hU₀_ge : ∀ x, (if θ - γ ≤ pLow x then 1 else 0) ≤ U₀ x)
    (hgap₀ : 𝔼 x, (U₀ x - L₀ x) ≤ δ) :
    IsGapSandwiched (max d (2 * m * w)) (δ + 2 * directBBSum w k m r ^ m / γ ^ (2 * m))
      (fun x => if θ ≤ pLow x + fourierTail F (1 / 2) k x then 1 else 0) := by
  let tail := fourierTail F (1 / 2) k
  let pen : (ι → Bool) → ℝ := fun x => (tail x / γ) ^ (2 * m)
  have hpen_deg : pen ∈ lowDegree ℝ ι (2 * m * w) := by
    have hpeq : pen = (γ⁻¹ ^ (2 * m)) • (tail ^ (2 * m)) := by
      funext x; simp only [pen, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, div_eq_mul_inv, mul_pow,
        mul_comm]
    rw [hpeq]
    exact Submodule.smul_mem _ _ (pow_mem_lowDegree (fourierTail_half_mem_lowDegree F) (2 * m))
  refine ⟨fun x => L₀ x - pen x,
    Submodule.sub_mem _ (lowDegree_mono (le_max_left d _) hL₀_deg)
      (lowDegree_mono (le_max_right d _) hpen_deg),
    fun x => U₀ x + pen x,
    Submodule.add_mem _ (lowDegree_mono (le_max_left d _) hU₀_deg)
      (lowDegree_mono (le_max_right d _) hpen_deg),
    fun x => penalty_bracket_pointwise hγ (hL₀_le x) (hU₀_ge x), ?_⟩
  have hexp_eq : 𝔼 x, (U₀ x + pen x - (L₀ x - pen x)) =
      𝔼 x, (U₀ x - L₀ x) + 2 * (𝔼 x, tail x ^ (2 * m)) / γ ^ (2 * m) := by
    have hpt : ∀ x, U₀ x + pen x - (L₀ x - pen x) =
        (U₀ x - L₀ x) + (2 / γ ^ (2 * m)) * tail x ^ (2 * m) := fun x => by
      dsimp only [pen]; rw [div_pow]; ring
    simp_rw [hpt]
    rw [expect_add_distrib, ← mul_expect]
    ring
  rw [hexp_eq]
  have hbb := expect_fourierTail_half_pow_le_directBBSum (k := k) F hm
  exact add_le_add hgap₀ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hbb zero_le_two) (by positivity))

/-- Additive-degree `IsGapSandwiched` for the exact normalized threshold `normalizedEval F (1/2)`
by linearizing around `fourierLow F (1 / 2) k`. -/
theorem isGapSandwiched_normalizedEval_linearized [Fintype ι] {k m d : ℕ} {θ γ δ : ℝ}
    (F : SpreadFamily ι M w r) (hm : 1 ≤ m) (hγ : 0 < γ)
    (L₀ U₀ : (ι → Bool) → ℝ)
    (hL₀_deg : L₀ ∈ lowDegree ℝ ι d) (hU₀_deg : U₀ ∈ lowDegree ℝ ι d)
    (hL₀_le : ∀ x, L₀ x ≤ if θ + γ ≤ fourierLow F (1 / 2) k x then 1 else 0)
    (hU₀_ge : ∀ x, (if θ - γ ≤ fourierLow F (1 / 2) k x then 1 else 0) ≤ U₀ x)
    (hgap₀ : 𝔼 x, (U₀ x - L₀ x) ≤ δ) :
    IsGapSandwiched (max d (2 * m * w)) (δ + 2 * directBBSum w k m r ^ m / γ ^ (2 * m))
      (fun x => if θ ≤ normalizedEval F (1 / 2) x then 1 else 0) := by
  have hfun : (fun x => if θ ≤ normalizedEval F (1 / 2) x then (1 : ℝ) else 0) =
      fun x => if θ ≤ fourierLow F (1 / 2) k x + fourierTail F (1 / 2) k x then 1 else 0 := by
    funext x
    rw [normalizedEval_eq_fourierLow_add_fourierTail F (by norm_num) (by norm_num) k x]
  rw [hfun]
  exact isGapSandwiched_linearized F hm hγ (fourierLow F (1 / 2) k) L₀ U₀
    hL₀_deg hU₀_deg hL₀_le hU₀_ge hgap₀

/-- **Canonical Unconditional Frontier Theorem:**
Unifies all four biased `(2 * m * w)`-wise independent `k`-jump peeling regimes (`q ≤ 1/2`,
`1/2 < q`, monotone `u_q^{|U|}` at `1/2 < q`, anti-monotone `(q / (1 - q))^{|U|}` at `q < 1/2`),
direct 2-line Bonami–Beckner hypercontractivity at `q = 1/2`, and additive-degree
`IsGapSandwiched` linearization for `normalizedEval F (1 / 2)`, with zero unproven hypotheses. -/
theorem spread_fourier_tail_moments_and_sandwich [Fintype ι] {k m d : ℕ} {q θ γ δ : ℝ}
    (F : SpreadFamily ι M w r) (hm : 1 ≤ m) (hq0 : 0 < q) (hq1 : q < 1) (hγ : 0 < γ)
    (D : PMF (ι → Bool)) (hD : TWiseBer q (2 * m * w) D)
    (L₀ U₀ : (ι → Bool) → ℝ)
    (hL₀_deg : L₀ ∈ lowDegree ℝ ι d) (hU₀_deg : U₀ ∈ lowDegree ℝ ι d)
    (hL₀_le : ∀ x, L₀ x ≤ if θ + γ ≤ fourierLow F (1 / 2) k x then 1 else 0)
    (hU₀_ge : ∀ x, (if θ - γ ≤ fourierLow F (1 / 2) k x then 1 else 0) ≤ U₀ x)
    (hgap₀ : 𝔼 x, (U₀ x - L₀ x) ≤ δ) :
    (q ≤ 1 / 2 → ∑ x, (D x).toReal * fourierTail F q k x ^ (2 * m) ≤
      peelOp w k ((1 - q) / q / r) ((1 - q) / q / r) (2 * m) 0 0) ∧
    (1 / 2 < q → ∑ x, (D x).toReal * fourierTail F q k x ^ (2 * m) ≤
      peelOp w k (q / (1 - q) / r) (q / (1 - q) / r) (2 * m) 0 0) ∧
    (1 / 2 < q → (∀ i, (F.clauses i).neg = ∅) →
      ∑ x, (D x).toReal * fourierTail F q k x ^ (2 * m) ≤
        peelOp w k ((1 - q) / q / r) (1 / r) (2 * m) 0 0) ∧
    (q < 1 / 2 → (∀ i, (F.clauses i).pos = ∅) →
      ∑ x, (D x).toReal * fourierTail F q k x ^ (2 * m) ≤
        peelOp w k (q / (1 - q) / r) (1 / r) (2 * m) 0 0) ∧
    (𝔼 x, fourierTail F (1 / 2) k x ^ (2 * m) ≤ directBBSum w k m r ^ m) ∧
    IsGapSandwiched (max d (2 * m * w)) (δ + 2 * directBBSum w k m r ^ m / γ ^ (2 * m))
      (fun x => if θ ≤ normalizedEval F (1 / 2) x then 1 else 0) :=
  ⟨fun hq => expect_fourierTail_pow_le_of_le_half F hq0 hq D hD,
   fun hq => expect_fourierTail_pow_le_of_gt_half F hq hq1 D hD,
   fun hq hmon => expect_fourierTail_pow_le_monotone_gt_half F hq hq1 hmon D hD,
   fun hq hanti => expect_fourierTail_pow_le_antimonotone_lt_half F hq0 hq hanti D hD,
   expect_fourierTail_half_pow_le_directBBSum F hm,
   isGapSandwiched_normalizedEval_linearized F hm hγ L₀ U₀ hL₀_deg hU₀_deg hL₀_le hU₀_ge hgap₀⟩

end Cslib.BitString
