/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Combinatorics.Additive.TorusBohrSet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Explicit-Constant Kelley–Meka / Bloom–Sisask Exponent-`1/9` Quasipolynomial Roth Theorem

This module proves an explicit-constant (zero `O(·)` constants) version of the quasipolynomial
Kelley–Meka / Bloom–Sisask upper bound on sets without nontrivial three-term arithmetic
progressions (`ThreeAPFree`), uniformly on `Fin n → ZMod M` for every `n : ℕ` and every odd
`M : ℕ` (prime or composite), specialized to cyclic groups `ZMod M`, and lifted to every initial
segment `Finset.range N` and Mathlib's `rothNumberNat N` for all `N : ℕ`.

## Main results

* `Cslib.Combinatorics.Additive.logb_card_lt_kelleyMeka_of_threeAPFree`:
  `log₂(M ^ n) < 2 ^ 117 * (log₂(2 * M ^ n / |A|)) ^ 9` for nonempty `ThreeAPFree A`.
* `Cslib.Combinatorics.Additive.card_le_kelleyMeka_of_threeAPFree_pi`:
  `|A| ≤ 2 * M ^ n * 2 ^ (-(2 ^ (-13) * (log₂(M ^ n)) ^ (1 / 9)))`.
* `Cslib.Combinatorics.Additive.card_le_kelleyMeka_of_threeAPFree_zmod`:
  `|A| ≤ 2 * M * 2 ^ (-(2 ^ (-13) * (log₂ M) ^ (1 / 9)))` on `ZMod M` for odd `M`.
* `Cslib.Combinatorics.Additive.card_le_kelleyMeka_of_threeAPFree`:
  `|A| ≤ 4 * N * 2 ^ (-(2 ^ (-13) * (log₂ N) ^ (1 / 9)))` for every `A ⊆ Finset.range N`.
* `Cslib.Combinatorics.Additive.rothNumberNat_le_kelleyMeka`:
  `rothNumberNat N ≤ 4 * N * 2 ^ (-(2 ^ (-13) * (log₂ N) ^ (1 / 9)))` for every `N : ℕ`.

## Proof architecture

The proof is completely self-contained over Mathlib (`100%` standard Lean axioms) and proceeds in
six self-contained stages over `G := Fin n → ZMod M` (odd `M ≥ 3`, `n ≥ 1`):

1. **Bourgain regular Bohr sets**: symmetry, subadditivity, exact `2`-dilation via `halfG`,
   Dirichlet pigeonhole volume lower bound `|G| · (ρ / 2) ^ d`, `4 ^ d` doubling bound,
   existence of regular scales via minimal finite interval subcovers, and translation symmetric
   difference `|B Δ (B + y)| ≤ 200 d η |B|`.
2. **Three-scale alignment and shift-before-Hölder lifting**: reduces `ThreeAPFree` to either an
   immediate density increment on a regular sub-Bohr set or an `L^{p₁}` lower bound
   `‖f₂ *_{B₂} f₂‖_{L^{p₁}(R₁ × R₂)} > 1 / 2` with zero `L²` radius loss.
3. **Exact local spectral positivity and repaired binomial unbalancing**: proves
   `𝔼_{r, r' ∈ R}[(g ∘_{B₂} g)(r - r') ^ q] ≥ 0` for all `q : ℕ` (odd and even) and lifts via
   the positive shift `0 < 3 / 56 ≤ 9 / 8 + (f₂ ∘ f₂)(z) ≤ (a₂ ∘ a₂)(z) + 1 / 4` and Minkowski
   to `‖a₂ ∘_{B₂} a₂‖_{L^{p₂}(R × R)} > 17 / 16` at `p₂ = 8 p₁`.
4. **Local dependent random choice (sifting)**: finds dense `S ⊆ R` with
   `> 127 / 128` of pairs `(s, s') ∈ S²` landing in the heavy set `{z : (a₂ ∘ a₂)(z) > 33 / 32}`.
5. **Sub-Gaussian Khintchine and `k₂`-fold local Croot–Sisask almost-periodicity**: extracts
   `T₀ ⊆ R'` and `z₀ ∈ G` with `𝔼_{t, t' ∈ T₀^{k₂}}[(a₂ ∘ a₂)(z₀ + ∑ t - ∑ t')] > 1 + 1 / 128`.
6. **Smoothed Riesz-product local Chang and Bohr density increment**: convolves
   `W := μ_{R⁺} *_G μ_{B₁}^{(2 q)}` to eliminate all `2 ^ d` and factorial losses, bounds maximal
   `θ`-dissociated subsets of the large spectrum `Δ` via `log (1 + u) ≥ u - u ^ 2` on
   `[-1 / 4, 1 / 4]`, and extracts a `(1 + 2 ^ (-22))`-factor density increment on a regular Bohr
   set of rank `d + O(L ^ 6)` and log-radius drop `O(L)`, iterating to the `2 ^ 117 · L₀ ^ 9`
   threshold.

## Scope and complementary regimes

* **Explicit constants and self-contained proof:** The closed-form constants `2 ^ 117`
  (`= (2 ^ 13) ^ 9`) and `2 ^ (-13)`, plus the self-contained smoothed Riesz-product local Chang
  step, are derived directly over Mathlib; internal theorem/page locators in the literature below
  were not verified offline.
* **Complementary regime vs. polynomial-method cap-set bounds:** For a fixed small odd prime `p`
  and large dimension `n`, the Ellenberg–Gijswijt slice-rank cap-set bound `O(((23 / 25) p) ^ n)`
  is exponentially stronger than any quasipolynomial bound. Conversely, at `n = 1` (`ZMod p`),
  cap-set bounds are vacuous (`> p`), whereas `card_le_kelleyMeka_of_threeAPFree_zmod` is
  strictly `< M` for `log₂ M ≥ 2 ^ 126`, applies uniformly to composite odd `M`, and yields
  `rothNumberNat N < N` for `log₂ N ≥ 2 ^ 135` (matching Behrend's `N · 2 ^ (-O((log₂ N) ^ (1/2)))`
  up to the exponent `1 / 9` vs. `1 / 2`).

## References

Internal theorem/page locators in the literature below were not verified offline:

* Z. Kelley and R. Meka, *Strong bounds for 3-progressions*, FOCS 2023 (arXiv:2302.05537).
* T. F. Bloom and O. Sisask, *An improvement to the Kelley–Meka bounds on three-term arithmetic
  progressions*, 2023 (arXiv:2309.02353).
* T. Sanders, *On Roth's theorem on progressions*, Annals of Mathematics 174 (2011).
* J. Bourgain, *On triples in arithmetic progression*, GAFA 9 (1999).
-/

namespace Cslib.Combinatorics.Additive

namespace KelleyMekaInternal

open Finset Real TorusBohr

/-! ### Section 0: Analytic, Combinatorial, and `Lᵖ` Helpers -/

lemma log_one_add_ge_sub_sq {u : ℝ} (hlo : -(1 / 4 : ℝ) ≤ u) (hhi : u ≤ 1 / 4) :
    u - u ^ 2 ≤ Real.log (1 + u) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2)
  have hderiv : ∀ t ∈ Set.Ioi (-1 : ℝ),
      HasDerivAt g (t * (1 + 2 * t) / (1 + t)) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by
      have : -1 < t := ht
      linarith
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t :=
      (hasDerivAt_id t).const_add 1
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using h1.log ht1
    have hpoly : HasDerivAt (fun x : ℝ => x - x ^ 2) (1 - 2 * t) t := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      exact (hasDerivAt_id t).sub hsq
    have hsub := hlog.sub hpoly
    convert hsub using 1
    field_simp [ht1]
    ring
  have hg0 : g 0 = 0 := by simp [g]
  have hcont {a b : ℝ} (ha : (-1 : ℝ) < a) : ContinuousOn g (Set.Icc a b) := fun t ht =>
    (hderiv t (Set.mem_Ioi.mpr (by linarith [ht.left]))).continuousAt.continuousWithinAt
  have hdiff {a b : ℝ} (ha : (-1 : ℝ) < a) : DifferentiableOn ℝ g (interior (Set.Icc a b)) :=
    fun t ht => by
      rw [interior_Icc] at ht
      exact (hderiv t (Set.mem_Ioi.mpr
        (by linarith [ht.left]))).differentiableAt.differentiableWithinAt
  have hle : g 0 ≤ g u := by
    rcases le_or_gt 0 u with hu | hu
    · have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 4)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4)) (hcont (by norm_num))
          (hdiff (by norm_num)) fun t ht => by
            rw [interior_Icc] at ht
            rw [(hderiv t (Set.mem_Ioi.mpr (by linarith [ht.left]))).deriv]
            have ht0 : 0 ≤ t := ht.left.le; positivity
      exact hmono ⟨le_rfl, by norm_num⟩ ⟨hu, hhi⟩ hu
    · have hanti : AntitoneOn g (Set.Icc (-(1 / 4) : ℝ) 0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 4)) 0) (hcont (by norm_num))
          (hdiff (by norm_num)) fun t ht => by
            rw [interior_Icc] at ht
            rw [(hderiv t (Set.mem_Ioi.mpr (by linarith [ht.left]))).deriv]
            exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [ht.left, ht.right])
              (by linarith [ht.left])
      exact hanti ⟨hlo, hu.le⟩ ⟨by norm_num, le_rfl⟩ hu.le
  dsimp only [g] at hle hg0
  linarith

lemma logb_two_lt_self {x : ℝ} (hx : 0 < x) : Real.logb 2 x < x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hhalf : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hlogx : Real.log x = Real.log (x / 2) + Real.log 2 := by
    rw [Real.log_div hx.ne' (by norm_num)]
    ring
  rw [Real.logb, div_lt_iff₀ hlog2_pos]
  nlinarith

lemma eight_pow_le_choose_eight_mul (m : ℕ) : 8 ^ m ≤ (8 * m).choose m := by
  have hfact_pos : 0 < m.factorial := Nat.factorial_pos m
  refine Nat.le_of_mul_le_mul_right ?_ hfact_pos
  rw [mul_comm ((8 * m).choose m), ← Nat.descFactorial_eq_factorial_mul_choose]
  rw [Nat.descFactorial_eq_prod_range]
  have hprod : 8 ^ m * m.factorial = ∏ i ∈ range m, (8 * (m - i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, card_range]
    congr 1
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  rw [hprod]
  refine Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i hi => ?_
  have hi' : i < m := mem_range.mp hi
  omega

lemma holder_avg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f g : ι → ℝ)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    (1 / (s.card : ℝ)) * ∑ i ∈ s, f i * g i ≤
      ((1 / (s.card : ℝ)) * ∑ i ∈ s, |f i| ^ p) ^ (1 / p) *
        ((1 / (s.card : ℝ)) * ∑ i ∈ s, |g i| ^ q) ^ (1 / q) := by
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hinner := Real.inner_le_Lp_mul_Lq s f g hpq
  have hp : 0 < p := hpq.pos
  have hq : 0 < q := hpq.symm.pos
  have hsum : 1 / p + 1 / q = 1 := by
    simpa [one_div] using hpq.inv_add_inv_eq_one
  have hf_nn : 0 ≤ ∑ i ∈ s, |f i| ^ p := sum_nonneg fun _ _ => by positivity
  have hg_nn : 0 ≤ ∑ i ∈ s, |g i| ^ q := sum_nonneg fun _ _ => by positivity
  rw [Real.mul_rpow (by positivity) hf_nn, Real.mul_rpow (by positivity) hg_nn]
  have hcoeff : (1 / (s.card : ℝ)) ^ (1 / p) * (1 / (s.card : ℝ)) ^ (1 / q) =
      1 / (s.card : ℝ) := by
    rw [← Real.rpow_add (by positivity), hsum, Real.rpow_one]
  calc
    (1 / (s.card : ℝ)) * ∑ i ∈ s, f i * g i
      ≤ (1 / (s.card : ℝ)) * ((∑ i ∈ s, |f i| ^ p) ^ (1 / p) *
          (∑ i ∈ s, |g i| ^ q) ^ (1 / q)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = ((1 / (s.card : ℝ)) ^ (1 / p) * (∑ i ∈ s, |f i| ^ p) ^ (1 / p)) *
          ((1 / (s.card : ℝ)) ^ (1 / q) * (∑ i ∈ s, |g i| ^ q) ^ (1 / q)) := by
        conv_lhs => rw [← hcoeff]
        ring

lemma rpow_inv_mul_holder {α p q : ℝ} (hα : 0 < α) (hpq : p.HolderConjugate q) :
    (α⁻¹ ^ q * α) ^ (1 / q) = (1 / α) ^ (1 / p) := by
  have hq : 0 < q := hpq.symm.pos
  have hinv_nn : (0 : ℝ) ≤ α⁻¹ := inv_nonneg.mpr hα.le
  rw [Real.mul_rpow (Real.rpow_nonneg hinv_nn q) hα.le,
    ← Real.rpow_mul hinv_nn, mul_one_div_cancel hq.ne', Real.rpow_one]
  have h1 : α⁻¹ = α ^ (-1 : ℝ) := (Real.rpow_neg_one α).symm
  have hconj : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  have hexp : (-1 : ℝ) + 1 / q = -(1 / p) := by linarith
  calc
    α⁻¹ * α ^ (1 / q) = α ^ (-1 : ℝ) * α ^ (1 / q) := by rw [h1]
    _ = α ^ ((-1 : ℝ) + 1 / q) := (Real.rpow_add hα (-1) (1 / q)).symm
    _ = α ^ (-(1 / p)) := by rw [hexp]
    _ = (α ^ (-1 : ℝ)) ^ (1 / p) := by rw [← Real.rpow_mul hα.le]; ring_nf
    _ = (1 / α) ^ (1 / p) := by rw [← h1, ← one_div]

lemma rpow_one_div_le_sqrt_two {α : ℝ} (hα_pos : 0 < α) (hα_le1 : α ≤ 1) :
    let p : ℕ := 2 * Nat.ceil (Real.logb 2 (2 / α))
    2 ≤ p ∧ (1 / α) ^ (1 / (p : ℝ)) ≤ Real.sqrt 2 := by
  dsimp only
  set p : ℕ := 2 * Nat.ceil (Real.logb 2 (2 / α))
  have hp_ge2 : 2 ≤ p := by
    have h2div : (2 : ℝ) ≤ 2 / α := by rw [le_div_iff₀ hα_pos]; linarith
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (2 / α) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2div
    have hceil1 : 1 ≤ Nat.ceil (Real.logb 2 (2 / α)) := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hle := Nat.le_ceil (Real.logb 2 (2 / α))
      rw [h0, Nat.cast_zero] at hle
      linarith)
    omega
  refine ⟨hp_ge2, ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.sqrt_eq_rpow]
  have hα_ge : 1 / α ≤ (2 : ℝ) ^ ((p : ℝ) / 2) := by
    have hceil : Real.logb 2 (2 / α) ≤ (Nat.ceil (Real.logb 2 (2 / α)) : ℝ) := Nat.le_ceil _
    have hphalf : (p : ℝ) / 2 = (Nat.ceil (Real.logb 2 (2 / α)) : ℝ) := by
      dsimp only [p]; push_cast; ring
    rw [hphalf]
    have h2div : 2 / α ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (2 / α)) : ℝ) := by
      have h1 : 2 / α = (2 : ℝ) ^ Real.logb 2 (2 / α) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      conv_lhs => rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
    have h12 : 1 / α ≤ 2 / α := by rw [div_le_div_iff₀ hα_pos hα_pos]; linarith
    exact h12.trans h2div
  calc
    (1 / α) ^ (1 / (p : ℝ))
      ≤ ((2 : ℝ) ^ ((p : ℝ) / 2)) ^ (1 / (p : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hα_ge (by positivity)
    _ = (2 : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        rw [div_mul_div_comm, mul_one, mul_comm 2 (p : ℝ), div_mul_eq_div_div, div_self hp_pos.ne']

lemma minkowski_avg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f g : ι → ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    ((1 / (s.card : ℝ)) * ∑ i ∈ s, |f i + g i| ^ p) ^ (1 / p) ≤
      ((1 / (s.card : ℝ)) * ∑ i ∈ s, |f i| ^ p) ^ (1 / p) +
        ((1 / (s.card : ℝ)) * ∑ i ∈ s, |g i| ^ p) ^ (1 / p) := by
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hlp := Real.Lp_add_le s f g hp
  have hc_nn : (0 : ℝ) ≤ 1 / (s.card : ℝ) := by positivity
  have h1 : 0 ≤ ∑ i ∈ s, |f i + g i| ^ p := sum_nonneg fun _ _ => by positivity
  have h2 : 0 ≤ ∑ i ∈ s, |f i| ^ p := sum_nonneg fun _ _ => by positivity
  have h3 : 0 ≤ ∑ i ∈ s, |g i| ^ p := sum_nonneg fun _ _ => by positivity
  rw [Real.mul_rpow hc_nn h1, Real.mul_rpow hc_nn h2, Real.mul_rpow hc_nn h3, ← mul_add]
  exact mul_le_mul_of_nonneg_left hlp (by positivity)

lemma power_mean_mono {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    ((1 / (s.card : ℝ)) * ∑ i ∈ s, f i ^ p) ^ (1 / (p : ℝ)) ≤
      ((1 / (s.card : ℝ)) * ∑ i ∈ s, f i ^ q) ^ (1 / (q : ℝ)) := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqp_gt : (1 : ℝ) < (q : ℝ) / (p : ℝ) := by
    rw [one_lt_div hp_pos]
    exact_mod_cast hlt
  let r : ℝ := (q : ℝ) / (p : ℝ)
  let r' : ℝ := (q : ℝ) / ((q : ℝ) - (p : ℝ))
  have hrr' : r.HolderConjugate r' := by
    refine Real.holderConjugate_iff.mpr ⟨hqp_gt, ?_⟩
    have hsub : (q : ℝ) - (p : ℝ) ≠ 0 := by
      have : (p : ℝ) < (q : ℝ) := by exact_mod_cast hlt
      linarith
    dsimp only [r, r']
    field_simp [hq_pos.ne', hp_pos.ne', hsub]
    ring
  have hhold := holder_avg hs (fun i => f i ^ p) (fun _ => (1 : ℝ)) hrr'
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hones : ((1 / (s.card : ℝ)) * ∑ _i ∈ s, |(1 : ℝ)| ^ r') ^ (1 / r') = 1 := by
    simp only [abs_one, Real.one_rpow, sum_const, nsmul_eq_mul, mul_one,
      one_div_mul_cancel hcard.ne', Real.one_rpow]
  rw [hones, mul_one] at hhold
  have hlhs : ∑ i ∈ s, f i ^ p * 1 = ∑ i ∈ s, f i ^ p := by
    refine sum_congr rfl fun _ _ => mul_one _
  have hrhs : ∑ i ∈ s, |f i ^ p| ^ r = ∑ i ∈ s, f i ^ q := by
    refine sum_congr rfl fun i hi => ?_
    have hfi : 0 ≤ f i := hf i hi
    rw [abs_of_nonneg (pow_nonneg hfi p), ← Real.rpow_natCast (f i) p,
      ← Real.rpow_mul hfi]
    have hexp : (p : ℝ) * r = (q : ℝ) := by
      dsimp only [r]
      field_simp [hp_pos.ne']
    rw [hexp, Real.rpow_natCast]
  rw [hlhs, hrhs] at hhold
  have hsum_nn : 0 ≤ (1 / (s.card : ℝ)) * ∑ i ∈ s, f i ^ p := by
    refine mul_nonneg (by positivity) (sum_nonneg fun i hi => pow_nonneg (hf i hi) p)
  have hsumq_nn : 0 ≤ (1 / (s.card : ℝ)) * ∑ i ∈ s, f i ^ q := by
    refine mul_nonneg (by positivity) (sum_nonneg fun i hi => pow_nonneg (hf i hi) q)
  have hpow := Real.rpow_le_rpow hsum_nn hhold (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
  rw [← Real.rpow_mul hsumq_nn] at hpow
  have hmul : 1 / r * (1 / (p : ℝ)) = 1 / (q : ℝ) := by
    dsimp only [r]
    field_simp [hp_pos.ne', hq_pos.ne']
  rwa [hmul] at hpow

lemma jensen_pow_avg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ)
    {p : ℕ} (hp : 1 ≤ p) :
    |((1 / (s.card : ℝ)) * ∑ i ∈ s, f i)| ^ p ≤
      (1 / (s.card : ℝ)) * ∑ i ∈ s, |f i| ^ p := by
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hmono := power_mean_mono hs (f := fun i => |f i|) (fun _ _ => abs_nonneg _)
    (le_refl 1) hp
  simp only [pow_one, Nat.cast_one, div_one, Real.rpow_one] at hmono
  have habs : |((1 / (s.card : ℝ)) * ∑ i ∈ s, f i)| ≤
      (1 / (s.card : ℝ)) * ∑ i ∈ s, |f i| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (s.card : ℝ))]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs f s) (by positivity)
  have hle : |((1 / (s.card : ℝ)) * ∑ i ∈ s, f i)| ≤
      ((1 / (s.card : ℝ)) * ∑ i ∈ s, |f i| ^ p) ^ (1 / (p : ℝ)) :=
    habs.trans hmono
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hle p
  have hrhs_nn : 0 ≤ (1 / (s.card : ℝ)) * ∑ i ∈ s, |f i| ^ p := by
    refine mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrhs_eq : (((1 / (s.card : ℝ)) * ∑ i ∈ s, |f i| ^ p) ^ (1 / (p : ℝ))) ^ p =
      (1 / (s.card : ℝ)) * ∑ i ∈ s, |f i| ^ p := by
    rw [← Real.rpow_natCast _ p, ← Real.rpow_mul hrhs_nn,
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  rwa [hrhs_eq] at hpow

lemma cosh_ge_term (x : ℝ) (q : ℕ) :
    x ^ (2 * q) / ((2 * q).factorial : ℝ) ≤ Real.cosh x := by
  refine le_hasSum (Real.hasSum_cosh x) q fun n _ => ?_
  have hsq : 0 ≤ x ^ (2 * n) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg x) n
  positivity

lemma avg_cosh_signs {K : ℕ} (w : Fin K → ℝ) :
    (1 / (2 : ℝ) ^ K) *
        ∑ ε : Fin K → Bool, Real.cosh (∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * w j) =
      ∏ j : Fin K, Real.cosh (w j) := by
  have hexp_pos :
      ∑ ε : Fin K → Bool, Real.exp (∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * w j) =
        (2 : ℝ) ^ K * ∏ j : Fin K, Real.cosh (w j) := by
    calc
      ∑ ε : Fin K → Bool, Real.exp (∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * w j)
        = ∑ ε : Fin K → Bool, ∏ j : Fin K,
            Real.exp ((if ε j then (1 : ℝ) else -1) * w j) := by
            refine sum_congr rfl fun ε _ => Real.exp_sum _ _
      _ = ∏ j : Fin K, ∑ b : Bool,
            Real.exp ((if b then (1 : ℝ) else -1) * w j) := by
            exact (Fintype.prod_sum
              (fun (j : Fin K) (b : Bool) =>
                Real.exp ((if b then (1 : ℝ) else -1) * w j))).symm
      _ = ∏ j : Fin K, (2 * Real.cosh (w j)) := by
            refine prod_congr rfl fun j _ => ?_
            rw [Fintype.sum_bool]
            simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul, Real.cosh_eq]
            ring
      _ = (2 : ℝ) ^ K * ∏ j : Fin K, Real.cosh (w j) := by
            rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hexp_neg :
      ∑ ε : Fin K → Bool, Real.exp (-(∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * w j)) =
        (2 : ℝ) ^ K * ∏ j : Fin K, Real.cosh (w j) := by
    let notEquiv : Bool ≃ Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩
    have hbij :
        ∑ ε : Fin K → Bool,
            Real.exp (-(∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * w j)) =
          ∑ ε : Fin K → Bool,
            Real.exp (∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * w j) := by
      refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => notEquiv) _ _ fun ε => ?_
      congr 1
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      cases h : ε j <;> simp [notEquiv, h]
    rw [hbij, hexp_pos]
  have hcosh_sum :
      ∑ ε : Fin K → Bool, Real.cosh (∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * w j) =
        ((∑ ε : Fin K → Bool,
            Real.exp (∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * w j)) +
          (∑ ε : Fin K → Bool,
            Real.exp (-(∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * w j)))) / 2 := by
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl fun ε _ => Real.cosh_eq _
  rw [hcosh_sum, hexp_pos, hexp_neg]
  have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
  field_simp [h2K]
  ring

lemma subgaussian_khintchine {K q : ℕ} (hK : 1 ≤ K) (hq : 1 ≤ q) {v : Fin K → ℝ}
    (hv : ∀ j, |v j| ≤ 1) :
    (1 / (2 : ℝ) ^ K) *
        ∑ ε : Fin K → Bool, (∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * v j) ^ (2 * q) ≤
      (6 * (q : ℝ) * (K : ℝ)) ^ q := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  set lam : ℝ := Real.sqrt (2 * (q : ℝ) / (K : ℝ))
  have hlam_sq : lam ^ 2 = 2 * (q : ℝ) / (K : ℝ) := Real.sq_sqrt (by positivity)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hstep1 :
      (lam ^ (2 * q) / ((2 * q).factorial : ℝ)) *
          ((1 / (2 : ℝ) ^ K) *
            ∑ ε : Fin K → Bool,
              (∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * v j) ^ (2 * q)) ≤
        Real.exp (q : ℝ) := by
    have hpt :
        ∀ ε : Fin K → Bool,
          (lam ^ (2 * q) / ((2 * q).factorial : ℝ)) *
              (∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * v j) ^ (2 * q) ≤
            Real.cosh (∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * (lam * v j)) := by
      intro ε
      have hmul :
          ∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * (lam * v j) =
            lam * ∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * v j := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => by ring
      rw [hmul, div_mul_eq_mul_div, ← mul_pow]
      exact cosh_ge_term _ q
    have havg :
        (lam ^ (2 * q) / ((2 * q).factorial : ℝ)) *
            ((1 / (2 : ℝ) ^ K) *
              ∑ ε : Fin K → Bool,
                (∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * v j) ^ (2 * q)) ≤
          ∏ j : Fin K, Real.cosh (lam * v j) := by
      rw [← avg_cosh_signs (fun j => lam * v j), mul_left_comm, mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun ε _ => hpt ε) (by positivity)
    have hprod :
        ∏ j : Fin K, Real.cosh (lam * v j) ≤ Real.exp (q : ℝ) := by
      calc
        ∏ j : Fin K, Real.cosh (lam * v j)
          ≤ ∏ _j : Fin K, Real.exp (lam ^ 2 / 2) := by
              refine prod_le_prod₀ (fun j _ => (Real.cosh_pos _).le) fun j _ => ?_
              refine (Real.cosh_le_exp_half_sq (lam * v j)).trans ?_
              refine Real.exp_le_exp.mpr ?_
              have hvsq : (v j) ^ 2 ≤ 1 := by
                have hbv := abs_le.mp (hv j)
                nlinarith [hbv.left, hbv.right]
              have : (lam * v j) ^ 2 = lam ^ 2 * (v j) ^ 2 := mul_pow _ _ _
              rw [this]
              nlinarith [sq_nonneg lam]
        _ = (Real.exp (lam ^ 2 / 2)) ^ K := by
              rw [prod_const, card_univ, Fintype.card_fin]
        _ = Real.exp ((K : ℝ) * (lam ^ 2 / 2)) := by
              rw [← Real.exp_natCast_mul]
        _ = Real.exp (q : ℝ) := by
              congr 1
              rw [hlam_sq]
              field_simp [hK_pos.ne']
    exact havg.trans hprod
  have hfact_pos : (0 : ℝ) < ((2 * q).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcoeff_pos : (0 : ℝ) < lam ^ (2 * q) / ((2 * q).factorial : ℝ) := by positivity
  have hstep2 :
      (1 / (2 : ℝ) ^ K) *
          ∑ ε : Fin K → Bool, (∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * v j) ^ (2 * q) ≤
        ((2 * q).factorial : ℝ) / lam ^ (2 * q) * Real.exp (q : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hstep1
      (by positivity : (0 : ℝ) ≤ ((2 * q).factorial : ℝ) / lam ^ (2 * q))
    have hcancel :
        ((2 * q).factorial : ℝ) / lam ^ (2 * q) *
          (lam ^ (2 * q) / ((2 * q).factorial : ℝ)) = 1 := by
      field_simp [hfact_pos.ne', (pow_pos hlam_pos (2 * q)).ne']
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  have hfact_le : ((2 * q).factorial : ℝ) ≤ ((2 * q : ℕ) : ℝ) ^ (2 * q) := by
    exact_mod_cast Nat.factorial_le_pow (2 * q)
  have hlam2q : lam ^ (2 * q) = (2 * (q : ℝ) / (K : ℝ)) ^ q := by
    rw [pow_mul, hlam_sq]
  have hexpq : Real.exp (q : ℝ) = (Real.exp 1) ^ q := by
    rw [← Real.exp_natCast_mul, mul_one]
  refine hstep2.trans ?_
  calc
    ((2 * q).factorial : ℝ) / lam ^ (2 * q) * Real.exp (q : ℝ)
      ≤ ((2 * (q : ℝ)) ^ (2 * q)) / (2 * (q : ℝ) / (K : ℝ)) ^ q * (Real.exp 1) ^ q := by
          rw [hlam2q, hexpq]
          have hfact_le' : ((2 * q).factorial : ℝ) ≤ (2 * (q : ℝ)) ^ (2 * q) := by
            simpa [Nat.cast_mul, Nat.cast_ofNat] using hfact_le
          gcongr
    _ = (2 * Real.exp 1 * (q : ℝ) * (K : ℝ)) ^ q := by
          rw [pow_mul, ← div_pow, ← mul_pow]
          congr 1
          field_simp [hq_pos.ne', hK_pos.ne']
    _ ≤ (6 * (q : ℝ) * (K : ℝ)) ^ q := by
          refine pow_le_pow_left₀ (by positivity) ?_ q
          have he : Real.exp 1 < 3 := Real.exp_one_lt_three
          have hqK : (0 : ℝ) < (q : ℝ) * (K : ℝ) := by positivity
          nlinarith

/-! ### Section 1: Group Structure, Torus Norm, Characters, and Fourier Analysis -/

def halfMod (M : ℕ) : ZMod M := (((M + 1) / 2 : ℕ) : ZMod M)

lemma two_mul_halfMod {M : ℕ} (hodd : Odd M) : (2 : ZMod M) * halfMod M = 1 := by
  obtain ⟨k, rfl⟩ := hodd
  dsimp only [halfMod]
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [hdiv]
  have hcast : (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) =
      (((2 * k + 1) + 1 : ℕ) : ZMod (2 * k + 1)) := by
    push_cast
    ring
  rw [hcast, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

def halfG {n M : ℕ} (x : Vec n M) : Vec n M := fun i => halfMod M * x i

def twiceG {n M : ℕ} (x : Vec n M) : Vec n M := x + x

lemma halfG_add {n M : ℕ} (x y : Vec n M) : halfG (x + y) = halfG x + halfG y := by
  ext i; simp only [halfG, Pi.add_apply, mul_add]

lemma halfG_neg {n M : ℕ} (x : Vec n M) : halfG (-x) = -halfG x := by
  ext i; simp only [halfG, Pi.neg_apply, mul_neg]

lemma halfG_twiceG {n M : ℕ} (hodd : Odd M) (x : Vec n M) : halfG (twiceG x) = x := by
  ext i
  simp only [halfG, twiceG, Pi.add_apply]
  have h2 : x i + x i = 2 * x i := (two_mul (x i)).symm
  rw [h2, ← mul_assoc, mul_comm (halfMod M) 2, two_mul_halfMod hodd, one_mul]

lemma twiceG_halfG {n M : ℕ} (hodd : Odd M) (x : Vec n M) : twiceG (halfG x) = x := by
  ext i
  simp only [halfG, twiceG, Pi.add_apply]
  have h2 : halfMod M * x i + halfMod M * x i = (2 * halfMod M) * x i := by ring
  rw [h2, two_mul_halfMod hodd, one_mul]

def twiceEquiv {n M : ℕ} (hodd : Odd M) : Vec n M ≃ Vec n M where
  toFun := twiceG
  invFun := halfG
  left_inv := halfG_twiceG hodd
  right_inv := twiceG_halfG hodd

lemma halfG_injective {n M : ℕ} (hodd : Odd M) : Function.Injective (halfG (n := n) (M := M)) :=
  (twiceEquiv hodd).symm.injective

lemma twiceG_injective {n M : ℕ} (hodd : Odd M) : Function.Injective (twiceG (n := n) (M := M)) :=
  (twiceEquiv hodd).injective

lemma innerG_halfG_left {n M : ℕ} (γ x : Vec n M) :
    innerG (halfG γ) x = innerG γ (halfG x) := by
  simp only [innerG, halfG]
  refine sum_congr rfl fun i _ => by ring

lemma innerG_halfG_twiceG {n M : ℕ} (hodd : Odd M) (γ x : Vec n M) :
    innerG (halfG γ) (twiceG x) = innerG γ x := by
  rw [innerG_halfG_left, halfG_twiceG hodd]

noncomputable def eMod {M : ℕ} (a : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (M : ℂ))

lemma eMod_zero {M : ℕ} : eMod (0 : ZMod M) = 1 := by
  simp [eMod]

lemma eMod_intCast {M : ℕ} [NeZero M] (k : ℤ) :
    eMod (k : ZMod M) = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ)) := by
  dsimp only [eMod]
  have hdvd : (M : ℤ) ∣ (((k : ZMod M).val : ℤ) - k) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hdiff :
      2 * (Real.pi : ℂ) * Complex.I * (((k : ZMod M).val : ℕ) : ℂ) / (M : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (M : ℂ) +
          (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hqC : ((((k : ZMod M).val : ℕ) : ℂ) - (k : ℂ)) = (M : ℂ) * (q : ℂ) := by
      exact_mod_cast hq
    have hval : (((k : ZMod M).val : ℕ) : ℂ) = (k : ℂ) + (M : ℂ) * (q : ℂ) := by
      linear_combination hqC
    rw [hval]
    field_simp [hM]
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma eMod_add {M : ℕ} [NeZero M] (a b : ZMod M) :
    eMod (a + b) = eMod a * eMod b := by
  let k : ℤ := (a.val : ℤ) + (b.val : ℤ)
  have hcast : a + b = (k : ZMod M) := by
    dsimp only [k]
    rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hcast, eMod_intCast]
  dsimp only [eMod, k]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_eMod {M : ℕ} (a : ZMod M) : ‖eMod a‖ = 1 := by
  dsimp only [eMod]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (M : ℂ) =
        ((2 * Real.pi * (a.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

lemma eMod_neg {M : ℕ} [NeZero M] (a : ZMod M) :
    eMod (-a) = starRingEnd ℂ (eMod a) := by
  have hmul : eMod (-a) * eMod a = 1 := by
    rw [← eMod_add, neg_add_cancel, eMod_zero]
  have hconj : starRingEnd ℂ (eMod a) * eMod a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eMod, one_pow,
      Complex.ofReal_one]
  have hne : eMod a ≠ 0 := by
    intro h0
    have := norm_eMod a
    rw [h0, norm_zero] at this
    norm_num at this
  exact mul_right_cancel₀ hne (hmul.trans hconj.symm)

lemma norm_one_sub_exp_mul_I_le (θ : ℝ) :
    ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ |θ| := by
  have hsq : ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.exp_mul_I]
    have hre : (1 - (Complex.cos θ + Complex.sin θ * Complex.I)).re = 1 - Real.cos θ := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.sin_ofReal_re]
    have him : (1 - (Complex.cos θ + Complex.sin θ * Complex.I)).im = -Real.sin θ := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    rw [Complex.normSq_apply, hre, him]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      have hth : 2 * (θ / 2) = θ := by ring
      rw [hth] at h2
      linarith
    have hsc0 := Real.sin_sq_add_cos_sq θ
    have habs : |Real.sin (θ / 2)| ^ 2 = Real.sin (θ / 2) ^ 2 := sq_abs _
    nlinarith
  have heq : ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ = 2 * |Real.sin (θ / 2)| := by
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  rw [heq]
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  linarith

lemma norm_one_sub_eMod_le {M : ℕ} [NeZero M] (a : ZMod M) :
    ‖1 - eMod a‖ ≤ 2 * Real.pi * torusNorm a := by
  have ha : a = ((signedRep a : ℤ) : ZMod M) := (intCast_signedRep a).symm
  conv_lhs => rw [ha, eMod_intCast]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (signedRep a : ℂ) / (M : ℂ) =
        ((2 * Real.pi * (signedRep a : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  refine (norm_one_sub_exp_mul_I_le _).trans ?_
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  rw [torusNorm_eq_abs_signedRep, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
    abs_of_pos hMpos]
  ring_nf
  exact le_rfl

lemma eMod_ne_one_of_ne_zero {M : ℕ} [NeZero M] {b : ZMod M} (hb : b ≠ 0) :
    eMod b ≠ 1 := by
  intro heq
  dsimp only [eMod] at heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨k, hk⟩ := heq
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hpi_ne : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
  have hre : (((b.val : ℝ) / (M : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
    have h1 : (2 * (Real.pi : ℂ) * Complex.I) * ((b.val : ℂ) / (M : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
      have hk' : 2 * (Real.pi : ℂ) * Complex.I * (b.val : ℂ) / (M : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
      calc
        (2 * (Real.pi : ℂ) * Complex.I) * ((b.val : ℂ) / (M : ℂ))
          = 2 * (Real.pi : ℂ) * Complex.I * (b.val : ℂ) / (M : ℂ) := by ring
        _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk'
        _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by ring
    have h2 := mul_left_cancel₀ hpi_ne h1
    push_cast
    exact h2
  have hreal : (b.val : ℝ) / (M : ℝ) = (k : ℝ) := Complex.ofReal_injective hre
  have hpos : 0 < b.val := Nat.pos_of_ne_zero (fun h0 => hb ((ZMod.val_eq_zero b).mp h0))
  have hlt : b.val < M := ZMod.val_lt b
  have hk_gt : (0 : ℝ) < (k : ℝ) := by rw [← hreal]; positivity
  have hk_lt : (k : ℝ) < 1 := by
    rw [← hreal, div_lt_one hM_pos]
    exact_mod_cast hlt
  have hk_gt' : (0 : ℤ) < k := by exact_mod_cast hk_gt
  have hk_lt' : k < 1 := by exact_mod_cast hk_lt
  omega

lemma sum_eMod_mul {M : ℕ} [NeZero M] (b : ZMod M) :
    ∑ a : ZMod M, eMod (a * b) = if b = 0 then (M : ℂ) else 0 := by
  split_ifs with hb
  · subst hb
    simp only [mul_zero, eMod_zero, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  · set S : ℂ := ∑ a : ZMod M, eMod (a * b)
    have hshift : eMod b * S = S := by
      dsimp only [S]
      rw [mul_sum]
      calc
        ∑ a : ZMod M, eMod b * eMod (a * b)
          = ∑ a : ZMod M, eMod (((Equiv.addRight (1 : ZMod M)) a) * b) := by
              refine sum_congr rfl fun a _ => ?_
              change eMod b * eMod (a * b) = eMod ((a + 1) * b)
              rw [← eMod_add, add_mul, one_mul, add_comm]
        _ = ∑ a : ZMod M, eMod (a * b) :=
              Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) (fun a => eMod (a * b))
    have hmul : (eMod b - 1) * S = 0 := by linear_combination hshift
    have hne : eMod b - 1 ≠ 0 := sub_ne_zero.mpr (eMod_ne_one_of_ne_zero hb)
    exact (mul_eq_zero.mp hmul).resolve_left hne

noncomputable def char {n M : ℕ} (γ x : Vec n M) : ℂ := eMod (innerG γ x)

lemma char_comm {n M : ℕ} (γ x : Vec n M) : char γ x = char x γ := by
  simp only [char, innerG_comm]

lemma char_zero_right {n M : ℕ} (γ : Vec n M) : char γ 0 = 1 := by
  simp only [char, innerG_zero_right, eMod_zero]

lemma char_zero_left {n M : ℕ} (x : Vec n M) : char 0 x = 1 := by
  simp only [char, innerG_zero_left, eMod_zero]

lemma char_add_right {n M : ℕ} [NeZero M] (γ x y : Vec n M) :
    char γ (x + y) = char γ x * char γ y := by
  simp only [char, innerG_add_right, eMod_add]

lemma char_add_left {n M : ℕ} [NeZero M] (γ δ x : Vec n M) :
    char (γ + δ) x = char γ x * char δ x := by
  simp only [char, innerG_add_left, eMod_add]

lemma char_neg_right {n M : ℕ} [NeZero M] (γ x : Vec n M) :
    char γ (-x) = starRingEnd ℂ (char γ x) := by
  simp only [char, innerG_neg_right, eMod_neg]

lemma char_neg_left {n M : ℕ} [NeZero M] (γ x : Vec n M) :
    char (-γ) x = starRingEnd ℂ (char γ x) := by
  simp only [char, innerG_neg_left, eMod_neg]

lemma char_sub_right {n M : ℕ} [NeZero M] (γ x y : Vec n M) :
    char γ (x - y) = char γ x * starRingEnd ℂ (char γ y) := by
  rw [sub_eq_add_neg, char_add_right, char_neg_right]

lemma norm_char {n M : ℕ} (γ x : Vec n M) : ‖char γ x‖ = 1 := norm_eMod _

lemma char_sum_left {n M : ℕ} [NeZero M] {ι : Type*} (s : Finset ι) (f : ι → Vec n M)
    (x : Vec n M) : char (∑ i ∈ s, f i) x = ∏ i ∈ s, char (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, prod_empty, char_zero_left]
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, char_add_left, ih]

lemma char_sum_right {n M : ℕ} [NeZero M] {ι : Type*} (s : Finset ι) (f : ι → Vec n M)
    (γ : Vec n M) : char γ (∑ i ∈ s, f i) = ∏ i ∈ s, char γ (f i) := by
  rw [char_comm, char_sum_left]
  exact prod_congr rfl fun _ _ => char_comm _ _

lemma char_zsmul_left {n M : ℕ} [NeZero M] (k : ℤ) (γ x : Vec n M) :
    char (k • γ) x = (char γ x) ^ k := by
  have hne : char γ x ≠ 0 := by
    intro h0; have := norm_char γ x; rw [h0, norm_zero] at this; norm_num at this
  cases k with
  | ofNat m =>
    induction m with
    | zero => simp [char_zero_left]
    | succ m ih =>
      have hsucc : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
      rw [hsucc, add_smul, one_smul, char_add_left, ih, zpow_add_one₀ hne]
  | negSucc m =>
    have hneg : Int.negSucc m • γ = -(((m + 1 : ℕ) : ℤ) • γ) := by
      rw [negSucc_zsmul, ← natCast_zsmul]
    rw [hneg, char_neg_left]
    have hnat : char (((m + 1 : ℕ) : ℤ) • γ) x = (char γ x) ^ (m + 1) := by
      induction (m + 1) with
      | zero => simp [char_zero_left]
      | succ k ih =>
        rw [Nat.cast_succ, add_smul, one_smul, char_add_left, ih, pow_succ]
    rw [hnat, map_pow]
    have hinv : starRingEnd ℂ (char γ x) = (char γ x)⁻¹ := by
      have hmul : starRingEnd ℂ (char γ x) * char γ x = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_char, one_pow,
          Complex.ofReal_one]
      exact mul_right_cancel₀ hne (hmul.trans (inv_mul_cancel₀ hne).symm)
    rw [hinv, inv_pow, zpow_negSucc]

lemma sum_char_left {n M : ℕ} [NeZero M] (x : Vec n M) :
    ∑ γ : Vec n M, char γ x = if x = 0 then ((M : ℂ) ^ n) else 0 := by
  have hprod : ∀ γ : Vec n M, char γ x = ∏ i : Fin n, eMod (γ i * x i) := by
    intro γ
    dsimp only [char, innerG]
    induction (univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [eMod_zero]
    | insert a s ha ih =>
      rw [sum_insert ha, prod_insert ha, eMod_add, ih]
  calc
    ∑ γ : Vec n M, char γ x
      = ∑ γ : Vec n M, ∏ i : Fin n, eMod (γ i * x i) := sum_congr rfl fun γ _ => hprod γ
    _ = ∏ i : Fin n, ∑ a : ZMod M, eMod (a * x i) :=
          (Fintype.prod_sum (fun (i : Fin n) (a : ZMod M) => eMod (a * x i))).symm
    _ = ∏ i : Fin n, (if x i = 0 then (M : ℂ) else 0) :=
          prod_congr rfl fun i _ => sum_eMod_mul (x i)
    _ = if x = 0 then ((M : ℂ) ^ n) else 0 := by
          split_ifs with hx
          · subst hx
            simp only [Pi.zero_apply, ite_true, prod_const, card_univ, Fintype.card_fin]
          · have hex : ∃ i : Fin n, x i ≠ 0 := by
              by_contra hall
              push Not at hall
              exact hx (funext hall)
            obtain ⟨i₀, hi₀⟩ := hex
            refine prod_eq_zero (mem_univ i₀) ?_
            simp [hi₀]

lemma sum_char_right {n M : ℕ} [NeZero M] (γ : Vec n M) :
    ∑ x : Vec n M, char γ x = if γ = 0 then ((M : ℂ) ^ n) else 0 := by
  calc
    ∑ x : Vec n M, char γ x = ∑ x : Vec n M, char x γ := sum_congr rfl fun x _ => char_comm γ x
    _ = if γ = 0 then ((M : ℂ) ^ n) else 0 := sum_char_left γ

noncomputable def fourier {n M : ℕ} [NeZero M] (φ : Vec n M → ℝ) (γ : Vec n M) : ℂ :=
  ∑ x : Vec n M, (φ x : ℂ) * starRingEnd ℂ (char γ x)

def convG {n M : ℕ} [NeZero M] (φ ψ : Vec n M → ℝ) (x : Vec n M) : ℝ :=
  ∑ y : Vec n M, φ y * ψ (x - y)

def corrG {n M : ℕ} [NeZero M] (φ ψ : Vec n M → ℝ) (z : Vec n M) : ℝ :=
  ∑ y : Vec n M, φ (y + z) * ψ y

noncomputable def indProb {n M : ℕ} (S : Finset (Vec n M)) (x : Vec n M) : ℝ :=
  if x ∈ S then 1 / (S.card : ℝ) else 0

def convPow {n M : ℕ} [NeZero M] (μ : Vec n M → ℝ) : ℕ → (Vec n M → ℝ)
  | 0 => fun x => if x = 0 then 1 else 0
  | k + 1 => convG (convPow μ k) μ

lemma fourier_add {n M : ℕ} [NeZero M] (φ ψ : Vec n M → ℝ) (γ : Vec n M) :
    fourier (fun x => φ x + ψ x) γ = fourier φ γ + fourier ψ γ := by
  dsimp only [fourier]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => by push_cast; ring

lemma fourier_neg_freq {n M : ℕ} [NeZero M] (φ : Vec n M → ℝ) (γ : Vec n M) :
    fourier φ (-γ) = starRingEnd ℂ (fourier φ γ) := by
  dsimp only [fourier]
  rw [map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_mul, Complex.conj_ofReal, char_neg_left, Complex.conj_conj]

lemma fourier_zero {n M : ℕ} [NeZero M] (φ : Vec n M → ℝ) :
    fourier φ 0 = ((∑ x : Vec n M, φ x : ℝ) : ℂ) := by
  simp only [fourier, char_zero_left, map_one, mul_one, Complex.ofReal_sum]

lemma norm_fourier_le_sum_abs {n M : ℕ} [NeZero M] (φ : Vec n M → ℝ) (γ : Vec n M) :
    ‖fourier φ γ‖ ≤ ∑ x : Vec n M, |φ x| := by
  dsimp only [fourier]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj, norm_char, mul_one]

lemma sum_indProb {n M : ℕ} [NeZero M] {S : Finset (Vec n M)} (hS : S.Nonempty) :
    ∑ x : Vec n M, indProb S x = 1 := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  simp only [indProb, sum_ite, filter_univ_mem, sum_const, nsmul_eq_mul,
    mul_zero, add_zero, mul_one_div_cancel hcard]

lemma norm_fourier_indProb_le_one {n M : ℕ} [NeZero M] {S : Finset (Vec n M)} (hS : S.Nonempty)
    (γ : Vec n M) : ‖fourier (indProb S) γ‖ ≤ 1 := by
  refine (norm_fourier_le_sum_abs _ _).trans ?_
  have hnn : ∀ x : Vec n M, |indProb S x| = indProb S x := fun x =>
    abs_of_nonneg (by dsimp only [indProb]; split_ifs <;> positivity)
  simp_rw [hnn]
  rw [sum_indProb hS]

lemma convG_assoc {n M : ℕ} [NeZero M] (f g h : Vec n M → ℝ) :
    convG (convG f g) h = convG f (convG g h) := by
  ext x
  dsimp only [convG]
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun u => ?_
  simp only [Equiv.subRight_apply]
  have hsub : x - y - (u - y) = x - u := by abel
  rw [hsub]
  ring

lemma sum_convG {n M : ℕ} [NeZero M] (φ ψ : Vec n M → ℝ) :
    ∑ x : Vec n M, convG φ ψ x = (∑ y : Vec n M, φ y) * (∑ z : Vec n M, ψ z) := by
  dsimp only [convG]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)

lemma fourier_convG {n M : ℕ} [NeZero M] (φ ψ : Vec n M → ℝ) (γ : Vec n M) :
    fourier (convG φ ψ) γ = fourier φ γ * fourier ψ γ := by
  dsimp only [fourier, convG]
  rw [sum_mul]
  simp_rw [Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => ?_
  simp only [Equiv.subRight_apply]
  have hch : starRingEnd ℂ (char γ x) =
      starRingEnd ℂ (char γ y) * starRingEnd ℂ (char γ (x - y)) := by
    have : x = y + (x - y) := by abel
    conv_lhs => rw [this, char_add_right, map_mul]
  rw [hch, Complex.ofReal_mul]
  ring

lemma fourier_convPow {n M : ℕ} [NeZero M] (μ : Vec n M → ℝ) (k : ℕ) (γ : Vec n M) :
    fourier (convPow μ k) γ = (fourier μ γ) ^ k := by
  induction k with
  | zero =>
    rw [convPow, fourier, sum_eq_single 0]
    · simp [char_zero_right]
    · intro x _ hx; simp [hx]
    · intro h; exact (h (mem_univ 0)).elim
  | succ k ih =>
    rw [convPow, fourier_convG, ih, pow_succ]

lemma fourier_corrG_self {n M : ℕ} [NeZero M] (φ : Vec n M → ℝ) (γ : Vec n M) :
    fourier (corrG φ φ) γ = ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) := by
  dsimp only [fourier, corrG]
  simp_rw [Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  have h1 :
      ∑ y : Vec n M, ∑ z : Vec n M,
          ((φ (y + z) * φ y : ℝ) : ℂ) * starRingEnd ℂ (char γ z) =
        (∑ u : Vec n M, (φ u : ℂ) * starRingEnd ℂ (char γ u)) *
          (∑ y : Vec n M, (φ y : ℂ) * char γ y) := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    refine Fintype.sum_equiv (Equiv.addLeft y) _ _ fun z => ?_
    change ((φ (y + z) * φ y : ℝ) : ℂ) * starRingEnd ℂ (char γ z) =
      ((φ (y + z) : ℂ) * starRingEnd ℂ (char γ (y + z))) * ((φ y : ℂ) * char γ y)
    have hch : starRingEnd ℂ (char γ z) =
        starRingEnd ℂ (char γ (y + z)) * char γ y := by
      have hmul1 : char γ y * starRingEnd ℂ (char γ y) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_char, one_pow, Complex.ofReal_one]
      rw [char_add_right, map_mul]
      linear_combination (starRingEnd ℂ (char γ z)) * hmul1.symm
    rw [hch, Complex.ofReal_mul]
    ring
  rw [h1]
  have h2 : ∑ y : Vec n M, (φ y : ℂ) * char γ y =
      starRingEnd ℂ (∑ y : Vec n M, (φ y : ℂ) * starRingEnd ℂ (char γ y)) := by
    rw [map_sum]
    refine sum_congr rfl fun y _ => by rw [map_mul, Complex.conj_ofReal, Complex.conj_conj]
  rw [h2, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma fourier_inversion {n M : ℕ} [NeZero M] (φ : Vec n M → ℝ) (w : Vec n M) :
    (φ w : ℂ) = (1 / ((M : ℂ) ^ n)) * ∑ γ : Vec n M, fourier φ γ * char γ w := by
  have hM : (M : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne M))
  dsimp only [fourier]
  simp_rw [sum_mul]
  rw [sum_comm]
  have hsum :
      ∑ x : Vec n M, ∑ γ : Vec n M, (φ x : ℂ) * starRingEnd ℂ (char γ x) * char γ w =
        ((M : ℂ) ^ n) * (φ w : ℂ) := by
    calc
      ∑ x : Vec n M, ∑ γ : Vec n M, (φ x : ℂ) * starRingEnd ℂ (char γ x) * char γ w
        = ∑ x : Vec n M, (φ x : ℂ) * ∑ γ : Vec n M, char γ (w - x) := by
            refine sum_congr rfl fun x _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun γ _ => ?_
            rw [char_sub_right]
            ring
      _ = ∑ x : Vec n M, (φ x : ℂ) * (if w - x = 0 then ((M : ℂ) ^ n) else 0) := by
            refine sum_congr rfl fun x _ => by rw [sum_char_left]
      _ = ((M : ℂ) ^ n) * (φ w : ℂ) := by
            rw [sum_eq_single w]
            · simp only [sub_self, ite_true, mul_comm]
            · intro x _ hxw
              have hne : w - x ≠ 0 := sub_ne_zero.mpr hxw.symm
              simp [hne]
            · intro hw; exact (hw (mem_univ w)).elim
  rw [hsum]
  field_simp [hM]

lemma parseval {n M : ℕ} [NeZero M] (φ : Vec n M → ℝ) :
    ∑ x : Vec n M, (φ x) ^ 2 =
      (1 / ((M : ℝ) ^ n)) * ∑ γ : Vec n M, ‖fourier φ γ‖ ^ 2 := by
  have hinv := fourier_inversion (corrG φ φ) 0
  have h0 : corrG φ φ 0 = ∑ x : Vec n M, (φ x) ^ 2 := by
    simp only [corrG, add_zero, sq]
  rw [h0] at hinv
  have hrhs :
      ∑ γ : Vec n M, fourier (corrG φ φ) γ * char γ 0 =
        ((∑ γ : Vec n M, ‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun γ _ => ?_
    rw [fourier_corrG_self, char_zero_right, mul_one]
  rw [hrhs] at hinv
  have hcast :
      ((∑ x : Vec n M, (φ x) ^ 2 : ℝ) : ℂ) =
        (((1 / ((M : ℝ) ^ n)) * ∑ γ : Vec n M, ‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.ofReal_div, Complex.ofReal_pow] using hinv
  exact Complex.ofReal_injective hcast

private lemma holderConjugate_div_sub_one {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (p / (p - 1)) := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
  rw [inv_div, ← one_div, ← add_div, add_sub_cancel, div_self hp_pos.ne']

private lemma sum_piFinset_prod {α R : Type*} [CommSemiring R] {k : ℕ}
    (T : Finset α) (F : Fin k → α → R) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin k => T), ∏ i : Fin k, F i (t i) =
      ∏ i : Fin k, ∑ x ∈ T, F i x := by
  calc
    ∑ t ∈ Fintype.piFinset (fun _ : Fin k => T), ∏ i : Fin k, F i (t i)
      = ∑ t : Fin k → T, ∏ i : Fin k, F i (t i).val := by
          refine (sum_bij (fun (t : Fin k → T) _ => fun i => (t i).val) ?_ ?_ ?_ ?_).symm
          · intro t _; exact Fintype.mem_piFinset.mpr fun i => (t i).property
          · intro t₁ _ t₂ _ h; funext i; exact Subtype.ext (congrFun h i)
          · intro t ht
            exact ⟨fun i => ⟨t i, Fintype.mem_piFinset.mp ht i⟩, mem_univ _, rfl⟩
          · intro _ _; rfl
    _ = ∏ i : Fin k, ∑ x : T, F i x.val :=
          (Fintype.prod_sum (fun (i : Fin k) (x : T) => F i x.val)).symm
    _ = ∏ i : Fin k, ∑ x ∈ T, F i x :=
          prod_congr rfl fun i _ => sum_coe_sort T (fun x => F i x)

private lemma piFinset_const_card_and_nonempty {α : Type*} (K : ℕ)
    {S : Finset α} (hS : S.Nonempty) {P : Finset (Fin K → α)}
    (hP : P = Fintype.piFinset (fun _ : Fin K => S) := by rfl) :
    (P.card : ℝ) = (S.card : ℝ) ^ K ∧ P.Nonempty := by
  subst hP
  refine ⟨?_, ?_⟩
  · rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
  · obtain ⟨s₀, hs₀⟩ := hS
    exact ⟨fun _ => s₀, Fintype.mem_piFinset.mpr fun _ => hs₀⟩

private lemma max_one_card_bounds {α : Type*} (Γ : Finset α) {d D : ℝ}
    (hd : d = (Γ.card : ℝ) := by rfl) (hD : D = max (1 : ℝ) d := by rfl) :
    1 ≤ D ∧ d ≤ D ∧ 0 < D := by
  subst hd; subst hD
  exact ⟨le_max_left 1 _, le_max_right 1 _, lt_of_lt_of_le zero_lt_one (le_max_left 1 _)⟩

private lemma subset_density_le_one {α : Type*} {A B : Finset α}
    (hAB : A ⊆ B) (hB : B.Nonempty) : (A.card : ℝ) / (B.card : ℝ) ≤ 1 := by
  rw [div_le_one (Nat.cast_pos.mpr hB.card_pos)]
  exact_mod_cast card_le_card hAB

private lemma scaled_sq_div_200_le_inv_100 {c α D : ℝ} (hc : c ≤ 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hD : 0 < D) : c * α ^ 2 / (200 * D) ≤ 1 / (100 * D) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hαsq : α ^ 2 ≤ 1 := by nlinarith
  have hca : c * α ^ 2 ≤ 2 := (mul_le_mul_of_nonneg_right hc (sq_nonneg α)).trans (by nlinarith)
  nlinarith

private lemma mul_200_card_div_le {d D x : ℝ} (hd : d ≤ D) (hD : 0 < D) (hx : 0 ≤ x) :
    200 * d * (x / (200 * D)) ≤ x := by
  have h1 : 200 * d * (x / (200 * D)) = (d / D) * x := by field_simp [hD.ne']
  rw [h1]
  exact (mul_le_mul_of_nonneg_right ((div_le_one hD).mpr hd) hx).trans_eq (one_mul x)

private lemma seven_eighths_lt_of_one_sub_pow21 {α x : ℝ} (hα : 0 < α)
    (hx : (1 - (2 : ℝ) ^ (-21 : ℤ)) * α < x) : (7 / 8 : ℝ) * α < x :=
  (mul_lt_mul_of_pos_right (by norm_num : (7 / 8 : ℝ) < 1 - (2 : ℝ) ^ (-21 : ℤ)) hα).trans hx

private lemma logb_one_div_eq_add_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.logb 2 (1 / b) = Real.logb 2 (1 / a) + Real.logb 2 (a / b) := by
  rw [← Real.logb_mul (by positivity) (by positivity)]
  congr 1; field_simp [ha.ne', hb.ne']

lemma plancherel_kfold_corr {n M : ℕ} [NeZero M] (φ : Vec n M → ℝ)
    {T : Finset (Vec n M)} (hT : T.Nonempty) (k : ℕ) (z₀ : Vec n M) :
    (1 / ((T.card : ℝ) ^ k * (T.card : ℝ) ^ k)) *
        ∑ t ∈ Fintype.piFinset (fun _ : Fin k => T),
          ∑ t' ∈ Fintype.piFinset (fun _ : Fin k => T),
            corrG φ φ (z₀ + (∑ i : Fin k, t i) - ∑ i : Fin k, t' i) ≤
      (1 / ((M : ℝ) ^ n)) *
        ∑ γ : Vec n M, ‖fourier φ γ‖ ^ 2 * ‖fourier (indProb T) γ‖ ^ (2 * k) := by
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) n
  let piT := Fintype.piFinset (fun _ : Fin k => T)
  have hpiT_sum : ∀ γ : Vec n M,
      (1 / ((T.card : ℂ) ^ k)) * ∑ t ∈ piT, char γ (∑ i : Fin k, t i) =
        (starRingEnd ℂ (fourier (indProb T) γ)) ^ k := by
    intro γ
    have h1 : ∑ t ∈ piT, char γ (∑ i : Fin k, t i) =
        (∑ x ∈ T, char γ x) ^ k := by
      calc
        ∑ t ∈ piT, char γ (∑ i : Fin k, t i)
          = ∑ t ∈ piT, ∏ i : Fin k, char γ (t i) :=
              sum_congr rfl fun t _ => char_sum_right _ _ _
        _ = ∏ _i : Fin k, ∑ x ∈ T, char γ x := sum_piFinset_prod T (fun _ x => char γ x)
        _ = (∑ x ∈ T, char γ x) ^ k := by
              rw [prod_const, card_univ, Fintype.card_fin]
    have h2 : starRingEnd ℂ (fourier (indProb T) γ) =
        (1 / (T.card : ℂ)) * ∑ x ∈ T, char γ x := by
      dsimp only [fourier, indProb]
      rw [map_sum, mul_sum]
      calc
        ∑ x : Vec n M, starRingEnd ℂ ((if x ∈ T then 1 / (T.card : ℝ) else 0 : ℝ) *
            starRingEnd ℂ (char γ x))
          = ∑ x : Vec n M, if x ∈ T then (1 / (T.card : ℂ)) * char γ x else 0 := by
              refine sum_congr rfl fun x _ => ?_
              split_ifs <;> simp
        _ = ∑ x ∈ T, (1 / (T.card : ℂ)) * char γ x := by
              simp only [sum_ite, filter_univ_mem, sum_const_zero, add_zero]
    rw [h1, h2, mul_pow, one_div_pow]
  have hpiT_sum_conj : ∀ γ : Vec n M,
      (1 / ((T.card : ℂ) ^ k)) * ∑ t' ∈ piT, starRingEnd ℂ (char γ (∑ i : Fin k, t' i)) =
        (fourier (indProb T) γ) ^ k := by
    intro γ
    have h := congrArg (starRingEnd ℂ) (hpiT_sum γ)
    simp only [map_mul, map_div₀, map_one, map_pow, Complex.conj_natCast, map_sum,
      Complex.conj_conj] at h
    exact h
  have hC :
      (((1 / ((T.card : ℝ) ^ k * (T.card : ℝ) ^ k)) *
          ∑ t ∈ piT, ∑ t' ∈ piT,
            corrG φ φ (z₀ + (∑ i : Fin k, t i) - ∑ i : Fin k, t' i) : ℝ) : ℂ) =
        (1 / ((M : ℂ) ^ n)) *
          ∑ γ : Vec n M, ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) *
            ((‖fourier (indProb T) γ‖ ^ (2 * k) : ℝ) : ℂ) * char γ z₀ := by
    have hstep :
        ∑ t ∈ piT, ∑ t' ∈ piT,
            (corrG φ φ (z₀ + (∑ i : Fin k, t i) - ∑ i : Fin k, t' i) : ℂ) =
          (1 / ((M : ℂ) ^ n)) *
            ∑ γ : Vec n M, ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) * char γ z₀ *
              (∑ t ∈ piT, char γ (∑ i : Fin k, t i)) *
              (∑ t' ∈ piT, starRingEnd ℂ (char γ (∑ i : Fin k, t' i))) := by
      calc
        ∑ t ∈ piT, ∑ t' ∈ piT,
            (corrG φ φ (z₀ + (∑ i : Fin k, t i) - ∑ i : Fin k, t' i) : ℂ)
          = ∑ t ∈ piT, ∑ t' ∈ piT,
              (1 / ((M : ℂ) ^ n)) *
                ∑ γ : Vec n M, ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) *
                  char γ (z₀ + (∑ i : Fin k, t i) - ∑ i : Fin k, t' i) := by
              refine sum_congr rfl fun t _ => sum_congr rfl fun t' _ => ?_
              rw [fourier_inversion]
              congr 1
              refine sum_congr rfl fun γ _ => by rw [fourier_corrG_self]
        _ = (1 / ((M : ℂ) ^ n)) *
              ∑ t ∈ piT, ∑ t' ∈ piT, ∑ γ : Vec n M,
                ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) *
                  char γ (z₀ + (∑ i : Fin k, t i) - ∑ i : Fin k, t' i) := by
              simp_rw [← mul_sum]
        _ = (1 / ((M : ℂ) ^ n)) *
              ∑ γ : Vec n M, ∑ t ∈ piT, ∑ t' ∈ piT,
                ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) *
                  char γ (z₀ + (∑ i : Fin k, t i) - ∑ i : Fin k, t' i) := by
              congr 1
              calc
                ∑ t ∈ piT, ∑ t' ∈ piT, ∑ γ : Vec n M,
                    ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) *
                      char γ (z₀ + (∑ i : Fin k, t i) - ∑ i : Fin k, t' i)
                  = ∑ t ∈ piT, ∑ γ : Vec n M, ∑ t' ∈ piT,
                      ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) *
                        char γ (z₀ + (∑ i : Fin k, t i) - ∑ i : Fin k, t' i) :=
                    sum_congr rfl fun _ _ => sum_comm
                _ = ∑ γ : Vec n M, ∑ t ∈ piT, ∑ t' ∈ piT,
                      ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) *
                        char γ (z₀ + (∑ i : Fin k, t i) - ∑ i : Fin k, t' i) :=
                    sum_comm
        _ = (1 / ((M : ℂ) ^ n)) *
              ∑ γ : Vec n M, ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) * char γ z₀ *
                (∑ t ∈ piT, char γ (∑ i : Fin k, t i)) *
                (∑ t' ∈ piT, starRingEnd ℂ (char γ (∑ i : Fin k, t' i))) := by
              congr 1
              refine sum_congr rfl fun γ _ => ?_
              have hinner : ∀ t ∈ piT,
                  ∑ t' ∈ piT, ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) *
                      char γ (z₀ + (∑ i : Fin k, t i) - ∑ i : Fin k, t' i) =
                    (((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) * char γ z₀ *
                        char γ (∑ i : Fin k, t i)) *
                      ∑ t' ∈ piT, starRingEnd ℂ (char γ (∑ i : Fin k, t' i)) := by
                intro t _
                rw [mul_sum]
                refine sum_congr rfl fun t' _ => ?_
                rw [char_sub_right, char_add_right]
                ring
              rw [sum_congr rfl hinner, ← sum_mul, ← mul_sum]
    push_cast
    rw [hstep, mul_left_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun γ _ => ?_
    have hprod :
        (1 / ((T.card : ℂ) ^ k * (T.card : ℂ) ^ k)) *
            (((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) * char γ z₀ *
              (∑ t ∈ piT, char γ (∑ i : Fin k, t i)) *
              (∑ t' ∈ piT, starRingEnd ℂ (char γ (∑ i : Fin k, t' i)))) =
          ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) *
            (((1 / ((T.card : ℂ) ^ k)) * ∑ t ∈ piT, char γ (∑ i : Fin k, t i)) *
              ((1 / ((T.card : ℂ) ^ k)) *
                ∑ t' ∈ piT, starRingEnd ℂ (char γ (∑ i : Fin k, t' i)))) *
            char γ z₀ := by
      ring
    rw [hprod, hpiT_sum, hpiT_sum_conj, ← mul_pow, mul_comm (starRingEnd ℂ _),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
    push_cast
    rfl
  have hre := congrArg Complex.re hC
  simp only [Complex.ofReal_re] at hre
  rw [hre]
  have hrhs_re :
      ((1 / ((M : ℂ) ^ n)) *
          ∑ γ : Vec n M, ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) *
            ((‖fourier (indProb T) γ‖ ^ (2 * k) : ℝ) : ℂ) * char γ z₀).re =
        (1 / ((M : ℝ) ^ n)) *
          ∑ γ : Vec n M, ‖fourier φ γ‖ ^ 2 * ‖fourier (indProb T) γ‖ ^ (2 * k) *
            (char γ z₀).re := by
    have hcoef : (1 / ((M : ℂ) ^ n)) = (((1 / ((M : ℝ) ^ n)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcoef, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine sum_congr rfl fun γ _ => ?_
    rw [mul_assoc, Complex.re_ofReal_mul, Complex.re_ofReal_mul, mul_assoc]
  rw [hrhs_re]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun γ _ => ?_) (by positivity)
  have hcre : (char γ z₀).re ≤ 1 := by
    calc
      (char γ z₀).re ≤ ‖char γ z₀‖ := Complex.re_le_norm _
      _ = 1 := norm_char _ _
  have hnn : 0 ≤ ‖fourier φ γ‖ ^ 2 * ‖fourier (indProb T) γ‖ ^ (2 * k) := by positivity
  nlinarith

/-! ### Section 2: Lemma 2.1 — Bourgain Regular Bohr Sets, `2`-Dilation, & Volume Bounds -/

lemma image_twiceG_bohr {n M : ℕ} [NeZero M] (hodd : Odd M) (Γ : Finset (Vec n M)) (ρ : ℝ) :
    (bohr Γ ρ).image twiceG = bohr (Γ.image halfG) ρ := by
  ext y
  simp only [mem_image, mem_bohr]
  constructor
  · rintro ⟨x, hx, rfl⟩ δ ⟨γ, hγ, rfl⟩
    rw [innerG_halfG_twiceG hodd]
    exact hx γ hγ
  · intro hy
    refine ⟨halfG y, ?_, twiceG_halfG hodd y⟩
    intro γ hγ
    have := hy (halfG γ) ⟨γ, hγ, rfl⟩
    rwa [innerG_halfG_left] at this

lemma card_bohr_image_halfG {n M : ℕ} [NeZero M] (hodd : Odd M)
    (Γ : Finset (Vec n M)) (ρ : ℝ) :
    (bohr (Γ.image halfG) ρ).card = (bohr Γ ρ).card := by
  rw [← image_twiceG_bohr hodd, card_image_of_injective _ (twiceG_injective hodd)]

lemma isRegularBohr_image_halfG {n M : ℕ} [NeZero M] (hodd : Odd M)
    {Γ : Finset (Vec n M)} {ρ : ℝ} (hreg : IsRegularBohr Γ ρ) :
    IsRegularBohr (Γ.image halfG) ρ := by
  have hcard : (Γ.image halfG).card = Γ.card := card_image_of_injective _ (halfG_injective hodd)
  obtain ⟨hρ0, hρ1, hreg'⟩ := hreg
  refine ⟨hρ0, hρ1, fun κ hκ => ?_⟩
  rw [hcard] at hκ ⊢
  rw [card_bohr_image_halfG hodd, card_bohr_image_halfG hodd]
  exact hreg' κ hκ

/-! ### Section 3: Lemma 2.2 — Three-Scale Alignment & Shift-Before-Hölder Lifting -/

noncomputable def corrB {n M : ℕ} [NeZero M] (B : Finset (Vec n M))
    (g h : Vec n M → ℝ) (z : Vec n M) : ℝ :=
  (1 / (B.card : ℝ)) * corrG g h z

noncomputable def convB {n M : ℕ} [NeZero M] (B : Finset (Vec n M))
    (g h : Vec n M → ℝ) (w : Vec n M) : ℝ :=
  (1 / (B.card : ℝ)) * convG g h w

lemma threeAPFree_image_sub {n M : ℕ} {A : Finset (Vec n M)}
    (hfree : ThreeAPFree (A : Set (Vec n M))) (x₀ : Vec n M) :
    ThreeAPFree ((A.image (· - x₀) : Finset (Vec n M)) : Set (Vec n M)) := by
  intro a ha b hb c hc habc
  simp only [mem_coe, mem_image] at ha hb hc
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  obtain ⟨c', hc', rfl⟩ := hc
  have hsum : a' + c' = b' + b' := by
    have h1 : (a' + c') - (x₀ + x₀) = (b' + b') - (x₀ + x₀) := by
      have hl : (a' - x₀) + (c' - x₀) = (a' + c') - (x₀ + x₀) := by abel
      have hr : (b' - x₀) + (b' - x₀) = (b' + b') - (x₀ + x₀) := by abel
      rw [← hl, ← hr, habc]
    exact sub_left_inj.mp h1
  rw [hfree ha' hb' hc' hsum]

lemma card_inter_image_add_eq {n M : ℕ} (A B : Finset (Vec n M)) (x₀ : Vec n M) :
    (A.image (· - x₀) ∩ B).card = (A ∩ B.image (· + x₀)).card := by
  classical
  refine Finset.card_bij (fun y _ => y + x₀) ?_ ?_ ?_
  · intro y hy
    obtain ⟨hyA, hyB⟩ := mem_inter.mp hy
    obtain ⟨a, haA, rfl⟩ := mem_image.mp hyA
    rw [sub_add_cancel]
    exact mem_inter.mpr ⟨haA, mem_image.mpr ⟨a - x₀, hyB, sub_add_cancel a x₀⟩⟩
  · intro y₁ _ y₂ _ h
    exact add_right_cancel h
  · intro z hz
    obtain ⟨hzA, hzB⟩ := mem_inter.mp hz
    obtain ⟨u, huB, rfl⟩ := mem_image.mp hzB
    refine ⟨u, mem_inter.mpr ⟨mem_image.mpr ⟨u + x₀, hzA, add_sub_cancel_right u x₀⟩, huB⟩, rfl⟩

/-- Helper: for `B = bohr Γ ρ` regular, `z ∈ bohr Γ (η * ρ)`, `f = a - 1_B` balanced on `B`
(`∑ f = 0`, `|f| ≤ α⁻¹`, supported on `B`), bounds on `(1_B * 1_B)`, `(f * 1_B)`, `(1_B * f)`
for both convolution and correlation. -/
lemma corrB_ind_ge {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ η : ℝ}
    (hreg : IsRegularBohr Γ ρ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / (100 * max (1 : ℝ) (Γ.card : ℝ))) {z : Vec n M} (hz : z ∈ bohr Γ (η * ρ)) :
    1 - 200 * (Γ.card : ℝ) * η ≤
      corrB (bohr Γ ρ) (indSet (bohr Γ ρ)) (indSet (bohr Γ ρ)) z := by
  classical
  let B := bohr Γ ρ
  have hB_pos : (0 : ℝ) < (B.card : ℝ) :=
    Nat.cast_pos.mpr (bohr_nonempty Γ hreg.left.le).card_pos
  have hcorr : corrG (indSet B) (indSet B) z =
      (B.card : ℝ) - ((B.filter fun y => y + z ∉ B).card : ℝ) := by
    have hsum1 : corrG (indSet B) (indSet B) z = ((B.filter fun y => y + z ∈ B).card : ℝ) := by
      dsimp only [corrG, indSet]
      calc
        ∑ y : Vec n M, (if y + z ∈ B then (1 : ℝ) else 0) * (if y ∈ B then 1 else 0)
          = ∑ y : Vec n M, if y ∈ B ∧ y + z ∈ B then (1 : ℝ) else 0 := by
              refine sum_congr rfl fun y _ => ?_
              by_cases h1 : y + z ∈ B <;> by_cases h2 : y ∈ B <;> simp [h1, h2]
        _ = ((B.filter fun y => y + z ∈ B).card : ℝ) := by
              simp only [sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
              exact_mod_cast (show (univ.filter fun y => y ∈ B ∧ y + z ∈ B).card =
                  (B.filter fun y => y + z ∈ B).card by congr 1; ext y; simp [mem_filter])
    have hpart : (B.filter fun y => y + z ∈ B).card + (B.filter fun y => y + z ∉ B).card =
        B.card := by
      rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
        filter_union_filter_not_eq]
    have hpart_r : ((B.filter fun y => y + z ∈ B).card : ℝ) +
        ((B.filter fun y => y + z ∉ B).card : ℝ) = (B.card : ℝ) := by exact_mod_cast hpart
    linarith
  have hbad : ((B.filter fun y => y + z ∉ B).card : ℝ) ≤
      200 * (Γ.card : ℝ) * η * (B.card : ℝ) := by
    have hnegz : -z ∈ bohr Γ (η * ρ) := neg_mem_bohr hz
    have heq : (B.filter fun y => y + z ∉ B) = (B.filter fun y => y - (-z) ∉ B) := by
      congr 1; ext y; rw [sub_neg_eq_add]
    rw [heq]
    exact card_bohr_sdiff_shift_le hreg hη0 hη1 hnegz
  dsimp only [corrB]
  rw [hcorr]
  have hdiv : 1 - 200 * (Γ.card : ℝ) * η =
      (1 / (B.card : ℝ)) * ((B.card : ℝ) - 200 * (Γ.card : ℝ) * η * (B.card : ℝ)) := by
    field_simp [hB_pos.ne']
  rw [hdiv]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma abs_corrB_bal_ind_le {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ η C : ℝ}
    (hreg : IsRegularBohr Γ ρ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / (100 * max (1 : ℝ) (Γ.card : ℝ))) {z : Vec n M} (hz : z ∈ bohr Γ (η * ρ))
    {f : Vec n M → ℝ} (hsupp : ∀ x, x ∉ bohr Γ ρ → f x = 0)
    (hzero : ∑ x : Vec n M, f x = 0) (hC : 0 ≤ C) (hbdd : ∀ x, |f x| ≤ C) :
    |corrB (bohr Γ ρ) f (indSet (bohr Γ ρ)) z| ≤ C * (200 * (Γ.card : ℝ) * η) ∧
    |corrB (bohr Γ ρ) (indSet (bohr Γ ρ)) f z| ≤ C * (200 * (Γ.card : ℝ) * η) := by
  classical
  let B := bohr Γ ρ
  have hB_pos : (0 : ℝ) < (B.card : ℝ) :=
    Nat.cast_pos.mpr (bohr_nonempty Γ hreg.left.le).card_pos
  have hbound : ∀ w : Vec n M, w ∈ bohr Γ (η * ρ) →
      |(1 / (B.card : ℝ)) * ∑ x : Vec n M, f x * indSet B (x - w)| ≤
        C * (200 * (Γ.card : ℝ) * η) := by
    intro w hw
    have hrew : ∑ x : Vec n M, f x * indSet B (x - w) =
        ∑ x ∈ B, f x * (indSet B (x - w) - 1) := by
      have h1 : ∑ x : Vec n M, f x * (indSet B (x - w) - 1) =
          ∑ x : Vec n M, f x * indSet B (x - w) := by
        simp_rw [mul_sub, mul_one, sum_sub_distrib, hzero, sub_zero]
      rw [← h1]
      symm
      refine sum_subset (subset_univ B) fun x _ hxB => ?_
      rw [hsupp x hxB, zero_mul]
    rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (B.card : ℝ))]
    have hsum_le : |∑ x ∈ B, f x * (indSet B (x - w) - 1)| ≤
        C * ((B.filter fun x => x - w ∉ B).card : ℝ) := by
      calc
        |∑ x ∈ B, f x * (indSet B (x - w) - 1)|
          ≤ ∑ x ∈ B, |f x * (indSet B (x - w) - 1)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ x ∈ B, C * (if x - w ∉ B then (1 : ℝ) else 0) := by
              refine sum_le_sum fun x _ => ?_
              rw [abs_mul]
              have h2 : |indSet B (x - w) - 1| = if x - w ∉ B then (1 : ℝ) else 0 := by
                dsimp only [indSet]
                by_cases hxw : x - w ∈ B <;> simp [hxw]
              rw [h2]
              exact mul_le_mul_of_nonneg_right (hbdd x) (by split_ifs <;> norm_num)
        _ = C * ((B.filter fun x => x - w ∉ B).card : ℝ) := by
              rw [← mul_sum]
              congr 1
              simp only [sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
    have hbad := card_bohr_sdiff_shift_le hreg hη0 hη1 hw
    calc
      (1 / (B.card : ℝ)) * |∑ x ∈ B, f x * (indSet B (x - w) - 1)|
        ≤ (1 / (B.card : ℝ)) * (C * (200 * (Γ.card : ℝ) * η * (B.card : ℝ))) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_left hbad hC))
            (by positivity)
      _ = C * (200 * (Γ.card : ℝ) * η) := by field_simp [hB_pos.ne']
  constructor
  · have heq : corrB B f (indSet B) z =
        (1 / (B.card : ℝ)) * ∑ x : Vec n M, f x * indSet B (x - z) := by
      dsimp only [corrB, corrG]
      congr 1
      refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun y => ?_
      change f (y + z) * indSet B y = f (y + z) * indSet B ((y + z) - z)
      rw [add_sub_cancel_right]
    rw [heq]
    exact hbound z hz
  · have heq : corrB B (indSet B) f z =
        (1 / (B.card : ℝ)) * ∑ x : Vec n M, f x * indSet B (x - (-z)) := by
      dsimp only [corrB, corrG]
      congr 1
      refine sum_congr rfl fun y _ => ?_
      rw [sub_neg_eq_add, mul_comm]
    rw [heq]
    exact hbound (-z) (neg_mem_bohr hz)


private lemma bohr_nonempty_and_card_pos {n M : ℕ} [NeZero M] (Γ : Finset (Vec n M))
    {ρ : ℝ} (hρ : 0 ≤ ρ) {B : Finset (Vec n M)} (hB : B = bohr Γ ρ := by rfl) :
    B.Nonempty ∧ (0 : ℝ) < (B.card : ℝ) := by
  subst hB
  have hne : (bohr Γ ρ).Nonempty := bohr_nonempty Γ hρ
  exact ⟨hne, Nat.cast_pos.mpr hne.card_pos⟩

private lemma balanced_ind_props {n M : ℕ} [NeZero M] {A₂ B₂ : Finset (Vec n M)}
    (hsub : A₂ ⊆ B₂) (hB₂ : B₂.Nonempty) {α₂ : ℝ} (hα₂_pos : 0 < α₂)
    (hα₂ : α₂ = (A₂.card : ℝ) / (B₂.card : ℝ) := by rfl) :
    let f₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x - indSet B₂ x
    (∀ x, x ∉ B₂ → f₂ x = 0) ∧ (∑ x : Vec n M, f₂ x = 0) ∧ (∀ x, |f₂ x| ≤ α₂⁻¹) := by
  subst hα₂
  have hB₂_pos : (0 : ℝ) < (B₂.card : ℝ) := Nat.cast_pos.mpr hB₂.card_pos
  have hα₂_le1 : (A₂.card : ℝ) / (B₂.card : ℝ) ≤ 1 := subset_density_le_one hsub hB₂
  refine ⟨fun x hx => ?_, ?_, fun x => ?_⟩
  · have hxA₂ : x ∉ A₂ := fun h => hx (hsub h)
    dsimp only [indSet]; simp [hx, hxA₂]
  · rw [sum_sub_distrib, ← mul_sum, sum_indSet, sum_indSet]
    have hA₂_ne : (A₂.card : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_div] at hα₂_pos; exact lt_irrefl _ hα₂_pos
    field_simp [hB₂_pos.ne', hA₂_ne]
    ring
  · dsimp only [indSet]
    by_cases hxA : x ∈ A₂
    · have hxB : x ∈ B₂ := hsub hxA
      simp only [hxA, hxB, ite_true, mul_one]
      have h1 : (1 : ℝ) ≤ ((A₂.card : ℝ) / (B₂.card : ℝ))⁻¹ := (one_le_inv₀ hα₂_pos).mpr hα₂_le1
      rw [abs_of_nonneg (by linarith)]; linarith
    · by_cases hxB : x ∈ B₂
      · simp only [hxA, hxB, ite_false, ite_true, mul_zero, zero_sub, abs_neg, abs_one]
        exact (one_le_inv₀ hα₂_pos).mpr hα₂_le1
      · simp only [hxA, hxB, ite_false, mul_zero, sub_self, abs_zero]; positivity

private lemma bohr_image_halfG_subset {n M : ℕ} [NeZero M] (hodd : Odd M)
    (Γ : Finset (Vec n M)) (ρ : ℝ) : bohr (Γ.image halfG) ρ ⊆ bohr Γ (2 * ρ) := by
  intro u hu
  rw [mem_bohr]
  intro γ hγ
  have hhalf : torusNorm (innerG (halfG γ) u) ≤ ρ :=
    (mem_bohr.mp hu) (halfG γ) (mem_image_of_mem halfG hγ)
  have htwice : innerG γ u = innerG (halfG γ) u + innerG (halfG γ) u := by
    rw [← innerG_add_right]
    exact (innerG_halfG_twiceG hodd γ u).symm
  rw [htwice]
  exact (torusNorm_add_le _ _).trans (by linarith)

private lemma regularBohr_card_add_lt_five_fourth {n M : ℕ} [NeZero M]
    {Γ : Finset (Vec n M)} {ρ ρ' c : ℝ} (hreg : IsRegularBohr Γ ρ)
    (hρ' : 0 < ρ') (hc : 0 < c)
    (hhi : c * ρ' ≤ (1 / (4 * 200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ) :
    ((bohr Γ (ρ + c * ρ')).card : ℝ) < (5 / 4 : ℝ) * ((bohr Γ ρ).card : ℝ) := by
  set d : ℝ := (Γ.card : ℝ)
  set D : ℝ := max (1 : ℝ) d
  obtain ⟨_, hd_le_D, hD_pos⟩ := max_one_card_bounds Γ
  obtain ⟨_, hR_pos⟩ := bohr_nonempty_and_card_pos Γ hreg.left.le
  set κ : ℝ := c * ρ' / ρ
  have hκ_nn : 0 ≤ κ := div_nonneg (mul_nonneg hc.le hρ'.le) hreg.left.le
  have hκ_hi : κ ≤ 1 / (4 * 200 * D) := (div_le_iff₀ hreg.left).mpr hhi
  have hκ_reg : |κ| ≤ 1 / (100 * D) := by
    rw [abs_of_nonneg hκ_nn]
    exact hκ_hi.trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  have hreg_b := hreg.right.right κ hκ_reg
  have hrad : (1 + κ) * ρ = ρ + c * ρ' := by dsimp only [κ]; field_simp [hreg.left.ne']
  rw [hrad] at hreg_b
  have h100dκ : 100 * d * |κ| ≤ 1 / 8 := by
    rw [abs_of_nonneg hκ_nn]
    have h1 : 100 * d * κ ≤ 100 * d * (1 / (4 * 200 * D)) :=
      mul_le_mul_of_nonneg_left hκ_hi (by positivity)
    have h2 : 100 * d * (1 / (4 * 200 * D)) = (d / D) * (1 / 8) := by
      field_simp [hD_pos.ne']; ring
    have h3 : (d / D) * (1 / 8) ≤ 1 * (1 / 8) :=
      mul_le_mul_of_nonneg_right ((div_le_one hD_pos).mpr hd_le_D) (by norm_num)
    linarith
  have hup := (abs_le.mp hreg_b).right
  have hmul := mul_le_mul_of_nonneg_right h100dκ hR_pos.le
  linarith

private lemma exists_regularBohr_div_mul_200 {n M : ℕ} [NeZero M]
    (Γ : Finset (Vec n M)) {ρ c : ℝ} (hreg : IsRegularBohr Γ ρ) (hc : 1 ≤ c) :
    let η : ℝ := 1 / (c * 200 * max (1 : ℝ) (Γ.card : ℝ))
    ∃ ρ', (η * ρ / 2 ≤ ρ' ∧ ρ' ≤ η * ρ) ∧ IsRegularBohr Γ ρ' := by
  dsimp only
  obtain ⟨hD_ge1, _, hD_pos⟩ := max_one_card_bounds Γ
  set η : ℝ := 1 / (c * 200 * max (1 : ℝ) (Γ.card : ℝ))
  have hη_denom : (0 : ℝ) < c * 200 * max (1 : ℝ) (Γ.card : ℝ) := by positivity
  have hη_pos : 0 < η := div_pos zero_lt_one hη_denom
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]; rw [div_le_one hη_denom]
    nlinarith
  exact exists_isRegularBohr Γ (mul_pos hη_pos hreg.left)
    ((mul_le_of_le_one_left hreg.left.le hη_le1).trans hreg.right.left)
/-- Helper for Lemma 2.2: pointwise upper bound and `A₃`-averaged lower bound on `|φ (2 v)|`. -/
lemma lemma_2_2_avg_phi {n M : ℕ} [NeZero M]
    {Γ : Finset (Vec n M)} {ρ₂ ρ₃ α : ℝ}
    (hreg₂ : IsRegularBohr Γ ρ₂) (hreg₃ : IsRegularBohr Γ ρ₃)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hρ₃_hi : ρ₃ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₂)
    (hHB : 32 ≤ α ^ 2 * ((bohr Γ ρ₂).card : ℝ))
    {A' : Finset (Vec n M)} (hfree' : ThreeAPFree (A' : Set (Vec n M)))
    (hα₂_gt78 : (7 / 8 : ℝ) * α < ((A' ∩ bohr Γ ρ₂).card : ℝ) / ((bohr Γ ρ₂).card : ℝ))
    (hα₃_gt78 : (7 / 8 : ℝ) * α < ((A' ∩ bohr Γ ρ₃).card : ℝ) / ((bohr Γ ρ₃).card : ℝ)) :
    let B₂ := bohr Γ ρ₂
    let B₃ := bohr Γ ρ₃
    let A₂ := A' ∩ B₂
    let A₃ := A' ∩ B₃
    let α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
    let α₃ := (A₃.card : ℝ) / (B₃.card : ℝ)
    let f₂ := fun x => α₂⁻¹ * indSet A₂ x - indSet B₂ x
    (∀ w, |convB B₂ f₂ f₂ w| ≤ 2 * α₂⁻¹) ∧
    (13 / 16 : ℝ) * α₃ <
      (1 / (B₃.card : ℝ)) * ∑ v ∈ B₃, indSet A₃ v * |convB B₂ f₂ f₂ (twiceG v)| := by
  classical
  dsimp only
  set B₂ := bohr Γ ρ₂
  set B₃ := bohr Γ ρ₃
  set d : ℝ := (Γ.card : ℝ)
  set D : ℝ := max (1 : ℝ) d
  obtain ⟨hD_ge1, hd_le_D, hD_pos⟩ := max_one_card_bounds Γ
  obtain ⟨hB₂_ne, hB₂_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₂.left.le (B := B₂)
  obtain ⟨hB₃_ne, hB₃_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₃.left.le
  set η₃ : ℝ := (2 : ℝ) ^ (-7 : ℤ) * α / (200 * D)
  set A₂ := A' ∩ B₂
  set A₃ := A' ∩ B₃
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set α₃ := (A₃.card : ℝ) / (B₃.card : ℝ)
  have hα₂_pos : 0 < α₂ := lt_trans (by positivity) hα₂_gt78
  have hα₃_pos : 0 < α₃ := lt_trans (by positivity) hα₃_gt78
  have hα₂_le1 : α₂ ≤ 1 := subset_density_le_one inter_subset_right hB₂_ne
  let a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
  let b₂ : Vec n M → ℝ := indSet B₂
  let f₂ : Vec n M → ℝ := fun x => a₂ x - b₂ x
  let φ : Vec n M → ℝ := convB B₂ f₂ f₂
  obtain ⟨hf₂_supp, hf₂_zero, hf₂_bdd⟩ :=
    balanced_ind_props inter_subset_right hB₂_ne (α₂ := α₂) hα₂_pos
  have hf₂_l1 : ∑ x : Vec n M, |f₂ x| ≤ 2 * (B₂.card : ℝ) := by
    calc
      ∑ x : Vec n M, |f₂ x|
        ≤ ∑ x : Vec n M, (a₂ x + b₂ x) := by
            refine sum_le_sum fun x _ => ?_
            dsimp only [f₂]
            have ha : 0 ≤ a₂ x := mul_nonneg (by positivity) (indSet_nonneg _ _)
            have hb : 0 ≤ b₂ x := indSet_nonneg _ _
            rw [abs_le]
            constructor <;> linarith
      _ = ∑ x : Vec n M, a₂ x + ∑ x : Vec n M, b₂ x := sum_add_distrib
      _ = (B₂.card : ℝ) + (B₂.card : ℝ) := by
            dsimp only [a₂, b₂]
            rw [← mul_sum, sum_indSet, sum_indSet]
            have hA₂_card : (A₂.card : ℝ) = α₂ * (B₂.card : ℝ) := by
              dsimp only [α₂]; exact (div_mul_cancel₀ _ hB₂_pos.ne').symm
            rw [hA₂_card, ← mul_assoc, inv_mul_cancel₀ hα₂_pos.ne', one_mul]
      _ = 2 * (B₂.card : ℝ) := by ring
  have hφ_bdd : ∀ w, |φ w| ≤ 2 * α₂⁻¹ := by
    intro w
    dsimp only [φ, convB, convG]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (B₂.card : ℝ))]
    calc
      (1 / (B₂.card : ℝ)) * |∑ x : Vec n M, f₂ x * f₂ (w - x)|
        ≤ (1 / (B₂.card : ℝ)) * ∑ x : Vec n M, |f₂ x| * α₂⁻¹ := by
            refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
            refine sum_le_sum fun x _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hf₂_bdd _) (abs_nonneg _)
      _ = (1 / (B₂.card : ℝ)) * ((∑ x : Vec n M, |f₂ x|) * α₂⁻¹) := by rw [sum_mul]
      _ ≤ (1 / (B₂.card : ℝ)) * ((2 * (B₂.card : ℝ)) * α₂⁻¹) := by
            gcongr
      _ = 2 * α₂⁻¹ := by
            rw [← mul_assoc, one_div_mul_eq_div, mul_div_cancel_right₀ _ hB₂_pos.ne']
  have h2η₃_le : 2 * η₃ ≤ 1 / (100 * D) := by
    dsimp only [η₃]
    rw [show 2 * ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * D)) =
        (2 : ℝ) ^ (-6 : ℤ) * α / (200 * D) by norm_num; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h6 : (2 : ℝ) ^ (-6 : ℤ) * α * 100 ≤ 200 := by norm_num; linarith
    calc
      (2 : ℝ) ^ (-6 : ℤ) * α * (100 * D) = ((2 : ℝ) ^ (-6 : ℤ) * α * 100) * D := by ring
      _ ≤ 200 * D := mul_le_mul_of_nonneg_right h6 hD_pos.le
      _ = 1 * (200 * D) := (one_mul _).symm
  have h200d2η₃ : 200 * d * (2 * η₃) ≤ (2 : ℝ) ^ (-6 : ℤ) * α := by
    dsimp only [η₃]
    have h1 : 200 * d * (2 * ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * D))) =
        (d / D) * ((2 : ℝ) ^ (-6 : ℤ) * α) := by
      have h26 : (2 : ℝ) * (2 : ℝ) ^ (-7 : ℤ) = (2 : ℝ) ^ (-6 : ℤ) := by norm_num
      calc
        200 * d * (2 * ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * D)))
          = (200 * d / (200 * D)) * ((2 * (2 : ℝ) ^ (-7 : ℤ)) * α) := by ring
        _ = (d / D) * ((2 : ℝ) ^ (-6 : ℤ) * α) := by rw [h26, mul_div_mul_left _ _ (by norm_num)]
    rw [h1]
    have hdD : d / D ≤ 1 := (div_le_one hD_pos).mpr hd_le_D
    calc
      (d / D) * ((2 : ℝ) ^ (-6 : ℤ) * α) ≤ 1 * ((2 : ℝ) ^ (-6 : ℤ) * α) :=
        mul_le_mul_of_nonneg_right hdD (by positivity)
      _ = (2 : ℝ) ^ (-6 : ℤ) * α := one_mul _
  have hconv_sym : ∀ (g : Vec n M → ℝ) (w : Vec n M),
      convB B₂ g b₂ w = corrB B₂ g b₂ w := by
    intro g w
    dsimp only [convB, corrB, convG, corrG, b₂]
    congr 1
    calc
      ∑ y : Vec n M, g y * indSet B₂ (w - y)
        = ∑ y : Vec n M, g y * indSet B₂ (y - w) := by
            refine sum_congr rfl fun y _ => ?_
            congr 1
            dsimp only [indSet]
            have hiff : w - y ∈ B₂ ↔ y - w ∈ B₂ := by
              constructor
              · intro h; have := neg_mem_bohr h; rwa [neg_sub] at this
              · intro h; have := neg_mem_bohr h; rwa [neg_sub] at this
            simp [hiff]
      _ = ∑ u : Vec n M, g (u + w) * indSet B₂ u := by
            refine Fintype.sum_equiv (Equiv.subRight w) _ _ fun y => ?_
            change g y * indSet B₂ (y - w) = g ((y - w) + w) * indSet B₂ (y - w)
            rw [sub_add_cancel]
  have hconv_comm : ∀ (g h : Vec n M → ℝ) (w : Vec n M),
      convB B₂ g h w = convB B₂ h g w := by
    intro g h w
    dsimp only [convB, convG]
    congr 1
    refine Fintype.sum_equiv (Equiv.subLeft w) _ _ fun y => ?_
    change g y * h (w - y) = h (w - y) * g (w - (w - y))
    rw [sub_sub_cancel, mul_comm]
  have havg_phi : (13 / 16 : ℝ) * α₃ <
      (1 / (B₃.card : ℝ)) * ∑ v ∈ B₃, indSet A₃ v * |φ (twiceG v)| := by
    have hdiag : (1 / (B₃.card : ℝ)) * ∑ v ∈ B₃, indSet A₃ v * convB B₂ a₂ a₂ (twiceG v) <
        (1 / 16 : ℝ) * α₃ := by
      have hpt_a2 : ∀ v ∈ A₃, convB B₂ a₂ a₂ (twiceG v) ≤ α₂⁻¹ ^ 2 / (B₂.card : ℝ) := by
        intro v hv
        dsimp only [convB, convG, a₂]
        have hsum_le1 : ∑ y : Vec n M, (α₂⁻¹ * indSet A₂ y) * (α₂⁻¹ * indSet A₂ (twiceG v - y)) ≤
            α₂⁻¹ ^ 2 := by
          have hsingle :
              ∑ y : Vec n M, (α₂⁻¹ * indSet A₂ y) * (α₂⁻¹ * indSet A₂ (twiceG v - y)) =
                (α₂⁻¹ * indSet A₂ v) * (α₂⁻¹ * indSet A₂ (twiceG v - v)) := by
            refine sum_eq_single v (fun y _ hyv => ?_) (fun h => (h (mem_univ v)).elim)
            by_cases hy : y ∈ A₂
            · by_cases hy2 : twiceG v - y ∈ A₂
              · exfalso
                have hvA' : v ∈ (A' : Set (Vec n M)) := mem_coe.mpr (mem_inter.mp hv).left
                have hyA' : y ∈ (A' : Set (Vec n M)) := mem_coe.mpr (mem_inter.mp hy).left
                have hy2A' : twiceG v - y ∈ (A' : Set (Vec n M)) :=
                  mem_coe.mpr (mem_inter.mp hy2).left
                have hap : y + (twiceG v - y) = v + v := by
                  dsimp only [twiceG]; abel
                exact hyv (hfree' hyA' hvA' hy2A' hap)
              · dsimp only [indSet]; simp [hy2]
            · dsimp only [indSet]; simp [hy]
          rw [hsingle]
          have hprod : indSet A₂ v * indSet A₂ (twiceG v - v) ≤ 1 :=
            (mul_le_mul_of_nonneg_right (indSet_le_one _ _) (indSet_nonneg _ _)).trans
              (by rw [one_mul]; exact indSet_le_one _ _)
          have hrew : (α₂⁻¹ * indSet A₂ v) * (α₂⁻¹ * indSet A₂ (twiceG v - v)) =
              α₂⁻¹ ^ 2 * (indSet A₂ v * indSet A₂ (twiceG v - v)) := by ring
          rw [hrew]
          exact mul_le_of_le_one_right (sq_nonneg _) hprod
        have hmul := mul_le_mul_of_nonneg_left hsum_le1
          (by positivity : (0 : ℝ) ≤ 1 / (B₂.card : ℝ))
        exact hmul.trans_eq (one_div_mul_eq_div _ _)
      have hsum_a2 :
          (1 / (B₃.card : ℝ)) * ∑ v ∈ B₃, indSet A₃ v * convB B₂ a₂ a₂ (twiceG v) ≤
            α₃ / (α₂ ^ 2 * (B₂.card : ℝ)) := by
        have hrew : ∑ v ∈ B₃, indSet A₃ v * convB B₂ a₂ a₂ (twiceG v) =
            ∑ v ∈ A₃, convB B₂ a₂ a₂ (twiceG v) := by
          have hA₃_sub : A₃ ⊆ B₃ := inter_subset_right
          calc
            ∑ v ∈ B₃, indSet A₃ v * convB B₂ a₂ a₂ (twiceG v)
              = ∑ v ∈ B₃, if v ∈ A₃ then convB B₂ a₂ a₂ (twiceG v) else 0 := by
                  refine sum_congr rfl fun v _ => ?_
                  dsimp only [indSet]; split_ifs <;> ring
            _ = ∑ v ∈ A₃, convB B₂ a₂ a₂ (twiceG v) := by
                  rw [sum_ite, filter_mem_eq_inter, inter_eq_right.mpr hA₃_sub,
                    sum_const_zero, add_zero]
        rw [hrew]
        calc
          (1 / (B₃.card : ℝ)) * ∑ v ∈ A₃, convB B₂ a₂ a₂ (twiceG v)
            ≤ (1 / (B₃.card : ℝ)) * ∑ _v ∈ A₃, (α₂⁻¹ ^ 2 / (B₂.card : ℝ)) :=
                mul_le_mul_of_nonneg_left (sum_le_sum fun v hv => hpt_a2 v hv) (by positivity)
          _ = (1 / (B₃.card : ℝ)) * ((A₃.card : ℝ) * (α₂⁻¹ ^ 2 / (B₂.card : ℝ))) := by
                rw [sum_const, nsmul_eq_mul]
          _ = α₃ / (α₂ ^ 2 * (B₂.card : ℝ)) := by
                dsimp only [α₃]
                rw [inv_eq_one_div, one_div_pow]
                ring
      have hdenom : (16 : ℝ) < α₂ ^ 2 * (B₂.card : ℝ) := by
        have hsq : ((7 / 8 : ℝ) * α) ^ 2 < α₂ ^ 2 :=
          pow_lt_pow_left₀ hα₂_gt78 (by positivity) (by norm_num)
        have hmul : ((7 / 8 : ℝ) * α) ^ 2 * (B₂.card : ℝ) < α₂ ^ 2 * (B₂.card : ℝ) :=
          mul_lt_mul_of_pos_right hsq hB₂_pos
        have h49 : ((7 / 8 : ℝ) * α) ^ 2 * (B₂.card : ℝ) =
            (49 / 64 : ℝ) * (α ^ 2 * (B₂.card : ℝ)) := by
          ring
        linarith
      refine hsum_a2.trans_lt ?_
      rw [div_lt_iff₀ (by positivity)]
      have h16 : (16 : ℝ) * ((1 / 16 : ℝ) * α₃) = α₃ := by ring
      calc
        α₃ = (1 / 16 : ℝ) * α₃ * 16 := by ring
        _ < (1 / 16 : ℝ) * α₃ * (α₂ ^ 2 * (B₂.card : ℝ)) :=
          mul_lt_mul_of_pos_left hdenom (by positivity)
    have hpt_lower : ∀ v ∈ B₃,
        (59 / 64 : ℝ) - convB B₂ a₂ a₂ (twiceG v) < |φ (twiceG v)| := by
      intro v hv
      have h2v : twiceG v ∈ bohr Γ (2 * η₃ * ρ₂) := by
        have h1 : twiceG v ∈ bohr Γ (ρ₃ + ρ₃) := add_mem_bohr hv hv
        exact bohr_mono Γ (by linarith [hρ₃_hi]) h1
      have hbb := corrB_ind_ge hreg₂ (by positivity : 0 ≤ 2 * η₃) h2η₃_le h2v
      have hfb := abs_corrB_bal_ind_le hreg₂ (by positivity : 0 ≤ 2 * η₃) h2η₃_le h2v
        hf₂_supp hf₂_zero (by positivity : 0 ≤ α₂⁻¹) hf₂_bdd
      have h1 : (63 / 64 : ℝ) ≤ convB B₂ b₂ b₂ (twiceG v) := by
        rw [hconv_sym]
        have hbb' : 1 - 200 * d * (2 * η₃) ≤ corrB B₂ b₂ b₂ (twiceG v) := hbb
        have h26 : (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 := by norm_num
        have h6 : (2 : ℝ) ^ (-6 : ℤ) * α ≤ 1 / 64 := by rw [h26]; linarith
        calc
          (63 / 64 : ℝ) = 1 - 1 / 64 := by norm_num
          _ ≤ 1 - (2 : ℝ) ^ (-6 : ℤ) * α := sub_le_sub_left h6 1
          _ ≤ 1 - 200 * d * (2 * η₃) := sub_le_sub_left h200d2η₃ 1
          _ ≤ corrB B₂ b₂ b₂ (twiceG v) := hbb'
      have h2 : |convB B₂ f₂ b₂ (twiceG v)| < 1 / 32 := by
        rw [hconv_sym]
        have hle1 : |corrB B₂ f₂ b₂ (twiceG v)| ≤ α₂⁻¹ * ((2 : ℝ) ^ (-6 : ℤ) * α) :=
          hfb.left.trans (mul_le_mul_of_nonneg_left h200d2η₃ (by positivity))
        have hlt2 : α₂⁻¹ * ((2 : ℝ) ^ (-6 : ℤ) * α) < 1 / 32 := by
          have h26 : (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 := by norm_num
          rw [h26, ← div_eq_inv_mul, div_lt_iff₀ hα₂_pos]
          linarith
        exact lt_of_le_of_lt hle1 hlt2
      have h3 : |convB B₂ b₂ f₂ (twiceG v)| < 1 / 32 := by
        rw [hconv_comm]; exact h2
      have hexp : convB B₂ a₂ a₂ (twiceG v) =
          convB B₂ b₂ b₂ (twiceG v) + convB B₂ f₂ b₂ (twiceG v) +
            convB B₂ b₂ f₂ (twiceG v) + φ (twiceG v) := by
        dsimp only [φ, convB, convG]
        rw [← mul_add, ← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib,
          ← sum_add_distrib]
        congr 1
        refine sum_congr rfl fun y _ => ?_
        have ha : ∀ u, a₂ u = b₂ u + f₂ u := fun u => (add_sub_cancel (b₂ u) (a₂ u)).symm
        rw [ha y, ha (twiceG v - y)]
        ring
      have hnegphi : -φ (twiceG v) ≤ |φ (twiceG v)| := neg_le_abs _
      have hfb_lo : -(1 / 32 : ℝ) < convB B₂ f₂ b₂ (twiceG v) := (abs_lt.mp h2).left
      have hbf_lo : -(1 / 32 : ℝ) < convB B₂ b₂ f₂ (twiceG v) := (abs_lt.mp h3).left
      linarith
    have hsum_strict :
        (1 / (B₃.card : ℝ)) * ∑ v ∈ B₃, indSet A₃ v * ((59 / 64 : ℝ) - convB B₂ a₂ a₂ (twiceG v)) <
          (1 / (B₃.card : ℝ)) * ∑ v ∈ B₃, indSet A₃ v * |φ (twiceG v)| := by
      have hA₃_ne : A₃.Nonempty := by
        have hpos : 0 < A₃.card := by
          have : (0 : ℝ) < (A₃.card : ℝ) := by
            have := mul_pos hα₃_pos hB₃_pos
            dsimp only [α₃] at this
            rwa [div_mul_cancel₀ _ hB₃_pos.ne'] at this
          exact_mod_cast this
        exact card_pos.mp hpos
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      obtain ⟨v₀, hv₀⟩ := hA₃_ne
      refine sum_lt_sum (fun v hv => ?_) ⟨v₀, (mem_inter.mp hv₀).right, ?_⟩
      · exact mul_le_mul_of_nonneg_left (hpt_lower v hv).le (indSet_nonneg _ _)
      · have h1 : indSet A₃ v₀ = 1 := by dsimp only [indSet]; simp [hv₀]
        rw [h1, one_mul, one_mul]
        exact hpt_lower v₀ (mem_inter.mp hv₀).right
    have hsum_split :
        (1 / (B₃.card : ℝ)) * ∑ v ∈ B₃, indSet A₃ v * ((59 / 64 : ℝ) - convB B₂ a₂ a₂ (twiceG v)) =
          (59 / 64 : ℝ) * α₃ -
            (1 / (B₃.card : ℝ)) * ∑ v ∈ B₃, indSet A₃ v * convB B₂ a₂ a₂ (twiceG v) := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, mul_sub]
      congr 1
      have hA₃_sum : ∑ v ∈ B₃, indSet A₃ v * (59 / 64 : ℝ) = (A₃.card : ℝ) * (59 / 64 : ℝ) := by
        rw [← sum_mul]
        congr 1
        have hsub : A₃ ⊆ B₃ := inter_subset_right
        calc
          ∑ v ∈ B₃, indSet A₃ v = ∑ v ∈ B₃, if v ∈ A₃ then (1 : ℝ) else 0 := rfl
          _ = (A₃.card : ℝ) := by
                rw [sum_ite, filter_mem_eq_inter, inter_eq_right.mpr hsub,
                  sum_const, nsmul_eq_mul, mul_one, sum_const_zero, add_zero]
      rw [hA₃_sum]
      dsimp only [α₃]
      ring
    linarith
  exact ⟨hφ_bdd, havg_phi⟩

/-- Helper for Lemma 2.2: shift-before-Hölder lifting given an already-aligned translate `A'`. -/
lemma lemma_2_2_shift_holder {n M : ℕ} [NeZero M] (hodd : Odd M)
    {Γ : Finset (Vec n M)} {ρ₂ ρ₃ ρ₄ α : ℝ}
    (hreg₂ : IsRegularBohr Γ ρ₂) (hreg₃ : IsRegularBohr Γ ρ₃) (hreg₄ : IsRegularBohr Γ ρ₄)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hρ₃_hi : ρ₃ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₂)
    (hρ₄_hi : ρ₄ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α ^ 2 / (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₃)
    (hHB : 32 ≤ α ^ 2 * ((bohr Γ ρ₂).card : ℝ))
    {A' : Finset (Vec n M)} (hfree' : ThreeAPFree (A' : Set (Vec n M)))
    (hα₂_gt78 : (7 / 8 : ℝ) * α < ((A' ∩ bohr Γ ρ₂).card : ℝ) / ((bohr Γ ρ₂).card : ℝ))
    (hα₃_gt78 : (7 / 8 : ℝ) * α < ((A' ∩ bohr Γ ρ₃).card : ℝ) / ((bohr Γ ρ₃).card : ℝ)) :
    let B₂ := bohr Γ ρ₂
    let B₃ := bohr Γ ρ₃
    let α₂ := ((A' ∩ B₂).card : ℝ) / (B₂.card : ℝ)
    let α₃ := ((A' ∩ B₃).card : ℝ) / (B₃.card : ℝ)
    let f₂ := fun x => α₂⁻¹ * indSet (A' ∩ B₂) x - indSet B₂ x
    let p₁ := 2 * Nat.ceil (Real.logb 2 (2 / α₃))
    2 ≤ p₁ ∧
    (1 / 2 : ℝ) ^ p₁ <
      (1 / (((bohr (Γ.image halfG) ρ₄).card : ℝ) * ((bohr (Γ.image halfG) ρ₃).card : ℝ))) *
        ∑ r₁ ∈ bohr (Γ.image halfG) ρ₄, ∑ r₂ ∈ bohr (Γ.image halfG) ρ₃,
          (convB B₂ f₂ f₂ (r₁ + r₂)) ^ p₁ := by
  classical
  dsimp only
  set B₂ := bohr Γ ρ₂
  set B₃ := bohr Γ ρ₃
  set B₄ := bohr Γ ρ₄
  set d : ℝ := (Γ.card : ℝ)
  set D : ℝ := max (1 : ℝ) d
  obtain ⟨hD_ge1, hd_le_D, hD_pos⟩ := max_one_card_bounds Γ
  obtain ⟨hB₃_ne, hB₃_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₃.left.le
  obtain ⟨hB₄_ne, hB₄_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₄.left.le
  set η₄ : ℝ := (2 : ℝ) ^ (-7 : ℤ) * α ^ 2 / (200 * D)
  set A₂ := A' ∩ B₂
  set A₃ := A' ∩ B₃
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set α₃ := (A₃.card : ℝ) / (B₃.card : ℝ)
  have hα₂_pos : 0 < α₂ := lt_trans (by positivity) hα₂_gt78
  have hα₃_pos : 0 < α₃ := lt_trans (by positivity) hα₃_gt78
  have hα₃_le1 : α₃ ≤ 1 := subset_density_le_one inter_subset_right hB₃_ne
  set p₁ : ℕ := 2 * Nat.ceil (Real.logb 2 (2 / α₃))
  have hp₁_ge2 : 2 ≤ p₁ := (rpow_one_div_le_sqrt_two hα₃_pos hα₃_le1).left
  refine ⟨hp₁_ge2, ?_⟩
  let f₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x - indSet B₂ x
  let φ : Vec n M → ℝ := convB B₂ f₂ f₂
  obtain ⟨hφ_bdd, havg_phi⟩ := lemma_2_2_avg_phi hreg₂ hreg₃ hα_pos hα_le1 hρ₃_hi hHB hfree'
    hα₂_gt78 hα₃_gt78
  have hη₄_le : η₄ ≤ 1 / (100 * D) :=
    scaled_sq_div_200_le_inv_100 (by norm_num) hα_pos.le hα_le1 hD_pos
  have h200dη₄ : 200 * d * η₄ ≤ (2 : ℝ) ^ (-7 : ℤ) * α ^ 2 :=
    mul_200_card_div_le hd_le_D hD_pos (by positivity)
  have hshift_s1 : ∀ s₁ ∈ B₄,
      (3 / 4 : ℝ) * α₃ <
        (1 / (B₃.card : ℝ)) * ∑ u ∈ B₃, indSet A₃ (u + s₁) * |φ (twiceG s₁ + twiceG u)| := by
    intro s₁ hs₁
    have hs₁B : s₁ ∈ bohr Γ (η₄ * ρ₃) := bohr_mono Γ hρ₄_hi hs₁
    have hrew :
        ∑ u ∈ B₃, indSet A₃ (u + s₁) * |φ (twiceG s₁ + twiceG u)| =
          ∑ v : Vec n M, indSet B₃ (v - s₁) * (indSet A₃ v * |φ (twiceG v)|) := by
      calc
        ∑ u ∈ B₃, indSet A₃ (u + s₁) * |φ (twiceG s₁ + twiceG u)|
          = ∑ u : Vec n M, indSet B₃ u * (indSet A₃ (u + s₁) * |φ (twiceG (u + s₁))|) := by
              have h1 : ∀ u : Vec n M,
                  indSet B₃ u * (indSet A₃ (u + s₁) * |φ (twiceG (u + s₁))|) =
                    if u ∈ B₃ then indSet A₃ (u + s₁) * |φ (twiceG s₁ + twiceG u)| else 0 := by
                intro u
                have htw : twiceG (u + s₁) = twiceG s₁ + twiceG u := by dsimp only [twiceG]; abel
                rw [htw]
                dsimp only [indSet]; split_ifs <;> ring
              simp_rw [h1]
              simp only [sum_ite, filter_univ_mem, sum_const_zero, add_zero]
        _ = ∑ v : Vec n M, indSet B₃ (v - s₁) * (indSet A₃ v * |φ (twiceG v)|) := by
              refine Fintype.sum_equiv (Equiv.addRight s₁) _ _ fun u => ?_
              change indSet B₃ u * (indSet A₃ (u + s₁) * |φ (twiceG (u + s₁))|) =
                indSet B₃ ((u + s₁) - s₁) * (indSet A₃ (u + s₁) * |φ (twiceG (u + s₁))|)
              rw [add_sub_cancel_right]
    have hrew0 :
        ∑ v ∈ B₃, indSet A₃ v * |φ (twiceG v)| =
          ∑ v : Vec n M, indSet B₃ v * (indSet A₃ v * |φ (twiceG v)|) := by
      have h1 : ∀ v : Vec n M, indSet B₃ v * (indSet A₃ v * |φ (twiceG v)|) =
          if v ∈ B₃ then indSet A₃ v * |φ (twiceG v)| else 0 := fun v => by
        dsimp only [indSet]; split_ifs <;> ring
      simp_rw [h1]
      simp only [sum_ite, filter_univ_mem, sum_const_zero, add_zero]
    have hdiff :
        (1 / (B₃.card : ℝ)) * ∑ v ∈ B₃, indSet A₃ v * |φ (twiceG v)| -
          (1 / (B₃.card : ℝ)) * ∑ u ∈ B₃, indSet A₃ (u + s₁) * |φ (twiceG s₁ + twiceG u)| <
            (1 / 16 : ℝ) * α₃ := by
      rw [hrew0, hrew, ← mul_sub, ← sum_sub_distrib]
      have hbound :
          ∑ v : Vec n M, (indSet B₃ v * (indSet A₃ v * |φ (twiceG v)|) -
              indSet B₃ (v - s₁) * (indSet A₃ v * |φ (twiceG v)|)) ≤
            (2 * α₂⁻¹) * (200 * d * η₄ * (B₃.card : ℝ)) := by
        calc
          ∑ v : Vec n M, (indSet B₃ v * (indSet A₃ v * |φ (twiceG v)|) -
              indSet B₃ (v - s₁) * (indSet A₃ v * |φ (twiceG v)|))
            ≤ ∑ v : Vec n M, (2 * α₂⁻¹) * |indSet B₃ v - indSet B₃ (v - s₁)| := by
                refine sum_le_sum fun v _ => ?_
                have hfac : indSet B₃ v * (indSet A₃ v * |φ (twiceG v)|) -
                    indSet B₃ (v - s₁) * (indSet A₃ v * |φ (twiceG v)|) =
                    (indSet B₃ v - indSet B₃ (v - s₁)) * (indSet A₃ v * |φ (twiceG v)|) := by ring
                rw [hfac]
                have hcoeff_nn : 0 ≤ indSet A₃ v * |φ (twiceG v)| :=
                  mul_nonneg (indSet_nonneg _ _) (abs_nonneg _)
                have hcoeff_le : indSet A₃ v * |φ (twiceG v)| ≤ 2 * α₂⁻¹ := by
                  calc
                    indSet A₃ v * |φ (twiceG v)| ≤ 1 * (2 * α₂⁻¹) :=
                      mul_le_mul (indSet_le_one _ _) (hφ_bdd _) (abs_nonneg _) zero_le_one
                    _ = 2 * α₂⁻¹ := one_mul _
                calc
                  (indSet B₃ v - indSet B₃ (v - s₁)) * (indSet A₃ v * |φ (twiceG v)|)
                    ≤ |indSet B₃ v - indSet B₃ (v - s₁)| * (indSet A₃ v * |φ (twiceG v)|) :=
                      mul_le_mul_of_nonneg_right (le_abs_self _) hcoeff_nn
                  _ ≤ |indSet B₃ v - indSet B₃ (v - s₁)| * (2 * α₂⁻¹) :=
                      mul_le_mul_of_nonneg_left hcoeff_le (abs_nonneg _)
                  _ = (2 * α₂⁻¹) * |indSet B₃ v - indSet B₃ (v - s₁)| := mul_comm _ _
          _ = (2 * α₂⁻¹) * ∑ v : Vec n M, |indSet B₃ v - indSet B₃ (v - s₁)| := by
                rw [← mul_sum]
          _ ≤ (2 * α₂⁻¹) * (200 * d * η₄ * (B₃.card : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                simpa only [indSet] using card_bohr_symmDiff_le hreg₃ (by positivity) hη₄_le hs₁B
      have hdiv_le :
          (1 / (B₃.card : ℝ)) *
              ∑ v : Vec n M, (indSet B₃ v * (indSet A₃ v * |φ (twiceG v)|) -
                indSet B₃ (v - s₁) * (indSet A₃ v * |φ (twiceG v)|)) ≤
            2 * α₂⁻¹ * ((2 : ℝ) ^ (-7 : ℤ) * α ^ 2) := by
        calc
          (1 / (B₃.card : ℝ)) * _ ≤
              (1 / (B₃.card : ℝ)) * ((2 * α₂⁻¹) * (200 * d * η₄ * (B₃.card : ℝ))) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
          _ = (2 * α₂⁻¹) * (200 * d * η₄) := by
            have hcancel : (1 / (B₃.card : ℝ)) * (B₃.card : ℝ) = 1 :=
              one_div_mul_cancel hB₃_pos.ne'
            linear_combination ((2 * α₂⁻¹) * (200 * d * η₄)) * hcancel
          _ ≤ (2 * α₂⁻¹) * ((2 : ℝ) ^ (-7 : ℤ) * α ^ 2) :=
            mul_le_mul_of_nonneg_left h200dη₄ (by positivity)
      refine hdiv_le.trans_lt ?_
      have hpow7 : (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 := by norm_num
      rw [hpow7]
      have hrew_div : 2 * α₂⁻¹ * ((1 / 128 : ℝ) * α ^ 2) = (1 / 64 : ℝ) * α ^ 2 / α₂ := by
        rw [div_eq_mul_inv]; ring
      rw [hrew_div, div_lt_iff₀ hα₂_pos]
      have hprod : ((7 / 8 : ℝ) * α) * ((7 / 8 : ℝ) * α) < α₃ * α₂ :=
        mul_lt_mul'' hα₃_gt78 hα₂_gt78 (by positivity) (by positivity)
      have h49 : ((7 / 8 : ℝ) * α) * ((7 / 8 : ℝ) * α) = (49 / 64 : ℝ) * α ^ 2 := by ring
      have h16 : (1 / 64 : ℝ) * α ^ 2 < (1 / 16 : ℝ) * ((49 / 64 : ℝ) * α ^ 2) := by
        have hsq_pos : 0 < α ^ 2 := sq_pos_of_pos hα_pos
        linarith
      linarith
    linarith
  have havg_prod : (3 / 4 : ℝ) <
      (1 / ((B₄ ×ˢ B₃).card : ℝ)) *
        ∑ p ∈ B₄ ×ˢ B₃, (α₃⁻¹ * indSet A₃ (p.snd + p.fst)) * |φ (twiceG p.fst + twiceG p.snd)| := by
    have hcard_prod : ((B₄ ×ˢ B₃).card : ℝ) = (B₄.card : ℝ) * (B₃.card : ℝ) := by
      rw [card_product, Nat.cast_mul]
    rw [hcard_prod, sum_product]
    have hsum_gt :
        (B₄.card : ℝ) * (3 / 4 : ℝ) <
          ∑ s₁ ∈ B₄, (1 / (B₃.card : ℝ)) *
            ∑ u ∈ B₃, (α₃⁻¹ * indSet A₃ (u + s₁)) * |φ (twiceG s₁ + twiceG u)| := by
      calc
        (B₄.card : ℝ) * (3 / 4 : ℝ) = ∑ _s₁ ∈ B₄, (3 / 4 : ℝ) := by
            rw [sum_const, nsmul_eq_mul]
        _ < ∑ s₁ ∈ B₄, (1 / (B₃.card : ℝ)) *
              ∑ u ∈ B₃, (α₃⁻¹ * indSet A₃ (u + s₁)) * |φ (twiceG s₁ + twiceG u)| := by
            refine sum_lt_sum_of_nonempty hB₄_ne fun s₁ hs₁ => ?_
            have h1 := hshift_s1 s₁ hs₁
            have hmul :
                (1 / (B₃.card : ℝ)) *
                    ∑ u ∈ B₃, (α₃⁻¹ * indSet A₃ (u + s₁)) * |φ (twiceG s₁ + twiceG u)| =
                  α₃⁻¹ * ((1 / (B₃.card : ℝ)) *
                    ∑ u ∈ B₃, indSet A₃ (u + s₁) * |φ (twiceG s₁ + twiceG u)|) := by
              calc
                (1 / (B₃.card : ℝ)) *
                    ∑ u ∈ B₃, (α₃⁻¹ * indSet A₃ (u + s₁)) * |φ (twiceG s₁ + twiceG u)|
                  = (1 / (B₃.card : ℝ)) *
                      ∑ u ∈ B₃, α₃⁻¹ * (indSet A₃ (u + s₁) * |φ (twiceG s₁ + twiceG u)|) := by
                      congr 1; exact sum_congr rfl fun u _ => mul_assoc α₃⁻¹ _ _
                _ = α₃⁻¹ * ((1 / (B₃.card : ℝ)) *
                      ∑ u ∈ B₃, indSet A₃ (u + s₁) * |φ (twiceG s₁ + twiceG u)|) := by
                      rw [← mul_sum, mul_left_comm]
            rw [hmul]
            have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hα₃_pos)
            rwa [mul_comm (3 / 4 : ℝ) α₃, ← mul_assoc, inv_mul_cancel₀ hα₃_pos.ne', one_mul] at h2
    have hrew :
        (1 / ((B₄.card : ℝ) * (B₃.card : ℝ))) *
            ∑ s₁ ∈ B₄, ∑ u ∈ B₃, (α₃⁻¹ * indSet A₃ (u + s₁)) * |φ (twiceG s₁ + twiceG u)| =
          (1 / (B₄.card : ℝ)) *
            ∑ s₁ ∈ B₄, (1 / (B₃.card : ℝ)) *
              ∑ u ∈ B₃, (α₃⁻¹ * indSet A₃ (u + s₁)) * |φ (twiceG s₁ + twiceG u)| := by
      simp_rw [← mul_sum, ← mul_assoc]
      congr 1
      rw [one_div_mul_one_div]
    rw [hrew]
    have h3 := mul_lt_mul_of_pos_left hsum_gt (by positivity : (0 : ℝ) < 1 / (B₄.card : ℝ))
    rwa [← mul_assoc, one_div_mul_cancel hB₄_pos.ne', one_mul] at h3
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp₁_gt1 : (1 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (by omega : 1 < p₁)
  let q₁ : ℝ := (p₁ : ℝ) / ((p₁ : ℝ) - 1)
  have hpq : ((p₁ : ℝ)).HolderConjugate q₁ := holderConjugate_div_sub_one hp₁_gt1
  have hprod_ne : (B₄ ×ˢ B₃).Nonempty := hB₄_ne.product hB₃_ne
  have hhold := holder_avg hprod_ne
    (fun p : Vec n M × Vec n M => |φ (twiceG p.fst + twiceG p.snd)|)
    (fun p : Vec n M × Vec n M => α₃⁻¹ * indSet A₃ (p.snd + p.fst)) hpq
  have hhold' :
      (3 / 4 : ℝ) <
        ((1 / ((B₄ ×ˢ B₃).card : ℝ)) *
            ∑ p ∈ B₄ ×ˢ B₃, |φ (twiceG p.fst + twiceG p.snd)| ^ (p₁ : ℝ)) ^ (1 / (p₁ : ℝ)) *
          ((1 / ((B₄ ×ˢ B₃).card : ℝ)) *
            ∑ p ∈ B₄ ×ˢ B₃, |α₃⁻¹ * indSet A₃ (p.snd + p.fst)| ^ q₁) ^ (1 / q₁) := by
    refine havg_prod.trans_le ?_
    calc
      (1 / ((B₄ ×ˢ B₃).card : ℝ)) *
          ∑ p ∈ B₄ ×ˢ B₃, (α₃⁻¹ * indSet A₃ (p.snd + p.fst)) * |φ (twiceG p.fst + twiceG p.snd)|
        = (1 / ((B₄ ×ˢ B₃).card : ℝ)) *
            ∑ p ∈ B₄ ×ˢ B₃, |φ (twiceG p.fst + twiceG p.snd)| *
              (α₃⁻¹ * indSet A₃ (p.snd + p.fst)) := by
            congr 1; refine sum_congr rfl fun p _ => mul_comm _ _
      _ ≤ _ := by
            simpa only [abs_abs] using hhold
  have hq₁_pos : 0 < q₁ := hpq.symm.pos
  have hLq_le :
      ((1 / ((B₄ ×ˢ B₃).card : ℝ)) *
          ∑ p ∈ B₄ ×ˢ B₃, |α₃⁻¹ * indSet A₃ (p.snd + p.fst)| ^ q₁) ^ (1 / q₁) ≤ Real.sqrt 2 := by
    have hsum_le :
        (1 / ((B₄ ×ˢ B₃).card : ℝ)) *
            ∑ p ∈ B₄ ×ˢ B₃, |α₃⁻¹ * indSet A₃ (p.snd + p.fst)| ^ q₁ ≤
          (α₃⁻¹) ^ q₁ * α₃ := by
      have hcard_prod : ((B₄ ×ˢ B₃).card : ℝ) = (B₄.card : ℝ) * (B₃.card : ℝ) := by
        rw [card_product, Nat.cast_mul]
      rw [hcard_prod, sum_product]
      have hinner : ∀ s₁ ∈ B₄,
          ∑ u ∈ B₃, |α₃⁻¹ * indSet A₃ (u + s₁)| ^ q₁ ≤ (α₃⁻¹) ^ q₁ * (A₃.card : ℝ) := by
        intro s₁ _
        calc
          ∑ u ∈ B₃, |α₃⁻¹ * indSet A₃ (u + s₁)| ^ q₁
            = (α₃⁻¹) ^ q₁ * ∑ u ∈ B₃, indSet A₃ (u + s₁) := by
                rw [mul_sum]
                refine sum_congr rfl fun u _ => ?_
                have hnn : 0 ≤ α₃⁻¹ * indSet A₃ (u + s₁) :=
                  mul_nonneg (by positivity) (indSet_nonneg _ _)
                rw [abs_of_nonneg hnn, Real.mul_rpow (by positivity) (indSet_nonneg _ _)]
                congr 1
                dsimp only [indSet]
                split_ifs
                · exact Real.one_rpow q₁
                · exact Real.zero_rpow hq₁_pos.ne'
          _ ≤ (α₃⁻¹) ^ q₁ * ∑ u : Vec n M, indSet A₃ (u + s₁) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact sum_le_univ_sum_of_nonneg fun _ => indSet_nonneg _ _
          _ = (α₃⁻¹) ^ q₁ * (A₃.card : ℝ) := by
                congr 1
                calc
                  ∑ u : Vec n M, indSet A₃ (u + s₁) = ∑ v : Vec n M, indSet A₃ v :=
                    Fintype.sum_equiv (Equiv.addRight s₁) _ _ (fun _ => rfl)
                  _ = (A₃.card : ℝ) := sum_indSet A₃
      calc
        (1 / ((B₄.card : ℝ) * (B₃.card : ℝ))) *
            ∑ s₁ ∈ B₄, ∑ u ∈ B₃, |α₃⁻¹ * indSet A₃ (u + s₁)| ^ q₁
          ≤ (1 / ((B₄.card : ℝ) * (B₃.card : ℝ))) *
              ∑ _s₁ ∈ B₄, ((α₃⁻¹) ^ q₁ * (A₃.card : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_le_sum hinner) (by positivity)
        _ = (1 / ((B₄.card : ℝ) * (B₃.card : ℝ))) *
              ((B₄.card : ℝ) * ((α₃⁻¹) ^ q₁ * (A₃.card : ℝ))) := by
            rw [sum_const, nsmul_eq_mul]
        _ = (α₃⁻¹) ^ q₁ * α₃ := by
            dsimp only [α₃]
            rw [one_div_mul_eq_div, mul_div_mul_left _ _ hB₄_pos.ne', mul_div_assoc]
    have hpow_le :
        ((1 / ((B₄ ×ˢ B₃).card : ℝ)) *
            ∑ p ∈ B₄ ×ˢ B₃, |α₃⁻¹ * indSet A₃ (p.snd + p.fst)| ^ q₁) ^ (1 / q₁) ≤
          ((α₃⁻¹) ^ q₁ * α₃) ^ (1 / q₁) := by
      refine Real.rpow_le_rpow ?_ hsum_le (by positivity)
      refine mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
    refine hpow_le.trans ?_
    rw [rpow_inv_mul_holder hα₃_pos hpq]
    exact (rpow_one_div_le_sqrt_two hα₃_pos hα₃_le1).right
  have hLp_gt : (1 / 2 : ℝ) <
      ((1 / ((B₄ ×ˢ B₃).card : ℝ)) *
          ∑ p ∈ B₄ ×ˢ B₃, |φ (twiceG p.fst + twiceG p.snd)| ^ (p₁ : ℝ)) ^ (1 / (p₁ : ℝ)) := by
    have hnn : 0 ≤ ((1 / ((B₄ ×ˢ B₃).card : ℝ)) *
        ∑ p ∈ B₄ ×ˢ B₃, |φ (twiceG p.fst + twiceG p.snd)| ^ (p₁ : ℝ)) ^ (1 / (p₁ : ℝ)) := by
      positivity
    have h1 : (3 / 4 : ℝ) <
        ((1 / ((B₄ ×ˢ B₃).card : ℝ)) *
            ∑ p ∈ B₄ ×ˢ B₃, |φ (twiceG p.fst + twiceG p.snd)| ^ (p₁ : ℝ)) ^ (1 / (p₁ : ℝ)) *
          Real.sqrt 2 :=
      hhold'.trans_le (mul_le_mul_of_nonneg_left hLq_le hnn)
    have hsqrt2 : (1 / 2 : ℝ) * Real.sqrt 2 < 3 / 4 := by
      have hsq : ((1 / 2 : ℝ) * Real.sqrt 2) ^ 2 < (3 / 4 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact lt_of_mul_lt_mul_right (hsqrt2.trans h1) hsqrt2_pos.le
  have hpow_gt : (1 / 2 : ℝ) ^ p₁ <
      (1 / ((B₄ ×ˢ B₃).card : ℝ)) *
        ∑ p ∈ B₄ ×ˢ B₃, (φ (twiceG p.fst + twiceG p.snd)) ^ p₁ := by
    have hlt := pow_lt_pow_left₀ hLp_gt (by norm_num : (0 : ℝ) ≤ 1 / 2) (by omega : p₁ ≠ 0)
    have hbase_nn : 0 ≤ (1 / ((B₄ ×ˢ B₃).card : ℝ)) *
        ∑ p ∈ B₄ ×ˢ B₃, |φ (twiceG p.fst + twiceG p.snd)| ^ (p₁ : ℝ) := by
      refine mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
    have hrhs_eq :
        (((1 / ((B₄ ×ˢ B₃).card : ℝ)) *
            ∑ p ∈ B₄ ×ˢ B₃, |φ (twiceG p.fst + twiceG p.snd)| ^ (p₁ : ℝ)) ^ (1 / (p₁ : ℝ))) ^ p₁ =
          (1 / ((B₄ ×ˢ B₃).card : ℝ)) *
            ∑ p ∈ B₄ ×ˢ B₃, (φ (twiceG p.fst + twiceG p.snd)) ^ p₁ := by
      rw [← Real.rpow_natCast _ p₁, ← Real.rpow_mul hbase_nn,
        one_div_mul_cancel hp₁_pos.ne', Real.rpow_one]
      congr 1
      refine sum_congr rfl fun p _ => ?_
      rw [Real.rpow_natCast]
      have heven : Even p₁ := ⟨Nat.ceil (Real.logb 2 (2 / α₃)), by dsimp only [p₁]; ring⟩
      exact heven.pow_abs _
    rwa [hrhs_eq] at hlt
  have hR₁_eq : bohr (Γ.image halfG) ρ₄ = B₄.image twiceG := (image_twiceG_bohr hodd Γ ρ₄).symm
  have hR₂_eq : bohr (Γ.image halfG) ρ₃ = B₃.image twiceG := (image_twiceG_bohr hodd Γ ρ₃).symm
  have hcard_eq : ((B₄ ×ˢ B₃).card : ℝ) =
      ((bohr (Γ.image halfG) ρ₄).card : ℝ) * ((bohr (Γ.image halfG) ρ₃).card : ℝ) := by
    rw [card_product, Nat.cast_mul, card_bohr_image_halfG hodd, card_bohr_image_halfG hodd]
  have hsum_eq :
      ∑ p ∈ B₄ ×ˢ B₃, (φ (twiceG p.fst + twiceG p.snd)) ^ p₁ =
        ∑ r₁ ∈ bohr (Γ.image halfG) ρ₄, ∑ r₂ ∈ bohr (Γ.image halfG) ρ₃, (φ (r₁ + r₂)) ^ p₁ := by
    rw [sum_product, hR₁_eq, hR₂_eq, sum_image (fun _ _ _ _ h => twiceG_injective hodd h)]
    refine sum_congr rfl fun s₁ _ => ?_
    rw [sum_image (fun _ _ _ _ h => twiceG_injective hodd h)]
  rw [hcard_eq, hsum_eq] at hpow_gt
  exact hpow_gt

/-- Lemma 2.2: Three-scale alignment and shift-before-Hölder lifting with zero `L²` radius loss. -/
lemma lemma_2_2_alignment_and_holder {n M : ℕ} [NeZero M] (hodd : Odd M)
    {Γ : Finset (Vec n M)} {ρ : ℝ} (hreg : IsRegularBohr Γ ρ)
    {A : Finset (Vec n M)} (hfree : ThreeAPFree (A : Set (Vec n M)))
    {ρ₂ ρ₃ ρ₄ : ℝ}
    (hreg₂ : IsRegularBohr Γ ρ₂) (hreg₃ : IsRegularBohr Γ ρ₃) (hreg₄ : IsRegularBohr Γ ρ₄)
    (hα_pos : 0 < ((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ))
    (hρ₂_hi : ρ₂ ≤ (2 ^ (-25 : ℤ) * (((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ)) /
      (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ)
    (hρ₃_hi : ρ₃ ≤ (2 ^ (-7 : ℤ) * (((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ)) /
      (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₂)
    (hρ₄_hi : ρ₄ ≤ (2 ^ (-7 : ℤ) * (((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ)) ^ 2 /
      (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₃)
    (hHB : 32 ≤ (((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ)) ^ 2 *
      ((bohr Γ ρ₂).card : ℝ)) :
    (∃ x₀ ∈ bohr Γ ρ, (1 + (2 : ℝ) ^ (-22 : ℤ)) *
        (((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ)) ≤
      ((A ∩ (bohr Γ ρ₂).image (· + x₀)).card : ℝ) / ((bohr Γ ρ₂).card : ℝ)) ∨
    (∃ x₀ ∈ bohr Γ ρ, (1 + (2 : ℝ) ^ (-22 : ℤ)) *
        (((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ)) ≤
      ((A ∩ (bohr Γ ρ₃).image (· + x₀)).card : ℝ) / ((bohr Γ ρ₃).card : ℝ)) ∨
    (∃ x₀ : Vec n M,
      let A' := A.image (· - x₀)
      let B₂ := bohr Γ ρ₂
      let B₃ := bohr Γ ρ₃
      let α := ((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ)
      let α₂ := ((A' ∩ B₂).card : ℝ) / (B₂.card : ℝ)
      let α₃ := ((A' ∩ B₃).card : ℝ) / (B₃.card : ℝ)
      let f₂ := fun x => α₂⁻¹ * indSet (A' ∩ B₂) x - indSet B₂ x
      let p₁ := 2 * Nat.ceil (Real.logb 2 (2 / α₃))
      (1 - (2 : ℝ) ^ (-21 : ℤ)) * α < α₂ ∧ α₂ < (1 + (2 : ℝ) ^ (-22 : ℤ)) * α ∧
      (1 - (2 : ℝ) ^ (-21 : ℤ)) * α < α₃ ∧ α₃ < (1 + (2 : ℝ) ^ (-22 : ℤ)) * α ∧
      2 ≤ p₁ ∧
      (1 / 2 : ℝ) ^ p₁ <
        (1 / (((bohr (Γ.image halfG) ρ₄).card : ℝ) * ((bohr (Γ.image halfG) ρ₃).card : ℝ))) *
          ∑ r₁ ∈ bohr (Γ.image halfG) ρ₄, ∑ r₂ ∈ bohr (Γ.image halfG) ρ₃,
            (convB B₂ f₂ f₂ (r₁ + r₂)) ^ p₁) := by
  classical
  set B₀ := bohr Γ ρ
  set B₂ := bohr Γ ρ₂
  set B₃ := bohr Γ ρ₃
  set B₄ := bohr Γ ρ₄
  set d : ℝ := (Γ.card : ℝ)
  set D : ℝ := max (1 : ℝ) d
  set α : ℝ := ((A ∩ B₀).card : ℝ) / (B₀.card : ℝ)
  obtain ⟨hD_ge1, hd_le_D, hD_pos⟩ := max_one_card_bounds Γ
  obtain ⟨hB₀_ne, hB₀_pos⟩ := bohr_nonempty_and_card_pos Γ hreg.left.le
  obtain ⟨hB₂_ne, hB₂_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₂.left.le (B := B₂)
  obtain ⟨hB₃_ne, hB₃_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₃.left.le
  obtain ⟨hB₄_ne, hB₄_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₄.left.le
  have hα_le1 : α ≤ 1 := subset_density_le_one inter_subset_right hB₀_ne
  -- Check early density increment cases.
  by_cases hinc2 : ∃ x₀ ∈ B₀, (1 + (2 : ℝ) ^ (-22 : ℤ)) * α ≤
      ((A ∩ B₂.image (· + x₀)).card : ℝ) / (B₂.card : ℝ)
  · exact Or.inl hinc2
  by_cases hinc3 : ∃ x₀ ∈ B₀, (1 + (2 : ℝ) ^ (-22 : ℤ)) * α ≤
      ((A ∩ B₃.image (· + x₀)).card : ℝ) / (B₃.card : ℝ)
  · exact Or.inr (Or.inl hinc3)
  right; right
  push Not at hinc2 hinc3
  -- Step 1: Three-scale alignment.
  set η₂ : ℝ := (2 : ℝ) ^ (-25 : ℤ) * α / (200 * D)
  set η₃ : ℝ := (2 : ℝ) ^ (-7 : ℤ) * α / (200 * D)
  set η₄ : ℝ := (2 : ℝ) ^ (-7 : ℤ) * α ^ 2 / (200 * D)
  have hη₂_le : η₂ ≤ 1 / (100 * D) := by
    dsimp only [η₂]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 : ℝ) ^ (-25 : ℤ) * α ≤ 1 := by norm_num; linarith
    nlinarith
  have hB₂_sub : B₂ ⊆ bohr Γ (η₂ * ρ) := bohr_mono Γ hρ₂_hi
  have hρ₃_le_ρ₂ : ρ₃ ≤ ρ₂ := by
    have hη₃_le1 : η₃ ≤ 1 := by
      dsimp only [η₃]
      rw [div_le_one (by positivity)]
      have : (2 : ℝ) ^ (-7 : ℤ) * α ≤ 1 := by norm_num; linarith
      nlinarith
    exact hρ₃_hi.trans (by nlinarith [hreg₂.left])
  have hB₃_sub : B₃ ⊆ bohr Γ (η₂ * ρ) := (bohr_mono Γ hρ₃_le_ρ₂).trans hB₂_sub
  have havg2 : α - 200 * d * η₂ ≤
      (1 / (B₀.card : ℝ)) * ∑ x₀ ∈ B₀, ((A ∩ B₂.image (· + x₀)).card : ℝ) / (B₂.card : ℝ) :=
    avg_inter_shift_bohr (A := A) hreg (by positivity : 0 ≤ η₂) hη₂_le hB₂_ne hB₂_sub
  have havg3 : α - 200 * d * η₂ ≤
      (1 / (B₀.card : ℝ)) * ∑ x₀ ∈ B₀, ((A ∩ B₃.image (· + x₀)).card : ℝ) / (B₃.card : ℝ) :=
    avg_inter_shift_bohr (A := A) hreg (by positivity : 0 ≤ η₂) hη₂_le hB₃_ne hB₃_sub
  have h200dη₂ : 200 * d * η₂ ≤ (2 : ℝ) ^ (-25 : ℤ) * α :=
    mul_200_card_div_le hd_le_D hD_pos (by positivity)
  let score : Vec n M → ℝ := fun x₀ =>
    ((A ∩ B₂.image (· + x₀)).card : ℝ) / (B₂.card : ℝ) +
      ((A ∩ B₃.image (· + x₀)).card : ℝ) / (B₃.card : ℝ)
  have havg_sum : (2 - (2 : ℝ) ^ (-24 : ℤ)) * α ≤ (1 / (B₀.card : ℝ)) * ∑ x₀ ∈ B₀, score x₀ := by
    have hadd : (1 / (B₀.card : ℝ)) * ∑ x₀ ∈ B₀, score x₀ =
        (1 / (B₀.card : ℝ)) * ∑ x₀ ∈ B₀, ((A ∩ B₂.image (· + x₀)).card : ℝ) / (B₂.card : ℝ) +
        (1 / (B₀.card : ℝ)) * ∑ x₀ ∈ B₀, ((A ∩ B₃.image (· + x₀)).card : ℝ) / (B₃.card : ℝ) := by
      dsimp only [score]; rw [sum_add_distrib, mul_add]
    have h2 : α - (2 : ℝ) ^ (-25 : ℤ) * α ≤
        (1 / (B₀.card : ℝ)) * ∑ x₀ ∈ B₀, ((A ∩ B₂.image (· + x₀)).card : ℝ) / (B₂.card : ℝ) :=
      (sub_le_sub_left h200dη₂ α).trans havg2
    have h3 : α - (2 : ℝ) ^ (-25 : ℤ) * α ≤
        (1 / (B₀.card : ℝ)) * ∑ x₀ ∈ B₀, ((A ∩ B₃.image (· + x₀)).card : ℝ) / (B₃.card : ℝ) :=
      (sub_le_sub_left h200dη₂ α).trans havg3
    rw [hadd]
    have hsum := add_le_add h2 h3
    have hlhs : (2 - (2 : ℝ) ^ (-24 : ℤ)) * α =
        (α - (2 : ℝ) ^ (-25 : ℤ) * α) + (α - (2 : ℝ) ^ (-25 : ℤ) * α) := by
      have h24 : (2 : ℝ) ^ (-24 : ℤ) = 2 * (2 : ℝ) ^ (-25 : ℤ) := by norm_num
      rw [h24]; ring
    rwa [← hlhs] at hsum
  obtain ⟨x₀, hx₀B₀, hx₀_ge⟩ := exists_le_of_sum_le hB₀_ne
    (f := fun _ => (2 - (2 : ℝ) ^ (-24 : ℤ)) * α) (g := score) (by
      rw [sum_const, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left havg_sum hB₀_pos.le
      have hrhs : (B₀.card : ℝ) * ((1 / (B₀.card : ℝ)) * ∑ x₀ ∈ B₀, score x₀) =
          ∑ x₀ ∈ B₀, score x₀ := by
        rw [← mul_assoc, mul_one_div_cancel hB₀_pos.ne', one_mul]
      rwa [hrhs] at hmul)
  refine ⟨x₀, ?_⟩
  dsimp only
  set A' := A.image (· - x₀)
  set A₂ := A' ∩ B₂
  set A₃ := A' ∩ B₃
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set α₃ := (A₃.card : ℝ) / (B₃.card : ℝ)
  have hα₂_eq : α₂ = ((A ∩ B₂.image (· + x₀)).card : ℝ) / (B₂.card : ℝ) := by
    dsimp only [α₂, A₂, A']; rw [card_inter_image_add_eq]
  have hα₃_eq : α₃ = ((A ∩ B₃.image (· + x₀)).card : ℝ) / (B₃.card : ℝ) := by
    dsimp only [α₃, A₃, A']; rw [card_inter_image_add_eq]
  have hα₂_hi : α₂ < (1 + (2 : ℝ) ^ (-22 : ℤ)) * α := by rw [hα₂_eq]; exact hinc2 x₀ hx₀B₀
  have hα₃_hi : α₃ < (1 + (2 : ℝ) ^ (-22 : ℤ)) * α := by rw [hα₃_eq]; exact hinc3 x₀ hx₀B₀
  have hx₀_ge' : (2 - (2 : ℝ) ^ (-24 : ℤ)) * α ≤ α₂ + α₃ := by
    dsimp only [score] at hx₀_ge
    rwa [← hα₂_eq, ← hα₃_eq] at hx₀_ge
  have hconst_mul : ((2 : ℝ) ^ (-24 : ℤ) + (2 : ℝ) ^ (-22 : ℤ)) * α < (2 : ℝ) ^ (-21 : ℤ) * α := by
    exact mul_lt_mul_of_pos_right (by norm_num) hα_pos
  have hα₂_lo : (1 - (2 : ℝ) ^ (-21 : ℤ)) * α < α₂ := by linarith
  have hα₃_lo : (1 - (2 : ℝ) ^ (-21 : ℤ)) * α < α₃ := by linarith
  have hα₂_gt78 : (7 / 8 : ℝ) * α < α₂ := seven_eighths_lt_of_one_sub_pow21 hα_pos hα₂_lo
  have hα₃_gt78 : (7 / 8 : ℝ) * α < α₃ := seven_eighths_lt_of_one_sub_pow21 hα_pos hα₃_lo
  have hshift := lemma_2_2_shift_holder hodd hreg₂ hreg₃ hreg₄ hα_pos hα_le1 hρ₃_hi hρ₄_hi hHB
    (threeAPFree_image_sub hfree x₀) hα₂_gt78 hα₃_gt78
  exact ⟨hα₂_lo, hα₂_hi, hα₃_lo, hα₃_hi, hshift.left, hshift.right⟩

/-! ### Section 4: Lemma 2.3 — Exact Local Spectral Positivity & Repaired Binomial Unbalancing -/

/-- Lemma 2.3(1a): exact local spectral positivity of `(g ∘_{B₂} g) ^ q` for EVERY `q : ℕ`
(odd or even). -/
lemma corrB_pow_avg_eq_sum_sq {n M : ℕ} [NeZero M] {B₂ R : Finset (Vec n M)}
    (hB₂ : B₂.Nonempty) (hR : R.Nonempty) (g : Vec n M → ℝ) (q : ℕ) :
    (1 / ((R.card : ℝ) ^ 2)) * ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ g g (r - r')) ^ q =
      (1 / ((B₂.card : ℝ) ^ q)) *
        ∑ y : Fin q → Vec n M, ((1 / (R.card : ℝ)) * ∑ r ∈ R, ∏ j : Fin q, g (y j + r)) ^ 2 := by
  have hB₂_pos : (0 : ℝ) < (B₂.card : ℝ) := Nat.cast_pos.mpr hB₂.card_pos
  have hR_pos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr hR.card_pos
  have hexp : ∀ r r' : Vec n M,
      (corrB B₂ g g (r - r')) ^ q =
        (1 / ((B₂.card : ℝ) ^ q)) *
          ∑ y : Fin q → Vec n M, (∏ j : Fin q, g (y j + r)) * (∏ j : Fin q, g (y j + r')) := by
    intro r r'
    dsimp only [corrB, corrG]
    rw [mul_pow, one_div_pow]
    congr 1
    rw [Fintype.sum_pow]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.subRight r') _ _ fun u => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    change g (u j + (r - r')) * g (u j) = g ((u j - r') + r) * g ((u j - r') + r')
    have h1 : u j + (r - r') = (u j - r') + r := by abel
    have h2 : (u j - r') + r' = u j := sub_add_cancel _ _
    rw [h1, h2]
  calc
    (1 / ((R.card : ℝ) ^ 2)) * ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ g g (r - r')) ^ q
      = (1 / ((R.card : ℝ) ^ 2)) *
          ∑ r ∈ R, ∑ r' ∈ R, (1 / ((B₂.card : ℝ) ^ q)) *
            ∑ y : Fin q → Vec n M, (∏ j : Fin q, g (y j + r)) * (∏ j : Fin q, g (y j + r')) := by
          congr 1; refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => hexp r r'
    _ = (1 / ((B₂.card : ℝ) ^ q)) *
          ∑ y : Fin q → Vec n M,
            (1 / ((R.card : ℝ) ^ 2)) *
              ∑ r ∈ R, ∑ r' ∈ R, (∏ j : Fin q, g (y j + r)) * (∏ j : Fin q, g (y j + r')) := by
          have hpull :
              ∑ r ∈ R, ∑ r' ∈ R, (1 / ((B₂.card : ℝ) ^ q)) *
                  ∑ y : Fin q → Vec n M,
                    (∏ j : Fin q, g (y j + r)) * (∏ j : Fin q, g (y j + r')) =
                (1 / ((B₂.card : ℝ) ^ q)) *
                  ∑ r ∈ R, ∑ r' ∈ R, ∑ y : Fin q → Vec n M,
                    (∏ j : Fin q, g (y j + r)) * (∏ j : Fin q, g (y j + r')) := by
            simp_rw [← mul_sum]
          rw [hpull, ← mul_assoc, mul_comm (1 / ((R.card : ℝ) ^ 2)), mul_assoc]
          congr 1
          rw [← mul_sum]
          congr 1
          calc
            ∑ r ∈ R, ∑ r' ∈ R, ∑ y : Fin q → Vec n M,
                (∏ j : Fin q, g (y j + r)) * (∏ j : Fin q, g (y j + r'))
              = ∑ r ∈ R, ∑ y : Fin q → Vec n M, ∑ r' ∈ R,
                  (∏ j : Fin q, g (y j + r)) * (∏ j : Fin q, g (y j + r')) :=
                sum_congr rfl fun _ _ => sum_comm
            _ = ∑ y : Fin q → Vec n M, ∑ r ∈ R, ∑ r' ∈ R,
                  (∏ j : Fin q, g (y j + r)) * (∏ j : Fin q, g (y j + r')) :=
                sum_comm
    _ = (1 / ((B₂.card : ℝ) ^ q)) *
          ∑ y : Fin q → Vec n M, ((1 / (R.card : ℝ)) * ∑ r ∈ R, ∏ j : Fin q, g (y j + r)) ^ 2 := by
          congr 1
          refine sum_congr rfl fun y _ => ?_
          have hfact :
              ∑ r ∈ R, ∑ r' ∈ R, (∏ j : Fin q, g (y j + r)) * (∏ j : Fin q, g (y j + r')) =
                (∑ r ∈ R, ∏ j : Fin q, g (y j + r)) ^ 2 := by
            rw [sq, sum_mul]
            refine sum_congr rfl fun r _ => by rw [mul_sum]
          rw [hfact]
          ring

lemma corrB_pow_avg_nonneg {n M : ℕ} [NeZero M] {B₂ R : Finset (Vec n M)}
    (hB₂ : B₂.Nonempty) (hR : R.Nonempty) (g : Vec n M → ℝ) (q : ℕ) :
    0 ≤ (1 / ((R.card : ℝ) ^ 2)) * ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ g g (r - r')) ^ q := by
  rw [corrB_pow_avg_eq_sum_sq hB₂ hR g q]
  refine mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

/-- Lemma 2.3(1b): Cauchy–Schwarz lifting from convolution on `R₁ × R₂` to correlation on
`R₁ × R₁` and `R₂ × R₂` with zero boundary error. -/
lemma convB_pow_avg_sq_le {n M : ℕ} [NeZero M] {B₂ R₁ R₂ : Finset (Vec n M)}
    (hB₂ : B₂.Nonempty) (hR₁ : R₁.Nonempty) (hR₂ : R₂.Nonempty) (g : Vec n M → ℝ) (q : ℕ) :
    ((1 / ((R₁.card : ℝ) * (R₂.card : ℝ))) *
        ∑ r₁ ∈ R₁, ∑ r₂ ∈ R₂, (convB B₂ g g (r₁ + r₂)) ^ q) ^ 2 ≤
      ((1 / ((R₁.card : ℝ) ^ 2)) * ∑ r ∈ R₁, ∑ r' ∈ R₁, (corrB B₂ g g (r - r')) ^ q) *
        ((1 / ((R₂.card : ℝ) ^ 2)) * ∑ r ∈ R₂, ∑ r' ∈ R₂, (corrB B₂ g g (r - r')) ^ q) := by
  have hexp : ∀ r₁ r₂ : Vec n M,
      (convB B₂ g g (r₁ + r₂)) ^ q =
        (1 / ((B₂.card : ℝ) ^ q)) *
          ∑ y : Fin q → Vec n M, (∏ j : Fin q, g (y j + r₁)) * (∏ j : Fin q, g (-y j + r₂)) := by
    intro r₁ r₂
    dsimp only [convB, convG]
    rw [mul_pow, one_div_pow]
    congr 1
    rw [Fintype.sum_pow]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.subRight r₁) _ _ fun u => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    change g (u j) * g (r₁ + r₂ - u j) = g ((u j - r₁) + r₁) * g (-(u j - r₁) + r₂)
    have h1 : (u j - r₁) + r₁ = u j := sub_add_cancel _ _
    have h2 : -(u j - r₁) + r₂ = r₁ + r₂ - u j := by abel
    rw [h1, h2]
  let A_fn : (Fin q → Vec n M) → ℝ :=
    fun y => (1 / (R₁.card : ℝ)) * ∑ r₁ ∈ R₁, ∏ j : Fin q, g (y j + r₁)
  let B_fn : (Fin q → Vec n M) → ℝ :=
    fun y => (1 / (R₂.card : ℝ)) * ∑ r₂ ∈ R₂, ∏ j : Fin q, g (-y j + r₂)
  have hlhs :
      (1 / ((R₁.card : ℝ) * (R₂.card : ℝ))) *
          ∑ r₁ ∈ R₁, ∑ r₂ ∈ R₂, (convB B₂ g g (r₁ + r₂)) ^ q =
        (1 / ((B₂.card : ℝ) ^ q)) * ∑ y : Fin q → Vec n M, A_fn y * B_fn y := by
    calc
      (1 / ((R₁.card : ℝ) * (R₂.card : ℝ))) *
          ∑ r₁ ∈ R₁, ∑ r₂ ∈ R₂, (convB B₂ g g (r₁ + r₂)) ^ q
        = (1 / ((R₁.card : ℝ) * (R₂.card : ℝ))) *
            ∑ r₁ ∈ R₁, ∑ r₂ ∈ R₂, (1 / ((B₂.card : ℝ) ^ q)) *
              ∑ y : Fin q → Vec n M,
                (∏ j : Fin q, g (y j + r₁)) * (∏ j : Fin q, g (-y j + r₂)) := by
            congr 1; refine sum_congr rfl fun r₁ _ => sum_congr rfl fun r₂ _ => hexp r₁ r₂
      _ = (1 / ((B₂.card : ℝ) ^ q)) *
            ∑ y : Fin q → Vec n M, (1 / ((R₁.card : ℝ) * (R₂.card : ℝ))) *
              ∑ r₁ ∈ R₁, ∑ r₂ ∈ R₂,
                (∏ j : Fin q, g (y j + r₁)) * (∏ j : Fin q, g (-y j + r₂)) := by
            have hpull :
                ∑ r₁ ∈ R₁, ∑ r₂ ∈ R₂, (1 / ((B₂.card : ℝ) ^ q)) *
                    ∑ y : Fin q → Vec n M,
                      (∏ j : Fin q, g (y j + r₁)) * (∏ j : Fin q, g (-y j + r₂)) =
                  (1 / ((B₂.card : ℝ) ^ q)) *
                    ∑ r₁ ∈ R₁, ∑ r₂ ∈ R₂, ∑ y : Fin q → Vec n M,
                      (∏ j : Fin q, g (y j + r₁)) * (∏ j : Fin q, g (-y j + r₂)) := by
              simp_rw [← mul_sum]
            rw [hpull, ← mul_assoc, mul_comm (1 / ((R₁.card : ℝ) * (R₂.card : ℝ))), mul_assoc]
            congr 1
            rw [← mul_sum]
            congr 1
            calc
              ∑ r₁ ∈ R₁, ∑ r₂ ∈ R₂, ∑ y : Fin q → Vec n M,
                  (∏ j : Fin q, g (y j + r₁)) * (∏ j : Fin q, g (-y j + r₂))
                = ∑ r₁ ∈ R₁, ∑ y : Fin q → Vec n M, ∑ r₂ ∈ R₂,
                    (∏ j : Fin q, g (y j + r₁)) * (∏ j : Fin q, g (-y j + r₂)) :=
                  sum_congr rfl fun _ _ => sum_comm
              _ = ∑ y : Fin q → Vec n M, ∑ r₁ ∈ R₁, ∑ r₂ ∈ R₂,
                    (∏ j : Fin q, g (y j + r₁)) * (∏ j : Fin q, g (-y j + r₂)) :=
                  sum_comm
      _ = (1 / ((B₂.card : ℝ) ^ q)) * ∑ y : Fin q → Vec n M, A_fn y * B_fn y := by
            congr 1
            refine sum_congr rfl fun y _ => ?_
            have hfact :
                ∑ r₁ ∈ R₁, ∑ r₂ ∈ R₂,
                    (∏ j : Fin q, g (y j + r₁)) * (∏ j : Fin q, g (-y j + r₂)) =
                  (∑ r₁ ∈ R₁, ∏ j : Fin q, g (y j + r₁)) *
                    (∑ r₂ ∈ R₂, ∏ j : Fin q, g (-y j + r₂)) := by
              rw [sum_mul]
              refine sum_congr rfl fun r₁ _ => by rw [mul_sum]
            rw [hfact]
            dsimp only [A_fn, B_fn]
            ring
  have hcs : (∑ y : Fin q → Vec n M, A_fn y * B_fn y) ^ 2 ≤
      (∑ y : Fin q → Vec n M, (A_fn y) ^ 2) * (∑ y : Fin q → Vec n M, (B_fn y) ^ 2) :=
    sum_mul_sq_le_sq_mul_sq univ A_fn B_fn
  have hB_neg : ∑ y : Fin q → Vec n M, (B_fn y) ^ 2 =
      ∑ y : Fin q → Vec n M, ((1 / (R₂.card : ℝ)) * ∑ r₂ ∈ R₂, ∏ j : Fin q, g (y j + r₂)) ^ 2 := by
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.neg (Vec n M)) _ _ fun y => ?_
    dsimp only [B_fn]
    congr 2
  rw [hlhs, corrB_pow_avg_eq_sum_sq hB₂ hR₁ g q, corrB_pow_avg_eq_sum_sq hB₂ hR₂ g q, ← hB_neg]
  have hfac :
      ((1 / ((B₂.card : ℝ) ^ q)) * ∑ y : Fin q → Vec n M, A_fn y * B_fn y) ^ 2 =
        (1 / ((B₂.card : ℝ) ^ q)) ^ 2 * (∑ y : Fin q → Vec n M, A_fn y * B_fn y) ^ 2 :=
    mul_pow _ _ _
  have hrhs_fac :
      ((1 / ((B₂.card : ℝ) ^ q)) * ∑ y : Fin q → Vec n M, (A_fn y) ^ 2) *
          ((1 / ((B₂.card : ℝ) ^ q)) * ∑ y : Fin q → Vec n M, (B_fn y) ^ 2) =
        (1 / ((B₂.card : ℝ) ^ q)) ^ 2 *
          ((∑ y : Fin q → Vec n M, (A_fn y) ^ 2) * (∑ y : Fin q → Vec n M, (B_fn y) ^ 2)) := by
    ring
  rw [hfac, hrhs_fac]
  exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)

/-- Helper for Lemma 2.3(2): pointwise positivity shift
`0 < 9 / 8 + (f₂ ∘ f₂)(z) ≤ (a₂ ∘ a₂)(z) + 1 / 4` on `z ∈ bohr Γ (η * ρ₂)`. -/
lemma repaired_shift_pt {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ₂ α η : ℝ}
    (hreg₂ : IsRegularBohr Γ ρ₂) (hα_pos : 0 < α)
    (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / (100 * max (1 : ℝ) (Γ.card : ℝ)))
    (h200dη : 200 * (Γ.card : ℝ) * η ≤ (1 / 32 : ℝ) * α)
    (hα_le1 : α ≤ 1)
    {A₂ : Finset (Vec n M)} (hA₂_sub : A₂ ⊆ bohr Γ ρ₂)
    (hα₂_gt78 : (7 / 8 : ℝ) * α < (A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))
    {z : Vec n M} (hz : z ∈ bohr Γ (η * ρ₂)) :
    let B₂ := bohr Γ ρ₂
    let α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
    let a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
    let f₂ : Vec n M → ℝ := fun x => a₂ x - indSet B₂ x
    0 < (9 / 8 : ℝ) + corrB B₂ f₂ f₂ z ∧
    (9 / 8 : ℝ) + corrB B₂ f₂ f₂ z ≤ corrB B₂ a₂ a₂ z + 1 / 4 := by
  dsimp only
  set B₂ := bohr Γ ρ₂
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
  set b₂ : Vec n M → ℝ := indSet B₂
  set f₂ : Vec n M → ℝ := fun x => a₂ x - b₂ x
  obtain ⟨hB₂_ne, hB₂_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₂.left.le (B := B₂)
  have hα₂_pos : 0 < α₂ := lt_trans (by positivity) hα₂_gt78
  obtain ⟨hf₂_supp, hf₂_zero, hf₂_bdd⟩ :=
    balanced_ind_props hA₂_sub hB₂_ne (α₂ := α₂) hα₂_pos
  have hbb_ge : (31 / 32 : ℝ) ≤ corrB B₂ b₂ b₂ z := by
    have h1 := corrB_ind_ge hreg₂ hη0 hη_le hz
    linarith
  have hbb_le1 : corrB B₂ b₂ b₂ z ≤ 1 := by
    dsimp only [corrB, corrG, b₂]
    rw [one_div_mul_eq_div, div_le_one hB₂_pos]
    calc
      ∑ y : Vec n M, indSet B₂ (y + z) * indSet B₂ y
        ≤ ∑ y : Vec n M, indSet B₂ y := by
            refine sum_le_sum fun y _ => ?_
            calc
              indSet B₂ (y + z) * indSet B₂ y ≤ 1 * indSet B₂ y :=
                mul_le_mul_of_nonneg_right (indSet_le_one _ _) (indSet_nonneg _ _)
              _ = indSet B₂ y := one_mul _
      _ = (B₂.card : ℝ) := sum_indSet B₂
  have hcross := abs_corrB_bal_ind_le hreg₂ hη0 hη_le hz
    hf₂_supp hf₂_zero (by positivity : 0 ≤ α₂⁻¹) hf₂_bdd
  have hdiv_lt : α₂⁻¹ * ((1 / 32 : ℝ) * α) < 1 / 28 := by
    rw [← div_eq_inv_mul, div_lt_iff₀ hα₂_pos]
    linarith
  have hcross1 : |corrB B₂ f₂ b₂ z| < 1 / 28 :=
    lt_of_le_of_lt (hcross.left.trans (mul_le_mul_of_nonneg_left h200dη (by positivity))) hdiv_lt
  have hcross2 : |corrB B₂ b₂ f₂ z| < 1 / 28 :=
    lt_of_le_of_lt (hcross.right.trans (mul_le_mul_of_nonneg_left h200dη (by positivity))) hdiv_lt
  have haa_nn : 0 ≤ corrB B₂ a₂ a₂ z := by
    dsimp only [corrB, corrG, a₂]
    refine mul_nonneg (by positivity) (sum_nonneg fun y _ => ?_)
    exact mul_nonneg (mul_nonneg (by positivity) (indSet_nonneg _ _))
      (mul_nonneg (by positivity) (indSet_nonneg _ _))
  have hexp : corrB B₂ a₂ a₂ z =
      corrB B₂ b₂ b₂ z + corrB B₂ f₂ b₂ z + corrB B₂ b₂ f₂ z + corrB B₂ f₂ f₂ z := by
    dsimp only [corrB, corrG]
    rw [← mul_add, ← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    have ha : ∀ u, a₂ u = b₂ u + f₂ u := fun u => (add_sub_cancel (b₂ u) (a₂ u)).symm
    rw [ha (y + z), ha y]; ring
  have hc1 := abs_lt.mp hcross1
  have hc2 := abs_lt.mp hcross2
  constructor <;> linarith

/-- Lemma 2.3(2) (Repaired `+ 1 / 4` & `9 / 8` positivity shift): lifts
`𝔼[(f₂ * f₂) ^ p₁] > 2^{-p₁}` to `𝔼[(a₂ ∘ a₂) ^ p₂] > (17 / 16) ^ p₂` at `p₂ = 8 * p₁`. -/
lemma lemma_2_3_repaired_unbalancing {n M : ℕ} [NeZero M] (hodd : Odd M)
    {Γ : Finset (Vec n M)} {ρ₂ ρ₃ ρ₄ α : ℝ}
    (hreg₂ : IsRegularBohr Γ ρ₂) (hreg₃ : IsRegularBohr Γ ρ₃) (hreg₄ : IsRegularBohr Γ ρ₄)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hρ₃_hi : ρ₃ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₂)
    (hρ₄_le_ρ₃ : ρ₄ ≤ ρ₃)
    {A₂ : Finset (Vec n M)} (hA₂_sub : A₂ ⊆ bohr Γ ρ₂)
    (hα₂_gt78 : (7 / 8 : ℝ) * α < (A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))
    {p₁ : ℕ} (hp₁ : 2 ≤ p₁)
    (hconv : (1 / 2 : ℝ) ^ p₁ <
      (1 / (((bohr (Γ.image halfG) ρ₄).card : ℝ) * ((bohr (Γ.image halfG) ρ₃).card : ℝ))) *
        ∑ r₁ ∈ bohr (Γ.image halfG) ρ₄, ∑ r₂ ∈ bohr (Γ.image halfG) ρ₃,
          (convB (bohr Γ ρ₂)
            (fun x => ((A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))⁻¹ * indSet A₂ x -
              indSet (bohr Γ ρ₂) x)
            (fun x => ((A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))⁻¹ * indSet A₂ x -
              indSet (bohr Γ ρ₂) x) (r₁ + r₂)) ^ p₁) :
    ∃ ρ_R : ℝ, (ρ_R = ρ₄ ∨ ρ_R = ρ₃) ∧
      ((17 / 16 : ℝ) ^ (8 * p₁)) <
        (1 / (((bohr (Γ.image halfG) ρ_R).card : ℝ) ^ 2)) *
          ∑ r ∈ bohr (Γ.image halfG) ρ_R, ∑ r' ∈ bohr (Γ.image halfG) ρ_R,
            (corrB (bohr Γ ρ₂)
              (fun x => ((A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))⁻¹ * indSet A₂ x)
              (fun x => ((A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))⁻¹ * indSet A₂ x)
              (r - r')) ^ (8 * p₁) := by
  classical
  set B₂ := bohr Γ ρ₂
  set Γ_R := Γ.image halfG
  set R₁ := bohr Γ_R ρ₄
  set R₂ := bohr Γ_R ρ₃
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
  set b₂ : Vec n M → ℝ := indSet B₂
  set f₂ : Vec n M → ℝ := fun x => a₂ x - b₂ x
  obtain ⟨hB₂_ne, hB₂_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₂.left.le (B := B₂)
  have hR₁_ne : R₁.Nonempty := bohr_nonempty Γ_R hreg₄.left.le
  have hR₂_ne : R₂.Nonempty := bohr_nonempty Γ_R hreg₃.left.le
  have hα₂_pos : 0 < α₂ := lt_trans (by positivity) hα₂_gt78
  have hα₂_le1 : α₂ ≤ 1 := subset_density_le_one hA₂_sub hB₂_ne
  -- Pick `R ∈ {R₁, R₂}` with `𝔼_{r, r' ∈ R}[(f₂ ∘ f₂)(r - r') ^ p₁] > (1 / 2) ^ p₁`.
  have hcs := convB_pow_avg_sq_le hB₂_ne hR₁_ne hR₂_ne f₂ p₁
  have hsq_lt : ((1 / 2 : ℝ) ^ p₁) ^ 2 <
      ((1 / ((R₁.card : ℝ) ^ 2)) * ∑ r ∈ R₁, ∑ r' ∈ R₁, (corrB B₂ f₂ f₂ (r - r')) ^ p₁) *
        ((1 / ((R₂.card : ℝ) ^ 2)) * ∑ r ∈ R₂, ∑ r' ∈ R₂, (corrB B₂ f₂ f₂ (r - r')) ^ p₁) := by
    have hlt := pow_lt_pow_left₀ hconv (by positivity) (by norm_num : 2 ≠ 0)
    exact lt_of_lt_of_le hlt hcs
  have hex_R : ∃ ρ_R : ℝ, (ρ_R = ρ₄ ∨ ρ_R = ρ₃) ∧
      (1 / 2 : ℝ) ^ p₁ <
        (1 / (((bohr Γ_R ρ_R).card : ℝ) ^ 2)) *
          ∑ r ∈ bohr Γ_R ρ_R, ∑ r' ∈ bohr Γ_R ρ_R, (corrB B₂ f₂ f₂ (r - r')) ^ p₁ := by
    by_contra hno
    push Not at hno
    have h1 : (1 / ((R₁.card : ℝ) ^ 2)) *
        ∑ r ∈ R₁, ∑ r' ∈ R₁, (corrB B₂ f₂ f₂ (r - r')) ^ p₁ ≤ (1 / 2 : ℝ) ^ p₁ :=
      hno ρ₄ (Or.inl rfl)
    have h2 : (1 / ((R₂.card : ℝ) ^ 2)) *
        ∑ r ∈ R₂, ∑ r' ∈ R₂, (corrB B₂ f₂ f₂ (r - r')) ^ p₁ ≤ (1 / 2 : ℝ) ^ p₁ :=
      hno ρ₃ (Or.inr rfl)
    have hnn2 := corrB_pow_avg_nonneg hB₂_ne hR₂_ne f₂ p₁
    have hmul :
        ((1 / ((R₁.card : ℝ) ^ 2)) * ∑ r ∈ R₁, ∑ r' ∈ R₁, (corrB B₂ f₂ f₂ (r - r')) ^ p₁) *
          ((1 / ((R₂.card : ℝ) ^ 2)) * ∑ r ∈ R₂, ∑ r' ∈ R₂, (corrB B₂ f₂ f₂ (r - r')) ^ p₁) ≤
        ((1 / 2 : ℝ) ^ p₁) ^ 2 := by
      rw [sq ((1 / 2 : ℝ) ^ p₁)]
      exact mul_le_mul h1 h2 hnn2 (by positivity)
    linarith
  obtain ⟨ρ_R, hρR_mem, hcorr_gt⟩ := hex_R
  refine ⟨ρ_R, hρR_mem, ?_⟩
  set R := bohr Γ_R ρ_R
  have hρR_pos : 0 < ρ_R := hρR_mem.elim (fun h => h ▸ hreg₄.left) (fun h => h ▸ hreg₃.left)
  have hρR_le : ρ_R ≤ ρ₃ := hρR_mem.elim (fun h => h ▸ hρ₄_le_ρ₃) (fun h => h ▸ le_rfl)
  have hR_ne : R.Nonempty := bohr_nonempty Γ_R hρR_pos.le
  have hR_pos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr hR_ne.card_pos
  -- Every `r, r' ∈ R` has `r - r' ∈ bohr Γ (4 * ρ₃)`.
  have hdiff_mem : ∀ r ∈ R, ∀ r' ∈ R,
      r - r' ∈ bohr Γ ((4 * ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * max (1 : ℝ) (Γ.card : ℝ)))) * ρ₂) := by
    intro r hr r' hr'
    have hpull : ∀ u ∈ R, u ∈ bohr Γ (2 * ρ₃) := fun u hu =>
      bohr_mono Γ (by linarith) (bohr_image_halfG_subset hodd Γ ρ_R hu)
    have hsub := sub_mem_bohr (hpull r hr) (hpull r' hr')
    refine bohr_mono Γ ?_ hsub
    linarith [hρ₃_hi]
  set d : ℝ := (Γ.card : ℝ)
  set D : ℝ := max (1 : ℝ) d
  set η : ℝ := 4 * ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * D))
  have hD_ge1 : 1 ≤ D := le_max_left 1 d
  have hd_le_D : d ≤ D := le_max_right 1 d
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
  have hη_le : η ≤ 1 / (100 * D) := by
    dsimp only [η]
    have h4 : 4 * ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * D)) = (1 / 32 : ℝ) * α / (200 * D) := by
      norm_num; ring
    rw [h4, div_le_div_iff₀ (by positivity) (by positivity)]
    have hα32 : (1 / 32 : ℝ) * α * 100 ≤ 200 := by linarith
    calc
      (1 / 32 : ℝ) * α * (100 * D) = ((1 / 32 : ℝ) * α * 100) * D := by ring
      _ ≤ 200 * D := mul_le_mul_of_nonneg_right hα32 hD_pos.le
      _ = 1 * (200 * D) := (one_mul _).symm
  have h200dη : 200 * d * η ≤ (1 / 32 : ℝ) * α := by
    dsimp only [η]
    have h1 : 200 * d * (4 * ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * D))) =
        (d / D) * ((1 / 32 : ℝ) * α) := by
      have h27 : (4 : ℝ) * (2 : ℝ) ^ (-7 : ℤ) = 1 / 32 := by norm_num
      calc
        200 * d * (4 * ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * D)))
          = (200 * d / (200 * D)) * ((4 * (2 : ℝ) ^ (-7 : ℤ)) * α) := by ring
        _ = (d / D) * ((1 / 32 : ℝ) * α) := by rw [h27, mul_div_mul_left _ _ (by norm_num)]
    rw [h1]
    have hdD : d / D ≤ 1 := (div_le_one hD_pos).mpr hd_le_D
    calc
      (d / D) * ((1 / 32 : ℝ) * α) ≤ 1 * ((1 / 32 : ℝ) * α) :=
        mul_le_mul_of_nonneg_right hdD (by positivity)
      _ = (1 / 32 : ℝ) * α := one_mul _
  -- Repaired positivity shift: `0 < 3 / 56 < 9 / 8 + (f₂ ∘ f₂)(z) < (a₂ ∘ a₂)(z) + 1 / 4`.
  have hshift_pt : ∀ r ∈ R, ∀ r' ∈ R,
      0 < (9 / 8 : ℝ) + corrB B₂ f₂ f₂ (r - r') ∧
      (9 / 8 : ℝ) + corrB B₂ f₂ f₂ (r - r') ≤ corrB B₂ a₂ a₂ (r - r') + 1 / 4 := fun r hr r' hr' =>
    repaired_shift_pt hreg₂ hα_pos (by positivity) hη_le h200dη hα_le1 hA₂_sub hα₂_gt78
      (hdiff_mem r hr r' hr')
  -- Raise to `p₂ := 8 * p₁`, apply binomial theorem + Lemma 2.3(1a), then Minkowski.
  set p₂ : ℕ := 8 * p₁
  have hbinom_gt :
      ((21 / 16 : ℝ) ^ p₂) <
        (1 / ((R.card : ℝ) ^ 2)) *
          ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ a₂ a₂ (r - r') + 1 / 4) ^ p₂ := by
    have hstep1 :
        (1 / ((R.card : ℝ) ^ 2)) *
            ∑ r ∈ R, ∑ r' ∈ R, ((9 / 8 : ℝ) + corrB B₂ f₂ f₂ (r - r')) ^ p₂ ≤
          (1 / ((R.card : ℝ) ^ 2)) *
            ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ a₂ a₂ (r - r') + 1 / 4) ^ p₂ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun r hr => sum_le_sum fun r' hr' => ?_)
        (by positivity)
      have hpt := hshift_pt r hr r' hr'
      exact pow_le_pow_left₀ hpt.left.le hpt.right p₂
    have hstep2 :
        (1 / ((R.card : ℝ) ^ 2)) *
            ∑ r ∈ R, ∑ r' ∈ R, ((9 / 8 : ℝ) + corrB B₂ f₂ f₂ (r - r')) ^ p₂ =
          ∑ q ∈ range (p₂ + 1),
            ((p₂.choose q : ℝ) * (9 / 8 : ℝ) ^ (p₂ - q)) *
              ((1 / ((R.card : ℝ) ^ 2)) *
                ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ f₂ f₂ (r - r')) ^ q) := by
      calc
        (1 / ((R.card : ℝ) ^ 2)) *
            ∑ r ∈ R, ∑ r' ∈ R, ((9 / 8 : ℝ) + corrB B₂ f₂ f₂ (r - r')) ^ p₂
          = (1 / ((R.card : ℝ) ^ 2)) *
              ∑ r ∈ R, ∑ r' ∈ R, ∑ q ∈ range (p₂ + 1),
                ((p₂.choose q : ℝ) * (9 / 8 : ℝ) ^ (p₂ - q)) *
                  (corrB B₂ f₂ f₂ (r - r')) ^ q := by
              congr 1
              refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_
              rw [add_comm, add_pow]
              refine sum_congr rfl fun q _ => by ring
        _ = (1 / ((R.card : ℝ) ^ 2)) *
              ∑ q ∈ range (p₂ + 1), ∑ r ∈ R, ∑ r' ∈ R,
                ((p₂.choose q : ℝ) * (9 / 8 : ℝ) ^ (p₂ - q)) *
                  (corrB B₂ f₂ f₂ (r - r')) ^ q := by
              congr 1
              calc
                ∑ r ∈ R, ∑ r' ∈ R, ∑ q ∈ range (p₂ + 1),
                    ((p₂.choose q : ℝ) * (9 / 8 : ℝ) ^ (p₂ - q)) *
                      (corrB B₂ f₂ f₂ (r - r')) ^ q
                  = ∑ r ∈ R, ∑ q ∈ range (p₂ + 1), ∑ r' ∈ R,
                      ((p₂.choose q : ℝ) * (9 / 8 : ℝ) ^ (p₂ - q)) *
                        (corrB B₂ f₂ f₂ (r - r')) ^ q :=
                    sum_congr rfl fun _ _ => sum_comm
                _ = ∑ q ∈ range (p₂ + 1), ∑ r ∈ R, ∑ r' ∈ R,
                      ((p₂.choose q : ℝ) * (9 / 8 : ℝ) ^ (p₂ - q)) *
                        (corrB B₂ f₂ f₂ (r - r')) ^ q :=
                    sum_comm
        _ = ∑ q ∈ range (p₂ + 1),
              ((p₂.choose q : ℝ) * (9 / 8 : ℝ) ^ (p₂ - q)) *
                ((1 / ((R.card : ℝ) ^ 2)) *
                  ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ f₂ f₂ (r - r')) ^ q) := by
              rw [mul_sum]
              refine sum_congr rfl fun q _ => ?_
              simp_rw [← mul_sum]
              ring
    have hstep3 :
        ((p₂.choose p₁ : ℝ) * (9 / 8 : ℝ) ^ (p₂ - p₁)) *
            ((1 / ((R.card : ℝ) ^ 2)) *
              ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ f₂ f₂ (r - r')) ^ p₁) ≤
          ∑ q ∈ range (p₂ + 1),
            ((p₂.choose q : ℝ) * (9 / 8 : ℝ) ^ (p₂ - q)) *
              ((1 / ((R.card : ℝ) ^ 2)) *
                ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ f₂ f₂ (r - r')) ^ q) := by
      have hp1_mem : p₁ ∈ range (p₂ + 1) := mem_range.mpr (by change p₁ < 8 * p₁ + 1; omega)
      refine single_le_sum (f := fun q =>
          ((p₂.choose q : ℝ) * (9 / 8 : ℝ) ^ (p₂ - q)) *
            ((1 / ((R.card : ℝ) ^ 2)) * ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ f₂ f₂ (r - r')) ^ q))
        (fun q _ => ?_) hp1_mem
      exact mul_nonneg (by positivity) (corrB_pow_avg_nonneg hB₂_ne hR_ne f₂ q)
    have hchoose : (8 : ℝ) ^ p₁ ≤ (p₂.choose p₁ : ℝ) := by
      exact_mod_cast eight_pow_le_choose_eight_mul p₁
    have hsub7 : p₂ - p₁ = 7 * p₁ := by omega
    have hstrict : ((21 / 16 : ℝ) ^ p₂) <
        ((p₂.choose p₁ : ℝ) * (9 / 8 : ℝ) ^ (p₂ - p₁)) *
          ((1 / ((R.card : ℝ) ^ 2)) *
            ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ f₂ f₂ (r - r')) ^ p₁) := by
      have hnum : (21 / 16 : ℝ) ^ 8 < 4 * (9 / 8 : ℝ) ^ 7 := by norm_num
      have hpow_lt : ((21 / 16 : ℝ) ^ 8) ^ p₁ < (4 * (9 / 8 : ℝ) ^ 7) ^ p₁ :=
        pow_lt_pow_left₀ hnum (by positivity) (by omega)
      have hlhs_p2 : ((21 / 16 : ℝ) ^ 8) ^ p₁ = (21 / 16 : ℝ) ^ p₂ := by
        rw [← pow_mul]
      have h4_eq : (4 * (9 / 8 : ℝ) ^ 7) ^ p₁ =
          ((8 : ℝ) ^ p₁ * (9 / 8 : ℝ) ^ (7 * p₁)) * (1 / 2 : ℝ) ^ p₁ := by
        rw [mul_pow, ← pow_mul]
        have h82 : (8 : ℝ) ^ p₁ * (1 / 2 : ℝ) ^ p₁ = (4 : ℝ) ^ p₁ := by
          rw [← mul_pow]; norm_num
        rw [← h82]
        ring
      rw [hlhs_p2] at hpow_lt
      rw [hsub7]
      have hmul1 : ((8 : ℝ) ^ p₁ * (9 / 8 : ℝ) ^ (7 * p₁)) * (1 / 2 : ℝ) ^ p₁ <
          ((8 : ℝ) ^ p₁ * (9 / 8 : ℝ) ^ (7 * p₁)) *
            ((1 / ((R.card : ℝ) ^ 2)) *
              ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ f₂ f₂ (r - r')) ^ p₁) :=
        mul_lt_mul_of_pos_left hcorr_gt (by positivity)
      have hmul2 :
          ((8 : ℝ) ^ p₁ * (9 / 8 : ℝ) ^ (7 * p₁)) *
              ((1 / ((R.card : ℝ) ^ 2)) *
                ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ f₂ f₂ (r - r')) ^ p₁) ≤
            ((p₂.choose p₁ : ℝ) * (9 / 8 : ℝ) ^ (7 * p₁)) *
              ((1 / ((R.card : ℝ) ^ 2)) *
                ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ f₂ f₂ (r - r')) ^ p₁) := by
        gcongr
        exact corrB_pow_avg_nonneg hB₂_ne hR_ne f₂ p₁
      exact (hpow_lt.trans_eq h4_eq).trans (hmul1.trans_le hmul2)
    exact (hstrict.trans_le hstep3).trans_le (hstep2 ▸ hstep1)
  -- Apply Minkowski on `R ×ˢ R` to subtract the `+ 1 / 4` shift and recover `(17 / 16) ^ p₂`.
  have hp₂_ge1 : (1 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ p₂)
  have hp₂_pos : (0 : ℝ) < (p₂ : ℝ) := lt_of_lt_of_le zero_lt_one hp₂_ge1
  have hmink := minkowski_avg (hR_ne.product hR_ne)
    (fun p : Vec n M × Vec n M => corrB B₂ a₂ a₂ (p.fst - p.snd))
    (fun _ => (1 / 4 : ℝ)) hp₂_ge1
  have hcard_RR : ((R ×ˢ R).card : ℝ) = (R.card : ℝ) ^ 2 := by
    rw [card_product, Nat.cast_mul, sq]
  have haa_nn_all : ∀ z : Vec n M, 0 ≤ corrB B₂ a₂ a₂ z := fun z => by
    dsimp only [corrB, corrG, a₂]
    refine mul_nonneg (by positivity) (sum_nonneg fun y _ => ?_)
    exact mul_nonneg (mul_nonneg (by positivity) (indSet_nonneg _ _))
      (mul_nonneg (by positivity) (indSet_nonneg _ _))
  have hconst_lp :
      ((1 / ((R ×ˢ R).card : ℝ)) * ∑ _p ∈ R ×ˢ R, |(1 / 4 : ℝ)| ^ (p₂ : ℝ)) ^ (1 / (p₂ : ℝ)) =
        1 / 4 := by
    have hRR_pos : (0 : ℝ) < ((R ×ˢ R).card : ℝ) := by rw [hcard_RR]; positivity
    rw [sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hRR_pos.ne', one_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
      mul_one_div_cancel hp₂_pos.ne', Real.rpow_one]
  rw [hconst_lp] at hmink
  have hlhs_gt : (21 / 16 : ℝ) <
      ((1 / ((R ×ˢ R).card : ℝ)) *
          ∑ p ∈ R ×ˢ R, |corrB B₂ a₂ a₂ (p.fst - p.snd) + 1 / 4| ^ (p₂ : ℝ)) ^ (1 / (p₂ : ℝ)) := by
    have hrew :
        (1 / ((R ×ˢ R).card : ℝ)) *
            ∑ p ∈ R ×ˢ R, |corrB B₂ a₂ a₂ (p.fst - p.snd) + 1 / 4| ^ (p₂ : ℝ) =
          (1 / ((R.card : ℝ) ^ 2)) *
            ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ a₂ a₂ (r - r') + 1 / 4) ^ p₂ := by
      rw [hcard_RR, sum_product]
      congr 1
      refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_
      rw [abs_of_nonneg (by linarith [haa_nn_all (r - r')]), Real.rpow_natCast]
    rw [hrew]
    have hrpow :=
      Real.rpow_lt_rpow (by positivity) hbinom_gt (by positivity : (0 : ℝ) < 1 / (p₂ : ℝ))
    rw [← Real.rpow_natCast (21 / 16 : ℝ) p₂, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 21 / 16),
      mul_one_div_cancel hp₂_pos.ne', Real.rpow_one] at hrpow
    exact hrpow
  have hnorm_gt : (17 / 16 : ℝ) <
      ((1 / ((R ×ˢ R).card : ℝ)) *
          ∑ p ∈ R ×ˢ R, |corrB B₂ a₂ a₂ (p.fst - p.snd)| ^ (p₂ : ℝ)) ^ (1 / (p₂ : ℝ)) := by
    linarith
  have hpow := pow_lt_pow_left₀ hnorm_gt (by norm_num : (0 : ℝ) ≤ 17 / 16) (by omega : p₂ ≠ 0)
  have hbase_nn : 0 ≤ (1 / ((R ×ˢ R).card : ℝ)) *
      ∑ p ∈ R ×ˢ R, |corrB B₂ a₂ a₂ (p.fst - p.snd)| ^ (p₂ : ℝ) := by
    refine mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  have hrhs_eq :
      (((1 / ((R ×ˢ R).card : ℝ)) *
          ∑ p ∈ R ×ˢ R, |corrB B₂ a₂ a₂ (p.fst - p.snd)| ^ (p₂ : ℝ)) ^ (1 / (p₂ : ℝ))) ^ p₂ =
        (1 / ((R.card : ℝ) ^ 2)) * ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ a₂ a₂ (r - r')) ^ p₂ := by
    rw [← Real.rpow_natCast _ p₂, ← Real.rpow_mul hbase_nn,
      one_div_mul_cancel hp₂_pos.ne', Real.rpow_one, hcard_RR, sum_product]
    congr 1
    refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_
    rw [abs_of_nonneg (haa_nn_all (r - r')), Real.rpow_natCast]
  rwa [hrhs_eq] at hpow

/-! ### Section 5: Lemma 2.4 — Local Dependent Random Choice / Sifting Inside `R` -/

lemma lemma_2_4_sifting {n M : ℕ} [NeZero M] (hodd : Odd M)
    {Γ : Finset (Vec n M)} {ρ₂ ρ₃ ρ_R α : ℝ}
    (hreg₂ : IsRegularBohr Γ ρ₂) (hρR_pos : 0 < ρ_R) (hρR_le : ρ_R ≤ ρ₃)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hρ₃_hi : ρ₃ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₂)
    {A₂ : Finset (Vec n M)} (hA₂_sub : A₂ ⊆ bohr Γ ρ₂)
    (hA₂_ne : A₂.Nonempty)
    {p₂ : ℕ} (hp₂ : 1 ≤ p₂)
    (hLp : ((17 / 16 : ℝ) ^ p₂) <
      (1 / (((bohr (Γ.image halfG) ρ_R).card : ℝ) ^ 2)) *
        ∑ r ∈ bohr (Γ.image halfG) ρ_R, ∑ r' ∈ bohr (Γ.image halfG) ρ_R,
          (corrB (bohr Γ ρ₂)
            (fun x => ((A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))⁻¹ * indSet A₂ x)
            (fun x => ((A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))⁻¹ * indSet A₂ x)
            (r - r')) ^ p₂) :
    let B₂ := bohr Γ ρ₂
    let R := bohr (Γ.image halfG) ρ_R
    let α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
    let a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
    let p₃ : ℕ := max p₂ 256
    let Mheavy : Finset (Vec n M) := by
      classical exact univ.filter fun z => (33 / 32 : ℝ) < corrB B₂ a₂ a₂ z
    ∃ S ⊆ R, S.Nonempty ∧
      (1 / 2 : ℝ) * (α₂ / 2) ^ p₃ ≤ (S.card : ℝ) / (R.card : ℝ) ∧
      (127 / 128 : ℝ) <
        (1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S, indSet Mheavy (s - s') := by
  classical
  dsimp only
  set B₂ := bohr Γ ρ₂
  set Γ_R := Γ.image halfG
  set R := bohr Γ_R ρ_R
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
  set p₃ : ℕ := max p₂ 256
  set Mheavy : Finset (Vec n M) := univ.filter fun z => (33 / 32 : ℝ) < corrB B₂ a₂ a₂ z
  have hB₂_ne : B₂.Nonempty := bohr_nonempty Γ hreg₂.left.le
  have hR_ne : R.Nonempty := bohr_nonempty Γ_R hρR_pos.le
  have hB₂_pos : (0 : ℝ) < (B₂.card : ℝ) := Nat.cast_pos.mpr hB₂_ne.card_pos
  have hR_pos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr hR_ne.card_pos
  have hα₂_pos : 0 < α₂ := div_pos (Nat.cast_pos.mpr hA₂_ne.card_pos) hB₂_pos
  have haa_nn : ∀ z : Vec n M, 0 ≤ corrB B₂ a₂ a₂ z := fun z => by
    dsimp only [corrB, corrG, a₂]
    refine mul_nonneg (by positivity) (sum_nonneg fun y _ => ?_)
    exact mul_nonneg (mul_nonneg (by positivity) (indSet_nonneg _ _))
      (mul_nonneg (by positivity) (indSet_nonneg _ _))
  -- Step 1: Power-mean monotonicity from `p₂` to `p₃ = max p₂ 256`.
  have hLp3 : ((17 / 16 : ℝ) ^ p₃) <
      (1 / ((R.card : ℝ) ^ 2)) * ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ a₂ a₂ (r - r')) ^ p₃ := by
    have hmono := power_mean_mono (hR_ne.product hR_ne)
      (f := fun p : Vec n M × Vec n M => corrB B₂ a₂ a₂ (p.fst - p.snd))
      (fun p _ => haa_nn _) hp₂ (le_max_left p₂ 256)
    have hcard_RR : ((R ×ˢ R).card : ℝ) = (R.card : ℝ) ^ 2 := by
      rw [card_product, Nat.cast_mul, sq]
    rw [hcard_RR, sum_product, sum_product] at hmono
    dsimp only at hmono
    change ((1 / ((R.card : ℝ) ^ 2)) * ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ a₂ a₂ (r - r')) ^ p₂) ^
        (1 / (p₂ : ℝ)) ≤
      ((1 / ((R.card : ℝ) ^ 2)) * ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ a₂ a₂ (r - r')) ^ p₃) ^
        (1 / (p₃ : ℝ)) at hmono
    have hp₂_pos : (0 : ℝ) < (p₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp₃_pos : (0 : ℝ) < (p₃ : ℝ) := Nat.cast_pos.mpr (by dsimp only [p₃]; omega)
    have hlt1 : (17 / 16 : ℝ) <
        ((1 / ((R.card : ℝ) ^ 2)) * ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ a₂ a₂ (r - r')) ^ p₂) ^
          (1 / (p₂ : ℝ)) := by
      have hr := Real.rpow_lt_rpow (by positivity) hLp (by positivity : (0 : ℝ) < 1 / (p₂ : ℝ))
      rwa [← Real.rpow_natCast (17 / 16 : ℝ) p₂,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 17 / 16),
        mul_one_div_cancel hp₂_pos.ne', Real.rpow_one] at hr
    have hlt2 := lt_of_lt_of_le hlt1 hmono
    have hp₃_ne : p₃ ≠ 0 :=
      Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) (le_max_right p₂ 256))
    have hpow := pow_lt_pow_left₀ hlt2 (by norm_num : (0 : ℝ) ≤ 17 / 16) hp₃_ne
    have hnn3 : 0 ≤ (1 / ((R.card : ℝ) ^ 2)) *
        ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ a₂ a₂ (r - r')) ^ p₃ := by
      refine mul_nonneg (by positivity)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => pow_nonneg (haa_nn _) _)
    conv_rhs at hpow =>
      rw [← Real.rpow_natCast _ p₃, ← Real.rpow_mul hnn3,
        one_div_mul_cancel hp₃_pos.ne', Real.rpow_one]
    exact hpow
  -- Step 2: Capture region `B₂⁺ = bohr Γ (ρ₂ + 2 * ρ₃)` with `|B₂⁺| ≤ (129 / 128) * |B₂|`.
  set B₂p := bohr Γ (ρ₂ + 2 * ρ₃)
  have hB₂p_ne : B₂p.Nonempty := bohr_nonempty Γ (by linarith [hreg₂.left, hρR_pos, hρR_le])
  have hB₂p_pos : (0 : ℝ) < (B₂p.card : ℝ) := Nat.cast_pos.mpr hB₂p_ne.card_pos
  have hB₂p_le : (B₂p.card : ℝ) ≤ (129 / 128 : ℝ) * (B₂.card : ℝ) := by
    set d : ℝ := (Γ.card : ℝ)
    set D : ℝ := max (1 : ℝ) d
    set κ : ℝ := 2 * ρ₃ / ρ₂
    have hD_ge1 : 1 ≤ D := le_max_left 1 d
    have hd_le_D : d ≤ D := le_max_right 1 d
    have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
    have hκ_nn : 0 ≤ κ := by dsimp only [κ]; exact div_nonneg (by linarith) hreg₂.left.le
    have hκ_hi : κ ≤ (2 : ℝ) ^ (-6 : ℤ) * α / (200 * D) := by
      dsimp only [κ]
      rw [div_le_iff₀ hreg₂.left]
      have h27 : (2 : ℝ) * (2 : ℝ) ^ (-7 : ℤ) = (2 : ℝ) ^ (-6 : ℤ) := by norm_num
      have hrew : (2 : ℝ) ^ (-6 : ℤ) * α / (200 * D) * ρ₂ =
          2 * ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * D) * ρ₂) := by
        rw [← h27]; ring
      rw [hrew]; linarith [hρ₃_hi]
    have hκ_reg : |κ| ≤ 1 / (100 * D) := by
      rw [abs_of_nonneg hκ_nn]
      refine hκ_hi.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (2 : ℝ) ^ (-6 : ℤ) * α ≤ 1 := by norm_num; linarith
      nlinarith
    have hreg_b := hreg₂.right.right κ hκ_reg
    have hrad : (1 + κ) * ρ₂ = ρ₂ + 2 * ρ₃ := by
      dsimp only [κ]; field_simp [hreg₂.left.ne']
    rw [hrad, abs_of_nonneg hκ_nn] at hreg_b
    have hle := (le_abs_self _).trans hreg_b
    have h100dκ : 100 * d * κ ≤ 1 / 128 := by
      calc
        100 * d * κ ≤ 100 * d * ((2 : ℝ) ^ (-6 : ℤ) * α / (200 * D)) :=
          mul_le_mul_of_nonneg_left hκ_hi (by positivity)
        _ = (d / D) * ((1 / 128 : ℝ) * α) := by
          have : (100 : ℝ) * (2 : ℝ) ^ (-6 : ℤ) / 200 = 1 / 128 := by norm_num
          field_simp [hD_pos.ne']
          norm_num; ring
        _ ≤ 1 * ((1 / 128 : ℝ) * 1) := by
          have hdD : d / D ≤ 1 := (div_le_one hD_pos).mpr hd_le_D
          nlinarith
        _ = 1 / 128 := by norm_num
    nlinarith
  have hcapture : ∀ r ∈ R, ∀ u : Vec n M, u + r ∈ A₂ → u ∈ B₂p := by
    intro r hr u hur
    have hurB : u + r ∈ B₂ := hA₂_sub hur
    have hr2 : r ∈ bohr Γ (2 * ρ₃) :=
      bohr_mono Γ (by linarith) (bohr_image_halfG_subset hodd Γ ρ_R hr)
    have hsub := sub_mem_bohr hurB hr2
    rwa [add_sub_cancel_right] at hsub
  -- Step 3: Dependent random choice over `y ∈ B₂p ^ p₃`.
  let Yset : Finset (Fin p₃ → Vec n M) := Fintype.piFinset fun _ : Fin p₃ => B₂p
  obtain ⟨hY_card, hY_ne⟩ := piFinset_const_card_and_nonempty p₃ hB₂p_ne
  have hY_pos : (0 : ℝ) < (Yset.card : ℝ) := Nat.cast_pos.mpr hY_ne.card_pos
  let S_of : (Fin p₃ → Vec n M) → Finset (Vec n M) :=
    fun y => R.filter fun r => ∀ j : Fin p₃, y j + r ∈ A₂
  set cw : ℝ := ((B₂.card : ℝ) / (B₂p.card : ℝ) * α₂ ^ 2) ^ p₃
  have hcw_pos : 0 < cw := by positivity
  -- Exact identity for any weight `W : Vec n M → ℝ` on pairs `(r, r') ∈ R × R`:
  have hexp_weight : ∀ W : Vec n M → ℝ,
      (1 / (Yset.card : ℝ)) *
          ∑ y ∈ Yset, (1 / ((R.card : ℝ) ^ 2)) *
            ∑ s ∈ S_of y, ∑ s' ∈ S_of y, W (s - s') =
        cw * ((1 / ((R.card : ℝ) ^ 2)) *
          ∑ r ∈ R, ∑ r' ∈ R, W (r - r') * (corrB B₂ a₂ a₂ (r - r')) ^ p₃) := by
    intro W
    have hpair_eq : ∀ r ∈ R, ∀ r' ∈ R,
        (∑ y ∈ Yset, if r ∈ S_of y ∧ r' ∈ S_of y then (1 : ℝ) else 0) =
          ((B₂.card : ℝ) * α₂ ^ 2) ^ p₃ * (corrB B₂ a₂ a₂ (r - r')) ^ p₃ := by
      intro r hr r' hr'
      have hcorr_rew :
          ((B₂.card : ℝ) * α₂ ^ 2) * corrB B₂ a₂ a₂ (r - r') =
            ∑ u ∈ B₂p, indSet A₂ (u + r) * indSet A₂ (u + r') := by
        dsimp only [corrB, corrG, a₂]
        have hshift :
            ∑ y : Vec n M, (α₂⁻¹ * indSet A₂ (y + (r - r'))) * (α₂⁻¹ * indSet A₂ y) =
              α₂⁻¹ ^ 2 * ∑ u : Vec n M, indSet A₂ (u + r) * indSet A₂ (u + r') := by
          rw [mul_sum]
          refine Fintype.sum_equiv (Equiv.subRight r') _ _ fun y => ?_
          change (α₂⁻¹ * indSet A₂ (y + (r - r'))) * (α₂⁻¹ * indSet A₂ y) =
            α₂⁻¹ ^ 2 * (indSet A₂ ((y - r') + r) * indSet A₂ ((y - r') + r'))
          have h1 : (y - r') + r = y + (r - r') := by abel
          have h2 : (y - r') + r' = y := sub_add_cancel _ _
          rw [h1, h2]; ring
        rw [hshift]
        have hcancel :
            ((B₂.card : ℝ) * α₂ ^ 2) * ((1 / (B₂.card : ℝ)) * (α₂⁻¹ ^ 2 *
              ∑ u : Vec n M, indSet A₂ (u + r) * indSet A₂ (u + r'))) =
              ∑ u : Vec n M, indSet A₂ (u + r) * indSet A₂ (u + r') := by
          field_simp [hB₂_pos.ne', hα₂_pos.ne']
        rw [hcancel]
        symm
        refine sum_subset (subset_univ B₂p) fun u _ huB => ?_
        have huA : u + r ∉ A₂ := fun h => huB (hcapture r hr u h)
        dsimp only [indSet]; simp [huA]
      rw [← mul_pow, hcorr_rew]
      have hpow_sum :
          (∑ u ∈ B₂p, indSet A₂ (u + r) * indSet A₂ (u + r')) ^ p₃ =
            ∑ y ∈ Yset, ∏ j : Fin p₃, (indSet A₂ (y j + r) * indSet A₂ (y j + r')) := by
        rw [sum_piFinset_prod B₂p (fun _ u => indSet A₂ (u + r) * indSet A₂ (u + r')),
          prod_const, card_univ, Fintype.card_fin]
      rw [hpow_sum]
      refine sum_congr rfl fun y _ => ?_
      by_cases hmem : r ∈ S_of y ∧ r' ∈ S_of y
      · simp only [hmem]
        have hr_all : ∀ j, y j + r ∈ A₂ := (mem_filter.mp hmem.left).right
        have hr'_all : ∀ j, y j + r' ∈ A₂ := (mem_filter.mp hmem.right).right
        symm
        refine prod_eq_one fun j _ => ?_
        dsimp only [indSet]; simp [hr_all j, hr'_all j]
      · simp only [hmem, ite_false]
        have hex : ∃ j : Fin p₃, y j + r ∉ A₂ ∨ y j + r' ∉ A₂ := by
          by_contra hall
          push Not at hall
          exact hmem ⟨mem_filter.mpr ⟨hr, fun j => (hall j).left⟩,
            mem_filter.mpr ⟨hr', fun j => (hall j).right⟩⟩
        obtain ⟨j₀, hj₀⟩ := hex
        symm
        refine prod_eq_zero (mem_univ j₀) ?_
        dsimp only [indSet]
        rcases hj₀ with h | h <;> simp [h]
    have hinner_S : ∀ y ∈ Yset,
        ∑ s ∈ S_of y, ∑ s' ∈ S_of y, W (s - s') =
          ∑ r ∈ R, ∑ r' ∈ R, (if r ∈ S_of y ∧ r' ∈ S_of y then (1 : ℝ) else 0) * W (r - r') := by
      intro y _
      have hsub : S_of y ⊆ R := filter_subset _ R
      calc
        ∑ s ∈ S_of y, ∑ s' ∈ S_of y, W (s - s')
          = ∑ r ∈ R, ∑ r' ∈ R, if r ∈ S_of y ∧ r' ∈ S_of y then W (r - r') else 0 := by
              rw [← sum_product', ← sum_product']
              have hinter : (R ×ˢ R).filter (fun p => p.fst ∈ S_of y ∧ p.snd ∈ S_of y) =
                  S_of y ×ˢ S_of y := by
                ext p; simp only [mem_filter, mem_product]
                exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨hsub h1, hsub h2⟩, h1, h2⟩⟩
              rw [sum_ite, hinter, sum_const_zero, add_zero]
        _ = ∑ r ∈ R, ∑ r' ∈ R, (if r ∈ S_of y ∧ r' ∈ S_of y then (1 : ℝ) else 0) * W (r - r') := by
              refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_
              split_ifs <;> ring
    calc
      (1 / (Yset.card : ℝ)) *
          ∑ y ∈ Yset, (1 / ((R.card : ℝ) ^ 2)) * ∑ s ∈ S_of y, ∑ s' ∈ S_of y, W (s - s')
        = (1 / (Yset.card : ℝ)) * (1 / ((R.card : ℝ) ^ 2)) *
            ∑ y ∈ Yset, ∑ r ∈ R, ∑ r' ∈ R,
              (if r ∈ S_of y ∧ r' ∈ S_of y then (1 : ℝ) else 0) * W (r - r') := by
            rw [mul_assoc]; congr 1; rw [mul_sum]
            refine sum_congr rfl fun y hy => by rw [hinner_S y hy]
      _ = (1 / (Yset.card : ℝ)) * (1 / ((R.card : ℝ) ^ 2)) *
            ∑ r ∈ R, ∑ r' ∈ R,
              (∑ y ∈ Yset, if r ∈ S_of y ∧ r' ∈ S_of y then (1 : ℝ) else 0) * W (r - r') := by
            congr 1
            calc
              ∑ y ∈ Yset, ∑ r ∈ R, ∑ r' ∈ R,
                  (if r ∈ S_of y ∧ r' ∈ S_of y then (1 : ℝ) else 0) * W (r - r')
                = ∑ r ∈ R, ∑ y ∈ Yset, ∑ r' ∈ R,
                    (if r ∈ S_of y ∧ r' ∈ S_of y then (1 : ℝ) else 0) * W (r - r') :=
                  sum_comm
              _ = ∑ r ∈ R, ∑ r' ∈ R, ∑ y ∈ Yset,
                    (if r ∈ S_of y ∧ r' ∈ S_of y then (1 : ℝ) else 0) * W (r - r') :=
                  sum_congr rfl fun _ _ => sum_comm
              _ = ∑ r ∈ R, ∑ r' ∈ R,
                    (∑ y ∈ Yset, if r ∈ S_of y ∧ r' ∈ S_of y then (1 : ℝ) else 0) * W (r - r') :=
                  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (sum_mul ..).symm
      _ = cw * ((1 / ((R.card : ℝ) ^ 2)) *
            ∑ r ∈ R, ∑ r' ∈ R, W (r - r') * (corrB B₂ a₂ a₂ (r - r')) ^ p₃) := by
            have hcw_eq : (1 / (Yset.card : ℝ)) * ((B₂.card : ℝ) * α₂ ^ 2) ^ p₃ = cw := by
              rw [hY_card]
              dsimp only [cw]
              rw [one_div_mul_eq_div, ← div_pow, mul_div_right_comm]
            rw [← hcw_eq]
            have hsum_eq :
                ∑ r ∈ R, ∑ r' ∈ R,
                    (∑ y ∈ Yset, if r ∈ S_of y ∧ r' ∈ S_of y then (1 : ℝ) else 0) * W (r - r') =
                  ((B₂.card : ℝ) * α₂ ^ 2) ^ p₃ *
                    ∑ r ∈ R, ∑ r' ∈ R, W (r - r') * (corrB B₂ a₂ a₂ (r - r')) ^ p₃ := by
              rw [mul_sum]
              refine sum_congr rfl fun r hr => ?_
              rw [mul_sum]
              refine sum_congr rfl fun r' hr' => ?_
              rw [hpair_eq r hr r' hr']
              ring
            rw [hsum_eq]
            ring
  -- Step 4: Probabilistic-method linear combination `X(y) > 0`.
  have hE1 : cw * ((17 / 16 : ℝ) ^ p₃) <
      (1 / (Yset.card : ℝ)) * ∑ y ∈ Yset, ((S_of y).card : ℝ) ^ 2 / ((R.card : ℝ) ^ 2) := by
    have h := hexp_weight (fun _ => (1 : ℝ))
    have hlhs :
        (1 / (Yset.card : ℝ)) *
            ∑ y ∈ Yset, (1 / ((R.card : ℝ) ^ 2)) * ∑ _s ∈ S_of y, ∑ _s' ∈ S_of y, (1 : ℝ) =
          (1 / (Yset.card : ℝ)) * ∑ y ∈ Yset, ((S_of y).card : ℝ) ^ 2 / ((R.card : ℝ) ^ 2) := by
      congr 1
      refine sum_congr rfl fun y _ => ?_
      simp only [sum_const, nsmul_eq_mul, mul_one]
      ring
    have hrhs :
        ∑ r ∈ R, ∑ r' ∈ R, (1 : ℝ) * (corrB B₂ a₂ a₂ (r - r')) ^ p₃ =
          ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ a₂ a₂ (r - r')) ^ p₃ := by
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => one_mul _
    rw [hlhs, hrhs] at h
    rw [h]
    exact mul_lt_mul_of_pos_left hLp3 hcw_pos
  have hE2 :
      (1 / (Yset.card : ℝ)) *
          ∑ y ∈ Yset, (1 / ((R.card : ℝ) ^ 2)) *
            ∑ s ∈ S_of y, ∑ s' ∈ S_of y, (1 - indSet Mheavy (s - s')) ≤
        cw * ((33 / 32 : ℝ) ^ p₃) := by
    rw [hexp_weight (fun z => 1 - indSet Mheavy z)]
    refine mul_le_mul_of_nonneg_left ?_ hcw_pos.le
    calc
      (1 / ((R.card : ℝ) ^ 2)) *
          ∑ r ∈ R, ∑ r' ∈ R, (1 - indSet Mheavy (r - r')) * (corrB B₂ a₂ a₂ (r - r')) ^ p₃
        ≤ (1 / ((R.card : ℝ) ^ 2)) * ∑ _r ∈ R, ∑ _r' ∈ R, ((33 / 32 : ℝ) ^ p₃) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => sum_le_sum fun r' _ => ?_)
              (by positivity)
            by_cases hm : r - r' ∈ Mheavy
            · have h1 : indSet Mheavy (r - r') = 1 := by dsimp only [indSet]; simp [hm]
              rw [h1, sub_self, zero_mul]; positivity
            · have h0 : indSet Mheavy (r - r') = 0 := by dsimp only [indSet]; simp [hm]
              rw [h0, sub_zero, one_mul]
              have hle : corrB B₂ a₂ a₂ (r - r') ≤ 33 / 32 := by
                have hnot := (mem_filter.not.mp hm)
                push Not at hnot
                exact hnot (mem_univ _)
              exact pow_le_pow_left₀ (haa_nn _) hle p₃
      _ = (33 / 32 : ℝ) ^ p₃ := by
            simp only [sum_const, nsmul_eq_mul]
            field_simp [hR_pos.ne']
  -- Numeric ratio: `(17 / 16) ^ p₃ > 128 * (33 / 32) ^ p₃ + 1 / 4` for `p₃ ≥ 256`.
  have hnum_gap : 128 * ((33 / 32 : ℝ) ^ p₃) + 1 / 4 < (17 / 16 : ℝ) ^ p₃ := by
    have hge1 : (1 : ℝ) ≤ (33 / 32 : ℝ) ^ p₃ := one_le_pow₀ (by norm_num)
    have hratio8 : (5 / 4 : ℝ) < (34 / 33 : ℝ) ^ 8 := by norm_num
    have hratio32 : (2 : ℝ) < ((5 / 4 : ℝ) ^ 4) := by norm_num
    have hratio256 : (256 : ℝ) < (34 / 33 : ℝ) ^ 256 := by
      have h1 : (5 / 4 : ℝ) ^ 4 < ((34 / 33 : ℝ) ^ 8) ^ 4 :=
        pow_lt_pow_left₀ hratio8 (by norm_num) (by norm_num)
      have h2 : (2 : ℝ) < (34 / 33 : ℝ) ^ 32 := by
        calc
          (2 : ℝ) < (5 / 4 : ℝ) ^ 4 := hratio32
          _ < ((34 / 33 : ℝ) ^ 8) ^ 4 := h1
          _ = (34 / 33 : ℝ) ^ 32 := by rw [← pow_mul]
      have h3 : (2 : ℝ) ^ 8 < ((34 / 33 : ℝ) ^ 32) ^ 8 :=
        pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
      have h256 : ((34 / 33 : ℝ) ^ 32) ^ 8 = (34 / 33 : ℝ) ^ 256 := by rw [← pow_mul]
      have h28 : (2 : ℝ) ^ 8 = 256 := by norm_num
      linarith
    have hp₃_256 : 256 ≤ p₃ := le_max_right p₂ 256
    have hratio : (256 : ℝ) < (34 / 33 : ℝ) ^ p₃ :=
      hratio256.trans_le (pow_le_pow_right₀ (by norm_num) hp₃_256)
    have hmul : (256 : ℝ) * (33 / 32 : ℝ) ^ p₃ < (17 / 16 : ℝ) ^ p₃ := by
      have hrew : (34 / 33 : ℝ) ^ p₃ * (33 / 32 : ℝ) ^ p₃ = (17 / 16 : ℝ) ^ p₃ := by
        rw [← mul_pow]; norm_num
      rw [← hrew]
      exact mul_lt_mul_of_pos_right hratio (by positivity)
    linarith
  let X : (Fin p₃ → Vec n M) → ℝ := fun y =>
    ((S_of y).card : ℝ) ^ 2 / ((R.card : ℝ) ^ 2) -
      128 * ((1 / ((R.card : ℝ) ^ 2)) *
        ∑ s ∈ S_of y, ∑ s' ∈ S_of y, (1 - indSet Mheavy (s - s'))) -
      (1 / 4 : ℝ) * cw
  have hEX_pos : 0 < (1 / (Yset.card : ℝ)) * ∑ y ∈ Yset, X y := by
    have hrew :
        (1 / (Yset.card : ℝ)) * ∑ y ∈ Yset, X y =
          (1 / (Yset.card : ℝ)) * ∑ y ∈ Yset, ((S_of y).card : ℝ) ^ 2 / ((R.card : ℝ) ^ 2) -
          128 * ((1 / (Yset.card : ℝ)) *
            ∑ y ∈ Yset, (1 / ((R.card : ℝ) ^ 2)) *
              ∑ s ∈ S_of y, ∑ s' ∈ S_of y, (1 - indSet Mheavy (s - s'))) -
          (1 / 4 : ℝ) * cw := by
      dsimp only [X]
      simp_rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      field_simp [hY_pos.ne']
    rw [hrew]
    have hgap := mul_lt_mul_of_pos_left hnum_gap hcw_pos
    linarith
  have hsumX_pos : 0 < ∑ y ∈ Yset, X y := by
    have := mul_pos hY_pos hEX_pos
    rwa [← mul_assoc, mul_one_div_cancel hY_pos.ne', one_mul] at this
  obtain ⟨y₀, hy₀, hXy₀⟩ := exists_lt_of_sum_lt (s := Yset) (f := fun _ => (0 : ℝ)) (g := X)
    (by rwa [sum_const_zero])
  set S := S_of y₀
  have hS_sub : S ⊆ R := filter_subset _ R
  have hbad_nn : 0 ≤ ∑ s ∈ S, ∑ s' ∈ S, (1 - indSet Mheavy (s - s')) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sub_nonneg.mpr (indSet_le_one _ _)
  have hS_sq_gt : (1 / 4 : ℝ) * cw < ((S.card : ℝ) / (R.card : ℝ)) ^ 2 := by
    dsimp only [X] at hXy₀
    rw [div_pow]
    have hnn : 0 ≤ 128 * ((1 / ((R.card : ℝ) ^ 2)) *
        ∑ s ∈ S, ∑ s' ∈ S, (1 - indSet Mheavy (s - s'))) := by positivity
    linarith
  have hσ_lb_sq : ((1 / 2 : ℝ) * (α₂ / 2) ^ p₃) ^ 2 ≤ (1 / 4 : ℝ) * cw := by
    dsimp only [cw]
    rw [mul_pow, ← pow_mul]
    have h1 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [mul_comm p₃ 2, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ p₃
    have hdiv : (128 / 129 : ℝ) ≤ (B₂.card : ℝ) / (B₂p.card : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 129) hB₂p_pos]
      linarith
    have h4 : (α₂ / 2) ^ 2 = (1 / 4 : ℝ) * α₂ ^ 2 := by ring
    rw [h4]
    have h14 : (1 / 4 : ℝ) ≤ 128 / 129 := by norm_num
    exact mul_le_mul_of_nonneg_right (h14.trans hdiv) (sq_nonneg α₂)
  have hσ_gt : (1 / 2 : ℝ) * (α₂ / 2) ^ p₃ < (S.card : ℝ) / (R.card : ℝ) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (lt_of_le_of_lt hσ_lb_sq hS_sq_gt)
  have hS_ne : S.Nonempty := by
    have hpos : (0 : ℝ) < (S.card : ℝ) := by
      have := mul_pos (lt_trans (by positivity) hσ_gt) hR_pos
      rwa [div_mul_cancel₀ _ hR_pos.ne'] at this
    exact card_pos.mp (by exact_mod_cast hpos)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hheavy_gt : (127 / 128 : ℝ) <
      (1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S, indSet Mheavy (s - s') := by
    have hbad_lt :
        128 * ((1 / ((R.card : ℝ) ^ 2)) *
          ∑ s ∈ S, ∑ s' ∈ S, (1 - indSet Mheavy (s - s'))) <
          ((S.card : ℝ) ^ 2) / ((R.card : ℝ) ^ 2) := by
      dsimp only [X] at hXy₀
      linarith
    have hbad_lt2 :
        ∑ s ∈ S, ∑ s' ∈ S, (1 - indSet Mheavy (s - s')) < (1 / 128 : ℝ) * (S.card : ℝ) ^ 2 := by
      have hmul := mul_lt_mul_of_pos_left hbad_lt (sq_pos_of_pos hR_pos)
      have hl : (R.card : ℝ) ^ 2 * (128 * ((1 / ((R.card : ℝ) ^ 2)) *
          ∑ s ∈ S, ∑ s' ∈ S, (1 - indSet Mheavy (s - s')))) =
          128 * ∑ s ∈ S, ∑ s' ∈ S, (1 - indSet Mheavy (s - s')) := by
        field_simp [hR_pos.ne']
      have hr : (R.card : ℝ) ^ 2 * (((S.card : ℝ) ^ 2) / ((R.card : ℝ) ^ 2)) =
          (S.card : ℝ) ^ 2 := by field_simp [hR_pos.ne']
      rw [hl, hr] at hmul
      linarith
    have hsplit :
        ∑ s ∈ S, ∑ s' ∈ S, (1 - indSet Mheavy (s - s')) =
          (S.card : ℝ) ^ 2 - ∑ s ∈ S, ∑ s' ∈ S, indSet Mheavy (s - s') := by
      simp_rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
      ring
    rw [hsplit] at hbad_lt2
    rw [one_div_mul_eq_div, lt_div_iff₀ (sq_pos_of_pos hS_pos)]
    linarith
  exact ⟨S, hS_sub, hS_ne, hσ_gt.le, hheavy_gt⟩

/-! ### Section 6: Lemma 2.5 — Sub-Gaussian Khintchine & Local Croot–Sisask Almost-Periodicity -/

/-- Helper for Lemma 2.5: empirical sample average `g_s x = (1 / K) * ∑ j, 1_M(x - s j)` versus
true average `ψ x = (1 / |S|) * ∑ s ∈ S, 1_M(x - s)` in `L^{2q}(S^K)` via symmetrization and
`subgaussian_khintchine`. -/
lemma khintchine_symmetrization_avg {n M : ℕ}
    {S Mheavy : Finset (Vec n M)} (hS : S.Nonempty)
    {K q : ℕ} (hK : 1 ≤ K) (hq : 1 ≤ q) (x : Vec n M) :
    let piS := Fintype.piFinset (fun _ : Fin K => S)
    let ψ : Vec n M → ℝ := fun u => (1 / (S.card : ℝ)) * ∑ s ∈ S, indSet Mheavy (u - s)
    let g_s : (Fin K → Vec n M) → Vec n M → ℝ :=
      fun s u => (1 / (K : ℝ)) * ∑ j : Fin K, indSet Mheavy (u - s j)
    (1 / ((S.card : ℝ) ^ K)) * ∑ s ∈ piS, (g_s s x - ψ x) ^ (2 * q) ≤
      (6 * (q : ℝ) / (K : ℝ)) ^ q := by
  dsimp only
  set piS := Fintype.piFinset (fun _ : Fin K => S)
  set ψ : Vec n M → ℝ := fun u => (1 / (S.card : ℝ)) * ∑ s ∈ S, indSet Mheavy (u - s)
  set g_s : (Fin K → Vec n M) → Vec n M → ℝ :=
    fun s u => (1 / (K : ℝ)) * ∑ j : Fin K, indSet Mheavy (u - s j)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hpiS_card, hpiS_ne⟩ := piFinset_const_card_and_nonempty K hS (P := piS)
  have hpiS_pos : (0 : ℝ) < (piS.card : ℝ) := by rw [hpiS_card]; positivity
  -- Coordinate marginal expectation over `S^K` equals `ψ x`.
  have hmarg : ∀ j : Fin K,
      (1 / ((S.card : ℝ) ^ K)) * ∑ s' ∈ piS, indSet Mheavy (x - s' j) = ψ x := by
    intro j
    have hsum : ∑ s' ∈ piS, indSet Mheavy (x - s' j) =
        (∑ u ∈ S, indSet Mheavy (x - u)) * (S.card : ℝ) ^ (K - 1) := by
      let F : Fin K → Vec n M → ℝ := fun i u => if i = j then indSet Mheavy (x - u) else 1
      have hprod_eq : ∀ s' : Fin K → Vec n M,
          indSet Mheavy (x - s' j) = ∏ i : Fin K, F i (s' i) := fun s' => by
        rw [prod_eq_single j]
        · dsimp only [F]; simp only [ite_true]
        · intro i _ hij; dsimp only [F]; simp only [hij, ite_false]
        · intro h; exact (h (mem_univ j)).elim
      calc
        ∑ s' ∈ piS, indSet Mheavy (x - s' j)
          = ∑ s' ∈ piS, ∏ i : Fin K, F i (s' i) := sum_congr rfl fun s' _ => hprod_eq s'
        _ = ∏ i : Fin K, ∑ u ∈ S, F i u := sum_piFinset_prod S F
        _ = (∑ u ∈ S, F j u) * ∏ i ∈ univ.erase j, ∑ u ∈ S, F i u := by
              rw [← mul_prod_erase univ (fun i => ∑ u ∈ S, F i u) (mem_univ j)]
        _ = (∑ u ∈ S, indSet Mheavy (x - u)) * ∏ _i ∈ univ.erase j, (S.card : ℝ) := by
              congr 1
              · refine sum_congr rfl fun u _ => by dsimp only [F]; simp only [ite_true]
              · refine prod_congr rfl fun i hi => ?_
                have hij : i ≠ j := (mem_erase.mp hi).left
                calc
                  ∑ u ∈ S, F i u = ∑ _u ∈ S, (1 : ℝ) :=
                    sum_congr rfl fun u _ => by dsimp only [F]; simp only [hij, ite_false]
                  _ = (S.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
        _ = (∑ u ∈ S, indSet Mheavy (x - u)) * (S.card : ℝ) ^ (K - 1) := by
              rw [prod_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
    rw [hsum]
    have hKpow : (S.card : ℝ) ^ K = (S.card : ℝ) * (S.card : ℝ) ^ (K - 1) := by
      have hK1 : K = (K - 1) + 1 := by omega
      conv_lhs => rw [hK1, pow_succ, mul_comm]
    dsimp only [ψ]
    rw [hKpow]
    have hpow_ne : (S.card : ℝ) ^ (K - 1) ≠ 0 := pow_ne_zero _ hS_pos.ne'
    field_simp [hS_pos.ne', hpow_ne]
  have hpsi_eq : ψ x = (1 / ((S.card : ℝ) ^ K)) * ∑ s' ∈ piS, g_s s' x := by
    dsimp only [g_s]
    have hswap : ∑ s' ∈ piS, (1 / (K : ℝ)) * ∑ j : Fin K, indSet Mheavy (x - s' j) =
        (1 / (K : ℝ)) * ∑ j : Fin K, ∑ s' ∈ piS, indSet Mheavy (x - s' j) := by
      rw [← mul_sum, sum_comm]
    rw [hswap, mul_left_comm, mul_sum]
    have hterm : ∀ j : Fin K,
        (1 / ((S.card : ℝ) ^ K)) * ∑ s' ∈ piS, indSet Mheavy (x - s' j) = ψ x := hmarg
    rw [sum_congr rfl fun j _ => hterm j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, one_div_mul_cancel hK_pos.ne', one_mul]
  -- Step 1: Jensen over the ghost sample `s' ∈ piS`.
  have hjensen : ∀ s ∈ piS,
      (g_s s x - ψ x) ^ (2 * q) ≤
        (1 / ((S.card : ℝ) ^ K)) * ∑ s' ∈ piS, (g_s s x - g_s s' x) ^ (2 * q) := by
    intro s _
    have hdiff : g_s s x - ψ x = (1 / (piS.card : ℝ)) * ∑ s' ∈ piS, (g_s s x - g_s s' x) := by
      rw [hpiS_card, sum_sub_distrib, sum_const, nsmul_eq_mul, hpiS_card, mul_sub, ← mul_assoc,
        one_div_mul_cancel (pow_ne_zero K hS_pos.ne'), one_mul, ← hpsi_eq]
    have hj := jensen_pow_avg hpiS_ne (fun s' => g_s s x - g_s s' x) (p := 2 * q) (by omega)
    rw [← hdiff, hpiS_card] at hj
    have heven : Even (2 * q) := ⟨q, by ring⟩
    rw [heven.pow_abs] at hj
    refine hj.trans_eq ?_
    congr 1
    exact sum_congr rfl fun s' _ => heven.pow_abs _
  have hstep1 :
      (1 / ((S.card : ℝ) ^ K)) * ∑ s ∈ piS, (g_s s x - ψ x) ^ (2 * q) ≤
        (1 / ((S.card : ℝ) ^ K * (S.card : ℝ) ^ K)) *
          ∑ s ∈ piS, ∑ s' ∈ piS, (g_s s x - g_s s' x) ^ (2 * q) := by
    calc
      (1 / ((S.card : ℝ) ^ K)) * ∑ s ∈ piS, (g_s s x - ψ x) ^ (2 * q)
        ≤ (1 / ((S.card : ℝ) ^ K)) * ∑ s ∈ piS,
            ((1 / ((S.card : ℝ) ^ K)) * ∑ s' ∈ piS, (g_s s x - g_s s' x) ^ (2 * q)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hjensen) (by positivity)
      _ = (1 / ((S.card : ℝ) ^ K * (S.card : ℝ) ^ K)) *
            ∑ s ∈ piS, ∑ s' ∈ piS, (g_s s x - g_s s' x) ^ (2 * q) := by
          rw [← mul_sum, ← mul_assoc, one_div_mul_one_div]
  -- Step 2: Rademacher symmetrization by coordinatewise swapping `(s j, s' j)` under `ε j = false`.
  let diffTerm : (Fin K → Vec n M) → (Fin K → Vec n M) → Fin K → ℝ :=
    fun s s' j => indSet Mheavy (x - s j) - indSet Mheavy (x - s' j)
  have hsym : ∀ ε : Fin K → Bool,
      ∑ s ∈ piS, ∑ s' ∈ piS, (g_s s x - g_s s' x) ^ (2 * q) =
        ∑ s ∈ piS, ∑ s' ∈ piS,
          ((1 / (K : ℝ)) * ∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * diffTerm s s' j) ^
            (2 * q) := by
    intro ε
    rw [← sum_product', ← sum_product']
    let sw : ((Fin K → Vec n M) × (Fin K → Vec n M)) →
        ((Fin K → Vec n M) × (Fin K → Vec n M)) :=
      fun p => (fun j => if ε j then p.fst j else p.snd j,
        fun j => if ε j then p.snd j else p.fst j)
    refine (sum_bij (fun p _ => sw p) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rcases mem_product.mp hp with ⟨h1, h2⟩
      refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_,
        Fintype.mem_piFinset.mpr fun j => ?_⟩
      · dsimp only [sw]; split_ifs
        · exact Fintype.mem_piFinset.mp h1 j
        · exact Fintype.mem_piFinset.mp h2 j
      · dsimp only [sw]; split_ifs
        · exact Fintype.mem_piFinset.mp h2 j
        · exact Fintype.mem_piFinset.mp h1 j
    · intro p₁ _ p₂ _ h
      have hfst : (sw p₁).fst = (sw p₂).fst := congrArg Prod.fst h
      have hsnd : (sw p₁).snd = (sw p₂).snd := congrArg Prod.snd h
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · have hf := congrFun hfst j
        have hs := congrFun hsnd j
        dsimp only [sw] at hf hs
        cases hε : ε j
        · simp only [hε, Bool.false_eq_true, ite_false] at hs; exact hs
        · simp only [hε, ite_true] at hf; exact hf
      · have hf := congrFun hfst j
        have hs := congrFun hsnd j
        dsimp only [sw] at hf hs
        cases hε : ε j
        · simp only [hε, Bool.false_eq_true, ite_false] at hf; exact hf
        · simp only [hε, ite_true] at hs; exact hs
    · intro p hp
      refine ⟨sw p, ?_, ?_⟩
      · rcases mem_product.mp hp with ⟨h1, h2⟩
        refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_,
          Fintype.mem_piFinset.mpr fun j => ?_⟩
        · dsimp only [sw]; split_ifs
          · exact Fintype.mem_piFinset.mp h1 j
          · exact Fintype.mem_piFinset.mp h2 j
        · dsimp only [sw]; split_ifs
          · exact Fintype.mem_piFinset.mp h2 j
          · exact Fintype.mem_piFinset.mp h1 j
      · refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
          · dsimp only [sw]; cases ε j <;> rfl
    · intro p _
      congr 1
      dsimp only [g_s, diffTerm, sw]
      rw [← mul_sub, ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      cases ε j <;> simp
  -- Step 3: Average over `ε : Fin K → Bool` and apply `subgaussian_khintchine`.
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have havg_eps :
      ∑ s ∈ piS, ∑ s' ∈ piS, (g_s s x - g_s s' x) ^ (2 * q) =
        ∑ s ∈ piS, ∑ s' ∈ piS, (1 / (K : ℝ)) ^ (2 * q) *
          ((1 / (2 : ℝ) ^ K) * ∑ ε : Fin K → Bool,
            (∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * diffTerm s s' j) ^ (2 * q)) := by
    have hcard_eps : ((univ : Finset (Fin K → Bool)).card : ℝ) = (2 : ℝ) ^ K := by
      rw [card_univ, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat]
    calc
      ∑ s ∈ piS, ∑ s' ∈ piS, (g_s s x - g_s s' x) ^ (2 * q)
        = (1 / (2 : ℝ) ^ K) * ∑ _ε : Fin K → Bool,
            ∑ s ∈ piS, ∑ s' ∈ piS, (g_s s x - g_s s' x) ^ (2 * q) := by
            rw [sum_const, nsmul_eq_mul, hcard_eps, ← mul_assoc,
              one_div_mul_cancel h2K_pos.ne', one_mul]
      _ = (1 / (2 : ℝ) ^ K) * ∑ ε : Fin K → Bool,
            ∑ s ∈ piS, ∑ s' ∈ piS,
              ((1 / (K : ℝ)) * ∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * diffTerm s s' j) ^
                (2 * q) := by
            congr 1; exact sum_congr rfl fun ε _ => hsym ε
      _ = ∑ s ∈ piS, ∑ s' ∈ piS, (1 / (K : ℝ)) ^ (2 * q) *
            ((1 / (2 : ℝ) ^ K) * ∑ ε : Fin K → Bool,
              (∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * diffTerm s s' j) ^ (2 * q)) := by
            have hsw1 :
                ∑ ε : Fin K → Bool, ∑ s ∈ piS, ∑ s' ∈ piS,
                    ((1 / (K : ℝ)) *
                      ∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * diffTerm s s' j) ^ (2 * q) =
                  ∑ s ∈ piS, ∑ s' ∈ piS, ∑ ε : Fin K → Bool,
                    ((1 / (K : ℝ)) *
                      ∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * diffTerm s s' j) ^ (2 * q) := by
              rw [sum_comm]
              exact sum_congr rfl fun _ _ => sum_comm
            rw [hsw1, mul_sum]
            refine sum_congr rfl fun s _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun s' _ => ?_
            calc
              (1 / (2 : ℝ) ^ K) * ∑ ε : Fin K → Bool,
                  ((1 / (K : ℝ)) * ∑ j : Fin K,
                    (if ε j then (1 : ℝ) else -1) * diffTerm s s' j) ^ (2 * q)
                = (1 / (2 : ℝ) ^ K) * ∑ ε : Fin K → Bool,
                    (1 / (K : ℝ)) ^ (2 * q) *
                      (∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * diffTerm s s' j) ^ (2 * q) := by
                    congr 1; exact sum_congr rfl fun ε _ => mul_pow _ _ _
              _ = (1 / (K : ℝ)) ^ (2 * q) * ((1 / (2 : ℝ) ^ K) * ∑ ε : Fin K → Bool,
                    (∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * diffTerm s s' j) ^ (2 * q)) := by
                    rw [← mul_sum, mul_left_comm]
  have hkhin : ∀ s ∈ piS, ∀ s' ∈ piS,
      (1 / (K : ℝ)) ^ (2 * q) *
          ((1 / (2 : ℝ) ^ K) * ∑ ε : Fin K → Bool,
            (∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * diffTerm s s' j) ^ (2 * q)) ≤
        (6 * (q : ℝ) / (K : ℝ)) ^ q := by
    intro s _ s' _
    have hbdd : ∀ j : Fin K, |diffTerm s s' j| ≤ 1 := fun j => by
      dsimp only [diffTerm]
      have h10 := indSet_nonneg Mheavy (x - s j)
      have h11 := indSet_le_one Mheavy (x - s j)
      have h20 := indSet_nonneg Mheavy (x - s' j)
      have h21 := indSet_le_one Mheavy (x - s' j)
      rw [abs_le]; constructor <;> linarith
    have hk := subgaussian_khintchine hK hq hbdd
    calc
      (1 / (K : ℝ)) ^ (2 * q) * _ ≤ (1 / (K : ℝ)) ^ (2 * q) * (6 * (q : ℝ) * (K : ℝ)) ^ q :=
        mul_le_mul_of_nonneg_left hk (by positivity)
      _ = (6 * (q : ℝ) / (K : ℝ)) ^ q := by
        rw [pow_mul, ← mul_pow]
        congr 1
        field_simp [hK_pos.ne']
  refine hstep1.trans ?_
  rw [havg_eps]
  calc
    (1 / ((S.card : ℝ) ^ K * (S.card : ℝ) ^ K)) *
        ∑ s ∈ piS, ∑ s' ∈ piS, (1 / (K : ℝ)) ^ (2 * q) *
          ((1 / (2 : ℝ) ^ K) * ∑ ε : Fin K → Bool,
            (∑ j : Fin K, (if ε j then (1 : ℝ) else -1) * diffTerm s s' j) ^ (2 * q))
      ≤ (1 / ((S.card : ℝ) ^ K * (S.card : ℝ) ^ K)) *
          ∑ _s ∈ piS, ∑ _s' ∈ piS, (6 * (q : ℝ) / (K : ℝ)) ^ q :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun s hs => sum_le_sum fun s' hs' =>
          hkhin s hs s' hs') (by positivity)
    _ = (6 * (q : ℝ) / (K : ℝ)) ^ q := by
        simp only [sum_const, nsmul_eq_mul, hpiS_card]
        have hne : (S.card : ℝ) ^ K ≠ 0 := pow_ne_zero K hS_pos.ne'
        field_simp [hne]

/-- Helper for Lemma 2.5: Markov + pigeonhole extraction of dense `T₀ ⊆ R'` and base tuple
`u_* ∈ (R⁺⁺)^K` such that every `t ∈ T₀` shifts into the good set `𝒢`. -/
lemma local_croot_sisask_good_set {n M : ℕ} [NeZero M]
    {Γ_R : Finset (Vec n M)} {ρ_R ρ_R' : ℝ}
    (hρR_pos : 0 < ρ_R) (hρR'_pos : 0 < ρ_R')
    {S Mheavy : Finset (Vec n M)} (hS_sub : S ⊆ bohr Γ_R ρ_R) (hS_ne : S.Nonempty)
    {k₂ : ℕ} (hk₂ : 9 ≤ k₂)
    (hRpp_card : ((bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R')).card : ℝ) ≤
      (5 / 4 : ℝ) * ((bohr Γ_R ρ_R).card : ℝ)) :
    let R := bohr Γ_R ρ_R
    let R' := bohr Γ_R ρ_R'
    let Rpp := bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R')
    let σ := (S.card : ℝ) / (R.card : ℝ)
    let δ : ℝ := 1 / (512 * (k₂ : ℝ))
    let q := Nat.ceil (Real.logb 2 (2 / σ))
    let r_cs := 2 * q
    let K := Nat.ceil (24 * (r_cs : ℝ) / δ ^ 2)
    let ψ : Vec n M → ℝ := fun u => (1 / (S.card : ℝ)) * ∑ s ∈ S, indSet Mheavy (u - s)
    let g_s : (Fin K → Vec n M) → Vec n M → ℝ :=
      fun s u => (1 / (K : ℝ)) * ∑ j : Fin K, indSet Mheavy (u - s j)
    1 ≤ q ∧ 1 ≤ K ∧
    ∃ (T₀ : Finset (Vec n M)) (uStar : Fin K → Vec n M),
      T₀ ⊆ R' ∧ T₀.Nonempty ∧
      (1 / 2 : ℝ) * (σ / 2) ^ K ≤ (T₀.card : ℝ) / (R'.card : ℝ) ∧
      ∀ t ∈ T₀, (1 / (Rpp.card : ℝ)) * ∑ x ∈ Rpp, (g_s (fun j => uStar j - t) x - ψ x) ^ r_cs ≤
        (δ / 2) ^ r_cs := by
  classical
  dsimp only
  set R := bohr Γ_R ρ_R
  set R' := bohr Γ_R ρ_R'
  set Rpp := bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R')
  set σ := (S.card : ℝ) / (R.card : ℝ)
  set δ : ℝ := 1 / (512 * (k₂ : ℝ))
  set q := Nat.ceil (Real.logb 2 (2 / σ))
  set r_cs := 2 * q
  set K := Nat.ceil (24 * (r_cs : ℝ) / δ ^ 2)
  set ψ : Vec n M → ℝ := fun u => (1 / (S.card : ℝ)) * ∑ s ∈ S, indSet Mheavy (u - s)
  set g_s : (Fin K → Vec n M) → Vec n M → ℝ :=
    fun s u => (1 / (K : ℝ)) * ∑ j : Fin K, indSet Mheavy (u - s j)
  obtain ⟨hR_ne, hR_pos⟩ := bohr_nonempty_and_card_pos Γ_R hρR_pos.le (B := R)
  obtain ⟨hR'_ne, hR'_pos⟩ := bohr_nonempty_and_card_pos Γ_R hρR'_pos.le (B := R')
  obtain ⟨hRpp_ne, hRpp_pos⟩ := bohr_nonempty_and_card_pos Γ_R (ρ := ρ_R + 2 * (k₂ : ℝ) * ρ_R')
    (by positivity) (B := Rpp)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hσ_pos : 0 < σ := div_pos hS_pos hR_pos
  have hσ_le1 : σ ≤ 1 := subset_density_le_one hS_sub hR_ne
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hq_ge1 : 1 ≤ q := by
    have h2 : 2 ≤ 2 * q := (rpow_one_div_le_sqrt_two hσ_pos hσ_le1).left
    omega
  have hr_cs_pos : (0 : ℝ) < (r_cs : ℝ) := Nat.cast_pos.mpr (by dsimp only [r_cs]; omega)
  have hK_ge1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle := Nat.le_ceil (24 * (r_cs : ℝ) / δ ^ 2)
    have hpos : (0 : ℝ) < 24 * (r_cs : ℝ) / δ ^ 2 := by positivity
    change 24 * (r_cs : ℝ) / δ ^ 2 ≤ (K : ℝ) at hle
    rw [h0, Nat.cast_zero] at hle
    linarith)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨hq_ge1, hK_ge1, ?_⟩
  -- Step 1: Bound `(6 * q / K) ^ q ≤ (1 / 2) * (δ / 2) ^ r_cs`.
  have h6qK : 6 * (q : ℝ) / (K : ℝ) ≤ δ ^ 2 / 8 := by
    have hceil : 24 * (r_cs : ℝ) / δ ^ 2 ≤ (K : ℝ) := Nat.le_ceil _
    have hr2 : (r_cs : ℝ) = 2 * (q : ℝ) := by dsimp only [r_cs]; push_cast; ring
    rw [div_le_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 8)]
    have hmul := mul_le_mul_of_nonneg_left hceil (sq_nonneg δ)
    have hlhs : δ ^ 2 * (24 * (r_cs : ℝ) / δ ^ 2) = 48 * (q : ℝ) := by
      rw [hr2]; field_simp [hδ_pos.ne']; ring
    linarith
  have hkhin_bd : (6 * (q : ℝ) / (K : ℝ)) ^ q ≤ (1 / 2 : ℝ) * (δ / 2) ^ r_cs := by
    have h1 : (6 * (q : ℝ) / (K : ℝ)) ^ q ≤ (δ ^ 2 / 8) ^ q :=
      pow_le_pow_left₀ (by positivity) h6qK q
    have h2 : (δ ^ 2 / 8) ^ q = (1 / 2 : ℝ) ^ q * (δ / 2) ^ r_cs := by
      have hr : r_cs = 2 * q := rfl
      rw [hr, pow_mul, ← mul_pow]
      congr 1; ring
    have h3 : (1 / 2 : ℝ) ^ q ≤ 1 / 2 := by
      have hq1 : q = (q - 1) + 1 := by omega
      rw [hq1, pow_succ]
      have hle1 : (1 / 2 : ℝ) ^ (q - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    calc
      (6 * (q : ℝ) / (K : ℝ)) ^ q ≤ (δ ^ 2 / 8) ^ q := h1
      _ = (1 / 2 : ℝ) ^ q * (δ / 2) ^ r_cs := h2
      _ ≤ (1 / 2 : ℝ) * (δ / 2) ^ r_cs := mul_le_mul_of_nonneg_right h3 (by positivity)
  -- Step 2: Average `khintchine_symmetrization_avg` over `x ∈ Rpp` and apply Markov.
  set piS := Fintype.piFinset (fun _ : Fin K => S)
  have hpiS_card : (piS.card : ℝ) = (S.card : ℝ) ^ K :=
    (piFinset_const_card_and_nonempty K hS_ne).left
  let err : (Fin K → Vec n M) → ℝ :=
    fun s => (1 / (Rpp.card : ℝ)) * ∑ x ∈ Rpp, (g_s s x - ψ x) ^ r_cs
  have herr_nn : ∀ s, 0 ≤ err s := fun s => by
    dsimp only [err]
    refine mul_nonneg (by positivity) (sum_nonneg fun x _ => ?_)
    have heven : Even r_cs := ⟨q, by dsimp only [r_cs]; ring⟩
    exact heven.pow_nonneg _
  have havg_err : (1 / ((S.card : ℝ) ^ K)) * ∑ s ∈ piS, err s ≤ (1 / 2 : ℝ) * (δ / 2) ^ r_cs := by
    have hswap :
        (1 / ((S.card : ℝ) ^ K)) * ∑ s ∈ piS, err s =
          (1 / (Rpp.card : ℝ)) * ∑ x ∈ Rpp,
            ((1 / ((S.card : ℝ) ^ K)) * ∑ s ∈ piS, (g_s s x - ψ x) ^ r_cs) := by
      dsimp only [err]
      simp_rw [← mul_sum]
      rw [mul_left_comm, sum_comm]
    rw [hswap]
    calc
      (1 / (Rpp.card : ℝ)) * ∑ x ∈ Rpp,
          ((1 / ((S.card : ℝ) ^ K)) * ∑ s ∈ piS, (g_s s x - ψ x) ^ r_cs)
        ≤ (1 / (Rpp.card : ℝ)) * ∑ _x ∈ Rpp, ((1 / 2 : ℝ) * (δ / 2) ^ r_cs) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
            exact (khintchine_symmetrization_avg hS_ne hK_ge1 hq_ge1 x).trans hkhin_bd
      _ = (1 / 2 : ℝ) * (δ / 2) ^ r_cs := by
            rw [sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hRpp_pos.ne', one_mul]
  set Gset := piS.filter fun s => err s ≤ (δ / 2) ^ r_cs
  have hG_card : (1 / 2 : ℝ) * (S.card : ℝ) ^ K ≤ (Gset.card : ℝ) := by
    by_contra hlt
    push Not at hlt
    set Bset := piS.filter fun s => ¬(err s ≤ (δ / 2) ^ r_cs)
    have hpart : Gset.card + Bset.card = piS.card := by
      rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
        filter_union_filter_not_eq]
    have hpart_r : (Gset.card : ℝ) + (Bset.card : ℝ) = (S.card : ℝ) ^ K := by
      rw [← hpiS_card]; exact_mod_cast hpart
    have hB_gt : (1 / 2 : ℝ) * (S.card : ℝ) ^ K < (Bset.card : ℝ) := by linarith
    have hB_ne : Bset.Nonempty := by
      have hpos : (0 : ℝ) < (Bset.card : ℝ) := lt_trans (by positivity) hB_gt
      exact card_pos.mp (by exact_mod_cast hpos)
    have hsum_gt : (Bset.card : ℝ) * (δ / 2) ^ r_cs < ∑ s ∈ piS, err s := by
      have hsub_le : ∑ s ∈ Bset, err s ≤ ∑ s ∈ piS, err s :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ piS) (fun s _ _ => herr_nn s)
      have hstrict : (Bset.card : ℝ) * (δ / 2) ^ r_cs < ∑ s ∈ Bset, err s := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_lt_sum_of_nonempty hB_ne fun s hs => ?_
        have hnot := (mem_filter.mp hs).right
        exact lt_of_not_ge hnot
      exact hstrict.trans_le hsub_le
    have hmul := mul_lt_mul_of_pos_left hsum_gt (by positivity : (0 : ℝ) < 1 / ((S.card : ℝ) ^ K))
    have hbd2 : (1 / 2 : ℝ) * (δ / 2) ^ r_cs <
        (1 / ((S.card : ℝ) ^ K)) * ((Bset.card : ℝ) * (δ / 2) ^ r_cs) := by
      rw [← mul_assoc]
      have hdiv : (1 / 2 : ℝ) < (1 / ((S.card : ℝ) ^ K)) * (Bset.card : ℝ) := by
        rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
        linarith
      exact mul_lt_mul_of_pos_right hdiv (by positivity)
    linarith
  -- Step 3: Double counting over `(s, t) ∈ Gset ×ˢ R'` into `piRpp := (Rpp)^K`.
  set piRpp := Fintype.piFinset (fun _ : Fin K => Rpp)
  obtain ⟨hpiRpp_card, hpiRpp_ne⟩ := piFinset_const_card_and_nonempty K hRpp_ne (P := piRpp)
  let T_of : (Fin K → Vec n M) → Finset (Vec n M) :=
    fun u => R'.filter fun t => (fun j => u j - t) ∈ Gset
  have hdouble : ∑ u ∈ piRpp, (T_of u).card = Gset.card * R'.card := by
    have hmap : ∀ p ∈ Gset ×ˢ R', (fun j => p.fst j + p.snd) ∈ piRpp := by
      intro p hp
      rcases mem_product.mp hp with ⟨hs, ht⟩
      refine Fintype.mem_piFinset.mpr fun j => ?_
      have hsj : p.fst j ∈ R := hS_sub (Fintype.mem_piFinset.mp (filter_subset _ piS hs) j)
      have hadd := add_mem_bohr hsj ht
      refine bohr_mono Γ_R ?_ hadd
      have hk1 : (1 : ℝ) ≤ 2 * (k₂ : ℝ) := by
        have : (9 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk₂
        linarith
      nlinarith
    have hcard_eq : (Gset ×ˢ R').card =
        ∑ u ∈ piRpp, ((Gset ×ˢ R').filter fun p => (fun j => p.fst j + p.snd) = u).card := by
      rw [← card_biUnion]
      · congr 1; ext p; simp only [mem_biUnion, mem_filter]
        exact ⟨fun hp => ⟨fun j => p.fst j + p.snd, hmap p hp, hp, rfl⟩,
          fun ⟨_, _, hp, _⟩ => hp⟩
      · intro u₁ _ u₂ _ hne
        exact disjoint_filter.mpr fun p _ h1 h2 => hne (h1.symm.trans h2)
    rw [← card_product, hcard_eq]
    refine sum_congr rfl fun u _ => ?_
    refine card_bij (fun t _ => (fun j => u j - t, t)) ?_ ?_ ?_
    · intro t ht
      rcases mem_filter.mp ht with ⟨htR', htG⟩
      refine mem_filter.mpr ⟨mem_product.mpr ⟨htG, htR'⟩, funext fun j => sub_add_cancel _ _⟩
    · intro t₁ _ t₂ _ h; exact congrArg Prod.snd h
    · intro p hp
      rcases mem_filter.mp hp with ⟨hpGR, hpeq⟩
      rcases mem_product.mp hpGR with ⟨hpG, hpR'⟩
      refine ⟨p.snd, mem_filter.mpr ⟨hpR', ?_⟩, ?_⟩
      · have hfst : (fun j => u j - p.snd) = p.fst := funext fun j => by
          have h := congrFun hpeq j; rw [← h, add_sub_cancel_right]
        rwa [hfst]
      · refine Prod.ext (funext fun j => ?_) rfl
        change u j - p.snd = p.fst j
        have h := congrFun hpeq j; rw [← h, add_sub_cancel_right]
  have hdouble_r : ∑ u ∈ piRpp, ((T_of u).card : ℝ) = (Gset.card : ℝ) * (R'.card : ℝ) := by
    exact_mod_cast hdouble
  obtain ⟨uStar, _, huStar_ge⟩ := exists_le_of_sum_le hpiRpp_ne
    (f := fun _ => (Gset.card : ℝ) * (R'.card : ℝ) / (piRpp.card : ℝ))
    (g := fun u => ((T_of u).card : ℝ)) (by
      rw [sum_const, nsmul_eq_mul, hdouble_r,
        mul_div_cancel₀ _ (by rw [hpiRpp_card]; positivity)])
  set T₀ := T_of uStar
  have hT₀_sub : T₀ ⊆ R' := filter_subset _ R'
  have hT₀_dens : (1 / 2 : ℝ) * (σ / 2) ^ K ≤ (T₀.card : ℝ) / (R'.card : ℝ) := by
    have h1 : (Gset.card : ℝ) / (Rpp.card : ℝ) ^ K ≤ (T₀.card : ℝ) / (R'.card : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hR'_pos]
      rw [hpiRpp_card, div_le_iff₀ (by positivity)] at huStar_ge
      linarith
    have h2 : (1 / 2 : ℝ) * ((S.card : ℝ) / (Rpp.card : ℝ)) ^ K ≤
        (Gset.card : ℝ) / (Rpp.card : ℝ) ^ K := by
      rw [div_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hG_card (by positivity)
    have h3 : σ / 2 ≤ (S.card : ℝ) / (Rpp.card : ℝ) := by
      dsimp only [σ]
      rw [div_div, div_le_div_iff₀ (by positivity) hRpp_pos]
      have h54 : (Rpp.card : ℝ) ≤ 2 * (R.card : ℝ) := by linarith
      calc
        (S.card : ℝ) * (Rpp.card : ℝ) ≤ (S.card : ℝ) * (2 * (R.card : ℝ)) :=
          mul_le_mul_of_nonneg_left h54 hS_pos.le
        _ = (S.card : ℝ) * ((R.card : ℝ) * 2) := by ring
    have h4 : (1 / 2 : ℝ) * (σ / 2) ^ K ≤ (1 / 2 : ℝ) * ((S.card : ℝ) / (Rpp.card : ℝ)) ^ K :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 K) (by norm_num)
    exact (h4.trans h2).trans h1
  have hT₀_ne : T₀.Nonempty := by
    have hpos : (0 : ℝ) < (T₀.card : ℝ) := by
      have hdiv := lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * (σ / 2) ^ K) hT₀_dens
      have hmul := mul_pos hdiv hR'_pos
      rwa [div_mul_cancel₀ _ hR'_pos.ne'] at hmul
    exact card_pos.mp (by exact_mod_cast hpos)
  refine ⟨T₀, uStar, hT₀_sub, hT₀_ne, hT₀_dens, fun t ht => ?_⟩
  exact (mem_filter.mp (mem_filter.mp ht).right).right

/-- Helper for Lemma 2.5: telescoping Minkowski + Hölder almost-periodicity step for any
`w = ∑ t_i - ∑ t'_i` with `t_i, t'_i ∈ T₀`. -/
lemma croot_sisask_ap_step {n M : ℕ} [NeZero M]
    {Γ_R : Finset (Vec n M)} {ρ_R ρ_R' : ℝ}
    (hρR_pos : 0 < ρ_R) (hρR'_pos : 0 < ρ_R')
    {S Mheavy : Finset (Vec n M)} (hS_sub : S ⊆ bohr Γ_R ρ_R) (hS_ne : S.Nonempty)
    (hheavy : (127 / 128 : ℝ) <
      (1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S, indSet Mheavy (s - s'))
    {k₂ K : ℕ} (hk₂ : 9 ≤ k₂)
    (hRpp_card : ((bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R')).card : ℝ) ≤
      (5 / 4 : ℝ) * ((bohr Γ_R ρ_R).card : ℝ))
    {T₀ : Finset (Vec n M)} (hT₀_sub : T₀ ⊆ bohr Γ_R ρ_R')
    {uStar : Fin K → Vec n M}
    (hT₀_good : ∀ t ∈ T₀,
      (1 / ((bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R')).card : ℝ)) *
        ∑ x ∈ bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R'),
          ((1 / (K : ℝ)) * ∑ j : Fin K, indSet Mheavy (x - (uStar j - t)) -
            (1 / (S.card : ℝ)) * ∑ s ∈ S, indSet Mheavy (x - s)) ^
            (2 * Nat.ceil (Real.logb 2 (2 / ((S.card : ℝ) / ((bohr Γ_R ρ_R).card : ℝ))))) ≤
        ((1 / (512 * (k₂ : ℝ))) / 2) ^
          (2 * Nat.ceil (Real.logb 2 (2 / ((S.card : ℝ) / ((bohr Γ_R ρ_R).card : ℝ))))))
    {t t' : Fin k₂ → Vec n M} (ht : ∀ i, t i ∈ T₀) (ht' : ∀ i, t' i ∈ T₀) :
    (63 / 64 : ℝ) <
      (1 / ((S.card : ℝ) ^ 2)) *
        ∑ s ∈ S, ∑ s' ∈ S, indSet Mheavy (s - s' + ((∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i)) := by
  set R := bohr Γ_R ρ_R
  set R' := bohr Γ_R ρ_R'
  set Rpp := bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R')
  set σ := (S.card : ℝ) / (R.card : ℝ)
  set δ : ℝ := 1 / (512 * (k₂ : ℝ))
  set r_cs := 2 * Nat.ceil (Real.logb 2 (2 / σ))
  set ψ : Vec n M → ℝ := fun u => (1 / (S.card : ℝ)) * ∑ s ∈ S, indSet Mheavy (u - s)
  set g_s : (Fin K → Vec n M) → Vec n M → ℝ :=
    fun s u => (1 / (K : ℝ)) * ∑ j : Fin K, indSet Mheavy (u - s j)
  obtain ⟨hR_ne, hR_pos⟩ := bohr_nonempty_and_card_pos Γ_R hρR_pos.le (B := R)
  obtain ⟨hRpp_ne, hRpp_pos⟩ := bohr_nonempty_and_card_pos Γ_R (ρ := ρ_R + 2 * (k₂ : ℝ) * ρ_R')
    (by positivity) (B := Rpp)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hσ_pos : 0 < σ := div_pos hS_pos hR_pos
  have hσ_le1 : σ ≤ 1 := subset_density_le_one hS_sub hR_ne
  have hr_pair := rpow_one_div_le_sqrt_two hσ_pos hσ_le1
  have hr_ge2 : 2 ≤ r_cs := hr_pair.left
  have hr_gt1 : (1 : ℝ) < (r_cs : ℝ) := by exact_mod_cast (by omega : 1 < r_cs)
  have hr_pos : (0 : ℝ) < (r_cs : ℝ) := lt_trans zero_lt_one hr_gt1
  have hr_even : Even r_cs := ⟨Nat.ceil (Real.logb 2 (2 / σ)), by dsimp only [r_cs]; ring⟩
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  -- Partial sums `Wseq m = ∑_{i < m} (t i - t' i)` stay in `bohr Γ_R (2 * m * ρ_R')`.
  let Wseq : ℕ → Vec n M := fun m => ∑ i : Fin k₂, if i.val < m then t i - t' i else 0
  have hW_zero : Wseq 0 = 0 :=
    sum_eq_zero fun _ _ => by simp only [Nat.not_lt_zero, ite_false]
  have hW_succ : ∀ m (hm : m < k₂), Wseq (m + 1) = Wseq m + (t ⟨m, hm⟩ - t' ⟨m, hm⟩) := by
    intro m hm
    dsimp only [Wseq]
    have hsplit : ∀ i : Fin k₂,
        (if i.val < m + 1 then t i - t' i else 0) =
          (if i.val < m then t i - t' i else 0) +
            (if i = ⟨m, hm⟩ then t i - t' i else 0) := by
      intro i
      by_cases h1 : i.val < m
      · have h2 : i.val < m + 1 := by omega
        have hne : i ≠ ⟨m, hm⟩ := fun h => by subst h; exact Nat.lt_irrefl m h1
        simp only [h1, h2, hne, ite_true, ite_false, add_zero]
      · by_cases h2 : i = ⟨m, hm⟩
        · subst h2; simp only [Nat.lt_irrefl, Nat.lt_succ_self, ite_true, ite_false, zero_add]
        · have h3 : ¬(i.val < m + 1) := fun hlt => h2 (Fin.ext (by change i.val = m; omega))
          simp only [h1, h2, h3, ite_false, add_zero]
    rw [sum_congr rfl fun i _ => hsplit i, sum_add_distrib,
      sum_ite_eq' univ ⟨m, hm⟩ (fun i => t i - t' i)]
    simp only [mem_univ, ite_true]
  have hW_mem : ∀ m ≤ k₂, ∀ x ∈ R, x + Wseq m ∈ Rpp := by
    intro m hm x hx
    have hW_bohr : Wseq m ∈ bohr Γ_R ((2 * (m : ℝ)) * ρ_R') := by
      induction m with
      | zero =>
        rw [hW_zero, Nat.cast_zero, mul_zero, zero_mul]
        exact zero_mem_bohr Γ_R le_rfl
      | succ m ih =>
        have hm_lt : m < k₂ := by omega
        rw [hW_succ m hm_lt]
        have hdiff : t ⟨m, hm_lt⟩ - t' ⟨m, hm_lt⟩ ∈ bohr Γ_R (ρ_R' + ρ_R') :=
          sub_mem_bohr (hT₀_sub (ht _)) (hT₀_sub (ht' _))
        have hadd := add_mem_bohr (ih (by omega)) hdiff
        refine bohr_mono Γ_R ?_ hadd
        push_cast; ring_nf; exact le_rfl
    have hadd := add_mem_bohr hx (hW_bohr)
    refine bohr_mono Γ_R ?_ hadd
    have hm_r : (m : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hm
    have hle : 2 * (m : ℝ) * ρ_R' ≤ 2 * (k₂ : ℝ) * ρ_R' := by
      exact mul_le_mul_of_nonneg_right (by linarith) hρR'_pos.le
    linarith
  -- Step 1: Single-shift `L^{r_cs}(R)` norm bound using `g_s` shift identity.
  let lpNormR : (Vec n M → ℝ) → ℝ := fun f =>
    ((1 / (R.card : ℝ)) * ∑ x ∈ R, |f x| ^ (r_cs : ℝ)) ^ (1 / (r_cs : ℝ))
  have hshift_g : ∀ (a b x : Vec n M),
      g_s (fun j => uStar j - a) x = g_s (fun j => uStar j - b) (x + (a - b)) := by
    intro a b x
    dsimp only [g_s]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    congr 1; abel
  have hbound_err : ∀ (t₁ : Vec n M), t₁ ∈ T₀ → ∀ (z : Vec n M), (∀ x ∈ R, x + z ∈ Rpp) →
      lpNormR (fun x => g_s (fun j => uStar j - t₁) (x + z) - ψ (x + z)) ≤
        ((Rpp.card : ℝ) / (R.card : ℝ)) ^ (1 / (r_cs : ℝ)) * (δ / 2) := by
    intro t₁ ht₁ z hz
    have hsum_le :
        ∑ x ∈ R, |g_s (fun j => uStar j - t₁) (x + z) - ψ (x + z)| ^ (r_cs : ℝ) ≤
          ∑ y ∈ Rpp, (g_s (fun j => uStar j - t₁) y - ψ y) ^ r_cs := by
      have hrew :
          ∑ x ∈ R, |g_s (fun j => uStar j - t₁) (x + z) - ψ (x + z)| ^ (r_cs : ℝ) =
            ∑ y ∈ R.image (· + z), (g_s (fun j => uStar j - t₁) y - ψ y) ^ r_cs := by
        rw [sum_image (fun _ _ _ _ h => add_right_cancel h)]
        refine sum_congr rfl fun x _ => ?_
        rw [Real.rpow_natCast, hr_even.pow_abs]
      rw [hrew]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hr_even.pow_nonneg _)
      intro y hy
      rcases mem_image.mp hy with ⟨x, hx, rfl⟩
      exact hz x hx
    have hgood := hT₀_good t₁ ht₁
    have hmul_le :
        (1 / (R.card : ℝ)) *
            ∑ x ∈ R, |g_s (fun j => uStar j - t₁) (x + z) - ψ (x + z)| ^ (r_cs : ℝ) ≤
          ((Rpp.card : ℝ) / (R.card : ℝ)) * (δ / 2) ^ r_cs := by
      have h1 : (1 / (R.card : ℝ)) *
          ∑ y ∈ Rpp, (g_s (fun j => uStar j - t₁) y - ψ y) ^ r_cs =
          ((Rpp.card : ℝ) / (R.card : ℝ)) *
            ((1 / (Rpp.card : ℝ)) * ∑ y ∈ Rpp, (g_s (fun j => uStar j - t₁) y - ψ y) ^ r_cs) := by
        field_simp [hR_pos.ne', hRpp_pos.ne']
      calc
        (1 / (R.card : ℝ)) *
            ∑ x ∈ R, |g_s (fun j => uStar j - t₁) (x + z) - ψ (x + z)| ^ (r_cs : ℝ)
          ≤ (1 / (R.card : ℝ)) * ∑ y ∈ Rpp, (g_s (fun j => uStar j - t₁) y - ψ y) ^ r_cs :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((Rpp.card : ℝ) / (R.card : ℝ)) *
              ((1 / (Rpp.card : ℝ)) * ∑ y ∈ Rpp, (g_s (fun j => uStar j - t₁) y - ψ y) ^ r_cs) := h1
        _ ≤ ((Rpp.card : ℝ) / (R.card : ℝ)) * (δ / 2) ^ r_cs :=
            mul_le_mul_of_nonneg_left hgood (by positivity)
    dsimp only [lpNormR]
    calc
      ((1 / (R.card : ℝ)) *
          ∑ x ∈ R, |g_s (fun j => uStar j - t₁) (x + z) - ψ (x + z)| ^ (r_cs : ℝ)) ^
            (1 / (r_cs : ℝ))
        ≤ (((Rpp.card : ℝ) / (R.card : ℝ)) * (δ / 2) ^ r_cs) ^ (1 / (r_cs : ℝ)) := by
            refine Real.rpow_le_rpow ?_ hmul_le (by positivity)
            exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
      _ = ((Rpp.card : ℝ) / (R.card : ℝ)) ^ (1 / (r_cs : ℝ)) * (δ / 2) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (δ / 2) r_cs,
              ← Real.rpow_mul (by positivity), mul_one_div_cancel hr_pos.ne', Real.rpow_one]
  -- Step 2: Induct `m` from `0` to `k₂` via `minkowski_avg`.
  have htele : ∀ m ≤ k₂,
      lpNormR (fun x => ψ (x + Wseq m) - ψ x) ≤
        (m : ℝ) * (((Rpp.card : ℝ) / (R.card : ℝ)) ^ (1 / (r_cs : ℝ)) * δ) := by
    intro m
    induction m with
    | zero =>
      intro _
      dsimp only [lpNormR]
      simp only [hW_zero, add_zero, sub_self, abs_zero, Real.zero_rpow hr_pos.ne', sum_const_zero,
        mul_zero, Real.zero_rpow (one_div_pos.mpr hr_pos).ne', Nat.cast_zero, zero_mul, le_rfl]
    | succ m ih =>
      intro hm
      have hm_lt : m < k₂ := by omega
      have hW_step := hW_succ m hm_lt
      have hstep_norm :
          lpNormR (fun x => ψ (x + Wseq (m + 1)) - ψ (x + Wseq m)) ≤
            ((Rpp.card : ℝ) / (R.card : ℝ)) ^ (1 / (r_cs : ℝ)) * δ := by
        let a := t ⟨m, hm_lt⟩
        let b := t' ⟨m, hm_lt⟩
        let f1 : Vec n M → ℝ :=
          fun x => -(g_s (fun j => uStar j - b) (x + Wseq (m + 1)) - ψ (x + Wseq (m + 1)))
        let f2 : Vec n M → ℝ :=
          fun x => g_s (fun j => uStar j - a) (x + Wseq m) - ψ (x + Wseq m)
        have hsum_eq : ∀ x, ψ (x + Wseq (m + 1)) - ψ (x + Wseq m) = f1 x + f2 x := by
          intro x
          dsimp only [f1, f2]
          have hge : g_s (fun j => uStar j - a) (x + Wseq m) =
              g_s (fun j => uStar j - b) (x + Wseq (m + 1)) := by
            rw [hW_step, ← add_assoc]
            exact hshift_g a b (x + Wseq m)
          linarith
        have hm1 := minkowski_avg hR_ne f1 f2 hr_gt1.le
        have hrew : lpNormR (fun x => ψ (x + Wseq (m + 1)) - ψ (x + Wseq m)) =
            ((1 / (R.card : ℝ)) * ∑ x ∈ R, |f1 x + f2 x| ^ (r_cs : ℝ)) ^ (1 / (r_cs : ℝ)) := by
          dsimp only [lpNormR]
          congr 2; exact sum_congr rfl fun x _ => by rw [hsum_eq x]
        have hf1_eq : ((1 / (R.card : ℝ)) * ∑ x ∈ R, |f1 x| ^ (r_cs : ℝ)) ^ (1 / (r_cs : ℝ)) =
            lpNormR (fun x => g_s (fun j => uStar j - b) (x + Wseq (m + 1)) -
              ψ (x + Wseq (m + 1))) := by
          dsimp only [lpNormR, f1]
          congr 2; exact sum_congr rfl fun x _ => by rw [abs_neg]
        have hb1 := hbound_err b (ht' ⟨m, hm_lt⟩) (Wseq (m + 1)) (hW_mem (m + 1) hm)
        have hb2 := hbound_err a (ht ⟨m, hm_lt⟩) (Wseq m) (hW_mem m (by omega))
        rw [hrew]
        refine hm1.trans ?_
        rw [hf1_eq]
        change lpNormR (fun x => g_s (fun j => uStar j - b) (x + Wseq (m + 1)) -
            ψ (x + Wseq (m + 1))) +
          lpNormR (fun x => g_s (fun j => uStar j - a) (x + Wseq m) - ψ (x + Wseq m)) ≤ _
        linarith
      have htri := minkowski_avg hR_ne
        (fun x => ψ (x + Wseq (m + 1)) - ψ (x + Wseq m))
        (fun x => ψ (x + Wseq m) - ψ x) hr_gt1.le
      have hrew2 : lpNormR (fun x => ψ (x + Wseq (m + 1)) - ψ x) =
          ((1 / (R.card : ℝ)) * ∑ x ∈ R,
            |(ψ (x + Wseq (m + 1)) - ψ (x + Wseq m)) + (ψ (x + Wseq m) - ψ x)| ^ (r_cs : ℝ)) ^
              (1 / (r_cs : ℝ)) := by
        dsimp only [lpNormR]
        congr 2; exact sum_congr rfl fun x _ => by congr 2; ring
      rw [hrew2]
      refine htri.trans ?_
      have hih := ih (by omega)
      push_cast
      linarith
  -- Step 3: Evaluate at `m = k₂` (`Wseq k₂ = ∑ t - ∑ t'`) and apply Hölder against `σ⁻¹ * 1_S`.
  set w := (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i
  have hWk₂ : Wseq k₂ = w := by
    dsimp only [Wseq, w]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [i.isLt, ite_true]
  have hnorm_w : lpNormR (fun x => ψ (x + w) - ψ x) ≤ 5 / 2048 := by
    have ht0 := htele k₂ le_rfl
    rw [hWk₂] at ht0
    have hratio : (Rpp.card : ℝ) / (R.card : ℝ) ≤ 5 / 4 := by
      rw [div_le_iff₀ hR_pos]; linarith
    have hpow_le : ((Rpp.card : ℝ) / (R.card : ℝ)) ^ (1 / (r_cs : ℝ)) ≤ 5 / 4 := by
      have h1 : ((Rpp.card : ℝ) / (R.card : ℝ)) ^ (1 / (r_cs : ℝ)) ≤
          (5 / 4 : ℝ) ^ (1 / (r_cs : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hratio (by positivity)
      have h2 : (5 / 4 : ℝ) ^ (1 / (r_cs : ℝ)) ≤ (5 / 4 : ℝ) ^ (1 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [div_le_one hr_pos]; exact hr_gt1.le
      rw [Real.rpow_one] at h2
      exact h1.trans h2
    have hkδ : (k₂ : ℝ) * ((5 / 4 : ℝ) * δ) = 5 / 2048 := by
      dsimp only [δ]; field_simp [hk₂_pos.ne']; ring
    calc
      lpNormR (fun x => ψ (x + w) - ψ x)
        ≤ (k₂ : ℝ) * (((Rpp.card : ℝ) / (R.card : ℝ)) ^ (1 / (r_cs : ℝ)) * δ) := ht0
      _ ≤ (k₂ : ℝ) * ((5 / 4 : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hδ_pos.le) hk₂_pos.le
      _ = 5 / 2048 := hkδ
  -- Apply Hölder on `R` between `|ψ (x + w) - ψ x|` and `σ⁻¹ * indSet S x`.
  let q_cs : ℝ := (r_cs : ℝ) / ((r_cs : ℝ) - 1)
  have hpq : ((r_cs : ℝ)).HolderConjugate q_cs := holderConjugate_div_sub_one hr_gt1
  have hq_pos : 0 < q_cs := hpq.symm.pos
  have hLq : ((1 / (R.card : ℝ)) * ∑ x ∈ R, |σ⁻¹ * indSet S x| ^ q_cs) ^ (1 / q_cs) ≤
      Real.sqrt 2 := by
    have hsum : (1 / (R.card : ℝ)) * ∑ x ∈ R, |σ⁻¹ * indSet S x| ^ q_cs = (σ⁻¹) ^ q_cs * σ := by
      have hinner : ∑ x ∈ R, |σ⁻¹ * indSet S x| ^ q_cs = (σ⁻¹) ^ q_cs * (S.card : ℝ) := by
        calc
          ∑ x ∈ R, |σ⁻¹ * indSet S x| ^ q_cs
            = (σ⁻¹) ^ q_cs * ∑ x ∈ R, indSet S x := by
                rw [mul_sum]
                refine sum_congr rfl fun x _ => ?_
                have hnn : 0 ≤ σ⁻¹ * indSet S x := mul_nonneg (by positivity) (indSet_nonneg _ _)
                rw [abs_of_nonneg hnn, Real.mul_rpow (by positivity) (indSet_nonneg _ _)]
                congr 1; dsimp only [indSet]; split_ifs
                · exact Real.one_rpow q_cs
                · exact Real.zero_rpow hq_pos.ne'
          _ = (σ⁻¹) ^ q_cs * (S.card : ℝ) := by
                congr 1
                calc
                  ∑ x ∈ R, indSet S x = ∑ x ∈ R, if x ∈ S then (1 : ℝ) else 0 := rfl
                  _ = (S.card : ℝ) := by
                        rw [sum_ite, filter_mem_eq_inter, inter_eq_right.mpr hS_sub,
                          sum_const, nsmul_eq_mul, mul_one, sum_const_zero, add_zero]
      rw [hinner]
      dsimp only [σ]
      ring
    rw [hsum, rpow_inv_mul_holder hσ_pos hpq]
    exact hr_pair.right
  have hhold := holder_avg hR_ne
    (fun x => |ψ (x + w) - ψ x|) (fun x => σ⁻¹ * indSet S x) hpq
  have hdiff_S : |(1 / (S.card : ℝ)) * ∑ s ∈ S, (ψ (s + w) - ψ s)| < 1 / 128 := by
    have hrew_S :
        (1 / (S.card : ℝ)) * ∑ s ∈ S, (ψ (s + w) - ψ s) =
          (1 / (R.card : ℝ)) * ∑ x ∈ R, (ψ (x + w) - ψ x) * (σ⁻¹ * indSet S x) := by
      have hinner : ∑ x ∈ R, (ψ (x + w) - ψ x) * (σ⁻¹ * indSet S x) =
          σ⁻¹ * ∑ s ∈ S, (ψ (s + w) - ψ s) := by
        calc
          ∑ x ∈ R, (ψ (x + w) - ψ x) * (σ⁻¹ * indSet S x)
            = σ⁻¹ * ∑ x ∈ R, if x ∈ S then (ψ (x + w) - ψ x) else 0 := by
                rw [mul_sum]
                refine sum_congr rfl fun x _ => ?_
                dsimp only [indSet]; split_ifs <;> ring
          _ = σ⁻¹ * ∑ s ∈ S, (ψ (s + w) - ψ s) := by
                rw [sum_ite, filter_mem_eq_inter, inter_eq_right.mpr hS_sub,
                  sum_const_zero, add_zero]
      rw [hinner]
      dsimp only [σ]
      field_simp [hR_pos.ne', hS_pos.ne']
    rw [hrew_S, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (R.card : ℝ))]
    have habs_sum :
        (1 / (R.card : ℝ)) * |∑ x ∈ R, (ψ (x + w) - ψ x) * (σ⁻¹ * indSet S x)| ≤
          (1 / (R.card : ℝ)) * ∑ x ∈ R, |ψ (x + w) - ψ x| * (σ⁻¹ * indSet S x) := by
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (indSet_nonneg _ _))]
    have h1 : (1 / (R.card : ℝ)) * ∑ x ∈ R, |ψ (x + w) - ψ x| * (σ⁻¹ * indSet S x) ≤
        lpNormR (fun x => ψ (x + w) - ψ x) *
          ((1 / (R.card : ℝ)) * ∑ x ∈ R, |σ⁻¹ * indSet S x| ^ q_cs) ^ (1 / q_cs) := by
      simpa only [lpNormR, abs_abs] using hhold
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
      have hsq : (Real.sqrt 2) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    have hprod_lt : (5 / 2048 : ℝ) * Real.sqrt 2 < 1 / 128 := by
      calc
        (5 / 2048 : ℝ) * Real.sqrt 2 < (5 / 2048 : ℝ) * (3 / 2) :=
          mul_lt_mul_of_pos_left hsqrt2 (by norm_num)
        _ < 1 / 128 := by norm_num
    have hnn_lp : 0 ≤ lpNormR (fun x => ψ (x + w) - ψ x) := by dsimp only [lpNormR]; positivity
    exact (habs_sum.trans h1).trans_lt ((mul_le_mul hnorm_w hLq (by positivity)
      (by norm_num)).trans_lt hprod_lt)
  -- Connect `(1 / |S|) * ∑ s ∈ S, ψ (s + w)` to `(1 / |S|²) * ∑ s, s' ∈ S, 1_M(s - s' + w)`.
  have hpsi_avg_eq : ∀ z : Vec n M,
      (1 / (S.card : ℝ)) * ∑ s ∈ S, ψ (s + z) =
        (1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S, indSet Mheavy (s - s' + z) := by
    intro z
    dsimp only [ψ]
    rw [← mul_sum, ← mul_assoc, one_div_mul_one_div, sq]
    congr 1
    refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
    congr 1; abel
  have hdiff_eq :
      (1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S, indSet Mheavy (s - s' + w) -
        (1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S, indSet Mheavy (s - s') =
        (1 / (S.card : ℝ)) * ∑ s ∈ S, (ψ (s + w) - ψ s) := by
    have h0 := hpsi_avg_eq 0
    simp only [add_zero] at h0
    rw [← hpsi_avg_eq w, ← h0, ← mul_sub, ← sum_sub_distrib]
  have hlo := (abs_lt.mp hdiff_S).left
  linarith

/-- Lemma 2.5: Sub-Gaussian Khintchine & `k₂`-fold local Croot–Sisask almost-periodicity. -/
lemma lemma_2_5_croot_sisask {n M : ℕ} [NeZero M]
    {Γ_R : Finset (Vec n M)} {ρ_R ρ_R' : ℝ}
    (hregR : IsRegularBohr Γ_R ρ_R) (hregR' : IsRegularBohr Γ_R ρ_R')
    {B₂ : Finset (Vec n M)} {a₂ : Vec n M → ℝ}
    (haa_nn : ∀ z, 0 ≤ corrB B₂ a₂ a₂ z)
    {S : Finset (Vec n M)} (hS_sub : S ⊆ bohr Γ_R ρ_R) (hS_ne : S.Nonempty)
    {k₂ : ℕ} (hk₂ : 9 ≤ k₂)
    (hρR'_hi : ρ_R' ≤
      (1 / (16 * (k₂ : ℝ) * 200 * max (1 : ℝ) (Γ_R.card : ℝ))) * ρ_R)
    (hheavy : (127 / 128 : ℝ) <
      (1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S,
        indSet (by classical exact univ.filter fun z => (33 / 32 : ℝ) < corrB B₂ a₂ a₂ z)
          (s - s')) :
    let R := bohr Γ_R ρ_R
    let R' := bohr Γ_R ρ_R'
    let σ := (S.card : ℝ) / (R.card : ℝ)
    let δ : ℝ := 1 / (512 * (k₂ : ℝ))
    let r_cs := 2 * Nat.ceil (Real.logb 2 (2 / σ))
    let K := Nat.ceil (24 * (r_cs : ℝ) / δ ^ 2)
    ∃ (T₀ : Finset (Vec n M)) (z₀ : Vec n M),
      T₀ ⊆ R' ∧ T₀.Nonempty ∧
      (1 / 2 : ℝ) * (σ / 2) ^ K ≤ (T₀.card : ℝ) / (R'.card : ℝ) ∧
      1 + (1 / 128 : ℝ) <
        (1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂)) *
          ∑ t ∈ Fintype.piFinset (fun _ : Fin k₂ => T₀),
            ∑ t' ∈ Fintype.piFinset (fun _ : Fin k₂ => T₀),
              corrB B₂ a₂ a₂ (z₀ + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i) := by
  classical
  dsimp only
  set R := bohr Γ_R ρ_R
  set R' := bohr Γ_R ρ_R'
  set Rpp := bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R')
  set Mheavy : Finset (Vec n M) := univ.filter fun z => (33 / 32 : ℝ) < corrB B₂ a₂ a₂ z
  obtain ⟨_, _, hD_pos⟩ := max_one_card_bounds Γ_R
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRpp_card : (Rpp.card : ℝ) ≤ (5 / 4 : ℝ) * (R.card : ℝ) := by
    refine (regularBohr_card_add_lt_five_fourth hregR hregR'.left (by positivity : (0 : ℝ) < 2 * k₂)
      ?_).le
    calc
      2 * (k₂ : ℝ) * ρ_R'
        ≤ 2 * (k₂ : ℝ) * ((1 / (16 * (k₂ : ℝ) * 200 * max (1 : ℝ) (Γ_R.card : ℝ))) * ρ_R) :=
          mul_le_mul_of_nonneg_left hρR'_hi (by positivity)
      _ ≤ (1 / (4 * 200 * max (1 : ℝ) (Γ_R.card : ℝ))) * ρ_R := by
          have heq : 2 * (k₂ : ℝ) *
              ((1 / (16 * (k₂ : ℝ) * 200 * max (1 : ℝ) (Γ_R.card : ℝ))) * ρ_R) =
              (1 / (8 * 200 * max (1 : ℝ) (Γ_R.card : ℝ))) * ρ_R := by
            field_simp [hk₂_pos.ne', hD_pos.ne']; ring
          rw [heq]
          refine mul_le_mul_of_nonneg_right ?_ hregR.left.le
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  obtain ⟨_, _, T₀, uStar, hT₀_sub, hT₀_ne, hT₀_dens, hT₀_good⟩ :=
    local_croot_sisask_good_set (Mheavy := Mheavy) hregR.left hregR'.left hS_sub hS_ne hk₂ hRpp_card
  set piT := Fintype.piFinset (fun _ : Fin k₂ => T₀)
  obtain ⟨hpiT_card, hpiT_ne⟩ := piFinset_const_card_and_nonempty k₂ hT₀_ne
  have hT₀_pos : (0 : ℝ) < (T₀.card : ℝ) := Nat.cast_pos.mpr hT₀_ne.card_pos
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have havg_all :
      (63 / 64 : ℝ) <
        (1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S,
          ((1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂)) *
            ∑ t ∈ piT, ∑ t' ∈ piT,
              indSet Mheavy ((s - s') + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i)) := by
    have hpt : ∀ t ∈ piT, ∀ t' ∈ piT,
        (63 / 64 : ℝ) <
          (1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S,
            indSet Mheavy ((s - s') + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i) := by
      intro t ht t' ht'
      have h := croot_sisask_ap_step hregR.left hregR'.left hS_sub hS_ne hheavy hk₂ hRpp_card
        hT₀_sub hT₀_good (fun i => Fintype.mem_piFinset.mp ht i)
        (fun i => Fintype.mem_piFinset.mp ht' i)
      refine h.trans_eq ?_
      congr 1; refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
      congr 1; abel
    have hsum_gt :
        (piT.card : ℝ) * (piT.card : ℝ) * (63 / 64 : ℝ) <
          ∑ t ∈ piT, ∑ t' ∈ piT,
            ((1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S,
              indSet Mheavy ((s - s') + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i)) := by
      calc
        (piT.card : ℝ) * (piT.card : ℝ) * (63 / 64 : ℝ)
          = ∑ _t ∈ piT, ∑ _t' ∈ piT, (63 / 64 : ℝ) := by
              simp only [sum_const, nsmul_eq_mul]; ring
        _ < ∑ t ∈ piT, ∑ t' ∈ piT,
              ((1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S,
                indSet Mheavy ((s - s') + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i)) :=
            sum_lt_sum_of_nonempty hpiT_ne fun t ht =>
              sum_lt_sum_of_nonempty hpiT_ne fun t' ht' => hpt t ht t' ht'
    have hmul := mul_lt_mul_of_pos_left hsum_gt
      (by positivity : (0 : ℝ) < 1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂))
    have hlhs :
        (1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂)) *
            ((piT.card : ℝ) * (piT.card : ℝ) * (63 / 64 : ℝ)) = 63 / 64 := by
      rw [hpiT_card]
      have hne : (T₀.card : ℝ) ^ k₂ ≠ 0 := pow_ne_zero k₂ hT₀_pos.ne'
      field_simp [hne]
    have hrhs :
        (1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂)) *
            ∑ t ∈ piT, ∑ t' ∈ piT,
              ((1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S,
                indSet Mheavy ((s - s') + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i)) =
          (1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S,
            ((1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂)) *
              ∑ t ∈ piT, ∑ t' ∈ piT,
                indSet Mheavy ((s - s') + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i)) := by
      have hpull1 :
          ∑ t ∈ piT, ∑ t' ∈ piT,
              ((1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S,
                indSet Mheavy ((s - s') + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i)) =
            (1 / ((S.card : ℝ) ^ 2)) * ∑ t ∈ piT, ∑ t' ∈ piT, ∑ s ∈ S, ∑ s' ∈ S,
              indSet Mheavy ((s - s') + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i) := by
        simp_rw [← mul_sum]
      have hpull2 :
          ∑ s ∈ S, ∑ s' ∈ S,
              ((1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂)) *
                ∑ t ∈ piT, ∑ t' ∈ piT,
                  indSet Mheavy ((s - s') + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i)) =
            (1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂)) *
              ∑ s ∈ S, ∑ s' ∈ S, ∑ t ∈ piT, ∑ t' ∈ piT,
                indSet Mheavy ((s - s') + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i) := by
        simp_rw [← mul_sum]
      rw [hpull1, hpull2, mul_left_comm]
      congr 2
      calc
        ∑ t ∈ piT, ∑ t' ∈ piT, ∑ s ∈ S, ∑ s' ∈ S,
            indSet Mheavy ((s - s') + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i)
          = ∑ t ∈ piT, ∑ s ∈ S, ∑ t' ∈ piT, ∑ s' ∈ S,
              indSet Mheavy ((s - s') + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i) :=
            sum_congr rfl fun _ _ => sum_comm
        _ = ∑ s ∈ S, ∑ t ∈ piT, ∑ t' ∈ piT, ∑ s' ∈ S,
              indSet Mheavy ((s - s') + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i) :=
            sum_comm
        _ = ∑ s ∈ S, ∑ t ∈ piT, ∑ s' ∈ S, ∑ t' ∈ piT,
              indSet Mheavy ((s - s') + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i) :=
            sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
        _ = ∑ s ∈ S, ∑ s' ∈ S, ∑ t ∈ piT, ∑ t' ∈ piT,
              indSet Mheavy ((s - s') + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i) :=
            sum_congr rfl fun _ _ => sum_comm
    rw [hlhs, hrhs] at hmul
    exact hmul
  -- Pigeonhole `(s₀, s₀') ∈ S ×ˢ S` and set `z₀ := s₀ - s₀'`.
  let F : Vec n M × Vec n M → ℝ := fun p =>
    (1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂)) *
      ∑ t ∈ piT, ∑ t' ∈ piT,
        indSet Mheavy ((p.fst - p.snd) + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i)
  have hsumF_gt : ∑ _p ∈ S ×ˢ S, (63 / 64 : ℝ) < ∑ p ∈ S ×ˢ S, F p := by
    rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, ← sq, sum_product]
    have hmul := mul_lt_mul_of_pos_left havg_all (sq_pos_of_pos hS_pos)
    have hrhs : (S.card : ℝ) ^ 2 * ((1 / ((S.card : ℝ) ^ 2)) *
        ∑ s ∈ S, ∑ s' ∈ S, F (s, s')) = ∑ s ∈ S, ∑ s' ∈ S, F (s, s') := by
      rw [← mul_assoc, mul_one_div_cancel (sq_pos_of_pos hS_pos).ne', one_mul]
    linarith
  obtain ⟨p₀, _, hp₀_gt⟩ := exists_lt_of_sum_lt hsumF_gt
  set z₀ := p₀.fst - p₀.snd
  refine ⟨T₀, z₀, hT₀_sub, hT₀_ne, hT₀_dens, ?_⟩
  -- Multiply by `33 / 32` on `Mheavy` (and `0 ≤ corrB` elsewhere) to obtain `> 1 + 1 / 128`.
  have hpt_le : ∀ z : Vec n M, (33 / 32 : ℝ) * indSet Mheavy z ≤ corrB B₂ a₂ a₂ z := by
    intro z
    by_cases hm : z ∈ Mheavy
    · have h1 : indSet Mheavy z = 1 := by dsimp only [indSet]; simp only [hm, ite_true]
      rw [h1, mul_one]
      exact (mem_filter.mp hm).right.le
    · have h0 : indSet Mheavy z = 0 := by dsimp only [indSet]; simp only [hm, ite_false]
      rw [h0, mul_zero]
      exact haa_nn z
  calc
    1 + (1 / 128 : ℝ) < (33 / 32 : ℝ) * (63 / 64 : ℝ) := by norm_num
    _ < (33 / 32 : ℝ) * F p₀ := mul_lt_mul_of_pos_left hp₀_gt (by norm_num)
    _ = (1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂)) *
          ∑ t ∈ piT, ∑ t' ∈ piT,
            (33 / 32 : ℝ) * indSet Mheavy (z₀ + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i) := by
          dsimp only [F, z₀]
          rw [mul_left_comm, mul_sum]
          congr 1; refine sum_congr rfl fun t _ => by rw [mul_sum]
    _ ≤ (1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂)) *
          ∑ t ∈ piT, ∑ t' ∈ piT,
            corrB B₂ a₂ a₂ (z₀ + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i) := by
          refine mul_le_mul_of_nonneg_left
            (sum_le_sum fun t _ => sum_le_sum fun t' _ => hpt_le _) (by positivity)

/-! ### Section 7: Lemma 2.6 — Smoothed Riesz-Product Local Chang & Bohr Density Increment -/

lemma convG_comm {n M : ℕ} [NeZero M] (φ ψ : Vec n M → ℝ) (x : Vec n M) :
    convG φ ψ x = convG ψ φ x := by
  dsimp only [convG]
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => ?_
  change φ y * ψ (x - y) = ψ (x - y) * φ (x - (x - y))
  rw [sub_sub_cancel, mul_comm]

lemma convG_nonneg {n M : ℕ} [NeZero M] {φ ψ : Vec n M → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, 0 ≤ ψ x) (x : Vec n M) : 0 ≤ convG φ ψ x :=
  sum_nonneg fun y _ => mul_nonneg (hφ y) (hψ (x - y))

lemma indProb_nonneg {n M : ℕ} (S : Finset (Vec n M)) (x : Vec n M) :
    0 ≤ indProb S x := by
  dsimp only [indProb]; split_ifs <;> positivity

lemma convPow_indProb_props {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (m : ℕ) :
    let B := bohr Γ ρ
    (∀ x, 0 ≤ convPow (indProb B) m x) ∧
    (∑ x : Vec n M, convPow (indProb B) m x = 1) ∧
    (∀ x, x ∉ bohr Γ ((m : ℝ) * ρ) → convPow (indProb B) m x = 0) := by
  dsimp only
  set B := bohr Γ ρ
  have hB_ne : B.Nonempty := bohr_nonempty Γ hρ
  induction m with
  | zero =>
    refine ⟨fun x => by dsimp only [convPow]; split_ifs <;> norm_num, ?_, ?_⟩
    · dsimp only [convPow]
      rw [sum_eq_single 0]
      · simp only [ite_true]
      · intro x _ hx; simp only [hx, ite_false]
      · intro h; exact (h (mem_univ 0)).elim
    · intro x hx
      dsimp only [convPow]
      have hne : x ≠ 0 := by
        intro h0
        subst h0
        exact hx (zero_mem_bohr Γ (by simp))
      simp only [hne, ite_false]
  | succ m ih =>
    rcases ih with ⟨hnn, hsum, hsupp⟩
    refine ⟨fun x => convG_nonneg hnn (indProb_nonneg B) x, ?_, ?_⟩
    · rw [convPow, sum_convG, hsum, sum_indProb hB_ne, mul_one]
    · intro x hx
      rw [convPow, convG]
      refine sum_eq_zero fun y _ => ?_
      by_cases hy : y ∈ bohr Γ ((m : ℝ) * ρ)
      · have hxy : x - y ∉ B := by
          intro hmem
          have hadd := add_mem_bohr hy hmem
          rw [add_sub_cancel] at hadd
          have hrad : (m : ℝ) * ρ + ρ = ((m + 1 : ℕ) : ℝ) * ρ := by push_cast; ring
          rw [hrad] at hadd
          exact hx hadd
        have h0 : indProb B (x - y) = 0 := by dsimp only [indProb]; simp only [hxy, ite_false]
        rw [h0, mul_zero]
      · rw [hsupp y hy, zero_mul]

/-- Properties of the smoothed Riesz weight `W := μ_{R⁺} *_G μ_{B₁}^{(2 * q)}`. -/
lemma smoothed_W_props {n M : ℕ} [NeZero M] {Γ_R : Finset (Vec n M)} {ρ_R' ρ_B1 : ℝ}
    (hρR' : 0 ≤ ρ_R') (hρB1 : 0 ≤ ρ_B1) (q : ℕ) :
    let R' := bohr Γ_R ρ_R'
    let B₁ := bohr Γ_R ρ_B1
    let Rp := bohr Γ_R (ρ_R' + (2 * q : ℕ) * ρ_B1)
    let W := convG (indProb Rp) (convPow (indProb B₁) (2 * q))
    (∀ x, 0 ≤ W x) ∧
    (∑ x : Vec n M, W x = 1) ∧
    (∀ x ∈ R', W x = 1 / (Rp.card : ℝ)) ∧
    (∀ ξ : Vec n M, fourier W ξ = fourier (indProb Rp) ξ * (fourier (indProb B₁) ξ) ^ (2 * q)) := by
  dsimp only
  set R' := bohr Γ_R ρ_R'
  set B₁ := bohr Γ_R ρ_B1
  set Rp := bohr Γ_R (ρ_R' + (2 * q : ℕ) * ρ_B1)
  set W := convG (indProb Rp) (convPow (indProb B₁) (2 * q))
  have hRp_ne : Rp.Nonempty := bohr_nonempty Γ_R
    (add_nonneg hρR' (mul_nonneg (Nat.cast_nonneg _) hρB1))
  obtain ⟨hcp_nn, hcp_sum, hcp_supp⟩ := convPow_indProb_props (Γ := Γ_R) hρB1 (2 * q)
  refine ⟨fun x => convG_nonneg (indProb_nonneg Rp) hcp_nn x, ?_, ?_, ?_⟩
  · dsimp only [W]; rw [sum_convG, sum_indProb hRp_ne, hcp_sum, mul_one]
  · intro x hx
    dsimp only [W]
    rw [convG_comm, convG]
    have hterm : ∀ y : Vec n M,
        convPow (indProb B₁) (2 * q) y * indProb Rp (x - y) =
          convPow (indProb B₁) (2 * q) y * (1 / (Rp.card : ℝ)) := by
      intro y
      by_cases hy : y ∈ bohr Γ_R (((2 * q : ℕ) : ℝ) * ρ_B1)
      · have hxy : x - y ∈ Rp := sub_mem_bohr hx hy
        dsimp only [indProb]; simp only [hxy, ite_true]
      · rw [hcp_supp y hy, zero_mul, zero_mul]
    rw [sum_congr rfl fun y _ => hterm y, ← sum_mul, hcp_sum, one_mul]
  · intro ξ
    dsimp only [W]; rw [fourier_convG, fourier_convPow]

lemma norm_one_sub_char_add {n M : ℕ} [NeZero M] (γ₁ γ₂ x : Vec n M) :
    ‖1 - char (γ₁ + γ₂) x‖ ≤ ‖1 - char γ₁ x‖ + ‖1 - char γ₂ x‖ := by
  rw [char_add_left]
  have hrew : (1 : ℂ) - char γ₁ x * char γ₂ x =
      (1 - char γ₁ x) + char γ₁ x * (1 - char γ₂ x) := by ring
  rw [hrew]
  calc
    ‖(1 - char γ₁ x) + char γ₁ x * (1 - char γ₂ x)‖
      ≤ ‖1 - char γ₁ x‖ + ‖char γ₁ x * (1 - char γ₂ x)‖ := norm_add_le _ _
    _ = ‖1 - char γ₁ x‖ + ‖1 - char γ₂ x‖ := by rw [norm_mul, norm_char, one_mul]

lemma norm_one_sub_char_neg {n M : ℕ} [NeZero M] (γ x : Vec n M) :
    ‖1 - char (-γ) x‖ = ‖1 - char γ x‖ := by
  rw [char_neg_left]
  have h : (1 : ℂ) - starRingEnd ℂ (char γ x) = starRingEnd ℂ (1 - char γ x) := by
    rw [map_sub, map_one]
  rw [h, RCLike.norm_conj]

lemma norm_one_sub_char_le {n M : ℕ} [NeZero M] (γ x : Vec n M) :
    ‖1 - char γ x‖ ≤ 2 * Real.pi * torusNorm (innerG γ x) :=
  norm_one_sub_eMod_le (innerG γ x)

/-- Lemma 2.6 Step 1: large-spectrum mass `∑_{γ ∈ Δ} |f̃₂(γ)|² > 2^{-18} |B₂| |G|`. -/
lemma lemma_2_6_step1_large_spectrum {n M : ℕ} [NeZero M]
    {B₂ A₂ T₀ : Finset (Vec n M)} (hB₂ : B₂.Nonempty) (hA₂_sub : A₂ ⊆ B₂) (hA₂_ne : A₂.Nonempty)
    (hT₀ : T₀.Nonempty) {k₂ : ℕ} (z₀ : Vec n M)
    (hk₂_lb : 9 + (1 / 2 : ℝ) * Real.logb 2 (1 / ((A₂.card : ℝ) / (B₂.card : ℝ))) ≤ (k₂ : ℝ))
    (hcorr : 1 + (1 / 128 : ℝ) <
      (1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂)) *
        ∑ t ∈ Fintype.piFinset (fun _ : Fin k₂ => T₀),
          ∑ t' ∈ Fintype.piFinset (fun _ : Fin k₂ => T₀),
            corrB B₂ (fun x => ((A₂.card : ℝ) / (B₂.card : ℝ))⁻¹ * indSet A₂ x)
              (fun x => ((A₂.card : ℝ) / (B₂.card : ℝ))⁻¹ * indSet A₂ x)
              (z₀ + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i)) :
    let α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
    let f₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x - indSet B₂ x
    let Δ : Finset (Vec n M) := by
      classical exact univ.filter fun γ => (1 / 2 : ℝ) ≤ ‖fourier (indProb T₀) γ‖
    (2 : ℝ) ^ (-18 : ℤ) <
      (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) * ∑ γ ∈ Δ, ‖fourier f₂ γ‖ ^ 2 := by
  classical
  dsimp only
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
  set b₂ : Vec n M → ℝ := indSet B₂
  set f₂ : Vec n M → ℝ := fun x => a₂ x - b₂ x
  set Δ : Finset (Vec n M) := univ.filter fun γ => (1 / 2 : ℝ) ≤ ‖fourier (indProb T₀) γ‖
  have hB₂_pos : (0 : ℝ) < (B₂.card : ℝ) := Nat.cast_pos.mpr hB₂.card_pos
  have hA₂_pos : (0 : ℝ) < (A₂.card : ℝ) := Nat.cast_pos.mpr hA₂_ne.card_pos
  have hα₂_pos : 0 < α₂ := div_pos hA₂_pos hB₂_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) n
  -- Step 1a: Plancherel upper bound on `corrB B₂ a₂ a₂`.
  have hplanch : 1 + (1 / 128 : ℝ) <
      (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
        ∑ γ : Vec n M, ‖fourier a₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) := by
    have hp := plancherel_kfold_corr a₂ hT₀ k₂ z₀
    have hmul := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 1 / (B₂.card : ℝ))
    have hlhs :
        (1 / (B₂.card : ℝ)) *
            ((1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂)) *
              ∑ t ∈ Fintype.piFinset (fun _ : Fin k₂ => T₀),
                ∑ t' ∈ Fintype.piFinset (fun _ : Fin k₂ => T₀),
                  corrG a₂ a₂ (z₀ + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i)) =
          (1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂)) *
            ∑ t ∈ Fintype.piFinset (fun _ : Fin k₂ => T₀),
              ∑ t' ∈ Fintype.piFinset (fun _ : Fin k₂ => T₀),
                corrB B₂ a₂ a₂ (z₀ + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i) := by
      dsimp only [corrB]
      rw [mul_left_comm, mul_sum]
      congr 1; refine sum_congr rfl fun t _ => by rw [mul_sum]
    have hrhs :
        (1 / (B₂.card : ℝ)) *
            ((1 / ((M : ℝ) ^ n)) *
              ∑ γ : Vec n M, ‖fourier a₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂)) =
          (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
            ∑ γ : Vec n M, ‖fourier a₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) := by
      rw [← mul_assoc, one_div_mul_one_div]
    rw [hlhs, hrhs] at hmul
    exact hcorr.trans_le hmul
  -- Step 1b: Split `a₂ = b₂ + f₂` with `‖u + v‖² ≤ (1 + 1 / 256) ‖u‖² + 257 ‖v‖²`.
  have hb₂_mass :
      (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
          ∑ γ : Vec n M, ‖fourier b₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) ≤ 1 := by
    have h1 :
        ∑ γ : Vec n M, ‖fourier b₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) ≤
          ∑ γ : Vec n M, ‖fourier b₂ γ‖ ^ 2 := by
      refine sum_le_sum fun γ _ => ?_
      have hle1 : ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (norm_fourier_indProb_le_one hT₀ γ)
      exact mul_le_of_le_one_right (sq_nonneg _) hle1
    have hpar := parseval b₂
    have hsq_b2 : ∑ x : Vec n M, (b₂ x) ^ 2 = (B₂.card : ℝ) := by
      have hsq : ∀ x, (b₂ x) ^ 2 = indSet B₂ x := fun x => by
        dsimp only [b₂, indSet]; split_ifs <;> norm_num
      rw [sum_congr rfl fun x _ => hsq x, sum_indSet]
    rw [hsq_b2] at hpar
    calc
      (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
          ∑ γ : Vec n M, ‖fourier b₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂)
        ≤ (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) * ∑ γ : Vec n M, ‖fourier b₂ γ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / (B₂.card : ℝ)) * ((1 / ((M : ℝ) ^ n)) * ∑ γ : Vec n M, ‖fourier b₂ γ‖ ^ 2) := by
          rw [← mul_assoc, one_div_mul_one_div]
      _ = (1 / (B₂.card : ℝ)) * (B₂.card : ℝ) := by rw [← hpar]
      _ = 1 := one_div_mul_cancel hB₂_pos.ne'
  have hf₂_full : (2 : ℝ) ^ (-17 : ℤ) <
      (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
        ∑ γ : Vec n M, ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) := by
    have hcs_split :
        ∑ γ : Vec n M, ‖fourier a₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) ≤
          (1 + 1 / 256 : ℝ) *
              ∑ γ : Vec n M, ‖fourier b₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) +
            257 * ∑ γ : Vec n M, ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun γ _ => ?_
      have hadd : fourier a₂ γ = fourier b₂ γ + fourier f₂ γ := by
        have ha : a₂ = fun x => b₂ x + f₂ x := funext fun x => (add_sub_cancel (b₂ x) (a₂ x)).symm
        rw [ha, fourier_add]
      have hnorm : ‖fourier a₂ γ‖ ^ 2 ≤
          (1 + 1 / 256 : ℝ) * ‖fourier b₂ γ‖ ^ 2 + 257 * ‖fourier f₂ γ‖ ^ 2 := by
        have htri : ‖fourier a₂ γ‖ ≤ ‖fourier b₂ γ‖ + ‖fourier f₂ γ‖ := by
          rw [hadd]; exact norm_add_le _ _
        have hsq : ‖fourier a₂ γ‖ ^ 2 ≤ (‖fourier b₂ γ‖ + ‖fourier f₂ γ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖fourier b₂ γ‖ / 16 - 16 * ‖fourier f₂ γ‖)]
      have hmul := mul_le_mul_of_nonneg_right hnorm
        (pow_nonneg (norm_nonneg (fourier (indProb T₀) γ)) (2 * k₂))
      linarith
    have hmul_c := mul_le_mul_of_nonneg_left hcs_split
      (by positivity : (0 : ℝ) ≤ 1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n)))
    have h17 : (2 : ℝ) ^ (-17 : ℤ) < (1 / 256 : ℝ) / 257 := by norm_num
    linarith
  -- Step 1c: Parseval on `f₂` gives `(1 / (|B₂| |G|)) ∑ |f̃₂|² ≤ α₂⁻¹`.
  have hf₂_parseval :
      (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) * ∑ γ : Vec n M, ‖fourier f₂ γ‖ ^ 2 ≤ α₂⁻¹ := by
    have hpar := parseval f₂
    have hlhs :
        (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) * ∑ γ : Vec n M, ‖fourier f₂ γ‖ ^ 2 =
          (1 / (B₂.card : ℝ)) * ∑ x : Vec n M, (f₂ x) ^ 2 := by
      rw [hpar, ← mul_assoc, one_div_mul_one_div]
    rw [hlhs]
    have hsq_sum : ∑ x : Vec n M, (f₂ x) ^ 2 = (B₂.card : ℝ) * (α₂⁻¹ - 1) := by
      have hterm : ∀ x : Vec n M, (f₂ x) ^ 2 =
          (α₂⁻¹ ^ 2 - 2 * α₂⁻¹) * indSet A₂ x + indSet B₂ x := by
        intro x
        dsimp only [f₂, a₂, b₂, indSet]
        by_cases hxA : x ∈ A₂
        · have hxB : x ∈ B₂ := hA₂_sub hxA
          simp only [hxA, hxB, ite_true]; ring
        · by_cases hxB : x ∈ B₂
          · simp only [hxA, hxB, ite_false, ite_true]; ring
          · simp only [hxA, hxB, ite_false]; ring
      rw [sum_congr rfl fun x _ => hterm x, sum_add_distrib, ← mul_sum, sum_indSet, sum_indSet]
      have hA₂_card : (A₂.card : ℝ) = α₂ * (B₂.card : ℝ) := by
        dsimp only [α₂]; exact (div_mul_cancel₀ _ hB₂_pos.ne').symm
      rw [hA₂_card]
      have h1 : α₂⁻¹ * α₂ = 1 := inv_mul_cancel₀ hα₂_pos.ne'
      linear_combination (B₂.card : ℝ) * (α₂⁻¹ - 2) * h1
    rw [hsq_sum, ← mul_assoc, one_div_mul_cancel hB₂_pos.ne', one_mul]
    linarith
  -- Step 1d: Outside `Δ`, `‖μ̃_{T₀}(γ)‖ ^ (2 * k₂) ≤ 2^{-18} α₂`, contributing `≤ 2^{-18}`.
  have h2k2_le : (1 / 2 : ℝ) ^ (2 * k₂) ≤ (2 : ℝ) ^ (-18 : ℤ) * α₂ := by
    have hpow_le : 18 + Real.logb 2 (1 / α₂) ≤ (2 * k₂ : ℝ) := by
      linarith
    have h1 : (2 : ℝ) ^ (18 + Real.logb 2 (1 / α₂)) ≤ (2 : ℝ) ^ (2 * k₂ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow_le
    have hlhs : (2 : ℝ) ^ (18 + Real.logb 2 (1 / α₂)) = (2 : ℝ) ^ (18 : ℝ) * (1 / α₂) := by
      rw [Real.rpow_add (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    have hrhs : (2 : ℝ) ^ (2 * k₂ : ℝ) = (2 : ℝ) ^ (2 * k₂) := by
      exact_mod_cast Real.rpow_natCast (2 : ℝ) (2 * k₂)
    rw [hlhs, hrhs] at h1
    have h218 : (2 : ℝ) ^ (18 : ℝ) = (2 : ℝ) ^ (18 : ℕ) := Real.rpow_natCast 2 18
    rw [h218] at h1
    rw [one_div_pow]
    rw [div_le_iff₀ (by positivity)]
    have h2neg : (2 : ℝ) ^ (-18 : ℤ) * ((2 : ℝ) ^ (18 : ℕ)) = 1 := by norm_num
    calc
      (1 : ℝ) = ((2 : ℝ) ^ (-18 : ℤ) * α₂) * ((2 : ℝ) ^ (18 : ℕ) * (1 / α₂)) := by
        field_simp [hα₂_pos.ne']
      _ ≤ ((2 : ℝ) ^ (-18 : ℤ) * α₂) * (2 : ℝ) ^ (2 * k₂) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
  have hout :
      (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
          ∑ γ ∈ univ.filter (fun γ => γ ∉ Δ),
            ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) ≤
        (2 : ℝ) ^ (-18 : ℤ) := by
    calc
      (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
          ∑ γ ∈ univ.filter (fun γ => γ ∉ Δ),
            ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂)
        ≤ (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
            ∑ γ ∈ univ.filter (fun γ => γ ∉ Δ),
              ‖fourier f₂ γ‖ ^ 2 * ((2 : ℝ) ^ (-18 : ℤ) * α₂) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun γ hγ => ?_) (by positivity)
            have hnot : ¬((1 / 2 : ℝ) ≤ ‖fourier (indProb T₀) γ‖) := by
              have hmem := (mem_filter.mp hγ).right
              intro hle
              exact hmem (mem_filter.mpr ⟨mem_univ γ, hle⟩)
            have hlt : ‖fourier (indProb T₀) γ‖ ≤ 1 / 2 := (lt_of_not_ge hnot).le
            have hpow : ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) ≤ (1 / 2 : ℝ) ^ (2 * k₂) :=
              pow_le_pow_left₀ (norm_nonneg _) hlt (2 * k₂)
            exact mul_le_mul_of_nonneg_left (hpow.trans h2k2_le) (sq_nonneg _)
      _ ≤ (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
            ∑ γ : Vec n M, ‖fourier f₂ γ‖ ^ 2 * ((2 : ℝ) ^ (-18 : ℤ) * α₂) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ = ((2 : ℝ) ^ (-18 : ℤ) * α₂) *
            ((1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) * ∑ γ : Vec n M, ‖fourier f₂ γ‖ ^ 2) := by
            rw [← sum_mul]; ring
      _ ≤ ((2 : ℝ) ^ (-18 : ℤ) * α₂) * α₂⁻¹ :=
            mul_le_mul_of_nonneg_left hf₂_parseval (by positivity)
      _ = (2 : ℝ) ^ (-18 : ℤ) := by rw [mul_assoc, mul_inv_cancel₀ hα₂_pos.ne', mul_one]
  -- Combine `Δ` and `univ \ Δ`.
  have hsplit :
      ∑ γ : Vec n M, ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) =
        ∑ γ ∈ Δ, ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) +
          ∑ γ ∈ univ.filter (fun γ => γ ∉ Δ),
            ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) := by
    have hdisj : Disjoint Δ (univ.filter fun γ => γ ∉ Δ) :=
      disjoint_left.mpr fun γ h1 h2 => (mem_filter.mp h2).right h1
    have hunion : Δ ∪ univ.filter (fun γ => γ ∉ Δ) = univ := by
      ext γ; simp only [mem_union, mem_filter, mem_univ, true_and, em]
    rw [← sum_union hdisj, hunion]
  have hin :
      ∑ γ ∈ Δ, ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) ≤
        ∑ γ ∈ Δ, ‖fourier f₂ γ‖ ^ 2 :=
    sum_le_sum fun γ _ => mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (norm_fourier_indProb_le_one hT₀ γ))
  have hin_c := mul_le_mul_of_nonneg_left hin
    (by positivity : (0 : ℝ) ≤ 1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n)))
  rw [hsplit, mul_add] at hf₂_full
  have h1718 : (2 : ℝ) ^ (-17 : ℤ) - (2 : ℝ) ^ (-18 : ℤ) = (2 : ℝ) ^ (-18 : ℤ) := by norm_num
  linarith

/-- `θ`-dissociation of `Λ` relative to the smoothed weight `W`: every nonzero `{-1, 0, 1}`-linear
combination `ξ` of `Λ` satisfies `‖W̃(ξ)‖ ≤ θ`. -/
def IsThetaDissociated {n M : ℕ} [NeZero M] (W : Vec n M → ℝ) (θ : ℝ)
    (Λ : Finset (Vec n M)) : Prop :=
  ∀ ε : Vec n M → ℤ, (∀ γ ∈ Λ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) →
    (∃ γ ∈ Λ, ε γ ≠ 0) → ‖fourier W (∑ γ ∈ Λ, ε γ • γ)‖ ≤ θ

/-- Helper: Jensen inequality for `Real.log` on a finite average in 4 lines via `log x ≤ x - 1`. -/
lemma avg_log_le_log_avg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {P : ι → ℝ}
    (hP : ∀ x ∈ s, 0 < P x) :
    (1 / (s.card : ℝ)) * ∑ x ∈ s, Real.log (P x) ≤
      Real.log ((1 / (s.card : ℝ)) * ∑ x ∈ s, P x) := by
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  set M := (1 / (s.card : ℝ)) * ∑ x ∈ s, P x
  have hM_pos : 0 < M := mul_pos (by positivity) (sum_pos hP hs)
  have hpt : ∀ x ∈ s, Real.log (P x) - Real.log M ≤ P x / M - 1 := by
    intro x hx
    rw [← Real.log_div (hP x hx).ne' hM_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hP x hx) hM_pos)
  have hsum := sum_le_sum hpt
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_sub_distrib, ← sum_div, sum_const,
    nsmul_eq_mul, mul_one] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (s.card : ℝ))
  have hlhs : (1 / (s.card : ℝ)) * ((∑ x ∈ s, Real.log (P x)) - (s.card : ℝ) * Real.log M) =
      (1 / (s.card : ℝ)) * ∑ x ∈ s, Real.log (P x) - Real.log M := by
    rw [mul_sub, ← mul_assoc, one_div_mul_cancel hs_pos.ne', one_mul]
  have hrhs : (1 / (s.card : ℝ)) * ((∑ x ∈ s, P x) / M - (s.card : ℝ)) = 0 := by
    rw [mul_sub, one_div_mul_cancel hs_pos.ne', ← mul_div_assoc, div_self hM_pos.ne', sub_self]
  linarith

/-- Helper: `z.re` expansion into `z` and `conj z`. -/
lemma ofReal_re_eq (z : ℂ) :
    ((z.re : ℝ) : ℂ) = (1 / 2 : ℂ) * z + (1 / 2 : ℂ) * starRingEnd ℂ z := by
  apply Complex.ext
  · simp; ring
  · simp

/-- Lemma 2.6 Step 2a (8-line smoothed Riesz-product local Chang size bound):
no `(5/4)^{-q}`-dissociated subset `Λ ⊆ Δ` has cardinality `q = ⌊16 ln(5 / (2 τ))⌋ + 1`. -/
lemma lemma_2_6_step2_riesz_bound {n M : ℕ} [NeZero M]
    {T₀ R' : Finset (Vec n M)} (hT₀_sub : T₀ ⊆ R') (hT₀_ne : T₀.Nonempty)
    {Rp_card : ℕ} (hRp_pos : (0 : ℝ) < (Rp_card : ℝ))
    (hRp_lt : (Rp_card : ℝ) < (5 / 4 : ℝ) * (R'.card : ℝ))
    {W : Vec n M → ℝ} (hW_nn : ∀ x, 0 ≤ W x) (hW_sum : ∑ x : Vec n M, W x = 1)
    (hW_flat : ∀ x ∈ R', W x = 1 / (Rp_card : ℝ))
    {Λ : Finset (Vec n M)}
    (hΛ_large : ∀ γ ∈ Λ, (1 / 2 : ℝ) ≤ ‖fourier (indProb T₀) γ‖)
    (hΛ_diss : IsThetaDissociated W ((5 / 4 : ℝ) ^ (-(Λ.card : ℤ))) Λ) :
    Λ.card ≤ Nat.floor (16 * Real.log (5 / (2 * ((T₀.card : ℝ) / (R'.card : ℝ))))) := by
  classical
  set τ := (T₀.card : ℝ) / (R'.card : ℝ)
  set q := Λ.card
  set θ : ℝ := (5 / 4 : ℝ) ^ (-(q : ℤ))
  have hT₀_pos : (0 : ℝ) < (T₀.card : ℝ) := Nat.cast_pos.mpr hT₀_ne.card_pos
  have hR'_pos : (0 : ℝ) < (R'.card : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hT₀_ne.card_pos (card_le_card hT₀_sub))
  have hτ_pos : 0 < τ := div_pos hT₀_pos hR'_pos
  have hτ_le1 : τ ≤ 1 := by
    dsimp only [τ]; rw [div_le_one hR'_pos]; exact_mod_cast card_le_card hT₀_sub
  -- Phase alignment `ω γ = μ̃_{T₀}(γ) / ‖μ̃_{T₀}(γ)‖` and `u γ x = (1 / 4) Re(ω γ * χ_γ(x))`.
  let ω : Vec n M → ℂ := fun γ => fourier (indProb T₀) γ / (‖fourier (indProb T₀) γ‖ : ℂ)
  let u : Vec n M → Vec n M → ℝ := fun γ x => (1 / 4 : ℝ) * (ω γ * char γ x).re
  let P : Vec n M → ℝ := fun x => ∏ γ ∈ Λ, (1 + u γ x)
  have hω_norm : ∀ γ ∈ Λ, ‖ω γ‖ = 1 := by
    intro γ hγ
    have hpos : 0 < ‖fourier (indProb T₀) γ‖ := lt_of_lt_of_le (by norm_num) (hΛ_large γ hγ)
    dsimp only [ω]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
  have hu_bdd : ∀ γ ∈ Λ, ∀ x : Vec n M, |u γ x| ≤ 1 / 4 := by
    intro γ hγ x
    dsimp only [u]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hre : |(ω γ * char γ x).re| ≤ ‖ω γ * char γ x‖ := Complex.abs_re_le_norm _
    rw [norm_mul, hω_norm γ hγ, norm_char, mul_one] at hre
    linarith
  have h1u_pos : ∀ γ ∈ Λ, ∀ x : Vec n M, 0 < 1 + u γ x := by
    intro γ hγ x
    have hlo := (abs_le.mp (hu_bdd γ hγ x)).left
    linarith
  have hP_pos : ∀ x : Vec n M, 0 < P x := fun x => prod_pos fun γ hγ => h1u_pos γ hγ x
  -- Lower bound on `𝔼_{x ∈ T₀}[u γ x] = (1 / 4) * ‖μ̃_{T₀}(γ)‖ ≥ 1 / 8`.
  have hu_avg : ∀ γ ∈ Λ, (1 / 8 : ℝ) ≤ (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, u γ x := by
    intro γ hγ
    have hpos : 0 < ‖fourier (indProb T₀) γ‖ := lt_of_lt_of_le (by norm_num) (hΛ_large γ hγ)
    have hconj_T₀ :
        (1 / (T₀.card : ℂ)) * ∑ x ∈ T₀, char γ x = starRingEnd ℂ (fourier (indProb T₀) γ) := by
      dsimp only [fourier, indProb]
      rw [map_sum, mul_sum]
      calc
        ∑ x ∈ T₀, (1 / (T₀.card : ℂ)) * char γ x
          = ∑ x : Vec n M, if x ∈ T₀ then (1 / (T₀.card : ℂ)) * char γ x else 0 := by
              simp only [sum_ite, filter_univ_mem, sum_const_zero, add_zero]
        _ = ∑ x : Vec n M, starRingEnd ℂ ((if x ∈ T₀ then 1 / (T₀.card : ℝ) else 0 : ℝ) *
              starRingEnd ℂ (char γ x)) := by
              refine sum_congr rfl fun x _ => ?_
              split_ifs <;> simp
    have hsum_re :
        (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, (ω γ * char γ x).re = ‖fourier (indProb T₀) γ‖ := by
      have hc : (1 / (T₀.card : ℂ)) * ∑ x ∈ T₀, (ω γ * char γ x) =
          ((‖fourier (indProb T₀) γ‖ : ℝ) : ℂ) := by
        rw [← mul_sum, mul_left_comm, hconj_T₀]
        dsimp only [ω]
        rw [div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
        have hne : ((‖fourier (indProb T₀) γ‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hpos.ne'
        push_cast
        exact mul_div_cancel_right₀ _ hne
      have hre := congrArg Complex.re hc
      rw [Complex.ofReal_re] at hre
      have hlhs : ((1 / (T₀.card : ℂ)) * ∑ x ∈ T₀, (ω γ * char γ x)).re =
          (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, (ω γ * char γ x).re := by
        have hcoef : (1 / (T₀.card : ℂ)) = (((1 / (T₀.card : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
        rw [hcoef, Complex.re_ofReal_mul, Complex.re_sum]
      rwa [hlhs] at hre
    have heq : (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, u γ x = (1 / 4 : ℝ) * ‖fourier (indProb T₀) γ‖ := by
      dsimp only [u]
      rw [← mul_sum, mul_left_comm, hsum_re]
    rw [heq]
    linarith [hΛ_large γ hγ]
  -- Lower bound `q / 16 ≤ 𝔼_{x ∈ T₀}[log P x]` via `log_one_add_ge_sub_sq`.
  have hlog_lb : (q : ℝ) / 16 ≤ (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, Real.log (P x) := by
    have hpt : ∀ x ∈ T₀, ∑ γ ∈ Λ, (u γ x - (u γ x) ^ 2) ≤ Real.log (P x) := by
      intro x _
      dsimp only [P]
      rw [Real.log_prod (fun γ hγ => (h1u_pos γ hγ x).ne')]
      refine sum_le_sum fun γ hγ => ?_
      have hb := abs_le.mp (hu_bdd γ hγ x)
      exact log_one_add_ge_sub_sq hb.left hb.right
    calc
      (q : ℝ) / 16 = ∑ _γ ∈ Λ, (1 / 16 : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; dsimp only [q]; ring
      _ ≤ ∑ γ ∈ Λ, ((1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, (u γ x - (u γ x) ^ 2)) := by
          refine sum_le_sum fun γ hγ => ?_
          rw [sum_sub_distrib, mul_sub]
          have hsq : (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, (u γ x) ^ 2 ≤ 1 / 16 := by
            calc
              (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, (u γ x) ^ 2
                ≤ (1 / (T₀.card : ℝ)) * ∑ _x ∈ T₀, (1 / 16 : ℝ) := by
                    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
                    have hb := abs_le.mp (hu_bdd γ hγ x)
                    nlinarith [hb.left, hb.right]
              _ = 1 / 16 := by
                    rw [sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hT₀_pos.ne',
                      one_mul]
          linarith [hu_avg γ hγ]
      _ = (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, ∑ γ ∈ Λ, (u γ x - (u γ x) ^ 2) := by
          rw [← mul_sum, sum_comm]
      _ ≤ (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, Real.log (P x) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hpt) (by positivity)
  -- Upper bound `∑ x, W x * P x < 2` by expanding `P` into `3^q` characters and using `hΛ_diss`.
  have hWP_lt2 : ∑ x : Vec n M, W x * P x < 2 := by
    let sv : Fin 3 → ℤ := fun k => if k.val = 0 then -1 else if k.val = 1 then 0 else 1
    let c : Vec n M → Fin 3 → ℂ := fun γ k =>
      if k.val = 0 then (1 / 8 : ℂ) * starRingEnd ℂ (ω γ)
      else if k.val = 1 then 1
      else (1 / 8 : ℂ) * ω γ
    have hfac : ∀ γ ∈ Λ, ∀ x : Vec n M,
        ((1 + u γ x : ℝ) : ℂ) = ∑ k : Fin 3, c γ k * char (sv k • γ) x := by
      intro γ _ x
      rw [Fin.sum_univ_three]
      dsimp only [u, c, sv]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ite_true,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        ite_false, zero_smul, one_smul, neg_smul, char_zero_left, char_neg_left, mul_one]
      push_cast
      rw [ofReal_re_eq (ω γ * char γ x), map_mul]
      ring
    have hP_exp : ∀ x : Vec n M,
        ((P x : ℝ) : ℂ) = ∑ ε : Λ → Fin 3,
          (∏ γ : Λ, c γ.val (ε γ)) * char (∑ γ : Λ, sv (ε γ) • γ.val) x := by
      intro x
      dsimp only [P]
      rw [Complex.ofReal_prod, ← prod_coe_sort Λ (fun γ => ((1 + u γ x : ℝ) : ℂ))]
      calc
        ∏ γ : Λ, ((1 + u γ.val x : ℝ) : ℂ)
          = ∏ γ : Λ, ∑ k : Fin 3, c γ.val k * char (sv k • γ.val) x :=
              prod_congr rfl fun γ _ => hfac γ.val γ.property x
        _ = ∑ ε : Λ → Fin 3, ∏ γ : Λ, (c γ.val (ε γ) * char (sv (ε γ) • γ.val) x) :=
              Fintype.prod_sum (fun (γ : Λ) (k : Fin 3) => c γ.val k * char (sv k • γ.val) x)
        _ = ∑ ε : Λ → Fin 3, (∏ γ : Λ, c γ.val (ε γ)) * char (∑ γ : Λ, sv (ε γ) • γ.val) x := by
              refine sum_congr rfl fun ε _ => ?_
              rw [prod_mul_distrib, char_sum_left]
    have hsum_C :
        ((∑ x : Vec n M, W x * P x : ℝ) : ℂ) =
          ∑ ε : Λ → Fin 3,
            (∏ γ : Λ, c γ.val (ε γ)) * fourier W (-(∑ γ : Λ, sv (ε γ) • γ.val)) := by
      rw [Complex.ofReal_sum]
      calc
        ∑ x : Vec n M, ((W x * P x : ℝ) : ℂ)
          = ∑ x : Vec n M, (W x : ℂ) * ∑ ε : Λ → Fin 3,
              (∏ γ : Λ, c γ.val (ε γ)) * char (∑ γ : Λ, sv (ε γ) • γ.val) x := by
              refine sum_congr rfl fun x _ => by rw [Complex.ofReal_mul, hP_exp x]
        _ = ∑ ε : Λ → Fin 3, ∑ x : Vec n M,
              (W x : ℂ) * ((∏ γ : Λ, c γ.val (ε γ)) * char (∑ γ : Λ, sv (ε γ) • γ.val) x) := by
              simp_rw [mul_sum]; rw [sum_comm]
        _ = ∑ ε : Λ → Fin 3,
              (∏ γ : Λ, c γ.val (ε γ)) * fourier W (-(∑ γ : Λ, sv (ε γ) • γ.val)) := by
              refine sum_congr rfl fun ε _ => ?_
              dsimp only [fourier]
              rw [mul_sum]
              refine sum_congr rfl fun x _ => ?_
              rw [char_neg_left, Complex.conj_conj]; ring
    let ε0 : Λ → Fin 3 := fun _ => 1
    have hε0_val : (∏ γ : Λ, c γ.val (ε0 γ)) * fourier W (-(∑ γ : Λ, sv (ε0 γ) • γ.val)) = 1 := by
      have hprod1 : ∏ γ : Λ, c γ.val (ε0 γ) = 1 := by
        refine prod_eq_one fun γ _ => ?_
        dsimp only [c, ε0]; simp only [Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true]
      have hsum0 : ∑ γ : Λ, sv (ε0 γ) • γ.val = 0 := by
        refine sum_eq_zero fun γ _ => ?_
        dsimp only [sv, ε0]
        simp only [Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true, zero_smul]
      rw [hprod1, hsum0, neg_zero, fourier_zero, hW_sum, one_mul, Complex.ofReal_one]
    have hnorm_sum_c : ∑ ε : Λ → Fin 3, ‖∏ γ : Λ, c γ.val (ε γ)‖ = (5 / 4 : ℝ) ^ q := by
      calc
        ∑ ε : Λ → Fin 3, ‖∏ γ : Λ, c γ.val (ε γ)‖
          = ∑ ε : Λ → Fin 3, ∏ γ : Λ, ‖c γ.val (ε γ)‖ :=
              sum_congr rfl fun ε _ => norm_prod _ _
        _ = ∏ γ : Λ, ∑ k : Fin 3, ‖c γ.val k‖ :=
              (Fintype.prod_sum (fun (γ : Λ) (k : Fin 3) => ‖c γ.val k‖)).symm
        _ = ∏ _γ : Λ, (5 / 4 : ℝ) := by
              refine prod_congr rfl fun γ _ => ?_
              rw [Fin.sum_univ_three]
              dsimp only [c]
              simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ite_true,
                show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
                show (2 : ℕ) ≠ 1 by decide, ite_false, norm_mul, RCLike.norm_conj,
                hω_norm γ.val γ.property, mul_one, norm_one]
              norm_num
        _ = (5 / 4 : ℝ) ^ q := by rw [prod_const, card_univ, Fintype.card_coe]
    have hbound_C : ‖((∑ x : Vec n M, W x * P x : ℝ) : ℂ)‖ ≤ 1 + θ * ((5 / 4 : ℝ) ^ q - 1) := by
      rw [hsum_C, ← add_sum_erase univ _ (mem_univ ε0), hε0_val]
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      refine add_le_add le_rfl ?_
      have hterm_le : ∀ ε ∈ univ.erase ε0,
          ‖(∏ γ : Λ, c γ.val (ε γ)) * fourier W (-(∑ γ : Λ, sv (ε γ) • γ.val))‖ ≤
            θ * ‖∏ γ : Λ, c γ.val (ε γ)‖ := by
        intro ε hε
        rw [norm_mul, fourier_neg_freq, RCLike.norm_conj, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        let extε : Vec n M → ℤ := fun γ => if h : γ ∈ Λ then sv (ε ⟨γ, h⟩) else 0
        have hext_vals : ∀ γ ∈ Λ, extε γ = -1 ∨ extε γ = 0 ∨ extε γ = 1 := by
          intro γ hγ
          dsimp only [extε, sv]
          simp only [hγ, dite_true]
          split_ifs
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have hext_nz : ∃ γ ∈ Λ, extε γ ≠ 0 := by
          have hne : ε ≠ ε0 := (mem_erase.mp hε).left
          have hex : ∃ γ : Λ, ε γ ≠ 1 := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          obtain ⟨γ, hγne⟩ := hex
          refine ⟨γ.val, γ.property, ?_⟩
          dsimp only [extε, sv]
          simp only [γ.property, dite_true]
          have h1 : (ε γ).val ≠ 1 := fun h => hγne (Fin.ext h)
          simp only [h1, ite_false]
          split_ifs <;> decide
        have hsum_eq : ∑ γ : Λ, sv (ε γ) • γ.val = ∑ γ ∈ Λ, extε γ • γ := by
          rw [← sum_coe_sort Λ (fun γ => extε γ • γ)]
          refine sum_congr rfl fun γ _ => ?_
          dsimp only [extε]; simp only [γ.property, dite_true]
        rw [hsum_eq]
        exact hΛ_diss extε hext_vals hext_nz
      calc
        ‖∑ ε ∈ univ.erase ε0,
            (∏ γ : Λ, c γ.val (ε γ)) * fourier W (-(∑ γ : Λ, sv (ε γ) • γ.val))‖
          ≤ ∑ ε ∈ univ.erase ε0,
              ‖(∏ γ : Λ, c γ.val (ε γ)) * fourier W (-(∑ γ : Λ, sv (ε γ) • γ.val))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ ε ∈ univ.erase ε0, θ * ‖∏ γ : Λ, c γ.val (ε γ)‖ := sum_le_sum hterm_le
        _ = θ * ∑ ε ∈ univ.erase ε0, ‖∏ γ : Λ, c γ.val (ε γ)‖ := (mul_sum ..).symm
        _ = θ * ((5 / 4 : ℝ) ^ q - 1) := by
            congr 1
            have h0norm : ‖∏ γ : Λ, c γ.val (ε0 γ)‖ = 1 := by
              have hprod1 : ∏ γ : Λ, c γ.val (ε0 γ) = 1 := prod_eq_one fun γ _ => by
                dsimp only [c, ε0]
                simp only [Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true]
              rw [hprod1, norm_one]
            have hsplit := add_sum_erase univ (fun ε : Λ → Fin 3 => ‖∏ γ : Λ, c γ.val (ε γ)‖)
              (mem_univ ε0)
            rw [hnorm_sum_c, h0norm] at hsplit
            linarith
    have hWP_nn : 0 ≤ ∑ x : Vec n M, W x * P x :=
      sum_nonneg fun x _ => mul_nonneg (hW_nn x) (hP_pos x).le
    rw [Complex.norm_real, Real.norm_of_nonneg hWP_nn] at hbound_C
    have hθ_cancel : θ * (5 / 4 : ℝ) ^ q = 1 := by
      dsimp only [θ]
      rw [← zpow_natCast (5 / 4 : ℝ) q, ← zpow_add₀ (by norm_num : (5 / 4 : ℝ) ≠ 0),
        neg_add_cancel, zpow_zero]
    have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
    linarith [mul_sub θ ((5 / 4 : ℝ) ^ q) 1]
  -- Compare `𝔼_{x ∈ T₀}[P x] < 5 / (2 * τ)` with `q / 16 ≤ log (𝔼_{x ∈ T₀}[P x])`.
  have hEP_lt : (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, P x < 5 / (2 * τ) := by
    have hsub : ∑ x ∈ T₀, W x * P x ≤ ∑ x : Vec n M, W x * P x :=
      sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hW_nn x) (hP_pos x).le
    have hflat_sum : ∑ x ∈ T₀, W x * P x = (1 / (Rp_card : ℝ)) * ∑ x ∈ T₀, P x := by
      rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      rw [hW_flat x (hT₀_sub hx)]
    have hT₀_P_lt : ∑ x ∈ T₀, P x < 2 * (Rp_card : ℝ) := by
      have h1 : (1 / (Rp_card : ℝ)) * ∑ x ∈ T₀, P x < 2 := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 hRp_pos
      rw [← mul_assoc, mul_one_div_cancel hRp_pos.ne', one_mul] at h2
      linarith
    calc
      (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, P x
        < (1 / (T₀.card : ℝ)) * (2 * (Rp_card : ℝ)) :=
          mul_lt_mul_of_pos_left hT₀_P_lt (by positivity)
      _ < (1 / (T₀.card : ℝ)) * (2 * ((5 / 4 : ℝ) * (R'.card : ℝ))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hRp_lt (by norm_num)) (by positivity)
      _ = 5 / (2 * τ) := by
          dsimp only [τ]; field_simp [hT₀_pos.ne', hR'_pos.ne']; ring
  have hEP_pos : 0 < (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, P x :=
    mul_pos (by positivity) (sum_pos (fun x _ => hP_pos x) hT₀_ne)
  have hlog_lt : (q : ℝ) / 16 < Real.log (5 / (2 * τ)) :=
    hlog_lb.trans_lt ((avg_log_le_log_avg hT₀_ne (fun x _ => hP_pos x)).trans_lt
      (Real.log_lt_log hEP_pos hEP_lt))
  have hq_lt : (q : ℝ) < 16 * Real.log (5 / (2 * τ)) := by linarith
  exact Nat.le_floor hq_lt.le

/-- Helper for Lemma 2.6 Step 2b: shift estimate `‖1 - χ_ξ(x)‖ * ‖μ̃_{B₁}(ξ)‖ ≤ 1 / 32` for
`x ∈ bohr Γ_R ρ_new` with `ρ_new ≤ ρ_B1 / (32 * 200 * max 1 |Γ_R|)`. -/
lemma norm_one_sub_char_mul_fourier_bohr_le {n M : ℕ} [NeZero M]
    {Γ_R : Finset (Vec n M)} {ρ_B1 ρ_new : ℝ} (hregB1 : IsRegularBohr Γ_R ρ_B1)
    (hρ_new_pos : 0 < ρ_new)
    (hρ_new_B1 : ρ_new ≤ ρ_B1 / (32 * 200 * max (1 : ℝ) (Γ_R.card : ℝ)))
    (ξ : Vec n M) {x : Vec n M} (hx : x ∈ bohr Γ_R ρ_new) :
    ‖1 - char ξ x‖ * ‖fourier (indProb (bohr Γ_R ρ_B1)) ξ‖ ≤ 1 / 32 := by
  set B₁ := bohr Γ_R ρ_B1
  set d : ℝ := (Γ_R.card : ℝ)
  set D : ℝ := max (1 : ℝ) d
  obtain ⟨hD_ge1, hd_le_D, hD_pos⟩ := max_one_card_bounds Γ_R
  obtain ⟨hB₁_ne, hB₁_pos⟩ := bohr_nonempty_and_card_pos Γ_R hregB1.left.le
  set η_x : ℝ := ρ_new / ρ_B1
  have hη_nn : 0 ≤ η_x := div_nonneg hρ_new_pos.le hregB1.left.le
  have hη_hi : η_x ≤ 1 / (32 * 200 * D) := by
    dsimp only [η_x]; rw [div_le_iff₀ hregB1.left]
    exact hρ_new_B1.trans_eq (by ring)
  have hη_reg : η_x ≤ 1 / (100 * D) := hη_hi.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  have hx_neg : -x ∈ bohr Γ_R (η_x * ρ_B1) := by
    rw [div_mul_cancel₀ _ hregB1.left.ne']
    exact neg_mem_bohr hx
  have hmul_eq : (1 - char ξ x) * fourier (indProb B₁) ξ =
      ∑ u : Vec n M, ((indProb B₁ u - indProb B₁ (u + x) : ℝ) : ℂ) *
        starRingEnd ℂ (char ξ u) := by
    have hshift : char ξ x * fourier (indProb B₁) ξ =
        ∑ u : Vec n M, (indProb B₁ (u + x) : ℂ) * starRingEnd ℂ (char ξ u) := by
      dsimp only [fourier]
      rw [mul_sum]
      refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => ?_
      change char ξ x * ((indProb B₁ y : ℂ) * starRingEnd ℂ (char ξ y)) =
        (indProb B₁ ((y - x) + x) : ℂ) * starRingEnd ℂ (char ξ (y - x))
      rw [sub_add_cancel, char_sub_right, map_mul, Complex.conj_conj]
      ring
    rw [sub_mul, one_mul, hshift]
    dsimp only [fourier]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun u _ => by push_cast; ring
  rw [← norm_mul, hmul_eq]
  calc
    ‖∑ u : Vec n M, ((indProb B₁ u - indProb B₁ (u + x) : ℝ) : ℂ) *
        starRingEnd ℂ (char ξ u)‖
      ≤ ∑ u : Vec n M, ‖((indProb B₁ u - indProb B₁ (u + x) : ℝ) : ℂ) *
          starRingEnd ℂ (char ξ u)‖ := norm_sum_le _ _
    _ = (1 / (B₁.card : ℝ)) * ∑ u : Vec n M,
          |(if u ∈ B₁ then (1 : ℝ) else 0) - (if u - (-x) ∈ B₁ then 1 else 0)| := by
        rw [mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj, norm_char, mul_one,
          sub_neg_eq_add]
        dsimp only [indProb]
        have hrew : (if u ∈ B₁ then 1 / (B₁.card : ℝ) else 0) -
            (if u + x ∈ B₁ then 1 / (B₁.card : ℝ) else 0) =
            (1 / (B₁.card : ℝ)) *
              ((if u ∈ B₁ then (1 : ℝ) else 0) - (if u + x ∈ B₁ then 1 else 0)) := by
          split_ifs <;> ring
        rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (B₁.card : ℝ))]
    _ ≤ (1 / (B₁.card : ℝ)) * (200 * d * η_x * (B₁.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (card_bohr_symmDiff_le hregB1 hη_nn hη_reg hx_neg)
          (by positivity)
    _ = 200 * d * η_x := by
        have hc : (1 / (B₁.card : ℝ)) * (B₁.card : ℝ) = 1 := one_div_mul_cancel hB₁_pos.ne'
        linear_combination (200 * d * η_x) * hc
    _ ≤ 200 * d * (1 / (32 * 200 * D)) := mul_le_mul_of_nonneg_left hη_hi (by positivity)
    _ = (d / D) * (1 / 32) := by field_simp [hD_pos.ne']
    _ ≤ 1 * (1 / 32) :=
        mul_le_mul_of_nonneg_right ((div_le_one hD_pos).mpr hd_le_D) (by norm_num)
    _ = 1 / 32 := one_mul _

/-- Lemma 2.6 Step 2b: maximal `θ`-dissociated subset `Λ ⊆ Δ` + character flatness
`‖μ̃_{B_new}(γ)‖ > 3 / 4` on `Δ`. -/
lemma lemma_2_6_step2_maximal_chang {n M : ℕ} [NeZero M]
    {Γ_R : Finset (Vec n M)} {ρ_R' ρ_B1 : ℝ}
    (hregR' : IsRegularBohr Γ_R ρ_R') (hregB1 : IsRegularBohr Γ_R ρ_B1)
    {T₀ : Finset (Vec n M)} (hT₀_sub : T₀ ⊆ bohr Γ_R ρ_R') (hT₀_ne : T₀.Nonempty)
    (hρB1_hi : ρ_B1 ≤
      (1 / (8 * ((Nat.floor (16 * Real.log (5 / (2 * ((T₀.card : ℝ) /
        ((bohr Γ_R ρ_R').card : ℝ))))) + 1 : ℕ) : ℝ) *
        200 * max (1 : ℝ) (Γ_R.card : ℝ))) * ρ_R')
    {ρ_cap : ℝ} (hρ_cap_pos : 0 < ρ_cap) :
    let R' := bohr Γ_R ρ_R'
    let τ := (T₀.card : ℝ) / (R'.card : ℝ)
    let Rmax := Nat.floor (16 * Real.log (5 / (2 * τ)))
    let Δ : Finset (Vec n M) := by
      classical exact univ.filter fun γ => (1 / 2 : ℝ) ≤ ‖fourier (indProb T₀) γ‖
    ∃ (Λ : Finset (Vec n M)) (ρ_new : ℝ),
      Λ ⊆ Δ ∧ Λ.card ≤ Rmax ∧
      IsRegularBohr (Γ_R ∪ Λ) ρ_new ∧
      (1 / 2 : ℝ) * min (ρ_B1 / (32 * 200 * max (1 : ℝ) (Γ_R.card : ℝ)))
        (min (1 / (64 * max (1 : ℝ) (Λ.card : ℝ))) ρ_cap) ≤ ρ_new ∧
      ρ_new ≤ min (ρ_B1 / (32 * 200 * max (1 : ℝ) (Γ_R.card : ℝ)))
        (min (1 / (64 * max (1 : ℝ) (Λ.card : ℝ))) ρ_cap) ∧
      ∀ γ ∈ Δ, (3 / 4 : ℝ) < ‖fourier (indProb (bohr (Γ_R ∪ Λ) ρ_new)) γ‖ := by
  classical
  dsimp only
  set R' := bohr Γ_R ρ_R'
  set B₁ := bohr Γ_R ρ_B1
  set τ := (T₀.card : ℝ) / (R'.card : ℝ)
  set Rmax := Nat.floor (16 * Real.log (5 / (2 * τ)))
  set q := Rmax + 1
  set Δ : Finset (Vec n M) := univ.filter fun γ => (1 / 2 : ℝ) ≤ ‖fourier (indProb T₀) γ‖
  set d : ℝ := (Γ_R.card : ℝ)
  set D : ℝ := max (1 : ℝ) d
  obtain ⟨hD_ge1, hd_le_D, hD_pos⟩ := max_one_card_bounds Γ_R
  obtain ⟨hR'_ne, hR'_pos⟩ := bohr_nonempty_and_card_pos Γ_R hregR'.left.le
  obtain ⟨hB₁_ne, hB₁_pos⟩ := bohr_nonempty_and_card_pos Γ_R hregB1.left.le
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  set Rp := bohr Γ_R (ρ_R' + (2 * q : ℕ) * ρ_B1)
  obtain ⟨hRp_ne, hRp_pos⟩ := bohr_nonempty_and_card_pos Γ_R
    (add_nonneg hregR'.left.le (mul_nonneg (Nat.cast_nonneg _) hregB1.left.le))
  have hRp_lt : (Rp.card : ℝ) < (5 / 4 : ℝ) * (R'.card : ℝ) := by
    refine regularBohr_card_add_lt_five_fourth hregR' hregB1.left (c := ((2 * q : ℕ) : ℝ))
      (by positivity) ?_
    rw [show ((2 * q : ℕ) : ℝ) = 2 * (q : ℝ) by push_cast; ring]
    calc
      2 * (q : ℝ) * ρ_B1
        ≤ 2 * (q : ℝ) * ((1 / (8 * (q : ℝ) * 200 * D)) * ρ_R') :=
          mul_le_mul_of_nonneg_left hρB1_hi (by positivity)
      _ = (1 / (4 * 200 * D)) * ρ_R' := by field_simp [hq_pos.ne', hD_pos.ne']; ring
  set W := convG (indProb Rp) (convPow (indProb B₁) (2 * q))
  obtain ⟨hW_nn, hW_sum, hW_flat, hW_fourier⟩ :=
    smoothed_W_props (Γ_R := Γ_R) hregR'.left.le hregB1.left.le q
  set θ : ℝ := (5 / 4 : ℝ) ^ (-(q : ℤ))
  -- Choose a maximum-cardinality `θ`-dissociated subset `Λ ⊆ Δ`.
  set candSets := Δ.powerset.filter (IsThetaDissociated W θ)
  have hcand_ne : candSets.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    intro ε _ ⟨γ, hγ, _⟩; exact (notMem_empty γ hγ).elim
  obtain ⟨Λ, hΛ_mem, hΛ_max⟩ := exists_max_image candSets Finset.card hcand_ne
  have hΛ_sub : Λ ⊆ Δ := mem_powerset.mp (mem_filter.mp hΛ_mem).left
  have hΛ_diss : IsThetaDissociated W θ Λ := (mem_filter.mp hΛ_mem).right
  -- Show `Λ.card ≤ Rmax`: if `q ≤ Λ.card`, extract a size-`q` subset and contradict Step 2a!
  have hΛ_card_le : Λ.card ≤ Rmax := by
    by_contra hgt
    have hq_le : q ≤ Λ.card := by omega
    obtain ⟨Λ₀, hΛ₀_sub, hΛ₀_card⟩ := exists_subset_card_eq hq_le
    have hΛ₀_large : ∀ γ ∈ Λ₀, (1 / 2 : ℝ) ≤ ‖fourier (indProb T₀) γ‖ := fun γ hγ =>
      (mem_filter.mp (hΛ_sub (hΛ₀_sub hγ))).right
    have hΛ₀_diss : IsThetaDissociated W ((5 / 4 : ℝ) ^ (-(Λ₀.card : ℤ))) Λ₀ := by
      rw [hΛ₀_card]
      intro ε hε_vals hε_nz
      let extε : Vec n M → ℤ := fun γ => if γ ∈ Λ₀ then ε γ else 0
      have hext_vals : ∀ γ ∈ Λ, extε γ = -1 ∨ extε γ = 0 ∨ extε γ = 1 := by
        intro γ _
        dsimp only [extε]; split_ifs with h
        · exact hε_vals γ h
        · exact Or.inr (Or.inl rfl)
      have hext_nz : ∃ γ ∈ Λ, extε γ ≠ 0 := by
        obtain ⟨γ, hγ, hnz⟩ := hε_nz
        exact ⟨γ, hΛ₀_sub hγ, by dsimp only [extε]; simp only [hγ, ite_true]; exact hnz⟩
      have hsum_eq : ∑ γ ∈ Λ₀, ε γ • γ = ∑ γ ∈ Λ, extε γ • γ := by
        calc
          ∑ γ ∈ Λ₀, ε γ • γ = ∑ γ ∈ Λ₀, extε γ • γ :=
              sum_congr rfl fun γ hγ => by dsimp only [extε]; simp only [hγ, ite_true]
          _ = ∑ γ ∈ Λ, extε γ • γ := by
              refine sum_subset hΛ₀_sub fun γ _ hnot => ?_
              dsimp only [extε]; simp only [hnot, ite_false, zero_smul]
      rw [hsum_eq]
      exact hΛ_diss extε hext_vals hext_nz
    have hle := lemma_2_6_step2_riesz_bound hT₀_sub hT₀_ne hRp_pos hRp_lt hW_nn hW_sum hW_flat
      hΛ₀_large hΛ₀_diss
    rw [hΛ₀_card] at hle
    change Rmax + 1 ≤ Rmax at hle
    omega
  -- Choose regular `ρ_new ∈ [ρ_cand / 2, ρ_cand]` for `Γ_R ∪ Λ`.
  set ρ_cand : ℝ :=
    min (ρ_B1 / (32 * 200 * D)) (min (1 / (64 * max (1 : ℝ) (Λ.card : ℝ))) ρ_cap)
  have hρ_cand_pos : 0 < ρ_cand := by
    dsimp only [ρ_cand]
    refine lt_min (div_pos hregB1.left (by positivity))
      (lt_min (div_pos zero_lt_one (by positivity)) hρ_cap_pos)
  have hρ_cand_le14 : ρ_cand ≤ 1 / 4 := by
    dsimp only [ρ_cand]
    refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    have hmax1 : (1 : ℝ) ≤ max (1 : ℝ) (Λ.card : ℝ) := le_max_left _ _
    linarith
  obtain ⟨ρ_new, ⟨hρ_lo, hρ_hi⟩, hreg_new⟩ :=
    exists_isRegularBohr (Γ_R ∪ Λ) hρ_cand_pos hρ_cand_le14
  have hρ_lo' : (1 / 2 : ℝ) * ρ_cand ≤ ρ_new := by linarith
  refine ⟨Λ, ρ_new, hΛ_sub, hΛ_card_le, hreg_new, hρ_lo', hρ_hi, ?_⟩
  -- Prove `‖μ̃_{B_new}(γ)‖ > 3 / 4` for all `γ ∈ Δ` via `‖1 - char γ x‖ < 1 / 4`.
  set B_new := bohr (Γ_R ∪ Λ) ρ_new
  have hB_new_ne : B_new.Nonempty := bohr_nonempty (Γ_R ∪ Λ) hreg_new.left.le
  have hB_new_pos : (0 : ℝ) < (B_new.card : ℝ) := Nat.cast_pos.mpr hB_new_ne.card_pos
  have hρ_new_B1 : ρ_new ≤ ρ_B1 / (32 * 200 * D) := hρ_hi.trans (min_le_left _ _)
  have hρ_new_Λ : ρ_new ≤ 1 / (64 * max (1 : ℝ) (Λ.card : ℝ)) :=
    hρ_hi.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hpi7 : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
  have hchar_lam : ∀ lam ∈ Λ, ∀ x ∈ B_new, ‖1 - char lam x‖ ≤ 2 * Real.pi * ρ_new := by
    intro lam hlam x hx
    have ht : torusNorm (innerG lam x) ≤ ρ_new :=
      (mem_bohr.mp hx) lam (mem_union_right Γ_R hlam)
    exact (norm_one_sub_char_le lam x).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  -- Shift estimate on `B₁` for any `x ∈ B_new`.
  have hshift_B1 : ∀ ξ : Vec n M, ∀ x ∈ B_new,
      ‖1 - char ξ x‖ * ‖fourier (indProb B₁) ξ‖ ≤ 1 / 32 := fun ξ x hx =>
    norm_one_sub_char_mul_fourier_bohr_le hregB1 hreg_new.left hρ_new_B1 ξ
      (bohr_antitone subset_union_left ρ_new hx)
  -- Pointwise bound `‖1 - char γ x‖ < 1 / 4` for all `γ ∈ Δ`, `x ∈ B_new`.
  have hchar_Δ : ∀ γ ∈ Δ, ∀ x ∈ B_new, ‖1 - char γ x‖ < 1 / 4 := by
    intro γ hγ x hx
    by_cases hγ0 : γ = 0
    · subst hγ0; rw [char_zero_left, sub_self, norm_zero]; norm_num
    · by_cases hγΛ : γ ∈ Λ
      · calc
          ‖1 - char γ x‖ ≤ 2 * Real.pi * ρ_new := hchar_lam γ hγΛ x hx
          _ ≤ 2 * Real.pi * (1 / (64 * max (1 : ℝ) (Λ.card : ℝ))) :=
              mul_le_mul_of_nonneg_left hρ_new_Λ (by positivity)
          _ ≤ 2 * Real.pi * (1 / 64) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 64)]
              have h1 : (1 : ℝ) ≤ max (1 : ℝ) (Λ.card : ℝ) := le_max_left _ _
              linarith
          _ < 7 * (1 / 64) := mul_lt_mul_of_pos_right hpi7 (by norm_num)
          _ < 1 / 4 := by norm_num
      · -- By maximality of `Λ`, `insert γ Λ` is not `θ`-dissociated.
        have hnot_diss : ¬IsThetaDissociated W θ (insert γ Λ) := by
          intro hdiss
          have hins_mem : insert γ Λ ∈ candSets :=
            mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hγ hΛ_sub), hdiss⟩
          have hle := hΛ_max (insert γ Λ) hins_mem
          rw [card_insert_of_notMem hγΛ] at hle
          omega
        unfold IsThetaDissociated at hnot_diss
        push Not at hnot_diss
        obtain ⟨ε, hε_vals, hε_nz, hW_gt⟩ := hnot_diss
        have hεγ_nz : ε γ ≠ 0 := by
          intro h0
          have hvalsΛ : ∀ lam ∈ Λ, ε lam = -1 ∨ ε lam = 0 ∨ ε lam = 1 :=
            fun lam hlam => hε_vals lam (mem_insert_of_mem hlam)
          have hnzΛ : ∃ lam ∈ Λ, ε lam ≠ 0 := by
            obtain ⟨lam, hlam, hnz⟩ := hε_nz
            rcases mem_insert.mp hlam with rfl | hmem
            · exact (hnz h0).elim
            · exact ⟨lam, hmem, hnz⟩
          have hsum_eq : ∑ lam ∈ insert γ Λ, ε lam • lam = ∑ lam ∈ Λ, ε lam • lam := by
            rw [sum_insert hγΛ, h0, zero_smul, zero_add]
          rw [hsum_eq] at hW_gt
          linarith [hΛ_diss ε hvalsΛ hnzΛ]
        set ξ := ∑ lam ∈ insert γ Λ, ε lam • lam
        have hB1_gt : (4 / 5 : ℝ) < ‖fourier (indProb B₁) ξ‖ := by
          have hWf : ‖fourier W ξ‖ ≤ ‖fourier (indProb B₁) ξ‖ ^ (2 * q) := by
            rw [hW_fourier ξ, norm_mul, norm_pow]
            have hRp_ne' : Rp.Nonempty := hRp_ne
            exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
              (norm_fourier_indProb_le_one hRp_ne' ξ)
          have hpow_gt : ((4 / 5 : ℝ) ^ 2) ^ q < (‖fourier (indProb B₁) ξ‖ ^ 2) ^ q := by
            have hθ_gt : ((4 / 5 : ℝ) ^ 2) ^ q < θ := by
              dsimp only [θ]
              have hinv : (5 / 4 : ℝ) ^ (-(q : ℤ)) = ((4 / 5 : ℝ)) ^ q := by
                rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
              rw [hinv]
              exact pow_lt_pow_left₀ (by norm_num : (4 / 5 : ℝ) ^ 2 < 4 / 5) (by positivity)
                (Nat.succ_ne_zero _)
            have hrew : (‖fourier (indProb B₁) ξ‖ ^ 2) ^ q =
                ‖fourier (indProb B₁) ξ‖ ^ (2 * q) := by
              rw [← pow_mul]
            rw [hrew]
            exact hθ_gt.trans (hW_gt.trans_le hWf)
          have hsq_gt : (4 / 5 : ℝ) ^ 2 < ‖fourier (indProb B₁) ξ‖ ^ 2 :=
            lt_of_pow_lt_pow_left₀ q (sq_nonneg _) hpow_gt
          exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_gt
        have hξ_lt : ‖1 - char ξ x‖ < 5 / 128 := by
          have h1 := hshift_B1 ξ x hx
          have h2 : ‖1 - char ξ x‖ * (4 / 5 : ℝ) ≤ 1 / 32 := by
            calc
              ‖1 - char ξ x‖ * (4 / 5 : ℝ) ≤ ‖1 - char ξ x‖ * ‖fourier (indProb B₁) ξ‖ :=
                mul_le_mul_of_nonneg_left hB1_gt.le (norm_nonneg _)
              _ ≤ 1 / 32 := h1
          have hstrict : ‖1 - char ξ x‖ * (4 / 5 : ℝ) < 1 / 32 ∨ ‖1 - char ξ x‖ = 0 := by
            by_cases h0 : ‖1 - char ξ x‖ = 0
            · exact Or.inr h0
            · left
              have hpos : 0 < ‖1 - char ξ x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
              exact (mul_lt_mul_of_pos_left hB1_gt hpos).trans_le h1
          rcases hstrict with hlt | h0
          · linarith
          · rw [h0]; norm_num
        -- Solve `γ = ε γ • ξ - ∑ lam ∈ Λ, (ε γ * ε lam) • lam` and sum triangle inequalities.
        have hεγ_pm : ε γ = 1 ∨ ε γ = -1 := by
          rcases hε_vals γ (mem_insert_self γ Λ) with h | h | h
          · exact Or.inr h
          · exact (hεγ_nz h).elim
          · exact Or.inl h
        have hγ_decomp : γ = ε γ • ξ + ∑ lam ∈ Λ, (-(ε γ * ε lam)) • lam := by
          have hξ_def : ξ = ε γ • γ + ∑ lam ∈ Λ, ε lam • lam := sum_insert hγΛ
          rw [hξ_def, smul_add, Finset.smul_sum, add_assoc, ← sum_add_distrib]
          have hzero : ∑ lam ∈ Λ, (ε γ • (ε lam • lam) + (-(ε γ * ε lam)) • lam) = 0 := by
            refine sum_eq_zero fun lam _ => ?_
            rw [smul_smul, neg_smul, add_neg_cancel]
          rw [hzero, add_zero, smul_smul]
          rcases hεγ_pm with h1 | hm1
          · rw [h1]; norm_num
          · rw [hm1]; norm_num
        have hsum_tri : ∀ (S : Finset (Vec n M)) (f : Vec n M → Vec n M),
            ‖1 - char (∑ lam ∈ S, f lam) x‖ ≤ ∑ lam ∈ S, ‖1 - char (f lam) x‖ := by
          intro S f
          induction S using Finset.induction_on with
          | empty => simp only [sum_empty, char_zero_left, sub_self, norm_zero, le_rfl]
          | insert a s ha ih =>
            rw [sum_insert ha, sum_insert ha]
            exact (norm_one_sub_char_add (f a) (∑ lam ∈ s, f lam) x).trans
              (add_le_add le_rfl ih)
        have hεξ_eq : ‖1 - char (ε γ • ξ) x‖ = ‖1 - char ξ x‖ := by
          rcases hεγ_pm with h1 | hm1
          · rw [h1, one_smul]
          · rw [hm1, neg_smul, one_smul, norm_one_sub_char_neg]
        have hlam_bound : ∀ lam ∈ Λ,
            ‖1 - char ((-(ε γ * ε lam)) • lam) x‖ ≤ 2 * Real.pi * ρ_new := by
          intro lam hlam
          have hval : -(ε γ * ε lam) = -1 ∨ -(ε γ * ε lam) = 0 ∨ -(ε γ * ε lam) = 1 := by
            rcases hεγ_pm with hε1 | hε1 <;>
              rcases hε_vals lam (mem_insert_of_mem hlam) with h | h | h <;>
              simp [hε1, h]
          rcases hval with hm | h0 | h1
          · rw [hm, neg_smul, one_smul, norm_one_sub_char_neg]; exact hchar_lam lam hlam x hx
          · rw [h0, zero_smul, char_zero_left, sub_self, norm_zero]
            exact mul_nonneg (by positivity) hreg_new.left.le
          · rw [h1, one_smul]; exact hchar_lam lam hlam x hx
        have hΛ_sum_lt : (Λ.card : ℝ) * (2 * Real.pi * ρ_new) < 7 / 64 := by
          have h1 : (Λ.card : ℝ) * ρ_new ≤ 1 / 64 := by
            calc
              (Λ.card : ℝ) * ρ_new
                ≤ (Λ.card : ℝ) * (1 / (64 * max (1 : ℝ) (Λ.card : ℝ))) :=
                  mul_le_mul_of_nonneg_left hρ_new_Λ (Nat.cast_nonneg _)
              _ = ((Λ.card : ℝ) / max (1 : ℝ) (Λ.card : ℝ)) * (1 / 64) := by ring
              _ ≤ 1 * (1 / 64) := mul_le_mul_of_nonneg_right
                  ((div_le_one (by positivity)).mpr (le_max_right _ _)) (by norm_num)
              _ = 1 / 64 := one_mul _
          have h2 : (Λ.card : ℝ) * (2 * Real.pi * ρ_new) =
              (2 * Real.pi) * ((Λ.card : ℝ) * ρ_new) := by
            ring
          rw [h2]
          calc
            (2 * Real.pi) * ((Λ.card : ℝ) * ρ_new) ≤ (2 * Real.pi) * (1 / 64) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            _ < 7 * (1 / 64) := mul_lt_mul_of_pos_right hpi7 (by norm_num)
            _ = 7 / 64 := by ring
        calc
          ‖1 - char γ x‖
            = ‖1 - char (ε γ • ξ + ∑ lam ∈ Λ, (-(ε γ * ε lam)) • lam) x‖ := by rw [← hγ_decomp]
          _ ≤ ‖1 - char (ε γ • ξ) x‖ +
                ‖1 - char (∑ lam ∈ Λ, (-(ε γ * ε lam)) • lam) x‖ := norm_one_sub_char_add _ _ x
          _ ≤ ‖1 - char ξ x‖ + ∑ lam ∈ Λ, ‖1 - char ((-(ε γ * ε lam)) • lam) x‖ := by
                rw [hεξ_eq]; exact add_le_add le_rfl (hsum_tri Λ _)
          _ ≤ ‖1 - char ξ x‖ + ∑ _lam ∈ Λ, (2 * Real.pi * ρ_new) :=
                add_le_add le_rfl (sum_le_sum hlam_bound)
          _ = ‖1 - char ξ x‖ + (Λ.card : ℝ) * (2 * Real.pi * ρ_new) := by
                rw [sum_const, nsmul_eq_mul]
          _ < 5 / 128 + 7 / 64 := add_lt_add hξ_lt hΛ_sum_lt
          _ < 1 / 4 := by norm_num
  -- Average `‖1 - char γ x‖ < 1 / 4` over `x ∈ B_new` to get `‖μ̃_{B_new}(γ)‖ > 3 / 4`.
  intro γ hγ
  have h1_sub : ‖(1 : ℂ) - fourier (indProb B_new) γ‖ < 1 / 4 := by
    have hrew : (1 : ℂ) - fourier (indProb B_new) γ =
        (1 / (B_new.card : ℂ)) * ∑ x ∈ B_new, (1 - starRingEnd ℂ (char γ x)) := by
      have hf_eq : fourier (indProb B_new) γ =
          (1 / (B_new.card : ℂ)) * ∑ x ∈ B_new, starRingEnd ℂ (char γ x) := by
        dsimp only [fourier, indProb]
        rw [mul_sum]
        calc
          ∑ x : Vec n M, ((if x ∈ B_new then 1 / (B_new.card : ℝ) else 0 : ℝ) : ℂ) *
              starRingEnd ℂ (char γ x)
            = ∑ x : Vec n M, if x ∈ B_new then (1 / (B_new.card : ℂ)) * starRingEnd ℂ (char γ x)
                else 0 := by
                refine sum_congr rfl fun x _ => ?_; split_ifs <;> simp
          _ = ∑ x ∈ B_new, (1 / (B_new.card : ℂ)) * starRingEnd ℂ (char γ x) := by
                simp only [sum_ite, filter_univ_mem, sum_const_zero, add_zero]
      have hB_ne_C : (B_new.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB_new_ne.card_pos.ne'
      rw [hf_eq, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sub,
        one_div_mul_cancel hB_ne_C]
    rw [hrew, norm_mul]
    have hinv_norm : ‖(1 / (B_new.card : ℂ))‖ = 1 / (B_new.card : ℝ) := by
      rw [one_div, norm_inv, Complex.norm_natCast, one_div]
    rw [hinv_norm]
    calc
      (1 / (B_new.card : ℝ)) * ‖∑ x ∈ B_new, (1 - starRingEnd ℂ (char γ x))‖
        ≤ (1 / (B_new.card : ℝ)) * ∑ x ∈ B_new, ‖1 - starRingEnd ℂ (char γ x)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = (1 / (B_new.card : ℝ)) * ∑ x ∈ B_new, ‖1 - char γ x‖ := by
          congr 1; refine sum_congr rfl fun x _ => ?_
          rw [← char_neg_left, norm_one_sub_char_neg]
      _ < (1 / (B_new.card : ℝ)) * ∑ _x ∈ B_new, (1 / 4 : ℝ) :=
          mul_lt_mul_of_pos_left (sum_lt_sum_of_nonempty hB_new_ne fun x hx => hchar_Δ γ hγ x hx)
            (by positivity)
      _ = 1 / 4 := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hB_new_pos.ne', one_mul]
  have htri : (1 : ℝ) - ‖fourier (indProb B_new) γ‖ ≤ ‖(1 : ℂ) - fourier (indProb B_new) γ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (fourier (indProb B_new) γ)
    rwa [norm_one] at h
  linarith

/-- Lemma 2.6 Step 3: Parseval + shell error bounds yield a translate `x_*` with
`(1 + 2^{-22}) * α` density on `B_new`. -/
lemma lemma_2_6_step3_density_increment {n M : ℕ} [NeZero M] (hodd : Odd M)
    {Γ Λ : Finset (Vec n M)} {ρ₂ ρ_new α : ℝ}
    (hreg₂ : IsRegularBohr Γ ρ₂) (hreg_new : IsRegularBohr (Γ.image halfG ∪ Λ) ρ_new)
    (hα_pos : 0 < α)
    {A₂ : Finset (Vec n M)} (hA₂_sub : A₂ ⊆ bohr Γ ρ₂)
    (hρ_new_shell : ρ_new ≤
      ((2 : ℝ) ^ (-23 : ℤ) * (((A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ)) ^ 2) /
        (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₂)
    (hα₂_lo : (1 - (2 : ℝ) ^ (-21 : ℤ)) * α < (A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))
    {Δ : Finset (Vec n M)}
    (hΔ_mass : (2 : ℝ) ^ (-18 : ℤ) <
      (1 / (((bohr Γ ρ₂).card : ℝ) * ((M : ℝ) ^ n))) *
        ∑ γ ∈ Δ, ‖fourier (fun x => ((A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))⁻¹ * indSet A₂ x -
          indSet (bohr Γ ρ₂) x) γ‖ ^ 2)
    (hΔ_flat : ∀ γ ∈ Δ, (3 / 4 : ℝ) <
      ‖fourier (indProb (bohr (Γ.image halfG ∪ Λ) ρ_new)) γ‖) :
    ∃ xStar : Vec n M,
      (1 + (2 : ℝ) ^ (-22 : ℤ)) * α <
        ((A₂ ∩ (bohr (Γ.image halfG ∪ Λ) ρ_new).image (· + xStar)).card : ℝ) /
          ((bohr (Γ.image halfG ∪ Λ) ρ_new).card : ℝ) := by
  classical
  set B₂ := bohr Γ ρ₂
  set B_new := bohr (Γ.image halfG ∪ Λ) ρ_new
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
  set f₂ : Vec n M → ℝ := fun x => a₂ x - indSet B₂ x
  set d : ℝ := (Γ.card : ℝ)
  set D : ℝ := max (1 : ℝ) d
  obtain ⟨hD_ge1, hd_le_D, hD_pos⟩ := max_one_card_bounds Γ
  obtain ⟨hB₂_ne, hB₂_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₂.left.le (B := B₂)
  obtain ⟨hB_new_ne, hB_new_pos⟩ :=
    bohr_nonempty_and_card_pos (Γ.image halfG ∪ Λ) hreg_new.left.le (B := B_new)
  have hα₂_pos : 0 < α₂ := lt_trans (mul_pos (by norm_num) hα_pos) hα₂_lo
  have hα₂_le1 : α₂ ≤ 1 := subset_density_le_one hA₂_sub hB₂_ne
  obtain ⟨hf₂_supp, hf₂_zero, hf₂_bdd⟩ :=
    balanced_ind_props hA₂_sub hB₂_ne (α₂ := α₂) hα₂_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) n
  -- Step 3a: Parseval gives `(1 / |B₂|) ∑ (f₂ *_G μ_{B_new})² > 2^{-19}`.
  set F : Vec n M → ℝ := convG f₂ (indProb B_new)
  have hL2_gt : (2 : ℝ) ^ (-19 : ℤ) < (1 / (B₂.card : ℝ)) * ∑ x : Vec n M, (F x) ^ 2 := by
    rw [parseval F]
    have hrew : (1 / (B₂.card : ℝ)) * ((1 / ((M : ℝ) ^ n)) * ∑ γ : Vec n M, ‖fourier F γ‖ ^ 2) =
        (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
          ∑ γ : Vec n M, ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb B_new) γ‖ ^ 2 := by
      rw [← mul_assoc, one_div_mul_one_div]
      congr 1; refine sum_congr rfl fun γ _ => ?_
      dsimp only [F]; rw [fourier_convG, norm_mul, mul_pow]
    rw [hrew]
    have hsub : ∑ γ ∈ Δ, ‖fourier f₂ γ‖ ^ 2 * (9 / 16 : ℝ) ≤
        ∑ γ : Vec n M, ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb B_new) γ‖ ^ 2 := by
      calc
        ∑ γ ∈ Δ, ‖fourier f₂ γ‖ ^ 2 * (9 / 16 : ℝ)
          ≤ ∑ γ ∈ Δ, ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb B_new) γ‖ ^ 2 := by
              refine sum_le_sum fun γ hγ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have hsq := pow_le_pow_left₀ (by norm_num) (hΔ_flat γ hγ).le 2
              linarith [show (3 / 4 : ℝ) ^ 2 = 9 / 16 by norm_num]
        _ ≤ ∑ γ : Vec n M, ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb B_new) γ‖ ^ 2 :=
              sum_le_univ_sum_of_nonneg fun _ => by positivity
    have h916 : (2 : ℝ) ^ (-19 : ℤ) < (9 / 16 : ℝ) * (2 : ℝ) ^ (-18 : ℤ) := by norm_num
    have hmul := mul_lt_mul_of_pos_left hΔ_mass (by norm_num : (0 : ℝ) < 9 / 16)
    have hrhs_eq : (9 / 16 : ℝ) *
        ((1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) * ∑ γ ∈ Δ, ‖fourier f₂ γ‖ ^ 2) =
        (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) * ∑ γ ∈ Δ, ‖fourier f₂ γ‖ ^ 2 * (9 / 16 : ℝ) := by
      rw [← sum_mul]; ring
    rw [hrhs_eq] at hmul
    exact (h916.trans hmul).trans_le (mul_le_mul_of_nonneg_left hsub (by positivity))
  -- Step 3b: Pullback `B_new ⊆ bohr Γ (2 * ρ_new)` and shell size `≤ 2^{-22} α₂² |B₂|`.
  have hB_new_pull : B_new ⊆ bohr Γ (2 * ρ_new) := fun u hu =>
    bohr_image_halfG_subset hodd Γ ρ_new
      (mem_bohr.mpr fun γ hγ => (mem_bohr.mp hu) γ (mem_union_left Λ hγ))
  set κ : ℝ := 2 * ρ_new / ρ₂
  have hκ_nn : 0 ≤ κ := div_nonneg (by linarith [hreg_new.left]) hreg₂.left.le
  have hκ_hi : κ ≤ (2 : ℝ) ^ (-22 : ℤ) * α₂ ^ 2 / (200 * D) := by
    dsimp only [κ]
    rw [div_le_iff₀ hreg₂.left]
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (-23 : ℤ) = (2 : ℝ) ^ (-22 : ℤ) := by norm_num
    calc
      2 * ρ_new ≤ 2 * (((2 : ℝ) ^ (-23 : ℤ) * α₂ ^ 2 / (200 * D)) * ρ₂) :=
        mul_le_mul_of_nonneg_left hρ_new_shell (by norm_num)
      _ = ((2 : ℝ) ^ (-22 : ℤ) * α₂ ^ 2 / (200 * D)) * ρ₂ := by
        rw [← mul_assoc, ← mul_div_assoc, ← mul_assoc, h2]
  have hκ_reg : κ ≤ 1 / (100 * D) :=
    hκ_hi.trans (scaled_sq_div_200_le_inv_100 (by norm_num) hα₂_pos.le hα₂_le1 hD_pos)
  set B₂m := bohr Γ (ρ₂ - 2 * ρ_new)
  set B₂p := bohr Γ (ρ₂ + 2 * ρ_new)
  set shell := B₂p \ B₂m
  have hB₂m_sub : B₂m ⊆ B₂p := bohr_mono Γ (by linarith [hreg_new.left])
  have hshell_card : (shell.card : ℝ) ≤ (2 : ℝ) ^ (-22 : ℤ) * α₂ ^ 2 * (B₂.card : ℝ) := by
    have hrp := hreg₂.right.right κ (by rw [abs_of_nonneg hκ_nn]; exact hκ_reg)
    have hrm := hreg₂.right.right (-κ) (by rw [abs_neg, abs_of_nonneg hκ_nn]; exact hκ_reg)
    have hradp : (1 + κ) * ρ₂ = ρ₂ + 2 * ρ_new := by dsimp only [κ]; field_simp [hreg₂.left.ne']
    have hradm : (1 + -κ) * ρ₂ = ρ₂ - 2 * ρ_new := by
      dsimp only [κ]; field_simp [hreg₂.left.ne']; ring
    rw [hradp] at hrp
    rw [hradm, abs_neg] at hrm
    have hup := (abs_le.mp hrp).right
    have hlo := (abs_le.mp hrm).left
    have hsc : (shell.card : ℝ) = (B₂p.card : ℝ) - (B₂m.card : ℝ) := by
      dsimp only [shell]
      rw [card_sdiff, inter_eq_left.mpr hB₂m_sub, Nat.cast_sub (card_le_card hB₂m_sub)]
    have h200dκ : 200 * d * κ ≤ (2 : ℝ) ^ (-22 : ℤ) * α₂ ^ 2 :=
      (mul_le_mul_of_nonneg_left hκ_hi (by positivity)).trans
        (mul_200_card_div_le hd_le_D hD_pos (by positivity))
    rw [abs_of_nonneg hκ_nn] at hup hlo
    change (B₂p.card : ℝ) - (B₂.card : ℝ) ≤ 100 * d * κ * (B₂.card : ℝ) at hup
    change -(100 * d * κ * (B₂.card : ℝ)) ≤ (B₂m.card : ℝ) - (B₂.card : ℝ) at hlo
    have hmul := mul_le_mul_of_nonneg_right h200dκ hB₂_pos.le
    linarith
  -- Step 3c: Pointwise properties of `F` on `B₂m`, `shell`, and `univ \ B₂p`.
  set Dfn : Vec n M → ℝ := convG a₂ (indProb B_new)
  have hDfn_nn : ∀ x, 0 ≤ Dfn x := fun x =>
    convG_nonneg (fun u => mul_nonneg (by positivity) (indSet_nonneg _ _)) (indProb_nonneg B_new) x
  have hF_bdd : ∀ x, |F x| ≤ α₂⁻¹ := by
    intro x
    dsimp only [F]; rw [convG_comm, convG]
    calc
      |∑ y : Vec n M, indProb B_new y * f₂ (x - y)|
        ≤ ∑ y : Vec n M, |indProb B_new y * f₂ (x - y)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : Vec n M, indProb B_new y * α₂⁻¹ := by
          refine sum_le_sum fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (indProb_nonneg B_new y)]
          exact mul_le_mul_of_nonneg_left (hf₂_bdd _) (indProb_nonneg B_new y)
      _ = α₂⁻¹ := by rw [← sum_mul, sum_indProb hB_new_ne, one_mul]
  have hF_on_B2m : ∀ x ∈ B₂m, F x = Dfn x - 1 := by
    intro x hx
    dsimp only [F, Dfn]
    rw [convG_comm f₂, convG_comm a₂, convG, convG]
    have hsplit : ∑ y : Vec n M, indProb B_new y * f₂ (x - y) =
        ∑ y : Vec n M, indProb B_new y * a₂ (x - y) -
          ∑ y : Vec n M, indProb B_new y * indSet B₂ (x - y) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun y _ => by dsimp only [f₂]; ring
    rw [hsplit]
    congr 1
    have h1 : ∀ y : Vec n M, indProb B_new y * indSet B₂ (x - y) = indProb B_new y := by
      intro y
      by_cases hy : y ∈ B_new
      · have hxy : x - y ∈ B₂ := by
          have hs := sub_mem_bohr hx (hB_new_pull hy)
          refine bohr_mono Γ ?_ hs; linarith
        dsimp only [indSet]; simp only [hxy, ite_true, mul_one]
      · dsimp only [indProb]; simp only [hy, ite_false, zero_mul]
    rw [sum_congr rfl fun y _ => h1 y, sum_indProb hB_new_ne]
  have hF_out : ∀ x, x ∉ B₂p → F x = 0 := by
    intro x hx
    dsimp only [F]; rw [convG_comm, convG]
    refine sum_eq_zero fun y _ => ?_
    by_cases hy : y ∈ B_new
    · have hxy : x - y ∉ B₂ := by
        intro hmem
        have hadd := add_mem_bohr hmem (hB_new_pull hy)
        rw [sub_add_cancel] at hadd
        exact hx hadd
      have hf0 : f₂ (x - y) = 0 := hf₂_supp (x - y) hxy
      rw [hf0, mul_zero]
    · dsimp only [indProb]; simp only [hy, ite_false, zero_mul]
  -- Step 3d: `L²` and `L¹` shell errors are both `≤ 2^{-22}`.
  have hL2_shell : (1 / (B₂.card : ℝ)) * ∑ x ∈ shell, (F x) ^ 2 ≤ (2 : ℝ) ^ (-22 : ℤ) := by
    calc
      (1 / (B₂.card : ℝ)) * ∑ x ∈ shell, (F x) ^ 2
        ≤ (1 / (B₂.card : ℝ)) * ∑ _x ∈ shell, (α₂⁻¹) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hF_bdd x) 2
      _ = (shell.card : ℝ) * (α₂⁻¹) ^ 2 / (B₂.card : ℝ) := by
            rw [sum_const, nsmul_eq_mul, one_div_mul_eq_div]
      _ ≤ ((2 : ℝ) ^ (-22 : ℤ) * α₂ ^ 2 * (B₂.card : ℝ)) * (α₂⁻¹) ^ 2 / (B₂.card : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hshell_card (by positivity)) hB₂_pos.le
      _ = (2 : ℝ) ^ (-22 : ℤ) := by field_simp [hB₂_pos.ne', hα₂_pos.ne']
  have hF_sum0 : ∑ x : Vec n M, F x = 0 := by
    dsimp only [F]; rw [sum_convG, hf₂_zero, zero_mul]
  have hL1_B2m : -(2 : ℝ) ^ (-22 : ℤ) ≤ (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, (Dfn x - 1) := by
    have hsum_B2p : ∑ x ∈ B₂p, F x = 0 := by
      rw [← hF_sum0]
      exact sum_subset (subset_univ B₂p) fun x _ hx => hF_out x hx
    have hpart : ∑ x ∈ B₂m, F x + ∑ x ∈ shell, F x = 0 := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hB₂m_sub, hsum_B2p]
    have hsum_eq : ∑ x ∈ B₂m, (Dfn x - 1) = -∑ x ∈ shell, F x := by
      rw [← sum_congr rfl fun x hx => hF_on_B2m x hx]; linarith
    have habs : |(1 / (B₂.card : ℝ)) * ∑ x ∈ shell, F x| ≤ (2 : ℝ) ^ (-22 : ℤ) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (B₂.card : ℝ))]
      calc
        (1 / (B₂.card : ℝ)) * |∑ x ∈ shell, F x|
          ≤ (1 / (B₂.card : ℝ)) * ∑ x ∈ shell, |F x| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (B₂.card : ℝ)) * ∑ _x ∈ shell, α₂⁻¹ :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hF_bdd x) (by positivity)
        _ = (shell.card : ℝ) * α₂⁻¹ / (B₂.card : ℝ) := by
            rw [sum_const, nsmul_eq_mul, one_div_mul_eq_div]
        _ ≤ ((2 : ℝ) ^ (-22 : ℤ) * α₂ ^ 2 * (B₂.card : ℝ)) * α₂⁻¹ / (B₂.card : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hshell_card (by positivity)) hB₂_pos.le
        _ = (2 : ℝ) ^ (-22 : ℤ) * α₂ := by field_simp [hB₂_pos.ne', hα₂_pos.ne']
        _ ≤ (2 : ℝ) ^ (-22 : ℤ) * 1 := mul_le_mul_of_nonneg_left hα₂_le1 (by positivity)
        _ = (2 : ℝ) ^ (-22 : ℤ) := mul_one _
    rw [hsum_eq, mul_neg]
    linarith [(abs_le.mp habs).right]
  -- Step 3e: Deduce `∑_{x ∈ B₂m} D(x) (D(x) - 1 - 2^{-20}) > 0`, pick `x_* ∈ B₂m`.
  have hL2_B2m : (2 : ℝ) ^ (-19 : ℤ) - (2 : ℝ) ^ (-22 : ℤ) <
      (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, (Dfn x - 1) ^ 2 := by
    have hsum_B2p : ∑ x : Vec n M, (F x) ^ 2 = ∑ x ∈ B₂p, (F x) ^ 2 :=
      (sum_subset (subset_univ B₂p) fun x _ hx => by rw [hF_out x hx, zero_pow (by norm_num)]).symm
    have hpart : ∑ x ∈ B₂p, (F x) ^ 2 = ∑ x ∈ B₂m, (Dfn x - 1) ^ 2 + ∑ x ∈ shell, (F x) ^ 2 := by
      rw [← union_sdiff_of_subset hB₂m_sub, sum_union disjoint_sdiff_self_right]
      congr 1; exact sum_congr rfl fun x hx => by rw [hF_on_B2m x hx]
    rw [hsum_B2p, hpart, mul_add] at hL2_gt
    linarith
  have hD_avg_le1 : (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, Dfn x ≤ 1 := by
    have h1 : ∑ x ∈ B₂m, Dfn x ≤ ∑ x : Vec n M, Dfn x :=
      sum_le_univ_sum_of_nonneg hDfn_nn
    have h2 : ∑ x : Vec n M, Dfn x = (B₂.card : ℝ) := by
      dsimp only [Dfn]
      rw [sum_convG, sum_indProb hB_new_ne, mul_one]
      dsimp only [a₂]
      rw [← mul_sum, sum_indSet]
      have hA₂_card : (A₂.card : ℝ) = α₂ * (B₂.card : ℝ) := by
        dsimp only [α₂]; exact (div_mul_cancel₀ _ hB₂_pos.ne').symm
      rw [hA₂_card, ← mul_assoc, inv_mul_cancel₀ hα₂_pos.ne', one_mul]
    calc
      (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, Dfn x ≤ (1 / (B₂.card : ℝ)) * (B₂.card : ℝ) :=
        mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by positivity)
      _ = 1 := one_div_mul_cancel hB₂_pos.ne'
  have hpos_sum : 0 < ∑ x ∈ B₂m, Dfn x * (Dfn x - (1 + (2 : ℝ) ^ (-20 : ℤ))) := by
    have hident :
        (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, Dfn x * (Dfn x - (1 + (2 : ℝ) ^ (-20 : ℤ))) =
          (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, (Dfn x - 1) ^ 2 +
            (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, (Dfn x - 1) -
            (2 : ℝ) ^ (-20 : ℤ) * ((1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, Dfn x) := by
      have hpt : ∀ x ∈ B₂m,
          Dfn x * (Dfn x - (1 + (2 : ℝ) ^ (-20 : ℤ))) =
            (Dfn x - 1) ^ 2 + (Dfn x - 1) - (2 : ℝ) ^ (-20 : ℤ) * Dfn x := fun x _ => by ring
      rw [sum_congr rfl hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum, mul_sub, mul_add]
      ring
    have hgt0 : 0 < (1 / (B₂.card : ℝ)) *
        ∑ x ∈ B₂m, Dfn x * (Dfn x - (1 + (2 : ℝ) ^ (-20 : ℤ))) := by
      rw [hident]
      have hconst : (2 : ℝ) ^ (-20 : ℤ) < (2 : ℝ) ^ (-19 : ℤ) - 2 * (2 : ℝ) ^ (-22 : ℤ) := by
        norm_num
      have hDmul : (2 : ℝ) ^ (-20 : ℤ) * ((1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, Dfn x) ≤
          (2 : ℝ) ^ (-20 : ℤ) := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left hD_avg_le1
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-20 : ℤ))
      linarith
    have hmul := mul_pos hB₂_pos hgt0
    rwa [← mul_assoc, mul_one_div_cancel hB₂_pos.ne', one_mul] at hmul
  obtain ⟨xStar, _, hxStar_gt⟩ := exists_lt_of_sum_lt (s := B₂m) (f := fun _ => (0 : ℝ))
    (g := fun x => Dfn x * (Dfn x - (1 + (2 : ℝ) ^ (-20 : ℤ)))) (by rwa [sum_const_zero])
  have hDx_gt : 1 + (2 : ℝ) ^ (-20 : ℤ) < Dfn xStar := by
    by_contra hle
    push Not at hle
    have hnp : Dfn xStar * (Dfn xStar - (1 + (2 : ℝ) ^ (-20 : ℤ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hDfn_nn xStar) (by linarith)
    linarith
  -- Identify `Dfn xStar = α₂⁻¹ * |A₂ ∩ (xStar + B_new)| / |B_new|` using `B_new = -B_new`.
  have hDx_eq : Dfn xStar =
      α₂⁻¹ * (((A₂ ∩ B_new.image (· + xStar)).card : ℝ) / (B_new.card : ℝ)) := by
    dsimp only [Dfn]
    rw [convG_comm, convG]
    have hsum : ∑ y : Vec n M, indProb B_new y * a₂ (xStar - y) =
        α₂⁻¹ * ((1 / (B_new.card : ℝ)) * ∑ y ∈ B_new, indSet A₂ (xStar - y)) := by
      have h1 : ∀ y : Vec n M, indProb B_new y * a₂ (xStar - y) =
          if y ∈ B_new then α₂⁻¹ * ((1 / (B_new.card : ℝ)) * indSet A₂ (xStar - y)) else 0 := by
        intro y; dsimp only [indProb, a₂]; split_ifs <;> ring
      rw [sum_congr rfl fun y _ => h1 y]
      simp only [sum_ite, filter_univ_mem, sum_const_zero, add_zero, ← mul_sum]
    have hcard_eq : ∑ y ∈ B_new, indSet A₂ (xStar - y) =
        ((A₂ ∩ B_new.image (· + xStar)).card : ℝ) := by
      have hbij : ∑ y ∈ B_new, indSet A₂ (xStar - y) =
          ∑ u ∈ B_new.image (· + xStar), indSet A₂ u := by
        refine sum_bij (fun y _ => (-y) + xStar) ?_ ?_ ?_ ?_
        · intro y hy; exact mem_image.mpr ⟨-y, neg_mem_bohr hy, rfl⟩
        · intro y₁ _ y₂ _ h; exact neg_inj.mp (add_right_cancel h)
        · intro u hu
          rcases mem_image.mp hu with ⟨z, hz, rfl⟩
          exact ⟨-z, neg_mem_bohr hz, by rw [neg_neg]⟩
        · intro y _; congr 1; abel
      rw [hbij]
      calc
        ∑ u ∈ B_new.image (· + xStar), indSet A₂ u
          = ∑ u ∈ B_new.image (· + xStar), if u ∈ A₂ then (1 : ℝ) else 0 := rfl
        _ = ((A₂ ∩ B_new.image (· + xStar)).card : ℝ) := by
              rw [sum_ite, filter_mem_eq_inter, inter_comm, sum_const, nsmul_eq_mul, mul_one,
                sum_const_zero, add_zero]
    rw [hsum, hcard_eq, one_div_mul_eq_div]
  refine ⟨xStar, ?_⟩
  rw [hDx_eq] at hDx_gt
  have hmul := mul_lt_mul_of_pos_left hDx_gt hα₂_pos
  rw [← mul_assoc, mul_inv_cancel₀ hα₂_pos.ne', one_mul] at hmul
  have hchain : (1 + (2 : ℝ) ^ (-22 : ℤ)) * α < α₂ * (1 + (2 : ℝ) ^ (-20 : ℤ)) := by
    have hprod : (1 + (2 : ℝ) ^ (-22 : ℤ)) <
        (1 - (2 : ℝ) ^ (-21 : ℤ)) * (1 + (2 : ℝ) ^ (-20 : ℤ)) := by
      norm_num
    calc
      (1 + (2 : ℝ) ^ (-22 : ℤ)) * α
        < ((1 - (2 : ℝ) ^ (-21 : ℤ)) * (1 + (2 : ℝ) ^ (-20 : ℤ))) * α :=
          mul_lt_mul_of_pos_right hprod hα_pos
      _ = ((1 - (2 : ℝ) ^ (-21 : ℤ)) * α) * (1 + (2 : ℝ) ^ (-20 : ℤ)) := by ring
      _ < α₂ * (1 + (2 : ℝ) ^ (-20 : ℤ)) :=
          mul_lt_mul_of_pos_right hα₂_lo (by norm_num)
  exact hchain.trans hmul

/-! ### Section 8: Theorem 2.7 — Constant Chain, Density-Increment Iteration, & Master Threshold -/

/-- Pure real arithmetic bounds for the Kelley–Meka / Bloom–Sisask constant chain at one step. -/
lemma constant_chain_params {L₀ L α₂ α₃ σ τ : ℝ}
    (hL₀ : 1 ≤ L₀) (hL_lo : 1 ≤ L) (hL_hi : L ≤ L₀)
    (hα₂_pos : 0 < α₂) (hα₂_le1 : α₂ ≤ 1)
    (hα₃_pos : 0 < α₃) (hα₃_le1 : α₃ ≤ 1)
    (hlog_α₂ : Real.logb 2 (2 / α₂) < 2 * L)
    (hlog_α₃ : Real.logb 2 (2 / α₃) < 2 * L)
    (hσ_pos : 0 < σ) (hσ_le1 : σ ≤ 1)
    (hσ_lb : (1 / 2 : ℝ) * (α₂ / 2) ^
        (max (8 * (2 * Nat.ceil (Real.logb 2 (2 / α₃)))) 256) ≤ σ)
    (hτ_pos : 0 < τ) (hτ_le1 : τ ≤ 1)
    (hτ_lb : (1 / 2 : ℝ) * (σ / 2) ^
        (Nat.ceil (24 * ((2 * Nat.ceil (Real.logb 2 (2 / σ)) : ℕ) : ℝ) /
          (1 / (512 * ((Nat.ceil (9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂)) : ℕ) : ℝ))) ^ 2)) ≤
      τ) :
    let k₂ := Nat.ceil (9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂))
    let Rmax := Nat.floor (16 * Real.log (5 / (2 * τ)))
    let q := Rmax + 1
    9 ≤ k₂ ∧ (k₂ : ℝ) < (2 : ℝ) ^ 4 * L ∧
    (q : ℝ) < (2 : ℝ) ^ 58 * L₀ ^ 6 := by
  dsimp only
  set p₁ := 2 * Nat.ceil (Real.logb 2 (2 / α₃))
  set p₃ := max (8 * p₁) 256
  set k₂ := Nat.ceil (9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂))
  set r_cs := 2 * Nat.ceil (Real.logb 2 (2 / σ))
  set K := Nat.ceil (24 * (r_cs : ℝ) / (1 / (512 * (k₂ : ℝ))) ^ 2)
  set Rmax := Nat.floor (16 * Real.log (5 / (2 * τ)))
  set q := Rmax + 1
  have hlog_inv_α₂_nn : 0 ≤ Real.logb 2 (1 / α₂) :=
    Real.logb_nonneg (by norm_num) (by rw [one_le_div hα₂_pos]; exact hα₂_le1)
  have hk₂_ge9 : 9 ≤ k₂ := by
    have h9 : (9 : ℝ) ≤ (k₂ : ℝ) :=
      le_trans (by linarith) (Nat.le_ceil (9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂)))
    exact_mod_cast h9
  have hk₂_lt : (k₂ : ℝ) < 11 * L := by
    have h12 : Real.logb 2 (1 / α₂) ≤ Real.logb 2 (2 / α₂) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity)
        (div_le_div_of_nonneg_right (by norm_num) hα₂_pos.le)
    have hc := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂))
    change (k₂ : ℝ) < 9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂) + 1 at hc
    linarith
  have hk₂_lt16 : (k₂ : ℝ) < (2 : ℝ) ^ 4 * L := by linarith
  refine ⟨hk₂_ge9, hk₂_lt16, ?_⟩
  -- Bound `p₁ ≤ 8 * L`, `p₃ ≤ 256 * L`.
  have hlog_α₃_nn : 0 ≤ Real.logb 2 (2 / α₃) :=
    Real.logb_nonneg (by norm_num) (by rw [one_le_div hα₃_pos]; linarith)
  have hp₁_lt : (p₁ : ℝ) < 6 * L := by
    have hc := Nat.ceil_lt_add_one hlog_α₃_nn
    have hp1r : (p₁ : ℝ) = 2 * (Nat.ceil (Real.logb 2 (2 / α₃)) : ℝ) := by
      dsimp only [p₁]; push_cast; ring
    linarith
  have hp₃_le : (p₃ : ℝ) ≤ 256 * L := by
    dsimp only [p₃]
    rw [Nat.cast_max]
    refine max_le ?_ (by norm_num; linarith)
    push_cast; linarith
  -- Bound `logb 2 (2 / σ) < 2 ^ 10 * L ^ 2`.
  have hlog_σ_lt : Real.logb 2 (2 / σ) < (2 : ℝ) ^ 10 * L ^ 2 := by
    have hdiv : 2 / σ ≤ 4 * (2 / α₂) ^ p₃ := by
      rw [div_le_iff₀ hσ_pos]
      have h1 : (2 : ℝ) = 4 * ((1 / 2 : ℝ) * (α₂ / 2) ^ p₃) * (2 / α₂) ^ p₃ := by
        have hcan : (α₂ / 2) ^ p₃ * (2 / α₂) ^ p₃ = 1 := by
          rw [← mul_pow]
          have h12 : (α₂ / 2) * (2 / α₂) = 1 := by field_simp [hα₂_pos.ne']
          rw [h12, one_pow]
        linear_combination 2 * hcan.symm
      have h2 := mul_le_mul_of_nonneg_left hσ_lb (by positivity : (0 : ℝ) ≤ 4 * (2 / α₂) ^ p₃)
      linarith
    have hlog1 : Real.logb 2 (2 / σ) ≤ Real.logb 2 (4 * (2 / α₂) ^ p₃) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv
    have hlog4 : Real.logb 2 (4 * (2 / α₂) ^ p₃) = 2 + (p₃ : ℝ) * Real.logb 2 (2 / α₂) := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_ofNat]
    have hprod : (p₃ : ℝ) * Real.logb 2 (2 / α₂) ≤ (256 * L) * (2 * L) :=
      mul_le_mul hp₃_le hlog_α₂.le
        (Real.logb_nonneg (by norm_num) (by rw [one_le_div hα₂_pos]; linarith)) (by positivity)
    have hLsq : 1 ≤ L ^ 2 := one_le_pow₀ hL_lo
    nlinarith
  have hlog_σ_nn : 0 ≤ Real.logb 2 (2 / σ) :=
    Real.logb_nonneg (by norm_num) (by rw [one_le_div hσ_pos]; linarith)
  have hrcs_lt : (r_cs : ℝ) < (2 : ℝ) ^ 12 * L ^ 2 := by
    have hc := Nat.ceil_lt_add_one hlog_σ_nn
    have hr : (r_cs : ℝ) = 2 * (Nat.ceil (Real.logb 2 (2 / σ)) : ℝ) := by
      dsimp only [r_cs]; push_cast; ring
    have hLsq : 1 ≤ L ^ 2 := one_le_pow₀ hL_lo
    linarith
  -- Bound `K < 2 ^ 43 * L ^ 4`.
  have hK_lt : (K : ℝ) < (2 : ℝ) ^ 43 * L ^ 4 := by
    have harg_eq : 24 * (r_cs : ℝ) / (1 / (512 * (k₂ : ℝ))) ^ 2 =
        24 * 512 ^ 2 * (k₂ : ℝ) ^ 2 * (r_cs : ℝ) := by
      rw [one_div_pow, div_div_eq_mul_div, div_one, mul_pow]; ring
    have hc := Nat.ceil_lt_add_one (by positivity :
      (0 : ℝ) ≤ 24 * (r_cs : ℝ) / (1 / (512 * (k₂ : ℝ))) ^ 2)
    change (K : ℝ) < 24 * (r_cs : ℝ) / (1 / (512 * (k₂ : ℝ))) ^ 2 + 1 at hc
    rw [harg_eq] at hc
    have hk2sq : (k₂ : ℝ) ^ 2 < (11 * L) ^ 2 :=
      pow_lt_pow_left₀ hk₂_lt (Nat.cast_nonneg _) (by norm_num)
    have hprod : (k₂ : ℝ) ^ 2 * (r_cs : ℝ) < (11 * L) ^ 2 * ((2 : ℝ) ^ 12 * L ^ 2) :=
      mul_lt_mul'' hk2sq hrcs_lt (by positivity) (Nat.cast_nonneg _)
    have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL_lo
    have hnum : 24 * 512 ^ 2 * ((11 * L) ^ 2 * ((2 : ℝ) ^ 12 * L ^ 2)) =
        (24 * 512 ^ 2 * 121 * 2 ^ 12 : ℝ) * L ^ 4 := by ring
    have hcnum : (24 * 512 ^ 2 * 121 * 2 ^ 12 : ℝ) + 1 < (2 : ℝ) ^ 43 := by norm_num
    have hlt1 : 24 * 512 ^ 2 * (k₂ : ℝ) ^ 2 * (r_cs : ℝ) <
        (24 * 512 ^ 2 * 121 * 2 ^ 12 : ℝ) * L ^ 4 := by
      calc
        24 * 512 ^ 2 * (k₂ : ℝ) ^ 2 * (r_cs : ℝ)
          = 24 * 512 ^ 2 * ((k₂ : ℝ) ^ 2 * (r_cs : ℝ)) := by ring
        _ < 24 * 512 ^ 2 * ((11 * L) ^ 2 * ((2 : ℝ) ^ 12 * L ^ 2)) :=
            mul_lt_mul_of_pos_left hprod (by norm_num)
        _ = (24 * 512 ^ 2 * 121 * 2 ^ 12 : ℝ) * L ^ 4 := hnum
    nlinarith
  -- Bound `logb 2 (4 / τ) < 2 ^ 54 * L ^ 6` and `q < 2 ^ 58 * L₀ ^ 6`.
  have hlog_τ_lt : Real.logb 2 (4 / τ) < (2 : ℝ) ^ 54 * L ^ 6 := by
    have hdiv : 4 / τ ≤ 8 * (2 / σ) ^ K := by
      rw [div_le_iff₀ hτ_pos]
      have h1 : (4 : ℝ) = 8 * ((1 / 2 : ℝ) * (σ / 2) ^ K) * (2 / σ) ^ K := by
        have hcan : (σ / 2) ^ K * (2 / σ) ^ K = 1 := by
          rw [← mul_pow]
          have h12 : (σ / 2) * (2 / σ) = 1 := by field_simp [hσ_pos.ne']
          rw [h12, one_pow]
        linear_combination 4 * hcan.symm
      have h2 := mul_le_mul_of_nonneg_left hτ_lb (by positivity : (0 : ℝ) ≤ 8 * (2 / σ) ^ K)
      linarith
    have hlog1 : Real.logb 2 (4 / τ) ≤ Real.logb 2 (8 * (2 / σ) ^ K) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv
    have hlog8 : Real.logb 2 (8 * (2 / σ) ^ K) = 3 + (K : ℝ) * Real.logb 2 (2 / σ) := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
        show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_ofNat]
    have hprod : (K : ℝ) * Real.logb 2 (2 / σ) ≤ ((2 : ℝ) ^ 43 * L ^ 4) * ((2 : ℝ) ^ 10 * L ^ 2) :=
      mul_le_mul hK_lt.le hlog_σ_lt.le hlog_σ_nn (by positivity)
    have hpow53 : ((2 : ℝ) ^ 43 * L ^ 4) * ((2 : ℝ) ^ 10 * L ^ 2) = (2 : ℝ) ^ 53 * L ^ 6 := by
      ring
    have hL6 : 1 ≤ L ^ 6 := one_le_pow₀ hL_lo
    nlinarith
  have hlog_τ_nn : 0 ≤ Real.logb 2 (4 / τ) :=
    Real.logb_nonneg (by norm_num) (by rw [one_le_div hτ_pos]; linarith)
  have hRmax_le : (Rmax : ℝ) ≤ 12 * Real.logb 2 (4 / τ) := by
    have hfl : (Rmax : ℝ) ≤ 16 * Real.log (5 / (2 * τ)) :=
      Nat.floor_le (mul_nonneg (by norm_num) (Real.log_nonneg (by
        rw [one_le_div (by positivity)]; linarith)))
    have h54 : Real.log (5 / (2 * τ)) ≤ Real.log (4 / τ) :=
      Real.log_le_log (by positivity) (by
        rw [div_le_div_iff₀ (by positivity) hτ_pos]; linarith)
    have hlog2 : Real.log (4 / τ) = Real.log 2 * Real.logb 2 (4 / τ) := by
      rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne']
    have hln2 : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
    have hmul := mul_le_mul_of_nonneg_right hln2.le hlog_τ_nn
    linarith
  have hq_eq : (q : ℝ) = (Rmax : ℝ) + 1 := by dsimp only [q]; push_cast; rfl
  have hL6_le : L ^ 6 ≤ L₀ ^ 6 := pow_le_pow_left₀ (by linarith) hL_hi 6
  have hL₀6 : 1 ≤ L₀ ^ 6 := one_le_pow₀ hL₀
  have h58 : (12 : ℝ) * (2 : ℝ) ^ 54 + 1 < (2 : ℝ) ^ 58 := by norm_num
  nlinarith

/-- Helper for `density_increment_step`: bounds `logb 2 (1 / ρ_new)` across all three `min`
branches of Lemma 2.6 Step 2. -/
lemma logb_new_radius_le {L₀ L α₂ D ρ ρ₂ ρ₃ ρ₄ ρ_R ρ_R' ρ_B1 ρ_new : ℝ} {t k₂ q Λ_card : ℕ}
    (hL₀ : 1 ≤ L₀) (hL_le : L ≤ L₀) (hD_pos : 0 < D) (hlog_D : Real.logb 2 D < 88 * L₀)
    (hlog200 : Real.logb 2 200 < 8)
    (hρ_pos : 0 < ρ) (hρ₂_pos : 0 < ρ₂) (hρ₃_pos : 0 < ρ₃) (hρ₄_pos : 0 < ρ₄)
    (hρR_pos : 0 < ρ_R) (hρR'_pos : 0 < ρ_R') (hρB1_pos : 0 < ρ_B1) (hρnew_pos : 0 < ρ_new)
    (hρ₄_le_ρR : ρ₄ ≤ ρ_R) (hα₂_pos : 0 < α₂) (hlog_α₂ : Real.logb 2 (2 / α₂) < 2 * L)
    (hk₂_pos : (0 : ℝ) < (k₂ : ℝ)) (hk₂_lt : (k₂ : ℝ) < (2 : ℝ) ^ 4 * L)
    (hq_pos : (0 : ℝ) < (q : ℝ)) (hq_lt : (q : ℝ) < (2 : ℝ) ^ 58 * L₀ ^ 6)
    (hΛ_le : (Λ_card : ℝ) < (q : ℝ))
    (hρ_lb : Real.logb 2 (1 / ρ) ≤ 2 + (t : ℝ) * (2 : ℝ) ^ 10 * L₀)
    (hlog_ρ2 : Real.logb 2 (ρ / ρ₂) < 34 + 89 * L₀)
    (hlog_ρ3 : Real.logb 2 (ρ₂ / ρ₃) < 16 + 89 * L₀)
    (hlog_ρ4 : Real.logb 2 (ρ₃ / ρ₄) < 16 + 90 * L₀)
    (hρR'_lo : (1 / (16 * (k₂ : ℝ) * 200 * D)) * ρ_R / 2 ≤ ρ_R')
    (hρB1_lo : (1 / (8 * (q : ℝ) * 200 * D)) * ρ_R' / 2 ≤ ρ_B1)
    (hρnew_lo : (1 / 2 : ℝ) * min (ρ_B1 / (32 * 200 * D))
      (min (1 / (64 * max (1 : ℝ) (Λ_card : ℝ)))
        (((2 : ℝ) ^ (-23 : ℤ) * α₂ ^ 2 / (200 * D)) * ρ₂)) ≤ ρ_new) :
    Real.logb 2 (1 / ρ_new) ≤ 2 + ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 10 * L₀ := by
  have hlog_split := @logb_one_div_eq_add_div
  have hlogL0 : Real.logb 2 L₀ < L₀ := logb_two_lt_self (by linarith)
  have hlog_ρR' : Real.logb 2 (ρ_R / ρ_R') < 17 + 89 * L₀ := by
    have hrat : ρ_R / ρ_R' ≤ 32 * (k₂ : ℝ) * 200 * D := by
      rw [div_le_iff₀ hρR'_pos]
      have h1 : ρ_R = (32 * (k₂ : ℝ) * 200 * D) * ((1 / (16 * (k₂ : ℝ) * 200 * D)) * ρ_R / 2) := by
        field_simp [hk₂_pos.ne', hD_pos.ne']; ring
      rw [h1]; exact mul_le_mul_of_nonneg_left hρR'_lo (by positivity)
    have hrat2 : 32 * (k₂ : ℝ) * 200 * D < (2 : ℝ) ^ 9 * L₀ * 200 * D := by
      have hk_lt2 : (k₂ : ℝ) < (2 : ℝ) ^ 4 * L₀ :=
        hk₂_lt.trans_le (mul_le_mul_of_nonneg_left hL_le (by norm_num))
      have hmul := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hk_lt2 (by norm_num : (0 : ℝ) < 32))
        (by positivity : (0 : ℝ) < 200 * D)
      linarith [show (32 : ℝ) * ((2 : ℝ) ^ 4 * L₀) * (200 * D) =
        (2 : ℝ) ^ 9 * L₀ * 200 * D by ring,
        show 32 * (k₂ : ℝ) * (200 * D) = 32 * (k₂ : ℝ) * 200 * D by ring]
    have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (div_pos hρR_pos hρR'_pos)
      (hrat.trans_lt hrat2)
    have h2 : Real.logb 2 ((2 : ℝ) ^ 9 * L₀ * 200 * D) =
        9 + Real.logb 2 L₀ + Real.logb 2 200 + Real.logb 2 D := by
      rw [Real.logb_mul (by positivity) hD_pos.ne',
        Real.logb_mul (by positivity) (by norm_num),
        Real.logb_mul (by positivity) (by linarith),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_ofNat]
    rw [h2] at h1
    linarith
  have hlog_ρB1 : Real.logb 2 (ρ_R' / ρ_B1) < 70 + 94 * L₀ := by
    have hrat : ρ_R' / ρ_B1 ≤ 16 * (q : ℝ) * 200 * D := by
      rw [div_le_iff₀ hρB1_pos]
      have h1 : ρ_R' = (16 * (q : ℝ) * 200 * D) * ((1 / (8 * (q : ℝ) * 200 * D)) * ρ_R' / 2) := by
        field_simp [hq_pos.ne', hD_pos.ne']; ring
      rw [h1]; exact mul_le_mul_of_nonneg_left hρB1_lo (by positivity)
    have hrat2 : 16 * (q : ℝ) * 200 * D < (2 : ℝ) ^ 62 * L₀ ^ 6 * 200 * D := by
      have hmul := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hq_lt (by norm_num : (0 : ℝ) < 16))
        (by positivity : (0 : ℝ) < 200 * D)
      linarith [show (16 : ℝ) * ((2 : ℝ) ^ 58 * L₀ ^ 6) * (200 * D) =
        (2 : ℝ) ^ 62 * L₀ ^ 6 * 200 * D by ring,
        show 16 * (q : ℝ) * (200 * D) = 16 * (q : ℝ) * 200 * D by ring]
    have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (div_pos hρR'_pos hρB1_pos)
      (hrat.trans_lt hrat2)
    have h2 : Real.logb 2 ((2 : ℝ) ^ 62 * L₀ ^ 6 * 200 * D) =
        62 + 6 * Real.logb 2 L₀ + Real.logb 2 200 + Real.logb 2 D := by
      rw [Real.logb_mul (by positivity) hD_pos.ne',
        Real.logb_mul (by positivity) (by norm_num),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Nat.cast_ofNat, Nat.cast_ofNat]
    rw [h2] at h1
    linarith
  set ρ_cap : ℝ := ((2 : ℝ) ^ (-23 : ℤ) * α₂ ^ 2 / (200 * D)) * ρ₂
  have h3cases :
      (1 / 2 : ℝ) * (ρ_B1 / (32 * 200 * D)) ≤ ρ_new ∨
      (1 / 2 : ℝ) * (1 / (64 * max (1 : ℝ) (Λ_card : ℝ))) ≤ ρ_new ∨
      (1 / 2 : ℝ) * ρ_cap ≤ ρ_new := by
    rcases min_cases (ρ_B1 / (32 * 200 * D))
        (min (1 / (64 * max (1 : ℝ) (Λ_card : ℝ))) ρ_cap) with ⟨hm1, _⟩ | ⟨hm1, _⟩
    · rw [hm1] at hρnew_lo; exact Or.inl hρnew_lo
    · rw [hm1] at hρnew_lo
      rcases min_cases (1 / (64 * max (1 : ℝ) (Λ_card : ℝ))) ρ_cap with ⟨hm2, _⟩ | ⟨hm2, _⟩
      · rw [hm2] at hρnew_lo; exact Or.inr (Or.inl hρnew_lo)
      · rw [hm2] at hρnew_lo; exact Or.inr (Or.inr hρnew_lo)
  rcases h3cases with hbr1 | hbr2 | hbr3
  · have hlog_br1 : Real.logb 2 (ρ_B1 / ρ_new) < 14 + 88 * L₀ := by
      have hrat : ρ_B1 / ρ_new ≤ 64 * 200 * D := by
        rw [div_le_iff₀ hρnew_pos]
        have h1 : ρ_B1 = (64 * 200 * D) * ((1 / 2 : ℝ) * (ρ_B1 / (32 * 200 * D))) := by
          field_simp [hD_pos.ne']; ring
        rw [h1]; exact mul_le_mul_of_nonneg_left hbr1 (by positivity)
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (div_pos hρB1_pos hρnew_pos) hrat
      have h2 : Real.logb 2 (64 * 200 * D) = 6 + Real.logb 2 200 + Real.logb 2 D := by
        rw [Real.logb_mul (by positivity) hD_pos.ne',
          Real.logb_mul (by norm_num) (by norm_num),
          show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num,
          Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_ofNat]
      rw [h2] at h1
      linarith
    have hprod_le : ρ / ρ_new ≤
        (ρ / ρ₂) * (ρ₂ / ρ₃) * (ρ₃ / ρ₄) * (ρ_R / ρ_R') * (ρ_R' / ρ_B1) * (ρ_B1 / ρ_new) := by
      have hsimp : (ρ / ρ₂) * (ρ₂ / ρ₃) * (ρ₃ / ρ₄) * (ρ_R / ρ_R') *
          (ρ_R' / ρ_B1) * (ρ_B1 / ρ_new) = (ρ / ρ_new) * (ρ_R / ρ₄) := by
        field_simp [hρ₂_pos.ne', hρ₃_pos.ne', hρ₄_pos.ne',
          hρR'_pos.ne', hρB1_pos.ne', hρnew_pos.ne']
      rw [hsimp]
      have hge1 : 1 ≤ ρ_R / ρ₄ := (one_le_div hρ₄_pos).mpr hρ₄_le_ρR
      exact le_mul_of_one_le_right (div_pos hρ_pos hρnew_pos).le hge1
    have hlog_tot : Real.logb 2 (ρ / ρ_new) < (2 : ℝ) ^ 10 * L₀ := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (div_pos hρ_pos hρnew_pos) hprod_le
      rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity)] at h1
      linarith
    rw [hlog_split hρ_pos hρnew_pos]; push_cast; linarith
  · have hmax_le : max (1 : ℝ) (Λ_card : ℝ) ≤ (2 : ℝ) ^ 58 * L₀ ^ 6 := by
      refine max_le ?_ (by linarith)
      have h16 : (1 : ℝ) ≤ L₀ ^ 6 := one_le_pow₀ hL₀
      linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 58 by norm_num]
    have hinv : 1 / ρ_new ≤ (2 : ℝ) ^ 65 * L₀ ^ 6 := by
      rw [div_le_iff₀ hρnew_pos]
      have h1 : (1 : ℝ) = (128 * max (1 : ℝ) (Λ_card : ℝ)) *
          ((1 / 2 : ℝ) * (1 / (64 * max (1 : ℝ) (Λ_card : ℝ)))) := by
        have hne : max (1 : ℝ) (Λ_card : ℝ) ≠ 0 := by positivity
        field_simp [hne]; ring
      calc
        (1 : ℝ) = (128 * max (1 : ℝ) (Λ_card : ℝ)) *
            ((1 / 2 : ℝ) * (1 / (64 * max (1 : ℝ) (Λ_card : ℝ)))) := h1
        _ ≤ (128 * max (1 : ℝ) (Λ_card : ℝ)) * ρ_new :=
            mul_le_mul_of_nonneg_left hbr2 (by positivity)
        _ ≤ ((2 : ℝ) ^ 65 * L₀ ^ 6) * ρ_new :=
            mul_le_mul_of_nonneg_right (by linarith) hρnew_pos.le
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (one_div_pos.mpr hρnew_pos) hinv
    have h2 : Real.logb 2 ((2 : ℝ) ^ 65 * L₀ ^ 6) = 65 + 6 * Real.logb 2 L₀ := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_ofNat, Nat.cast_ofNat]
    rw [h2] at h1
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ 10 * L₀ := by positivity
    push_cast
    have hexp : ((t : ℝ) + 1) * (2 : ℝ) ^ 10 * L₀ =
        (t : ℝ) * (2 : ℝ) ^ 10 * L₀ + (2 : ℝ) ^ 10 * L₀ := by
      ring
    linarith
  · have hlog_br3 : Real.logb 2 (ρ₂ / ρ_new) < 34 + 92 * L₀ := by
      have hrat : ρ₂ / ρ_new ≤ (2 : ℝ) ^ 24 * 200 * D * (1 / α₂) ^ 2 := by
        rw [div_le_iff₀ hρnew_pos]
        have h1 : ρ₂ = ((2 : ℝ) ^ 24 * 200 * D * (1 / α₂) ^ 2) * ((1 / 2 : ℝ) * ρ_cap) := by
          dsimp only [ρ_cap]
          field_simp [hD_pos.ne', hα₂_pos.ne']
        rw [h1]; exact mul_le_mul_of_nonneg_left hbr3 (by positivity)
      have h12 : (1 / α₂) ^ 2 ≤ (2 / α₂) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (by norm_num) hα₂_pos.le) 2
      have hrat2 : ρ₂ / ρ_new ≤ (2 : ℝ) ^ 24 * 200 * D * (2 / α₂) ^ 2 :=
        hrat.trans (mul_le_mul_of_nonneg_left h12 (by positivity))
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (div_pos hρ₂_pos hρnew_pos) hrat2
      have h2 : Real.logb 2 ((2 : ℝ) ^ 24 * 200 * D * (2 / α₂) ^ 2) =
          24 + Real.logb 2 200 + Real.logb 2 D + 2 * Real.logb 2 (2 / α₂) := by
        rw [Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul (by positivity) hD_pos.ne',
          Real.logb_mul (by positivity) (by norm_num),
          Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
          Nat.cast_ofNat, Nat.cast_ofNat]
      rw [h2] at h1
      linarith
    have hrew : ρ / ρ_new = (ρ / ρ₂) * (ρ₂ / ρ_new) := by
      field_simp [hρ₂_pos.ne', hρnew_pos.ne']
    rw [hlog_split hρ_pos hρnew_pos, hrew,
      Real.logb_mul (div_pos hρ_pos hρ₂_pos).ne' (div_pos hρ₂_pos hρnew_pos).ne']
    push_cast; linarith

/-- Helper for `density_increment_step`: executes the main Lemmas 2.3–2.6 pipeline on an
already-aligned translate `A'`. -/
lemma density_increment_main_pipeline {n M : ℕ} [NeZero M] (hodd : Odd M)
    {L₀ α ρ ρ₂ ρ₃ ρ₄ : ℝ} {t : ℕ} {Γ A' : Finset (Vec n M)}
    (hL₀ : 1 ≤ L₀) (hreg : IsRegularBohr Γ ρ)
    (hreg₂ : IsRegularBohr Γ ρ₂) (hreg₃ : IsRegularBohr Γ ρ₃) (hreg₄ : IsRegularBohr Γ ρ₄)
    (hfree' : ThreeAPFree (A' : Set (Vec n M)))
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hL_ge1 : 1 ≤ Real.logb 2 (2 / α)) (hL_le : Real.logb 2 (2 / α) ≤ L₀)
    (hlog_D : Real.logb 2 (max (1 : ℝ) (Γ.card : ℝ)) < 88 * L₀)
    (hlog200 : Real.logb 2 200 < 8)
    (hΓ_card : (Γ.card : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ 58 * L₀ ^ 6)
    (hρ_lb : Real.logb 2 (1 / ρ) ≤ 2 + (t : ℝ) * (2 : ℝ) ^ 10 * L₀)
    (hρ₃_hi : ρ₃ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₂)
    (hρ₄_le_ρ₃ : ρ₄ ≤ ρ₃)
    (hlog_ρ2 : Real.logb 2 (ρ / ρ₂) < 34 + 89 * L₀)
    (hlog_ρ3 : Real.logb 2 (ρ₂ / ρ₃) < 16 + 89 * L₀)
    (hlog_ρ4 : Real.logb 2 (ρ₃ / ρ₄) < 16 + 90 * L₀)
    (hα₂_lo : (1 - (2 : ℝ) ^ (-21 : ℤ)) * α <
      ((A' ∩ bohr Γ ρ₂).card : ℝ) / ((bohr Γ ρ₂).card : ℝ))
    (hα₃_lo : (1 - (2 : ℝ) ^ (-21 : ℤ)) * α <
      ((A' ∩ bohr Γ ρ₃).card : ℝ) / ((bohr Γ ρ₃).card : ℝ))
    (hp₁_ge2 : 2 ≤ 2 * Nat.ceil (Real.logb 2 (2 /
      (((A' ∩ bohr Γ ρ₃).card : ℝ) / ((bohr Γ ρ₃).card : ℝ)))))
    (hconv : (1 / 2 : ℝ) ^ (2 * Nat.ceil (Real.logb 2 (2 /
      (((A' ∩ bohr Γ ρ₃).card : ℝ) / ((bohr Γ ρ₃).card : ℝ))))) <
      (1 / (((bohr (Γ.image halfG) ρ₄).card : ℝ) * ((bohr (Γ.image halfG) ρ₃).card : ℝ))) *
        ∑ r₁ ∈ bohr (Γ.image halfG) ρ₄, ∑ r₂ ∈ bohr (Γ.image halfG) ρ₃,
          (convB (bohr Γ ρ₂)
            (fun x => (((A' ∩ bohr Γ ρ₂).card : ℝ) / ((bohr Γ ρ₂).card : ℝ))⁻¹ *
              indSet (A' ∩ bohr Γ ρ₂) x - indSet (bohr Γ ρ₂) x)
            (fun x => (((A' ∩ bohr Γ ρ₂).card : ℝ) / ((bohr Γ ρ₂).card : ℝ))⁻¹ *
              indSet (A' ∩ bohr Γ ρ₂) x - indSet (bohr Γ ρ₂) x)
            (r₁ + r₂)) ^ (2 * Nat.ceil (Real.logb 2 (2 /
              (((A' ∩ bohr Γ ρ₃).card : ℝ) / ((bohr Γ ρ₃).card : ℝ)))))) :
    ∃ (Γ' : Finset (Vec n M)) (ρ' : ℝ) (A'' : Finset (Vec n M)),
      IsRegularBohr Γ' ρ' ∧ ThreeAPFree (A'' : Set (Vec n M)) ∧
      (1 + (2 : ℝ) ^ (-22 : ℤ)) * α ≤ ((A'' ∩ bohr Γ' ρ').card : ℝ) / ((bohr Γ' ρ').card : ℝ) ∧
      (Γ'.card : ℝ) ≤ ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 58 * L₀ ^ 6 ∧
      Real.logb 2 (1 / ρ') ≤ 2 + ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 10 * L₀ := by
  classical
  set d : ℝ := (Γ.card : ℝ)
  set D : ℝ := max (1 : ℝ) d
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left 1 d)
  set L := Real.logb 2 (2 / α)
  set B₂ := bohr Γ ρ₂
  set B₃ := bohr Γ ρ₃
  set A₂ := A' ∩ B₂
  set A₃ := A' ∩ B₃
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set α₃ := (A₃.card : ℝ) / (B₃.card : ℝ)
  obtain ⟨hB₂_ne, hB₂_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₂.left.le (B := B₂)
  obtain ⟨hB₃_ne, hB₃_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₃.left.le
  have hα₂_gt78 : (7 / 8 : ℝ) * α < α₂ := seven_eighths_lt_of_one_sub_pow21 hα_pos hα₂_lo
  have hα₃_gt78 : (7 / 8 : ℝ) * α < α₃ := seven_eighths_lt_of_one_sub_pow21 hα_pos hα₃_lo
  have hα₂_pos : 0 < α₂ := lt_trans (by positivity) hα₂_gt78
  have hα₃_pos : 0 < α₃ := lt_trans (by positivity) hα₃_gt78
  have hα₂_le1 : α₂ ≤ 1 := subset_density_le_one inter_subset_right hB₂_ne
  have hα₃_le1 : α₃ ≤ 1 := subset_density_le_one inter_subset_right hB₃_ne
  have hA₂_ne : A₂.Nonempty := by
    have hpos : (0 : ℝ) < (A₂.card : ℝ) := by
      have := mul_pos hα₂_pos hB₂_pos; dsimp only [α₂] at this
      rwa [div_mul_cancel₀ _ hB₂_pos.ne'] at this
    exact card_pos.mp (by exact_mod_cast hpos)
  set p₁ := 2 * Nat.ceil (Real.logb 2 (2 / α₃))
  obtain ⟨ρ_R, hρR_mem, hLp2⟩ := lemma_2_3_repaired_unbalancing hodd hreg₂ hreg₃ hreg₄
    hα_pos hα_le1 hρ₃_hi hρ₄_le_ρ₃ inter_subset_right hα₂_gt78 hp₁_ge2 hconv
  set Γ_R := Γ.image halfG
  have hΓR_card : Γ_R.card = Γ.card := card_image_of_injective Γ (halfG_injective hodd)
  have hregR_base : IsRegularBohr Γ ρ_R :=
    hρR_mem.elim (fun h => h ▸ hreg₄) (fun h => h ▸ hreg₃)
  have hregR : IsRegularBohr Γ_R ρ_R := isRegularBohr_image_halfG hodd hregR_base
  have hρR_le : ρ_R ≤ ρ₃ := hρR_mem.elim (fun h => h ▸ hρ₄_le_ρ₃) (fun h => h ▸ le_rfl)
  have hρ₄_le_ρR : ρ₄ ≤ ρ_R := hρR_mem.elim (fun h => h ▸ le_rfl) (fun h => h ▸ hρ₄_le_ρ₃)
  obtain ⟨S, hS_sub, hS_ne, hσ_lb, hheavy⟩ := lemma_2_4_sifting hodd hreg₂ hregR.left hρR_le
    hα_pos hα_le1 hρ₃_hi inter_subset_right hA₂_ne (by omega : 1 ≤ 8 * p₁) hLp2
  set R := bohr Γ_R ρ_R
  set σ := (S.card : ℝ) / (R.card : ℝ)
  obtain ⟨hR_ne, hR_pos⟩ := bohr_nonempty_and_card_pos Γ_R hregR.left.le (B := R)
  have hσ_pos : 0 < σ := div_pos (Nat.cast_pos.mpr hS_ne.card_pos) hR_pos
  have hσ_le1 : σ ≤ 1 := subset_density_le_one hS_sub hR_ne
  set k₂ := Nat.ceil (9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂))
  have hk₂_ge9 : 9 ≤ k₂ := by
    have hnn : 0 ≤ Real.logb 2 (1 / α₂) :=
      Real.logb_nonneg (by norm_num) (by rw [one_le_div hα₂_pos]; exact hα₂_le1)
    have h9 : (9 : ℝ) ≤ (k₂ : ℝ) :=
      le_trans (by linarith) (Nat.le_ceil (9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂)))
    exact_mod_cast h9
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  set ηR' : ℝ := 1 / (16 * (k₂ : ℝ) * 200 * max (1 : ℝ) (Γ_R.card : ℝ))
  obtain ⟨ρ_R', ⟨hρR'_lo, hρR'_hi⟩, hregR'⟩ :=
    exists_regularBohr_div_mul_200 Γ_R hregR (c := 16 * (k₂ : ℝ)) (by
      have h9 : (9 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk₂_ge9
      linarith)
  set a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
  have haa_nn : ∀ z : Vec n M, 0 ≤ corrB B₂ a₂ a₂ z := fun z => by
    dsimp only [corrB, corrG, a₂]
    refine mul_nonneg (div_nonneg zero_le_one hB₂_pos.le) (sum_nonneg fun y _ => ?_)
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hα₂_pos.le) (indSet_nonneg _ _))
      (mul_nonneg (inv_nonneg.mpr hα₂_pos.le) (indSet_nonneg _ _))
  obtain ⟨T₀, z₀, hT₀_sub, hT₀_ne, hτ_lb, hcorr_gt⟩ :=
    lemma_2_5_croot_sisask hregR hregR' haa_nn hS_sub hS_ne hk₂_ge9 hρR'_hi hheavy
  set R' := bohr Γ_R ρ_R'
  set τ := (T₀.card : ℝ) / (R'.card : ℝ)
  obtain ⟨hR'_ne, hR'_pos⟩ := bohr_nonempty_and_card_pos Γ_R hregR'.left.le (B := R')
  have hτ_pos : 0 < τ := div_pos (Nat.cast_pos.mpr hT₀_ne.card_pos) hR'_pos
  have hτ_le1 : τ ≤ 1 := subset_density_le_one hT₀_sub hR'_ne
  have hlog_α_lt {α' : ℝ} (hα'_pos : 0 < α') (hgt : (7 / 8 : ℝ) * α < α') :
      Real.logb 2 (2 / α') < 2 * L := by
    have hlt : 2 / α' < 2 * (2 / α) := by
      rw [div_lt_iff₀ hα'_pos, show 2 * (2 / α) * α' = (4 * α') / α by ring, lt_div_iff₀ hα_pos]
      linarith
    have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (div_pos (by norm_num) hα'_pos) hlt
    rw [Real.logb_mul (by norm_num) (div_pos (by norm_num) hα_pos).ne',
      Real.logb_self_eq_one (by norm_num)] at h1
    linarith
  have hlog_α₂ := hlog_α_lt hα₂_pos hα₂_gt78
  have hlog_α₃ := hlog_α_lt hα₃_pos hα₃_gt78
  obtain ⟨_, hk₂_lt, hq_lt⟩ := constant_chain_params hL₀ hL_ge1 hL_le hα₂_pos hα₂_le1
    hα₃_pos hα₃_le1 hlog_α₂ hlog_α₃ hσ_pos hσ_le1 hσ_lb hτ_pos hτ_le1 hτ_lb
  have hΔ_mass := lemma_2_6_step1_large_spectrum hB₂_ne inter_subset_right hA₂_ne hT₀_ne z₀
    (Nat.le_ceil _) hcorr_gt
  set Rmax := Nat.floor (16 * Real.log (5 / (2 * τ)))
  set q := Rmax + 1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  set ηB1 : ℝ := 1 / (8 * (q : ℝ) * 200 * max (1 : ℝ) (Γ_R.card : ℝ))
  obtain ⟨ρ_B1, ⟨hρB1_lo, hρB1_hi⟩, hregB1⟩ :=
    exists_regularBohr_div_mul_200 Γ_R hregR' (c := 8 * (q : ℝ)) (by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.succ_pos Rmax)
      linarith)
  set ρ_cap : ℝ := ((2 : ℝ) ^ (-23 : ℤ) * α₂ ^ 2 / (200 * D)) * ρ₂
  have hρ_cap_pos : 0 < ρ_cap :=
    mul_pos (div_pos (mul_pos (by norm_num) (sq_pos_of_pos hα₂_pos))
      (mul_pos (by norm_num) hD_pos)) hreg₂.left
  obtain ⟨Λ, ρ_new, _, hΛ_card, hreg_new, hρnew_lo, hρnew_hi, hΔ_flat⟩ :=
    lemma_2_6_step2_maximal_chang hregR' hregB1 hT₀_sub hT₀_ne hρB1_hi hρ_cap_pos
  have hρ_new_shell : ρ_new ≤ ρ_cap :=
    hρnew_hi.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨xStar, hxStar_gt⟩ := lemma_2_6_step3_density_increment hodd hreg₂ hreg_new hα_pos
    inter_subset_right hρ_new_shell hα₂_lo hΔ_mass hΔ_flat
  refine ⟨Γ_R ∪ Λ, ρ_new, A'.image (· - xStar), hreg_new,
    threeAPFree_image_sub hfree' xStar, ?_, ?_, ?_⟩
  · have hsub_A2 : A₂ ∩ (bohr (Γ_R ∪ Λ) ρ_new).image (· + xStar) ⊆
        A' ∩ (bohr (Γ_R ∪ Λ) ρ_new).image (· + xStar) := fun x hx =>
      mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).left).left, (mem_inter.mp hx).right⟩
    have hcard_le :
        ((A₂ ∩ (bohr (Γ_R ∪ Λ) ρ_new).image (· + xStar)).card : ℝ) ≤
          ((A' ∩ (bohr (Γ_R ∪ Λ) ρ_new).image (· + xStar)).card : ℝ) := by
      exact_mod_cast card_le_card hsub_A2
    rw [card_inter_image_add_eq]
    exact hxStar_gt.le.trans (div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _))
  · have hu : ((Γ_R ∪ Λ).card : ℝ) ≤ (Γ.card : ℝ) + (Λ.card : ℝ) := by
      have h1 : (Γ_R ∪ Λ).card ≤ Γ_R.card + Λ.card := card_union_le _ _
      rw [hΓR_card] at h1
      exact_mod_cast h1
    have hΛ_lt : (Λ.card : ℝ) < (2 : ℝ) ^ 58 * L₀ ^ 6 := by
      have h1 : (Λ.card : ℝ) ≤ (Rmax : ℝ) := by exact_mod_cast hΛ_card
      have h2 : (Rmax : ℝ) < (q : ℝ) := by dsimp only [q]; push_cast; linarith
      linarith
    push_cast; linarith
  · have hDR_eq : max (1 : ℝ) (Γ_R.card : ℝ) = D := by dsimp only [D, d]; rw [hΓR_card]
    rw [hDR_eq] at hρR'_lo hρB1_lo hρnew_lo
    have hΛ_lt_q : (Λ.card : ℝ) < (q : ℝ) := by
      have h1 : (Λ.card : ℝ) ≤ (Rmax : ℝ) := by exact_mod_cast hΛ_card
      have h2 : (Rmax : ℝ) < (q : ℝ) := by dsimp only [q]; push_cast; linarith
      linarith
    exact logb_new_radius_le hL₀ hL_le hD_pos hlog_D hlog200 hreg.left hreg₂.left hreg₃.left
      hreg₄.left hregR.left hregR'.left hregB1.left hreg_new.left hρ₄_le_ρR hα₂_pos hlog_α₂
      hk₂_pos hk₂_lt hq_pos hq_lt hΛ_lt_q hρ_lb hlog_ρ2 hlog_ρ3 hlog_ρ4 hρR'_lo hρB1_lo hρnew_lo

/-- One density-increment step in the Kelley–Meka / Bloom–Sisask iteration (combining Lemmas
2.1–2.6 and the explicit constant chain). -/
lemma density_increment_step {n M : ℕ} [NeZero M] (hodd : Odd M)
    {L₀ : ℝ} (hL₀ : 1 ≤ L₀) {t : ℕ} (ht : (t : ℝ) < (2 : ℝ) ^ 23 * L₀)
    {Γ : Finset (Vec n M)} {ρ : ℝ} (hreg : IsRegularBohr Γ ρ)
    {A : Finset (Vec n M)} (hfree : ThreeAPFree (A : Set (Vec n M)))
    (hα_pos : 0 < ((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ))
    (hL_le : Real.logb 2 (2 / (((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ))) ≤ L₀)
    (hΓ_card : (Γ.card : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ 58 * L₀ ^ 6)
    (hρ_lb : Real.logb 2 (1 / ρ) ≤ 2 + (t : ℝ) * (2 : ℝ) ^ 10 * L₀) :
    let α := ((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ)
    (∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ρ₂ ≤ 1 / 2 ∧ Real.logb 2 (1 / ρ₂) < (2 : ℝ) ^ 35 * L₀ ^ 2 ∧
      α ^ 2 * ((bohr Γ ρ₂).card : ℝ) < 32) ∨
    (∃ (Γ' : Finset (Vec n M)) (ρ' : ℝ) (A' : Finset (Vec n M)),
      IsRegularBohr Γ' ρ' ∧ ThreeAPFree (A' : Set (Vec n M)) ∧
      (1 + (2 : ℝ) ^ (-22 : ℤ)) * α ≤ ((A' ∩ bohr Γ' ρ').card : ℝ) / ((bohr Γ' ρ').card : ℝ) ∧
      (Γ'.card : ℝ) ≤ ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 58 * L₀ ^ 6 ∧
      Real.logb 2 (1 / ρ') ≤ 2 + ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 10 * L₀) := by
  classical
  dsimp only
  set B₀ := bohr Γ ρ
  set α := ((A ∩ B₀).card : ℝ) / (B₀.card : ℝ)
  set d : ℝ := (Γ.card : ℝ)
  set D : ℝ := max (1 : ℝ) d
  obtain ⟨hB₀_ne, hB₀_pos⟩ := bohr_nonempty_and_card_pos Γ hreg.left.le
  have hα_le1 : α ≤ 1 := subset_density_le_one inter_subset_right hB₀_ne
  obtain ⟨hD_ge1, _, hD_pos⟩ := max_one_card_bounds Γ (d := d) (D := D)
  set L := Real.logb 2 (2 / α)
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L]
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by rw [le_div_iff₀ hα_pos]; linarith)
  -- Bound `logb 2 D < 88 * L₀`.
  have hD_le : D ≤ (2 : ℝ) ^ 81 * L₀ ^ 7 := by
    dsimp only [D]
    refine max_le ?_ ?_
    · have h17 : (1 : ℝ) ≤ L₀ ^ 7 := one_le_pow₀ hL₀
      linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 81 by norm_num]
    calc
      d ≤ (t : ℝ) * (2 : ℝ) ^ 58 * L₀ ^ 6 := hΓ_card
      _ ≤ ((2 : ℝ) ^ 23 * L₀) * (2 : ℝ) ^ 58 * L₀ ^ 6 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ht.le (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ 81 * L₀ ^ 7 := by ring
  have hlog_D : Real.logb 2 D < 88 * L₀ := by
    have h1 : Real.logb 2 D ≤ Real.logb 2 ((2 : ℝ) ^ 81 * L₀ ^ 7) :=
      Real.logb_le_logb_of_le (by norm_num) hD_pos hD_le
    have h2 : Real.logb 2 ((2 : ℝ) ^ 81 * L₀ ^ 7) = 81 + 7 * Real.logb 2 L₀ := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_ofNat, Nat.cast_ofNat]
    have h3 : Real.logb 2 L₀ < L₀ := logb_two_lt_self (by linarith)
    linarith
  have hlog200 : Real.logb 2 200 < 8 := by
    have h1 : Real.logb 2 200 < Real.logb 2 ((2 : ℝ) ^ (8 : ℕ)) :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_ofNat] at h1
  -- Pick regular scales `ρ₂, ρ₃, ρ₄`.
  set η₂ : ℝ := (2 : ℝ) ^ (-25 : ℤ) * α / (200 * D)
  set η₃ : ℝ := (2 : ℝ) ^ (-7 : ℤ) * α / (200 * D)
  set η₄ : ℝ := (2 : ℝ) ^ (-7 : ℤ) * α ^ 2 / (200 * D)
  have hη₂_pos : 0 < η₂ := by dsimp only [η₂]; positivity
  have hη₂_le1 : η₂ ≤ 1 := by
    dsimp only [η₂]; rw [div_le_one (by positivity)]
    have h1 : (2 : ℝ) ^ (-25 : ℤ) * α ≤ 1 := by norm_num; linarith
    linarith
  obtain ⟨ρ₂, ⟨hρ₂_lo, hρ₂_hi⟩, hreg₂⟩ := exists_isRegularBohr Γ
    (mul_pos hη₂_pos hreg.left) ((mul_le_of_le_one_left hreg.left.le hη₂_le1).trans hreg.right.left)
  have hlog_drop {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {k m : ℕ} (hm : m ≤ k + 1)
      (hlo : ((2 : ℝ) ^ (-(k : ℤ)) * α ^ m / (200 * D)) * r₁ / 2 ≤ r₂) :
      Real.logb 2 (r₁ / r₂) < ((k + 1 - m : ℕ) : ℝ) + 8 + 88 * L₀ + (m : ℝ) * L₀ := by
    have hrat : r₁ / r₂ ≤ (2 : ℝ) ^ (k + 1 - m) * 200 * D * (2 / α) ^ m := by
      rw [div_le_iff₀ hr₂]
      have hpow : (2 : ℝ) ^ (k + 1 - m) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(k : ℤ)) = 2 := by
        rw [← pow_add, show k + 1 - m + m = k + 1 by omega, ← zpow_natCast,
          ← zpow_add₀ (by norm_num)]
        norm_num
      have h1 : r₁ = ((2 : ℝ) ^ (k + 1 - m) * 200 * D * (2 / α) ^ m) *
          (((2 : ℝ) ^ (-(k : ℤ)) * α ^ m / (200 * D)) * r₁ / 2) := by
        have hαm : α ^ m ≠ 0 := pow_ne_zero m hα_pos.ne'
        rw [div_pow]
        calc
          r₁ = (2 / 2) * r₁ := by ring
          _ = ((2 : ℝ) ^ (k + 1 - m) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(k : ℤ)) / 2) * r₁ := by
                rw [hpow]
          _ = ((2 : ℝ) ^ (k + 1 - m) * 200 * D * ((2 : ℝ) ^ m / α ^ m)) *
                (((2 : ℝ) ^ (-(k : ℤ)) * α ^ m / (200 * D)) * r₁ / 2) := by
                field_simp [hD_pos.ne', hαm]
      rw [h1]
      exact mul_le_mul_of_nonneg_left hlo
        (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num)) hD_pos.le)
          (pow_nonneg (div_nonneg (by norm_num) hα_pos.le) m))
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (div_pos hr₁ hr₂) hrat
    have h2 : Real.logb 2 ((2 : ℝ) ^ (k + 1 - m) * 200 * D * (2 / α) ^ m) =
        ((k + 1 - m : ℕ) : ℝ) + Real.logb 2 200 + Real.logb 2 D + (m : ℝ) * L := by
      dsimp only [L]
      have ha1 : (2 : ℝ) ^ (k + 1 - m) ≠ 0 := pow_ne_zero _ (by norm_num)
      have ha2 : (2 : ℝ) ^ (k + 1 - m) * 200 ≠ 0 := mul_ne_zero ha1 (by norm_num)
      have ha3 : (2 : ℝ) ^ (k + 1 - m) * 200 * D ≠ 0 := mul_ne_zero ha2 hD_pos.ne'
      have ha4 : (2 / α) ^ m ≠ 0 := pow_ne_zero _ (div_ne_zero (by norm_num) hα_pos.ne')
      rw [Real.logb_mul ha3 ha4, Real.logb_mul ha2 hD_pos.ne',
        Real.logb_mul ha1 (by norm_num),
        Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hL_mul : (m : ℝ) * L ≤ (m : ℝ) * L₀ := mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg m)
    linarith
  have hlog_ρ2 : Real.logb 2 (ρ / ρ₂) < 34 + 89 * L₀ := by
    have h := hlog_drop hreg.left hreg₂.left (k := 25) (m := 1) (by omega)
      (by simpa [η₂] using hρ₂_lo)
    norm_num at h; linarith
  -- Check small-set guard **(HB)**: if `α ^ 2 * |B₂| < 32`, return termination (Left).
  by_cases hHB : 32 ≤ α ^ 2 * ((bohr Γ ρ₂).card : ℝ)
  · right
    have hη₃_pos : 0 < η₃ := by dsimp only [η₃]; positivity
    have hη₃_le1 : η₃ ≤ 1 := by
      dsimp only [η₃]; rw [div_le_one (by positivity)]
      have h1 : (2 : ℝ) ^ (-7 : ℤ) * α ≤ 1 := by norm_num; linarith
      linarith
    obtain ⟨ρ₃, ⟨hρ₃_lo, hρ₃_hi⟩, hreg₃⟩ := exists_isRegularBohr Γ
      (mul_pos hη₃_pos hreg₂.left)
      ((mul_le_of_le_one_left hreg₂.left.le hη₃_le1).trans hreg₂.right.left)
    have hη₄_pos : 0 < η₄ := by dsimp only [η₄]; positivity
    have hη₄_le1 : η₄ ≤ 1 :=
      (scaled_sq_div_200_le_inv_100 (by norm_num) hα_pos.le hα_le1 hD_pos).trans
        (by rw [div_le_one (by positivity)]; linarith)
    obtain ⟨ρ₄, ⟨hρ₄_lo, hρ₄_hi⟩, hreg₄⟩ := exists_isRegularBohr Γ
      (mul_pos hη₄_pos hreg₃.left)
      ((mul_le_of_le_one_left hreg₃.left.le hη₄_le1).trans hreg₃.right.left)
    have hρ₄_le_ρ₃ : ρ₄ ≤ ρ₃ := hρ₄_hi.trans (mul_le_of_le_one_left hreg₃.left.le hη₄_le1)
    have hlog_ρ3 : Real.logb 2 (ρ₂ / ρ₃) < 16 + 89 * L₀ := by
      have h := hlog_drop hreg₂.left hreg₃.left (k := 7) (m := 1) (by omega)
        (by simpa [η₃] using hρ₃_lo)
      norm_num at h; linarith
    have hlog_ρ4 : Real.logb 2 (ρ₃ / ρ₄) < 16 + 90 * L₀ := by
      have h := hlog_drop hreg₃.left hreg₄.left (k := 7) (m := 2) (by omega)
        (by simpa [η₄] using hρ₄_lo)
      norm_num at h; linarith
    have hlog_split := @logb_one_div_eq_add_div
    have hΓ_succ : (Γ.card : ℝ) ≤ ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 58 * L₀ ^ 6 := by
      push_cast
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ 58 * L₀ ^ 6 := by positivity
      linarith
    -- Invoke Lemma 2.2.
    rcases lemma_2_2_alignment_and_holder hodd hreg hfree hreg₂ hreg₃ hreg₄ hα_pos
        hρ₂_hi hρ₃_hi hρ₄_hi hHB with hinc2 | hinc3 | hmain
    · obtain ⟨x₀, _, hx₀⟩ := hinc2
      refine ⟨Γ, ρ₂, A.image (· - x₀), hreg₂, threeAPFree_image_sub hfree x₀, ?_, hΓ_succ, ?_⟩
      · rwa [card_inter_image_add_eq]
      · rw [hlog_split hreg.left hreg₂.left]; push_cast; linarith
    · obtain ⟨x₀, _, hx₀⟩ := hinc3
      refine ⟨Γ, ρ₃, A.image (· - x₀), hreg₃, threeAPFree_image_sub hfree x₀, ?_, hΓ_succ, ?_⟩
      · rwa [card_inter_image_add_eq]
      · rw [hlog_split hreg.left hreg₃.left,
          show ρ / ρ₃ = (ρ / ρ₂) * (ρ₂ / ρ₃) by field_simp [hreg₂.left.ne', hreg₃.left.ne'],
          Real.logb_mul (div_pos hreg.left hreg₂.left).ne' (div_pos hreg₂.left hreg₃.left).ne']
        push_cast; linarith
    · obtain ⟨x₀, hα₂_lo, _, hα₃_lo, _, hp₁_ge2, hconv⟩ := hmain
      exact density_increment_main_pipeline hodd hL₀ hreg hreg₂ hreg₃ hreg₄
        (threeAPFree_image_sub hfree x₀) hα_pos hα_le1 hL_ge1 hL_le hlog_D hlog200
        hΓ_card hρ_lb hρ₃_hi hρ₄_le_ρ₃ hlog_ρ2 hlog_ρ3 hlog_ρ4 hα₂_lo hα₃_lo hp₁_ge2 hconv
  · left
    push Not at hHB
    refine ⟨ρ₂, hreg₂.left, hreg₂.right.left.trans (by norm_num), ?_, hHB⟩
    have hlog_split : Real.logb 2 (1 / ρ₂) = Real.logb 2 (1 / ρ) + Real.logb 2 (ρ / ρ₂) := by
      rw [← Real.logb_mul (one_div_pos.mpr hreg.left).ne' (div_pos hreg.left hreg₂.left).ne']
      congr 1; field_simp [hreg.left.ne', hreg₂.left.ne']
    rw [hlog_split]
    have hL₀sq : L₀ ≤ L₀ ^ 2 := by nlinarith
    have h1 : (t : ℝ) * (2 : ℝ) ^ 10 * L₀ ≤ (2 : ℝ) ^ 33 * L₀ ^ 2 := by
      calc
        (t : ℝ) * (2 : ℝ) ^ 10 * L₀ ≤ ((2 : ℝ) ^ 23 * L₀) * (2 : ℝ) ^ 10 * L₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.le (by positivity))
            (by linarith)
        _ = (2 : ℝ) ^ 33 * L₀ ^ 2 := by ring
    nlinarith

/-- Master iteration theorem (internal): proves Theorem 2.7(1) over `Fin n → ZMod M`. -/
lemma master_kelleyMeka_threshold {n M : ℕ} (_hn : 1 ≤ n) (hM : 3 ≤ M) (hodd : Odd M)
    {A : Finset (Vec n M)} (hA : A.Nonempty) (hfree : ThreeAPFree (A : Set (Vec n M))) :
    Real.logb 2 ((M : ℝ) ^ n) <
      (2 : ℝ) ^ 117 * (Real.logb 2 (2 * (M : ℝ) ^ n / (A.card : ℝ))) ^ 9 := by
  have : NeZero M := ⟨by omega⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (by omega)) n
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hA_le_G : (A.card : ℝ) ≤ (M : ℝ) ^ n := by
    have h1 : A.card ≤ Fintype.card (Vec n M) := card_le_univ A
    rw [card_vec] at h1
    exact_mod_cast h1
  set α₀ : ℝ := (A.card : ℝ) / ((M : ℝ) ^ n)
  have hα₀_pos : 0 < α₀ := div_pos hA_pos hM_pos
  have hα₀_le1 : α₀ ≤ 1 := (div_le_one hM_pos).mpr hA_le_G
  set L₀ : ℝ := Real.logb 2 (2 * (M : ℝ) ^ n / (A.card : ℝ))
  have h2α₀ : 2 / α₀ = 2 * (M : ℝ) ^ n / (A.card : ℝ) := by
    dsimp only [α₀]; field_simp [hM_pos.ne', hA_pos.ne']
  have hL₀_ge1 : 1 ≤ L₀ := by
    dsimp only [L₀]
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by rw [le_div_iff₀ hA_pos]; linarith)
  set Tmax : ℕ := Nat.ceil ((2 : ℝ) ^ 23 * L₀)
  -- State invariant at step `t`.
  let ValidState : ℕ → Prop := fun t =>
    ∃ (Γ : Finset (Vec n M)) (ρ : ℝ) (At : Finset (Vec n M)),
      IsRegularBohr Γ ρ ∧ ThreeAPFree (At : Set (Vec n M)) ∧
      α₀ * (1 + (2 : ℝ) ^ (-22 : ℤ)) ^ t ≤
        ((At ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ) ∧
      (Γ.card : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ 58 * L₀ ^ 6 ∧
      Real.logb 2 (1 / ρ) ≤ 2 + (t : ℝ) * (2 : ℝ) ^ 10 * L₀
  -- Any valid state at step `t` forces `(t : ℝ) < 2 ^ 23 * L₀` (so `t < Tmax`).
  have ht_lt : ∀ t, ValidState t → (t : ℝ) < (2 : ℝ) ^ 23 * L₀ := by
    intro t ⟨Γ, ρ, At, hreg, _, hα_lb, _, _⟩
    have hB_pos : (0 : ℝ) < ((bohr Γ ρ).card : ℝ) :=
      Nat.cast_pos.mpr (bohr_nonempty Γ hreg.left.le).card_pos
    have hα_le1 : ((At ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ) ≤ 1 := by
      rw [div_le_one hB_pos]; exact_mod_cast card_le_card inter_subset_right
    have hpow_le : (1 + (2 : ℝ) ^ (-22 : ℤ)) ^ t ≤ 1 / α₀ := by
      rw [le_div_iff₀ hα₀_pos, mul_comm]; exact hα_lb.trans hα_le1
    have hlog_pow : (t : ℝ) * Real.logb 2 (1 + (2 : ℝ) ^ (-22 : ℤ)) ≤ Real.logb 2 (1 / α₀) := by
      rw [← Real.logb_pow]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_le
    have hlog_step : (2 : ℝ) ^ (-22 : ℤ) ≤ Real.logb 2 (1 + (2 : ℝ) ^ (-22 : ℤ)) :=
      logb_two_one_add_ge (by norm_num) (by norm_num)
    have hlog_lt : Real.logb 2 (1 / α₀) < L₀ := by
      dsimp only [L₀]; rw [← h2α₀]
      exact Real.logb_lt_logb (by norm_num) (by positivity)
        (div_lt_div_of_pos_right (by norm_num) hα₀_pos)
    have ht22 : (t : ℝ) * (2 : ℝ) ^ (-22 : ℤ) < L₀ :=
      (mul_le_mul_of_nonneg_left hlog_step (Nat.cast_nonneg t)).trans_lt
        (hlog_pow.trans_lt hlog_lt)
    have h22 : (2 : ℝ) ^ 22 * (2 : ℝ) ^ (-22 : ℤ) = 1 := by norm_num
    have hmul := mul_lt_mul_of_pos_left ht22 (by positivity : (0 : ℝ) < (2 : ℝ) ^ 22)
    have hlhs : (2 : ℝ) ^ 22 * ((t : ℝ) * (2 : ℝ) ^ (-22 : ℤ)) = (t : ℝ) := by
      linear_combination (t : ℝ) * h22
    linarith
  -- Induction on remaining steps `k` from `0` to `Tmax`.
  have hind : ∀ k ≤ Tmax, ValidState (Tmax - k) →
      Real.logb 2 ((M : ℝ) ^ n) < (2 : ℝ) ^ 117 * L₀ ^ 9 := by
    intro k
    induction k with
    | zero =>
      intro _ hst
      rw [Nat.sub_zero] at hst
      have hlt := ht_lt Tmax hst
      have hge : (2 : ℝ) ^ 23 * L₀ ≤ (Tmax : ℝ) := Nat.le_ceil _
      linarith
    | succ k ih =>
      intro hk hst
      set t := Tmax - (k + 1)
      have ht_bound : (t : ℝ) < (2 : ℝ) ^ 23 * L₀ := ht_lt t hst
      obtain ⟨Γ, ρ, At, hreg, hfree_t, hα_lb, hΓ_card, hρ_lb⟩ := hst
      set α := ((At ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ)
      have hα_ge_α₀ : α₀ ≤ α := by
        have h1 : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ (-22 : ℤ)) ^ t := one_le_pow₀ (by norm_num)
        exact (le_mul_of_one_le_right hα₀_pos.le h1).trans hα_lb
      have hα_pos : 0 < α := lt_of_lt_of_le hα₀_pos hα_ge_α₀
      have hL_le : Real.logb 2 (2 / α) ≤ L₀ := by
        dsimp only [L₀]; rw [← h2α₀]
        exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
          (div_le_div_of_nonneg_left (by norm_num) hα₀_pos hα_ge_α₀)
      rcases density_increment_step hodd hL₀_ge1 ht_bound hreg hfree_t hα_pos hL_le hΓ_card hρ_lb
        with hterm | hnext
      · -- Termination: Dirichlet volume bound yields `logb 2 (M ^ n) < 2 ^ 117 * L₀ ^ 9`.
        obtain ⟨ρ₂, hρ₂_pos, hρ₂_le, hlog_ρ₂, hsmall⟩ := hterm
        have hB₂_pos : (0 : ℝ) < ((bohr Γ ρ₂).card : ℝ) :=
          Nat.cast_pos.mpr (bohr_nonempty Γ hρ₂_pos.le).card_pos
        have hdir := card_bohr_ge_dirichlet Γ hρ₂_pos hρ₂_le
        have hB₂_lt : ((bohr Γ ρ₂).card : ℝ) < 8 * (2 / α₀) ^ 2 := by
          have h1 : α₀ ^ 2 * ((bohr Γ ρ₂).card : ℝ) ≤ α ^ 2 * ((bohr Γ ρ₂).card : ℝ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα₀_pos.le hα_ge_α₀ 2) hB₂_pos.le
          have h2 : α₀ ^ 2 * ((bohr Γ ρ₂).card : ℝ) < 32 := h1.trans_lt hsmall
          have h3 : ((bohr Γ ρ₂).card : ℝ) < 32 / α₀ ^ 2 := by
            rwa [lt_div_iff₀ (sq_pos_of_pos hα₀_pos), mul_comm]
          have h4 : (32 : ℝ) / α₀ ^ 2 = 8 * (2 / α₀) ^ 2 := by ring
          rwa [h4] at h3
        have hlog_B2 : Real.logb 2 ((bohr Γ ρ₂).card : ℝ) < 3 + 2 * L₀ := by
          have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hB₂_pos hB₂_lt
          have h2 : Real.logb 2 (8 * (2 / α₀) ^ 2) = 3 + 2 * L₀ := by
            dsimp only [L₀]; rw [← h2α₀]
            rw [Real.logb_mul (by norm_num) (by positivity),
              show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
              Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
              Nat.cast_ofNat, Nat.cast_ofNat]
          linarith
        have hlog_dir : Real.logb 2 ((M : ℝ) ^ n) ≤
            Real.logb 2 ((bohr Γ ρ₂).card : ℝ) + (Γ.card : ℝ) * (1 + Real.logb 2 (1 / ρ₂)) := by
          have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hdir
          rw [Real.logb_mul hM_pos.ne' (by positivity), Real.logb_pow (x := ρ₂ / 2)] at h1
          have hlog_half : Real.logb 2 (ρ₂ / 2) = -(1 + Real.logb 2 (1 / ρ₂)) := by
            rw [Real.logb_div hρ₂_pos.ne' (by norm_num), Real.logb_self_eq_one (by norm_num),
              Real.logb_div (by norm_num) hρ₂_pos.ne', Real.logb_one]
            ring
          rw [hlog_half] at h1
          linarith
        have hΓ_lt : (Γ.card : ℝ) < (2 : ℝ) ^ 81 * L₀ ^ 7 := by
          calc
            (Γ.card : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ 58 * L₀ ^ 6 := hΓ_card
            _ < ((2 : ℝ) ^ 23 * L₀) * (2 : ℝ) ^ 58 * L₀ ^ 6 :=
                mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ht_bound (by positivity))
                  (by positivity)
            _ = (2 : ℝ) ^ 81 * L₀ ^ 7 := by ring
        have h1ρ₂_nn : 0 ≤ 1 + Real.logb 2 (1 / ρ₂) := by
          have : 0 ≤ Real.logb 2 (1 / ρ₂) :=
            Real.logb_nonneg (by norm_num) (by rw [one_le_div hρ₂_pos]; linarith)
          linarith
        have hprod : (Γ.card : ℝ) * (1 + Real.logb 2 (1 / ρ₂)) ≤
            ((2 : ℝ) ^ 81 * L₀ ^ 7) * (1 + (2 : ℝ) ^ 35 * L₀ ^ 2) :=
          mul_le_mul hΓ_lt.le (by linarith) h1ρ₂_nn (by positivity)
        have hL9 : L₀ ≤ L₀ ^ 9 := by
          have h8 : 1 ≤ L₀ ^ 8 := one_le_pow₀ hL₀_ge1
          nlinarith [show L₀ ^ 9 = L₀ * L₀ ^ 8 by ring]
        have hL7 : L₀ ^ 7 ≤ L₀ ^ 9 := by
          have h2 : 1 ≤ L₀ ^ 2 := one_le_pow₀ hL₀_ge1
          nlinarith [show L₀ ^ 9 = L₀ ^ 7 * L₀ ^ 2 by ring]
        have h1_L9 : 1 ≤ L₀ ^ 9 := one_le_pow₀ hL₀_ge1
        have hcoeff : 3 + 2 * L₀ + ((2 : ℝ) ^ 81 * L₀ ^ 7) * (1 + (2 : ℝ) ^ 35 * L₀ ^ 2) <
            (2 : ℝ) ^ 117 * L₀ ^ 9 := by
          have hexp : ((2 : ℝ) ^ 81 * L₀ ^ 7) * (1 + (2 : ℝ) ^ 35 * L₀ ^ 2) =
              (2 : ℝ) ^ 81 * L₀ ^ 7 + (2 : ℝ) ^ 116 * L₀ ^ 9 := by ring
          rw [hexp]
          have hnum : (3 : ℝ) + 2 + (2 : ℝ) ^ 81 + (2 : ℝ) ^ 116 < (2 : ℝ) ^ 117 := by norm_num
          nlinarith
        linarith
      · -- Density increment: advance to `t + 1 = Tmax - k`.
        obtain ⟨Γ', ρ', A', hreg', hfree', hα_inc, hΓ', hρ'⟩ := hnext
        have ht1 : t + 1 = Tmax - k := by dsimp only [t]; omega
        refine ih (by omega) ?_
        rw [← ht1]
        refine ⟨Γ', ρ', A', hreg', hfree', ?_, hΓ', hρ'⟩
        have hpow : α₀ * (1 + (2 : ℝ) ^ (-22 : ℤ)) ^ (t + 1) =
            (1 + (2 : ℝ) ^ (-22 : ℤ)) * (α₀ * (1 + (2 : ℝ) ^ (-22 : ℤ)) ^ t) := by
          rw [pow_succ]; ring
        rw [hpow]
        exact (mul_le_mul_of_nonneg_left hα_lb (by norm_num)).trans hα_inc
  -- Apply at `k = Tmax` with initial state `(∅, 1 / 4, A)`.
  have hbase : ValidState (Tmax - Tmax) := by
    rw [Nat.sub_self]
    refine ⟨∅, 1 / 4, A, isRegularBohr_empty (by norm_num) le_rfl, hfree, ?_, ?_, ?_⟩
    · simp only [pow_zero, mul_one, bohr_empty, inter_univ, card_univ, card_vec, Nat.cast_pow]
      exact le_rfl
    · simp only [card_empty, Nat.cast_zero, zero_mul, le_rfl]
    · simp only [Nat.cast_zero, zero_mul, add_zero]
      have h4 : (1 / (1 / 4 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_ofNat]
  exact hind Tmax le_rfl hbase

end KelleyMekaInternal

end Cslib.Combinatorics.Additive

public section

namespace Cslib.Combinatorics.Additive

open Finset Real

/-- **1. Master explicit-constant Kelley–Meka / Bloom–Sisask exponent-`1/9` threshold** on
`Fin n → ZMod M`, holding uniformly for every `n : ℕ` and every odd `M : ℕ` (prime or composite,
zero `O(·)` constants; `2 ^ 117 = (2 ^ 13) ^ 9`). -/
theorem logb_card_lt_kelleyMeka_of_threeAPFree {n M : ℕ} (hodd : Odd M)
    {A : Finset (Fin n → ZMod M)} (hA : A.Nonempty)
    (hfree : ThreeAPFree (A : Set (Fin n → ZMod M))) :
    Real.logb 2 ((M : ℝ) ^ n) <
      (2 : ℝ) ^ 117 * (Real.logb 2 (2 * (M : ℝ) ^ n / (A.card : ℝ))) ^ 9 := by
  have hM_ne : M ≠ 0 := by obtain ⟨k, rfl⟩ := hodd; omega
  have : NeZero M := ⟨hM_ne⟩
  by_cases hdeg : n = 0 ∨ M = 1
  · have hMn : M ^ n = 1 := by rcases hdeg with rfl | rfl <;> simp
    have hcard_le : A.card ≤ 1 := by
      have h := card_le_univ A
      rwa [TorusBohr.card_vec, hMn] at h
    have hcard_eq : A.card = 1 := le_antisymm hcard_le hA.card_pos
    have hMnR : (M : ℝ) ^ n = 1 := by exact_mod_cast hMn
    rw [hMnR, hcard_eq, Nat.cast_one, Real.logb_one, mul_one, div_one,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  · push Not at hdeg
    have hn : 1 ≤ n := by omega
    have hM : 3 ≤ M := by obtain ⟨k, rfl⟩ := hodd; omega
    exact KelleyMekaInternal.master_kelleyMeka_threshold hn hM hodd hA hfree

/-- **2. Explicit quasipolynomial 3-AP upper bound on `Fin n → ZMod M`** (`∀ n : ℕ, ∀ odd M : ℕ`,
uniform in both `n` and `M`). -/
theorem card_le_kelleyMeka_of_threeAPFree_pi {n M : ℕ} (hodd : Odd M)
    {A : Finset (Fin n → ZMod M)}
    (hfree : ThreeAPFree (A : Set (Fin n → ZMod M))) :
    (A.card : ℝ) ≤ 2 * (M : ℝ) ^ n *
      (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 ((M : ℝ) ^ n)) ^ ((1 : ℝ) / 9))) := by
  have hM_ne : M ≠ 0 := by obtain ⟨k, rfl⟩ := hodd; omega
  have : NeZero M := ⟨hM_ne⟩
  by_cases hdeg : n = 0 ∨ M = 1
  · have hMn : M ^ n = 1 := by rcases hdeg with rfl | rfl <;> simp
    have hcard_le : A.card ≤ 1 := by
      have h := card_le_univ A
      rwa [TorusBohr.card_vec, hMn] at h
    have hMnR : (M : ℝ) ^ n = 1 := by exact_mod_cast hMn
    rw [hMnR, Real.logb_one, Real.zero_rpow (by norm_num : ((1 : ℝ) / 9) ≠ 0),
      mul_zero, neg_zero, Real.rpow_zero, mul_one, mul_one]
    exact_mod_cast hcard_le.trans (by omega : 1 ≤ 2)
  · push Not at hdeg
    have hn : 1 ≤ n := by omega
    have hM : 3 ≤ M := by obtain ⟨k, rfl⟩ := hodd; omega
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp only [card_empty, Nat.cast_zero]; positivity
    have hM_pos : (0 : ℝ) < (M : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (by omega)) n
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hthresh := logb_card_lt_kelleyMeka_of_threeAPFree hodd hA hfree
    set G : ℝ := (M : ℝ) ^ n
    set L : ℝ := Real.logb 2 (2 * G / (A.card : ℝ))
    have hA_le_G : (A.card : ℝ) ≤ G := by
      have h1 : A.card ≤ Fintype.card (Fin n → ZMod M) := card_le_univ A
      rw [TorusBohr.card_vec] at h1
      dsimp only [G]
      exact_mod_cast h1
    have hL_pos : 0 < L := by
      dsimp only [L]
      have hge2 : (2 : ℝ) ≤ 2 * G / (A.card : ℝ) := by rw [le_div_iff₀ hA_pos]; linarith
      exact lt_of_lt_of_le zero_lt_one (by
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hge2)
    have hlogG_pos : 0 < Real.logb 2 G := by
      dsimp only [G]
      have h3 : (3 : ℝ) ≤ (M : ℝ) ^ n := by
        have h1 : 3 ≤ M ^ n := le_trans hM (Nat.le_self_pow (by omega) M)
        exact_mod_cast h1
      exact Real.logb_pos (by norm_num) (by linarith)
    -- Take `(1 / 9)`-th power of `log₂ G < (2 ^ 13 * L) ^ 9`.
    have hrew : (2 : ℝ) ^ 117 * L ^ 9 = ((2 : ℝ) ^ 13 * L) ^ 9 := by rw [mul_pow]; norm_num
    rw [hrew] at hthresh
    have hrpow := Real.rpow_lt_rpow hlogG_pos.le hthresh (by norm_num : (0 : ℝ) < (1 : ℝ) / 9)
    rw [← Real.rpow_natCast ((2 : ℝ) ^ 13 * L) 9, ← Real.rpow_mul (by positivity)] at hrpow
    norm_num at hrpow
    have hL_gt : (2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 G) ^ ((1 : ℝ) / 9) < L := by
      have hmul := mul_lt_mul_of_pos_left hrpow (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-13 : ℤ))
      have hcan : (2 : ℝ) ^ (-13 : ℤ) * (8192 * L) = L := by norm_num; ring
      rwa [hcan] at hmul
    -- Exponentiate `2 ^ (...) < 2 * G / |A|`.
    have hexp := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hL_gt
    have h2L : (2 : ℝ) ^ L = 2 * G / (A.card : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    rw [h2L, lt_div_iff₀ hA_pos] at hexp
    have hneg : (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 G) ^ ((1 : ℝ) / 9))) *
        (2 : ℝ) ^ ((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 G) ^ ((1 : ℝ) / 9)) = 1 := by
      rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
    have hmul := mul_lt_mul_of_pos_right hexp
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
        (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 G) ^ ((1 : ℝ) / 9))))
    have hlhs :
        (2 : ℝ) ^ ((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 G) ^ ((1 : ℝ) / 9)) * (A.card : ℝ) *
        (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 G) ^ ((1 : ℝ) / 9))) = (A.card : ℝ) := by
      linear_combination (A.card : ℝ) * hneg
    rw [hlhs] at hmul
    exact hmul.le

/-- **3. Explicit quasipolynomial 3-AP upper bound on cyclic groups `ZMod M`** (`∀ odd M : ℕ`). -/
theorem card_le_kelleyMeka_of_threeAPFree_zmod {M : ℕ} (hodd : Odd M)
    {A : Finset (ZMod M)} (hfree : ThreeAPFree (A : Set (ZMod M))) :
    (A.card : ℝ) ≤ 2 * (M : ℝ) *
      (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 M) ^ ((1 : ℝ) / 9))) := by
  let lift : ZMod M → (Fin 1 → ZMod M) := fun a _ => a
  have hlift_inj : Function.Injective lift := fun a b h => congrFun h 0
  let A' : Finset (Fin 1 → ZMod M) := A.image lift
  have hcard : A'.card = A.card := card_image_of_injective A hlift_inj
  have hfree' : ThreeAPFree (A' : Set (Fin 1 → ZMod M)) := by
    intro x hx y hy z hz hap
    rcases mem_image.mp (mem_coe.mp hx) with ⟨a, ha, rfl⟩
    rcases mem_image.mp (mem_coe.mp hy) with ⟨b, hb, rfl⟩
    rcases mem_image.mp (mem_coe.mp hz) with ⟨c, hc, rfl⟩
    have hap0 : a + c = b + b := congrFun hap 0
    rw [hfree (mem_coe.mpr ha) (mem_coe.mpr hb) (mem_coe.mpr hc) hap0]
  have hpi := card_le_kelleyMeka_of_threeAPFree_pi (n := 1) hodd hfree'
  simpa only [hcard, pow_one] using hpi

/-- **4. Explicit Kelley–Meka / Bloom–Sisask exponent-`1/9` quasipolynomial Roth theorem on `ℕ`**
(valid for every `N : ℕ` with zero side conditions, using Mathlib's canonical `ThreeAPFree` and
`rothNumberNat`; strictly `< N` for all `N` with `log₂ N ≥ 2 ^ 135`). -/
theorem card_le_kelleyMeka_of_threeAPFree {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.range N) (hfree : ThreeAPFree (A : Set ℕ)) :
    (A.card : ℝ) ≤ 4 * (N : ℝ) *
      (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 N) ^ ((1 : ℝ) / 9))) := by
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · match N, hN2 with
    | 0, _ =>
      have hA0 : A = ∅ := subset_empty.mp (by simpa using hsub)
      simp only [hA0, card_empty, Nat.cast_zero, mul_zero, zero_mul, le_rfl]
    | 1, _ =>
      have hA1 : A.card ≤ 1 := (card_le_card hsub).trans (by simp)
      simp only [Nat.cast_one, Real.logb_one, Real.zero_rpow (by norm_num : ((1 : ℝ) / 9) ≠ 0),
        mul_zero, neg_zero, Real.rpow_zero, mul_one]
      have hA1r : (A.card : ℝ) ≤ 1 := by exact_mod_cast hA1
      linarith
  · set M : ℕ := 2 * N - 1
    have hodd : Odd M := ⟨N - 1, by dsimp only [M]; omega⟩
    have : NeZero M := ⟨by dsimp only [M]; omega⟩
    let castZ : ℕ → ZMod M := fun a => (a : ZMod M)
    have hinj : Set.InjOn castZ (A : Set ℕ) := by
      intro a ha b hb hab
      have haM : a < M :=
        lt_of_lt_of_le (mem_range.mp (hsub (mem_coe.mp ha))) (by dsimp only [M]; omega)
      have hbM : b < M :=
        lt_of_lt_of_le (mem_range.mp (hsub (mem_coe.mp hb))) (by dsimp only [M]; omega)
      have hval := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt haM, ZMod.val_natCast_of_lt hbM] at hval
    let Az : Finset (ZMod M) := A.image castZ
    have hcard : Az.card = A.card := card_image_of_injOn hinj
    have hfree_z : ThreeAPFree (Az : Set (ZMod M)) := by
      intro x hx y hy z hz hap
      rcases mem_image.mp (mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases mem_image.mp (mem_coe.mp hy) with ⟨b, hb, rfl⟩
      rcases mem_image.mp (mem_coe.mp hz) with ⟨c, hc, rfl⟩
      have haN : a < N := mem_range.mp (hsub ha)
      have hbN : b < N := mem_range.mp (hsub hb)
      have hcN : c < N := mem_range.mp (hsub hc)
      have hacM : a + c < M := by dsimp only [M]; omega
      have hbbM : b + b < M := by dsimp only [M]; omega
      have hap' : ((a + c : ℕ) : ZMod M) = ((b + b : ℕ) : ZMod M) := by
        simpa only [castZ, Nat.cast_add] using hap
      have hval := congrArg ZMod.val hap'
      rw [ZMod.val_natCast_of_lt hacM, ZMod.val_natCast_of_lt hbbM] at hval
      rw [hfree (mem_coe.mpr ha) (mem_coe.mpr hb) (mem_coe.mpr hc) hval]
    have hzm := card_le_kelleyMeka_of_threeAPFree_zmod hodd hfree_z
    rw [hcard] at hzm
    have hNM : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by dsimp only [M]; omega : N ≤ M)
    have hM2N : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by dsimp only [M]; omega : M ≤ 2 * N)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogN_nn : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ N))
    have hlog_le : Real.logb 2 (N : ℝ) ≤ Real.logb 2 (M : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hN_pos hNM
    have hrpow_le :
        (Real.logb 2 (N : ℝ)) ^ ((1 : ℝ) / 9) ≤ (Real.logb 2 (M : ℝ)) ^ ((1 : ℝ) / 9) :=
      Real.rpow_le_rpow hlogN_nn hlog_le (by norm_num)
    have hexp_le :
        (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 (M : ℝ)) ^ ((1 : ℝ) / 9))) ≤
          (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 (N : ℝ)) ^ ((1 : ℝ) / 9))) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hmul := mul_le_mul_of_nonneg_left hrpow_le
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-13 : ℤ))
      linarith
    calc
      (A.card : ℝ)
        ≤ 2 * (M : ℝ) *
            (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 (M : ℝ)) ^ ((1 : ℝ) / 9))) := hzm
      _ ≤ 2 * (2 * (N : ℝ)) *
            (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 (N : ℝ)) ^ ((1 : ℝ) / 9))) :=
          mul_le_mul (by linarith) hexp_le (by positivity) (by positivity)
      _ = 4 * (N : ℝ) *
            (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 (N : ℝ)) ^ ((1 : ℝ) / 9))) := by ring

/-- **5. Explicit quasipolynomial Roth bound on Mathlib's `rothNumberNat N`** (`∀ N : ℕ`, zero
side conditions). -/
theorem rothNumberNat_le_kelleyMeka (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 4 * (N : ℝ) *
      (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 N) ^ ((1 : ℝ) / 9))) := by
  obtain ⟨A, hsub, hcard, hfree⟩ := rothNumberNat_spec N
  rw [← hcard]
  exact card_le_kelleyMeka_of_threeAPFree hsub hfree

-- Concrete non-triviality regime check: at `N = 2 ^ (2 ^ 135)`, `rothNumberNat_le_kelleyMeka`
-- strictly beats the trivial bound `rothNumberNat N ≤ N` by a factor of `4`.
private example :
    let N : ℕ := 2 ^ (2 ^ 135)
    (rothNumberNat N : ℝ) ≤ (N : ℝ) / 4 := by
  intro N
  have hbound := rothNumberNat_le_kelleyMeka N
  have hlog : Real.logb 2 (N : ℝ) = (2 : ℝ) ^ (135 : ℕ) := by
    dsimp only [N]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have hrpow : (Real.logb 2 (N : ℝ)) ^ ((1 : ℝ) / 9) = (2 : ℝ) ^ (15 : ℕ) := by
    rw [hlog, ← Real.rpow_natCast (2 : ℝ) 135, ← Real.rpow_mul (by norm_num),
      show ((135 : ℕ) : ℝ) * ((1 : ℝ) / 9) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hexp : (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 (N : ℝ)) ^ ((1 : ℝ) / 9))) =
      (1 / 16 : ℝ) := by
    rw [hrpow, show -((2 : ℝ) ^ (-13 : ℤ) * (2 : ℝ) ^ (15 : ℕ)) = ((-4 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast]
    norm_num
  rw [hexp] at hbound
  linarith

end Cslib.Combinatorics.Additive

end
