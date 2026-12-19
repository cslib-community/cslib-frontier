/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.BesselIntegrals

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sonin Energy Monotonicity, First Positive Zeros, First-Zero Interlacing, and Rational Bounds

This module formalizes positivity, Sonin energy monotonicity, first positive zero existence,
first-zero interlacing, and explicit rational enclosures for `besselJReal ν`.

## Main definitions

* `Cslib.ForMathlib.Bessel.soninEnergy`: the Sonin energy functional
  `J_ν(x)^2 + (x^2 / (x^2 - ν^2)) * J_ν'(x)^2`.
* `Cslib.ForMathlib.Bessel.besselTerm`: the alternating-sign-stripped `n`-th power-series term
  `((x / 2)^2)^n / (n! * Γ(ν + 1 + n))` of `besselJReal ν x`.
* `Cslib.ForMathlib.Bessel.firstBesselZero`: the first positive zero `j_{ν, 1}` of `J_ν`.
* `Cslib.ForMathlib.Bessel.firstBesselDerivZero`: the first positive zero `j'_{ν, 1}` of `J_ν'`.

## Main results

* `Cslib.ForMathlib.Bessel.antitoneOn_soninEnergy_Ioi_abs`,
  `Cslib.ForMathlib.Bessel.antitoneOn_soninEnergy`: Sonin energy is antitone on `(|ν|, ∞)` for
  all `ν : ℝ` (and on `(ν, ∞)` for `0 ≤ ν`), proved directly from Bessel's ODE (`besselODE`).
* `Cslib.ForMathlib.Bessel.besselJReal_sq_add_deriv_sq_pos`: `J_ν(x)^2 + J_ν'(x)^2 > 0` for
  all `0 ≤ ν` and `0 < x`.
* `Cslib.ForMathlib.Bessel.besselJReal_ge_sum_range_even`,
  `Cslib.ForMathlib.Bessel.besselJReal_le_sum_range_odd`: shifted alternating-series lower and
  upper bounds for `besselJReal ν x`.
* `Cslib.ForMathlib.Bessel.exists_besselJReal_zero_of_nonneg`,
  `Cslib.ForMathlib.Bessel.firstBesselZero_spec`,
  `Cslib.ForMathlib.Bessel.firstBesselZero_gt`,
  `Cslib.ForMathlib.Bessel.besselJReal_firstBesselZero`,
  `Cslib.ForMathlib.Bessel.besselJReal_pos_of_Ioo_firstBesselZero`: existence of a positive zero,
  positivity on `(0, j_{ν, 1})`, and `j_{ν, 1} > ν` for `0 ≤ ν`.
* `Cslib.ForMathlib.Bessel.firstBesselDerivZero_spec`,
  `Cslib.ForMathlib.Bessel.firstBesselDerivZero_lt_firstBesselZero`,
  `Cslib.ForMathlib.Bessel.strictMonoOn_besselJReal_firstBesselDerivZero`,
  `Cslib.ForMathlib.Bessel.firstBesselZero_lt_succ`,
  `Cslib.ForMathlib.Bessel.firstBesselDerivZero_zero_eq`: first-zero interlacing
  `ν < j'_{ν, 1} < j_{ν, 1} < j_{ν + 1, 1}` (`0 < ν`), `j_{ν, 1} < j_{ν + 1, 1}` (`-1 < ν`), and
  `j'_{0, 1} = j_{1, 1}`.
* Rational enclosures: `240/100 < j_{0, 1} < 241/100`, `383/100 < j_{1, 1} < 384/100`, and
  `184/100 < j'_{1, 1} < 185/100`.

## References

* [N. Sonin, *Recherches sur les fonctions cylindriques et le développement des fonctions
  continues en séries*][Sonin1880], Math. Ann. 16 (1880), 1–80 (§I No. 1 eqs. (2)–(3), p. 2;
  §II No. 9 eq. (40), p. 11; §V eq. (85), p. 66): prerequisite recurrences and Bessel's ODE in
  `BesselIntegrals`. `Sonin1880` does not contain Sonin's later 1893 energy-monotonicity
  criterion; `antitoneOn_soninEnergy` is proved directly from `besselODE`.
* [A. Hurwitz, *Ueber die Nullstellen der Bessel'schen Function*][Hurwitz1889], Math. Ann. 33
  (1889), 246–266 (eqs. (1)–(3) and p. 246 overview of real zeros for `n ≥ -1`, Schläfli's
  monotonicity remark, and Heine/Hankel existence of infinitely many zeros, pp. 246–247):
  historical background. `Hurwitz1889` does not explicitly state `J_ν` / `J_{ν+1}` / `J'_ν`
  first-zero interlacing nor the explicit rational enclosures, and Hurwitz §5 (pp. 256–257,
  reality of all complex roots of `f_n(z) = 0` for `n > -2`, where
  `J_n(z) = (z/2)^n f_n(-z^2/4)`) is unformalized background. Zero-localization and first-zero
  theorems here work on `(0, ∞)` (and `[0, j'_{ν, 1}]` for
  `strictMonoOn_besselJReal_firstBesselDerivZero`) for `ν ≥ 0` (with `firstBesselZero_lt_succ` for
  `-1 < ν`, and `hasDerivAt_soninEnergy`, `antitoneOn_soninEnergy_Ioi_abs`,
  `firstBesselZero_le_of_zero`, and `firstBesselDerivZero_le_of_zero` for all `ν : ℝ`), prove no
  exclusion of non-real complex zeros or infinitude of zeros, and are proved directly from
  `besselODE`, Sturm comparison, Rolle's theorem, and alternating-series brackets.
-/

public section

namespace Cslib.ForMathlib.Bessel

open Set Filter Topology
open scoped Real Nat

/-! ### Sonin energy monotonicity and non-simultaneous vanishing -/

/-- The Sonin energy `J_ν(x)^2 + (x^2 / (x^2 - ν^2)) * J_ν'(x)^2`. -/
@[expose] noncomputable def soninEnergy (ν x : ℝ) : ℝ :=
  besselJReal ν x ^ 2 + x ^ 2 / (x ^ 2 - ν ^ 2) * deriv (besselJReal ν) x ^ 2

private lemma deriv_deriv_besselJReal_eq (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (besselJReal ν)) x =
      -(x * deriv (besselJReal ν) x + (x ^ 2 - ν ^ 2) * besselJReal ν x) / x ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hx.ne')]
  linear_combination besselODE ν hx

private lemma hasDerivAt_soninEnergy_coeff (ν : ℝ) {x : ℝ} (hx : |ν| < x) :
    HasDerivAt (fun t : ℝ => t ^ 2 / (t ^ 2 - ν ^ 2))
      (-(2 * x * ν ^ 2) / (x ^ 2 - ν ^ 2) ^ 2) x := by
  have hden : x ^ 2 - ν ^ 2 ≠ 0 := by nlinarith [sq_abs ν, abs_nonneg ν]
  have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 - ν ^ 2) (2 * x) x := by
    simpa using hnum.sub_const (ν ^ 2)
  have hdiv := hnum.div hd hden
  have hval : (2 * x * (x ^ 2 - ν ^ 2) - x ^ 2 * (2 * x)) / (x ^ 2 - ν ^ 2) ^ 2 =
      -(2 * x * ν ^ 2) / (x ^ 2 - ν ^ 2) ^ 2 := by ring
  exact hval ▸ hdiv

/-- Derivative of `soninEnergy ν` at `x > |ν|`. -/
theorem hasDerivAt_soninEnergy {ν x : ℝ} (hx : |ν| < x) :
    HasDerivAt (soninEnergy ν)
      (-(2 * x ^ 3 / (x ^ 2 - ν ^ 2) ^ 2 * deriv (besselJReal ν) x ^ 2)) x := by
  have hx0 : 0 < x := lt_of_le_of_lt (abs_nonneg ν) hx
  have hden : x ^ 2 - ν ^ 2 ≠ 0 := by nlinarith [sq_abs ν, abs_nonneg ν]
  have hJ : HasDerivAt (besselJReal ν) (deriv (besselJReal ν) x) x :=
    (hasDerivAt_besselJReal hx0).differentiableAt.hasDerivAt
  have hdJ : HasDerivAt (deriv (besselJReal ν)) (deriv (deriv (besselJReal ν)) x) x :=
    (hasDerivAt_deriv_besselJReal hx0).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun t => besselJReal ν t ^ 2)
      (2 * besselJReal ν x * deriv (besselJReal ν) x) x :=
    (hJ.fun_pow 2).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun t => deriv (besselJReal ν) t ^ 2)
      (2 * deriv (besselJReal ν) x * deriv (deriv (besselJReal ν)) x) x :=
    (hdJ.fun_pow 2).congr_deriv (by norm_num)
  have hcomb := h1.fun_add ((hasDerivAt_soninEnergy_coeff ν hx).fun_mul h2)
  have hval : 2 * besselJReal ν x * deriv (besselJReal ν) x +
      (-(2 * x * ν ^ 2) / (x ^ 2 - ν ^ 2) ^ 2 * deriv (besselJReal ν) x ^ 2 +
        x ^ 2 / (x ^ 2 - ν ^ 2) *
          (2 * deriv (besselJReal ν) x * deriv (deriv (besselJReal ν)) x)) =
      -(2 * x ^ 3 / (x ^ 2 - ν ^ 2) ^ 2 * deriv (besselJReal ν) x ^ 2) := by
    rw [deriv_deriv_besselJReal_eq ν hx0]
    field_simp [hden, hx0.ne']
    ring
  exact hcomb.congr_deriv hval

/-- Sonin energy is antitone on `(|ν|, ∞)` for every `ν : ℝ`. -/
theorem antitoneOn_soninEnergy_Ioi_abs (ν : ℝ) : AntitoneOn (soninEnergy ν) (Ioi |ν|) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi |ν|) ?_ ?_ ?_
  · exact fun x hx => (hasDerivAt_soninEnergy hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun x hx => (hasDerivAt_soninEnergy hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt (abs_nonneg ν) hx
    rw [(hasDerivAt_soninEnergy hx).deriv]
    exact neg_nonpos.mpr (by positivity)

/-- For `0 ≤ ν`, Sonin energy is antitone on `(ν, ∞)`. -/
theorem antitoneOn_soninEnergy {ν : ℝ} (hν : 0 ≤ ν) : AntitoneOn (soninEnergy ν) (Ioi ν) := by
  simpa [abs_of_nonneg hν] using antitoneOn_soninEnergy_Ioi_abs ν

private lemma besselJReal_sq_add_deriv_sq_pos_of_le {ν a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hpos : 0 < besselJReal ν a ^ 2 + deriv (besselJReal ν) a ^ 2) :
    0 < besselJReal ν b ^ 2 + deriv (besselJReal ν) b ^ 2 := by
  let C : ℝ := ν ^ 2 / a ^ 2 + 2 / a
  let E : ℝ → ℝ := fun t =>
    Real.exp (C * t) * (besselJReal ν t ^ 2 + deriv (besselJReal ν) t ^ 2)
  have hderiv : ∀ x, a ≤ x → HasDerivAt E (Real.exp (C * x) *
      (C * (besselJReal ν x ^ 2 + deriv (besselJReal ν) x ^ 2) +
        2 * besselJReal ν x * deriv (besselJReal ν) x +
        2 * deriv (besselJReal ν) x * deriv (deriv (besselJReal ν)) x)) x := fun x hax => by
    have hx0 : 0 < x := lt_of_lt_of_le ha hax
    have hJ := (hasDerivAt_besselJReal (ν := ν) hx0).differentiableAt.hasDerivAt
    have hdJ := (hasDerivAt_deriv_besselJReal (ν := ν) hx0).differentiableAt.hasDerivAt
    have hE := ((hasDerivAt_id x).const_mul C).exp
    exact (hE.fun_mul ((hJ.fun_pow 2).fun_add (hdJ.fun_pow 2))).congr_deriv (by
      dsimp only [id_eq]
      ring)
  have hmono : MonotoneOn E (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hderiv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
    fun x hx => by
      have hax : a ≤ x := (interior_subset hx).1
      have hx0 : 0 < x := lt_of_lt_of_le ha hax
      rw [(hderiv x hax).deriv]
      refine mul_nonneg (Real.exp_pos _).le (nonneg_of_mul_nonneg_right ?_ (sq_pos_of_pos hx0))
      have hnum : x ^ 2 * (C * (besselJReal ν x ^ 2 + deriv (besselJReal ν) x ^ 2) +
            2 * besselJReal ν x * deriv (besselJReal ν) x +
            2 * deriv (besselJReal ν) x * deriv (deriv (besselJReal ν)) x) =
          (C * x ^ 2 - ν ^ 2) * besselJReal ν x ^ 2 +
            (C * x ^ 2 - ν ^ 2 - 2 * x) * deriv (besselJReal ν) x ^ 2 +
            ν ^ 2 * (besselJReal ν x + deriv (besselJReal ν) x) ^ 2 := by
        linear_combination 2 * deriv (besselJReal ν) x * besselODE ν hx0
      have hca : ν ^ 2 ≤ ν ^ 2 / a ^ 2 * x ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha)]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg ν)
      have hca2 : 2 * x ≤ 2 / a * x ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]
        nlinarith
      have hCx : ν ^ 2 + 2 * x ≤ C * x ^ 2 := by simp only [C, add_mul]; linarith
      rw [hnum]
      nlinarith [sq_nonneg (besselJReal ν x), sq_nonneg (deriv (besselJReal ν) x),
        sq_nonneg (besselJReal ν x + deriv (besselJReal ν) x), sq_nonneg ν]
  have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  exact (mul_pos_iff_of_pos_left (Real.exp_pos (C * b))).mp
    (lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpos) hle)

/-! ### Alternating series brackets and small-argument positivity -/

/-- The alternating-sign-stripped `n`-th term `((x / 2)^2)^n / (n! * Γ(ν + 1 + n))` of the
`besselJReal ν x` power series (nonnegative for `-1 < ν`). -/
@[expose] noncomputable def besselTerm (ν x : ℝ) (n : ℕ) : ℝ :=
  ((x / 2) ^ 2) ^ n / (n ! * Real.Gamma (ν + 1 + n))

private lemma besselTerm_succ_le {ν x : ℝ} (hν : 0 ≤ ν) (k : ℕ)
    (hk : (x / 2) ^ 2 ≤ (k + 1 : ℝ) * (ν + 1 + k)) :
    besselTerm ν x (k + 1) ≤ besselTerm ν x k := by
  unfold besselTerm
  have hg : 0 < Real.Gamma (ν + 1 + k) := Real.Gamma_pos_of_pos (by positivity)
  have hgn : Real.Gamma (ν + 1 + (k + 1 : ℕ)) = (ν + 1 + k) * Real.Gamma (ν + 1 + k) := by
    rw [show ν + 1 + ((k + 1 : ℕ) : ℝ) = (ν + 1 + k) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
  have hden : 0 < (k ! : ℝ) * Real.Gamma (ν + 1 + k) := by positivity
  have heq : ((x / 2) ^ 2) ^ (k + 1) / (((k + 1)! : ℝ) * Real.Gamma (ν + 1 + (k + 1 : ℕ))) =
      ((x / 2) ^ 2 / (((k : ℝ) + 1) * (ν + 1 + k))) *
        (((x / 2) ^ 2) ^ k / ((k ! : ℝ) * Real.Gamma (ν + 1 + k))) := by
    rw [hgn, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp [hden.ne', show (k : ℝ) + 1 ≠ 0 by positivity, show ν + 1 + k ≠ 0 by positivity]
  rw [heq]
  refine mul_le_of_le_one_left (by positivity) ?_
  exact (div_le_one (by positivity)).mpr hk

private lemma antitone_besselTerm_shift {ν x : ℝ} (hν : 0 ≤ ν) (N : ℕ)
    (hN : (x / 2) ^ 2 ≤ (N + 1 : ℝ) * (ν + 1 + N)) :
    Antitone fun k : ℕ => besselTerm ν x (k + N) := by
  refine antitone_nat_of_succ_le fun k => ?_
  rw [show k + 1 + N = (k + N) + 1 by omega]
  refine besselTerm_succ_le hν (k + N) ?_
  have h1 : (N + 1 : ℝ) ≤ (k + N : ℕ) + 1 := by cast_linarith
  have h2 : ν + 1 + N ≤ ν + 1 + (k + N : ℕ) := by cast_linarith
  exact hN.trans (mul_le_mul h1 h2 (by positivity) (by positivity))

private lemma besselJReal_tsum_split {ν x : ℝ} (m : ℕ) (hx : 0 ≤ x) :
    besselJReal ν x = (x / 2) ^ ν *
      ((∑ i ∈ Finset.range (2 * m), (-1) ^ i * besselTerm ν x i) +
        ∑' k : ℕ, (-1) ^ k * besselTerm ν x (k + 2 * m)) := by
  rw [besselJReal_eq_tsum hx]
  congr 1
  have hsum : Summable fun n : ℕ => (-1) ^ n * besselTerm ν x n := by
    refine (summable_besselJReal_series ν x).congr fun n => ?_
    simp only [besselTerm, mul_div_assoc']
  have hsplit := hsum.sum_add_tsum_nat_add (2 * m)
  rw [show (∑' n : ℕ, (-1) ^ n * ((x / 2) ^ 2) ^ n / (n ! * Real.Gamma (ν + 1 + n))) =
      ∑' n : ℕ, (-1) ^ n * besselTerm ν x n from
    tsum_congr fun n => by simp only [besselTerm, mul_div_assoc'], ← hsplit]
  congr 1
  refine tsum_congr fun k => ?_
  simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma besselJReal_shift_hasSum (ν x : ℝ) (m : ℕ) :
    HasSum (fun j : ℕ => (-1) ^ j * besselTerm ν x (j + 2 * m))
      (∑' j : ℕ, (-1) ^ j * besselTerm ν x (j + 2 * m)) := by
  refine (((summable_besselJReal_series ν x).comp_injective
    (add_left_injective (2 * m))).congr fun j => ?_).hasSum
  simp only [Function.comp_apply, besselTerm, mul_div_assoc', pow_add, pow_mul,
    neg_one_sq, one_pow, mul_one]

private lemma besselJReal_shift_sum_eq (ν x : ℝ) (m l : ℕ) :
    ∑ i ∈ Finset.range l, (-1) ^ (2 * m + i) * besselTerm ν x (2 * m + i) =
      ∑ i ∈ Finset.range l, (-1) ^ i * besselTerm ν x (i + 2 * m) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, add_comm]

/-- Alternating series lower bound for `besselJReal ν x` starting from index `2 * m`. -/
lemma besselJReal_ge_sum_range_even {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x) (m : ℕ)
    (hm : (x / 2) ^ 2 ≤ ((2 * m : ℕ) + 1 : ℝ) * (ν + 1 + (2 * m : ℕ))) (k : ℕ) :
    (x / 2) ^ ν * ∑ i ∈ Finset.range (2 * m + 2 * k), (-1) ^ i * besselTerm ν x i ≤
      besselJReal ν x := by
  rw [besselJReal_tsum_split m hx]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) ν)
  have hle := (antitone_besselTerm_shift hν (2 * m) hm).alternating_series_le_tendsto
    (besselJReal_shift_hasSum ν x m).tendsto_sum_nat k
  rw [Finset.sum_range_add, besselJReal_shift_sum_eq]
  linarith [hle]

/-- Alternating series upper bound for `besselJReal ν x` starting from index `2 * m`. -/
lemma besselJReal_le_sum_range_odd {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x) (m : ℕ)
    (hm : (x / 2) ^ 2 ≤ ((2 * m : ℕ) + 1 : ℝ) * (ν + 1 + (2 * m : ℕ))) (k : ℕ) :
    besselJReal ν x ≤
      (x / 2) ^ ν * ∑ i ∈ Finset.range (2 * m + (2 * k + 1)), (-1) ^ i * besselTerm ν x i := by
  rw [besselJReal_tsum_split m hx]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) ν)
  have hle := (antitone_besselTerm_shift hν (2 * m) hm).tendsto_le_alternating_series
    (besselJReal_shift_hasSum ν x m).tendsto_sum_nat k
  rw [Finset.sum_range_add, besselJReal_shift_sum_eq]
  linarith [hle]

/-- Explicit form of `besselTerm` at natural-number order `k : ℕ`. -/
lemma besselTerm_nat (k : ℕ) (x : ℝ) (n : ℕ) :
    besselTerm (k : ℝ) x n = ((x / 2) ^ 2) ^ n / ((n ! : ℝ) * ((k + n)! : ℝ)) := by
  unfold besselTerm
  rw [show (k : ℝ) + 1 + n = ((k + n : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]

private lemma besselJReal_ge_sub_sq {ν x : ℝ} (hν : 0 ≤ ν) (hx : x ∈ Ioc 0 1) :
    (x / 2) ^ ν * ((ν + 1 - (x / 2) ^ 2) / ((ν + 1) * Real.Gamma (ν + 1))) ≤
      besselJReal ν x := by
  have hlo := besselJReal_ge_sum_range_even hν hx.1.le 0 (by nlinarith [hx.1, hx.2, hν]) 1
  have hg : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hg1 := Real.Gamma_add_one (by positivity : ν + 1 ≠ 0)
  rw [Nat.mul_zero, zero_add, Nat.mul_one, Finset.sum_range_succ, Finset.sum_range_one] at hlo
  refine le_trans ?_ hlo
  apply le_of_eq
  simp only [besselTerm, pow_zero, one_mul, pow_one, neg_mul, Nat.cast_zero, add_zero,
    Nat.factorial_zero, Nat.cast_one, Nat.factorial_one, hg1]
  field_simp [hg.ne']
  ring

/-- For all `0 ≤ ν` and `x ∈ (0, 1]`, `besselJReal ν x > 0`. -/
theorem besselJReal_pos_of_Ioc_zero_one {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : x ∈ Ioc 0 1) :
    0 < besselJReal ν x := by
  have hg : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hnum : 0 < ν + 1 - (x / 2) ^ 2 := by nlinarith [hx.1, hx.2, hν]
  have hpow : 0 < (x / 2) ^ ν := Real.rpow_pos_of_pos (by linarith [hx.1]) ν
  exact lt_of_lt_of_le (by positivity) (besselJReal_ge_sub_sq hν hx)

/-- For all `0 ≤ ν` and `0 < x`, `J_ν(x)` and `J_ν'(x)` never vanish simultaneously. -/
theorem besselJReal_sq_add_deriv_sq_pos {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) :
    0 < besselJReal ν x ^ 2 + deriv (besselJReal ν) x ^ 2 := by
  let a : ℝ := min x 1
  have ha0 : 0 < a := lt_min hx one_pos
  have ha1 : a ≤ 1 := min_le_right x 1
  have hax : a ≤ x := min_le_left x 1
  have hJa : 0 < besselJReal ν a := besselJReal_pos_of_Ioc_zero_one hν ⟨ha0, ha1⟩
  have hpos_a : 0 < besselJReal ν a ^ 2 + deriv (besselJReal ν) a ^ 2 := by
    nlinarith [sq_pos_of_pos hJa, sq_nonneg (deriv (besselJReal ν) a)]
  exact besselJReal_sq_add_deriv_sq_pos_of_le ha0 hax hpos_a

private lemma deriv_besselJReal_pos_of_small {ν x : ℝ}
    (hx1 : 0 < x) (hx2 : x ≤ min 1 ν) : 0 < deriv (besselJReal ν) x := by
  obtain ⟨hx_le_1, hx_le_ν⟩ := le_min_iff.mp hx2
  have hν : 0 < ν := hx1.trans_le hx_le_ν
  have hJlo := mul_le_mul_of_nonneg_left (besselJReal_ge_sub_sq hν.le ⟨hx1, hx_le_1⟩) hν.le
  have hJhi := besselJReal_le_sum_range_odd (by positivity : 0 ≤ ν + 1) hx1.le 0 (by nlinarith) 0
  have hg : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by positivity)
  simp only [Nat.mul_zero, zero_add, Finset.sum_range_one, besselTerm, pow_zero, one_mul,
    Nat.cast_zero, add_zero, Nat.factorial_zero, Nat.cast_one,
    Real.Gamma_add_one (by positivity : ν + 1 ≠ 0),
    Real.rpow_add (by linarith : 0 < x / 2), Real.rpow_one] at hJhi
  have hJhi' := mul_le_mul_of_nonneg_left hJhi hx1.le
  have hpow : 0 < (x / 2) ^ ν := Real.rpow_pos_of_pos (by linarith) ν
  have hnum : 0 < 4 * ν * (ν + 1) - (ν + 2) * x ^ 2 := by nlinarith [show x ^ 2 ≤ ν by nlinarith]
  have hpos : 0 < (x / 2) ^ ν * (4 * ν * (ν + 1) - (ν + 2) * x ^ 2) /
      (4 * (ν + 1) * Real.Gamma (ν + 1)) := by positivity
  have hdiff : (x / 2) ^ ν * (4 * ν * (ν + 1) - (ν + 2) * x ^ 2) /
      (4 * (ν + 1) * Real.Gamma (ν + 1)) =
      ν * ((x / 2) ^ ν * ((ν + 1 - (x / 2) ^ 2) / ((ν + 1) * Real.Gamma (ν + 1)))) -
      x * ((x / 2) ^ ν * (x / 2) * (1 / ((ν + 1) * Real.Gamma (ν + 1)))) := by
    field_simp [hg.ne']
    ring
  exact (mul_pos_iff_of_pos_left hx1).mp (by linarith [mul_deriv_besselJReal_eq_add_one ν hx1])

private lemma hasDerivAt_mul_deriv_besselJReal {ν y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => t * deriv (besselJReal ν) t)
      ((ν ^ 2 - y ^ 2) / y * besselJReal ν y) y := by
  have hd := (hasDerivAt_deriv_besselJReal (ν := ν) hy).differentiableAt.hasDerivAt
  refine ((hasDerivAt_id y).fun_mul hd).congr_deriv ?_
  rw [deriv_deriv_besselJReal_eq ν hy]
  dsimp only [id_eq]
  field_simp [hy.ne']
  ring

/-- On `(0, ν]`, `deriv (besselJReal ν)` is strictly positive. -/
theorem deriv_besselJReal_pos_of_Ioc {ν x : ℝ} (hx : x ∈ Ioc 0 ν) :
    0 < deriv (besselJReal ν) x := by
  have hν : 0 < ν := hx.1.trans_le hx.2
  let δ : ℝ := min 1 ν
  have hδ0 : 0 < δ := lt_min one_pos hν
  by_cases hle : x ≤ δ
  · exact deriv_besselJReal_pos_of_small hx.1 hle
  · by_contra! hnonpos
    let S : Set ℝ := Icc δ ν ∩ deriv (besselJReal ν) ⁻¹' Iic 0
    have hbdd : BddBelow S := ⟨δ, fun _ hy => hy.1.1⟩
    have hc_mem : sInf S ∈ S := (ContinuousOn.preimage_isClosed_of_isClosed
      ((continuousOn_deriv_besselJReal_Ioi ν).mono (fun y (hy : y ∈ Icc δ ν) => hδ0.trans_le hy.1))
      isClosed_Icc isClosed_Iic).csInf_mem ⟨x, ⟨(lt_of_not_ge hle).le, hx.2⟩, hnonpos⟩ hbdd
    set c : ℝ := sInf S
    have hδ_pos := deriv_besselJReal_pos_of_small hδ0 le_rfl
    have hδc : δ < c := lt_of_le_of_ne hc_mem.1.1 fun heq => hδ_pos.not_ge (heq ▸ hc_mem.2)
    have hJmono : MonotoneOn (besselJReal ν) (Icc δ c) := monotoneOn_of_deriv_nonneg
      (convex_Icc δ c)
      ((continuousOn_besselJReal_Ici hν.le).mono fun _ hy => (hδ0.trans_le hy.1).le)
      (fun _ hy => (differentiableAt_besselJReal
        (hδ0.trans_le (interior_subset hy).1)).differentiableWithinAt)
      fun y hy => by
        rw [interior_Icc] at hy
        exact le_of_not_gt fun hneg =>
          (csInf_le hbdd ⟨⟨hy.1.le, hy.2.le.trans hc_mem.1.2⟩, hneg.le⟩).not_gt hy.2
    have hD {y : ℝ} (hy : δ ≤ y) := hasDerivAt_mul_deriv_besselJReal (ν := ν) (hδ0.trans_le hy)
    have hJδ := (besselJReal_pos_of_Ioc_zero_one hν.le ⟨hδ0, min_le_left _ _⟩).le
    have hg_mono : MonotoneOn (fun y => y * deriv (besselJReal ν) y) (Icc δ c) :=
      monotoneOn_of_deriv_nonneg (convex_Icc δ c)
        (fun _ hy => (hD hy.1).continuousAt.continuousWithinAt)
        (fun _ hy => (hD (interior_subset hy).1).differentiableAt.differentiableWithinAt)
        fun y hy => by
          have hy' := interior_subset hy
          have hy0 : 0 < y := hδ0.trans_le hy'.1
          rw [(hD hy'.1).deriv]
          have hyn : 0 ≤ ν ^ 2 - y ^ 2 := by nlinarith [hy'.2.trans hc_mem.1.2]
          have hJy := hJδ.trans (hJmono ⟨le_rfl, hδc.le⟩ hy' hy'.1)
          positivity
    nlinarith [hg_mono ⟨le_rfl, hδc.le⟩ ⟨hδc.le, le_rfl⟩ hδc.le, mul_pos hδ0 hδ_pos,
      show deriv (besselJReal ν) c ≤ 0 from hc_mem.2, hδ0.trans hδc]

/-- On `(0, ν]`, `besselJReal ν` is strictly positive. -/
theorem besselJReal_pos_of_Ioc {ν x : ℝ} (hx : x ∈ Ioc 0 ν) :
    0 < besselJReal ν x := by
  have hν : 0 < ν := hx.1.trans_le hx.2
  have hmono : StrictMonoOn (besselJReal ν) (Icc 0 ν) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 ν)
      ((continuousOn_besselJReal_Ici hν.le).mono fun _ ht => ht.1) ?_
    rw [interior_Icc]
    intro y hy
    exact deriv_besselJReal_pos_of_Ioc ⟨hy.1, hy.2.le⟩
  have h0 : besselJReal ν 0 = 0 := by simp [besselJReal_zero, hν.ne']
  calc
    0 = besselJReal ν 0 := h0.symm
    _ < besselJReal ν x := hmono ⟨le_rfl, hν.le⟩ ⟨hx.1.le, hx.2⟩ hx.1

/-! ### Sturm comparison and existence of the first positive zero -/

private lemma hasDerivAt_sqrt_mul_besselJReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.sqrt t * besselJReal ν t)
      ((2 * Real.sqrt x)⁻¹ * besselJReal ν x + Real.sqrt x * deriv (besselJReal ν) x) x :=
  ((Real.hasDerivAt_sqrt hx.ne').congr_deriv (one_div _)).fun_mul
    (hasDerivAt_besselJReal (ν := ν) hx).differentiableAt.hasDerivAt

private lemma hasDerivAt_deriv_sqrt_mul_besselJReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (fun t => Real.sqrt t * besselJReal ν t))
      (-(1 - (ν ^ 2 - 1 / 4) / x ^ 2) * (Real.sqrt x * besselJReal ν x)) x := by
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hinv := ((Real.hasDerivAt_sqrt hx.ne').const_mul 2).fun_inv
    (by positivity : 2 * Real.sqrt x ≠ 0)
  have hJ := (hasDerivAt_besselJReal (ν := ν) hx).differentiableAt.hasDerivAt
  have hdJ := (hasDerivAt_deriv_besselJReal (ν := ν) hx).differentiableAt.hasDerivAt
  have hev := (eventually_gt_nhds hx).mono fun _ ht => (hasDerivAt_sqrt_mul_besselJReal ν ht).deriv
  have hg := (hinv.fun_mul hJ).fun_add
    (((Real.hasDerivAt_sqrt hx.ne').congr_deriv (one_div _)).fun_mul hdJ)
  refine (hg.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [deriv_deriv_besselJReal_eq ν hx]
  field_simp [hs, hx.ne']
  rw [show Real.sqrt x ^ 4 = (Real.sqrt x ^ 2) ^ 2 by ring, Real.sq_sqrt hx.le]
  ring

/-- Every `besselJReal ν` with `0 ≤ ν` has a positive zero. -/
theorem exists_besselJReal_zero_of_nonneg {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ x > 0, besselJReal ν x = 0 := by
  let X : ℝ := 2 * ν + 1
  let u : ℝ → ℝ := fun t => Real.sqrt t * besselJReal ν t
  let W : ℝ → ℝ := fun t =>
    deriv u t * Real.sin ((t - X) / 2) - u t * ((1 / 2 : ℝ) * Real.cos ((t - X) / 2))
  have hW : ∀ t, X ≤ t → HasDerivAt W
      (-((3 / 4 * t ^ 2 - ν ^ 2 + 1 / 4) / t ^ 2 * u t * Real.sin ((t - X) / 2))) t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hlin : HasDerivAt (fun s => (s - X) / 2) (1 / 2 : ℝ) t := by
      simpa using ((hasDerivAt_id t).sub_const X).div_const 2
    have hu1 := (hasDerivAt_sqrt_mul_besselJReal ν ht0).differentiableAt.hasDerivAt
    refine (((hasDerivAt_deriv_sqrt_mul_besselJReal ν ht0).fun_mul hlin.sin).fun_sub
      (hu1.fun_mul (hlin.cos.const_mul (1 / 2 : ℝ)))).congr_deriv ?_
    field_simp [ht0.ne']
    ring
  have hnonpos : ∃ y ∈ Icc X (X + 2 * Real.pi), besselJReal ν y ≤ 0 := by
    by_contra! hpos
    have hant : AntitoneOn W (Icc X (X + 2 * Real.pi)) := antitoneOn_of_deriv_nonpos
      (convex_Icc X (X + 2 * Real.pi))
      (fun t ht => (hW t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hW t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
      fun t ht => by
        have ht' := interior_subset ht
        rw [(hW t ht'.1).deriv]
        have hnum : 0 ≤ 3 / 4 * t ^ 2 - ν ^ 2 + 1 / 4 := by nlinarith [ht'.1]
        have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (x := (t - X) / 2)
          (by linarith [ht'.1]) (by linarith [ht'.2])
        have hu_nn : 0 ≤ u t := mul_nonneg (Real.sqrt_nonneg t) (hpos t ht').le
        exact neg_nonpos.mpr (by positivity)
    have hX_mem : X ∈ Icc X (X + 2 * Real.pi) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
    have hXp_mem : X + 2 * Real.pi ∈ Icc X (X + 2 * Real.pi) := ⟨by linarith [Real.pi_pos], le_rfl⟩
    have hle := hant hX_mem hXp_mem (by linarith [Real.pi_pos])
    have hJX : 0 < u X := mul_pos (Real.sqrt_pos.mpr (by linarith)) (hpos X hX_mem)
    have hJXp : 0 < u (X + 2 * Real.pi) :=
      mul_pos (Real.sqrt_pos.mpr (by linarith [Real.pi_pos])) (hpos _ hXp_mem)
    simp only [W, sub_self, zero_div, Real.sin_zero, mul_zero, Real.cos_zero, mul_one, zero_sub,
      add_sub_cancel_left, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sin_pi,
      Real.cos_pi, mul_neg, sub_neg_eq_add] at hle
    linarith
  obtain ⟨y, hy_mem, hy_le⟩ := hnonpos
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' (show 1 ≤ y by linarith [hy_mem.1])
    ((continuousOn_besselJReal_Ici hν).mono fun _ ht => zero_le_one.trans ht.1)
    ⟨hy_le, (besselJReal_pos_of_Ioc_zero_one hν ⟨one_pos, le_rfl⟩).le⟩
  exact ⟨z, lt_of_lt_of_le one_pos hz_mem.1, hz0⟩

/-! ### First positive zeros and first-zero interlacing -/

/-- The first positive zero `j_{ν, 1}` of `besselJReal ν`. -/
@[expose] noncomputable def firstBesselZero (ν : ℝ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ besselJReal ν x = 0}

private lemma besselZeroSet_eq_inter_Ici {ν : ℝ} (hν : 0 ≤ ν) :
    {x : ℝ | 0 < x ∧ besselJReal ν x = 0} = Ici 1 ∩ besselJReal ν ⁻¹' {0} := by
  ext x
  refine ⟨fun ⟨hx0, hzx⟩ => ⟨?_, hzx⟩, fun ⟨hx1, hzx⟩ => ⟨lt_of_lt_of_le one_pos hx1, hzx⟩⟩
  by_contra hx_lt
  rw [mem_Ici, not_le] at hx_lt
  exact (besselJReal_pos_of_Ioc_zero_one hν ⟨hx0, hx_lt.le⟩).ne' hzx

/-- For `0 ≤ ν`, `1 < firstBesselZero ν` and `besselJReal ν (firstBesselZero ν) = 0`. -/
theorem firstBesselZero_spec {ν : ℝ} (hν : 0 ≤ ν) :
    1 < firstBesselZero ν ∧ besselJReal ν (firstBesselZero ν) = 0 := by
  let S : Set ℝ := {x : ℝ | 0 < x ∧ besselJReal ν x = 0}
  have hS_eq : S = Ici 1 ∩ besselJReal ν ⁻¹' {0} := besselZeroSet_eq_inter_Ici hν
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact ContinuousOn.preimage_isClosed_of_isClosed
      ((continuousOn_besselJReal_Ici hν).mono fun _ ht => zero_le_one.trans ht)
      isClosed_Ici isClosed_singleton
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx0, hzx⟩ := exists_besselJReal_zero_of_nonneg hν
    exact ⟨x, hx0, hzx⟩
  have hbdd : BddBelow S := ⟨0, fun _ hx => hx.1.le⟩
  have hmem : firstBesselZero ν ∈ S := hS_closed.csInf_mem hS_ne hbdd
  have hj1 : 1 ≤ firstBesselZero ν := (hS_eq ▸ hmem).1
  have hj_lt : 1 < firstBesselZero ν := lt_of_le_of_ne hj1 fun heq => by
    have h1 := besselJReal_pos_of_Ioc_zero_one hν ⟨one_pos, le_rfl⟩
    rw [heq, hmem.2] at h1
    exact lt_irrefl 0 h1
  exact ⟨hj_lt, hmem.2⟩

/-- For `0 ≤ ν`, `1 < firstBesselZero ν`. -/
theorem firstBesselZero_gt_one {ν : ℝ} (hν : 0 ≤ ν) : 1 < firstBesselZero ν :=
  (firstBesselZero_spec hν).1

/-- For `0 ≤ ν`, `0 < firstBesselZero ν`. -/
theorem firstBesselZero_pos {ν : ℝ} (hν : 0 ≤ ν) : 0 < firstBesselZero ν :=
  lt_trans one_pos (firstBesselZero_gt_one hν)

/-- For `0 ≤ ν`, `besselJReal ν` vanishes at `firstBesselZero ν`. -/
theorem besselJReal_firstBesselZero {ν : ℝ} (hν : 0 ≤ ν) :
    besselJReal ν (firstBesselZero ν) = 0 :=
  (firstBesselZero_spec hν).2

/-- Minimality of `firstBesselZero ν`: every positive zero `x` satisfies `firstBesselZero ν ≤ x`. -/
theorem firstBesselZero_le_of_zero {ν x : ℝ} (hx : 0 < x) (hz : besselJReal ν x = 0) :
    firstBesselZero ν ≤ x :=
  csInf_le ⟨0, fun _ hy => hy.1.le⟩ ⟨hx, hz⟩

/-- For `0 ≤ ν`, `besselJReal ν x > 0` on `(0, firstBesselZero ν)`. -/
theorem besselJReal_pos_of_Ioo_firstBesselZero {ν : ℝ} (hν : 0 ≤ ν)
    {x : ℝ} (hx : x ∈ Ioo 0 (firstBesselZero ν)) : 0 < besselJReal ν x := by
  by_contra! hnonpos
  let a : ℝ := min x 1
  have ha0 : 0 < a := lt_min hx.1 one_pos
  have ha1 : a ≤ 1 := min_le_right x 1
  have hax : a ≤ x := min_le_left x 1
  have hJa : 0 < besselJReal ν a := besselJReal_pos_of_Ioc_zero_one hν ⟨ha0, ha1⟩
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hax
    ((continuousOn_besselJReal_Ici hν).mono fun _ ht => ha0.le.trans ht.1) ⟨hnonpos, hJa.le⟩
  have hle := firstBesselZero_le_of_zero (lt_of_lt_of_le ha0 hz_mem.1) hz0
  linarith [hz_mem.2, hx.2]

/-- For `0 ≤ ν`, `ν < firstBesselZero ν`. -/
theorem firstBesselZero_gt {ν : ℝ} (hν : 0 ≤ ν) : ν < firstBesselZero ν := by
  by_contra! hle
  have hpos := besselJReal_pos_of_Ioc ⟨firstBesselZero_pos hν, hle⟩
  rw [besselJReal_firstBesselZero hν] at hpos
  exact lt_irrefl 0 hpos

/-- For `0 ≤ ν`, `deriv (besselJReal ν) (firstBesselZero ν) < 0`. -/
theorem deriv_besselJReal_firstBesselZero_neg {ν : ℝ} (hν : 0 ≤ ν) :
    deriv (besselJReal ν) (firstBesselZero ν) < 0 := by
  let j : ℝ := firstBesselZero ν
  have hj0 : 0 < j := firstBesselZero_pos hν
  have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp
    ((hasDerivAt_besselJReal (ν := ν) hj0).differentiableAt.hasDerivAt)).1
  have hev : ∀ᶠ t in 𝓝[<] j, slope (besselJReal ν) j t ≤ 0 := by
    have hmem : Ioo 0 j ∈ 𝓝[<] j :=
      mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hj0, fun t ⟨ht0, htj⟩ => ⟨ht0, htj⟩⟩
    filter_upwards [hmem] with t ht
    rw [slope_def_field, besselJReal_firstBesselZero hν, sub_zero]
    have hJt : 0 < besselJReal ν t := besselJReal_pos_of_Ioo_firstBesselZero hν ht
    exact (div_neg_of_pos_of_neg hJt (sub_neg.mpr ht.2)).le
  have hle : deriv (besselJReal ν) j ≤ 0 := le_of_tendsto hslope hev
  have hW := besselJReal_sq_add_deriv_sq_pos hν hj0
  rw [besselJReal_firstBesselZero hν, zero_pow two_ne_zero, zero_add] at hW
  exact lt_of_le_of_ne hle fun heq => by rw [heq, zero_pow two_ne_zero] at hW; exact lt_irrefl 0 hW

/-- The first positive zero `j'_{ν, 1}` of `deriv (besselJReal ν)` (taking the infimum over
strictly positive `x > 0`, so `j'_{0, 1} = j_{1, 1}` even though `deriv (besselJReal 0) 0 = 0`;
note some references index `0` as `j'_{0, 1}` and `j_{1, 1}` as `j'_{0, 2}`). -/
@[expose] noncomputable def firstBesselDerivZero (ν : ℝ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ deriv (besselJReal ν) x = 0}

/-- Minimality of `firstBesselDerivZero ν`: every positive zero `x` of `J_ν'` satisfies
`firstBesselDerivZero ν ≤ x`. -/
theorem firstBesselDerivZero_le_of_zero {ν x : ℝ} (hx : 0 < x)
    (hz : deriv (besselJReal ν) x = 0) : firstBesselDerivZero ν ≤ x :=
  csInf_le ⟨0, fun _ hy => hy.1.le⟩ ⟨hx, hz⟩

/-- For `0 < ν`, `ν < firstBesselDerivZero ν < firstBesselZero ν` and
`deriv (besselJReal ν) (firstBesselDerivZero ν) = 0`. -/
theorem firstBesselDerivZero_spec {ν : ℝ} (hν : 0 < ν) :
    ν < firstBesselDerivZero ν ∧
      firstBesselDerivZero ν < firstBesselZero ν ∧
      deriv (besselJReal ν) (firstBesselDerivZero ν) = 0 := by
  let S : Set ℝ := {x : ℝ | 0 < x ∧ deriv (besselJReal ν) x = 0}
  have hS_eq : S = Ici ν ∩ (deriv (besselJReal ν)) ⁻¹' {0} := by
    ext x
    refine ⟨fun ⟨hx0, hzx⟩ => ⟨?_, hzx⟩, fun ⟨hxν, hzx⟩ => ⟨lt_of_lt_of_le hν hxν, hzx⟩⟩
    by_contra hx_lt
    rw [mem_Ici, not_le] at hx_lt
    exact (deriv_besselJReal_pos_of_Ioc ⟨hx0, hx_lt.le⟩).ne' hzx
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact ContinuousOn.preimage_isClosed_of_isClosed
      ((continuousOn_deriv_besselJReal_Ioi ν).mono fun y hy => lt_of_lt_of_le hν hy)
      isClosed_Ici isClosed_singleton
  have hνj : ν < firstBesselZero ν := firstBesselZero_gt hν.le
  have hd_pos : 0 < deriv (besselJReal ν) ν := deriv_besselJReal_pos_of_Ioc ⟨hν, le_rfl⟩
  have hd_neg : deriv (besselJReal ν) (firstBesselZero ν) < 0 :=
    deriv_besselJReal_firstBesselZero_neg hν.le
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hνj.le
    ((continuousOn_deriv_besselJReal_Ioi ν).mono fun y hy => lt_of_lt_of_le hν hy.1)
    ⟨hd_neg.le, hd_pos.le⟩
  have hS_ne : S.Nonempty := ⟨z, lt_of_lt_of_le hν hz_mem.1, hz0⟩
  have hmem : firstBesselDerivZero ν ∈ S := hS_closed.csInf_mem hS_ne ⟨0, fun _ hy => hy.1.le⟩
  have hlt_ν : ν < firstBesselDerivZero ν := lt_of_le_of_ne (hS_eq ▸ hmem).1 fun heq => by
    have h0 : deriv (besselJReal ν) ν = deriv (besselJReal ν) (firstBesselDerivZero ν) :=
      congrArg (deriv (besselJReal ν)) heq
    rw [h0, hmem.2] at hd_pos
    exact lt_irrefl 0 hd_pos
  have hlt_j : firstBesselDerivZero ν < firstBesselZero ν := by
    have hle := firstBesselDerivZero_le_of_zero (lt_of_lt_of_le hν hz_mem.1) hz0
    refine lt_of_le_of_ne (hle.trans hz_mem.2) fun heq => by
      rw [← heq, hmem.2] at hd_neg
      exact lt_irrefl 0 hd_neg
  exact ⟨hlt_ν, hlt_j, hmem.2⟩

/-- `j'_{0, 1} = j_{1, 1}` because `J_0'(x) = -J_1(x)` (excluding `x = 0` by definition of
`firstBesselDerivZero`). -/
theorem firstBesselDerivZero_zero_eq : firstBesselDerivZero 0 = firstBesselZero 1 := by
  unfold firstBesselDerivZero firstBesselZero
  congr 1
  ext x
  simp [deriv_besselJReal_zero]

/-- For `0 ≤ ν`, `ν < firstBesselDerivZero ν`. -/
theorem firstBesselDerivZero_gt {ν : ℝ} (hν : 0 ≤ ν) : ν < firstBesselDerivZero ν := by
  rcases hν.eq_or_lt with rfl | hν'
  · rw [firstBesselDerivZero_zero_eq]
    exact firstBesselZero_pos zero_le_one
  · exact (firstBesselDerivZero_spec hν').1

/-- For `0 < ν`, `firstBesselDerivZero ν < firstBesselZero ν`. -/
theorem firstBesselDerivZero_lt_firstBesselZero {ν : ℝ} (hν : 0 < ν) :
    firstBesselDerivZero ν < firstBesselZero ν :=
  (firstBesselDerivZero_spec hν).2.1

/-- For `0 ≤ ν`, `deriv (besselJReal ν)` vanishes at `firstBesselDerivZero ν`. -/
theorem deriv_besselJReal_firstBesselDerivZero {ν : ℝ} (hν : 0 ≤ ν) :
    deriv (besselJReal ν) (firstBesselDerivZero ν) = 0 := by
  rcases hν.eq_or_lt with rfl | hν'
  · rw [firstBesselDerivZero_zero_eq, deriv_besselJReal_zero,
      besselJReal_firstBesselZero zero_le_one, neg_zero]
  · exact (firstBesselDerivZero_spec hν').2.2

/-- For `0 < ν`, `deriv (besselJReal ν) x > 0` on `(0, firstBesselDerivZero ν)`. -/
theorem deriv_besselJReal_pos_of_Ioo_firstBesselDerivZero {ν : ℝ} (hν : 0 < ν)
    {x : ℝ} (hx : x ∈ Ioo 0 (firstBesselDerivZero ν)) : 0 < deriv (besselJReal ν) x := by
  by_cases hle : x ≤ ν
  · exact deriv_besselJReal_pos_of_Ioc ⟨hx.1, hle⟩
  · by_contra! hnonpos
    have hνx : ν < x := lt_of_not_ge hle
    have hνpos : 0 < deriv (besselJReal ν) ν := deriv_besselJReal_pos_of_Ioc ⟨hν, le_rfl⟩
    obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hνx.le
      ((continuousOn_deriv_besselJReal_Ioi ν).mono fun y hy => lt_of_lt_of_le hν hy.1)
      ⟨hnonpos, hνpos.le⟩
    have hle_sInf := firstBesselDerivZero_le_of_zero (lt_of_lt_of_le hν hz_mem.1) hz0
    linarith [hz_mem.2, hx.2]

/-- For `0 < ν`, `besselJReal ν` is strictly increasing on `[0, firstBesselDerivZero ν]`. -/
theorem strictMonoOn_besselJReal_firstBesselDerivZero {ν : ℝ} (hν : 0 < ν) :
    StrictMonoOn (besselJReal ν) (Icc 0 (firstBesselDerivZero ν)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (firstBesselDerivZero ν))
    ((continuousOn_besselJReal_Ici hν.le).mono fun _ ht => ht.1) ?_
  rw [interior_Icc]
  intro x hx
  exact deriv_besselJReal_pos_of_Ioo_firstBesselDerivZero hν hx

/-- **First-zero interlacing**: `j_{ν, 1} < j_{ν + 1, 1}` for all `-1 < ν`. -/
theorem firstBesselZero_lt_succ {ν : ℝ} (hν : -1 < ν) :
    firstBesselZero ν < firstBesselZero (ν + 1) := by
  have hν1 : 0 < ν + 1 := by linarith
  let b : ℝ := firstBesselZero (ν + 1)
  have hb_pos : 0 < b := firstBesselZero_pos hν1.le
  let f : ℝ → ℝ := fun t => t ^ (ν + 1) * besselJReal (ν + 1) t
  have hf_cont : ContinuousOn f (Icc 0 b) :=
    ((Real.continuous_rpow_const hν1.le).continuousOn).mul
      ((continuousOn_besselJReal_Ici hν1.le).mono fun _ ht => ht.1)
  have hf0 : f 0 = 0 := by simp [f, Real.zero_rpow hν1.ne']
  have hfb : f b = 0 := by
    simp only [f, b, besselJReal_firstBesselZero hν1.le, mul_zero]
  have hf_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt f (t ^ (ν + 1) * besselJReal ν t) t := by
    intro t ht
    simpa [f, add_sub_cancel_right] using hasDerivAt_rpow_mul_besselJReal (ν + 1) ht.1
  obtain ⟨c, hc_mem, hc0⟩ := exists_hasDerivAt_eq_zero hb_pos hf_cont (hf0.trans hfb.symm) hf_deriv
  have hc_pow : c ^ (ν + 1) ≠ 0 := (Real.rpow_pos_of_pos hc_mem.1 (ν + 1)).ne'
  have hJc : besselJReal ν c = 0 := (mul_eq_zero.mp hc0).resolve_left hc_pow
  exact lt_of_le_of_lt (firstBesselZero_le_of_zero hc_mem.1 hJc) hc_mem.2

/-! ### Explicit rational enclosures for `j_{0, 1}`, `j_{1, 1}`, and `j'_{1, 1}` -/

private lemma besselJReal_two_pos_of_Ioc {x : ℝ} (hx : x ∈ Ioc 0 (383 / 100)) :
    0 < besselJReal 2 x := by
  let u : ℝ := (x / 2) ^ 2
  have hu0 : 0 < u := sq_pos_of_pos (by linarith [hx.1])
  have hu_le : u ≤ (383 / 200 : ℝ) ^ 2 := by
    have : x / 2 ≤ 383 / 200 := by linarith [hx.2]
    exact sq_le_sq' (by linarith [hx.1]) this
  have hu_lt : u < 37 / 10 := lt_of_le_of_lt hu_le (by norm_num)
  have hcond : (x / 2) ^ 2 ≤ ((2 * 2 : ℕ) + 1 : ℝ) * ((2 : ℝ) + 1 + (2 * 2 : ℕ)) := by
    dsimp only [u] at hu_lt
    cast_linarith [hu_lt]
  have hlo := besselJReal_ge_sum_range_even (by norm_num : (0 : ℝ) ≤ 2) hx.1.le 2 hcond 0
  rw [Nat.mul_zero, add_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at hlo
  have hsum_val : (((0 + (-1) ^ 0 * besselTerm 2 x 0 + (-1) ^ 1 * besselTerm 2 x 1) +
      (-1) ^ 2 * besselTerm 2 x 2) + (-1) ^ 3 * besselTerm 2 x 3) =
      1 / 6 + (u - 4) ^ 2 / 48 - u ^ 3 / 720 := by
    simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, besselTerm_nat, Nat.factorial]
    dsimp only [u]
    ring
  have hpoly : 0 < 1 / 6 + (u - 4) ^ 2 / 48 - u ^ 3 / 720 := by
    have hu3 : u ^ 3 ≤ (37 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hu0.le hu_lt.le 3
    have hnum : (0 : ℝ) < 1 / 6 - (37 / 10 : ℝ) ^ 3 / 720 := by norm_num
    linarith [sq_nonneg (u - 4)]
  have hpos_pow : 0 < (x / 2) ^ (2 : ℝ) := Real.rpow_pos_of_pos (by linarith [hx.1]) 2
  rw [hsum_val] at hlo
  exact lt_of_lt_of_le (mul_pos hpos_pow hpoly) hlo

private lemma besselJReal_nat_gt_of_sum_even {ν : ℝ} (k : ℕ) (hk : ν = k) (x : ℝ)
    (hx : 0 ≤ x) (m : ℕ)
    (hm : (x / 2) ^ 2 ≤ ((2 * m : ℕ) + 1 : ℝ) * ((k : ℝ) + 1 + (2 * m : ℕ))) {c : ℝ}
    (hc : c < (x / 2) ^ k * ∑ i ∈ Finset.range (2 * m),
      (-1) ^ i * (((x / 2) ^ 2) ^ i / ((i ! : ℝ) * ((k + i)! : ℝ)))) :
    c < besselJReal ν x := by
  subst hk
  have hlo := besselJReal_ge_sum_range_even (Nat.cast_nonneg k) hx m hm 0
  simp only [Nat.mul_zero, add_zero, besselTerm_nat, Real.rpow_natCast] at hlo
  exact lt_of_lt_of_le hc hlo

private lemma besselJReal_nat_lt_of_sum_odd {ν : ℝ} (k : ℕ) (hk : ν = k) (x : ℝ)
    (hx : 0 ≤ x) (m : ℕ)
    (hm : (x / 2) ^ 2 ≤ ((2 * m : ℕ) + 1 : ℝ) * ((k : ℝ) + 1 + (2 * m : ℕ))) {c : ℝ}
    (hc : (x / 2) ^ k * ∑ i ∈ Finset.range (2 * m + 1),
      (-1) ^ i * (((x / 2) ^ 2) ^ i / ((i ! : ℝ) * ((k + i)! : ℝ))) < c) :
    besselJReal ν x < c := by
  subst hk
  have hhi := besselJReal_le_sum_range_odd (Nat.cast_nonneg k) hx m hm 0
  simp only [Nat.mul_zero, zero_add, besselTerm_nat, Real.rpow_natCast] at hhi
  exact lt_of_le_of_lt hhi hc

private lemma besselJReal_zero_at_240_pos : 0 < besselJReal 0 (240 / 100) := by
  refine besselJReal_nat_gt_of_sum_even 0 (by norm_num) (240 / 100) (by norm_num) 3 (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma besselJReal_zero_at_241_neg : besselJReal 0 (241 / 100) < 0 := by
  refine besselJReal_nat_lt_of_sum_odd 0 (by norm_num) (241 / 100) (by norm_num) 2 (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma besselJReal_one_at_383_pos : 0 < besselJReal 1 (383 / 100) := by
  refine besselJReal_nat_gt_of_sum_even 1 (by norm_num) (383 / 100) (by norm_num) 4 (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma besselJReal_one_at_384_neg : besselJReal 1 (384 / 100) < 0 := by
  refine besselJReal_nat_lt_of_sum_odd 1 (by norm_num) (384 / 100) (by norm_num) 3 (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma besselJReal_one_pos_of_Ioc_383 {x : ℝ} (hx : x ∈ Ioc 0 (383 / 100)) :
    0 < besselJReal 1 x := by
  have hant : AntitoneOn (fun t : ℝ => t ^ (-1 : ℝ) * besselJReal 1 t) (Ioc 0 (383 / 100)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 (383 / 100)) ?_ ?_ ?_
    · exact fun t ht =>
        (hasDerivAt_rpow_neg_mul_besselJReal 1 ht.1).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      exact fun t ht =>
        (hasDerivAt_rpow_neg_mul_besselJReal 1 ht.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro t ht
      rw [(hasDerivAt_rpow_neg_mul_besselJReal 1 ht.1).deriv, show (1 : ℝ) + 1 = 2 by norm_num]
      have ht_pos : 0 < t ^ (-1 : ℝ) := Real.rpow_pos_of_pos ht.1 (-1)
      have hJ2 : 0 < besselJReal 2 t := besselJReal_two_pos_of_Ioc ⟨ht.1, ht.2.le⟩
      nlinarith
  have hle := hant hx ⟨by norm_num, le_rfl⟩ hx.2
  have h383 : 0 < (383 / 100 : ℝ) ^ (-1 : ℝ) * besselJReal 1 (383 / 100) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) (-1)) besselJReal_one_at_383_pos
  have hx_pow : 0 < x ^ (-1 : ℝ) := Real.rpow_pos_of_pos hx.1 (-1)
  exact (mul_pos_iff_of_pos_left hx_pow).mp (lt_of_lt_of_le h383 hle)

private lemma firstBesselZero_lt_of_sign_change {ν a b : ℝ} (hν : 0 ≤ ν) (ha0 : 0 < a) (hab : a ≤ b)
    (hJa : 0 < besselJReal ν a) (hJb : besselJReal ν b < 0) : firstBesselZero ν < b := by
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hab
    ((continuousOn_besselJReal_Ici hν).mono fun _ ht => (lt_of_lt_of_le ha0 ht.1).le)
    ⟨hJb.le, hJa.le⟩
  have hle := firstBesselZero_le_of_zero (lt_of_lt_of_le ha0 hz_mem.1) hz0
  refine lt_of_le_of_ne (hle.trans hz_mem.2) fun _ => ?_
  have hz_eq : z = b := by linarith [hz_mem.2]
  rw [hz_eq] at hz0
  linarith

/-- `383 / 100 < firstBesselZero 1`. -/
theorem firstBesselZero_one_gt : (383 / 100 : ℝ) < firstBesselZero 1 := by
  by_contra! hle
  have hpos := besselJReal_one_pos_of_Ioc_383 ⟨firstBesselZero_pos zero_le_one, hle⟩
  rw [besselJReal_firstBesselZero zero_le_one] at hpos
  exact lt_irrefl 0 hpos

/-- `firstBesselZero 1 < 384 / 100`. -/
theorem firstBesselZero_one_lt : firstBesselZero 1 < 384 / 100 :=
  firstBesselZero_lt_of_sign_change zero_le_one (by norm_num) (by norm_num)
    besselJReal_one_at_383_pos besselJReal_one_at_384_neg

/-- `240 / 100 < firstBesselZero 0`. -/
theorem firstBesselZero_zero_gt : (240 / 100 : ℝ) < firstBesselZero 0 := by
  have hant : AntitoneOn (besselJReal 0) (Icc 0 (240 / 100)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (240 / 100))
      ((continuousOn_besselJReal_Ici le_rfl).mono fun _ ht => ht.1) ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (differentiableAt_besselJReal ht.1).differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [deriv_besselJReal_zero]
      exact neg_nonpos.mpr (besselJReal_one_pos_of_Ioc_383 ⟨ht.1, by linarith [ht.2]⟩).le
  have hpos : ∀ x ∈ Ioc 0 (240 / 100), 0 < besselJReal 0 x := fun x hx =>
    lt_of_lt_of_le besselJReal_zero_at_240_pos (hant ⟨hx.1.le, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2)
  by_contra! hle
  have h0 := hpos (firstBesselZero 0) ⟨firstBesselZero_pos le_rfl, hle⟩
  rw [besselJReal_firstBesselZero le_rfl] at h0
  exact lt_irrefl 0 h0

/-- `firstBesselZero 0 < 241 / 100`. -/
theorem firstBesselZero_zero_lt : firstBesselZero 0 < 241 / 100 :=
  firstBesselZero_lt_of_sign_change le_rfl (by norm_num) (by norm_num)
    besselJReal_zero_at_240_pos besselJReal_zero_at_241_neg

private lemma deriv_besselJReal_one_at_184_pos : 0 < deriv (besselJReal 1) (184 / 100) := by
  have h0_val : (316 / 1000 : ℝ) < besselJReal 0 (184 / 100) := by
    refine besselJReal_nat_gt_of_sum_even 0 (by norm_num) (184 / 100) (by norm_num) 3
      (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h2_val : besselJReal 2 (184 / 100) < (316 / 1000 : ℝ) := by
    refine besselJReal_nat_lt_of_sum_odd 2 (by norm_num) (184 / 100) (by norm_num) 2
      (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [(hasDerivAt_besselJReal (ν := 1) (by norm_num : (0 : ℝ) < 184 / 100)).deriv,
    show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
  linarith

private lemma deriv_besselJReal_one_at_185_neg : deriv (besselJReal 1) (185 / 100) < 0 := by
  have h0_val : besselJReal 0 (185 / 100) < (315 / 1000 : ℝ) := by
    refine besselJReal_nat_lt_of_sum_odd 0 (by norm_num) (185 / 100) (by norm_num) 2
      (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h2_val : (315 / 1000 : ℝ) < besselJReal 2 (185 / 100) := by
    refine besselJReal_nat_gt_of_sum_even 2 (by norm_num) (185 / 100) (by norm_num) 2
      (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [(hasDerivAt_besselJReal (ν := 1) (by norm_num : (0 : ℝ) < 185 / 100)).deriv,
    show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
  linarith

/-- `184 / 100 < firstBesselDerivZero 1`. -/
theorem firstBesselDerivZero_one_gt : (184 / 100 : ℝ) < firstBesselDerivZero 1 := by
  have hant : AntitoneOn (fun y : ℝ => y * deriv (besselJReal 1) y) (Icc 1 (184 / 100)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 1 (184 / 100)) ?_ ?_ ?_
    · exact continuousOn_id.mul
        ((continuousOn_deriv_besselJReal_Ioi 1).mono fun y hy => lt_of_lt_of_le one_pos hy.1)
    · rw [interior_Icc]
      exact fun y hy => (hasDerivAt_mul_deriv_besselJReal
        (lt_trans one_pos hy.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      rw [(hasDerivAt_mul_deriv_besselJReal (lt_trans one_pos hy.1)).deriv]
      have hy0 : 0 < y := lt_trans one_pos hy.1
      have hJ1 : 0 < besselJReal 1 y :=
        besselJReal_one_pos_of_Ioc_383 ⟨hy0, by linarith [hy.2]⟩
      have hnum : (1 : ℝ) ^ 2 - y ^ 2 ≤ 0 := by nlinarith [hy.1]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum hy0.le) hJ1.le
  have hpos_all : ∀ x ∈ Ioc 0 (184 / 100), 0 < deriv (besselJReal 1) x := by
    intro x hx
    by_cases hx1 : x ≤ 1
    · exact deriv_besselJReal_pos_of_Ioc ⟨hx.1, hx1⟩
    · have hx1_le : 1 ≤ x := (lt_of_not_ge hx1).le
      have hle := hant ⟨hx1_le, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2
      have h184 : 0 < (184 / 100 : ℝ) * deriv (besselJReal 1) (184 / 100) :=
        mul_pos (by norm_num) deriv_besselJReal_one_at_184_pos
      exact (mul_pos_iff_of_pos_left hx.1).mp (lt_of_lt_of_le h184 hle)
  by_contra! hle
  have hpos := hpos_all (firstBesselDerivZero 1)
    ⟨lt_trans one_pos (firstBesselDerivZero_gt zero_le_one), hle⟩
  rw [deriv_besselJReal_firstBesselDerivZero zero_le_one] at hpos
  exact lt_irrefl 0 hpos

/-- `firstBesselDerivZero 1 < 185 / 100`. -/
theorem firstBesselDerivZero_one_lt : firstBesselDerivZero 1 < 185 / 100 := by
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' (by norm_num : (184 / 100 : ℝ) ≤ 185 / 100)
    ((continuousOn_deriv_besselJReal_Ioi 1).mono fun _ ht =>
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 184 / 100) ht.1)
    ⟨deriv_besselJReal_one_at_185_neg.le, deriv_besselJReal_one_at_184_pos.le⟩
  have hle := firstBesselDerivZero_le_of_zero
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 184 / 100) hz_mem.1) hz0
  refine lt_of_le_of_ne (hle.trans hz_mem.2) fun heq => ?_
  have hz_eq : z = 185 / 100 := by linarith [hz_mem.2]
  rw [hz_eq] at hz0
  linarith [deriv_besselJReal_one_at_185_neg]

end Cslib.ForMathlib.Bessel
