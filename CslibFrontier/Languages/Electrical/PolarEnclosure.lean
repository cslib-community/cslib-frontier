/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.BoundedRealCertificate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Certified rational enclosures of magnitude/angle and dB/angle values

Touchstone files list each complex entry either as real and imaginary parts (`RI`, exact decimal
rationals), as magnitude and angle in degrees (`MA`), or as `20 log₁₀` of the magnitude and angle
(`DB`). The exact values of the last two,

* `MA`: `a e^{i b π / 180}`,
* `DB`: `10^{a / 20} e^{i b π / 180}`,

are irrational for almost all rational `a` and `b`. This file computes, in the kernel, a disk in
the Gaussian rationals `ℚ(i)` (Mathlib's `QuadraticAlgebra ℚ (-1) 0`) that provably contains
the exact value: a center `c` and a rational radius `r` with `‖z - c‖ ≤ r`
(`Cslib.Electrical.RatDisk.Contains`).

## The enclosures

* **Angle.** `b` degrees is reduced exactly to `b = r + 90 k` with `|r| ≤ 45`, so that
  `e^{i b π/180} = i^(k mod 4) e^{i r π/180}`. The angle `r π / 180` is replaced by the rational
  `t = r π₀ / 180` (rounded), where `π₀` is Mathlib's 20-decimal lower bound on `π`
  (`Real.pi_gt_d20`, `Real.pi_lt_d20`); the change costs at most `|r π/180 - t|`, since
  `|e^{ix} - e^{iy}| ≤ |x - y|`. Then `e^{it}` is the Taylor sum of `terms` terms, with Mathlib's
  remainder bound `Complex.exp_bound` (`Cslib.Electrical.angleDisk`,
  `Cslib.Electrical.angleDisk_contains`). Its real and imaginary parts give `cos` and `sin` of
  `b` degrees (`Cslib.Electrical.abs_cos_sub_le`, `Cslib.Electrical.abs_sin_sub_le`).
* **`log 10`** from the identity `10 = (16/15)^23 (25/24)^17 (81/80)^10` and the series
  `-log (1 - x) = Σ x^(i+1)/(i+1)` with Mathlib's remainder `Real.abs_log_sub_add_sum_range_le`
  (`Cslib.Electrical.abs_log_ten_sub_le`).
* **`10^{a/20}`.** `a / 20 = n + f` with `n = ⌊a / 20⌋` and `0 ≤ f < 1`, so
  `10^{a/20} = 10^n (e^{u})^4` with `u = f log 10 / 4 ∈ [0, 0.58]`. The Taylor sum is a lower
  bound for `e^u` and, with `Real.exp_bound'`, an upper bound (`Cslib.Electrical.dbMagnitude`,
  `Cslib.Electrical.dbMagnitude_mem`).
* **Entries.** `Cslib.Electrical.maDisk` and `Cslib.Electrical.dbDisk` combine them
  (`Cslib.Electrical.maDisk_contains`, `Cslib.Electrical.dbDisk_contains`).

Every intermediate result is rounded outward to the grid `1 / scale` to keep the rationals small.
The radius is then about `|a| 10⁻²⁰` for the default precision, limited by the 20 decimals of
`π`. When a reduced argument falls outside the range of the Taylor bound (only possible at
absurdly coarse precisions), the trivial enclosures `|e^{ix}| = 1` and `10^n ≤ 10^{a/20} ≤
10^{n+1}` are used instead, so every result is sound at every precision.

## Main definitions

* `Cslib.Electrical.Precision`: Taylor terms and rounding grid.
* `Cslib.Electrical.RatDisk`: a disk with Gaussian-rational center and rational radius.
* `Cslib.Electrical.angleDisk`, `Cslib.Electrical.dbMagnitude`, `Cslib.Electrical.maDisk`,
  `Cslib.Electrical.dbDisk`.

## Main results

* `Cslib.Electrical.angleDisk_contains`, with `Cslib.Electrical.abs_cos_sub_le` and
  `Cslib.Electrical.abs_sin_sub_le`.
* `Cslib.Electrical.abs_log_ten_sub_le`.
* `Cslib.Electrical.dbMagnitude_mem`.
* `Cslib.Electrical.maDisk_contains`, `Cslib.Electrical.dbDisk_contains`.

## References

The data formats are those of the IBIS Open Forum, *Touchstone File Format Specification*,
Version 2.0 (2009), which defines version 1.0 too; the meanings above are the ones used for
Touchstone files in this library. The enclosures are original; the analytic inputs are Mathlib's
`Complex.exp_bound`, `Real.exp_bound'`, `Real.sum_le_exp_of_nonneg`,
`Real.abs_log_sub_add_sum_range_le` and `Real.pi_gt_d20` / `Real.pi_lt_d20`.
-/

@[expose] public section

open Complex Finset
open Cslib.LinearAlgebra (toComplex toComplex_apply)

namespace Cslib.Electrical

local notation "ℚi" => QuadraticAlgebra ℚ (-1) 0

/-! ### Precision and rounding -/

/-- The precision of an enclosure: the number of Taylor (and logarithm-series) terms, and the
grid `1 / scale` to which intermediate results are rounded outward. -/
structure Precision where
  /-- Number of series terms. -/
  terms : ℕ
  /-- Intermediate results are rounded to multiples of `1 / scale`. -/
  scale : ℕ
  terms_pos : 0 < terms := by decide
  scale_pos : 0 < scale := by decide

/-- The default precision: 20 terms and the grid `10⁻²⁴`. Its radii are about `10⁻²⁰` times the
magnitude, set by the 20 decimals of `π` in Mathlib. -/
def Precision.default : Precision := ⟨20, 10 ^ 24, by decide, by decide⟩

/-- `q` rounded down to the grid `1 / d`. -/
def roundDown (d : ℕ) (q : ℚ) : ℚ := (⌊q * d⌋ : ℚ) / d

/-- `q` rounded up to the grid `1 / d`. -/
def roundUp (d : ℕ) (q : ℚ) : ℚ := (⌈q * d⌉ : ℚ) / d

private theorem roundDown_le {d : ℕ} (hd : 0 < d) (q : ℚ) : roundDown d q ≤ q := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  rw [roundDown, div_le_iff₀ hd']
  exact Int.floor_le _

private theorem sub_roundDown_le {d : ℕ} (hd : 0 < d) (q : ℚ) : q - roundDown d q ≤ 1 / d := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have h := Int.lt_floor_add_one (q * d)
  rw [roundDown, show q - (⌊q * d⌋ : ℚ) / d = (q * d - ⌊q * d⌋) / d by field_simp]
  exact div_le_div_of_nonneg_right (by linarith) hd'.le

private theorem roundDown_nonneg {d : ℕ} {q : ℚ} (hq : 0 ≤ q) : 0 ≤ roundDown d q := by
  unfold roundDown
  have : (0 : ℤ) ≤ ⌊q * d⌋ := Int.floor_nonneg.2 (mul_nonneg hq (Nat.cast_nonneg _))
  positivity

private theorem le_roundUp {d : ℕ} (hd : 0 < d) (q : ℚ) : q ≤ roundUp d q := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  rw [roundUp, le_div_iff₀ hd']
  exact Int.le_ceil _

/-! ### Disks -/

/-- A disk in `ℂ` with a Gaussian-rational center and a rational radius. -/
structure RatDisk where
  /-- The center. -/
  center : ℚi
  /-- The radius. -/
  radius : ℚ
  deriving DecidableEq

/-- `E` contains `z`: `‖z - c‖ ≤ r`. -/
def RatDisk.Contains (E : RatDisk) (z : ℂ) : Prop :=
  ‖z - toComplex E.center‖ ≤ E.radius

/-- A disk is a nonnegative radius once it contains a point. -/
theorem RatDisk.Contains.radius_nonneg {E : RatDisk} {z : ℂ} (h : E.Contains z) :
    (0 : ℝ) ≤ E.radius :=
  (norm_nonneg _).trans h

/-- Both parts of `z` rounded down to the grid `1 / d`. -/
def roundGauss (d : ℕ) (z : ℚi) : ℚi := ⟨roundDown d z.re, roundDown d z.im⟩

private theorem norm_sub_roundGauss_le {d : ℕ} (hd : 0 < d) (z : ℚi) :
    ‖toComplex z - toComplex (roundGauss d z)‖ ≤ ((2 / d : ℚ) : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := roundDown_le hd z.re
  have h2 := sub_roundDown_le hd z.re
  have h3 := roundDown_le hd z.im
  have h4 := sub_roundDown_le hd z.im
  simp only [toComplex_apply, roundGauss, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
    ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  have h1' : (0 : ℝ) ≤ (z.re : ℝ) - (roundDown d z.re : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 h1
    linarith
  have h3' : (0 : ℝ) ≤ (z.im : ℝ) - (roundDown d z.im : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 h3
    linarith
  have h2' : (z.re : ℝ) - (roundDown d z.re : ℝ) ≤ 1 / d := by
    have := (Rat.cast_le (K := ℝ)).2 h2
    push_cast at this
    exact this
  have h4' : (z.im : ℝ) - (roundDown d z.im : ℝ) ≤ 1 / d := by
    have := (Rat.cast_le (K := ℝ)).2 h4
    push_cast at this
    exact this
  rw [abs_of_nonneg h1', abs_of_nonneg h3']
  have e : ((2 / d : ℚ) : ℝ) = 1 / d + 1 / d := by push_cast; ring
  rw [e]
  linarith

/-! ### Exponential partial sums -/

/-- The Taylor sum `Σ_{m < n} z^m / m!`, in any `ℚ`-algebra. -/
def expSum {A : Type*} [Ring A] [Algebra ℚ A] (z : A) : ℕ → A
  | 0 => 0
  | m + 1 => expSum z m + ((m.factorial : ℚ)⁻¹) • z ^ m

private theorem map_expSum {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (z : A) (n : ℕ) : f (expSum z n) = expSum (f z) n := by
  induction n with
  | zero => simp [expSum]
  | succ m ih => simp [expSum, ih, map_add, map_smul, map_pow]

private theorem expSum_eq {K : Type*} [Field K] [CharZero K] (z : K) (n : ℕ) :
    expSum z n = ∑ m ∈ range n, z ^ m / m.factorial := by
  induction n with
  | zero => simp [expSum]
  | succ m ih =>
    rw [expSum, ih, sum_range_succ, Rat.smul_def]
    push_cast
    ring

private theorem cast_expSum (q : ℚ) (n : ℕ) :
    ((expSum q n : ℚ) : ℝ) = ∑ m ∈ range n, (q : ℝ) ^ m / m.factorial := by
  rw [← expSum_eq]
  have h := map_expSum (Algebra.ofId ℚ ℝ) q n
  simpa using h

/-! ### `π` -/

/-- Mathlib's 20-decimal lower bound on `π`. -/
def piLo : ℚ := 314159265358979323846 / 10 ^ 20

private theorem piLo_lt_pi : (piLo : ℝ) < Real.pi := by
  have h := Real.pi_gt_d20
  rw [piLo]
  push_cast
  norm_num at h ⊢
  linarith

private theorem pi_lt_piLo_add : Real.pi < piLo + 1 / 10 ^ 20 := by
  have h := Real.pi_lt_d20
  rw [piLo]
  push_cast
  norm_num at h ⊢
  linarith

/-! ### The angle -/

/-- The Gaussian-rational unit `i`. -/
def gaussI : ℚi := ⟨0, 1⟩

private theorem toComplex_gaussI : toComplex gaussI = I := by
  simp [toComplex_apply, gaussI]

/-- The radius of `angleDisk` before outward rounding: the Taylor remainder at `t`, the error of
`π₀` scaled by the reduced angle `r`, and the rounding of `t`. -/
def angleRadius (p : Precision) (r t : ℚ) : ℚ :=
  |t| ^ p.terms * (p.terms + 1) / (p.terms.factorial * p.terms) + |r| / (180 * 10 ^ 20) +
    1 / p.scale

/-- **The angle disk** of `b` degrees: a disk containing `e^{i b π / 180}`. -/
def angleDisk (p : Precision) (b : ℚ) : RatDisk :=
  let k : ℤ := round (b / 90)
  let r : ℚ := b - 90 * k
  let t : ℚ := roundDown p.scale (r * piLo / 180)
  if |t| ≤ 1 then
    ⟨roundGauss p.scale (gaussI ^ (k % 4).toNat * expSum (⟨0, t⟩ : ℚi) p.terms),
      roundUp p.scale (angleRadius p r t) + 2 / p.scale⟩
  else ⟨0, 1⟩

/-- `e^{iθ} = e^{iθ_r} i^q` for `θ = θ_r + (4 j + q) π/2`. -/
private theorem exp_angle_eq (b : ℚ) (k : ℤ) :
    cexp ((((b : ℝ) * Real.pi / 180 : ℝ)) * I) =
      cexp (((((b - 90 * k : ℚ) : ℝ) * Real.pi / 180 : ℝ)) * I) * I ^ (k % 4).toNat := by
  set r : ℚ := b - 90 * k with hr
  have hm : (0 : ℤ) ≤ k % 4 := Int.emod_nonneg _ (by decide)
  have hq : (((k % 4).toNat : ℕ) : ℂ) = ((k % 4 : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hm]
  have hk : ((k : ℤ) : ℂ) = 4 * ((k / 4 : ℤ) : ℂ) + ((k % 4 : ℤ) : ℂ) := by
    have h : k = 4 * (k / 4) + k % 4 := by omega
    have h2 := congrArg (Int.cast : ℤ → ℂ) h
    push_cast at h2
    exact h2
  have hb : (b : ℂ) = (r : ℂ) + 90 * (k : ℂ) := by
    rw [hr]
    push_cast
    ring
  have e : ((((b : ℝ) * Real.pi / 180 : ℝ)) : ℂ) * I =
      (((r : ℝ) * Real.pi / 180 : ℝ) : ℂ) * I + (((k % 4).toNat : ℕ) : ℂ) * (Real.pi / 2 * I) +
        ((k / 4 : ℤ) : ℂ) * (2 * Real.pi * I) := by
    rw [hq]
    push_cast
    rw [hb, hk]
    ring
  rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    Complex.exp_natCast_mul, Complex.exp_pi_div_two_mul_I, mul_one]

/-- **The angle disk contains `e^{i b π / 180}`.** -/
theorem angleDisk_contains (p : Precision) (b : ℚ) :
    (angleDisk p b).Contains (cexp ((((b : ℝ) * Real.pi / 180 : ℝ)) * I)) := by
  unfold angleDisk RatDisk.Contains
  dsimp only
  rw [exp_angle_eq b (round (b / 90))]
  set k : ℤ := round (b / 90)
  set r : ℚ := b - 90 * k
  set t : ℚ := roundDown p.scale (r * piLo / 180)
  split_ifs with ht
  swap
  · rw [map_zero, sub_zero, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  simp only
  have hd := p.scale_pos
  have hn := p.terms_pos
  set θ : ℝ := (r : ℝ) * Real.pi / 180 with hθ
  set q := (k % 4).toNat
  -- the unrounded center
  set c : ℚi := gaussI ^ q * expSum (⟨0, t⟩ : ℚi) p.terms with hc
  have hcC : toComplex c = I ^ q * ∑ m ∈ range p.terms, (((t : ℝ) : ℂ) * I) ^ m / m.factorial := by
    rw [hc, map_mul, map_pow, toComplex_gaussI, map_expSum, expSum_eq]
    congr 3
    simp [toComplex_apply]
  -- Taylor remainder at `t`
  have hT : ‖cexp (((t : ℝ) : ℂ) * I) - ∑ m ∈ range p.terms, (((t : ℝ) : ℂ) * I) ^ m /
      m.factorial‖ ≤
        |(t : ℝ)| ^ p.terms * ((p.terms.succ : ℝ) * (p.terms.factorial * p.terms : ℝ)⁻¹) := by
    have hx : ‖((t : ℝ) : ℂ) * I‖ = |(t : ℝ)| := by simp
    have h1 : ‖((t : ℝ) : ℂ) * I‖ ≤ 1 := by rw [hx]; exact_mod_cast ht
    have := Complex.exp_bound h1 hn
    rwa [hx] at this
  -- moving from `θ` to `t`
  have hpi1 := piLo_lt_pi
  have hpi2 := pi_lt_piLo_add
  have hθt : |θ - t| ≤ |(r : ℝ)| / (180 * 10 ^ 20) + 1 / p.scale := by
    have h1 : t ≤ r * piLo / 180 := roundDown_le hd _
    have h2 : r * piLo / 180 - t ≤ 1 / p.scale := sub_roundDown_le hd _
    have h1' : (t : ℝ) ≤ (r : ℝ) * piLo / 180 := by exact_mod_cast h1
    have h2' : (r : ℝ) * piLo / 180 - t ≤ 1 / p.scale := by
      have := (Rat.cast_le (K := ℝ)).2 h2
      push_cast at this
      linarith
    have e : θ - t = (r : ℝ) * (Real.pi - piLo) / 180 + ((r : ℝ) * piLo / 180 - t) := by
      rw [hθ]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h3 : |(r : ℝ) * (Real.pi - piLo) / 180| ≤ |(r : ℝ)| / (180 * 10 ^ 20) := by
      rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < Real.pi - piLo),
        abs_of_pos (by norm_num : (0 : ℝ) < 180)]
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      have : |(r : ℝ)| * (Real.pi - piLo) ≤ |(r : ℝ)| * (1 / 10 ^ 20) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      nlinarith [abs_nonneg (r : ℝ)]
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (r : ℝ) * piLo / 180 - t)]
    linarith
  have hshift : ‖cexp ((θ : ℂ) * I) - cexp (((t : ℝ) : ℂ) * I)‖ ≤ |θ - t| := by
    have e : cexp ((θ : ℂ) * I) - cexp (((t : ℝ) : ℂ) * I) =
        cexp (((t : ℝ) : ℂ) * I) * (cexp (I * ((θ - t : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ - t)
    simpa [Real.norm_eq_abs] using this
  -- assemble
  have hmain : ‖cexp ((θ : ℂ) * I) * I ^ q - toComplex c‖ ≤ (angleRadius p r t : ℝ) := by
    rw [hcC, mul_comm (I ^ q), ← sub_mul, norm_mul, norm_pow, Complex.norm_I, one_pow,
      mul_one]
    calc ‖cexp ((θ : ℂ) * I) - ∑ m ∈ range p.terms, (((t : ℝ) : ℂ) * I) ^ m / m.factorial‖
        ≤ ‖cexp ((θ : ℂ) * I) - cexp (((t : ℝ) : ℂ) * I)‖ +
          ‖cexp (((t : ℝ) : ℂ) * I) - ∑ m ∈ range p.terms, (((t : ℝ) : ℂ) * I) ^ m /
            m.factorial‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (angleRadius p r t : ℝ) := by
        refine (add_le_add (hshift.trans hθt) hT).trans (le_of_eq ?_)
        simp only [angleRadius, Nat.succ_eq_add_one]
        push_cast
        field_simp
        ring
  have hround := norm_sub_roundGauss_le hd c
  have hup : (angleRadius p r t : ℝ) ≤ (roundUp p.scale (angleRadius p r t) : ℝ) := by
    exact_mod_cast le_roundUp hd _
  calc ‖cexp ((θ : ℂ) * I) * I ^ q - toComplex (roundGauss p.scale c)‖
      ≤ ‖cexp ((θ : ℂ) * I) * I ^ q - toComplex c‖ +
        ‖toComplex c - toComplex (roundGauss p.scale c)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ((roundUp p.scale (angleRadius p r t) + 2 / p.scale : ℚ) : ℝ) := by
      push_cast at hround ⊢
      linarith

/-- **Cosine of `b` degrees**: within the radius of the real part of the angle disk's center. -/
theorem abs_cos_sub_le (p : Precision) (b : ℚ) :
    |Real.cos (b * Real.pi / 180) - (angleDisk p b).center.re| ≤ (angleDisk p b).radius := by
  have h := angleDisk_contains p b
  refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans h)
  rw [sub_re, Complex.exp_ofReal_mul_I_re]
  simp [toComplex_apply]

/-- **Sine of `b` degrees**: within the radius of the imaginary part of the angle disk's
center. -/
theorem abs_sin_sub_le (p : Precision) (b : ℚ) :
    |Real.sin (b * Real.pi / 180) - (angleDisk p b).center.im| ≤ (angleDisk p b).radius := by
  have h := angleDisk_contains p b
  refine le_trans (le_of_eq ?_) ((Complex.abs_im_le_norm _).trans h)
  rw [sub_im, Complex.exp_ofReal_mul_I_im]
  simp [toComplex_apply]

/-! ### `log 10` -/

/-- The series `Σ_{i < n} x^(i+1) / (i+1)`, which approximates `-log (1 - x)` for `|x| < 1`. -/
def logSeries (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => logSeries x n + x ^ (n + 1) / (n + 1)

private theorem cast_logSeries (x : ℚ) (n : ℕ) :
    ((logSeries x n : ℚ) : ℝ) = ∑ i ∈ range n, (x : ℝ) ^ (i + 1) / (i + 1) := by
  induction n with
  | zero => simp [logSeries]
  | succ m ih =>
    rw [logSeries, sum_range_succ, ← ih]
    push_cast
    ring

/-- `|-log (1 - x) - logSeries x n| ≤ x^(n+1) / (1 - x)` for `0 ≤ x < 1`. -/
private theorem abs_neg_log_sub_logSeries {x : ℚ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    |-Real.log (1 - x) - logSeries x n| ≤ (x : ℝ) ^ (n + 1) / (1 - x) := by
  have hx : |(x : ℝ)| < 1 := by
    rw [abs_of_nonneg (by exact_mod_cast h0)]
    exact_mod_cast h1
  have h := Real.abs_log_sub_add_sum_range_le hx n
  rw [abs_of_nonneg (by exact_mod_cast h0 : (0 : ℝ) ≤ x)] at h
  rw [cast_logSeries, ← abs_neg]
  convert h using 2
  ring

/-- The approximation `23 s(1/16) + 17 s(1/25) + 10 s(1/81)` of `log 10`, where
`s(x) = logSeries x n` approximates `-log (1 - x)`. -/
def log10Mid (n : ℕ) : ℚ :=
  23 * logSeries (1 / 16) n + 17 * logSeries (1 / 25) n + 10 * logSeries (1 / 81) n

/-- The error bound of `log10Mid n`. -/
def log10Err (n : ℕ) : ℚ :=
  23 * (1 / 16) ^ (n + 1) / (15 / 16) + 17 * (1 / 25) ^ (n + 1) / (24 / 25) +
    10 * (1 / 81) ^ (n + 1) / (80 / 81)

/-- **`log 10` enclosure**: `|log 10 - log10Mid n| ≤ log10Err n`, from
`10 = (16/15)^23 (25/24)^17 (81/80)^10`. -/
theorem abs_log_ten_sub_le (n : ℕ) : |Real.log 10 - log10Mid n| ≤ log10Err n := by
  have hid : Real.log 10 = 23 * -Real.log (1 - (1 / 16 : ℚ)) + 17 * -Real.log (1 - (1 / 25 : ℚ)) +
      10 * -Real.log (1 - (1 / 81 : ℚ)) := by
    have e : (10 : ℝ) = ((((1 - (1 / 16 : ℚ) : ℚ) : ℝ) ^ 23)⁻¹ *
        (((1 - (1 / 25 : ℚ) : ℚ) : ℝ) ^ 17)⁻¹) * (((1 - (1 / 81 : ℚ) : ℚ) : ℝ) ^ 10)⁻¹ := by
      norm_num
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_inv, Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow,
      Real.log_pow]
    push_cast
    ring
  have h1 := abs_neg_log_sub_logSeries (x := 1 / 16) (by norm_num) (by norm_num) n
  have h2 := abs_neg_log_sub_logSeries (x := 1 / 25) (by norm_num) (by norm_num) n
  have h3 := abs_neg_log_sub_logSeries (x := 1 / 81) (by norm_num) (by norm_num) n
  rw [hid, log10Mid, log10Err]
  push_cast at h1 h2 h3 ⊢
  have e1 : (1 : ℝ) - 1 / 16 = 15 / 16 := by norm_num
  have e2 : (1 : ℝ) - 1 / 25 = 24 / 25 := by norm_num
  have e3 : (1 : ℝ) - 1 / 81 = 80 / 81 := by norm_num
  simp only [e1, e2, e3] at h1 h2 h3 ⊢
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ### `10^{a/20}` -/

/-- The upper Taylor bound `Σ_{m < N} u^m/m! + u^N (N+1)/(N! N)` on `e^u` for `0 ≤ u ≤ 1`. -/
def expUpper (N : ℕ) (u : ℚ) : ℚ :=
  expSum u N + u ^ N * (N + 1) / (N.factorial * N)

/-- **The magnitude enclosure** `(lo, hi)` of `10^{a/20}`. -/
def dbMagnitude (p : Precision) (a : ℚ) : ℚ × ℚ :=
  let n : ℤ := ⌊a / 20⌋
  let f : ℚ := a / 20 - n
  let ul : ℚ := max 0 (roundDown p.scale (f * (log10Mid p.terms - log10Err p.terms) / 4))
  let uh : ℚ := roundUp p.scale (f * (log10Mid p.terms + log10Err p.terms) / 4)
  if uh ≤ 1 then
    (roundDown p.scale ((10 : ℚ) ^ n * roundDown p.scale (expSum ul p.terms) ^ 4),
      roundUp p.scale ((10 : ℚ) ^ n * roundUp p.scale (expUpper p.terms uh) ^ 4))
  else ((10 : ℚ) ^ n, (10 : ℚ) ^ (n + 1))

/-- **`10^{a/20}` lies in its magnitude enclosure.** -/
theorem dbMagnitude_mem (p : Precision) (a : ℚ) :
    ((dbMagnitude p a).1 : ℝ) ≤ (10 : ℝ) ^ ((a : ℝ) / 20) ∧
      (10 : ℝ) ^ ((a : ℝ) / 20) ≤ (dbMagnitude p a).2 := by
  have hd := p.scale_pos
  have hN := p.terms_pos
  unfold dbMagnitude
  dsimp only
  set n : ℤ := ⌊a / 20⌋
  set f : ℚ := a / 20 - n with hf_def
  set ul : ℚ := max 0 (roundDown p.scale (f * (log10Mid p.terms - log10Err p.terms) / 4)) with
    hul_def
  set uh : ℚ := roundUp p.scale (f * (log10Mid p.terms + log10Err p.terms) / 4)
  have hf0 : (0 : ℚ) ≤ f := sub_nonneg.2 (Int.floor_le _)
  have hf1 : f < 1 := by
    have := Int.lt_floor_add_one (a / 20)
    rw [hf_def]
    linarith
  have hsplit : (10 : ℝ) ^ ((a : ℝ) / 20) = (10 : ℝ) ^ n * (10 : ℝ) ^ (f : ℝ) := by
    rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num)]
    congr 1
    rw [hf_def]
    push_cast
    ring
  have h10n : (0 : ℝ) < (10 : ℝ) ^ n := zpow_pos (by norm_num) _
  rw [hsplit]
  split_ifs with hu
  · -- the Taylor case
    dsimp only
    have hL := abs_log_ten_sub_le p.terms
    rw [abs_le] at hL
    set u : ℝ := f * Real.log 10 / 4 with hu_def
    have hexp : (10 : ℝ) ^ (f : ℝ) = Real.exp u ^ 4 := by
      rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_natCast_mul]
      congr 1
      rw [hu_def]
      push_cast
      ring
    have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
    have hf0' : (0 : ℝ) ≤ f := by exact_mod_cast hf0
    have hu0 : 0 ≤ u := by positivity
    have hul : (ul : ℝ) ≤ u := by
      rw [hul_def]
      push_cast
      refine max_le hu0 ?_
      have h1 := roundDown_le hd (f * (log10Mid p.terms - log10Err p.terms) / 4)
      have h1' : (roundDown p.scale (f * (log10Mid p.terms - log10Err p.terms) / 4) : ℝ) ≤
          f * ((log10Mid p.terms : ℝ) - log10Err p.terms) / 4 := by exact_mod_cast h1
      refine h1'.trans ?_
      rw [hu_def]
      have : (f : ℝ) * ((log10Mid p.terms : ℝ) - log10Err p.terms) ≤ f * Real.log 10 :=
        mul_le_mul_of_nonneg_left (by linarith) hf0'
      linarith
    have huh : u ≤ (uh : ℝ) := by
      have h1 := le_roundUp hd (f * (log10Mid p.terms + log10Err p.terms) / 4)
      have h1' : (f : ℝ) * ((log10Mid p.terms : ℝ) + log10Err p.terms) / 4 ≤
          (roundUp p.scale (f * (log10Mid p.terms + log10Err p.terms) / 4) : ℝ) := by
        exact_mod_cast h1
      refine le_trans ?_ h1'
      rw [hu_def]
      have : (f : ℝ) * Real.log 10 ≤ f * ((log10Mid p.terms : ℝ) + log10Err p.terms) :=
        mul_le_mul_of_nonneg_left (by linarith) hf0'
      linarith
    have hul0 : (0 : ℚ) ≤ ul := le_max_left _ _
    have hsum0 : (0 : ℚ) ≤ expSum ul p.terms := by
      have h : (0 : ℝ) ≤ ((expSum ul p.terms : ℚ) : ℝ) := by
        rw [cast_expSum]
        have : (0 : ℝ) ≤ ul := by exact_mod_cast hul0
        positivity
      exact_mod_cast h
    rw [hexp]
    constructor
    · -- lower bound
      have hlo0 := roundDown_nonneg (d := p.scale) hsum0
      have hlo : ((roundDown p.scale (expSum ul p.terms) : ℚ) : ℝ) ≤ Real.exp u := by
        have h1 : ((roundDown p.scale (expSum ul p.terms) : ℚ) : ℝ) ≤
            ((expSum ul p.terms : ℚ) : ℝ) := by exact_mod_cast roundDown_le hd _
        refine h1.trans ?_
        rw [cast_expSum]
        exact (Real.sum_le_exp_of_nonneg (by exact_mod_cast hul0) _).trans
          (Real.exp_le_exp.2 hul)
      have h4 : ((roundDown p.scale (expSum ul p.terms) : ℚ) : ℝ) ^ 4 ≤ Real.exp u ^ 4 :=
        pow_le_pow_left₀ (by exact_mod_cast hlo0) hlo 4
      have h2 := roundDown_le hd ((10 : ℚ) ^ n * roundDown p.scale (expSum ul p.terms) ^ 4)
      have h2' : ((roundDown p.scale ((10 : ℚ) ^ n * roundDown p.scale (expSum ul p.terms) ^ 4)
          : ℚ) : ℝ) ≤ (10 : ℝ) ^ n * ((roundDown p.scale (expSum ul p.terms) : ℚ) : ℝ) ^ 4 := by
        have := (Rat.cast_le (K := ℝ)).2 h2
        push_cast at this ⊢
        exact this
      exact h2'.trans (mul_le_mul_of_nonneg_left h4 h10n.le)
    · -- upper bound
      have huh0 : (0 : ℝ) ≤ uh := hu0.trans huh
      have hup : Real.exp u ≤ ((roundUp p.scale (expUpper p.terms uh) : ℚ) : ℝ) := by
        have h1 : ((expUpper p.terms uh : ℚ) : ℝ) ≤
            ((roundUp p.scale (expUpper p.terms uh) : ℚ) : ℝ) := by
          exact_mod_cast le_roundUp hd _
        refine le_trans ?_ h1
        refine (Real.exp_le_exp.2 huh).trans ?_
        have hb := Real.exp_bound' huh0 (by exact_mod_cast hu) hN
        refine hb.trans (le_of_eq ?_)
        rw [expUpper]
        push_cast
        rw [cast_expSum]
      have h4 : Real.exp u ^ 4 ≤ ((roundUp p.scale (expUpper p.terms uh) : ℚ) : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos u).le hup 4
      have h2 := le_roundUp hd ((10 : ℚ) ^ n * roundUp p.scale (expUpper p.terms uh) ^ 4)
      have h2' : (10 : ℝ) ^ n * ((roundUp p.scale (expUpper p.terms uh) : ℚ) : ℝ) ^ 4 ≤
          ((roundUp p.scale ((10 : ℚ) ^ n * roundUp p.scale (expUpper p.terms uh) ^ 4)
            : ℚ) : ℝ) := by
        have := (Rat.cast_le (K := ℝ)).2 h2
        push_cast at this ⊢
        exact this
      exact (mul_le_mul_of_nonneg_left h4 h10n.le).trans h2'
  · -- the trivial case `1 ≤ 10^f ≤ 10`
    dsimp only
    have hf0' : (0 : ℝ) ≤ f := by exact_mod_cast hf0
    have hf1' : (f : ℝ) ≤ 1 := by exact_mod_cast hf1.le
    have hlo : (1 : ℝ) ≤ (10 : ℝ) ^ (f : ℝ) := Real.one_le_rpow (by norm_num) hf0'
    have hhi : (10 : ℝ) ^ (f : ℝ) ≤ 10 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10) hf1'
    push_cast
    constructor
    · nlinarith
    · rw [zpow_add_one₀ (by norm_num)]
      nlinarith

/-! ### Entries -/

/-- **The `MA` disk** of magnitude `a` and angle `b` degrees. -/
def maDisk (p : Precision) (a b : ℚ) : RatDisk :=
  ⟨a • (angleDisk p b).center, |a| * (angleDisk p b).radius⟩

/-- **The `MA` disk contains `a e^{i b π / 180}`.** -/
theorem maDisk_contains (p : Precision) (a b : ℚ) :
    (maDisk p a b).Contains ((a : ℂ) * cexp ((((b : ℝ) * Real.pi / 180 : ℝ)) * I)) := by
  have h := angleDisk_contains p b
  unfold RatDisk.Contains at h ⊢
  rw [maDisk, map_smul, Rat.smul_def, ← mul_sub, norm_mul, Complex.norm_ratCast, Rat.cast_mul,
    Rat.cast_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- **The `DB` disk** of `a` dB and angle `b` degrees. -/
def dbDisk (p : Precision) (a b : ℚ) : RatDisk :=
  let m := dbMagnitude p a
  ⟨((m.1 + m.2) / 2) • (angleDisk p b).center,
    (m.2 - m.1) / 2 + |(m.1 + m.2) / 2| * (angleDisk p b).radius⟩

/-- **The `DB` disk contains `10^{a/20} e^{i b π / 180}`.** -/
theorem dbDisk_contains (p : Precision) (a b : ℚ) :
    (dbDisk p a b).Contains
      ((((10 : ℝ) ^ ((a : ℝ) / 20) : ℝ) : ℂ) * cexp ((((b : ℝ) * Real.pi / 180 : ℝ)) * I)) := by
  have h := angleDisk_contains p b
  have hm := dbMagnitude_mem p a
  unfold RatDisk.Contains at h ⊢
  set e := cexp ((((b : ℝ) * Real.pi / 180 : ℝ)) * I)
  set c := toComplex (angleDisk p b).center
  set lo := (dbMagnitude p a).1
  set hi := (dbMagnitude p a).2
  set M : ℝ := (10 : ℝ) ^ ((a : ℝ) / 20)
  have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  simp only [dbDisk]
  rw [map_smul, Rat.smul_def]
  have e1 : (M : ℂ) * e - (((lo + hi) / 2 : ℚ) : ℂ) * c =
      ((M - ((lo + hi) / 2 : ℚ) : ℝ) : ℂ) * e + (((lo + hi) / 2 : ℚ) : ℂ) * (e - c) := by
    push_cast
    ring
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ratCast]
  have h1 : |M - ((lo + hi) / 2 : ℚ)| ≤ (((hi - lo) / 2 : ℚ) : ℝ) := by
    rw [abs_le]
    push_cast
    constructor <;> linarith [hm.1, hm.2]
  have h2 : (|((lo + hi) / 2 : ℚ)| : ℝ) * ‖e - c‖ ≤
      (|((lo + hi) / 2 : ℚ)| : ℝ) * (angleDisk p b).radius :=
    mul_le_mul_of_nonneg_left h (abs_nonneg _)
  push_cast at h1 h2 ⊢
  linarith

end Cslib.Electrical
