/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity.TwoPoint
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Beckner's Two-Point Inequality and Product Operator Tensorization

This module formalizes Lemmas 1 and 2 of [Beckner1975] (p. 639):

* **Beckner's complex two-point inequality** ([Beckner1975], Lemma 1, eq. `[9]`,
  `norm_add_mul_I_sqrt_twoPoint_le`): for `1 < p ≤ 2`, `1 / p + 1 / q = 1`, and
  `ω = Complex.I * Real.sqrt (p - 1)`, every `a, b : ℂ` satisfies
  `((‖a + ω * b‖ ^ q + ‖a - ω * b‖ ^ q) / 2) ^ (1 / q) ≤`
  `((‖a + b‖ ^ p + ‖a - b‖ ^ p) / 2) ^ (1 / p)`.
  The proof reduces to `a = 1`, `b = x + i y`, applies Minkowski's inequality in `L^{q/2}` and
  reverse Minkowski's inequality in `L^{p/2}` on `Fin 2`, and closes via the real `(p, 2)` and
  `(2, q)` two-point inequalities from `Cslib.BitString`.
* **Minkowski's integral inequality** (`lintegral_rpow_lintegral_le_lintegral_lintegral_rpow`) and
  **product operator tensorization** ([Beckner1975], Lemma 2, p. 639,
  `lintegral_eLpNorm_rpow_le_eLpNorm_lintegral` and `eLpNorm_kernelOp_prod_le`): for
  `0 < p ≤ q`, the product of two `L^p → L^q` bounded integral kernel operators has operator norm
  at most the product of their norms.

## Main definitions

* `Cslib.ForMathlib.Analysis.Fourier.twoPointKernel`: the Bernoulli two-point kernel
  `1 + ω * signVal x * signVal y`.
* `Cslib.ForMathlib.Analysis.Fourier.kernelOp`: integral operator `(T f)(y) = ∫ x, K y x * f x ∂ρ`.

## Main results

* `Cslib.ForMathlib.Analysis.Fourier.norm_add_mul_I_sqrt_twoPoint_le`: Beckner's complex two-point
  inequality ([Beckner1975], Lemma 1, eq. `[9]`).
* `Cslib.ForMathlib.Analysis.Fourier.eLpNorm_twoPointOp_le`: the two-point operator
  `kernelOp bernoulliMeasure (twoPointKernel (I * √(p - 1)))` contracts
  `L^p → L^q` on `Bool` with uniform probability measure.
* `Cslib.ForMathlib.Analysis.Fourier.lintegral_rpow_lintegral_le_lintegral_lintegral_rpow`:
  Minkowski's integral inequality for `ℝ≥0∞`-valued functions.
* `Cslib.ForMathlib.Analysis.Fourier.lintegral_eLpNorm_rpow_le_eLpNorm_lintegral`,
  `Cslib.ForMathlib.Analysis.Fourier.eLpNorm_kernelOp_prod_le`: product operator tensorization
  ([Beckner1975], Lemma 2).

## References

* [W. Beckner, *Inequalities in Fourier Analysis on $R^n$*][Beckner1975], Lemmas 1 and 2, p. 639.
-/

public section

namespace Cslib.ForMathlib.Analysis.Fourier

open MeasureTheory Complex Real
open scoped ENNReal Finset

/-! ### Real two-point and Minkowski inequalities on `Fin 2` -/

section TwoPoint

/-- Real `(p, 2)` two-point inequality for `1 ≤ p ≤ 2`
(`1 + (p - 1) * x ^ 2 ≤ ((|1 + x| ^ p + |1 - x| ^ p) / 2) ^ (2 / p)`), derived from
`Cslib.BitString.sq_add_sq_mul_sq_rpow_le`. -/
private theorem real_twoPoint_p_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (x : ℝ) :
    1 + (p - 1) * x ^ 2 ≤ ((|1 + x| ^ p + |1 - x| ^ p) / 2) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  have hbase := Cslib.BitString.sq_add_sq_mul_sq_rpow_le (a := 1) (b := x) (ρ := √(p - 1))
    hp1 hp2 (sq_sqrt (sub_nonneg.2 hp1)).le
  rw [one_pow, sq_sqrt (sub_nonneg.2 hp1)] at hbase
  have hrhs := rpow_le_rpow (rpow_nonneg (by positivity) _) hbase (by positivity : 0 ≤ 2 / p)
  rw [← rpow_mul (by positivity), show (p / 2) * (2 / p) = 1 by field_simp, rpow_one] at hrhs
  exact hrhs

/-- Real `(2, q)` two-point inequality for `2 ≤ q`
(`((|1 + (√(q - 1))⁻¹ * y| ^ q + |1 - (√(q - 1))⁻¹ * y| ^ q) / 2) ^ (2 / q) ≤ 1 + y ^ 2`),
derived from `Cslib.BitString.lpNorm_noiseOp_le_lpNorm_two` on one bit. -/
private theorem real_twoPoint_two_q {q : ℝ} (hq2 : 2 ≤ q) (y : ℝ) :
    ((|1 + (√(q - 1))⁻¹ * y| ^ q + |1 - (√(q - 1))⁻¹ * y| ^ q) / 2) ^ (2 / q) ≤ 1 + y ^ 2 := by
  set r := (√(q - 1))⁻¹
  let f : (Unit → Bool) → ℝ := fun x => if x () then 1 - y else 1 + y
  have hsq := pow_le_pow_left₀ (Cslib.lpNorm_nonneg _ _)
    (Cslib.BitString.lpNorm_noiseOp_le_lpNorm_two (ι := Unit) hq2
      (inv_nonneg.2 (sqrt_nonneg _)) le_rfl f) 2
  rw [Cslib.lpNorm_two_sq, Fintype.expect_unique_bool, Cslib.lpNorm, Fintype.expect_unique_bool,
    ← rpow_natCast (n := 2), ← rpow_mul (by positivity)] at hsq
  simp only [Cslib.BitString.noiseOp_unit, Bool.not_false, Bool.not_true, f, Bool.false_eq_true,
    ↓reduceIte, Nat.cast_ofNat] at hsq
  have h1 : q⁻¹ * 2 = 2 / q := by ring
  have h2 : (1 + r) / 2 * (1 + y) + (1 - r) / 2 * (1 - y) = 1 + r * y ∧
      (1 + r) / 2 * (1 - y) + (1 - r) / 2 * (1 + y) = 1 - r * y := ⟨by ring, by ring⟩
  dsimp only [r] at h2 ⊢
  rw [h1, h2.1, h2.2] at hsq
  linarith

/-- Binary Minkowski inequality for averages (`1 ≤ r`). -/
private theorem minkowski_two_avg {r : ℝ} (a₁ a₂ b₁ b₂ : ℝ) (hr : 1 ≤ r) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    (((a₁ + b₁) ^ r + (a₂ + b₂) ^ r) / 2) ^ (1 / r) ≤
      ((a₁ ^ r + a₂ ^ r) / 2) ^ (1 / r) + ((b₁ ^ r + b₂ ^ r) / 2) ^ (1 / r) := by
  have hmink := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := ![a₁, a₂]) (g := ![b₁, b₂]) hr
    (fun i _ => by fin_cases i <;> assumption) (fun i _ => by fin_cases i <;> assumption)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hmink
  have h2 : (0 : ℝ) ≤ 2⁻¹ := by norm_num
  rw [div_eq_mul_inv _ 2, div_eq_mul_inv _ 2, div_eq_mul_inv _ 2,
    mul_rpow (by positivity) h2, mul_rpow (by positivity) h2, mul_rpow (by positivity) h2,
    ← add_mul]
  exact mul_le_mul_of_nonneg_right hmink (by positivity)

/-- Two-term reverse Minkowski inequality for `0 < θ ≤ 1`. -/
private theorem reverse_minkowski_two_avg {θ : ℝ} (a₁ a₂ b₁ b₂ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    ((a₁ ^ θ + a₂ ^ θ) / 2) ^ (1 / θ) + ((b₁ ^ θ + b₂ ^ θ) / 2) ^ (1 / θ) ≤
      (((a₁ + b₁) ^ θ + (a₂ + b₂) ^ θ) / 2) ^ (1 / θ) := by
  set A := ((a₁ ^ θ + a₂ ^ θ) / 2) ^ (1 / θ)
  set B := ((b₁ ^ θ + b₂ ^ θ) / 2) ^ (1 / θ)
  have hA0 : 0 ≤ A := rpow_nonneg (by positivity) _
  have hB0 : 0 ≤ B := rpow_nonneg (by positivity) _
  rcases hA0.eq_or_lt with hAz | hAp
  · rw [← hAz, zero_add]; dsimp [B]; gcongr <;> linarith
  rcases hB0.eq_or_lt with hBz | hBp
  · rw [← hBz, add_zero]; dsimp [A]; gcongr <;> linarith
  have hnorm {u₁ u₂ U : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
      (hU : U = ((u₁ ^ θ + u₂ ^ θ) / 2) ^ (1 / θ)) (hUp : 0 < U) :
      (u₁ / U) ^ θ + (u₂ / U) ^ θ = 2 := by
    have hUθ : U ^ θ = (u₁ ^ θ + u₂ ^ θ) / 2 := by
      rw [hU, ← rpow_mul (by positivity), one_div_mul_cancel hθ0.ne', rpow_one]
    have hne : u₁ ^ θ + u₂ ^ θ ≠ 0 := fun h => by linarith [rpow_pos_of_pos hUp θ, hUθ]
    rw [div_rpow hu₁ hUp.le, div_rpow hu₂ hUp.le, ← add_div, hUθ, div_div_eq_mul_div,
      mul_div_cancel_left₀ _ hne]
  have hstep (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      A / (A + B) * (u / A) ^ θ + B / (A + B) * (v / B) ^ θ ≤ ((u + v) / (A + B)) ^ θ := by
    have h := (Real.concaveOn_rpow hθ0.le hθ1).2 (by positivity : (0 : ℝ) ≤ u / A)
      (by positivity : (0 : ℝ) ≤ v / B) (by positivity : 0 ≤ A / (A + B))
      (by positivity : 0 ≤ B / (A + B)) (by rw [← add_div, div_self (by positivity)])
    simp only [smul_eq_mul] at h
    have hs : A / (A + B) * (u / A) + B / (A + B) * (v / B) = (u + v) / (A + B) := by
      field_simp [hAp.ne', hBp.ne', (add_pos hAp hBp).ne']
    rwa [hs] at h
  have h2 : (2 : ℝ) ≤ ((a₁ + b₁) ^ θ + (a₂ + b₂) ^ θ) / (A + B) ^ θ := by
    rw [add_div, ← div_rpow (by positivity) (by positivity),
      ← div_rpow (by positivity) (by positivity)]
    have hA2 := hnorm ha₁ ha₂ rfl hAp
    have hB2 := hnorm hb₁ hb₂ rfl hBp
    have h1 := hstep a₁ b₁ ha₁ hb₁
    have h2' := hstep a₂ b₂ ha₂ hb₂
    calc (2 : ℝ) = A / (A + B) * ((a₁ / A) ^ θ + (a₂ / A) ^ θ) +
          B / (A + B) * ((b₁ / B) ^ θ + (b₂ / B) ^ θ) := by rw [hA2, hB2]; field_simp
      _ ≤ _ := by linarith
  have hle : (A + B) ^ θ ≤ ((a₁ + b₁) ^ θ + (a₂ + b₂) ^ θ) / 2 := by
    rw [le_div_iff₀ (rpow_pos_of_pos (by positivity) _)] at h2; linarith
  have hpow := rpow_le_rpow (rpow_nonneg (by positivity) _) hle (by positivity : 0 ≤ 1 / θ)
  rwa [← rpow_mul (by positivity), mul_one_div_cancel hθ0.ne', rpow_one] at hpow

/-- Normalized (`a = 1`) case of Beckner's complex two-point inequality ([Beckner1975],
Lemma 1, eq. `[9]`). -/
private theorem norm_add_mul_I_sqrt_twoPoint_one {p q : ℝ} (hpq : Real.HolderConjugate p q)
    (hp2 : p ≤ 2) (b : ℂ) :
    ((‖(1 : ℂ) + (I * ↑(√(p - 1))) * b‖ ^ q +
        ‖(1 : ℂ) - (I * ↑(√(p - 1))) * b‖ ^ q) / 2) ^ (1 / q) ≤
      ((‖(1 : ℂ) + b‖ ^ p + ‖(1 : ℂ) - b‖ ^ p) / 2) ^ (1 / p) := by
  have hp1 : 1 < p := hpq.lt
  have hq2 : 2 ≤ q := by nlinarith [hpq.mul_eq_add]
  have hconj : √(p - 1) = (√(q - 1))⁻¹ := eq_inv_of_mul_eq_one_left <| by
    rw [← sqrt_mul (by linarith), show (p - 1) * (q - 1) = 1 by linarith [hpq.mul_eq_add], sqrt_one]
  set r := √(p - 1)
  have hsq_pow (s : ℝ) (z : ℂ) : ‖z‖ ^ s = (‖z‖ ^ 2) ^ (s / 2) := by
    rw [← rpow_natCast (n := 2), ← rpow_mul (norm_nonneg z)]; ring_nf
  have hconst (s c : ℝ) (hs : 0 < s) (hc : 0 ≤ c) :
      ((c ^ (s / 2) + c ^ (s / 2)) / 2) ^ (2 / s) = c := by
    rw [show (c ^ (s / 2) + c ^ (s / 2)) / 2 = c ^ (s / 2) by ring, ← rpow_mul hc,
      show s / 2 * (2 / s) = 1 by field_simp, rpow_one]
  have habs (s t : ℝ) : (t ^ 2) ^ (s / 2) = |t| ^ s := by
    rw [← sq_abs t, ← rpow_natCast (n := 2), ← rpow_mul (abs_nonneg t)]; ring_nf
  have hmink := minkowski_two_avg ((1 - r * b.im) ^ 2) ((1 + r * b.im) ^ 2) (r ^ 2 * b.re ^ 2)
    (r ^ 2 * b.re ^ 2) (by linarith : 1 ≤ q / 2) (sq_nonneg _) (sq_nonneg _)
    (by positivity) (by positivity)
  rw [show 1 / (q / 2) = 2 / q by ring, hconst q _ hpq.symm.pos (by positivity),
    habs, habs, add_comm (|1 - r * b.im| ^ q)] at hmink
  have hup := hmink.trans <| add_le_add_left (show ((|1 + r * b.im| ^ q + |1 - r * b.im| ^ q) / 2) ^
    (2 / q) ≤ 1 + b.im ^ 2 by rw [hconj]; exact real_twoPoint_two_q hq2 b.im) _
  have hrev := reverse_minkowski_two_avg ((1 + b.re) ^ 2) ((1 - b.re) ^ 2) (b.im ^ 2) (b.im ^ 2)
    (by linarith : 0 < p / 2) (by linarith) (sq_nonneg _) (sq_nonneg _)
    (sq_nonneg _) (sq_nonneg _)
  rw [show 1 / (p / 2) = 2 / p by ring, hconst p _ hpq.pos (sq_nonneg _), habs, habs] at hrev
  have hlo := (add_le_add_left (real_twoPoint_p_two hp1.le hp2 b.re) _).trans hrev
  have hnorm_eq :
      ‖(1 : ℂ) + (I * ↑r) * b‖ ^ 2 = (1 - r * b.im) ^ 2 + r ^ 2 * b.re ^ 2 ∧
      ‖(1 : ℂ) - (I * ↑r) * b‖ ^ 2 = (1 + r * b.im) ^ 2 + r ^ 2 * b.re ^ 2 ∧
      ‖(1 : ℂ) + b‖ ^ 2 = (1 + b.re) ^ 2 + b.im ^ 2 ∧
      ‖(1 : ℂ) - b‖ ^ 2 = (1 - b.re) ^ 2 + b.im ^ 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Complex.sq_norm, Complex.normSq_apply] <;>
      ring
  have hsq : ((‖(1 : ℂ) + (I * ↑r) * b‖ ^ q + ‖(1 : ℂ) - (I * ↑r) * b‖ ^ q) / 2) ^ (2 / q) ≤
      ((‖(1 : ℂ) + b‖ ^ p + ‖(1 : ℂ) - b‖ ^ p) / 2) ^ (2 / p) := by
    rw [hsq_pow q, hsq_pow q, hsq_pow p, hsq_pow p, hnorm_eq.1, hnorm_eq.2.1,
      hnorm_eq.2.2.1, hnorm_eq.2.2.2]
    have hr2 : r ^ 2 = p - 1 := sq_sqrt (by linarith)
    rw [hr2] at hup ⊢
    linarith
  have hhalf := rpow_le_rpow (rpow_nonneg (by positivity) _) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [← rpow_mul (by positivity), ← rpow_mul (by positivity),
    show (2 / q) * (1 / 2) = 1 / q by ring, show (2 / p) * (1 / 2) = 1 / p by ring] at hhalf

/-- **Beckner's Complex Two-Point Inequality** ([Beckner1975], Lemma 1, eq. `[9]`):
for `1 < p ≤ 2` with Hölder conjugate `q` (`1 / p + 1 / q = 1`) and `ω = I * √(p - 1)`,
every `a, b : ℂ` satisfies
`((‖a + ω * b‖ ^ q + ‖a - ω * b‖ ^ q) / 2) ^ (1 / q) ≤ ((‖a + b‖ ^ p + ‖a - b‖ ^ p) / 2) ^ (1 / p)`.
-/
theorem norm_add_mul_I_sqrt_twoPoint_le {p q : ℝ} (hpq : Real.HolderConjugate p q) (hp2 : p ≤ 2)
    (a b : ℂ) :
    ((‖a + (I * ↑(√(p - 1))) * b‖ ^ q + ‖a - (I * ↑(√(p - 1))) * b‖ ^ q) / 2) ^ (1 / q) ≤
      ((‖a + b‖ ^ p + ‖a - b‖ ^ p) / 2) ^ (1 / p) := by
  by_cases ha : a = 0
  · subst ha
    have hsimp (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t) : ((t ^ s + t ^ s) / 2) ^ (1 / s) = t := by
      rw [show (t ^ s + t ^ s) / 2 = t ^ s by ring, ← rpow_mul ht,
        mul_one_div_cancel hs.ne', rpow_one]
    simp only [zero_add, zero_sub, norm_neg, Complex.norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _),
      hsimp q _ hpq.symm.pos (mul_nonneg (sqrt_nonneg _) (norm_nonneg _)),
      hsimp p _ hpq.pos (norm_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg b) (sqrt_le_one.2 (by linarith [hpq.lt]))
  · have factor (r : ℝ) (hr : 0 < r) (u : ℂ) :
        ‖a‖ * ((‖1 + u‖ ^ r + ‖1 - u‖ ^ r) / 2) ^ (1 / r) =
          ((‖a + a * u‖ ^ r + ‖a - a * u‖ ^ r) / 2) ^ (1 / r) := by
      conv_lhs => rw [show ‖a‖ = (‖a‖ ^ r) ^ (1 / r) by
        rw [← rpow_mul (norm_nonneg a), mul_one_div_cancel hr.ne', rpow_one]]
      have ha0 := norm_nonneg a
      rw [← mul_rpow (rpow_nonneg ha0 _) (by positivity), ← mul_div_assoc, mul_add,
        ← mul_rpow ha0 (norm_nonneg _), ← mul_rpow ha0 (norm_nonneg _),
        ← Complex.norm_mul, ← Complex.norm_mul,
        show a * (1 + u) = a + a * u by ring, show a * (1 - u) = a - a * u by ring]
    have hmul := mul_le_mul_of_nonneg_left (norm_add_mul_I_sqrt_twoPoint_one hpq hp2 (b / a))
      (norm_nonneg a)
    rw [factor q hpq.symm.pos, factor p hpq.pos] at hmul
    rwa [show a * ((I * ↑(√(p - 1))) * (b / a)) = (I * ↑(√(p - 1))) * b by field_simp,
      show a * (b / a) = b by field_simp] at hmul

end TwoPoint

section KernelOp

/-- Uniform Bernoulli probability measure on `Bool` (assigning mass `1 / 2` to each point). -/
noncomputable def bernoulliMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure bernoulliMeasure := by
  refine ⟨?_⟩
  rw [bernoulliMeasure, smul_apply, smul_eq_mul, Measure.count_apply MeasurableSet.univ,
    (by ext b; cases b <;> simp : (Set.univ : Set Bool) = {false, true}),
    Set.encard_pair (by decide : false ≠ true)]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- Evaluation of the Bochner integral with respect to `bernoulliMeasure`. -/
theorem integral_bernoulliMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ x, f x ∂bernoulliMeasure = (2 : ℝ)⁻¹ • (f false + f true) := by
  rw [bernoulliMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    integral_fintype Integrable.of_finite, Fintype.univ_bool,
    Finset.sum_pair (by decide : true ≠ false)]
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [add_comm (f true)]

/-- Evaluation of the Lebesgue integral with respect to `bernoulliMeasure`. -/
theorem lintegral_bernoulliMeasure (f : Bool → ℝ≥0∞) :
    ∫⁻ x, f x ∂bernoulliMeasure = (2 : ℝ≥0∞)⁻¹ * (f false + f true) := by
  rw [bernoulliMeasure, lintegral_smul_measure, lintegral_count, tsum_fintype, Fintype.sum_bool,
    smul_eq_mul, add_comm]

/-- The Bernoulli two-point kernel `K_ω(y, x) = 1 + ω * signVal y * signVal x` on `Bool`. -/
noncomputable def twoPointKernel (ω : ℂ) (y x : Bool) : ℂ :=
  1 + ω * (Cslib.BitString.signVal y : ℂ) * (Cslib.BitString.signVal x : ℂ)

/-- Unfolding lemma for `twoPointKernel`. -/
theorem twoPointKernel_apply (ω : ℂ) (y x : Bool) :
    twoPointKernel ω y x =
      1 + ω * (Cslib.BitString.signVal y : ℂ) * (Cslib.BitString.signVal x : ℂ) := by
  rfl

/-- Integral operator `(T_K f)(y) = ∫ x, K y x * f x ∂μ` defined by a kernel `K`. -/
noncomputable def kernelOp {α β : Type*} [MeasurableSpace α] (μ : Measure α) (K : β → α → ℂ)
    (f : α → ℂ) (y : β) : ℂ :=
  ∫ x, K y x * f x ∂μ

/-- Unfolding lemma for `kernelOp`. -/
theorem kernelOp_apply {α β : Type*} [MeasurableSpace α] (μ : Measure α) (K : β → α → ℂ)
    (f : α → ℂ) (y : β) :
    kernelOp μ K f y = ∫ x, K y x * f x ∂μ := by
  rfl

/-- `kernelOp bernoulliMeasure (twoPointKernel ω) f` explicitly in terms of `f false ± f true`. -/
theorem twoPointOp_apply (ω : ℂ) (f : Bool → ℂ) (y : Bool) :
    kernelOp bernoulliMeasure (twoPointKernel ω) f y =
      ((f false + f true) / 2) +
        (Cslib.BitString.signVal y : ℂ) * ω * ((f false - f true) / 2) := by
  rw [kernelOp, integral_bernoulliMeasure]
  simp only [twoPointKernel, Cslib.BitString.signVal_false, Cslib.BitString.signVal_true,
    real_smul]
  cases y <;> simp <;> ring

/-- **Two-point operator contraction** ([Beckner1975], Lemma 1, operator form): for `1 < p ≤ 2`
with Hölder conjugate `q` and `ω = I * √(p - 1)`, the two-point kernel operator
`kernelOp bernoulliMeasure (twoPointKernel ω)` maps `L^p(bernoulliMeasure)` to
`L^q(bernoulliMeasure)` with norm at most `1`. -/
theorem eLpNorm_twoPointOp_le {p q : ℝ} (hpq : Real.HolderConjugate p q) (hp2 : p ≤ 2)
    (f : Bool → ℂ) :
    eLpNorm (kernelOp bernoulliMeasure (twoPointKernel (I * ↑(√(p - 1)))) f)
        (ENNReal.ofReal q) bernoulliMeasure ≤
      eLpNorm f (ENNReal.ofReal p) bernoulliMeasure := by
  have hp0 : 0 < p := by linarith [hpq.lt]
  have hq0 : 0 < q := by linarith [hpq.symm.lt]
  have havg (g : Bool → ℂ) (r : ℝ) (hr : 0 < r) :
      eLpNorm g (ENNReal.ofReal r) bernoulliMeasure =
        ENNReal.ofReal (((‖g false‖ ^ r + ‖g true‖ ^ r) / 2) ^ (1 / r)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr).ne'
      ENNReal.ofReal_ne_top Measurable.of_discrete.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal hr.le, lintegral_bernoulliMeasure]
    have hpow_ofReal (z : ℂ) : ‖z‖ₑ ^ r = ENNReal.ofReal (‖z‖ ^ r) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) hr.le]
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (zero_lt_two : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    rw [hpow_ofReal, hpow_ofReal, h2, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    congr 2; ring
  rw [havg _ q hq0, havg f p hp0, ENNReal.ofReal_le_ofReal_iff (by positivity)]
  have h1 :=
    norm_add_mul_I_sqrt_twoPoint_le hpq hp2 ((f false + f true) / 2) ((f false - f true) / 2)
  simp only [twoPointOp_apply, Cslib.BitString.signVal_false, Cslib.BitString.signVal_true,
    sub_eq_add_neg] at h1 ⊢
  simpa [show (f false + f true) / 2 + (f false + -f true) / 2 = f false by ring,
    show (f false + f true) / 2 + -((f false + -f true) / 2) = f true by ring] using h1

end KernelOp

/-! ### Minkowski's integral inequality and product operator tensorization -/

section Tensorization

/-- Truncated finite-measure case of Minkowski's integral inequality (`1 < r`). -/
private theorem lintegral_rpow_lintegral_le_bounded {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {r : ℝ} (hr : 1 < r) {F : α → β → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) {A : Set α} {B : Set β} (hA_meas : MeasurableSet A)
    (hB_meas : MeasurableSet B) (hA : μ A < ⊤) (hB : ν B < ⊤) {C : ℝ≥0∞} (hC : C < ⊤)
    (hbound : ∀ x y, F x y ≤ (A ×ˢ B).indicator (fun _ => C) (x, y)) :
    (∫⁻ y, (∫⁻ x, F x y ∂μ) ^ r ∂ν) ^ (1 / r) ≤
      ∫⁻ x, (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) ∂μ := by
  classical
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs : r.HolderConjugate (Real.conjExponent r) := .conjExponent hr
  set G : β → ℝ≥0∞ := fun y => ∫⁻ x, F x y ∂μ
  set I : ℝ≥0∞ := ∫⁻ y, G y ^ r ∂ν
  have hG_meas : Measurable G := hF.lintegral_prod_left
  have hI_lt_top : I < ⊤ := by
    have hG_bd (y : β) : G y ^ r ≤ B.indicator (fun _ => (C * μ A) ^ r) y := by
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy]
        refine ENNReal.rpow_le_rpow ((lintegral_mono fun x =>
          (hbound x y).trans_eq (show (A ×ˢ B).indicator (fun _ => C) (x, y) =
            A.indicator (fun _ => C) x by by_cases hx : x ∈ A <;> simp [hx, hy])).trans_eq ?_)
          hr0.le
        rw [lintegral_indicator hA_meas, setLIntegral_const]
      · rw [Set.indicator_of_notMem hy,
          show G y = 0 from le_antisymm ((lintegral_mono fun x => by
            simpa [hy] using hbound x y).trans_eq lintegral_zero) bot_le,
          ENNReal.zero_rpow_of_pos hr0]
    exact (lintegral_mono hG_bd).trans_lt <| by
      rw [lintegral_indicator hB_meas, setLIntegral_const]; finiteness
  rcases eq_or_ne I 0 with hI0 | hI0
  · simp [hI0, hr0]
  have hHolder : I ≤ (∫⁻ x, (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) ∂μ) * I ^ (1 / Real.conjExponent r) := by
    have hpm : Measurable fun p : α × β => F p.1 p.2 * G p.2 ^ (r - 1) :=
      hF.mul ((hG_meas.comp measurable_snd).pow_const _)
    calc I = ∫⁻ y, ∫⁻ x, F x y * G y ^ (r - 1) ∂μ ∂ν := lintegral_congr fun y => by
          rw [lintegral_mul_const _ (show Measurable (fun x => F x y) from
            hF.comp (measurable_id.prodMk measurable_const))]
          change G y ^ r = G y * G y ^ (r - 1)
          conv_rhs => enter [1]; rw [← ENNReal.rpow_one (G y)]
          rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.2 hr.le), add_sub_cancel]
      _ = ∫⁻ x, ∫⁻ y, F x y * G y ^ (r - 1) ∂ν ∂μ :=
          (lintegral_prod_symm' _ hpm).symm.trans (lintegral_prod _ hpm.aemeasurable)
      _ ≤ ∫⁻ x, (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) * I ^ (1 / Real.conjExponent r) ∂μ :=
          lintegral_mono fun x => (ENNReal.lintegral_mul_le_Lp_mul_Lq ν hs
            (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
            (hG_meas.pow_const _).aemeasurable).trans_eq <| by
              congr 2; refine lintegral_congr fun y => ?_
              rw [← ENNReal.rpow_mul, hs.sub_one_mul_conj]
      _ = _ := lintegral_mul_const _ (((hF.pow_const r).lintegral_prod_right).pow_const _)
  have hIs0 : I ^ (1 / Real.conjExponent r) ≠ 0 := by simp [hI0, hI_lt_top.ne]
  have hIsT : I ^ (1 / Real.conjExponent r) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg hs.symm.one_div_pos.le hI_lt_top.ne).ne
  conv_lhs at hHolder =>
    rw [show I = I ^ (1 / r) * I ^ (1 / Real.conjExponent r) by
      rw [← ENNReal.rpow_add _ _ hI0 hI_lt_top.ne, one_div, one_div, hs.inv_add_inv_eq_one,
        ENNReal.rpow_one]]
  exact (ENNReal.mul_le_mul_iff_left hIs0 hIsT).1 hHolder

private theorem spanning_trunc_sup {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν] (F : α → β → ℝ≥0∞)
    (x : α) (y : β) :
    ⨆ n : ℕ, ((spanningSets μ n ×ˢ spanningSets ν n).indicator
      (fun p => min (F p.1 p.2) (n : ℝ≥0∞)) (x, y)) = F x y := by
  classical
  refine le_antisymm (iSup_le fun n =>
    (Set.indicator_le_self' (fun _ _ => bot_le) (x, y)).trans (min_le_left _ _)) ?_
  obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.1 (iUnion_spanningSets μ ▸ Set.mem_univ x)
  obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.1 (iUnion_spanningSets ν ▸ Set.mem_univ y)
  refine le_iSup_iff.2 fun b hb => ?_
  by_contra hlt
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt
    (lt_top_iff_ne_top.1 <| (lt_of_not_ge hlt).trans_le le_top)
  set n := max k (max n₁ n₂)
  have hbn := hb n
  have hmem : (x, y) ∈ spanningSets μ n ×ˢ spanningSets ν n :=
    ⟨monotone_spanningSets μ (le_trans (le_max_left _ _) (le_max_right _ _)) hn₁,
      monotone_spanningSets ν (le_trans (le_max_right _ _) (le_max_right _ _)) hn₂⟩
  rw [Set.indicator_of_mem hmem] at hbn
  rcases le_or_gt (F x y) (n : ℝ≥0∞) with hFn | hFn
  · exact hlt ((min_eq_left hFn ▸ hbn))
  · exact not_le_of_gt (hk.trans_le (Nat.cast_le.2 (le_max_left _ _)))
      (min_eq_right hFn.le ▸ hbn)

/-- **Minkowski's integral inequality** for `ℝ≥0∞`-valued functions: for `1 ≤ r` and `σ`-finite
measures `μ` and `ν`,
`(∫⁻ y, (∫⁻ x, F x y ∂μ) ^ r ∂ν) ^ (1 / r) ≤ ∫⁻ x, (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) ∂μ`. -/
theorem lintegral_rpow_lintegral_le_lintegral_lintegral_rpow {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SigmaFinite μ] [SigmaFinite ν] {r : ℝ} (hr : 1 ≤ r) {F : α → β → ℝ≥0∞}
    (hF : AEMeasurable (Function.uncurry F) (μ.prod ν)) :
    (∫⁻ y, (∫⁻ x, F x y ∂μ) ^ r ∂ν) ^ (1 / r) ≤
      ∫⁻ x, (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) ∂μ := by
  classical
  rcases hr.eq_or_lt with rfl | hr1
  · simp only [one_div, inv_one, ENNReal.rpow_one]
    exact ((lintegral_prod_symm _ hF).symm.trans (lintegral_prod _ hF)).le
  have hr0 : 0 < r := zero_lt_one.trans hr1
  let Fm : α → β → ℝ≥0∞ := fun x y => hF.mk (Function.uncurry F) (x, y)
  have hLHS : ∫⁻ y, (∫⁻ x, F x y ∂μ) ^ r ∂ν = ∫⁻ y, (∫⁻ x, Fm x y ∂μ) ^ r ∂ν := by
    have hsw : (fun p : β × α => Function.uncurry F p.swap) =ᵐ[ν.prod μ]
        fun p => hF.mk (Function.uncurry F) p.swap :=
      hF.ae_eq_mk.comp_tendsto
        (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.tendsto_ae
    refine lintegral_congr_ae <| (Measure.ae_ae_of_ae_prod hsw).mono fun y hy =>
      congrArg (· ^ r) (lintegral_congr_ae hy)
  have hRHS : ∫⁻ x, (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) ∂μ =
      ∫⁻ x, (∫⁻ y, Fm x y ^ r ∂ν) ^ (1 / r) ∂μ :=
    lintegral_congr_ae <| (Measure.ae_ae_of_ae_prod hF.ae_eq_mk).mono fun x hx =>
      congrArg (· ^ (1 / r)) (lintegral_congr_ae <| hx.mono fun y hy => congrArg (· ^ r) hy)
  rw [hLHS, hRHS]
  let Fn : ℕ → α → β → ℝ≥0∞ := fun n x y =>
    (spanningSets μ n ×ˢ spanningSets ν n).indicator (fun p => min (Fm p.1 p.2) (n : ℝ≥0∞)) (x, y)
  have hFn_m (n : ℕ) : Measurable (Function.uncurry (Fn n)) :=
    (hF.measurable_mk.min measurable_const).indicator
      ((measurableSet_spanningSets μ n).prod (measurableSet_spanningSets ν n))
  have hFn_mono : Monotone Fn := fun m n hmn x y => by
    by_cases h : (x, y) ∈ spanningSets μ m ×ˢ spanningSets ν m
    · simp only [Fn, Set.indicator_of_mem h, Set.indicator_of_mem
        (show (x, y) ∈ spanningSets μ n ×ˢ spanningSets ν n from
          ⟨monotone_spanningSets μ hmn h.1, monotone_spanningSets ν hmn h.2⟩)]
      exact min_le_min_left _ (Nat.cast_le.2 hmn)
    · simp [Fn, Set.indicator_of_notMem h]
  have hsup (y : β) : (∫⁻ x, Fm x y ∂μ) ^ r = ⨆ n, (∫⁻ x, Fn n x y ∂μ) ^ r := by
    have hm (n : ℕ) : Measurable (fun x => Fn n x y) :=
      (hFn_m n).comp (measurable_id.prodMk measurable_const)
    rw [show ∫⁻ x, Fm x y ∂μ = ⨆ n, ∫⁻ x, Fn n x y ∂μ by
      rw [← lintegral_iSup hm (fun _ _ h x => hFn_mono h x y)]
      exact lintegral_congr fun x => (spanning_trunc_sup μ ν Fm x y).symm]
    exact (ENNReal.orderIsoRpow r hr0).map_iSup _
  simp_rw [hsup]
  rw [lintegral_iSup (fun n => (hFn_m n).lintegral_prod_left.pow_const r)
    (fun _ _ h y => ENNReal.rpow_le_rpow (lintegral_mono (hFn_mono h · y)) hr0.le)]
  change (ENNReal.orderIsoRpow (1 / r) (one_div_pos.2 hr0)) _ ≤ _
  rw [map_iSup]
  refine iSup_le fun n => (lintegral_rpow_lintegral_le_bounded hr1 (hFn_m n)
    (measurableSet_spanningSets μ n) (measurableSet_spanningSets ν n)
    (measure_spanningSets_lt_top μ n) (measure_spanningSets_lt_top ν n)
    (ENNReal.natCast_lt_top n) fun x y => Set.indicator_le_indicator (min_le_right _ _)).trans ?_
  refine lintegral_mono fun x => ENNReal.rpow_le_rpow (lintegral_mono fun y =>
    ENNReal.rpow_le_rpow ((le_iSup (Fn · x y) n).trans_eq (spanning_trunc_sup μ ν Fm x y))
      hr0.le) (by positivity)

/-- Iterated `eLpNorm` commutation inequality for `0 < p ≤ q`:
`(∫⁻ y, eLpNorm (G · y) p μ ^ q ∂ν) ^ (1 / q) ≤ (∫⁻ x, eLpNorm (G x ·) q ν ^ p ∂μ) ^ (1 / p)`. -/
theorem lintegral_eLpNorm_rpow_le_eLpNorm_lintegral {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) {G : α → β → E}
    (hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod ν)) :
    (∫⁻ y, eLpNorm (fun x => G x y) (ENNReal.ofReal p) μ ^ q ∂ν) ^ (1 / q) ≤
      (∫⁻ x, eLpNorm (fun y => G x y) (ENNReal.ofReal q) ν ^ p ∂μ) ^ (1 / p) := by
  have hq0 : 0 < q := lt_of_lt_of_le hp0 hpq
  have hr : 1 ≤ q / p := (one_le_div hp0).2 hpq
  have hF : AEMeasurable (Function.uncurry fun x y => ‖G x y‖ₑ ^ p) (μ.prod ν) :=
    hG.eNorm.pow_const p
  have hmink := lintegral_rpow_lintegral_le_lintegral_lintegral_rpow (μ := μ) (ν := ν)
    (F := fun x y => ‖G x y‖ₑ ^ p) hr hF
  have hpow := ENNReal.rpow_le_rpow hmink (by positivity : 0 ≤ 1 / p)
  have hL : ((∫⁻ y, (∫⁻ x, ‖G x y‖ₑ ^ p ∂μ) ^ (q / p) ∂ν) ^ (1 / (q / p))) ^ (1 / p) =
      (∫⁻ y, eLpNorm (fun x => G x y) (ENNReal.ofReal p) μ ^ q ∂ν) ^ (1 / q) := by
    rw [← ENNReal.rpow_mul, show 1 / (q / p) * (1 / p) = 1 / q by field_simp]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hG.prodMk_right] with y hy
    dsimp only [Function.uncurry] at hy
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hy, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
      show 1 / p * q = q / p by ring]
  have hR : (∫⁻ x, (∫⁻ y, (‖G x y‖ₑ ^ p) ^ (q / p) ∂ν) ^ (1 / (q / p)) ∂μ) ^ (1 / p) =
      (∫⁻ x, eLpNorm (fun y => G x y) (ENNReal.ofReal q) ν ^ p ∂μ) ^ (1 / p) := by
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hG.prodMk_left] with x hx
    dsimp only [Function.uncurry] at hx
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top hx, ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul]
    simp_rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp0.ne']
    rw [show 1 / (q / p) = 1 / q * p by field_simp]
  rwa [hL, hR] at hpow

private theorem aestronglyMeasurable_kernelOp_snd {α₁ α₂ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} {ν₂ : Measure β₂} [SFinite μ₂]
    {K₂ : β₂ → α₂ → ℂ} {f : α₁ × α₂ → ℂ}
    (hK₂ : AEStronglyMeasurable (Function.uncurry K₂) (ν₂.prod μ₂))
    (hf : AEStronglyMeasurable f (μ₁.prod μ₂)) :
    AEStronglyMeasurable (Function.uncurry fun x₁ y₂ => kernelOp μ₂ K₂ (fun x₂ => f (x₁, x₂)) y₂)
      (μ₁.prod ν₂) := by
  have hq1 : QuasiMeasurePreserving (Prod.map (Prod.snd : α₁ × β₂ → β₂) (id : α₂ → α₂))
      ((μ₁.prod ν₂).prod μ₂) (ν₂.prod μ₂) :=
    Measure.quasiMeasurePreserving_snd.prodMap (QuasiMeasurePreserving.id μ₂)
  have hq2 : QuasiMeasurePreserving (Prod.map (Prod.fst : α₁ × β₂ → α₁) (id : α₂ → α₂))
      ((μ₁.prod ν₂).prod μ₂) (μ₁.prod μ₂) :=
    Measure.quasiMeasurePreserving_fst.prodMap (QuasiMeasurePreserving.id μ₂)
  have hm : AEStronglyMeasurable
      (fun p : (α₁ × β₂) × α₂ => K₂ p.1.2 p.2 * f (p.1.1, p.2)) ((μ₁.prod ν₂).prod μ₂) :=
    (hK₂.comp_quasiMeasurePreserving hq1).mul (hf.comp_quasiMeasurePreserving hq2)
  exact hm.integral_prod_right'

private theorem eLpNorm_prod_eq_lintegral_snd {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SigmaFinite ν] {r : ℝ} (hr0 : 0 < r) {g : α × β → ℂ}
    (hg : AEStronglyMeasurable g (μ.prod ν)) :
    eLpNorm g (ENNReal.ofReal r) (μ.prod ν) =
      (∫⁻ a, eLpNorm (fun b => g (a, b)) (ENNReal.ofReal r) ν ^ r ∂μ) ^ (1 / r) := by
  have hr : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hr0.le, lintegral_prod _ (hg.eNorm.pow_const r)]
  congr 1
  refine lintegral_congr_ae <| hg.prodMk_left.mono fun a ha => ?_
  dsimp only
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr ENNReal.ofReal_ne_top ha,
    ENNReal.toReal_ofReal hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]

private theorem lintegral_rpow_op_le {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {κ : Measure γ}
    {p q r : ℝ} (hr0 : 0 < r) (C : ℝ≥0∞) {K : β → α → ℂ}
    (hT : ∀ g : α → ℂ, Integrable g μ →
      eLpNorm (kernelOp μ K g) (ENNReal.ofReal q) ν ≤ C * eLpNorm g (ENNReal.ofReal p) μ)
    {L : γ → β → ℂ} {R : γ → α → ℂ}
    (hEq : ∀ᵐ c ∂κ, L c =ᵐ[ν] kernelOp μ K (R c)) (hInt : ∀ᵐ c ∂κ, Integrable (R c) μ)
    (hRm : AEMeasurable (fun c => eLpNorm (R c) (ENNReal.ofReal p) μ ^ r) κ) :
    (∫⁻ c, eLpNorm (L c) (ENNReal.ofReal q) ν ^ r ∂κ) ^ (1 / r) ≤
      C * (∫⁻ c, eLpNorm (R c) (ENNReal.ofReal p) μ ^ r ∂κ) ^ (1 / r) := by
  calc _ ≤ (∫⁻ c, C ^ r * eLpNorm (R c) (ENNReal.ofReal p) μ ^ r ∂κ) ^ (1 / r) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
        filter_upwards [hEq, hInt] with c hc hi
        rw [eLpNorm_congr_ae hc, ← ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
        exact ENNReal.rpow_le_rpow (hT _ hi) hr0.le
    _ = _ := by
        rw [lintegral_const_mul'' _ hRm, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

/-- **Product operator tensorization** ([Beckner1975], Lemma 2, p. 639): if integral kernel
operators with kernels `K₁` and `K₂` have `L^p → L^q` bounds `C₁` and `C₂` with `0 < p ≤ q`,
then their product kernel operator `(y₁, y₂) ↦ ∫ (x₁, x₂), K₁ y₁ x₁ * K₂ y₂ x₂ * f (x₁, x₂)`
maps `L^p(μ₁.prod μ₂)` to `L^q(ν₁.prod ν₂)` with norm at most `C₁ * C₂`. -/
theorem eLpNorm_kernelOp_prod_le {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite ν₁] [SigmaFinite ν₂]
    {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) {C₁ C₂ : ℝ≥0∞}
    {K₁ : β₁ → α₁ → ℂ} {K₂ : β₂ → α₂ → ℂ}
    (hK₁ : AEStronglyMeasurable (Function.uncurry K₁) (ν₁.prod μ₁))
    (hK₂ : AEStronglyMeasurable (Function.uncurry K₂) (ν₂.prod μ₂))
    (hT₁ : ∀ g₁ : α₁ → ℂ, Integrable g₁ μ₁ →
      eLpNorm (kernelOp μ₁ K₁ g₁) (ENNReal.ofReal q) ν₁ ≤ C₁ * eLpNorm g₁ (ENNReal.ofReal p) μ₁)
    (hT₂ : ∀ g₂ : α₂ → ℂ, Integrable g₂ μ₂ →
      eLpNorm (kernelOp μ₂ K₂ g₂) (ENNReal.ofReal q) ν₂ ≤ C₂ * eLpNorm g₂ (ENNReal.ofReal p) μ₂)
    {f : α₁ × α₂ → ℂ} (hf : AEStronglyMeasurable f (μ₁.prod μ₂))
    (hFubini : ∀ᵐ (y : β₁ × β₂) ∂(ν₁.prod ν₂),
      Integrable (fun x => (K₁ y.1 x.1 * K₂ y.2 x.2) * f x) (μ₁.prod μ₂))
    (hInt₁ : ∀ᵐ y₂ ∂ν₂,
      Integrable (fun x₁ => kernelOp μ₂ K₂ (fun x₂ => f (x₁, x₂)) y₂) μ₁)
    (hInt₂ : ∀ᵐ x₁ ∂μ₁, Integrable (fun x₂ => f (x₁, x₂)) μ₂) :
    eLpNorm (kernelOp (μ₁.prod μ₂) (fun y x => K₁ y.1 x.1 * K₂ y.2 x.2) f)
        (ENNReal.ofReal q) (ν₁.prod ν₂) ≤
      (C₁ * C₂) * eLpNorm f (ENNReal.ofReal p) (μ₁.prod μ₂) := by
  have hq0 : 0 < q := hp0.trans_le hpq
  let Tprod := kernelOp (μ₁.prod μ₂) (fun (y : β₁ × β₂) (x : α₁ × α₂) => K₁ y.1 x.1 * K₂ y.2 x.2) f
  let H : α₁ → β₂ → ℂ := fun x₁ y₂ => kernelOp μ₂ K₂ (fun x₂ => f (x₁, x₂)) y₂
  have hT_m : AEStronglyMeasurable Tprod (ν₁.prod ν₂) :=
    (((hK₁.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst.prodMap
        Measure.quasiMeasurePreserving_fst)).mul
      (hK₂.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd.prodMap
        Measure.quasiMeasurePreserving_snd))).mul
      (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).integral_prod_right'
  have hH_m := aestronglyMeasurable_kernelOp_snd hK₂ hf
  have hsw_mp := Measure.measurePreserving_swap (μ := ν₂) (ν := ν₁)
  have hFub_ae : ∀ᵐ y₂ ∂ν₂, (fun y₁ => Tprod (y₁, y₂)) =ᵐ[ν₁] kernelOp μ₁ K₁ (fun x₁ => H x₁ y₂) :=
    (Measure.ae_ae_of_ae_prod (hsw_mp.quasiMeasurePreserving.tendsto_ae hFubini)).mono fun y₂ h =>
      h.mono fun y₁ hy => by
        dsimp only [Tprod, H, kernelOp]
        rw [integral_prod _ (by simpa using hy)]
        congr 1
        ext x₁
        rw [← integral_const_mul]
        congr 1
        ext x₂
        ring
  have hHp_m : AEMeasurable (fun y₂ => eLpNorm (fun x₁ => H x₁ y₂) (ENNReal.ofReal p) μ₁ ^ q) ν₂ :=
    ((hH_m.eNorm.pow_const p).lintegral_prod_left.pow_const (q / p)).congr <|
      hH_m.prodMk_right.mono fun y₂ hy => by
        dsimp only [Function.uncurry] at hy ⊢
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
          ENNReal.ofReal_ne_top hy, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
          show 1 / p * q = q / p by ring]
  have hfp_m : AEMeasurable (fun x₁ => eLpNorm (fun x₂ => f (x₁, x₂)) (ENNReal.ofReal p) μ₂ ^ p)
      μ₁ := ((hf.eNorm.pow_const p).lintegral_prod_right).congr <|
    hf.prodMk_left.mono fun x₁ hx => by
      dsimp only
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
        ENNReal.ofReal_ne_top hx, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  calc eLpNorm Tprod (ENNReal.ofReal q) (ν₁.prod ν₂)
      = eLpNorm (Tprod ∘ Prod.swap) (ENNReal.ofReal q) (ν₂.prod ν₁) :=
        (eLpNorm_comp_measurePreserving hT_m hsw_mp).symm
    _ = (∫⁻ y₂, eLpNorm (fun y₁ => Tprod (y₁, y₂)) (ENNReal.ofReal q) ν₁ ^ q ∂ν₂) ^ (1 / q) :=
        eLpNorm_prod_eq_lintegral_snd hq0 (hT_m.comp_measurePreserving hsw_mp)
    _ ≤ C₁ * (∫⁻ y₂, eLpNorm (fun x₁ => H x₁ y₂) (ENNReal.ofReal p) μ₁ ^ q ∂ν₂) ^ (1 / q) :=
        lintegral_rpow_op_le hq0 C₁ hT₁ hFub_ae hInt₁ hHp_m
    _ ≤ C₁ * (∫⁻ x₁, eLpNorm (fun y₂ => H x₁ y₂) (ENNReal.ofReal q) ν₂ ^ p ∂μ₁) ^ (1 / p) := by
        gcongr
        exact lintegral_eLpNorm_rpow_le_eLpNorm_lintegral hp0 hpq hH_m
    _ ≤ C₁ * (C₂ * (∫⁻ x₁, eLpNorm (fun x₂ => f (x₁, x₂)) (ENNReal.ofReal p) μ₂ ^ p ∂μ₁) ^
          (1 / p)) := by
        gcongr
        exact lintegral_rpow_op_le hp0 C₂ hT₂ (.of_forall fun _ => .rfl) hInt₂ hfp_m
    _ = (C₁ * C₂) * eLpNorm f (ENNReal.ofReal p) (μ₁.prod μ₂) := by
        rw [← eLpNorm_prod_eq_lintegral_snd hp0 hf, mul_assoc]

end Tensorization

end Cslib.ForMathlib.Analysis.Fourier
