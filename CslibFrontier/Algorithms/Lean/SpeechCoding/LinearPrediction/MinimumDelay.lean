/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.Levinson
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.NoncommRing

/-!
# Minimum delay prediction filters

A filter has minimum delay if all its zeros are inside the unit circle, so that its inverse is
stable. As a polynomial in the unit delay `w = z⁻¹` it then has no zero in the closed unit disc.

## Main results

* `Cslib.LinearPrediction.forall_aeval_ne_zero_iff`: the stability test. A filter has minimum delay
  exactly if it has reflection coefficients of magnitude less than one.
* `Cslib.LinearPrediction.HasAutocorrelation.aeval_levinson_ne_zero`: the best predictor has minimum
  delay if its error is not zero.
* `Cslib.LinearPrediction.stepUpOnce_stepDown`: a step up inverts a step down.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §4.7
-/

public section

open Polynomial

namespace Cslib.LinearPrediction

private theorem eval_reflect_succ (A : ℝ[X]) {m : ℕ} (hA : A.natDegree ≤ m) (w : ℂ) :
    aeval w (A.reflect (m + 1)) = w * aeval w (A.reflect m) := by
  have : A.reflect (m + 1) = X * A.reflect m := by
    have := reflect_mul (1 : ℝ[X]) A (F := 1) (G := m) (by simp) hA
    rw [one_mul, add_comm] at this
    rw [this, reflect_one, pow_one]
  rw [this, map_mul, aeval_X]

/-- **Minimum delay**: a filter whose reflection coefficients have magnitude less than one has no
zero with `‖w‖ ≤ 1`, where `w = z⁻¹` is the unit delay. All its zeros `z` are inside the unit
circle. -/
theorem aeval_stepUp_ne_zero {κ : ℕ → ℝ} {m : ℕ} (hκ : ∀ i < m, |κ i| < 1) {w : ℂ}
    (hw : ‖w‖ ≤ 1) :
    aeval w (stepUp κ m) ≠ 0 ∧ ‖aeval w ((stepUp κ m).reflect m)‖ ≤ ‖aeval w (stepUp κ m)‖ := by
  induction m with
  | zero => simp [stepUp]
  | succ m ih =>
    obtain ⟨h0, hle⟩ := ih fun i hi => hκ i (hi.trans m.lt_succ_self)
    have hk := hκ m m.lt_succ_self
    set a := aeval w (stepUp κ m) with ha
    set b := aeval w ((stepUp κ m).reflect (m + 1)) with hb
    have hba : ‖b‖ ≤ ‖a‖ := by
      rw [hb, eval_reflect_succ _ (natDegree_stepUp_le κ m), norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans hle
    have h₁ : aeval w (stepUp κ (m + 1)) = a + κ m * b := by simp [stepUp, stepUpOnce, ha, hb]
    have h₂ : aeval w ((stepUp κ (m + 1)).reflect (m + 1)) = b + κ m * a := by
      simp [reflect_stepUp_succ, ha, hb]
    have hpos : 0 < ‖a‖ := norm_pos_iff.2 h0
    rw [h₁, h₂]
    constructor
    · intro h
      have : ‖a‖ = |κ m| * ‖b‖ := by
        rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg (κ m), norm_nonneg b]
    · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq]
      have hsq : Complex.normSq b ≤ Complex.normSq a := by
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]; gcongr
      have hk2 : κ m ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hk.le
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul] at hsq ⊢
      nlinarith [mul_nonneg (sub_nonneg.2 hk2) (sub_nonneg.2 hsq)]

private theorem exists_one_lt_forall_lt (s : Finset ℂ) (h : ∀ ρ ∈ s, 1 < ‖ρ‖) :
    ∃ t : ℝ, 1 < t ∧ ∀ ρ ∈ s, t < ‖ρ‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨2, by norm_num, by simp⟩
  | insert ρ s _ ih =>
    obtain ⟨t, ht, hs⟩ := ih fun σ hσ => h σ (Finset.mem_insert_of_mem hσ)
    obtain ⟨u, hu, hu'⟩ := exists_between (lt_min ht (h ρ (Finset.mem_insert_self _ _)))
    refine ⟨u, hu, fun σ hσ => ?_⟩
    rcases Finset.mem_insert.1 hσ with rfl | hσ
    · exact hu'.trans_le (min_le_right _ _)
    · exact (hu'.trans_le (min_le_left _ _)).trans (hs σ hσ)

/-- For a real filter without zeros in the closed unit disc, the reversed filter is not larger
there. The two have the same magnitude on the unit circle. -/
theorem norm_aeval_reflect_le {A : ℝ[X]} {m : ℕ} (hA : A.natDegree ≤ m)
    (h : ∀ w : ℂ, ‖w‖ ≤ 1 → aeval w A ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖aeval w (A.reflect m)‖ ≤ ‖aeval w A‖ := by
  let f : ℂ → ℂ := fun w => aeval w (A.reflect m) / aeval w A
  have hc (z : ℂ) (hz : z ∈ closure (Metric.ball (0 : ℂ) 1)) : aeval z A ≠ 0 :=
    h z (by simpa using Metric.closure_ball_subset_closedBall hz)
  have hf : DiffContOnCl ℂ f (Metric.ball 0 1) :=
    DifferentiableOn.diffContOnCl fun z hz =>
      ((Polynomial.differentiable_aeval (A.reflect m) z).div (Polynomial.differentiable_aeval A z)
        (hc z hz)).differentiableWithinAt
  have hb (z : ℂ) (hz : z ∈ frontier (Metric.ball (0 : ℂ) 1)) : ‖f z‖ ≤ 1 := by
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
    have hinv : z⁻¹ = starRingEnd ℂ z := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
    have he : aeval z (A.reflect m) = z ^ m * starRingEnd ℂ (aeval z A) := by
      let := invertibleOfNonzero (inv_ne_zero hz0)
      have h₁ := eval₂_reflect_mul_pow (algebraMap ℝ ℂ) z⁻¹ m A hA
      rw [invOf_eq_inv, inv_inv, ← aeval_def, ← aeval_def, inv_pow] at h₁
      rw [← aeval_conj, ← hinv, ← h₁, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero m hz0), mul_one]
    rw [norm_div, he, norm_mul, norm_pow, hz, one_pow, one_mul, RCLike.norm_conj]
    exact div_self_le_one _
  have hw' : w ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]; simpa using hw
  have := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hf hb hw'
  rwa [norm_div, div_le_one (norm_pos_iff.2 (h w hw))] at this

/-- For a filter without zeros in the closed unit disc the last coefficient has a smaller magnitude
than the first one. -/
theorem abs_coeff_lt_abs_coeff_zero {A : ℝ[X]} {m : ℕ} (hm : m ≠ 0) (hA : A.natDegree ≤ m)
    (h : ∀ w : ℂ, ‖w‖ ≤ 1 → aeval w A ≠ 0) : |A.coeff m| < |A.coeff 0| := by
  have hz (P : ℝ[X]) : aeval (0 : ℂ) P = P.coeff 0 := by
    rw [aeval_def, eval₂_at_zero]; rfl
  have h1 : A.coeff 0 ≠ 0 := fun h1 => h 0 (by simp) (by rw [hz, h1, Complex.ofReal_zero])
  have hA0 : A.map (algebraMap ℝ ℂ) ≠ 0 := by
    intro h0
    have := congrArg (fun P : ℂ[X] => P.coeff 0) h0
    simp [h1] at this
  obtain ⟨t, ht, hr⟩ := exists_one_lt_forall_lt (A.map (algebraMap ℝ ℂ)).roots.toFinset
    fun ρ hρ => by
      by_contra hle
      rw [Multiset.mem_toFinset, mem_roots hA0, IsRoot, eval_map_algebraMap] at hρ
      exact h ρ (not_lt.1 hle) hρ
  have ht0 : 0 < t := one_pos.trans ht
  let B := A.comp (C t * X)
  have hB (w : ℂ) : aeval w B = aeval (t * w) A := by simp [B, aeval_comp]
  have hBc (k : ℕ) : B.coeff k = A.coeff k * t ^ k := comp_C_mul_X_coeff
  have hBd : B.natDegree ≤ m := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
    rw [hBc, coeff_eq_zero_of_natDegree_lt (hA.trans_lt hk), zero_mul]
  have hBz (w : ℂ) (hw : ‖w‖ ≤ 1) : aeval w B ≠ 0 := by
    rw [hB]
    intro h0
    have h₁ := hr (t * w) (by
      rw [Multiset.mem_toFinset, mem_roots hA0, IsRoot, eval_map_algebraMap]; exact h0)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le] at h₁
    nlinarith
  have h₂ := norm_aeval_reflect_le hBd hBz (w := 0) (by simp)
  rw [hz, hz, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero, hBc, hBc, pow_zero,
    mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (pow_pos ht0 m)] at h₂
  have h₄ : 1 < t ^ m := one_lt_pow₀ ht hm
  nlinarith [abs_nonneg (A.coeff m), abs_pos.2 h1]

theorem stepUp_congr {K : Type*} [Semiring K] {κ κ' : ℕ → K} {m : ℕ} (h : ∀ i < m, κ i = κ' i) :
    stepUp κ m = stepUp κ' m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [stepUp, stepUp, ih fun i hi => h i (hi.trans m.lt_succ_self),
      h m m.lt_succ_self]

/-- **A step up inverts a step down**, if the square of the last coefficient is not one. -/
theorem stepUpOnce_stepDown {K : Type*} [DivisionRing K] {A : K[X]} {m : ℕ}
    (h : A.coeff (m + 1) ^ 2 ≠ 1) :
    stepUpOnce m (A.coeff (m + 1)) (stepDown m A) = A := by
  have h' : 1 - A.coeff (m + 1) ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have hc : Commute (A.coeff (m + 1)) (1 - A.coeff (m + 1) ^ 2)⁻¹ :=
    ((Commute.one_right _).sub_right ((Commute.refl _).pow_right 2)).inv_right₀
  rw [stepUpOnce, stepDown, reflect_C_mul, reflect_sub, reflect_C_mul, reflect_reflect,
    ← mul_assoc, ← C_mul, hc.eq, C_mul, mul_assoc, ← mul_add]
  have h₂ : A - C (A.coeff (m + 1)) * A.reflect (m + 1) +
      C (A.coeff (m + 1)) * (A.reflect (m + 1) - C (A.coeff (m + 1)) * A) =
        C (1 - A.coeff (m + 1) ^ 2) * A := by
    rw [map_sub, map_one, map_pow]; noncomm_ring
  rw [h₂, ← mul_assoc, ← C_mul, inv_mul_cancel₀ h', map_one, one_mul]

/-- **The stability test**: a filter has no zero in the closed unit disc exactly if it has
reflection coefficients of magnitude less than one. -/
theorem forall_aeval_ne_zero_iff {A : ℝ[X]} {m : ℕ} (hA : A.natDegree ≤ m) (h1 : A.coeff 0 = 1) :
    (∀ w : ℂ, ‖w‖ ≤ 1 → aeval w A ≠ 0) ↔ ∃ κ : ℕ → ℝ, (∀ i < m, |κ i| < 1) ∧ A = stepUp κ m := by
  refine ⟨fun h => ?_, fun ⟨κ, hκ, he⟩ w hw => he ▸ (aeval_stepUp_ne_zero hκ hw).1⟩
  induction m generalizing A with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    rw [eq_C_of_natDegree_le_zero hA, h1, map_one]; rfl
  | succ m ih =>
    set c := A.coeff (m + 1) with hc
    have hc1 : |c| < 1 := by
      simpa [h1] using abs_coeff_lt_abs_coeff_zero m.succ_ne_zero hA h
    have hc2 : 1 - c ^ 2 ≠ 0 := (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hc1)).ne'
    set R := A.reflect (m + 1) with hR
    have hRk (k : ℕ) (hk : k ≤ m + 1) : R.coeff k = A.coeff (m + 1 - k) := by
      rw [hR, coeff_reflect, revAt_le hk]
    have hS : stepDown m A = C (1 - c ^ 2)⁻¹ * (A - C c * R) := rfl
    have hd : (stepDown m A).natDegree ≤ m := by
      refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
      rw [hS, coeff_C_mul, coeff_sub, coeff_C_mul]
      rcases (Nat.succ_le_of_lt hk).eq_or_lt with rfl | hk'
      · rw [hRk _ le_rfl, Nat.sub_self, h1, mul_one, ← hc, sub_self, mul_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (hA.trans_lt hk'), coeff_eq_zero_of_natDegree_lt
          ((natDegree_reflect_le.trans (max_le le_rfl hA)).trans_lt hk'), mul_zero, sub_zero,
          mul_zero]
    have h0 : (stepDown m A).coeff 0 = 1 := by
      rw [hS, coeff_C_mul, coeff_sub, coeff_C_mul, hRk 0 (Nat.zero_le _), Nat.sub_zero, h1, ← hc,
        ← sq, inv_mul_cancel₀ hc2]
    obtain ⟨κ, hκ, he⟩ := ih hd h0 fun w hw h' => by
      have h₁ : aeval w A = c * aeval w R := by
        have : aeval w (stepDown m A) = ((1 - c ^ 2 : ℝ) : ℂ)⁻¹ * (aeval w A - c * aeval w R) := by
          simp [hS]
        rw [this, mul_eq_zero, inv_eq_zero, Complex.ofReal_eq_zero] at h'
        exact sub_eq_zero.1 (h'.resolve_left hc2)
      have h₂ := norm_aeval_reflect_le hA h hw
      have h₃ := norm_pos_iff.2 (h w hw)
      have h₄ : ‖aeval w A‖ = |c| * ‖aeval w R‖ := by
        rw [h₁, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg c, norm_nonneg (aeval w R)]
    refine ⟨Function.update κ m c, fun i hi => ?_, ?_⟩
    · rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hi
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hi.ne]; exact hκ i hi
    · rw [stepUp, Function.update_self, stepUp_congr (κ' := κ) fun i hi =>
        Function.update_of_ne hi.ne _ _, ← he]
      exact (stepUpOnce_stepDown (sub_ne_zero.1 hc2).symm).symm

section Stationary
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ℤ → E} {r : ℤ → ℝ}

/-- **The minimum delay property** of the best predictors, as long as the prediction is not
perfect. -/
theorem HasAutocorrelation.aeval_levinson_ne_zero (h : HasAutocorrelation x r) {m : ℕ}
    (hD : (levinson r m).error ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    aeval w (levinson r m).poly ≠ 0 := by
  rw [poly_levinson_eq_stepUp]
  refine (aeval_stepUp_ne_zero (fun i hi => h.abs_reflection_lt_one ?_) hw).1
  induction m with
  | zero => exact absurd hi i.not_lt_zero
  | succ m ih =>
    rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hi
    · exact hD
    · exact ih (left_ne_zero_of_mul (by rwa [error_levinson_succ] at hD)) hi

end Stationary

end Cslib.LinearPrediction
