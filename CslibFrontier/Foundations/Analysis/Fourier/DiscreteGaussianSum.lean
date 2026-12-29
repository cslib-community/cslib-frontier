/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Fourier, Trigonometric, and Gaussian-Tail Summation Bounds

General elementary analysis bounds for discrete Fourier inversion on `ℤ / kℤ` and `L²`
characteristic-function contraction:

* `Cslib.Fourier.norm_add_exp_neg_I_le`: modulus contraction of a bounded-bias two-point complex
  mixture `q₀ + q₁ · exp (-i θ)`.
* `Cslib.Fourier.two_point_char_step`: two-point `L²` contraction for bounded-bias mixtures with
  phase shift `exp (i θ)`.
* `Cslib.Fourier.sum_exp_mod_eq`: discrete Fourier orthogonality / indicator sum over `Fin k`.
* `Cslib.Fourier.one_sub_cos_two_pi_div_ge`: Jordan-type lower bound
  `8 * (min r (k - r) / k) ^ 2 ≤ 1 - cos (2 π r / k)`.
* `Cslib.Fourier.sum_erase_zero_le_two_mul_Icc`, `Cslib.Fourier.sum_inv_sub_inv_Icc_le`, and
  `Cslib.Fourier.sum_exp_neg_sq_le`: discrete Gaussian tail sum bound
  `(1 / k) * ∑_{r ≠ 0} exp (-c * (min r (k - r) / k) ^ 2) ≤ 4 / √c + 2 / k`.
-/

public section

namespace Cslib.Fourier

/-- Modulus contraction of a convex combination `q₀ + q₁ · exp (-i θ)` whose weights lie in
`[a, 1 - a]`: `‖q₀ + q₁ · exp (-i θ)‖ ≤ 1 - a (1 - a) (1 - cos θ)`. -/
theorem norm_add_exp_neg_I_le {q₀ q₁ a θ : ℝ} (hq : q₀ + q₁ = 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hq0 : a ≤ q₀) (hq1 : q₀ ≤ 1 - a) :
    ‖(q₀ : ℂ) + (q₁ : ℂ) * Complex.exp (-(Complex.I * θ))‖ ≤
      1 - a * (1 - a) * (1 - Real.cos θ) := by
  set d := a * (1 - a) * (1 - Real.cos θ)
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hd0 : 0 ≤ d := mul_nonneg (mul_nonneg ha0 (by linarith)) (by linarith)
  have hd_le : d ≤ 1 / 2 := by
    have ha_prod : a * (1 - a) ≤ 1 / 4 := by nlinarith
    have h1c : 1 - Real.cos θ ≤ 2 := by linarith
    nlinarith
  have hnorm_sq : ‖(q₀ : ℂ) + (q₁ : ℂ) * Complex.exp (-(Complex.I * θ))‖ ^ 2 =
      1 - 2 * q₀ * q₁ * (1 - Real.cos θ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hexp : Complex.exp (-(Complex.I * (θ : ℂ))) =
        Complex.cos θ - Complex.sin θ * Complex.I := by
      rw [show -(Complex.I * (θ : ℂ)) = (-(θ : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, neg_mul, sub_eq_add_neg]
    rw [hexp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.sub_re,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero, sub_zero,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.sub_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.I_im, mul_one, zero_sub, zero_add]
    have hcs := Real.cos_sq_add_sin_sq θ
    have h1 : q₀ ^ 2 + q₁ ^ 2 + 2 * q₀ * q₁ = 1 := by nlinarith [hq]
    nlinarith
  have hq_prod : a * (1 - a) ≤ q₀ * q₁ := by
    have hq1_eq : q₁ = 1 - q₀ := by linarith
    rw [hq1_eq]
    nlinarith
  have hsq_le :
      ‖(q₀ : ℂ) + (q₁ : ℂ) * Complex.exp (-(Complex.I * θ))‖ ^ 2 ≤ (1 - d) ^ 2 := by
    rw [hnorm_sq]
    have h2 : 2 * d ≤ 2 * q₀ * q₁ * (1 - Real.cos θ) := by
      dsimp only [d]
      nlinarith
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp hsq_le

/-- Two-point `L²` Fourier contraction step for independent bounded-bias convex combinations with
weights in `[a, 1 - a]` and phase shift `exp (i θ)`. -/
theorem two_point_char_step {p₀ p₁ q₀ q₁ a θ : ℝ} (hp : p₀ + p₁ = 1)
    (hq : q₀ + q₁ = 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hp0 : a ≤ p₀)
    (hp1 : p₀ ≤ 1 - a) (hq0 : a ≤ q₀) (hq1 : q₀ ≤ 1 - a) (z₀ z₁ : ℂ) :
    q₀ * ‖(p₀ : ℂ) * z₀ + (p₁ : ℂ) * z₁‖ ^ 2 +
        q₁ * ‖(p₀ : ℂ) * z₀ +
          (p₁ : ℂ) * Complex.exp (Complex.I * θ) * z₁‖ ^ 2 ≤
      (1 - a ^ 2 * (1 - a) * (1 - Real.cos θ)) *
        (p₀ * ‖z₀‖ ^ 2 + p₁ * ‖z₁‖ ^ 2) := by
  have hp0_nn : 0 ≤ p₀ := le_trans ha0 hp0
  have hp1_ge : a ≤ p₁ := by linarith
  have hp1_nn : 0 ≤ p₁ := le_trans ha0 hp1_ge
  have hnorm (w : ℂ) (hw : ‖w‖ = 1) :
      ‖(p₀ : ℂ) * z₀ + (p₁ : ℂ) * w * z₁‖ ^ 2 =
        p₀ ^ 2 * ‖z₀‖ ^ 2 + p₁ ^ 2 * ‖z₁‖ ^ 2 +
          2 * p₀ * p₁ * (starRingEnd ℂ w * (z₀ * starRingEnd ℂ z₁)).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hp0_nn, Real.norm_of_nonneg hp1_nn, hw, mul_one,
      mul_pow, mul_pow]
    simp only [map_mul, Complex.conj_ofReal]
    have heq : (p₀ : ℂ) * z₀ * ((p₁ : ℂ) * starRingEnd ℂ w * starRingEnd ℂ z₁) =
        ((p₀ * p₁ : ℝ) : ℂ) * (starRingEnd ℂ w * (z₀ * starRingEnd ℂ z₁)) := by
      push_cast
      ring
    rw [heq, Complex.re_ofReal_mul]
    ring
  have h1 := hnorm 1 norm_one
  simp only [mul_one, map_one, one_mul] at h1
  have h2 := hnorm (Complex.exp (Complex.I * θ)) (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  rw [← Complex.exp_conj,
    show (starRingEnd ℂ) (Complex.I * (θ : ℂ)) = -(Complex.I * (θ : ℂ)) by
      simp [mul_comm]] at h2
  have havg : q₀ * ‖(p₀ : ℂ) * z₀ + (p₁ : ℂ) * z₁‖ ^ 2 +
      q₁ * ‖(p₀ : ℂ) * z₀ + (p₁ : ℂ) * Complex.exp (Complex.I * θ) * z₁‖ ^ 2 =
      p₀ ^ 2 * ‖z₀‖ ^ 2 + p₁ ^ 2 * ‖z₁‖ ^ 2 +
        2 * p₀ * p₁ * (((q₀ : ℂ) + (q₁ : ℂ) * Complex.exp (-(Complex.I * θ))) *
          (z₀ * starRingEnd ℂ z₁)).re := by
    rw [h1, h2, add_mul, Complex.add_re, Complex.re_ofReal_mul, mul_assoc (q₁ : ℂ),
      Complex.re_ofReal_mul]
    linear_combination (p₀ ^ 2 * ‖z₀‖ ^ 2 + p₁ ^ 2 * ‖z₁‖ ^ 2) * hq
  set d := a * (1 - a) * (1 - Real.cos θ)
  have hd0 : 0 ≤ d :=
    mul_nonneg (mul_nonneg ha0 (by linarith)) (sub_nonneg.mpr (Real.cos_le_one θ))
  have hd_le : d ≤ 1 / 2 := by
    have ha_prod : a * (1 - a) ≤ 1 / 4 := by nlinarith
    have h1c : 1 - Real.cos θ ≤ 2 := by linarith [Real.neg_one_le_cos θ]
    nlinarith [Real.cos_le_one θ]
  have hcross : (((q₀ : ℂ) + (q₁ : ℂ) * Complex.exp (-(Complex.I * θ))) *
      (z₀ * starRingEnd ℂ z₁)).re ≤ (1 - d) * ((‖z₀‖ ^ 2 + ‖z₁‖ ^ 2) / 2) :=
    ((Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_mul, Complex.norm_conj])).trans
      (mul_le_mul (norm_add_exp_neg_I_le (θ := θ) hq ha0 ha1 hq0 hq1)
        (by nlinarith [sq_nonneg (‖z₀‖ - ‖z₁‖)]) (by positivity) (by linarith))
  rw [havg]
  calc p₀ ^ 2 * ‖z₀‖ ^ 2 + p₁ ^ 2 * ‖z₁‖ ^ 2 +
          2 * p₀ * p₁ * (((q₀ : ℂ) + (q₁ : ℂ) * Complex.exp (-(Complex.I * θ))) *
            (z₀ * starRingEnd ℂ z₁)).re
      ≤ p₀ ^ 2 * ‖z₀‖ ^ 2 + p₁ ^ 2 * ‖z₁‖ ^ 2 +
          2 * p₀ * p₁ * ((1 - d) * ((‖z₀‖ ^ 2 + ‖z₁‖ ^ 2) / 2)) := by gcongr
    _ = p₀ * (1 - p₁ * d) * ‖z₀‖ ^ 2 + p₁ * (1 - p₀ * d) * ‖z₁‖ ^ 2 := by
        linear_combination (p₀ * ‖z₀‖ ^ 2 + p₁ * ‖z₁‖ ^ 2) * hp
    _ ≤ (1 - a * d) * (p₀ * ‖z₀‖ ^ 2 + p₁ * ‖z₁‖ ^ 2) := by
        have h1' : 1 - p₁ * d ≤ 1 - a * d := by nlinarith
        have h2' : 1 - p₀ * d ≤ 1 - a * d := by nlinarith
        nlinarith [mul_nonneg hp0_nn (sq_nonneg ‖z₀‖),
          mul_nonneg hp1_nn (sq_nonneg ‖z₁‖)]
    _ = (1 - a ^ 2 * (1 - a) * (1 - Real.cos θ)) *
          (p₀ * ‖z₀‖ ^ 2 + p₁ * ‖z₁‖ ^ 2) := by
        dsimp only [d]
        ring

/-- Discrete Fourier orthogonality sum over `Fin k`:
`∑_{r : Fin k} exp (2 π i r (n - s) / k) = if n % k = s % k then k else 0`. -/
theorem sum_exp_mod_eq {k : ℕ} (hk : 0 < k) (n s : ℕ) :
    (∑ r : Fin k,
        Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * ((n : ℂ) - s) / k)) =
      if n % k = s % k then (k : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) - s) / k)
  have hpow (r : Fin k) :
      Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * ((n : ℂ) - s) / k) = ζ ^ r.val := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  simp_rw [hpow, Fin.sum_univ_eq_sum_range (fun r => ζ ^ r)]
  have hζk : ζ ^ k = 1 := by
    rw [← Complex.exp_natCast_mul]
    have hmul : (k : ℂ) * (2 * Real.pi * Complex.I * ((n : ℂ) - s) / k) =
        (((n : ℤ) - (s : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      push_cast
      field_simp [hkC]
    rw [hmul]
    exact Complex.exp_int_mul_two_pi_mul_I ((n : ℤ) - (s : ℤ))
  by_cases hmod : n % k = s % k
  · rw [ite_eq_left hmod]
    have hdvd : (k : ℤ) ∣ (n : ℤ) - (s : ℤ) := by
      rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
      exact_mod_cast hmod
    obtain ⟨q, hq⟩ := hdvd
    have hζ1 : ζ = 1 := by
      have harg : 2 * Real.pi * Complex.I * ((n : ℂ) - s) / k =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        have hqC : (n : ℂ) - (s : ℂ) = (k : ℂ) * (q : ℂ) := by exact_mod_cast hq
        rw [hqC]
        field_simp [hkC]
      rw [show ζ = Complex.exp ((q : ℂ) * (2 * Real.pi * Complex.I)) from by
        simp only [ζ, harg]]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hζ1]
  · rw [ite_eq_right hmod]
    have hζne1 : ζ ≠ 1 := by
      intro h1
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
      have hq' : ((n : ℤ) - (s : ℤ) : ℂ) = ((q * (k : ℤ) : ℤ) : ℂ) := by
        have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        have hmul := congrArg (· * (k : ℂ)) hq
        rw [div_mul_cancel₀ _ hkC] at hmul
        have hcancel : (n : ℂ) - (s : ℂ) = (q : ℂ) * (k : ℂ) :=
          mul_left_cancel₀ h2pi (by linear_combination hmul)
        push_cast
        exact hcancel
      have hqZ : (n : ℤ) - (s : ℤ) = q * (k : ℤ) := by exact_mod_cast hq'
      have hmod' : (n : ℤ) % (k : ℤ) = (s : ℤ) % (k : ℤ) := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
        exact ⟨q, by linarith⟩
      exact hmod (by exact_mod_cast hmod')
    rw [geom_sum_eq hζne1, hζk, sub_self, zero_div]

/-- Jordan-type cosine lower bound on `ℤ / kℤ`: for `0 < k` and `r < k`,
`8 * (min r (k - r) / k) ^ 2 ≤ 1 - cos (2 π r / k)`. -/
theorem one_sub_cos_two_pi_div_ge {k r : ℕ} (hk : 0 < k) (hr2 : r < k) :
    8 * (((min r (k - r) : ℕ) : ℝ) / k) ^ 2 ≤ 1 - Real.cos (2 * Real.pi * r / k) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcos_eq : 1 - Real.cos (2 * Real.pi * r / k) =
      2 * Real.sin (Real.pi * r / k) ^ 2 := by
    have h := Real.cos_two_mul' (Real.pi * r / k)
    have hsq := Real.sin_sq_add_cos_sq (Real.pi * r / k)
    rw [show 2 * Real.pi * r / k = 2 * (Real.pi * r / k) by ring, h]
    linarith
  rw [hcos_eq]
  set u : ℕ := min r (k - r)
  have hu_le : (u : ℝ) ≤ (k : ℝ) / 2 := by
    have : 2 * u ≤ k := by omega
    cast_linarith
  have hsin_eq : Real.sin (Real.pi * r / k) = Real.sin (Real.pi * u / k) := by
    by_cases hle : r ≤ k - r
    · simp only [u, Nat.min_eq_left hle]
    · simp only [u, Nat.min_eq_right (le_of_not_ge hle), Nat.cast_sub hr2.le]
      rw [show Real.pi * ((k : ℝ) - r) / k = Real.pi - Real.pi * r / k by field_simp [hk'.ne'],
        Real.sin_pi_sub]
  rw [hsin_eq]
  have harg_nn : 0 ≤ Real.pi * u / k := by positivity
  have harg_le : Real.pi * u / k ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hk' two_pos]
    nlinarith [Real.pi_pos]
  have hjord := Real.mul_le_sin harg_nn harg_le
  have hsimp : 2 / Real.pi * (Real.pi * u / k) = 2 * ((u : ℝ) / k) := by
    field_simp [Real.pi_ne_zero, hk'.ne']
  rw [hsimp] at hjord
  have hsq_le := pow_le_pow_left₀ (by positivity) hjord 2
  nlinarith

/-- Fold a symmetric nonzero frequency sum over `(Fin k) \ {0}` onto
`2 * ∑_{u ∈ Icc 1 (k / 2)}`. -/
theorem sum_erase_zero_le_two_mul_Icc (c : ℝ) (k : ℕ) [NeZero k] :
    ∑ r ∈ (Finset.univ : Finset (Fin k)).erase 0,
        Real.exp (-c * (((min r.val (k - r.val) : ℕ) : ℝ) / k) ^ 2) ≤
      2 * ∑ u ∈ Finset.Icc 1 (k / 2), Real.exp (-c * ((u : ℝ) / k) ^ 2) := by
  let S₁ : Finset (Fin k) :=
    ((Finset.univ : Finset (Fin k)).erase 0).filter fun r => r.val ≤ k - r.val
  let S₂ : Finset (Fin k) :=
    ((Finset.univ : Finset (Fin k)).erase 0).filter fun r => ¬ r.val ≤ k - r.val
  have hsplit : ∑ r ∈ (Finset.univ : Finset (Fin k)).erase 0,
      Real.exp (-c * (((min r.val (k - r.val) : ℕ) : ℝ) / k) ^ 2) =
      (∑ r ∈ S₁, Real.exp (-c * ((r.val : ℝ) / k) ^ 2)) +
      ∑ r ∈ S₂, Real.exp (-c * (((k - r.val : ℕ) : ℝ) / k) ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun r : Fin k => r.val ≤ k - r.val)]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [Nat.min_eq_left (Finset.mem_filter.mp hr).2]
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [Nat.min_eq_right (le_of_not_ge (Finset.mem_filter.mp hr).2)]
  rw [hsplit, two_mul]
  refine add_le_add ?_ ?_
  · have himg : ∑ r ∈ S₁, Real.exp (-c * ((r.val : ℝ) / k) ^ 2) =
        ∑ u ∈ S₁.image Fin.val, Real.exp (-c * ((u : ℝ) / k) ^ 2) :=
      (Finset.sum_image (f := fun u : ℕ => Real.exp (-c * ((u : ℝ) / k) ^ 2))
        fun _ _ _ _ h => Fin.ext h).symm
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_)
      (fun _ _ _ => (Real.exp_pos _).le)
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
    have hne : r.val ≠ 0 := Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).1
    have hle := (Finset.mem_filter.mp hr).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have himg : ∑ r ∈ S₂, Real.exp (-c * (((k - r.val : ℕ) : ℝ) / k) ^ 2) =
        ∑ u ∈ S₂.image (fun r : Fin k => k - r.val), Real.exp (-c * ((u : ℝ) / k) ^ 2) :=
      (Finset.sum_image (f := fun u : ℕ => Real.exp (-c * ((u : ℝ) / k) ^ 2))
        fun (a : Fin k) _ (b : Fin k) _ h => Fin.ext (by
          have ha := a.isLt
          have hb := b.isLt
          omega)).symm
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_)
      (fun _ _ _ => (Real.exp_pos _).le)
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
    have hgt := not_le.mp (Finset.mem_filter.mp hr).2
    have hlt := r.isLt
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Telescoping bound on the reciprocal differences over `Icc (L + 1) N` for `0 < L`:
`∑_{u ∈ Icc (L + 1) N} (1 / (u - 1) - 1 / u) ≤ 1 / L`. -/
theorem sum_inv_sub_inv_Icc_le {L : ℕ} (_hL : 0 < L) (N : ℕ) :
    ∑ u ∈ Finset.Icc (L + 1) N, (1 / ((u - 1 : ℕ) : ℝ) - 1 / (u : ℝ)) ≤
      1 / (L : ℝ) := by
  by_cases hLN : L + 1 ≤ N
  · have hbij : ∑ u ∈ Finset.Icc (L + 1) N, (1 / ((u - 1 : ℕ) : ℝ) - 1 / (u : ℝ)) =
        ∑ i ∈ Finset.range (N - L),
          (1 / ((L + i : ℕ) : ℝ) - 1 / ((L + (i + 1) : ℕ) : ℝ)) := by
      refine Finset.sum_bij (fun u _ => u - (L + 1)) (fun u hu => ?_) (fun u hu v hv h => ?_)
        (fun i hi => ⟨L + 1 + i, Finset.mem_Icc.mpr ⟨by omega, by
          have hi' := Finset.mem_range.mp hi
          omega⟩, by omega⟩) (fun u hu => ?_)
      · have := Finset.mem_Icc.mp hu
        exact Finset.mem_range.mpr (by omega)
      · have := Finset.mem_Icc.mp hu
        have := Finset.mem_Icc.mp hv
        omega
      · have := Finset.mem_Icc.mp hu
        have h1 : u - 1 = L + (u - (L + 1)) := by omega
        have h2 : u = L + (u - (L + 1) + 1) := by omega
        exact congrArg₂ (fun (a b : ℕ) => (1 : ℝ) / (a : ℝ) - 1 / (b : ℝ)) h1 h2
    rw [hbij, Finset.sum_range_sub' (fun i => 1 / ((L + i : ℕ) : ℝ))]
    simp only [add_zero]
    linarith [show (0 : ℝ) ≤ 1 / ((L + (N - L) : ℕ) : ℝ) by positivity]
  · rw [Finset.Icc_eq_empty hLN, Finset.sum_empty]
    positivity

/-- Discrete Gaussian frequency tail sum bound on `Fin k \ {0}`: for `0 < c`,
`(1 / k) * ∑_{r ≠ 0} exp (-c * (min r (k - r) / k) ^ 2) ≤ 4 / √c + 2 / k`. -/
theorem sum_exp_neg_sq_le {c : ℝ} (hc : 0 < c) (k : ℕ) [NeZero k] :
    (1 / (k : ℝ)) * ∑ r ∈ (Finset.univ : Finset (Fin k)).erase 0,
        Real.exp (-c * (((min r.val (k - r.val) : ℕ) : ℝ) / k) ^ 2) ≤
      4 / Real.sqrt c + 2 / (k : ℝ) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  set L : ℕ := Nat.ceil ((k : ℝ) / Real.sqrt c)
  have hL_pos : 1 ≤ L := Nat.ceil_pos.mpr (by positivity)
  have htail (u : ℕ) (hu : 2 ≤ u) :
      Real.exp (-c * ((u : ℝ) / k) ^ 2) ≤
        ((k : ℝ) ^ 2 / c) * (1 / ((u - 1 : ℕ) : ℝ) - 1 / (u : ℝ)) := by
    have hu_pos : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
    have hinv : Real.exp (-c * ((u : ℝ) / k) ^ 2) ≤ 1 / (c * ((u : ℝ) / k) ^ 2) := by
      rw [neg_mul, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity)
        (by linarith [Real.add_one_le_exp (c * ((u : ℝ) / k) ^ 2)])
    have hsub : 1 / ((u : ℝ) ^ 2) ≤ 1 / ((u - 1 : ℕ) : ℝ) - 1 / (u : ℝ) := by
      have hu1 : (0 : ℝ) < (u : ℝ) - 1 := by cast_linarith
      rw [Nat.cast_sub (show 1 ≤ u by omega), Nat.cast_one,
        div_sub_div _ _ hu1.ne' hu_pos.ne', one_mul, mul_one,
        show (u : ℝ) - ((u : ℝ) - 1) = 1 by ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    exact (hinv.trans_eq (by field_simp [hc.ne', hk'.ne', hu_pos.ne'])).trans
      (mul_le_mul_of_nonneg_left hsub (by positivity))
  have hsum_Icc : ∑ u ∈ Finset.Icc 1 (k / 2), Real.exp (-c * ((u : ℝ) / k) ^ 2) ≤
      2 * (k : ℝ) / Real.sqrt c + 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (k / 2)) (· ≤ L)]
    have hhead : ∑ u ∈ (Finset.Icc 1 (k / 2)).filter (· ≤ L),
        Real.exp (-c * ((u : ℝ) / k) ^ 2) ≤ (L : ℝ) :=
      (Finset.sum_le_sum fun u _ => Real.exp_le_one_iff.mpr (by
        have : 0 ≤ c * ((u : ℝ) / k) ^ 2 := by positivity
        linarith)).trans <| by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card
            (s := (Finset.Icc 1 (k / 2)).filter (· ≤ L)) (t := Finset.Icc 1 L)
            fun u hu => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1,
              (Finset.mem_filter.mp hu).2⟩)
    have htail_sum : ∑ u ∈ (Finset.Icc 1 (k / 2)).filter (fun u => ¬ u ≤ L),
        Real.exp (-c * ((u : ℝ) / k) ^ 2) ≤ (k : ℝ) / Real.sqrt c := by
      calc _ ≤ ∑ u ∈ Finset.Icc (L + 1) (k / 2), Real.exp (-c * ((u : ℝ) / k) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => by
              simp only [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
              omega) fun _ _ _ => (Real.exp_pos _).le
        _ ≤ ((k : ℝ) ^ 2 / c) *
              ∑ u ∈ Finset.Icc (L + 1) (k / 2),
                (1 / ((u - 1 : ℕ) : ℝ) - 1 / (u : ℝ)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun u hu => htail u (by
              have := (Finset.mem_Icc.mp hu).1
              omega)
        _ ≤ ((k : ℝ) ^ 2 / c) * (Real.sqrt c / k) :=
            mul_le_mul_of_nonneg_left ((sum_inv_sub_inv_Icc_le (by omega) (k / 2)).trans <| by
              rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < L by omega)) hk']
              linarith [(div_le_iff₀ (Real.sqrt_pos.mpr hc)).mp
                (Nat.le_ceil ((k : ℝ) / Real.sqrt c))]) (by positivity)
        _ = (k : ℝ) / Real.sqrt c := by
            have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
            field_simp [hc.ne', hk'.ne', (Real.sqrt_pos.mpr hc).ne']
            nlinarith
    linarith [hhead, htail_sum, Nat.ceil_lt_add_one (a := (k : ℝ) / Real.sqrt c) (by positivity),
      show 2 * (k : ℝ) / Real.sqrt c = (k : ℝ) / Real.sqrt c + (k : ℝ) / Real.sqrt c by ring]
  exact (mul_le_mul_of_nonneg_left ((sum_erase_zero_le_two_mul_Icc c k).trans
    (mul_le_mul_of_nonneg_left hsum_Icc zero_le_two)) (by positivity)).trans_eq (by
      field_simp [hk'.ne']
      ring)

end Cslib.Fourier
