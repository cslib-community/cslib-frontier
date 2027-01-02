/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.WeightedLpGaussian.SharpDirichletCore
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Midpoint Harmonic Euler–Mascheroni Bound and Logarithmic Dirichlet Bounds

Establishes the exact midpoint harmonic lower bound
`log M + γ + 2 log 2 - 2 ≤ ∑_{k=1}^{M-1} 1 / (k + 1 / 2)` for every `M ≥ 1` and derives
positivity and the explicit Euler–Mascheroni logarithmic lower bound for
`lpDirichletLowerSharp B p`.

## Main results

* `Cslib.Analysis.Fourier.WeightedLpGaussian.lpDirichletLowerSharp_pos`: positivity of
  `lpDirichletLowerSharp B p` for `0 < p < 1`.
* `Cslib.Analysis.Fourier.WeightedLpGaussian.lpDirichletLowerSharp_ge_log_eulerMascheroni`:
  logarithmic Euler–Mascheroni lower bound for `lpDirichletLowerSharp B p` (`B ≥ 2`, `0 < p`).

## References

Original derivation using Mathlib's `Real.tendsto_harmonic_sub_log`.
-/

public section

noncomputable section

open Real MeasureTheory Set Filter BigOperators Complex
open scoped Real Nat Topology

namespace Cslib.Analysis.Fourier.WeightedLpGaussian

/-! ## Midpoint harmonic bound -/

private def midHarm (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / ((k : ℝ) + 1 / 2)

private lemma midHarm_succ {M : ℕ} (hM : 1 ≤ M) :
    midHarm (M + 1) = midHarm M + 1 / ((M : ℝ) + 1 / 2) := by
  dsimp [midHarm]
  have h := Finset.sum_Icc_succ_top (a := 1) (b := M - 1) (by omega : 1 ≤ M - 1 + 1)
    (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1 / 2))
  have hsub : M - 1 + 1 = M := by omega
  simpa [hsub] using h

private lemma inv_mid_le_log_succ_sub {M : ℕ} (hM : 1 ≤ M) :
    1 / ((M : ℝ) + 1 / 2) ≤ Real.log ((M : ℝ) + 1) - Real.log (M : ℝ) := by
  let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - 2 * t
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (2 * t ^ 2 / (1 - t ^ 2)) t := fun t ht => by
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2]
    have hq := ((hasDerivAt_id t).const_add 1).div ((hasDerivAt_id t).const_sub 1) h2.ne'
    have hlog := hq.log (div_pos h1 h2).ne'
    convert hlog.sub ((hasDerivAt_id t).const_mul 2) using 1
    · funext y
      simp [f]
    · dsimp only [Pi.div_apply, id_eq]
      have h12 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      field_simp [h1.ne', h2.ne', h12]
      ring
  have hmono : MonotoneOn f (Set.Ico (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => by
        have ht' : t ∈ Set.Ico (0 : ℝ) 1 := interior_subset ht
        rw [(hderiv t ht').deriv]
        exact div_nonneg (by positivity) (by nlinarith [ht'.1, ht'.2])
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let t₀ : ℝ := 1 / (2 * (M : ℝ) + 1)
  have h0le := hmono ⟨le_rfl, zero_lt_one⟩
    ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
    (by positivity : (0 : ℝ) ≤ t₀)
  have hf0 : f 0 = 0 := by simp [f]
  have hrat : (1 + t₀) / (1 - t₀) = ((M : ℝ) + 1) / (M : ℝ) := by
    dsimp [t₀]
    field_simp [hMpos.ne', (by linarith : 2 * (M : ℝ) + 1 ≠ 0)]
    ring
  have h2t : 2 * t₀ = 1 / ((M : ℝ) + 1 / 2) := by
    dsimp [t₀]
    field_simp [(by linarith : 2 * (M : ℝ) + 1 ≠ 0), (by linarith : (M : ℝ) + 1 / 2 ≠ 0)]
  rw [hf0] at h0le
  dsimp [f] at h0le
  rw [hrat, Real.log_div (by linarith) hMpos.ne', h2t] at h0le
  linarith

private lemma midHarm_eq_harmonic {M : ℕ} (hM : 1 ≤ M) :
    midHarm M = 2 * (harmonic (2 * M - 1) : ℝ) - (harmonic (M - 1) : ℝ) - 2 := by
  induction M, hM using Nat.le_induction with
  | base =>
      dsimp [midHarm]
      norm_num [harmonic]
  | succ m hm ih =>
      have hm1 : m + 1 - 1 = m := by omega
      have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have hA : (harmonic (2 * m + 1) : ℝ) =
          (harmonic (2 * m) : ℝ) + 1 / ((2 * m + 1 : ℕ) : ℝ) := by
        simp [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      have hB : (harmonic (2 * m) : ℝ) =
          (harmonic (2 * m - 1) : ℝ) + 1 / ((2 * m : ℕ) : ℝ) := by
        have h := congrArg (fun q : ℚ => (q : ℝ)) (harmonic_succ (2 * m - 1))
        have hsub : 2 * m - 1 + 1 = 2 * m := by omega
        simpa [hsub, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast] using h
      have hC : (harmonic m : ℝ) = (harmonic (m - 1) : ℝ) + 1 / (m : ℝ) := by
        have h := congrArg (fun q : ℚ => (q : ℝ)) (harmonic_succ (m - 1))
        have hsub : m - 1 + 1 = m := by omega
        simpa [hsub, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast] using h
      rw [midHarm_succ hm, ih, hm1, h2m, hA, hB, hC]
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have h2m1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      have h2m0 : (2 * (m : ℝ)) ≠ 0 := by positivity
      have hmid0 : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
      push_cast
      field_simp [hm0, h2m1, h2m0, hmid0]
      ring

private lemma midHarm_tendsto :
    Tendsto (fun M : ℕ => midHarm M - Real.log (M : ℝ)) atTop
      (𝓝 (Real.eulerMascheroniConstant + 2 * Real.log 2 - 2)) := by
  have hlin1 : Tendsto (fun M : ℕ => 2 * M - 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun M hM => by omega⟩
  have hlin2 : Tendsto (fun M : ℕ => M - 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun M hM => by omega⟩
  have hH1 : Tendsto (fun M : ℕ => (harmonic (2 * M - 1) : ℝ) - Real.log ((2 * M - 1 : ℕ) : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log.comp hlin1
  have hH2 : Tendsto (fun M : ℕ => (harmonic (M - 1) : ℝ) - Real.log ((M - 1 : ℕ) : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log.comp hlin2
  have hinv0 : Tendsto (fun M : ℕ => ((M : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hratio1 : Tendsto (fun M : ℕ => (((2 * M - 1 : ℕ) : ℝ) / (M : ℝ))) atTop (𝓝 2) :=
    (by simpa using tendsto_const_nhds.sub hinv0 :
      Tendsto (fun M : ℕ => 2 - (M : ℝ)⁻¹) atTop (𝓝 2)).congr' <| by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * M)]
      push_cast
      field_simp [Nat.cast_ne_zero.mpr (by omega : M ≠ 0)]
  have hratio2 : Tendsto (fun M : ℕ => (M : ℝ) / ((M - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hT2 : Tendsto (fun M : ℕ => 1 + (((M - 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hinv0.comp hlin2)
    refine hT2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    rw [show (M : ℝ) = ((M - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (by omega : M = M - 1 + 1)]
    have hne : ((M - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hne]
  have hlog1 : Tendsto (fun M : ℕ => Real.log (((2 * M - 1 : ℕ) : ℝ) / (M : ℝ)))
      atTop (𝓝 (Real.log 2)) :=
    (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hratio1
  have hlog2 : Tendsto (fun M : ℕ => Real.log ((M : ℝ) / ((M - 1 : ℕ) : ℝ)))
      atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio2
  have hT : Tendsto (fun M : ℕ =>
      (2 * ((harmonic (2 * M - 1) : ℝ) - Real.log ((2 * M - 1 : ℕ) : ℝ)) -
        ((harmonic (M - 1) : ℝ) - Real.log ((M - 1 : ℕ) : ℝ))) +
      (2 * Real.log (((2 * M - 1 : ℕ) : ℝ) / (M : ℝ)) +
        Real.log ((M : ℝ) / ((M - 1 : ℕ) : ℝ))) - 2) atTop
      (𝓝 (Real.eulerMascheroniConstant + 2 * Real.log 2 - 2)) := by
    have h := (((hH1.const_mul 2).sub hH2).add ((hlog1.const_mul 2).add hlog2)).sub
      (tendsto_const_nhds (x := (2 : ℝ)))
    have hlim : 2 * Real.eulerMascheroniConstant - Real.eulerMascheroniConstant +
        (2 * Real.log 2 + Real.log 1) - 2 =
        Real.eulerMascheroniConstant + 2 * Real.log 2 - 2 := by
      simp
      ring
    rwa [hlim] at h
  refine hT.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with M hM
  have hMpos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM1pos : ((M - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2Mpos : ((2 * M - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [midHarm_eq_harmonic (by omega : 1 ≤ M), Real.log_div h2Mpos hMpos,
    Real.log_div hMpos hM1pos]
  ring

private lemma midHarm_antitone {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    midHarm N - Real.log (N : ℝ) ≤ midHarm M - Real.log (M : ℝ) := by
  induction N, hMN using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
      have hn1 : 1 ≤ n := le_trans hM hn
      have hstep : midHarm (n + 1) - Real.log (((n + 1 : ℕ)) : ℝ) ≤
          midHarm n - Real.log (n : ℝ) := by
        rw [midHarm_succ hn1]
        have hlog := inv_mid_le_log_succ_sub hn1
        cast_linarith [hlog]
      exact le_trans hstep ih

/-- Exact AM-HM / Euler–Mascheroni lower bound for the midpoint harmonic sum:
`log M + γ + 2 log 2 - 2 ≤ ∑ k ∈ Icc 1 (M - 1), 1 / (k + 1 / 2)` for every `M ≥ 1`. -/
private lemma midpoint_harmonic_ge_log_eulerMascheroni {M : ℕ} (hM : 1 ≤ M) :
    Real.log (M : ℝ) + Real.eulerMascheroniConstant + 2 * Real.log 2 - 2 ≤
      ∑ k ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / ((k : ℝ) + 1 / 2) := by
  change Real.log (M : ℝ) + Real.eulerMascheroniConstant + 2 * Real.log 2 - 2 ≤ midHarm M
  have hlim := midHarm_tendsto
  have hle : Real.eulerMascheroniConstant + 2 * Real.log 2 - 2 ≤
      midHarm M - Real.log (M : ℝ) := by
    apply le_of_tendsto hlim
    filter_upwards [Filter.eventually_ge_atTop M] with N hN
    exact midHarm_antitone hM hN
  linarith

/-! ## Positivity and logarithmic bounds -/

private lemma rpow_half_add_div_le {p : ℝ} (hp0 : 0 < p) {k : ℕ} (hk : 3 ≤ k) :
    (1 / 2 : ℝ) ^ (p + k) / (p + k) ≤ 1 / ((2 : ℝ) ^ k * k) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hdenpos : (0 : ℝ) < p + (k : ℝ) := by linarith
  have hpowlt : (1 / 2 : ℝ) ^ (p + (k : ℝ)) < (1 / 2 : ℝ) ^ (k : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1) (y := p + (k : ℝ)) (z := (k : ℝ)) (by linarith)
  have hpowle : (1 / 2 : ℝ) ^ (k : ℝ) = 1 / (2 : ℝ) ^ k := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
  rw [hpowle] at hpowlt
  rw [div_le_div_iff₀ hdenpos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k * k)]
  have hmul := mul_le_mul_of_nonneg_right (le_of_lt hpowlt)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k * (k : ℝ))
  have hR : (1 / (2 : ℝ) ^ k) * ((2 : ℝ) ^ k * (k : ℝ)) = (k : ℝ) := by
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h2k]
  have hk_le : (k : ℝ) ≤ p + (k : ℝ) := by linarith
  linarith

/-- Quantitative lower bound `1 / 4 < lpMainLobeSharp p` for `0 < p < 1`. -/
private lemma quarter_lt_lpMainLobeSharp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 / 4 : ℝ) < lpMainLobeSharp p := by
  let A := lpMainLobeSlope p
  let t (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (p + k) / (p + k)
  have hcpos : (0 : ℝ) < 1 - Real.pi ^ 2 / 24 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hA4 : A < 4 := by
    dsimp [A, lpMainLobeSlope]; linarith [Real.rpow_pos_of_pos hcpos p]
  have ha_ge : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by
    simpa using (Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) hp1).le
  have ht_nn : ∀ k : ℕ, 0 ≤ t k := fun k =>
    div_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le (by positivity)
  have hQ1 : (1 / 3 : ℝ) < (1 / 2 : ℝ) ^ p / p - A * ((1 / 2 : ℝ) ^ (p + 2) / (p + 2)) := by
    rw [show (1 / 2 : ℝ) ^ (p + 2) = (1 / 2 : ℝ) ^ p / 4 by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_two]; ring]
    have hterm_lt : A * ((1 / 2 : ℝ) ^ p / 4 / (p + 2)) < (1 / 2 : ℝ) ^ p / (p + 2) := by
      have h4 : 4 * ((1 / 2 : ℝ) ^ p / 4 / (p + 2)) = (1 / 2 : ℝ) ^ p / (p + 2) := by ring
      linarith [mul_lt_mul_of_pos_right hA4 (by positivity : 0 < (1 / 2 : ℝ) ^ p / 4 / (p + 2))]
    have hpp_pos : 0 < p * (p + 2) := mul_pos hp0 (by linarith)
    have hdiff : (1 / 2 : ℝ) ^ p / p - (1 / 2 : ℝ) ^ p / (p + 2) =
        (1 / 2 : ℝ) ^ p * (2 / (p * (p + 2))) := by
      field_simp [hp0.ne', (by linarith : p + 2 ≠ 0), hpp_pos.ne']; ring
    have hfrac : (2 / 3 : ℝ) < 2 / (p * (p + 2)) :=
      (div_lt_div_iff₀ (by norm_num) hpp_pos).mpr (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_right ha_ge (by positivity : (0 : ℝ) ≤ 2 / (p * (p + 2)))]
  have hsub34 : ∀ k : ℕ, 3 ≤ k → -(3 / ((2 : ℝ) ^ k * k)) ≤ (1 - A) * t k := fun k hk => by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (-3 : ℝ) ≤ 1 - A) (ht_nn k)
    have h2 := mul_le_mul_of_nonneg_left (rpow_half_add_div_le hp0 hk) (by norm_num : (0 : ℝ) ≤ 3)
    rw [mul_one_div] at h2
    dsimp [t] at h1 ⊢
    linarith
  have hsub56 : ∀ k : ℕ, 3 ≤ k → -(4 / ((2 : ℝ) ^ k * k)) ≤ -(A * t k) := fun k hk => by
    have h1 := mul_le_mul_of_nonneg_right hA4.le (ht_nn k)
    have h2 := mul_le_mul_of_nonneg_left (rpow_half_add_div_le hp0 hk) (by norm_num : (0 : ℝ) ≤ 4)
    rw [mul_one_div] at h2
    dsimp [t] at h1 ⊢
    linarith
  have hT1 := ht_nn 1
  have hT2 := ht_nn 2
  have hT3 := hsub34 3 (by norm_num)
  have hT4 := hsub34 4 (by norm_num)
  have hT5 := hsub56 5 (by norm_num)
  have hT6 := hsub56 6 (by norm_num)
  dsimp [lpMainLobeSharp]
  dsimp [t] at hT1 hT2 hT3 hT4 hT5 hT6
  norm_num at hT1 hT2 hT3 hT4 hT5 hT6
  linarith

/-- Positivity `0 < lpDirichletLowerSharp B p` for `0 < p < 1`. -/
theorem lpDirichletLowerSharp_pos {B : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < lpDirichletLowerSharp B p := by
  dsimp [lpDirichletLowerSharp]
  have h1 := lt_trans (by norm_num : (0 : ℝ) < 1 / 4) (quarter_lt_lpMainLobeSharp hp0 hp1)
  have hW := (lpWallisArch_pos hp0).le
  have hpi : 0 < Real.pi ^ p := Real.rpow_pos_of_pos Real.pi_pos p
  have hcoef : 0 ≤ 2 * lpWallisArch p / Real.pi ^ p :=
    div_nonneg (mul_nonneg (by norm_num) hW) hpi.le
  have hsum : 0 ≤ ∑ k ∈ Finset.Icc 1 (B / 2 - 1), (1 : ℝ) / ((k : ℝ) + 1 / 2) := by
    apply Finset.sum_nonneg
    intro k _
    positivity
  linarith [mul_nonneg hcoef hsum]

/-- Euler–Mascheroni logarithmic lower bound for `lpDirichletLowerSharp B p` (`B ≥ 2`). -/
theorem lpDirichletLowerSharp_ge_log_eulerMascheroni {B : ℕ} (hB : 2 ≤ B) {p : ℝ}
    (hp0 : 0 < p) :
    lpMainLobeSharp p + (2 * lpWallisArch p / Real.pi ^ p) *
      (Real.log (B / 2 : ℕ) + Real.eulerMascheroniConstant + 2 * Real.log 2 - 2) ≤
      lpDirichletLowerSharp B p := by
  dsimp [lpDirichletLowerSharp]
  have hM : 1 ≤ B / 2 := by omega
  have hmid := midpoint_harmonic_ge_log_eulerMascheroni hM
  have hW := (lpWallisArch_pos hp0).le
  have hpi : 0 < Real.pi ^ p := Real.rpow_pos_of_pos Real.pi_pos p
  have hcoef : 0 ≤ 2 * lpWallisArch p / Real.pi ^ p :=
    div_nonneg (mul_nonneg (by norm_num) hW) hpi.le
  have hmul := mul_le_mul_of_nonneg_left hmid hcoef
  linarith [hmul]

end Cslib.Analysis.Fourier.WeightedLpGaussian
