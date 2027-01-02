/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.WeightedLpGaussian.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotonicity of the Centered 1D Periodized Gaussian on `[0, 1 / 2]`

Proves `periodicGaussian1D_antitone_Icc`: for every `y > 0`, the centered 1D periodized Gaussian
`periodicGaussian1D y 0` has nonpositive derivative on `(0, 1 / 2)` (via termwise differentiation
of the Fourier cosine series for `y ≥ 1 / 5` and the spatial Gaussian sum for `0 < y < 1 / 5`),
hence is antitone on `[0, 1 / 2]`.

## Main results

* `Cslib.Analysis.Fourier.WeightedLpGaussian.periodicGaussian1D_antitone_Icc`: antitonicity of
  the centered 1D periodized Gaussian on `[0, 1 / 2]` for every `y > 0`.

## References

Original elementary termwise-derivative proof using Poisson summation and Mathlib calculus APIs.
-/

public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace Cslib.Analysis.Fourier.WeightedLpGaussian

private lemma summable_add_one {f : ℤ → ℝ} (hf : Summable f) :
    Summable (fun k : ℕ => f ((k : ℤ) + 1)) := by
  have hpos := (summable_int_iff_summable_nat_and_neg.mp hf).1
  exact (hpos.comp_injective Nat.succ_injective).congr fun k => by
    dsimp only [Function.comp_def]; congr 1

private lemma summable_neg_add_one {f : ℤ → ℝ} (hf : Summable f) :
    Summable (fun k : ℕ => f (-((k : ℤ) + 1))) := by
  have hneg := (summable_int_iff_summable_nat_and_neg.mp hf).2
  exact (hneg.comp_injective Nat.succ_injective).congr fun k => by
    dsimp only [Function.comp_def]; congr 1

private lemma summable_exp_neg_sq_int {c : ℝ} (hc : c < 0) :
    Summable (fun n : ℤ => Real.exp (c * (n : ℝ) ^ 2)) :=
  (summable_shifted_gaussian (by linarith : 0 < -c) 0).congr fun n => by congr 1; ring

private lemma summable_abs_mul_exp_neg_sq {c : ℝ} (hc : c < 0) :
    Summable (fun n : ℤ => |(n : ℝ)| * Real.exp (c * (n : ℝ) ^ 2)) := by
  have hd : 0 < -c := by linarith
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    (fun n => ?_) ((summable_exp_neg_sq_int (by linarith : c / 2 < 0)).mul_left (2 / -c))
  have hle_sq : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
    rw [← sq_abs]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact le_self_pow₀ (by exact_mod_cast Int.one_le_abs hn) two_ne_zero
  let u : ℝ := (-c / 2) * (n : ℝ) ^ 2
  have hexp_u : (n : ℝ) ^ 2 ≤ (2 / -c) * Real.exp u := by
    have h1 : (n : ℝ) ^ 2 = (2 / -c) * u := by
      dsimp [u]
      field_simp [hc.ne]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u]) (by positivity)
  have hsplit : Real.exp (c * (n : ℝ) ^ 2) = Real.exp (-u) * Real.exp ((c / 2) * (n : ℝ) ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [u]
    ring
  calc |(n : ℝ)| * Real.exp (c * (n : ℝ) ^ 2)
      ≤ ((2 / -c) * Real.exp u) * (Real.exp (-u) * Real.exp ((c / 2) * (n : ℝ) ^ 2)) := by
        rw [← hsplit]
        exact mul_le_mul_of_nonneg_right (hle_sq.trans hexp_u) (Real.exp_pos _).le
    _ = (2 / -c) * (Real.exp u * Real.exp (-u)) * Real.exp ((c / 2) * (n : ℝ) ^ 2) := by ring
    _ = (2 / -c) * Real.exp ((c / 2) * (n : ℝ) ^ 2) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma hasDerivAt_pg1_fourier {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    HasDerivAt (periodicGaussian1D y 0)
      (∑' n : ℤ, -(2 * Real.pi * (n : ℝ)) * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
        Real.sin (2 * Real.pi * (n : ℝ) * θ)) θ := by
  have hfun : periodicGaussian1D y 0 = fun θ : ℝ =>
      ∑' n : ℤ, Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * (n : ℝ) * θ) :=
    funext (periodicGaussian1D_zero_poisson_cos hy)
  rw [hfun]
  let F : ℤ → ℝ → ℝ := fun n z =>
    Real.exp (-Real.pi * y * (n : ℝ) ^ 2) * Real.cos (2 * Real.pi * (n : ℝ) * z)
  let F' : ℤ → ℝ → ℝ := fun n z =>
    -(2 * Real.pi * (n : ℝ)) * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
      Real.sin (2 * Real.pi * (n : ℝ) * z)
  have hF : ∀ n z, HasDerivAt (F n) (F' n z) z := by
    intro n z
    let a : ℝ := 2 * Real.pi * (n : ℝ)
    have hlin : HasDerivAt (fun z : ℝ => a * z) a z := by
      simpa using (hasDerivAt_id z).const_mul a
    have hcos : HasDerivAt (fun z : ℝ => Real.cos (a * z)) (-Real.sin (a * z) * a) z :=
      hlin.cos
    have hmul := hcos.const_mul (Real.exp (-Real.pi * y * (n : ℝ) ^ 2))
    have hder_eq : Real.exp (-Real.pi * y * (n : ℝ) ^ 2) * (-Real.sin (a * z) * a) =
        F' n z := by
      dsimp [F', a]
      ring
    rw [← hder_eq]
    simpa [F, a] using hmul
  let u : ℤ → ℝ := fun n =>
    (2 * Real.pi) * (|(n : ℝ)| * Real.exp (-Real.pi * y * (n : ℝ) ^ 2))
  have hu : Summable u := by
    have hbase : Summable (fun n : ℤ =>
        |(n : ℝ)| * Real.exp (-Real.pi * y * (n : ℝ) ^ 2)) :=
      summable_abs_mul_exp_neg_sq (c := -Real.pi * y)
        (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hy)
    exact hbase.mul_left (2 * Real.pi)
  have hF'_bound : ∀ n z, ‖F' n z‖ ≤ u n := by
    intro n z
    have hsin := Real.abs_sin_le_one (2 * Real.pi * (n : ℝ) * z)
    have hcoef_nn : 0 ≤ 2 * Real.pi * |(n : ℝ)| := by positivity
    have hexp_pos : 0 < Real.exp (-Real.pi * y * (n : ℝ) ^ 2) := Real.exp_pos _
    calc
      ‖F' n z‖ = |(-(2 * Real.pi * (n : ℝ))) * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
          Real.sin (2 * Real.pi * (n : ℝ) * z)| := by
            dsimp [F']
      _ = (2 * Real.pi * |(n : ℝ)|) * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
          |Real.sin (2 * Real.pi * (n : ℝ) * z)| := by
            rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos hexp_pos,
              abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      _ ≤ (2 * Real.pi * |(n : ℝ)|) * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) * 1 := by
            exact mul_le_mul_of_nonneg_left hsin (mul_nonneg hcoef_nn hexp_pos.le)
      _ = u n := by
            dsimp [u]
            ring
  have hsumm_vals : Summable (fun n : ℤ => F n θ) := by
    have hbase : Summable (fun n : ℤ => Real.exp (-Real.pi * y * (n : ℝ) ^ 2)) :=
      summable_exp_neg_sq_int (c := -Real.pi * y)
        (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hy)
    refine Summable.of_norm_bounded hbase ?_
    intro n
    have hcos := Real.abs_cos_le_one (2 * Real.pi * (n : ℝ) * θ)
    have hexp_pos : 0 < Real.exp (-Real.pi * y * (n : ℝ) ^ 2) := Real.exp_pos _
    calc
      ‖F n θ‖ = |Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
          Real.cos (2 * Real.pi * (n : ℝ) * θ)| := by
            dsimp [F]
      _ = Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
          |Real.cos (2 * Real.pi * (n : ℝ) * θ)| := by
            rw [abs_mul, abs_of_pos hexp_pos]
      _ ≤ Real.exp (-Real.pi * y * (n : ℝ) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hcos hexp_pos.le
      _ = Real.exp (-Real.pi * y * (n : ℝ) ^ 2) := by ring
  have hres := hasDerivAt_tsum (u := u) (g := F) (g' := F') (y₀ := θ)
    hu hF hF'_bound hsumm_vals θ
  simpa [F, F'] using hres

private lemma spatial_exp_bound {y z : ℝ} (hy : 0 < y) (hz0 : 0 < z) (hz1 : z < 1 / 2)
    (m : ℤ) :
    Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y) ≤
      Real.exp (Real.pi / (4 * y)) *
        Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2) := by
  have hpi_y : 0 < Real.pi / y := div_pos Real.pi_pos hy
  have hsq : (z + (m : ℝ)) ^ 2 =
      (m : ℝ) ^ 2 / 2 - z ^ 2 + (1 / 2) * ((m : ℝ) + 2 * z) ^ 2 := by ring
  have hzsq : z ^ 2 ≤ 1 / 4 := by nlinarith [hz0, hz1]
  have hnon : 0 ≤ (1 / 2) * ((m : ℝ) + 2 * z) ^ 2 := by positivity
  have hge : (m : ℝ) ^ 2 / 2 - 1 / 4 ≤ (z + (m : ℝ)) ^ 2 := by
    rw [hsq]
    nlinarith [hzsq, hnon]
  have harg : -Real.pi * (z + (m : ℝ)) ^ 2 / y ≤
      Real.pi / (4 * y) + (-(Real.pi / (2 * y))) * (m : ℝ) ^ 2 := by
    have h1 : (Real.pi / y) * ((m : ℝ) ^ 2 / 2 - 1 / 4) ≤
        (Real.pi / y) * (z + (m : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hge hpi_y.le
    have h2 : -Real.pi * (z + (m : ℝ)) ^ 2 / y =
        -((Real.pi / y) * (z + (m : ℝ)) ^ 2) := by
      field_simp [hy.ne']
    have h3 : Real.pi / (4 * y) + (-(Real.pi / (2 * y))) * (m : ℝ) ^ 2 =
        (Real.pi / y) * ((1 / 4 : ℝ) - (m : ℝ) ^ 2 / 2) := by
      field_simp [hy.ne']
      ring
    linarith
  calc
    Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y)
        ≤ Real.exp (Real.pi / (4 * y) + (-(Real.pi / (2 * y))) * (m : ℝ) ^ 2) :=
          Real.exp_le_exp.mpr harg
    _ = Real.exp (Real.pi / (4 * y)) *
          Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2) := Real.exp_add _ _


private lemma hasDerivAt_gaussianTerm {y : ℝ} (m : ℤ) (z : ℝ) :
    HasDerivAt
      (fun z : ℝ => (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y))
      ((Real.sqrt y)⁻¹ * (-(2 * Real.pi * (z + (m : ℝ)) / y) *
        Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y))) z := by
  have hlin : HasDerivAt (fun z : ℝ => z + (m : ℝ)) 1 z := by
    simpa using (hasDerivAt_id z).add_const (m : ℝ)
  have hsq : HasDerivAt (fun z : ℝ => (z + (m : ℝ)) ^ 2) (2 * (z + (m : ℝ))) z := by
    have h := hlin.pow 2
    have hfun : ((fun z : ℝ => z + (m : ℝ)) ^ 2) = fun z : ℝ => (z + (m : ℝ)) ^ 2 := by
      funext z
      simp
    rw [hfun] at h
    simpa using h
  have harg0 : HasDerivAt (fun z : ℝ => (-Real.pi / y) * (z + (m : ℝ)) ^ 2)
      ((-Real.pi / y) * (2 * (z + (m : ℝ)))) z :=
    hsq.const_mul (-Real.pi / y)
  have harg_fun : (fun z : ℝ => (-Real.pi / y) * (z + (m : ℝ)) ^ 2) =
      fun z : ℝ => -Real.pi * (z + (m : ℝ)) ^ 2 / y := by
    funext z
    ring
  rw [harg_fun] at harg0
  have hexp0' := (harg0.exp).const_mul ((Real.sqrt y)⁻¹)
  have hder_eq : (Real.sqrt y)⁻¹ *
      (Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y) *
        ((-Real.pi / y) * (2 * (z + (m : ℝ))))) =
      (Real.sqrt y)⁻¹ * (-(2 * Real.pi * (z + (m : ℝ)) / y) *
        Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y)) := by
    ring
  rw [hder_eq] at hexp0'
  exact hexp0'

private lemma norm_spatial_deriv_term {y z : ℝ} (hy : 0 < y) (m : ℤ) :
    ‖(Real.sqrt y)⁻¹ * (-(2 * Real.pi * (z + (m : ℝ)) / y) *
      Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y))‖ =
    (Real.sqrt y)⁻¹ * (2 * Real.pi / y) * |z + (m : ℝ)| *
      Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y) := by
  have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  change |(Real.sqrt y)⁻¹ * (-(2 * Real.pi * (z + (m : ℝ)) / y) *
      Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y))| =
    (Real.sqrt y)⁻¹ * (2 * Real.pi / y) * |z + (m : ℝ)| *
      Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos)]
  rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hy]
  ring

private lemma spatial_deriv_abs_le {y z : ℝ} (hy : 0 < y) (hz0 : 0 < z) (hz1 : z < 1 / 2)
    (m : ℤ) :
    |z + (m : ℝ)| * Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y) ≤
      (|(m : ℝ)| + 1 / 2) * (Real.exp (Real.pi / (4 * y)) *
        Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2)) := by
  have habs_le : |z + (m : ℝ)| ≤ |(m : ℝ)| + 1 / 2 := by
    rw [abs_le]
    constructor
    · have hm : -(m : ℝ) ≤ |(m : ℝ)| := neg_le_abs _
      linarith
    · have hm : (m : ℝ) ≤ |(m : ℝ)| := le_abs_self _
      linarith
  have hexp_le := spatial_exp_bound hy hz0 hz1 m
  calc
    |z + (m : ℝ)| * Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y)
        ≤ (|(m : ℝ)| + 1 / 2) * Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y) :=
          mul_le_mul_of_nonneg_right habs_le (Real.exp_pos _).le
    _ ≤ (|(m : ℝ)| + 1 / 2) * (Real.exp (Real.pi / (4 * y)) *
          Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)

private lemma summable_spatial_values {y : ℝ} (hy : 0 < y) :
    Summable (fun m : ℤ =>
      (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * ((1 / 4 : ℝ) + (m : ℝ)) ^ 2 / y)) := by
  let c : ℝ := -(Real.pi / (2 * y))
  have hc : c < 0 := by
    dsimp [c]
    have : 0 < Real.pi / (2 * y) := div_pos Real.pi_pos (by linarith)
    linarith
  have hexp_summable : Summable (fun m : ℤ => Real.exp (c * (m : ℝ) ^ 2)) :=
    summable_exp_neg_sq_int hc
  have hbase := hexp_summable.mul_left ((Real.sqrt y)⁻¹ * Real.exp (Real.pi / (4 * y)))
  refine Summable.of_norm_bounded hbase ?_
  intro m
  have hz0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hz1 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hexp_le := spatial_exp_bound hy hz0 hz1 m
  have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  change |(Real.sqrt y)⁻¹ * Real.exp (-Real.pi * ((1 / 4 : ℝ) + (m : ℝ)) ^ 2 / y)| ≤
    ((Real.sqrt y)⁻¹ * Real.exp (Real.pi / (4 * y))) * Real.exp (c * (m : ℝ) ^ 2)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos), abs_of_pos (Real.exp_pos _)]
  calc
    (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * ((1 / 4 : ℝ) + (m : ℝ)) ^ 2 / y)
        ≤ (Real.sqrt y)⁻¹ * (Real.exp (Real.pi / (4 * y)) *
            Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr hsqrt_pos.le)
    _ = (Real.sqrt y)⁻¹ * Real.exp (Real.pi / (4 * y)) *
          Real.exp (c * (m : ℝ) ^ 2) := by
          dsimp [c]
          ring_nf

private lemma summable_spatial_base {y : ℝ} (hy : 0 < y) :
    Summable (fun m : ℤ => (|(m : ℝ)| + 1 / 2) *
      (Real.exp (Real.pi / (4 * y)) * Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2))) := by
  let c : ℝ := -(Real.pi / (2 * y))
  have hc : c < 0 := by dsimp [c]; linarith [div_pos Real.pi_pos (by linarith : 0 < 2 * y)]
  have hsum_base : Summable (fun m : ℤ => (|(m : ℝ)| + 1 / 2) * Real.exp (c * (m : ℝ) ^ 2)) :=
    ((summable_abs_mul_exp_neg_sq hc).add ((summable_exp_neg_sq_int hc).mul_left (1 / 2))).congr
      fun m => by ring
  exact (hsum_base.mul_left (Real.exp (Real.pi / (4 * y)))).congr fun m => by dsimp [c]; ring

private lemma summable_spatial_deriv_bound {y : ℝ} (hy : 0 < y) :
    Summable (fun m : ℤ =>
      (Real.sqrt y)⁻¹ * (2 * Real.pi / y) * (|(m : ℝ)| + 1 / 2) *
        (Real.exp (Real.pi / (4 * y)) *
          Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2))) :=
  ((summable_spatial_base hy).mul_left ((Real.sqrt y)⁻¹ * (2 * Real.pi / y))).congr fun _ => by ring

private lemma hasDerivAt_pg1_spatial {y : ℝ} (hy : 0 < y) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1 / 2) :
    HasDerivAt (periodicGaussian1D y 0)
      (∑' m : ℤ, (Real.sqrt y)⁻¹ * (-(2 * Real.pi * (x + (m : ℝ)) / y) *
        Real.exp (-Real.pi * (x + (m : ℝ)) ^ 2 / y))) x := by
  let t : Set ℝ := Set.Ioo (0 : ℝ) (1 / 2)
  let G : ℤ → ℝ → ℝ := fun m z =>
    (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y)
  let G' : ℤ → ℝ → ℝ := fun m z =>
    (Real.sqrt y)⁻¹ * (-(2 * Real.pi * (z + (m : ℝ)) / y) *
      Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y))
  let u : ℤ → ℝ := fun m =>
    (Real.sqrt y)⁻¹ * (2 * Real.pi / y) * (|(m : ℝ)| + 1 / 2) *
      (Real.exp (Real.pi / (4 * y)) *
        Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2))
  have hu : Summable u := summable_spatial_deriv_bound hy
  have hG : ∀ m z, z ∈ t → HasDerivAt (G m) (G' m z) z := by
    intro m z _
    exact hasDerivAt_gaussianTerm m z
  have hG'_bound : ∀ m z, z ∈ t → ‖G' m z‖ ≤ u m := by
    intro m z hz
    have hz0 : 0 < z := hz.1
    have hz1 : z < 1 / 2 := hz.2
    have hnorm : ‖G' m z‖ = (Real.sqrt y)⁻¹ * (2 * Real.pi / y) *
        |z + (m : ℝ)| * Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y) := by
      simpa [G'] using norm_spatial_deriv_term hy m
    have h2 := spatial_deriv_abs_le hy hz0 hz1 m
    rw [hnorm]
    calc
      (Real.sqrt y)⁻¹ * (2 * Real.pi / y) *
          |z + (m : ℝ)| * Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y)
          = (Real.sqrt y)⁻¹ * (2 * Real.pi / y) *
              (|z + (m : ℝ)| * Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y)) := by ring
      _ ≤ (Real.sqrt y)⁻¹ * (2 * Real.pi / y) *
              ((|(m : ℝ)| + 1 / 2) * (Real.exp (Real.pi / (4 * y)) *
                Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2))) := by
            apply mul_le_mul_of_nonneg_left h2
            have : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
            positivity
      _ = u m := by
            dsimp [u]
            ring
  have hG0 : Summable (fun m : ℤ => G m (1 / 4)) := by
    simpa [G] using summable_spatial_values hy
  have hres := hasDerivAt_tsum_of_isPreconnected (u := u) (g := G) (g' := G')
    (t := t) (y₀ := (1 / 4 : ℝ)) hu isOpen_Ioo (isPreconnected_Ioo)
    hG hG'_bound (by constructor <;> norm_num) hG0 (by constructor <;> [exact hx0; exact hx1])
  have hfun : (fun z : ℝ => ∑' m : ℤ, G m z) = periodicGaussian1D y 0 :=
    funext fun z => by simp [G, periodicGaussian1D]
  rw [hfun] at hres
  exact hres

private lemma pi_y_ge_three_fifths {y : ℝ} (hy : (1 / 5 : ℝ) ≤ y) :
    (3 / 5 : ℝ) ≤ Real.pi * y := by
  have hy0 : 0 ≤ y := by linarith
  have h1 : (3 / 5 : ℝ) ≤ 3 * y := by linarith
  have h2 : 3 * y ≤ Real.pi * y := mul_le_mul_of_nonneg_right Real.pi_gt_three.le hy0
  linarith

private lemma exp_neg_le_of_taylor_sum {x b : ℝ} {N : ℕ} (hx : 0 ≤ x) (hb : 0 < b)
    (hsum : b⁻¹ ≤ ∑ i ∈ Finset.range N, x ^ i / ((i.factorial : ℕ) : ℝ)) :
    Real.exp (-x) ≤ b := by
  rw [Real.exp_neg]
  exact ((inv_le_inv₀ (Real.exp_pos x) (inv_pos.mpr hb)).mpr
    (hsum.trans (Real.sum_le_exp_of_nonneg hx N))).trans_eq (inv_inv b)

private lemma exp_neg_nat_le_half_pow (n : ℕ) :
    Real.exp (-(n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    norm_num at this ⊢
    linarith
  have h2n : (2 : ℝ) ^ n ≤ Real.exp ((n : ℝ)) := by
    calc
      (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2 n
      _ = Real.exp ((n : ℝ)) := by
            rw [← Real.exp_natCast_mul]
            congr 1
            norm_num
  have hpos : 0 < (2 : ℝ) ^ n := by positivity
  rw [Real.exp_neg, one_div, inv_pow]
  exact (inv_le_inv₀ (Real.exp_pos _) hpos).mpr h2n

private noncomputable def fourierTailTerm (y : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 2) ^ 2 * Real.exp (-Real.pi * y * (((k : ℝ) + 2) ^ 2 - 1))

private lemma fourierTailTerm_nonneg (y : ℝ) (k : ℕ) : 0 ≤ fourierTailTerm y k := by
  dsimp [fourierTailTerm]
  positivity

private lemma fourierTailTerm_le_of_exp_le {y : ℝ} (hy : (1 / 5 : ℝ) ≤ y)
    {k : ℕ} {c b : ℝ} (hc : c ≤ (3 / 5 : ℝ) * (((k : ℝ) + 2) ^ 2 - 1))
    (hexp : Real.exp (-c) ≤ b) :
    fourierTailTerm y k ≤ ((k : ℝ) + 2) ^ 2 * b := by
  have hfac : (0 : ℝ) ≤ ((k : ℝ) + 2) ^ 2 - 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have harg : c ≤ Real.pi * y * (((k : ℝ) + 2) ^ 2 - 1) :=
    hc.trans (mul_le_mul_of_nonneg_right (pi_y_ge_three_fifths hy) hfac)
  exact mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr (by linarith)).trans hexp) (sq_nonneg _)

private lemma fourierTailTerm_zero {y : ℝ} (hy : (1 / 5 : ℝ) ≤ y) :
    fourierTailTerm y 0 ≤ (8 / 11 : ℝ) := by
  have hexp : Real.exp (-(9 / 5 : ℝ)) ≤ 2 / 11 :=
    exp_neg_le_of_taylor_sum (N := 5) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ])
  have h := fourierTailTerm_le_of_exp_le hy (k := 0) (by norm_num) hexp
  norm_num at h ⊢
  linarith

private lemma fourierTailTerm_one {y : ℝ} (hy : (1 / 5 : ℝ) ≤ y) :
    fourierTailTerm y 1 ≤ (1 / 10 : ℝ) := by
  have hexp : Real.exp (-(24 / 5 : ℝ)) ≤ 1 / 90 :=
    exp_neg_le_of_taylor_sum (N := 7) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ])
  have h := fourierTailTerm_le_of_exp_le hy (k := 1) (by norm_num) hexp
  norm_num at h ⊢
  linarith

private lemma fourierTailTerm_two {y : ℝ} (hy : (1 / 5 : ℝ) ≤ y) :
    fourierTailTerm y 2 ≤ (1 / 50 : ℝ) := by
  have hexp : Real.exp (-(9 : ℝ)) ≤ 1 / 800 :=
    exp_neg_le_of_taylor_sum (N := 6) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ])
  have h := fourierTailTerm_le_of_exp_le hy (k := 2) (by norm_num) hexp
  norm_num at h ⊢
  linarith

private lemma fourierTailTerm_ge_three {y : ℝ} (hy : (1 / 5 : ℝ) ≤ y) {k : ℕ} (hk : 3 ≤ k) :
    fourierTailTerm y k ≤ (1 / 2 : ℝ) ^ (k + 2) := by
  let N : ℝ := (k : ℝ) + 2
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hN5 : (5 : ℝ) ≤ N := by dsimp [N]; linarith
  have hN0 : 0 ≤ N := by linarith
  have hpi := pi_y_ge_three_fifths hy
  have h24 : (24 : ℝ) ≤ N ^ 2 := by nlinarith
  have hN2_exp : N ^ 2 ≤ Real.exp N := by
    have hfac := Real.pow_div_factorial_le_exp (x := N) hN0 4
    have hf4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num
    rw [hf4] at hfac
    have hN4 : N ^ 2 ≤ N ^ 4 / 24 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 24)]
      nlinarith [sq_nonneg (N ^ 2)]
    exact le_trans hN4 hfac
  have hline : (2 * N) ≤ (3 / 5 : ℝ) * (N ^ 2 - 1) := by
    have hsq : 0 ≤ (N - 5) ^ 2 := sq_nonneg _
    nlinarith
  have hcN : 2 * N ≤ (Real.pi * y) * (N ^ 2 - 1) := by
    have hN2m1 : 0 ≤ N ^ 2 - 1 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hpi hN2m1
    linarith
  have hN_le : N ≤ (Real.pi * y) * (N ^ 2 - 1) - N := by linarith
  have hexp_le : Real.exp N ≤ Real.exp ((Real.pi * y) * (N ^ 2 - 1) - N) :=
    Real.exp_le_exp.mpr hN_le
  have hN2_exp2 : N ^ 2 ≤ Real.exp ((Real.pi * y) * (N ^ 2 - 1) - N) :=
    le_trans hN2_exp hexp_le
  have hstep : N ^ 2 * Real.exp (-(Real.pi * y) * (N ^ 2 - 1)) ≤ Real.exp (-N) := by
    calc
      N ^ 2 * Real.exp (-(Real.pi * y) * (N ^ 2 - 1))
          ≤ Real.exp ((Real.pi * y) * (N ^ 2 - 1) - N) *
              Real.exp (-(Real.pi * y) * (N ^ 2 - 1)) := by
                exact mul_le_mul_of_nonneg_right hN2_exp2 (Real.exp_pos _).le
      _ = Real.exp (-N) := by
            rw [← Real.exp_add]
            congr 1
            ring
  have hhalf := exp_neg_nat_le_half_pow (k + 2)
  have hNcast : N = ((k + 2 : ℕ) : ℝ) := by dsimp [N]; push_cast; ring
  have hfin : Real.exp (-N) ≤ (1 / 2 : ℝ) ^ (k + 2) := by
    rw [hNcast]
    exact hhalf
  have hsym : -(Real.pi * y) * (N ^ 2 - 1) = -Real.pi * y * (N ^ 2 - 1) := by ring
  dsimp [fourierTailTerm]
  rw [← hsym]
  exact le_trans hstep hfin

private lemma fourierTailTerm_le_geom {y : ℝ} (hy : (1 / 5 : ℝ) ≤ y) (k : ℕ) :
    fourierTailTerm y k ≤ 16 * (1 / 2 : ℝ) ^ k := by
  by_cases h0 : k = 0
  · subst k
    have := fourierTailTerm_zero hy
    norm_num
    linarith
  · by_cases h1 : k = 1
    · subst k
      have := fourierTailTerm_one hy
      norm_num
      linarith
    · by_cases h2 : k = 2
      · subst k
        have := fourierTailTerm_two hy
        norm_num
        linarith
      · have hk : 3 ≤ k := by omega
        have h := fourierTailTerm_ge_three hy hk
        refine le_trans h ?_
        have hpow : (1 / 2 : ℝ) ^ (k + 2) ≤ 16 * (1 / 2 : ℝ) ^ k := by
          rw [pow_add]
          have hpos : 0 < (1 / 2 : ℝ) ^ k := by positivity
          nlinarith
        exact hpow

private lemma summable_fourierTailTerm {y : ℝ} (hy : (1 / 5 : ℝ) ≤ y) :
    Summable (fourierTailTerm y) := by
  have hg : Summable (fun k : ℕ => 16 * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (16 : ℝ)
  refine Summable.of_nonneg_of_le (fourierTailTerm_nonneg y) ?_ hg
  intro k
  exact fourierTailTerm_le_geom hy k

private lemma fourierTail_bound {y : ℝ} (hy : (1 / 5 : ℝ) ≤ y) :
    (∑' k : ℕ, fourierTailTerm y k) ≤ 1 := by
  let m := fourierTailTerm y
  have hm_summ : Summable m := summable_fourierTailTerm hy
  have hsplit := Summable.sum_add_tsum_nat_add (f := m) (k := 3) hm_summ
  have htail : (∑' i : ℕ, m (i + 3)) ≤ (1 / 16 : ℝ) := by
    have hterm : ∀ i : ℕ, m (i + 3) ≤ (1 / 2 : ℝ) ^ (i + 5) := by
      intro i
      have h := fourierTailTerm_ge_three hy (by omega : 3 ≤ i + 3)
      have hexp : i + 3 + 2 = i + 5 := by omega
      simpa [m, hexp] using h
    have hm_shift : Summable (fun i : ℕ => m (i + 3)) :=
      hm_summ.comp_injective (fun i j h => by omega)
    have hg_shift : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 5)) := by
      have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((1 / 2 : ℝ) ^ 5)
      convert h using 1
      funext i
      rw [pow_add]
      ring
    have hle := Summable.tsum_le_tsum hterm hm_shift hg_shift
    have hgeom : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 5)) = (1 / 16 : ℝ) := by
      calc
        (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 5))
            = ∑' i : ℕ, (1 / 2 : ℝ) ^ 5 * (1 / 2 : ℝ) ^ i := by
                apply tsum_congr
                intro i
                rw [pow_add]
                ring
        _ = (1 / 2 : ℝ) ^ 5 * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := by rw [tsum_mul_left]
        _ = (1 / 2 : ℝ) ^ 5 * (1 - 1 / 2 : ℝ)⁻¹ := by
                rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = 1 / 16 := by norm_num
    rw [hgeom] at hle
    exact hle
  have hfin : (∑ i ∈ Finset.range 3, m i) ≤ (8 / 11 + 1 / 10 + 1 / 50 : ℝ) := by
    have hsum_eq : (∑ i ∈ Finset.range 3, m i) = m 0 + m 1 + m 2 := by
      simp [Finset.sum_range_succ, add_assoc]
    rw [hsum_eq]
    have h0 := fourierTailTerm_zero hy
    have h1 := fourierTailTerm_one hy
    have h2 := fourierTailTerm_two hy
    dsimp [m]
    linarith
  change (∑' k : ℕ, m k) ≤ 1
  rw [← hsplit]
  calc
    (∑ i ∈ Finset.range 3, m i) + (∑' i : ℕ, m (i + 3))
        ≤ (8 / 11 + 1 / 10 + 1 / 50 : ℝ) + (1 / 16 : ℝ) :=
          add_le_add hfin htail
    _ ≤ 1 := by norm_num


private lemma summable_spatial_H {y : ℝ} (hy : 0 < y) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    Summable (fun m : ℤ => (θ + (m : ℝ)) * Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y)) := by
  refine Summable.of_norm_bounded (summable_spatial_base hy) ?_
  intro m
  have h := spatial_deriv_abs_le hy hθ0 hθ1 m
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact h

private lemma summable_fourier_deriv {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    Summable (fun n : ℤ => -(2 * Real.pi * (n : ℝ)) * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
      Real.sin (2 * Real.pi * (n : ℝ) * θ)) := by
  have hc : -Real.pi * y < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hy
  have hbase : Summable (fun n : ℤ =>
      (2 * Real.pi) * (|(n : ℝ)| * Real.exp ((-Real.pi * y) * (n : ℝ) ^ 2))) :=
    (summable_abs_mul_exp_neg_sq hc).mul_left (2 * Real.pi)
  refine Summable.of_norm_bounded hbase ?_
  intro n
  rw [Real.norm_eq_abs]
  have hexp_pos : 0 < Real.exp (-Real.pi * y * (n : ℝ) ^ 2) := Real.exp_pos _
  calc
    |(-(2 * Real.pi * (n : ℝ))) * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
        Real.sin (2 * Real.pi * (n : ℝ) * θ)|
        = (2 * Real.pi) * |(n : ℝ)| * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
            |Real.sin (2 * Real.pi * (n : ℝ) * θ)| := by
          rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos hexp_pos,
            abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    _ ≤ (2 * Real.pi) * |(n : ℝ)| * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) * 1 := by
          exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
    _ = (2 * Real.pi) * (|(n : ℝ)| * Real.exp ((-Real.pi * y) * (n : ℝ) ^ 2)) := by ring

private lemma abs_sin_nat_mul_le {u : ℝ} (hu0 : 0 < u) (hu1 : u < Real.pi) (k : ℕ) :
    |Real.sin (((k + 1 : ℕ) : ℝ) * u)| ≤ ((k + 1 : ℕ) : ℝ) * Real.sin u := by
  induction k with
  | zero =>
      have h1 : (((0 + 1 : ℕ) : ℝ)) = 1 := by norm_num
      rw [h1, one_mul, one_mul, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hu0 hu1)]
  | succ k ih =>
      have hsinu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 hu1
      have harg : ((((k + 1) + 1 : ℕ) : ℝ)) * u = ((k + 1 : ℕ) : ℝ) * u + u := by
        push_cast
        ring
      rw [harg, Real.sin_add]
      calc
        |Real.sin (((k + 1 : ℕ) : ℝ) * u) * Real.cos u +
            Real.cos (((k + 1 : ℕ) : ℝ) * u) * Real.sin u|
            ≤ |Real.sin (((k + 1 : ℕ) : ℝ) * u) * Real.cos u| +
                |Real.cos (((k + 1 : ℕ) : ℝ) * u) * Real.sin u| := abs_add_le _ _
        _ = |Real.sin (((k + 1 : ℕ) : ℝ) * u)| * |Real.cos u| +
                |Real.cos (((k + 1 : ℕ) : ℝ) * u)| * |Real.sin u| := by rw [abs_mul, abs_mul]
        _ ≤ (((k + 1 : ℕ) : ℝ) * Real.sin u) * 1 + 1 * |Real.sin u| := by
              have h1 : |Real.sin (((k + 1 : ℕ) : ℝ) * u)| * |Real.cos u| ≤
                  (((k + 1 : ℕ) : ℝ) * Real.sin u) * 1 :=
                mul_le_mul ih (Real.abs_cos_le_one _) (abs_nonneg _)
                  (mul_nonneg (by positivity) hsinu.le)
              have h2 : |Real.cos (((k + 1 : ℕ) : ℝ) * u)| * |Real.sin u| ≤ 1 * |Real.sin u| :=
                mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
              exact add_le_add h1 h2
        _ = (((k + 1 + 1 : ℕ) : ℝ)) * Real.sin u := by
              rw [abs_of_pos hsinu]
              push_cast
              ring

private lemma deriv_pg1_nonpos_fourier {y : ℝ} (hy : (1 / 5 : ℝ) ≤ y) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    deriv (periodicGaussian1D y 0) θ ≤ 0 := by
  have hy0 : 0 < y := by linarith
  rw [(hasDerivAt_pg1_fourier hy0 θ).deriv]
  let f : ℤ → ℝ := fun n =>
    -(2 * Real.pi * (n : ℝ)) * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
      Real.sin (2 * Real.pi * (n : ℝ) * θ)
  let A : ℕ → ℝ := fun n =>
    ((n : ℝ) + 1) * Real.exp (-Real.pi * y * ((n : ℝ) + 1) ^ 2) *
      Real.sin (2 * Real.pi * ((n : ℝ) + 1) * θ)
  let u : ℝ := 2 * Real.pi * θ
  have hf_summ : Summable f := summable_fourier_deriv hy0 θ
  have hf1 : Summable (fun n : ℕ => f ((n : ℤ) + 1)) := summable_add_one hf_summ
  have hf2 : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) := summable_neg_add_one hf_summ
  have hsymm : ∀ n : ℕ, f (-((n : ℤ) + 1)) = f ((n : ℤ) + 1) := fun n => by
    dsimp [f]
    push_cast
    rw [neg_sq, show 2 * Real.pi * -((n : ℝ) + 1) * θ = -(2 * Real.pi * ((n : ℝ) + 1) * θ) by
      ring, Real.sin_neg]
    ring
  have hf_eq_A : ∀ n : ℕ, f ((n : ℤ) + 1) = -(2 * Real.pi) * A n := fun n => by
    dsimp [f, A]
    push_cast
    ring
  have hA_summ : Summable A := (hf1.mul_left (-(2 * Real.pi)⁻¹)).congr fun n => by
    rw [hf_eq_A n]
    field_simp [Real.pi_ne_zero]
  have hA1_summ : Summable (fun n : ℕ => A (n + 1)) := hA_summ.comp_injective Nat.succ_injective
  have hu0 : 0 < u := by positivity
  have hu1 : u < Real.pi := by dsimp [u]; nlinarith [Real.pi_pos]
  have hsinu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 hu1
  have hA_abs : ∀ n : ℕ, |A (n + 1)| ≤
      (Real.exp (-Real.pi * y) * Real.sin u) * fourierTailTerm y n := fun n => by
    have hsin := abs_sin_nat_mul_le hu0 hu1 (n + 1)
    rw [show (((n + 1 : ℕ) + 1 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring] at hsin
    have hnn : 0 ≤ ((n : ℝ) + 2) * Real.exp (-Real.pi * y * ((n : ℝ) + 2) ^ 2) := by positivity
    calc |A (n + 1)|
        = ((n : ℝ) + 2) * Real.exp (-Real.pi * y * ((n : ℝ) + 2) ^ 2) *
            |Real.sin (((n : ℝ) + 2) * u)| := by
          dsimp [A, u]
          push_cast
          rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring,
            show 2 * Real.pi * ((n : ℝ) + 2) * θ = ((n : ℝ) + 2) * (2 * Real.pi * θ) by ring,
            abs_mul, abs_of_nonneg hnn]
      _ ≤ ((n : ℝ) + 2) * Real.exp (-Real.pi * y * ((n : ℝ) + 2) ^ 2) *
            (((n : ℝ) + 2) * Real.sin u) := mul_le_mul_of_nonneg_left hsin hnn
      _ = (Real.exp (-Real.pi * y) * Real.sin u) * fourierTailTerm y n := by
          dsimp [fourierTailTerm]
          rw [show Real.exp (-Real.pi * y * ((n : ℝ) + 2) ^ 2) =
              Real.exp (-Real.pi * y) * Real.exp (-Real.pi * y * (((n : ℝ) + 2) ^ 2 - 1)) by
            rw [← Real.exp_add]; congr 1; ring]
          ring
  have hsum_abs_le : (∑' n : ℕ, |A (n + 1)|) ≤ Real.exp (-Real.pi * y) * Real.sin u := by
    calc (∑' n : ℕ, |A (n + 1)|)
        ≤ ∑' n : ℕ, (Real.exp (-Real.pi * y) * Real.sin u) * fourierTailTerm y n :=
          Summable.tsum_le_tsum hA_abs hA1_summ.abs ((summable_fourierTailTerm hy).mul_left _)
      _ = (Real.exp (-Real.pi * y) * Real.sin u) * ∑' n : ℕ, fourierTailTerm y n := tsum_mul_left
      _ ≤ (Real.exp (-Real.pi * y) * Real.sin u) * 1 :=
          mul_le_mul_of_nonneg_left (fourierTail_bound hy) (by positivity)
      _ = Real.exp (-Real.pi * y) * Real.sin u := mul_one _
  have hA1_lower : -(∑' n : ℕ, |A (n + 1)|) ≤ ∑' n : ℕ, A (n + 1) := by
    simpa [tsum_neg] using Summable.tsum_le_tsum (fun n => neg_abs_le (A (n + 1)))
      hA1_summ.abs.neg hA1_summ
  have hA_split : (∑' n : ℕ, A n) = Real.exp (-Real.pi * y) * Real.sin u + ∑' n : ℕ, A (n + 1) := by
    simpa [A, u] using (Summable.sum_add_tsum_nat_add (f := A) 1 hA_summ).symm
  have hsum_f : (∑' n : ℤ, f n) = -(4 * Real.pi) * ∑' n : ℕ, A n := by
    rw [tsum_of_add_one_of_neg_add_one hf1 hf2, show f 0 = 0 by simp [f], tsum_congr hsymm,
      tsum_congr hf_eq_A, tsum_mul_left]
    ring
  change (∑' n : ℤ, f n) ≤ 0
  rw [hsum_f]
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) (by linarith)

private lemma hasDerivAt_G (y u : ℝ) :
    HasDerivAt (fun u : ℝ => u * Real.exp (-Real.pi * u ^ 2 / y))
      ((1 - 2 * Real.pi * u ^ 2 / y) * Real.exp (-Real.pi * u ^ 2 / y)) u := by
  have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u)
  have harg : HasDerivAt (fun u : ℝ => -Real.pi * u ^ 2 / y)
      (-Real.pi * (2 * u) / y) u := by
    simpa using ((hsq.const_mul (-Real.pi)).div_const y)
  have hexp := harg.exp
  have hmul := (hasDerivAt_id u).mul hexp
  have hder_eq : (1 * Real.exp (-Real.pi * u ^ 2 / y) +
      u * (Real.exp (-Real.pi * u ^ 2 / y) * (-Real.pi * (2 * u) / y))) =
      (1 - 2 * Real.pi * u ^ 2 / y) * Real.exp (-Real.pi * u ^ 2 / y) := by
    ring
  rw [← hder_eq]
  exact hmul

private lemma G_antitone {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 5) :
    AntitoneOn (fun u : ℝ => u * Real.exp (-Real.pi * u ^ 2 / y)) (Set.Ici (1 / 5)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact (continuous_id.mul (Real.continuous_exp.comp (by continuity))).continuousOn
  · intro u hu
    rw [interior_Ici] at hu
    exact (hasDerivAt_G y u).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    rw [(hasDerivAt_G y u).deriv]
    have hu_ge : (1 / 5 : ℝ) < u := hu
    have hyinv : (5 : ℝ) < y⁻¹ := by
      have h := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 5) hy0).mpr hy1
      norm_num at h
      exact h
    have hu2 : (1 / 25 : ℝ) < u ^ 2 := by nlinarith
    have hdiv : (1 / 5 : ℝ) < u ^ 2 / y := by
      rw [div_eq_mul_inv]
      have h1 : (1 / 25 : ℝ) * 5 < u ^ 2 * 5 :=
        mul_lt_mul_of_pos_right hu2 (by norm_num)
      have h2 : u ^ 2 * 5 < u ^ 2 * y⁻¹ :=
        mul_lt_mul_of_pos_left hyinv (by positivity)
      calc (1 / 5 : ℝ) = (1 / 25 : ℝ) * 5 := by norm_num
        _ < u ^ 2 * 5 := h1
        _ < u ^ 2 * y⁻¹ := h2
    have harg : (1 : ℝ) < 2 * Real.pi * u ^ 2 / y := by
      have h1 : 2 * Real.pi * u ^ 2 / y = 2 * Real.pi * (u ^ 2 / y) := by
        field_simp [hy0.ne']
      rw [h1]
      have h2 : (3 : ℝ) * (1 / 5) < Real.pi * (1 / 5) :=
        mul_lt_mul_of_pos_right Real.pi_gt_three (by norm_num)
      have h3 : Real.pi * (1 / 5) < Real.pi * (u ^ 2 / y) :=
        mul_lt_mul_of_pos_left hdiv Real.pi_pos
      nlinarith [h2, h3]
    have hexp_pos : 0 < Real.exp (-Real.pi * u ^ 2 / y) := Real.exp_pos _
    have : 1 - 2 * Real.pi * u ^ 2 / y ≤ 0 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg this hexp_pos.le

private lemma deriv_pg1_spatial_eq_neg_mul {y θ : ℝ} (hy0 : 0 < y) (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) :
    deriv (periodicGaussian1D y 0) θ =
      -((Real.sqrt y)⁻¹ * (2 * Real.pi / y)) *
        ∑' m : ℤ, (θ + (m : ℝ)) * Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y) := by
  rw [(hasDerivAt_pg1_spatial hy0 hθ0 hθ1).deriv, ← tsum_mul_left]
  exact tsum_congr fun _ => by ring

private lemma three_lt_pi_div_five_y {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 5) :
    (3 : ℝ) < Real.pi / (5 * y) := by
  rw [lt_div_iff₀ (by linarith)]
  nlinarith [Real.pi_gt_three, hy1]

private lemma deriv_pg1_nonpos_spatial_large_theta {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 5)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) (hθ_ge : (1 / 5 : ℝ) ≤ θ) :
    deriv (periodicGaussian1D y 0) θ ≤ 0 := by
  have hG_anti := G_antitone hy0 hy1
  let H : ℤ → ℝ := fun m => (θ + (m : ℝ)) * Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y)
  have hH_summ : Summable H := summable_spatial_H hy0 hθ0 hθ1
  have hnat := (summable_int_iff_summable_nat_and_neg.mp hH_summ).1
  have hH_neg_summ : Summable (fun k : ℕ => H (-((k : ℤ) + 1))) := summable_neg_add_one hH_summ
  rw [deriv_pg1_spatial_eq_neg_mul hy0 hθ0 hθ1]
  have hpair : (∑' m : ℤ, H m) = ∑' k : ℕ, (H (k : ℤ) + H (-((k : ℤ) + 1))) := by
    rw [tsum_of_nat_of_neg_add_one hnat hH_neg_summ, ← hnat.tsum_add hH_neg_summ]
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ H (k : ℤ) + H (-((k : ℤ) + 1)) := fun k => by
    have h1 : H (k : ℤ) = ((k : ℝ) + θ) * Real.exp (-Real.pi * ((k : ℝ) + θ) ^ 2 / y) := by
      dsimp [H]; push_cast; rw [show θ + (k : ℝ) = (k : ℝ) + θ by ring]
    have h2 : H (-((k : ℤ) + 1)) =
        -(((k : ℝ) + 1 - θ) * Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y)) := by
      dsimp [H]; push_cast
      rw [show θ + -((k : ℝ) + 1) = -((k : ℝ) + 1 - θ) by ring, neg_sq]; ring
    rw [h1, h2]
    have hle := hG_anti
      (show (1 / 5 : ℝ) ≤ (k : ℝ) + θ by linarith [Nat.cast_nonneg (α := ℝ) k])
      (show (1 / 5 : ℝ) ≤ (k : ℝ) + 1 - θ by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by linarith)
    dsimp at hle
    linarith
  rw [hpair]
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg y)) (by positivity)))
    (tsum_nonneg hterm_nonneg)

private lemma spatial_pair_bound {y θ : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 5)
    (hθ0 : 0 < θ) (hθ_le : θ ≤ 1 / 5) (k : ℕ) :
    (((k : ℝ) + 1 - θ) * Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y) -
      ((k : ℝ) + 1 + θ) * Real.exp (-Real.pi * ((k : ℝ) + 1 + θ) ^ 2 / y)) ≤
    (θ * Real.exp (-Real.pi * θ ^ 2 / y) * 20) *
      (Real.exp (-2 * (Real.pi / (5 * y)))) ^ (k + 1) := by
  let m : ℝ := (k : ℝ) + 1
  let t : ℝ := Real.pi / (5 * y)
  let r : ℝ := Real.exp (-2 * t)
  let u : ℝ := m ^ 2 * t
  have hm1 : 1 ≤ m := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have ht3 : 3 < t := three_lt_pi_div_five_y hy0 hy1
  have hGdiff : (m - θ) * Real.exp (-Real.pi * (m - θ) ^ 2 / y) -
      (m + θ) * Real.exp (-Real.pi * (m + θ) ^ 2 / y) ≤
      (m - θ) * Real.exp (-Real.pi * (m - θ) ^ 2 / y) *
        (1 - Real.exp (-(4 * Real.pi * m * θ / y))) := by
    rw [show Real.exp (-Real.pi * (m + θ) ^ 2 / y) =
        Real.exp (-Real.pi * (m - θ) ^ 2 / y) * Real.exp (-(4 * Real.pi * m * θ / y)) by
      rw [← Real.exp_add]
      congr 1
      field_simp [hy0.ne']
      ring]
    have hprod_pos : 0 < Real.exp (-Real.pi * (m - θ) ^ 2 / y) *
        Real.exp (-(4 * Real.pi * m * θ / y)) := by positivity
    nlinarith
  have hexp_ge : Real.exp (-Real.pi * ((m - θ) ^ 2 - θ ^ 2) / y) ≤ Real.exp (-3 * u) := by
    refine Real.exp_le_exp.mpr ?_
    have hge2 : (3 / 5 : ℝ) * m ^ 2 ≤ (m - θ) ^ 2 - θ ^ 2 := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ m) (by linarith : 0 ≤ m - 5 * θ)]
    have h1 := mul_le_mul_of_nonneg_left hge2 (div_pos Real.pi_pos hy0).le
    have hEq1 : -Real.pi * ((m - θ) ^ 2 - θ ^ 2) / y =
        -((Real.pi / y) * ((m - θ) ^ 2 - θ ^ 2)) := by
      field_simp [hy0.ne']
    have hEq2 : -3 * u = -((Real.pi / y) * ((3 / 5) * m ^ 2)) := by
      dsimp [u, t]
      field_simp [hy0.ne']
    linarith
  have hcm : (4 * Real.pi * m ^ 2 / y) * Real.exp (-Real.pi * ((m - θ) ^ 2 - θ ^ 2) / y) ≤
      20 * r ^ (k + 1) := by
    have hgeom : u * Real.exp (-u) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
      linarith [Real.add_one_le_exp u]
    have hexp_m : Real.exp (-2 * u) ≤ r ^ (k + 1) := by
      rw [show r ^ (k + 1) = Real.exp (-2 * (m * t)) by
        dsimp [r, m]
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring]
      refine Real.exp_le_exp.mpr ?_
      dsimp [u]
      nlinarith [ht3, sq_nonneg (m - 1)]
    calc (4 * Real.pi * m ^ 2 / y) * Real.exp (-Real.pi * ((m - θ) ^ 2 - θ ^ 2) / y)
        ≤ (20 * u) * Real.exp (-3 * u) := by
          rw [show 4 * Real.pi * m ^ 2 / y = 20 * u by
            dsimp [u, t]
            field_simp [hy0.ne']
            ring]
          exact mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ = 20 * ((u * Real.exp (-u)) * Real.exp (-2 * u)) := by
          rw [show -3 * u = -u + -2 * u by ring, Real.exp_add]
          ring
      _ ≤ 20 * (1 * r ^ (k + 1)) := by gcongr
      _ = 20 * r ^ (k + 1) := by ring
  calc (m - θ) * Real.exp (-Real.pi * (m - θ) ^ 2 / y) -
        (m + θ) * Real.exp (-Real.pi * (m + θ) ^ 2 / y)
      ≤ (m - θ) * Real.exp (-Real.pi * (m - θ) ^ 2 / y) *
          (4 * Real.pi * m * θ / y) := hGdiff.trans <| mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (-(4 * Real.pi * m * θ / y))])
        (mul_nonneg (by linarith) (Real.exp_pos _).le)
    _ ≤ m * Real.exp (-Real.pi * (m - θ) ^ 2 / y) * (4 * Real.pi * m * θ / y) := by
        gcongr
        linarith
    _ = θ * Real.exp (-Real.pi * θ ^ 2 / y) *
          ((4 * Real.pi * m ^ 2 / y) * Real.exp (-Real.pi * ((m - θ) ^ 2 - θ ^ 2) / y)) := by
        rw [show Real.exp (-Real.pi * (m - θ) ^ 2 / y) =
            Real.exp (-Real.pi * θ ^ 2 / y) * Real.exp (-Real.pi * ((m - θ) ^ 2 - θ ^ 2) / y) by
          rw [← Real.exp_add]
          congr 1
          field_simp [hy0.ne']
          ring]
        ring
    _ ≤ θ * Real.exp (-Real.pi * θ ^ 2 / y) * (20 * r ^ (k + 1)) := by gcongr
    _ = (θ * Real.exp (-Real.pi * θ ^ 2 / y) * 20) * r ^ (k + 1) := by ring

private lemma deriv_pg1_nonpos_spatial_small_theta {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 5)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) (hθ_le : θ ≤ 1 / 5) :
    deriv (periodicGaussian1D y 0) θ ≤ 0 := by
  have hG_anti := G_antitone hy0 hy1
  let H : ℤ → ℝ := fun m => (θ + (m : ℝ)) * Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y)
  have hH_summ : Summable H := summable_spatial_H hy0 hθ0 hθ1
  have hH1_summ : Summable (fun k : ℕ => H ((k : ℤ) + 1)) := summable_add_one hH_summ
  have hH_neg_summ : Summable (fun k : ℕ => H (-((k : ℤ) + 1))) := summable_neg_add_one hH_summ
  rw [deriv_pg1_spatial_eq_neg_mul hy0 hθ0 hθ1]
  let S : ℕ → ℝ := fun k =>
    (((k : ℝ) + 1 - θ) * Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y)) -
    (((k : ℝ) + 1 + θ) * Real.exp (-Real.pi * ((k : ℝ) + 1 + θ) ^ 2 / y))
  have hpair_eq : ∀ k : ℕ, H ((k : ℤ) + 1) + H (-((k : ℤ) + 1)) = -(S k) := fun k => by
    dsimp [H, S]
    push_cast
    rw [show θ + -((k : ℝ) + 1) = -((k : ℝ) + 1 - θ) by ring, neg_sq,
      show θ + ((k : ℝ) + 1) = (k : ℝ) + 1 + θ by ring]
    ring
  have htsum_H : (∑' m : ℤ, H m) = θ * Real.exp (-Real.pi * θ ^ 2 / y) - ∑' k : ℕ, S k := by
    rw [tsum_of_add_one_of_neg_add_one hH1_summ hH_neg_summ,
      show H 0 = θ * Real.exp (-Real.pi * θ ^ 2 / y) by simp [H]]
    have hcomb : (∑' k : ℕ, H ((k : ℤ) + 1)) + (∑' k : ℕ, H (-((k : ℤ) + 1))) =
        -(∑' k : ℕ, S k) := by
      rw [← Summable.tsum_add hH1_summ hH_neg_summ, tsum_congr hpair_eq, tsum_neg]
    linarith
  have hS_nonneg : ∀ k : ℕ, 0 ≤ S k := fun k => by
    have hle := hG_anti
      (show (1 / 5 : ℝ) ≤ (k : ℝ) + 1 - θ by linarith [Nat.cast_nonneg (α := ℝ) k])
      (show (1 / 5 : ℝ) ≤ (k : ℝ) + 1 + θ by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by linarith)
    dsimp [S] at hle ⊢
    linarith
  let r : ℝ := Real.exp (-2 * (Real.pi / (5 * y)))
  have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
  have hr_le : r ≤ 1 / 64 := by
    calc r ≤ Real.exp (-(6 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith [three_lt_pi_div_five_y hy0 hy1])
      _ ≤ (1 / 2 : ℝ) ^ 6 := by simpa using exp_neg_nat_le_half_pow 6
      _ = 1 / 64 := by norm_num
  have hr_lt1 : r < 1 := lt_of_le_of_lt hr_le (by norm_num)
  have hB_summ : Summable (fun k : ℕ =>
      (θ * Real.exp (-Real.pi * θ ^ 2 / y) * 20) * r ^ (k + 1)) :=
    (((summable_geometric_of_lt_one hr_nonneg hr_lt1).mul_left r).congr
      fun k => (pow_succ' r k).symm).mul_left _
  have hS_le : ∀ k : ℕ, S k ≤ (θ * Real.exp (-Real.pi * θ ^ 2 / y) * 20) * r ^ (k + 1) :=
    fun k => by simpa [S, r] using spatial_pair_bound hy0 hy1 hθ0 hθ_le k
  have hS_bound : (∑' k : ℕ, S k) ≤ θ * Real.exp (-Real.pi * θ ^ 2 / y) := by
    have hsum_r : (∑' k : ℕ, r ^ (k + 1)) = r * (1 - r)⁻¹ := by
      rw [show (fun k : ℕ => r ^ (k + 1)) = fun k => r * r ^ k from funext fun k => pow_succ' r k,
        tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt1]
    have h20 : 20 * (r * (1 - r)⁻¹) ≤ 1 := by
      rw [show 20 * (r * (1 - r)⁻¹) = (20 * r) / (1 - r) by ring, div_le_one (by linarith)]
      linarith
    calc (∑' k : ℕ, S k)
        ≤ ∑' k : ℕ, (θ * Real.exp (-Real.pi * θ ^ 2 / y) * 20) * r ^ (k + 1) :=
          Summable.tsum_le_tsum hS_le (Summable.of_nonneg_of_le hS_nonneg hS_le hB_summ) hB_summ
      _ = θ * Real.exp (-Real.pi * θ ^ 2 / y) * (20 * (r * (1 - r)⁻¹)) := by
          rw [tsum_mul_left, hsum_r]
          ring
      _ ≤ θ * Real.exp (-Real.pi * θ ^ 2 / y) * 1 := mul_le_mul_of_nonneg_left h20 (by positivity)
      _ = θ * Real.exp (-Real.pi * θ ^ 2 / y) := mul_one _
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg y)) (by positivity)))
    (by linarith [htsum_H, hS_bound])

private lemma deriv_pg1_nonpos_spatial {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 5)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    deriv (periodicGaussian1D y 0) θ ≤ 0 := by
  by_cases hθ_ge : (1 / 5 : ℝ) ≤ θ
  · exact deriv_pg1_nonpos_spatial_large_theta hy0 hy1 hθ0 hθ1 hθ_ge
  · exact deriv_pg1_nonpos_spatial_small_theta hy0 hy1 hθ0 hθ1 (le_of_not_ge hθ_ge)

/-- For every variance `y > 0`, the centered 1D periodized Gaussian `periodicGaussian1D y 0`
is antitone on `[0, 1 / 2]`. -/
theorem periodicGaussian1D_antitone_Icc {y : ℝ} (hy : 0 < y) :
    AntitoneOn (periodicGaussian1D y 0) (Set.Icc 0 (1 / 2)) := by
  by_cases hy_ge : (1 / 5 : ℝ) ≤ y
  · refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
      (continuous_periodicGaussian1D_zero hy).continuousOn
      (fun θ _ => (hasDerivAt_pg1_fourier hy θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ => ?_)
    have hθ' : θ ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa [interior_Icc] using hθ
    exact deriv_pg1_nonpos_fourier hy_ge hθ'.1 hθ'.2
  · have hy_lt : y < 1 / 5 := lt_of_not_ge hy_ge
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
      (continuous_periodicGaussian1D_zero hy).continuousOn
      (fun θ hθ => ?_) (fun θ hθ => ?_)
    · have hθ' : θ ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa [interior_Icc] using hθ
      exact (hasDerivAt_pg1_spatial hy hθ'.1 hθ'.2).differentiableAt.differentiableWithinAt
    · have hθ' : θ ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa [interior_Icc] using hθ
      exact deriv_pg1_nonpos_spatial hy hy_lt hθ'.1 hθ'.2

end Cslib.Analysis.Fourier.WeightedLpGaussian
