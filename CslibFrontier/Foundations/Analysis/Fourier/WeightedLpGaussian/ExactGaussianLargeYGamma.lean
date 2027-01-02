/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.WeightedLpGaussian.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Gamma Lower Bound for Large-Variance Periodic Gaussians

Establishes the quantitative lower bound `gamma_lower_two_rpow_mul` for `lpGaussianConst p`
on `0 < p < 1`, used to prove the sharp `lpGaussianConst p` weighted-`L^p` bound for 1D
periodized Gaussians at variance `y ≥ 5 / 4`.

## Main results

* `Cslib.Analysis.Fourier.WeightedLpGaussian.gamma_lower_two_rpow_mul`: lower bound comparing
  `lpGaussianConst p` against `2 ^ (1 - p) / p` plus cosine-moment margins.

## References

Original elementary calculus derivation built on Mathlib's Gamma and digamma libraries.
-/

public section

noncomputable section

open Real MeasureTheory Set Filter BigOperators Complex
open scoped Real Nat Topology

namespace Cslib.Analysis.Fourier.WeightedLpGaussian

private lemma antitoneOn_Ioo_of_hasDerivAt_nonpos {a b : ℝ}
    {f g : ℝ → ℝ} (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (hsign : ∀ x ∈ Ioo a b, g x ≤ 0) : AntitoneOn f (Ioo a b) := by
  have hcont : ContinuousOn f (Ioo a b) := by
    intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Ioo a b)) := by
    intro x hx
    have hx' : x ∈ Ioo a b := by simpa [interior_Ioo] using hx
    exact (hderiv x hx').differentiableAt.differentiableWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Ioo a b) hcont hdiff
  intro x hx
  have hx' : x ∈ Ioo a b := by simpa [interior_Ioo] using hx
  rw [(hderiv x hx').deriv]
  exact hsign x hx'

/-! ## Sharp eighth-order Taylor upper bound for cosine -/

private lemma hasDerivAt_poly4 (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24) (-x + x ^ 3 / 6) x := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-x) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)
    convert h using 1
    ring
  have h2 : HasDerivAt (fun y : ℝ => y ^ 4 / 24) (x ^ 3 / 6) x := by
    have h := (hasDerivAt_pow 4 x).div_const 24
    convert h using 1
    ring
  have h := h1.add h2
  convert h using 1

private lemma hasDerivAt_odd5 (x : ℝ) :
    HasDerivAt (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120) (1 - x ^ 2 / 2 + x ^ 4 / 24) x := by
  have h1 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6) (1 - x ^ 2 / 2) x := by
    have h := (hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)
    convert h using 1
    · funext y
      simp only [id_eq, Pi.sub_apply, div_eq_mul_inv]
    · ring
  have h2 : HasDerivAt (fun y : ℝ => y ^ 5 / 120) (x ^ 4 / 24) x := by
    have h := (hasDerivAt_pow 5 x).div_const 120
    convert h using 1
    ring
  have h := h1.add h2
  convert h using 1

private lemma hasDerivAt_poly6 (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720)
      (-x + x ^ 3 / 6 - x ^ 5 / 120) x := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24)
      (-x + x ^ 3 / 6) x := hasDerivAt_poly4 x
  have h2 : HasDerivAt (fun y : ℝ => y ^ 6 / 720) (x ^ 5 / 120) x := by
    have h := (hasDerivAt_pow 6 x).div_const 720
    convert h using 1
    ring
  have h := h1.sub h2
  convert h using 1

private lemma hasDerivAt_odd7 (x : ℝ) :
    HasDerivAt (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040)
      (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) x := by
  have h1 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120)
      (1 - x ^ 2 / 2 + x ^ 4 / 24) x := hasDerivAt_odd5 x
  have h2 : HasDerivAt (fun y : ℝ => y ^ 7 / 5040) (x ^ 6 / 720) x := by
    have h := (hasDerivAt_pow 7 x).div_const 5040
    convert h using 1
    ring
  have h := h1.sub h2
  convert h using 1

private lemma hasDerivAt_poly8 (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320)
      (-x + x ^ 3 / 6 - x ^ 5 / 120 + x ^ 7 / 5040) x := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720)
      (-x + x ^ 3 / 6 - x ^ 5 / 120) x := hasDerivAt_poly6 x
  have h2 : HasDerivAt (fun y : ℝ => y ^ 8 / 40320) (x ^ 7 / 5040) x := by
    have h := (hasDerivAt_pow 8 x).div_const 40320
    convert h using 1
    ring
  have h := h1.add h2
  convert h using 1

private lemma cos_le_poly8 {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ π) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  have hpi : 0 < π := Real.pi_pos
  have mono0 : ∀ {f g : ℝ → ℝ}, ContinuousOn f (Icc 0 π) →
      (∀ x ∈ Ioo 0 π, HasDerivAt f (g x) x) → (∀ x ∈ Ioo 0 π, 0 ≤ g x) → f 0 = 0 →
      ∀ u ∈ Icc (0 : ℝ) π, 0 ≤ f u := by
    intro f g hf hd hg h0 u hu
    have hm : MonotoneOn f (Icc 0 π) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 π) hf
        (fun x hx =>
          (hd x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hx' : x ∈ Ioo 0 π := by simpa [interior_Icc] using hx
          rw [(hd x hx').deriv]; exact hg x hx')
    linarith [hm ⟨le_rfl, hpi.le⟩ hu hu.1]
  have h4 : ∀ u ∈ Icc (0 : ℝ) π, 0 ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u :=
    mono0 (by fun_prop) (fun x _ => (hasDerivAt_poly4 x).sub (Real.hasDerivAt_cos x))
      (fun x hx => by linarith [Real.sin_ge_sub_cube hx.1.le]) (by norm_num)
  have h5 : ∀ u ∈ Icc (0 : ℝ) π, 0 ≤ u - u ^ 3 / 6 + u ^ 5 / 120 - Real.sin u :=
    mono0 (by fun_prop) (fun x _ => (hasDerivAt_odd5 x).sub (Real.hasDerivAt_sin x))
      (fun x hx => by linarith [h4 x ⟨hx.1.le, hx.2.le⟩]) (by norm_num)
  have h6 : ∀ u ∈ Icc (0 : ℝ) π, 0 ≤ Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) :=
    mono0 (by fun_prop) (fun x _ => (Real.hasDerivAt_cos x).sub (hasDerivAt_poly6 x))
      (fun x hx => by linarith [h5 x ⟨hx.1.le, hx.2.le⟩]) (by norm_num)
  have h7 : ∀ u ∈ Icc (0 : ℝ) π,
      0 ≤ Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040) :=
    mono0 (by fun_prop) (fun x _ => (Real.hasDerivAt_sin x).sub (hasDerivAt_odd7 x))
      (fun x hx => by linarith [h6 x ⟨hx.1.le, hx.2.le⟩]) (by norm_num)
  have h8 : ∀ u ∈ Icc (0 : ℝ) π,
      0 ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - Real.cos u :=
    mono0 (by fun_prop) (fun x _ => (hasDerivAt_poly8 x).sub (Real.hasDerivAt_cos x))
      (fun x hx => by linarith [h7 x ⟨hx.1.le, hx.2.le⟩]) (by norm_num)
  linarith [h8 t ⟨ht0, htpi⟩]

private lemma sin_sq_lower_taylor {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ π / 2) :
    u ^ 2 * (1 - u ^ 2 / 3 + 2 / 45 * u ^ 4 - (1 / 315 : ℝ) * u ^ 6) ≤
      Real.sin u ^ 2 := by
  have hcos := cos_le_poly8 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hu0)
    (by linarith [hu, Real.pi_pos])
  rw [Real.sin_sq_eq_half_sub]
  have hpoly :
      1 / 2 - (1 - (2 * u) ^ 2 / 2 + (2 * u) ^ 4 / 24 - (2 * u) ^ 6 / 720 +
        (2 * u) ^ 8 / 40320) / 2 =
      u ^ 2 - u ^ 4 / 3 + 2 / 45 * u ^ 6 - (1 / 315 : ℝ) * u ^ 8 := by
    ring
  have hbound :
      u ^ 2 - u ^ 4 / 3 + 2 / 45 * u ^ 6 - (1 / 315 : ℝ) * u ^ 8 ≤
        1 / 2 - Real.cos (2 * u) / 2 := by
    nlinarith [hcos, hpoly]
  have hleft :
      u ^ 2 * (1 - u ^ 2 / 3 + 2 / 45 * u ^ 4 - (1 / 315 : ℝ) * u ^ 6) =
        u ^ 2 - u ^ 4 / 3 + 2 / 45 * u ^ 6 - (1 / 315 : ℝ) * u ^ 8 := by
    ring
  linarith

private lemma inv_sin_sq_sub_inv_sq_le {u : ℝ} (hu0 : 0 < u) (hu : u ≤ π / 2) :
    1 / Real.sin u ^ 2 - 1 / u ^ 2 ≤ (1 / 3 : ℝ) + u ^ 2 / 9 := by
  set w : ℝ := u ^ 2 with hwdef
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hwpos : 0 < w := by dsimp [w]; positivity
  have hwlt : w < 2.468 := by
    dsimp [w]
    nlinarith [Real.pi_pos, Real.pi_lt_d4, hu]
  let A : ℝ := 1 - u ^ 2 / 3 + 2 / 45 * u ^ 4 - (1 / 315 : ℝ) * u ^ 6
  let Aw : ℝ := 1 - w / 3 + 2 / 45 * w ^ 2 - (1 / 315 : ℝ) * w ^ 3
  have hAw : A = Aw := by
    dsimp [A, Aw, w]
    ring
  have hAwpos : 0 < Aw := by
    have h1 : 0 < 1 - w / 3 := by linarith
    have h2 : 0 ≤ w ^ 2 * (2 / 45 - w / 315) := by
      apply mul_nonneg (sq_nonneg w)
      nlinarith
    have hAeq : Aw = (1 - w / 3) + w ^ 2 * (2 / 45 - w / 315) := by
      dsimp [Aw]; ring
    linarith
  have hApos : 0 < A := by rwa [hAw]
  have hsin_lower : u ^ 2 * A ≤ Real.sin u ^ 2 := by
    dsimp [A]
    exact sin_sq_lower_taylor hu0.le hu
  have hUpos : 0 < u ^ 2 * A := mul_pos (sq_pos_of_pos hu0) hApos
  have hinv : 1 / Real.sin u ^ 2 ≤ 1 / (u ^ 2 * A) :=
    one_div_le_one_div_of_le hUpos hsin_lower
  have hpoly_nonneg : 0 ≤ 126 - 72 * w + 11 * w ^ 2 - w ^ 3 := by
    have hquad : 0 ≤ w ^ 2 - (853 / 100 : ℝ) * w + 5093 / 100 := by
      nlinarith [sq_nonneg (w - 853 / 200)]
    have hlin : 0 ≤ (247 / 100 : ℝ) - w := by linarith
    have hconst : 0 ≤ (2029 / 10000 : ℝ) - (9 / 10000 : ℝ) * w := by linarith
    have hprod : 0 ≤ ((247 / 100 : ℝ) - w) *
        (w ^ 2 - (853 / 100 : ℝ) * w + 5093 / 100) :=
      mul_nonneg hlin hquad
    have hid : 126 - 72 * w + 11 * w ^ 2 - w ^ 3 =
        ((247 / 100 : ℝ) - w) * (w ^ 2 - (853 / 100 : ℝ) * w + 5093 / 100) +
          ((2029 / 10000 : ℝ) - (9 / 10000 : ℝ) * w) := by
      ring
    linarith
  have hAB : A * (1 + w / 3 + w ^ 2 / 9) - 1 =
      w ^ 2 * (126 - 72 * w + 11 * w ^ 2 - w ^ 3) / 2835 := by
    rw [hAw]
    dsimp [Aw]
    field_simp
    ring
  have hprod : 1 ≤ A * (1 + w / 3 + w ^ 2 / 9) := by
    have hw2 : 0 ≤ w ^ 2 * (126 - 72 * w + 11 * w ^ 2 - w ^ 3) / 2835 := by
      positivity
    linarith
  have hratio : (1 - A) / A ≤ w / 3 + w ^ 2 / 9 := by
    rw [div_le_iff₀ hApos]
    have := hprod
    nlinarith
  have hcalc : 1 / (u ^ 2 * A) - 1 / u ^ 2 = (1 - A) / A / w := by
    dsimp [w]
    field_simp [hu0.ne', hApos.ne']
  have hdiv : (1 - A) / A / w ≤ (1 / 3 : ℝ) + u ^ 2 / 9 := by
    rw [div_le_iff₀ hwpos]
    have hrew : ((1 / 3 : ℝ) + u ^ 2 / 9) * w = w / 3 + w ^ 2 / 9 := by
      dsimp [w]; ring
    rw [hrew]
    exact hratio
  calc
    1 / Real.sin u ^ 2 - 1 / u ^ 2
        ≤ 1 / (u ^ 2 * A) - 1 / u ^ 2 := by linarith
    _ = (1 - A) / A / w := hcalc
    _ ≤ (1 / 3 : ℝ) + u ^ 2 / 9 := hdiv

/-! ## The auxiliary one-variable secondary bound -/

private def gammaA : ℝ := 369 / 100
private def gammaB : ℝ := 108241 / 10000

private def gBound (x : ℝ) : ℝ :=
  gammaA + gammaB * x ^ 2 - 1 / (1 - x) ^ 2 - 1 / (2 - x) ^ 2 - 1 / x

private def gBoundDeriv (x : ℝ) : ℝ :=
  2 * gammaB * x - 2 / (1 - x) ^ 3 - 2 / (2 - x) ^ 3 + 1 / x ^ 2

private def gBoundDeriv2 (x : ℝ) : ℝ :=
  2 * gammaB - 6 / (1 - x) ^ 4 - 6 / (2 - x) ^ 4 - 2 / x ^ 3

private lemma hasDerivAt_const_div_sq_sub (a c x : ℝ) (hx : a - x ≠ 0) :
    HasDerivAt (fun y : ℝ => c / (a - y) ^ 2) (2 * c / (a - x) ^ 3) x := by
  have hlin : HasDerivAt (fun y : ℝ => a - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub a
  have hden : HasDerivAt (fun y : ℝ => (a - y) ^ 2) (-(2 * (a - x))) x := by
    have h := hlin.pow 2
    convert h using 1
    ring
  have hdiv := (hasDerivAt_const x c).div hden (pow_ne_zero 2 hx)
  convert hdiv using 1
  field_simp [hx]
  ring

private lemma hasDerivAt_const_div_cube_sub (a c x : ℝ) (hx : a - x ≠ 0) :
    HasDerivAt (fun y : ℝ => c / (a - y) ^ 3) (3 * c / (a - x) ^ 4) x := by
  have hlin : HasDerivAt (fun y : ℝ => a - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub a
  have hden : HasDerivAt (fun y : ℝ => (a - y) ^ 3) (-(3 * (a - x) ^ 2)) x := by
    have h := hlin.pow 3
    convert h using 1
    ring
  have hdiv := (hasDerivAt_const x c).div hden (pow_ne_zero 3 hx)
  convert hdiv using 1
  field_simp [hx]
  ring

private lemma hasDerivAt_gBound {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt gBound (gBoundDeriv x) x := by
  have hq : HasDerivAt (fun y : ℝ => gammaB * y ^ 2) (2 * gammaB * x) x := by
    have h := (hasDerivAt_pow 2 x).const_mul gammaB
    convert h using 1
    ring
  have hbase : HasDerivAt (fun y : ℝ => gammaA + gammaB * y ^ 2) (2 * gammaB * x) x := by
    have h := (hasDerivAt_const x gammaA).add hq
    convert h using 1
    ring
  have h1 : HasDerivAt (fun y : ℝ => 1 / (1 - y) ^ 2) (2 / (1 - x) ^ 3) x := by
    have h := hasDerivAt_const_div_sq_sub 1 1 x (by linarith)
    convert h using 1
    norm_num
  have h2 : HasDerivAt (fun y : ℝ => 1 / (2 - y) ^ 2) (2 / (2 - x) ^ 3) x := by
    have h := hasDerivAt_const_div_sq_sub 2 1 x (by linarith)
    convert h using 1
    norm_num
  have hxinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x :=
    hasDerivAt_inv (ne_of_gt hx0)
  have h3 : HasDerivAt (fun y : ℝ => - y⁻¹) ((x ^ 2)⁻¹) x := by
    convert hxinv.neg using 1
    ring
  have h := (((hbase.sub h1).sub h2).add h3)
  convert h using 1
  · funext y
    dsimp [gBound]
    ring
  · dsimp [gBoundDeriv]
    ring

private lemma hasDerivAt_gBoundDeriv {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt gBoundDeriv (gBoundDeriv2 x) x := by
  have hlin : HasDerivAt (fun y : ℝ => 2 * gammaB * y) (2 * gammaB) x := by
    have h := (hasDerivAt_id x).const_mul (2 * gammaB)
    convert h using 1
    · funext y
      simp only [id_eq]
    · ring
  have h1 : HasDerivAt (fun y : ℝ => -2 / (1 - y) ^ 3) (-6 / (1 - x) ^ 4) x := by
    have h := hasDerivAt_const_div_cube_sub 1 (-2) x (by linarith)
    convert h using 1
    norm_num
  have h2 : HasDerivAt (fun y : ℝ => -2 / (2 - y) ^ 3) (-6 / (2 - x) ^ 4) x := by
    have h := hasDerivAt_const_div_cube_sub 2 (-2) x (by linarith)
    convert h using 1
    norm_num
  have h3 : HasDerivAt (fun y : ℝ => 1 / y ^ 2) (-2 / x ^ 3) x := by
    have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      have h := hasDerivAt_pow 2 x
      convert h using 1
      ring
    have hinv := hpow.inv (pow_ne_zero 2 (ne_of_gt hx0))
    convert hinv using 1
    · funext y
      simp [one_div]
    · field_simp [ne_of_gt hx0]
  have h := ((hlin.add h1).add h2).add h3
  convert h using 1
  · funext y
    dsimp [gBoundDeriv]
    ring
  · dsimp [gBoundDeriv2]
    ring

private lemma continuousOn_gBound {a b : ℝ} (ha : (1 / 4 : ℝ) ≤ a) (hb : b ≤ 1 / 2) :
    ContinuousOn gBound (Icc a b) := by
  have hbase : ContinuousOn (fun x : ℝ => gammaA + gammaB * x ^ 2) (Icc a b) := by fun_prop
  have hinv_sq : ∀ c : ℝ, 1 / 2 < c → ContinuousOn (fun x : ℝ => 1 / (c - x) ^ 2) (Icc a b) :=
    fun c hc => ContinuousOn.div continuousOn_const ((continuousOn_const.sub continuousOn_id).pow 2)
      fun x hx => pow_ne_zero 2 (by linarith [hx.2, hb, hc])
  have h3 : ContinuousOn (fun x : ℝ => 1 / x) (Icc a b) :=
    ContinuousOn.div continuousOn_const continuousOn_id fun x hx => by linarith [ha, hx.1]
  have h := ((hbase.sub (hinv_sq 1 (by norm_num))).sub (hinv_sq 2 (by norm_num))).sub h3
  unfold gBound
  convert h using 1

private lemma gBoundDeriv2_nonpos {x : ℝ} (hx0 : 1 / 4 < x) (hx1 : x < 1 / 2) :
    gBoundDeriv2 x ≤ 0 := by
  have hxpos : 0 < x := by linarith
  have hxlt : x < 1 := by linarith
  have hden1pos : 0 < (1 - x) ^ 4 := pow_pos (by linarith) 4
  have hden1le : (1 - x) ^ 4 ≤ (3 / 4) ^ 4 := by
    exact pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hterm1 : (512 / 27 : ℝ) ≤ 6 / (1 - x) ^ 4 := by
    rw [le_div_iff₀ hden1pos]
    nlinarith [hden1le]
  have hx3pos : 0 < x ^ 3 := pow_pos hxpos 3
  have hx3le : x ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ hxpos.le hx1.le 3
  have hterm3 : (16 : ℝ) ≤ 2 / x ^ 3 := by
    rw [le_div_iff₀ hx3pos]
    nlinarith [hx3le]
  have hden2nonneg : 0 ≤ 6 / (2 - x) ^ 4 := by positivity
  have hval : gBoundDeriv2 x ≤ 108241 / 5000 - 512 / 27 - 16 := by
    dsimp [gBoundDeriv2, gammaB]
    linarith
  have hneg : (108241 / 5000 : ℝ) - 512 / 27 - 16 < 0 := by norm_num
  linarith

private lemma gBound_nonpos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) : gBound x ≤ 0 := by
  by_cases hsmall : x ≤ 1 / 4
  · have hB : gammaB * x ^ 2 ≤ gammaB * (1 / 4) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hsmall 2) (by dsimp [gammaB]; norm_num)
    have h1 : (1 : ℝ) ≤ 1 / (1 - x) ^ 2 :=
      (le_div_iff₀ (pow_pos (by linarith) 2)).mpr (by nlinarith)
    have h2 : (1 / 4 : ℝ) ≤ 1 / (2 - x) ^ 2 := by
      simpa [one_div] using one_div_le_one_div_of_le
        (pow_pos (by linarith : (0 : ℝ) < 2 - x) 2) (by nlinarith : (2 - x) ^ 2 ≤ 4)
    have h3 : (4 : ℝ) ≤ 1 / x := (le_div_iff₀ hx0).mpr (by linarith)
    dsimp [gBound, gammaA, gammaB] at hB ⊢
    linarith
  · have hxgt : (1 / 4 : ℝ) < x := lt_of_not_ge hsmall
    have hanti : AntitoneOn gBoundDeriv (Ioo (1 / 4) (1 / 2)) :=
      antitoneOn_Ioo_of_hasDerivAt_nonpos
        (fun t ht => hasDerivAt_gBoundDeriv (by linarith [ht.1]) (by linarith [ht.2]))
        (fun t ht => gBoundDeriv2_nonpos ht.1 ht.2)
    have hslope : ∀ {a b}, 1 / 4 < a → a < b → b ≤ 1 / 2 →
        ∃ c ∈ Ioo a b, gBoundDeriv c = (gBound b - gBound a) / (b - a) := fun ha hab hb =>
      exists_hasDerivAt_eq_slope gBound gBoundDeriv hab (continuousOn_gBound ha.le hb)
        fun t ht => hasDerivAt_gBound (by linarith [ht.1]) (by linarith [ht.2])
    have htan : gBound x ≤ gBound (12 / 25) + gBoundDeriv (12 / 25) * (x - 12 / 25) := by
      rcases lt_trichotomy x (12 / 25) with hlt | rfl | hgt
      · obtain ⟨c, hc, hcs⟩ := hslope hxgt hlt (by norm_num)
        have hle := hanti ⟨lt_trans hxgt hc.1, lt_trans hc.2 (by norm_num)⟩
          ⟨by norm_num, by norm_num⟩ hc.2.le
        rw [hcs, le_div_iff₀ (by linarith)] at hle
        linarith
      · linarith
      · obtain ⟨c, hc, hcs⟩ := hslope (by norm_num) hgt hx1
        have hle := hanti ⟨by norm_num, by norm_num⟩ ⟨by linarith [hc.1], by linarith [hc.2]⟩
          hc.1.le
        rw [hcs, div_le_iff₀ (by linarith)] at hle
        linarith
    have hg0 : gBound (12 / 25) ≤ -3 / 100 := by
      dsimp [gBound, gammaA, gammaB]
      norm_num
    have hgd0_lo : (-1 / 10 : ℝ) ≤ gBoundDeriv (12 / 25) := by
      dsimp [gBoundDeriv, gammaB]
      norm_num
    have hgd0_hi : gBoundDeriv (12 / 25) ≤ 0 := by
      dsimp [gBoundDeriv, gammaB]
      norm_num
    by_cases hxc : x ≤ 12 / 25 <;> nlinarith

/-! ## Lower bound for the Gamma factor -/

private def gammaQ (x : ℝ) : ℝ :=
  Real.log (Real.pi * x / Real.sin (Real.pi * x)) + Real.log (1 - x) +
    Real.log (2 - x) - x * Real.log (Real.pi * x / 2) -
    2 * x * Real.log (3 * Real.sqrt Real.pi / 4) -
    (1 - 2 * x) * Real.log 2 - (1 / 10 : ℝ) * x * (1 - 2 * x)

private def gammaQDeriv (x : ℝ) : ℝ :=
  1 / x + (-Real.pi * (Real.cos (Real.pi * x) / Real.sin (Real.pi * x))) +
    (-1 / (1 - x)) + (-1 / (2 - x)) + (-Real.log (Real.pi * x / 2)) +
    (-1) + (-2 * Real.log (3 * Real.sqrt Real.pi / 4)) + (2 * Real.log 2) +
    (-((1 / 10 : ℝ) * (1 - 4 * x)))

private def gammaQDeriv2 (x : ℝ) : ℝ :=
  Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 + (-1 / x ^ 2) +
    (-1 / (1 - x) ^ 2) + (-1 / (2 - x) ^ 2) + (-1 / x) + (2 / 5)

private lemma hasDerivAt_log_pi_mul_div_two {x : ℝ} (hx0 : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log (Real.pi * y / 2)) (1 / x) x := by
  have hlinhalf : HasDerivAt (fun y : ℝ => Real.pi * y / 2) (Real.pi / 2) x := by
    have h := (hasDerivAt_id x).const_mul (Real.pi / 2)
    convert h using 1
    · funext y; simp only [id_eq]; ring
    · ring
  have h := hlinhalf.log (by positivity : Real.pi * x / 2 ≠ 0)
  convert h using 1
  field_simp [hx0.ne', Real.pi_pos.ne']

private lemma hasDerivAt_neg_one_div_sub (a x : ℝ) (hx : a - x ≠ 0) :
    HasDerivAt (fun y : ℝ => -1 / (a - y)) (-1 / (a - x) ^ 2) x := by
  have hlin : HasDerivAt (fun y : ℝ => a - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub a
  have h := (hasDerivAt_const x (-1 : ℝ)).div hlin hx
  have hder : (0 * (a - x) - (-1) * (-1)) / (a - x) ^ 2 = -1 / (a - x) ^ 2 := by
    ring
  rw [hder] at h
  exact h

private lemma hasDerivAt_gammaQ {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    HasDerivAt gammaQ (gammaQDeriv x) x := by
  have hpi := Real.pi_pos
  have hsinpos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hnum : HasDerivAt (fun y : ℝ => Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hlog1 : HasDerivAt (fun y : ℝ => Real.log (Real.pi * y / Real.sin (Real.pi * y)))
      (1 / x - Real.pi * (Real.cos (Real.pi * x) / Real.sin (Real.pi * x))) x := by
    have h := (hnum.div hnum.sin hsinpos.ne').log
      (div_ne_zero (mul_ne_zero hpi.ne' hx0.ne') hsinpos.ne')
    convert h using 1
    dsimp only [Pi.div_apply]
    have hsin' : Real.sin (x * Real.pi) ≠ 0 := by
      rw [mul_comm]
      exact hsinpos.ne'
    field_simp [hx0.ne', Real.pi_ne_zero, hsinpos.ne', hsin']
  have hlog2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x :=
    ((hasDerivAt_id x).const_sub 1).log (by dsimp; linarith)
  have hlog3 : HasDerivAt (fun y : ℝ => Real.log (2 - y)) (-1 / (2 - x)) x :=
    ((hasDerivAt_id x).const_sub 2).log (by dsimp; linarith)
  have hterm4 : HasDerivAt (fun y : ℝ => y * Real.log (Real.pi * y / 2))
      (Real.log (Real.pi * x / 2) + 1) x := by
    convert (hasDerivAt_id x).mul (hasDerivAt_log_pi_mul_div_two hx0) using 1
    · funext y
      rfl
    · simp only [id_eq]
      field_simp [hx0.ne']
  have hterm5 : HasDerivAt (fun y : ℝ => 2 * y * Real.log (3 * Real.sqrt Real.pi / 4))
      (2 * Real.log (3 * Real.sqrt Real.pi / 4)) x := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (((hasDerivAt_id x).const_mul 2).mul_const (Real.log (3 * Real.sqrt Real.pi / 4)))
  have hlin2x : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) x := by
    simpa using ((hasDerivAt_id x).const_mul 2).const_sub 1
  have hterm6 : HasDerivAt (fun y : ℝ => (1 - 2 * y) * Real.log 2) (-2 * Real.log 2) x :=
    hlin2x.mul_const (Real.log 2)
  have hterm7 : HasDerivAt (fun y : ℝ => (1 / 10 : ℝ) * y * (1 - 2 * y))
      ((1 / 10 : ℝ) * (1 - 4 * x)) x := by
    have h10 : HasDerivAt (fun y : ℝ => (1 / 10 : ℝ) * y) (1 / 10) x := by
      simpa using (hasDerivAt_id x).const_mul (1 / 10 : ℝ)
    convert h10.mul hlin2x using 1
    ring
  convert (((((hlog1.add hlog2).add hlog3).sub hterm4).sub hterm5).sub hterm6).sub hterm7 using 1
  · funext y
    dsimp [gammaQ]
  · dsimp [gammaQDeriv]
    ring

private lemma hasDerivAt_gammaQDeriv {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    HasDerivAt gammaQDeriv (gammaQDeriv2 x) x := by
  have hpi := Real.pi_pos
  have hsinpos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have h1x : HasDerivAt (fun y : ℝ => 1 / y) (-1 / x ^ 2) x := by
    convert (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) hx0.ne' using 1
    · funext y
      simp
    · simp only [id_eq]
      field_simp [hx0.ne']
      ring
  have hnum : HasDerivAt (fun y : ℝ => Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hterm2 : HasDerivAt
      (fun y : ℝ => -Real.pi * (Real.cos (Real.pi * y) / Real.sin (Real.pi * y)))
      (Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2) x := by
    convert (hnum.cos.div hnum.sin hsinpos.ne').const_mul (-Real.pi) using 1
    field_simp [hsinpos.ne']
    ring_nf
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
  have hterm4 : HasDerivAt (fun y : ℝ => -Real.log (Real.pi * y / 2)) (-1 / x) x := by
    convert (hasDerivAt_log_pi_mul_div_two hx0).neg using 1
    ring
  have hterm6 : HasDerivAt (fun y : ℝ => -((1 / 10 : ℝ) * (1 - 4 * y))) (2 / 5) x := by
    have hlin4 : HasDerivAt (fun y : ℝ => 1 - 4 * y) (-4) x := by
      simpa using ((hasDerivAt_id x).const_mul 4).const_sub 1
    convert (hlin4.const_mul (1 / 10 : ℝ)).neg using 1
    norm_num
  have h := (((((((h1x.add hterm2).add (hasDerivAt_neg_one_div_sub 1 x (by linarith))).add
    (hasDerivAt_neg_one_div_sub 2 x (by linarith))).add hterm4).add
    (hasDerivAt_const x (-1 : ℝ))).add
    (hasDerivAt_const x (-2 * Real.log (3 * Real.sqrt Real.pi / 4)))).add
    (hasDerivAt_const x (2 * Real.log 2))).add hterm6
  convert h using 1
  · funext y
    dsimp [gammaQDeriv]
  · dsimp [gammaQDeriv2]
    ring

private lemma continuousAt_gammaQ {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    ContinuousAt gammaQ x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsinpos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [hpi, hx0, hx1])
  have hlog1 : ContinuousAt (fun y : ℝ => Real.log (Real.pi * y / Real.sin (Real.pi * y))) x := by
    have hnum : ContinuousAt (fun y : ℝ => Real.pi * y) x := by fun_prop
    have hden : ContinuousAt (fun y : ℝ => Real.sin (Real.pi * y)) x := by fun_prop
    have hquot : ContinuousAt (fun y : ℝ => Real.pi * y / Real.sin (Real.pi * y)) x :=
      hnum.div hden hsinpos.ne'
    exact hquot.log (div_ne_zero (by positivity) hsinpos.ne')
  have hlog2 : ContinuousAt (fun y : ℝ => Real.log (1 - y)) x := by
    have h : ContinuousAt (fun y : ℝ => 1 - y) x := by fun_prop
    exact h.log (by linarith)
  have hlog3 : ContinuousAt (fun y : ℝ => Real.log (2 - y)) x := by
    have h : ContinuousAt (fun y : ℝ => 2 - y) x := by fun_prop
    exact h.log (by linarith)
  have hloglin : ContinuousAt (fun y : ℝ => Real.log (Real.pi * y / 2)) x := by
    have h : ContinuousAt (fun y : ℝ => Real.pi * y / 2) x := by fun_prop
    exact h.log (by positivity : Real.pi * x / 2 ≠ 0)
  have hterm4 : ContinuousAt (fun y : ℝ => y * Real.log (Real.pi * y / 2)) x :=
    continuousAt_id.mul hloglin
  have hterm5 : ContinuousAt (fun y : ℝ => 2 * y * Real.log (3 * Real.sqrt Real.pi / 4)) x := by
    fun_prop
  have hterm6 : ContinuousAt (fun y : ℝ => (1 - 2 * y) * Real.log 2) x := by
    fun_prop
  have hterm7 : ContinuousAt (fun y : ℝ => (1 / 10 : ℝ) * y * (1 - 2 * y)) x := by
    fun_prop
  have hcomb : ContinuousAt (fun y : ℝ =>
      Real.log (Real.pi * y / Real.sin (Real.pi * y)) + Real.log (1 - y) +
        Real.log (2 - y) - y * Real.log (Real.pi * y / 2) -
        2 * y * Real.log (3 * Real.sqrt Real.pi / 4) -
        (1 - 2 * y) * Real.log 2 - (1 / 10 : ℝ) * y * (1 - 2 * y)) x := by
    exact ((((((hlog1.add hlog2).add hlog3).sub hterm4).sub hterm5).sub hterm6).sub hterm7)
  unfold gammaQ
  exact hcomb

private lemma gammaQDeriv2_nonpos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    gammaQDeriv2 x ≤ 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi2 : Real.pi ^ 2 < (987 / 100 : ℝ) := by
    have hsq : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le (by norm_num)
    have hnum : (3.1416 : ℝ) ^ 2 < 987 / 100 := by norm_num
    linarith
  have hpi4 : Real.pi ^ 4 < (987 / 100 : ℝ) ^ 2 := by
    have hpi2_nonneg : 0 ≤ Real.pi ^ 2 := sq_nonneg _
    have h := pow_lt_pow_left₀ hpi2 hpi2_nonneg (by norm_num : (2 : ℕ) ≠ 0)
    rwa [show (Real.pi ^ 2) ^ 2 = Real.pi ^ 4 by ring] at h
  have hux : Real.pi * x ≤ Real.pi / 2 := by nlinarith [hpi, hx1]
  have hsin := inv_sin_sq_sub_inv_sq_le (mul_pos hpi hx0) hux
  have hmul := mul_le_mul_of_nonneg_left hsin (sq_nonneg Real.pi)
  have hleft : Real.pi ^ 2 * (1 / Real.sin (Real.pi * x) ^ 2 - 1 / (Real.pi * x) ^ 2) =
      Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 + (-1 / x ^ 2) := by
    field_simp [hx0.ne', hpi.ne']
    ring
  have hright : Real.pi ^ 2 * ((1 / 3 : ℝ) + (Real.pi * x) ^ 2 / 9) =
      Real.pi ^ 2 / 3 + Real.pi ^ 4 * x ^ 2 / 9 := by
    ring
  rw [hleft, hright] at hmul
  have hcoef1 : Real.pi ^ 2 / 3 ≤ (329 / 100 : ℝ) := by linarith [hpi2]
  have hcoef2 : Real.pi ^ 4 / 9 ≤ (108241 / 10000 : ℝ) := by
    have hnum : (987 / 100 : ℝ) ^ 2 / 9 = 108241 / 10000 := by norm_num
    linarith [hpi4, hnum]
  have hterm : Real.pi ^ 4 * x ^ 2 / 9 ≤ (108241 / 10000 : ℝ) * x ^ 2 := by
    calc Real.pi ^ 4 * x ^ 2 / 9 = (Real.pi ^ 4 / 9) * x ^ 2 := by ring
      _ ≤ (108241 / 10000 : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_right hcoef2 (sq_nonneg x)
  have hmain : Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 + (-1 / x ^ 2) ≤
      (329 / 100 : ℝ) + (108241 / 10000 : ℝ) * x ^ 2 := by linarith
  have hgb := gBound_nonpos hx0 hx1.le
  have hneg1 : (-1 / (1 - x) ^ 2) = -(1 / (1 - x) ^ 2) := by ring
  have hneg2 : (-1 / (2 - x) ^ 2) = -(1 / (2 - x) ^ 2) := by ring
  have hneg3 : (-1 / x) = -(1 / x) := by ring
  have hgb' : gammaA + gammaB * x ^ 2 + (-1 / (1 - x) ^ 2) + (-1 / (2 - x) ^ 2) +
      (-1 / x) ≤ 0 := by
    unfold gBound at hgb
    linarith [hgb, hneg1, hneg2, hneg3]
  have hmain' : Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 + (-1 / x ^ 2) + (2 / 5) ≤
      gammaA + gammaB * x ^ 2 := by
    dsimp [gammaA, gammaB]
    linarith [hmain]
  dsimp [gammaQDeriv2]
  linarith [hmain', hgb']

private lemma gammaQ_half : gammaQ (1 / 2) = 0 := by
  dsimp [gammaQ]
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring]
  rw [Real.log_div hpi.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  rw [Real.log_div hpi.ne' (by norm_num : (4 : ℝ) ≠ 0)]
  rw [Real.log_div (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hsqrt.ne')
    (by norm_num : (4 : ℝ) ≠ 0)]
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hsqrt.ne']
  rw [Real.log_sqrt hpi.le]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
  ring

private lemma tendsto_gammaQ_zero : Tendsto gammaQ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have harg_nhdsNE : Tendsto (fun x : ℝ => Real.pi * x) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hid.const_mul Real.pi)
      (by filter_upwards [self_mem_nhdsWithin] with x hx; exact mul_ne_zero Real.pi_ne_zero hx.ne')
  have hratio : Tendsto (fun x : ℝ => Real.pi * x / Real.sin (Real.pi * x))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hinv : Tendsto (fun x : ℝ => (Real.sin (Real.pi * x) / (Real.pi * x))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa [Function.comp_def] using
        (Real.tendsto_sin_div_nhdsNE_zero.comp harg_nhdsNE).inv₀ one_ne_zero
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with x hx0 hx1
    have hx0' : 0 < x := hx0
    have hx1' : x < 1 := hx1
    have hsin : 0 < Real.sin (Real.pi * x) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    field_simp [hx0'.ne', hsin.ne', Real.pi_ne_zero]
  have hlog1 : Tendsto (fun x : ℝ => Real.log (Real.pi * x / Real.sin (Real.pi * x)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  have hterm4 : Tendsto (fun x : ℝ => x * Real.log (Real.pi * x / 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hxlog : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [Real.rpow_one, mul_comm] using
        tendsto_log_mul_rpow_nhdsGT_zero (r := (1 : ℝ)) zero_lt_one
    have hsum : Tendsto (fun x : ℝ => x * Real.log x + x * Real.log (Real.pi / 2))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hxlog.add (hid.mul_const (Real.log (Real.pi / 2)))
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx0
    rw [show Real.pi * x / 2 = x * (Real.pi / 2) by ring,
      Real.log_mul hx0.ne' (by positivity : Real.pi / 2 ≠ 0)]
    ring
  let g : ℝ → ℝ := fun x => Real.log (1 - x) + Real.log (2 - x) -
    2 * x * Real.log (3 * Real.sqrt Real.pi / 4) - (1 - 2 * x) * Real.log 2 -
    (1 / 10 : ℝ) * x * (1 - 2 * x)
  have hsmooth : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt g 0 := by
      dsimp [g]
      fun_prop (disch := norm_num)
    simpa [g] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hcomb : Tendsto (fun x : ℝ => Real.log (Real.pi * x / Real.sin (Real.pi * x)) -
      x * Real.log (Real.pi * x / 2) + g x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hlog1.sub hterm4).add hsmooth
  refine hcomb.congr fun x => ?_
  dsimp [gammaQ, g]
  ring

private lemma gammaQ_nonneg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) : 0 ≤ gammaQ x := by
  by_contra hnot
  have hneg : gammaQ x < 0 := lt_of_not_ge hnot
  have hlim := tendsto_gammaQ_zero
  have h1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < x := by
    have hmem : Set.Iio x ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hx0
    exact nhdsWithin_le_nhds hmem
  have h2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), gammaQ x < gammaQ a := by
    have hmem : Set.Ioi (gammaQ x) ∈ 𝓝 (0 : ℝ) := Ioi_mem_nhds hneg
    exact hlim.eventually hmem
  have h3 : ∀ᶠ a in 𝓝[>] (0 : ℝ), (0 : ℝ) < a := self_mem_nhdsWithin
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a < x ∧ gammaQ x < gammaQ a := by
    filter_upwards [h3, h1, h2] with a ha0 hax hqa
    exact ⟨ha0, hax, hqa⟩
  obtain ⟨a, ha0, hax, hqa⟩ := hev.exists
  have hcont1 : ContinuousOn gammaQ (Icc a x) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    have ht1 : t ≤ 1 / 2 := le_of_lt (lt_of_le_of_lt ht.2 hx1)
    exact (continuousAt_gammaQ ht0 ht1).continuousWithinAt
  have hderiv1 : ∀ t ∈ Ioo a x, HasDerivAt gammaQ (gammaQDeriv t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha0 (le_of_lt ht.1)
    have ht1 : t < 1 / 2 := lt_of_lt_of_le ht.2 hx1.le
    exact hasDerivAt_gammaQ ht0 ht1
  obtain ⟨c1, hc1_mem, hc1_slope⟩ :=
    exists_hasDerivAt_eq_slope gammaQ gammaQDeriv hax hcont1 hderiv1
  have hc1_neg : gammaQDeriv c1 < 0 := by
    rw [hc1_slope]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hcont2 : ContinuousOn gammaQ (Icc x (1 / 2)) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
    exact (continuousAt_gammaQ ht0 ht.2).continuousWithinAt
  have hderiv2 : ∀ t ∈ Ioo x (1 / 2), HasDerivAt gammaQ (gammaQDeriv t) t := by
    intro t ht
    exact hasDerivAt_gammaQ (lt_trans hx0 ht.1) ht.2
  obtain ⟨c2, hc2_mem, hc2_slope⟩ :=
    exists_hasDerivAt_eq_slope gammaQ gammaQDeriv hx1 hcont2 hderiv2
  have hc2_pos : 0 < gammaQDeriv c2 := by
    rw [hc2_slope, gammaQ_half]
    exact div_pos (by linarith) (by linarith)
  have hanti : AntitoneOn gammaQDeriv (Ioo (0 : ℝ) (1 / 2)) :=
    antitoneOn_Ioo_of_hasDerivAt_nonpos
      (fun t ht => hasDerivAt_gammaQDeriv ht.1 ht.2)
      (fun t ht => gammaQDeriv2_nonpos ht.1 ht.2)
  have hc1_in : c1 ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_trans ha0 hc1_mem.1, lt_trans hc1_mem.2 hx1⟩
  have hc2_in : c2 ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_trans hx0 hc2_mem.1, hc2_mem.2⟩
  have hc12 : c1 < c2 := lt_trans hc1_mem.2 hc2_mem.1
  have hle : gammaQDeriv c2 ≤ gammaQDeriv c1 := hanti hc1_in hc2_in hc12.le
  linarith

private lemma Gamma_three_halves : Real.Gamma (3 / 2) = (1 / 2) * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
  have hhalf : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  norm_num at h
  rw [hhalf] at h
  linarith

private lemma Gamma_five_halves : Real.Gamma (5 / 2) = (3 / 4) * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (s := (3 / 2 : ℝ)) (by norm_num)
  have h32 := Gamma_three_halves
  norm_num at h
  rw [h32] at h
  linarith

private lemma gammaQ_log_chain {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    gammaQ x + x * Real.log (Real.pi * x / 2) - Real.log x +
      (1 / 10 : ℝ) * x * (1 - 2 * x) ≤ Real.log (Real.Gamma x) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsinpos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [hpi, hx1])
  have hconv : (Real.log ∘ Real.Gamma) (2 * x * (5 / 2) + (1 - 2 * x) * 3) ≤
      2 * x * (Real.log ∘ Real.Gamma) (5 / 2) + (1 - 2 * x) * (Real.log ∘ Real.Gamma) 3 := by
    exact Real.convexOn_log_Gamma.2 (show (5 / 2 : ℝ) ∈ Ioi 0 by norm_num)
      (show (3 : ℝ) ∈ Ioi 0 by norm_num) (by linarith) (by linarith) (by ring)
  have harg : 2 * x * (5 / 2) + (1 - 2 * x) * 3 = 3 - x := by ring
  have hG3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) + 1 : ℝ) by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  simp only [Function.comp_apply] at hconv
  rw [harg, Gamma_five_halves, hG3] at hconv
  have hG1 : Real.Gamma (2 - x) = (1 - x) * Real.Gamma (1 - x) := by
    have h := Real.Gamma_add_one (s := (1 - x)) (by linarith)
    rw [show (1 - x) + 1 = 2 - x by ring] at h
    exact h
  have hG2 : Real.Gamma (3 - x) = (2 - x) * Real.Gamma (2 - x) := by
    have h := Real.Gamma_add_one (s := (2 - x)) (by linarith)
    rw [show (2 - x) + 1 = 3 - x by ring] at h
    exact h
  have hGsub : Real.Gamma (3 - x) = (2 - x) * (1 - x) * Real.Gamma (1 - x) := by
    rw [hG2, hG1]
    ring
  have hlogGsub : Real.log (Real.Gamma (3 - x)) =
      Real.log (2 - x) + Real.log (1 - x) + Real.log (Real.Gamma (1 - x)) := by
    rw [hGsub]
    have h1x : 0 < 1 - x := by linarith
    have h2x : 0 < 2 - x := by linarith
    have hG : 0 < Real.Gamma (1 - x) := Real.Gamma_pos_of_pos h1x
    rw [Real.log_mul (mul_ne_zero h2x.ne' h1x.ne') hG.ne']
    rw [Real.log_mul h2x.ne' h1x.ne']
  rw [hlogGsub] at hconv
  have hlog_refl : Real.log (Real.Gamma x) + Real.log (Real.Gamma (1 - x)) =
      Real.log (Real.pi / Real.sin (Real.pi * x)) := by
    have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx0
    have hG1x : 0 < Real.Gamma (1 - x) := Real.Gamma_pos_of_pos (by linarith)
    have h := congrArg Real.log (Real.Gamma_mul_Gamma_one_sub x)
    rw [Real.log_mul hGx.ne' hG1x.ne'] at h
    exact h
  have hloglin : Real.log (Real.pi * x / Real.sin (Real.pi * x)) =
      Real.log (Real.pi / Real.sin (Real.pi * x)) + Real.log x := by
    have harg2 : Real.pi * x / Real.sin (Real.pi * x) =
        (Real.pi / Real.sin (Real.pi * x)) * x := by ring
    rw [harg2, Real.log_mul (div_pos hpi hsinpos).ne' hx0.ne']
  have hlog_gamma5 : Real.log ((3 / 4 : ℝ) * Real.sqrt Real.pi) =
      Real.log (3 * Real.sqrt Real.pi / 4) := by
    congr 1
    ring
  rw [hlog_gamma5] at hconv
  dsimp [gammaQ]
  rw [hloglin]
  linarith [hconv, hlog_refl]

/-- Quantitative lower bound for `lpGaussianConst p` on `0 < p < 1`, comparing it against
the main term `2 ^ (1 - p) / p` and cosine-series tail bounds. -/
theorem gamma_lower_two_rpow_mul {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (2 : ℝ) ^ (1 - p) / p * (1 + (1 / 20 : ℝ) * p * (1 - p)) ≤ lpGaussianConst p := by
  let x : ℝ := p / 2
  have hx0 : 0 < x := by dsimp [x]; linarith
  have hx1 : x < 1 / 2 := by dsimp [x]; linarith
  have hG1x : Real.Gamma (1 + x) = x * Real.Gamma x := by
    simpa [add_comm] using Real.Gamma_add_one hx0.ne'
  have hbase_pos : 0 < Real.pi * x / 2 := by positivity
  have h1t_pos : 0 < 1 + (1 / 10 : ℝ) * x * (1 - 2 * x) := by nlinarith
  have hlog_prod : Real.log ((Real.pi * x / 2) ^ x * (1 + (1 / 10 : ℝ) * x * (1 - 2 * x))) ≤
      Real.log (Real.Gamma (1 + x)) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hbase_pos x).ne' h1t_pos.ne', Real.log_rpow hbase_pos,
      hG1x, Real.log_mul hx0.ne' (Real.Gamma_pos_of_pos hx0).ne']
    linarith [gammaQ_nonneg hx0 hx1, gammaQ_log_chain hx0 hx1, Real.log_le_sub_one_of_pos h1t_pos]
  have hprod_le : (Real.pi * x / 2) ^ x * (1 + (1 / 10 : ℝ) * x * (1 - 2 * x)) ≤
      x * Real.Gamma x :=
    hG1x ▸ (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hbase_pos x) h1t_pos)
      (Real.Gamma_pos_of_pos (by linarith))).mp hlog_prod
  have hpow_id : (2 : ℝ) ^ (1 - 2 * x) * (2 * Real.pi * x) ^ x = 2 * (Real.pi * x / 2) ^ x := by
    rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring,
      Real.mul_rpow (by norm_num) (by positivity), Real.div_rpow (by positivity) (by norm_num),
      show (2 : ℝ) ^ (1 - 2 * x) * ((2 : ℝ) ^ x * (Real.pi * x) ^ x) =
        ((2 : ℝ) ^ (1 - 2 * x) * (2 : ℝ) ^ x) * (Real.pi * x) ^ x by ring,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show 1 - 2 * x + x = 1 - x by ring,
      Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    ring
  dsimp [lpGaussianConst]
  rw [show p = 2 * x by dsimp [x]; ring, show 2 * x / 2 = x by ring,
    show 2 * x * Real.pi = 2 * Real.pi * x by ring,
    show (1 / 20 : ℝ) * (2 * x) * (1 - 2 * x) = (1 / 10 : ℝ) * x * (1 - 2 * x) by ring,
    div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity : 0 < 2 * x) (Real.rpow_pos_of_pos (by positivity) x),
    mul_right_comm, hpow_id]
  linarith

end Cslib.Analysis.Fourier.WeightedLpGaussian
