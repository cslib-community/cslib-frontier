/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, real powers)

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real powers of `1 ± t` and `a ± b`

Two-point inequalities compare `(1 + t) ^ p + (1 - t) ^ p` with powers of `1 ± ρ t`, and reduce
`|a + b| ^ p + |a - b| ^ p` to that form. This file gives the derivatives of `(1 + t) ^ p` and
`(1 - t) ^ p` on their natural domains, and rewrites `|a + b|` and `|a - b|` as `|a| ± |b|` when
`|b| ≤ |a|`.

## Main results

* `Real.hasDerivAt_one_add_rpow`, `Real.hasDerivAt_one_sub_rpow`: the derivatives of
  `(1 + t) ^ p` for `t > -1` and of `(1 - t) ^ p` for `t < 1`.
* `Real.abs_add_rpow_add_abs_sub_rpow`: for `|b| ≤ |a|`,
  `|a + b| ^ p + |a - b| ^ p = (|a| + |b|) ^ p + (|a| - |b|) ^ p`.
* `Cslib.ForMathlib.Real.monotoneOn_one_add_rpow_sub_div`: monotonicity of
  `t ↦ ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1)) / t` on `(0, 1)` for `1 < p < 2`.
* `Cslib.ForMathlib.Real.hasDerivAt_one_add_sqrt_rpow`: derivative of
  `s ↦ ((1 + √s) ^ p + (1 - √s) ^ p) ^ (2 / p)` on `(0, 1)` for `0 < p`.
* `Cslib.ForMathlib.Real.convexOn_one_add_sqrt_rpow`: convexity of
  `s ↦ ((1 + √s) ^ p + (1 - √s) ^ p) ^ (2 / p)` on `[0, 1]` for `1 < p < 2`.
-/

public section

namespace Real

/-- For `t > -1`, the derivative of `(1 + t) ^ p` is `p (1 + t) ^ (p - 1)`. -/
theorem hasDerivAt_one_add_rpow (p : ℝ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun t : ℝ => (1 + t) ^ p) (p * (1 + t) ^ (p - 1)) t := by
  simpa using ((hasDerivAt_id t).const_add 1).rpow_const (p := p) (Or.inl (by
    simp only [id_eq]
    linarith))

/-- For `t < 1`, the derivative of `(1 - t) ^ p` is `-(p (1 - t) ^ (p - 1))`. -/
theorem hasDerivAt_one_sub_rpow (p : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun t : ℝ => (1 - t) ^ p) (-(p * (1 - t) ^ (p - 1))) t := by
  simpa using ((hasDerivAt_id t).const_sub 1).rpow_const (p := p) (Or.inl (by
    simp only [id_eq]
    linarith))

/-- The absolute values of `a + b` and `a - b` are `|a| + |b|` and `|a| - |b|`, in some order,
when `|b| ≤ |a|`. -/
theorem abs_add_rpow_add_abs_sub_rpow {a b : ℝ} (h : |b| ≤ |a|) (p : ℝ) :
    |a + b| ^ p + |a - b| ^ p = (|a| + |b|) ^ p + (|a| - |b|) ^ p := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb] at h ⊢
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb] at h ⊢
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), add_comm]
    ring_nf
  · rw [abs_of_nonpos ha, abs_of_nonneg hb] at h ⊢
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), add_comm]
    ring_nf
  · rw [abs_of_nonpos ha, abs_of_nonpos hb] at h ⊢
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring_nf

end Real

namespace Cslib.ForMathlib.Real

open _root_.Real

/-- For `1 < p < 2`, `t ↦ ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1)) / t` is monotone on `(0, 1)`. -/
theorem monotoneOn_one_add_rpow_sub_div {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    MonotoneOn (fun t : ℝ => ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1)) / t) (Set.Ioo 0 1) := by
  have hcp (r : ℝ) : ContinuousOn (fun x : ℝ => (1 + x) ^ r) (Set.Ico 0 1) :=
    (continuousOn_const.add continuousOn_id).rpow_const fun x hx =>
      Or.inl (show (0 : ℝ) < 1 + x by linarith [hx.1]).ne'
  have hcm (r : ℝ) : ContinuousOn (fun x : ℝ => (1 - x) ^ r) (Set.Ico 0 1) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun x hx =>
      Or.inl (show (0 : ℝ) < 1 - x by linarith [hx.2]).ne'
  have hN : MonotoneOn
      (fun t : ℝ => t * (p - 1) * ((1 + t) ^ (p - 2) + (1 - t) ^ (p - 2)) -
        ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1))) (Set.Ico 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
      (f' := fun t => t * (p - 1) * (p - 2) * ((1 + t) ^ (p - 3) - (1 - t) ^ (p - 3)))
      (((continuousOn_id.mul continuousOn_const).mul ((hcp (p - 2)).add (hcm (p - 2)))).sub
        ((hcp (p - 1)).sub (hcm (p - 1)))) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ico] at ht
      have hd : HasDerivAt (fun u => u * (p - 1) * ((1 + u) ^ (p - 2) + (1 - u) ^ (p - 2)) -
          ((1 + u) ^ (p - 1) - (1 - u) ^ (p - 1)))
          (t * (p - 1) * (p - 2) * ((1 + t) ^ (p - 3) - (1 - t) ^ (p - 3))) t := by
        convert (((hasDerivAt_id t).mul_const (p - 1)).mul
          ((hasDerivAt_one_add_rpow (p - 2) (by linarith [ht.1])).add
            (hasDerivAt_one_sub_rpow (p - 2) ht.2))).sub
          ((hasDerivAt_one_add_rpow (p - 1) (by linarith [ht.1])).sub
            (hasDerivAt_one_sub_rpow (p - 1) ht.2)) using 1
        · rfl
        · simp only [id_eq, Pi.add_apply,
            show p - 2 - 1 = p - 3 by ring, show p - 1 - 1 = p - 2 by ring]
          ring
      exact hd.hasDerivWithinAt
    · rw [interior_Ico] at ht
      have hpow := rpow_le_rpow_of_nonpos (show (0 : ℝ) < 1 - t by linarith [ht.2])
        (by linarith [ht.1] : 1 - t ≤ 1 + t) (by linarith : p - 3 ≤ 0)
      rw [mul_assoc (t * (p - 1))]
      exact mul_nonneg (mul_nonneg ht.1.le (by linarith))
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr hpow))
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
    (f' := fun t => (t * (p - 1) * ((1 + t) ^ (p - 2) + (1 - t) ^ (p - 2)) -
      ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1))) / t ^ 2)
    (((hcp (p - 1)).sub (hcm (p - 1))).mono Set.Ioo_subset_Ico_self |>.div
      continuousOn_id fun _ hx => hx.1.ne') (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Ioo] at ht
    have hd : HasDerivAt (fun u => ((1 + u) ^ (p - 1) - (1 - u) ^ (p - 1)) / u)
        ((t * (p - 1) * ((1 + t) ^ (p - 2) + (1 - t) ^ (p - 2)) -
          ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1))) / t ^ 2) t := by
      convert ((hasDerivAt_one_add_rpow (p - 1) (by linarith [ht.1])).sub
        (hasDerivAt_one_sub_rpow (p - 1) ht.2)).div (hasDerivAt_id t) ht.1.ne' using 1
      · rfl
      · simp only [id_eq, Pi.sub_apply, show p - 1 - 1 = p - 2 by ring]
        ring
    exact hd.hasDerivWithinAt
  · rw [interior_Ioo] at ht
    have h0 := hN ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
    simp only [zero_mul, add_zero, sub_zero, one_rpow, sub_self] at h0
    exact div_nonneg h0 (sq_nonneg t)

/-- Derivative of `s ↦ ((1 + √s) ^ p + (1 - √s) ^ p) ^ (2 / p)` on `(0, 1)` for `p > 0`. -/
theorem hasDerivAt_one_add_sqrt_rpow {p s : ℝ} (hp : 0 < p) (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (fun u : ℝ => ((1 + √u) ^ p + (1 - √u) ^ p) ^ (2 / p))
      (((1 + √s) ^ p + (1 - √s) ^ p) ^ (2 / p - 1) *
        (((1 + √s) ^ (p - 1) - (1 - √s) ^ (p - 1)) / √s)) s := by
  have hsq0 : 0 < √s := sqrt_pos.mpr hs0
  have hsq1 : √s < 1 := (sqrt_lt' zero_lt_one).mpr (by simpa using hs1)
  have hg_pos : 0 < (1 + √s) ^ p + (1 - √s) ^ p :=
    add_pos (rpow_pos_of_pos (by linarith) p) (rpow_pos_of_pos (by linarith) p)
  have hdg : HasDerivAt (fun u : ℝ => (1 + √u) ^ p + (1 - √u) ^ p)
      ((p / 2) * (((1 + √s) ^ (p - 1) - (1 - √s) ^ (p - 1)) / √s)) s := by
    convert ((hasDerivAt_one_add_rpow p (by linarith)).comp s (hasDerivAt_sqrt hs0.ne')).add
      ((hasDerivAt_one_sub_rpow p hsq1).comp s (hasDerivAt_sqrt hs0.ne')) using 1
    · rfl
    · ring
  convert hdg.rpow_const (p := 2 / p) (Or.inl hg_pos.ne') using 1
  have hpne : p ≠ 0 := hp.ne'
  field_simp [hpne, hsq0.ne']

/-- For `1 < p < 2`, `s ↦ ((1 + √s) ^ p + (1 - √s) ^ p) ^ (2 / p)` is convex on `[0, 1]`. -/
theorem convexOn_one_add_sqrt_rpow {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ConvexOn ℝ (Set.Icc 0 1) (fun s : ℝ => ((1 + √s) ^ p + (1 - √s) ^ p) ^ (2 / p)) := by
  have hp0 : 0 < p := by linarith
  have hsq {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : √s ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sqrt_pos.mpr hs.1, (sqrt_lt' zero_lt_one).mpr (by simpa using hs.2)⟩
  let g : ℝ → ℝ := fun s => (1 + √s) ^ p + (1 - √s) ^ p
  have hcg : Continuous g :=
    ((continuous_rpow_const hp0.le).comp (continuous_const.add continuous_sqrt)).add
      ((continuous_rpow_const hp0.le).comp (continuous_const.sub continuous_sqrt))
  have hg_mono : MonotoneOn g (Set.Ioo 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1) hcg.continuousOn
      (f' := fun s => (p / 2) * (((1 + √s) ^ (p - 1) - (1 - √s) ^ (p - 1)) / √s))
      (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Ioo] at hs
      have hsq' := hsq hs
      have hd : HasDerivAt g ((p / 2) * (((1 + √s) ^ (p - 1) - (1 - √s) ^ (p - 1)) / √s)) s := by
        convert ((hasDerivAt_one_add_rpow p (by linarith [hsq'.1])).comp s
          (hasDerivAt_sqrt hs.1.ne')).add
          ((hasDerivAt_one_sub_rpow p hsq'.2).comp s (hasDerivAt_sqrt hs.1.ne')) using 1
        · rfl
        · ring
      exact hd.hasDerivWithinAt
    · rw [interior_Ioo] at hs
      have hsq' := hsq hs
      exact mul_nonneg (by positivity)
        (div_nonneg (sub_nonneg.mpr (rpow_le_rpow (by linarith [hsq'.2])
          (by linarith [hsq'.1]) (by linarith))) hsq'.1.le)
  refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
    ((continuous_rpow_const (div_nonneg zero_le_two hp0.le)).comp hcg).continuousOn
    (fun s hs => by
      rw [interior_Icc] at hs
      exact (hasDerivAt_one_add_sqrt_rpow hp0 hs.1 hs.2).differentiableAt.differentiableWithinAt)
    (fun s₁ hs₁ s₂ hs₂ h12 => ?_)
  rw [interior_Icc] at hs₁ hs₂
  rw [(hasDerivAt_one_add_sqrt_rpow hp0 hs₁.1 hs₁.2).deriv,
    (hasDerivAt_one_add_sqrt_rpow hp0 hs₂.1 hs₂.2).deriv]
  have h2p : 0 ≤ 2 / p - 1 := by
    rw [sub_nonneg, one_le_div hp0]
    linarith
  have hg1 : 0 ≤ g s₁ := add_nonneg (rpow_nonneg (by linarith [(hsq hs₁).1]) p)
    (rpow_nonneg (by linarith [(hsq hs₁).2]) p)
  have hr1 : 0 ≤ ((1 + √s₁) ^ (p - 1) - (1 - √s₁) ^ (p - 1)) / √s₁ :=
    div_nonneg (sub_nonneg.mpr (rpow_le_rpow (by linarith [(hsq hs₁).2])
      (by linarith [(hsq hs₁).1]) (by linarith))) (hsq hs₁).1.le
  exact mul_le_mul (rpow_le_rpow hg1 (hg_mono hs₁ hs₂ h12) h2p)
    (monotoneOn_one_add_rpow_sub_div hp1 hp2 (hsq hs₁) (hsq hs₂) (sqrt_le_sqrt h12))
    hr1 (rpow_nonneg (hg1.trans (hg_mono hs₁ hs₂ h12)) _)

end Cslib.ForMathlib.Real
