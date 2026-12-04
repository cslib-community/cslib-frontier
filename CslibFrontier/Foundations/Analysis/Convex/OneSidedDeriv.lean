/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Topology.Order.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Continuous

/-!
# One-sided derivatives of convex functions on the line

For a convex `f : ℝ → ℝ`, with right derivative `f'₊ x = derivWithin f (Ioi x) x` and left
derivative `f'₋ x = derivWithin f (Iio x) x`:

* the *kinks* `{x | f'₋ x < f'₊ x}` form a countable set (`ConvexOn.countable_kinks`);
* the right derivative is right-continuous (`ConvexOn.tendsto_rightDeriv_right`);
* if convex functions converge pointwise to `f`, their right derivatives converge to `f'₊ x` at
  every point `x` where `f` is differentiable (`ConvexOn.tendsto_rightDeriv_of_tendsto`);
* an inequality `a t - a 0 ≤ (b (2t) - b 0) / 2 + (c (2t) - c 0) / 2` for `t > 0` gives
  `a'₊ 0 ≤ b'₊ 0 + c'₊ 0` (`ConvexOn.rightDeriv_le_add_of_le`); for a convex function of two
  variables this is the sublinearity of its one-sided directional derivatives.

These results supply one-dimensional analytic steps for the threshold rank argument in
[OpenAI2026HamiltonianPermanent, Lemma 9.1]. The pointwise limit controls the old suppliers'
bias derivatives, and right continuity handles a final common downward shift in their biases.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Lemma 9.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Set Filter Topology

namespace ConvexOn

variable {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
include hf

private theorem rightDeriv_le_slope_univ {x y : ℝ} (hxy : x < y) :
    derivWithin f (Ioi x) x ≤ slope f x y :=
  hf.rightDeriv_le_slope_of_mem_interior (by simp) (mem_univ _) hxy

private theorem slope_le_leftDeriv_univ {x y : ℝ} (hxy : x < y) :
    slope f x y ≤ derivWithin f (Iio y) y :=
  hf.slope_le_leftDeriv_of_mem_interior (mem_univ _) (by simp) hxy

private theorem leftDeriv_le_rightDeriv_univ (x : ℝ) :
    derivWithin f (Iio x) x ≤ derivWithin f (Ioi x) x :=
  hf.leftDeriv_le_rightDeriv_of_mem_interior (by simp)

theorem rightDeriv_le_leftDeriv_of_lt {x y : ℝ} (hxy : x < y) :
    derivWithin f (Ioi x) x ≤ derivWithin f (Iio y) y :=
  (hf.rightDeriv_le_slope_univ hxy).trans (hf.slope_le_leftDeriv_univ hxy)

theorem tendsto_slope_right (x : ℝ) :
    Tendsto (slope f x) (𝓝[>] x) (𝓝 (derivWithin f (Ioi x) x)) :=
  (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    (hf.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp))

theorem tendsto_slope_left (x : ℝ) :
    Tendsto (slope f x) (𝓝[<] x) (𝓝 (derivWithin f (Iio x) x)) :=
  (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
    (hf.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp))

/-- **The kinks of a convex function form a countable set.** -/
theorem countable_kinks : {x | derivWithin f (Iio x) x < derivWithin f (Ioi x) x}.Countable := by
  classical
  let q : ℝ → ℚ := fun x =>
    if h : derivWithin f (Iio x) x < derivWithin f (Ioi x) x then
      Classical.choose (exists_rat_btwn h) else 0
  have hq : ∀ x, derivWithin f (Iio x) x < derivWithin f (Ioi x) x →
      derivWithin f (Iio x) x < q x ∧ (q x : ℝ) < derivWithin f (Ioi x) x :=
    fun x hx => by simpa [q, hx] using Classical.choose_spec (exists_rat_btwn hx)
  refine (Set.mapsTo_univ q _).countable_of_injOn (fun x hx y hy hxy => ?_) Set.countable_univ
  have hx' := hq x hx
  have hy' := hq y hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hf.rightDeriv_le_leftDeriv_of_lt h
    rw [hxy] at hx'
    linarith [hx'.2, hy'.1]
  · have := hf.rightDeriv_le_leftDeriv_of_lt h
    rw [hxy] at hx'
    linarith [hx'.1, hy'.2]

/-- An upper bound for the right derivative on a sufficiently small right neighborhood. -/
private theorem exists_rightDeriv_lt (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y, x < y → y < x + δ → derivWithin f (Ioi y) y < derivWithin f (Ioi x) x + ε := by
  have h1 : ∀ᶠ z in 𝓝[>] x, slope f x z < derivWithin f (Ioi x) x + ε / 2 :=
    hf.tendsto_slope_right x (gt_mem_nhds (by linarith))
  obtain ⟨z, hz, hxz⟩ := (h1.and self_mem_nhdsWithin).exists
  have hcontinuous : Continuous f := by
    simpa only [interior_univ, continuousOn_univ] using hf.continuousOn_interior
  have hcont : ContinuousAt (fun y => slope f y z) x := by
    rw [show (fun y => slope f y z) = fun y => (f z - f y) / (z - y) from
      funext fun y => slope_def_field f y z]
    exact ((continuousAt_const.sub hcontinuous.continuousAt).div
      (continuousAt_const.sub continuousAt_id)
      (by simpa using sub_ne_zero.mpr (ne_of_gt (mem_Ioi.mp hxz))))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by linarith)
  refine ⟨min δ (z - x), lt_min hδ (by linarith [mem_Ioi.mp hxz]), fun y hxy hy => ?_⟩
  have hyz : y < z := by linarith [min_le_right δ (z - x)]
  have := hδ' (show dist y x < δ by
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_left δ (z - x)])
  rw [Real.dist_eq] at this
  have h2 := hf.rightDeriv_le_slope_univ hyz
  linarith [(abs_lt.mp this).2]

/-- The right derivative of a convex function on the real line is right-continuous. -/
theorem tendsto_rightDeriv_right (x : ℝ) :
    Tendsto (fun y => derivWithin f (Ioi y) y) (𝓝[>] x) (𝓝 (derivWithin f (Ioi x) x)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact ha.trans_le ((hf.rightDeriv_le_leftDeriv_of_lt (mem_Ioi.mp hy)).trans
      (hf.leftDeriv_le_rightDeriv_univ y))
  · obtain ⟨δ, hδ, hbound⟩ := hf.exists_rightDeriv_lt x (sub_pos.mpr hb)
    refine (nhdsGT_basis x).eventually_iff.mpr ⟨x + δ, lt_add_of_pos_right x hδ, ?_⟩
    intro y hy
    have := hbound y hy.1 hy.2
    linarith

/-- **Convergence of right derivatives** of convex functions converging pointwise, at a point
where the limit is differentiable. -/
theorem tendsto_rightDeriv_of_tendsto {F : ℕ → ℝ → ℝ} (hF : ∀ k, ConvexOn ℝ univ (F k))
    (hlim : ∀ y, Tendsto (fun k => F k y) atTop (𝓝 (f y))) {x : ℝ}
    (hx : derivWithin f (Iio x) x = derivWithin f (Ioi x) x) :
    Tendsto (fun k => derivWithin (F k) (Ioi x) x) atTop (𝓝 (derivWithin f (Ioi x) x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set r := derivWithin f (Ioi x) x
  have h1 : ∀ᶠ z in 𝓝[>] x, slope f x z < r + ε / 2 :=
    hf.tendsto_slope_right x (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ z in 𝓝[<] x, r - ε / 2 < slope f x z := by
    have := hf.tendsto_slope_left x
    rw [hx] at this
    exact this (lt_mem_nhds (by linarith))
  obtain ⟨z₁, hz₁, hxz₁⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨z₂, hz₂, hxz₂⟩ := (h2.and self_mem_nhdsWithin).exists
  have hslope : ∀ z, Tendsto (fun k => slope (F k) x z) atTop (𝓝 (slope f x z)) := fun z => by
    simp only [slope_def_field]
    exact ((hlim z).sub (hlim x)).div_const _
  have e1 := (hslope z₁).eventually (gt_mem_nhds (show slope f x z₁ < r + ε by linarith))
  have e2 := (hslope z₂).eventually (lt_mem_nhds (show r - ε < slope f x z₂ by linarith))
  obtain ⟨N, hN⟩ := (e1.and e2).exists_forall_of_atTop
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨hk1, hk2⟩ := hN k hk
  have hu := (hF k).rightDeriv_le_slope_univ (mem_Ioi.mp hxz₁)
  have hl := ((hF k).slope_le_leftDeriv_univ (mem_Iio.mp hxz₂)).trans
    ((hF k).leftDeriv_le_rightDeriv_univ x)
  rw [slope_comm] at hl
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

omit hf in
/-- **Sublinearity of one-sided derivatives.** -/
theorem rightDeriv_le_add_of_le {a b c : ℝ → ℝ} (ha : ConvexOn ℝ univ a)
    (hb : ConvexOn ℝ univ b) (hc : ConvexOn ℝ univ c)
    (h : ∀ t > 0, a t - a 0 ≤ (b (2 * t) - b 0) / 2 + (c (2 * t) - c 0) / 2) :
    derivWithin a (Ioi 0) 0 ≤ derivWithin b (Ioi 0) 0 + derivWithin c (Ioi 0) 0 := by
  have h2 : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_const.mul continuous_id : Continuous fun t : ℝ => 2 * t).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mem_Ioi.mpr (by linarith [mem_Ioi.mp ht])
  refine le_of_tendsto_of_tendsto (ha.tendsto_slope_right 0)
    (((hb.tendsto_slope_right 0).comp h2).add ((hc.tendsto_slope_right 0).comp h2)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [Function.comp, slope_def_field, sub_zero]
  rw [← add_div, div_le_div_iff₀ ht' (by positivity)]
  have := h t ht'
  nlinarith [this]

end ConvexOn
