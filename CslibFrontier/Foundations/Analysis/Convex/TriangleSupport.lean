/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Hemisphere tests from triangle support functions

On the unit sphere of a real inner product space, two finite measures with equal integrals of
every triangle support function (`onSphere`, degenerate triangles included) have equal integrals
of every linear form `u ↦ ⟪v, u⟫` over the intersection of the closed hemisphere `0 ≤ ⟪v, u⟫`
with any other closed hemisphere. The proof rescales one vertex of a triangle, so that the
difference of a triangle and a segment support converges boundedly to `(⟪w, u⟫)₊` on the closed
hemisphere `⟪v, u⟫ ≤ 0` and to `0` off it. Every support function is bounded on the sphere, so no
compactness or finite dimension is needed.

## Main definitions

* `Cslib.TriangleSupport.onSphere`: the support function of a triangle on the unit sphere.

## Main results

* `Cslib.TriangleSupport.setIntegral_weight_inter_hemisphere_eq`: equal triangle-support
  integrals give equal integrals of `⟪v, u⟫` over `{0 ≤ ⟪v, u⟫} ∩ {0 ≤ ⟪w, u⟫}`.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*][OpenAI2026EuclideanSpectrum],
  §5.2, proof of Lemma 5.4 (Approximation by triangle support functions), p. 26
-/

public section

open Filter MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

namespace Cslib.TriangleSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "U" => sphere (0 : E) 1

/-- The support function of the triangle with vertices `a, b, c`, restricted to the unit sphere.
Repeated vertices give the support functions of segments and points. -/
@[expose] noncomputable def onSphere (a b c : E) (u : U) : ℝ :=
  max ⟪a, (u : E)⟫ (max ⟪b, (u : E)⟫ ⟪c, (u : E)⟫)

variable [MeasurableSpace E] [OpensMeasurableSpace E]

private theorem integrable_onSphere (μ : Measure U) [IsFiniteMeasure μ] (a b c : E) :
    Integrable (onSphere a b c) μ := by
  refine (integrable_const (‖a‖ + ‖b‖ + ‖c‖)).mono' (by unfold onSphere; fun_prop) ?_
  filter_upwards with u
  have hu := mem_sphere_zero_iff_norm.mp u.property
  have ha := abs_real_inner_le_norm a (u : E)
  have hb := abs_real_inner_le_norm b (u : E)
  have hc := abs_real_inner_le_norm c (u : E)
  rw [hu, mul_one] at ha hb hc
  rw [onSphere, Real.norm_eq_abs, abs_le]
  grind [abs_le.mp ha, abs_le.mp hb, abs_le.mp hc, norm_nonneg a, norm_nonneg b, norm_nonneg c]

private theorem tendsto_triangle_difference (x y : ℝ) :
    Tendsto (fun n : ℕ => max 0 (max ((n : ℝ) * x) y) - max 0 ((n : ℝ) * x))
      atTop (𝓝 (if x ≤ 0 then max 0 y else 0)) := by
  by_cases hx : x ≤ 0
  · apply tendsto_const_nhds.congr fun n => ?_
    have hn : (n : ℝ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hx
    simp [hx, ← max_assoc, max_eq_left hn]
  · have ht : Tendsto (fun n : ℕ => (n : ℝ) * x) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (lt_of_not_ge hx)
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually_ge_atTop y] with n hn
    simp [hx, max_eq_left hn]

/-- Equal triangle-support integrals give equal integrals of `max 0 ⟪w, u⟫` over the closed
hemisphere `⟪v, u⟫ ≤ 0` (the whole sphere when `v = 0`). -/
private theorem setIntegral_posPart_hemisphere_eq (μ ν : Measure U) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ a b c : E, ∫ u, onSphere a b c u ∂μ = ∫ u, onSphere a b c u ∂ν) (v w : E) :
    ∫ u in {u : U | ⟪v, (u : E)⟫ ≤ 0}, max 0 ⟪w, (u : E)⟫ ∂μ =
      ∫ u in {u : U | ⟪v, (u : E)⟫ ≤ 0}, max 0 ⟪w, (u : E)⟫ ∂ν := by
  let D (n : ℕ) (u : U) := onSphere 0 ((n : ℝ) • v) w u - onSphere 0 ((n : ℝ) • v) 0 u
  let H := {u : U | ⟪v, (u : E)⟫ ≤ 0}
  have hH : MeasurableSet H := measurableSet_le (by fun_prop) measurable_const
  have hlim (ρ : Measure U) [IsFiniteMeasure ρ] :
      Tendsto (fun n => ∫ u, D n u ∂ρ) atTop (𝓝 (∫ u in H, max 0 ⟪w, (u : E)⟫ ∂ρ)) := by
    rw [← integral_indicator hH]
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖w‖)
    · intro n
      dsimp [D, onSphere]
      fun_prop
    · exact integrable_const _
    · intro n
      filter_upwards with u
      have hw := abs_real_inner_le_norm w (u : E)
      rw [mem_sphere_zero_iff_norm.mp u.property, mul_one] at hw
      simp only [D, onSphere, inner_zero_left, real_inner_smul_left]
      rw [Real.norm_eq_abs]
      grind [abs_le.mp hw, norm_nonneg w]
    · filter_upwards with u
      simpa [D, onSphere, H, Set.indicator, real_inner_smul_left, max_comm, max_left_comm,
        max_assoc] using
        tendsto_triangle_difference ⟪v, (u : E)⟫ ⟪w, (u : E)⟫
  have hn (n : ℕ) : ∫ u, D n u ∂μ = ∫ u, D n u ∂ν := by
    simp only [D, integral_sub (integrable_onSphere _ ..) (integrable_onSphere _ ..), h]
  exact tendsto_nhds_unique (hlim μ) ((hlim ν).congr fun n => (hn n).symm)

/-- Equal triangle-support integrals give equal integrals of the linear form `⟪v, u⟫` over the
intersection of the closed hemispheres `0 ≤ ⟪v, u⟫` and `0 ≤ ⟪w, u⟫`. -/
theorem setIntegral_weight_inter_hemisphere_eq (μ ν : Measure U) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ a b c : E, ∫ u, onSphere a b c u ∂μ = ∫ u, onSphere a b c u ∂ν) (v w : E) :
    ∫ u in {u : U | 0 ≤ ⟪v, (u : E)⟫} ∩ {u : U | 0 ≤ ⟪w, (u : E)⟫}, ⟪v, (u : E)⟫ ∂μ =
      ∫ u in {u : U | 0 ≤ ⟪v, (u : E)⟫} ∩ {u : U | 0 ≤ ⟪w, (u : E)⟫}, ⟪v, (u : E)⟫ ∂ν := by
  have hm : MeasurableSet {u : U | 0 ≤ ⟪v, (u : E)⟫} :=
    measurableSet_le measurable_const (by fun_prop)
  have hp (u : U) : max 0 ⟪v, (u : E)⟫ =
      {u : U | 0 ≤ ⟪v, (u : E)⟫}.indicator (fun u => ⟪v, (u : E)⟫) u := by
    by_cases hu : 0 ≤ ⟪v, (u : E)⟫ <;> simp [hu, le_of_not_ge]
  have he := setIntegral_posPart_hemisphere_eq μ ν h (-w) v
  simp only [inner_neg_left, neg_nonpos, hp, setIntegral_indicator hm] at he
  simpa only [inter_comm] using he

end Cslib.TriangleSupport
