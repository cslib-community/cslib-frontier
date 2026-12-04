/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import CslibFrontier.Foundations.Geometry.CAT0.Cone
public import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Completions of CN spaces and of Euclidean cones

Let `X` be a pseudometric space in which any two points have a midpoint with the CN inequality of
Bruhat and Tits. Its metric completion is a complete CAT(0) space in the sense of
`Cslib.CompleteCAT0Space` (`Cslib.CompleteCAT0Space.completion`). Midpoints depend continuously
on the endpoints, so midpoints of approximating pairs
form a Cauchy sequence, and the CN inequality passes to the limit.

Similarly, a tip and dilations of `X` satisfying the cone law extend to a Euclidean cone on the
completion. The cone law implies the distance scaling used to extend the dilations
(`Cslib.CAT0.EuclideanCone.completion`).

These are the facts used to treat the metric completion of the space of finite flags as a
CAT(0) cone [OpenAI2026HamiltonianPermanent, Proposition 9.3 and Section 10.2].

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Proposition 9.3 and
  Section 10.2][OpenAI2026HamiltonianPermanent]
-/

public section

open Filter Topology UniformSpace

namespace Cslib

namespace CAT0

/-- **Midpoints depend continuously on the endpoints:**
`|mm'|² ≤ 2 (|xv| + |xx'| + |vv'|) (|xx'| + |vv'|)`. -/
private theorem dist_sq_le_of_isPointAt_half {X : Type*} [MetricSpace X] {x v m x' v' m' : X}
    (h : IsPointAt x v (1 / 2) m) (h' : IsPointAt x' v' (1 / 2) m') :
    dist m m' ^ 2 ≤ 2 * (dist x v + dist x x' + dist v v') * (dist x x' + dist v v') := by
  have hcn := h' m
  have hxm := h.dist_left (by norm_num) (by norm_num)
  have hmv := h.dist_right (by norm_num) (by norm_num)
  have h1 : dist m x' ≤ dist x v / 2 + dist x x' := by
    linarith [dist_triangle m x x', dist_comm m x]
  have h2 : dist m v' ≤ dist x v / 2 + dist v v' := by linarith [dist_triangle m v v']
  have h3 : dist x v ≤ dist x x' + dist x' v' + dist v v' := by
    linarith [dist_triangle x x' v, dist_triangle x' v' v, dist_comm v v']
  have ha := dist_nonneg (x := x) (y := x')
  have hb := dist_nonneg (x := v) (y := v')
  have hD := dist_nonneg (x := x) (y := v)
  have hD' := dist_nonneg (x := x') (y := v')
  have hp := dist_nonneg (x := m) (y := x')
  have hq := dist_nonneg (x := m) (y := v')
  have hp2 := pow_le_pow_left₀ hp h1 2
  have hq2 := pow_le_pow_left₀ hq h2 2
  by_cases hcase : dist x x' + dist v v' ≤ dist x v
  · have : (dist x v - dist x x' - dist v v') ^ 2 ≤ dist x' v' ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [mul_nonneg ha hb, mul_nonneg hD ha, mul_nonneg hD hb]
  · push Not at hcase
    nlinarith [mul_nonneg ha hb, mul_nonneg hD ha, mul_nonneg hD hb,
      sq_nonneg (dist x x' - dist v v')]

end CAT0

variable {X : Type*} [PseudoMetricSpace X]

open CAT0 in
/-- **The completion of a CN space is a complete CAT(0) space.** -/
theorem CompleteCAT0Space.completion
    (h : ∀ x v : X, ∃ m : X, ∀ z : X, dist z m ^ 2 ≤
      (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z v ^ 2 - 1 / 2 * (1 - 1 / 2) * dist x v ^ 2) :
    CompleteCAT0Space (Completion X) := by
  set S := {p : Completion X × Completion X | ∃ m, IsPointAt p.1 p.2 (1 / 2) m}
  have hcoe (a b : X) : ((a : Completion X), (b : Completion X)) ∈ S := by
    obtain ⟨m, hm⟩ := h a b
    refine ⟨m, fun z => ?_⟩
    induction z using Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih z => simpa only [Completion.dist_eq] using hm z
  have hclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun p hp => ?_
    obtain ⟨u, huS, hu⟩ := mem_closure_iff_seq_limit.1 hp
    choose m hm using huS
    have hx : Tendsto (fun n => (u n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hu
    have hv : Tendsto (fun n => (u n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hu
    set e : ℕ → ℝ := fun n => dist (u n).1 p.1 + dist (u n).2 p.2
    have he : Tendsto e atTop (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hv)
    have hcauchy : CauchySeq m := by
      rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
      have hx₁ := hx.comp (tendsto_fst (f := atTop) (g := atTop (α := ℕ)))
      have hx₂ := hx.comp (tendsto_snd (f := atTop (α := ℕ)) (g := atTop))
      have hv₁ := hv.comp (tendsto_fst (f := atTop) (g := atTop (α := ℕ)))
      have hv₂ := hv.comp (tendsto_snd (f := atTop (α := ℕ)) (g := atTop))
      let e (q : ℕ × ℕ) := dist (u q.1).1 (u q.2).1 + dist (u q.1).2 (u q.2).2
      have he : Tendsto e (atTop ×ˢ atTop) (𝓝 0) := by
        simpa only [e, dist_self, add_zero, Function.comp_apply] using
          (hx₁.dist hx₂).add (hv₁.dist hv₂)
      have hbound : Tendsto (fun q : ℕ × ℕ => √(2 * (dist (u q.1).1 (u q.1).2 + e q) * e q))
          (atTop ×ˢ atTop) (𝓝 0) := by
        simpa only [mul_zero, Real.sqrt_zero, Function.comp_apply] using
          ((((hx₁.dist hv₁).add he).const_mul 2).mul he).sqrt
      refine tendsto_const_nhds.squeeze hbound (fun _ => dist_nonneg) fun q => ?_
      exact (Real.le_sqrt dist_nonneg (by positivity)).2
        (by simpa only [e, add_assoc] using dist_sq_le_of_isPointAt_half (hm q.1) (hm q.2))
    obtain ⟨M, hM⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨M, fun z => le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hM).pow 2) ?_
      fun n => hm n z⟩
    exact ((((tendsto_const_nhds.dist hx).pow 2).const_mul _).add
      (((tendsto_const_nhds.dist hv).pow 2).const_mul _)).sub (((hx.dist hv).pow 2).const_mul _)
  have hdense := (Completion.denseRange_coe (α := X)).prodMap (Completion.denseRange_coe (α := X))
  have hall (p : Completion X × Completion X) : p ∈ S :=
    hclosed.closure_subset_iff.2 (by rintro _ ⟨⟨a, b⟩, rfl⟩; exact hcoe a b) (hdense p)
  exact { exists_mid := fun x v => hall (x, v) }

namespace CAT0

namespace EuclideanCone

variable (tip : X) (dilate : ℝ → X → X)

/-- **The completion of a Euclidean cone.** The cone law makes every nonnegative dilation
Lipschitz, so the dilations extend to the metric completion. -/
@[expose] noncomputable def completion
    (hlaw : ∀ τ, 0 ≤ τ → ∀ x z, dist x (dilate τ z) ^ 2 =
      dist tip x ^ 2 - 2 * τ * pairing tip x z + τ ^ 2 * dist tip z ^ 2) :
    EuclideanCone (Completion X) where
  tip := tip
  dilate τ := Completion.map (dilate τ)
  dist_dilate_sq τ hτ x z := by
    let C : EuclideanCone X := ⟨tip, dilate, hlaw⟩
    have huc : UniformContinuous (dilate τ) :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal τ) fun a b => by
        rw [Real.coe_toNNReal _ hτ]
        exact (C.dist_dilate_dilate hτ a b).le).uniformContinuous
    induction x, z using Completion.induction_on₂ with
    | hp =>
      refine isClosed_eq (by fun_prop) ?_
      simp only [pairing]
      have := Completion.continuous_map (f := dilate τ)
      fun_prop
    | ih a b =>
      rw [Completion.map_coe huc]
      simp only [pairing, Completion.dist_eq]
      have := hlaw τ hτ a b
      simp only [pairing] at this
      exact this

end EuclideanCone

end CAT0

end Cslib
