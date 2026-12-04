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
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Completions of CN spaces and of Euclidean cones

Let `X` be a pseudometric space in which any two points have a midpoint with the CN inequality of
Bruhat and Tits. Its metric completion is a complete CAT(0) space in the sense of
`Cslib.CompleteCAT0Space` (`Cslib.CompleteCAT0Space.completion`). Midpoints depend continuously
on the endpoints (`Cslib.CAT0.dist_sq_le_of_isPointAt_half`), so midpoints of approximating pairs
form a Cauchy sequence, and the CN inequality passes to the limit.

Similarly, a tip and dilations of `X` satisfying the cone law, with the dilation by `τ` scaling
distances by `τ`, extend to a Euclidean cone on the completion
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
theorem dist_sq_le_of_isPointAt_half {X : Type*} [MetricSpace X] {x v m x' v' m' : X}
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
      rw [Metric.cauchySeq_iff']
      intro ε hε
      set R := dist p.1 p.2
      have hR : 0 ≤ R := dist_nonneg
      set δ := min 1 (ε ^ 2 / (8 * (R + 3)))
      have hδ : 0 < δ := lt_min one_pos (by positivity)
      obtain ⟨N, hN⟩ := (he.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
      refine ⟨N, fun n hn => ?_⟩
      have hb := dist_sq_le_of_isPointAt_half (hm n) (hm N)
      have hen := hN n hn
      have heN := hN N le_rfl
      have hen0 : 0 ≤ e n := by positivity
      have heN0 : 0 ≤ e N := by positivity
      have hab : dist (u n).1 (u N).1 + dist (u n).2 (u N).2 ≤ e n + e N := by
        have := dist_triangle (u n).1 p.1 (u N).1
        have := dist_triangle (u n).2 p.2 (u N).2
        simp only [e, dist_comm p.1, dist_comm p.2] at *
        linarith
      have hDn : dist (u n).1 (u n).2 ≤ R + e n := by
        have := dist_triangle (u n).1 p.1 (u n).2
        have := dist_triangle p.1 p.2 (u n).2
        simp only [e, R, dist_comm p.2] at *
        linarith
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδ2 : δ ≤ ε ^ 2 / (8 * (R + 3)) := min_le_right _ _
      have hab0 : 0 ≤ dist (u n).1 (u N).1 + dist (u n).2 (u N).2 := by positivity
      have hk : 2 * (dist (u n).1 (u n).2 + dist (u n).1 (u N).1 + dist (u n).2 (u N).2) *
          (dist (u n).1 (u N).1 + dist (u n).2 (u N).2) ≤ 2 * (R + 3) * (2 * δ) := by
        have h1 : dist (u n).1 (u n).2 + dist (u n).1 (u N).1 + dist (u n).2 (u N).2 ≤ R + 3 := by
          linarith
        have h2 : dist (u n).1 (u N).1 + dist (u n).2 (u N).2 ≤ 2 * δ := by linarith
        exact mul_le_mul (by linarith) h2 hab0 (by positivity)
      have hk2 : 2 * (R + 3) * (2 * δ) < ε ^ 2 := by
        have := mul_le_mul_of_nonneg_left hδ2 (show (0 : ℝ) ≤ 4 * (R + 3) by positivity)
        rw [show 4 * (R + 3) * (ε ^ 2 / (8 * (R + 3))) = ε ^ 2 / 2 by field_simp; ring] at this
        nlinarith [sq_pos_of_pos hε]
      exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 (by linarith)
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

/-- **The completion of a Euclidean cone.** A tip and dilations of `X` with the cone law, the
dilation by `τ ≥ 0` scaling distances by `τ`, give a Euclidean cone on the completion. -/
@[expose] noncomputable def completion
    (hlaw : ∀ τ, 0 ≤ τ → ∀ x z, dist x (dilate τ z) ^ 2 =
      dist tip x ^ 2 - 2 * τ * pairing tip x z + τ ^ 2 * dist tip z ^ 2)
    (hdil : ∀ τ, 0 ≤ τ → ∀ x y, dist (dilate τ x) (dilate τ y) = τ * dist x y) :
    EuclideanCone (Completion X) where
  tip := tip
  dilate τ := Completion.map (dilate τ)
  dist_dilate_sq τ hτ x z := by
    have huc : UniformContinuous (dilate τ) :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal τ) fun a b => by
        rw [Real.coe_toNNReal _ hτ, hdil τ hτ]).uniformContinuous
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
