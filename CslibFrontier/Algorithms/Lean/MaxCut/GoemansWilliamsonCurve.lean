/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamson
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Goemans–Williamson Tradeoff Curve for MAX-CUT

This module defines the normalized cut and SDP fractions `cutFraction`, `maxCutOpt`, and
`sdpFraction`, together with the Goemans–Williamson threshold angle `thetaGW ∈ (π / 2, 3π / 4)`
solving `tan(θ / 2) = θ`. It proves the global tangent lower bound on `arccos(cos t) / π` and
the full Goemans–Williamson random-hyperplane rounding guarantee `(θ / π, (1 - cos θ) / 2)` for
every `θ ∈ [thetaGW, π]`, along with the explicit `3 / 4`, `4 / 5`, and near-bipartite
`1 - (2 / π) arcsin √ε` regimes.

## Main definitions

* `Cslib.Algorithms.Lean.MaxCut.cutFraction`
* `Cslib.Algorithms.Lean.MaxCut.maxCutOpt`
* `Cslib.Algorithms.Lean.MaxCut.sdpFraction`
* `Cslib.Algorithms.Lean.MaxCut.thetaGW`

## Main results

* `Cslib.Algorithms.Lean.MaxCut.tan_thetaGW_div_two`
* `Cslib.Algorithms.Lean.MaxCut.goemansWilliamson_tangent_ineq`
* `Cslib.Algorithms.Lean.MaxCut.goemansWilliamson_curve_guarantee`
* `Cslib.Algorithms.Lean.MaxCut.goemansWilliamson_curve_of_maxCutOpt`
* `Cslib.Algorithms.Lean.MaxCut.goemansWilliamson_three_fourths`
* `Cslib.Algorithms.Lean.MaxCut.goemansWilliamson_four_fifths`
* `Cslib.Algorithms.Lean.MaxCut.goemansWilliamson_near_bipartite`
* `Cslib.Algorithms.Lean.MaxCut.goemansWilliamson_near_bipartite_isLittleO`
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators RealInnerProductSpace Topology

namespace Cslib.Algorithms.Lean.MaxCut

section Definitions

/-- Normalized cut fraction of a weighted multigraph `(ends, w)` under a bipartition `side`. -/
@[expose] noncomputable def cutFraction {ι V : Type*} [Fintype ι] (ends : ι → V × V) (w : ι → ℝ)
    (side : V → Bool) : ℝ :=
  Cslib.Algorithms.Lean.MaxCut.cutValue ends w side / ∑ e, w e

/-- Optimal Max-Cut fraction `Opt(G)` of a weighted multigraph. -/
@[expose] noncomputable def maxCutOpt {ι V : Type*} [Fintype ι] (ends : ι → V × V) (w : ι → ℝ) :
    ℝ :=
  sSup (Set.range (cutFraction ends w))

/-- Normalized Goemans–Williamson SDP objective for a vector assignment `v : V → F`. -/
@[expose] noncomputable def sdpFraction {ι V F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (ends : ι → V × V) (w : ι → ℝ) (v : V → F) : ℝ :=
  Cslib.Algorithms.Lean.MaxCut.sdpValue ends w v / ∑ e, w e

/-- For any finite weighted multigraph with nonnegative weights, `cutFraction` is bounded above by
`maxCutOpt`. -/
theorem cutFraction_le_maxCutOpt {ι V : Type*} [Fintype ι] (ends : ι → V × V) {w : ι → ℝ}
    (hw : ∀ e, 0 ≤ w e) (side : V → Bool) :
    cutFraction ends w side ≤ maxCutOpt ends w := by
  refine le_csSup ⟨1, ?_⟩ ⟨side, rfl⟩
  rintro _ ⟨s, rfl⟩
  rw [cutFraction]
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun e _ => hw e) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos, Cslib.Algorithms.Lean.MaxCut.cutValue]
    exact Finset.sum_le_sum fun e _ => by split_ifs <;> [exact le_rfl; exact hw e]

/-- `cutFraction` is the ratio of `cutValue` to the total edge weight. -/
theorem cutFraction_eq_div_totalWeight {ι V : Type*} [Fintype ι] (ends : ι → V × V) (w : ι → ℝ)
    (side : V → Bool) :
    cutFraction ends w side = Cslib.Algorithms.Lean.MaxCut.cutValue ends w side / ∑ e, w e :=
  rfl

/-- `cutFraction` as the filtered sum of cut edge weights divided by total weight. -/
theorem cutFraction_eq_sum_filter_div {ι V : Type*} [Fintype ι] (ends : ι → V × V) (w : ι → ℝ)
    (side : V → Bool) :
    cutFraction ends w side =
      (∑ e ∈ Finset.univ.filter fun e => side (ends e).1 ≠ side (ends e).2, w e) / ∑ e, w e := by
  simp only [cutFraction, Cslib.Algorithms.Lean.MaxCut.cutValue, Finset.sum_filter]

/-- Any bipartition cuts at most fraction `1` of the total weight when weights are nonnegative. -/
theorem cutFraction_le_one {ι V : Type*} [Fintype ι] (ends : ι → V × V) {w : ι → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hsum : 0 < ∑ e, w e) (side : V → Bool) :
    cutFraction ends w side ≤ 1 := by
  rw [cutFraction, div_le_one hsum, Cslib.Algorithms.Lean.MaxCut.cutValue]
  exact Finset.sum_le_sum fun e _ => by split_ifs <;> [exact le_rfl; exact hw e]

/-- A proper 2-coloring cuts fraction `1` of the edges. -/
theorem cutFraction_eq_one_of_forall_ne {ι V : Type*} [Fintype ι] (ends : ι → V × V) {w : ι → ℝ}
    (hsum : 0 < ∑ e, w e) {side : V → Bool} (hside : ∀ e, side (ends e).1 ≠ side (ends e).2) :
    cutFraction ends w side = 1 := by
  rw [cutFraction, Cslib.Algorithms.Lean.MaxCut.cutValue]
  have hcut : (∑ e : ι, if side (ends e).1 ≠ side (ends e).2 then w e else 0) =
      ∑ e : ι, w e := Finset.sum_congr rfl fun e _ => by simp [hside e]
  rw [hcut, div_self hsum.ne']

/-- `sdpFraction` is the ratio of `sdpValue` to the total edge weight. -/
theorem sdpFraction_eq_div_totalWeight {ι V F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (ends : ι → V × V) (w : ι → ℝ) (v : V → F) :
    sdpFraction ends w v = Cslib.Algorithms.Lean.MaxCut.sdpValue ends w v / ∑ e, w e :=
  rfl

/-- Auxiliary function `g(θ) = tan(θ/2) - θ` defining the Goemans–Williamson threshold angle. -/
private noncomputable def gwAngleEq (θ : ℝ) : ℝ :=
  Real.tan (θ / 2) - θ

private theorem hasDerivAt_gwAngleEq {θ : ℝ} (h0 : -Real.pi < θ) (hπ : θ < Real.pi) :
    HasDerivAt gwAngleEq (1 / (2 * Real.cos (θ / 2) ^ 2) - 1) θ := by
  have hcos : Real.cos (θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have h1 : HasDerivAt (fun x : ℝ => Real.tan (x / 2)) (1 / Real.cos (θ / 2) ^ 2 * (1 / 2)) θ := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_tan hcos).comp θ ((hasDerivAt_id' θ).div_const 2)
  have h2 : HasDerivAt gwAngleEq
      (1 / Real.cos (θ / 2) ^ 2 * (1 / 2) - 1) θ :=
    h1.sub (hasDerivAt_id' θ)
  convert h2 using 1
  ring

private theorem strictAntiOn_gwAngleEq : StrictAntiOn gwAngleEq (Set.Icc 0 (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 2)) ?_ ?_
  · intro θ hθ
    exact (hasDerivAt_gwAngleEq (by linarith [hθ.1, Real.pi_pos])
      (by linarith [hθ.2, Real.pi_pos])).continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Icc] at hθ
    rw [(hasDerivAt_gwAngleEq (by linarith [hθ.1, Real.pi_pos])
      (by linarith [hθ.2, Real.pi_pos])).deriv]
    have hcos_gt : Real.cos (Real.pi / 4) < Real.cos (θ / 2) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [Real.pi_pos])
        (by linarith [hθ.2])
    rw [Real.cos_pi_div_four] at hcos_gt
    have hsq : 1 / 2 < Real.cos (θ / 2) ^ 2 := by
      have h1 : (√2 / 2) ^ 2 < Real.cos (θ / 2) ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hcos_gt
      have h2 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    have hden : 0 < 2 * Real.cos (θ / 2) ^ 2 := by positivity
    rw [sub_neg, div_lt_one hden]
    linarith

private theorem strictMonoOn_gwAngleEq :
    StrictMonoOn gwAngleEq (Set.Ico (Real.pi / 2) Real.pi) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico (Real.pi / 2) Real.pi) ?_ ?_
  · intro θ hθ
    exact (hasDerivAt_gwAngleEq (by linarith [hθ.1, Real.pi_pos])
      hθ.2).continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Ico] at hθ
    rw [(hasDerivAt_gwAngleEq (by linarith [hθ.1, Real.pi_pos]) hθ.2).deriv]
    have hcos_pos : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    have hcos_lt : Real.cos (θ / 2) < Real.cos (Real.pi / 4) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (by linarith [hθ.2, Real.pi_pos]) (by linarith [hθ.1])
    rw [Real.cos_pi_div_four] at hcos_lt
    have hsq : Real.cos (θ / 2) ^ 2 < 1 / 2 := by
      have h1 : Real.cos (θ / 2) ^ 2 < (√2 / 2) ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hcos_lt
      have h2 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    have hden : 0 < 2 * Real.cos (θ / 2) ^ 2 := by positivity
    rw [sub_pos, one_lt_div hden]
    linarith

private theorem tan_three_pi_div_eight : Real.tan (3 * Real.pi / 8) = √2 + 1 := by
  have hhalf : Real.tan (3 * Real.pi / 4) =
      2 * Real.tan (3 * Real.pi / 8) / (1 - Real.tan (3 * Real.pi / 8) ^ 2) := by
    have h := Real.tan_two_mul (x := 3 * Real.pi / 8)
    simpa only [show 2 * (3 * Real.pi / 8) = 3 * Real.pi / 4 by ring] using h
  have htan34 : Real.tan (3 * Real.pi / 4) = -1 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.tan_pi_sub, Real.tan_pi_div_four]
  have hgt1 : 1 < Real.tan (3 * Real.pi / 8) := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  have hden : 1 - Real.tan (3 * Real.pi / 8) ^ 2 ≠ 0 := by nlinarith
  rw [htan34, eq_div_iff hden] at hhalf
  have hsq : (Real.tan (3 * Real.pi / 8) - 1) ^ 2 = 2 := by nlinarith
  have hsub : 0 < Real.tan (3 * Real.pi / 8) - 1 := by linarith
  have := Real.sqrt_sq hsub.le
  rw [hsq] at this
  linarith

private theorem exists_unique_thetaGW :
    ∃! θ : ℝ, θ ∈ Set.Ioo 0 Real.pi ∧ Real.tan (θ / 2) = θ := by
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hlo : gwAngleEq (Real.pi / 2) < 0 := by
    simp only [gwAngleEq, show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]
    linarith
  have hhi : 0 < gwAngleEq (3 * Real.pi / 4) := by
    simp only [gwAngleEq, show 3 * Real.pi / 4 / 2 = 3 * Real.pi / 8 by ring,
      tan_three_pi_div_eight]
    have hsqrt2 : (1.4 : ℝ) < √2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hcont : ContinuousOn gwAngleEq (Set.Icc (Real.pi / 2) (3 * Real.pi / 4)) := by
    intro θ hθ
    exact (hasDerivAt_gwAngleEq (by linarith [hθ.1, Real.pi_pos])
      (by linarith [hθ.2, Real.pi_pos])).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Set.Icc (gwAngleEq (Real.pi / 2)) (gwAngleEq (3 * Real.pi / 4)) :=
    ⟨hlo.le, hhi.le⟩
  obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ :=
    intermediate_value_Icc (by linarith [Real.pi_pos] : Real.pi / 2 ≤ 3 * Real.pi / 4) hcont hmem
  have hθ₀_gt : Real.pi / 2 < θ₀ := lt_of_le_of_ne hθ₀_mem.1 (by rintro rfl; linarith)
  have hθ₀_lt : θ₀ < 3 * Real.pi / 4 := lt_of_le_of_ne hθ₀_mem.2 (by rintro rfl; linarith)
  refine ⟨θ₀, ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, sub_eq_zero.1 hθ₀_eq⟩, ?_⟩
  rintro θ ⟨hθ_mem, hθ_eq⟩
  have hθ_zero : gwAngleEq θ = 0 := sub_eq_zero.2 hθ_eq
  by_cases hhalf : θ ≤ Real.pi / 2
  · have hlt : gwAngleEq θ < gwAngleEq 0 :=
      strictAntiOn_gwAngleEq ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hθ_mem.1.le, hhalf⟩ hθ_mem.1
    simp [gwAngleEq] at hlt
    linarith
  · push Not at hhalf
    exact strictMonoOn_gwAngleEq.injOn ⟨hhalf.le, hθ_mem.2⟩
      ⟨hθ₀_gt.le, by linarith [Real.pi_pos]⟩ (hθ_zero.trans hθ₀_eq.symm)

/-- The Goemans–Williamson threshold angle `θ_GW ≈ 0.742π`, defined as the unique solution in
`(0, π)` of `tan(θ / 2) = θ`. -/
noncomputable def thetaGW : ℝ :=
  Classical.choose exists_unique_thetaGW

/-- `thetaGW ∈ (0, π)`. -/
theorem thetaGW_mem_Ioo : thetaGW ∈ Set.Ioo 0 Real.pi :=
  (Classical.choose_spec exists_unique_thetaGW).1.1

/-- `tan(thetaGW / 2) = thetaGW`. -/
theorem tan_thetaGW_div_two : Real.tan (thetaGW / 2) = thetaGW :=
  (Classical.choose_spec exists_unique_thetaGW).1.2

/-- Uniqueness of `thetaGW` in `(0, π)`. -/
theorem eq_thetaGW_of_tan_div_two {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (htan : Real.tan (θ / 2) = θ) : θ = thetaGW :=
  (Classical.choose_spec exists_unique_thetaGW).2 θ ⟨hθ, htan⟩

/-- `π / 2 < thetaGW < 3 * π / 4`. -/
theorem thetaGW_mem_Ioo_pi_div_two : thetaGW ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 4) := by
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have h0 : gwAngleEq thetaGW = 0 := sub_eq_zero.2 tan_thetaGW_div_two
  have hgt : Real.pi / 2 < thetaGW := by
    by_contra hle
    push Not at hle
    have hlt : gwAngleEq thetaGW < gwAngleEq 0 :=
      strictAntiOn_gwAngleEq ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨thetaGW_mem_Ioo.1.le, hle⟩
        thetaGW_mem_Ioo.1
    simp [gwAngleEq] at hlt
    linarith [tan_thetaGW_div_two]
  have hlt : thetaGW < 3 * Real.pi / 4 := by
    have hhi : 0 < gwAngleEq (3 * Real.pi / 4) := by
      simp only [gwAngleEq, show 3 * Real.pi / 4 / 2 = 3 * Real.pi / 8 by ring,
        tan_three_pi_div_eight]
      have hsqrt2 : (1.4 : ℝ) < √2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    by_contra hge
    push Not at hge
    have hmono := strictMonoOn_gwAngleEq.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨hgt.le, thetaGW_mem_Ioo.2⟩ hge
    linarith
  exact ⟨hgt, hlt⟩


end Definitions

section GoemansWilliamsonCurve

/-- Half-angle identity `(1 - cos θ) / sin θ = tan (θ / 2)` for `θ ∈ (0, π)`. -/
private theorem one_sub_cos_div_sin {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    (1 - Real.cos θ) / Real.sin θ = Real.tan (θ / 2) := by
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa only [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith
  rw [hcos, hsin, Real.tan_eq_sin_div_cos]
  field_simp [hs.ne', hc.ne']

/-- For `θ ∈ [thetaGW, π)`, `θ ≤ tan (θ / 2)`. -/
private theorem le_tan_div_two_of_ge_thetaGW {θ : ℝ} (hlo : thetaGW ≤ θ) (hhi : θ < Real.pi) :
    θ ≤ Real.tan (θ / 2) := by
  have hgt : Real.pi / 2 < thetaGW := thetaGW_mem_Ioo_pi_div_two.1
  let g : ℝ → ℝ := fun x => Real.tan (x / 2) - x
  have hderiv : ∀ x ∈ Set.Icc thetaGW θ,
      HasDerivAt g (1 / (2 * Real.cos (x / 2) ^ 2) - 1) x := fun x hx => by
    have hcos : Real.cos (x / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩).ne'
    have h1 : HasDerivAt (fun y : ℝ => Real.tan (y / 2))
        (1 / Real.cos (x / 2) ^ 2 * (1 / 2)) x := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_tan hcos).comp x ((hasDerivAt_id' x).div_const 2)
    convert h1.sub (hasDerivAt_id' x) using 1
    ring
  have hmono : MonotoneOn g (Set.Icc thetaGW θ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc thetaGW θ)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hxm := interior_subset hx
    rw [(hderiv x hxm).deriv]
    have hcos_lt : Real.cos (x / 2) < Real.cos (Real.pi / 4) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (by linarith [hxm.2, Real.pi_pos]) (by linarith [hxm.1])
    rw [Real.cos_pi_div_four] at hcos_lt
    have hcos_pos : 0 < Real.cos (x / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hxm.1, Real.pi_pos], by linarith [hxm.2]⟩
    have hsq : Real.cos (x / 2) ^ 2 < 1 / 2 := by
      have h1 : Real.cos (x / 2) ^ 2 < (√2 / 2) ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hcos_lt
      have h2 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    have hden : 0 < 2 * Real.cos (x / 2) ^ 2 := by positivity
    rw [sub_nonneg, one_le_div hden]
    linarith
  have h0 : g thetaGW = 0 := sub_eq_zero.2 tan_thetaGW_div_two
  have := hmono ⟨le_rfl, hlo⟩ ⟨hlo, le_rfl⟩ hlo
  simp only [g, h0] at this
  linarith

/-- Key tangent-line inequality for the Goemans–Williamson curve: for every `θ ∈ [thetaGW, π)` and
`t ∈ [0, π]`,
`θ / π + (2 / (π sin θ)) * ((1 - cos t) / 2 - (1 - cos θ) / 2) ≤ t / π`. -/
theorem goemansWilliamson_tangent_ineq {θ t : ℝ} (hθ_lo : thetaGW ≤ θ) (hθ_hi : θ < Real.pi)
    (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi) :
    θ / Real.pi + 2 / (Real.pi * Real.sin θ) * ((1 - Real.cos t) / 2 - (1 - Real.cos θ) / 2) ≤
      t / Real.pi := by
  have hθ_gt : Real.pi / 2 < θ := lt_of_lt_of_le thetaGW_mem_Ioo_pi_div_two.1 hθ_lo
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hθ_hi
  let φ : ℝ → ℝ := fun x =>
    x / Real.pi -
      (θ / Real.pi + 2 / (Real.pi * Real.sin θ) * ((1 - Real.cos x) / 2 - (1 - Real.cos θ) / 2))
  suffices hφ : 0 ≤ φ t by simp only [φ] at hφ; linarith
  have hderiv : ∀ x : ℝ, HasDerivAt φ ((Real.sin θ - Real.sin x) / (Real.pi * Real.sin θ)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y / Real.pi) (1 / Real.pi) x :=
      (hasDerivAt_id' x).div_const Real.pi
    have h2 : HasDerivAt (fun y : ℝ => (1 - Real.cos y) / 2 - (1 - Real.cos θ) / 2)
        (Real.sin x / 2) x := by
      have hc := ((Real.hasDerivAt_cos x).const_sub 1).div_const 2
      convert hc.sub_const ((1 - Real.cos θ) / 2) using 1
      ring
    have h3 := h1.sub ((h2.const_mul (2 / (Real.pi * Real.sin θ))).const_add (θ / Real.pi))
    convert h3 using 1
    field_simp [Real.pi_ne_zero, hsin_pos.ne']
  have hφ_θ : φ θ = 0 := by simp [φ]
  have hφ_0 : 0 ≤ φ 0 := by
    have htan := le_tan_div_two_of_ge_thetaGW hθ_lo hθ_hi
    rw [← one_sub_cos_div_sin (by linarith [Real.pi_pos]) hθ_hi] at htan
    have heq : φ 0 = ((1 - Real.cos θ) / Real.sin θ - θ) / Real.pi := by
      simp only [φ, Real.cos_zero, sub_self, zero_div, zero_sub]
      field_simp [Real.pi_ne_zero, hsin_pos.ne']; ring
    rw [heq]
    exact div_nonneg (sub_nonneg.2 htan) Real.pi_pos.le
  -- Check the three monotonicity intervals `[0, π - θ]`, `[π - θ, θ]`, `[θ, π]`.
  rcases le_or_gt t (Real.pi - θ) with h1 | h1
  · have hmono : MonotoneOn φ (Set.Icc 0 (Real.pi - θ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi - θ))
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        fun x hx => ?_
      rw [(hderiv x).deriv]
      refine div_nonneg (sub_nonneg.2 ?_) (by positivity)
      rw [← Real.sin_pi_sub θ]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [(interior_subset hx).1, Real.pi_pos])
        (by linarith [hθ_gt]) (interior_subset hx).2
    exact hφ_0.trans (hmono ⟨le_rfl, by linarith⟩ ⟨ht0, h1⟩ ht0)
  · rcases le_or_gt t θ with h2 | h2
    · have hanti : AntitoneOn φ (Set.Icc (Real.pi - θ) θ) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (Real.pi - θ) θ)
          (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
          fun x hx => ?_
        rw [(hderiv x).deriv]
        refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (by positivity)
        have hxm := interior_subset hx
        rcases le_or_gt x (Real.pi / 2) with hx2 | hx2
        · rw [← Real.sin_pi_sub θ]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hx2 hxm.1
        · rw [← Real.sin_pi_sub x, ← Real.sin_pi_sub θ]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos]) (by linarith) (by linarith [hxm.2])
      exact hφ_θ ▸ hanti ⟨h1.le, h2⟩ ⟨by linarith, le_rfl⟩ h2
    · have hmono : MonotoneOn φ (Set.Icc θ Real.pi) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc θ Real.pi)
          (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
          fun x hx => ?_
        rw [(hderiv x).deriv]
        refine div_nonneg (sub_nonneg.2 ?_) (by positivity)
        have hxm := interior_subset hx
        rw [← Real.sin_pi_sub x, ← Real.sin_pi_sub θ]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [hxm.2, Real.pi_pos]) (by linarith [hθ_gt]) (by linarith [hxm.1])
      exact hφ_θ ▸ hmono ⟨le_rfl, hθ_hi.le⟩ ⟨h2.le, htπ⟩ h2.le

/-- **Goemans–Williamson full approximation curve**: for every `θ ∈ [thetaGW, π]` and any
unit-vector SDP solution `v : V → F` with
`sdpFraction ends w v ≥ 1 / 2 - 1 / 2 cos θ` (in particular, any optimal SDP solution whenever
`Opt(G) ≥ 1 / 2 - 1 / 2 cos θ`), random hyperplane rounding cuts at least an expected `θ / π`
fraction of the edges. -/
theorem goemansWilliamson_curve_guarantee {ι V F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e) (hsum : 0 < ∑ e : ι, w e)
    {v : V → F} (hv : ∀ i, ‖v i‖ = 1)
    {θ : ℝ} (hθ_lo : thetaGW ≤ θ) (hθ_hi : θ ≤ Real.pi)
    (hsdp : 1 / 2 - 1 / 2 * Real.cos θ ≤ sdpFraction ends w v) :
    θ / Real.pi ≤
      ∫ r, cutFraction ends w (Cslib.Algorithms.Lean.MaxCut.hyperplaneSide v r) ∂stdGaussian F := by
  have hint : ∫ r, cutFraction ends w (Cslib.Algorithms.Lean.MaxCut.hyperplaneSide v r)
      ∂stdGaussian F =
      (∑ e : ι, w e * (Real.arccos ⟪v (ends e).1, v (ends e).2⟫ / Real.pi)) / ∑ e : ι, w e := by
    simp only [cutFraction_eq_div_totalWeight, integral_div,
      Cslib.Algorithms.Lean.MaxCut.integral_cutValue_hyperplaneSide ends w hv]
  rw [hint]
  rcases hθ_hi.eq_or_lt with rfl | hθ_lt
  · -- Endpoint `θ = π`: `sdpFraction ≥ 1` forces `⟪v_i, v_j⟫ = -1` on every positive-weight edge.
    rw [Real.cos_pi] at hsdp
    have hsdp1 : ∑ e : ι, w e ≤ Cslib.Algorithms.Lean.MaxCut.sdpValue ends w v := by
      rw [sdpFraction_eq_div_totalWeight, le_div_iff₀ hsum] at hsdp; linarith
    have hedge_eq : ∀ e : ι, w e * (1 - ⟪v (ends e).1, v (ends e).2⟫) / 2 = w e := by
      have hle : ∀ e ∈ (Finset.univ : Finset ι),
          w e * (1 - ⟪v (ends e).1, v (ends e).2⟫) / 2 ≤ w e := fun e _ => by
        have h1 : -1 ≤ ⟪v (ends e).1, v (ends e).2⟫ := by
          have habs := abs_real_inner_le_norm (v (ends e).1) (v (ends e).2)
          rw [hv, hv, mul_one] at habs
          exact (abs_le.1 habs).1
        nlinarith [hw e]
      have hsum_eq : ∑ e : ι, (w e - w e * (1 - ⟪v (ends e).1, v (ends e).2⟫) / 2) = 0 := by
        rw [Finset.sum_sub_distrib]
        have hle' : ∑ e : ι, w e * (1 - ⟪v (ends e).1, v (ends e).2⟫) / 2 ≤ ∑ e : ι, w e :=
          Finset.sum_le_sum hle
        change ∑ e : ι, w e ≤ ∑ e : ι, w e * (1 - ⟪v (ends e).1, v (ends e).2⟫) / 2 at hsdp1
        linarith
      intro e
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun e' he' => sub_nonneg.2 (hle e' he')).1
        hsum_eq e (Finset.mem_univ e)
      linarith
    have hcut_eq : ∑ e : ι, w e * (Real.arccos ⟪v (ends e).1, v (ends e).2⟫ / Real.pi) =
        ∑ e : ι, w e := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases (hw e).eq_or_lt with h0 | hwpos
      · simp [← h0]
      · have hinner : ⟪v (ends e).1, v (ends e).2⟫ = -1 := by
          have := hedge_eq e; nlinarith
        rw [hinner, Real.arccos_neg_one, div_self Real.pi_ne_zero, mul_one]
    rw [hcut_eq, div_self hsum.ne', div_self Real.pi_ne_zero]
  · -- Interior `θ ∈ [thetaGW, π)`: apply the global tangent inequality edge-by-edge.
    have hθ_gt : Real.pi / 2 < θ := lt_of_lt_of_le thetaGW_mem_Ioo_pi_div_two.1 hθ_lo
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hθ_lt
    have hpt : ∀ e : ι,
        w e * (θ / Real.pi + 2 / (Real.pi * Real.sin θ) *
          ((1 - ⟪v (ends e).1, v (ends e).2⟫) / 2 - (1 - Real.cos θ) / 2)) ≤
          w e * (Real.arccos ⟪v (ends e).1, v (ends e).2⟫ / Real.pi) := by
      intro e
      have hinner : -1 ≤ ⟪v (ends e).1, v (ends e).2⟫ ∧ ⟪v (ends e).1, v (ends e).2⟫ ≤ 1 := by
        have h := abs_real_inner_le_norm (v (ends e).1) (v (ends e).2)
        rw [hv, hv, mul_one] at h
        exact abs_le.1 h
      have ht := goemansWilliamson_tangent_ineq (t := Real.arccos ⟪v (ends e).1, v (ends e).2⟫)
        hθ_lo hθ_lt (Real.arccos_nonneg _) (Real.arccos_le_pi _)
      rw [Real.cos_arccos hinner.1 hinner.2] at ht
      exact mul_le_mul_of_nonneg_left ht (hw e)
    have hsum_le := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hpt e
    have hlhs : (∑ e : ι, w e * (θ / Real.pi + 2 / (Real.pi * Real.sin θ) *
        ((1 - ⟪v (ends e).1, v (ends e).2⟫) / 2 - (1 - Real.cos θ) / 2))) / ∑ e : ι, w e =
        θ / Real.pi + 2 / (Real.pi * Real.sin θ) *
          (sdpFraction ends w v - (1 / 2 - 1 / 2 * Real.cos θ)) := by
      have hexp : ∑ e : ι, w e * (θ / Real.pi + 2 / (Real.pi * Real.sin θ) *
          ((1 - ⟪v (ends e).1, v (ends e).2⟫) / 2 - (1 - Real.cos θ) / 2)) =
          (∑ e : ι, w e) * (θ / Real.pi) +
            2 / (Real.pi * Real.sin θ) *
              (Cslib.Algorithms.Lean.MaxCut.sdpValue ends w v -
                (∑ e : ι, w e) * (1 / 2 - 1 / 2 * Real.cos θ)) := by
        simp only [Cslib.Algorithms.Lean.MaxCut.sdpValue, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => by ring
      rw [hexp, sdpFraction_eq_div_totalWeight]
      field_simp [hsum.ne', Real.pi_ne_zero, hsin_pos.ne']
    have hdiv := div_le_div_of_nonneg_right hsum_le hsum.le
    rw [hlhs] at hdiv
    have hnonneg : 0 ≤ 2 / (Real.pi * Real.sin θ) *
        (sdpFraction ends w v - (1 / 2 - 1 / 2 * Real.cos θ)) :=
      mul_nonneg (by positivity) (sub_nonneg.2 hsdp)
    linarith

/-- **the theorem (`Opt(G) ≥ 1/2 - 1/2 cos θ` form for an SDP-optimal assignment)**: whenever `v`
maximizes the SDP relaxation and `Opt(G) ≥ 1/2 - 1/2 cos θ`,
random hyperplane rounding achieves expected cut fraction at least `θ / π` for every
`θ ∈ [thetaGW, π]`. -/
theorem goemansWilliamson_curve_of_maxCutOpt {ι V F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e) (hsum : 0 < ∑ e : ι, w e)
    {v : V → F} (hv : ∀ i, ‖v i‖ = 1)
    (hopt : IsMaxOn (Cslib.Algorithms.Lean.MaxCut.sdpValue ends w) {v' | ∀ i, ‖v' i‖ = 1} v)
    {θ : ℝ} (hθ_lo : thetaGW ≤ θ) (hθ_hi : θ ≤ Real.pi)
    (hcut : 1 / 2 - 1 / 2 * Real.cos θ ≤ maxCutOpt ends w) :
    θ / Real.pi ≤
      ∫ r, cutFraction ends w (Cslib.Algorithms.Lean.MaxCut.hyperplaneSide v r) ∂stdGaussian F := by
  have hsdp_ge : maxCutOpt ends w ≤ sdpFraction ends w v := by
    refine csSup_le ⟨cutFraction ends w fun _ => false, ⟨_, rfl⟩⟩ ?_
    rintro _ ⟨side, rfl⟩
    rw [cutFraction_eq_div_totalWeight, sdpFraction_eq_div_totalWeight]
    refine div_le_div_of_nonneg_right ?_ hsum.le
    have := Cslib.Algorithms.Lean.MaxCut.cutValue_le_sdpValue_add (ε := 0) hv
      (fun v' hv' => by simpa using isMaxOn_iff.1 hopt v' hv') side
    linarith
  exact goemansWilliamson_curve_guarantee ends hw hsum hv hθ_lo hθ_hi (hcut.trans hsdp_ge)

/-- **Explicit regime**: the Goemans–Williamson algorithm achieves the
`(3 / 4, 1 / 2 + 1 / (2 √2))`-approximation guarantee (corresponding to `θ = 3π / 4`). -/
theorem goemansWilliamson_three_fourths {ι V F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e) (hsum : 0 < ∑ e : ι, w e)
    {v : V → F} (hv : ∀ i, ‖v i‖ = 1)
    (hopt : IsMaxOn (Cslib.Algorithms.Lean.MaxCut.sdpValue ends w) {v' | ∀ i, ‖v' i‖ = 1} v)
    (hcut : 1 / 2 + 1 / (2 * √2) ≤ maxCutOpt ends w) :
    (3 / 4 : ℝ) ≤
      ∫ r, cutFraction ends w (Cslib.Algorithms.Lean.MaxCut.hyperplaneSide v r) ∂stdGaussian F := by
  have hcos : 1 / 2 - 1 / 2 * Real.cos (3 * Real.pi / 4) = 1 / 2 + 1 / (2 * √2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
    have hsqrt2 : √2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hsqrt2]
    nlinarith
  have hθ := goemansWilliamson_curve_of_maxCutOpt ends hw hsum hv hopt
    thetaGW_mem_Ioo_pi_div_two.2.le (by linarith [Real.pi_pos]) (hcos ▸ hcut)
  rwa [show 3 * Real.pi / 4 / Real.pi = 3 / 4 by field_simp [Real.pi_ne_zero]] at hθ

/-- **Explicit regime**: the Goemans–Williamson algorithm achieves the
`(4 / 5, 5 / 8 + √5 / 8)`-approximation guarantee (corresponding to `θ = 4π / 5`). -/
theorem goemansWilliamson_four_fifths {ι V F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e) (hsum : 0 < ∑ e : ι, w e)
    {v : V → F} (hv : ∀ i, ‖v i‖ = 1)
    (hopt : IsMaxOn (Cslib.Algorithms.Lean.MaxCut.sdpValue ends w) {v' | ∀ i, ‖v' i‖ = 1} v)
    (hcut : 5 / 8 + √5 / 8 ≤ maxCutOpt ends w) :
    (4 / 5 : ℝ) ≤
      ∫ r, cutFraction ends w (Cslib.Algorithms.Lean.MaxCut.hyperplaneSide v r) ∂stdGaussian F := by
  have hcos : 1 / 2 - 1 / 2 * Real.cos (4 * Real.pi / 5) = 5 / 8 + √5 / 8 := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub, Real.cos_pi_div_five]
    ring
  have hlo : thetaGW ≤ 4 * Real.pi / 5 :=
    thetaGW_mem_Ioo_pi_div_two.2.le.trans (by linarith [Real.pi_pos])
  have hθ := goemansWilliamson_curve_of_maxCutOpt ends hw hsum hv hopt
    hlo (by linarith [Real.pi_pos]) (hcos ▸ hcut)
  rwa [show 4 * Real.pi / 5 / Real.pi = 4 / 5 by field_simp [Real.pi_ne_zero]] at hθ

/-- **exact guarantee near `1 - ε`**: for
`0 ≤ ε ≤ (1 + cos thetaGW) / 2`, whenever `Opt(G) ≥ 1 - ε`, Goemans–Williamson achieves expected
cut fraction at least `1 - (2 / π) arcsin √ε`. -/
theorem goemansWilliamson_near_bipartite {ι V F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e) (hsum : 0 < ∑ e : ι, w e)
    {v : V → F} (hv : ∀ i, ‖v i‖ = 1)
    (hopt : IsMaxOn (Cslib.Algorithms.Lean.MaxCut.sdpValue ends w) {v' | ∀ i, ‖v' i‖ = 1} v)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_hi : ε ≤ (1 + Real.cos thetaGW) / 2)
    (hcut : 1 - ε ≤ maxCutOpt ends w) :
    1 - 2 / Real.pi * Real.arcsin √ε ≤
      ∫ r, cutFraction ends w (Cslib.Algorithms.Lean.MaxCut.hyperplaneSide v r) ∂stdGaussian F := by
  have hε1 : ε ≤ 1 := by linarith [Real.cos_le_one thetaGW]
  set θ : ℝ := Real.pi - 2 * Real.arcsin √ε
  have hsqrt_le : √ε ≤ 1 := Real.sqrt_le_one.2 hε1
  have harc_nn : 0 ≤ Real.arcsin √ε := Real.arcsin_nonneg.2 (Real.sqrt_nonneg ε)
  have harc_le : Real.arcsin √ε ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hθ_hi : θ ≤ Real.pi := by simp only [θ]; linarith
  have hcos_θ : 1 / 2 - 1 / 2 * Real.cos θ = 1 - ε := by
    simp only [θ]
    rw [Real.cos_pi_sub, Real.cos_two_mul',
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg ε]) hsqrt_le, Real.sq_sqrt hε0]
    have hsq := Real.sin_sq_add_cos_sq (Real.arcsin √ε)
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg ε]) hsqrt_le, Real.sq_sqrt hε0] at hsq
    linarith
  have hθ_lo : thetaGW ≤ θ := by
    have hcos_le : Real.cos θ ≤ Real.cos thetaGW := by linarith
    by_contra hlt
    push Not at hlt
    have h0 : 0 ≤ θ := by simp only [θ]; linarith
    have := Real.cos_lt_cos_of_nonneg_of_le_pi h0 thetaGW_mem_Ioo.2.le hlt
    linarith
  have hmain := goemansWilliamson_curve_of_maxCutOpt ends hw hsum hv hopt hθ_lo hθ_hi
    (hcos_θ.symm ▸ hcut)
  refine le_trans ?_ hmain
  have heq : θ / Real.pi = 1 - 2 / Real.pi * Real.arcsin √ε := by
    simp only [θ]; field_simp [Real.pi_ne_zero]
  exact heq.ge

/-- **little-o asymptotic**: as `ε → 0⁺`,
`1 - (2 / π) arcsin √ε = 1 - (2 / π) √ε - o(√ε)`. -/
theorem goemansWilliamson_near_bipartite_isLittleO :
    (fun ε : ℝ => (1 - 2 / Real.pi * Real.arcsin √ε) - (1 - 2 / Real.pi * √ε)) =o[𝓝[>] 0]
      (fun ε : ℝ => √ε) := by
  have hd : HasDerivAt Real.arcsin 1 0 := by
    simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  have hlo : (fun u : ℝ => Real.arcsin u - u) =o[𝓝 0] (fun u : ℝ => u) := by
    simpa only [Real.arcsin_zero, sub_zero, smul_eq_mul, mul_one] using hd.isLittleO
  have htend : Tendsto (fun ε : ℝ => √ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcomp := (hlo.comp_tendsto htend).const_mul_left (-(2 / Real.pi))
  refine hcomp.congr' (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun _ => rfl)
  simp only [Function.comp_apply]
  ring


end GoemansWilliamsonCurve

end Cslib.Algorithms.Lean.MaxCut
