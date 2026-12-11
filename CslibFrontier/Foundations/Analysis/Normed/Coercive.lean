/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Normed/Module/FiniteDimension.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Positive definite bilinear forms are coercive in finite dimension

On a finite-dimensional real normed space, a continuous bilinear form `B` with `0 < B v v` for
every `v ≠ 0` is coercive (`isCoercive_of_forall_pos`): some `C > 0` has `C ‖u‖ ‖u‖ ≤ B u u` for
every `u`. The constant is the minimum of `v ↦ B v v` on the unit sphere, which is compact. No
inner product is used, and the norm is arbitrary.

This is coercivity of a bilinear form in the sense of Mathlib's `IsCoercive` (as in the Lax-Milgram
theorem), not the coercivity of an objective with compact sublevel sets used in
`CslibFrontier/Foundations/Analysis/CoerciveMinimum.lean`.

## Main results

* `isCoercive_of_forall_pos`: a positive definite continuous bilinear form on a
  finite-dimensional real normed space is `IsCoercive`.
-/

public section

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In finite dimension, a continuous bilinear form that is positive on every nonzero vector is
coercive: `B u u` is at least a positive multiple of `‖u‖ * ‖u‖`, the multiple being the minimum
of `B v v` on the unit sphere. -/
theorem isCoercive_of_forall_pos [FiniteDimensional ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ v, v ≠ 0 → 0 < B v v) : IsCoercive B := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨1, one_pos, fun u => ?_⟩
    rw [Subsingleton.elim u 0]
    simp
  obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn (f := fun v => B v v)
    (NormedSpace.sphere_nonempty.2 zero_le_one)
    (B.continuous.clm_apply continuous_id).continuousOn
  have hv₀0 : v₀ ≠ 0 := ne_zero_of_mem_unit_sphere ⟨v₀, hv₀⟩
  refine ⟨B v₀ v₀, hB v₀ hv₀0, fun u => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hw : ‖u‖⁻¹ • u ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm (𝕜 := ℝ) hu
  have hle : B v₀ v₀ ≤ B (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) := isMinOn_iff.1 hmin _ hw
  have hscale : B (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) = ‖u‖⁻¹ * ‖u‖⁻¹ * B u u := by
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hscale] at hle
  have h2 : 0 < ‖u‖ * ‖u‖ := mul_pos hn hn
  calc B v₀ v₀ * ‖u‖ * ‖u‖ = B v₀ v₀ * (‖u‖ * ‖u‖) := by ring
    _ ≤ ‖u‖⁻¹ * ‖u‖⁻¹ * B u u * (‖u‖ * ‖u‖) := mul_le_mul_of_nonneg_right hle h2.le
    _ = B u u := by field_simp
