/-
Copyright (c) 2021 Sébastien Gouëzel, Sam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Sam
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import CslibFrontier.Foundations.Analysis.Normed.CoveringNumber
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite nets for symmetric operator norms

The unit ball in a finite-dimensional real normed space has a `1 / q`-net containing at most
`(2 * q + 1) ^ dim` points. For a symmetric operator, a bound on its quadratic form on a single
net bounds its norm, with approximation factor `1 / (1 - 2 * ε)` for a net of radius `ε < 1/2`.

The net bound specializes `Cslib.Metric.internalCoveringNumber_closedBall_toNat_le`. The operator
estimate uses Mathlib's characterization of the norm of a symmetric operator by its Rayleigh
quotients.

## Main results

* `NormedSpace.exists_natInverseNet`: a net of radius `1 / q` with `(2 * q + 1) ^ dim` centers.
* `ContinuousLinearMap.opNorm_le_of_quadratic_net`: the quadratic-form net bound.
-/

public section

namespace NormedSpace

open Metric

/-- The unit ball has a net of radius `1 / q` with at most `(2 * q + 1) ^ dim` centers,
all of which belong to the unit ball. -/
theorem exists_natInverseNet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q : ℕ) (hq : 0 < q) :
    ∃ s : Finset E, s.card ≤ (2 * q + 1) ^ Module.finrank ℝ E ∧
      (∀ x ∈ s, ‖x‖ ≤ 1) ∧ ∀ x, ‖x‖ ≤ 1 → ∃ y ∈ s, ‖x - y‖ ≤ (1 : ℝ) / q := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hε : (0 : ℝ) < 1 / q := one_div_pos.mpr hq'
  have hlt : Cslib.Metric.internalCoveringNumber (closedBall (0 : E) 1) (1 / q) < ⊤ :=
    (Cslib.Metric.internalCoveringNumber_le_packingNumber _ hε.le).trans_lt
      (Cslib.Metric.packingNumber_closedBall_lt_top (0 : E) zero_le_one hε)
  obtain ⟨s, hcard, hs, hcov⟩ := Cslib.Metric.exists_internalCover_of_lt_top hlt
  refine ⟨s, ?_, fun x hx => by simpa only [mem_closedBall, dist_zero_right] using hs x hx,
    fun x hx => ?_⟩
  · have hbound := Cslib.Metric.internalCoveringNumber_closedBall_toNat_le (0 : E) zero_le_one hε
    rw [← hcard, ENat.toNat_natCast] at hbound
    have hbase : 1 + 2 * (1 : ℝ) / (1 / (q : ℝ)) = ((2 * q + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [hbase] at hbound
    exact_mod_cast hbound
  · obtain ⟨y, hy, hxy⟩ := hcov x (by simpa only [mem_closedBall, dist_zero_right] using hx)
    exact ⟨y, hy, by simpa only [dist_eq_norm] using hxy⟩

end NormedSpace

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic form on an `ε`-net of the unit ball bounds the norm of a symmetric operator,
with approximation factor `1 / (1 - 2 * ε)`. -/
theorem opNorm_le_of_quadratic_net (T : E →L[ℝ] E) (hT : T.IsSymmetric) (s : Finset E)
    {ε C : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1 / 2) (hC : 0 ≤ C)
    (hs : ∀ y ∈ s, ‖y‖ ≤ 1)
    (hnet : ∀ x, ‖x‖ ≤ 1 → ∃ y ∈ s, ‖x - y‖ ≤ ε)
    (hbound : ∀ y ∈ s, |inner ℝ (T y) y| ≤ C) : ‖T‖ ≤ C / (1 - 2 * ε) := by
  have hstep : ‖T‖ ≤ C + 2 * ε * ‖T‖ := by
    conv_lhs => rw [T.norm_eq_iSup_rayleighQuotient hT]
    apply ciSup_le
    intro x
    by_cases hx : x = 0
    · simp only [hx, rayleighQuotient_apply_zero, abs_zero]
      positivity
    let u := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := norm_smul_inv_norm hx
    have hq : T.rayleighQuotient u = T.rayleighQuotient x :=
      T.rayleigh_smul x (inv_ne_zero (norm_ne_zero_iff.mpr hx))
    rw [← hq]
    simp only [rayleighQuotient, reApplyInnerSelf_apply, RCLike.re_to_real, hu, one_pow, div_one]
    obtain ⟨y, hy, huy⟩ := hnet u hu.le
    have hTu : ‖T (u - y)‖ ≤ ‖T‖ * ε :=
      (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left huy (norm_nonneg T))
    have hTy : ‖T y‖ ≤ ‖T‖ := by
      simpa only [mul_one] using
        (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hs y hy) (norm_nonneg T))
    have hd : |inner ℝ (T u) u - inner ℝ (T y) y| ≤ 2 * ε * ‖T‖ := by
      calc
        |inner ℝ (T u) u - inner ℝ (T y) y| =
            |inner ℝ (T (u - y)) u + inner ℝ (T y) (u - y)| := by
          rw [map_sub, inner_sub_left, inner_sub_right]
          congr 1
          ring
        _ ≤ |inner ℝ (T (u - y)) u| + |inner ℝ (T y) (u - y)| := abs_add_le _ _
        _ ≤ ‖T (u - y)‖ * ‖u‖ + ‖T y‖ * ‖u - y‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ ≤ ‖T‖ * ε * 1 + ‖T‖ * ε := by gcongr; exact hu.le
        _ = 2 * ε * ‖T‖ := by ring
    calc
      |inner ℝ (T u) u| =
          |inner ℝ (T y) y + (inner ℝ (T u) u - inner ℝ (T y) y)| := by congr 1; ring
      _ ≤ |inner ℝ (T y) y| + |inner ℝ (T u) u - inner ℝ (T y) y| := abs_add_le _ _
      _ ≤ C + 2 * ε * ‖T‖ := add_le_add (hbound y hy) hd
  apply (le_div_iff₀ (by linarith : 0 < 1 - 2 * ε)).2
  nlinarith

end ContinuousLinearMap
