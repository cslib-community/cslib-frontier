/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Programs

/-!
# Hirsch construction: `Normalization`

Formalizes the `Normalization` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `UnitWeights`, `normalize`, `slack`.

## Main results

* `UnitWeights.constant`, `UnitWeights.lower`, `UnitWeights.individual`, `unit_normalize`,
  `feasible`, `tight`, `slack_normalize`, `support_normalize`, and 2 further theorems.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Normalization` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set Module

namespace Cslib.Polyhedra.Hirsch.Blocking

variable {Coord Row Other : Type*} (block : Blocking Coord Row)

/-- Definition `UnitWeights` in the `Normalization` stage of [OpenAI2026Hirsch]. -/
def UnitWeights : Prop := ∀ row, block.coeff row 1 = 1

/-- Theorem `UnitWeights.constant` in the `Normalization` stage of [OpenAI2026Hirsch]. -/
theorem UnitWeights.constant {block : Blocking Coord Row} (hu : block.UnitWeights)
    (row : Row) (value : ℝ) : block.coeff row (fun _ => value) = value := by
  have hconst : (fun _ : Coord => value) = value • (1 : Vec Coord) := by
    ext
    simp
  rw [hconst, map_smul, hu row, smul_eq_mul, mul_one]

/-- Theorem `UnitWeights.lower` in the `Normalization` stage of [OpenAI2026Hirsch]. -/
theorem UnitWeights.lower {block : Blocking Coord Row} (hu : block.UnitWeights)
    (row : Row) {vec : Vec Coord} {value : ℝ} (hh : ∀ idx, value ≤ vec idx) :
    value ≤ block.coeff row vec :=
  (hu.constant row value).symm.trans_le (block.monotone row hh)

/-- Theorem `UnitWeights.individual` in the `Normalization` stage of [OpenAI2026Hirsch]. -/
theorem UnitWeights.individual {block : Blocking Coord Row} (hu : block.UnitWeights) (idx : Coord) :
    ∃ row, block.coeff row = LinearMap.proj idx := by
  obtain ⟨row, weight, _, he⟩ := block.individual idx
  have hh := hu row
  simp only [he, LinearMap.smul_apply, LinearMap.proj_apply, Pi.one_apply, smul_eq_mul,
    mul_one] at hh
  exact ⟨row, by simp [he, hh]⟩

/-- Definition `normalize` in the `Normalization` stage of [OpenAI2026Hirsch]. -/
def normalize : Blocking Coord Row where
  coeff row := (block.coeff row 1)⁻¹ • block.coeff row
  slope row := (block.coeff row 1)⁻¹ * block.slope row
  offset row := (block.coeff row 1)⁻¹ * block.offset row
  monotone row := fun _ _ hh => mul_le_mul_of_nonneg_left (block.monotone row hh)
    (inv_nonneg.mpr (block.positive row).le)
  positive row := mul_pos (inv_pos.mpr (block.positive row)) (block.positive row)
  individual idx := by
    obtain ⟨row, weight, hw, he⟩ := block.individual idx
    exact ⟨row, _, mul_pos (inv_pos.mpr (block.positive row)) hw, by rw [he, smul_smul]⟩

/-- Theorem `unit_normalize` in the `Normalization` stage of [OpenAI2026Hirsch]. -/
theorem unit_normalize : block.normalize.UnitWeights :=
  fun row => inv_mul_cancel₀ (block.positive row).ne'

/-- Definition `slack` in the `Normalization` stage of [OpenAI2026Hirsch]. -/
def slack (row : Row) (pt : Timed Coord) : ℝ :=
  block.coeff row pt.2 - (block.slope row * pt.1 + block.offset row)

/-- Theorem `feasible` in the `Normalization` stage of [OpenAI2026Hirsch]. -/
theorem feasible (pt : Timed Coord) : pt ∈ block.system.body ↔ ∀ row, 0 ≤ block.slack row pt := by
  rw [← mem_slice]
  simp [InequalitySystem.body, slice, slack]

/-- Theorem `tight` in the `Normalization` stage of [OpenAI2026Hirsch]. -/
theorem tight (pt : Timed Coord) (row : Row) :
    row ∈ block.system.active pt ↔ block.slack row pt = 0 := by
  rw [← active_slice]
  simp [slice, InequalitySystem.active, slack, sub_eq_zero]

/-- Theorem `slack_normalize` in the `Normalization` stage of [OpenAI2026Hirsch]. -/
theorem slack_normalize (row : Row) (pt : Timed Coord) :
    block.normalize.slack row pt = (block.coeff row 1)⁻¹ * block.slack row pt := by
  simp only [slack, normalize, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Theorem `support_normalize` in the `Normalization` stage of [OpenAI2026Hirsch]. -/
theorem support_normalize (row : Row) : block.normalize.support row = block.support row := by
  ext idx
  simp [support, normalize, (block.positive row).ne']

/-- Theorem `admissible_normalize` in the `Normalization` stage of [OpenAI2026Hirsch]. -/
theorem admissible_normalize (viable : Set Coord → Prop) (limit : ℕ) :
    block.normalize.admissible viable limit = block.admissible viable limit := by
  have ha : ∀ pt, block.normalize.system.active pt = block.system.active pt := by
    intro pt
    ext row
    simp [tight, slack_normalize, (block.positive row).ne']
  have hb : block.normalize.system.body = block.system.body := by
    ext pt
    simp only [feasible, slack_normalize,
      mul_nonneg_iff_of_pos_left (inv_pos.mpr (block.positive _))]
  have hk : ∀ rows, (block.normalize.slice 0).directions rows = (block.slice 0).directions rows :=
    by
    intro rows
    ext dir
    simp [InequalitySystem.mem_directions, slice, normalize, (block.positive _).ne']
  have hn : ∀ rows usable,
      block.normalize.nullspace rows usable = block.nullspace rows usable := by
    intro rows usable
    rw [nullspace, hk]
    rfl
  have hfd : ∀ pt usable,
      FiniteDimensional ℝ (block.normalize.nullspace (block.normalize.system.active pt) usable) ↔
        FiniteDimensional ℝ (block.nullspace (block.system.active pt) usable) := fun pt usable => by
    rw [ha, hn]
  have hr : ∀ pt usable,
      finrank ℝ (block.normalize.nullspace (block.normalize.system.active pt) usable) =
        finrank ℝ (block.nullspace (block.system.active pt) usable) := fun pt usable => by
    rw [ha, hn]
  simp only [admissible, certified, hfd, hr, ha, hb, support_normalize]

/-- Theorem `admissible_of_tight` in the `Normalization` stage of [OpenAI2026Hirsch]. -/
theorem admissible_of_tight [Finite Coord] {other : Blocking Coord Other}
    {viable : Set Coord → Prop} {limit : ℕ} {src dst : Timed Coord}
    (hp : src ∈ other.admissible viable limit) (hf : dst ∈ block.system.body)
    (hw : block.coeff '' block.system.active dst = other.coeff '' other.system.active src) :
    dst ∈ block.admissible viable limit := by
  obtain ⟨_, usable, hv, hs, _, hd⟩ := hp
  refine ⟨hf, usable, hv, ?_, inferInstance, le_trans (Submodule.finrank_mono ?_) hd⟩
  · intro row hr
    obtain ⟨idx, hi, he⟩ := hw.subset (mem_image_of_mem _ hr)
    simpa [support, he] using hs idx hi
  · rintro dir ⟨hu, hh⟩
    refine ⟨hu, (InequalitySystem.mem_directions _).mpr (fun row hr => ?_)⟩
    obtain ⟨idx, hi, he⟩ := hw.symm.subset (mem_image_of_mem _ hr)
    change other.coeff row dir = 0
    rw [← he]
    exact (InequalitySystem.mem_directions _).mp hh idx hi

end Cslib.Polyhedra.Hirsch.Blocking
