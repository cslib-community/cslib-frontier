/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Overlay

/-!
# Hirsch construction: `Clock`

Formalizes the `Clock` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `Tuned`, `upper`, `image`, `Coupler`, `Clocks`, `upper`, `time`, `read`,
  and 3 further definitions.

## Main results

* `tune`, `line_some`, `slack`, `lower`, `upper_of_attained`, `bound_mem`, `image_feasible`,
  `time_eq`, and 5 further theorems.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Clock` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch

variable {Coord Row : Type*}

/-- `Tuned` in the `Clock` stage of [OpenAI2026Hirsch]. -/
structure Tuned (block : Blocking Coord Row) (cap rho : ℝ) : Prop where
  /-- Field `unit` of `Tuned`. -/
  unit : block.UnitWeights
  /-- Field `positive` of `Tuned`. -/
  positive : 0 < rho
  /-- Field `slope` of `Tuned`. -/
  slope : ∀ row, |rho * block.slope row| < 1 / 4
  /-- Field `rhs` of `Tuned`. -/
  rhs : ∀ row time, |time| ≤ cap → |rho * (block.slice time).rhs row| ≤ 1 / 32

/-- Theorem `tune` in the `Clock` stage of [OpenAI2026Hirsch]. -/
theorem tune [Finite Row] {block : Blocking Coord Row} (hu : block.UnitWeights) (cap : ℝ) :
    ∃ eps > 0, ∀ rho : ℝ, 0 < rho → rho ≤ eps → Tuned block cap rho := by
  obtain ⟨bound, hb⟩ := (Set.finite_range
    (fun row => |block.slope row| * (1 + |cap|) + |block.offset row|)).bddAbove
  let val := max 1 bound
  have hv : 0 < val := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hh : ∀ row, |block.slope row| * (1 + |cap|) + |block.offset row| ≤ val :=
    fun row => (hb (mem_range_self row)).trans (le_max_right _ _)
  refine ⟨(1 / 32) / val, by positivity, fun rho hp hle => ⟨hu, hp, ?_, ?_⟩⟩
  · intro row
    have ht : |block.slope row| ≤ val := by
      nlinarith [hh row, abs_nonneg (block.offset row), abs_nonneg (block.slope row),
        abs_nonneg cap]
    rw [abs_mul, abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left ht hp.le, (le_div_iff₀ hv).mp hle]
  · intro row time ht
    have hr : |(block.slice time).rhs row| ≤ val := calc
      _ ≤ |block.slope row * time| + |block.offset row| := abs_add_le _ _
      _ ≤ |block.slope row| * (1 + |cap|) + |block.offset row| := by
        rw [abs_mul]
        gcongr
        linarith [le_abs_self cap]
      _ ≤ _ := hh row
    rw [abs_mul, abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left hr hp.le).trans ((le_div_iff₀ hv).mp hle)

namespace Tuned

variable {block : Blocking Coord Row} {cap rho : ℝ} (tune : Tuned block cap rho)

/-- Definition `upper` in the `Clock` stage of [OpenAI2026Hirsch]. -/
def upper (vec : Vec Coord) : Readings.Upper (Option Row) where
  slope row := row.elim 0 (fun src => rho * block.slope src)
  intercept row := row.elim cap (fun src => block.coeff src vec - rho * block.offset src)
  small := by rintro (_ | row); exacts [by norm_num, tune.slope row]

/-- Theorem `line_some` in the `Clock` stage of [OpenAI2026Hirsch]. -/
theorem line_some (vec : Vec Coord) (time : ℝ) (row : Row) :
    (tune.upper vec).line time (some row) = block.coeff row vec - rho *
      (block.slice time).rhs row := by
  simp [Readings.Upper.line, upper, Blocking.slice]
  ring

@[simp] theorem line_none (vec : Vec Coord) (time : ℝ) :
    (tune.upper vec).line time none = cap := by simp [Readings.Upper.line, upper]

/-- Definition `image` in the `Clock` stage of [OpenAI2026Hirsch]. -/
def image (vec : Vec Coord) (time reading : ℝ) : Timed Coord :=
  (time, rho⁻¹ • (vec - fun _ => reading))

/-- Theorem `slack` in the `Clock` stage of [OpenAI2026Hirsch]. -/
theorem slack (vec : Vec Coord) (time reading : ℝ) (row : Row) :
    rho * block.slack row (image (rho := rho) vec time reading) =
      (tune.upper vec).line time (some row) - reading := by
  rw [line_some]
  simp only [Blocking.slack, image, map_smul, map_sub, tune.unit.constant, smul_eq_mul,
    Blocking.slice]
  field_simp [tune.positive.ne']
  ring

variable [Fintype Row]

/-- Theorem `lower` in the `Clock` stage of [OpenAI2026Hirsch]. -/
theorem lower {vec : Vec Coord} {time floor : ℝ} (ht : |time| ≤ cap)
    (hf : ∀ idx, floor ≤ vec idx) (hc : floor ≤ cap) :
    floor - 1 / 32 ≤ (tune.upper vec).bound time := by
  apply Finset.le_inf' Finset.univ_nonempty
  rintro (_ | row) _
  · rw [line_none]
    linarith
  · rw [line_some]
    linarith [tune.unit.lower row hf, (abs_le.mp (tune.rhs row time ht)).2]

/-- Theorem `upper_of_attained` in the `Clock` stage of [OpenAI2026Hirsch]. -/
theorem upper_of_attained {vec : Vec Coord} {time floor : ℝ} (ht : |time| ≤ cap)
    (hf : ∃ idx, vec idx = floor) : (tune.upper vec).bound time ≤ floor + 1 / 32 := by
  obtain ⟨idx, hi⟩ := hf
  obtain ⟨row, hr⟩ := tune.unit.individual idx
  apply (Finset.inf'_le (s := Finset.univ) _ (Finset.mem_univ (some row))).trans
  rw [line_some, hr, LinearMap.proj_apply, hi]
  linarith [(abs_le.mp (tune.rhs row time ht)).1]

/-- Theorem `bound_mem` in the `Clock` stage of [OpenAI2026Hirsch]. -/
theorem bound_mem {vec : Vec Coord} (hf : ∀ idx, 1 ≤ vec idx) (hc : 1 ≤ cap) :
    ∀ time ∈ Icc (-cap) cap, (tune.upper vec).bound time ∈ Icc 0 cap := by
  intro time ht
  exact ⟨(by norm_num : (0 : ℝ) ≤ 1 - 1 / 32).trans (tune.lower (abs_le.mpr ht) hf hc),
    (Finset.inf'_le (s := Finset.univ) _ (Finset.mem_univ none)).trans_eq (tune.line_none vec time)⟩

/-- Theorem `image_feasible` in the `Clock` stage of [OpenAI2026Hirsch]. -/
theorem image_feasible (vec : Vec Coord) (time : ℝ) :
    image (rho := rho) vec time ((tune.upper vec).bound time) ∈ block.system.body := by
  apply (block.feasible _).mpr
  intro row
  apply (mul_nonneg_iff_of_pos_left tune.positive).mp
  rw [tune.slack]
  exact sub_nonneg.mpr (Finset.inf'_le (s := Finset.univ) _ (Finset.mem_univ (some row)))

end Tuned

/-- `Coupler` in the `Clock` stage of [OpenAI2026Hirsch]. -/
structure Coupler (Coord Row Resource ResRow : Type*) where
  /-- Field `clock` of `Coupler`. -/
  clock : Bool → Blocking Coord Row
  /-- Field `res` of `Coupler`. -/
  res : Blocking Resource ResRow
  /-- Field `cap` of `Coupler`. -/
  cap : ℝ
  /-- Field `cap_ge` of `Coupler`. -/
  cap_ge : 1 ≤ cap
  /-- Field `rho` of `Coupler`. -/
  rho : ℝ
  /-- Field `clockTune` of `Coupler`. -/
  clockTune : ∀ side, Tuned (clock side) cap rho
  /-- Field `resTune` of `Coupler`. -/
  resTune : Tuned res cap rho

namespace Coupler

variable {Resource ResRow : Type*} [Fintype Row] (cp : Coupler Coord Row Resource ResRow)

/-- Definition `Clocks` in the `Clock` stage of [OpenAI2026Hirsch]. -/
abbrev Clocks (Coord : Type*) := Bool → Vec Coord

/-- Definition `upper` in the `Clock` stage of [OpenAI2026Hirsch]. -/
def upper (vec : Clocks Coord) (side : Bool) := (cp.clockTune side).upper (vec side)

/-- Definition `time` in the `Clock` stage of [OpenAI2026Hirsch]. -/
def time (vec : Clocks Coord) := Readings.clock (cp.upper vec false) (cp.upper vec true)

/-- Definition `read` in the `Clock` stage of [OpenAI2026Hirsch]. -/
def read (vec : Clocks Coord) (side : Bool) := (cp.upper vec side).bound (cp.time vec)

/-- Theorem `time_eq` in the `Clock` stage of [OpenAI2026Hirsch]. -/
theorem time_eq (vec : Clocks Coord) : cp.time vec = cp.read vec false - cp.read vec true :=
  (Readings.fixed_point _ _ _).mp rfl

/-- Theorem `continuous_time` in the `Clock` stage of [OpenAI2026Hirsch]. -/
theorem continuous_time [Finite Coord] : Continuous cp.time := by
  let := Fintype.ofFinite Coord
  have hi : ∀ side row, Continuous (fun vec => (cp.upper vec side).intercept row) := by
    rintro side (_ | row)
    · exact continuous_const
    · exact (((cp.clock side).coeff row).continuous_of_finiteDimensional.comp
        (continuous_apply side)).sub continuous_const
  exact Readings.continuous_clock (hi false) (hi true)
    (fun _ => continuous_const) (fun _ => continuous_const)

/-- Theorem `time_bound` in the `Clock` stage of [OpenAI2026Hirsch]. -/
theorem time_bound {vec : Clocks Coord} (hf : ∀ side idx, 1 ≤ vec side idx) :
    |cp.time vec| ≤ cp.cap :=
  abs_le.mpr (Readings.bounded _ _ (zero_le_one.trans cp.cap_ge)
    ((cp.clockTune false).bound_mem (hf false) cp.cap_ge)
    ((cp.clockTune true).bound_mem (hf true) cp.cap_ge))

/-- Definition `clockPt` in the `Clock` stage of [OpenAI2026Hirsch]. -/
def clockPt (vec : Clocks Coord) (side : Bool) :=
  Tuned.image (rho := cp.rho) (vec side) (cp.time vec) (cp.read vec side)

/-- Definition `resPt` in the `Clock` stage of [OpenAI2026Hirsch]. -/
def resPt (vec : Clocks Coord) (slacks : Vec Resource) : Timed Resource :=
  Tuned.image (rho := cp.rho) slacks (cp.time vec) (-(cp.read vec false + cp.read vec true))

/-- Definition `upperSlack` in the `Clock` stage of [OpenAI2026Hirsch]. -/
def upperSlack (vec : Clocks Coord) (side : Bool) (row : Option Row) :=
  (cp.upper vec side).line (cp.time vec) row - cp.read vec side

/-- Theorem `upper_nonneg` in the `Clock` stage of [OpenAI2026Hirsch]. -/
theorem upper_nonneg (vec : Clocks Coord) (side : Bool) (row : Option Row) :
    0 ≤ cp.upperSlack vec side row :=
  sub_nonneg.mpr (Finset.inf'_le (s := Finset.univ) _ (Finset.mem_univ row))

/-- Theorem `upper_attained` in the `Clock` stage of [OpenAI2026Hirsch]. -/
theorem upper_attained (vec : Clocks Coord) (side : Bool) :
    ∃ row, cp.upperSlack vec side row = 0 := by
  obtain ⟨row, _, hr⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty ((cp.upper vec side).line (cp.time vec))
  exact ⟨row, sub_eq_zero.mpr hr.symm⟩

/-- Theorem `clock_tight` in the `Clock` stage of [OpenAI2026Hirsch]. -/
theorem clock_tight (vec : Clocks Coord) (side : Bool) (row : Row) :
    cp.upperSlack vec side (some row) = 0 ↔
      row ∈ (cp.clock side).system.active (cp.clockPt vec side) := by
  rw [Blocking.tight, upperSlack, upper, ← Tuned.slack, mul_eq_zero]
  simp [cp.resTune.positive.ne', clockPt]

end Coupler
end Cslib.Polyhedra.Hirsch
