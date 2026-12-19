/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Clock
public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Restriction

/-!
# Hirsch construction: `Elimination`

Formalizes the `Elimination` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `Triple`, `Triple.side`, `slope`, `factor`, `multiplier`, `intercept`, `combined`, `Active`.

## Main results

* `mult_pos`, `upper_eq`, `expansion`, `nonneg`, `zero_iff`, `feasible_of_combined`,
  `active_of_resource`, `active_of_clock`, and 1 further theorems.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Elimination` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch

variable {Coord Row Resource ResRow : Type*}

/-- Definition `Triple` in the `Elimination` stage of [OpenAI2026Hirsch]. -/
abbrev Triple (Row ResRow : Type*) := Option Row × Option Row × ResRow

/-- Definition `Triple.side` in the `Elimination` stage of [OpenAI2026Hirsch]. -/
def Triple.side : Triple Row ResRow → Bool → Option Row
  | (left, right, _), side => if side then right else left

/-- Resource row component of a `Triple`. -/
def Triple.res : Triple Row ResRow → ResRow
  | (_, _, res) => res

namespace Coupler

variable (cp : Coupler Coord Row Resource ResRow) (triple : Triple Row ResRow)

/-- Definition `slope` in the `Elimination` stage of [OpenAI2026Hirsch]. -/
def slope (side : Bool) := (cp.upper 0 side).slope (triple.side side)

/-- Definition `factor` in the `Elimination` stage of [OpenAI2026Hirsch]. -/
def factor := Readings.weight (cp.slope triple false) (cp.slope triple true)
  (cp.rho * cp.res.slope triple.res)

/-- Definition `multiplier` in the `Elimination` stage of [OpenAI2026Hirsch]. -/
def multiplier (side : Bool) := if side then 2 - cp.factor triple else cp.factor triple

/-- Theorem `mult_pos` in the `Elimination` stage of [OpenAI2026Hirsch]. -/
theorem mult_pos (side : Bool) : 0 < cp.multiplier triple side := by
  have hh := Readings.weights ((cp.upper 0 false).small (triple.side false))
    ((cp.upper 0 true).small (triple.side true)) (cp.resTune.slope triple.res)
  cases side
  · exact hh.1
  · exact sub_pos.mpr hh.2.1

/-- Definition `intercept` in the `Elimination` stage of [OpenAI2026Hirsch]. -/
def intercept (vec : Clocks Coord) (side : Bool) :=
  (cp.upper vec side).intercept (triple.side side)

/-- Definition `combined` in the `Elimination` stage of [OpenAI2026Hirsch]. -/
def combined (vec : Clocks Coord) (slacks : Vec Resource) :=
  cp.multiplier triple false * cp.intercept triple vec false +
  cp.multiplier triple true * cp.intercept triple vec true +
    cp.res.coeff triple.res slacks - cp.rho * cp.res.offset triple.res

variable [Fintype Row]

/-- Theorem `upper_eq` in the `Elimination` stage of [OpenAI2026Hirsch]. -/
theorem upper_eq (vec : Clocks Coord) (side : Bool) :
    cp.upperSlack vec side (triple.side side) =
      cp.intercept triple vec side - cp.slope triple side * cp.time vec - cp.read vec side := rfl

/-- Theorem `expansion` in the `Elimination` stage of [OpenAI2026Hirsch]. -/
theorem expansion (vec : Clocks Coord) (slacks : Vec Resource) :
    cp.combined triple vec slacks =
      cp.multiplier triple false * cp.upperSlack vec false (triple.side false) +
      cp.multiplier triple true * cp.upperSlack vec true (triple.side true) +
      cp.rho * cp.res.slack triple.res (cp.resPt vec slacks) := by
  have hh := Readings.eliminate (res := cp.rho * cp.res.slope triple.res)
    (Readings.denom_pos (cp.upper 0 false) (cp.upper 0 true)
      (triple.side false) (triple.side true)).ne'
    (cp.intercept triple vec false) (cp.intercept triple vec true)
    (cp.res.coeff triple.res slacks - cp.rho * cp.res.offset triple.res)
    (cp.read vec false) (cp.read vec true)
  rw [upper_eq, upper_eq, resPt, cp.resTune.slack, Tuned.line_some, cp.time_eq]
  unfold combined multiplier factor slope
  simp only [Bool.false_eq_true, ↓reduceIte, Blocking.slice]
  linear_combination hh

/-- Definition `Active` in the `Elimination` stage of [OpenAI2026Hirsch]. -/
def Active (vec : Clocks Coord) (slacks : Vec Resource) : Prop :=
  (∀ side, cp.upperSlack vec side (triple.side side) = 0) ∧
    triple.res ∈ cp.res.system.active (cp.resPt vec slacks)

/-- Theorem `nonneg` in the `Elimination` stage of [OpenAI2026Hirsch]. -/
theorem nonneg {vec : Clocks Coord} {slacks : Vec Resource}
    (hf : cp.resPt vec slacks ∈ cp.res.system.body) : 0 ≤ cp.combined triple vec slacks := by
  rw [cp.expansion]
  exact add_nonneg (add_nonneg (mul_nonneg (cp.mult_pos _ _).le (cp.upper_nonneg ..))
    (mul_nonneg (cp.mult_pos _ _).le (cp.upper_nonneg ..)))
    (mul_nonneg cp.resTune.positive.le ((cp.res.feasible _).mp hf _))

/-- Theorem `zero_iff` in the `Elimination` stage of [OpenAI2026Hirsch]. -/
theorem zero_iff {vec : Clocks Coord} {slacks : Vec Resource}
    (hf : cp.resPt vec slacks ∈ cp.res.system.body) :
    cp.combined triple vec slacks = 0 ↔ cp.Active triple vec slacks := by
  have hh := fun side =>
    mul_nonneg (cp.mult_pos triple side).le (cp.upper_nonneg vec side (triple.side side))
  have hr := mul_nonneg cp.resTune.positive.le ((cp.res.feasible _).mp hf triple.res)
  rw [expansion, add_eq_zero_iff_of_nonneg (add_nonneg (hh false) (hh true)) hr,
    add_eq_zero_iff_of_nonneg (hh false) (hh true)]
  simp [Active, Bool.forall_bool, Blocking.tight, (cp.mult_pos triple _).ne',
    cp.resTune.positive.ne']

/-- Theorem `feasible_of_combined` in the `Elimination` stage of [OpenAI2026Hirsch]. -/
theorem feasible_of_combined {vec : Clocks Coord} {slacks : Vec Resource}
    (hh : ∀ triple,
      0 ≤ cp.combined triple vec slacks) : cp.resPt vec slacks ∈ cp.res.system.body := by
  obtain ⟨left, hl⟩ := cp.upper_attained vec false
  obtain ⟨right, hr⟩ := cp.upper_attained vec true
  apply (cp.res.feasible _).mpr
  intro row
  have hv := hh (left, right, row)
  rw [expansion] at hv
  simpa [Triple.side, Triple.res, hl, hr, mul_nonneg_iff_of_pos_left cp.resTune.positive] using hv

/-- Theorem `active_of_resource` in the `Elimination` stage of [OpenAI2026Hirsch]. -/
theorem active_of_resource {vec : Clocks Coord} {slacks : Vec Resource} {row : ResRow}
    (hr : row ∈ cp.res.system.active (cp.resPt vec slacks)) :
    ∃ triple, cp.Active triple vec slacks ∧ triple.res = row := by
  obtain ⟨left, hl⟩ := cp.upper_attained vec false
  obtain ⟨right, hh⟩ := cp.upper_attained vec true
  exact ⟨(left, right, row), ⟨by rintro (_ | _) <;> assumption, hr⟩, rfl⟩

/-- Theorem `active_of_clock` in the `Elimination` stage of [OpenAI2026Hirsch]. -/
theorem active_of_clock {vec : Clocks Coord} {slacks : Vec Resource} {side : Bool} {row : Row}
    (ha : ∃ triple, cp.Active triple vec slacks)
    (hr : row ∈ (cp.clock side).system.active (cp.clockPt vec side)) :
    ∃ triple, cp.Active triple vec slacks ∧ triple.side side = some row := by
  obtain ⟨tr, hh, hres⟩ := ha
  have ht := (cp.clock_tight vec side row).mpr hr
  cases side
  · exact ⟨(some row, tr.2), ⟨by rintro (_ | _); exacts [ht, hh true], hres⟩, rfl⟩
  · exact ⟨(tr.1, some row, tr.2.2), ⟨by rintro (_ | _); exacts [hh false, ht], hres⟩, rfl⟩

/-- Theorem `affine_read` in the `Elimination` stage of [OpenAI2026Hirsch]. -/
theorem affine_read {first mid last : Clocks Coord}
    (hav : mid = (1 / 2 : ℝ) • (first + last))
    (hf : ∀ side, cp.upperSlack first side (triple.side side) = 0)
    (hm : ∀ side, cp.upperSlack mid side (triple.side side) = 0)
    (hl : ∀ side, cp.upperSlack last side (triple.side side) = 0) :
    cp.time mid = (cp.time first + cp.time last) / 2 ∧
      ∀ side, cp.read mid side = (cp.read first side + cp.read last side) / 2 := by
  have hint : ∀ side, 2 * cp.intercept triple mid side =
      cp.intercept triple first side + cp.intercept triple last side := by
    intro side
    unfold intercept upper Tuned.upper
    dsimp only
    cases triple.side side <;> simp [hav, map_smul, map_add] <;> ring
  simp only [upper_eq] at hf hm hl
  have diff : ∀ side, 2 * cp.read mid side - cp.read first side - cp.read last side =
      -cp.slope triple side * (2 * cp.time mid - cp.time first - cp.time last) := by
    intro side
    linarith [hint side, hf side, hm side, hl side]
  have he : (1 + cp.slope triple false - cp.slope triple true) *
      (2 * cp.time mid - cp.time first - cp.time last) = 0 := by
    linarith [diff false, diff true, cp.time_eq first, cp.time_eq mid, cp.time_eq last]
  have hn :=
    Readings.denom_pos (cp.upper 0 false) (cp.upper 0 true) (triple.side false) (triple.side true)
  have hz := (mul_eq_zero.mp he).resolve_left hn.ne'
  refine ⟨by linarith, fun side => ?_⟩
  have hh := diff side
  rw [hz, mul_zero] at hh
  linarith

end Coupler
end Cslib.Polyhedra.Hirsch
