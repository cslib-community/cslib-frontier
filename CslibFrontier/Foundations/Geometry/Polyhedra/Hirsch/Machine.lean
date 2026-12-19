/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.RedSlacks

/-!
# Hirsch construction: `Machine`

Formalizes the `Machine` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `Machine`, `Bucket`, `Slot`, `parts`, `prog`, `Coord`, `Point`, `Trip`,
  and 17 further definitions.

## Main results

* `chosen_group`, `clockMap_mono`, `chosenMap_mono`, `normal_mono`, `normal_pos`, `intercept_eq`,
  `chosen_eq`, `slack_eq`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Machine` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch

/-- `Machine` in the `Machine` stage of [OpenAI2026Hirsch]. -/
structure Machine where
  /-- Field `sched` of `Machine`. -/
  sched : Package
  /-- Field `clock` of `Machine`. -/
  clock : Package
  /-- Field `client` of `Machine`. -/
  client : Program
  /-- Field `buckets` of `Machine`. -/
  buckets : ℕ
  /-- Field `paint` of `Machine`. -/
  paint : Coloring sched client buckets
  /-- Field `ClockRow` of `Machine`. -/
  ClockRow : Type
  /-- Field `ResRow` of `Machine`. -/
  ResRow : Type
  [clockFinite : Fintype ClockRow]
  [resFinite : Fintype ResRow]
  /-- Field `cp` of `Machine`. -/
  cp : Coupler clock.prog.Coord ClockRow client.Coord ResRow
  /-- Field `Piece` of `Machine`. -/
  Piece : Type
  [pieceFinite : Fintype Piece]
  [pieceNonempty : Nonempty Piece]
  /-- Field `slope` of `Machine`. -/
  slope : Fin buckets → Bool → Piece → ℝ
  /-- Field `offset` of `Machine`. -/
  offset : Fin buckets → Bool → Piece → ℝ
  /-- Field `scale` of `Machine`. -/
  scale : ℝ
  /-- Field `positive` of `Machine`. -/
  positive : 0 < scale

attribute [instance] Machine.clockFinite Machine.resFinite Machine.pieceFinite Machine.pieceNonempty

namespace Machine

variable (mach : Machine)

/-- Definition `Bucket` in the `Machine` stage of [OpenAI2026Hirsch]. -/
abbrev Bucket := Fin mach.buckets
/-- Definition `Slot` in the `Machine` stage of [OpenAI2026Hirsch]. -/
abbrev Slot := Option (mach.Bucket × Bool)
/-- Definition `parts` in the `Machine` stage of [OpenAI2026Hirsch]. -/
abbrev parts (slot : mach.Slot) : Package := Option.rec mach.sched (fun _ => mach.clock) slot
/-- Definition `prog` in the `Machine` stage of [OpenAI2026Hirsch]. -/
abbrev prog := Program.join fun slot => (mach.parts slot).prog
/-- Definition `Coord` in the `Machine` stage of [OpenAI2026Hirsch]. -/
abbrev Coord := Package.Coords mach.parts
/-- Definition `Point` in the `Machine` stage of [OpenAI2026Hirsch]. -/
abbrev Point := Timed mach.Coord
/-- Definition `Trip` in the `Machine` stage of [OpenAI2026Hirsch]. -/
abbrev Trip := Triple mach.ClockRow mach.ResRow
/-- Definition `Picks` in the `Machine` stage of [OpenAI2026Hirsch]. -/
abbrev Picks (bucket : mach.Bucket) (tr : mach.Trip) :=
  mach.paint.Pick bucket (mach.cp.res.support tr.res)
/-- Definition `Action` in the `Machine` stage of [OpenAI2026Hirsch]. -/
abbrev Action := Σ bucket, Σ tr, mach.Picks bucket tr

/-- Triple component of a `Machine.Action`. -/
def Action.trip : mach.Action → mach.Trip
  | ⟨_, tr, _⟩ => tr

/-- Pick component of a `Machine.Action`. -/
def Action.picks : (act : mach.Action) → mach.Picks act.1 (Action.trip mach act)
  | ⟨_, _, pick⟩ => pick
/-- Definition `Ordinary` in the `Machine` stage of [OpenAI2026Hirsch]. -/
abbrev Ordinary := {row : mach.sched.Row // mach.paint.color row = none}
/-- Definition `FloorRow` in the `Machine` stage of [OpenAI2026Hirsch]. -/
abbrev FloorRow := mach.Bucket × Bool × mach.Piece × mach.clock.prog.Coord
/-- Definition `Row` in the `Machine` stage of [OpenAI2026Hirsch]. -/
abbrev Row := mach.Ordinary ⊕ mach.FloorRow ⊕ mach.Action

/-- Definition `schedPt` in the `Machine` stage of [OpenAI2026Hirsch]. -/
def schedPt : mach.Point →ₗ[ℝ] Timed mach.sched.prog.Coord :=
  Package.projectPoint mach.parts none

/-- Definition `clocks` in the `Machine` stage of [OpenAI2026Hirsch]. -/
def clocks (bucket : mach.Bucket) : Vec mach.Coord →ₗ[ℝ] Coupler.Clocks mach.clock.prog.Coord :=
  LinearMap.pi fun side => Package.project mach.parts (some (bucket, side))

/-- Definition `minimum` in the `Machine` stage of [OpenAI2026Hirsch]. -/
def minimum (bucket : mach.Bucket) (pt : mach.Point) : Vec mach.client.Coord :=
  mach.scale • mach.paint.minimum bucket (mach.schedPt pt)

/-- Definition `floor` in the `Machine` stage of [OpenAI2026Hirsch]. -/
def floor (bucket : mach.Bucket) (side : Bool) (time : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun piece => mach.slope bucket side piece * time + mach.offset bucket side piece)

/-- Definition `chosen` in the `Machine` stage of [OpenAI2026Hirsch]. -/
def chosen (act : mach.Action) (idx : mach.client.Coord) : mach.sched.Row :=
  mach.paint.picked act.1 (Action.picks mach act) idx

/-- Theorem `chosen_group` in the `Machine` stage of [OpenAI2026Hirsch]. -/
theorem chosen_group (act : mach.Action) (idx : mach.client.Coord) :
    mach.chosen act idx ∈ mach.paint.group act.1 idx := (mach.paint.picked _ _ _).property

/-- Definition `chosenVec` in the `Machine` stage of [OpenAI2026Hirsch]. -/
def chosenVec (act : mach.Action) (pt : mach.Point) : Vec mach.client.Coord :=
  fun idx => mach.scale * mach.sched.block.slack (mach.chosen act idx) (mach.schedPt pt)

/-- Definition `chosenMap` in the `Machine` stage of [OpenAI2026Hirsch]. -/
def chosenMap (act : mach.Action) : Vec mach.Coord →ₗ[ℝ] Vec mach.client.Coord :=
  LinearMap.pi fun idx => (Package.combined mach.parts).coeff ⟨none, mach.chosen act idx⟩

/-- Definition `clockMap` in the `Machine` stage of [OpenAI2026Hirsch]. -/
def clockMap (act : mach.Action) (side : Bool) : Vec mach.Coord →ₗ[ℝ] ℝ :=
  ((Action.trip mach act).side side).elim 0 fun row =>
    ((mach.cp.clock side).coeff row).comp (Package.project mach.parts (some (act.1, side)))

/-- Definition `normal` in the `Machine` stage of [OpenAI2026Hirsch]. -/
def normal (act : mach.Action) : Vec mach.Coord →ₗ[ℝ] ℝ :=
  mach.cp.multiplier (Action.trip mach act) false • mach.clockMap act false +
    mach.cp.multiplier (Action.trip mach act) true • mach.clockMap act true +
    mach.scale • (mach.cp.res.coeff (Action.trip mach act).res).comp (mach.chosenMap act)

/-- Definition `actSlope` in the `Machine` stage of [OpenAI2026Hirsch]. -/
def actSlope (act : mach.Action) :=
  mach.scale *
    mach.cp.res.coeff (Action.trip mach act).res (mach.sched.block.slope ∘ mach.chosen act)

/-- Definition `actOffset` in the `Machine` stage of [OpenAI2026Hirsch]. -/
def actOffset (act : mach.Action) :=
  mach.scale *
    mach.cp.res.coeff (Action.trip mach act).res (mach.sched.block.offset ∘ mach.chosen act) -
    mach.cp.combined (Action.trip mach act) 0 0

/-- Theorem `clockMap_mono` in the `Machine` stage of [OpenAI2026Hirsch]. -/
theorem clockMap_mono (act : mach.Action) (side : Bool) : Monotone (mach.clockMap act side) := by
  unfold clockMap
  cases (Action.trip mach act).side side with
  | none => exact monotone_const
  | some row => exact fun _ _ hh => (mach.cp.clock side).monotone row (fun _ => hh _)

/-- Theorem `chosenMap_mono` in the `Machine` stage of [OpenAI2026Hirsch]. -/
theorem chosenMap_mono (act : mach.Action) : Monotone (mach.chosenMap act) :=
  fun _ _ hh _ => (Package.combined mach.parts).monotone _ hh

/-- Theorem `normal_mono` in the `Machine` stage of [OpenAI2026Hirsch]. -/
theorem normal_mono (act : mach.Action) : Monotone (mach.normal act) := by
  intro first last hh
  have hc := fun side => mul_le_mul_of_nonneg_left (mach.clockMap_mono act side hh)
    (mach.cp.mult_pos (Action.trip mach act) side).le
  exact add_le_add (add_le_add (hc false) (hc true))
    (mul_le_mul_of_nonneg_left (mach.cp.res.monotone _ (mach.chosenMap_mono act hh))
      mach.positive.le)

/-- Theorem `normal_pos` in the `Machine` stage of [OpenAI2026Hirsch]. -/
theorem normal_pos (act : mach.Action) : 0 < mach.normal act 1 := by
  have hc : ∀ side, 0 ≤ mach.cp.multiplier act.2.1 side * mach.clockMap act side 1 := by
    intro side
    refine mul_nonneg (mach.cp.mult_pos _ _).le ?_
    simpa using mach.clockMap_mono act side (show (0 : Vec mach.Coord) ≤ 1 from zero_le_one)
  exact add_pos_of_nonneg_of_pos (add_nonneg (hc false) (hc true))
    (mul_pos mach.positive
      (mach.cp.res.strict_pos _ (fun _ => (Package.combined mach.parts).positive _)))

/-- Definition `block` in the `Machine` stage of [OpenAI2026Hirsch]. -/
def block : Blocking mach.Coord mach.Row where
  coeff
    | .inl row => (Package.combined mach.parts).coeff ⟨none, row.val⟩
    | .inr (.inl (bucket, side, _, idx)) => LinearMap.proj ⟨some (bucket, side), idx⟩
    | .inr (.inr act) => mach.normal act
  slope
    | .inl row => mach.sched.block.slope row.val
    | .inr (.inl (bucket, side, piece, _)) => mach.slope bucket side piece
    | .inr (.inr act) => mach.actSlope act
  offset
    | .inl row => mach.sched.block.offset row.val
    | .inr (.inl (bucket, side, piece, _)) => mach.offset bucket side piece
    | .inr (.inr act) => mach.actOffset act
  monotone := by
    rintro (row | ⟨bucket, side, piece, idx⟩ | act)
    · exact (Package.combined mach.parts).monotone _
    · exact fun _ _ hh => hh _
    · exact mach.normal_mono act
  positive := by
    rintro (row | ⟨bucket, side, piece, idx⟩ | act)
    · exact (Package.combined mach.parts).positive _
    · exact zero_lt_one
    · exact mach.normal_pos act
  individual := by
    rintro ⟨_ | ⟨bucket, side⟩, idx⟩
    · obtain ⟨row, weight, hr, hw, he⟩ := mach.paint.ordinary idx
      refine ⟨.inl ⟨row, hr⟩, weight, hw, ?_⟩
      change (mach.sched.block.coeff row).comp _ = _
      rw [he]
      rfl
    · exact ⟨.inr (.inl (bucket, side, Classical.arbitrary _, idx)), 1, one_pos,
      (one_smul _ _).symm⟩

/-- Theorem `intercept_eq` in the `Machine` stage of [OpenAI2026Hirsch]. -/
theorem intercept_eq (act : mach.Action) (side : Bool) (vec : Vec mach.Coord) :
    mach.cp.intercept (Action.trip mach act) (mach.clocks act.1 vec) side =
      mach.clockMap act side vec + mach.cp.intercept (Action.trip mach act) 0 side := by
  unfold Coupler.intercept Coupler.upper Tuned.upper clockMap
  dsimp only
  cases (Action.trip mach act).side side with
  | none => simp
  | some row => simp [clocks, sub_eq_add_neg]

/-- Theorem `chosen_eq` in the `Machine` stage of [OpenAI2026Hirsch]. -/
theorem chosen_eq (act : mach.Action) (pt : mach.Point) :
    mach.chosenVec act pt = mach.scale • (mach.chosenMap act pt.2 -
      (pt.1 • (mach.sched.block.slope ∘ mach.chosen act) +
        mach.sched.block.offset ∘ mach.chosen act)) := by
  funext idx
  change mach.scale * (_ - (_ * pt.1 + _)) = mach.scale * (_ - (pt.1 * _ + _))
  rw [mul_comm _ pt.1]
  rfl

/-- Theorem `slack_eq` in the `Machine` stage of [OpenAI2026Hirsch]. -/
theorem slack_eq (act : mach.Action) (pt : mach.Point) :
    mach.block.slack (.inr (.inr act)) pt =
      mach.cp.combined (Action.trip mach act) (mach.clocks act.1 pt.2) (mach.chosenVec act pt) := by
  change mach.normal act pt.2 - (mach.actSlope act * pt.1 + mach.actOffset act) = _
  unfold normal actSlope actOffset Coupler.combined
  rw [intercept_eq, intercept_eq, chosen_eq]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_add,
    map_sub, map_smul, map_zero, smul_eq_mul]
  ring

end Machine
end Cslib.Polyhedra.Hirsch
