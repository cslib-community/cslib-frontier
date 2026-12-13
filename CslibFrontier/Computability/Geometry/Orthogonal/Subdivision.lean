/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.Subdivision
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Primitives
public import CslibFrontier.Computability.Geometry.Orthogonal.Encoding
import CslibFrontier.Computability.Geometry.Orthogonal.PointPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.PolyTime

/-!
# Native polynomial-time bounded orthogonal subdivision

Coordinates use the existing binary integer encoding. The per-segment step budget is unary;
enumerating an unbounded binary-coordinate segment can require exponentially many output points.
`subdivideWithin_eq_subdivide` recovers the full geometric subdivision when its budget suffices.

## Main definitions

Uses the point and route encodings from `Orthogonal.Encoding`.

## Main results

* `Cslib.Orthogonal.computableInPolyTime_subdivideWithin`: native plain polynomial-time
  computation of bounded subdivision with binary coordinates and unary budget.

## References

This bounded compiler is an original construction.
-/

public section

namespace Cslib.Orthogonal

open Turing.MultiTapeTM

private theorem computable_length :
    ComputableInPolyTime (fun p : Point × Point => length p.1 p.2)
      (encProd encPoint encPoint) encNat := by
  polytime [length, encPoint]

attribute [local fun_prop] computable_length computableInPolyTime_direction

/-- Input bundle `(start, stop, step)` for advancing along an orthogonal segment. -/
private structure SegmentStepIn where
  /-- Starting grid point of the segment. -/
  start : Point
  /-- Ending grid point of the segment. -/
  stop : Point
  /-- Non-negative step offset along the segment direction. -/
  step : ℕ

/-- Private right-nested `encProd` framing for `SegmentStepIn`: `start` (`encPoint`), `stop`
(`encPoint`), and unary `step` (`encUnary`) in field order. Purely private flattened helper
replacing `(Point × Point) × ℕ` in `computable_advance` (reassociating the left-nested
endpoint pair); does not affect any public encoding. -/
private enc_structure encSegmentStepIn : SegmentStepIn where
  start : encPoint, stop : encPoint, step : encUnary

private theorem computable_advance :
    ComputableInPolyTime (fun s : SegmentStepIn =>
      s.start + s.step • direction s.start s.stop)
      encSegmentStepIn encPoint := by
  have _ : ComputableInPolyTime (fun s : SegmentStepIn => (s.step : ℤ))
      encSegmentStepIn encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (by polytime)
  have _ : ComputableInPolyTime (fun s : SegmentStepIn => direction s.start s.stop)
      encSegmentStepIn encPoint := by polytime
  change ComputableInPolyTime (fun s : SegmentStepIn =>
      (s.start.1 + (s.step : ℤ) * (direction s.start s.stop).1,
        s.start.2 + (s.step : ℤ) * (direction s.start s.stop).2))
      encSegmentStepIn encPoint
  unfold encPoint at *
  polytime

attribute [local fun_prop] computable_advance

private theorem computable_consecutivePairs :
    ComputableInPolyTime List.consecutivePairs encRoute (encList (encProd encPoint encPoint)) := by
  polytime [List.consecutivePairs, encRoute]

private theorem computable_last :
    ComputableInPolyTime (fun r : Route => r.getLast?.toList) (encList encPoint)
      (encList encPoint) := by
  simp only [List.getLast?_eq_head?_reverse, ← List.take_one]
  polytime

attribute [local fun_prop] computable_consecutivePairs computable_last

/-- Input bundle `(budget, start, stop)` for enumerating a bounded prefix of a segment. -/
private structure SegmentPrefixIn where
  /-- Maximum number of segment steps to emit. -/
  budget : ℕ
  /-- Starting grid point of the segment. -/
  start : Point
  /-- Ending grid point of the segment. -/
  stop : Point

/-- Private right-nested `encProd` framing for `SegmentPrefixIn`: unary `budget` (`encUnary`),
`start` (`encPoint`), and `stop` (`encPoint`) in field order, matching
`encProd encUnary (encProd encPoint encPoint)` bit-for-bit. -/
private enc_structure encSegmentPrefixIn : SegmentPrefixIn where
  budget : encUnary, start : encPoint, stop : encPoint

private theorem computable_prefix :
    ComputableInPolyTime (fun s : SegmentPrefixIn =>
      (List.range (min s.budget (length s.start s.stop))).map
        fun i => s.start + i • direction s.start s.stop)
      encSegmentPrefixIn (encList encPoint) := by
  have _ : ComputableInPolyTime (fun s : SegmentPrefixIn =>
      min s.budget (length s.start s.stop))
      encSegmentPrefixIn encUnary :=
    ComputableInPolyTime.binary_min_unary' (by polytime) (by polytime)
  exact ComputableInPolyTime.mapWithInput (by polytime)
    (computable_advance.comp'
      (g := fun p : SegmentPrefixIn × ℕ => (⟨p.1.start, p.1.stop, p.2⟩ : SegmentStepIn))
      (by polytime))

/-- Bounded unit enumeration is polynomial-time with binary coordinates and a unary budget.
No orthogonality assumption is needed for the computational certificate. Geometric correctness
for a sufficient budget is `subdivideWithin_eq_subdivide`. -/
@[fun_prop]
theorem computableInPolyTime_subdivideWithin :
    ComputableInPolyTime (fun p : ℕ × Route => subdivideWithin p.1 p.2)
      (encProd encUnary encRoute) encRoute := by
  have hflat : ComputableInPolyTime (fun p : ℕ × Route =>
      p.2.consecutivePairs.flatMap fun e => (List.range (min p.1 (length e.1 e.2))).map
        fun i => e.1 + i • direction e.1 e.2)
      (encProd encUnary (encList encPoint)) (encList encPoint) :=
    ComputableInPolyTime.flatMapWithInput (encB := encPoint) (by polytime)
      (computable_prefix.comp'
        (g := fun p : (ℕ × Route) × (Point × Point) =>
          (⟨p.1.1, p.2.1, p.2.2⟩ : SegmentPrefixIn))
        (by polytime))
  simp only [subdivideWithin, min_comm]
  exact ComputableInPolyTime.listAppend' hflat (computable_last.comp (by polytime))

end Cslib.Orthogonal
