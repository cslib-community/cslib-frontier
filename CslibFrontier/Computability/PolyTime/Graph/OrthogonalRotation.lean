/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.RotationCertificate
public import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
public import CslibFrontier.Computability.PolyTime.Graph.OrthogonalRoutes
import CslibFrontier.Computability.Geometry.Orthogonal.PointPolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Native clockwise rotation computation from integer routes

The complete successor table is computed from the actual input graph and drawing in
polynomial time. Internal positions and cardinal ranks are unary; graph names, drawing
coordinates, and final certificate entries have their original binary encodings. The bound
holds on all raw input lists without geometric correctness or encoded-size premises.
-/

public section

namespace Cslib.Complexity.Graph.OrthogonalDrawing

open Cslib.Orthogonal Turing.MultiTapeTM

local instance : ListEncoding encPoint encRoute :=
  inferInstanceAs (ListEncoding encPoint (encList encPoint))

local instance : SizedListEncoding encPoint encRoute :=
  inferInstanceAs (SizedListEncoding encPoint (encList encPoint))

/-- Framed binary graph followed by its binary-coordinate drawing. -/
abbrev encDrawingInput := encProd encGraph encOrthogonalDrawing

/-- Framed graph/drawing input followed by a unary dart-list position. -/
abbrev encDrawingDart := encProd encDrawingInput encUnary

private theorem dartCount_polyTime :
    ComputableInPolyTime (fun p : Graph × OrthogonalDrawing => 2 * p.1.edges.length)
      encDrawingInput encUnary := by
  polytime [encDrawingInput]

@[local fun_prop]
private theorem endpoint_polyTime {α : Type} {enc : α ↪ List Bool}
    {G : α → Graph} {d : α → ℕ}
    (hG : ComputableInPolyTime G enc encGraph) (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x => endpoint (G x) (d x)) enc encNat := by
  polytime [endpoint]

private theorem dartOrigin_polyTime :
    ComputableInPolyTime (fun p : (Graph × OrthogonalDrawing) × ℕ =>
      drawingPosition p.1.1 p.1.2 (endpoint p.1.1 p.2)) encDrawingDart encPoint := by
  refine computableInPolyTime_drawingPosition.comp'
    (g := fun p : (Graph × OrthogonalDrawing) × ℕ => (p.1, endpoint p.1.1 p.2)) ?_
  polytime [encDrawingDart, encDrawingInput]

private theorem route_polyTime :
    ComputableInPolyTime (fun p : (Graph × OrthogonalDrawing) × ℕ =>
      (sourceRoute p.1.1 p.1.2 (p.2 / 2)).reverse) encDrawingDart encRoute := by
  have _ := computableInPolyTime_sourceRoute.comp'
    (by polytime [encDrawingDart, encDrawingInput, encSourceIndex] :
      ComputableInPolyTime (fun p : (Graph × OrthogonalDrawing) × ℕ => (p.1, p.2 / 2))
        encDrawingDart encSourceIndex)
  polytime

private theorem exitNeighbor_polyTime :
    ComputableInPolyTime (fun p : (Graph × OrthogonalDrawing) × ℕ =>
      exitNeighbor p.1.1 p.1.2 p.2) encDrawingDart encPoint := by
  have _ := route_polyTime
  exact ComputableInPolyTime.ite_decide (by polytime [encDrawingDart]) (by polytime) (by polytime)

private theorem clockwiseRank_polyTime :
    ComputableInPolyTime (fun p : Point × Point => clockwiseRank p.1 p.2)
      (encProd encPoint encPoint) encUnary := by
  have _ := computableInPolyTime_direction
  polytime [clockwiseRank]

@[local fun_prop]
private theorem dartRank_polyTime {α : Type} {enc : α ↪ List Bool}
    {G : α → Graph} {D : α → OrthogonalDrawing} {d : α → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hD : ComputableInPolyTime D enc encOrthogonalDrawing)
    (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x => dartRank (G x) (D x) (d x)) enc encUnary :=
  (clockwiseRank_polyTime.comp (dartOrigin_polyTime.prod exitNeighbor_polyTime)).comp'
    ((hG.prod hD).prod hd)

/-- Four scans of the actual dart list compute the candidate word on every raw input.
Coordinate magnitudes and vertex names do not determine any iteration count. -/
theorem computableInPolyTime_clockwiseCandidates :
    ComputableInPolyTime (fun p : (Graph × OrthogonalDrawing) × ℕ =>
      clockwiseCandidates p.1.1 p.1.2 p.2) encDrawingDart (encList encUnary) := by
  unfold clockwiseCandidates
  apply ComputableInPolyTime.flatMapWithInput (encA := encUnary) (by polytime)
  apply ComputableInPolyTime.filterWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp (dartCount_polyTime.comp (by polytime [encDrawingDart])))
  simpa only [Bool.decide_and] using
    (by polytime [encDrawingDart, encDrawingInput] : ComputableInPolyTime
      (fun p : (((Graph × OrthogonalDrawing) × ℕ) × ℕ) × ℕ =>
        decide (endpoint p.1.1.1.1 p.2 = endpoint p.1.1.1.1 p.1.1.2) &&
          decide (dartRank p.1.1.1.1 p.1.1.1.2 p.2 =
            (dartRank p.1.1.1.1 p.1.1.1.2 p.1.1.2 + p.1.2 + 1) % 4))
      (encProd (encProd encDrawingDart encUnary) encUnary) encBool)

/-- The literal clockwise successor table is native polynomial time under the existing
binary certificate encoding, with no valid-input or drawing-provider hypothesis. -/
theorem computableInPolyTime_rotationCertificate :
    ComputableInPolyTime (fun p : Graph × OrthogonalDrawing => rotationCertificate p.1 p.2)
      encDrawingInput encRotationCertificate := by
  have hs : ComputableInPolyTime (fun p : (Graph × OrthogonalDrawing) × ℕ =>
      clockwiseSuccessor p.1.1 p.1.2 p.2) encDrawingDart encUnary := by
    have _ := computableInPolyTime_clockwiseCandidates
    simp only [clockwiseSuccessor, List.headD_eq_head?_getD]
    polytime [encDrawingDart]
  have _ := dartCount_polyTime
  refine encRotationCertificate_mk_polyTime ?_
  simpa only [Function.comp_def, List.map_id'] using
    ComputableInPolyTime.mapWithInput (f := fun _ n => n) (encB := encNat)
      (ComputableInPolyTime.mapWithInput (encA := encUnary) (by polytime) hs)
      (ComputableInPolyTime.unary_to_binary.comp (by polytime))

end Cslib.Complexity.Graph.OrthogonalDrawing
