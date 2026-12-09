/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.Parity
public import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime

/-!
# Native frozen parity-query computation

Every certificate covers all raw inputs. Unary ranges are funded only by actual vertex/edge
list lengths. All supplied endpoint/dart labels use binary comparisons and saturating binary
lookup, including malformed huge indices. The concrete query composes the sparse compiler with
`XORSAT.computableInPolyTime_solve`; there is no solver, recognizer, growth or encoding provider
hypothesis.

## Main results

* `Cslib.Complexity.Graph.RotationRecognition.query_polyTime`: native all-raw algebraic query.
-/

public section

namespace Cslib.Complexity.Graph.RotationRecognition

open Turing.MultiTapeTM
open scoped RotationCertificate

attribute [fun_prop] encFixedRotationInput_graph_polyTime encFixedRotationInput_orders_polyTime
  encFixedRotationInput_mk_polyTime
attribute [local fun_prop] encFrame_vertexCount_polyTime encFrame_segments_polyTime
  encFrame_order_polyTime encFrame_mk_polyTime

/-- Binary-indexed endpoint fibers are computed from the actual edge count on all graphs. -/
theorem fiber_polyTime :
    ComputableInPolyTime (fun p : Graph × ℕ => fiber p.1 p.2)
      (encProd encGraph encNat) (encList encNat) := by
  polytime [fiber]

/-- Binary-indexed endpoint fibers of a computed graph and vertex are native polynomial-time. -/
@[fun_prop] theorem fiber_polyTime' {α : Type} {enc : α ↪ List Bool}
    {G : α → Graph} {v : α → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => fiber (G x) (v x)) enc (encList encNat) := by
  simpa only [Function.comp_def] using fiber_polyTime.comp (hG.prod hv)

/-- The dense/full-order validator has no raw well-formedness premise. -/
theorem validate_polyTime :
    ComputableInPolyTime validate encFixedRotationInput encBool := by
  polytime [validate]

/-- Twice subdivision preserves list occurrence identity and is native on every raw input. -/
theorem subdivide_polyTime :
    ComputableInPolyTime subdivide encFixedRotationInput (encList encSegment) := by
  polytime [subdivide, encSegment]

private theorem centerBlocks_polyTime :
    ComputableInPolyTime centerBlocks encFixedRotationInput (encList encNat) := by
  polytime [centerBlocks]

attribute [local fun_prop] centerBlocks_polyTime

/-- The full reference order is built from bounded list scans, including malformed words. -/
theorem referenceOrder_polyTime :
    ComputableInPolyTime referenceOrder encFixedRotationInput (encList encNat) := by
  polytime [referenceOrder]

attribute [local fun_prop] subdivide_polyTime referenceOrder_polyTime

/-- Frame construction is native, with its unary stride funded by actual list lengths. -/
theorem frame_polyTime : ComputableInPolyTime frame encFixedRotationInput encFrame := by
  polytime [frame, subdivisionSize]

private theorem independent_polyTime : ComputableInPolyTime
    (fun p : (ℕ × ℕ) × (ℕ × ℕ) => independent p.1 p.2)
    (encProd (encProd encNat encNat) (encProd encNat encNat)) encBool := by
  polytime [independent]

private theorem moveLabels_polyTime : ComputableInPolyTime
    (fun p : (ℕ × ℕ) × (Segment × (ℕ × ℕ)) => moveLabels p.1.1 p.1.2 p.2.1 p.2.2)
    (encProd (encProd encUnary encUnary) (encProd encSegment (encProd encNat encNat)))
    (encList encNat) := by
  polytime [moveLabels, moveLabel, encSegment]

private theorem moveLabels_polyTime' {α : Type} {enc : α ↪ List Bool}
    {n i : α → ℕ} {e : α → Segment} {f : α → ℕ × ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (he : ComputableInPolyTime e enc encSegment)
    (hf : ComputableInPolyTime f enc (encProd encNat encNat)) :
    ComputableInPolyTime (fun x => moveLabels (n x) (i x) (e x) (f x)) enc (encList encNat) := by
  simpa only [Function.comp_def] using moveLabels_polyTime.comp ((hn.prod hi).prod (he.prod hf))

private theorem crossing_polyTime : ComputableInPolyTime
    (fun p : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => crossing p.1.1 p.1.2 p.2)
    (encProd (encProd (encList encNat) (encProd encNat encNat)) (encProd encNat encNat))
    encBool := by
  polytime [crossing, between]

private theorem crossing_polyTime' {α : Type} {enc : α ↪ List Bool}
    {order : α → List ℕ} {e f : α → ℕ × ℕ}
    (ho : ComputableInPolyTime order enc (encList encNat))
    (he : ComputableInPolyTime e enc (encProd encNat encNat))
    (hf : ComputableInPolyTime f enc (encProd encNat encNat)) :
    ComputableInPolyTime (fun x => crossing (order x) (e x) (f x)) enc encBool := by
  simpa only [Function.comp_def] using crossing_polyTime.comp ((ho.prod he).prod hf)

attribute [local fun_prop] independent_polyTime moveLabels_polyTime' crossing_polyTime'

private theorem row_polyTime :
    ComputableInPolyTime (fun p : (Frame × (Segment × ℕ)) × (Segment × ℕ) =>
      row p.1.1 p.1.2 p.2)
      (encProd (encProd encFrame (encProd encSegment encUnary)) (encProd encSegment encUnary))
      (encAffineEquation encNat) := by
  refine ComputableInPolyTime.of_enc_eq (encMid := encProd (encList encNat) encBool)
    (f := fun p : (Frame × (Segment × ℕ)) × (Segment × ℕ) =>
      ((row p.1.1 p.1.2 p.2).vars, (row p.1.1 p.1.2 p.2).rhs)) ?_ fun _ => rfl
  polytime [row, encSegment]

attribute [local fun_prop] row_polyTime

/-- Sparse row emission scans only segment occurrences, with width at most four. -/
theorem compileFrame_polyTime :
    ComputableInPolyTime compileFrame encFrame XORSAT.encoding := by
  polytime [compileFrame, XORSAT.encoding]

/-- The full graph/order-to-XOR compiler is an ordinary native polynomial-time function. -/
theorem compile_polyTime :
    ComputableInPolyTime compile encFixedRotationInput XORSAT.encoding :=
  compileFrame_polyTime.comp frame_polyTime

/-- Concrete all-raw native query. Invalid models reject, and every valid query actually calls
existing certified sparse Gaussian elimination. No topological criterion is used. -/
theorem query_polyTime : ComputableInPolyTime query encFixedRotationInput encBool :=
  validate_polyTime.bool_and' (XORSAT.computableInPolyTime_solve.comp compile_polyTime)

end Cslib.Complexity.Graph.RotationRecognition
