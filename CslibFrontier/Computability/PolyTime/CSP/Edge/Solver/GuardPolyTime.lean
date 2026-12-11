/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.CSP.Edge.Solver.Guard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

/-!
# Native polynomial time for the complete edge-model guard

The certificates cover every raw binary-arity table and binary-name CSP, including malformed
widths. All row, row-pair and coordinate loops are funded by explicit framed lists. Local
working indices and counts use unary encodings; original arities and variable names stay binary.
-/

public section

namespace Cslib.Complexity.CSP.EdgeSolver

open Cslib.Logic.PL Cslib.Logic.PL.CSP Turing.MultiTapeTM Cslib.BitString

@[local fun_prop]
private theorem poly_parity :
    ComputableInPolyTime wordParity (encList encBool) encBool := by
  unfold wordParity
  simp only [List.foldr_eq_foldl]
  exact ComputableInPolyTime.foldl_of_bounded_growth .id' (.const false)
    (by fun_prop) (growth := 0) (by decide)

attribute [local fun_prop] EdgeAugmenting.poly_zipIdx EdgeAugmenting.poly_flip

@[local fun_prop]
private theorem poly_lookupWith {α : Type} {e : α ↪ List Bool}
    {bits : α → List Bool} {index : α → ℕ}
    (hb : ComputableInPolyTime bits e (encList encBool))
    (hi : ComputableInPolyTime index e encUnary) :
    ComputableInPolyTime (fun x => (bits x).getD (index x) false) e encBool :=
  ComputableInPolyTime.listGetDWithInput hb hi false

@[local fun_prop]
private theorem poly_checkPair : ComputableInPolyTime
    (fun p : Table × List Bool × List Bool => checkPair p.1 p.2.1 p.2.2)
    (encProd encTable (encProd (encList encBool) (encList encBool))) encBool := by
  fun_prop [checkPair]

/-- A full constraint guard is ordinary native polynomial-time on all raw tables and scopes. -/
@[fun_prop] theorem computableInPolyTime_checkConstraint :
    ComputableInPolyTime checkConstraint (encConstraint encTable encNat) encBool := by
  unfold checkConstraint
  have hwidth : ComputableInPolyTime
      (fun c : Constraint Table ℕ => decide (c.rel.arity = c.scope.length))
      (encConstraint encTable encNat) encBool :=
    ComputableInPolyTime.decide_eq' (by fun_prop)
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
  fun_prop

/-- The edge incidence check scans actual scopes and names, including arbitrarily sparse
binary names. Its count results are unary and bounded by the explicit occurrence list. -/
@[fun_prop] theorem computableInPolyTime_checkEdge :
    ComputableInPolyTime checkEdge (encCSP encTable encNat) encBool := by
  unfold checkEdge
  have hnodup : ComputableInPolyTime
      (fun p : CSP Table ℕ × Constraint Table ℕ => decide p.2.scope.Nodup)
      (encProd (encCSP encTable encNat) (encConstraint encTable encNat)) encBool :=
    ComputableInPolyTime.decide_nodup (by fun_prop)
  fun_prop

/-- Every check in the full model guard is supplied internally by native machines.
No input validity or relation-recognition premise appears in the runtime certificate. -/
@[fun_prop] theorem computableInPolyTime_checkModel :
    ComputableInPolyTime checkModel (encCSP encTable encNat) encBool := by
  fun_prop [checkModel]

end Cslib.Complexity.CSP.EdgeSolver
