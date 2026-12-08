/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.CSP.Edge.Solver.Lifting
import CslibFrontier.Computability.PolyTime.CSP.Edge.Forest.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Native certificates for finite lifting operations

All working scope/constraint coordinates and prefix lengths are unary and list-funded.
Original names and global walk positions remain binary. Malformed binary positions are looked
up with bounded native scans; none is expanded into an unbounded unary traversal.
-/

public section

namespace Cslib.Complexity.CSP.EdgeSolver.NativeLifting

open Cslib.Logic.PL Cslib.Logic.PL.CSP Turing.MultiTapeTM
open EdgeAugmenting (Record encRecord WalkCode encWalkCode)
open scoped Cslib.Complexity.CSP.EdgeAugmenting.PolyTime Cslib.Complexity.CSP.EdgeForest
  Cslib.Complexity.CSP.EdgeSolver.Contraction

/-- Optional lifted occurrence buffer: `none` is empty; `some bits` starts with `true`,
then concatenates the framed one-bit Boolean encodings in buffer order. -/
abbrev encLiftResult : Option (List Bool) ↪ List Bool := encSilentOption (encList encBool)

attribute [local fun_prop] NativeWalk.computableInPolyTime_portWith
  NativeWalk.computableInPolyTime_takeWith NativeWalk.computableInPolyTime_flipWith
  NativeWalk.computableInPolyTime_edgesWith NativeWalk.computableInPolyTime_finishWith
  NativeWalk.computableInPolyTime_inputArmWith NativeWalk.computableInPolyTime_outputArmWith
  NativeWalk.computableInPolyTime_internalWith

@[local fun_prop]
private theorem poly_scope : ComputableInPolyTime
    (fun p : CSP Table ℕ × Record => scope p.1 p.2)
    (encProd (encCSP encTable encNat) encRecord) (encList encNat) := by
  unfold scope
  exact encConstraint_scope_polyTime
    (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) _)

@[local fun_prop]
private theorem poly_oldRecord : ComputableInPolyTime
    (fun p : CSP Table ℕ × List ℕ × Record => oldRecord p.1 p.2.1 p.2.2)
    (encProd (encCSP encTable encNat) (encProd (encList encNat) encRecord)) encRecord := by
  unfold oldRecord
  have hi : ComputableInPolyTime
      (fun p : CSP Table ℕ × List ℕ × Record => p.2.2.2.1)
      (encProd (encCSP encTable encNat) (encProd (encList encNat) encRecord)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  fun_prop

@[local fun_prop]
private theorem poly_restore : ComputableInPolyTime
    (fun p : EdgeForest.Input × List ℕ × ℕ × ℕ => restore p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encProd EdgeForest.encInput (encProd (encList encNat) (encProd encNat encNat))) encNat := by
  unfold restore
  simp only [List.contains_eq_mem]
  fun_prop

/-- Original input, selected names and binary fallback are framed, followed by the complete
binary-position walk to restore. -/
abbrev encRestoreWalkArgs := encProd EdgeForest.encInput
  (encProd (encList encNat) (encProd encNat encWalkCode))

/-- Finite surviving-port restoration is ordinary native polynomial-time on every raw input. -/
@[scoped fun_prop] theorem computableInPolyTime_restoreWalk : ComputableInPolyTime
    (fun p : EdgeForest.Input × List ℕ × ℕ × WalkCode => restoreWalk p.1 p.2.1 p.2.2.1 p.2.2.2)
    encRestoreWalkArgs encWalkCode := by
  fun_prop [restoreWalk]

@[local fun_prop]
private theorem poly_exitsAt : ComputableInPolyTime
    (fun p : EdgeForest.Input × WalkCode × WalkCode × ℕ => exitsAt p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encProd EdgeForest.encInput (encProd encWalkCode (encProd encWalkCode encUnary)))
    (encList (encProd encNat encNat)) := by
  unfold exitsAt
  apply ComputableInPolyTime.flatMapWithInput (encA := encRecord) (by fun_prop)
  apply ComputableInPolyTime.mapWithInput (encA := encNat) _ (by fun_prop)
  apply ComputableInPolyTime.filterWithInput (encA := encNat) (by fun_prop)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.beq (encB := encNat) (by fun_prop) (by fun_prop))
        (ComputableInPolyTime.beq (encB := encUnary) (by fun_prop) (by fun_prop)))
      (by simp only [List.contains_eq_mem]; fun_prop))
    (EdgeAugmenting.poly_validWith (by fun_prop) (by fun_prop))

/-- Framed original input and cycle, followed by the complete binary-position outside walk. -/
abbrev encPrefixArgs := encProd EdgeForest.encInput (encProd encWalkCode encWalkCode)

@[local fun_prop]
private theorem poly_firstExit : ComputableInPolyTime
    (fun p : EdgeForest.Input × WalkCode × WalkCode => firstExit p.1 p.2.1 p.2.2)
    encPrefixArgs (encSilentOption encExitCode) := by
  unfold firstExit
  dsimp only
  apply ComputableInPolyTime.ite_decide (by fun_prop) _ (by fun_prop)
  exact ComputableInPolyTime.optionMapWithInput (encB := encProd encNat encNat)
    (by fun_prop) (by fun_prop)

@[local fun_prop]
private theorem poly_armCandidates : ComputableInPolyTime
    (fun p : CSP Table ℕ × WalkCode × ℕ => armCandidates p.1 p.2.1 p.2.2)
    (encProd (encCSP encTable encNat) (encProd encWalkCode encNat)) (encList encWalkCode) := by
  fun_prop [armCandidates]

@[local fun_prop]
private theorem poly_attachment : ComputableInPolyTime
    (fun p : EdgeForest.Input × WalkCode × ℕ => attachment p.1 p.2.1 p.2.2)
    (encProd EdgeForest.encInput (encProd encWalkCode encNat)) (encSilentOption encWalkCode) := by
  fun_prop [attachment]

/-- The shortest outside prefix and actual-arm scan are ordinary native polynomial-time.
The certificate covers all raw buffers and codes, without semantic or width assumptions. -/
@[scoped fun_prop] theorem computableInPolyTime_liftPrefix : ComputableInPolyTime
    (fun p : EdgeForest.Input × WalkCode × WalkCode => liftPrefix p.1 p.2.1 p.2.2)
    encPrefixArgs encLiftResult := by
  fun_prop [liftPrefix]

/-- The two connector cases of whole-instance walk lifting are native polynomial-time
on every raw code and buffer. Original binary names and positions retain their bit lengths. -/
@[scoped fun_prop] theorem computableInPolyTime_liftWalk : ComputableInPolyTime
    (fun p : EdgeForest.Input × WalkCode × WalkCode => liftWalk p.1 p.2.1 p.2.2)
    encPrefixArgs encLiftResult := by
  unfold liftWalk
  apply ComputableInPolyTime.optionElimWithInput (encB := encProd encNat encNat)
    (by fun_prop) (by fun_prop)
  simp only [List.contains_eq_mem]
  fun_prop

/-- Original input is framed, then the cycle is framed, then the improving comparison's
actual Boolean buffer is framed. All original names and walk positions remain binary. -/
abbrev encComparisonArgs := encProd EdgeForest.encInput
  (encProd encWalkCode (encList encBool))

/-- Native augmentation and arbitrary outside-comparison lifting supply the full machine
certificate on all raw data, including malformed widths and huge binary names. -/
@[scoped fun_prop] theorem computableInPolyTime_liftComparison : ComputableInPolyTime
    (fun p : EdgeForest.Input × WalkCode × List Bool => liftComparison p.1 p.2.1 p.2.2)
    encComparisonArgs encLiftResult := by
  fun_prop [liftComparison]

end Cslib.Complexity.CSP.EdgeSolver.NativeLifting
