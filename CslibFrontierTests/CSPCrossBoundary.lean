/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.BoundaryAppendAcceptance
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.BoundaryFusion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.PolyTime.CSP.BoundaryFusion
import CslibFrontier.Computability.PolyTime.CSP.BoundaryHiding
import CslibFrontier.Computability.PolyTime.CSP.BoundaryRotation
import CslibFrontier.Computability.PolyTime.CSP.CrossAdjacentTransposition
import CslibFrontier.Computability.PolyTime.CSP.CrossInsertion
import CslibFrontier.Computability.PolyTime.CSP.CrossTailTransposition
import CslibFrontier.Computability.PolyTime.CSP.CrossTranspositionSchedule
import CslibFrontier.Computability.PolyTime.CSP.OccurrenceInitialization
import CslibFrontier.Computability.PolyTime.CSP.SortMetadata
import CslibFrontier.Computability.PolyTime.CSP.SortMetadataGroup
import CslibFrontier.Computability.PolyTime.CSP.SortMetadataRuns
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.AtomBoundary
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.BoundaryDeletion
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Crossover
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.GadgetCyclic
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.IntervalCases

/-!
# CSP boundary operations, crossover routing, and metadata sorting tests

Consolidated behavioral, boundary, and encoding-layout tests for CSP boundary
fusion/hiding/rotation, CROSS routing schedules, and metadata run coalescing.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Merged.CSPBoundaryAppendAcceptance

namespace CslibFrontierTests.CSPBoundaryAppendAcceptance

open Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.CSP Cslib.Complexity.Graph
open OrderedBoundary

/-- The left body has one unary occurrence at label zero. -/
def left : CSP Unit ℕ := [⟨(), [0]⟩]

/-- The right body has two separate unary components at labels one and two. -/
def right : CSP Unit ℕ := [⟨(), [1]⟩, ⟨(), [2]⟩]

/-- The left atom with an empty structural probe. -/
def leftClosed : Witness left [] := ⟨⟨[0, 1]⟩, by decide +kernel⟩

/-- Both right components with an empty structural probe. -/
def rightClosed : Witness right [] := ⟨⟨[0, 1, 2, 3]⟩, by decide +kernel⟩

/-- The left atom with its single actual boundary marker. -/
def leftMarked : Witness left [0] := ⟨⟨[2, 1, 0, 3]⟩, by decide +kernel⟩

/-- Both right atoms joined by the reversed two-port structural probe. -/
def rightMarked : Witness right [1, 2] :=
  ⟨⟨[6, 1, 4, 3, 2, 7, 0, 5]⟩, by decide +kernel⟩

/-- Executed append with both probes empty, retaining all three body components. -/
def closedJoin : Witness (left ++ right) [] :=
  leftClosed.appendComputed rightClosed
    (by simp [left, right, CSP.vars]) (by decide +kernel)

/-- Executed append retaining a left marker and both closed right components. -/
def leftJoin : Witness (left ++ right) [0] :=
  leftMarked.appendComputed rightClosed
    (by simp [left, right, CSP.vars, List.disjoint_left]) (by decide +kernel)

/-- Executed append with an empty left probe and both right markers. -/
def rightJoin : Witness (left ++ right) [1, 2] :=
  leftClosed.appendComputed rightMarked
    (by simp [left, right, CSP.vars]) (by decide +kernel)

example : closedJoin.certificate.successor = [0, 1, 2, 3, 4, 5] := by
  decide +kernel

example : verify (left ++ right) [] closedJoin.certificate = true := by
  exact closedJoin.accepted

example : leftJoin.certificate.successor = [6, 1, 2, 3, 4, 5, 0, 7] ∧
    verify (left ++ right) [0] leftJoin.certificate = true := by
  exact ⟨by decide +kernel, leftJoin.accepted⟩

example : verify (left ++ right) [1, 2] rightJoin.certificate = true := by
  exact rightJoin.accepted

/-- Executed three-port append retaining the original directed boundary order. -/
def markedJoin : Witness (left ++ right) [0, 1, 2] :=
  leftMarked.appendComputed rightMarked
    (by simp [left, right, CSP.vars, List.disjoint_left]) (by decide +kernel)

example : verify (left ++ right) [0, 1, 2] markedJoin.certificate = true ∧
    verify (left ++ right) [2, 1, 0] markedJoin.certificate = false := by
  exact ⟨markedJoin.accepted, by decide +kernel⟩

end CslibFrontierTests.CSPBoundaryAppendAcceptance

end CslibFrontierTests.Merged.CSPBoundaryAppendAcceptance

namespace CslibFrontierTests.Merged.CSPBoundaryFusion

namespace CslibFrontierTests.CSPBoundaryFusion

open Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.CSP
open Cslib.Logic.PL.CSP.Crossover OrderedBoundary CrossInsertion

/-- Repeated sparse body names, a separate boundary leaf, and a retained closed nullary row. -/
def sparse : State Unit :=
  ⟨[⟨(), [2 ^ 250]⟩, ⟨(), [2 ^ 250]⟩, ⟨(), []⟩], [2 ^ 250, 17],
    ⟨[2, 1, 6, 3, 4, 7, 0, 5]⟩⟩

example : sparse.Accepted := by decide +kernel

example : (fuseHead sparse).Accepted := accepted_fuseHead sparse (by decide +kernel)

example : (fuseHead sparse).rotation.successor = [2, 1, 4, 3, 0, 5] ∧
    (fuseHead sparse).ports = [2 ^ 250] ∧ (fuseHead sparse).body = sparse.body := by
  decide +kernel

private def figureWitness : GadgetWitness figureOneB :=
  ⟨figureOneBBoundaryCertificate, by decide +kernel⟩

private def inserted : State Unit := CrossInsertion.insert figureOneB figureWitness
  ⟨[], [], ⟨[]⟩⟩

example : (fuseHead inserted).Accepted :=
  accepted_fuseHead inserted (accepted_insert figureOneB figureWitness _ (by decide +kernel))

example : (fuseHead inserted).ports = [1, 5, 7] ∧
    (fuseHead inserted).rotation.successor =
      [20, 3, 0, 5, 12, 7, 10, 1, 18, 11, 16, 13, 4, 15, 2, 9, 6, 19, 8, 21, 14, 17] := by
  decide +kernel

example : fuseHead (⟨[], [], ⟨[2 ^ 300]⟩⟩ : State Unit) = ⟨[], [], ⟨[2 ^ 300]⟩⟩ := rfl

example : fuseHead (⟨[], [4], ⟨[]⟩⟩ : State Unit) = ⟨[], [4], ⟨[]⟩⟩ := rfl

example : (fuseHead (⟨[], [3, 3], ⟨[2 ^ 300]⟩⟩ : State Unit)).ports = [3] := by
  decide +kernel

example (σ : ℕ → Bool) :
    (fuseHead sparse).body.eval (fun _ xs => decide (xs ≠ [])) σ = true ↔
      ∃ τ : ℕ → Bool, sparse.body.eval (fun _ xs => decide (xs ≠ [])) τ = true ∧
        τ (2 ^ 250) = τ 17 ∧ ∀ z, z ≠ 17 → τ z = σ z :=
  eval_fuseHead_iff _ _ _ _ _ _ (by decide +kernel) σ

example (σ : ℕ → Bool) :
    (fuseHead sparse).body.eval (fun _ xs => decide (xs ≠ [])) σ = false := by
  simp [fuseHead, sparse, CSP.eval, CSP.relabel, Constraint.relabel, Constraint.eval]

end CslibFrontierTests.CSPBoundaryFusion

end CslibFrontierTests.Merged.CSPBoundaryFusion

namespace CslibFrontierTests.Merged.CSPBoundaryFusionPolyTime

namespace CslibFrontierTests.CSPBoundaryFusionPolyTime

open Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.CSP
open Cslib.Complexity.CSP.CrossInsertion Turing.MultiTapeTM

-- The generated state projection composes directly with the plain all-input certificate.
example {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun I : State Rel => (fuseHead I).rotation.successor)
      (encState encRel) (encList encNat) :=
  Graph.RotationCertificate.computableInPolyTime_successor.comp
    (encState_rotation_polyTime encRel (computableInPolyTime_fuseHead encRel))

-- This client has a varying boundary, a malformed fixed table and a closed component.
example : ComputableInPolyTime (fun ports : List ℕ =>
      fuseHead (⟨[⟨(), []⟩], ports, ⟨[2 ^ 300]⟩⟩ : State Unit))
      (encList encNat) (encState encUnit) :=
  (computableInPolyTime_fuseHead encUnit).comp
    (encState_mk_polyTime encUnit (ComputableInPolyTime.const ([⟨(), []⟩] : CSP Unit ℕ))
      ComputableInPolyTime.id'
      (ComputableInPolyTime.const (⟨[2 ^ 300]⟩ : Graph.RotationCertificate)))

/-- A rejected raw fixture whose binary labels exceed every actual loop clock. -/
def malformed : State Unit :=
  ⟨[⟨(), [2 ^ 250, 17, 2 ^ 250]⟩, ⟨(), []⟩], [2 ^ 250, 17, 17, 5, 17],
    ⟨[2 ^ 300]⟩⟩

example : ¬malformed.Accepted := by decide +kernel

example : (fuseHead malformed).body =
      [⟨(), [2 ^ 250, 2 ^ 250, 2 ^ 250]⟩, ⟨(), []⟩] ∧
    (fuseHead malformed).ports = [2 ^ 250, 2 ^ 250, 5, 2 ^ 250] ∧
    (fuseHead malformed).rotation.successor = List.replicate 14 0 := by
  decide +kernel

example : fuseHead (⟨[⟨(), []⟩], [], ⟨[2 ^ 300]⟩⟩ : State Unit) =
    ⟨[⟨(), []⟩], [], ⟨[2 ^ 300]⟩⟩ := rfl

example : fuseHead (⟨[⟨(), []⟩], [17], ⟨[2 ^ 300]⟩⟩ : State Unit) =
    ⟨[⟨(), []⟩], [17], ⟨[2 ^ 300]⟩⟩ := rfl

end CslibFrontierTests.CSPBoundaryFusionPolyTime

end CslibFrontierTests.Merged.CSPBoundaryFusionPolyTime

namespace CslibFrontierTests.Merged.CSPBoundaryHiding

namespace CslibFrontierTests.CSPBoundaryHiding

open Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.CSP
open OrderedBoundary CrossInsertion Turing.MultiTapeTM

/-- A sparse binary atom and a separate false nullary symbol, using the production table. -/
def atomWithNullary : State Bool :=
  ⟨[⟨true, [2 ^ 250, 17]⟩, ⟨false, []⟩], [2 ^ 250, 17], atomBoundaryCertificate 2⟩

example : CSP.validArity (fun r : Bool => if r then 2 else 0) atomWithNullary.body = true := by
  decide +kernel

example : atomWithNullary.Accepted := by decide +kernel

example : (hideHead atomWithNullary).Accepted :=
  accepted_hideHead atomWithNullary (by decide +kernel)

example : (hideHead atomWithNullary).body = atomWithNullary.body ∧
    (hideHead atomWithNullary).ports = [17] ∧
    (hideHead atomWithNullary).rotation.successor = [0, 3, 4, 1, 2, 5] := by
  decide +kernel

example (σ : ℕ → Bool) :
    (hideHead atomWithNullary).body.eval (fun r xs => r && decide (xs ≠ [])) σ = false := by
  simp [hideHead, atomWithNullary, CSP.eval, Constraint.eval]

private def unused : State Unit := ⟨[⟨(), []⟩], [2 ^ 250], ⟨[0, 1]⟩⟩

example : unused.Accepted ∧ (hideHead unused).Accepted :=
  ⟨by decide +kernel, accepted_hideHead unused (by decide +kernel)⟩

example : hideHead unused = (⟨[⟨(), []⟩], [], ⟨[]⟩⟩ : State Unit) := rfl

example : hideHead (⟨[⟨(), []⟩], [], ⟨[2 ^ 300]⟩⟩ : State Unit) =
    ⟨[⟨(), []⟩], [], ⟨[2 ^ 300]⟩⟩ := rfl

example : (hideHead (⟨[⟨(), []⟩], [3, 3], ⟨[2 ^ 300]⟩⟩ : State Unit)).ports = [3] ∧
    (hideHead (⟨[⟨(), []⟩], [3, 3], ⟨[2 ^ 300]⟩⟩ : State Unit)).rotation.successor = [0, 0] := by
  decide +kernel

example (sem : Unit → List Bool → Bool) (F : CSP Unit ℕ) (p : ℕ)
    (ps : List ℕ) (c : Graph.RotationCertificate) (values : List Bool)
    (h : ∃ σ : ℕ → Bool, F.eval sem σ = true ∧ (p :: ps).map σ = true :: values) :
    ∃ σ : ℕ → Bool, (hideHead (⟨F, p :: ps, c⟩ : State Unit)).body.eval sem σ = true ∧
      (hideHead (⟨F, p :: ps, c⟩ : State Unit)).ports.map σ = values :=
  (boundary_hideHead_iff sem F p ps c values).mpr ⟨true, h⟩

-- A raw composition certificate needs no acceptance premise or finite target alphabet.
example {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun I : State Rel => hideHead (fuseHead I))
      (encState encRel) (encState encRel) :=
  (computableInPolyTime_hideHead encRel).comp (computableInPolyTime_fuseHead encRel)

example {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun I : State Rel => (hideHead I).rotation.successor)
      (encState encRel) (encList encNat) :=
  Graph.RotationCertificate.computableInPolyTime_successor.comp
    (encState_rotation_polyTime encRel (computableInPolyTime_hideHead encRel))

end CslibFrontierTests.CSPBoundaryHiding

end CslibFrontierTests.Merged.CSPBoundaryHiding

namespace CslibFrontierTests.Merged.CSPBoundaryRotation

namespace CslibFrontierTests.CSPBoundaryRotation

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Cslib.Complexity.CSP
open OrderedBoundary

example (c : Graph.RotationCertificate) (M : ℕ) :
    rotateBoundaryCertificate M 0 c = c ∧ rotateBoundaryCertificate M 1 c = c := by
  simp [rotateBoundaryCertificate]

example : rotateBoundaryCertificate 20 0 ⟨[2 ^ 300, 7, 9]⟩ = ⟨[2 ^ 300, 7, 9]⟩ ∧
    rotateBoundaryCertificate 20 1 ⟨[2 ^ 300, 7, 9]⟩ = ⟨[2 ^ 300, 7, 9]⟩ :=
  ⟨rfl, rfl⟩

example : (rotateBoundaryCertificate 0 2 ⟨[]⟩).successor = [2, 2, 2, 2] := by
  decide +kernel

example : (rotateBoundaryCertificate 0 3 ⟨[]⟩).successor = [2, 2, 2, 2, 2, 2] ∧
    (rotateBoundaryCertificate 0 3 ⟨[]⟩).successor ≠ [4, 4, 4, 4, 4, 4] := by
  decide +kernel

-- The opposite probe-only arithmetic would send the missing-entry zero to four.
example : (Graph.RotationCertificate.reindex ⟨[]⟩ 6
    (fun i => 2 * ((i / 2 + 3 - 1) % 3) + i % 2)
    (fun i => 2 * ((i / 2 + 1) % 3) + i % 2)).successor = [4, 4, 4, 4, 4, 4] := by
  decide +kernel

example : (rotateBoundaryCertificate 1 2 ⟨[]⟩).successor = [0, 0, 0, 0, 0, 0] := by
  decide +kernel

-- Raw counts retain repeated body occurrences and repeated sparse port names.
example : (rotateBoundaryCertificate
      (CSP.occurrences ([⟨(), [2 ^ 250, 2 ^ 250]⟩] : CSP Unit ℕ)).length
      ([2 ^ 250, 7, 2 ^ 250] : List ℕ).length ⟨[2 ^ 300]⟩).successor =
      [2 ^ 300, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The existing production atom certificate on three distinct actual names. -/
def atomSource : Witness ([⟨(), [0, 1, 2]⟩] : CSP Unit ℕ) [0, 1, 2] :=
  ⟨atomBoundaryCertificate 3, by decide +kernel⟩

example : (atomSource.rotateCons (by decide)).certificate.successor =
    [6, 3, 10, 5, 8, 1, 0, 9, 4, 11, 2, 7] := by
  rw [Witness.rotateCons_certificate]
  decide +kernel

-- The old generic constructor is inspected through its new public equation as well.
example (v : Fin 3 → ℕ) (w : Witness ([⟨(), []⟩] : CSP Unit ℕ) (List.ofFn v))
    (hn : (List.ofFn v).Nodup) :
    (w.rotateOfFn hn).certificate.successor =
      (rotateBoundaryCertificate 0 3 w.certificate).successor := by
  rw [Witness.rotateOfFn_certificate]
  rfl

/-- Three unused boundary names and a separate closed nullary body component. -/
def closedStar : Witness ([⟨(), []⟩] : CSP Unit ℕ) [10, 20, 30] :=
  ⟨⟨[0, 3, 2, 5, 4, 1]⟩, by decide +kernel⟩

example : (closedStar.rotateCons (by decide)).certificate.successor = [0, 3, 2, 5, 4, 1] := by
  rw [Witness.rotateCons_certificate]
  decide +kernel

-- State-level clients retain the earlier static and numeric tests above unchanged.
open CrossInsertion Turing.MultiTapeTM

private def atomState : State Unit :=
  ⟨[⟨(), [0, 1, 2]⟩], [0, 1, 2], atomSource.certificate⟩

example : (rotateLeft atomState).Accepted :=
  accepted_rotateLeft atomState ⟨by decide, atomSource.accepted⟩

example : (rotateLeft atomState).ports = [1, 2, 0] ∧
    (rotateLeft atomState).body = atomState.body ∧
    (rotateLeft atomState).rotation.successor = [6, 3, 10, 5, 8, 1, 0, 9, 4, 11, 2, 7] := by
  decide +kernel

private def closedState : State Unit :=
  ⟨[⟨(), []⟩], [10, 20, 30], closedStar.certificate⟩

example : (rotateLeft closedState).Accepted :=
  accepted_rotateLeft closedState ⟨by decide, closedStar.accepted⟩

example : (rotateLeft closedState).ports = [20, 30, 10] ∧
    (rotateLeft closedState).ports ≠ [30, 10, 20] ∧
    (rotateLeft closedState).rotation.successor = [0, 3, 2, 5, 4, 1] := by
  decide +kernel

example (σ : ℕ → Bool) :
    (rotateLeft closedState).body.eval (fun _ _ => false) σ = false := by
  rw [eval_rotateLeft]
  rfl

-- Short raw states preserve the complete malformed/surplus input, not just its fields' sizes.
example : rotateLeft (⟨[⟨(), []⟩], [], ⟨[2 ^ 300, 7, 9]⟩⟩ : State Unit) =
    ⟨[⟨(), []⟩], [], ⟨[2 ^ 300, 7, 9]⟩⟩ := rfl

example : rotateLeft (⟨[⟨(), []⟩], [2 ^ 250], ⟨[2 ^ 300, 7, 9]⟩⟩ : State Unit) =
    ⟨[⟨(), []⟩], [2 ^ 250], ⟨[2 ^ 300, 7, 9]⟩⟩ := rfl

example : (rotateLeft (⟨[], [17, 5], ⟨[]⟩⟩ : State Unit)).rotation.successor =
    [2, 2, 2, 2] := by decide +kernel

example : (rotateLeft (⟨[], [17, 5, 7], ⟨[]⟩⟩ : State Unit)).rotation.successor =
    [2, 2, 2, 2, 2, 2] ∧
    (rotateLeft (⟨[], [17, 5, 7], ⟨[]⟩⟩ : State Unit)).rotation.successor ≠
      [4, 4, 4, 4, 4, 4] := by decide +kernel

example : (rotateLeft (⟨[⟨(), [17]⟩], [17, 5], ⟨[]⟩⟩ : State Unit)).rotation.successor =
    [0, 0, 0, 0, 0, 0] := by decide +kernel

private def malformedState : State Unit :=
  ⟨[⟨(), [2 ^ 250, 2 ^ 250]⟩, ⟨(), []⟩], [2 ^ 250, 7, 2 ^ 250], ⟨[2 ^ 300]⟩⟩

example : ¬malformedState.Accepted := by decide +kernel

example : (rotateLeft malformedState).body = malformedState.body ∧
    (rotateLeft malformedState).ports = [7, 2 ^ 250, 2 ^ 250] ∧
    (rotateLeft malformedState).rotation.successor =
      [2 ^ 300, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

-- Existential transport is nonvacuous even with repeated raw names and a rejected table.
example : ∃ σ : ℕ → Bool,
    (rotateLeft (⟨[], [5, 5, 9], ⟨[2 ^ 300]⟩⟩ : State Unit)).body.eval
      (fun _ _ => true) σ = true ∧
    (rotateLeft (⟨[], [5, 5, 9], ⟨[2 ^ 300]⟩⟩ : State Unit)).ports.map σ =
      [true, false, true] := by
  have h := (boundary_rotateLeft_iff (fun _ _ => true)
    (⟨[], [5, 5, 9], ⟨[2 ^ 300]⟩⟩ : State Unit) [true, true, false]).mpr
    ⟨fun z => decide (z = 5), rfl, by decide +kernel⟩
  simpa only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.nil_append]
    using h

example : ¬∃ σ : ℕ → Bool,
    (rotateLeft (⟨[], [5, 5, 9], ⟨[]⟩⟩ : State Unit)).ports.map σ =
      [false, false, true] := by
  rintro ⟨σ, h⟩
  change [σ 5, σ 9, σ 5] = [false, false, true] at h
  have hfirst := (List.cons.inj h).1
  have hlast := (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).1
  cases hfirst.symm.trans hlast

-- Plain all-raw certificates compose through generated field projections, with no Finite Rel.
example {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun I : State Rel => (rotateLeft I).rotation.successor)
      (encState encRel) (encList encNat) :=
  Graph.RotationCertificate.computableInPolyTime_successor.comp
    (encState_rotation_polyTime encRel (computableInPolyTime_rotateLeft encRel))

-- Varying raw boundary lengths fund the clock, even with a fixed huge malformed table.
example : ComputableInPolyTime (fun ports : List ℕ =>
      rotateLeft (⟨[⟨(), []⟩], ports, ⟨[2 ^ 300]⟩⟩ : State Unit))
      (encList encNat) (encState encUnit) :=
  (computableInPolyTime_rotateLeft encUnit).comp
    (encState_mk_polyTime encUnit (ComputableInPolyTime.const ([⟨(), []⟩] : CSP Unit ℕ))
      ComputableInPolyTime.id'
      (ComputableInPolyTime.const (⟨[2 ^ 300]⟩ : Graph.RotationCertificate)))

-- The existing domain encoding and its generated projections remain directly usable.
example {Rel : Type} (encRel : Rel ↪ List Bool) (I : State Rel) :
    encState encRel (rotateLeft I) =
      encProd (encCSP encRel encNat)
        (encProd (encList encNat) Graph.encRotationCertificate)
        ((rotateLeft I).body, (rotateLeft I).ports, (rotateLeft I).rotation) := rfl

-- RIGHT clients use the same production atom and closed-star fixtures as LEFT.
example : (rotateRight atomState).Accepted :=
  accepted_rotateRight atomState ⟨by decide, atomSource.accepted⟩

example : (rotateRight atomState).ports = [2, 0, 1] ∧
    (rotateRight atomState).body = atomState.body ∧
    (rotateRight atomState).rotation.successor = [8, 3, 6, 5, 10, 1, 2, 9, 0, 11, 4, 7] := by
  decide +kernel

example : (rotateRight closedState).Accepted :=
  accepted_rotateRight closedState ⟨by decide, closedStar.accepted⟩

example : (rotateRight closedState).ports = [30, 10, 20] ∧
    (rotateRight closedState).ports ≠ [20, 30, 10] ∧
    (rotateRight closedState).rotation.successor = [0, 3, 2, 5, 4, 1] := by
  decide +kernel

example : rotateRight (⟨[⟨(), []⟩], [], ⟨[2 ^ 300, 7, 9]⟩⟩ : State Unit) =
    ⟨[⟨(), []⟩], [], ⟨[2 ^ 300, 7, 9]⟩⟩ := rfl

example : rotateRight (⟨[⟨(), []⟩], [2 ^ 250], ⟨[2 ^ 300, 7, 9]⟩⟩ : State Unit) =
    ⟨[⟨(), []⟩], [2 ^ 250], ⟨[2 ^ 300, 7, 9]⟩⟩ := rfl

example : (rotateRight (⟨[], [17, 5, 7], ⟨[]⟩⟩ : State Unit)).rotation.successor =
    [4, 4, 4, 4, 4, 4] ∧
    (rotateRight (⟨[], [17, 5, 7], ⟨[]⟩⟩ : State Unit)).rotation.successor ≠
      [2, 2, 2, 2, 2, 2] := by decide +kernel

example : (rotateRight (⟨[], [17, 5], ⟨[]⟩⟩ : State Unit)).rotation.successor =
    [2, 2, 2, 2] := by decide +kernel

example : (rotateRight (⟨[⟨(), [17]⟩], [17, 5], ⟨[]⟩⟩ : State Unit)).rotation.successor =
    [0, 0, 0, 0, 0, 0] := by decide +kernel

example : (rotateRight malformedState).body = malformedState.body ∧
    (rotateRight malformedState).ports = [2 ^ 250, 2 ^ 250, 7] ∧
    (rotateRight malformedState).rotation.successor =
      [2 ^ 300, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

-- One full raw cycle preserves the word but need not recover an empty malformed table.
example : (rotateRight (rotateRight (⟨[], [5, 7], ⟨[]⟩⟩ : State Unit))).ports = [5, 7] ∧
    (rotateRight (rotateRight (⟨[], [5, 7], ⟨[]⟩⟩ : State Unit))).rotation.successor =
      [0, 0, 0, 0] := by decide +kernel

example : ∃ σ : ℕ → Bool,
    (rotateRight (⟨[], [5, 5, 9], ⟨[2 ^ 300]⟩⟩ : State Unit)).body.eval
      (fun _ _ => true) σ = true ∧
    (rotateRight (⟨[], [5, 5, 9], ⟨[2 ^ 300]⟩⟩ : State Unit)).ports.map σ =
      [false, true, true] := by
  have h := (boundary_rotateRight_iff (fun _ _ => true)
    (⟨[], [5, 5, 9], ⟨[2 ^ 300]⟩⟩ : State Unit) [true, true, false]).mpr
    ⟨fun z => decide (z = 5), rfl, by decide +kernel⟩
  simpa only [List.reverse_cons, List.reverse_nil, List.rotate_cons_succ,
    List.rotate_zero, List.cons_append, List.nil_append] using h

example {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun I : State Rel => (rotateRight I).rotation.successor)
      (encState encRel) (encList encNat) :=
  Graph.RotationCertificate.computableInPolyTime_successor.comp
    (encState_rotation_polyTime encRel (computableInPolyTime_rotateRight encRel))

example : ComputableInPolyTime (fun ports : List ℕ =>
      rotateRight (⟨[⟨(), []⟩], ports, ⟨[2 ^ 300]⟩⟩ : State Unit))
      (encList encNat) (encState encUnit) :=
  (computableInPolyTime_rotateRight encUnit).comp
    (encState_mk_polyTime encUnit (ComputableInPolyTime.const ([⟨(), []⟩] : CSP Unit ℕ))
      ComputableInPolyTime.id'
      (ComputableInPolyTime.const (⟨[2 ^ 300]⟩ : Graph.RotationCertificate)))

-- The actual old opposite-direction gadget constructor, not a copied table surgery.
example : ((Witness.atom (fun _ : Unit => 3) (fun _ _ => true) ()).rotate).certificate.successor =
    [8, 3, 6, 5, 10, 1, 2, 9, 0, 11, 4, 7] := by
  rw [GadgetWitness.rotate_certificate]
  decide +kernel

end CslibFrontierTests.CSPBoundaryRotation

end CslibFrontierTests.Merged.CSPBoundaryRotation

namespace CslibFrontierTests.Merged.CSPCrossAdjacentTransposition

namespace CslibFrontierTests.CSPCrossAdjacentTransposition

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.Crossover
open Cslib.Complexity Cslib.Complexity.CSP OrderedBoundary CrossInsertion
open Cslib.BitString Turing.MultiTapeTM

private abbrev g := figureOneB
private abbrev w := figureOneBBoundary

private def unused : State Unit := ⟨[], [10, 20, 30, 40], ⟨[0, 3, 2, 5, 4, 7, 6, 1]⟩⟩

/-- The literal production boundary fixture passes both full input checks. -/
theorem four_port_source_accepted :
    (⟨[], [10, 20, 30, 40], ⟨[0, 3, 2, 5, 4, 7, 6, 1]⟩⟩ : State Unit).Accepted := by
  decide +kernel

example : (transposeAdjacent g w unused 1).Accepted :=
  accepted_transposeAdjacent g w unused 1 (by decide +kernel)

example : OrderedBoundary.verify (transposeAdjacent g w unused 1).body
    (transposeAdjacent g w unused 1).ports (transposeAdjacent g w unused 1).rotation = true :=
  (accepted_transposeAdjacent g w unused 1 (by decide +kernel)).2

example : (transposeAdjacent g w unused 1).ports = [20, 5, 7, 80] ∧
    (transposeAdjacent g w unused 1).body =
      [⟨(), [60, 40, 9, 7]⟩, ⟨(), [5, 7, 9, 40]⟩] ∧
    (transposeAdjacent g w unused 1).rotation.successor.length = 24 := by
  decide +kernel

-- Numeric projections are of the literal executed program, not a replacement certificate.
example : (transposeAdjacent g w unused 1).rotation =
    (rotateLeft (transposeTail g w (rotateRight unused))).rotation := rfl

example : (transposeAdjacent g w unused 0).ports = [5, 7, 60, 80] :=
  ports_transposeAdjacent g w [] [] 10 20 [30, 40] unused.rotation

example : transposeAdjacent g w unused 2 = transposeTail g w unused :=
  transposeAdjacent_tail g w [] [10, 20] 30 40 unused.rotation

private def sigma (z : ℕ) : Bool := decide (z = 30 ∨ z = 40)

example : ∃ τ : ℕ → Bool, (transposeAdjacent g w unused 1).body.eval nearSem τ = true ∧
    (∀ z, τ (2 * z) = sigma z) ∧ τ (2 * 123456) = false ∧
    (transposeAdjacent g w unused 1).ports.map τ = [false, true, false, true] := by
  obtain ⟨τ, ht, he, hv⟩ :=
    (eval_transposeAdjacent_iff g w [] [10] 20 30 [40] unused.rotation sigma).mp rfl
  exact ⟨τ, ht, he, by simpa [sigma] using he 123456, by simpa [sigma, unused] using hv⟩

example : ¬∃ τ : ℕ → Bool, (transposeAdjacent g w unused 1).body.eval nearSem τ = true ∧
    (∀ z, τ (2 * z) = sigma z) ∧
    (transposeAdjacent g w unused 1).ports.map τ = [false, false, true, true] := by
  rintro ⟨τ, ht, he, hv⟩
  have h := (recover_transposeAdjacent g w [] [10] 20 30 [40] unused.rotation τ ht).2
  simp only [he] at h
  change (transposeAdjacent g w unused 1).ports.map τ = _ at h
  rw [hv] at h
  simp [sigma] at h

private def repeated : State Unit :=
  ⟨[], [2 ^ 250, 17, 17, 2 ^ 250], ⟨[2 ^ 300]⟩⟩

example : (transposeAdjacent g w repeated 1).ports = [2 * 2 ^ 250, 5, 7, 2 * 2 ^ 250] :=
  ports_transposeAdjacent g w [] [2 ^ 250] 17 17 [2 ^ 250] repeated.rotation

example : ∃ τ : ℕ → Bool, (transposeAdjacent g w repeated 1).body.eval nearSem τ = true ∧
    (∀ z, τ (2 * z) = false) ∧
    (transposeAdjacent g w repeated 1).ports.map τ = [false, false, false, false] := by
  simpa only [repeated, List.length_cons, List.length_nil,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
    (eval_transposeAdjacent_iff g w [] [2 ^ 250] 17 17 [2 ^ 250] repeated.rotation
      (fun _ => false)).mp rfl

private def malformed : State Unit :=
  ⟨[⟨(), []⟩, ⟨(), [17, 17]⟩], [2 ^ 250, 17, 17], ⟨[2 ^ 300, 9]⟩⟩

example : transposeAdjacent g w malformed (2 ^ 300) = malformed :=
  transposeAdjacent_invalid g w malformed _ (by decide +kernel)

example : transposeAdjacent g w malformed 2 = malformed :=
  transposeAdjacent_invalid g w malformed _ (by decide +kernel)

example : (transposeAdjacent g w malformed 0).body.head? = some ⟨(), []⟩ ∧
    (transposeAdjacent g w malformed 0).body.length = 4 := by
  decide +kernel

-- Arity rejection is independent of what arbitrary semantics might assign wrong lengths.
example {Rel : Type} {ar : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (g : PPGadget ar sem cross) (w : GadgetWitness g) (I : State Rel) (j : ℕ)
    (h : ¬I.body.WellFormed ar) : ¬(transposeAdjacent g w I j).body.WellFormed ar :=
  fun ho => h ((wellFormed_transposeAdjacent_iff g w I j).mp ho)

example : ¬(transposeAdjacent g w malformed 0).body.WellFormed (fun _ => 4) := by
  rw [wellFormed_transposeAdjacent_iff]
  decide +kernel

example : (transposeAdjacent g w unused 1).rotation.successor =
    [0, 3, 14, 5, 12, 7, 10, 1, 20, 11, 18, 13,
      4, 15, 2, 9, 16, 19, 6, 21, 8, 23, 22, 17] := by
  unfold transposeAdjacent unused transposeTail rotateLeft rotateRight fuseHead hideHead
    CrossInsertion.insert g w
  rw [figureOneBBoundary_certificate]
  decide +kernel

example : ¬∃ τ : ℕ → Bool, (transposeAdjacent g w malformed 0).body.eval nearSem τ = true := by
  rintro ⟨τ, ht⟩
  have h := (recover_transposeAdjacent g w malformed.body [] (2 ^ 250) 17 [17]
    malformed.rotation τ ht).1
  change false = true at h
  cases h

example (c : Graph.RotationCertificate) :
    transposeAdjacent g w (⟨malformed.body, [], c⟩ : State Unit) 0 =
      ⟨malformed.body, [], c⟩ :=
  transposeAdjacent_invalid g w _ _ (by change (0 : ℕ) ≤ 1; omega)

example (c : Graph.RotationCertificate) :
    transposeAdjacent g w (⟨malformed.body, [2 ^ 250], c⟩ : State Unit) 0 =
      ⟨malformed.body, [2 ^ 250], c⟩ :=
  transposeAdjacent_invalid g w _ _ (by change (1 : ℕ) ≤ 1; omega)

-- A positive raw full cycle need not be identity: never reduce the executed loop count mod P.
example : (rotateLeft (rotateLeft (⟨[], [10, 20], ⟨[]⟩⟩ : State Unit))).rotation.successor =
    [0, 0, 0, 0] ∧
    rotateLeft (rotateLeft (⟨[], [10, 20], ⟨[]⟩⟩ : State Unit)) ≠ ⟨[], [10, 20], ⟨[]⟩⟩ := by
  have htable : (rotateLeft (rotateLeft (⟨[], [10, 20], ⟨[]⟩⟩ : State Unit))).rotation.successor =
      [0, 0, 0, 0] := by decide +kernel
  refine ⟨htable, ?_⟩
  intro h
  have hnil := congrArg (fun I : State Unit => I.rotation.successor) h
  rw [htable] at hnil
  cases hnil

example {Rel : Type} {ar : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (g : PPGadget ar sem cross) (w : GadgetWitness g) (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun p : State Rel × ℕ => transposeAdjacent g w p.1 p.2)
      (encProd (encState encRel) encNat) (encState encRel) :=
  computableInPolyTime_transposeAdjacent g w encRel

example (encRel : Unit ↪ List Bool) :
    ComputableInPolyTime
      (fun p : State Unit × ℕ => (transposeAdjacent g w p.1 p.2).ports)
      (encProd (encState encRel) encNat) (encList encNat) :=
  encState_ports_polyTime encRel (computableInPolyTime_transposeAdjacent g w encRel)

example (encRel : Unit ↪ List Bool) (I : State Unit) :
    encState encRel I = encProd (encCSP encRel encNat)
      (encProd (encList encNat) Graph.encRotationCertificate) (I.body, I.ports, I.rotation) := rfl

end CslibFrontierTests.CSPCrossAdjacentTransposition

end CslibFrontierTests.Merged.CSPCrossAdjacentTransposition

namespace CslibFrontierTests.Merged.CSPCrossInsertion

namespace CslibFrontierTests.CSPCrossInsertion

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.Crossover
open Cslib.Complexity Cslib.Complexity.CSP OrderedBoundary CrossInsertion
open Cslib.BitString Turing.MultiTapeTM

private def arity (r : Fin 4) : ℕ := if r = 0 then 4 else if r = 1 then 1 else 0

private def sem (r : Fin 4) (xs : List Bool) : Bool :=
  if r = 0 then decide (xs.getD 0 false = xs.getD 2 false ∧
    xs.getD 1 false = xs.getD 3 false) else decide (r ≠ 3)

private def template : PPGadget arity sem cross :=
  (PPGadget.atom (arity := arity) (sem := sem) 0).retarget fun (a : Fin 4 → Bool) => by
    change (a 0 = a 2 ∧ a 1 = a 3) ↔ sem 0 (List.ofFn a) = true
    simp [sem, List.ofFn_succ]

private def templateWitness : GadgetWitness template := Witness.atom arity sem 0

/-- A repeated sparse name, a closed true nullary row, and one boundary marker. -/
def sparse : State (Fin 4) where
  body := [⟨1, [2 ^ 250]⟩, ⟨1, [2 ^ 250]⟩, ⟨2, []⟩]
  ports := [2 ^ 250]
  rotation := ⟨[2, 1, 4, 3, 0, 5]⟩

private def closed : State (Fin 4) where
  body := sparse.body
  ports := []
  rotation := ⟨[2, 1, 0, 3]⟩

private def empty : State (Fin 4) := ⟨[], [], ⟨[]⟩⟩

private def closedFalse : State (Fin 4) := ⟨[⟨3, []⟩], [], ⟨[]⟩⟩

example : sparse.Accepted ∧ closed.Accepted ∧ empty.Accepted ∧ closedFalse.Accepted := by
  decide +kernel

example : (insert template templateWitness sparse).Accepted :=
  accepted_insert template templateWitness sparse (by decide +kernel)

example : (insert template templateWitness closed).Accepted ∧
    (insert template templateWitness empty).Accepted ∧
    (insert template templateWitness closedFalse).Accepted :=
  ⟨accepted_insert template templateWitness closed (by decide +kernel),
    accepted_insert template templateWitness empty (by decide +kernel),
    accepted_insert template templateWitness closedFalse (by decide +kernel)⟩

example : (insert template templateWitness sparse).body =
    [⟨1, [2 * 2 ^ 250]⟩, ⟨1, [2 * 2 ^ 250]⟩, ⟨2, []⟩, ⟨0, [1, 3, 5, 7]⟩] ∧
    (insert template templateWitness sparse).ports = [2 * 2 ^ 250, 1, 3, 5, 7] := by
  decide +kernel

example : (insert template templateWitness empty).rotation.successor =
    [14, 3, 12, 5, 10, 7, 8, 1, 6, 11, 4, 13, 2, 15, 0, 9] := by
  decide +kernel

example : OrderedBoundary.verify (insert template templateWitness empty).body
    [7, 5, 3, 1] (insert template templateWitness empty).rotation = false := by
  decide +kernel

example : (insert template templateWitness sparse).rotation.successor =
    [2, 1, 20, 3, 18, 7, 16, 9, 14, 11, 12, 5, 10, 15, 8, 17, 6, 19, 4, 21, 0, 13] ∧
    (insert template templateWitness closed).rotation.successor =
      [2, 1, 0, 3, 18, 7, 16, 9, 14, 11, 12, 5, 10, 15, 8, 17, 6, 19, 4, 13] := by
  decide +kernel

example (σ : ℕ → Bool) (a : Fin 4 → Bool) :
    sparse.body.eval sem σ = true ∧ a ∈ cross ↔
      ∃ τ : ℕ → Bool, (insert template templateWitness sparse).body.eval sem τ = true ∧
        (∀ x, τ (2 * x) = σ x) ∧ (∀ i : Fin 4, τ (2 * i.val + 1) = a i) :=
  eval_insert_iff template templateWitness sparse σ a

example : ∃ τ : ℕ → Bool, (insert template templateWitness sparse).body.eval sem τ = true ∧
    (∀ x, τ (2 * x) = false) ∧ (∀ i : Fin 4, τ (2 * i.val + 1) = false) :=
  (eval_insert_iff template templateWitness sparse (fun _ => false) (fun _ => false)).mp
    ⟨by decide +kernel, by decide +kernel⟩

example : ¬∃ τ : ℕ → Bool, (insert template templateWitness sparse).body.eval sem τ = true ∧
    (∀ x, τ (2 * x) = false) ∧
      (∀ i : Fin 4, τ (2 * i.val + 1) = decide (i = 2)) := by
  intro h
  have ha := (eval_insert_iff template templateWitness sparse
    (fun _ => false) (fun i => decide (i = 2))).mpr h
  exact (by decide +kernel : (fun i : Fin 4 => decide (i = 2)) ∉ cross) ha.2

example (τ : ℕ → Bool) : (insert template templateWitness closedFalse).body.eval sem τ = false := by
  simp [CrossInsertion.insert, closedFalse, CSP.relabel, Constraint.relabel,
    CSP.eval, Constraint.eval, sem]

private def malformed : State (Fin 4) :=
  { sparse with ports := [2 ^ 250, 2 ^ 250], rotation := ⟨[2 ^ 300]⟩ }

example : (insert template templateWitness malformed).ports =
    [2 * 2 ^ 250, 2 * 2 ^ 250, 1, 3, 5, 7] ∧
    ¬(insert template templateWitness malformed).ports.Nodup := by
  decide +kernel

example : (insert template templateWitness malformed).rotation.successor.length = 24 := by
  decide +kernel

example : (encNat (2 * 2 ^ 250)).length = (encNat (2 ^ 250)).length + 1 :=
  length_evenName _ (by decide +kernel)

example (I : State (Fin 4)) :
    encState (encFinEnum (Fin 4)) I =
      encProd (encCSP (encFinEnum (Fin 4)) encNat)
        (encProd (encList encNat) Graph.encRotationCertificate) (I.body, I.ports, I.rotation) := rfl

example : ComputableInPolyTime (insert template templateWitness)
    (encState (encFinEnum (Fin 4))) (encState (encFinEnum (Fin 4))) :=
  computableInPolyTime_insert template templateWitness (encFinEnum (Fin 4))

end CslibFrontierTests.CSPCrossInsertion

end CslibFrontierTests.Merged.CSPCrossInsertion

namespace CslibFrontierTests.Merged.CSPCrossTailTransposition

namespace CslibFrontierTests.CSPCrossTailTransposition

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.Crossover
open Cslib.Complexity Cslib.Complexity.CSP OrderedBoundary CrossInsertion
open Cslib.BitString Turing.MultiTapeTM

private abbrev g := figureOneB
private abbrev w := figureOneBBoundary

private def unused : State Unit := ⟨[], [10, 20], ⟨[0, 3, 2, 1]⟩⟩

example : unused.Accepted := by decide +kernel

example : (transposeTail g w unused).Accepted :=
  accepted_transposeTail g w unused (by decide +kernel)

-- The checker is applied to the actual emitted table, without replacing it by a witness.
example : OrderedBoundary.verify (transposeTail g w unused).body
    (transposeTail g w unused).ports (transposeTail g w unused).rotation = true :=
  (accepted_transposeTail g w unused (by decide +kernel)).2

example : (transposeTail g w unused).body =
    [⟨(), [40, 20, 9, 7]⟩, ⟨(), [5, 7, 9, 20]⟩] ∧
    (transposeTail g w unused).ports = [5, 7] ∧
    (transposeTail g w unused).rotation.successor.length = 20 := by
  decide +kernel

-- The same semantic witness also fixes an old name absent from both body and ports.
example : ∃ τ : ℕ → Bool, (transposeTail g w unused).body.eval nearSem τ = true ∧
    (∀ z, τ (2 * z) = decide (z = 20)) ∧
    τ (2 * 123456) = false ∧ (transposeTail g w unused).ports.map τ = [true, false] := by
  obtain ⟨τ, ht, he, hv⟩ := (eval_transposeTail_iff g w [] [] 10 20 unused.rotation
    (fun z => decide (z = 20))).mp rfl
  exact ⟨τ, ht, he, by simpa using he 123456, by simpa [unused] using hv⟩

example : ¬∃ τ : ℕ → Bool, (transposeTail g w unused).body.eval nearSem τ = true ∧
    (∀ z, τ (2 * z) = decide (z = 20)) ∧
    (transposeTail g w unused).ports.map τ = [false, true] := by
  rintro ⟨τ, ht, he, hv⟩
  have h := (recover_transposeTail g w [] [] 10 20 unused.rotation τ ht).2
  simp only [List.map_nil, List.nil_append, he] at h
  change (transposeTail g w unused).ports.map τ = _ at h
  rw [hv] at h
  contradiction

private def repeated : State Unit := ⟨[], [2 ^ 250, 17, 17], ⟨[2 ^ 300]⟩⟩

example : (transposeTail g w repeated).ports = [2 * 2 ^ 250, 5, 7] :=
  ports_transposeTail g w [] [2 ^ 250] 17 17 repeated.rotation

example : ∃ τ : ℕ → Bool, (transposeTail g w repeated).body.eval nearSem τ = true ∧
    (∀ z, τ (2 * z) = false) ∧
    (transposeTail g w repeated).ports.map τ = [false, false, false] := by
  simpa only [repeated, List.map_cons, List.map_nil, List.nil_append, List.cons_append]
    using (eval_transposeTail_iff g w [] [2 ^ 250] 17 17 repeated.rotation
    (fun _ => false)).mp rfl

-- Repeated tail values cannot independently change after fusion, even on rejected data.
example : ¬∃ τ : ℕ → Bool, (transposeTail g w repeated).body.eval nearSem τ = true ∧
    (transposeTail g w repeated).ports.map τ = [false, true, false] := by
  rintro ⟨τ, ht, hv⟩
  have h := (recover_transposeTail g w [] [2 ^ 250] 17 17 repeated.rotation τ ht).2
  change (transposeTail g w repeated).ports.map τ = _ at h
  rw [hv] at h
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at h
  have h1 := (List.cons.inj (List.cons.inj h).2).1
  have h2 := (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).1
  have : (false : Bool) = true := h2.trans h1.symm
  cases this

private def closedFalse : State Unit :=
  ⟨[⟨(), []⟩], [2 ^ 250, 17], ⟨[2 ^ 300, 7]⟩⟩

example : (transposeTail g w closedFalse).body.head? = some ⟨(), []⟩ ∧
    (transposeTail g w closedFalse).body.length = 3 ∧
    (transposeTail g w closedFalse).body.occurrences.length = 8 := by
  decide +kernel

example : ¬∃ τ : ℕ → Bool, (transposeTail g w closedFalse).body.eval nearSem τ = true := by
  rintro ⟨τ, ht⟩
  have h := (recover_transposeTail g w closedFalse.body [] (2 ^ 250) 17
    closedFalse.rotation τ ht).1
  change false = true at h
  contradiction

-- Neither short branch inserts, doubles labels, normalizes a table, or deletes a row.
example : transposeTail g w
    (⟨[⟨(), []⟩], [], ⟨[2 ^ 300, 7, 9]⟩⟩ : State Unit) =
    ⟨[⟨(), []⟩], [], ⟨[2 ^ 300, 7, 9]⟩⟩ := rfl

example : transposeTail g w
    (⟨[⟨(), []⟩], [2 ^ 250], ⟨[2 ^ 300, 7, 9]⟩⟩ : State Unit) =
    ⟨[⟨(), []⟩], [2 ^ 250], ⟨[2 ^ 300, 7, 9]⟩⟩ := rfl

-- The raw runtime certificate has neither an accepted-state premise nor a finite alphabet.
/-- The ordinary client retains the all-raw certificate for arbitrary encoded alphabets. -/
theorem arbitraryRel_runtime {Rel : Type} {ar : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (g : PPGadget ar sem cross) (w : GadgetWitness g) (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (transposeTail g w) (encState encRel) (encState encRel) :=
  computableInPolyTime_transposeTail g w encRel

example (encRel : Unit ↪ List Bool) (I : State Unit) :
    encState encRel I = encProd (encCSP encRel encNat)
      (encProd (encList encNat) Graph.encRotationCertificate) (I.body, I.ports, I.rotation) := rfl

example (encRel : Unit ↪ List Bool) :
    ComputableInPolyTime (fun I : State Unit => (transposeTail g w I).ports)
      (encState encRel) (encList encNat) :=
  encState_ports_polyTime encRel (computableInPolyTime_transposeTail g w encRel)

end CslibFrontierTests.CSPCrossTailTransposition

end CslibFrontierTests.Merged.CSPCrossTailTransposition

namespace CslibFrontierTests.Merged.CSPCrossTranspositionSchedule

namespace CslibFrontierTests.CSPCrossTranspositionSchedule

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.Crossover
open Cslib.Complexity Cslib.Complexity.CSP OrderedBoundary CrossInsertion
open Cslib.BitString Turing.MultiTapeTM

private abbrev g := figureOneB
private abbrev w := figureOneBBoundary

-- A literal original relation row with the existing production arbitrary-arity atom table.
private def atom : State Unit :=
  ⟨[⟨(), [10,20,30,40]⟩], [10,20,30,40], atomBoundaryCertificate 4⟩

private def sigma (z : ℕ) : Bool := decide (z=20 ∨ z=40)

example : atom.Accepted := by decide +kernel

example : (transposeSchedule g w atom [0,1]).Accepted ∧
    (transposeSchedule g w atom [1,0]).Accepted :=
  ⟨accepted_transposeSchedule g w atom _ (by decide +kernel),
    accepted_transposeSchedule g w atom _ (by decide +kernel)⟩

example : OrderedBoundary.verify (transposeSchedule g w atom [0,1]).body
    (transposeSchedule g w atom [0,1]).ports (transposeSchedule g w atom [0,1]).rotation = true :=
  (accepted_transposeSchedule g w atom _ (by decide +kernel)).2

example : ∃ τ : ℕ → Bool, (transposeSchedule g w atom [0,1]).body.eval nearSem τ = true ∧
    (∀ z, τ (4*z)=sigma z) ∧ τ (4*123456)=false ∧
    (transposeSchedule g w atom [0,1]).ports.map τ = [true,false,false,true] := by
  obtain ⟨τ, ht, he, hv⟩ := (eval_transposeSchedule_iff g w atom [0,1] sigma).mp (by decide +kernel)
  change ∀ z, τ (4*z)=sigma z at he
  change _ = [sigma 20,sigma 30,sigma 10,sigma 40] at hv
  exact ⟨τ,ht,he,by simpa [sigma] using he 123456,by simpa [sigma] using hv⟩

example : ∃ τ : ℕ → Bool, (transposeSchedule g w atom [1,0]).body.eval nearSem τ = true ∧
    (∀ z, τ (4*z)=sigma z) ∧
    (transposeSchedule g w atom [1,0]).ports.map τ = [false,false,true,true] := by
  obtain ⟨τ,ht,he,hv⟩ := (eval_transposeSchedule_iff g w atom [1,0] sigma).mp (by decide +kernel)
  change ∀ z, τ (4*z)=sigma z at he
  change _ = [sigma 30,sigma 10,sigma 20,sigma 40] at hv
  exact ⟨τ,ht,he,by simpa [sigma] using hv⟩

-- ONE final assignment recovers source satisfaction and the whole word, not just existence.
example (τ : ℕ → Bool) (ht : (transposeSchedule g w atom [0, 1]).body.eval nearSem τ = true) :
    atom.body.eval nearSem (fun z => τ (4*z)) = true ∧
      (transposeSchedule g w atom [0,1]).ports.map τ =
        [τ (4*20),τ (4*30),τ (4*10),τ (4*40)] := by
  exact recover_transposeSchedule g w atom [0,1] τ ht

example : ¬∃ τ : ℕ → Bool, (transposeSchedule g w atom [0,1]).body.eval nearSem τ = true ∧
    (∀ z, τ (4*z)=sigma z) ∧
    (transposeSchedule g w atom [0,1]).ports.map τ = [false,false,true,true] := by
  rintro ⟨τ,ht,he,hv⟩
  have h := (recover_transposeSchedule g w atom [0,1] τ ht).2
  change _ = [τ (4*20),τ (4*30),τ (4*10),τ (4*40)] at h
  simp only [he] at h
  rw [hv] at h
  simp [sigma] at h

example : ∃ τ : ℕ → Bool, (transposeSchedule g w atom [0,0]).body.eval nearSem τ = true ∧
    (∀ z, τ (4*z)=sigma z) ∧
    (transposeSchedule g w atom [0,0]).ports.map τ = atom.ports.map sigma := by
  exact (eval_transposeSchedule_iff g w atom [0,0] sigma).mp (by decide +kernel)

example : (transposeSchedule g w atom [0,0]).body.length = 5 ∧
    (transposeSchedule g w atom [0,0]).body.occurrences.length = 20 ∧
    (transposeSchedule g w atom [0,0]).ports.length = 4 := by
  have h := components_transposeSchedule g w atom [0,0]
  simpa [atom, g, figureOneB, figureOneBBody, CSP.length_occurrences] using
    ⟨h.1,h.2.1,h.2.2.1⟩

example : transposeSchedule g w atom [0,0] ≠ atom := by
  intro h
  have hq := congrArg (fun I : State Unit => I.body.length) h
  have h := (components_transposeSchedule g w atom [0,0]).1
  simp [atom, g, figureOneB, figureOneBBody] at hq h
  omega

private def broken : State Unit :=
  ⟨[⟨(),[]⟩,⟨(),[17,17]⟩,⟨(),[17,17]⟩], [2^250,17,17,2^250], ⟨[2^300,9,9]⟩⟩

example : transposeSchedule g w broken [] = broken := rfl

example : transposeSchedule g w broken [2^300,3,2^300] = broken :=
  transposeSchedule_eq_self g w broken _ (by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with hj | hj | hj
    all_goals rw [hj]; decide +kernel)


-- Invalid calls are exact identity, so only the single valid request contributes a doubling.
example : transposeSchedule g w broken [2^300,0,2^300] = transposeAdjacent g w broken 0 := by
  simp only [transposeSchedule, List.foldl_cons, List.foldl_nil]
  rw [transposeAdjacent_invalid g w broken _ (by decide +kernel)]
  apply transposeAdjacent_invalid
  have h := (counts_transposeAdjacent g w broken 0).2.2
  rw [h]
  decide +kernel

example : ∃ τ : ℕ → Bool,
    (transposeSchedule g w atom [2^300,0,2^300]).body.eval nearSem τ = true ∧
    (∀ z, τ (2*z)=sigma z) ∧
    (transposeSchedule g w atom [2^300,0,2^300]).ports.map τ = [true,false,false,true] := by
  obtain ⟨τ,ht,he,hv⟩ := (eval_transposeSchedule_iff g w atom [2^300,0,2^300] sigma).mp
    (by decide +kernel)
  have hk : ([2^300, 0, 2^300] : List ℕ).countP
      (fun j => decide (j+1<atom.ports.length)) = 1 := by decide +kernel
  simp only [hk, pow_one] at he
  exact ⟨τ, ht, he, hv.trans (by decide +kernel)⟩

example : (transposeSchedule g w broken [2^300,0,2^300]).body.length = 5 := by
  have h := (components_transposeSchedule g w broken [2^300,0,2^300]).1
  have hk : ([2^300, 0, 2^300] : List ℕ).countP
      (fun j => decide (j+1<4)) = 1 := by decide +kernel
  rw [show broken.ports.length = 4 from rfl, hk] at h
  exact h

-- Both duplicate indexed rows and the false closed nullary row remain in the old prefix.
example : ((transposeSchedule g w broken [0]).body.take 3).map (fun c => c.scope.length) =
    [0,2,2] := by decide +kernel

example : ¬∃ τ : ℕ → Bool, (transposeSchedule g w broken [0,1]).body.eval nearSem τ = true := by
  rintro ⟨τ,ht⟩
  have h := (recover_transposeSchedule g w broken [0,1] τ ht).1
  change false = true at h
  cases h

example : ¬(transposeSchedule g w broken [0,1]).body.WellFormed (fun _ => 4) := by
  rw [wellFormed_transposeSchedule_iff]
  decide +kernel

example {Rel : Type} {ar : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (g : PPGadget ar sem cross) (w : GadgetWitness g) (I : State Rel) (js : List ℕ)
    (h : ¬I.body.WellFormed ar) : ¬(transposeSchedule g w I js).body.WellFormed ar :=
  fun hout => h ((wellFormed_transposeSchedule_iff g w I js).mp hout)

private def repeated : State Unit := ⟨[],[2^250,17,17,2^250],⟨[2^300]⟩⟩

example : ∃ τ : ℕ → Bool, (transposeSchedule g w repeated [1,0]).body.eval nearSem τ = true ∧
    (∀ z, τ (4*z)=false) ∧
    (transposeSchedule g w repeated [1,0]).ports.map τ = [false,false,false,false] := by
  exact (eval_transposeSchedule_iff g w repeated [1,0] (fun _ => false)).mp rfl

example : ¬∃ τ : ℕ → Bool, (transposeSchedule g w repeated [1,0]).body.eval nearSem τ = true ∧
    (transposeSchedule g w repeated [1,0]).ports.map τ = [true,false,false,false] := by
  rintro ⟨τ,ht,hv⟩
  have h := (recover_transposeSchedule g w repeated [1,0] τ ht).2
  change _ = [τ (4*17),τ (4*2^250),τ (4*17),τ (4*2^250)] at h
  rw [hv] at h
  cases hb : τ (4*17) <;> simp only [hb, List.cons.injEq] at h <;> tauto

example (c : Graph.RotationCertificate) (js : List ℕ) :
    transposeSchedule g w (⟨broken.body,[],c⟩ : State Unit) js = ⟨broken.body,[],c⟩ :=
  transposeSchedule_eq_self g w _ _ (by intro j _; simp)

example (c : Graph.RotationCertificate) (js : List ℕ) :
    transposeSchedule g w (⟨broken.body,[2^250],c⟩ : State Unit) js =
      ⟨broken.body,[2^250],c⟩ :=
  transposeSchedule_eq_self g w _ _ (by intro j _; change 1 ≤ j+1; omega)

/-- The schedule runtime certificate admits arbitrary encoded relation alphabets. -/
theorem computableInPolyTime_anyRel {Rel : Type} {ar : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (g : PPGadget ar sem cross) (w : GadgetWitness g) (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun p : State Rel × List ℕ => transposeSchedule g w p.1 p.2)
      (encProd (encState encRel) (encList encNat)) (encState encRel) :=
  computableInPolyTime_transposeSchedule g w encRel

example (encRel : Unit ↪ List Bool) :
    ComputableInPolyTime (fun p : State Unit × List ℕ => (transposeSchedule g w p.1 p.2).ports)
      (encProd (encState encRel) (encList encNat)) (encList encNat) :=
  encState_ports_polyTime encRel (computableInPolyTime_transposeSchedule g w encRel)

end CslibFrontierTests.CSPCrossTranspositionSchedule

end CslibFrontierTests.Merged.CSPCrossTranspositionSchedule

namespace CslibFrontierTests.Merged.CSPMetadataGroup

namespace CslibFrontierTests.CSPMetadataGroup

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.Crossover
open Cslib.Complexity Cslib.Complexity.CSP OrderedBoundary CrossInsertion
open Cslib.AdjacentSortTrace Turing.MultiTapeTM Cslib.BitString

private abbrev g := figureOneB
private abbrev w := figureOneBBoundary
private def atom : State Unit :=
  ⟨[⟨(),[10,20,30,40]⟩],[10,20,30,40],atomBoundaryCertificate 4⟩
private def keys : List ℕ := [2,1,2,1]
private def sigma (z : ℕ) : Bool := decide (z=20 ∨ z=40)
private def C (z : ℕ) : ℕ := if z∈([10,5] : List ℕ) then 10 else z

private theorem computed_keys : compute keys = ⟨[1,1,2,2],[2,0,1]⟩ := by
  simp [keys, compute, Cslib.AdjacentSortTrace.insert, List.range_succ]

example : (compute keys).requests=[2,0,1] ∧
    (sortBoundaryMetadata g w atom keys).ports=[10,5,7,28] := by
  rw [sortBoundaryMetadata, computed_keys]
  decide +kernel

example : sortAndCloseFirstMetadataRun g w atom keys=
    hideHead (fuseHead (sortBoundaryMetadata g w atom keys)) := by
  rw [sortAndCloseFirstMetadataRun, sortBoundaryMetadata, computed_keys]
  rfl

example : (sortAndCloseFirstMetadataRun g w atom keys).ports=[7,28] := by
  rw [sortAndCloseFirstMetadataRun, computed_keys]
  decide +kernel

example : (sortAndCloseFirstMetadataRun g w atom keys).body.length=7 ∧
    (sortAndCloseFirstMetadataRun g w atom keys).body.occurrences.length=28 ∧
    (sortAndCloseFirstMetadataRun g w atom keys).ports.length=2 ∧
    (sortAndCloseFirstMetadataRun g w atom keys).rotation.successor.length=60 := by
  rw [sortAndCloseFirstMetadataRun, computed_keys]
  decide +kernel

example : (sortAndCloseFirstMetadataRun g w atom keys).Accepted :=
  accepted_sortAndCloseFirstMetadataRun g w atom keys (by decide +kernel)

example : OrderedBoundary.verify (sortAndCloseFirstMetadataRun g w atom keys).body
    (sortAndCloseFirstMetadataRun g w atom keys).ports
    (sortAndCloseFirstMetadataRun g w atom keys).rotation=true :=
  (accepted_sortAndCloseFirstMetadataRun g w atom keys (by decide +kernel)).2

example : ∃ τ : ℕ → Bool,
    (sortAndCloseFirstMetadataRun g w atom keys).body.eval nearSem τ = true ∧
    (∀ z,τ (8*z)=sigma z) ∧ τ (8*123456)=false ∧
    (sortAndCloseFirstMetadataRun g w atom keys).ports.map τ=[false,false] := by
  obtain ⟨τ,ht,ha,hv⟩ :=
    forward_sortAndCloseFirstMetadataRun g w atom keys rfl (by decide +kernel) sigma
      (by decide +kernel) (by simp only [computed_keys]; decide +kernel)
  simp only [computed_keys] at ha hv
  change ∀ z,τ (8*z)=sigma z at ha
  change _=[sigma 10,sigma 30] at hv
  exact ⟨τ,ht,ha,by simpa [sigma] using ha 123456,by simpa [sigma] using hv⟩

example (τ : ℕ → Bool)
    (ht : (sortAndCloseFirstMetadataRun g w atom keys).body.eval nearSem τ = true) :
    atom.body.eval nearSem (fun z => τ (C (8*z)))=true ∧
    τ (C (8*20))=τ (C (8*40)) ∧
    (sortAndCloseFirstMetadataRun g w atom keys).ports.map τ=
      [τ (C (8*10)),τ (C (8*30))] := by
  have h := recover_sortAndCloseFirstMetadataRun g w atom keys rfl (by decide +kernel) τ ht
  simp only [sortBoundaryMetadata, computed_keys] at h
  change _ ∧ (∀ b∈[τ (C (8*20)),τ (C (8*40))],b=τ 10) ∧ _ at h
  exact ⟨h.1,(h.2.1 _ (by simp)).trans (h.2.1 _ (by simp)).symm,h.2.2⟩

example : ¬∃ τ : ℕ → Bool,
    (sortAndCloseFirstMetadataRun g w atom keys).body.eval nearSem τ = true ∧
      τ (C (8*20))≠τ (C (8*40)) := by
  rintro ⟨τ,ht,hne⟩
  have h := recover_sortAndCloseFirstMetadataRun g w atom keys rfl (by decide +kernel) τ ht
  simp only [sortBoundaryMetadata, computed_keys] at h
  change _ ∧ (∀ b∈[τ (C (8*20)),τ (C (8*40))],b=τ 10) ∧ _ at h
  exact hne ((h.2.1 _ (by simp)).trans (h.2.1 _ (by simp)).symm)

private def raw (ports : List ℕ) : State Unit := ⟨[],ports,⟨[]⟩⟩

example : closeFirstMetadataRun (raw [9,4,2]) [1,1,1]=
    hideHead (fuseHead (fuseHead (raw [9,4,2]))) := by rfl

example : closeFirstMetadataRun (raw [9,4,2]) [1,1,1]=raw [] := by rfl

example : closeFirstMetadataRun (raw [9,4,2]) [1,2,2]=hideHead (raw [9,4,2]) := by rfl

-- Relabeling is global: the two raw repeated names in later positions also change.
example : (closeFirstMetadataRun (raw [9,4,9,4]) [1,1,2,2]).ports=[9,9] ∧
    (closeFirstMetadataRun (raw [9,4,9,4]) [1,1,2,2]).rotation.successor=[0,0,0,0] := by
  decide +kernel

-- Unsorted helper input consumes the first consecutive run, not every matching key.
example : (closeFirstMetadataRun (raw [9,4,2,3]) [1,1,2,1]).ports=[2,3] := by decide +kernel

private def different (z : ℕ) : Bool := decide (z=4)

-- This is a counterexample to inferring input equality from output/all-name agreement.
example : (∃ τ : ℕ → Bool,
    (closeFirstMetadataRun (raw [9,4]) [1,1]).body.eval nearSem τ = true ∧
    (∀ z,τ z=different z)) ∧ different 9≠different 4 := by
  exact ⟨⟨different,rfl,fun _ => rfl⟩,by decide +kernel⟩

-- Recovering at an eliminated name really changes it; bare old-name recovery is false.
example : let collapse := fun z : ℕ => if z∈([9,4] : List ℕ) then 9 else z
    different (collapse 4)≠different 4 := by decide +kernel

private def broken : State Unit :=
  ⟨[⟨(),[]⟩,⟨(),[17,17]⟩,⟨(),[17,17]⟩], [2^250,17,17,2^250],⟨[2^300,9,9]⟩⟩

example : closeFirstMetadataRun broken [1,1,1]=broken :=
  closeFirstMetadataRun_eq_self _ _ (Or.inl (by decide +kernel))

example : sortAndCloseFirstMetadataRun g w broken [1,1,1]=broken :=
  sortAndCloseFirstMetadataRun_eq_self g w _ _ (Or.inl (by decide +kernel))

example : closeFirstMetadataRun (⟨broken.body,[],broken.rotation⟩ : State Unit) []=
    ⟨broken.body,[],broken.rotation⟩ := closeFirstMetadataRun_eq_self _ _ (Or.inr rfl)

example : sortAndCloseFirstMetadataRun g w (⟨broken.body,[],broken.rotation⟩ : State Unit) []=
    ⟨broken.body,[],broken.rotation⟩ :=
  sortAndCloseFirstMetadataRun_eq_self g w _ _ (Or.inr rfl)

private theorem singleton_raw (F : CSP Unit ℕ) (p H : ℕ) (c : Graph.RotationCertificate) :
    closeFirstMetadataRun (⟨F,[p],c⟩ : State Unit) [H]=hideHead ⟨F,[p],c⟩ := by
  simp only [closeFirstMetadataRun,List.length_cons,List.length_nil,ne_eq,not_true_eq_false,
    ↓reduceIte,List.takeWhile_cons,decide_true,List.takeWhile_nil,List.tail_cons,
    List.foldl_nil]

example : closeFirstMetadataRun (⟨broken.body,[2^250],broken.rotation⟩ : State Unit) [2^300]=
    hideHead ⟨broken.body,[2^250],broken.rotation⟩ := singleton_raw _ _ _ _

-- Huge key equality does not clock the number of fusions; the actual run tail does.
example (H : ℕ) : closeFirstMetadataRun (raw [9,4,2]) [H,H,H]=
    hideHead (fuseHead (fuseHead (raw [9,4,2]))) := by
  simp only [closeFirstMetadataRun, raw, List.length_cons, List.length_nil,
    ne_eq, not_true_eq_false, ↓reduceIte, List.takeWhile_cons, decide_true,
    List.takeWhile_nil, List.tail_cons, List.foldl_cons, List.foldl_nil]

-- Raw global relabeling changes scope names, but retains all indexed duplicate/nullary rows.
example : (closeFirstMetadataRun broken [1,1,2,2]).body.map (fun c => (c.rel,c.scope.length))=
    [((),0),((),2),((),2)] := by
  have h := (components_closeFirstMetadataRun broken [1,1,2,2]).2.2.1
  exact h

example : ¬∃ τ : ℕ → Bool, (closeFirstMetadataRun broken [1,1,2,2]).body.eval nearSem τ = true := by
  rintro ⟨τ,ht⟩
  have hr := (recover_closeFirstMetadataRun nearSem broken 1 [1,2,2] rfl τ ht).1
  change false=true at hr
  cases hr

example : broken.body.eval (fun _ _ => true) different=true := by rfl

example : ¬(closeFirstMetadataRun broken [1,1,2,2]).body.WellFormed (fun _ => 4) := by
  rw [wellFormed_closeFirstMetadataRun_iff]
  decide +kernel

example : ¬(sortAndCloseFirstMetadataRun g w broken keys).body.WellFormed (fun _ => 4) := by
  rw [wellFormed_sortAndCloseFirstMetadataRun_iff]
  decide +kernel

/-- Ordinary all-raw certificate client, without a finite relation alphabet premise. -/
theorem computableInPolyTime_anyRel {Rel : Type} {ar : Rel → ℕ}
    {sem : Rel → List Bool → Bool} (g : PPGadget ar sem cross) (w : GadgetWitness g)
    (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun p : State Rel × List ℕ => sortAndCloseFirstMetadataRun g w p.1 p.2)
      (encStateMetadata encRel) (encState encRel) :=
  computableInPolyTime_sortAndCloseFirstMetadataRun g w encRel

example {Rel : Type} (encRel : Rel ↪ List Bool) (p : State Rel × List ℕ) :
    encStateMetadata encRel p=encProd (encState encRel) (encList encNat) p := rfl

example {Rel : Type} {ar : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (g : PPGadget ar sem cross) (w : GadgetWitness g) (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime
      (fun p : State Rel × List ℕ => (sortAndCloseFirstMetadataRun g w p.1 p.2).ports)
      (encStateMetadata encRel) (encList encNat) :=
  encState_ports_polyTime encRel (computableInPolyTime_sortAndCloseFirstMetadataRun g w encRel)

-- Empty relation alphabets need neither a selected symbol nor a CROSS witness for grouping.
example : closeFirstMetadataRun (⟨[],[9,4],⟨[]⟩⟩ : State Empty) [1,1]=
    (⟨[],[],⟨[]⟩⟩ : State Empty) := by rfl

/-- The raw coalescer also has no static gadget or finite-alphabet premise. -/
theorem computableInPolyTime_raw_anyRel {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun p : State Rel × List ℕ => closeFirstMetadataRun p.1 p.2)
      (encStateMetadata encRel) (encState encRel) :=
  computableInPolyTime_closeFirstMetadataRun encRel

end CslibFrontierTests.CSPMetadataGroup

end CslibFrontierTests.Merged.CSPMetadataGroup

namespace CslibFrontierTests.Merged.CSPMetadataRuns

namespace CslibFrontierTests.CSPMetadataRuns

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.Crossover
open Cslib.Complexity Cslib.Complexity.CSP OrderedBoundary CrossInsertion
open Cslib.AdjacentSortTrace Turing.MultiTapeTM Cslib.BitString

private abbrev g := figureOneB
private abbrev w := figureOneBBoundary
private def atom : State Unit :=
  ⟨[⟨(),[10,20,30,40]⟩],[10,20,30,40],atomBoundaryCertificate 4⟩
private def keys : List ℕ := [2,1,2,1]
private def sigma (z : ℕ) : Bool := decide (z=20 ∨ z=40)

private theorem computed_keys : compute keys = ⟨[1,1,2,2],[2,0,1]⟩ := by
  simp [keys,compute,Cslib.AdjacentSortTrace.insert,List.range_succ]

example : compute keys = ⟨[1,1,2,2],[2,0,1]⟩ ∧
    (sortBoundaryMetadata g w atom keys).ports = [10,5,7,28] := by
  refine ⟨computed_keys,?_⟩
  rw [sortBoundaryMetadata,computed_keys]
  decide +kernel

example : sortAndCloseMetadataRuns g w atom keys = hideHead (fuseHead (hideHead (fuseHead
  (sortBoundaryMetadata g w atom keys)))) := by
  rw [sortAndCloseMetadataRuns,sortBoundaryMetadata,computed_keys]
  rfl

example : (sortAndCloseMetadataRuns g w atom keys).ports = [] ∧
    (sortAndCloseMetadataRuns g w atom keys).body.length = 7 ∧
    (sortAndCloseMetadataRuns g w atom keys).body.occurrences.length = 28 ∧
    (sortAndCloseMetadataRuns g w atom keys).rotation.successor.length = 56 := by
  rw [sortAndCloseMetadataRuns,computed_keys,closeMetadataRuns]
  decide +kernel

example : (sortAndCloseMetadataRuns g w atom keys).Accepted :=
  accepted_sortAndCloseMetadataRuns g w atom keys (by decide +kernel)

example : verifyRotationCertificate (sortAndCloseMetadataRuns g w atom keys).body
    (sortAndCloseMetadataRuns g w atom keys).rotation = true :=
  body_accepted_sortAndCloseMetadataRuns g w atom keys rfl (by decide +kernel)

example : (sortAndCloseMetadataRuns g w atom keys).body.map
      (fun c => (c.rel,c.scope.length)) = (sortBoundaryMetadata g w atom keys).body.map (fun c =>
        (c.rel,c.scope.length)) :=
  (components_sortAndCloseMetadataRuns g w atom keys rfl).2.2.2.1

example : ∃ τ : ℕ → Bool,
    (sortAndCloseMetadataRuns g w atom keys).body.eval nearSem τ = true ∧
      (∀ z,τ (8*z) = sigma z) ∧ τ (8*123456) = false := by
  obtain ⟨τ,ht,ha⟩ := forward_sortAndCloseMetadataRuns g w atom keys rfl sigma
    (by decide +kernel) (by
      intro i j hi hj he
      change i<4 at hi
      change j<4 at hj
      interval_cases i <;> interval_cases j <;> simp_all [keys,atom,sigma])
  have hc : (compute keys).requests.length=3 := by rw [computed_keys]; rfl
  rw [hc] at ha
  change ∀ z,τ (8*z)=sigma z at ha
  exact ⟨τ,ht,ha,by simpa [sigma] using ha 123456⟩

private def recovered (τ : ℕ → Bool) (z : ℕ) : Bool :=
  let R := compute keys
  let J := sortBoundaryMetadata g w atom keys
  τ (closeMetadataRunsRelabel J R.sortedKeys (2 ^ R.requests.length * z))

private theorem source_recovery (τ : ℕ → Bool)
    (ht : (sortAndCloseMetadataRuns g w atom keys).body.eval nearSem τ = true) :
    atom.body.eval nearSem (recovered τ) = true ∧
      recovered τ 10 = recovered τ 30 ∧ recovered τ 20 = recovered τ 40 := by
  have h := recover_sortAndCloseMetadataRuns g w atom keys rfl τ ht
  change atom.body.eval nearSem (recovered τ)=true ∧ _ at h
  have h02 := h.2.2 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h13 := h.2.2 1 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨h.1,h02,h13⟩

example (τ : ℕ → Bool)
    (ht : (sortAndCloseMetadataRuns g w atom keys).body.eval nearSem τ = true) :
    atom.body.eval nearSem (recovered τ) = true ∧
      recovered τ 10 = recovered τ 30 ∧ recovered τ 20 = recovered τ 40 := source_recovery τ ht

example : ¬∃ τ : ℕ → Bool,
    (sortAndCloseMetadataRuns g w atom keys).body.eval nearSem τ = true ∧
      recovered τ 20 ≠ recovered τ 40 := by
  rintro ⟨τ,ht,hne⟩
  exact hne (source_recovery τ ht).2.2

private def raw (ports : List ℕ) (table : List ℕ := []) : State Unit := ⟨[],ports,⟨table⟩⟩

-- Three singleton groups execute three hides, and no fusion.
example : closeMetadataRuns (raw [9,4,2]) [1,2,1] = hideHead (hideHead (hideHead (raw [9,4,2])))
  := by rfl

-- One three-member run executes two fusions and one hide. Padded callbacks are identities.
example : closeMetadataRuns (raw [9,4,2]) [1,1,1] = hideHead (fuseHead (fuseHead (raw [9,4,2])))
  := by rfl

example : let J := raw [9,4,2]
    let next := fun K : State Unit => closeFirstMetadataRun K ([1,1,1].drop (3-K.ports.length))
    next (next J) = next J ∧ next (next (next J)) = next J := by exact ⟨rfl,rfl⟩

example : let J := sortBoundaryMetadata g w atom keys
    let next := fun K : State Unit => closeFirstMetadataRun K ([1,1,2,2].drop (4-K.ports.length))
    next (next (next J)) = next (next J) ∧
      next (next (next (next J))) = next (next J) := by
  dsimp only
  let J := sortBoundaryMetadata g w atom keys
  let next := fun K : State Unit => closeFirstMetadataRun K ([1,1,2,2].drop (4-K.ports.length))
  change next (next (next J))=next (next J) ∧
    next (next (next (next J)))=next (next J)
  have hz : (next (next J)).ports=[] := by
    dsimp only [next,J]
    rw [sortBoundaryMetadata,computed_keys]
    decide +kernel
  have hfix : next (next (next J))=next (next J) := by
    apply closeFirstMetadataRun_eq_self
    right
    rw [hz]
    rfl
  exact ⟨hfix,(congrArg next hfix).trans hfix⟩

-- Low unsorted metadata closes three runs; the actual sorted word has two groups.
example : ([1,2,1] : List ℕ).splitBy (fun a b => decide (a = b)) = [[1],[2],[1]] ∧
    closeMetadataRuns (raw [9,4,2]) [1,2,1] = raw [] ∧
    (compute [1,2,1]).sortedKeys.splitBy (fun a b => decide (a = b)) = [[1,1],[2]] := by
  refine ⟨by decide +kernel,rfl,?_⟩
  simp [compute,Cslib.AdjacentSortTrace.insert,List.range_succ,List.splitBy,List.splitBy.loop]

private def colliding : State Unit := ⟨[⟨(),[9,4,2]⟩],[9,4,2,9],⟨[]⟩⟩

-- The second group changes the EARLIER hidden representative9 to2 globally.
example : (closeMetadataRuns colliding [1,1,2,2]).body = [⟨(),[2,2,2]⟩] ∧
    (closeMetadataRuns colliding [1,1,2,2]).ports = [] ∧
    (closeMetadataRuns colliding [1,1,2,2]).rotation.successor.length = 6 := by decide +kernel

private def different (z : ℕ) : Bool := decide (z=4)

-- Output/all-name agreement alone does not force source equality, even after ALL groups.
example : (∃ τ : ℕ → Bool, (closeMetadataRuns (raw [9,4]) [1,1]).body.eval nearSem τ = true ∧
      ∀ z,τ z = different z) ∧ different 9 ≠ different 4 := by
  exact ⟨⟨different,rfl,fun _ => rfl⟩,by decide +kernel⟩

example (table : List ℕ) : closeMetadataRuns (raw [] table) [] = raw [] table := rfl
example : closeMetadataRuns (raw [] [2^300,7,5]) [] = raw [] [2^300,7,5] := rfl
example : sortAndCloseMetadataRuns g w (raw [] [2^300,7,5]) [2^300,0] = raw [] [2^300,7,5] := rfl
example : sortAndCloseMetadataRuns g w (raw [9] [2^300,7,5]) [2^300,0] = raw [9] [2^300,7,5] := rfl

-- A singleton aligned run really restricts the table once, instead of returning raw input.
example : closeMetadataRuns (⟨[⟨(),[9]⟩],[9],⟨[2^300]⟩⟩ : State Unit) [2^300] =
  ⟨[⟨(),[9]⟩],[],⟨[0,0]⟩⟩ := by
  have hpow : (2^300 : ℕ) = 2^150 * 2^150 := by decide +kernel
  conv_lhs => arg 1; arg 3; arg 1; arg 1; rw [hpow]
  conv_lhs => arg 2; arg 1; rw [hpow]
  rfl

example : (closeMetadataRuns (raw [2^250,9,2^250,9] [2^300]) [2^300,2^300,0,0]).ports = [] := by
  have h := (fields_closeMetadataRuns (raw [2^250,9,2^250,9] [2^300])
    [2^300,2^300,0,0] rfl).2.1
  exact h

private def closed : State Unit :=
  ⟨[⟨(),[]⟩,⟨(),[]⟩],[9,4],⟨[2^300,7,5]⟩⟩

example : (closeMetadataRuns closed [1,1]).body = closed.body ∧
    (closeMetadataRuns closed [1,1]).body.eval (fun _ _ => false) (fun _ => false) = false := by
  decide +kernel

example : ¬(closeMetadataRuns closed [1,1]).body.WellFormed (fun _ => 1) ∧
    (closeMetadataRuns closed [1,1]).body.eval (fun _ _ => true) (fun _ => false) = true := by
  decide +kernel

example : (closeMetadataRuns colliding [1,1,2,2]).body.WellFormed (fun _ => 3) ↔
    colliding.body.WellFormed (fun _ => 3) :=
  wellFormed_closeMetadataRuns_iff _ _ _

example : closeMetadataRuns (⟨[],[9,4],⟨[]⟩⟩ : State Empty) [0,0] = ⟨[],[],⟨[]⟩⟩ := by rfl

example {Rel : Type} (encRel : Rel ↪ List Bool) (p : State Rel × List ℕ) :
    encStateMetadata encRel p = encProd (encState encRel) (encList encNat) p := rfl

example {Rel : Type} (_encRel : Rel ↪ List Bool) (p : State Rel × List ℕ) :
    (closeMetadataRuns p.1 p.2).body = (State.body (closeMetadataRuns p.1 p.2)) := rfl

/-- No finite target instance or raw validity/entry-bound provider is needed. -/
theorem arbitrary_raw_runtime {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun p : State Rel × List ℕ => closeMetadataRuns p.1 p.2)
      (encStateMetadata encRel) (encState encRel) :=
  computableInPolyTime_closeMetadataRuns encRel

/-- The actual generic alphabet and fixed actual gadget remain outside runtime. -/
theorem arbitrary_composite_runtime {Rel : Type} {ar : Rel → ℕ}
    {sem : Rel → List Bool → Bool} (g : PPGadget ar sem cross) (w : GadgetWitness g)
    (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun p : State Rel × List ℕ => sortAndCloseMetadataRuns g w p.1 p.2)
      (encStateMetadata encRel) (encState encRel) :=
  computableInPolyTime_sortAndCloseMetadataRuns g w encRel

example {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun p : State Rel × List ℕ => (closeMetadataRuns p.1 p.2).ports)
      (encStateMetadata encRel) (encList encNat) :=
  encState_ports_polyTime encRel (computableInPolyTime_closeMetadataRuns encRel)

example {Rel : Type} {ar : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (g : PPGadget ar sem cross) (w : GadgetWitness g) (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime
      (fun p : State Rel × List ℕ => (sortAndCloseMetadataRuns g w p.1 p.2).rotation)
      (encStateMetadata encRel) Graph.encRotationCertificate :=
  encState_rotation_polyTime encRel (computableInPolyTime_sortAndCloseMetadataRuns g w encRel)

-- Primitive counts come from the public ACTUAL-prefix partition theorem.
example :
    let J := sortBoundaryMetadata g w atom keys
    let sorted : List ℕ := [1,1,2,2]
    let states := fun s => (fun J : State Unit => closeFirstMetadataRun J
      (sorted.drop (sorted.length-J.ports.length)))^[s] J
    let blocks := ((List.range sorted.length).map (fun s =>
      (sorted.drop (sorted.length-(states s).ports.length)).takeWhile
        (fun b => decide (b = (sorted.drop (sorted.length-(states s).ports.length)).headD
          0)))).filter
          (fun xs => decide (xs ≠ []))
    let F := ((List.range sorted.length).map (fun s =>
      ((sorted.drop (sorted.length-(states s).ports.length)).takeWhile
        (fun b => decide (b = (sorted.drop (sorted.length-(states s).ports.length)).headD
          0))).length-1)).sum
    F = 2 ∧ blocks.length = 2 := by
  let J := sortBoundaryMetadata g w atom keys
  have hp : J.ports.length=4 := by
    change (sortBoundaryMetadata g w atom keys).ports.length=4
    rw [sortBoundaryMetadata,computed_keys]
    decide +kernel
  have h := partition_closeMetadataRuns J [1,1,2,2] hp.symm
  change _ ∧ _ ∧ _=J.ports.length-2 ∧ _=2 ∧ _ at h
  exact ⟨by simpa only [hp] using h.2.2.1,h.2.2.2.1⟩

end CslibFrontierTests.CSPMetadataRuns

end CslibFrontierTests.Merged.CSPMetadataRuns

namespace CslibFrontierTests.Merged.CSPMetadataSort

namespace CslibFrontierTests.CSPMetadataSort

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.Crossover
open Cslib.Complexity Cslib.Complexity.CSP OrderedBoundary CrossInsertion
open Cslib.AdjacentSortTrace Turing.MultiTapeTM Cslib.BitString List

example : (compute [3,2,1]).requests = [1,0,1] ∧
    (compute [3,2,1]).sortedKeys = [1,2,3] ∧
    (compute [3,2,1]).requests.foldl (fun xs j => xs.swap j (j+1)) [0,1,2] = [2,1,0] := by
  simp [compute, Cslib.AdjacentSortTrace.insert, List.range_succ, List.swap]

example : (compute [2,1,2,1]).requests = [2,0,1] ∧
    (compute [2,1,2,1]).sortedKeys = [1,1,2,2] ∧
    (compute [2,1,2,1]).requests.foldl (fun xs j => xs.swap j (j+1)) [0,1,2,3] =
      [1,3,0,2] := by simp [compute, Cslib.AdjacentSortTrace.insert, List.range_succ, List.swap]

example {α : Type} (a b c d : α) :
    (compute [2,1,2,1]).requests.foldl (fun xs j => xs.swap j (j+1)) [a,b,c,d] =
      [b,d,a,c] := by simp [compute, Cslib.AdjacentSortTrace.insert, List.range_succ, List.swap]

example : [1,3] <+ (compute [2,1,2,1]).requests.foldl
    (fun xs j => xs.swap j (j+1)) [0,1,2,3] :=
  (indices_payload.{0} [2,1,2,1]).2.2 1 3 (by decide +kernel) (by rfl)

-- The generic replay theorem compares only original keys, even on decorated payloads.
example (a b : Bool) :
    (compute [2,1,2,1]).requests.foldl (fun xs j => xs.swap j (j+1))
      [(2,false),(1,a),(2,true),(1,b)] = [(1,a),(1,b),(2,false),(2,true)] := by
  have h := replay_compute (fun p : ℕ × Bool => p.1)
    [(2,false),(1,a),(2,true),(1,b)]
  simpa [List.insertionSort_cons, List.insertionSort_nil] using h

private abbrev g := figureOneB
private abbrev w := figureOneBBoundary
private def keys : List ℕ := [2,1,2,1]

private theorem computed_keys : compute keys = ⟨[1,1,2,2],[2,0,1]⟩ := by
  simp [keys, compute, Cslib.AdjacentSortTrace.insert, List.range_succ]

-- Only this small State wrapper is new; the actual certificate and gadget are production APIs.
private def atom : State Unit :=
  ⟨[⟨(),[10,20,30,40]⟩], [10,20,30,40], atomBoundaryCertificate 4⟩
private def sigma (z : ℕ) : Bool := decide (z=20 ∨ z=40)

example : (sortBoundaryMetadata g w atom keys).Accepted :=
  accepted_sortBoundaryMetadata g w atom keys (by decide +kernel)

example : OrderedBoundary.verify (sortBoundaryMetadata g w atom keys).body
    (sortBoundaryMetadata g w atom keys).ports (sortBoundaryMetadata g w atom keys).rotation =
      true := (accepted_sortBoundaryMetadata g w atom keys (by decide +kernel)).2

-- Literal emitted names differ from the sorted original metadata and its value permutation.
example : (sortBoundaryMetadata g w atom keys).ports = [10,5,7,28] := by
  rw [sortBoundaryMetadata, computed_keys]
  decide +kernel

example : (sortBoundaryMetadata g w atom keys).body.length = 7 ∧
    (sortBoundaryMetadata g w atom keys).body.occurrences.length = 28 ∧
    (sortBoundaryMetadata g w atom keys).ports.length = 4 := by
  have h := components_sortBoundaryMetadata g w atom keys rfl
  have hc := And.intro h.1 (And.intro h.2.1 h.2.2.1)
  simp only [computed_keys] at hc
  simpa [atom, g, figureOneB, figureOneBBody, CSP.length_occurrences] using hc

example : (sortBoundaryMetadata g w atom keys).rotation.successor.length = 64 := by
  rw [sortBoundaryMetadata, computed_keys]
  decide +kernel

example : ∃ τ : ℕ → Bool, (sortBoundaryMetadata g w atom keys).body.eval nearSem τ = true ∧
    (∀ z, τ (8*z)=sigma z) ∧ τ (8*123456)=false ∧
    (sortBoundaryMetadata g w atom keys).ports.map τ = [true,true,false,false] := by
  obtain ⟨τ,ht,he,hv⟩ :=
    (eval_sortBoundaryMetadata_iff g w atom keys rfl sigma).mp (by decide +kernel)
  simp only [computed_keys] at he hv
  change ∀ z, τ (8*z)=sigma z at he
  change _ = [sigma 20,sigma 40,sigma 10,sigma 30] at hv
  exact ⟨τ,ht,he,by simpa [sigma] using he 123456,by simpa [sigma] using hv⟩

example (τ : ℕ → Bool) (ht : (sortBoundaryMetadata g w atom keys).body.eval nearSem τ = true) :
    atom.body.eval nearSem (fun z => τ (8*z)) = true ∧
      (sortBoundaryMetadata g w atom keys).ports.map τ =
        [τ (8*20),τ (8*40),τ (8*10),τ (8*30)] := by
  have hr := recover_sortBoundaryMetadata g w atom keys rfl τ ht
  simp only [computed_keys] at hr
  exact hr

-- A different noncommuting order is impossible under the SAME original-name extension.
example : ¬∃ τ : ℕ → Bool, (sortBoundaryMetadata g w atom keys).body.eval nearSem τ = true ∧
    (∀ z, τ (8*z)=sigma z) ∧
    (sortBoundaryMetadata g w atom keys).ports.map τ = [true,false,true,false] := by
  rintro ⟨τ,ht,he,hv⟩
  have h := (recover_sortBoundaryMetadata g w atom keys rfl τ ht).2
  simp only [computed_keys] at h
  change _ = [τ (8*20),τ (8*40),τ (8*10),τ (8*30)] at h
  simp only [he] at h
  rw [hv] at h
  simp [sigma] at h

-- Equal metadata does not identify distinct payload variables before the later fusion phase.
private def independent : State Unit := ⟨[],[10,20,30,40],⟨[]⟩⟩
example : ∃ τ : ℕ → Bool,
    (sortBoundaryMetadata g w independent keys).body.eval nearSem τ = true ∧
    (∀ z, τ (8*z)=decide (z=20)) ∧
    (sortBoundaryMetadata g w independent keys).ports.map τ = [true,false,false,false] := by
  obtain ⟨τ,ht,he,hv⟩ :=
    (eval_sortBoundaryMetadata_iff g w independent keys rfl (fun z => decide (z=20))).mp rfl
  simp only [computed_keys] at he hv
  exact ⟨τ,ht,he,hv.trans (by decide +kernel)⟩

private def repeated : State Unit := ⟨[],[2^250,17,17,2^250],⟨[2^300]⟩⟩
example : ¬∃ τ : ℕ → Bool,
    (sortBoundaryMetadata g w repeated keys).body.eval nearSem τ = true ∧
    (sortBoundaryMetadata g w repeated keys).ports.map τ = [false,false,true,true] := by
  rintro ⟨τ,ht,hv⟩
  have hr := (recover_sortBoundaryMetadata g w repeated keys rfl τ ht).2
  simp only [computed_keys] at hr
  change _ = [τ (8*17),τ (8*(2^250)),τ (8*(2^250)),τ (8*17)] at hr
  rw [hv] at hr
  simp only [List.cons.injEq, and_true] at hr
  have hbad : true = false := hr.2.2.1.trans hr.2.1.symm
  cases hbad

-- Distinct metadata with huge binary keys has the same bounded trace, not a huge clock.
private theorem requests_large (H : ℕ) (h : 7 < H) :
    (compute [H,7,H,7]).requests = [2,0,1] := by
  simp [compute, Cslib.AdjacentSortTrace.insert, List.range_succ, h, Nat.not_le.mpr h]

example : (compute [2^300,7,2^300,7]).requests = [2,0,1] :=
  requests_large _ (by decide +kernel)

private def broken : State Unit :=
  ⟨[⟨(),[]⟩,⟨(),[17,17]⟩,⟨(),[17,17]⟩], [2^250,17,17,2^250], ⟨[2^300,9,9]⟩⟩

-- Original names are numerically unsorted; sorted metadata still leaves EVERY byte alone.
example : sortBoundaryMetadata g w broken [0,1,2,3] = broken :=
  sortBoundaryMetadata_eq_self g w broken _ (by decide +kernel)

example (H : ℕ) : sortBoundaryMetadata g w broken [H,H,H,H] = broken :=
  sortBoundaryMetadata_eq_self g w broken _ (by
    change (List.replicate 4 _).Pairwise (· ≤ ·)
    exact List.pairwise_replicate.mpr (Or.inr (le_refl _)))

example : sortBoundaryMetadata g w broken [2^300,2^300,2^300,2^300] = broken :=
  sortBoundaryMetadata_eq_self g w broken _ (by
    change (List.replicate 4 _).Pairwise (· ≤ ·)
    exact List.pairwise_replicate.mpr (Or.inr (le_refl _)))

-- Mismatch is checked before trace generation, even on unsorted metadata.
example : sortBoundaryMetadata g w broken [3,2,1] = broken :=
  sortBoundaryMetadata_mismatch g w broken _ (by decide +kernel)

example : sortBoundaryMetadata g w (⟨broken.body,[],broken.rotation⟩ : State Unit) [1,0] =
    ⟨broken.body,[],broken.rotation⟩ :=
  sortBoundaryMetadata_mismatch g w _ _ (by decide +kernel)

example : sortBoundaryMetadata g w (⟨broken.body,[],broken.rotation⟩ : State Unit) [] =
    ⟨broken.body,[],broken.rotation⟩ :=
  sortBoundaryMetadata_eq_self g w _ _ (by constructor)

example : sortBoundaryMetadata g w (⟨broken.body,[17],broken.rotation⟩ : State Unit) [2^300] =
    ⟨broken.body,[17],broken.rotation⟩ :=
  sortBoundaryMetadata_eq_self g w _ _ (by simp only [List.pairwise_singleton])

-- Duplicate indexed rows and closed false/nullary constraints survive in the old prefix.
example : ((sortBoundaryMetadata g w broken keys).body.take 3).map Constraint.scope =
    [[],[136,136],[136,136]] := by
  rw [sortBoundaryMetadata, computed_keys]
  decide +kernel

example : ¬∃ τ : ℕ → Bool, (sortBoundaryMetadata g w broken keys).body.eval nearSem τ = true := by
  rintro ⟨τ,ht⟩
  have hr := (recover_sortBoundaryMetadata g w broken keys rfl τ ht).1
  change false=true at hr
  cases hr

-- Arity checking is syntactic, even when a supplied raw semantics returns true on [] and
-- other wrong-width words. The executor does not silently deduplicate the duplicate rows.
example : broken.body.eval (fun _ _ => true) (fun _ => false) = true := by rfl

example : ¬(sortBoundaryMetadata g w broken keys).body.WellFormed (fun _ => 4) := by
  rw [wellFormed_sortBoundaryMetadata_iff]
  decide +kernel

example (I : State Unit) (ks : List ℕ) :
    (sortBoundaryMetadata g w I ks).body.WellFormed (fun _ => 4) ↔
      I.body.WellFormed (fun _ => 4) := wellFormed_sortBoundaryMetadata_iff g w I ks

-- Encoding layout and generated projection certificates are used through ordinary imports.
example (r : Result) : encResult r =
    encProd (encList encNat) (encList encNat) (r.sortedKeys,r.requests) := by rfl

example : ComputableInPolyTime Result.sortedKeys encResult (encList encNat) := by fun_prop

/-- The guarded metadata caller admits arbitrary encoded relation alphabets. -/
theorem computableInPolyTime_anyRel {Rel : Type} {ar : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (g : PPGadget ar sem cross) (w : GadgetWitness g) (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun p : State Rel × List ℕ => sortBoundaryMetadata g w p.1 p.2)
      (encProd (encState encRel) (encList encNat)) (encState encRel) :=
  computableInPolyTime_sortBoundaryMetadata g w encRel

example {Rel : Type} {ar : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (g : PPGadget ar sem cross) (w : GadgetWitness g) (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime
      (fun p : State Rel × List ℕ => (sortBoundaryMetadata g w p.1 p.2).ports)
      (encProd (encState encRel) (encList encNat)) (encList encNat) :=
  encState_ports_polyTime encRel (computableInPolyTime_sortBoundaryMetadata g w encRel)

end CslibFrontierTests.CSPMetadataSort

end CslibFrontierTests.Merged.CSPMetadataSort

namespace CslibFrontierTests.Merged.CSPOccurrenceInitialization

/-!
# Occurrence initialization and closure tests

Repeated source variables receive distinct names during initialization. After closure, source
recovery uses the representative of each equal-variable run.
-/

namespace CslibFrontierTests.CSPOccurrenceInitialization

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.Crossover
open Cslib.Complexity Cslib.Complexity.CSP OrderedBoundary CrossInsertion
open Cslib.AdjacentSortTrace

private def sample : CSP Bool ℕ := [⟨false, [9, 9]⟩, ⟨true, []⟩, ⟨false, [2 ^ 300, 9]⟩]

example : (initializeOccurrences sample).body =
    [⟨false, [0, 1]⟩, ⟨true, []⟩, ⟨false, [2, 3]⟩] ∧
    (initializeOccurrences sample).ports = [0, 1, 2, 3] ∧ sample.vars = [9, 9, 2 ^ 300, 9] := by
  decide +kernel
example : (initializeOccurrences sample).body.length = 3 ∧
    (initializeOccurrences sample).body.occurrences.length = 4 ∧
    (initializeOccurrences sample).rotation.successor.length = 16 := by decide +kernel
example : (incidenceGraph (initializeOccurrences sample).body).vertices.length = 7 ∧
    (incidenceGraph (probeBody (initializeOccurrences sample).body
      (initializeOccurrences sample).ports)).vertices.length = 8 := by
  rw [length_vertices_incidenceGraph, length_vertices_incidenceGraph]
  decide +kernel

example : initializeOccurrences ([] : CSP Empty ℕ) = ⟨[], [], ⟨[]⟩⟩ := rfl
private def closed : CSP Unit ℕ := [⟨(), []⟩, ⟨(), []⟩]
example : (initializeOccurrences closed).body = closed ∧
    (initializeOccurrences closed).ports = [] ∧
    (initializeOccurrences closed).rotation.successor = [] := by decide +kernel
example : (initializeOccurrences closed).body.eval (fun _ _ => false) (fun _ => false) = false := by
  decide +kernel
example : (initializeOccurrences closed).body.eval (fun _ _ => true) (fun _ => false) = true ∧
    ¬(initializeOccurrences closed).body.WellFormed (fun _ => 1) := by decide +kernel

private def repeated : CSP Unit ℕ := [⟨(), [9, 9]⟩]
private def asymmetric (_ : Unit) (bs : List Bool) : Bool := bs == [false, true]
private def independent (k : ℕ) : Bool := decide (k = 1)

-- Fresh occurrence truth alone is insufficient: the original repeated variable cannot
-- simultaneously supply false and true to the same ordered relation row.
example : (initializeOccurrences repeated).body.eval asymmetric independent = true ∧
    ¬repeated.Satisfiable asymmetric := by
  constructor
  · decide +kernel
  · rintro ⟨σ, hs⟩
    cases h : σ 9 <;> simp [repeated, CSP.eval, Constraint.eval, asymmetric, h] at hs

private abbrev g := figureOneB
private abbrev w := figureOneBBoundary
private def source : CSP Unit ℕ := [⟨(), [9, 4, 9, 4]⟩]
private def sigma (v : ℕ) : Bool := decide (v = 4 ∨ v = 123456)

private theorem computed_source_keys : compute source.vars = ⟨[4, 4, 9, 9], [2, 0, 1]⟩ := by
  simp [source, CSP.vars, compute, Cslib.AdjacentSortTrace.insert, List.range_succ]

example : (initializeOccurrences source).ports = [0, 1, 2, 3] ∧
    (compute source.vars).requests = [2, 0, 1] := by
  rw [computed_source_keys]
  decide +kernel
example : (sortAndCloseInitializedOccurrences g w source).body.length = 7 ∧
    (sortAndCloseInitializedOccurrences g w source).body.occurrences.length = 28 ∧
    (sortAndCloseInitializedOccurrences g w source).ports = [] ∧
    (sortAndCloseInitializedOccurrences g w source).rotation.successor.length = 56 := by
  rw [sortAndCloseInitializedOccurrences, sortAndCloseMetadataRuns, computed_source_keys,
    closeMetadataRuns]
  decide +kernel
example : ∃ τ : ℕ → Bool,
    (sortAndCloseInitializedOccurrences g w source).body.eval nearSem τ = true ∧
      (∀ k, τ (8 * k) = if k < 4 then sigma (source.vars.getD k 0) else false) ∧
      τ (8 * 123456) = false ∧ sigma 123456 = true := by
  obtain ⟨τ, ht, ha⟩ :=
    forward_sortAndCloseInitializedOccurrences g w source sigma (by decide +kernel)
  have hc : (compute source.vars).requests.length = 3 := by rw [computed_source_keys]; rfl
  rw [hc] at ha
  change ∀ k, τ (8 * k) = if k < 4 then sigma (source.vars.getD k 0) else false at ha
  have hlarge : ¬ (123456 : ℕ) < 4 := by decide
  exact ⟨τ, ht, ha, by simpa only [ite_eq_right hlarge] using ha 123456, by decide +kernel⟩

private def freshRecovered (τ : ℕ → Bool) (k : ℕ) : Bool :=
  let I := initializeOccurrences source
  let R := compute source.vars
  let J := sortBoundaryMetadata g w I source.vars
  τ (closeMetadataRunsRelabel J R.sortedKeys (2 ^ R.requests.length * k))

private def originalRecovered (τ : ℕ → Bool) (v : ℕ) : Bool :=
  if v ∈ source.vars then freshRecovered τ (source.vars.idxOf v) else false

example (τ : ℕ → Bool)
    (ht : (sortAndCloseInitializedOccurrences g w source).body.eval nearSem τ = true) :
    source.eval nearSem (originalRecovered τ) = true ∧
      freshRecovered τ 0 = freshRecovered τ 2 ∧ freshRecovered τ 1 = freshRecovered τ 3 ∧
      originalRecovered τ 123456 = false := by
  have hs := recover_sortAndCloseInitializedOccurrences g w source τ ht
  change source.eval nearSem (originalRecovered τ) = true at hs
  have hl : source.vars.length = (initializeOccurrences source).ports.length := by decide +kernel
  have h := recover_sortAndCloseMetadataRuns g w (initializeOccurrences source) source.vars hl τ ht
  change (initializeOccurrences source).body.eval nearSem (freshRecovered τ) = true ∧ _ at h
  have h02 := h.2.2 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h13 := h.2.2 1 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [(fields_initializeOccurrences source).2.1] at h02 h13
  have hunused : (123456 : ℕ) ∉ source.vars := by decide +kernel
  exact ⟨hs, h02, h13, by rw [originalRecovered, ite_eq_right hunused]⟩

end CslibFrontierTests.CSPOccurrenceInitialization

end CslibFrontierTests.Merged.CSPOccurrenceInitialization
