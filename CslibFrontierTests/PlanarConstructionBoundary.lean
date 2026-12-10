/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.BoundaryAppendAcceptance
import CslibFrontier.Computability.PolyTime.CSP.Gadget.ConstructionCompiler
import CslibFrontier.Foundations.GroupTheory.Perm.CycleSurgery
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.AtomBoundary
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.BoundaryIdentify
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Construction
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.EdgeDeletion
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Restriction
import CslibFrontier.Logics.Propositional.CSP.Planar.OneInThree.Gadget

/-! Full original-language construction trees and their exact primitive bodies. The only
language symbol is one-in-three: neither pins nor disequality are added symbols. -/

namespace CslibFrontierTests.PlanarConstructionBoundary

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.CSP
open Cslib.Logic.PL.CSP.RelationMinor Cslib.Complexity.CSP.OrderedBoundary

private abbrev arity : Unit → ℕ := fun _ => 3

private def sem (_ : Unit) : List Bool → Bool
  | [a, b, c] => (a && !b && !c) || (!a && b && !c) || (!a && !b && c)
  | _ => false

private abbrev relation : Set (Fin 3 → Bool) := booleanRelation arity sem ()

private def atomTree : Construction arity sem relation := .atom ()

private theorem falsePin_eq : project (adjacent relation false) 1 = pin false := by
  ext a
  unfold pin project adjacent relation booleanRelation CSP.relation
  decide +revert

private theorem truePin_eq : project (adjacent relation false) 0 = pin true := by
  ext a
  unfold pin project adjacent relation booleanRelation CSP.relation
  decide +revert

private def falseTree : Construction arity sem (pin false) :=
  falsePin_eq ▸ Construction.project (.equalDrop atomTree) 1

private def trueTree : Construction arity sem (pin true) :=
  truePin_eq ▸ Construction.project (.equalDrop atomTree) 0

private theorem unequal_eq : cofactor relation 2 false = disequality := by
  ext a
  unfold disequality cofactor relation booleanRelation CSP.relation
  decide +revert

private def unequalTree : Construction arity sem disequality :=
  unequal_eq ▸ Construction.cofactor atomTree 2 false falseTree

-- Every enabling recipe is a genuine subtree. This exercises all eight grammar branches.
private def binaryTree := Construction.binaryMeet
  (.differentDrop (.flip (.rotate atomTree) 2 unequalTree) unequalTree)
  (.project atomTree 1)

example : ∃ z, binaryTree.gadget.body.eval sem (Sum.elim ![false, true] z) = true :=
  (binaryTree.gadget.correct _).mp (by
    unfold adjacent twist rotate project relation booleanRelation CSP.relation
    decide)

example : ¬∃ z, binaryTree.gadget.body.eval sem (Sum.elim ![true, true] z) = true := by
  rw [← binaryTree.gadget.correct]
  unfold adjacent twist rotate project relation booleanRelation CSP.relation
  decide

example : ¬∃ z, binaryTree.gadget.body.eval sem (Sum.elim ![false, false] z) = true := by
  rw [← binaryTree.gadget.correct]
  unfold adjacent twist rotate project relation booleanRelation CSP.relation
  decide

private def closedTree := Construction.project
  (.cofactor binaryTree 1 true trueTree) 0


example : ∃ z, closedTree.gadget.body.eval sem (Sum.elim Fin.elim0 z) = true :=
  (closedTree.gadget.correct _).mp (by
    unfold project cofactor adjacent twist rotate relation booleanRelation CSP.relation
    decide)

-- Explicit primitive recipes retain all row positions and auxiliary blocks, so these
-- kernel checks do not require computing the noncomputably selected witness tables.
private def falsePin : PPGadget arity sem (pin false) :=
  (((PPGadget.atom ()).equalDrop).project 1).retarget (by
    intro a
    exact Set.ext_iff.mp falsePin_eq a |>.symm)

private noncomputable def falseWitness : GadgetWitness falsePin :=
  let w := ((Witness.atom arity sem ()).equalDrop).project 1
  ⟨w.certificate, w.accepted⟩

private def unequal : PPGadget arity sem disequality :=
  ((PPGadget.atom ()).cofactor 2 false falsePin).retarget (by
    intro a
    exact Set.ext_iff.mp unequal_eq a |>.symm)

private noncomputable def unequalWitness : GadgetWitness unequal :=
  let w := (Witness.atom arity sem ()).cofactor 2 false falseWitness
  ⟨w.certificate, w.accepted⟩

private def flipped := (PPGadget.atom (arity := arity) (sem := sem) ()).flip 1 unequal

noncomputable example : GadgetWitness flipped :=
  (Witness.atom arity sem ()).flip 1 unequalWitness

example : flipped.body =
    ([⟨(), [.inl 0, .inr 0, .inl 2]⟩,
      ⟨(), [.inl 1, .inr 0, .inr 1]⟩, ⟨(), [.inr 1, .inr 1, .inr 2]⟩] :
      CSP Unit (Fin 3 ⊕ Fin 3)) := rfl


example : flipped.body.eval sem (Sum.elim ![true, true, false] ![false, false, true]) = true :=
  by decide +kernel

example : ∀ z, flipped.body.eval sem (Sum.elim ![true, false, true] z) = false := by
  decide +kernel

private def different := (PPGadget.atom (arity := arity) (sem := sem) ()).differentDrop unequal

example : different.body =
    ([⟨(), [.inr 0, .inl 0, .inl 1]⟩,
      ⟨(), [.inr 0, .inl 0, .inr 1]⟩, ⟨(), [.inr 1, .inr 1, .inr 2]⟩] :
      CSP Unit (Fin 2 ⊕ Fin 3)) := rfl

example : verify different.body (List.ofFn Sum.inl)
    ((Witness.atom arity sem ()).differentDrop unequalWitness).certificate = true :=
  ((Witness.atom arity sem ()).differentDrop unequalWitness).accepted

example : different.body.eval sem (Sum.elim ![true, false] ![false, false, true]) = true :=
  by decide +kernel

example : ∀ z, different.body.eval sem (Sum.elim ![true, true] z) = false := by decide +kernel

-- A reflected table is rejected on this actual ternary original-language atom.
example : verify (PPGadget.atom (arity := arity) (sem := sem) ()).body
    (List.ofFn Sum.inl) ⟨(List.range (atomBoundaryCertificate 3).successor.length).map
      (atomBoundaryCertificate 3).successor.idxOf⟩ = false := by decide +kernel

-- All free ports may be absent from the body. Probe darts, rather than invented isolate
-- darts or positive-occurrence hypotheses, still support every attachment branch.
private def emptyGadget (n : ℕ) : PPGadget arity sem (Set.univ : Set (Fin n → Bool)) where
  numAux := 0
  body := []
  wellFormed := by intro c hc; simp at hc
  correct a := by simp [CSP.eval]

private def emptyWitness (n : ℕ) : GadgetWitness (emptyGadget n) :=
  Witness.empty _ (List.nodup_ofFn.mpr Sum.inl_injective)

example : (emptyGadget 3).body.vars = [] := rfl

example : verify ((emptyGadget 3).flip 1 unequal).body (List.ofFn Sum.inl)
    ((emptyWitness 3).flip 1 unequalWitness).certificate = true :=
  ((emptyWitness 3).flip 1 unequalWitness).accepted

example : verify ((emptyGadget 2).differentDrop unequal).body (List.ofFn Sum.inl)
    ((emptyWitness 2).differentDrop unequalWitness).certificate = true :=
  ((emptyWitness 2).differentDrop unequalWitness).accepted

example : verify ((emptyGadget 1).cofactor 0 false falsePin).body []
    ((emptyWitness 1).cofactor 0 false falseWitness).certificate = true :=
  ((emptyWitness 1).cofactor 0 false falseWitness).accepted

example : ((emptyGadget 1).cofactor 0 false falsePin).body =
    ([⟨(), [.inr 0, .inr 0, .inr 1]⟩] : CSP Unit (Fin 0 ⊕ Fin 2)) := rfl

example : ((emptyGadget 1).cofactor 0 false falsePin).body.eval sem
    (Sum.elim Fin.elim0 ![false, true]) = true := by decide +kernel

example : verify ((emptyGadget 2).conj (emptyGadget 2)).body (List.ofFn Sum.inl)
    ((emptyWitness 2).binaryMeet (emptyWitness 2)).certificate = true :=
  ((emptyWitness 2).binaryMeet (emptyWitness 2)).accepted

example : verify ((emptyGadget 2).equalDrop).body (List.ofFn Sum.inl)
    (emptyWitness 2).equalDrop.certificate = true := (emptyWitness 2).equalDrop.accepted

-- An infinite original symbol type; five identical binary rows give degree five at
-- both free vertices. A nullary original symbol survives as a separate point component.
private abbrev countArity : ℕ → ℕ := id
private def countSem (_ : ℕ) (_ : List Bool) : Bool := true
private def repeatTree := Construction.binaryMeet
  (.atom (arity := countArity) (sem := countSem) 2)
  (.binaryMeet (.atom 2) (.binaryMeet (.atom 2) (.binaryMeet (.atom 2) (.atom 2))))

example : repeatTree.gadget.body = List.replicate 5 ⟨2, [.inl 0, .inl 1]⟩ := rfl

example : repeatTree.gadget.body.vars.count (.inl 0) = 5 := by decide +kernel


example : repeatTree.gadget.body.eval countSem (Sum.elim ![false, true] Fin.elim0) = true :=
  by decide +kernel

-- Apply the complete native wrapper to the same non-atom tree, including its pin and
-- disequality enabling subtrees. No boundary words or target invariant is supplied.
private def binarySourceSem (_ : Unit) : List Bool → Bool
  | [a, b] => !a && b
  | _ => false

private theorem binarySourceRelation :
    adjacent (twist (rotate relation) (Pi.single 2 true)) true ∩ project relation 1 =
      booleanRelation (fun (_ : Unit) => 2) binarySourceSem () := by
  ext a
  unfold adjacent twist rotate project relation booleanRelation CSP.relation binarySourceSem
  decide +revert

private def sourceTrees (_ : Unit) : Construction arity sem
    (booleanRelation (fun (_ : Unit) => 2) binarySourceSem ()) :=
  binarySourceRelation ▸ binaryTree

open Cslib.Complexity.CSP Cslib.Complexity.CSP.GadgetRotation

private noncomputable def compiledBinary := compileConstructions sourceTrees

example : verifyRotationCertificate
    (compiledBinary ([⟨(), [2 ^ 250, 7]⟩], ⟨[0, 3, 2, 1]⟩)).1
    (compiledBinary ([⟨(), [2 ^ 250, 7]⟩], ⟨[0, 3, 2, 1]⟩)).2 = true :=
  (verifyRotationCertificate_compileConstructions_iff sourceTrees _).mpr (by decide +kernel)

example : (compiledBinary ([⟨(), [2 ^ 250, 7]⟩], ⟨[0, 3, 2, 1]⟩)).1.Satisfiable sem := by
  have h := (wellFormed_certifiedSatisfiable_compileConstructions_iff sourceTrees
    ([⟨(), [2 ^ 250, 7]⟩], ⟨[0, 3, 2, 1]⟩)).mpr
      ⟨by decide, by decide +kernel, ⟨fun v => decide (v = 7), by decide +kernel⟩⟩
  exact h.2.2

example : verifyRotationCertificate
    (compiledBinary ([⟨(), [7, 7]⟩], ⟨[2, 3, 0, 1]⟩)).1
    (compiledBinary ([⟨(), [7, 7]⟩], ⟨[2, 3, 0, 1]⟩)).2 = true :=
  (verifyRotationCertificate_compileConstructions_iff sourceTrees _).mpr (by decide +kernel)

example : ¬ (compiledBinary ([⟨(), [7, 7]⟩], ⟨[2, 3, 0, 1]⟩)).1.Satisfiable sem := by
  intro hsat
  have h := (wellFormed_certifiedSatisfiable_compileConstructions_iff sourceTrees
    ([⟨(), [7, 7]⟩], ⟨[2, 3, 0, 1]⟩)).mp
      ⟨wellFormed_compileConstructions sourceTrees _,
        (verifyRotationCertificate_compileConstructions_iff sourceTrees _).mpr
          (by decide +kernel), hsat⟩
  obtain ⟨σ, hσ⟩ := h.2.2
  cases hv : σ 7 <;> simp [CSP.eval, Constraint.eval, binarySourceSem, hv] at hσ

end CslibFrontierTests.PlanarConstructionBoundary

namespace CslibFrontierTests.PlanarAtomBoundary

/-! Actual atom/probe tables and indexed duplicate-constraint chirality cases. -/

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open Cslib.Complexity.CSP Cslib.Complexity.CSP.OrderedBoundary

private def atom (n : ℕ) := PPGadget.atom (arity := fun (_ : Unit) => n)
  (sem := fun (_ : Unit) (_ : List Bool) => false) ()

example : verify (atom 0).body (List.ofFn Sum.inl) (atomBoundaryCertificate 0) = true := by
  decide +kernel

example : verify (atom 1).body (List.ofFn Sum.inl) (atomBoundaryCertificate 1) = true := by
  decide +kernel

example : verify (atom 3).body (List.ofFn Sum.inl) (atomBoundaryCertificate 3) = true := by
  decide +kernel

example (n : ℕ) : verify (atom n).body (List.ofFn Sum.inl) (atomBoundaryCertificate n) = true :=
  atomBoundaryCertificate_accepted (fun (_ : Unit) => n) (fun _ _ => false) ()

example : (atomBoundaryCertificate 2).successor = [6, 3, 4, 1, 2, 7, 0, 5] := by decide

example : bodyCertificate (atom 3).body (atomBoundaryCertificate 3) = ⟨[0, 3, 2, 5, 4, 1]⟩ := by
  decide +kernel

private abbrev repeated : CSP Unit (Fin 3) := [⟨(), [0, 1, 2]⟩, ⟨(), [0, 1, 2]⟩]
private abbrev reversed : CSP Unit (Fin 3) := [⟨(), [0, 1, 2]⟩, ⟨(), [0, 2, 1]⟩]

-- Both literal constraint positions survive. Their fixed forward argument rotations
-- produce a positive-genus rotation when the two ternary words have the same chirality.
example : verifyArgumentOrder repeated ⟨[6, 3, 8, 5, 10, 1, 0, 9, 2, 11, 4, 7]⟩ = true := by
  decide +kernel

example : verifyRotationCertificate repeated ⟨[6, 3, 8, 5, 10, 1, 0, 9, 2, 11, 4, 7]⟩ = false := by
  decide +kernel

example : verifyRotationCertificate reversed ⟨[6, 3, 10, 5, 8, 1, 0, 9, 4, 11, 2, 7]⟩ = true := by
  decide +kernel

-- Global mirroring retains a graph sphere rotation but reverses the prescribed ternary
-- argument order. It cannot silently supply a boundary witness for the original scopes.
example : Graph.RotationCertificate.verifyGenusZero
    (incidenceGraph (probeBody (atom 3).body (List.ofFn Sum.inl)))
      ⟨[10, 5, 8, 1, 6, 3, 4, 11, 2, 7, 0, 9]⟩ = true := by decide +kernel

example : verifyRotationCertificate (probeBody (atom 3).body (List.ofFn Sum.inl))
    ⟨[10, 5, 8, 1, 6, 3, 4, 11, 2, 7, 0, 9]⟩ = false := by decide +kernel

end CslibFrontierTests.PlanarAtomBoundary

/-! Actual boundary appends and adjacent joins retain unused ports and a degree-six cutvertex. -/

namespace CslibFrontierTests.PlanarBoundaryJoin

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Cslib.Complexity.CSP
  Cslib.Complexity.CSP.OrderedBoundary

private abbrev F : CSP Unit ℕ :=
  [⟨(), [0]⟩, ⟨(), [0]⟩, ⟨(), [0]⟩, ⟨(), [0]⟩, ⟨(), [0]⟩, ⟨(), [0]⟩, ⟨(), []⟩]

private def w : Witness F (List.ofFn ![0, 1]) :=
  Witness.ofProbe (by decide) ⟨[2, 1, 4, 3, 6, 5, 8, 7, 10, 9, 14, 11, 12, 15, 0, 13]⟩ (by decide)

private def v : Witness ([] : CSP Unit ℕ) (List.ofFn ![2]) :=
  Witness.ofProbe (by decide) ⟨[0, 1]⟩ (by decide)

private def joined : Witness F (List.ofFn ![0, 1] ++ List.ofFn ![2]) :=
  w.appendComputed v (by simp [F, CSP.vars, List.ofFn_succ]) (by decide)


example : F.length = 7 ∧ F.vars.count 0 = 6 := by decide

example : 1 ∉ F.vars ∧ 2 ∉ F.vars := by decide

private noncomputable def folded : Witness (F.relabel (Function.update id 1 0))
    (List.ofFn (fun i : Fin 2 => Function.update id 1 0 (![0, 1, 2] i.succ))) :=
  (show Witness F (List.ofFn ![0, 1, 2]) from joined).identifyFirstTwoOfFn
    (Function.update id 1 0) (by decide) (by intros; rfl) (by decide)


example : F.relabel (Function.update id 1 0) = F := rfl

noncomputable example : Witness (F.relabel (Function.update id 1 0)) [] :=
  (show Witness _ [0, 2] from folded).forgetHead (by decide) |>.forgetHead (by decide)

end CslibFrontierTests.PlanarBoundaryJoin

/-! Executed boundary restrictions with every removed-point visit pattern and full checkers. -/

namespace CslibFrontierTests.PlanarBoundaryRestriction

open Cslib.Complexity CSP.OrderedBoundary Graph Graph.RotationSystem

private abbrev loop : Graph := ⟨[0, 88, 88], [(0, 0)]⟩

private def firstOrder : RotationSystem (lastEdgeGraph loop 0 0) where
  rotate := Equiv.swap ((⟨0, by decide⟩, false) : Dart (lastEdgeGraph loop 0 0))
      (⟨1, by decide⟩, false) *
    Equiv.swap ((⟨1, by decide⟩, false) : Dart (lastEdgeGraph loop 0 0)) (⟨1, by decide⟩, true) *
    Equiv.swap ((⟨1, by decide⟩, true) : Dart (lastEdgeGraph loop 0 0)) (⟨0, by decide⟩, true)
  sameCycle_iff := by decide +kernel

private def secondOrder : RotationSystem (lastEdgeGraph loop 0 0) where
  rotate := firstOrder.rotate.symm
  sameCycle_iff := by decide +kernel

-- In one orientation the actual scan is 0 -> 2 -> 3 -> 1; in the other orientation
-- it is 1 -> 3 -> 2 -> 0. Both are genuine three-step first returns.
example : RotationCertificate.ofRotation firstOrder = ⟨[2, 0, 3, 1]⟩ ∧
    RotationCertificate.ofRotation secondOrder = ⟨[1, 3, 0, 2]⟩ := by decide +kernel

example : restrictPrefix 2 (RotationCertificate.ofRotation firstOrder) = ⟨[1, 0]⟩ ∧
    restrictPrefix 2 (RotationCertificate.ofRotation secondOrder) = ⟨[1, 0]⟩ := by decide +kernel

example : RotationCertificate.verifyGenusZero loop
    (restrictPrefix 2 (RotationCertificate.ofRotation firstOrder)) = true := by decide +kernel

example : RotationCertificate.verifyGenusZero loop
    (restrictPrefix 2 (RotationCertificate.ofRotation secondOrder)) = true := by decide +kernel

-- The public theorem ties the literal scan to the literal constructed rotation, rather
-- than merely asserting existence of some accepted target table.
example : restrictPrefix 2 (RotationCertificate.ofRotation firstOrder) =
    RotationCertificate.ofRotation firstOrder.deleteLastEdge :=
  restrictPrefix_ofRotation_deleteLastEdge firstOrder

private abbrev edge : Graph := ⟨[0, 1, 99], [(0, 1)]⟩

private def bigon : RotationSystem (lastEdgeGraph edge 0 1) where
  rotate := Equiv.swap ((⟨0, by decide⟩, false) : Dart (lastEdgeGraph edge 0 1))
    (⟨1, by decide⟩, false) * Equiv.swap
      ((⟨0, by decide⟩, true) : Dart (lastEdgeGraph edge 0 1)) (⟨1, by decide⟩, true)
  sameCycle_iff := by decide +kernel

-- Both two-step paths occur, one through each deleted end.
example : RotationCertificate.ofRotation bigon = ⟨[2, 3, 0, 1]⟩ ∧
    restrictPrefix 2 (RotationCertificate.ofRotation bigon) = ⟨[0, 1]⟩ := by decide +kernel

example : RotationCertificate.verifyGenusZero edge
    (restrictPrefix 2 (RotationCertificate.ofRotation bigon)) = true := by decide +kernel

private abbrev points : Graph := ⟨[0, 1, 66, 66], []⟩

private def bridge : RotationSystem (lastEdgeGraph points 0 1) where
  rotate := Equiv.refl _
  sameCycle_iff := by decide +kernel

example : restrictPrefix 0 (RotationCertificate.ofRotation bridge) = ⟨[]⟩ ∧
    RotationCertificate.verifyGenusZero points
      (restrictPrefix 0 (RotationCertificate.ofRotation bridge)) = true := by decide +kernel

example : restrictPrefix 0 (RotationCertificate.ofRotation bridge) =
    RotationCertificate.ofRotation bridge.deleteLastEdge :=
  restrictPrefix_ofRotation_deleteLastEdge bridge

example : RotationCertificate.verifyGenusZero points
    (restrictPrefix 0 (RotationCertificate.ofRotation bridge)) = true := by
  apply verifyGenusZero_restrictPrefix_deleteLastEdge bridge (by decide)
  have h := (RotationCertificate.verifyEuler_eq_true_iff
    (RotationCertificate.verifyRotation_ofRotation bridge (by decide))).mp (by decide +kernel)
  exact RotationCertificate.decode_ofRotation bridge (by decide) ▸ h

-- An arbitrary permutation may fix either removed point. The generic result still
-- identifies the first retained successor and does not drop singleton cycles.
example : Equiv.removeNone (Equiv.removeNone
    (1 : Equiv.Perm (Option (Option Unit)))) () = () := by decide +kernel

-- The raw table need not be valid for a short-return equation. A huge binary successor
-- index is followed with fallback lookup; the clock remains the supplied four entries.
example : (restrictPrefix 2 ⟨[2 ^ 250, 1, 0, 0]⟩).successor = [0, 1] := by decide +kernel

-- The actual binary atom/probe table has one marker per free variable. Removing the last
-- marker first retains exactly the same final body table. One variable's return loses a
-- marker, the other's marker is retained in the intermediate prefix, and odd ends return
-- immediately. These are all three branches of the short-return composition proof.
example : restrictPrefix 4 (restrictPrefix 6 ⟨[6, 3, 4, 1, 2, 7, 0, 5]⟩) =
    restrictPrefix 4 ⟨[6, 3, 4, 1, 2, 7, 0, 5]⟩ := by
  apply restrictPrefix_restrictPrefix_of_short_returns _ _ _ (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel

example : (restrictPrefix 4 (restrictPrefix 6 ⟨[6, 3, 4, 1, 2, 7, 0, 5]⟩)).successor =
    [0, 3, 2, 1] := by decide +kernel

-- The composition identity also has honest fallback behavior on raw malformed tables.
example : restrictPrefix 2 (restrictPrefix 4 ⟨[2 ^ 250, 1, 0, 0]⟩) =
    restrictPrefix 2 ⟨[2 ^ 250, 1, 0, 0]⟩ := by
  apply restrictPrefix_restrictPrefix_of_short_returns _ _ _ (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel

end CslibFrontierTests.PlanarBoundaryRestriction

/-! Original-language interpretation tests. The main language has just one ternary symbol:
one-in-three. Neither pins nor disequality are symbols of this language. -/

namespace CslibFrontierTests.PlanarConstructionGadget

open Cslib Cslib.BitString Cslib.Logic Cslib.Logic.PL Cslib.Logic.PL.CSP
open Cslib.Logic.PL.CSP.RelationMinor Cslib.Logic.PL.CSP.NonSelfDual

private abbrev arity : Unit → ℕ := fun _ => 3

private instance (a : Fin 3 → Bool) : Decidable (a ∈ oneHotRelation (Fin 3)) :=
  inferInstanceAs (Decidable (∃ i : Fin 3, (fun j => decide (j = i)) = a))

private def sem (_ : Unit) : List Bool → Bool
  | [a, b, c] => decide (![a, b, c] ∈ oneHotRelation (Fin 3))
  | _ => false

private abbrev relation : Set (Fin 3 → Bool) := booleanRelation arity sem ()

private instance : DecidablePred (· ∈ relation) := fun a =>
  inferInstanceAs (Decidable (sem () (List.ofFn a) = true))

private theorem not_schaefer : ¬HasSchaeferPolymorphism arity sem := by
  intro h
  rcases h with h | h | h | h | h | h
  · have hh := h () (fun _ => ![true, false, false]) (by decide)
    exact Bool.false_ne_true hh
  · have hh := h () (fun _ => ![true, false, false]) (by decide)
    exact Bool.false_ne_true hh
  · have hh := h () ![![true, false, false], ![false, true, false]] (by decide)
    exact Bool.false_ne_true hh
  · have hh := h () ![![true, false, false], ![false, true, false]] (by decide)
    exact Bool.false_ne_true hh
  · have hh := h ()
      ![![true, false, false], ![false, true, false], ![false, false, true]] (by decide)
    exact Bool.false_ne_true hh
  · have hh := h ()
      ![![true, false, false], ![false, true, false], ![false, false, true]] (by decide)
    exact Bool.false_ne_true hh

private theorem not_complement : ¬HasPolymorphism arity sem
    (fun a : Fin 1 → Bool => !(a 0)) := by
  intro h
  have hh := h () (fun _ => ![true, false, false]) (by decide)
  exact Bool.false_ne_true hh

-- These are concrete recipes, independent of the noncomputable witness selection.
private def falsePin : PPGadget arity sem (pin false) :=
  (((PPGadget.atom ()).equalDrop).project 1).retarget (by
    unfold pin project adjacent booleanRelation CSP.relation
    decide)

private def truePin : PPGadget arity sem (pin true) :=
  (((PPGadget.atom ()).equalDrop).project 0).retarget (by
    unfold pin project adjacent booleanRelation CSP.relation
    decide)

private def unequal : PPGadget arity sem disequality :=
  ((PPGadget.atom ()).cofactor 2 false falsePin).retarget (by
    unfold disequality cofactor booleanRelation CSP.relation
    decide)

-- Exact atom order and adjacent identification, followed by the selected hidden port.
example : (PPGadget.atom (arity := arity) (sem := sem) ()).body =
    [⟨(), [.inl 0, .inl 1, .inl 2]⟩] := rfl

example : falsePin.body =
    ([⟨(), [.inl 0, .inl 0, .inr 0]⟩] : CSP Unit (Fin 1 ⊕ Fin 1)) := rfl

example : truePin.body =
    ([⟨(), [.inr 0, .inr 0, .inl 0]⟩] : CSP Unit (Fin 1 ⊕ Fin 1)) := rfl

example : unequal.body =
    ([⟨(), [.inl 0, .inl 1, .inr 0]⟩, ⟨(), [.inr 0, .inr 0, .inr 1]⟩] :
      CSP Unit (Fin 2 ⊕ Fin 2)) := rfl

-- Two occurrences require DIFFERENT witnesses: falsePin's hidden bit is true, whereas
-- truePin's hidden bit is false. A shared auxiliary would make this conjunction inconsistent.
private def oppositePins : PPGadget arity sem
    ({a : Fin 2 → Bool | a 0 = false} ∩ {a | a 1 = true}) :=
  (falsePin.relabelFree (fun _ => 0)).conj (truePin.relabelFree (fun _ => 1))

example : oppositePins.numAux = 2 := rfl

example : oppositePins.body =
    ([⟨(), [.inl 0, .inl 0, .inr 0]⟩, ⟨(), [.inr 1, .inr 1, .inl 1]⟩] :
      CSP Unit (Fin 2 ⊕ Fin 2)) := rfl

example : oppositePins.body.eval sem
    (Sum.elim ![false, true] ![true, false]) = true := by decide

example : ∀ b : Bool, oppositePins.body.eval sem
    (Sum.elim ![false, true] (fun _ => b)) = false := by decide

-- Projection keeps survivor order, including a deleted middle coordinate.
example : ((PPGadget.atom (arity := arity) (sem := sem) ()).project 1).body =
    ([⟨(), [.inl 0, .inr 0, .inl 1]⟩] : CSP Unit (Fin 2 ⊕ Fin 1)) := rfl

example : ((PPGadget.atom (arity := arity) (sem := sem) ()).relabelFree
    (fun i : Fin 3 => i + 1)).body = [⟨(), [.inl 1, .inl 2, .inl 0]⟩] := by decide

example : ((PPGadget.atom (arity := arity) (sem := sem) ()).flip 1 unequal).body =
    ([⟨(), [.inl 0, .inr 0, .inl 2]⟩,
      ⟨(), [.inl 1, .inr 0, .inr 1]⟩, ⟨(), [.inr 1, .inr 1, .inr 2]⟩] :
      CSP Unit (Fin 3 ⊕ Fin 3)) := rfl

example : ((PPGadget.atom (arity := arity) (sem := sem) ()).differentDrop unequal).body =
    ([⟨(), [.inr 0, .inl 0, .inl 1]⟩,
      ⟨(), [.inr 0, .inl 0, .inr 1]⟩, ⟨(), [.inr 1, .inr 1, .inr 2]⟩] :
      CSP Unit (Fin 2 ⊕ Fin 3)) := rfl

-- Exercise recursive interpretation, including binary intersection and enabling trees.
private def atomTree : Construction arity sem relation := .atom ()

example : (Construction.project atomTree 1).gadget.body =
    ([⟨(), [.inl 0, .inr 0, .inl 1]⟩] : CSP Unit (Fin 2 ⊕ Fin 1)) := rfl

example : (Construction.rotate atomTree).gadget.body =
    [⟨(), [.inl 1, .inl 2, .inl 0]⟩] := by decide

example : (Construction.binaryMeet (.project atomTree 0) (.project atomTree 2)).gadget.body =
    ([⟨(), [.inr 0, .inl 0, .inl 1]⟩, ⟨(), [.inl 0, .inl 1, .inr 1]⟩] :
      CSP Unit (Fin 2 ⊕ Fin 2)) := rfl

-- The endpoint theorem's hypotheses are realized by this SINGLE original symbol.
private noncomputable def derived : PPGadget arity sem (oneHotRelation (Fin 3)) :=
  Classical.choice (exists_oneHotGadget not_schaefer not_complement)

example : ∃ b, derived.body.eval sem (Sum.elim ![false, true, false] b) = true :=
  (derived.correct _).mp ⟨1, by decide⟩

example : ¬∃ b, derived.body.eval sem (Sum.elim ![false, false, false] b) = true := by
  rw [← derived.correct]
  decide

example : ¬∃ b, derived.body.eval sem (Sum.elim ![true, false, true] b) = true := by
  rw [← derived.correct]
  decide

private noncomputable def derivedUnequal : PPGadget arity sem disequality :=
  Classical.choice (exists_disequalityGadget not_schaefer)

example : ∃ b, derivedUnequal.body.eval sem (Sum.elim ![true, false] b) = true :=
  (derivedUnequal.correct _).mp (by decide)

example : ¬∃ b, derivedUnequal.body.eval sem (Sum.elim ![true, true] b) = true := by
  rw [← derivedUnequal.correct]
  decide

-- A concrete expanded triangle also tests macro order and fresh copies of a nonempty body.
private def nandGadget : PPGadget arity sem nand :=
  ((PPGadget.atom ()).project 2).retarget (by
    unfold nand project booleanRelation CSP.relation
    decide)

private def expanded : PPGadget arity sem (oneHotRelation (Fin 3)) :=
  triangleGadget (PPGadget.atom ()) nandGadget (by decide) (by decide)

example : expanded.numAux = 3 := rfl

example : expanded.body =
    ([⟨(), [.inl 0, .inl 1, .inl 2]⟩,
      ⟨(), [.inl 0, .inl 1, .inr 0]⟩,
      ⟨(), [.inl 1, .inl 2, .inr 1]⟩,
      ⟨(), [.inl 2, .inl 0, .inr 2]⟩] : CSP Unit (Fin 3 ⊕ Fin 3)) := rfl

example : expanded.body.eval sem (Sum.elim ![false, true, false] ![false, false, true]) =
    true := by decide

-- The repeated NAND template needs false on the first two auxiliary blocks and true on
-- the last: identifying the three copies' auxiliaries would reject this one-hot tuple.
example : ∀ b : Bool, expanded.body.eval sem
    (Sum.elim ![false, true, false] (fun _ => b)) = false := by decide

example : ∀ b, expanded.body.eval sem (Sum.elim ![true, false, true] b) = false := by decide

-- Nullary atoms and malformed-width guards are independent of the one-in-three language.
private abbrev nullaryArity : Bool → ℕ := fun _ => 0

private def nullarySem (r : Bool) : List Bool → Bool
  | [] => r
  | _ => false

example : (PPGadget.atom (arity := nullaryArity) (sem := nullarySem) true).body =
    [⟨true, []⟩] := rfl

example : ∃ b, (PPGadget.atom (arity := nullaryArity) (sem := nullarySem) true).body.eval
    nullarySem (Sum.elim Fin.elim0 b) = true := by decide

example : ¬∃ b, (PPGadget.atom (arity := nullaryArity) (sem := nullarySem) false).body.eval
    nullarySem (Sum.elim Fin.elim0 b) = true := by decide

example : validArity arity ([⟨(), [0, 1]⟩] : CSP Unit ℕ) = false := rfl
example : validArity nullaryArity ([⟨true, [0]⟩] : CSP Bool ℕ) = false := rfl

end CslibFrontierTests.PlanarConstructionGadget
