/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine, OpenAI
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PolyTime.CSP.Gadget
import CslibFrontier.Computability.PolyTime.CSP.Gadget.CertifiedRotation
import CslibFrontier.Computability.PolyTime.CSP.Gadget.ConstructionCompiler
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.AtomBoundary
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Expansion
import CslibFrontier.Logics.Propositional.CSP.Planar.Substitution.BoundaryBlocks
import CslibFrontier.Logics.Propositional.CSP.Planar.Substitution.Genus
import CslibFrontier.Logics.Propositional.CSP.PrimitivePositive.Composition
import CslibFrontier.Logics.Propositional.CSP.PrimitivePositive.Replacement

/-!
# CSP gadget replacement, expansion, substitution, and compiler tests

Consolidated behavioral and boundary tests for CSP primitive-positive gadgets, planar
expansion, substitution, and certified rotation compilation.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Merged.CSPGadget

open Cslib.Logic Cslib.Logic.PL Cslib.Logic.PL.CSP Turing.MultiTapeTM

namespace CSPGadgetTests

private abbrev targetArity : Bool → ℕ := fun r => if r then 0 else 2

private def targetSem (r : Bool) (v : List Bool) : Bool :=
  if r then false else match v with
  | [a, b] => a != b
  | _ => false

private abbrev sourceArity : Unit → ℕ := fun _ => 2

private def sourceSem (_ : Unit) : List Bool → Bool
  | [a, b] => a == b
  | _ => false

private def equalityGadget (_ : Unit) :
    PPGadget targetArity targetSem (booleanRelation sourceArity sourceSem ()) where
  numAux := 1
  body := [⟨false, [Sum.inl 0, Sum.inr 0]⟩, ⟨false, [Sum.inr 0, Sum.inl 1]⟩]
  wellFormed := by simp [WellFormed, targetArity]
  correct := by
    intro a
    constructor
    · intro ha
      refine ⟨fun _ => !a 0, ?_⟩
      have heq : a 0 = a 1 := by simpa [booleanRelation, sourceArity, sourceSem] using ha
      cases h : a 0 <;> simp [eval, Constraint.eval, targetSem, ← heq, h]
    · rintro ⟨b, hb⟩
      cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases hb0 : b 0 <;>
        simp_all [eval, Constraint.eval, targetSem, booleanRelation, sourceArity, sourceSem]

private abbrev templates := fun r => (equalityGadget r).template

example : replaceGadgets 1 templates [⟨(), [7, 7]⟩, ⟨(), [7, 2^100]⟩] =
    [⟨false, [14, 1]⟩, ⟨false, [1, 14]⟩,
      ⟨false, [14, 3]⟩, ⟨false, [3, 2 * 2^100]⟩] := by decide

example : (replaceGadgets 1 templates [⟨(), [7, 7]⟩]).Satisfiable targetSem ↔
    Satisfiable sourceSem ([⟨(), [7, 7]⟩] : CSP Unit ℕ) :=
  satisfiable_replaceGadgets_iff equalityGadget 1 (by intro r; rfl)
    _ (by simp [WellFormed, sourceArity])

private def reject : CSP Bool ℕ := [⟨true, []⟩]

private theorem reject_unsatisfiable : ¬ reject.Satisfiable targetSem := by
  simp [Satisfiable, reject, eval, Constraint.eval, targetSem]

example : replaceGadgetsGuarded sourceArity 1 templates reject [⟨(), [7]⟩] = reject := by
  decide

example : ¬ (replaceGadgetsGuarded sourceArity 1 templates reject
    [⟨(), [7]⟩]).Satisfiable targetSem := by
  rw [satisfiable_replaceGadgetsGuarded_iff equalityGadget 1 (by intro r; rfl)
    reject reject_unsatisfiable]
  simp [WellFormed, sourceArity]

example (encUnit : Unit ↪ List Bool) :
    ComputableInPolyTime (replaceGadgetsGuarded sourceArity 1 templates reject)
      (Cslib.Complexity.encCSP encUnit encNat) (Cslib.Complexity.encCSP encBool encNat) :=
  Cslib.Complexity.CSP.computableInPolyTime_replaceGadgetsGuarded _ _ _ _ _ _

-- A malformed reject target works without any hypothesis about its Boolean semantics.
example (F : CSP Unit ℕ) :
    (WellFormed targetArity (replaceGadgetsGuarded sourceArity 1 templates
        (malformedReject targetArity false) F) ∧
      (replaceGadgetsGuarded sourceArity 1 templates
        (malformedReject targetArity false) F).Satisfiable targetSem) ↔
      WellFormed sourceArity F ∧ F.Satisfiable sourceSem :=
  wellFormed_satisfiable_replaceGadgetsGuarded_iff equalityGadget 1 (by intro r; rfl)
    _ (fun h => not_wellFormed_malformedReject _ _ h.1) F

private def unequalSem (_ : Unit) : List Bool → Bool := targetSem false

private def unequalGadget (_ : Unit) :
    PPGadget targetArity targetSem (booleanRelation sourceArity unequalSem ()) where
  numAux := 0
  body := [⟨false, [Sum.inl 0, Sum.inl 1]⟩]
  wellFormed := by simp [WellFormed, targetArity]
  correct := by
    intro a
    simp [booleanRelation, unequalSem, eval, Constraint.eval]

-- A well-formed unsatisfiable instance stays unsatisfiable, including the B = 0 case.
example : ¬ (replaceGadgets 0 (fun r => (unequalGadget r).template)
    [⟨(), [7, 7]⟩]).Satisfiable targetSem := by
  rw [satisfiable_replaceGadgets_iff unequalGadget 0 (by intro r; rfl)
    _ (by simp [WellFormed, sourceArity])]
  simp [Satisfiable, eval, Constraint.eval, unequalSem, targetSem]

-- Empty conjunctions require no allocation and remain satisfiable.
example : (replaceGadgets 0 (fun r => (unequalGadget r).template) []).Satisfiable targetSem :=
  ⟨fun _ => false, rfl⟩

/-- A nontrivial separating relation meets the actual canonical construction's premises. -/
example : Nonempty (PPGadget targetArity targetSem
    (booleanRelation targetArity targetSem false)) := by
  apply exists_ppGadget_of_polymorphisms
  · exact ⟨![false, true], by simp [booleanRelation, targetSem]⟩
  · intro i j hij
    refine ⟨![false, true], by simp [booleanRelation, targetSem], ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all
  · intro k hk f hf
    exact hf false

/-- The canonical construction also covers the nonempty nullary target. -/
example : Nonempty (PPGadget targetArity targetSem (Set.univ : Set (Fin 0 → Bool))) := by
  apply exists_ppGadget_of_polymorphisms
  · exact Set.univ_nonempty
  · intro i; exact Fin.elim0 i
  · intro k hk f hf a ha
    exact Set.mem_univ _

end CSPGadgetTests

end CslibFrontierTests.Merged.CSPGadget

namespace CslibFrontierTests.Merged.CSPGadgetExpansion

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity.CSP.OrderedBoundary

namespace CSPGadgetExpansionTest

inductive Symbol where
  | bit
  | closed
  deriving DecidableEq

abbrev arity : Symbol → ℕ
  | .bit => 1
  | .closed => 0

def sem : Symbol → List Bool → Bool
  | .bit, [b] => b
  | .closed, [] => true
  | _, _ => false

-- Each bit replacement includes a genuinely used private auxiliary, a closed component,
-- and an isolated nullary constraint. No free port is identified with the private port.
def bitReplacement : PPGadget arity sem (booleanRelation arity sem .bit) where
  numAux := 1
  body := [⟨.bit, [.inl 0]⟩, ⟨.bit, [.inr 0]⟩, ⟨.closed, []⟩]
  wellFormed := by decide +kernel
  correct a := by
    simp only [mem_relation_iff]
    revert a
    decide +kernel

def bitWitness : GadgetWitness bitReplacement where
  certificate := ⟨[4, 1, 2, 3, 0, 5]⟩
  accepted := by decide +kernel

def replacements : ∀ r, PPGadget arity sem (booleanRelation arity sem r)
  | .bit => bitReplacement
  | .closed => PPGadget.atom (arity := arity) (sem := sem) .closed

def replacementWitnesses : ∀ r, GadgetWitness (replacements r)
  | .bit => bitWitness
  | .closed => Witness.atom arity sem .closed

-- Two separate occurrences have the same source symbol, scope and free label.
def repeated : PPGadget arity sem (booleanRelation arity sem .bit) where
  numAux := 0
  body := [⟨.bit, [.inl 0]⟩, ⟨.bit, [.inl 0]⟩]
  wellFormed := by decide +kernel
  correct a := by
    simp only [mem_relation_iff]
    revert a
    decide +kernel

def repeatedWitness : GadgetWitness repeated where
  certificate := ⟨[2, 1, 4, 3, 0, 5]⟩
  accepted := by decide +kernel

def expanded := repeated.expand replacements

example : expanded.numAux = 2 := rfl

-- Actual per-occurrence auxiliary indices differ, while both source scopes still share x.
example : expanded.body =
    ([⟨.bit, [.inl 0]⟩, ⟨.bit, [.inr 0]⟩, ⟨.closed, []⟩,
     ⟨.bit, [.inl 0]⟩, ⟨.bit, [.inr 1]⟩, ⟨.closed, []⟩] : CSP Symbol (Fin 1 ⊕ Fin 2)) := rfl

def expandedWitness : GadgetWitness expanded :=
  repeatedWitness.expand replacements replacementWitnesses 1 (by intro r; cases r <;> decide)

-- An explicit target table executes both full checkers on the literal expanded body.
example : verify expanded.body (List.ofFn Sum.inl)
    ⟨[4, 1, 2, 3, 8, 5, 6, 7, 0, 9]⟩ = true := by decide +kernel

-- The generic bridge itself computes that exact table from the checked input tables.
example : expandedWitness.certificate.successor =
    [4, 1, 2, 3, 8, 5, 6, 7, 0, 9] := by decide +kernel

example : verify expanded.body (List.ofFn Sum.inl) expandedWitness.certificate = true := by
  decide +kernel

-- SAT and UNSAT rows execute the literal expanded body, including the closed components.
example : ∃ b : Fin expanded.numAux → Bool,
    expanded.body.eval sem (Sum.elim (fun _ => true) b) = true := by decide +kernel

example : ¬∃ b : Fin expanded.numAux → Bool,
    expanded.body.eval sem (Sum.elim (fun _ => false) b) = true := by decide +kernel

-- A nullary macro remains a real nullary constraint after expansion; no fake port is added.
def nullaryExpanded := (PPGadget.atom (arity := arity) (sem := sem) .closed).expand replacements

example : nullaryExpanded.numAux = 0 ∧ nullaryExpanded.body = [⟨.closed, []⟩] := by
  decide +kernel

example : Nonempty (GadgetWitness nullaryExpanded) :=
  ⟨(Witness.atom arity sem .closed).expand replacements replacementWitnesses 1
    (by intro r; cases r <;> decide)⟩

-- The old hidden variable stays in block 0; replacement copies use blocks 1 and 2.
def hidden : PPGadget arity sem (booleanRelation arity sem .bit) where
  numAux := 1
  body := [⟨.bit, [.inl 0]⟩, ⟨.bit, [.inr 0]⟩]
  wellFormed := by decide +kernel
  correct a := by
    simp only [mem_relation_iff]
    revert a
    decide +kernel

def hiddenWitness : GadgetWitness hidden where
  certificate := ⟨[4, 1, 2, 3, 0, 5]⟩
  accepted := by decide +kernel

def hiddenExpanded := hidden.expand replacements

example : hiddenExpanded.numAux = 3 ∧ hiddenExpanded.body =
    ([⟨.bit, [.inl 0]⟩, ⟨.bit, [.inr 1]⟩, ⟨.closed, []⟩,
     ⟨.bit, [.inr 0]⟩, ⟨.bit, [.inr 2]⟩, ⟨.closed, []⟩] : CSP Symbol (Fin 1 ⊕ Fin 3)) := ⟨rfl, rfl⟩

example : verify hiddenExpanded.body (List.ofFn Sum.inl)
    ⟨[8, 1, 2, 3, 4, 5, 6, 7, 0, 9]⟩ = true := by decide +kernel

example : Nonempty (GadgetWitness hiddenExpanded) :=
  ⟨hiddenWitness.expand replacements replacementWitnesses 1
    (by intro r; cases r <;> decide)⟩

-- Both free ports are unused. The nonempty probe is still checked and kept in index order.
def empty : PPGadget arity sem (Set.univ : Set (Fin 2 → Bool)) where
  numAux := 0
  body := []
  wellFormed := by decide +kernel
  correct a := by revert a; decide +kernel

def emptyWitness : GadgetWitness empty where
  certificate := ⟨[0, 3, 2, 1]⟩
  accepted := by decide +kernel

example : (empty.expand replacements).body = [] ∧
    (empty.expand replacements).numAux = 0 := by decide +kernel

example : Nonempty (GadgetWitness (empty.expand replacements)) :=
  ⟨emptyWitness.expand replacements replacementWitnesses 1
    (by intro r; cases r <;> decide)⟩

-- An empty boundary with a genuine closed existential component exercises n = 0 hiding.
def closed : PPGadget arity sem (Set.univ : Set (Fin 0 → Bool)) where
  numAux := 1
  body := [⟨.bit, [.inr 0]⟩]
  wellFormed := by decide +kernel
  correct a := by revert a; decide +kernel

def closedWitness : GadgetWitness closed where
  certificate := ⟨[0, 1]⟩
  accepted := by decide +kernel

def closedExpanded := closed.expand replacements

example : closedExpanded.numAux = 2 ∧ closedExpanded.body =
    ([⟨.bit, [.inr 0]⟩, ⟨.bit, [.inr 1]⟩, ⟨.closed, []⟩] : CSP Symbol (Fin 0 ⊕ Fin 2)) := ⟨rfl, rfl⟩

example : verify closedExpanded.body (List.ofFn Sum.inl) ⟨[0, 1, 2, 3]⟩ = true := by
  decide +kernel

example : Nonempty (GadgetWitness closedExpanded) :=
  ⟨closedWitness.expand replacements replacementWitnesses 1
    (by intro r; cases r <;> decide)⟩

end CSPGadgetExpansionTest

end CslibFrontierTests.Merged.CSPGadgetExpansion

namespace CslibFrontierTests.Merged.CSPGadgetExpansionPointwise

open Cslib.Logic.PL Cslib.Logic.PL.CSP

namespace CSPGadgetExpansionPointwiseTest

def arity (r : Bool) : ℕ := if r then 1 else 0

def sem : Bool → List Bool → Bool
  | true, [b] => b
  | _, _ => false

def unary := PPGadget.atom (arity := arity) (sem := sem) true

def assignment (v : ℕ) : Bool := decide (v = 18)

-- An ordinary import exposes the original pointwise equation. This caller fixes the
-- boundary assignment, instead of weakening the result to existential satisfiability.
example : (instantiate 5 2 [9] unary.template).eval sem assignment = true := by
  rw [eval_instantiate]
  decide +kernel

-- The equation also retains the original total out-of-range source lookup fallback.
example : (instantiate 5 2 [] unary.template).eval sem assignment = false := by
  rw [eval_instantiate]
  decide +kernel

-- The nullary original relation is false, although its scope and template are well formed.
example : (instantiate 0 0 []
    (PPGadget.atom (arity := arity) (sem := sem) false).template).eval sem assignment = false := by
  rw [eval_instantiate]
  decide +kernel

end CSPGadgetExpansionPointwiseTest

end CslibFrontierTests.Merged.CSPGadgetExpansionPointwise

namespace CslibFrontierTests.Merged.CSPGadgetSubstitution

namespace CslibFrontierTests.CSPGadgetSubstitution

private theorem rotCert_eq {a b : Cslib.Complexity.Graph.RotationCertificate}
    (h : a.successor = b.successor) : a = b := by
  cases a; cases b; congr

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open Cslib.Complexity.CSP Cslib.Complexity.CSP.OrderedBoundary
open Cslib.Complexity.CSP.GadgetRotation Turing.MultiTapeTM

private def atom (n : ℕ) := PPGadget.atom (arity := fun (_ : Unit) => n)
  (sem := fun (_ : Unit) (_ : List Bool) => true) ()

private def atomWitness (n : ℕ) : GadgetWitness (atom n) :=
  Witness.atom (fun (_ : Unit) => n) (fun (_ : Unit) (_ : List Bool) => true) ()

private def runAtom (n : ℕ) := compile (fun (_ : Unit) => n) 0
  (fun _ => (atom n).template)
  (fun _ => freeBoundaryBlocks (atom n) (atomWitness n))
  (fun _ => auxiliaryBoundaryBlocks (atom n) (atomWitness n))

-- Parallel incidences use separate source blocks, even at the same source variable.
example : runAtom 2 ([⟨(), [7, 7]⟩], ⟨[2, 3, 0, 1]⟩) =
    ([⟨(), [14, 14]⟩], ⟨[2, 3, 0, 1]⟩) :=
  Prod.ext (by decide +kernel) (rotCert_eq (by decide +kernel))

example : verifyRotationCertificate
    (runAtom 2 ([⟨(), [7, 7]⟩], ⟨[2, 3, 0, 1]⟩)).1
    (runAtom 2 ([⟨(), [7, 7]⟩], ⟨[2, 3, 0, 1]⟩)).2 = true := by decide +kernel

-- Duplicate records keep both constraint positions and their four-edge white cycle.
example : verifyRotationCertificate
    (runAtom 2 ([⟨(), [7, 7]⟩, ⟨(), [7, 7]⟩], ⟨[6, 3, 0, 1, 2, 7, 4, 5]⟩)).1
    (runAtom 2 ([⟨(), [7, 7]⟩, ⟨(), [7, 7]⟩], ⟨[6, 3, 0, 1, 2, 7, 4, 5]⟩)).2 = true := by
  decide +kernel

-- Degree five and a nontrivial supplied clockwise white rotation.
example : verifyRotationCertificate
    (runAtom 5 ([⟨(), [7, 7, 7, 7, 7]⟩], ⟨[8, 3, 0, 5, 2, 7, 4, 9, 6, 1]⟩)).1
    (runAtom 5 ([⟨(), [7, 7, 7, 7, 7]⟩], ⟨[8, 3, 0, 5, 2, 7, 4, 9, 6, 1]⟩)).2 = true := by
  decide +kernel

-- Sparse binary names never become a clock, including the full target checker.
example : verifyRotationCertificate
    (runAtom 2 ([⟨(), [2 ^ 250, 2 ^ 250]⟩], ⟨[2, 3, 0, 1]⟩)).1
    (runAtom 2 ([⟨(), [2 ^ 250, 2 ^ 250]⟩], ⟨[2, 3, 0, 1]⟩)).2 = true := by decide +kernel

example : runAtom 2 ([⟨(), [7, 7]⟩], ⟨[2 ^ 250, 3, 0, 1]⟩) =
    ([], ⟨[0]⟩) :=
  Prod.ext (by decide +kernel) (rotCert_eq (by decide +kernel))

example : verifyRotationCertificate
    (runAtom 2 ([⟨(), [7]⟩], ⟨[0, 1]⟩)).1
    (runAtom 2 ([⟨(), [7]⟩], ⟨[0, 1]⟩)).2 = false := by decide +kernel

-- The empty relation alphabet still admits total rejection of a malformed certificate.
example : compile (Empty.elim : Empty → ℕ) 0
    (Empty.elim : Empty → CSP Empty (Bool × ℕ))
    (Empty.elim : Empty → List (List ℕ)) (Empty.elim : Empty → List (List ℕ))
    ([], ⟨[2 ^ 250]⟩) = ([], ⟨[0]⟩) :=
  Prod.ext (by decide +kernel) (rotCert_eq (by decide +kernel))

example : verifyRotationCertificate ([] : CSP Empty ℕ) ⟨[0]⟩ = false := by decide

example : compile (Empty.elim : Empty → ℕ) 0
    (Empty.elim : Empty → CSP Empty (Bool × ℕ))
    (Empty.elim : Empty → List (List ℕ)) (Empty.elim : Empty → List (List ℕ))
    ([], ⟨[]⟩) = ([], ⟨[]⟩) :=
  Prod.ext (by decide +kernel) (rotCert_eq (by decide +kernel))

example : verifyRotationCertificate ([] : CSP Empty ℕ) ⟨[]⟩ = true := by decide

-- Nullary truth is a semantic condition, independent of accepted point components.
example : verifyRotationCertificate ([⟨(), []⟩] : CSP Unit ℕ) ⟨[]⟩ = true := by decide

example : CSP.Satisfiable (fun (_ : Unit) (_ : List Bool) => true)
    ([⟨(), []⟩] : CSP Unit ℕ) :=
  ⟨fun _ => false, by decide⟩

example : ¬ CSP.Satisfiable (fun (_ : Unit) (_ : List Bool) => false)
    ([⟨(), []⟩] : CSP Unit ℕ) := by
  rintro ⟨σ, hσ⟩
  simp [CSP.eval, Constraint.eval] at hσ

-- A reflected ternary constraint still fails the full ordered target checker.
example : Graph.RotationCertificate.verifyGenusZero
    (incidenceGraph ([⟨(), [0, 1, 2]⟩] : CSP Unit ℕ)) ⟨[0, 5, 2, 1, 4, 3]⟩ = true := by
  decide +kernel

example : verifyRotationCertificate ([⟨(), [0, 1, 2]⟩] : CSP Unit ℕ)
    ⟨[0, 5, 2, 1, 4, 3]⟩ = false := by decide +kernel

private def unusedPorts (b : Bool) : PPGadget (fun (_ : Unit) => 0)
    (fun _ _ => b) {_a : Fin 3 → Bool | b = true} where
  numAux := 2
  body := [⟨(), []⟩]
  wellFormed := by simp [WellFormed]
  correct _ := by
    simp only [Set.mem_ofPred_eq, CSP.eval, Constraint.eval, List.all_cons, List.all_nil,
      Bool.and_true]
    exact ⟨fun hb => ⟨fun _ => false, hb⟩, fun ⟨_, hb⟩ => hb⟩

private def unusedPortsWitness (b : Bool) : GadgetWitness (unusedPorts b) where
  certificate := ⟨[0, 3, 2, 5, 4, 1]⟩
  accepted := by
    change verify ([⟨(), []⟩] : CSP Unit (Fin 3 ⊕ Fin 2)) (List.ofFn Sum.inl)
      ⟨[0, 3, 2, 5, 4, 1]⟩ = true
    decide +kernel

example : freeBoundaryBlocks (unusedPorts false) (unusedPortsWitness false) = [[], [], []] := by
  decide +kernel

example : auxiliaryBoundaryBlocks (unusedPorts false) (unusedPortsWitness false) = [[], []] := by
  decide +kernel

private def runUnused (b : Bool) := compile (fun (_ : Unit) => 3) 2
  (fun _ => (unusedPorts b).template)
  (fun _ => freeBoundaryBlocks (unusedPorts b) (unusedPortsWitness b))
  (fun _ => auxiliaryBoundaryBlocks (unusedPorts b) (unusedPortsWitness b))
  ([⟨(), [7, 7, 7]⟩], ⟨[4, 3, 0, 5, 2, 1]⟩)

-- All free and auxiliary ports vanish, but the actual closed nullary body remains.
example : runUnused false = ([⟨(), []⟩], ⟨[]⟩) :=
  Prod.ext (by decide +kernel) (rotCert_eq (by decide +kernel))

example : verifyRotationCertificate (runUnused false).1 (runUnused false).2 = true := by
  decide +kernel

example : ¬ CSP.Satisfiable (fun (_ : Unit) (_ : List Bool) => false) (runUnused false).1 := by
  rintro ⟨σ, hσ⟩
  change false = true at hσ
  contradiction

example : verifyRotationCertificate (runUnused true).1 (runUnused true).2 = true := by
  decide +kernel

example : CSP.Satisfiable (fun (_ : Unit) (_ : List Bool) => true) (runUnused true).1 :=
  ⟨fun _ => false, by decide +kernel⟩

-- A non-atom body has two free unary constraints, a closed auxiliary component and a
-- nullary component. Free port 2 and auxiliary port 1 are unused. Its fixed table is explicit.
private def splitArity (r : Bool) : ℕ := if r then 0 else 1

private def splitPorts (b : Bool) : PPGadget splitArity (fun _ _ => b)
    (booleanRelation (fun (_ : Unit) => 3) (fun _ _ => b) ()) where
  numAux := 2
  body := [⟨false, [.inl 0]⟩, ⟨false, [.inl 1]⟩, ⟨false, [.inr 0]⟩, ⟨true, []⟩]
  wellFormed := by decide
  correct _ := by
    cases b <;> simp [booleanRelation, CSP.eval, Constraint.eval]

private def splitWitness (b : Bool) : GadgetWitness (splitPorts b) where
  certificate := ⟨[10, 1, 8, 3, 4, 5, 6, 9, 2, 11, 0, 7]⟩
  accepted := by
    change verify ([⟨false, [.inl 0]⟩, ⟨false, [.inl 1]⟩, ⟨false, [.inr 0]⟩, ⟨true, []⟩] :
      CSP Bool (Fin 3 ⊕ Fin 2)) (List.ofFn Sum.inl)
        ⟨[10, 1, 8, 3, 4, 5, 6, 9, 2, 11, 0, 7]⟩ = true
    decide +kernel

private def runSplit (b : Bool) := compile (fun (_ : Unit) => 3) 2
  (fun _ => (splitPorts b).template)
  (fun _ => freeBoundaryBlocks (splitPorts b) (splitWitness b))
  (fun _ => auxiliaryBoundaryBlocks (splitPorts b) (splitWitness b))
  ([⟨(), [2 ^ 250, 2 ^ 250, 2 ^ 250]⟩, ⟨(), [2 ^ 250, 2 ^ 250, 2 ^ 250]⟩],
    ⟨[4, 3, 6, 5, 2, 1, 10, 9, 0, 11, 8, 7]⟩)

example : runSplit false =
    ([⟨false, [2 * 2 ^ 250]⟩, ⟨false, [2 * 2 ^ 250]⟩, ⟨false, [1]⟩, ⟨true, []⟩,
      ⟨false, [2 * 2 ^ 250]⟩, ⟨false, [2 * 2 ^ 250]⟩, ⟨false, [5]⟩, ⟨true, []⟩],
      ⟨[2, 1, 6, 3, 4, 5, 8, 7, 0, 9, 10, 11]⟩) :=
  Prod.ext (by decide +kernel) (rotCert_eq (by decide +kernel))

example : verifyRotationCertificate (runSplit false).1 (runSplit false).2 = true := by
  decide +kernel

example : verifyRotationCertificate (runSplit true).1 (runSplit true).2 = true := by
  decide +kernel

example : ¬ (runSplit false).1.Satisfiable (fun (_ : Bool) (_ : List Bool) => false) := by
  rintro ⟨σ, hσ⟩
  change false = true at hσ
  contradiction

example : (runSplit true).1.Satisfiable (fun (_ : Bool) (_ : List Bool) => true) :=
  ⟨fun _ => false, by decide +kernel⟩

end CslibFrontierTests.CSPGadgetSubstitution

end CslibFrontierTests.Merged.CSPGadgetSubstitution

namespace CslibFrontierTests.Merged.CSPGadgetSubstitutionModule

namespace CslibFrontierTests.CSPGadgetSubstitutionModule

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open Cslib.Complexity.CSP Cslib.Complexity.CSP.GadgetRotation
open Cslib.Complexity.CSP.OrderedBoundary Turing.MultiTapeTM

private def arity (_ : Unit) : ℕ := 2
private def sem (_ : Unit) (_ : List Bool) : Bool := true
private def atom := PPGadget.atom (arity := arity) (sem := sem) ()
private def witness : GadgetWitness atom := Witness.atom arity sem ()
private def input : CSP Unit ℕ × Graph.RotationCertificate :=
  ([⟨(), [7, 7]⟩], ⟨[2, 3, 0, 1]⟩)

-- The mathematical endpoint accepts the actual replacement, without target invariants.
example : verifyRotationCertificate
    (replaceGadgets 0 (fun (_ : Unit) => atom.template) input.1)
    (replacementCertificate 0 (fun (_ : Unit) => atom.template)
      (fun _ => freeBoundaryBlocks atom witness)
      (fun _ => auxiliaryBoundaryBlocks atom witness) input.1 input.2) = true :=
  verifyRotationCertificate_replacementCertificate (fun _ => atom) (fun _ => witness)
    0 (fun _ => by rfl) input.1 (by decide) input.2 (by decide +kernel)

private def run := compile arity 0 (fun (_ : Unit) => atom.template)
  (fun _ => freeBoundaryBlocks atom witness) (fun _ => auxiliaryBoundaryBlocks atom witness)

-- Repeated variables retain their two positional incidences and literal successor table.
example : sourceGuard arity input = true := by decide +kernel
example : run input = ([⟨(), [14, 14]⟩], ⟨[2, 3, 0, 1]⟩) := by rfl
example : run (input.1, ⟨[2 ^ 250, 3, 0, 1]⟩) = ([], ⟨[0]⟩) := by rfl
example : sourceGuard arity ([⟨(), [7]⟩], ⟨[0, 1]⟩) = false := by decide +kernel

-- Fixed tree preprocessing need not be executable to use the public all-raw contracts.
private def trees (_ : Unit) : RelationMinor.Construction arity sem
    (booleanRelation arity sem ()) := .atom ()

example : verifyRotationCertificate (compileConstructions trees input).1
    (compileConstructions trees input).2 = true :=
  (verifyRotationCertificate_compileConstructions_iff trees input).mpr (by decide +kernel)

example : (compileConstructions trees input).1.Satisfiable sem :=
  ((wellFormed_certifiedSatisfiable_compileConstructions_iff trees input).mpr
    ⟨by decide, by decide +kernel, ⟨fun _ => false, by decide⟩⟩).2.2

example : compileConstructions trees (input.1, ⟨[0]⟩) = ([], ⟨[0]⟩) :=
  compileConstructions_of_sourceGuard_false trees _ (by decide +kernel)

example (encUnit : Unit ↪ List Bool) : ∃ c d : ℕ,
    (encCSPRotationCertificate encUnit encNat (compileConstructions trees input)).length ≤
      c * ((encCSPRotationCertificate encUnit encNat input).length + 1) ^ d := by
  obtain ⟨c, d, h⟩ := exists_framed_bound_compileConstructions encUnit encUnit trees
  exact ⟨c, d, h input⟩

/-- An ordinary module client can compose the all-raw certificate with body projection,
without imposing a finite target alphabet. -/
theorem computableInPolyTime_projectedCompiler {Src Rel : Type} [Finite Src]
    {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    {srcArity : Src → ℕ} {srcSem : Src → List Bool → Bool}
    (trees : ∀ r, RelationMinor.Construction arity sem (booleanRelation srcArity srcSem r))
    (encSrc : Src ↪ List Bool) (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun p => (compileConstructions trees p).1)
      (encCSPRotationCertificate encSrc encNat) (encCSP encRel encNat) :=
  (ComputableInPolyTime.fst (encCSP encRel encNat) Graph.encRotationCertificate).comp
    (computableInPolyTime_compileConstructions encSrc encRel trees)

end CslibFrontierTests.CSPGadgetSubstitutionModule

end CslibFrontierTests.Merged.CSPGadgetSubstitutionModule

namespace CslibFrontierTests.Merged.CSPConstructionCompiler

namespace CslibFrontierTests.CSPConstructionCompiler

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity.CSP
open Cslib.Complexity.CSP.GadgetRotation Turing.MultiTapeTM

example {Src Rel : Type} [Finite Src] {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    {srcArity : Src → ℕ} {srcSem : Src → List Bool → Bool}
    (trees : ∀ r, RelationMinor.Construction arity sem (booleanRelation srcArity srcSem r))
    (encSrc : Src ↪ List Bool) (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (compileConstructions trees)
      (encCSPRotationCertificate encSrc encNat) (encCSPRotationCertificate encRel encNat) :=
  computableInPolyTime_compileConstructions encSrc encRel trees

example {Src Rel : Type} [Finite Src] {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    {srcArity : Src → ℕ} {srcSem : Src → List Bool → Bool}
    (trees : ∀ r, RelationMinor.Construction arity sem (booleanRelation srcArity srcSem r))
    (p : CSP Src ℕ × Cslib.Complexity.Graph.RotationCertificate) :
    (WellFormed arity (compileConstructions trees p).1 ∧
      verifyRotationCertificate (compileConstructions trees p).1
        (compileConstructions trees p).2 = true ∧
      (compileConstructions trees p).1.Satisfiable sem) ↔
      WellFormed srcArity p.1 ∧ verifyRotationCertificate p.1 p.2 = true ∧
        p.1.Satisfiable srcSem :=
  wellFormed_certifiedSatisfiable_compileConstructions_iff trees p

private def emptyTrees (r : Empty) : RelationMinor.Construction (Empty.elim : Empty → ℕ)
    (fun r _ => Empty.elim r)
    (booleanRelation (Empty.elim : Empty → ℕ) (fun r _ => Empty.elim r) r) :=
  Empty.elim r

private noncomputable def emptyCompiled := compileConstructions emptyTrees

example : emptyCompiled ([], ⟨[2 ^ 250]⟩) = ([], ⟨[0]⟩) :=
  compileConstructions_of_sourceGuard_false emptyTrees _ (by decide +kernel)

example : verifyRotationCertificate (emptyCompiled ([], ⟨[2 ^ 250]⟩)).1
    (emptyCompiled ([], ⟨[2 ^ 250]⟩)).2 = false := by
  rw [show emptyCompiled ([], ⟨[2 ^ 250]⟩) = ([], ⟨[0]⟩) from
    compileConstructions_of_sourceGuard_false emptyTrees _ (by decide +kernel)]
  exact verifyRotationCertificate_empty_invalid

example : verifyRotationCertificate (emptyCompiled ([], ⟨[]⟩)).1
    (emptyCompiled ([], ⟨[]⟩)).2 = true :=
  (verifyRotationCertificate_compileConstructions_iff emptyTrees _).mpr (by decide)

end CslibFrontierTests.CSPConstructionCompiler

end CslibFrontierTests.Merged.CSPConstructionCompiler

namespace CslibFrontierTests.Merged.CSPGadgetRotationModule

open Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.CSP
open Cslib.Complexity.CSP.GadgetRotation Turing.MultiTapeTM

example {Src Rel : Type} [Finite Src] (encSrc : Src ↪ List Bool) (encRel : Rel ↪ List Bool)
    (srcArity : Src → ℕ) (B : ℕ) (templates : Src → CSP Rel (Bool × ℕ))
    (freeBlocks auxiliaryBlocks : Src → List (List ℕ)) :
    ComputableInPolyTime
      (fun p => (compile srcArity B templates freeBlocks auxiliaryBlocks p).2)
      (encCSPRotationCertificate encSrc encNat) Graph.encRotationCertificate :=
  (ComputableInPolyTime.snd (encCSP encRel encNat) Graph.encRotationCertificate).comp
    (computableInPolyTime_compile encSrc encRel srcArity B templates freeBlocks auxiliaryBlocks)

example : compile (fun (_ : Unit) => 2) 0
    (fun _ => ([⟨(), [(false, 0), (false, 1)]⟩] : CSP Unit (Bool × ℕ)))
    (fun _ => [[0], [1]]) (fun _ => [])
    ([⟨(), [7, 7]⟩], ⟨[2 ^ 100, 3, 0, 1]⟩) = ([], ⟨[0]⟩) := by
  rfl

open Lean Elab Command in
run_cmd do
  for name in (← getEnv).header.moduleNames do
    if (`CslibFrontier.Computability.Complexity.FineGrained).isPrefixOf name then
      throwError "runtime compiler imports fine-grained counting module {name}"

end CslibFrontierTests.Merged.CSPGadgetRotationModule
