/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CSP.Planar.Crossover
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.CrossoverExpansion
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.CrossoverOriginal
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Normalization
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.OneHotExpansion
import CslibFrontier.Logics.Propositional.CSP.Planar.OneInThree
import CslibFrontier.Logics.Propositional.CSP.PrimitivePositive.Composition
import CslibFrontier.Logics.Propositional.CSP.PrimitivePositive.Replacement

set_option linter.privateModule false

namespace CslibFrontierTests.PlanarExpandedMacros

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity.CSP.OrderedBoundary
open Cslib.BitString Cslib.Logic.PL.CSP.RelationMinor

-- Execute both original checkers on every explicit source macro table in the kernel.
example : verify Crossover.figureOneABody (List.ofFn Sum.inl)
    Crossover.figureOneABoundaryCertificate = true := by decide +kernel

example : verify Crossover.figureOneBBody (List.ofFn Sum.inl)
    Crossover.figureOneBBoundaryCertificate = true := by decide +kernel

example : verify NonSelfDual.triangleBody (List.ofFn Sum.inl)
    NonSelfDual.triangleBoundaryCertificate = true := by decide +kernel



-- Keeping the original table while reflecting the boundary fails the literal order check.
example : verify Crossover.figureOneABody
    ([Sum.inl 0, Sum.inl 3, Sum.inl 2, Sum.inl 1] : List (Fin 4 ⊕ Fin 3))
    Crossover.figureOneABoundaryCertificate = false := by decide +kernel

example : verify Crossover.figureOneBBody
    ([Sum.inl 0, Sum.inl 3, Sum.inl 2, Sum.inl 1] : List (Fin 4 ⊕ Fin 1))
    Crossover.figureOneBBoundaryCertificate = false := by decide +kernel

-- Full source semantic tables, including the optional standardized pairs and all free rows.
example : ∀ p q r : Bool, ∀ x : Fin 4 → Bool,
    x ∈ Crossover.figureOneARelation (Cslib.BitString.standardizedRelation p q r) ↔
      x ∈ (if p || q then Cslib.BitString.nearCross else Cslib.BitString.cross) := by
  intro p q r
  cases p <;> cases q <;> cases r <;>
    simp only [Bool.or, Bool.false_eq_true, reduceIte] <;> decide +kernel

example : ∀ x : Fin 4 → Bool,
    x ∈ Cslib.BitString.cross ↔ ∃ b,
      Crossover.figureOneBBody.eval Crossover.nearSem (Sum.elim x b) = true := by
  decide +kernel

namespace PlanarExpandedCrossoverTest

abbrev arity := Crossover.arity
abbrev sem := Crossover.sem nearCross

instance (r : Crossover.Symbol) : DecidablePred (· ∈ booleanRelation arity sem r) :=
  fun a => inferInstanceAs (Decidable (sem r (List.ofFn a) = true))

def relation : PPGadget arity sem nearCross :=
  (PPGadget.atom (arity := arity) (sem := sem) .relation).retarget
    fun x => (Crossover.sem_relation nearCross x).symm

def unequal : PPGadget arity sem disequality :=
  (PPGadget.atom (arity := arity) (sem := sem) .disequality).retarget
    fun x => (Crossover.sem_disequality nearCross x).symm

private theorem near_eq : nearCross = standardizedRelation true false false := by
  ext x
  exact (by decide +kernel : ∀ x : Fin 4 → Bool,
    x ∈ nearCross ↔ x ∈ standardizedRelation true false false) x

private theorem near_target : Crossover.figureOneARelation nearCross = nearCross := by
  simpa only [← near_eq, Bool.true_or, reduceIte] using
    Crossover.figureOneARelation_standardized true false false

def first := Crossover.figureOneAExpanded relation unequal

def near : PPGadget arity sem nearCross :=
  first.retarget fun _ => by rw [near_target]

def expanded := Crossover.figureOneBExpanded near

example : first.numAux = 3 ∧ expanded.numAux = 7 ∧ expanded.body.length = 8 := by
  decide +kernel

example : Nonempty (GadgetWitness near) :=
  ⟨Crossover.figureOneAExpandedWitness (Witness.atom arity sem .relation)
    (Witness.atom arity sem .disequality)⟩

example : Nonempty (GadgetWitness expanded) :=
  ⟨Crossover.figureOneBExpandedWitness
    (Crossover.figureOneAExpandedWitness (Witness.atom arity sem .relation)
      (Witness.atom arity sem .disequality))⟩

-- Offline preprocessing splices the original Figure1a table into the original Figure1b
-- table. The complete explicit table is executed by both original target checkers here.
def expandedCertificate : Cslib.Complexity.Graph.RotationCertificate :=
  ⟨[16, 3, 8, 5, 46, 7, 54, 1, 26, 11, 18, 13, 6, 15,
    20, 9, 0, 19, 10, 17, 14, 23, 52, 21, 40, 27, 32, 29,
    22, 31, 50, 25, 2, 35, 42, 37, 30, 39, 44, 33, 24, 43,
    34, 41, 38, 47, 48, 45, 4, 51, 36, 53, 28, 55, 12, 49]⟩

example : verify expanded.body (List.ofFn Sum.inl) expandedCertificate = true := by
  decide +kernel

example : verify expanded.body
    ([Sum.inl 0, Sum.inl 3, Sum.inl 2, Sum.inl 1] : List (Fin 4 ⊕ Fin 7))
    expandedCertificate = false := by decide +kernel

example : ∃ b : Fin expanded.numAux → Bool,
    expanded.body.eval sem (Sum.elim ![true, false, true, false] b) = true := by decide +kernel

example : ¬∃ b : Fin expanded.numAux → Bool,
    expanded.body.eval sem (Sum.elim ![true, false, false, false] b) = true := by decide +kernel

end PlanarExpandedCrossoverTest

end CslibFrontierTests.PlanarExpandedMacros

section

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.BitString
open Cslib.Complexity.CSP.OrderedBoundary Cslib.Logic.PL.CSP.RelationMinor

namespace CslibFrontierTests.PlanarExpandedMacros.PlanarExpandedCrossoverTest

private theorem hard : ¬HasSchaeferPolymorphism arity sem := by
  intro h
  rcases h with h | h | h | h | h | h
  · have hh := h .disequality (fun _ => ![false, true]) (by intro j; rfl)
    exact Bool.false_ne_true hh
  · have hh := h .disequality (fun _ => ![false, true]) (by intro j; rfl)
    exact Bool.false_ne_true hh
  · have hh := h .disequality ![![false, true], ![true, false]] (by decide +kernel)
    exact Bool.false_ne_true hh
  · have hh := h .disequality ![![false, true], ![true, false]] (by decide +kernel)
    exact Bool.false_ne_true hh
  · have hh := h .relation
      ![![false, true, false, true], ![false, false, false, false], ![true, true, true, false]]
      (by decide +kernel)
    exact Bool.false_ne_true hh
  · have hh := h .relation
      ![![false, true, false, true], ![false, false, false, false], ![true, true, true, false]]
      (by decide +kernel)
    exact Bool.false_ne_true hh

private theorem common_not : HasPolymorphism arity sem
    (fun a : Fin 1 → Bool => !(a 0)) := by
  unfold HasPolymorphism Cslib.Logic.IsPolymorphism
  intro r
  cases r <;> decide +kernel

private theorem bad_near : ¬IsEvenDeltaMatroid (cyclicDifferenceRelation nearCross) := by
  intro h
  have hx : (fun _ => false) ∈ cyclicDifferenceRelation nearCross :=
    ⟨fun _ => false, by decide +kernel, by decide +kernel⟩
  have hy : (fun _ => true) ∈ cyclicDifferenceRelation nearCross :=
    ⟨![false, true, false, true], by decide +kernel, by decide +kernel⟩
  obtain ⟨j, _, hj⟩ := h.isDeltaMatroid.exchange hx hy (i := 0) (by decide +kernel)
  have hno : ∀ j : Fin 4, flipOn {0, j} (fun _ => false) ∉ cyclicDifferenceRelation nearCross := by
    change ∀ j : Fin 4, ¬∃ x : Fin 4 → Bool,
      x ∈ nearCross ∧ cyclicDifference x = flipOn {0, j} (fun _ => false)
    decide +kernel
  exact hno j hj

-- The full endpoint receives only the original alphabet, actual common operations, and
-- the actual bad original relation. No normalized gadget or target witness is supplied.
example : ∃ g : PPGadget arity sem cross, Nonempty (GadgetWitness g) ∧
    (∃ b, g.body.eval sem (Sum.elim ![false, true, false, true] b) = true) ∧
    ¬(∃ b, g.body.eval sem (Sum.elim ![false, false, false, true] b) = true) := by
  have hr : booleanRelation arity sem .relation = nearCross :=
    Set.ext (Crossover.sem_relation nearCross)
  obtain ⟨g, w⟩ := Crossover.exists_orderedCrossGadget hard common_not .relation
    (by
      rw [hr]
      change nearCross.Nonempty
      exact ⟨fun _ => false, Or.inl ⟨rfl, rfl⟩⟩)
    (by
      rw [hr]
      change ¬IsEvenDeltaMatroid (cyclicDifferenceRelation nearCross)
      exact bad_near)
  refine ⟨g, w, (g.correct _).mp (by decide +kernel), ?_⟩
  rw [← g.correct]
  decide +kernel

end CslibFrontierTests.PlanarExpandedMacros.PlanarExpandedCrossoverTest

end

section

/-! Restricted-module clients of the numerical witness APIs. All imports are ordinary;
the client inspects actual cap and expansion bodies, executes the exposed expansion table,
and derives free-assignment SAT/UNSAT rows from both complete original-language endpoints.
-/


open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.BitString
open Cslib.Complexity.CSP.OrderedBoundary

namespace CslibFrontierTests.PlanarExpandedModule

private abbrev sixArity : Unit → ℕ := fun _ => 6
private def sixSem : Unit → List Bool → Bool := fun _ _ => true
private def six := PPGadget.atom (arity := sixArity) (sem := sixSem) ()
private def cap : Normalization.Program 6 4 := .cap (by decide) (.done 4)

example : (cap.gadget six).numAux = 1 ∧ (cap.gadget six).body =
    ([⟨(), [.inl 0, .inl 1, .inr 0, .inl 1, .inl 2, .inl 3]⟩] :
      CSP Unit (Fin 4 ⊕ Fin 1)) := ⟨rfl, rfl⟩

example : ∃ c, verify (cap.gadget six).body (List.ofFn Sum.inl) c = true := by
  let w := cap.orderedWitness (Witness.atom sixArity sixSem ())
  exact ⟨w.certificate, w.accepted⟩

private abbrev unaryArity : Unit → ℕ := fun _ => 1
private def unarySem : Unit → List Bool → Bool := fun _ xs => xs.headD false
private def unary := PPGadget.atom (arity := unaryArity) (sem := unarySem) ()

private def unaryWitness : GadgetWitness unary where
  certificate := ⟨[2, 1, 0, 3]⟩
  accepted := by decide +kernel

private def replacements : ∀ r, PPGadget unaryArity unarySem
    (booleanRelation unaryArity unarySem r) := fun _ => unary

private def replacementWitnesses : ∀ r, GadgetWitness (replacements r) :=
  fun _ => unaryWitness

private def expanded := unary.expand replacements
private def expandedWitness : GadgetWitness expanded :=
  unaryWitness.expand replacements replacementWitnesses 0 (fun _ => le_rfl)

example : expanded.numAux = 0 ∧ expanded.body =
    ([⟨(), [.inl 0]⟩] : CSP Unit (Fin 1 ⊕ Fin 0)) := ⟨rfl, rfl⟩

example : expandedWitness.certificate.successor = [2, 1, 0, 3] := by decide +kernel

example : verify expanded.body (List.ofFn Sum.inl) expandedWitness.certificate = true := by
  decide +kernel

-- The public pointwise equation retains a fixed assignment and total lookup fallback.
example : (instantiate 5 2 [9] unary.template).eval unarySem (fun v => decide (v = 18)) =
    true := by
  rw [eval_instantiate]
  decide +kernel

example : (instantiate 5 2 [] unary.template).eval unarySem (fun v => decide (v = 18)) =
    false := by
  rw [eval_instantiate]
  decide +kernel

/-- The original-language one-hot endpoint supplies actual accepting and rejecting body rows. -/
theorem oneHot_rows {Rel : Type} {ar : Rel → ℕ} {s : Rel → List Bool → Bool}
    (h : ¬HasSchaeferPolymorphism ar s)
    (hn : ¬HasPolymorphism ar s (fun a : Fin 1 → Bool => !(a 0))) :
    ∃ g : PPGadget ar s (oneHotRelation (Fin 3)), Nonempty (GadgetWitness g) ∧
      (∃ b, g.body.eval s (Sum.elim ![true, false, false] b) = true) ∧
      ¬(∃ b, g.body.eval s (Sum.elim (fun _ => false) b) = true) := by
  obtain ⟨g, w⟩ := NonSelfDual.exists_orderedOneHotGadget h hn
  refine ⟨g, w, (g.correct _).mp ⟨0, by decide⟩, ?_⟩
  intro hh
  obtain ⟨i, hi⟩ := (g.correct _).mpr hh
  have hx := congrFun hi i
  simp at hx

/-- The original-language crossover endpoint supplies actual accepting and rejecting body rows. -/
theorem cross_rows {Rel : Type} {ar : Rel → ℕ} {s : Rel → List Bool → Bool}
    (h : ¬HasSchaeferPolymorphism ar s)
    (hn : HasPolymorphism ar s (fun a : Fin 1 → Bool => !(a 0)))
    (r : Rel) (hne : (booleanRelation ar s r).Nonempty)
    (hbad : ¬IsEvenDeltaMatroid (cyclicDifferenceRelation (booleanRelation ar s r))) :
    ∃ g : PPGadget ar s cross, Nonempty (GadgetWitness g) ∧
      (∃ b, g.body.eval s (Sum.elim ![false, true, false, true] b) = true) ∧
      ¬(∃ b, g.body.eval s (Sum.elim ![false, false, false, true] b) = true) := by
  obtain ⟨g, w⟩ := Crossover.exists_orderedCrossGadget h hn r hne hbad
  refine ⟨g, w, (g.correct _).mp (by decide +kernel), ?_⟩
  rw [← g.correct]
  decide +kernel

end CslibFrontierTests.PlanarExpandedModule

end

section

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.BitString
open Cslib.Complexity.CSP.OrderedBoundary Cslib.Logic.PL.CSP.RelationMinor

namespace PlanarExpandedOneHotTest

inductive Symbol where
  | or3
  | nand
  | bit
  | closed
  deriving DecidableEq

abbrev arity : Symbol → ℕ
  | .or3 => 3
  | .nand => 2
  | .bit => 1
  | .closed => 0

def sem : Symbol → List Bool → Bool
  | .or3, [a, b, c] => a || b || c
  | .nand, [a, b] => !(a && b)
  | .bit, [a] => a
  | .closed, [] => true
  | _, _ => false

abbrev R := booleanRelation arity sem .or3

private instance : DecidablePred (· ∈ R) := fun a =>
  inferInstanceAs (Decidable (sem .or3 (List.ofFn a) = true))

def ternary := PPGadget.atom (arity := arity) (sem := sem) .or3

-- Each NAND copy has one used and one unused auxiliary, plus a real nullary component.
def nandGadget : PPGadget arity sem nand where
  numAux := 2
  body := [⟨.nand, [.inl 0, .inl 1]⟩, ⟨.bit, [.inr 0]⟩, ⟨.closed, []⟩]
  wellFormed := by decide +kernel
  correct a := by revert a; decide +kernel

def nandWitness : GadgetWitness nandGadget where
  certificate := ⟨[8, 3, 6, 1, 4, 5, 2, 9, 0, 7]⟩
  accepted := by decide +kernel

def triangle := NonSelfDual.triangleGadget ternary nandGadget
  (by decide +kernel) (by decide +kernel)

example : triangle.numAux = 6 ∧ triangle.body =
    ([⟨.or3, [.inl 0, .inl 1, .inl 2]⟩,
     ⟨.nand, [.inl 0, .inl 1]⟩, ⟨.bit, [.inr 0]⟩, ⟨.closed, []⟩,
     ⟨.nand, [.inl 1, .inl 2]⟩, ⟨.bit, [.inr 2]⟩, ⟨.closed, []⟩,
     ⟨.nand, [.inl 2, .inl 0]⟩, ⟨.bit, [.inr 4]⟩, ⟨.closed, []⟩] : CSP Symbol (Fin 3 ⊕ Fin 6)) :=
  ⟨rfl, rfl⟩

example : Nonempty (GadgetWitness triangle) :=
  ⟨NonSelfDual.triangleGadgetOrderedWitness (Witness.atom arity sem .or3) nandWitness
    (by decide +kernel) (by decide +kernel)⟩

-- Execute both full target checkers on the exact original-language ten-constraint body.
example : verify triangle.body (List.ofFn Sum.inl)
    ⟨[20, 3, 8, 5, 14, 1, 0, 9, 26, 7, 10, 11, 2, 15, 24,
      13, 16, 17, 4, 21, 28, 19, 22, 23, 18, 27, 12, 29, 6, 25]⟩ = true := by decide +kernel

example : ∀ a : Fin 3 → Bool,
    (∃ b : Fin triangle.numAux → Bool, triangle.body.eval sem (Sum.elim a b) = true) ↔
      ∃ i : Fin 3, (fun j => decide (j = i)) = a := by decide +kernel

-- A separate original language has one-in-three and a false nullary relation, with no
-- primitive pin, NAND or disequality symbol. Its hard-branch premises are executable.
abbrev hardArity (r : Bool) : ℕ := if r then 3 else 0

def hardSem : Bool → List Bool → Bool
  | true, [a, b, c] =>
      (a && !b && !c) || (!a && b && !c) || (!a && !b && c)
  | _, _ => false

private instance (r : Bool) : DecidablePred (· ∈ booleanRelation hardArity hardSem r) := fun a =>
  inferInstanceAs (Decidable (hardSem r (List.ofFn a) = true))

private theorem hard : ¬HasSchaeferPolymorphism hardArity hardSem := by
  unfold HasSchaeferPolymorphism HasPolymorphism Cslib.Logic.IsPolymorphism
  decide +kernel

private theorem noNot : ¬HasPolymorphism hardArity hardSem
    (fun a : Fin 1 → Bool => !(a 0)) := by
  unfold HasPolymorphism Cslib.Logic.IsPolymorphism
  decide +kernel

-- Apply the actual original-language existence endpoint, and check SAT/UNSAT rows of
-- the gadget it returns. The finite nonuniform witness selection is not claimed executable.
example : ∃ g : PPGadget hardArity hardSem (oneHotRelation (Fin 3)),
    Nonempty (GadgetWitness g) ∧
    (∃ b, g.body.eval hardSem (Sum.elim ![true, false, false] b) = true) ∧
    ¬(∃ b, g.body.eval hardSem (Sum.elim (fun _ => false) b) = true) := by
  obtain ⟨g, w⟩ := NonSelfDual.exists_orderedOneHotGadget hard noNot
  refine ⟨g, w, (g.correct _).mp ⟨0, by decide⟩, ?_⟩
  intro h
  obtain ⟨i, hi⟩ := (g.correct _).mpr h
  have hx := congrFun hi i
  simp at hx

end PlanarExpandedOneHotTest

end

section

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.BitString
open Cslib.Logic.PL.CSP.RelationMinor

namespace PlanarExpandedSemanticsTest

-- Ordinary-import clients retarget atoms using semantic facts, with no list-pattern or
-- finite-vector reconstruction. The original constraint bodies and free labels stay exact.
def crossoverAtom (R : Set (Fin 4 → Bool)) [DecidablePred (· ∈ R)] :
    PPGadget Crossover.arity (Crossover.sem R) R :=
  (PPGadget.atom (arity := Crossover.arity) (sem := Crossover.sem R) .relation).retarget
    fun x => (Crossover.sem_relation R x).symm

def triangleAtom (R : Set (Fin 3 → Bool)) [DecidablePred (· ∈ R)] :
    PPGadget NonSelfDual.triangleArity (NonSelfDual.triangleSem R) R :=
  (PPGadget.atom (arity := NonSelfDual.triangleArity)
    (sem := NonSelfDual.triangleSem R) .relation).retarget
      fun x => (NonSelfDual.triangleSem_relation R x).symm

def nandAtom (R : Set (Fin 3 → Bool)) [DecidablePred (· ∈ R)] :
    PPGadget NonSelfDual.triangleArity (NonSelfDual.triangleSem R) nand :=
  (PPGadget.atom (arity := NonSelfDual.triangleArity)
    (sem := NonSelfDual.triangleSem R) .nand).retarget
      fun x => (NonSelfDual.triangleSem_nand R x).symm

def nearAtom : PPGadget (fun _ : Unit => 4) Crossover.nearSem nearCross :=
  (PPGadget.atom ()).retarget fun x => (Crossover.nearSem_relation x).symm

example (R : Set (Fin 4 → Bool)) [DecidablePred (· ∈ R)] :
    (crossoverAtom R).numAux = 0 ∧ (crossoverAtom R).body =
      [⟨.relation, [.inl 0, .inl 1, .inl 2, .inl 3]⟩] := ⟨rfl, rfl⟩

example (R : Set (Fin 3 → Bool)) [DecidablePred (· ∈ R)] :
    (triangleAtom R).numAux = 0 ∧ (triangleAtom R).body =
      [⟨.relation, [.inl 0, .inl 1, .inl 2]⟩] := ⟨rfl, rfl⟩

example : ∀ p q r : Bool, ∀ x : Fin 4 → Bool,
    Crossover.sem (standardizedRelation p q r) .relation (List.ofFn x) = true ↔
      x ∈ standardizedRelation p q r := by decide +kernel

example : ∀ x : Fin 4 → Bool, Crossover.nearSem () (List.ofFn x) = true ↔
    x ∈ nearCross := by decide +kernel

example : ∀ x : Fin 2 → Bool,
    NonSelfDual.triangleSem (Set.univ : Set (Fin 3 → Bool)) .nand (List.ofFn x) = true ↔
      x ∈ nand := by decide +kernel

example : Crossover.sem cross .disequality [false, true] = true ∧
    Crossover.sem cross .disequality [false, false] = false ∧
    Crossover.sem cross .disequality [] = false := by decide +kernel

end PlanarExpandedSemanticsTest

end
