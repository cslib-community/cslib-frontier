/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Crossover
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.SelfDual
import CslibFrontier.Logics.Propositional.CSP.Planar.Normalization
import CslibFrontier.Logics.Propositional.CSP.Planar.OneInThree
import Mathlib.GroupTheory.Perm.List

/-! Concrete clients of the arbitrary-arity construction and the ordered NAND triangle.
No geometric embedding or running-time certificate is asserted by these tests. -/

namespace CslibFrontierTests.PlanarNonSelfDual

open Cslib Cslib.BitString Cslib.Logic Cslib.Logic.PL Cslib.Logic.PL.CSP
open Cslib.Logic.PL.CSP.RelationMinor Cslib.Logic.PL.CSP.NonSelfDual

private inductive Symbol where
  | zero | one | positive | negative | nullary | empty
  deriving DecidableEq

private def arity : Symbol → ℕ
  | .zero | .one => 1
  | .positive | .negative => 3
  | .nullary => 0
  | .empty => 4

private def sem : Symbol → List Bool → Bool
  | .zero, [a] => !a
  | .one, [a] => a
  | .positive, [a, b, c] => a || b || c
  | .negative, [a, b, c] => !(a && b && c)
  | .nullary, [] => true
  | _, _ => false

private instance (s : Symbol) : DecidablePred (· ∈ booleanRelation arity sem s) := fun x =>
  inferInstanceAs (Decidable (sem s (List.ofFn x) = true))

-- Separate relations witness the six failures. In particular no single symbol fails both
-- unary constants. Empty and nullary symbols remain in the language.
private theorem not_schaefer : ¬HasSchaeferPolymorphism arity sem := by
  intro h
  rcases h with h | h | h | h | h | h
  · have hh := h .one (fun _ => ![true]) (by intro j; rfl)
    exact Bool.false_ne_true hh
  · have hh := h .zero (fun _ => ![false]) (by intro j; rfl)
    exact Bool.false_ne_true hh
  · have hh := h .positive ![![true, false, false], ![false, true, false]] (by decide)
    exact Bool.false_ne_true hh
  · have hh := h .negative ![![true, true, false], ![false, false, true]] (by decide)
    exact Bool.false_ne_true hh
  · have hh := h .positive
      ![![true, false, false], ![false, true, false], ![false, false, true]] (by decide)
    exact Bool.false_ne_true hh
  · have hh := h .positive
      ![![true, false, false], ![false, true, false], ![true, true, false]] (by decide)
    exact Bool.false_ne_true hh

private theorem not_complement : ¬HasPolymorphism arity sem
    (fun a : Fin 1 → Bool => !(a 0)) := by
  intro h
  have hh := h .zero (fun _ => ![false]) (by intro j; rfl)
  exact Bool.false_ne_true hh

example : Available arity sem nand := (witnesses not_schaefer not_complement).2.2.1

example : ∀ b, Available arity sem (pin b) :=
  (witnesses not_schaefer not_complement).2.1

-- A concrete trace, rather than just an invocation of the existence theorem: pin the last
-- input of NAND3 to one and retain the order of the first two ports.
private theorem negative_cofactor :
    cofactor (booleanRelation arity sem .negative) (2 : Fin 3) true = nand := by
  ext x
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx]
  generalize x 0 = a, x 1 = b
  cases a <;> cases b <;> unfold cofactor booleanRelation relation nand <;> decide

example : Nonempty (Trace (booleanRelation arity sem .negative) nand) :=
  ⟨negative_cofactor ▸ Trace.cofactor .refl 2 true⟩

-- Sparse original variable labels and repeated scopes use the original CSP evaluator.
example : CSP.eval sem
    (F := ([⟨Symbol.negative, [7, 7, 2 ^ 80]⟩] : CSP Symbol ℕ))
    (fun i => i == 7) = true := by decide

example : CSP.eval sem
    (F := ([⟨Symbol.negative, [7, 7, 7]⟩] : CSP Symbol ℕ))
    (fun _ => true) = false := by decide

example : IsPolymorphism (parity 3) (∅ : Set (Fin 17 → Bool)) := by
  intro a ha
  exact (ha 0).elim

example (R : Set (Fin 0 → Bool)) : IsPolymorphism (majority 3) R :=
  majority_preserves_of_arity_le_two (by decide)

example : project (∅ : Set (Fin 8 → Bool)) 3 = ∅ := by
  ext x
  simp [project]

example : cofactor (Set.univ : Set (Fin 1 → Bool)) 0 true = Set.univ := by
  ext x
  simp [cofactor]

-- Adjacent restriction deletes the first port immediately and keeps the remaining order.
example : ![true, false] ∈ adjacent
    ({x : Fin 3 → Bool | x 0 = false ∧ x 1 = true}) true := by
  unfold adjacent
  decide

example : ![true, false] ∉ adjacent
    ({x : Fin 3 → Bool | x 0 = false ∧ x 1 = true}) false := by
  unfold adjacent
  decide

example : ![true, true] ∈ twist nand (Pi.single 0 true) := by decide
example : ![false, true] ∉ twist nand (Pi.single 0 true) := by decide

-- Rotation is cyclic, rather than a reversal of the ordered ports.
example : ![false, true, false] ∈ rotate
    ({x : Fin 3 → Bool | x 0 = true ∧ x 1 = false}) := by
  unfold rotate
  decide

-- The same API applies to a sparse seventeen-port relation, with no bounded-arity premise.
private def largeRelation : Set (Fin 17 → Bool) := {x | (x 0 || x 7 || x 16) = true}

private instance : DecidablePred (· ∈ largeRelation) := fun x =>
  inferInstanceAs (Decidable ((x 0 || x 7 || x 16) = true))

example : Nonempty (Trace largeRelation nand) := by
  apply exists_nand_trace
  intro h
  have hh := h ![Pi.single 0 true, Pi.single 7 true,
      Pi.single 0 true + Pi.single 7 true] (by decide)
  exact Bool.false_ne_true hh

example : ∃ R : Set (Fin 3 → Bool), Nonempty (Trace largeRelation R) ∧
    (0 : Fin 3 → Bool) ∉ R ∧ (∀ i, Pi.single i true ∈ R) := by
  apply exists_majority_minor
  intro h
  have hh := h ![Pi.single 0 true, Pi.single 7 true, Pi.single 16 true] (by decide)
  exact Bool.false_ne_true hh

-- The gate forbids zero and pairs of true bits, and accepts every single true bit.
private abbrev positive : Set (Fin 3 → Bool) := booleanRelation arity sem .positive

private instance : DecidablePred (· ∈ positive) := fun x =>
  inferInstanceAs (Decidable (sem .positive (List.ofFn x) = true))

private theorem positive_zero : (0 : Fin 3 → Bool) ∉ positive := by decide

private theorem positive_units : ∀ i, Pi.single i true ∈ positive := by decide

example : ∃ b, (triangle positive positive_zero positive_units).body.eval
    (triangleSem positive) (Sum.elim ![false, true, false] b) = true := by
  apply ((triangle positive positive_zero positive_units).correct _).mp
  exact ⟨1, by decide⟩

example : triangleBody.eval (triangleSem positive)
    (Sum.elim ![true, false, false] (fun _ => false)) = true := by decide

example : triangleBody.eval (triangleSem positive)
    (Sum.elim ![false, true, false] (fun _ => false)) = true := by decide

example : triangleBody.eval (triangleSem positive)
    (Sum.elim ![false, false, true] (fun _ => false)) = true := by decide

example : triangleBody.eval (triangleSem positive)
    (Sum.elim ![false, false, false] (fun _ => false)) = false := by decide

example : triangleBody.eval (triangleSem positive)
    (Sum.elim ![true, false, true] (fun _ => false)) = false := by decide

-- The final pair is (2,0); rejecting 101 checks the cyclic wraparound edge.
example : triangleBody[3] = ⟨.nand, [.inl 2, .inl 0]⟩ := rfl

end CslibFrontierTests.PlanarNonSelfDual

/-! Fixed rotation checks for the original NAND triangle reconstruction. These use the
existing listed multigraph and rotation system; no geometric realization is asserted.
The library's face successor is inverse rotation after reversal, so the stored vertex
rotation is the inverse of the clockwise `rho` in the reconstruction note. -/

namespace CslibFrontierTests.PlanarNonSelfDualRotation

open Cslib.Complexity

-- Inner edges I0,I1,I2 followed by the parallel outer edges O0,O1,O2.
private abbrev triangleGraph : Graph :=
  ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0), (0, 1), (1, 2), (2, 0)]⟩

private def triangleRho : Equiv.Perm (Graph.Dart triangleGraph) :=
  [(0, false), (3, false), (5, true), (2, true)].formPerm *
  [(1, false), (4, false), (3, true), (0, true)].formPerm *
  [(2, false), (5, false), (4, true), (1, true)].formPerm

private def triangleRotation : Graph.RotationSystem triangleGraph where
  rotate := triangleRho.symm
  sameCycle_iff := by decide +kernel

private def triangleFaces : List (List (Graph.Dart triangleGraph)) :=
  [[(0, false), (1, false), (2, false)],
   [(3, false), (0, true)],
   [(4, false), (1, true)],
   [(5, false), (2, true)],
   [(5, true), (4, true), (3, true)]]

-- These are exactly the face cycles, not just five selected walks: they partition all darts.
example : triangleFaces.flatten.Nodup ∧
    ∀ d : Graph.Dart triangleGraph, d ∈ triangleFaces.flatten := by decide +kernel

example : ∀ f ∈ triangleFaces,
    f.map triangleRotation.faceNext = f.rotate 1 := by decide +kernel

-- The bounded ternary face has its original order, without assuming its relation symmetric.
example : (triangleFaces[0]).map Graph.Dart.vertex = [0, 1, 2] := by decide

-- The clockwise outer walk is 0,2,1,0, exposing the reverse order 0,1,2.
example : (triangleFaces[4]).map Graph.Dart.vertex = [0, 2, 1] := by decide

-- The three bounded binary faces have exactly the cyclic scopes 01,12,20.
example : ((triangleFaces.drop 1).take 3).map (List.map Graph.Dart.vertex) =
    [[0, 1], [1, 2], [2, 0]] := by decide

-- The only binary intersection used for the constant lemma is three parallel edges.
private abbrev binaryGraph : Graph := ⟨[0, 1], [(0, 1), (0, 1), (0, 1)]⟩

private def binaryRho : Equiv.Perm (Graph.Dart binaryGraph) :=
  [(0, false), (2, false), (1, false)].formPerm *
  [(0, true), (1, true), (2, true)].formPerm

private def binaryRotation : Graph.RotationSystem binaryGraph where
  rotate := binaryRho.symm
  sameCycle_iff := by decide +kernel

private def binaryFaces : List (List (Graph.Dart binaryGraph)) :=
  [[(0, false), (1, true)], [(1, false), (2, true)], [(2, false), (0, true)]]

example : binaryFaces.flatten.Nodup ∧
    (∀ d : Graph.Dart binaryGraph, d ∈ binaryFaces.flatten) ∧
    (∀ f ∈ binaryFaces, f.map binaryRotation.faceNext = f.rotate 1) ∧
    binaryFaces.map (List.map Graph.Dart.vertex) = [[0, 1], [0, 1], [0, 1]] := by decide +kernel

end CslibFrontierTests.PlanarNonSelfDualRotation

/-! Internally supplied ordered disequality in the nonvacuous language {NAE3, CROSS}. -/

namespace CslibFrontierTests.PlanarSelfDualEnabling

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open Cslib.Complexity.CSP Cslib.Complexity.CSP.OrderedBoundary

private def arity (r : Bool) : ℕ := if r then 4 else 3
private def sem (r : Bool) (scope : List Bool) : Bool :=
  if r then decide (scope.getD 0 false = scope.getD 2 false ∧
      scope.getD 1 false = scope.getD 3 false)
  else decide (scope.count true ≠ 0 ∧ scope.count true ≠ 3)

private theorem common_not : HasPolymorphism arity sem (fun a : Fin 1 → Bool => !(a 0)) := by
  unfold HasPolymorphism Cslib.Logic.IsPolymorphism relation
  decide +kernel

private theorem missing_false : ¬HasPolymorphism arity sem (fun _ : Fin 1 → Bool => false) := by
  intro h
  have hh := h false (fun _ => ![true, false, false]) (by intro j; rfl)
  exact Bool.false_ne_true hh

-- Both the original-language body and its exact checker-accepted finite table are supplied
-- by the theorem. There is no hypothesis about a template, pp definition or target rotation.
example : ∃ (g : PPGadget arity sem RelationMinor.disequality) (c : Graph.RotationCertificate),
    verify g.body (List.ofFn Sum.inl) c = true ∧
      (∃ b, g.body.eval sem (Sum.elim ![true, false] b) = true) ∧
      ¬(∃ b, g.body.eval sem (Sum.elim ![false, false] b) = true) := by
  obtain ⟨g, ⟨w⟩⟩ := exists_disequality_of_common_not common_not missing_false
  refine ⟨g, w.certificate, w.accepted, ?_, ?_⟩
  · exact (g.correct ![true, false]).mp (by decide)
  · intro hb
    exact (by decide : ![false, false] ∉ RelationMinor.disequality)
      ((g.correct ![false, false]).mpr hb)

-- The source constant failure genuinely occurs in NAE3. CROSS alone would be tractable;
-- here it is a separate symbol and is not used as an absent-six witness.
example : sem false [true, false, false] = true ∧ sem false [false, false, false] = false := by
  decide +kernel
example : sem true [false, true, false, true] = true ∧
    sem true [false, true, true, false] = false := by decide +kernel

-- Even an inconsistent language of true/false nullaries has the false constant operation.
-- The failed-constant premise therefore does not follow merely from unsatisfiability.
example : HasPolymorphism (fun _ : Bool => 0) (fun r _ => r)
    (fun _ : Fin 1 → Bool => false) := by
  unfold HasPolymorphism Cslib.Logic.IsPolymorphism relation
  decide +kernel

end CslibFrontierTests.PlanarSelfDualEnabling

/-! The selfdual bad-difference hypotheses are inhabited by Γ={NAE3,CROSS}. -/

namespace CslibFrontierTests.PlanarSelfDualHardFamily

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.BitString

private def arity (r : Bool) : ℕ := if r then 4 else 3
private def sem (r : Bool) (scope : List Bool) : Bool :=
  if r then decide (scope.getD 0 false = scope.getD 2 false ∧
      scope.getD 1 false = scope.getD 3 false)
  else decide (scope.count true ≠ 0 ∧ scope.count true ≠ 3)

private instance (r : Bool) : DecidablePred (· ∈ booleanRelation arity sem r) := fun x =>
  inferInstanceAs (Decidable (sem r (List.ofFn x) = true))

example : HasPolymorphism arity sem (fun a : Fin 1 → Bool => !(a 0)) := by
  unfold HasPolymorphism Cslib.Logic.IsPolymorphism
  decide +kernel

example : ¬ HasSchaeferPolymorphism arity sem := by
  intro h
  rcases h with h | h | h | h | h | h
  · have hh := h false (fun _ => ![true, false, false]) (by intro j; rfl)
    exact Bool.false_ne_true hh
  · have hh := h false (fun _ => ![true, false, false]) (by intro j; rfl)
    exact Bool.false_ne_true hh
  · have hh := h false ![![true, false, false], ![false, true, true]] (by decide)
    exact Bool.false_ne_true hh
  · have hh := h false ![![true, false, false], ![false, true, true]] (by decide)
    exact Bool.false_ne_true hh
  · have hh := h false
      ![![true, false, false], ![false, true, false], ![false, false, true]] (by decide)
    exact Bool.false_ne_true hh
  · have hh := h false
      ![![true, false, false], ![false, true, false], ![true, true, false]] (by decide)
    exact Bool.false_ne_true hh

example : booleanRelation arity sem true = cross := by
  ext a
  simp [booleanRelation, relation, arity, sem, cross, List.ofFn_succ]

private theorem cyclicCross (x : Fin 4 → Bool) :
    x ∈ cyclicDifferenceRelation cross ↔ x = (fun _ => false) ∨ x = (fun _ => true) := by
  unfold cyclicDifferenceRelation
  change (∃ y : Fin 4 → Bool, (y 0 = y 2 ∧ y 1 = y 3) ∧ cyclicDifference y = x) ↔ _
  revert x
  decide +kernel

example : cross.Nonempty := ⟨fun _ => false, by decide⟩

example : ¬ IsEvenDeltaMatroid (cyclicDifferenceRelation cross) := by
  intro h
  have hzero := (cyclicCross (fun _ => false)).mpr (Or.inl rfl)
  have hone := (cyclicCross (fun _ => true)).mpr (Or.inr rfl)
  obtain ⟨j, _, hj⟩ := h.isDeltaMatroid.exchange hzero hone (i := 0) (by decide)
  have hn : ∀ j : Fin 4, flipOn {0, j} (fun _ => false) ∉ cyclicDifferenceRelation cross := by
    intro j
    rw [cyclicCross]
    revert j
    decide +kernel
  exact hn j hj

end CslibFrontierTests.PlanarSelfDualHardFamily
