/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Fin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Walk
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.PCP.Encoded.AddTrivial
import CslibFrontier.Computability.PCP.Encoded.CloudRotation
import CslibFrontier.Computability.PCP.Encoded.Constraints
import CslibFrontier.Computability.PCP.Encoded.Preprocess
import CslibFrontier.Computability.PCP.Encoded.Preprocess.Programs
import CslibFrontier.Computability.PCP.Encoded.Size
import CslibFrontier.Tactic.PolyTime

/-!
# Encoded PCP graph, size, preprocessing, and expander tests

Executable checks, boundary cases, `enc_structure` checked-equality guards, and polynomial-time
certificates for encoded constraint graphs, cloud rotations, descriptor tabulation, degree
reduction, preprocessing rotations, and tower-table expanders.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PCPEncodedGraph

open Cslib Cslib.PCP Cslib.PCP.Encoded Cslib.RotationMap Turing.MultiTapeTM

/-! ### Constraint graphs, `addLoops`, and `checkEdge` -/

private def equalityOrTrue (c a b : Bool) : Bool := c || (a == b)

private def oneEdge : Graph Bool := ⟨2, [⟨0, 1, false⟩]⟩

example : oneEdge.addLoops true =
    ⟨2, [⟨0, 1, false⟩, ⟨0, 0, true⟩, ⟨1, 1, true⟩]⟩ ∧
    oneEdge.isWellFormed = true ∧
    (Graph.mk 1 [Edge.mk 0 1 false]).isWellFormed = false ∧
    oneEdge.checkEdge equalityOrTrue true false [false, false] 0 = true ∧
    oneEdge.checkEdge equalityOrTrue true false [false, true] 0 = false ∧
    oneEdge.checkEdge equalityOrTrue true false [] 3 = true ∧
    (Graph.addLoops true ⟨0, []⟩ : Graph Bool) = ⟨0, []⟩ := by decide

private theorem rejectingEdge_value :
    (oneEdge.toGraph (fun c (_ _ : Bool) => c)).unsatVal = 1 := by
  have hnot : ¬ (oneEdge.toGraph (fun c (_ _ : Bool) => c)).Satisfiable := by
    rintro ⟨σ, hσ⟩
    exact Bool.false_ne_true (hσ ⟨0, by decide⟩)
  apply le_antisymm (ConstraintGraph.unsatVal_le_one _)
  simpa [oneEdge] using (oneEdge.toGraph (fun c (_ _ : Bool) => c)).inv_card_le_unsatVal hnot

example : ((oneEdge.addLoops true).toGraph (fun c (_ _ : Bool) => c)).unsatVal = 1 / 3 := by
  have h := oneEdge.unsatVal_addLoops (fun c (_ _ : Bool) => c) true (by intros; rfl)
  rw [rejectingEdge_value] at h
  norm_num [oneEdge] at h ⊢
  exact h

example : ComputableInPolyTime (fun p : Bool × Graph Bool =>
    let g := p.2.addLoops true
    g.checkEdge equalityOrTrue true false [p.1, false] 0)
    (encProd encBool (Graph.encoding encBool)) encBool := by
  have heval : ComputableInPolyTime
      (fun p : Bool × Bool × Bool => equalityOrTrue p.1 p.2.1 p.2.2)
      (encProd encBool (encProd encBool encBool)) encBool := .of_finite _
  fun_prop

example : ComputableInPolyTime
    (fun p : Graph Bool × List Bool × ℕ =>
      p.1.checkEdge equalityOrTrue true false p.2.1 p.2.2)
    (encProd (Graph.encoding encBool) (encProd encBits encUnary)) encBool := by
  unfold Graph.checkEdge equalityOrTrue
  polytime

/-! ### Shared reflection family, cloud rotations, and preprocessing programs -/

private def reflectionBool (n : ℕ) : RotationMap (Fin n) Bool where
  rot p := (p.1.rev, !p.2)
  rot_involutive p := by simp

private def rotateReflectionBool (p : ℕ × (ℕ × Bool)) : ℕ × Bool :=
  (p.1 - 1 - p.2.1, !p.2.2)

private theorem isPolyTime_rotateReflectionBool :
    ComputableInPolyTime rotateReflectionBool
      (encProd encUnary (encProd encUnary encBool)) (encProd encUnary encBool) := by
  unfold rotateReflectionBool
  polytime

private def exampleGraph : Graph Bool :=
  ⟨3, [⟨0, 1, false⟩, ⟨1, 1, false⟩, ⟨0, 1, true⟩]⟩

example : exampleGraph.cloud false 0 = [(0, false), (2, false)] ∧
    exampleGraph.cloud false 1 = [(0, true), (1, false), (1, true), (2, true)] ∧
    exampleGraph.cloud false 2 = [] ∧
    exampleGraph.cloudRotation false rotateReflectionBool ((0, true), false) = ((2, true), true) ∧
    exampleGraph.cloudRotation false rotateReflectionBool ((2, true), true) = ((0, true), false) ∧
    exampleGraph.cloudRotation false (fun p => (100, !p.2.2)) ((1, false), false) =
      ((1, false), true) ∧
    (Graph.mk 0 ([] : List (Edge Bool))).cloudRotation false rotateReflectionBool
      ((3, true), false) = ((3, true), true) := by decide

example :
    (exampleGraph.cloudRotation false rotateReflectionBool ((0, true), false) =
      let next := (exampleGraph.cloudFamily (fun c (_ _ : Bool) => c) false reflectionBool 1).rot
        (⟨(⟨0, by decide⟩, true), rfl⟩, false)
      ((next.1.val.1.val, next.1.val.2), next.2)) ∧
    ((exampleGraph.cloudEquiv (fun c (_ _ : Bool) => c) false 1).symm
      ⟨(⟨1, by decide⟩, true), rfl⟩).val = 2 := by decide

private def origLabel : ConstraintGraph.PreprocessLabel Bool := .inl (.inl (.inl ()))
private def cloudLabel (d : Bool) : ConstraintGraph.PreprocessLabel Bool := .inl (.inl (.inr d))
private def wholeLabel (d : Bool) : ConstraintGraph.PreprocessLabel Bool := .inl (.inr d)
private def loopLabel : ConstraintGraph.PreprocessLabel Bool := .inr ()

private def constraintEval (c a b : Bool) : Bool := c || (!a || b)

example : exampleGraph.preprocessRotation false rotateReflectionBool ((0, false), origLabel) =
      ((0, true), origLabel) ∧
    exampleGraph.preprocessRotation false rotateReflectionBool ((0, false), cloudLabel false) =
      ((2, false), cloudLabel true) ∧
    exampleGraph.preprocessRotation false rotateReflectionBool ((0, false), wholeLabel false) =
      ((2, true), wholeLabel true) ∧
    exampleGraph.preprocessRotation false rotateReflectionBool ((1, true), loopLabel) =
      ((1, true), loopLabel) ∧
    (Graph.mk 0 ([] : List (Edge Bool))).preprocessRotation false rotateReflectionBool
      ((7, true), cloudLabel false) = ((7, true), cloudLabel true) ∧
    RotationMap.powRotWithInput
      (fun p : Graph Bool × ((ℕ × Bool) × ConstraintGraph.PreprocessLabel Bool) =>
        p.1.preprocessRotation false rotateReflectionBool p.2) 3
      (exampleGraph, (0, false), ![origLabel, cloudLabel false, wholeLabel false]) =
      ((0, false), ![wholeLabel true, cloudLabel true, origLabel]) ∧
    exampleGraph.preprocessRelation constraintEval false
      ((0, false), origLabel) true false = false ∧
    exampleGraph.preprocessRelation constraintEval false
      ((0, true), origLabel) true false = true ∧
    exampleGraph.preprocessRelation constraintEval false
      ((0, false), cloudLabel false) true false = false ∧
    exampleGraph.preprocessRelation constraintEval false
      ((0, false), wholeLabel false) true false = true := by decide

example (T : ℕ) : ComputableInPolyTime
    (RotationMap.powRotWithInput
      (fun p : Graph Bool × ((ℕ × Bool) × ConstraintGraph.PreprocessLabel Bool) =>
        p.1.preprocessRotation false rotateReflectionBool p.2) T)
    (encProd (Graph.encoding encBool)
      (encProd (encProd encUnary encBool)
        (encPi (encFinEnum (ConstraintGraph.PreprocessLabel Bool)))))
    (encProd (encProd encUnary encBool)
      (encPi (encFinEnum (ConstraintGraph.PreprocessLabel Bool)))) := by
  have h := isPolyTime_rotateReflectionBool
  have hrot : ComputableInPolyTime
      (fun p : Graph Bool × ((ℕ × Bool) × ConstraintGraph.PreprocessLabel Bool) =>
        p.1.preprocessRotation false rotateReflectionBool p.2)
      (encProd (Graph.encoding encBool)
        (encProd (encProd encUnary encBool) (encFinEnum (ConstraintGraph.PreprocessLabel Bool))))
      (encProd (encProd encUnary encBool) (encFinEnum (ConstraintGraph.PreprocessLabel Bool))) := by
    fun_prop
  fun_prop

/-! ### Descriptor tabulation and encoding size/layout guards -/

private def evalBits (bits : List Bool) (a b : Bool) : Bool :=
  bits[(if a then 2 else 0) + (if b then 1 else 0)]?.getD false

private theorem isPolyTime_evalBits :
    ComputableInPolyTime (fun p : List Bool × Bool × Bool => evalBits p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBool encBool)) encBool := by
  unfold evalBits
  polytime

private def bitGraph (word : List Bool) : Graph (List Bool) :=
  ⟨2, [⟨0, 1, word⟩, ⟨1, 1, []⟩, ⟨0, 1, [true]⟩]⟩

example :
    let normalized := (bitGraph [true, false, true, true]).mapConstraints evalBits
    normalized.vertices = 2 ∧ normalized.edges.length = 3 ∧
      normalized.edges.map (fun e => (e.src, e.dst)) = [(0, 1), (1, 1), (0, 1)] ∧
      normalized.edges.map (fun e => e.constraint false true) = [false, false, false] ∧
      normalized.edges.map (fun e => e.constraint true false) = [true, false, false] ∧
      (encPi (encPi encBool) (evalBits [true, false, true, true])).length = 26 := by decide

example : ComputableInPolyTime (fun g : Graph (List Bool) =>
      Graph.mk g.vertices (g.edges.map fun e => Edge.mk e.src e.dst (evalBits e.constraint)))
    (Graph.encoding encBits) (Graph.encoding (encPi (encPi encBool))) := by
  have htable := Graph.isPolyTime_constraintTable isPolyTime_evalBits
  fun_prop

-- Concrete encoded graph sizes and boundary counterexamples for `length_encoding_le`.
example : (Graph.encoding encBits (bitGraph [true, false, true])).length = 44 ∧
    (Graph.encoding (encList encBool) (bitGraph [true, false, true])).length = 60 ∧
    (Graph.encoding encBits (Graph.mk 0 [])).length = 1 ∧
    (Graph.encoding encBits (Graph.mk 7 [])).length = 15 ∧
    ¬ (Graph.encoding encBits (Graph.mk 0 [⟨1, 1, []⟩])).length ≤ 6 ∧
    ¬ (Graph.encoding encBits
      (Graph.mk 1 [⟨0, 0, List.replicate 10 true⟩])).length ≤ 16 := by decide

example (word : List Bool) : (Graph.encoding encBits (bitGraph word)).length =
    2 * word.length + 38 := by
  simp only [Graph.length_encoding, bitGraph, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, encBits_apply, List.length_nil, List.length_cons]
  ring

-- Encoded words match the former right-nested `encProd` tuple encodings (`rfl`).
example {C : Type} (enc : C ↪ List Bool) (e : Edge C) :
    Edge.encoding enc e = encProd encUnary (encProd encUnary enc) (e.src, e.dst, e.constraint) :=
  rfl

example {C : Type} (enc : C ↪ List Bool) (g : Graph C) :
    Graph.encoding enc g = encProd encUnary (encList (Edge.encoding enc)) (g.vertices, g.edges) :=
  rfl

/-! ### Degree reduction, preprocessing, and table closure -/

private def rotateReflectionUnit (p : ℕ × (ℕ × Unit)) : ℕ × Unit :=
  (p.1 - 1 - p.2.1, p.2.2)

private theorem isPolyTime_rotateReflectionUnit :
    ComputableInPolyTime rotateReflectionUnit
      (encProd encUnary (encProd encUnary (encFinEnum Unit)))
      (encProd encUnary (encFinEnum Unit)) := by
  unfold rotateReflectionUnit
  polytime

private def reduced : Graph (Option (Bool × Bool)) :=
  exampleGraph.degreeReduce false rotateReflectionUnit [()]

private def preprocessed : Graph (Option (Bool × Bool)) :=
  exampleGraph.preprocess false true rotateReflectionUnit [()]

example : reduced = ⟨6,
      [⟨0, 1, some (false, false)⟩, ⟨0, 4, none⟩,
       ⟨1, 0, some (true, false)⟩, ⟨1, 5, none⟩,
       ⟨2, 3, some (false, false)⟩, ⟨2, 3, none⟩,
       ⟨3, 2, some (true, false)⟩, ⟨3, 2, none⟩,
       ⟨4, 5, some (false, true)⟩, ⟨4, 0, none⟩,
       ⟨5, 4, some (true, true)⟩, ⟨5, 1, none⟩]⟩ ∧
    reduced.isWellFormed = true ∧
    Graph.degreeReduceEval constraintEval (some (false, false)) true false = false ∧
    Graph.degreeReduceEval constraintEval (some (true, false)) true false = true ∧
    preprocessed.vertices = 6 ∧ preprocessed.edges.length = 24 ∧
    preprocessed.isWellFormed = true ∧
    (Graph.preprocess false true rotateReflectionUnit [()] ⟨0, []⟩) = ⟨0, []⟩ ∧
    (Graph.preprocess false true rotateReflectionUnit [()]
      ⟨0, [⟨17, 23, false⟩]⟩).isWellFormed = true := by decide

private def rejectingGraph : Graph Bool := ⟨2, [⟨0, 1, false⟩]⟩

example : ((rejectingGraph.preprocess false true rotateReflectionUnit [()]).toGraph
    (Graph.degreeReduceEval (fun c (_ _ : Bool) => c))).unsatVal = 1 / 4 := by
  have hred : ((rejectingGraph.degreeReduce false rotateReflectionUnit [()]).toGraph
      (Graph.degreeReduceEval (fun c (_ _ : Bool) => c))).unsatVal = 1 / 2 := by
    have hgraph : rejectingGraph.degreeReduce false rotateReflectionUnit [()] =
        ⟨2, [⟨0, 1, some (false, false)⟩, ⟨0, 0, none⟩,
          ⟨1, 0, some (true, false)⟩, ⟨1, 1, none⟩]⟩ := by decide
    rw [hgraph]
    let G := (Graph.mk 2 [Edge.mk 0 1 (some (false, false)), ⟨0, 0, none⟩,
        ⟨1, 0, some (true, false)⟩, ⟨1, 1, none⟩]).toGraph
          (Graph.degreeReduceEval (fun c (_ _ : Bool) => c))
    obtain ⟨σ, hσ⟩ := G.exists_unsatFrac_eq_unsatVal
    change G.unsatVal = 1 / 2
    rw [← hσ]
    have hunsat : G.unsatEdges σ = {0, 2} := by
      ext i
      fin_cases i <;> simp [G, ConstraintGraph.unsatEdges, ConstraintGraph.Satisfies,
        Graph.toGraph, Graph.degreeReduceEval, List.get_eq_getElem]
    rw [ConstraintGraph.unsatFrac, hunsat]
    norm_num [G]
  rw [Graph.unsatVal_preprocess _ _ _ _ _ (by intros; rfl), hred]
  norm_num

private def tablePreprocess (g : Graph (Bool → Bool → Bool)) : Graph (Bool → Bool → Bool) :=
  (g.preprocess (fun _ _ => false) (fun _ _ => true) rotateReflectionUnit [()]).mapConstraints
    (Graph.degreeReduceEval (fun table => table))

example : ComputableInPolyTime (fun g => tablePreprocess (tablePreprocess g))
    (Graph.encoding (encPi (encPi encBool))) (Graph.encoding (encPi (encPi encBool))) := by
  have heval := Graph.isPolyTime_constraintTableEval encBool
  have hdegreeEval := Graph.isPolyTime_degreeReduceEval
    (eval := fun table : Bool → Bool → Bool => table) heval
  have hpre := Graph.isPolyTime_preprocess (enc := encPi (encPi encBool))
    (fun (_ _ : Bool) => false) (fun _ _ => true) rotateReflectionUnit [()]
      isPolyTime_rotateReflectionUnit
  have h : ComputableInPolyTime tablePreprocess
      (Graph.encoding (encPi (encPi encBool))) (Graph.encoding (encPi (encPi encBool))) :=
    (Graph.isPolyTime_tabulateConstraints hdegreeEval).comp hpre
  fun_prop

example :
    (tablePreprocess (tablePreprocess (exampleGraph.mapConstraints constraintEval))).vertices =
      48 := by decide

/-! ### Tower-table expanders -/

private def towerBase : RotationMap (Fin 16) (Fin 2) := .loops _ _

private def towerCoords : Fin 16 ≃ (Fin 2 → Fin 2 × Fin 2) :=
  (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm |>.trans
    (((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm.prodCongr
      (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm).trans
        (finTwoArrowEquiv (Fin 2 × Fin 2)).symm)

example : ComputableInPolyTime
    (fun p : Bool × ℕ => TowerTable.build towerBase towerCoords (by decide) (p.2 + 1))
    (encProd encBool encUnary) (TowerTable.encoding (encFinEnum (Fin 2))) := by
  have h := TowerTable.polytime_build towerBase towerCoords (by decide) (encFinEnum (Fin 2))
  polytime

example : (TowerTable.build towerBase towerCoords (by decide) 0).length = 16 ∧
    (TowerTable.build towerBase towerCoords (by decide) 1).length = 16 ∧
    (TowerTable.build towerBase towerCoords (by decide) 1).lookup 3 (0, 1) = (3, (1, 0)) ∧
    (TowerTable.build towerBase towerCoords (by decide) 17).lookup 0 (0, 1) = (0, (1, 0)) ∧
    (TowerTable.build towerBase towerCoords (by decide) 1).lookup 16 (0, 1) = (0, (0, 1)) ∧
    TowerTable.rotateFamily towerBase towerCoords (by decide)
      (0, 3, .inl (0, (0, 1))) = (3, .inl (0, (0, 1))) ∧
    TowerTable.rotateFamily towerBase towerCoords (by decide)
      (2, 1, .inl (0, (0, 1))) = (1, .inl (0, (1, 0))) ∧
    TowerTable.rotateFamily towerBase towerCoords (by decide)
      (3, 2, .inl (5, (0, 1))) = (2, .inl (5, (0, 1))) ∧
    TowerTable.rotateFamily towerBase towerCoords (by decide)
      (2, 1, .inr (7, (0, 1))) = (1, .inr (7, (0, 1))) := by decide

example : (TowerTable.build towerBase towerCoords (by decide) 17).length = 256 := by
  rw [TowerTable.length_build]
  decide

end CslibFrontierTests.PCPEncodedGraph
