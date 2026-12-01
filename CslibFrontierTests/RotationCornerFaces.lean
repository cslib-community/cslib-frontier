/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

-- upstream: candidate

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.ParallelFace

/-! Directed face surgery includes fixed points and joins distinct edge components. -/

namespace CslibFrontierTests.RotationCornerFaces

open Cslib.Complexity Graph.RotationSystem

private abbrev twoEdges : Graph := ⟨[0, 1, 2, 3], [(0, 1), (2, 3)]⟩

private def twoEdgeRotation : Graph.RotationSystem twoEdges where
  rotate := Equiv.refl _
  sameCycle_iff := by decide +kernel

example : Graph.RotationCertificate.ofRotation
    (twoEdgeRotation.insertEdge (0, false) (1, false)) =
      ⟨[4, 1, 5, 3, 0, 2]⟩ := by decide +kernel

example : Graph.RotationCertificate.verifyGenusZero
    (cornerGraph (G := twoEdges) (0, false) (1, false))
      ⟨[4, 1, 5, 3, 0, 2]⟩ = true := by decide

example : Nat.card (twoEdgeRotation.insertEdge (0, false) (1, false)).Face + 1 =
    Nat.card twoEdgeRotation.Face :=
  card_faces_insertEdge_different_faces _ _ _ (by decide +kernel)

example : Nat.card (twoEdgeRotation.insertEdge (0, false) (0, false)).Face =
    Nat.card twoEdgeRotation.Face + 1 :=
  card_faces_insertEdge_cofacial _ _ _ Equiv.Perm.SameCycle.rfl

private abbrev mixed : Graph := ⟨[0, 1, 2, 3, 4, 5], [(0, 1), (2, 3), (5, 5)]⟩

private def mixedRotation : Graph.RotationSystem mixed where
  rotate := Equiv.swap (2, false) (2, true)
  sameCycle_iff := by decide +kernel

private theorem mixedGenus : mixedRotation.NumericalGenusZero := by
  have hG : ∀ v ∈ mixed.incidenceVertices, v ∈ mixed.vertices := by decide
  have h := (Graph.RotationCertificate.verifyEuler_eq_true_iff
    (Graph.RotationCertificate.verifyRotation_ofRotation mixedRotation hG)).mp (by decide)
  exact Graph.RotationCertificate.decode_ofRotation mixedRotation hG ▸ h

-- Coincident corners in one component preserve the separate edge, closed loop and point.
example : (mixedRotation.insertEdge (0, false) (0, false)).NumericalGenusZero :=
  numericalGenusZero_insertEdge _ (by decide) mixedGenus _ _ Equiv.Perm.SameCycle.rfl

example : (mixedRotation.insertEdge (0, false) (0, true)).NumericalGenusZero :=
  numericalGenusZero_insertEdge _ (by decide) mixedGenus _ _ (by decide +kernel)

-- Both directions of a bridge share the same face. Only the selected one moves.
example :
    let d : Graph.Dart twoEdges := (0, false)
    let k := twoEdgeRotation.faceNext d
    ∃ (lift : Graph.Dart twoEdges ↪ Graph.Dart (cornerGraph d k)) (tag : Bool),
      lift d = newCornerDart d k tag ∧ lift d.reverse = oldCornerDart d k d.reverse ∧
      (twoEdgeRotation.insertEdge d k).faceNext (lift d) = lift d.reverse ∧
      (twoEdgeRotation.insertEdge d k).faceNext (lift d.reverse) = lift d := by
  dsimp only
  obtain ⟨lift, ⟨tag, htag⟩, hold, _, hface⟩ :=
    twoEdgeRotation.exists_faceDartEmbedding_insertParallel (0, false)
  exact ⟨lift, tag, htag, hold _ (by decide), hface _, hface _⟩

-- A singleton face of a loop remains a singleton on its corresponding copy.
example :
    let d : Graph.Dart mixed := (2, false)
    let k := mixedRotation.faceNext d
    ∃ (lift : Graph.Dart mixed ↪ Graph.Dart (cornerGraph d k)) (tag : Bool),
      lift d = newCornerDart d k tag ∧
      (mixedRotation.insertEdge d k).faceNext (lift d) = lift d := by
  dsimp only
  obtain ⟨lift, ⟨tag, htag⟩, _, _, hface⟩ :=
    mixedRotation.exists_faceDartEmbedding_insertParallel (2, false)
  refine ⟨lift, tag, htag, (hface _).trans ?_⟩
  exact congrArg lift (by decide +kernel : mixedRotation.faceNext (2, false) = (2, false))

private def bridgeDirections : Fin 2 ↪ Graph.Dart mixed where
  toFun i := (0, decide (i = 1))
  inj' := by decide +kernel

-- The two selected directions on a single bridge acquire separate edge positions.
example : ∃ (H : Graph) (s : Graph.RotationSystem H) (lift : Graph.Dart mixed ↪ Graph.Dart H),
    s.NumericalGenusZero ∧ (lift (0, false)).1.val = 3 ∧ (lift (0, true)).1.val = 4 ∧
      s.faceNext (lift (0, false)) = lift (0, true) ∧
      s.faceNext (lift (0, true)) = lift (0, false) := by
  obtain ⟨H, s, lift, _, _, _, hz, _, hface, hindex⟩ :=
    mixedRotation.exists_copy_faceDarts (by decide) mixedGenus bridgeDirections
  exact ⟨H, s, lift, hz, hindex 0, hindex 1, hface (0, false), hface (0, true)⟩

-- Joining the two edge components preserves the separate loop and declared point.
example : (mixedRotation.insertEdge (0, false) (1, false)).NumericalGenusZero := by
  apply numericalGenusZero_insertEdge_of_not_sameComponent _ (by decide) mixedGenus
  change ¬ Graph.RotationCertificate.SameComponent mixed 0 2
  rw [← Graph.RotationCertificate.componentBool_eq_true_iff (by decide)]
  decide

example :
    Graph.RotationCertificate.SameComponent
      (cornerGraph (G := mixed) (0, false) (1, false)) 1 3 := by
  rw [← Graph.RotationCertificate.componentBool_eq_true_iff (by decide)]
  decide

-- The appended edge leaves the third component's face successor unchanged.
example : (mixedRotation.insertEdge (0, false) (1, false)).faceNext
    (oldCornerDart (G := mixed) (0, false) (1, false) (2, true)) =
      oldCornerDart (G := mixed) (0, false) (1, false) (mixedRotation.faceNext (2, true)) :=
  faceNext_insertEdge_old mixedRotation _ _ _ (by decide +kernel) (by decide +kernel)

end CslibFrontierTests.RotationCornerFaces
