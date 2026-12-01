/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

-- upstream: candidate

import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.Certificate
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.Primal.GeneralFaces
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Equality
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import CslibFrontier.Logics.Propositional.CSP.Boolean

/-! # Actual occurrence-indexed polygon regressions

The finite certificates below are kernel checked. They provide concrete incidence rotations;
none is an oracle premise of the arbitrary-size mathematical bridge.
-/

open Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.CSP
open Graph.RotationCertificate

namespace CSPPrimalRotationTests

private abbrev unary : CSP Unit ℕ := [⟨(), [2 ^ 100]⟩]
private abbrev unaryOccurrence : unary.Occurrence := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
private theorem unary_unique (o : unary.Occurrence) : o = unaryOccurrence := by
  rcases o with ⟨i, j⟩
  fin_cases i
  fin_cases j
  rfl
private noncomputable def unaryRotation : Graph.RotationSystem (incidenceGraph unary) :=
  decode _ ⟨[0, 1]⟩ (by decide)
private theorem unary_order : RespectsArgumentOrder unaryRotation :=
  (verifyArgumentOrder_eq_true_iff (by decide)).mp (by decide)

-- Sparse binary names never create unused graph vertices or ranges up to their magnitude.
example : polygonGraph unary = ⟨[0], [(0, 0)]⟩ := by decide
example : (polygonRotation unaryRotation).faceNext (polygonDart unaryOccurrence false) =
    polygonDart unaryOccurrence false := by
  rw [faceNext_polygonDart_false]
  exact congrArg (fun o => polygonDart o false) (unary_unique _)
example : (polygonRotation unaryRotation).faceNext (polygonDart unaryOccurrence true) =
    polygonDart unaryOccurrence true := by
  rw [faceNext_polygonDart_true]
  congr 1
  exact unary_unique _
example : (Quotient.mk _ (polygonDart unaryOccurrence false) :
    (polygonRotation unaryRotation).Face) ≠ Quotient.mk _ (polygonDart unaryOccurrence true) :=
  polygon_edge_faces_distinct unaryRotation unaryOccurrence
example : (polygonRotation unaryRotation).NumericalGenusZero :=
  (numericalGenusZero_polygon_iff unaryRotation unary_order).mpr
    ((verifyEuler_eq_true_iff (by decide)).mp (by decide))

-- The construction depends on actual scopes, regardless of a malformed declared arity.
example : ¬ CSP.WellFormed (fun _ : Unit => 2) unary := by decide

private abbrev repeated : CSP Unit ℕ := [⟨(), [7, 7, 7]⟩]
private noncomputable def repeatedRotation : Graph.RotationSystem (incidenceGraph repeated) :=
  decode _ ⟨[4, 3, 0, 5, 2, 1]⟩ (by decide)
private theorem repeated_order : RespectsArgumentOrder repeatedRotation :=
  (verifyArgumentOrder_eq_true_iff (by decide)).mp (by decide)

-- Three parallel incidence positions become three different listed loops.
example : (incidenceGraph repeated).edges = [(0, 1), (0, 1), (0, 1)] := by decide
example : polygonGraph repeated = ⟨[0], [(0, 0), (0, 0), (0, 0)]⟩ := by decide
example : polygonDart (F := repeated) ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ false ≠
    polygonDart (F := repeated) ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩ false := by decide
example : (polygonRotation repeatedRotation).NumericalGenusZero :=
  (numericalGenusZero_polygon_iff repeatedRotation repeated_order).mpr
    ((verifyEuler_eq_true_iff (by decide)).mp (by decide))

private abbrev identical : CSP Unit ℕ := [⟨(), [7]⟩, ⟨(), [7]⟩]
private noncomputable def identicalRotation : Graph.RotationSystem (incidenceGraph identical) :=
  decode _ ⟨[2, 1, 0, 3]⟩ (by decide)
private theorem identical_order : RespectsArgumentOrder identicalRotation :=
  (verifyArgumentOrder_eq_true_iff (by decide)).mp (by decide)

-- Identical records have distinct indexed black faces.
example : (Quotient.mk _ (polygonDart (F := identical) ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ false) :
    (polygonRotation identicalRotation).Face) ≠
      Quotient.mk _ (polygonDart (F := identical) ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ false) := by
  intro h
  have he := congrArg (polygonFaceEquiv identicalRotation identical_order (by decide)) h
  rw [polygonFaceEquiv_black, polygonFaceEquiv_black] at he
  exact (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj he)

-- Retaining the second row of a duplicate pair keeps its designated facial walk.
example : AdmitsScopeFaceDrawing ([⟨(), [7]⟩] : CSP Unit ℕ) := by
  have h := (admitsScopeFaceDrawing_iff_ordered_incidence identical).mpr
    ⟨identicalRotation, (verifyEuler_eq_true_iff (by decide)).mp (by decide), identical_order⟩
  exact h.of_sublist (.cons _ (.refl _))

private abbrev disconnected : CSP Unit ℕ := [⟨(), [7]⟩, ⟨(), [2 ^ 100]⟩]
private noncomputable def disconnectedRotation :
    Graph.RotationSystem (incidenceGraph disconnected) :=
  decode _ ⟨[0, 1, 2, 3]⟩ (by decide)
private theorem disconnected_order : RespectsArgumentOrder disconnectedRotation :=
  (verifyArgumentOrder_eq_true_iff (by decide)).mp (by decide)

example : polygonGraph disconnected = ⟨[0, 1], [(0, 0), (1, 1)]⟩ := by decide
example : (polygonRotation disconnectedRotation).NumericalGenusZero :=
  (numericalGenusZero_polygon_iff disconnectedRotation disconnected_order).mpr
    ((verifyEuler_eq_true_iff (by decide)).mp (by decide))
example : ¬ SameComponent (polygonGraph disconnected) 0 1 := by
  rw [← componentBool_eq_true_iff (by decide)]
  decide

-- The two unary face walks admit a connected witness on exactly the two variables.
example : ∃ (G : Graph) (D : Graph.PolygonalDrawing G) (hD : D.IsEmbedding),
    G.vertices = [0, 1] ∧ G.induced.Connected ∧
      Nonempty (ScopeFaceWalks disconnected hD.rotation) := by
  have h := (admitsScopeFaceDrawing_iff_ordered_incidence disconnected).mpr
    ⟨disconnectedRotation, (verifyEuler_eq_true_iff (by decide)).mp (by decide), disconnected_order⟩
  obtain ⟨G, D, hD, hV, hconn, _, hfaces⟩ := h.exists_connected_on_distinctVars (by decide)
  exact ⟨G, D, hD, hV, hconn, hfaces⟩

private abbrev emptyBody : CSP Unit ℕ := []
private noncomputable def emptyRotation : Graph.RotationSystem (incidenceGraph emptyBody) :=
  decode _ ⟨[]⟩ (by decide)
private theorem empty_order : RespectsArgumentOrder emptyRotation :=
  (verifyArgumentOrder_eq_true_iff (by decide)).mp (by decide)

example : polygonGraph emptyBody = ⟨[], []⟩ := by decide
example : AdmitsScopeFaceDrawing ([⟨(), []⟩] : CSP Unit ℕ) :=
  (admitsScopeFaceDrawing_iff_connected_or_noVars _).mpr (.inl (by decide))

example : (polygonRotation emptyRotation).NumericalGenusZero :=
  (numericalGenusZero_polygon_iff emptyRotation empty_order).mpr
    ((verifyEuler_eq_true_iff (by decide)).mp (by decide))

-- A nullary constraint has no face. The repeated arguments still have their own face darts.
private abbrev mixed : CSP Unit ℕ := [⟨(), [7, 7, 7]⟩, ⟨(), []⟩]
private noncomputable def mixedRotation : Graph.RotationSystem (incidenceGraph mixed) :=
  decode _ ⟨[4, 3, 0, 5, 2, 1]⟩ (by decide)
private theorem mixed_order : RespectsArgumentOrder mixedRotation :=
  (verifyArgumentOrder_eq_true_iff (by decide)).mp (by decide)

example : ∃ (D : Graph.PolygonalDrawing (polygonGraph mixed)) (hD : D.IsEmbedding),
    ∀ o : mixed.Occurrence, hD.rotation.faceNext (polygonDart o false) =
      polygonDart (argumentPermutation mixed o) false :=
  (exists_polygonal_scope_faces_iff mixed).mpr
    ⟨mixedRotation, (verifyEuler_eq_true_iff (by decide)).mp (by decide), mixed_order⟩

private abbrev toroidal : CSP Unit ℕ := [⟨(), [0, 1, 2]⟩, ⟨(), [0, 1, 2]⟩]
private abbrev toroidalCertificate : Graph.RotationCertificate :=
  ⟨[6, 3, 8, 5, 10, 1, 0, 9, 2, 11, 4, 7]⟩
private noncomputable def toroidalRotation : Graph.RotationSystem (incidenceGraph toroidal) :=
  decode _ toroidalCertificate (by decide)
private theorem toroidal_order : RespectsArgumentOrder toroidalRotation :=
  (verifyArgumentOrder_eq_true_iff (by decide)).mp (by decide)

-- The theorem preserves a non-spherical rotation; it does not manufacture planarity.
example : ¬ toroidalRotation.NumericalGenusZero := by
  unfold toroidalRotation
  rw [← verifyEuler_eq_true_iff (by decide)]
  decide
example : ¬ (polygonRotation toroidalRotation).NumericalGenusZero := by
  rw [numericalGenusZero_polygon_iff toroidalRotation toroidal_order,
    toroidalRotation, ← verifyEuler_eq_true_iff (by decide)]
  decide

private abbrev facialBody : CSP Bool ℕ := [⟨true, [0, 1]⟩, ⟨false, []⟩]
private abbrev auxiliaryGraph : Graph := ⟨[4, 9, 17, 23], [(4, 9), (17, 23)]⟩

private def auxiliaryRotation : Graph.RotationSystem auxiliaryGraph where
  rotate := Equiv.refl _
  sameCycle_iff := by decide +kernel

private def auxiliaryWalks : ScopeFaceWalks facialBody auxiliaryRotation where
  darts := ⟨fun o => (0, decide (o.2.val = 1)), by decide +kernel⟩
  vertex_eq_iff := by decide +kernel
  successor := by decide +kernel

-- The binary scope walks both sides of one bridge. The auxiliary edge and the
-- nullary scope have no designated darts. Variable labels differ from the graph labels.
example : ∃ r : Graph.RotationSystem (incidenceGraph facialBody),
    r.NumericalGenusZero ∧ RespectsArgumentOrder r := by
  have hG : ∀ v ∈ auxiliaryGraph.incidenceVertices, v ∈ auxiliaryGraph.vertices := by decide
  have hverify := verifyRotation_ofRotation auxiliaryRotation hG
  have hz : auxiliaryRotation.NumericalGenusZero :=
    decode_ofRotation auxiliaryRotation hG ▸
      (verifyEuler_eq_true_iff hverify).mp (by decide)
  obtain ⟨D, hD, hR⟩ := auxiliaryRotation.exists_polygonalDrawing hG hz
  have he : hD.rotation = auxiliaryRotation :=
    Graph.RotationSystem.ext_rotate (Equiv.ext (hD.realizes_rotation.rotate_eq hR))
  exact (admitsScopeFaceDrawing_iff_ordered_incidence facialBody).mp
    ⟨auxiliaryGraph, D, hD, hG, ⟨he.symm ▸ auxiliaryWalks⟩⟩

end CSPPrimalRotationTests
