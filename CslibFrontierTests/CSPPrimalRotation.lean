/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

-- upstream: candidate

import CslibFrontier.Computability.Complexity.Problems.CSP.PlanarSAT
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.Certificate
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
      Nonempty (PositiveConstraint disconnected ↪ hD.rotation.Face) := by
  have h := (admitsScopeFaceDrawing_iff_ordered_incidence disconnected).mpr
    ⟨disconnectedRotation, (verifyEuler_eq_true_iff (by decide)).mp (by decide), disconnected_order⟩
  rcases (admitsScopeFaceDrawing_iff_connected_or_noVars disconnected).mp h with
    hzero | ⟨G, D, hD, hV, hconn, _, ⟨walks⟩⟩
  · exact ((by decide : disconnected.numVars ≠ 0) hzero).elim
  · exact ⟨G, D, hD, hV, hconn, ⟨walks.faceEmbedding⟩⟩

-- The two scopes have distinct regions and marked sides even with an unused declared variable.
example : ∃ (G : Graph) (D : G.ContinuousDrawing) (_ : D.IsEmbedding),
    G.induced.Connected ∧
      Nonempty (↥({0, 7, 2 ^ 100} : Finset ℕ) ≃ G.vertices.toFinset) ∧
      ∃ (cuts : D.DiskCuts) (walks : ContinuousScopeFaceWalks disconnected cuts)
        (regions : walks.ComplementFaces) (mark : Fin G.edges.length → unitInterval),
        (regions.faces ⟨⟨0, by decide⟩, by decide⟩).val ≠
          (regions.faces ⟨⟨1, by decide⟩, by decide⟩).val ∧
        Nonempty (walks.MarkedBoundarySides regions mark) := by
  have hpoly := (admitsScopeFaceDrawing_iff_ordered_incidence disconnected).mpr
    ⟨disconnectedRotation, (verifyEuler_eq_true_iff (by decide)).mp (by decide), disconnected_order⟩
  have h := (admitsContinuousScopeFaceDrawing_iff disconnected).mpr hpoly
  have cover : ∀ v ∈ disconnected.vars, v ∈ ({0, 7, 2 ^ 100} : Finset ℕ) := by decide
  obtain ⟨w⟩ := (admitsContinuousScopeFaceDrawing_iff_declared disconnected cover).mp h
  have hE : w.graph.edges ≠ [] := by
    intro hnil
    let o : disconnected.Occurrence := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
    simpa only [hnil, List.length_nil, Nat.not_lt_zero] using (w.walks.darts o).1.isLt
  obtain ⟨mark, _, sides⟩ := w.markedSides hE
  refine ⟨w.graph, w.drawing, w.embedding, w.connected (by decide), ⟨w.names⟩,
    w.cuts, w.walks, w.regions, mark, ?_, sides⟩
  intro he
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Subtype.val (w.regions.faces.injective
    (Subtype.ext he)))

private abbrev emptyBody : CSP Unit ℕ := []
private noncomputable def emptyRotation : Graph.RotationSystem (incidenceGraph emptyBody) :=
  decode _ ⟨[]⟩ (by decide)
private theorem empty_order : RespectsArgumentOrder emptyRotation :=
  (verifyArgumentOrder_eq_true_iff (by decide)).mp (by decide)

example : polygonGraph emptyBody = ⟨[], []⟩ := by decide

private abbrev nullaryBody : CSP Unit ℕ := [⟨(), []⟩]

-- The native characterization permits the empty drawing and still evaluates the nullary row.
example : ∃ w : DeclaredContinuousScopeFaceDrawing nullaryBody ∅,
    w.graph.vertices = [] ∧ w.graph.edges = [] ∧
    nullaryBody ∈ OrderedPolygonalCSPSAT (fun _ => 0) (fun _ _ => true) ∧
    nullaryBody ∉ OrderedPolygonalCSPSAT (fun _ => 0) (fun _ _ => false) := by
  have hp : AdmitsScopeFaceDrawing nullaryBody :=
    (admitsScopeFaceDrawing_iff_connected_or_noVars _).mpr (.inl (by decide))
  have hv : nullaryBody.vars.toFinset = ∅ := by simp [CSP.vars]
  have hcover : ∀ v ∈ nullaryBody.vars, v ∈ (∅ : Finset ℕ) := by simp [CSP.vars]
  obtain ⟨w⟩ := (admitsContinuousScopeFaceDrawing_iff_declared nullaryBody hcover).mp
    ((admitsContinuousScopeFaceDrawing_iff nullaryBody).mpr hp)
  have hvertices : w.graph.vertices = [] :=
    (List.toFinset_eq_empty_iff _).mp (Finset.card_eq_zero.mp
      (by simpa using (Fintype.card_congr w.names).symm))
  refine ⟨w, hvertices, ?_, ?_, ?_⟩
  · by_contra he
    let d : w.graph.Dart := (⟨0, List.length_pos_iff.mpr he⟩, false)
    have hd := Graph.RotationSystem.vertex_mem w.endpoints_declared d
    simp only [hvertices, List.not_mem_nil] at hd
  · apply (OrderedPolygonalCSPSAT.mem_iff_continuousScopeFaceDrawing _ _ _).mpr
    exact ⟨hv.symm ▸ ⟨w⟩, by decide, fun _ => false, by decide⟩
  · intro h
    obtain ⟨_, _, σ, hσ⟩ := (OrderedPolygonalCSPSAT.mem_iff_continuousScopeFaceDrawing _ _ _).mp h
    simp [CSP.eval, Constraint.eval] at hσ

-- A singleton declaration also works when even its only variable has no occurrences.
example : ∃ w : DeclaredContinuousScopeFaceDrawing emptyBody {7}, w.graph.induced.Connected := by
  have h : AdmitsScopeFaceDrawing emptyBody :=
    (admitsScopeFaceDrawing_iff_connected_or_noVars _).mpr (.inl (by decide))
  have cover : ∀ v ∈ emptyBody.vars, v ∈ ({7} : Finset ℕ) := by simp [CSP.vars]
  obtain ⟨w⟩ := (admitsContinuousScopeFaceDrawing_iff_declared emptyBody cover).mp
    ((admitsContinuousScopeFaceDrawing_iff emptyBody).mpr h)
  exact ⟨w, w.connected (by decide)⟩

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

private theorem mixed_continuous : AdmitsContinuousScopeFaceDrawing mixed :=
  (admitsContinuousScopeFaceDrawing_iff mixed).mpr
    ((admitsScopeFaceDrawing_iff_ordered_incidence mixed).mpr
      ⟨mixedRotation, (verifyEuler_eq_true_iff (by decide)).mp (by decide), mixed_order⟩)

-- The opposite turn convention retains the three indexed positions of the ternary scope.
example : ∃ (G : Graph) (D : G.ContinuousDrawing) (_ : D.IsEmbedding)
    (cuts : D.DiskCuts) (darts : mixed.Occurrence ↪ G.Dart),
    ∀ o, cuts.IsCounterclockwiseTurn (darts (argumentPermutation mixed o)).reverse
      (darts o).reverse := by
  obtain ⟨G, D, hD, _, cuts, darts, _, turns⟩ :=
    (admitsContinuousScopeFaceDrawing_iff_reverse_turns mixed).mp mixed_continuous
  exact ⟨G, D, hD, cuts, darts, turns⟩

-- Three repeated positions share a vertex. The declaration also includes unused variable 8.
example : ∃ (G : Graph) (D : G.ContinuousDrawing) (_ : D.IsEmbedding),
    G.induced.Connected ∧ G.vertices.toFinset.card = 2 ∧
    ∃ (cuts : D.DiskCuts) (walks : ContinuousScopeFaceWalks mixed cuts),
      Nonempty walks.ComplementFaces ∧ ∀ o p, (walks.darts o).vertex = (walks.darts p).vertex := by
  have cover : ∀ v ∈ mixed.vars, v ∈ ({7, 8} : Finset ℕ) := by simp [CSP.vars]
  obtain ⟨w⟩ := (admitsContinuousScopeFaceDrawing_iff_declared mixed cover).mp mixed_continuous
  refine ⟨w.graph, w.drawing, w.embedding, w.connected (by decide), ?_, w.cuts, w.walks,
    ⟨w.regions⟩, fun o p => (w.walks.vertex_eq_iff o p).mpr ?_⟩
  · simpa using (Fintype.card_congr w.names).symm
  · have ho := o.var_mem
    have hp := p.var_mem
    simp [CSP.vars] at ho hp
    exact ho.trans hp.symm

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
example : facialBody ∈ OrderedPolygonalCSPSAT (fun b => if b then 2 else 0) (fun _ _ => true) := by
  have hG : ∀ v ∈ auxiliaryGraph.incidenceVertices, v ∈ auxiliaryGraph.vertices := by decide
  have hverify := verifyRotation_ofRotation auxiliaryRotation hG
  have hz : auxiliaryRotation.NumericalGenusZero :=
    decode_ofRotation auxiliaryRotation hG ▸
      (verifyEuler_eq_true_iff hverify).mp (by decide)
  obtain ⟨D, hD, hR⟩ := auxiliaryRotation.exists_polygonalDrawing hG hz
  have he : hD.rotation = auxiliaryRotation :=
    Graph.RotationSystem.ext_rotate (Equiv.ext (hD.realizes_rotation.rotate_eq hR))
  exact (OrderedPolygonalCSPSAT.mem_iff_scopeFaceDrawing _ _ _).mpr
    ⟨⟨auxiliaryGraph, D, hD, hG, ⟨he.symm ▸ auxiliaryWalks⟩⟩,
      by decide, fun _ => false, by decide⟩

end CSPPrimalRotationTests
