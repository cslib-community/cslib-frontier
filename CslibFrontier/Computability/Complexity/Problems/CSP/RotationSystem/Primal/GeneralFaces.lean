/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.Primal.Recognition
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Points
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.FaceRestriction
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.ParallelFace
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Transport
import Mathlib.Data.List.NodupEquivFin

/-!
# Scope faces in an arbitrary polygonal drawing

Each constraint is represented by its cyclic walk in the face permutation. Distinct
occurrences use distinct oriented darts, so the two sides of an edge can lie on separate
designated faces, or on one face that walks the edge twice. Auxiliary vertices and edges
are allowed. A nullary constraint contributes no dart and needs no face.

The normalization copies each designated dart onto a separate edge, then discards all
auxiliary edges and transports the resulting rotation to the occurrence-indexed scope
graph. The scope graph can also be connected on exactly the occurring variables by
adding bridges at undesignated corners. These are original polygonal constructions.
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic.PL
open Graph.RotationSystem

variable {Rel V : Type} [DecidableEq V]

/-- An indexed facial representation of the nonempty scopes of a CSP.
Variable names may be relabeled injectively on the occurring variables. -/
structure ScopeFaceWalks (F : CSP Rel V) {G : Graph} (r : Graph.RotationSystem G) where
  /-- The forward boundary dart at each actual argument position. -/
  darts : F.Occurrence ↪ Graph.Dart G
  /-- Argument positions representing the same variable have the same boundary vertex. -/
  vertex_eq_iff : ∀ o p, (darts o).vertex = (darts p).vertex ↔ o.var = p.var
  /-- Each constraint's designated boundary follows its cyclic scope. -/
  successor : ∀ o, r.faceNext (darts o) = darts (argumentPermutation F o)

/-- A genus-zero facial representation induces an ordered genus-zero incidence rotation.
This allows shared and auxiliary edges in the facial representation. -/
theorem ScopeFaceWalks.exists_ordered_incidence_rotation {F : CSP Rel V} {G : Graph}
    {r : Graph.RotationSystem G} (walks : ScopeFaceWalks F r)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hr : r.NumericalGenusZero) :
    ∃ q : Graph.RotationSystem (incidenceGraph F),
      q.NumericalGenusZero ∧ RespectsArgumentOrder q := by
  let index := polygonEdgeEquiv F
  obtain ⟨H, s, lift, _, hlen, hH, hs, hvert, hnext, hindex⟩ :=
    r.exists_copy_faceDarts hG hr (index.symm.toEmbedding.trans walks.darts)
  let chosen (i : Fin (polygonGraph F).edges.length) := lift (walks.darts (index.symm i))
  obtain ⟨t, ht, hstep⟩ := s.exists_restrict_to_oriented_suffix hH hs chosen hlen hindex
  let K := orientedEdgeGraph chosen
  let e : Graph.Dart (polygonGraph F) ≃ Graph.Dart K :=
    (finCongr (show (polygonGraph F).edges.length = K.edges.length by
      simp [K, orientedEdgeGraph])).prodCongr (Equiv.refl Bool)
  have heDart (o : F.Occurrence) (b : Bool) :
      e (polygonDart o b) = orientedEdgeDart chosen (index o) b := rfl
  have hchosen (o : F.Occurrence) :
      s.faceNext (chosen (index o)) = chosen (index (argumentPermutation F o)) := by
    simpa only [chosen, Equiv.symm_apply_apply, walks.successor] using hnext (walks.darts o)
  have hVertex (o : F.Occurrence) : (chosen (index o)).vertex = (walks.darts o).vertex := by
    simpa only [chosen, Equiv.symm_apply_apply] using hvert (walks.darts o)
  have hReverse (o : F.Occurrence) :
      (chosen (index o)).reverse.vertex = (walks.darts (argumentPermutation F o)).vertex := by
    calc
      _ = (s.faceNext (chosen (index o))).vertex :=
        (s.mirror.vertex_rotate (chosen (index o)).reverse).symm
      _ = _ := (congrArg Graph.Dart.vertex (hchosen o)).trans (hVertex _)
  let endpoint (o : F.Occurrence) (b : Bool) := if b then argumentPermutation F o else o
  have hOrient (o : F.Occurrence) (b : Bool) :
      (e (polygonDart o b)).vertex = (walks.darts (endpoint o b)).vertex := by
    rw [heDart, vertex_orientedEdgeDart]
    cases b
    · exact hVertex o
    · exact hReverse o
  have hPolygon (o : F.Occurrence) (b : Bool) :
      (polygonDart o b).vertex = F.distinctVars.idxOf (endpoint o b).var := by
    cases b <;> exact vertex_polygonDart o _
  have hf (a b : Graph.Dart (polygonGraph F)) :
      (e a).vertex = (e b).vertex ↔ a.vertex = b.vertex := by
    obtain ⟨⟨o, tag⟩, rfl⟩ := (polygonDartEquiv F).surjective a
    obtain ⟨⟨p, bit⟩, rfl⟩ := (polygonDartEquiv F).surjective b
    simp only [polygonDartEquiv_apply, hOrient, hPolygon, walks.vertex_eq_iff]
    exact (List.idxOf_inj (CSP.mem_distinctVars.mpr (endpoint o tag).var_mem)).symm
  have hInv (a b : Graph.Dart K) : (e.symm a).vertex = (e.symm b).vertex ↔
      a.vertex = b.vertex := by
    simpa only [Equiv.apply_symm_apply] using (hf (e.symm a) (e.symm b)).symm
  have hrev (a : Graph.Dart K) : e.symm a.reverse = (e.symm a).reverse := rfl
  let t' := t.transport e.symm hInv
  have ht' : t'.NumericalGenusZero := t.numericalGenusZero_transport e.symm hInv hrev
    (orientedEdgeGraph_endpoints_declared chosen hH) polygon_endpoints_declared ht
  have horder (o : F.Occurrence) : t'.faceNext (polygonDart o false) =
      polygonDart (argumentPermutation F o) false := by
    have h := t.faceNext_transport e.symm hInv hrev (e (polygonDart o false))
    rw [Equiv.symm_apply_apply] at h
    rw [← h, heDart, hstep _ _ (hchosen o), ← heDart, Equiv.symm_apply_apply]
  obtain ⟨q, hq, heq⟩ := (exists_ordered_rotation_polygon_iff t').mpr horder
  exact ⟨q, (numericalGenusZero_polygon_iff q hq).mp (heq.symm ▸ ht'), hq⟩

private def ScopeFaceWalks.ofPolygon {F : CSP Rel V} {r : Graph.RotationSystem (polygonGraph F)}
    (horder : ∀ o : F.Occurrence, r.faceNext (polygonDart o false) =
      polygonDart (argumentPermutation F o) false) : ScopeFaceWalks F r := by
  have hinj : Function.Injective (fun o : F.Occurrence => polygonDart o false) := by
    intro o p h
    have hp : (o, false) = (p, false) := polygonDart_injective h
    exact congrArg Prod.fst hp
  refine ⟨⟨fun o => polygonDart o false, hinj⟩, ?_, horder⟩
  intro o p
  simp only [Function.Embedding.coeFn_mk, vertex_polygonDart, Bool.false_eq_true, ite_false]
  exact List.idxOf_inj (CSP.mem_distinctVars.mpr o.var_mem)

open Graph.RotationCertificate in
omit [DecidableEq V] in
private theorem ScopeFaceWalks.exists_connected {F : CSP Rel V} (root n : ℕ) {G : Graph}
    (r : Graph.RotationSystem G) (walks : ScopeFaceWalks F r)
    (hroot : root ∈ G.vertices)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hr : r.NumericalGenusZero)
    (hfree : ∀ v ∈ G.vertices, ∃ d : Graph.Dart G, d.vertex = v ∧ ∀ o, d ≠ walks.darts o)
    (hsize : G.vertices.toFinset.card - (G.componentVertexSet root).card = n) :
    ∃ (H : Graph) (s : Graph.RotationSystem H), H.vertices = G.vertices ∧ H.induced.Connected ∧
      (∀ v ∈ H.incidenceVertices, v ∈ H.vertices) ∧
      s.NumericalGenusZero ∧ Nonempty (ScopeFaceWalks F s) := by
  classical
  induction n using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  by_cases hall : ∀ v ∈ G.vertices, SameComponent G root v
  · exact ⟨G, r, rfl,
      { preconnected := fun a b => ((hall a.val a.property).symm.trans (hall b.val b.property)).2.2
        nonempty := ⟨⟨root, hroot⟩⟩ }, hG, hr, ⟨walks⟩⟩
  push Not at hall
  obtain ⟨v, hv, hunreachable⟩ := hall
  obtain ⟨h, hh, hnot⟩ := hfree root hroot
  obtain ⟨k, hk, knot⟩ := hfree v hv
  let K := cornerGraph h k
  have hvertices : K.vertices = G.vertices := rfl
  let lift : Graph.Dart G ↪ Graph.Dart K :=
    ⟨oldCornerDart h k, fun _ _ he =>
      Option.some.inj (Option.some.inj ((cornerDartEquiv h k).symm.injective he))⟩
  have hvert (d : Graph.Dart G) : (lift d).vertex = d.vertex := vertex_oldCornerDart h k d
  let s := r.insertEdge h k
  let next : ScopeFaceWalks F s :=
    { darts := walks.darts.trans lift
      vertex_eq_iff := fun x y => by
        change (lift (walks.darts x)).vertex = (lift (walks.darts y)).vertex ↔ x.var = y.var
        rw [hvert, hvert, walks.vertex_eq_iff]
      successor := fun o => by
        change s.faceNext (lift (walks.darts o)) = lift (walks.darts (argumentPermutation F o))
        have hsuccessor := walks.successor o
        exact (faceNext_insertEdge_old r h k (walks.darts o)
          (by rw [hsuccessor]; exact (hnot _).symm)
          (by rw [hsuccessor]; exact (knot _).symm)).trans (congrArg lift hsuccessor) }
  have hK := cornerGraph_endpoints_declared h k hG
  have hgen := r.numericalGenusZero_insertEdge_of_not_sameComponent hG hr h k
    (by simpa only [hh, hk] using hunreachable)
  have hfree' (x : ℕ) (hx : x ∈ K.vertices) :
      ∃ d : Graph.Dart K, d.vertex = x ∧ ∀ o, d ≠ next.darts o := by
    obtain ⟨d, hd, hneq⟩ := hfree x (hvertices ▸ hx)
    exact ⟨lift d, (hvert d).trans hd, fun o he => hneq o (lift.injective he)⟩
  have hsubset : G.componentVertexSet root ⊆ K.componentVertexSet root := by
    intro x hx
    simp only [Graph.componentVertexSet, Finset.mem_filter, List.mem_toFinset] at hx ⊢
    exact ⟨hvertices.symm ▸ hx.1, sameComponent_cornerGraph_of_old h k hx.2⟩
  have hstrict : (G.componentVertexSet root).card < (K.componentVertexSet root).card := by
    apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsubset).mpr ⟨v, ?_, ?_⟩)
    · simp only [Graph.componentVertexSet, Finset.mem_filter, List.mem_toFinset]
      refine ⟨hvertices.symm ▸ hv, ?_⟩
      exact (sameComponent_cornerGraph_iff_join h k (hh.symm ▸ hroot) (hk.symm ▸ hv) _ _).mpr
        (.inr (.inl ⟨hh.symm ▸ SameComponent.refl hroot, hk.symm ▸ SameComponent.refl hv⟩))
    · simp only [Graph.componentVertexSet, Finset.mem_filter, List.mem_toFinset,
        hv, true_and]
      exact hunreachable
  have hle : (K.componentVertexSet root).card ≤ G.vertices.toFinset.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hsmaller : K.vertices.toFinset.card - (K.componentVertexSet root).card < n := by
    rw [hvertices]
    omega
  obtain ⟨H, t, hverts, hconn, hdecl, hz, hw⟩ :=
    ih _ hsmaller s next (hvertices.symm ▸ hroot) hK hgen hfree' rfl
  exact ⟨H, t, hverts.trans hvertices, hconn, hdecl, hz, hw⟩

/-- A polygonal drawing of a listed graph realizes the nonempty scopes as designated face
walks. The face permutation is read from the drawing itself. -/
@[expose] def AdmitsScopeFaceDrawing (F : CSP Rel V) : Prop :=
  ∃ (G : Graph) (D : Graph.PolygonalDrawing G) (hD : D.IsEmbedding),
    (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ∧ Nonempty (ScopeFaceWalks F hD.rotation)

omit [DecidableEq V] in
/-- Keeping a sublist of constraint rows preserves their designated scope-face walks.
Every retained row keeps its complete cyclic argument order. -/
theorem AdmitsScopeFaceDrawing.of_sublist {A F : CSP Rel V} (h : AdmitsScopeFaceDrawing F)
    (hsub : A.Sublist F) : AdmitsScopeFaceDrawing A := by
  obtain ⟨G, D, hD, hG, ⟨walks⟩⟩ := h
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  have hscope (i : Fin A.length) : A[i.val].scope = F[(f i).val].scope :=
    congrArg Constraint.scope (hf i)
  let lift : A.Occurrence ↪ F.Occurrence :=
    ⟨fun o => ⟨f o.1, Fin.cast (congrArg List.length (hscope o.1)) o.2⟩, by
      rintro ⟨i, a⟩ ⟨j, b⟩ he
      obtain rfl : i = j := f.injective (congrArg Sigma.fst he)
      exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun o : F.Occurrence => o.2.val) he))⟩
  have hvar (o : A.Occurrence) : (lift o).var = o.var := by
    have get_cast {xs ys : List V} (he : xs = ys) (i : Fin xs.length) :
        ys.get (Fin.cast (congrArg List.length he) i) = xs.get i := by
      subst ys
      rfl
    exact get_cast (hscope o.1) o.2
  have hsucc (o : A.Occurrence) :
      argumentPermutation F (lift o) = lift (argumentPermutation A o) := by
    let e := congrArg List.length (hscope o.1)
    change (⟨f o.1, finRotate _ (Fin.cast e o.2)⟩ : F.Occurrence) =
      ⟨f o.1, Fin.cast e (finRotate _ o.2)⟩
    apply congrArg (Sigma.mk (f o.1))
    apply Fin.ext
    simp only [val_finRotate, Fin.val_cast, e]
  refine ⟨G, D, hD, hG, ⟨⟨lift.trans walks.darts, ?_, ?_⟩⟩⟩
  · intro o p
    change (walks.darts (lift o)).vertex = (walks.darts (lift p)).vertex ↔ _
    rw [walks.vertex_eq_iff, hvar, hvar]
  · intro o
    change hD.rotation.faceNext (walks.darts (lift o)) =
      walks.darts (lift (argumentPermutation A o))
    rw [walks.successor, hsucc]

/-- The arbitrary polygonal facial representation and the ordered incidence rotation
represent the same inputs. -/
theorem admitsScopeFaceDrawing_iff_ordered_incidence (F : CSP Rel V) :
    AdmitsScopeFaceDrawing F ↔
    ∃ r : Graph.RotationSystem (incidenceGraph F),
      r.NumericalGenusZero ∧ RespectsArgumentOrder r := by
  constructor
  · rintro ⟨G, D, hD, hG, ⟨walks⟩⟩
    exact walks.exists_ordered_incidence_rotation hG
      (hD.numericalGenusZero hG hD.realizes_rotation)
  · intro hr
    obtain ⟨D, hD, horder⟩ := (exists_polygonal_scope_faces_iff F).mpr hr
    exact ⟨polygonGraph F, D, hD, polygon_endpoints_declared, ⟨ScopeFaceWalks.ofPolygon horder⟩⟩

/-- With at least one occurring variable, a scope-face drawing has a connected witness
whose vertices are exactly the dense occurring variables. The designated walks retain
each indexed constraint's scope, including repeated variables. -/
theorem AdmitsScopeFaceDrawing.exists_connected_on_distinctVars {F : CSP Rel V}
    (h : AdmitsScopeFaceDrawing F) (hvars : 0 < F.numVars) :
    ∃ (G : Graph) (D : Graph.PolygonalDrawing G) (hD : D.IsEmbedding),
      G.vertices = List.range F.numVars ∧ G.induced.Connected ∧
      (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ∧ Nonempty (ScopeFaceWalks F hD.rotation) := by
  obtain ⟨D, hD, horder⟩ := (exists_polygonal_scope_faces_iff F).mpr
    ((admitsScopeFaceDrawing_iff_ordered_incidence F).mp h)
  have hz := hD.numericalGenusZero polygon_endpoints_declared hD.realizes_rotation
  let walks := ScopeFaceWalks.ofPolygon horder
  have hfree (v : ℕ) (hv : v ∈ (polygonGraph F).vertices) :
      ∃ d : Graph.Dart (polygonGraph F), d.vertex = v ∧ ∀ o, d ≠ walks.darts o := by
    obtain ⟨o, ho⟩ := exists_occurrence_dense (F := F) v (List.mem_range.mp hv)
    refine ⟨polygonDart ((argumentPermutation F).symm o) true, ?_, ?_⟩
    · simp only [vertex_polygonDart, ↓reduceIte]
      change F.distinctVars.idxOf ((argumentPermutation F) ((argumentPermutation F).symm o)).var = v
      simpa only [Equiv.apply_symm_apply] using ho
    · intro p he
      exact Bool.noConfusion (congrArg Prod.snd he : true = false)
  obtain ⟨G, s, hverts, hconn, hG, hs, ⟨hw⟩⟩ :=
    walks.exists_connected 0 _ _ (List.mem_range.mpr hvars) polygon_endpoints_declared hz hfree rfl
  obtain ⟨E, hE, hR⟩ := s.exists_polygonalDrawing hG hs
  have he : s = hE.rotation :=
    ext_rotate (Equiv.ext (hR.rotate_eq hE.realizes_rotation))
  exact ⟨G, E, hE, hverts, hconn, hG, ⟨he ▸ hw⟩⟩

/-- With no occurring variables, every scope is nullary and the empty drawing suffices.
This is a statement about the drawing alone. Satisfiability still checks every row. -/
private theorem admitsScopeFaceDrawing_of_numVars_eq_zero {F : CSP Rel V} (h : F.numVars = 0) :
    AdmitsScopeFaceDrawing F := by
  have noOccurrence (o : F.Occurrence) : False := by
    have hpos : 0 < F.numVars :=
      Finset.card_pos.mpr ⟨o.var, List.mem_toFinset.mpr o.var_mem⟩
    omega
  refine ⟨⟨[], []⟩, Graph.PolygonalDrawing.points [],
    Graph.PolygonalDrawing.points_isEmbedding [], ?_, ⟨?_⟩⟩
  · simp [Graph.incidenceVertices]
  · exact ⟨⟨fun o => (noOccurrence o).elim, fun o => (noOccurrence o).elim⟩,
      fun o => (noOccurrence o).elim, fun o => (noOccurrence o).elim⟩

/-- Scope-face planarity can use a connected drawing on exactly the occurring variables.
If every scope is nullary, the empty drawing suffices under the convention that nullary
rows require no designated face. -/
theorem admitsScopeFaceDrawing_iff_connected_or_noVars (F : CSP Rel V) :
    AdmitsScopeFaceDrawing F ↔ F.numVars = 0 ∨
      ∃ (G : Graph) (D : Graph.PolygonalDrawing G) (hD : D.IsEmbedding),
        G.vertices = List.range F.numVars ∧ G.induced.Connected ∧
        (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ∧ Nonempty (ScopeFaceWalks F hD.rotation) := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos F.numVars with hzero | hpos
    · exact Or.inl hzero
    · exact Or.inr (h.exists_connected_on_distinctVars hpos)
  · rintro (hzero | ⟨G, D, hD, _, _, hG, hwalks⟩)
    · exact admitsScopeFaceDrawing_of_numVars_eq_zero hzero
    · exact ⟨G, D, hD, hG, hwalks⟩

end Cslib.Complexity.CSP
