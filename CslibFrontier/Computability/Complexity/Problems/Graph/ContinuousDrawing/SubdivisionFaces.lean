/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexSectors
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
public import CslibFrontier.Foundations.GroupTheory.Perm.Doubled
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder

/-!
# Face walks through subdivision vertices

One original directed edge is replaced by two consecutive directed pieces.
Clockwise agreement at the original endpoints identifies the first piece of
the next edge after the second piece of the current edge.
-/

public section

namespace Cslib.Complexity.Graph

/-- The first and second darts traversed along an original directed edge in the subdivision.
The piece stored under the same Boolean tag as the original dart starts at its old endpoint. -/
@[expose] def subdivisionFaceDartEquiv {G H : Graph}
    (edge : (Fin G.edges.length × Bool) ≃ Fin H.edges.length) : G.Dart × Bool ≃ H.Dart where
  toFun := fun (dart, second) =>
    if second then Dart.reverse (G := H) (edge dart.reverse, dart.reverse.2)
    else (edge dart, dart.2)
  invFun := fun (e, side) =>
    let (original, firstSide) := edge.symm e
    ((original, side), firstSide != side)
  left_inv := by
    rintro ⟨⟨e, a⟩, b⟩
    cases a <;> cases b <;> simp [Dart.reverse]
  right_inv := by
    rintro ⟨e, b⟩
    obtain ⟨⟨d, a⟩, rfl⟩ := edge.surjective e
    cases a <;> cases b <;> simp [Dart.reverse]

/-- The first piece starts at the old endpoint. The second starts at the subdivision point. -/
theorem subdivisionFaceDartEquiv_vertex {G H : Graph}
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (vertex : ({v // v ∈ G.vertices} ⊕ Fin G.edges.length) ↪ ℕ)
    (edge : (Fin G.edges.length × Bool) ≃ Fin H.edges.length)
    (hends : ∀ (e : Fin G.edges.length) (b c : Bool),
      H.edgeEndpoint (edge (e, b)) c =
        vertex (if b = c then .inl ⟨G.edgeEndpoint e c,
          RotationSystem.vertex_mem hG (e, c)⟩ else .inr e))
    (d : G.Dart) (second : Bool) :
    (subdivisionFaceDartEquiv edge (d, second)).vertex =
      vertex (if second then .inr d.1 else .inl ⟨d.vertex, RotationSystem.vertex_mem hG d⟩) := by
  rcases d with ⟨e, b⟩
  cases second <;> cases b <;> simp [subdivisionFaceDartEquiv, Dart.vertex, Dart.reverse, hends]

/-- Reversing the first piece traverses the second piece of the reversed original dart. -/
theorem subdivisionFaceDartEquiv_reverse_first {G H : Graph}
    (edge : (Fin G.edges.length × Bool) ≃ Fin H.edges.length) (d : G.Dart) :
    (subdivisionFaceDartEquiv edge (d, false)).reverse =
      subdivisionFaceDartEquiv edge (d.reverse, true) := by
  change _ = (Dart.reverse (G := H) (edge d.reverse.reverse, d.reverse.reverse.2))
  rw [Dart.reverse_reverse]
  rfl

namespace ContinuousDrawing.DiskCuts

variable {G H : Graph} {D : ContinuousDrawing G} {P : ContinuousDrawing H}

/-- Matching contact points in a continuous subdivision preserve the sectors at the old
vertices and conjugate the face successor to the original with each dart doubled. -/
theorem faceNext_and_vertexSector_subdivision {Q : D.DiskCuts} {R : P.DiskCuts}
    {r : RotationSystem G} {s : RotationSystem H}
    (hQ : Q.ClockwiseOrder r) (hR : R.ClockwiseOrder s)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (vertex : ({v // v ∈ G.vertices} ⊕ Fin G.edges.length) ↪ ℕ)
    (edge : (Fin G.edges.length × Bool) ≃ Fin H.edges.length)
    (hends : ∀ (e : Fin G.edges.length) (b c : Bool),
      H.edgeEndpoint (edge (e, b)) c =
        vertex (if b = c then .inl ⟨G.edgeEndpoint e c,
          RotationSystem.vertex_mem hG (e, c)⟩ else .inr e))
    (hpoint : ∀ v : {v // v ∈ G.vertices}, P.vertex (vertex (.inl v)) = D.vertex v.val)
    (hcontact : ∀ d : G.Dart, Q.contact d = R.contact (edge (d.1, d.2), d.2)) :
    (Function.Semiconj (subdivisionFaceDartEquiv edge)
      (Equiv.Perm.doubled r.faceNext) s.faceNext) ∧
    ∀ d θ, R.InVertexSector s (subdivisionFaceDartEquiv edge (d, false)) θ ↔
      Q.InVertexSector r d θ := by
  let outer (d : G.Dart) : H.Dart := (edge d, d.2)
  let old (d : G.Dart) := vertex (.inl ⟨d.vertex, RotationSystem.vertex_mem hG d⟩)
  let mid (e : Fin G.edges.length) := vertex (.inr e)
  have hinj : Function.Injective outer := fun _ _ he => edge.injective (congrArg Prod.fst he)
  have hout (d : G.Dart) : (outer d).vertex = old d := by
    exact subdivisionFaceDartEquiv_vertex hG vertex edge hends d false
  have hmid (d : G.Dart) : (outer d).reverse.vertex = mid d.1 := by
    change (subdivisionFaceDartEquiv edge (d, false)).reverse.vertex = _
    rw [subdivisionFaceDartEquiv_reverse_first]
    exact subdivisionFaceDartEquiv_vertex hG vertex edge hends d.reverse true
  have hfiber (d e : G.Dart) : (outer d).vertex = (outer e).vertex ↔ d.vertex = e.vertex := by
    rw [hout, hout]
    exact ⟨fun he => congrArg Subtype.val (Sum.inl.inj (vertex.injective he)),
      fun he => congrArg (fun v : {v // v ∈ G.vertices} => vertex (.inl v)) (Subtype.ext he)⟩
  have hdir (d : G.Dart) : R.direction (outer d) = Q.direction d := by
    unfold direction
    rw [hout, ← hcontact d]
    rw [show P.vertex (old d) = D.vertex d.vertex from
      hpoint ⟨d.vertex, RotationSystem.vertex_mem hG d⟩]
  have houterCover (d : G.Dart) (x : H.Dart) (hx : x.vertex = (outer d).vertex) :
      ∃ e, outer e = x := by
    obtain ⟨i, c⟩ := x
    obtain ⟨⟨e, b⟩, rfl⟩ := edge.surjective i
    by_cases hbc : b = c
    · subst c
      exact ⟨(e, b), rfl⟩
    · change H.edgeEndpoint (edge (e, b)) c = (outer d).vertex at hx
      rw [hends, ite_eq_right hbc, hout] at hx
      exact (Sum.inr_ne_inl (vertex.injective hx)).elim
  have hmiddleCover (d : G.Dart) (x : H.Dart) (hx : x.vertex = mid d.1) :
      x = (outer d).reverse ∨ x = (outer d.reverse).reverse := by
    obtain ⟨i, c⟩ := x
    obtain ⟨⟨e, b⟩, rfl⟩ := edge.surjective i
    change H.edgeEndpoint (edge (e, b)) c = mid d.1 at hx
    rw [hends] at hx
    by_cases hbc : b = c
    · rw [ite_eq_left hbc] at hx
      exact (Sum.inl_ne_inr (vertex.injective hx)).elim
    · rw [ite_eq_right hbc] at hx
      have he := Sum.inr.inj (vertex.injective hx)
      subst e
      obtain ⟨e, a⟩ := d
      cases a <;> cases b <;> cases c <;> simp_all [outer, Dart.reverse]
  have horot (d : G.Dart) : s.rotate (outer d) = outer (r.rotate d) := by
    have hvertex := r.vertex_rotate d
    by_cases hfix : r.rotate d = d
    · rw [hfix]
      obtain ⟨e, he⟩ := houterCover d (s.rotate (outer d)) (s.vertex_rotate (outer d))
      have hed : e.vertex = d.vertex :=
        (hfiber e d).mp ((congrArg Dart.vertex he).trans (s.vertex_rotate _))
      rw [← he, ((r.sameCycle_iff d e).mpr hed.symm).eq_of_left hfix]
    · have hds : outer d ≠ outer (r.rotate d) := fun he => hfix (hinj he.symm)
      apply (s.rotate_eq_iff_no_intermediate _ _ ((hfiber _ _).mpr hvertex.symm) hds).mpr
      intro x hx hxd hxr hinter
      obtain ⟨b, rfl⟩ := houterCover d x hx
      have hb := (hfiber b d).mp hx
      have hbd : b ≠ d := fun he => hxd (congrArg outer he)
      have hbr : b ≠ r.rotate d := fun he => hxr (congrArg outer he)
      have hangle := (hR _ _ _ hx.symm (hx.trans ((hfiber _ _).mpr hvertex.symm))
        hxd.symm hxr hds).mpr hinter
      rw [hdir, hdir, hdir] at hangle
      have hmem := (hQ _ _ _ hb.symm (hb.trans hvertex.symm) hbd.symm hbr (Ne.symm hfix)).mp hangle
      exact (r.rotate_eq_iff_no_intermediate d (r.rotate d) hvertex.symm (Ne.symm hfix)).mp rfl
        b hb hbd hbr hmem
  have hswap (d : G.Dart) : s.rotate (outer d).reverse = (outer d.reverse).reverse := by
    have hother : (outer d.reverse).reverse ≠ (outer d).reverse :=
      fun he => d.reverse_ne (hinj ((Dart.reversal H).injective he))
    have hsame : (outer d).reverse.vertex = (outer d.reverse).reverse.vertex := by
      rw [hmid, hmid]
      rfl
    have hmov : s.rotate (outer d).reverse ≠ (outer d).reverse := fun he =>
      hother (((s.sameCycle_iff _ _).mpr hsame).eq_of_left he).symm
    exact ((hmiddleCover d _ ((s.vertex_rotate _).trans (hmid d))).resolve_left hmov)
  refine ⟨?_, fun d θ => ?_⟩
  · rintro ⟨d, b⟩
    cases b
    · change (outer d.reverse).reverse = s.rotate.symm (outer d).reverse
      apply s.rotate.injective
      rw [hswap, Dart.reverse_reverse, s.rotate.apply_symm_apply]
    · change outer (r.rotate.symm d.reverse) = s.rotate.symm ((outer d.reverse).reverse.reverse)
      rw [Dart.reverse_reverse]
      apply s.rotate.injective
      rw [horot, r.rotate.apply_symm_apply, s.rotate.apply_symm_apply]
  · change R.InVertexSector s (outer d) θ ↔ Q.InVertexSector r d θ
    simp only [InVertexSector, horot, hdir, hinj.eq_iff]

end ContinuousDrawing.DiskCuts
end Cslib.Complexity.Graph
