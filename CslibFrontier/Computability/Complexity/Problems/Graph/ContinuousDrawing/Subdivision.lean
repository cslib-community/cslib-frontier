/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/


module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Numbering
import CslibFrontier.Foundations.Topology.FirstContact
import Mathlib.Topology.Subpath

/-!
# Subdividing the edges of a continuous embedding

Each marked interior point becomes a degree-two vertex. The two new edge
occurrences trace the subpaths of the old edge and preserve the drawing support.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Set

variable {G : Graph} {D : ContinuousDrawing G}

/-- Split every embedded edge at a prescribed interior parameter. The two indexed pieces
retain the traversal direction, also when the original edge is a loop. The new embedding
has exactly the old support. -/
theorem IsEmbedding.exists_subdivide_edges (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (m : Fin G.edges.length → unitInterval) (hm : ∀ e, m e ∈ Ioo 0 1) :
    ∃ (H : Graph) (P : ContinuousDrawing H)
      (vertex : ({v // v ∈ G.vertices} ⊕ Fin G.edges.length) ↪ ℕ)
      (edge : (Fin G.edges.length × Bool) ≃ Fin H.edges.length),
      P.IsEmbedding ∧ (∀ v ∈ H.incidenceVertices, v ∈ H.vertices) ∧
      range vertex = {v | v ∈ H.vertices} ∧
      (∀ (e : Fin G.edges.length) (b c : Bool),
        H.edgeEndpoint (edge (e, b)) c =
          vertex (if b = c then .inl ⟨G.edgeEndpoint e c,
            RotationSystem.vertex_mem hG (e, c)⟩ else .inr e)) ∧
      (∀ v : {v // v ∈ G.vertices}, P.vertex (vertex (.inl v)) = D.vertex v.val) ∧
      (∀ e, P.vertex (vertex (.inr e)) = D.route e (m e)) ∧
      (∀ e (b : Bool) (t : unitInterval), P.route (edge (e, b)) t =
        D.route e (Icc.convexComb (if b then m e else 0) (if b then 1 else m e) t)) ∧
      P.support = D.support := by
  let V := {v // v ∈ G.vertices} ⊕ Fin G.edges.length
  let E := Fin G.edges.length × Bool
  let x : V → ℂ := Sum.elim (fun v => D.vertex v.val) (fun e => D.route e (m e))
  let ends (e : E) (c : Bool) : V :=
    if e.2 = c then .inl ⟨G.edgeEndpoint e.1 c,
      RotationSystem.vertex_mem hG (e.1, c)⟩ else .inr e.1
  let a (e : E) : unitInterval := if e.2 then m e.1 else 0
  let b (e : E) : unitInterval := if e.2 then 1 else m e.1
  let time (e : E) := Icc.convexComb (a e) (b e)
  have hparam (e : E) : a e < b e := by
    rcases e with ⟨e, _ | _⟩
    · exact (hm e).1
    · exact (hm e).2
  have htime (e : E) : StrictMono (time e) := Icc.strictMono_convexComb (hparam e)
  have hbounds (e : E) (t : unitInterval) (ht : t ∈ Ioo 0 1) :
      time e t ∈ Ioo (a e) (b e) :=
    ⟨by simpa only [time, Icc.convexComb_zero] using htime e ht.1,
      by simpa only [time, Icc.convexComb_one] using htime e ht.2⟩
  have hinner (e : E) (t : unitInterval) (ht : t ∈ Ioo 0 1) : time e t ∈ Ioo 0 1 :=
    ⟨bot_le.trans_lt (hbounds e t ht).1, (hbounds e t ht).2.trans_le le_top⟩
  have hstart (e : E) : x (ends e false) = D.route e.1 (a e) := by
    rcases e with ⟨e, _ | _⟩ <;> simp [ends, a, x]
  have hfinish (e : E) : x (ends e true) = D.route e.1 (b e) := by
    rcases e with ⟨e, _ | _⟩ <;> simp [ends, b, x]
  let p (e : E) : Path (x (ends e false)) (x (ends e true)) :=
    ((D.route e.1).subpath (a e) (b e)).cast (hstart e) (hfinish e)
  have hp (e : E) (t : unitInterval) : p e t = D.route e.1 (time e t) := rfl
  have interior_eq {e f : Fin G.edges.length} {t u : unitInterval}
      (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) (he : D.route e t = D.route f u) :
      e = f ∧ t = u := by
    have he' : (D.route e).extend (t : ℝ) = (D.route f).extend (u : ℝ) := by
      simpa only [Path.extend_apply _ t.property, Path.extend_apply _ u.property] using he
    by_cases hEF : e = f
    · subst f
      exact ⟨rfl, Subtype.ext (h.simple e ht hu he')⟩
    · exact (h.edge_contacts e f hEF _ _ ht hu he').elim
  have avoid_vertex {e : Fin G.edges.length} {t : unitInterval}
      (ht : t ∈ Ioo 0 1) (v : {v // v ∈ G.vertices}) : D.route e t ≠ D.vertex v := by
    simpa only [Path.extend_apply _ t.property] using h.vertex_contacts e _ ht v.val v.property
  have hx : Function.Injective x := by
    intro v w hvw
    rcases v with v | e <;> rcases w with w | f
    · exact congrArg Sum.inl (Subtype.ext (h.vertices_injective v.property w.property hvw))
    · exact (avoid_vertex (hm f) v hvw.symm).elim
    · exact (avoid_vertex (hm e) w hvw).elim
    · exact congrArg Sum.inr (interior_eq (hm e) (hm f) hvw).1
  have hs (e : E) {t u : unitInterval} (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1)
      (he : p e t = p e u) : t = u :=
    (htime e).injective (interior_eq (hinner e t ht) (hinner e u hu)
      ((hp e t).symm.trans (he.trans (hp e u)))).2
  have hvertex (e : E) (t : unitInterval) (ht : t ∈ Ioo 0 1) (v : V) : p e t ≠ x v := by
    rw [hp]
    rcases v with v | f
    · exact avoid_vertex (hinner e t ht) v
    · intro he
      obtain ⟨he, htime⟩ := interior_eq (hinner e t ht) (hm f) he
      subst f
      rcases e with ⟨e, _ | _⟩
      · exact (hbounds (e, false) t ht).2.ne htime
      · exact (hbounds (e, true) t ht).1.ne' htime
  have hedge (e f : E) (hef : e ≠ f) (t u : unitInterval)
      (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) : p e t ≠ p f u := by
    rw [hp, hp]
    intro hmeet
    obtain ⟨he, hsame⟩ := interior_eq (hinner e t ht) (hinner f u hu) hmeet
    rcases e with ⟨e, i⟩
    rcases f with ⟨f, j⟩
    change e = f at he
    subst f
    cases i <;> cases j
    · exact hef rfl
    · exact ((hbounds (e, false) t ht).2.trans (hbounds (e, true) u hu).1).ne hsame
    · exact ((hbounds (e, false) u hu).2.trans (hbounds (e, true) t ht).1).ne hsame.symm
    · exact hef rfl
  obtain ⟨H, P, vi, ei, hP, hdecl, hverts, hends, hx', hp', hsupport⟩ :=
    exists_numbered_embedding x ends p hx (fun e _ ht _ hu => hs e ht hu) hvertex hedge
  refine ⟨H, P, vi, ei, hP, hdecl, hverts, fun e b c => hends (e, b) c,
    fun v => hx' (.inl v), fun e => hx' (.inr e), fun e b t => (hp' (e, b) t).trans (hp _ _), ?_⟩
  have hpiece (e : E) : range (p e) = D.route e.1 '' Icc (a e) (b e) := by
    change range (((D.route e.1).subpath (a e) (b e)).cast _ _) = _
    rw [Path.cast_coe, Path.range_subpath_of_le _ _ _ (hparam e).le]
  have hpieces (e : Fin G.edges.length) :
      (⋃ tag : Bool, range (p (e, tag))) = range (D.route e) := by
    have hsplit : range (p (e, true)) ∪ range (p (e, false)) =
        ⋃ tag : Bool, range (p (e, tag)) :=
      union_eq_iUnion.trans (iUnion_congr (fun tag => by cases tag <;> rfl))
    rw [← hsplit, hpiece, hpiece, union_comm, ← image_union]
    change D.route e '' (Icc 0 (m e) ∪ Icc (m e) 1) = _
    rw [Icc_union_Icc_eq_Icc (show (0 : unitInterval) ≤ m e from bot_le)
      (show m e ≤ (1 : unitInterval) from le_top)]
    simp only [show Icc (0 : unitInterval) 1 = univ from Icc_bot_top, image_univ]
  have hmarkRange : range (fun e => D.route e (m e)) ⊆ ⋃ e, range (D.route e) := by
    rintro _ ⟨e, rfl⟩
    exact mem_iUnion.mpr ⟨e, mem_range_self (m e)⟩
  rw [hsupport, D.support_eq_union_ranges, iUnion_prod', iUnion_congr hpieces]
  unfold x
  rw [Sum.elim_range, union_assoc, union_eq_right.mpr hmarkRange, image_eq_range]
  rfl

end Cslib.Complexity.Graph.ContinuousDrawing
