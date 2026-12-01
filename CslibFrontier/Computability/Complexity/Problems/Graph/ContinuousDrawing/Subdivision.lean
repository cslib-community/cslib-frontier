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
  have hinner (e : E) (t : unitInterval) (ht : t ∈ Ioo 0 1) :
      (time e t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    have hlo : (a e : ℝ) < (time e t : ℝ) := (hbounds e t ht).1
    have hhi : (time e t : ℝ) < (b e : ℝ) := (hbounds e t ht).2
    exact ⟨(a e).property.1.trans_lt hlo, hhi.trans_le (b e).property.2⟩
  have hstart (e : E) : x (ends e false) = D.route e.1 (a e) := by
    rcases e with ⟨e, _ | _⟩ <;> simp [ends, a, x]
  have hfinish (e : E) : x (ends e true) = D.route e.1 (b e) := by
    rcases e with ⟨e, _ | _⟩ <;> simp [ends, b, x]
  let p (e : E) : Path (x (ends e false)) (x (ends e true)) :=
    ((D.route e.1).subpath (a e) (b e)).cast (hstart e) (hfinish e)
  have hp (e : E) (t : unitInterval) : p e t = D.route e.1 (time e t) := rfl
  have hsub (e : Fin G.edges.length) : (m e : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨(hm e).1, (hm e).2⟩
  have hx : Function.Injective x := by
    intro v w hvw
    rcases v with v | e <;> rcases w with w | f
    · exact congrArg Sum.inl (Subtype.ext (h.vertices_injective v.property w.property hvw))
    · exact (h.vertex_contacts f _ (hsub f) v.val v.property
        (((D.route f).extend_apply (m f).property).trans hvw.symm)).elim
    · exact (h.vertex_contacts e _ (hsub e) w.val w.property
        (((D.route e).extend_apply (m e).property).trans hvw)).elim
    · by_contra! hne
      exact h.edge_contacts e f (fun he => hne (congrArg Sum.inr he)) _ _
        (hsub e) (hsub f) (((D.route e).extend_apply (m e).property).trans
          (hvw.trans ((D.route f).extend_apply (m f).property).symm))
  have hs (e : E) (t u : unitInterval) (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1)
      (he : p e t = p e u) : t = u := by
    rw [hp, hp, ← (D.route e.1).extend_apply (time e t).property,
      ← (D.route e.1).extend_apply (time e u).property] at he
    exact (htime e).injective (Subtype.ext (h.simple e.1 (hinner e t ht) (hinner e u hu) he))
  have hne_mark (e : E) (t : unitInterval) (ht : t ∈ Ioo 0 1) : time e t ≠ m e.1 := by
    rcases e with ⟨e, _ | _⟩
    · exact (hbounds (e, false) t ht).2.ne
    · exact (hbounds (e, true) t ht).1.ne'
  have hvertex (e : E) (t : unitInterval) (ht : t ∈ Ioo 0 1) (v : V) : p e t ≠ x v := by
    rw [hp, ← (D.route e.1).extend_apply (time e t).property]
    rcases v with v | f
    · exact h.vertex_contacts e.1 _ (hinner e t ht) v.val v.property
    · change (D.route e.1).extend (time e t) ≠ D.route f (m f)
      rw [← (D.route f).extend_apply (m f).property]
      by_cases he : e.1 = f
      · subst f
        exact fun heq => hne_mark e t ht (Subtype.ext (h.simple e.1 (hinner e t ht) (hsub e.1) heq))
      · exact h.edge_contacts e.1 f he _ _ (hinner e t ht) (hsub f)
  have hedge (e f : E) (hef : e ≠ f) (t u : unitInterval)
      (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) : p e t ≠ p f u := by
    rw [hp, hp, ← (D.route e.1).extend_apply (time e t).property,
      ← (D.route f.1).extend_apply (time f u).property]
    by_cases he : e.1 = f.1
    · rcases e with ⟨e, i⟩
      rcases f with ⟨f, j⟩
      change e = f at he
      subst f
      cases i <;> cases j
      · exact (hef rfl).elim
      · exact fun htf => ((hbounds (e, false) t ht).2.trans
          (hbounds (e, true) u hu).1).ne
            (Subtype.ext (h.simple e (hinner (e, false) t ht) (hinner (e, true) u hu) htf))
      · exact fun htf => ((hbounds (e, false) u hu).2.trans
          (hbounds (e, true) t ht).1).ne
            (Subtype.ext (h.simple e (hinner (e, false) u hu) (hinner (e, true) t ht) htf.symm))
      · exact (hef rfl).elim
    · exact h.edge_contacts e.1 f.1 he _ _ (hinner e t ht) (hinner f u hu)
  obtain ⟨H, P, vi, ei, hP, hdecl, hverts, hends, hx', hp', hsupport⟩ :=
    exists_numbered_embedding x ends p hx (fun e _ ht _ hu => hs e _ _ ht hu) hvertex hedge
  refine ⟨H, P, vi, ei, hP, hdecl, hverts, fun e b c => hends (e, b) c,
    fun v => hx' (.inl v), fun e => hx' (.inr e), fun e b t => (hp' (e, b) t).trans (hp _ _), ?_⟩
  rw [hsupport]
  ext z
  constructor
  · rintro (⟨v, rfl⟩ | hz)
    · rcases v with v | e
      · exact Or.inl ⟨v.val, v.property, rfl⟩
      · exact Or.inr (mem_iUnion.mpr ⟨e, m e, (m e).property,
          (D.route e).extend_apply (m e).property⟩)
    · obtain ⟨e, t, rfl⟩ := mem_iUnion.mp hz
      exact Or.inr (mem_iUnion.mpr ⟨e.1, time e t, (time e t).property,
        ((D.route e.1).extend_apply (time e t).property).trans (hp e t).symm⟩)
  · rintro (⟨v, hv, rfl⟩ | hz)
    · exact Or.inl ⟨.inl ⟨v, hv⟩, rfl⟩
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp hz
      let u : unitInterval := ⟨t, ht⟩
      have hsplit : u ∈ Icc (0 : unitInterval) (m e) ∪ Icc (m e) 1 := by
        rw [Icc_union_Icc_eq_Icc (show (0 : unitInterval) ≤ m e from bot_le)
          (show m e ≤ (1 : unitInterval) from le_top)]
        exact ⟨bot_le, le_top⟩
      have hrew (b' : Bool) (hs : u ∈ Icc (a (e, b')) (b (e, b'))) :
          D.route e u ∈ range (p (e, b')) := by
        change D.route e u ∈ range (((D.route e).subpath (a (e, b')) (b (e, b'))).cast _ _)
        rw [Path.cast_coe, Path.range_subpath_of_le _ _ _ (hparam (e, b')).le]
        exact mem_image_of_mem _ hs
      apply Or.inr
      rw [(D.route e).extend_apply ht]
      rcases hsplit with hl | hr
      · exact mem_iUnion.mpr ⟨(e, false), hrew false hl⟩
      · exact mem_iUnion.mpr ⟨(e, true), hrew true hr⟩

end Cslib.Complexity.Graph.ContinuousDrawing
