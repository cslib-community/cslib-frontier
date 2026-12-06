/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing
import Mathlib.Data.List.GetD

/-!
# Numbering a finite continuous embedding

Finite vertex and edge types can be numbered to give an indexed graph while
preserving endpoints, all paths, and the drawing support.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Set

/-- Number the vertices and edges of a finite family of embedded paths.
The numbering recovers each endpoint and each path point. -/
theorem exists_numbered_embedding {V E : Type*} [Finite V] [Finite E]
    (x : V → ℂ) (ends : E → Bool → V)
    (p : ∀ e, Path (x (ends e false)) (x (ends e true)))
    (hx : Function.Injective x)
    (hsimple : ∀ e, InjOn (p e) (Ioo 0 1))
    (hvertex : ∀ e t, t ∈ Ioo 0 1 → ∀ v, p e t ≠ x v)
    (hedge : ∀ e f, e ≠ f → ∀ t u, t ∈ Ioo 0 1 → u ∈ Ioo 0 1 → p e t ≠ p f u) :
    ∃ (G : Graph) (D : ContinuousDrawing G) (vertex : V ↪ ℕ)
      (edge : E ≃ Fin G.edges.length),
      D.IsEmbedding ∧ (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ∧
      range vertex = {v | v ∈ G.vertices} ∧
      (∀ e b, G.edgeEndpoint (edge e) b = vertex (ends e b)) ∧
      (∀ v, D.vertex (vertex v) = x v) ∧ (∀ e t, D.route (edge e) t = p e t) ∧
      D.support = range x ∪ ⋃ e, range (p e) := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite E
  let ev := Fintype.equivFin V
  let ee := Fintype.equivFin E
  let G : Graph := ⟨List.range (Fintype.card V), List.ofFn fun i =>
    ((ev (ends (ee.symm i) false)).val, (ev (ends (ee.symm i) true)).val)⟩
  have hlen : G.edges.length = Fintype.card E := List.length_ofFn
  let edge (i : Fin G.edges.length) : E := ee.symm (Fin.cast hlen i)
  let vertex (v : ℕ) : ℂ := if hv : v < Fintype.card V then x (ev.symm ⟨v, hv⟩) else 0
  have hends (i : Fin G.edges.length) (b : Bool) :
      G.edgeEndpoint i b = (ev (ends (edge i) b)).val := by
    rw [Graph.edgeEndpoint, List.getD_eq_getElem _ _ i.isLt]
    cases b <;> simp [G, edge, List.getElem_ofFn, Fin.cast]
  have hpoint (v : V) : vertex (ev v).val = x v := by
    simp [vertex, (ev v).isLt]
  have hdecl : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices := by
    simp only [Graph.incidenceVertices, G, List.mem_flatMap, List.mem_ofFn, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_range]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl | rfl⟩ <;> exact Fin.isLt _
  let D : ContinuousDrawing G := ⟨vertex, fun i =>
    (p (edge i)).cast (by rw [hends, hpoint]) (by rw [hends, hpoint])⟩
  have hpath (e : Fin G.edges.length) {t : ℝ} (ht : t ∈ Icc 0 1) :
      (D.route e).extend t = p (edge e) ⟨t, ht⟩ :=
    (D.route e).extend_apply ht
  let vi : V ↪ ℕ := ⟨fun v => (ev v).val, fun _ _ he => ev.injective (Fin.ext he)⟩
  let ei : E ≃ Fin G.edges.length := ee.trans (finCongr hlen.symm)
  have hdecode (e : E) : edge (ei e) = e := by simp [ei, edge, Fin.cast]
  refine ⟨G, D, vi, ei, ⟨?_, ?_, ?_, ?_⟩, hdecl, ?_, ?_, hpoint, ?_, ?_⟩
  · intro a ha b hb heq
    have hea : a < Fintype.card V := List.mem_range.mp ha
    have heb : b < Fintype.card V := List.mem_range.mp hb
    change vertex a = vertex b at heq
    simp only [vertex, dite_eq_left hea, dite_eq_left heb] at heq
    exact congrArg Fin.val (ev.symm.injective (hx heq))
  · intro e a ha b hb heq
    rw [hpath e (Ioo_subset_Icc_self ha), hpath e (Ioo_subset_Icc_self hb)] at heq
    exact congrArg Subtype.val (hsimple (edge e) ha hb heq)
  · intro e t ht v hv heq
    have hv' : v < Fintype.card V := List.mem_range.mp hv
    rw [hpath e (Ioo_subset_Icc_self ht)] at heq
    change p (edge e) _ = vertex v at heq
    rw [show vertex v = x (ev.symm ⟨v, hv'⟩) from dite_eq_left hv'] at heq
    exact hvertex (edge e) _ ht _ heq
  · intro e f hef t u ht hu heq
    rw [hpath e (Ioo_subset_Icc_self ht), hpath f (Ioo_subset_Icc_self hu)] at heq
    have hne : edge e ≠ edge f := fun he => hef
      ((Fin.cast_injective hlen) (ee.symm.injective he))
    exact hedge (edge e) (edge f) hne _ _ ht hu heq
  · ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact List.mem_range.mpr (ev w).isLt
    · intro hv
      refine ⟨ev.symm ⟨v, List.mem_range.mp hv⟩, ?_⟩
      change (ev (ev.symm ⟨v, List.mem_range.mp hv⟩)).val = v
      rw [ev.apply_symm_apply]
  · intro e b
    change G.edgeEndpoint (ei e) b = (ev (ends e b)).val
    simpa only [hdecode] using hends (ei e) b
  · intro e t
    rw [← (D.route (ei e)).extend_apply t.property, hpath (ei e) t.property, hdecode]
  · rw [D.support_eq_union_ranges]
    congr 1
    · ext z
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨ev.symm ⟨v, List.mem_range.mp hv⟩, by simp [D, vertex, List.mem_range.mp hv]⟩
      · rintro ⟨v, rfl⟩
        exact ⟨(ev v).val, List.mem_range.mpr (ev v).isLt, hpoint v⟩
    · have hsurj : Function.Surjective edge :=
        fun e => ⟨ei e, hdecode e⟩
      have hroute (e : Fin G.edges.length) : range (D.route e) = range (p (edge e)) := rfl
      exact (iUnion_congr hroute).trans (hsurj.iUnion_comp fun e => range (p e))

end Cslib.Complexity.Graph.ContinuousDrawing
