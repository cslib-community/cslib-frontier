/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.RegularContacts
public import CslibFrontier.Foundations.Geometry.Polygonal.RouteIntersectionParity
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.DartSequenceReplacement
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.ReplaceRouteContacts
import CslibFrontier.Foundations.Geometry.Polygonal.Germs
import Mathlib.Data.Fin.VecNotation

/-!
# Simplifying all routes in a regular polygonal drawing

Apply the simple path replacement to one edge at a time, protecting all
declared vertices and all other routes. The drawing retains regular contacts,
outgoing directions, and the parity between each pair of distinct edges.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Polygonal Set

private theorem HasRegularContacts.exists_replace_simple_route {G : Graph}
    {D : PolygonalDrawing G} (hD : D.HasRegularContacts) (e : Fin G.edges.length) :
    ∃ E : PolygonalDrawing G, E.vertex = D.vertex ∧ E.HasRegularContacts ∧
      (E.route e).IsSimple ∧ (∀ f, f ≠ e → E.route f = D.route f) ∧
      (∀ b, ∃ c : ℝ, 0 < c ∧ (E.route e).germ b = c • (D.route e).germ b) ∧
      ∀ f g, f ≠ g → (E.route f).intersectionParity (E.route g) =
        (D.route f).intersectionParity (D.route g) := by
  classical
  let path : Fin 1 → Dart G := fun _ => (e, false)
  let site : Fin 2 → ℕ := ![Dart.vertex (G := G) (e, false), Dart.vertex (G := G) (e, true)]
  have hsite : Function.Injective site := by
    have hne : Dart.vertex (G := G) (e, true) ≠ Dart.vertex (e, false) :=
      hD.reverse_vertex_ne (e, false)
    intro i j
    fin_cases i <;> fin_cases j <;> simp [site, hne, Ne.symm hne]
  let keep := Finset.univ.erase e
  let K := D.vertex '' {v | v ∈ G.vertices} ∪ ⋃ f : keep, (D.route f.val).support
  have hpath : D.dartSequenceRoute path = D.route e := by
    rw [D.dartSequenceRoute_zero]
    rfl
  obtain ⟨q, hsimple, hq, hstart, hfinish, hgerm, hcontacts⟩ :=
    hD.exists_dartSequenceRoute_replacement path (fun i j _ =>
      (Fin.fin_one_eq_zero i).trans (Fin.fin_one_eq_zero j).symm)
      site hsite (fun i => by rw [Fin.fin_one_eq_zero i]; rfl)
      (fun i => by rw [Fin.fin_one_eq_zero i]; rfl)
      keep (fun _ => Finset.notMem_erase e _)
  rw [hpath] at hstart hfinish hgerm hcontacts
  have hend (b : Bool) : q.endpoint b = (D.route e).endpoint b := by
    cases b
    · exact hstart
    · exact hfinish
  let E : PolygonalDrawing G := {
    vertex := D.vertex
    route := Function.update D.route e q
    endpoint_eq := by
      intro f b
      by_cases hf : f = e
      · subst f
        rw [Function.update_self, hend, D.endpoint_eq]
      · rw [Function.update_of_ne hf, D.endpoint_eq] }
  have he : E.route e = q := Function.update_self e q D.route
  have hold (f : Fin G.edges.length) (hf : f ≠ e) : E.route f = D.route f :=
    Function.update_of_ne hf q D.route
  have hprotected (f : Fin G.edges.length) (hf : f ≠ e) : (D.route f).support ⊆ K :=
    fun z hz => Or.inr (mem_iUnion.mpr ⟨⟨f, Finset.mem_erase.mpr ⟨hf, Finset.mem_univ _⟩⟩, hz⟩)
  have hreg : E.HasRegularContacts := by
    let label : Fin (D.route e).segments ↪ D.SegmentIndex :=
      ⟨fun i => ⟨e, i⟩, fun _ _ h =>
        Fin.ext (congrArg (fun s : D.SegmentIndex => s.segment.val) h)⟩
    refine hD.of_replaced_route_preserving_contacts (A := E) (e := e)
      (Function.Embedding.subtype _) rfl (fun f => hold f.val f.property)
      (fun _ _ => rfl) (fun _ _ h => h) (fun _ h => h) (he ▸ hsimple) (he ▸ hq)
      (he ▸ hcontacts) (fun w hw => .inl ⟨w, hw, rfl⟩) ?_ ?_ label
      (fun _ f => f.property.symm) (fun _ => .inl ⟨rfl, rfl⟩)
    · intro f hf
      rw [hold f hf]
      exact hprotected f hf
    · intro w hw hp
      obtain ⟨j, t, ht, hEq⟩ := ((D.route e).mem_support_iff _).mp hp
      obtain ⟨b, _, hb⟩ := hD.vertex_contacts e j t ht w hw hEq
      exact ⟨b, hb⟩
  refine ⟨E, rfl, hreg, he ▸ hsimple, hold, he ▸ hgerm, ?_⟩
  intro f g hfg
  by_cases hf : f = e
  · subst f
    rw [he, hold g hfg.symm]
    exact hcontacts.parity_eq _ (hprotected g hfg.symm)
  by_cases hg : g = e
  · subst g
    rw [he, hold f hf, Route.intersectionParity_symm (D.route f) q,
      hcontacts.parity_eq _ (hprotected f hf), Route.intersectionParity_symm]
  rw [hold f hf, hold g hg]

/-- Simplify the routes of a regular drawing while retaining vertex coordinates, outgoing
directions, and crossing parity between distinct edges. Already simple routes stay fixed. -/
theorem HasRegularContacts.exists_simple_routes {G : Graph} {D : PolygonalDrawing G}
    (hD : D.HasRegularContacts) :
    ∃ E : PolygonalDrawing G, E.vertex = D.vertex ∧ E.HasRegularContacts ∧
      (∀ e, (E.route e).IsSimple) ∧
      (∀ e, (D.route e).IsSimple → E.route e = D.route e) ∧
      (∀ e b, ∃ c : ℝ, 0 < c ∧ (E.route e).germ b = c • (D.route e).germ b) ∧
      ∀ e f, e ≠ f → (E.route e).intersectionParity (E.route f) =
        (D.route e).intersectionParity (D.route f) := by
  classical
  have h (S : Finset (Fin G.edges.length)) :
      ∃ E : PolygonalDrawing G, E.vertex = D.vertex ∧ E.HasRegularContacts ∧
        (∀ e ∈ S, (E.route e).IsSimple) ∧
        (∀ e, (D.route e).IsSimple → E.route e = D.route e) ∧
        (∀ e b, ∃ c : ℝ, 0 < c ∧ (E.route e).germ b = c • (D.route e).germ b) ∧
        ∀ e f, e ≠ f → (E.route e).intersectionParity (E.route f) =
          (D.route e).intersectionParity (D.route f) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨D, rfl, hD, by simp, fun _ _ => rfl,
        fun e b => ⟨1, zero_lt_one, (one_smul ℝ ((D.route e).germ b)).symm⟩, fun _ _ _ => rfl⟩
    | @insert e S _ ih =>
      obtain ⟨E, hE, hreg, hs, hkeep, hgerm, hparity⟩ := ih
      by_cases he : (E.route e).IsSimple
      · exact ⟨E, hE, hreg, fun f hf => (Finset.mem_insert.mp hf).elim
          (fun h => h.symm ▸ he) (hs f), hkeep, hgerm, hparity⟩
      obtain ⟨F, hF, hreg', hs', hkeep', hgerm', hparity'⟩ := hreg.exists_replace_simple_route e
      refine ⟨F, hF.trans hE, hreg', ?_, ?_, ?_, fun f g hfg =>
        (hparity' f g hfg).trans (hparity f g hfg)⟩
      · intro f hf
        by_cases hfe : f = e
        · exact hfe.symm ▸ hs'
        · rw [hkeep' f hfe]
          exact hs f ((Finset.mem_insert.mp hf).resolve_left hfe)
      · intro f hf
        have hfe : f ≠ e := fun h => he (h ▸ (hkeep f hf).symm ▸ hf)
        exact (hkeep' f hfe).trans (hkeep f hf)
      · intro f b
        obtain ⟨c, hc, hcg⟩ := hgerm f b
        by_cases hf : f = e
        · subst f
          obtain ⟨d, hd, hdg⟩ := hgerm' b
          exact ⟨d * c, mul_pos hd hc, by rw [hdg, hcg, smul_smul]⟩
        · exact ⟨c, hc, by rw [hkeep' f hf, hcg]⟩
  obtain ⟨E, hE, hreg, hs, hkeep, hgerm, hparity⟩ := h Finset.univ
  exact ⟨E, hE, hreg, fun e => hs e (Finset.mem_univ _), hkeep, hgerm, hparity⟩

end Cslib.Complexity.Graph.PolygonalDrawing
