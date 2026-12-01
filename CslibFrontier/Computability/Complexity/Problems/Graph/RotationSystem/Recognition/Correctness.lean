/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.Parity
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.HananiTutte
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.EmbeddingNecessity
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.ReferenceMovePerturbation
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.SubdivisionContraction
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import Mathlib.Data.List.GetD

/-!
# Correctness of the fixed-rotation query

Accepted parity equations yield a regular independently even drawing of the indexed
subdivision. Hanani–Tutte preserves the rotation at every prescribed center. Contracting the
subdivision gives a genus-zero rotation satisfying the original complete clockwise orders.
-/

public section

namespace Cslib.Complexity.Graph.RotationRecognition

open PolygonalDrawing

private theorem reference_next {I : FixedRotationInput} (hI : Valid I)
    (hdecl : ∀ w ∈ I.graph.incidenceVertices, w ∈ I.graph.vertices)
    {D : PolygonalDrawing (subdivisionGraph I)} {r : RotationSystem (subdivisionGraph I)}
    (hr : D.Realizes r) (hdir : ∀ d, D.direction d = (referenceDrawing I).direction d)
    {v : ℕ} {word : List ℕ} (hw : I.orders.getD v none = some word)
    (i : ℕ) (hi : i < word.length) (a : Dart I.graph) (ha : a.index = word.getD i 0) :
    ∃ b : Dart I.graph, b.index = nextInWord word i ∧
      r.rotate (subdivisionDart I a) = subdivisionDart I b := by
  classical
  let j := if i + 1 < word.length then i + 1 else 0
  have hj : j < word.length := by dsimp only [j]; split <;> omega
  obtain ⟨hnodup, hword⟩ := hI.2.2.2 v word hw
  have hbmem : word[j] ∈ word := List.getElem_mem hj
  have hbound := (mem_fiber.mp ((hword _).mp hbmem)).1
  let b : Dart I.graph := (Dart.indexEquiv I.graph).symm ⟨word[j], hbound⟩
  have hb : b.index = word[j] :=
    congrArg Fin.val ((Dart.indexEquiv I.graph).apply_symm_apply ⟨word[j], hbound⟩)
  have ham : a.index ∈ word := by rw [ha, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hbm : b.index ∈ word := hb.symm ▸ hbmem
  have hav := fixedWord_dart_vertex hI hw ham
  have hvlt : v < I.graph.vertices.length := by
    rw [← hav]
    exact List.mem_range.mp (hI.1 ▸ RotationSystem.vertex_mem hdecl a)
  let J := subdivisionDart I
  let lift := subdivisionDartEquiv I v hvlt
  have center (d : Dart I.graph) (hd : d.index ∈ word) : (J d).vertex = v :=
    (subdivisionDart_endpoints I d).1.trans (fixedWord_dart_vertex hI hw hd)
  let preimage (d : Dart (subdivisionGraph I)) (hd : d.vertex = (J a).vertex) :=
    lift.symm ⟨d, hd.trans (center a ham)⟩
  have preimage_spec (d) (hd) :
      J (preimage d hd).val = d ∧ (preimage d hd).val.index ∈ word := by
    refine ⟨subdivisionDart_subdivisionDartEquiv_symm I v hvlt _, (hword _).mpr ?_⟩
    simpa only [(preimage d hd).property] using index_mem_fiber (preimage d hd).val
  have idxA : word.idxOf a.index = i := by
    rw [ha, List.getD_eq_getElem _ _ hi, hnodup.idxOf_getElem _ hi]
  have idxB : word.idxOf b.index = j := hb ▸ hnodup.idxOf_getElem _ hj
  refine ⟨b, hb.trans (List.getD_eq_getElem _ _ hj).symm, ?_⟩
  by_cases hab : a = b
  · have hij : i = j := idxA.symm.trans ((congrArg (fun d => word.idxOf d.index) hab).trans idxB)
    have hlen : word.length = 1 := by
      dsimp only [j] at hij
      split at hij <;> omega
    obtain ⟨hc, hcm⟩ := preimage_spec _ (r.vertex_rotate (J a))
    have hidx : word.idxOf (preimage _ (r.vertex_rotate (J a))).val.index = word.idxOf b.index := by
      have := List.idxOf_lt_length_of_mem hcm
      omega
    exact hc.symm.trans (congrArg J ((Dart.indexEquiv I.graph).injective
      (Fin.ext ((List.idxOf_inj hcm).mp hidx))))
  · apply (r.rotate_eq_iff_no_intermediate _ _ ((center a ham).trans (center b hbm).symm)
      ((subdivisionDart_injective I).ne hab)).mpr
    intro d hd hda hdb hint
    let c := (preimage d hd).val
    obtain ⟨hc, hcm⟩ := preimage_spec d hd
    have hca : c ≠ a := fun he => hda (hc.symm.trans (congrArg J he))
    have hcb : c ≠ b := fun he => hdb (hc.symm.trans (congrArg J he))
    have inj := subdivisionDart_injective I
    have hang := (hr.clockwise (J a) (J c) (J b)
      ((center a ham).trans (center c hcm).symm) ((center c hcm).trans (center b hbm).symm)
      (inj.ne hca.symm) (inj.ne hcb) (inj.ne hab)).mpr (hc.symm ▸ hint)
    simp only [hdir] at hang
    have hord :=
      (referenceDrawing_fixedWord_clockwise_iff hI hw ham hcm hbm hca.symm hcb hab).mp hang
    have := List.idxOf_lt_length_of_mem hcm
    rw [idxA, idxB] at hord
    dsimp only [j] at hord
    split at hord <;> omega

/-- The native parity query accepts precisely the valid listed graphs admitting a genus-zero
rotation with every prescribed indexed word. Subdividing each indexed occurrence twice
allows the input to include loops, parallel edges and isolated vertices. -/
theorem query_eq_true_iff_feasible (I : FixedRotationInput) :
    query I = true ↔ Valid I ∧ Feasible I := by
  have declared (hI : Valid I) : ∀ w ∈ I.graph.incidenceVertices, w ∈ I.graph.vertices :=
    fun w hw => hI.1 ▸ List.mem_range.mpr (hI.2.1 w hw)
  constructor
  · intro hquery
    have hI := ((query_eq_true_iff I).mp hquery).1
    refine ⟨hI, ?_⟩
    obtain ⟨D, r, hV, _, hdir, hreg, hsimple, hR, heven⟩ :=
      exists_independently_even_reference_drawing hquery
    have hopp (v : ℕ) : Function.Injective fun d : {d : Dart (subdivisionGraph I) //
        d.vertex = v} => d.val.reverse.vertex := by
      intro d f he
      have hv : d.val.vertex = f.val.vertex := d.property.trans f.property.symm
      change d.val.reverse.vertex = f.val.reverse.vertex at he
      have hi := subdivisionGraph_edge_injective hI (a₁ := d.val.1) (a₂ := f.val.1)
        ((Dart.sym2_vertex_reverse d.val).symm.trans (by rw [hv, he, Dart.sym2_vertex_reverse]))
      exact (Dart.edge_injective_on_vertex (fun d _ => hreg.reverse_vertex_ne d)) hi
    obtain ⟨E, s, hE, hS, hagree⟩ := hreg.exists_embedding_of_evenCrossings hR hsimple
      (hV.symm ▸ referenceDrawing_vertices_injective hI) (subdivisionGraph_endpoints_declared hI)
      hopp heven
    obtain ⟨F, hF, _, _, hgerm⟩ := exists_contracted_subdivision_embedding hI hE
    have hdecl := declared hI
    let J : Dart I.graph ↪ Dart (subdivisionGraph I) :=
      ⟨subdivisionDart I, subdivisionDart_injective I⟩
    have center (d : Dart I.graph) : (J d).vertex = d.vertex := (subdivisionDart_endpoints I d).1
    have transfer (a : Dart I.graph) : J (hF.rotation.rotate a) = s.rotate (J a) := by
      apply hF.realizes_rotation.rotate_eq_of_embedding hS J a
      · intro d
        rw [center, center]
      · intro d hd
        have ha : a.vertex < I.graph.vertices.length :=
          List.mem_range.mp (hI.1 ▸ RotationSystem.vertex_mem hdecl a)
        have hda : d.vertex = a.vertex := hd.trans (center a)
        exact ⟨(subdivisionDartEquiv I a.vertex ha).symm ⟨d, hda⟩ |>.val,
          subdivisionDart_subdivisionDartEquiv_symm I _ ha _⟩
      · intro d _
        exact congrArg (fun z : ℂ => (z.arg : Real.Angle)) (hgerm d).symm
    refine ⟨hF.rotation, hF.numericalGenusZero hdecl hF.realizes_rotation, ?_⟩
    intro v word hw i hi a ha
    obtain ⟨b, hb, hnext⟩ := reference_next hI hdecl hR hdir hw i hi a ha
    have ha' : a.index ∈ word := ha.symm ▸ List.getD_eq_getElem _ 0 hi ▸ List.getElem_mem hi
    have hmark : (I.orders.getD (J a).vertex none).isSome = true := by
      rw [center, fixedWord_dart_vertex hI hw ha', hw]
      rfl
    have hrot := (transfer a).trans ((hagree _ hmark).trans hnext)
    exact (congrArg Dart.index (J.injective hrot)).trans hb
  · rintro ⟨hI, r, hr, hfixed⟩
    obtain ⟨D, hD, hR⟩ := r.exists_polygonalDrawing (declared hI) hr
    exact query_eq_true_of_rotation_embedding hI hD hR hfixed

end Cslib.Complexity.Graph.RotationRecognition
