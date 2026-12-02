/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.Recovery
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.HananiTutte
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.EmbeddingNecessity
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.RecoveryInvariants
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.ReferenceMovePerturbation
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.SubdivisionContraction
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.SplitFeasibility
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CertificateLookup
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import Mathlib.Data.List.GetD

/-!
# Correctness of the fixed-rotation query

Accepted parity equations yield a regular independently even drawing of the indexed
subdivision. Hanani–Tutte preserves the rotation at every prescribed center. Contracting the
subdivision gives a genus-zero rotation satisfying the original complete clockwise orders.
The query criterion also proves that the finite recovery scan completes every feasible
input and that its assembled certificate passes both executable guards.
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

/-- At a free vertex, a nonempty extendible prefix with darts still available admits a
successful native append query. The candidate selected by the scan again extends to a
genus-zero rotation satisfying all previously prescribed vertex orders. -/
private theorem nextCandidate_exists_of_consecutive {I : FixedRotationInput} (hI : Valid I)
    {v : ℕ} (hv : v < I.graph.vertices.length) (hfree : I.orders.getD v none = none)
    {block : List ℕ} (hne : block ≠ []) (hnd : block.Nodup)
    (hb : ∀ d ∈ block, d ∈ fiber I.graph v) (hremaining : ∃ d, d ∈ remaining I v block)
    (h : ∃ r : RotationSystem I.graph, r.NumericalGenusZero ∧ Realizes I r ∧ Consecutive r block) :
    ∃ d, nextCandidate I v block = some d ∧ d ∈ remaining I v block ∧
      ∃ r : RotationSystem I.graph, r.NumericalGenusZero ∧
        Realizes I r ∧ Consecutive r (block ++ [d]) := by
  obtain ⟨r, hr, hR, hcon⟩ := h
  obtain ⟨e, he⟩ := hremaining
  obtain ⟨d, hd, hnew, hc⟩ := hcon.exists_append hne hb ⟨e, mem_remaining.mp he⟩
  have append_mem {a : ℕ} (ha : a ∈ remaining I v block) :
      ∀ q ∈ block ++ [a], q ∈ fiber I.graph v := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hb q hq
    · exact (List.mem_singleton.mp hq).symm ▸ (mem_remaining.mp ha).1
  have append_nodup {a : ℕ} (ha : a ∈ remaining I v block) : (block ++ [a]).Nodup := by
    simpa using hnd.concat (mem_remaining.mp ha).2
  have append_nonempty (a : ℕ) : block ++ [a] ≠ [] := by simp
  have hmem : d ∈ remaining I v block := mem_remaining.mpr ⟨hd, hnew⟩
  have hquery : query (split I v (block ++ [d])) = true :=
    (query_eq_true_iff_feasible _).mpr
      ⟨valid_split hI hv hfree (append_nodup hmem) (append_mem hmem),
        (feasible_split_iff hI hv hfree (append_nonempty d) (append_nodup hmem)
          (append_mem hmem)).mpr ⟨r, hr, hR, hc⟩⟩
  cases ha : nextCandidate I v block with
  | none => exact (List.find?_eq_none.mp ha d hmem hquery).elim
  | some a =>
    obtain ⟨haMem, haQuery⟩ := nextCandidate_some ha
    exact ⟨a, rfl, haMem,
      (feasible_split_iff hI hv hfree (append_nonempty a) (append_nodup haMem)
        (append_mem haMem)).mp ((query_eq_true_iff_feasible _).mp haQuery).2⟩

/-- Recovery at a free vertex of a valid feasible input completes a consecutive word
in a genus-zero rotation satisfying the old prescribed orders. -/
private theorem recoverWord_exists_of_feasible {I : FixedRotationInput} (hI : Valid I)
    {v : ℕ} (hv : v < I.graph.vertices.length) (hfree : I.orders.getD v none = none)
    (hf : Feasible I) :
    ∃ word, recoverWord I v = some word ∧
      ∃ r : RotationSystem I.graph, r.NumericalGenusZero ∧ Realizes I r ∧ Consecutive r word := by
  let darts := fiber I.graph v
  obtain ⟨r, hr, hreal⟩ := hf
  by_cases he : darts = []
  · refine ⟨[], ?_, r, hr, hreal, ?_⟩
    · simp [recoverWord, show fiber I.graph v = [] from he]
    · intro i hi
      simp at hi
  let initial := [darts.headD 0]
  have hhead : darts.headD 0 ∈ darts := by
    cases hd : darts with
    | nil => exact (he hd).elim
    | cons a as => simp
  have hiter (k : ℕ) (hk : k ≤ darts.length - 1) :
      ∃ word, (advance I v)^[k] (some initial) = some word ∧
        word.Nodup ∧ word.length = k + 1 ∧ (∀ d ∈ word, d ∈ darts) ∧
        ∃ t : RotationSystem I.graph, t.NumericalGenusZero ∧ Realizes I t ∧ Consecutive t word := by
    induction k with
    | zero =>
      exact ⟨initial, rfl, by simp [initial], rfl, by simpa [initial] using hhead,
        r, hr, hreal, consecutive_singleton r _⟩
    | succ k ih =>
      obtain ⟨word, hw, hn, hl, hm, ht⟩ := ih (by omega)
      have hne : word ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hremain : ∃ d, d ∈ remaining I v word := by
        by_contra! h
        have hsub : darts ⊆ word := by
          intro d hd
          by_contra hnmem
          exact h d (mem_remaining.mpr ⟨hd, hnmem⟩)
        have hle := (nodup_fiber I.graph v).length_le_of_subset hsub
        change darts.length ≤ word.length at hle
        omega
      obtain ⟨d, hd, hdmem, hs⟩ :=
        nextCandidate_exists_of_consecutive hI hv hfree hne hn hm hremain ht
      have hstep : advance I v (some word) = some (word ++ [d]) := by
        simp [advance, List.ne_nil_of_mem hdmem, hd]
      obtain ⟨hn', hm', _, _⟩ := advance_invariant hstep hn hm
      refine ⟨word ++ [d], ?_, hn', ?_, hm', hs⟩
      · rw [Function.iterate_succ_apply', hw, hstep]
      · simp [hl]
  obtain ⟨word, hw, _, _, _, hs⟩ := hiter (darts.length - 1) le_rfl
  exact ⟨word, by
    simpa only [recoverWord, darts, List.isEmpty_eq_false_iff.mpr he, Bool.false_eq_true,
      ite_false, initial] using hw, hs⟩

private theorem getD_prescribe_self {I : FixedRotationInput} {v : ℕ} (hv : v < I.orders.length)
    (word : List ℕ) : (prescribe I v word).orders.getD v none = some word := by
  rw [List.getD_eq_getElem _ _ (by simpa only [length_prescribe_orders] using hv)]
  simp [prescribe]

private theorem completeVertex_exists {I : FixedRotationInput} (hI : Valid I)
    {v : ℕ} (hv : v < I.graph.vertices.length) (hf : Feasible I) :
    ∃ J, completeVertex (some I) v = some J ∧ Valid J ∧ Feasible J ∧
      (J.orders.getD v none).isSome = true := by
  cases horder : I.orders.getD v none with
  | some word =>
    refine ⟨I, ?_, hI, hf, by rw [horder]; rfl⟩
    rw [completeVertex, Option.elim_some, horder]
    rfl
  | none =>
    obtain ⟨word, hw, r, hg, hr, hc⟩ := recoverWord_exists_of_feasible hI hv horder hf
    obtain ⟨hnd, hword⟩ := recoverWord_enumerates hw
    have hwidth : v < I.orders.length := by rwa [hI.2.2.1]
    have hself := getD_prescribe_self hwidth word
    refine ⟨prescribe I v word, ?_,
      ⟨hI.1, hI.2.1, (length_prescribe_orders ..).trans hI.2.2.1, ?_⟩,
      ⟨r, hg, ?_⟩, by rw [hself]; rfl⟩
    · rw [completeVertex, Option.elim_some, horder]
      change (recoverWord I v).elim none (fun word => some (prescribe I v word)) = _
      rw [hw]
      rfl
    · intro u w hu
      by_cases huv : u = v
      · subst u
        rw [hself] at hu
        obtain rfl := Option.some.inj hu
        exact ⟨hnd, hword⟩
      · rw [getD_prescribe_other _ _ _ _ huv] at hu
        exact hI.2.2.2 u w hu
    · intro u w hu i hi d hd
      by_cases huv : u = v
      · subst u
        rw [hself] at hu
        obtain rfl := Option.some.inj hu
        exact hc.index_rotate_eq_nextInWord hnd hword i hi d hd
      · rw [getD_prescribe_other _ _ _ _ huv] at hu
        exact hr u w hu i hi d hd

/-- Recovery on a valid feasible graph fills every order without losing validity, feasibility
or any previously prescribed word. -/
private theorem recoverOrders_exists_of_feasible {I : FixedRotationInput} (hI : Valid I)
    (hf : Feasible I) :
    ∃ J, recoverOrders I = some J ∧ J.graph = I.graph ∧ Valid J ∧ Feasible J ∧
      PreservesOrders I J ∧
      ∀ v < J.graph.vertices.length, (J.orders.getD v none).isSome = true := by
  have loop (vertices : List ℕ) (hvertices : ∀ v ∈ vertices, v < I.graph.vertices.length) :
      ∃ J, vertices.foldl completeVertex (some I) = some J ∧ J.graph = I.graph ∧
        Valid J ∧ Feasible J ∧ PreservesOrders I J ∧
        ∀ v ∈ vertices, (J.orders.getD v none).isSome = true := by
    induction vertices using List.reverseRecOn with
    | nil => exact ⟨I, rfl, rfl, hI, hf, fun _ _ h => h, by simp⟩
    | append_singleton vertices v ih =>
      obtain ⟨J, hj, hg, hjv, hjf, hp, hfilled⟩ :=
        ih fun u hu => hvertices u (List.mem_append_left _ hu)
      have hv : v < J.graph.vertices.length :=
        hg.symm ▸ hvertices v (List.mem_append_right _ (List.mem_singleton_self v))
      obtain ⟨K, hk, hkv, hkf, hvfilled⟩ := completeVertex_exists hjv hv hjf
      have hkg := (completeVertex_some hk).1
      have hpres := completeVertex_preserves hk
      refine ⟨K, by simp only [List.foldl_append, hj, List.foldl_cons, List.foldl_nil, hk],
        hkg.trans hg, hkv, hkf, fun u w hu => hpres u w (hp u w hu), ?_⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · cases hs : J.orders.getD u none with
        | none =>
          have h := hfilled u hu
          rw [hs] at h
          contradiction
        | some w => rw [hpres u w hs]; rfl
      · exact (List.mem_singleton.mp hu).symm ▸ hvfilled
  obtain ⟨J, hj, hg, hjv, hjf, hp, hfilled⟩ := loop (List.range I.graph.vertices.length)
    (fun _ hv => List.mem_range.mp hv)
  exact ⟨J, hj, hg, hjv, hjf, hp, fun v hv => hfilled v (List.mem_range.mpr (hg ▸ hv))⟩

private theorem certificate_eq_ofRotation {I : FixedRotationInput} (hI : Valid I)
    {r : RotationSystem I.graph} (hr : Realizes I r)
    (hfilled : ∀ v < I.graph.vertices.length, (I.orders.getD v none).isSome = true) :
    certificate I = RotationCertificate.ofRotation r := by
  symm
  apply (RotationCertificate.ofRotation_eq_iff r _).mpr
  refine ⟨length_certificate I, fun d => ?_⟩
  have hdecl : ∀ v ∈ I.graph.incidenceVertices, v ∈ I.graph.vertices :=
    fun v hv => hI.1 ▸ List.mem_range.mpr (hI.2.1 v hv)
  have hv : d.vertex < I.graph.vertices.length :=
    List.mem_range.mp (hI.1 ▸ RotationSystem.vertex_mem hdecl d)
  obtain ⟨word, hw⟩ := Option.isSome_iff_exists.mp (hfilled d.vertex hv)
  have hm := (hI.2.2.2 _ _ hw).2 d.index |>.mpr (index_mem_fiber d)
  have hi := List.idxOf_lt_length_of_mem hm
  have hd : d.index < 2 * I.graph.edges.length := (Dart.indexEquiv I.graph d).isLt
  rw [List.getD_eq_getElem _ _ (by rw [length_certificate]; exact hd)]
  simp only [certificate, List.getElem_map, List.getElem_range]
  rw [Dart.vertex_index d, hw]
  simp only [Option.getD_some]
  exact (hr _ _ hw _ hi d
    (by rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf hi])).symm

private theorem verifyFixed_ofRotation {I J : FixedRotationInput} (hJ : Valid J)
    {r : RotationSystem J.graph} (hr : Realizes J r) (hpres : PreservesOrders I J) :
    verifyFixed I (RotationCertificate.ofRotation r) = true := by
  apply List.all_eq_true.mpr
  intro order ho
  cases order with
  | none => rfl
  | some word =>
    obtain ⟨v, hv, hget⟩ := List.mem_iff_getElem.mp ho
    have hJword : J.orders.getD v none = some word :=
      hpres _ _ ((List.getD_eq_getElem _ _ hv).trans hget)
    apply List.all_eq_true.mpr
    intro entry he
    obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)
    have hem : entry.1 ∈ word := heq ▸ List.getElem_mem hi
    have hbound := (mem_fiber.mp ((hJ.2.2.2 _ _ hJword).2 _ |>.mp hem)).1
    let d := (Dart.indexEquiv J.graph).symm ⟨entry.1, hbound⟩
    have hdi : d.index = entry.1 :=
      congrArg Fin.val ((Dart.indexEquiv J.graph).apply_symm_apply _)
    apply decide_eq_true
    rw [← hdi, RotationCertificate.getD_ofRotation]
    exact hr _ _ hJword _ hi d (hdi.trans (heq.symm.trans (List.getD_eq_getElem _ _ hi).symm))

/-- The existing recovery program returns a certificate exactly on valid feasible inputs.
The numerical genus and original cyclic-order guards both pass on the recovered table. -/
theorem recover_exists_iff (I : FixedRotationInput) :
    (∃ c, recover I = some c) ↔ Valid I ∧ Feasible I := by
  constructor
  · rintro ⟨c, hc⟩
    have hq : query I = true := by
      by_cases hq : query I = true
      · exact hq
      · simp [recover, hq] at hc
    exact ⟨((query_eq_true_iff_feasible _).mp hq).1, recover_feasible hc⟩
  · rintro ⟨hI, hf⟩
    obtain ⟨J, hj, hg, hJ, ⟨r, hz, hr⟩, hp, hfilled⟩ := recoverOrders_exists_of_feasible hI hf
    have hcert := certificate_eq_ofRotation hJ hr hfilled
    have hdecl : ∀ v ∈ J.graph.incidenceVertices, v ∈ J.graph.vertices :=
      fun v hv => hJ.1 ▸ List.mem_range.mpr (hJ.2.1 v hv)
    have hgenus : RotationCertificate.verifyGenusZero I.graph (certificate J) = true := by
      rw [← hg, hcert]
      refine (RotationCertificate.verifyGenusZero_eq_true_iff _ _).mpr
        ⟨RotationCertificate.verifyRotation_ofRotation r hdecl, ?_⟩
      rwa [RotationCertificate.decode_ofRotation]
    have hfixed : verifyFixed I (certificate J) = true :=
      hcert.symm ▸ verifyFixed_ofRotation hJ hr hp
    refine ⟨certificate J, ?_⟩
    simp [recover, (query_eq_true_iff_feasible _).mpr ⟨hI, hf⟩, hj, hgenus, hfixed]

end Cslib.Complexity.Graph.RotationRecognition
