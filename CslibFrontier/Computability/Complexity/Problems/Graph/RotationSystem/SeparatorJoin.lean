/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Transport
public import CslibFrontier.Computability.Complexity.Problems.Graph.SeparatorSide
public import Mathlib.GroupTheory.Perm.List
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletionTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeEndJoin
import CslibFrontier.Foundations.GroupTheory.Perm.ListSplice

/-!
# Reassembling rotations of separator pieces

Each piece has a local rotation with an extra nonloop marker between the two terminals.
Glue along the markers in the specified piece order, delete the remaining marker, and
read each surviving dart as its original indexed edge end.
-/

public section

namespace Cslib.Complexity.Graph.RotationSystem

/-- Glue genus-zero rotations of the enumerated pieces, each with an auxiliary edge
between the terminals. The nonmarker darts of each piece correspond exactly to its
original darts, including endpoints and reversal. The resulting rotation is on the
original graph and keeps each piece's clockwise successor at its interior vertices.
At the terminals its cyclic successors concatenate the local tails in opposite block
orders, retaining the order within each block. -/
theorem exists_numericalGenusZero_glueSeparatorPieces {G : Graph} {u : ℕ}
    (v : {w : ℕ // w ≠ u}) (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices)
    (Q : ↥(G.separatorPieces u v) → Graph)
    (r : ∀ i, RotationSystem (Q i)) (marker : ∀ i, Dart (Q i))
    (hQ : ∀ i, ∀ w ∈ (Q i).incidenceVertices, w ∈ (Q i).vertices)
    (hr : ∀ i, (r i).NumericalGenusZero)
    (hends : ∀ i, (marker i).vertex = u ∧ (marker i).reverse.vertex = v.val)
    (payload : ∀ i, {d : Dart (Q i) // d.1 ≠ (marker i).1} ≃
      {d : Dart G // d.1 ∈ G.separatorPieceEdges u v i.val})
    (hvertex : ∀ i d, (payload i d).val.vertex = d.val.vertex)
    (hreverse : ∀ i d, (payload i ⟨d.val.reverse, d.property⟩).val =
      (payload i d).val.reverse)
    (root : ↥(G.separatorPieces u v)) (order : List ↥(G.separatorPieces u v))
    (horder : (root :: order).Nodup) (hmem : ∀ i, i ∈ root :: order) :
    let readDart (i : ↥(G.separatorPieces u v)) (d : Dart (Q i)) : Option (Dart G) :=
      if h : d.1 ≠ (marker i).1 then some (payload i ⟨d, h⟩).val else none
    let front := (root :: order).flatMap fun i =>
      ((r i).sourceTail (marker i)).filterMap (readDart i)
    let back := (root :: order).reverse.flatMap fun i =>
      ((r i).sourceTail (marker i).reverse).filterMap (readDart i)
    ∃ s : RotationSystem G, s.NumericalGenusZero ∧
      (∀ d, d.vertex = u → front.formPerm d = s.rotate d) ∧
      (∀ d, d.vertex = v.val → back.formPerm d = s.rotate d) ∧
      ∀ i (d : {d : Dart (Q i) // d.1 ≠ (marker i).1}),
        d.val.vertex ≠ u → d.val.vertex ≠ v.val →
        ∃ h : ((r i).rotate d.val).1 ≠ (marker i).1,
          s.rotate (payload i d).val = (payload i ⟨(r i).rotate d.val, h⟩).val := by
  intro readDart front back
  let I := ↥(G.separatorPieces u v)
  let read := (Equiv.sigmaCongrRight payload).trans (G.separatorPieceDartEquiv u v hG)
  have nonloop (i : I) : (marker i).vertex ≠ (marker i).reverse.vertex := by
    rw [(hends i).1, (hends i).2]
    exact v.property.symm
  obtain ⟨glued⟩ :=
    exists_numericalGenusZero_glueMarkerList Q r marker root order
      (fun i _ => hQ i) (fun i _ => hr i) (fun i _ => nonloop i) horder
  let K := glued.graph
  let t := glued.rotation
  let join := glued.liftDart
  let m := glued.rootDart
  have hmRev : join m.reverse = (⟨root, (marker root).reverse⟩ : Σ i, Dart (Q i)) := by
    rw [glued.lift_reverse, glued.lift_root]
  have hne : Dart.vertex (G := K) (m.1, false) ≠ Dart.vertex (m.1, true) := by
    intro he
    apply glued.terminals_ne
    change m.vertex = m.reverse.vertex
    rcases m with ⟨_, _ | _⟩
    exacts [he, he.symm]
  obtain ⟨L, q, trim, hV, hE, hq, coords, trimRange, step⟩ :=
    t.exists_numericalGenusZero_deleteNonloopEdge glued.endpointsDeclared glued.genusZero m.1 hne
  have hL : ∀ w ∈ L.incidenceVertices, w ∈ L.vertices := by
    intro w hw
    obtain ⟨ed, hed, hw⟩ := List.mem_flatMap.mp hw
    rw [hV]
    apply glued.endpointsDeclared w
    exact List.mem_flatMap.mpr ⟨ed, List.mem_of_mem_eraseIdx (hE ▸ hed), hw⟩
  have trimRev (a : Dart L) : trim a.reverse = (trim a).reverse :=
    Prod.ext (Fin.ext ((coords a.reverse).2.2.trans (coords a).2.2.symm))
      ((coords a.reverse).2.1.trans (congrArg Bool.not (coords a).2.1.symm))
  let lift := trim.trans join
  have avoids {H : Graph} (a b : Dart H) : a.1 ≠ b.1 ↔ a ≠ b ∧ a ≠ b.reverse := by
    constructor
    · exact fun h => ⟨fun e => h (congrArg Prod.fst e),
        fun e => h (show a.1 = b.reverse.1 from congrArg Prod.fst e)⟩
    · exact fun h e => (Dart.eq_or_eq_reverse_of_edge_eq e).elim h.1 h.2
  have range (x : Σ i, Dart (Q i)) : x ∈ Set.range lift ↔ x.2.1 ≠ (marker x.1).1 := by
    have hx : x ∈ Set.range lift ↔
        x ∈ Set.range join ∧ x ≠ join m ∧ x ≠ join m.reverse := by
      constructor
      · rintro ⟨a, rfl⟩
        have ha := (avoids _ m).mp ((trimRange (trim a)).mp ⟨a, rfl⟩)
        exact ⟨⟨trim a, rfl⟩, join.injective.ne ha.1, join.injective.ne ha.2⟩
      · rintro ⟨⟨d, rfl⟩, h₁, h₂⟩
        obtain ⟨a, ha⟩ := (trimRange d).mpr
          ((avoids d m).mpr ⟨fun h => h₁ (congrArg join h), fun h => h₂ (congrArg join h)⟩)
        exact ⟨a, congrArg join ha⟩
    rw [hx, glued.mem_range_liftDart, glued.lift_root, hmRev]
    rcases x with ⟨i, a⟩
    change (i ∈ root :: order ∧ (i ≠ root → a ≠ marker i ∧ a ≠ (marker i).reverse)) ∧
      (⟨i, a⟩ : Σ i, Dart (Q i)) ≠ ⟨root, marker root⟩ ∧
      (⟨i, a⟩ : Σ i, Dart (Q i)) ≠ ⟨root, (marker root).reverse⟩ ↔ a.1 ≠ (marker i).1
    by_cases hi : i = root
    · subst i
      constructor
      · rintro ⟨_, hf, hb⟩
        exact (avoids a (marker root)).mpr ⟨fun h => hf (by cases h; rfl),
          fun h => hb (by cases h; rfl)⟩
      · intro ha
        have hs := (avoids a (marker root)).mp ha
        exact ⟨⟨hmem root, fun h => (h rfl).elim⟩,
          fun h => hs.1 (eq_of_heq (Sigma.mk.inj h).2),
          fun h => hs.2 (eq_of_heq (Sigma.mk.inj h).2)⟩
    · have different (b : Dart (Q root)) : (⟨i, a⟩ : Σ i, Dart (Q i)) ≠ ⟨root, b⟩ :=
        fun h => hi (congrArg Sigma.fst h)
      exact ⟨fun h => (avoids a (marker i)).mpr (h.1.2 hi), fun h =>
        ⟨⟨hmem i, fun _ => (avoids a (marker i)).mp h⟩, different _, different _⟩⟩
  have keep (a : Dart L) : (lift a).2.1 ≠ (marker (lift a).1).1 :=
    (range (lift a)).mp ⟨a, rfl⟩
  let pack (a : Dart L) : Σ i, {d : Dart (Q i) // d.1 ≠ (marker i).1} :=
    ⟨(lift a).1, ⟨(lift a).2, keep a⟩⟩
  let forget : (Σ i, {d : Dart (Q i) // d.1 ≠ (marker i).1}) ↪ (Σ i, Dart (Q i)) :=
    (Function.Embedding.refl I).sigmaMap fun i => Function.Embedding.subtype _
  have pack_inj : Function.Injective pack := fun a b h => lift.injective (congrArg forget h)
  have pack_surj : Function.Surjective pack := by
    rintro ⟨i, a⟩
    obtain ⟨d, hd⟩ := (range ⟨i, a.val⟩).mpr a.property
    exact ⟨d, forget.injective hd⟩
  let e := (Equiv.ofBijective pack ⟨pack_inj, pack_surj⟩).trans read
  have readVertex (a : Dart L) : (e a).vertex = (lift a).2.vertex :=
    hvertex _ _
  have joinedEnds (a : Dart L) :
      (a.vertex = m.vertex ↔ (e a).vertex = u) ∧
        (a.vertex = m.reverse.vertex ↔ (e a).vertex = v.val) := by
    rw [← (coords a).1, readVertex]
    change ((trim a).vertex = m.vertex ↔ (join (trim a)).2.vertex = u) ∧
      ((trim a).vertex = m.reverse.vertex ↔ (join (trim a)).2.vertex = v.val)
    have ht := glued.vertex_at_terminals (trim a)
    change ((trim a).vertex = m.vertex ↔ (join (trim a)).2.vertex =
      (marker (join (trim a)).1).vertex) ∧
      ((trim a).vertex = m.reverse.vertex ↔ (join (trim a)).2.vertex =
        (marker (join (trim a)).1).reverse.vertex) at ht
    rwa [(hends (join (trim a)).1).1, (hends (join (trim a)).1).2] at ht
  have labels (a b : Dart L) : (e a).vertex = (e b).vertex ↔ a.vertex = b.vertex := by
    by_cases hf : a.vertex = m.vertex
    · rw [hf, (joinedEnds a).1.mp hf]
      exact ⟨fun h => ((joinedEnds b).1.mpr h.symm).symm,
        fun h => ((joinedEnds b).1.mp h.symm).symm⟩
    by_cases hb : a.vertex = m.reverse.vertex
    · rw [hb, (joinedEnds a).2.mp hb]
      exact ⟨fun h => ((joinedEnds b).2.mpr h.symm).symm,
        fun h => ((joinedEnds b).2.mp h.symm).symm⟩
    · have hf' := fun h => hf ((joinedEnds a).1.mpr h)
      have hb' := fun h => hb ((joinedEnds a).2.mpr h)
      have h := glued.vertex_interior (trim a) (trim b)
        (by rwa [(coords a).1]) (by rwa [(coords a).1])
      rw [(coords a).1, (coords b).1] at h
      constructor
      · intro he
        have hi : (lift a).1 = (lift b).1 := Subtype.ext
          (separatorPiece_eq_of_common_interior v (lift a).1.property (lift b).1.property
            (payload _ (pack a).2).property (payload _ (pack b).2).property he hf' hb')
        apply h.mpr
        exact Prod.ext hi ((readVertex a).symm.trans (he.trans (readVertex b)))
      · intro he
        rw [readVertex, readVertex]
        exact congrArg Prod.snd (h.mp he)
  have liftRev (a : Dart L) : lift a.reverse = ⟨(lift a).1, (lift a).2.reverse⟩ := by
    change join (trim a.reverse) = ⟨(join (trim a)).1, (join (trim a)).2.reverse⟩
    rw [trimRev, glued.lift_reverse]
  have flip (a : Dart L) : e a.reverse = (e a).reverse := by
    have h : pack a.reverse = ⟨(lift a).1, ⟨(lift a).2.reverse, keep a⟩⟩ :=
      forget.injective (liftRev a)
    change read (pack a.reverse) = (e a).reverse
    rw [h]
    exact hreverse (lift a).1 (pack a).2
  let s := q.transport e labels
  let reader (d : Dart K) := readDart (join d).1 (join d).2
  have read_trim (a : Dart L) : reader (trim a) = some (e a) := by
    change readDart (lift a).1 (lift a).2 = _
    exact dite_eq_left (keep a)
  have read_removed (d : Dart K) (hd : d.1 = m.1) : reader d = none := by
    rcases Dart.eq_or_eq_reverse_of_edge_eq hd with h | h
    · subst d
      change readDart (join m).1 (join m).2 = none
      rw [glued.lift_root]
      exact dite_eq_right (fun h => h rfl)
    · subst d
      change readDart (join m.reverse).1 (join m.reverse).2 = none
      rw [hmRev]
      exact dite_eq_right (fun h => h rfl)
  have read_none (d : Dart K) : reader d = none ↔ d.1 = m.1 := by
    refine ⟨fun hd => by_contra fun hn => ?_, read_removed d⟩
    obtain ⟨a, rfl⟩ := (trimRange d).mpr hn
    rw [read_trim] at hd
    contradiction
  have terminal (o : Dart K) (ho : o.1 = m.1) (hon : o.vertex ≠ o.reverse.vertex)
      (word : List (Dart G)) (hw : (t.sourceTail o).filterMap reader = word)
      (a : Dart L) (ha : (trim a).vertex = o.vertex) : word.formPerm (e a) = e (q.rotate a) := by
    have removed {x : Dart K} (hx : x.vertex = o.vertex) (h : x.1 = m.1) : x = o := by
      rcases Dart.eq_or_eq_reverse_of_edge_eq (h.trans ho.symm) with h | h
      · exact h
      · exact (hon (hx.symm.trans (congrArg Dart.vertex h))).elim
    have injective : Set.InjOn reader {x | x.vertex = o.vertex} := by
      intro x hx y hy h
      by_cases hxm : x.1 = m.1
      · exact (removed hx hxm).trans (removed hy ((read_none y).mp
          (h.symm.trans (read_removed x hxm)))).symm
      · have hym : y.1 ≠ m.1 := fun hm' => hxm ((read_none x).mp
          (h.trans (read_removed y hm')))
        obtain ⟨d, rfl⟩ := (trimRange x).mpr hxm
        obtain ⟨f, rfl⟩ := (trimRange y).mpr hym
        rw [read_trim, read_trim] at h
        exact congrArg trim (e.injective (Option.some.inj h))
    have readTail : (t.sourceTail o).map reader = word.map some := by
      rw [← hw, List.map_filterMap]
      symm
      rw [List.filterMap_eq_map_iff_forall_eq_some]
      intro d hd
      have hm' := (t.mem_sourceTail_iff o d).mp hd
      obtain ⟨b, rfl⟩ := (trimRange d).mpr (fun h => hm'.2 (removed hm'.1 h))
      simp only [read_trim, Option.map_some]
    have wordSpec := t.formPerm_map_sourceTail o reader injective
    rw [read_removed o ho, readTail] at wordSpec
    have cycleA := wordSpec.2 (trim a) ha
    rw [read_trim] at cycleA
    have cycleO := wordSpec.2 o rfl
    rw [read_removed o ho] at cycleO
    have result : (word.map some).formPerm (some (e a)) = some (e (q.rotate a)) := by
      apply (List.formPerm_skip_letter [] (word.map some) none _ _ wordSpec.1
        (by simp) (by simp)).mpr
      rcases (step a (q.rotate a)).mp rfl with h | ⟨tag, h, h'⟩
      · exact Or.inl (cycleA.trans (h ▸ read_trim (q.rotate a)))
      · have hz : (m.1, tag) = o := removed
          ((congrArg Dart.vertex h).symm.trans ((t.vertex_rotate (trim a)).trans ha)) rfl
        rw [hz] at h h'
        exact Or.inr ⟨cycleA.trans (h ▸ read_removed o ho),
          cycleO.trans (h' ▸ read_trim (q.rotate a))⟩
    have hne : (trim a).1 ≠ m.1 := (trimRange (trim a)).mp ⟨a, rfl⟩
    have hm' : trim a ∈ t.sourceTail o := (t.mem_sourceTail_iff _ _).mpr
      ⟨ha, fun h => hne ((congrArg Prod.fst h).trans ho)⟩
    have hmem' : e a ∈ word := by
      rw [← hw, List.mem_filterMap]
      exact ⟨trim a, hm', read_trim a⟩
    have hn : word.Nodup := List.Nodup.of_map some (List.nodup_cons.mp wordSpec.1).2
    have some_inj : Set.InjOn some {d | d ∈ word} := by
      intro _ _ _ _ h
      exact Option.some.inj h
    rw [List.formPerm_map_apply_of_injOn word hn some some_inj hmem'] at result
    exact Option.some.inj result
  have frontWord : (t.sourceTail m).filterMap reader = front := by
    have h := congrArg (List.filterMap (fun x : Σ i, Dart (Q i) => readDart x.1 x.2))
      glued.tail_forward
    simpa only [front, List.filterMap_flatMap, List.filterMap_map, Function.comp_def] using h
  have backWord : (t.sourceTail m.reverse).filterMap reader = back := by
    have h := congrArg (List.filterMap (fun x : Σ i, Dart (Q i) => readDart x.1 x.2))
      glued.tail_reverse
    simpa only [back, List.filterMap_flatMap, List.filterMap_map, Function.comp_def] using h
  refine ⟨s, q.numericalGenusZero_transport e labels flip hL hG hq, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨a, rfl⟩ := e.surjective d
    have ha : (trim a).vertex = m.vertex := (coords a).1.trans ((joinedEnds a).1.mpr hd)
    change front.formPerm (e a) = e (q.rotate (e.symm (e a)))
    rw [e.symm_apply_apply]
    exact terminal m rfl glued.terminals_ne front frontWord a ha
  · intro d hd
    obtain ⟨a, rfl⟩ := e.surjective d
    have ha : (trim a).vertex = m.reverse.vertex := (coords a).1.trans ((joinedEnds a).2.mpr hd)
    change back.formPerm (e a) = e (q.rotate (e.symm (e a)))
    rw [e.symm_apply_apply]
    have hne : m.reverse.vertex ≠ m.reverse.reverse.vertex := by
      simpa only [Dart.reverse_reverse] using glued.terminals_ne.symm
    exact terminal m.reverse rfl hne back backWord a ha
  intro i d hf hb
  obtain ⟨a, ha⟩ := pack_surj ⟨i, d⟩
  have hread : e a = (payload i d).val := congrArg read ha
  have htag : lift a = ⟨i, d.val⟩ := congrArg forget ha
  have hn₁ : a.vertex ≠ m.vertex := by
    intro h
    have hv := (joinedEnds a).1.mp h
    rw [hread, hvertex] at hv
    exact hf hv
  have hn₂ : a.vertex ≠ m.reverse.vertex := by
    intro h
    have hv := (joinedEnds a).2.mp h
    rw [hread, hvertex] at hv
    exact hb hv
  have direct : t.rotate (trim a) = trim (q.rotate a) := by
    rcases (step a (q.rotate a)).mp rfl with h | ⟨tag, h, _⟩
    · exact h
    · have hv := t.vertex_rotate (trim a)
      rw [h, (coords a).1] at hv
      rcases Dart.eq_or_eq_reverse_of_edge_eq (d := (m.1, tag)) (e := m) rfl with hm | hm
      · exact (hn₁ (hv.symm.trans (congrArg Dart.vertex hm))).elim
      · exact (hn₂ (hv.symm.trans (congrArg Dart.vertex hm))).elim
  have he : lift (q.rotate a) = ⟨i, (r i).rotate d.val⟩ := by
    change join (trim (q.rotate a)) = _
    rw [← direct, glued.rotate_interior (trim a) (by rwa [(coords a).1]) (by rwa [(coords a).1])]
    change (⟨(lift a).1, (r (lift a).1).rotate (lift a).2⟩ : Σ i, Dart (Q i)) = _
    rw [htag]
  have hp : ((r i).rotate d.val).1 ≠ (marker i).1 :=
    (range ⟨i, (r i).rotate d.val⟩).mp ⟨q.rotate a, he⟩
  refine ⟨hp, ?_⟩
  rw [← hread]
  change e (q.rotate (e.symm (e a))) = _
  rw [e.symm_apply_apply]
  have hp' : pack (q.rotate a) = ⟨i, ⟨(r i).rotate d.val, hp⟩⟩ := forget.injective he
  exact congrArg read hp'

end Cslib.Complexity.Graph.RotationSystem
