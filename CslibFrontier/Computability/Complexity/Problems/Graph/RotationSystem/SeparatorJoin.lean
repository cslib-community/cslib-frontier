/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder
public import CslibFrontier.Computability.Complexity.Problems.Graph.SeparatorSide
public import Mathlib.GroupTheory.Perm.List
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletionTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeEndJoin
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Transport
import CslibFrontier.Foundations.GroupTheory.Perm.ListSplice

/-!
# Reassembling rotations of separator pieces

Each piece has a local rotation with an extra nonloop marker between the two terminals.
Glue along the markers in the specified piece order, delete the remaining marker, and
read each surviving dart as its original indexed edge end.
-/

public section

namespace Cslib.Complexity.Graph.RotationSystem

/-- Cutting out the rooted dart keeps the other source darts in the same cyclic order. -/
private theorem sourceTail_formPerm_skip {G : Graph} (r : RotationSystem G) (o : Dart G) :
    (r.sourceTail o).Nodup ∧
      ∀ {a b : Dart G}, a.vertex = o.vertex → a ≠ o → b ≠ o →
        ((r.sourceTail o).formPerm a = b ↔
          r.rotate a = b ∨ r.rotate a = o ∧ r.rotate o = b) := by
  have cycle : (o :: r.sourceTail o).Nodup ∧ ∀ a : Dart G, a.vertex = o.vertex →
      (o :: r.sourceTail o).formPerm a = r.rotate a := by
    simpa only [id_eq, List.map_id] using r.formPerm_map_sourceTail o id (Set.injOn_id _)
  refine ⟨(List.nodup_cons.mp cycle.1).2, fun {a b} ha hao hbo => ?_⟩
  simpa only [List.nil_append, cycle.2 a ha, cycle.2 o rfl] using
    List.formPerm_skip_letter [] (r.sourceTail o) o a b cycle.1 hao hbo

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
  have hL := endpoints_declared_of_edge_sublist glued.endpointsDeclared hV
    (hE.symm ▸ List.eraseIdx_sublist _ _)
  have trimRev := lift_reverse_of_index_and_tag trim (fun i => if i < m.1.val then i else i + 1)
    (fun d => (coords d).2.2) (fun d => (coords d).2.1)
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
    by_cases hi : i = root
    · subst i
      simp [hmem root, avoids]
    · simp [hmem i, hi, avoids]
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
    have ht := glued.vertex_at_terminals (trim a)
    have he := hends (glued.liftDart (trim a)).1
    rw [he.1, he.2] at ht
    exact ht
  have labels (a b : Dart L) : (e a).vertex = (e b).vertex ↔ a.vertex = b.vertex := by
    by_cases hf : a.vertex = m.vertex
    · rw [hf, (joinedEnds a).1.mp hf]
      exact eq_comm.trans ((joinedEnds b).1.symm.trans eq_comm)
    by_cases hb : a.vertex = m.reverse.vertex
    · rw [hb, (joinedEnds a).2.mp hb]
      exact eq_comm.trans ((joinedEnds b).2.symm.trans eq_comm)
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
  have s_rotate (a : Dart L) : s.rotate (e a) = e (q.rotate a) := by simp [s, transport]
  have terminal (o : Dart K) (ho : o.1 = m.1) (hon : o.vertex ≠ o.reverse.vertex)
      (word : List (Dart G)) (hw : (t.sourceTail o).filterMap reader = word)
      (a : Dart L) (ha : (trim a).vertex = o.vertex) : word.formPerm (e a) = e (q.rotate a) := by
    have removed {x : Dart K} (hx : x.vertex = o.vertex) (h : x.1 = m.1) : x = o := by
      rcases Dart.eq_or_eq_reverse_of_edge_eq (h.trans ho.symm) with h | h
      · exact h
      · exact (hon (hx.symm.trans (congrArg Dart.vertex h))).elim
    have survives (x) (hx : x ∈ t.sourceTail o) : x ∈ Set.range trim := by
      obtain ⟨hv, hne⟩ := (t.mem_sourceTail_iff o x).mp hx
      exact (trimRange x).mpr (fun h => hne (removed hv h))
    let readOr (d : Dart K) := (reader d).getD (e a)
    have hread (b : Dart L) : readOr (trim b) = e b := by simp [readOr, read_trim]
    have hmap : word = (t.sourceTail o).map readOr := by
      rw [← hw, List.filterMap_eq_map_iff_forall_eq_some]
      intro x hx
      obtain ⟨b, rfl⟩ := survives x hx
      rw [read_trim, hread]
    have hinj : Set.InjOn readOr {x | x ∈ t.sourceTail o} := by
      intro x hx y hy he
      obtain ⟨b, rfl⟩ := survives x hx
      obtain ⟨c, rfl⟩ := survives y hy
      exact congrArg trim (e.injective ((hread b).symm.trans (he.trans (hread c))))
    have hne (b : Dart L) : trim b ≠ o := fun he =>
      ((trimRange (trim b)).mp ⟨b, rfl⟩) ((congrArg Prod.fst he).trans ho)
    obtain ⟨hn, hskip⟩ := sourceTail_formPerm_skip t o
    have hcycle : (t.sourceTail o).formPerm (trim a) = trim (q.rotate a) := by
      apply (hskip ha (hne a) (hne (q.rotate a))).mpr
      rcases (step a (q.rotate a)).mp rfl with h | ⟨tag, h, h'⟩
      · exact Or.inl h
      · have hz : (m.1, tag) = o := removed
          ((congrArg Dart.vertex h).symm.trans ((t.vertex_rotate (trim a)).trans ha)) rfl
        exact Or.inr ⟨h.trans hz, hz ▸ h'⟩
    calc
      word.formPerm (e a) = ((t.sourceTail o).map readOr).formPerm (readOr (trim a)) := by
        rw [hmap, hread]
      _ = readOr ((t.sourceTail o).formPerm (trim a)) :=
        List.formPerm_map_apply_of_injOn _ hn _ hinj ((t.mem_sourceTail_iff _ _).mpr ⟨ha, hne a⟩)
      _ = e (q.rotate a) := hcycle ▸ hread (q.rotate a)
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
    rw [s_rotate]
    exact terminal m rfl glued.terminals_ne front frontWord a ha
  · intro d hd
    obtain ⟨a, rfl⟩ := e.surjective d
    have ha : (trim a).vertex = m.reverse.vertex := (coords a).1.trans ((joinedEnds a).2.mpr hd)
    rw [s_rotate]
    have hne : m.reverse.vertex ≠ m.reverse.reverse.vertex := by
      simpa only [Dart.reverse_reverse] using glued.terminals_ne.symm
    exact terminal m.reverse rfl hne back backWord a ha
  intro i d hf hb
  obtain ⟨a, ha⟩ := pack_surj ⟨i, d⟩
  have hread : e a = (payload i d).val := congrArg read ha
  have htag : lift a = ⟨i, d.val⟩ := congrArg forget ha
  have hn₁ : a.vertex ≠ m.vertex := fun h =>
    hf (by simpa only [hread, hvertex] using (joinedEnds a).1.mp h)
  have hn₂ : a.vertex ≠ m.reverse.vertex := fun h =>
    hb (by simpa only [hread, hvertex] using (joinedEnds a).2.mp h)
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
  rw [← hread, s_rotate]
  have hp' : pack (q.rotate a) = ⟨i, ⟨(r i).rotate d.val, hp⟩⟩ := forget.injective he
  exact congrArg read hp'

end Cslib.Complexity.Graph.RotationSystem
