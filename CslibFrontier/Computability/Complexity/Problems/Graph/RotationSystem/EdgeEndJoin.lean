/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CertificateCycles
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.VertexMerge
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.DisjointGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletionTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.VertexJoinGenus
import CslibFrontier.Foundations.GroupTheory.Perm.CycleSurgery
import CslibFrontier.Foundations.GroupTheory.Perm.InvariantPredicate

/-!
# Joining both ends of two edges

The two endpoint pairs of nonloop marker edges in different components can be identified
by vertex-corner swaps. The first swap joins their components and makes the two opposite
marker darts cofacial. The second identification then preserves numerical genus zero.
Deleting the duplicate marker then yields the actual glued rotation. Its successor is
described in the original dart coordinates by the two swaps and one possible skip.
The clockwise tails at the retained marker use the original dart coordinates.
Joining an ordered list of disjoint pieces reverses the order of the blocks at the
opposite terminal and preserves each block's internal order.
-/

public section

namespace Cslib.Complexity.Graph.RotationSystem

open Equiv RotationCertificate Perm.CycleSurgery

private theorem faceNext_reverse {G : Graph} (r : RotationSystem G) (d : Dart G) :
    r.faceNext d.reverse = r.rotate.symm d :=
  congrArg r.rotate.symm (Dart.reverse_reverse d)

private theorem faceNext_reverse_vertex {G : Graph} (r : RotationSystem G) (d : Dart G) :
    (r.faceNext d.reverse).vertex = d.vertex := by
  rw [faceNext_reverse, r.vertex_rotate_symm]

private theorem mergeDartEquiv_reverse_vertices {G : Graph} (r : RotationSystem G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (a b : Dart G)
    (hb : b.vertex ≠ b.reverse.vertex) (hsep : ¬SameComponent G a.vertex b.vertex) :
    let h := r.faceNext a.reverse
    let k := r.faceNext b.reverse
    let e := mergeDartEquiv h k
    (e a.reverse).vertex = a.reverse.vertex ∧ (e b.reverse).vertex = b.reverse.vertex := by
  have unchanged (d : Dart G) (hd : d.vertex ≠ b.vertex) :
      (mergeDartEquiv (r.faceNext a.reverse) (r.faceNext b.reverse) d).vertex = d.vertex := by
    simp only [vertex_mergeDartEquiv, faceNext_reverse_vertex, Function.update_of_ne hd, id_eq]
  exact ⟨unchanged a.reverse (fun he => hsep (he ▸ sameComponent_reverse hG a)),
    unchanged b.reverse hb.symm⟩

private theorem sameCycle_after_join_swap {α : Type} [Finite α] [DecidableEq α]
    (f : Equiv.Perm α) {x y : α} (hne : x ≠ y) (hsep : ¬f.SameCycle x y) :
    (Equiv.swap x y * f).SameCycle x y := by
  let g := Equiv.swap x y * f
  by_contra hn
  have joined := (card_orbits_swap_mul f x y hne).2 hsep
  have undo := (card_orbits_swap_mul g x y hne).2 hn
  rw [Equiv.swap_mul_self_mul] at undo
  change Nat.card (Quotient (Perm.SameCycle.setoid g)) + 1 = _ at joined
  omega

/-- Identify corresponding ends of two nonloop marker edges in different components. The
first join swaps the clockwise successors immediately preceding the forward marker darts.
Their reverse darts then lie on one face, allowing the second join at those darts. Both
indexed markers remain in the result with corresponding endpoints identified, and the
constructed rotation has numerical genus zero. -/
theorem numericalGenusZero_mergeEdgeEnds {G : Graph} (r : RotationSystem G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hr : r.NumericalGenusZero)
    (a b : Dart G) (ha : a.vertex ≠ a.reverse.vertex) (hb : b.vertex ≠ b.reverse.vertex)
    (hsep : ¬SameComponent G a.vertex b.vertex) :
    let h := r.faceNext a.reverse
    let k := r.faceNext b.reverse
    let e := mergeDartEquiv h k
    let a' := e a.reverse
    let b' := e b.reverse
    ∃ (h₁ : h.vertex ≠ k.vertex) (h₂ : a'.vertex ≠ b'.vertex),
      let f := e.trans (mergeDartEquiv a' b')
      ((r.mergeVertices h k h₁).mergeVertices a' b' h₂).NumericalGenusZero ∧
        (f a).vertex = (f b).vertex ∧ (f a.reverse).vertex = (f b.reverse).vertex ∧
        (f a).vertex ≠ (f a.reverse).vertex := by
  classical
  dsimp only
  let h := r.faceNext a.reverse
  let k := r.faceNext b.reverse
  let e := mergeDartEquiv h k
  let a' := e a.reverse
  let b' := e b.reverse
  have hh : h.vertex = a.vertex := faceNext_reverse_vertex r a
  have hk : k.vertex = b.vertex := faceNext_reverse_vertex r b
  have hnot : ¬SameComponent G h.vertex k.vertex := hh.symm ▸ hk.symm ▸ hsep
  have h₁ : h.vertex ≠ k.vertex := fun he => hnot (he ▸ .refl (vertex_mem hG h))
  have differentFaces : ¬r.faceNext.SameCycle h k :=
    fun he => hnot (r.sameComponent_of_sameFace hG he)
  obtain ⟨av, bv⟩ := mergeDartEquiv_reverse_vertices r hG a b hb hsep
  have h₂ : a'.vertex ≠ b'.vertex := fun he => hsep ((sameComponent_reverse hG a).trans
    ((av.symm.trans (he.trans bv)).symm ▸ (sameComponent_reverse hG b).symm))
  let s := r.mergeVertices h k h₁
  let g := Equiv.swap h k * r.faceNext
  have hg : g.SameCycle h k :=
    sameCycle_after_join_swap r.faceNext (fun he => h₁ (congrArg Dart.vertex he)) differentFaces
  have semiconj : Function.Semiconj e g s.faceNext :=
    fun d => (r.faceNext_mergeVertices h k h₁ d).symm
  have cofacial : s.faceNext.SameCycle a' b' := by
    have fa : s.faceNext a' = e k :=
      (semiconj a.reverse).symm.trans (congrArg e (swap_apply_left h k))
    have fb : s.faceNext b' = e h :=
      (semiconj b.reverse).symm.trans (congrArg e (swap_apply_right h k))
    exact Perm.sameCycle_apply_right.mp <| Perm.sameCycle_apply_left.mp <|
      fa.symm ▸ fb.symm ▸ (hg.map_of_semiconj semiconj).symm
  have endpoint := vertex_mergeDartEquiv a' b'
  refine ⟨h₁, h₂, s.numericalGenusZero_mergeVertices (mergeGraph_endpoints_declared h k hG)
    (r.numericalGenusZero_mergeVertices_of_not_sameComponent hG hr h k h₁ hnot) a' b' h₂ cofacial,
    ?_, ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.trans_apply, endpoint, endpoint,
      vertex_mergeDartEquiv h k a, vertex_mergeDartEquiv h k b, ← hh, ← hk,
      Function.update_self, Function.update_of_ne h₁, id_eq]
  · rw [Equiv.trans_apply, Equiv.trans_apply, endpoint, endpoint,
      Function.update_self, Function.update_of_ne h₂, id_eq]
  · have frontA : (e a).vertex = a.vertex := by
      simp only [e, vertex_mergeDartEquiv, Function.update_of_ne (mt hh.trans h₁), id_eq]
    have otherB : a.vertex ≠ b'.vertex :=
      bv.symm ▸ fun he => hsep (he.symm ▸ (sameComponent_reverse hG b).symm)
    rwa [Equiv.trans_apply, Equiv.trans_apply, endpoint, endpoint, frontA,
      Function.update_of_ne otherB, Function.update_of_ne h₂, id_eq, av]

private theorem lifted_rotationWord_eq {G H : Graph} (s : RotationSystem H)
    (lift : Dart H ↪ Dart G) (root : Dart H) (tail : List ℕ)
    (hn : ((lift root).index :: tail).Nodup)
    (hstep : ∀ d, d.vertex = root.vertex →
      ((lift root).index :: tail).formPerm (lift d).index = (lift (s.rotate d)).index) :
    (List.range (Function.minimalPeriod s.rotate root)).map
      (fun n => (lift (s.rotate^[n] root)).index) = (lift root).index :: tail := by
  let word := (lift root).index :: tail
  have hpow (n : ℕ) :
      (word.formPerm ^ n) (lift root).index = (lift (s.rotate^[n] root)).index := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, ih, Function.iterate_succ_apply']
      exact hstep _ (Perm.iterate_eq_pow s.rotate n ▸
        (s.sameCycle_iff _ _).mp ((Perm.SameCycle.refl s.rotate root).pow_left (n := n)))
  have hi : Function.Injective (fun d => (lift d).index) := fun _ _ h =>
    lift.injective ((Dart.indexEquiv G).injective (Fin.ext h))
  have hrecur (n : ℕ) : s.rotate^[n] root = root ↔ word.length ∣ n := by
    rw [← hi.eq_iff, ← hpow n, List.formPerm_pow_apply_head _ _ hn]
    have hpos : 0 < word.length := Nat.zero_lt_succ _
    have hm := Nat.mod_lt n hpos
    change word[n % word.length] = word[0] ↔ _
    rw [hn.getElem_inj_iff, Nat.dvd_iff_mod_eq_zero]
  have hlen : Function.minimalPeriod s.rotate root = word.length :=
    Nat.dvd_antisymm
      (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp ((hrecur word.length).mpr dvd_rfl))
      ((hrecur _).mp Function.iterate_minimalPeriod)
  change _ = word
  refine List.ext_getElem (by simp [hlen]) fun n hn₁ hn₂ => ?_
  simp only [List.getElem_map, List.getElem_range, ← hpow n,
    List.formPerm_pow_apply_head _ _ hn, word, Nat.mod_eq_of_lt hn₂]

private theorem lifted_rotationWord_of_skip {G H : Graph} (s : RotationSystem H)
    (lift : Dart H ↪ Dart G) {names : ℕ → ℕ} {splice f : Perm (Dart G)}
    {b x y : Dart G} {w : Dart H} {p : Dart G → Prop} {tail : List ℕ}
    (hcoords : ∀ d, d.vertex = names (lift d).vertex)
    (hrange : ∀ d, d ∈ Set.range lift ↔ d.1 ≠ b.1)
    (hstep : ∀ u v, s.rotate u = v ↔ splice (lift u) = lift v ∨
      ∃ tag, splice (lift u) = (b.1, tag) ∧ splice (b.1, tag) = lift v)
    (hw : lift w = x) (hname : ∀ d : Dart G, names d.vertex = x.vertex ↔ p d)
    (hpx : p x) (hy_edge : y.1 = b.1) (hpy : p y) (hpy' : ¬p y.reverse)
    (hagree : ∀ d, p d → splice d = f d) (hmem : ∀ d, p d → p (f d))
    (hn : (x.index :: tail).Nodup)
    (hform : ∀ d c, p d → d ≠ y → c ≠ y → (f d = c ∨ f d = y ∧ f y = c) →
      (x.index :: tail).formPerm d.index = c.index) :
    (List.range (Function.minimalPeriod s.rotate w)).map
      (fun i => (lift (s.rotate^[i] w)).index) = x.index :: tail := by
  have hwv : w.vertex = x.vertex := (hcoords w).trans ((hname _).mpr (hw.symm ▸ hpx))
  have hne (d : Dart H) : lift d ≠ y :=
    fun he => (hrange (lift d)).mp ⟨d, rfl⟩ ((congrArg Prod.fst he).trans hy_edge)
  refine (lifted_rotationWord_eq s lift w tail (by simpa only [hw] using hn) fun d hd => ?_).trans
    (by rw [hw])
  have hpd : p (lift d) := (hname _).mp ((hcoords d).symm.trans (hd.trans hwv))
  have hskip : f (lift d) = lift (s.rotate d) ∨ f (lift d) = y ∧ f y = lift (s.rotate d) := by
    rcases (hstep d (s.rotate d)).mp rfl with h1 | ⟨tag, h1, h2⟩
    · exact Or.inl ((hagree _ hpd).symm.trans h1)
    · rw [hagree _ hpd] at h1
      have htag : (b.1, tag) = y :=
        (Dart.eq_or_eq_reverse_of_edge_eq (d := (b.1, tag)) (e := y) hy_edge.symm).resolve_right
          fun hrev => hpy' (hrev ▸ h1 ▸ hmem _ hpd)
      exact Or.inr ⟨h1.trans htag, by rw [← hagree y hpy, ← htag]; exact h2⟩
  rw [hw]
  exact hform (lift d) (lift (s.rotate d)) hpd (hne d) (hne (s.rotate d)) hskip

/-- Indexing the clockwise tail gives the part of the certificate cycle word after its root. -/
theorem sourceTail_map_index {G : Graph} (r : RotationSystem G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (d : Dart G) :
    (r.sourceTail d).map Dart.index = (cycleWord (ofRotation r) d.index).tail := by
  rw [cycleWord_eq_map_range (verifyRotation_ofRotation r hG), decode_ofRotation r hG,
    r.map_range_eq_cons_sourceTail d Dart.index, List.tail_cons]

private theorem lift_reverse_of_index_and_tag {G H : Graph} (lift : Dart H → Dart G)
    (index : ℕ → ℕ) (hi : ∀ d, (lift d).1.val = index d.1.val)
    (ht : ∀ d, (lift d).2 = d.2) (d : Dart H) :
    lift d.reverse = (lift d).reverse :=
  Prod.ext (Fin.ext ((hi d.reverse).trans (hi d).symm))
    ((ht d.reverse).trans (congrArg Bool.not (ht d).symm))

open Classical in
/-- Glue two nonloop marker edges from different components, retaining `a` and deleting `b`.
The graph identifies the two pairs of endpoint names and keeps the original edge list with
only the selected occurrence removed. In the original dart coordinates, the successor
swaps at the two predecessors of the forward markers and at the two reverse markers;
when the result points to a deleted end, it continues through that end. Every surviving
dart has a unique preimage in the glued rotation. The typed dart tails at the retained
marker list the two old tails in forward order at its first end and reversed block order
at its other end, with the direction of each tail preserved. -/
theorem exists_numericalGenusZero_glueMarkerEdges {G : Graph} (r : RotationSystem G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hr : r.NumericalGenusZero)
    (a b : Dart G) (ha : a.vertex ≠ a.reverse.vertex) (hb : b.vertex ≠ b.reverse.vertex)
    (hsep : ¬SameComponent G a.vertex b.vertex) :
    let names := Function.update id b.reverse.vertex a.reverse.vertex ∘
      Function.update id b.vertex a.vertex
    let splice := r.rotate * swap (r.faceNext a.reverse) (r.faceNext b.reverse) *
      swap a.reverse b.reverse
    ∃ (H : Graph) (s : RotationSystem H) (lift : Dart H ↪ Dart G),
      H.vertices = (G.relabel names).vertices ∧
      H.edges = (G.relabel names).edges.eraseIdx b.1.val ∧ s.NumericalGenusZero ∧
      (∀ d, d.vertex = names (lift d).vertex ∧ (lift d).2 = d.2 ∧
        (lift d).1.val = if d.1.val < b.1.val then d.1.val else d.1.val + 1) ∧
      (∀ d, d ∈ Set.range lift ↔ d.1 ≠ b.1) ∧
      (∀ x y, s.rotate x = y ↔ splice (lift x) = lift y ∨
        ∃ tag, splice (lift x) = (b.1, tag) ∧ splice (b.1, tag) = lift y) ∧
      ∃ u, lift u = a ∧ lift u.reverse = a.reverse ∧
        (s.sourceTail u).map lift = r.sourceTail a ++ r.sourceTail b ∧
        (s.sourceTail u.reverse).map lift = r.sourceTail b.reverse ++ r.sourceTail a.reverse := by
  dsimp only
  let h := r.faceNext a.reverse
  let k := r.faceNext b.reverse
  let e := mergeDartEquiv h k
  let a' := e a.reverse
  let b' := e b.reverse
  let f := e.trans (mergeDartEquiv a' b')
  let names := Function.update id b.reverse.vertex a.reverse.vertex ∘
    Function.update id b.vertex a.vertex
  let splice := r.rotate * swap h k * swap a.reverse b.reverse
  obtain ⟨h₁, h₂, hgenus, hfront, hback, hnonloop⟩ :=
    r.numericalGenusZero_mergeEdgeEnds hG hr a b ha hb hsep
  let t := (r.mergeVertices h k h₁).mergeVertices a' b' h₂
  have hh : h.vertex = a.vertex := faceNext_reverse_vertex r a
  have hk : k.vertex = b.vertex := faceNext_reverse_vertex r b
  obtain ⟨av, bv⟩ : a'.vertex = a.reverse.vertex ∧ b'.vertex = b.reverse.vertex :=
    mergeDartEquiv_reverse_vertices r hG a b hb hsep
  have hgraph : mergeGraph a' b' = G.relabel names := by
    change (G.relabel (Function.update id k.vertex h.vertex)).relabel
      (Function.update id b'.vertex a'.vertex) = G.relabel names
    rw [hh, hk, av, bv]
    exact Graph.ext (by simp [Graph.relabel, names])
      (by simp [Graph.relabel, names, Function.comp_def])
  have hcoords (d : Dart G) : (f d).vertex = names d.vertex := by
    simp [f, e, vertex_mergeDartEquiv, av, bv, hh, hk, names]
  have hrotate (d : Dart G) : t.rotate (f d) = f (splice d) := by
    change ((r.mergeVertices h k h₁).mergeVertices a' b' h₂).rotate
      (mergeDartEquiv a' b' (e d)) = mergeDartEquiv a' b' (e (splice d))
    rw [rotate_mergeVertices, permCongr_apply, symm_apply_apply, Perm.mul_apply,
      (e.injective.map_swap a.reverse b.reverse d).symm,
      rotate_mergeVertices, permCongr_apply, symm_apply_apply]
    rfl
  have hb' : (f b).vertex ≠ (f b.reverse).vertex := hfront ▸ hback ▸ hnonloop
  have htag (tag : Bool) : f (b.1, tag) = ((f b).1, tag) := by cases tag <;> rfl
  have hnb : Dart.vertex (G := mergeGraph a' b') ((f b).1, false) ≠
      Dart.vertex ((f b).1, true) := by
    rw [← htag false, ← htag true]
    rcases b with ⟨i, _ | _⟩ <;> first | exact hb' | exact hb'.symm
  obtain ⟨H, s, e', hV, hEdges, hz, he', hstep⟩ := t.exists_numericalGenusZero_deleteNonloopEdge
    (mergeGraph_endpoints_declared a' b' (mergeGraph_endpoints_declared h k hG))
    hgenus (f b).1 hnb
  let lift := e'.trans f.symm.toEmbedding
  have hLift (d : Dart H) : f (lift d) = e' d := f.apply_symm_apply _
  have coords (d : Dart H) : d.vertex = names (lift d).vertex ∧ (lift d).2 = d.2 ∧
      (lift d).1.val = if d.1.val < b.1.val then d.1.val else d.1.val + 1 := by
    have hc := he' d
    rw [← hLift d, hcoords] at hc
    exact ⟨hc.1.symm, hc.2.1, hc.2.2⟩
  have hEdges' : H.edges = (G.relabel names).edges.eraseIdx b.1.val := hgraph ▸ hEdges
  have hSize : H.edges.length + 1 = G.edges.length := by
    have := b.1.isLt
    rw [hEdges', List.length_eraseIdx_of_lt (by simp [Graph.relabel])]
    simp only [Graph.relabel, List.length_map]; omega
  let castIndex := finCongr hSize.symm
  let removed := castIndex b.1
  have hskipIndex (d : Dart H) : castIndex (lift d).1 = removed.succAbove d.1 := by
    ext
    simp only [castIndex, finCongr_apply, Fin.val_cast, (coords d).2.2, Fin.succAbove,
      Fin.lt_def, Fin.val_castSucc, removed]
    split_ifs <;> rfl
  have hrange (d : Dart G) : d ∈ Set.range lift ↔ d.1 ≠ b.1 := by
    have hsurvivor : castIndex d.1 ∈ Set.range removed.succAbove ↔ d.1 ≠ b.1 := by
      simp [Fin.range_succAbove, removed]
    rw [← hsurvivor]
    exact ⟨fun ⟨x, hx⟩ => ⟨x.1, hx ▸ (hskipIndex x).symm⟩, fun ⟨j, hj⟩ =>
      ⟨(j, d.2), Prod.ext (castIndex.injective ((hskipIndex (j, d.2)).trans hj))
        (coords (j, d.2)).2.1⟩⟩
  have hstep (x y : Dart H) : s.rotate x = y ↔ splice (lift x) = lift y ∨
      ∃ tag, splice (lift x) = (b.1, tag) ∧ splice (b.1, tag) = lift y := by
    simpa only [← hLift, ← htag, hrotate, f.injective.eq_iff] using hstep x y
  -- Each swap acts only at one of the two pairs of endpoint fibers.
  have differentEnds {x y : Dart G} (hx : SameComponent G a.vertex x.vertex)
      (hy : SameComponent G b.vertex y.vertex) : x.vertex ≠ y.vertex :=
    fun he => hsep (hx.trans (he.symm ▸ hy.symm))
  have hab := differentEnds (.refl (vertex_mem hG a)) (.refl (vertex_mem hG b))
  have hab' := differentEnds (.refl (vertex_mem hG a)) (sameComponent_reverse hG b)
  have ha'b := differentEnds (sameComponent_reverse hG a) (.refl (vertex_mem hG b))
  have ha'b' := differentEnds (sameComponent_reverse hG a) (sameComponent_reverse hG b)
  let front (d : Dart G) := d.vertex = a.vertex ∨ d.vertex = b.vertex
  let back (d : Dart G) := d.vertex = a.reverse.vertex ∨ d.vertex = b.reverse.vertex
  have disjoint (d : Dart G) (hf : front d) (hb' : back d) : False := by
    rcases hf with he | he <;> rcases hb' with hr' | hr'
    exacts [ha (he.symm.trans hr'), hab' (he.symm.trans hr'),
      ha'b (hr'.symm.trans he), hb (he.symm.trans hr')]
  have nameFront (d : Dart G) : names d.vertex = a.vertex ↔ front d := by
    by_cases hf : d.vertex = b.vertex <;> by_cases hb' : d.vertex = b.reverse.vertex <;>
      simp [names, front, hf, hb', hb.symm, ha.symm, hab', hab'.symm]
  have nameBack (d : Dart G) : names d.vertex = a.reverse.vertex ↔ back d := by
    by_cases hf : d.vertex = b.vertex <;> by_cases hb' : d.vertex = b.reverse.vertex <;>
      simp [names, back, hf, hb', hab', ha, ha'b.symm, hb, hb.symm]
  let before := r.rotate * swap (r.rotate.symm a) (r.rotate.symm b)
  let after := r.rotate * swap a.reverse b.reverse
  have hswapMem (p : Dart G → Prop) (d x y : Dart G)
      (hx : p x) (hy : p y) (hd : p d) : p (swap x y d) :=
    (Equiv.predicate_swap p x y (iff_of_true hx hy) d).mpr hd
  have hbefore (d : Dart G) (hd : front d) : splice d = before d := by
    have hda : d ≠ a.reverse := fun he => disjoint d hd (Or.inl (congrArg Dart.vertex he))
    have hdb : d ≠ b.reverse := fun he => disjoint d hd (Or.inr (congrArg Dart.vertex he))
    change (r.rotate * swap h k) (swap a.reverse b.reverse d) = _
    rw [swap_apply_of_ne_of_ne hda hdb]
    simp only [h, k, faceNext_reverse, before]
  have hafter (d : Dart G) (hd : back d) : splice d = after d := by
    let e := swap a.reverse b.reverse d
    have he : back e := hswapMem back d a.reverse b.reverse (Or.inl rfl) (Or.inr rfl) hd
    have heh : e ≠ h := fun he' => disjoint e (Or.inl ((congrArg Dart.vertex he').trans hh)) he
    have hek : e ≠ k := fun he' => disjoint e (Or.inr ((congrArg Dart.vertex he').trans hk)) he
    change r.rotate (swap h k e) = r.rotate e
    rw [swap_apply_of_ne_of_ne heh hek]
  have beforeMem (d : Dart G) (hd : front d) : front (before d) := by
    simpa only [before, Perm.mul_apply, front, r.vertex_rotate] using
      hswapMem front d (r.rotate.symm a) (r.rotate.symm b)
        (Or.inl (r.vertex_rotate_symm a)) (Or.inr (r.vertex_rotate_symm b)) hd
  have afterMem (d : Dart G) (hd : back d) : back (after d) := by
    simpa only [after, Perm.mul_apply, back, r.vertex_rotate] using
      hswapMem back d a.reverse b.reverse (Or.inl rfl) (Or.inr rfl) hd
  have ret : a.1 ≠ b.1 := fun he =>
    (Dart.eq_or_eq_reverse_of_edge_eq he).elim (fun h => hab (congrArg Dart.vertex h))
      (fun h => hab' (congrArg Dart.vertex h))
  obtain ⟨u, hu⟩ := (hrange a).mpr ret
  have hv : lift u.reverse = a.reverse := by
    rw [← hu]
    exact lift_reverse_of_index_and_tag lift (fun i => if i < b.1.val then i else i + 1)
      (fun d => (coords d).2.2) (fun d => (coords d).2.1) u
  let word (d : Dart G) := cycleWord (ofRotation r) d.index
  have hc : verifyRotation G (ofRotation r) = true := verifyRotation_ofRotation r hG
  have nodupHeads (x y : Dart G) (hxy : x.vertex ≠ y.vertex) :
      (x.index :: ((word x).tail ++ (word y).tail)).Nodup ∧
      (x.index :: ((word y).tail ++ (word x).tail)).Nodup := by
    have hn : (word x ++ (word y).tail).Nodup := List.nodup_append'.mpr
      ⟨nodup_cycleWord hc x, (nodup_cycleWord hc y).sublist (List.tail_sublist _),
        List.disjoint_left.mpr fun _ hx hy =>
          List.disjoint_left.mp (disjoint_cycleWord hc x y hxy) hx (List.mem_of_mem_tail hy)⟩
    exact ⟨hn, (List.Perm.cons _ List.perm_append_comm).nodup_iff.mp hn⟩
  have indexInjective : Function.Injective (Dart.index (G := G)) :=
    fun _ _ h => (Dart.indexEquiv G).injective (Fin.ext h)
  have typedTail {d : Dart H} {head : Dart G} (hhead : lift d = head) {tail : List (Dart G)}
      (h : ((List.range (Function.minimalPeriod s.rotate d)).map
        (fun i => (lift (s.rotate^[i] d)).index)) = head.index :: tail.map Dart.index) :
      (s.sourceTail d).map lift = tail := by
    apply List.map_injective_iff.mpr indexInjective
    rw [List.map_map]
    change (s.sourceTail d).map (fun x => (lift x).index) = tail.map Dart.index
    simpa only [s.map_range_eq_cons_sourceTail d (fun x => (lift x).index), hhead,
      List.cons.injEq, true_and] using h
  refine ⟨H, s, lift, hV.trans (congrArg Graph.vertices hgraph), hEdges', hz, coords, hrange,
    hstep, u, hu, hv, ?_, ?_⟩
  · apply typedTail hu
    rw [List.map_append, r.sourceTail_map_index hG, r.sourceTail_map_index hG]
    exact lifted_rotationWord_of_skip s lift (fun d => (coords d).1) hrange hstep hu nameFront
      (Or.inl rfl) rfl (Or.inr rfl) (fun hb' => disjoint b.reverse hb' (Or.inr rfl))
      hbefore beforeMem (nodupHeads a b hab).1 fun d c hfd hd hc' hs =>
        (formPerm_cycleWord_join_skip_iff r hG a b d c hab hfd hd hc').1.mpr hs
  · apply typedTail hv
    rw [List.map_append, r.sourceTail_map_index hG, r.sourceTail_map_index hG]
    exact lifted_rotationWord_of_skip s lift (y := b.reverse) (fun d => (coords d).1) hrange
      hstep hv nameBack (Or.inl rfl) rfl (Or.inr rfl)
      (fun hb' => disjoint b (Or.inr rfl) (by simpa only [Dart.reverse_reverse] using hb'))
      hafter afterMem (nodupHeads a.reverse b.reverse ha'b').2 fun d c hbd hd hc' hs =>
        (formPerm_cycleWord_join_skip_iff r hG a.reverse b.reverse d c ha'b' hbd hd hc').2.mpr hs

/-- Glue a marked edge from each of two genus-zero rotations. The surviving darts retain their
source summands and indices, with precisely the two right marker darts omitted. Rotation
successors at interior vertices stay in their original summands. At the retained marker the
left tail precedes the right tail, with the block order reversed at the other end. -/
private theorem exists_numericalGenusZero_glueDisjointMarkerEdges {G H : Graph}
    (r : RotationSystem G)
    (s : RotationSystem H) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hH : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices)
    (hr : r.NumericalGenusZero) (hs : s.NumericalGenusZero)
    (a : Dart G) (b : Dart H) (ha : a.vertex ≠ a.reverse.vertex)
    (hb : b.vertex ≠ b.reverse.vertex) :
    let rightName (v : ℕ) :=
      if v = b.vertex then 2 * a.vertex
      else if v = b.reverse.vertex then 2 * a.reverse.vertex else 2 * v + 1
    ∃ (K : Graph) (t : RotationSystem K) (lift : Dart K ↪ Dart G ⊕ Dart H) (u : Dart K),
      K.vertices = G.vertices.map (2 * ·) ++ H.vertices.map rightName ∧
      (∀ v ∈ K.incidenceVertices, v ∈ K.vertices) ∧ t.NumericalGenusZero ∧
      (∀ d, d.vertex = Sum.elim (fun x => 2 * x.vertex) (fun x => rightName x.vertex) (lift d)) ∧
      (∀ d, lift d.reverse = Sum.map Dart.reverse Dart.reverse (lift d)) ∧
      (∀ x, x ∈ Set.range lift ↔ x ≠ .inr b ∧ x ≠ .inr b.reverse) ∧
      (∀ d, (match lift d with
        | .inl x => x.vertex ≠ a.vertex ∧ x.vertex ≠ a.reverse.vertex
        | .inr x => x.vertex ≠ b.vertex ∧ x.vertex ≠ b.reverse.vertex) →
        lift (t.rotate d) = Sum.map r.rotate s.rotate (lift d)) ∧
      lift u = .inl a ∧ u.vertex ≠ u.reverse.vertex ∧
      (t.sourceTail u).map lift =
        (r.sourceTail a).map Sum.inl ++ (s.sourceTail b).map Sum.inr ∧
      (t.sourceTail u.reverse).map lift =
        (s.sourceTail b.reverse).map Sum.inr ++ (r.sourceTail a.reverse).map Sum.inl := by
  intro rightName
  let e := disjointDartEquiv G H
  let A := e (.inl a)
  let B := e (.inr b)
  let q := r.disjointUnion s
  let names := Function.update id B.reverse.vertex A.reverse.vertex ∘
    Function.update id B.vertex A.vertex
  have rev (d : Dart G ⊕ Dart H) := reverse_disjointDartEquiv G H d
  have revA : e (.inl a.reverse) = A.reverse := rev (.inl a)
  have revB : e (.inr b.reverse) = B.reverse := rev (.inr b)
  have left (d : Dart G) : (e (.inl d)).vertex = 2 * d.vertex :=
    vertex_disjointDartEquiv_inl G H d
  have right (d : Dart H) : (e (.inr d)).vertex = 2 * d.vertex + 1 :=
    vertex_disjointDartEquiv_inr G H d
  have arv : A.reverse.vertex = 2 * a.reverse.vertex :=
    (congrArg Dart.vertex revA).symm.trans (left _)
  have brv : B.reverse.vertex = 2 * b.reverse.vertex + 1 :=
    (congrArg Dart.vertex revB).symm.trans (right _)
  have av : A.vertex = 2 * a.vertex := left a
  have bv : B.vertex = 2 * b.vertex + 1 := right b
  have hEnd := endpoints_declared_disjointUnion G H hG hH
  have hsep : ¬SameComponent (G.disjointUnion H) A.vertex B.vertex :=
    fun he => (sameComponent_disjointUnion_iff hG hH (.inl a) (.inr b)).mp he
  obtain ⟨K, t, emb, hV, hE, hz, coords, range, step, u, hu, _, hf, hb'⟩ :=
    q.exists_numericalGenusZero_glueMarkerEdges hEnd
      (r.numericalGenusZero_disjointUnion s hG hH hr hs)
      A B (by rw [av, arv]; omega) (by rw [bv, brv]; omega) hsep
  let lift := emb.trans e.symm.toEmbedding
  have hEmb (d : Dart K) : e (lift d) = emb d := e.apply_symm_apply _
  have leftName (v : ℕ) : names (2 * v) = 2 * v := by
    simp [names, av, bv, arv, brv, show 2 * v ≠ 2 * b.vertex + 1 by omega,
      show 2 * v ≠ 2 * b.reverse.vertex + 1 by omega]
  have rightName_eq (v : ℕ) : names (2 * v + 1) = rightName v := by
    have h : 2 * a.vertex ≠ 2 * b.reverse.vertex + 1 := by omega
    simp only [names, av, bv, arv, brv, Function.comp_apply]
    rw [Function.update_apply, Function.update_apply]
    by_cases hv : v = b.vertex
    · rw [ite_eq_left (show 2 * v + 1 = 2 * b.vertex + 1 by omega), ite_eq_right h]
      exact (ite_eq_left hv).symm
    · have hne : 2 * v + 1 ≠ 2 * b.vertex + 1 := by omega
      rw [ite_eq_right hne, id_eq]
      change _ = if v = b.vertex then _ else _
      rw [ite_eq_right hv]
      by_cases hw : v = b.reverse.vertex
      · rw [ite_eq_left (show 2 * v + 1 = 2 * b.reverse.vertex + 1 by omega), ite_eq_left hw]
      · simp only [ite_eq_right (show 2 * v + 1 ≠ 2 * b.reverse.vertex + 1 by omega),
          ite_eq_right hw, id_eq]
  have hvK : K.vertices = G.vertices.map (2 * ·) ++ H.vertices.map rightName := by
    rw [hV]
    change (G.vertices.map (2 * ·) ++ H.vertices.map (fun v => 2 * v + 1)).map names = _
    simp only [List.map_append, List.map_map, Function.comp_def, leftName, rightName_eq]
  have hK : ∀ v ∈ K.incidenceVertices, v ∈ K.vertices := by
    intro v hv
    obtain ⟨edge, he, hm⟩ := List.mem_flatMap.mp hv
    rw [hV]
    exact (G.disjointUnion H).endpoints_declared_relabel names hEnd v
      (List.mem_flatMap.mpr ⟨edge, List.mem_of_mem_eraseIdx (hE ▸ he), hm⟩)
  have vertex (d : Dart K) :
      d.vertex = Sum.elim (fun x => 2 * x.vertex) (fun x => rightName x.vertex) (lift d) := by
    rw [(coords d).1, ← hEmb d]
    change names (e (lift d)).vertex = _
    cases lift d with
    | inl x => exact (congrArg names (left x)).trans (leftName x.vertex)
    | inr x => exact (congrArg names (right x)).trans (rightName_eq x.vertex)
  have reverse (d : Dart K) : lift d.reverse = Sum.map Dart.reverse Dart.reverse (lift d) := by
    apply e.injective
    rw [hEmb, rev, hEmb]
    exact lift_reverse_of_index_and_tag emb (fun i => if i < B.1.val then i else i + 1)
      (fun x => (coords x).2.2) (fun x => (coords x).2.1) d
  have cover (x : Dart G ⊕ Dart H) :
      x ∈ Set.range lift ↔ x ≠ .inr b ∧ x ≠ .inr b.reverse := by
    have h : x ∈ Set.range lift ↔ e x ∈ Set.range emb :=
      ⟨fun ⟨d, hd⟩ => ⟨d, (hEmb d).symm.trans (congrArg e hd)⟩,
        fun ⟨d, hd⟩ => ⟨d, e.injective ((hEmb d).trans hd)⟩⟩
    rw [h, range]
    constructor
    · intro hn
      refine ⟨fun he => hn (congrArg Prod.fst (congrArg e he)), fun he => ?_⟩
      have he' : e x = B.reverse := (congrArg e he).trans revB
      exact hn (show (e x).1 = B.reverse.1 from congrArg Prod.fst he')
    · rintro ⟨h₁, h₂⟩ he
      rcases Dart.eq_or_eq_reverse_of_edge_eq he with he | he
      · exact h₁ (e.injective he)
      · exact h₂ (e.injective (he.trans revB.symm))
  have interior (d : Dart K) (hd : match lift d with
      | .inl x => x.vertex ≠ a.vertex ∧ x.vertex ≠ a.reverse.vertex
      | .inr x => x.vertex ≠ b.vertex ∧ x.vertex ≠ b.reverse.vertex) :
      lift (t.rotate d) = Sum.map r.rotate s.rotate (lift d) := by
    let x := emb d
    have hx : x.vertex ≠ A.vertex ∧ x.vertex ≠ B.vertex ∧
        x.vertex ≠ A.reverse.vertex ∧ x.vertex ≠ B.reverse.vertex := by
      rw [show x = e (lift d) from (hEmb d).symm, av, bv, arv, brv]
      cases h : lift d with
      | inl y => rw [h] at hd; rw [left]; obtain ⟨_, _⟩ := hd; omega
      | inr y => rw [h] at hd; rw [right]; obtain ⟨_, _⟩ := hd; omega
    obtain ⟨hA, hB, hAr, hBr⟩ := hx
    have hnA : x ≠ q.faceNext A.reverse := by
      intro he
      exact hA ((congrArg Dart.vertex he).trans (faceNext_reverse_vertex q A))
    have hnB : x ≠ q.faceNext B.reverse := by
      intro he
      exact hB ((congrArg Dart.vertex he).trans (faceNext_reverse_vertex q B))
    have fixed : (q.rotate * swap (q.faceNext A.reverse) (q.faceNext B.reverse) *
        swap A.reverse B.reverse) x = q.rotate x := by
      simp only [Perm.mul_apply, swap_apply_of_ne_of_ne (ne_of_apply_ne Dart.vertex hAr)
        (ne_of_apply_ne Dart.vertex hBr), swap_apply_of_ne_of_ne hnA hnB]
    apply e.injective
    rw [hEmb, ← rotate_disjointUnion, hEmb]
    rcases (step d (t.rotate d)).mp rfl with h | ⟨tag, h, _⟩
    · exact h.symm.trans fixed
    · rw [fixed] at h
      have htag : (B.1, tag) = B ∨ (B.1, tag) = B.reverse :=
        Dart.eq_or_eq_reverse_of_edge_eq rfl
      exact (htag.elim (fun he => hB (by rw [← q.vertex_rotate x, h, he]))
        (fun he => hBr (by rw [← q.vertex_rotate x, h, he]))).elim
  have root : lift u = .inl a := e.injective ((hEmb u).trans hu)
  have rootRev : lift u.reverse = .inl a.reverse := (reverse u).trans (congrArg _ root)
  refine ⟨K, t, lift, u, hvK, hK, hz, vertex, reverse, cover, interior, root, ?_, ?_, ?_⟩
  · rw [vertex u, vertex u.reverse, root, rootRev]
    change 2 * a.vertex ≠ 2 * a.reverse.vertex
    omega
  · have h := congrArg (List.map e.symm) hf
    rw [r.sourceTail_disjointUnion_inl s, r.sourceTail_disjointUnion_inr s] at h
    change (t.sourceTail u).map (fun d => e.symm (emb d)) = _
    simpa only [List.map_append, List.map_map, Function.comp_def, e, Equiv.symm_apply_apply] using h
  · have h := congrArg (List.map e.symm) hb'
    rw [← revA, ← revB] at h
    rw [r.sourceTail_disjointUnion_inr s, r.sourceTail_disjointUnion_inl s] at h
    change (t.sourceTail u.reverse).map (fun d => e.symm (emb d)) = _
    simpa only [List.map_append, List.map_map, Function.comp_def, e, Equiv.symm_apply_apply] using h

private theorem vertex_eq_iff_of_tagged_successor {ι : Type*} {G : ι → Graph} {K : Graph}
    (r : ∀ i, RotationSystem (G i)) (t : RotationSystem K) (lift : Dart K ↪ Σ i, Dart (G i))
    (d e : Dart K)
    (hnext : ∀ x, x.vertex = d.vertex →
      lift (t.rotate x) = ⟨(lift x).1, (r (lift x).1).rotate (lift x).2⟩) :
    d.vertex = e.vertex ↔
      ((lift d).1, (lift d).2.vertex) = ((lift e).1, (lift e).2.vertex) := by
  have vertex_pow {J : Graph} (s : RotationSystem J) (a : Dart J) (n : ℕ) :
      ((s.rotate ^ n) a).vertex = a.vertex :=
    (s.sameCycle_iff _ _).mp (Equiv.Perm.sameCycle_pow_left.mpr (Equiv.Perm.SameCycle.refl _ _))
  have iter (n : ℕ) :
      lift ((t.rotate ^ n) d) = ⟨(lift d).1, ((r (lift d).1).rotate ^ n) (lift d).2⟩ := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ', Perm.mul_apply]
      rw [hnext _ (vertex_pow t d n), ih]
  constructor
  · intro hv
    obtain ⟨n, hn⟩ := ((t.sameCycle_iff _ _).mpr hv).exists_nat_pow_eq
    rw [← hn, iter]
    exact Prod.ext rfl (vertex_pow (r (lift d).1) (lift d).2 n).symm
  · intro h
    rcases hd : lift d with ⟨i, a⟩
    rcases he : lift e with ⟨j, b⟩
    rw [hd, he] at h
    have hij : i = j := congrArg Prod.fst h
    subst j
    have hv : a.vertex = b.vertex := congrArg Prod.snd h
    obtain ⟨n, hn⟩ := (((r i).sameCycle_iff _ _).mpr hv).exists_nat_pow_eq
    have hde : lift ((t.rotate ^ n) d) = lift e := by rw [iter, hd, he, hn]
    rw [← lift.injective hde, vertex_pow]

/-- A rotation obtained by joining pieces along a common marker, with their original dart
indices retained in a tagged embedding. -/
structure MarkerListJoin {ι : Type*} {G : ι → Graph}
    (r : ∀ i, RotationSystem (G i)) (marker : ∀ i, Dart (G i))
    (root : ι) (order : List ι) where
  /-- The graph formed by joining the two corresponding terminals of each piece. -/
  graph : Graph
  /-- The glued rotation. -/
  rotation : RotationSystem graph
  /-- A surviving dart's original piece and dart in that piece. -/
  liftDart : Dart graph ↪ Σ i, Dart (G i)
  /-- The retained marker dart at the first terminal. -/
  rootDart : Dart graph
  /-- Every edge endpoint is a declared label. -/
  endpointsDeclared : ∀ v ∈ graph.incidenceVertices, v ∈ graph.vertices
  /-- The glued rotation has numerical genus zero. -/
  genusZero : rotation.NumericalGenusZero
  /-- Reversing a surviving dart reverses the original dart in its own piece. -/
  lift_reverse (d : Dart graph) :
    liftDart d.reverse = ⟨(liftDart d).1, (liftDart d).2.reverse⟩
  /-- The only missing darts of the chosen pieces are the nonroot marker ends. -/
  mem_range_liftDart (d : Σ i, Dart (G i)) :
    d ∈ Set.range liftDart ↔ d.1 ∈ root :: order ∧
      (d.1 ≠ root → d.2 ≠ marker d.1 ∧ d.2 ≠ (marker d.1).reverse)
  /-- The joined terminals are exactly the corresponding marker endpoints in each piece. -/
  vertex_at_terminals (d : Dart graph) :
    (d.vertex = rootDart.vertex ↔ (liftDart d).2.vertex = (marker (liftDart d).1).vertex) ∧
    (d.vertex = rootDart.reverse.vertex ↔
      (liftDart d).2.vertex = (marker (liftDart d).1).reverse.vertex)
  /-- An interior dart keeps its original successor in its piece. -/
  rotate_interior (d : Dart graph) :
    d.vertex ≠ rootDart.vertex → d.vertex ≠ rootDart.reverse.vertex →
      liftDart (rotation.rotate d) = ⟨(liftDart d).1, (r (liftDart d).1).rotate (liftDart d).2⟩
  /-- An interior vertex is determined by the original piece and its vertex label. -/
  vertex_interior (d e : Dart graph) :
    d.vertex ≠ rootDart.vertex → d.vertex ≠ rootDart.reverse.vertex →
      (d.vertex = e.vertex ↔
        ((liftDart d).1, (liftDart d).2.vertex) = ((liftDart e).1, (liftDart e).2.vertex))
  /-- The retained marker is the one from the root piece. -/
  lift_root : liftDart rootDart = ⟨root, marker root⟩
  /-- The two glued terminals have distinct labels. -/
  terminals_ne : rootDart.vertex ≠ rootDart.reverse.vertex
  /-- The clockwise tail concatenates the source blocks in the given order. -/
  tail_forward : (rotation.sourceTail rootDart).map liftDart =
    (root :: order).flatMap fun i => ((r i).sourceTail (marker i)).map (Sigma.mk i)
  /-- The opposite clockwise tail concatenates the source blocks in reverse piece order. -/
  tail_reverse : (rotation.sourceTail rootDart.reverse).map liftDart =
    (root :: order).reverse.flatMap fun i => ((r i).sourceTail (marker i).reverse).map (Sigma.mk i)

/-- Glue an ordered list of numerical-genus-zero pieces onto a distinguished marker edge.
The endpoint, genus and marker hypotheses apply to the selected root and list. -/
theorem exists_numericalGenusZero_glueMarkerList {ι : Type*} (G : ι → Graph)
    (r : ∀ i, RotationSystem (G i)) (marker : ∀ i, Dart (G i))
    (root : ι) (order : List ι)
    (hG : ∀ i ∈ root :: order, ∀ v ∈ (G i).incidenceVertices, v ∈ (G i).vertices)
    (hr : ∀ i ∈ root :: order, (r i).NumericalGenusZero)
    (hne : ∀ i ∈ root :: order, (marker i).vertex ≠ (marker i).reverse.vertex)
    (horder : (root :: order).Nodup) :
    Nonempty (MarkerListJoin r marker root order) := by
  let reverse (d : Σ i, Dart (G i)) : Σ i, Dart (G i) := ⟨d.1, d.2.reverse⟩
  let next (d : Σ i, Dart (G i)) : Σ i, Dart (G i) := ⟨d.1, (r d.1).rotate d.2⟩
  let forward (i : ι) : List (Σ j, Dart (G j)) := ((r i).sourceTail (marker i)).map (Sigma.mk i)
  let backward (i : ι) : List (Σ j, Dart (G j)) :=
    ((r i).sourceTail (marker i).reverse).map (Sigma.mk i)
  let tagged (i : ι) (d : Dart (G i)) : Σ j, Dart (G j) := ⟨i, d⟩
  have tagged_injective (i : ι) : Function.Injective (tagged i) := by
    intro x y h
    change (⟨i, x⟩ : Σ j, Dart (G j)) = ⟨i, y⟩ at h
    exact eq_of_heq (Sigma.mk.inj h).2
  induction order using List.reverseRecOn with
  | nil =>
    let lift : Dart (G root) ↪ Σ i, Dart (G i) := ⟨tagged root, tagged_injective root⟩
    refine ⟨{
      graph := G root
      rotation := r root
      liftDart := lift
      rootDart := marker root
      endpointsDeclared := hG root (by simp)
      genusZero := hr root (by simp)
      lift_reverse := fun _ => rfl
      mem_range_liftDart := ?_
      vertex_at_terminals := fun _ => ⟨Iff.rfl, Iff.rfl⟩
      rotate_interior := fun _ _ _ => rfl
      vertex_interior := ?_
      lift_root := rfl
      terminals_ne := hne root (by simp)
      tail_forward := ?_
      tail_reverse := ?_ }⟩
    · rintro ⟨i, x⟩
      constructor
      · rintro ⟨d, hd⟩
        have hi : root = i := congrArg Sigma.fst hd
        subst i
        simp
      · rintro ⟨hi, -⟩
        have hi' : i = root := List.mem_singleton.mp hi
        subst i
        exact ⟨x, rfl⟩
    · intro d e _ _
      exact vertex_eq_iff_of_tagged_successor r (r root) lift d e (fun _ _ => rfl)
    · simp only [List.flatMap_singleton]; rfl
    · simp only [List.reverse_singleton, List.flatMap_singleton]; rfl
  | append_singleton order i ih =>
    have hn : ((root :: order) ++ [i]).Nodup := horder
    obtain ⟨hp, _, hdisjoint⟩ := List.nodup_append'.mp hn
    have hi : i ∉ root :: order := fun hm => List.disjoint_left.mp hdisjoint hm (by simp)
    have hir : i ≠ root := fun h => hi (List.mem_cons.mpr (Or.inl h))
    have retained {j : ι} (hj : j ∈ root :: order) : j ∈ root :: (order ++ [i]) :=
      List.mem_append.mpr (Or.inl hj)
    have added : i ∈ root :: (order ++ [i]) := by
      change i ∈ (root :: order) ++ [i]
      exact List.mem_append.mpr (Or.inr (List.mem_singleton_self i))
    obtain ⟨prev⟩ := ih (fun j hj => hG j (retained hj)) (fun j hj => hr j (retained hj))
      (fun j hj => hne j (retained hj)) hp
    let J := prev.graph
    let s := prev.rotation
    let old := prev.liftDart
    let m := prev.rootDart
    obtain ⟨K, t, joined, u, _, hK, ht, coord, flip, cover, step, hu, hun, front, back⟩ :=
      s.exists_numericalGenusZero_glueDisjointMarkerEdges (r i) prev.endpointsDeclared (hG i added)
        prev.genusZero (hr i added) m (marker i) prev.terminals_ne (hne i added)
    let tag : Dart J ⊕ Dart (G i) ↪ Σ j, Dart (G j) := ⟨Sum.elim old (tagged i), by
      rintro (d | d) (e | e) he
      · exact congrArg Sum.inl (old.injective he)
      · have h : (old d).1 = i := congrArg Sigma.fst he
        exact False.elim (hi (h ▸ ((prev.mem_range_liftDart (old d)).mp ⟨d, rfl⟩).1))
      · have h : (old e).1 = i := (congrArg Sigma.fst he).symm
        exact False.elim (hi (h ▸ ((prev.mem_range_liftDart (old e)).mp ⟨e, rfl⟩).1))
      · exact congrArg Sum.inr (tagged_injective i he)⟩
    let lift := joined.trans tag
    have hu' : joined u.reverse = .inl m.reverse := by rw [flip, hu]; rfl
    have frontName : u.vertex = 2 * m.vertex := by rw [coord u, hu]; rfl
    have backName : u.reverse.vertex = 2 * m.reverse.vertex := by
      rw [coord u.reverse, hu']
      rfl
    have ends (d : Dart K) :
        (d.vertex = u.vertex ↔ (lift d).2.vertex = (marker (lift d).1).vertex) ∧
        (d.vertex = u.reverse.vertex ↔
          (lift d).2.vertex = (marker (lift d).1).reverse.vertex) := by
      rw [frontName, backName, coord d]
      change (_ ↔ (tag (joined d)).2.vertex = (marker (tag (joined d)).1).vertex) ∧
        (_ ↔ (tag (joined d)).2.vertex = (marker (tag (joined d)).1).reverse.vertex)
      cases joined d with
      | inl x =>
        change (2 * x.vertex = 2 * m.vertex ↔ _) ∧ (2 * x.vertex = 2 * m.reverse.vertex ↔ _)
        exact ⟨(show 2 * x.vertex = 2 * m.vertex ↔ x.vertex = m.vertex by omega).trans
          (prev.vertex_at_terminals x).1, (show 2 * x.vertex = 2 * m.reverse.vertex ↔
          x.vertex = m.reverse.vertex by omega).trans (prev.vertex_at_terminals x).2⟩
      | inr x =>
        change (_ ↔ x.vertex = (marker i).vertex) ∧ (_ ↔ x.vertex = (marker i).reverse.vertex)
        simp only [Sum.elim_inr]
        by_cases hf : x.vertex = (marker i).vertex
        · rw [ite_eq_left hf]
          exact ⟨⟨fun _ => hf, fun _ => rfl⟩,
            ⟨fun h => (prev.terminals_ne (by omega)).elim,
              fun h => (hne i added (hf.symm.trans h)).elim⟩⟩
        · by_cases hb : x.vertex = (marker i).reverse.vertex <;> simp [hf, hb] <;> omega
    have tagLeft (xs : List (Dart J)) :
        (xs.map Sum.inl).map tag = xs.map old := by
      simp only [List.map_map]; rfl
    have tagRight (xs : List (Dart (G i))) :
        (xs.map Sum.inr).map tag = xs.map (tagged i) := by
      simp only [List.map_map]; rfl
    have nextInterior (d : Dart K) (hf : d.vertex ≠ u.vertex) (hb : d.vertex ≠ u.reverse.vertex) :
        lift (t.rotate d) = next (lift d) := by
      have hfront : (tag (joined d)).2.vertex ≠ (marker (tag (joined d)).1).vertex :=
        fun h => hf ((ends d).1.mpr h)
      have hback : (tag (joined d)).2.vertex ≠ (marker (tag (joined d)).1).reverse.vertex :=
        fun h => hb ((ends d).2.mpr h)
      change tag (joined (t.rotate d)) = next (tag (joined d))
      cases hd : joined d with
      | inl x =>
        rw [hd] at hfront hback
        have hf' := fun h => hfront ((prev.vertex_at_terminals x).1.mp h)
        have hb' := fun h => hback ((prev.vertex_at_terminals x).2.mp h)
        have hh := step d (by rw [hd]; exact ⟨hf', hb'⟩)
        rw [hd] at hh
        exact (congrArg tag hh).trans (prev.rotate_interior x hf' hb')
      | inr x =>
        rw [hd] at hfront hback
        have hh := step d (by rw [hd]; exact ⟨hfront, hback⟩)
        rw [hd] at hh
        exact congrArg tag hh
    refine ⟨{
      graph := K
      rotation := t
      liftDart := lift
      rootDart := u
      endpointsDeclared := hK
      genusZero := ht
      lift_reverse := ?_
      mem_range_liftDart := ?_
      vertex_at_terminals := ends
      rotate_interior := nextInterior
      vertex_interior := ?_
      lift_root := ?_
      terminals_ne := hun
      tail_forward := ?_
      tail_reverse := ?_ }⟩
    · intro d
      change tag (joined d.reverse) = reverse (tag (joined d))
      rw [flip]
      cases joined d with
      | inl x => exact prev.lift_reverse x
      | inr x => rfl
    · intro x
      change _ ↔ x.1 ∈ (root :: order) ++ [i] ∧ _
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨d, hd⟩
        change tag (joined d) = x at hd
        cases hj : joined d with
        | inl y =>
          rw [hj] at hd
          change old y = x at hd
          obtain ⟨hin, hx⟩ := (prev.mem_range_liftDart x).mp ⟨y, hd⟩
          exact ⟨Or.inl hin, hx⟩
        | inr y =>
          rw [hj] at hd
          change tagged i y = x at hd
          subst x
          have hs := (cover (.inr y)).mp ⟨d, hj⟩
          exact ⟨Or.inr rfl, fun _ => ⟨fun h => hs.1 (congrArg Sum.inr h),
            fun h => hs.2 (congrArg Sum.inr h)⟩⟩
      · rintro ⟨hin | hin, hx⟩
        · obtain ⟨y, hy⟩ := (prev.mem_range_liftDart x).mpr ⟨hin, hx⟩
          obtain ⟨d, hd⟩ := (cover (.inl y)).mpr ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩
          exact ⟨d, (congrArg tag hd).trans hy⟩
        · rcases x with ⟨j, x⟩
          change j = i at hin
          subst j
          obtain ⟨h₁, h₂⟩ := hx hir
          obtain ⟨d, hd⟩ := (cover (.inr x)).mpr
            ⟨fun h => h₁ (Sum.inr.inj h), fun h => h₂ (Sum.inr.inj h)⟩
          exact ⟨d, congrArg tag hd⟩
    · intro d e hf hb
      exact vertex_eq_iff_of_tagged_successor r t lift d e fun x hx =>
        nextInterior x (hx.trans_ne hf) (hx.trans_ne hb)
    · exact (congrArg tag hu).trans prev.lift_root
    · have h := congrArg (List.map tag) front
      change (t.sourceTail u).map (fun d => tag (joined d)) =
        ((root :: order) ++ [i]).flatMap forward
      rw [List.flatMap_append, List.flatMap_singleton, ← prev.tail_forward]
      simpa only [List.map_append, tagLeft, tagRight, List.map_map, Function.comp_def] using h
    · have h := congrArg (List.map tag) back
      change (t.sourceTail u.reverse).map (fun d => tag (joined d)) =
        ((root :: order) ++ [i]).reverse.flatMap backward
      rw [List.reverse_append, List.reverse_singleton, List.flatMap_append,
        List.flatMap_singleton, ← prev.tail_reverse]
      simpa only [List.map_append, tagLeft, tagRight, List.map_map, Function.comp_def] using h

end Cslib.Complexity.Graph.RotationSystem
