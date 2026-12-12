/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Data.List.GetD

/-!
# Prüfer's (1918) Constructive Bijection for Labelled Trees

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
constructive formalization of Prüfer's bijection between labelled trees on `Fin (n + 2)` and
Prüfer codes `Fin n → Fin (n + 2)`, together with the exact degree-frequency law
`deg_T(v) = #{j : Fin n | pruferEquiv n T j = v} + 1`.

## Main definitions

* `pruferDecodeEdges`: recursive edge-set decoder from a live vertex set and code suffix.
* `pruferDecode`: computable decoder mapping a Prüfer code `Fin n → Fin (n + 2)` to a simple graph.
* `pruferEncodeList`, `pruferEncode`: computable encoder iteratively peeling the minimum-label leaf.
* `pruferEquiv`: explicit equivalence
  `{T : SimpleGraph (Fin (n + 2)) // T.IsTree} ≃ (Fin n → Fin (n + 2))`.

## Main results

* `isTree_pruferDecode`: every decoded graph `pruferDecode n c` is a tree.
* `degree_pruferDecode`: vertex `v` in `pruferDecode n c` has degree `#{j | c j = v} + 1`.
* `pruferEncode_pruferDecode`, `pruferDecode_pruferEncode`: two-sided round-trip identities.
* `pruferEquiv_apply`, `pruferEquiv_symm_apply`: agreement of `pruferEquiv` with the computable
  encoder/decoder.
* `degree_eq_count_pruferEquiv_add_one`: Prüfer degree-frequency law for arbitrary labelled trees.

## Implementation notes

Inductive invariants are stated on a `Prop`-valued `structure IsTreeOn alive H` recording that `H`
is a tree supported on a live vertex subset `alive ⊆ Fin (n + 2)`. Defining the auxiliary
`pruferDecodeGraph` with the same decidable adjacency predicate as `pruferDecode` makes the
full-vertex specialization definitional (`rfl`), and the reusable pendant-leaf degree update lemma
`degree_sup_edge_leaf` serves the base case, the decoding induction, and the encoding induction.

## References

* H. Prüfer, *Neuer Beweis eines Satzes über Permutationen*, Arch. Math. Phys. (3) 27 (1918).
* [A. Cayley, *A theorem on trees*][Cayley1889].
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.ChaikenAndPrufer

/-- Recursive Prüfer edge-set decoder on a live vertex set `alive : Finset (Fin (n + 2))` and code
suffix `List (Fin (n + 2))`: repeatedly joins the smallest element of `alive` absent from
`p :: rest` to `p`, finishing with the single edge between the last two live vertices. -/
@[expose] def pruferDecodeEdges {n : ℕ} (alive : Finset (Fin (n + 2))) :
    List (Fin (n + 2)) → Finset (Sym2 (Fin (n + 2)))
  | [] =>
    if h : alive.Nonempty then {s(alive.min' h, alive.max' h)} else ∅
  | p :: rest =>
    let leaves := alive.filter fun v => v ∉ p :: rest
    if h : leaves.Nonempty then
      insert s(leaves.min' h, p) (pruferDecodeEdges (alive.erase (leaves.min' h)) rest)
    else ∅

/-- Computable Prüfer decoder mapping a code `c : Fin n → Fin (n + 2)` to a simple graph on
`Fin (n + 2)`. -/
@[expose] def pruferDecode (n : ℕ) (c : Fin n → Fin (n + 2)) : SimpleGraph (Fin (n + 2)) where
  Adj u w := u ≠ w ∧ s(u, w) ∈ pruferDecodeEdges Finset.univ (List.ofFn c)
  symm := ⟨fun _ _ h => ⟨h.left.symm, by simpa only [Sym2.eq_swap] using h.right⟩⟩
  loopless := ⟨fun _ h => h.left rfl⟩

/-- Computable decidable adjacency for `pruferDecode n c`. -/
instance instDecidableRelPruferDecodeAdj (n : ℕ) (c : Fin n → Fin (n + 2)) :
    DecidableRel (pruferDecode n c).Adj :=
  fun u w => inferInstanceAs
    (Decidable (u ≠ w ∧ s(u, w) ∈ pruferDecodeEdges Finset.univ (List.ofFn c)))

/-- Computable Prüfer encoder on a decidable adjacency relation on `Fin (n + 2)`: iteratively
deletes the minimum-label degree-`1` live vertex and records its unique live neighbor. -/
@[expose] def pruferEncodeList {n : ℕ} (adj : Fin (n + 2) → Fin (n + 2) → Bool) :
    ℕ → Finset (Fin (n + 2)) → List (Fin (n + 2))
  | 0, _ => []
  | k + 1, alive =>
    let deg1 := alive.filter fun v => (alive.filter fun w => adj v w = true).card = 1
    if h1 : deg1.Nonempty then
      let leaf := deg1.min' h1
      let nbrs := alive.filter fun w => adj leaf w = true
      if h2 : nbrs.Nonempty then
        nbrs.min' h2 :: pruferEncodeList adj k (alive.erase leaf)
      else []
    else []

/-- Computable Prüfer code `Fin n → Fin (n + 2)` of a decidable graph on `Fin (n + 2)`. -/
@[expose] def pruferEncode (n : ℕ) (G : SimpleGraph (Fin (n + 2))) [DecidableRel G.Adj]
    (j : Fin n) : Fin (n + 2) :=
  (pruferEncodeList (fun u w => decide (G.Adj u w)) n Finset.univ).getD j.val 0

/-! #### Private helpers for Prüfer's constructive bijection -/

private structure IsTreeOn {N : ℕ} (alive : Finset (Fin N)) (H : SimpleGraph (Fin N)) : Prop where
  adj_mem : ∀ u w : Fin N, H.Adj u w → u ∈ alive ∧ w ∈ alive
  nonempty : alive.Nonempty
  connected_on : ∀ u ∈ alive, ∀ w ∈ alive, H.Reachable u w
  isAcyclic : H.IsAcyclic

private def pruferDecodeGraph {n : ℕ} (alive : Finset (Fin (n + 2)))
    (L : List (Fin (n + 2))) : SimpleGraph (Fin (n + 2)) where
  Adj u w := u ≠ w ∧ s(u, w) ∈ pruferDecodeEdges alive L
  symm := ⟨fun _ _ h => ⟨h.left.symm, by simpa only [Sym2.eq_swap] using h.right⟩⟩
  loopless := ⟨fun _ h => h.left rfl⟩

private instance instDecidableRelPruferDecodeGraphAdj {n : ℕ}
    (alive : Finset (Fin (n + 2))) (L : List (Fin (n + 2))) :
    DecidableRel (pruferDecodeGraph alive L).Adj :=
  fun u w => inferInstanceAs (Decidable (u ≠ w ∧ s(u, w) ∈ pruferDecodeEdges alive L))

private def pruferEncodeOn {n : ℕ} (H : SimpleGraph (Fin (n + 2))) [DecidableRel H.Adj]
    (k : ℕ) (alive : Finset (Fin (n + 2))) : List (Fin (n + 2)) :=
  pruferEncodeList (fun u w => decide (H.Adj u w)) k alive

private theorem isTreeOn_univ_iff {n : ℕ} (H : SimpleGraph (Fin (n + 2))) :
    IsTreeOn Finset.univ H ↔ H.IsTree := by
  rw [SimpleGraph.isTree_iff]
  have hn : (Finset.univ : Finset (Fin (n + 2))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have : Nonempty (Fin (n + 2)) := ⟨0⟩
  refine ⟨fun h => ⟨⟨fun u w => h.connected_on u (Finset.mem_univ u) w (Finset.mem_univ w)⟩,
      h.isAcyclic⟩,
    fun ⟨hconn, hacyc⟩ => ⟨fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      hn, fun u _ w _ => hconn u w, hacyc⟩⟩

private theorem live_degree_eq_degree {N : ℕ} {alive : Finset (Fin N)}
    {H : SimpleGraph (Fin N)} [DecidableRel H.Adj] (hH : IsTreeOn alive H) (v : Fin N) :
    (alive.filter fun w => decide (H.Adj v w) = true).card = H.degree v := by
  rw [SimpleGraph.degree]
  congr 1
  ext w
  simp only [Finset.mem_filter, decide_eq_true_eq, SimpleGraph.mem_neighborFinset,
    and_iff_right_iff_imp]
  exact fun hvw => (hH.adj_mem v w hvw).right

private theorem degree_eq_zero_of_notMem {N : ℕ} {alive : Finset (Fin N)}
    {H : SimpleGraph (Fin N)} [DecidableRel H.Adj] (hH : IsTreeOn alive H)
    {v : Fin N} (hv : v ∉ alive) :
    H.degree v = 0 := by
  rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [SimpleGraph.mem_neighborFinset] at hw
  exact hv (hH.adj_mem v w hw).left

private theorem degree_sup_edge_leaf {N : ℕ} {H H₀ : SimpleGraph (Fin N)}
    [DecidableRel H.Adj] [DecidableRel H₀.Adj] {leaf p : Fin N}
    (hH : H = H₀ ⊔ SimpleGraph.edge leaf p) (hne : leaf ≠ p)
    (hnadj : ∀ w : Fin N, ¬ H₀.Adj leaf w) (v : Fin N) :
    H.degree v = if v = leaf then 1 else if v = p then H₀.degree p + 1 else H₀.degree v := by
  by_cases hvl : v = leaf
  · subst hvl
    rw [ite_eq_left rfl]
    have hnb : H.neighborFinset v = {p} := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, hH, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
        Finset.mem_singleton]
      constructor
      · rintro (h0 | ⟨⟨_, hxp⟩ | ⟨hxl, _⟩, _⟩)
        · exact absurd h0 (hnadj x)
        · exact hxp
        · exact absurd hxl hne
      · rintro rfl
        exact Or.inr ⟨Or.inl ⟨trivial, rfl⟩, hne⟩
    rw [SimpleGraph.degree, hnb, Finset.card_singleton]
  · rw [ite_eq_right hvl]
    by_cases hvp : v = p
    · subst hvp
      rw [ite_eq_left rfl]
      have hnb : H.neighborFinset v = insert leaf (H₀.neighborFinset v) := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hH, SimpleGraph.sup_adj,
          SimpleGraph.edge_adj]
        constructor
        · rintro (h0 | ⟨⟨hvx, _⟩ | ⟨_, hxl⟩, _⟩)
          · exact Or.inr h0
          · exact absurd hvx hvl
          · exact Or.inl hxl
        · rintro (rfl | h0)
          · exact Or.inr ⟨Or.inr ⟨trivial, rfl⟩, hvl⟩
          · exact Or.inl h0
      have hnot_nb : leaf ∉ H₀.neighborFinset v := by
        rw [SimpleGraph.mem_neighborFinset]
        exact fun h => hnadj v h.symm
      rw [SimpleGraph.degree, hnb, Finset.card_insert_of_notMem hnot_nb, ← SimpleGraph.degree]
    · rw [ite_eq_right hvp]
      have hnb : H.neighborFinset v = H₀.neighborFinset v := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, hH, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
        exact ⟨fun h => h.elim id fun ⟨h1, _⟩ =>
          h1.elim (fun hx => absurd hx.left hvl) (fun hx => absurd hx.left hvp), Or.inl⟩
      rw [SimpleGraph.degree, hnb, ← SimpleGraph.degree]

private theorem pruferEncodeList_congr_alive {n : ℕ}
    {adj₁ adj₂ : Fin (n + 2) → Fin (n + 2) → Bool} :
    ∀ (k : ℕ) (alive : Finset (Fin (n + 2))),
      (∀ u ∈ alive, ∀ w ∈ alive, adj₁ u w = adj₂ u w) →
      pruferEncodeList adj₁ k alive = pruferEncodeList adj₂ k alive
  | 0, _, _ => rfl
  | k + 1, alive, h => by
    have hdeg1 : (alive.filter fun v => (alive.filter fun w => adj₁ v w = true).card = 1) =
        alive.filter fun v => (alive.filter fun w => adj₂ v w = true).card = 1 := by
      refine Finset.filter_congr fun v hv => ?_
      have hnbr : (alive.filter fun w => adj₁ v w = true) =
          alive.filter fun w => adj₂ v w = true :=
        Finset.filter_congr fun w hw => by rw [h v hv w hw]
      rw [hnbr]
    dsimp only [pruferEncodeList]
    by_cases h1 : (alive.filter fun v => (alive.filter fun w => adj₂ v w = true).card = 1).Nonempty
    · have h1' : (alive.filter fun v =>
          (alive.filter fun w => adj₁ v w = true).card = 1).Nonempty := hdeg1 ▸ h1
      rw [dite_eq_left h1', dite_eq_left h1]
      have hleaf : (alive.filter fun v =>
          (alive.filter fun w => adj₁ v w = true).card = 1).min' h1' =
          (alive.filter fun v => (alive.filter fun w => adj₂ v w = true).card = 1).min' h1 := by
        congr 1
      set leaf₂ :=
        (alive.filter fun v => (alive.filter fun w => adj₂ v w = true).card = 1).min' h1
      have hleaf_mem : leaf₂ ∈ alive :=
        (Finset.mem_filter.mp (Finset.min'_mem _ h1)).left
      have hnbrs : (alive.filter fun w => adj₁ leaf₂ w = true) =
          alive.filter fun w => adj₂ leaf₂ w = true :=
        Finset.filter_congr fun w hw => by rw [h leaf₂ hleaf_mem w hw]
      simp only [hleaf, hnbrs]
      split_ifs with h2
      · congr 1
        exact pruferEncodeList_congr_alive k (alive.erase leaf₂) fun u hu w hw =>
          h u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw)
      · rfl
    · have h1' : ¬ (alive.filter fun v =>
          (alive.filter fun w => adj₁ v w = true).card = 1).Nonempty := hdeg1 ▸ h1
      rw [dite_eq_right h1', dite_eq_right h1]

private theorem isTreeOn_add_leaf {N : ℕ} {alive : Finset (Fin N)} {leaf p : Fin N}
    {H₀ : SimpleGraph (Fin N)} (hleaf : leaf ∈ alive) (hp : p ∈ alive.erase leaf)
    (hH₀ : IsTreeOn (alive.erase leaf) H₀) :
    IsTreeOn alive (H₀ ⊔ SimpleGraph.edge leaf p) := by
  have hp_ne : p ≠ leaf := (Finset.mem_erase.mp hp).left
  have hp_alive : p ∈ alive := (Finset.mem_erase.mp hp).right
  have hnadj_leaf : ∀ w : Fin N, ¬ H₀.Adj leaf w :=
    fun w hw => (Finset.mem_erase.mp (hH₀.adj_mem leaf w hw).left).left rfl
  have hnreach : ¬ H₀.Reachable leaf p := by
    rintro ⟨walk⟩
    cases walk with
    | nil => exact hp_ne rfl
    | cons hadj _ => exact hnadj_leaf _ hadj
  refine ⟨?_, ⟨leaf, hleaf⟩, ?_, hH₀.isAcyclic.sup_edge_of_not_reachable hnreach⟩
  · intro u w huw
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at huw
    rcases huw with huw₀ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact ⟨Finset.mem_of_mem_erase (hH₀.adj_mem u w huw₀).left,
        Finset.mem_of_mem_erase (hH₀.adj_mem u w huw₀).right⟩
    · exact ⟨hleaf, hp_alive⟩
    · exact ⟨hp_alive, hleaf⟩
  · intro u hu w hw
    have hreach_p : ∀ x ∈ alive, (H₀ ⊔ SimpleGraph.edge leaf p).Reachable x p := by
      intro x hx
      by_cases hxl : x = leaf
      · subst hxl
        have hadj_xp : (H₀ ⊔ SimpleGraph.edge x p).Adj x p := by
          rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
          exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hp_ne.symm⟩
        exact hadj_xp.reachable
      · exact (hH₀.connected_on x (Finset.mem_erase.mpr ⟨hxl, hx⟩) p hp).mono le_sup_left
    exact (hreach_p u hu).trans (hreach_p w hw).symm

private theorem finset_card_two_eq_pair_min_max {α : Type*} [LinearOrder α] (s : Finset α)
    (hs : s.card = 2) (hne : s.Nonempty) :
    s.min' hne < s.max' hne ∧ s = {s.min' hne, s.max' hne} := by
  have hlt : s.min' hne < s.max' hne := by
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    rcases lt_trichotomy u v with h1 | h1 | h1
    · exact lt_of_le_of_lt (Finset.min'_le s u hu) (lt_of_lt_of_le h1 (Finset.le_max' s v hv))
    · exact absurd h1 huv
    · exact lt_of_le_of_lt (Finset.min'_le s v hv) (lt_of_lt_of_le h1 (Finset.le_max' s u hu))
  refine ⟨hlt, symm ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · exact Finset.min'_mem s hne
    · rw [Finset.mem_singleton.mp hxb]
      exact Finset.max'_mem s hne
  · rw [Finset.card_pair hlt.ne, hs]

private theorem decide_sup_edge_eq_on_erase {N : ℕ} {H H₀ : SimpleGraph (Fin N)}
    [DecidableRel H.Adj] [DecidableRel H₀.Adj] {alive : Finset (Fin N)} {leaf p : Fin N}
    (hH : H = H₀ ⊔ SimpleGraph.edge leaf p) :
    ∀ u ∈ alive.erase leaf, ∀ w ∈ alive.erase leaf,
      decide (H.Adj u w) = decide (H₀.Adj u w) := by
  intro u hu w hw
  have hul : u ≠ leaf := (Finset.mem_erase.mp hu).left
  have hwl : w ≠ leaf := (Finset.mem_erase.mp hw).left
  apply Bool.decide_congr
  simp only [hH, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  exact ⟨fun h => h.elim id fun ⟨h1, _⟩ =>
    h1.elim (fun hx => absurd hx.left hul) (fun hx => absurd hx.right hwl), Or.inl⟩

private theorem pruferDecodeEdges_spec {n : ℕ} :
    ∀ (L : List (Fin (n + 2))) (alive : Finset (Fin (n + 2))),
      alive.card = L.length + 2 → (∀ x ∈ L, x ∈ alive) →
      IsTreeOn alive (pruferDecodeGraph alive L) ∧
        (∀ v : Fin (n + 2),
          (pruferDecodeGraph alive L).degree v = if v ∈ alive then L.count v + 1 else 0) ∧
        pruferEncodeOn (pruferDecodeGraph alive L) L.length alive = L
  | [], alive, hcard, _ => by
    have hne : alive.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hab_lt, halive_pair⟩ := finset_card_two_eq_pair_min_max alive (by omega) hne
    set a := alive.min' hne
    set b := alive.max' hne
    have hdec_nil : pruferDecodeEdges alive [] = {s(a, b)} := by
      dsimp only [pruferDecodeEdges]
      rw [dite_eq_left hne]
    set H := pruferDecodeGraph alive []
    have hH_eq : H = ⊥ ⊔ SimpleGraph.edge a b := by
      ext u w
      simp [H, pruferDecodeGraph, hdec_nil, SimpleGraph.edge_adj, and_comm]
    have htree : IsTreeOn alive H := by
      rw [hH_eq, halive_pair]
      have hH₀ : IsTreeOn (({a, b} : Finset (Fin (n + 2))).erase a)
          (⊥ : SimpleGraph (Fin (n + 2))) := by
        rw [Finset.erase_insert (Finset.notMem_singleton.mpr hab_lt.ne)]
        refine ⟨fun _ _ h => False.elim h, Finset.singleton_nonempty b, ?_,
          SimpleGraph.isAcyclic_bot⟩
        intro u hu w hw
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]
      exact isTreeOn_add_leaf (Finset.mem_insert_self a {b})
        (Finset.mem_erase.mpr
          ⟨hab_lt.ne.symm, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩)
        hH₀
    refine ⟨htree, fun v => ?_, rfl⟩
    by_cases hv : v ∈ alive
    · rw [ite_eq_left hv, List.count_nil, zero_add,
        degree_sup_edge_leaf hH_eq hab_lt.ne (fun _ h => h)]
      rw [halive_pair] at hv
      rcases Finset.mem_insert.mp hv with rfl | hvb
      · simp
      · rw [Finset.mem_singleton.mp hvb, ite_eq_right hab_lt.ne', ite_eq_left rfl,
          SimpleGraph.bot_degree, zero_add]
    · rw [ite_eq_right hv]
      exact degree_eq_zero_of_notMem htree hv
  | p :: rest, alive, hcard, hmem => by
    -- Phase 1: Pick the minimum vertex `leaf ∈ alive` not appearing in `p :: rest` and recurse.
    let leaves := alive.filter fun v => v ∉ p :: rest
    have hlt_card : (p :: rest).toFinset.card < alive.card := by
      have hle := List.toFinset_card_le (p :: rest)
      simp only [List.length_cons] at hcard hle
      omega
    have hleaves_ne : leaves.Nonempty := by
      obtain ⟨v, hv_alive, hv_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
      exact ⟨v, Finset.mem_filter.mpr ⟨hv_alive, List.mem_toFinset.not.mp hv_not⟩⟩
    set leaf := leaves.min' hleaves_ne
    have hleaf_mem := Finset.mem_filter.mp (Finset.min'_mem leaves hleaves_ne)
    have hleaf_not : leaf ∉ p :: rest := hleaf_mem.right
    have hp_ne : leaf ≠ p := fun heq => hleaf_not (heq ▸ List.mem_cons_self)
    have hp_alive : p ∈ alive := hmem p List.mem_cons_self
    have hcard' : (alive.erase leaf).card = rest.length + 2 := by
      rw [Finset.card_erase_of_mem hleaf_mem.left]
      simp only [List.length_cons] at hcard
      omega
    have hmem' : ∀ x ∈ rest, x ∈ alive.erase leaf := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨fun heq => ?_, hmem x (List.mem_cons_of_mem p hx)⟩
      exact hleaf_not (heq.symm ▸ List.mem_cons_of_mem p hx)
    obtain ⟨htree₀, hdeg₀, henc₀⟩ := pruferDecodeEdges_spec rest (alive.erase leaf) hcard' hmem'
    set H₀ := pruferDecodeGraph (alive.erase leaf) rest
    set H := pruferDecodeGraph alive (p :: rest)
    have hdec_step : pruferDecodeEdges alive (p :: rest) =
        insert s(leaf, p) (pruferDecodeEdges (alive.erase leaf) rest) := by
      change (if h : leaves.Nonempty then
        insert s(leaves.min' h, p) (pruferDecodeEdges (alive.erase (leaves.min' h)) rest)
        else ∅) = _
      rw [dite_eq_left hleaves_ne]
    have hH_eq : H = H₀ ⊔ SimpleGraph.edge leaf p := by
      ext u w
      rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      simp only [H, H₀, pruferDecodeGraph, hdec_step, Finset.mem_insert, Sym2.eq_iff]
      tauto
    have htree : IsTreeOn alive H := by
      rw [hH_eq]
      exact isTreeOn_add_leaf hleaf_mem.left (Finset.mem_erase.mpr ⟨hp_ne.symm, hp_alive⟩) htree₀
    -- Phase 2: Update degrees across `leaf`, `p`, and other vertices via `degree_sup_edge_leaf`.
    have hnadj₀_leaf : ∀ w : Fin (n + 2), ¬ H₀.Adj leaf w :=
      fun w hw => (Finset.mem_erase.mp (htree₀.adj_mem leaf w hw).left).left rfl
    have hdeg : ∀ v : Fin (n + 2),
        H.degree v = if v ∈ alive then (p :: rest).count v + 1 else 0 := by
      intro v
      by_cases hv : v ∈ alive
      · rw [ite_eq_left hv, degree_sup_edge_leaf hH_eq hp_ne hnadj₀_leaf v]
        by_cases hvl : v = leaf
        · subst hvl
          rw [ite_eq_left rfl, List.count_eq_zero.mpr hleaf_not]
        · have hv_er : v ∈ alive.erase leaf := Finset.mem_erase.mpr ⟨hvl, hv⟩
          have hd0 : H₀.degree v = rest.count v + 1 := by
            simpa only [ite_eq_left hv_er] using hdeg₀ v
          rw [ite_eq_right hvl]
          by_cases hvp : v = p
          · subst hvp
            rw [ite_eq_left rfl, hd0, List.count_cons_self]
          · rw [ite_eq_right hvp, hd0, List.count_cons_of_ne (Ne.symm hvp)]
      · rw [ite_eq_right hv]
        exact degree_eq_zero_of_notMem htree hv
    -- Phase 3: Show `pruferEncodeOn` picks `leaf` and its unique neighbor `p`, then recurses.
    have hdeg1_eq_leaves :
        (alive.filter fun v => (alive.filter fun w => decide (H.Adj v w) = true).card = 1) =
          leaves := by
      ext v
      simp only [leaves, Finset.mem_filter]
      constructor
      · rintro ⟨hv_al, h1⟩
        rw [live_degree_eq_degree htree v, hdeg v, ite_eq_left hv_al] at h1
        have hcnt0 : (p :: rest).count v = 0 := by omega
        exact ⟨hv_al, List.count_eq_zero.mp hcnt0⟩
      · rintro ⟨hv_al, hv_not⟩
        refine ⟨hv_al, ?_⟩
        rw [live_degree_eq_degree htree v, hdeg v, ite_eq_left hv_al, List.count_eq_zero.mpr hv_not]
    have hnbrs_leaf : (alive.filter fun w => decide (H.Adj leaf w) = true) = {p} := by
      ext w
      simp only [Finset.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
      rw [hH_eq, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      constructor
      · rintro ⟨_, h0 | ⟨⟨_, hwp⟩ | ⟨hlp, _⟩, _⟩⟩
        · exact absurd h0 (hnadj₀_leaf w)
        · exact hwp
        · exact absurd hlp hp_ne
      · rintro rfl
        exact ⟨hp_alive, Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hp_ne⟩⟩
    have henc : pruferEncodeOn H (rest.length + 1) alive = p :: rest := by
      dsimp only [pruferEncodeOn, pruferEncodeList]
      have h1_ne : (alive.filter fun v =>
          (alive.filter fun w => decide (H.Adj v w) = true).card = 1).Nonempty :=
        hdeg1_eq_leaves.symm ▸ hleaves_ne
      rw [dite_eq_left h1_ne]
      have hmin_eq : (alive.filter fun v =>
          (alive.filter fun w => decide (H.Adj v w) = true).card = 1).min' h1_ne = leaf := by
        dsimp only [leaf]
        congr 1
      simp only [hmin_eq, hnbrs_leaf]
      rw [dite_eq_left (Finset.singleton_nonempty p), Finset.min'_singleton]
      congr 1
      rw [pruferEncodeList_congr_alive rest.length (alive.erase leaf)
        (decide_sup_edge_eq_on_erase hH_eq)]
      exact henc₀
    exact ⟨htree, hdeg, henc⟩

private theorem card_edges_of_isTreeOn {n : ℕ} {alive : Finset (Fin (n + 2))}
    {H : SimpleGraph (Fin (n + 2))} [DecidableRel H.Adj] (hH : IsTreeOn alive H) :
    H.edgeFinset.card + 1 = alive.card := by
  obtain ⟨r, hr⟩ := hH.nonempty
  have hex_path : ∀ v : {v : Fin (n + 2) // v ∈ alive.erase r},
      ∃ p : H.Walk v.val r, p.IsPath :=
    fun v => (hH.connected_on v.val (Finset.mem_of_mem_erase v.property) r hr).exists_isPath
  choose path hpath using hex_path
  have hnot_nil : ∀ v : {v : Fin (n + 2) // v ∈ alive.erase r}, ¬ (path v).Nil :=
    fun v => SimpleGraph.Walk.not_nil_of_ne (Finset.mem_erase.mp v.property).left
  have h_orient : ∀ {x y : Fin (n + 2)}, x ∈ alive → H.Adj x y →
      ∀ (px : H.Walk x r), px.IsPath → y ∈ px.support →
        ∃ vx ∈ (alive.erase r).attach, s(vx.val, (path vx).snd) = s(x, y) := by
    intro x y hx_al hxy px hpx hy_supp
    have hxr : x ≠ r := by
      rintro rfl
      have hnil : px = SimpleGraph.Walk.nil :=
        Subtype.mk.inj (hH.isAcyclic.subsingleton_path x x |>.elim
          ⟨px, hpx⟩ ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil⟩)
      rw [hnil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hy_supp
      exact hxy.ne hy_supp.symm
    let vx : {v // v ∈ alive.erase r} := ⟨x, Finset.mem_erase.mpr ⟨hxr, hx_al⟩⟩
    have hpx_eq : path vx = px :=
      Subtype.mk.inj (hH.isAcyclic.subsingleton_path x r |>.elim
        ⟨path vx, hpath vx⟩ ⟨px, hpx⟩)
    have hy_snd : y = (path vx).snd :=
      hH.isAcyclic.eq_snd_of_adj_start (hpath vx) hxy (hpx_eq.symm ▸ hy_supp)
    exact ⟨vx, Finset.mem_attach _ vx, by rw [hy_snd]⟩
  have hbij : (alive.erase r).attach.card = H.edgeFinset.card := by
    refine Finset.card_nbij
      (fun v : {v : Fin (n + 2) // v ∈ alive.erase r} => s(v.val, (path v).snd)) ?_ ?_ ?_
    · intro v _
      exact SimpleGraph.mem_edgeFinset.mpr ((path v).adj_snd (hnot_nil v))
    · intro v₁ _ v₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · have htail_eq : path v₂ = (path v₁).tail.copy h2 rfl :=
          Subtype.mk.inj (hH.isAcyclic.subsingleton_path v₂.val r |>.elim
            ⟨path v₂, hpath v₂⟩
            ⟨(path v₁).tail.copy h2 rfl,
              (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hpath v₁).tail⟩)
        have hlen₁ := SimpleGraph.Walk.length_tail_add_one (hnot_nil v₁)
        have hlen₂ := SimpleGraph.Walk.length_tail_add_one (hnot_nil v₂)
        have hv₁_eq : (path v₁) = (path v₂).tail.copy h1.symm rfl :=
          Subtype.mk.inj (hH.isAcyclic.subsingleton_path v₁.val r |>.elim
            ⟨path v₁, hpath v₁⟩
            ⟨(path v₂).tail.copy h1.symm rfl,
              (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hpath v₂).tail⟩)
        have hl1 : (path v₂).length = (path v₁).tail.length := by
          rw [htail_eq, SimpleGraph.Walk.length_copy]
        have hl2 : (path v₁).length = (path v₂).tail.length := by
          rw [hv₁_eq, SimpleGraph.Walk.length_copy]
        omega
    · intro e he
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u w =>
        change H.Adj u w at he
        obtain ⟨hu_al, hw_al⟩ := hH.adj_mem u w he
        obtain ⟨pu, hpu⟩ := (hH.connected_on u hu_al r hr).exists_isPath
        obtain ⟨pw, hpw⟩ := (hH.connected_on w hw_al r hr).exists_isPath
        by_cases hw_supp : w ∈ pu.support
        · obtain ⟨vu, hvu, heq_u⟩ := h_orient hu_al he pu hpu hw_supp
          exact ⟨vu, Finset.mem_coe.mpr hvu, heq_u⟩
        · have hu_supp : u ∈ pw.support := by
            by_contra hu_not
            have hcat : (SimpleGraph.Walk.cons he pw).IsPath :=
              (SimpleGraph.Walk.cons_isPath_iff he pw).mpr ⟨hpw, hu_not⟩
            have hpu_eq : pu = SimpleGraph.Walk.cons he pw :=
              Subtype.mk.inj (hH.isAcyclic.subsingleton_path u r |>.elim
                ⟨pu, hpu⟩ ⟨SimpleGraph.Walk.cons he pw, hcat⟩)
            exact hw_supp (hpu_eq ▸ List.mem_cons_of_mem u pw.start_mem_support)
          obtain ⟨vw, hvw, heq_w⟩ := h_orient hw_al he.symm pw hpw hu_supp
          exact ⟨vw, Finset.mem_coe.mpr hvw, heq_w.trans (Sym2.eq_swap)⟩
  rw [Finset.card_attach] at hbij
  rw [← hbij, Finset.card_erase_of_mem hr, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨r, hr⟩)]

private theorem isTreeOn_erase_leaf {n : ℕ} {alive : Finset (Fin (n + 2))}
    {H : SimpleGraph (Fin (n + 2))} [DecidableRel H.Adj]
    (hH : IsTreeOn alive H) {leaf p : Fin (n + 2)} (hp : p ∈ alive)
    (hdeg1 : H.degree leaf = 1) (hadj_lp : H.Adj leaf p) :
    IsTreeOn (alive.erase leaf) (H.deleteEdges {s(leaf, p)}) ∧
      H = H.deleteEdges {s(leaf, p)} ⊔ SimpleGraph.edge leaf p := by
  have hp_ne : leaf ≠ p := hadj_lp.ne
  have huniq_nbr : ∀ w : Fin (n + 2), H.Adj leaf w ↔ w = p := by
    have hcard1 : (H.neighborFinset leaf).card = 1 := hdeg1
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
    have hp_mem : p ∈ H.neighborFinset leaf := by
      rw [SimpleGraph.mem_neighborFinset]
      exact hadj_lp
    rw [hu_eq, Finset.mem_singleton] at hp_mem
    subst hp_mem
    intro w
    rw [← SimpleGraph.mem_neighborFinset, hu_eq, Finset.mem_singleton]
  set H₀ := H.deleteEdges ({s(leaf, p)} : Set (Sym2 (Fin (n + 2))))
  have hH_decomp : H = H₀ ⊔ SimpleGraph.edge leaf p := by
    ext u w
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    simp only [H₀, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · intro h
      by_cases heq : (u = leaf ∧ w = p) ∨ (u = p ∧ w = leaf)
      · exact Or.inr ⟨heq, h.ne⟩
      · exact Or.inl ⟨h, heq⟩
    · rintro (⟨h, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
      · exact h
      · exact hadj_lp
      · exact hadj_lp.symm
  refine ⟨⟨?_, ⟨p, Finset.mem_erase.mpr ⟨hp_ne.symm, hp⟩⟩, ?_,
      hH.isAcyclic.anti (SimpleGraph.deleteEdges_le _)⟩,
    hH_decomp⟩
  · intro u w huw
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at huw
    obtain ⟨hu_al, hw_al⟩ := hH.adj_mem u w huw.left
    have hul : u ≠ leaf := by
      rintro rfl
      exact huw.right (Or.inl ⟨rfl, (huniq_nbr w).mp huw.left⟩)
    have hwl : w ≠ leaf := by
      rintro rfl
      exact huw.right (Or.inr ⟨(huniq_nbr u).mp huw.left.symm, rfl⟩)
    exact ⟨Finset.mem_erase.mpr ⟨hul, hu_al⟩, Finset.mem_erase.mpr ⟨hwl, hw_al⟩⟩
  · intro u hu w hw
    obtain ⟨hul, hu_al⟩ := Finset.mem_erase.mp hu
    obtain ⟨hwl, hw_al⟩ := Finset.mem_erase.mp hw
    obtain ⟨q, hq_path⟩ := (hH.connected_on u hu_al w hw_al).exists_isPath
    have hleaf_not_supp : leaf ∉ q.support := by
      have hno_int : ∀ {a b : Fin (n + 2)} (r : H.Walk a b),
          r.IsPath → a ≠ leaf → b ≠ leaf → leaf ∉ r.support := by
        intro a b r
        induction r with
        | nil =>
          intro _ ha _ hmem
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
          exact ha hmem.symm
        | @cons x y z hxy tail ih =>
          intro hr ha hb hmem
          rw [SimpleGraph.Walk.cons_isPath_iff] at hr
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
          rcases hmem with rfl | hmem_tail
          · exact ha rfl
          · by_cases hyl : y = leaf
            · subst hyl
              cases tail with
              | nil => exact hb rfl
              | @cons _ t _ hyt rest_w =>
                have hx_eq_p : x = p := (huniq_nbr x).mp hxy.symm
                have ht_eq_p : t = p := (huniq_nbr t).mp hyt
                have hxt : t = x := ht_eq_p.trans hx_eq_p.symm
                subst hxt
                exact hr.right (List.mem_cons_of_mem y rest_w.start_mem_support)
            · exact ih hr.left hyl hb hmem_tail
      exact hno_int q hq_path hul hwl
    have hedges_H₀ : ∀ e ∈ q.edges, e ∈ H₀.edgeSet := by
      intro e he
      have heH : e ∈ H.edgeSet := q.edges_subset_edgeSet he
      simp only [H₀, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨heH, fun heq => hleaf_not_supp ?_⟩
      exact q.fst_mem_support_of_mem_edges (heq ▸ he)
    exact (q.transfer H₀ hedges_H₀).reachable

private theorem pruferEncode_decode_tree_roundtrip {n : ℕ} :
    ∀ (k : ℕ) (alive : Finset (Fin (n + 2))) (H : SimpleGraph (Fin (n + 2)))
      [DecidableRel H.Adj],
      alive.card = k + 2 → IsTreeOn alive H →
      (pruferEncodeOn H k alive).length = k ∧
        (∀ x ∈ pruferEncodeOn H k alive, x ∈ alive) ∧
        pruferDecodeGraph alive (pruferEncodeOn H k alive) = H
  | 0, alive, H, _, hcard, hH => by
    have hne : alive.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hab_lt, halive_pair⟩ := finset_card_two_eq_pair_min_max alive (by omega) hne
    set a := alive.min' hne
    set b := alive.max' hne
    have hadj_ab : H.Adj a b := by
      obtain ⟨walk⟩ :=
        hH.connected_on a (Finset.min'_mem alive hne) b (Finset.max'_mem alive hne)
      have haw : H.Adj a walk.snd := walk.adj_snd (SimpleGraph.Walk.not_nil_of_ne hab_lt.ne)
      have hw_al : walk.snd ∈ alive := (hH.adj_mem a walk.snd haw).right
      rw [halive_pair] at hw_al
      rcases Finset.mem_insert.mp hw_al with hwa | hwb
      · rw [hwa] at haw
        exact absurd haw (H.loopless.irrefl a)
      · rwa [Finset.mem_singleton.mp hwb] at haw
    refine ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), ?_⟩
    ext u w
    dsimp only [pruferDecodeGraph, pruferEncodeOn, pruferEncodeList, pruferDecodeEdges]
    rw [dite_eq_left hne, Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hadj_ab
      · exact hadj_ab.symm
    · intro huw
      obtain ⟨hu_al, hw_al⟩ := hH.adj_mem u w huw
      rw [halive_pair] at hu_al hw_al
      rcases Finset.mem_insert.mp hu_al with rfl | hub <;>
        rcases Finset.mem_insert.mp hw_al with rfl | hwb
      · exact absurd huw (H.loopless.irrefl a)
      · rw [Finset.mem_singleton.mp hwb]
        exact ⟨hab_lt.ne, Or.inl ⟨rfl, rfl⟩⟩
      · rw [Finset.mem_singleton.mp hub]
        exact ⟨hab_lt.ne', Or.inr ⟨rfl, rfl⟩⟩
      · rw [Finset.mem_singleton.mp hub, Finset.mem_singleton.mp hwb] at huw
        exact absurd huw (H.loopless.irrefl b)
  | k + 1, alive, H, _, hcard, hH => by
    -- Phase 1: Prove a degree-1 vertex exists by handshake sum `∑ deg = 2(k + 2)` and peel it.
    have hdeg_pos : ∀ v ∈ alive, 1 ≤ H.degree v := by
      intro v hv
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < alive.card)
      obtain ⟨u, hu, huv⟩ : ∃ u ∈ alive, v ≠ u := by
        by_cases hvx : v = x
        · exact ⟨y, hy, hvx ▸ hxy⟩
        · exact ⟨x, hx, hvx⟩
      obtain ⟨walk⟩ := hH.connected_on v hv u hu
      have hvw : H.Adj v walk.snd := walk.adj_snd (SimpleGraph.Walk.not_nil_of_ne huv)
      refine Finset.card_pos.mpr ⟨walk.snd, ?_⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hvw
    have hsum_deg : ∑ v ∈ alive, H.degree v = 2 * (k + 2) := by
      have htot := H.sum_degrees_eq_twice_card_edges
      have hedges := card_edges_of_isTreeOn hH
      have hsub : (∑ v ∈ alive, H.degree v) = ∑ v : Fin (n + 2), H.degree v :=
        Finset.sum_subset (Finset.subset_univ alive) fun v _ hv => degree_eq_zero_of_notMem hH hv
      omega
    let deg1 := alive.filter fun v => (alive.filter fun w => decide (H.Adj v w) = true).card = 1
    have hdeg1_eq : deg1 = alive.filter fun v => H.degree v = 1 :=
      Finset.filter_congr fun v _ => by rw [live_degree_eq_degree hH v]
    have hdeg1_ne : deg1.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, hdeg1_eq, Finset.filter_eq_empty_iff] at hempty
      have hge2 : ∀ v ∈ alive, 2 ≤ H.degree v := by
        intro v hv
        have h1 := hdeg_pos v hv
        have hne1 := hempty hv
        omega
      have hsum_ge : 2 * (k + 3) ≤ ∑ v ∈ alive, H.degree v := by
        calc 2 * (k + 3) = ∑ _v ∈ alive, 2 := by
              rw [Finset.sum_const, hcard, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ alive, H.degree v := Finset.sum_le_sum hge2
      omega
    set leaf := deg1.min' hdeg1_ne
    have hleaf_deg1_mem := Finset.mem_filter.mp (Finset.min'_mem deg1 hdeg1_ne)
    have hleaf_alive : leaf ∈ alive := hleaf_deg1_mem.left
    have hleaf_deg : H.degree leaf = 1 := by
      rw [← live_degree_eq_degree hH leaf]
      exact hleaf_deg1_mem.right
    let nbrs := alive.filter fun w => decide (H.Adj leaf w) = true
    have hnbrs_card : nbrs.card = 1 := hleaf_deg1_mem.right
    have hnbrs_ne : nbrs.Nonempty := Finset.card_pos.mp (by omega)
    set p := nbrs.min' hnbrs_ne
    have hp_mem := Finset.mem_filter.mp (Finset.min'_mem nbrs hnbrs_ne)
    have hp_alive : p ∈ alive := hp_mem.left
    have hadj_lp : H.Adj leaf p := of_decide_eq_true hp_mem.right
    -- Phase 2: Delete `s(leaf, p)` and apply the induction hypothesis to `H₀`.
    obtain ⟨hH₀_tree, hH_decomp⟩ := isTreeOn_erase_leaf hH hp_alive hleaf_deg hadj_lp
    set H₀ := H.deleteEdges ({s(leaf, p)} : Set (Sym2 (Fin (n + 2))))
    let _ : DecidableRel H₀.Adj := Classical.decRel H₀.Adj
    have hcard₀ : (alive.erase leaf).card = k + 2 := by
      rw [Finset.card_erase_of_mem hleaf_alive]
      omega
    obtain ⟨hlen₀, hmem₀, hdec₀⟩ :=
      pruferEncode_decode_tree_roundtrip k (alive.erase leaf) H₀ hcard₀ hH₀_tree
    set rest := pruferEncodeOn H₀ k (alive.erase leaf)
    have henc_step : pruferEncodeOn H (k + 1) alive = p :: rest := by
      change (if h1 : deg1.Nonempty then
        let lf := deg1.min' h1
        let nb := alive.filter fun w => decide (H.Adj lf w) = true
        if h2 : nb.Nonempty then
          nb.min' h2 :: pruferEncodeList (fun u w => decide (H.Adj u w)) k (alive.erase lf)
        else []
      else []) = p :: rest
      rw [dite_eq_left hdeg1_ne]
      dsimp only
      change (if h2 : nbrs.Nonempty then
        nbrs.min' h2 :: pruferEncodeList (fun u w => decide (H.Adj u w)) k (alive.erase leaf)
      else []) = p :: rest
      rw [dite_eq_left hnbrs_ne]
      congr 1
      exact pruferEncodeList_congr_alive k (alive.erase leaf)
        (decide_sup_edge_eq_on_erase hH_decomp)
    rw [henc_step]
    have hlen_cons : (p :: rest).length = k + 1 := by simp only [List.length_cons, hlen₀]
    have hmem_cons : ∀ x ∈ p :: rest, x ∈ alive := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact hp_alive
      · exact Finset.mem_of_mem_erase (hmem₀ x hxr)
    -- Phase 3: Reconstruct `H` by verifying `leaf` is the minimum vertex absent from `p :: rest`.
    obtain ⟨_, hdeg_spec₀, _⟩ := pruferDecodeEdges_spec rest (alive.erase leaf)
      (by rw [hcard₀, hlen₀]) hmem₀
    have hnadj₀_leaf : ∀ w : Fin (n + 2), ¬ H₀.Adj leaf w :=
      fun w hw => (Finset.mem_erase.mp (hH₀_tree.adj_mem leaf w hw).left).left rfl
    have hdeg_H : ∀ v ∈ alive, H.degree v = (p :: rest).count v + 1 := by
      intro v hv
      rw [degree_sup_edge_leaf hH_decomp hadj_lp.ne hnadj₀_leaf v]
      by_cases hvl : v = leaf
      · subst hvl
        have hnot_rest : leaf ∉ rest := fun hr => (Finset.mem_erase.mp (hmem₀ leaf hr)).left rfl
        have hnot_cons : leaf ∉ p :: rest := by
          simp only [List.mem_cons, not_or]
          exact ⟨hadj_lp.ne, hnot_rest⟩
        rw [ite_eq_left rfl, List.count_eq_zero.mpr hnot_cons]
      · have hv_er : v ∈ alive.erase leaf := Finset.mem_erase.mpr ⟨hvl, hv⟩
        have hdeg_H₀_eq : H₀.degree v = rest.count v + 1 := by
          have hnb_eq : H₀.neighborFinset v =
              (pruferDecodeGraph (alive.erase leaf) rest).neighborFinset v := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset, hdec₀]
          have hd_spec : (pruferDecodeGraph (alive.erase leaf) rest).degree v =
              rest.count v + 1 := by
            simpa only [ite_eq_left hv_er] using hdeg_spec₀ v
          rw [SimpleGraph.degree, hnb_eq, ← SimpleGraph.degree, hd_spec]
        rw [ite_eq_right hvl]
        by_cases hvp : v = p
        · subst hvp
          rw [ite_eq_left rfl, hdeg_H₀_eq, List.count_cons_self]
        · rw [ite_eq_right hvp, hdeg_H₀_eq, List.count_cons_of_ne (Ne.symm hvp)]
    have hleaves_eq_deg1 : (alive.filter fun v => v ∉ p :: rest) = deg1 := by
      rw [hdeg1_eq]
      refine Finset.filter_congr fun v hv => ?_
      rw [hdeg_H v hv]
      constructor
      · intro hnot
        rw [List.count_eq_zero.mpr hnot]
      · intro h1
        exact List.count_eq_zero.mp (by omega)
    have hleaves_ne : (alive.filter fun v => v ∉ p :: rest).Nonempty :=
      hleaves_eq_deg1.symm ▸ hdeg1_ne
    have hmin_eq : (alive.filter fun v => v ∉ p :: rest).min' hleaves_ne = leaf := by
      dsimp only [leaf]
      congr 1
    have hdec_cons : pruferDecodeEdges alive (p :: rest) =
        insert s(leaf, p) (pruferDecodeEdges (alive.erase leaf) rest) := by
      dsimp only [pruferDecodeEdges]
      rw [dite_eq_left hleaves_ne, hmin_eq]
    refine ⟨hlen_cons, hmem_cons, ?_⟩
    ext u w
    rw [hH_decomp, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    simp only [pruferDecodeGraph, hdec_cons, Finset.mem_insert, Sym2.eq_iff]
    constructor
    · rintro ⟨huw_ne, heq_e | hmem_e⟩
      · exact Or.inr ⟨heq_e, huw_ne⟩
      · left
        rw [← hdec₀]
        exact ⟨huw_ne, hmem_e⟩
    · rintro (h0 | ⟨heq_e, huw_ne⟩)
      · rw [← hdec₀] at h0
        exact ⟨h0.left, Or.inr h0.right⟩
      · exact ⟨huw_ne, Or.inl heq_e⟩

private theorem pruferEncode_congr_inst {n : ℕ} (G₁ G₂ : SimpleGraph (Fin (n + 2)))
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hG : G₁ = G₂) :
    pruferEncode n G₁ = pruferEncode n G₂ := by
  funext j
  simp only [pruferEncode]
  congr 1
  refine pruferEncodeList_congr_alive n Finset.univ fun u _ w _ => ?_
  exact Bool.decide_congr (by rw [hG])

private theorem pruferDecode_spec (n : ℕ) (c : Fin n → Fin (n + 2)) :
    (pruferDecode n c).IsTree ∧
      (∀ v : Fin (n + 2),
        (pruferDecode n c).degree v = (Finset.univ.filter fun j : Fin n => c j = v).card + 1) ∧
      pruferEncode n (pruferDecode n c) = c := by
  have hcard : (Finset.univ : Finset (Fin (n + 2))).card = (List.ofFn c).length + 2 := by
    rw [Finset.card_univ, Fintype.card_fin, List.length_ofFn]
  obtain ⟨htreeOn, hdeg_spec, henc_spec⟩ :=
    pruferDecodeEdges_spec (List.ofFn c) Finset.univ hcard fun _ _ => Finset.mem_univ _
  have htree : (pruferDecode n c).IsTree := (isTreeOn_univ_iff _).mp htreeOn
  refine ⟨htree, fun v => ?_, ?_⟩
  · have hnb : (pruferDecode n c).neighborFinset v =
        (pruferDecodeGraph Finset.univ (List.ofFn c)).neighborFinset v := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      rfl
    have hdH : (pruferDecode n c).degree v = (List.ofFn c).count v + 1 := by
      rw [SimpleGraph.degree, hnb, ← SimpleGraph.degree]
      simpa only [Finset.mem_univ, ↓reduceIte] using hdeg_spec v
    have hcount_eq : (List.ofFn c).count v =
        (Finset.univ.filter fun j : Fin n => c j = v).card := by
      rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map,
        List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
      congr 1
      ext j
      simp
    rw [hdH, hcount_eq]
  · funext j
    have hlt : j.val < (List.ofFn c).length := by
      rw [List.length_ofFn]
      exact j.isLt
    simp only [pruferEncode]
    rw [List.length_ofFn] at henc_spec
    change (pruferEncodeOn (pruferDecodeGraph Finset.univ (List.ofFn c)) n Finset.univ).getD
        j.val 0 = c j
    rw [henc_spec, List.getD_eq_getElem _ _ hlt, List.getElem_ofFn]

/-- Every decoded graph `pruferDecode n c` is a tree on `Fin (n + 2)`. -/
theorem isTree_pruferDecode (n : ℕ) (c : Fin n → Fin (n + 2)) :
    (pruferDecode n c).IsTree :=
  (pruferDecode_spec n c).left

/-- Every vertex `v` in `pruferDecode n c` has degree `#{j | c j = v} + 1`. -/
theorem degree_pruferDecode (n : ℕ) (c : Fin n → Fin (n + 2)) (v : Fin (n + 2)) :
    (pruferDecode n c).degree v = (Finset.univ.filter fun j : Fin n => c j = v).card + 1 :=
  (pruferDecode_spec n c).right.left v

/-- `pruferEncode n` is a left inverse to `pruferDecode n` on all codes `Fin n → Fin (n + 2)`. -/
theorem pruferEncode_pruferDecode (n : ℕ) (c : Fin n → Fin (n + 2)) :
    pruferEncode n (pruferDecode n c) = c :=
  (pruferDecode_spec n c).right.right

/-- `pruferDecode n` is a left inverse to `pruferEncode n` on all trees on `Fin (n + 2)`. -/
theorem pruferDecode_pruferEncode {n : ℕ} (T : SimpleGraph (Fin (n + 2))) [DecidableRel T.Adj]
    (hT : T.IsTree) :
    pruferDecode n (pruferEncode n T) = T := by
  have hcard : (Finset.univ : Finset (Fin (n + 2))).card = n + 2 := by
    rw [Finset.card_univ, Fintype.card_fin]
  have htreeOn : IsTreeOn Finset.univ T := (isTreeOn_univ_iff T).mpr hT
  obtain ⟨hlen, _, hdec⟩ := pruferEncode_decode_tree_roundtrip n Finset.univ T hcard htreeOn
  set L := pruferEncodeOn T n Finset.univ
  have hofFn : List.ofFn (pruferEncode n T) = L := by
    apply List.ext_getElem
    · rw [List.length_ofFn, hlen]
    · intro i _ hi2
      rw [List.getElem_ofFn]
      dsimp only [pruferEncode]
      exact List.getD_eq_getElem L 0 hi2
  change pruferDecodeGraph Finset.univ (List.ofFn (pruferEncode n T)) = T
  rw [hofFn, hdec]

/-- **Prüfer's Bijection (1918):** explicit equivalence between all labelled trees on `Fin (n + 2)`
and Prüfer codes `Fin n → Fin (n + 2)`, whose inverse is the computable decoder
`pruferDecode n`. -/
@[expose] noncomputable def pruferEquiv (n : ℕ) :
    {T : SimpleGraph (Fin (n + 2)) // T.IsTree} ≃ (Fin n → Fin (n + 2)) where
  toFun T :=
    letI : DecidableRel T.val.Adj := Classical.decRel T.val.Adj
    pruferEncode n T.val
  invFun c := ⟨pruferDecode n c, isTree_pruferDecode n c⟩
  left_inv T := by
    let _ : DecidableRel T.val.Adj := Classical.decRel T.val.Adj
    exact Subtype.ext (pruferDecode_pruferEncode T.val T.property)
  right_inv c := by
    dsimp only
    exact (@pruferEncode_congr_inst n (pruferDecode n c) (pruferDecode n c)
      (Classical.decRel (pruferDecode n c).Adj) (instDecidableRelPruferDecodeAdj n c) rfl).trans
      (pruferEncode_pruferDecode n c)

/-- On a tree with any decidable adjacency relation, `pruferEquiv n` agrees with the computable
encoder `pruferEncode n`. -/
theorem pruferEquiv_apply {n : ℕ} (T : {H : SimpleGraph (Fin (n + 2)) // H.IsTree})
    [DecidableRel T.val.Adj] :
    pruferEquiv n T = pruferEncode n T.val :=
  @pruferEncode_congr_inst n T.val T.val (Classical.decRel T.val.Adj) _ rfl

/-- The inverse of `pruferEquiv n` is definitionally the computable decoder `pruferDecode n`. -/
@[simp]
theorem pruferEquiv_symm_apply (n : ℕ) (c : Fin n → Fin (n + 2)) :
    ((pruferEquiv n).symm c).val = pruferDecode n c :=
  rfl

/-- **Prüfer degree-frequency law:** for every tree `T` on `Fin (n + 2)` and vertex `v`,
`deg_T(v) = #{j : Fin n | pruferEquiv n T j = v} + 1`. -/
theorem degree_eq_count_pruferEquiv_add_one {n : ℕ}
    (T : {H : SimpleGraph (Fin (n + 2)) // H.IsTree}) [DecidableRel T.val.Adj]
    (v : Fin (n + 2)) :
    T.val.degree v = (Finset.univ.filter fun j : Fin n => pruferEquiv n T j = v).card + 1 := by
  set c := pruferEquiv n T
  have hdec_eq : pruferDecode n c = T.val := by
    rw [← pruferEquiv_symm_apply n c, (pruferEquiv n).symm_apply_apply T]
  have hnb : T.val.neighborFinset v = (pruferDecode n c).neighborFinset v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, hdec_eq]
  rw [SimpleGraph.degree, hnb, ← SimpleGraph.degree]
  exact degree_pruferDecode n c v

end Cslib.Combinatorics.ChaikenAndPrufer
