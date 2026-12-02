/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Safe Separators of Size 0, 1, and 2 for Treewidth

A vertex separator `S` of a finite simple graph `G` is *safe for treewidth* if the **maximum**
treewidth of the completed pieces `G[S ∪ C] + clique(S)` over all connected components `C` of
`G \ S` equals `G.treewidth` (Bodlaender and Koster, *Safe Separators for Treewidth*, Technical
Report UU-CS-2003-027, §2 Definition 4 and Lemma 5).

## Scope and Provenance

* `IsSafeForTreewidth` follows Bodlaender–Koster UU-CS-2003-027, §2 Definition 4.
* `treewidth_le_sup_inducedPlusClique` formalizes the clique-separator gluing upper bound
  (UU-CS-2003-027, §2 Lemma 5).
* `isSafeForTreewidth_of_card_le_one` proves every separator of size `0` or `1` is safe.
* `isSafeForTreewidth_of_card_eq_two` proves every inclusion-minimal 2-separator
  (`∀ x ∈ S, ¬ IsGraphSeparator G {x}`, which for a 2-separator also excludes `∅`) is safe for
  treewidth (Bodlaender–Koster UU-CS-2003-027, §3 Corollary 14), via the helper
  `exists_path_across_component`.

## Main definitions

* `IsGraphSeparator`: `S` disconnects `G` (its complement is nonempty and disconnected).
* `inducedPlusClique`: the induced subgraph on `S ∪ V'` with a clique added on `S`.
* `IsSafeForTreewidth`: the supremum over components `C` of `G \ S` of
  `(inducedPlusClique G S C).treewidth` equals `G.treewidth`.

## Main results

* `treewidth_le_sup_inducedPlusClique`: gluing clique-separator tree decompositions bounds
  `G.treewidth` by the maximum treewidth of `inducedPlusClique G S C` over components `C`.
* `isSafeForTreewidth_of_card_le_one`: every separator of size `0` or `1` is safe for treewidth.
* `isSafeForTreewidth_of_card_eq_two`: every inclusion-minimal separator of size `2` is safe for
  treewidth.
-/
public section

namespace Cslib.SimpleGraph.TreeDecomposition

open _root_.SimpleGraph

section Definitions

variable {V : Type*}

/-- A vertex subset `S` is a **separator** of `G` if `G \ S` is nonempty and not connected. -/
@[expose] def IsGraphSeparator (G : SimpleGraph V) (S : Set V) : Prop :=
  (Sᶜ : Set V).Nonempty ∧ ¬ (G.induce Sᶜ).Connected

/-- The graph `G[S ∪ V'] + clique(S)` on vertex subtype `S ∪ V'`: edges of `G` inside `S ∪ V'`
together with all pairs of distinct vertices in `S`. -/
@[expose] def inducedPlusClique (G : SimpleGraph V) (S V' : Set V) : SimpleGraph ↑(S ∪ V') where
  Adj u v := G.Adj u.val v.val ∨ (u.val ∈ S ∧ v.val ∈ S ∧ u.val ≠ v.val)
  symm := ⟨by
    intro u v h
    rcases h with h | ⟨hu, hv, hne⟩
    · exact .inl h.symm
    · exact .inr ⟨hv, hu, hne.symm⟩⟩
  loopless := ⟨fun u h => by
    rcases h with h | ⟨_, _, hne⟩
    · exact G.loopless.irrefl u.val h
    · exact hne rfl⟩

/-- A separator `S` of a finite graph `G` is **safe for treewidth** if the maximum treewidth
over all connected components `C` of `G \ S` of `G[S ∪ C] + clique(S)` equals `G.treewidth`. -/
@[expose] def IsSafeForTreewidth [Finite V] (G : SimpleGraph V) (S : Set V) : Prop :=
  let _ := Fintype.ofFinite (G.induce Sᶜ).ConnectedComponent
  (Finset.univ : Finset (G.induce Sᶜ).ConnectedComponent).sup
    (fun C => (inducedPlusClique G S (Subtype.val '' C.supp)).treewidth) = G.treewidth

end Definitions

section SafeSeparators

variable {V : Type*} [Finite V]

/-- Gluing clique-separator tree decompositions: if `S` is a separator of `G`, then
`G.treewidth` is at most the maximum treewidth over components `C` of `G \ S` of
`inducedPlusClique G S C`. -/
theorem treewidth_le_sup_inducedPlusClique (G : SimpleGraph V) (S : Finset V)
    (hsep : IsGraphSeparator G (S : Set V)) :
    G.treewidth ≤
      let _ := Fintype.ofFinite (G.induce (S : Set V)ᶜ).ConnectedComponent
      (Finset.univ : Finset (G.induce (S : Set V)ᶜ).ConnectedComponent).sup
        (fun C => (inducedPlusClique G (S : Set V) (Subtype.val '' C.supp)).treewidth) := by
  classical
  have := Fintype.ofFinite V
  let _ := Fintype.ofFinite (G.induce (S : Set V)ᶜ).ConnectedComponent
  dsimp only
  let Comp := (G.induce (S : Set V)ᶜ).ConnectedComponent
  let W (C : Comp) : Set V := (S : Set V) ∪ Subtype.val '' C.supp
  let H (C : Comp) : SimpleGraph (W C) := inducedPlusClique G (S : Set V) (Subtype.val '' C.supp)
  -- A vertex outside `S` lies in exactly one piece: the one of its component.
  have hmem : ∀ {v : V} (hv : v ∉ S) {C : Comp},
      v ∈ W C ↔ C = (G.induce (S : Set V)ᶜ).connectedComponentMk ⟨v, hv⟩ := by
    intro v hv C
    simp [W, hv, ConnectedComponent.mem_supp_iff, eq_comm]
  have hmem_adj : ∀ {u v : V} (hu : u ∉ S), G.Adj u v →
      v ∈ W ((G.induce (S : Set V)ᶜ).connectedComponentMk ⟨u, hu⟩) := by
    intro u v hu huv
    by_cases hv : v ∈ S
    · exact .inl hv
    · exact (hmem hv).2 (ConnectedComponent.sound
        (show (G.induce (S : Set V)ᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv).reachable)
  -- Optimal decompositions of the pieces, each with a node `root C` whose bag contains `S`.
  have hD : ∀ C : Comp, ∃ (n : ℕ) (D : (H C).TreeDecomposition (Fin n)) (r : Fin n),
      D.width = (H C).treewidth ∧ ∀ v (hv : v ∈ S), ⟨v, .inl hv⟩ ∈ D.bag r := by
    intro C
    obtain ⟨n, D, hDw⟩ := exists_width_eq_treewidth (G := H C)
    obtain ⟨r, hr⟩ := D.exists_subset_bag_of_isClique
      (K := Finset.univ.filter fun u : W C => u.val ∈ S) fun u hu v hv huv =>
        .inr ⟨by simpa using hu, by simpa using hv, fun h => huv (Subtype.ext h)⟩
    exact ⟨n, D, r, hDw, fun v hv => hr (by simp [hv])⟩
  choose n D root hDw hroot using hD
  -- Glue: a hub node `none` with bag `S`, joined to the root of each component's tree.
  let Idx := Option (Σ C : Comp, Fin (n C))
  let p : Idx → Idx
    | none => none
    | some ⟨C, t⟩ => if t = root C then none else some ⟨C, (D C).isTree.parent (root C) t⟩
  let rk : Idx → ℕ
    | none => 0
    | some ⟨C, t⟩ => ((D C).isTree.pathTo (root C) t).length + 1
  have hrk : ∀ x, x ≠ none → rk (p x) < rk x := by
    rintro (_ | ⟨C, t⟩) hx
    · exact absurd rfl hx
    · simp only [p]
      split_ifs with ht
      · simp [rk]
      · simp only [rk, ← (D C).isTree.length_pathTo_parent (root C) ht]
        omega
  have hroot_adj : ∀ C, (parentGraph p).Adj (some ⟨C, root C⟩) none := fun C =>
    (parentGraph_adj_of_rank rfl hrk).2 (.inl ⟨Option.some_ne_none _, by simp [p]⟩)
  have hemb : ∀ C {s t}, (D C).tree.Adj s t →
      (parentGraph p).Adj (some ⟨C, s⟩) (some ⟨C, t⟩) := by
    intro C s t h
    rcases ((D C).isTree.adj_iff_parent (root C)).1 h with ⟨hs, rfl⟩ | ⟨ht, rfl⟩
    · exact (parentGraph_adj_of_rank rfl hrk).2 (.inl ⟨Option.some_ne_none _, by simp [p, hs]⟩)
    · exact (parentGraph_adj_of_rank rfl hrk).2 (.inr ⟨Option.some_ne_none _, by simp [p, ht]⟩)
  let bag : Idx → Finset V
    | none => S
    | some ⟨C, t⟩ => ((D C).bag t).image Subtype.val
  have hlift : ∀ C {u v : V} (hu : u ∈ W C) (hv : v ∈ W C), (H C).Adj ⟨u, hu⟩ ⟨v, hv⟩ →
      ∃ x, u ∈ bag x ∧ v ∈ bag x := fun C _ _ _ _ h =>
    let ⟨t, htu, htv⟩ := (D C).exists_adj_mem_bag h
    ⟨some ⟨C, t⟩, Finset.mem_image_of_mem _ htu, Finset.mem_image_of_mem _ htv⟩
  -- Within one piece, the nodes containing a vertex are connected.
  have hpiece : ∀ C (w : W C) {s t} (hs : w ∈ (D C).bag s) (ht : w ∈ (D C).bag t),
      ((parentGraph p).induce {x | w.val ∈ bag x}).Reachable
        ⟨some ⟨C, s⟩, Finset.mem_image_of_mem _ hs⟩ ⟨some ⟨C, t⟩, Finset.mem_image_of_mem _ ht⟩ :=
    fun C w s t hs ht => ((D C).preconnected_bag w ⟨s, hs⟩ ⟨t, ht⟩).map
      (⟨fun u => ⟨some ⟨C, u⟩, Finset.mem_image_of_mem _ u.property⟩, hemb C⟩ :
        (D C).tree.induce {u | w ∈ (D C).bag u} →g (parentGraph p).induce {x | w.val ∈ bag x})
  let TD : G.TreeDecomposition Idx :=
    { tree := parentGraph p
      isTree := parentGraph_isTree_of_rank rfl hrk
      bag := bag
      exists_mem_bag := fun v => by
        by_cases hv : v ∈ S
        · exact ⟨none, hv⟩
        · obtain ⟨t, ht⟩ := (D _).exists_mem_bag ⟨v, (hmem hv).2 rfl⟩
          exact ⟨some ⟨_, t⟩, Finset.mem_image_of_mem _ ht⟩
      exists_adj_mem_bag := fun u v huv => by
        by_cases hu : u ∈ S
        · by_cases hv : v ∈ S
          · exact ⟨none, hu, hv⟩
          · obtain ⟨x, hxv, hxu⟩ := hlift _ ((hmem hv).2 rfl) (hmem_adj hv huv.symm)
              (.inl huv.symm)
            exact ⟨x, hxu, hxv⟩
        · exact hlift _ ((hmem hu).2 rfl) (hmem_adj hu huv) (.inl huv)
      preconnected_bag := fun v => by
        by_cases hv : v ∈ S
        · -- Every node containing `v ∈ S` reaches the hub.
          have hto : ∀ x (hx : v ∈ bag x),
              ((parentGraph p).induce {x | v ∈ bag x}).Reachable ⟨x, hx⟩ ⟨none, hv⟩ := by
            rintro (_ | ⟨C, t⟩) hx
            · rfl
            · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
              have hadj : ((parentGraph p).induce {x | w.val ∈ bag x}).Adj
                  ⟨some ⟨C, root C⟩, Finset.mem_image_of_mem _ (hroot C _ hv)⟩ ⟨none, hv⟩ :=
                hroot_adj C
              exact (hpiece C w hw (hroot C _ hv)).trans hadj.reachable
          rintro ⟨x, hx⟩ ⟨y, hy⟩
          exact (hto x hx).trans (hto y hy).symm
        · -- Every node containing `v ∉ S` lies in the tree of `v`'s component.
          rintro ⟨_ | ⟨C, s⟩, hs⟩ ⟨_ | ⟨C', t⟩, ht⟩
          · exact absurd hs hv
          · exact absurd hs hv
          · exact absurd ht hv
          · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hs
            obtain ⟨w', hw', hww'⟩ := Finset.mem_image.1 ht
            obtain rfl : C = C' :=
              ((hmem hv).1 w.property).trans ((hmem hv).1 (hww' ▸ w'.property)).symm
            obtain rfl : w' = w := Subtype.ext hww'
            exact hpiece C w' hw hw' }
  -- Every bag has at most `sup + 1` vertices; the hub bag `S` lies inside a root bag.
  have hcard : ∀ C t, (bag (some ⟨C, t⟩)).card ≤
      (Finset.univ.sup fun C => (H C).treewidth) + 1 := fun C t =>
    Finset.card_image_le.trans (((D C).card_bag_le t).trans (by
      rw [hDw C]
      exact Nat.add_le_add_right (Finset.le_sup (f := fun C => (H C).treewidth)
        (Finset.mem_univ C)) 1))
  refine (G.treewidth_le_width TD).trans (TD.width_le_iff.2 ?_)
  rintro (_ | ⟨C, t⟩)
  · obtain ⟨v, hv⟩ := hsep.1
    let C := (G.induce (S : Set V)ᶜ).connectedComponentMk ⟨v, hv⟩
    exact (Finset.card_le_card fun v hv => Finset.mem_image_of_mem _ (hroot C v hv)).trans
      (hcard C (root C))
  · exact hcard C t

/-- Every separator of size `0` or `1` is safe for treewidth. -/
theorem isSafeForTreewidth_of_card_le_one (G : SimpleGraph V) (S : Finset V)
    (hcard : S.card ≤ 1) (hsep : IsGraphSeparator G (S : Set V)) :
    IsSafeForTreewidth G (S : Set V) := by
  classical
  have := Fintype.ofFinite (G.induce (S : Set V)ᶜ).ConnectedComponent
  have hle : ∀ C : (G.induce (S : Set V)ᶜ).ConnectedComponent,
      (inducedPlusClique G (S : Set V) (Subtype.val '' C.supp)).treewidth ≤ G.treewidth := by
    intro C
    let hom : inducedPlusClique G (S : Set V) (Subtype.val '' C.supp) →g G :=
      { toFun := Subtype.val
        map_rel' := fun {u v} huv => by
          rcases huv with h | ⟨hu, hv, hne⟩
          · exact h
          · exfalso
            have h1 : S.card ≤ 1 := hcard
            rw [Finset.card_le_one] at h1
            exact hne (h1 u.val hu v.val hv) }
    exact SimpleGraph.treewidth_le_of_hom hom Subtype.val_injective
  exact le_antisymm (Finset.sup_le fun C _ => hle C) (treewidth_le_sup_inducedPlusClique G S hsep)

private theorem mem_supp_of_mem_support_walk {W : Type*} {H : SimpleGraph W}
    {C : H.ConnectedComponent} {u v z : W}
    (w : H.Walk u v) (hu : H.connectedComponentMk u = C) (hz : z ∈ w.support) : z ∈ C.supp := by
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hu]
  exact SimpleGraph.ConnectedComponent.sound
    (SimpleGraph.Walk.reachable_of_mem_support w.start_mem_support hz).symm

omit [Finite V] in
/-- Given distinct vertices `a, b` with `S = {a, b}` such that neither `{a}` nor `{b}` is a
separator of `G`, and any connected component `C` of `G \ S`, there exists a path in `G` from `a`
to `b` whose internal vertices all lie in `C`. -/
theorem exists_path_across_component [DecidableEq V] (G : SimpleGraph V) (S : Finset V) {a b : V}
    (hab : a ≠ b) (hS : S = {a, b}) (C : (G.induce (S : Set V)ᶜ).ConnectedComponent)
    (hno_a : ¬ IsGraphSeparator G {a}) (hno_b : ¬ IsGraphSeparator G {b}) :
    ∃ p : G.Walk a b, p.IsPath ∧
      ∀ x ∈ p.support, x ≠ a → x ≠ b → x ∈ Subtype.val '' C.supp := by
  classical
  -- Each `s ∈ S = {s, o}` has a neighbour in `C`: otherwise a walk in `G - o` from `C` to `s`
  -- leaves `C` through a vertex of `G \ S` adjacent to `C`, which then lies in `C`.
  have hex_adj : ∀ s o : V, S = {s, o} → s ≠ o → ¬ IsGraphSeparator G {o} →
      ∃ z ∈ C.supp, G.Adj s z.val := by
    intro s o hSso hso hno
    by_contra! hnone
    obtain ⟨z₀, hz₀⟩ := C.nonempty_supp
    rw [IsGraphSeparator, not_and, not_not] at hno
    obtain ⟨w⟩ := hno ⟨s, hso⟩
      ⟨z₀.val, fun h => z₀.property (by simp [hSso, Set.mem_singleton_iff.1 h])⟩ ⟨s, hso⟩
    obtain ⟨d, -, ⟨x, hx, hxd⟩, hd⟩ := w.exists_boundary_dart
      {y | y.val ∈ Subtype.val '' C.supp} ⟨z₀, hz₀, rfl⟩ fun ⟨y, _, hy⟩ =>
        y.property (by simp [hSso, hy])
    have hadj : G.Adj x.val d.snd.val := hxd ▸ d.adj
    by_cases hyS : d.snd.val ∈ S
    · have hys : d.snd.val = s := by
        simpa [hSso, show d.snd.val ≠ o from d.snd.property] using hyS
      exact hnone x hx (hys ▸ hadj.symm)
    · refine hd ⟨⟨_, hyS⟩, ?_, rfl⟩
      rw [ConnectedComponent.mem_supp_iff] at hx ⊢
      exact (ConnectedComponent.sound
        (show (G.induce (S : Set V)ᶜ).Adj x ⟨_, hyS⟩ from hadj).reachable).symm.trans hx
  obtain ⟨za, hzaC, hadj_a⟩ := hex_adj a b hS hab hno_b
  obtain ⟨zb, hzbC, hadj_b⟩ := hex_adj b a (hS.trans (Finset.pair_comm a b)) hab.symm hno_a
  -- Join `a` and `b` through a walk in `C` between their neighbours.
  rw [ConnectedComponent.mem_supp_iff] at hzaC hzbC
  obtain ⟨q⟩ := ConnectedComponent.exact (hzaC.trans hzbC.symm)
  let q' : G.Walk za.val zb.val := q.map (Embedding.induce (S : Set V)ᶜ).toHom
  let w : G.Walk a b := .cons hadj_a (q'.concat hadj_b.symm)
  refine ⟨w.toPath, w.toPath.isPath, fun x hx hxa hxb => ?_⟩
  have hxw : x ∈ (Walk.cons hadj_a (q'.concat hadj_b.symm)).support :=
    w.support_toPath_subset_support hx
  rw [Walk.support_cons, Walk.support_concat] at hxw
  simp only [List.mem_cons, List.mem_append, hxa, hxb, false_or, List.not_mem_nil, or_false] at hxw
  have hxq : x ∈ (q.map (Embedding.induce (S : Set V)ᶜ).toHom).support := hxw
  rw [Walk.support_map, List.mem_map] at hxq
  obtain ⟨y, hyq, rfl⟩ := hxq
  exact ⟨y, mem_supp_of_mem_support_walk q hzaC hyq, rfl⟩

omit [Finite V] in
private theorem tree_induce_union_walk_preconnected {TIdx : Type*}
    {G : SimpleGraph V} (TD : G.TreeDecomposition TIdx) {u v : V} (w : G.Walk u v) :
    (TD.tree.induce {t : TIdx | ∃ y ∈ w.support, y ∈ TD.bag t}).Preconnected := by
  induction w with
  | @nil u =>
    convert TD.preconnected_bag u using 2 <;> simp
  | @cons u m v hum rest ih =>
    obtain ⟨t₀, hu₀, hm₀⟩ := TD.exists_adj_mem_bag hum
    let P := {t : TIdx | ∃ y ∈ (Walk.cons hum rest).support, y ∈ TD.bag t}
    have ht₀ : t₀ ∈ P := ⟨u, by simp, hu₀⟩
    have hto : ∀ (t : TIdx) (ht : t ∈ P), (TD.tree.induce P).Reachable ⟨t, ht⟩ ⟨t₀, ht₀⟩ := by
      rintro t ⟨y, hy_mem, hy_bag⟩
      rcases List.mem_cons.mp hy_mem with rfl | hy_rest
      · exact (TD.preconnected_bag y ⟨t, hy_bag⟩ ⟨t₀, hu₀⟩).map
          (TD.tree.induceHomOfLE (s' := P) fun _ hz => ⟨y, by simp, hz⟩).toHom
      · exact (ih ⟨t, y, hy_rest, hy_bag⟩ ⟨t₀, m, rest.start_mem_support, hm₀⟩).map
          (TD.tree.induceHomOfLE (s := {z | ∃ y ∈ rest.support, y ∈ TD.bag z}) (s' := P)
            fun _ ⟨w, hw, hwz⟩ => ⟨w, List.mem_cons_of_mem _ hw, hwz⟩).toHom
    rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    exact (hto t₁ ht₁).trans (hto t₂ ht₂).symm

/-- Every inclusion-minimal separator of size `2` (a 2-separator `S` containing no 1-separator) is
safe for treewidth (Bodlaender–Koster UU-CS-2003-027, §3 Corollary 14). -/
theorem isSafeForTreewidth_of_card_eq_two (G : SimpleGraph V) (S : Finset V)
    (hcard : S.card = 2) (hsep : IsGraphSeparator G (S : Set V))
    (hmin : ∀ x ∈ S, ¬ IsGraphSeparator G {x}) :
    IsSafeForTreewidth G (S : Set V) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite (G.induce (S : Set V)ᶜ).ConnectedComponent
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  refine le_antisymm (Finset.sup_le fun C _ => ?_)
    (treewidth_le_sup_inducedPlusClique G ({a, b} : Finset V) hsep)
  -- `G \ S` is disconnected, so it has a component `C₁ ≠ C`.
  obtain ⟨C₁, hC₁_ne⟩ :
      ∃ C₁ : (G.induce (({a, b} : Finset V) : Set V)ᶜ).ConnectedComponent, C₁ ≠ C := by
    by_contra! h
    exact hsep.2 { preconnected := fun x y => ConnectedComponent.exact ((h _).trans (h _).symm)
                   nonempty := hsep.1.to_subtype }
  -- A path from `b` to `a` through `C₁`: its part `r` after `b` avoids `b` and `C`.
  obtain ⟨p, hp_path, hp_supp⟩ := exists_path_across_component G {a, b} hab rfl C₁
      (hmin a (by simp)) (hmin b (by simp))
  obtain ⟨u, hbu, r, hq_eq⟩ : ∃ (u : V) (hbu : G.Adj b u) (r : G.Walk u a),
      p.reverse = .cons hbu r := by
    cases hq : p.reverse with
    | nil => exact absurd rfl hab.symm
    | cons hbu r => exact ⟨_, hbu, r, rfl⟩
  have hb_not_r : b ∉ r.support :=
    (List.nodup_cons.mp (hq_eq ▸ hp_path.reverse : (Walk.cons hbu r).IsPath).support_nodup).1
  have ha_in_r : a ∈ r.support := Walk.end_mem_support r
  have hr_disj_C : ∀ x ∈ r.support, x ∉ Subtype.val '' C.supp := by
    intro x hx ⟨y, hy, hyx⟩
    have hxp : x ∈ p.support := by
      rw [← List.mem_reverse, ← Walk.support_reverse, hq_eq, Walk.support_cons]
      exact List.mem_cons_of_mem _ hx
    by_cases hxa : x = a
    · exact y.property (by simp [hyx.trans hxa])
    · obtain ⟨y₁, hy₁, hy₁x⟩ := hp_supp x hxp hxa fun h => hb_not_r (h ▸ hx)
      obtain rfl : y₁ = y := Subtype.ext (hy₁x.trans hyx.symm)
      rw [ConnectedComponent.mem_supp_iff] at hy₁ hy
      exact hC₁_ne (hy₁.symm.trans hy)
  -- Contract `r` onto `a` in an optimal decomposition of `G`.
  obtain ⟨m, TD, hTD_w⟩ := exists_width_eq_treewidth (G := G)
  let VC := ↑((({a, b} : Finset V) : Set V) ∪ Subtype.val '' C.supp)
  let φ : V → V := fun x => if x ∈ r.support then a else x
  have hφ_fix : ∀ x : VC, φ x.val = x.val := by
    rintro ⟨x, hx⟩
    dsimp only [φ]
    split_ifs with hxr
    · rcases hx with hxS | hxC
      · rcases (by simpa using hxS : x = a ∨ x = b) with rfl | rfl
        · rfl
        · exact absurd hxr hb_not_r
      · exact absurd hxC (hr_disj_C x hxr)
    · rfl
  have hφa : ∀ y, φ y = a ↔ y ∈ r.support := fun y => by
    by_cases hy : y ∈ r.support
    · simp [φ, hy]
    · simpa [φ, hy] using fun h : y = a => hy (h ▸ ha_in_r)
  have hφne : ∀ {x : VC}, x.val ≠ a → ∀ y, φ y = x.val ↔ y = x.val := fun {x} hxa y =>
    ⟨fun h => by
      simp only [φ] at h
      split_ifs at h
      exacts [absurd h.symm hxa, h], fun h => h ▸ hφ_fix x⟩
  let bagC : Fin m → Finset VC := fun t => ((TD.bag t).image φ).subtype (· ∈ _)
  have hmemφ : ∀ {x : VC} {t y}, y ∈ TD.bag t → φ y = x.val → x ∈ bagC t :=
    fun hy hφ => Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, hy, hφ⟩)
  let TDC : (inducedPlusClique G (({a, b} : Finset V) : Set V)
      (Subtype.val '' C.supp)).TreeDecomposition (Fin m) :=
    { tree := TD.tree
      isTree := TD.isTree
      bag := bagC
      exists_mem_bag := fun x =>
        let ⟨t, ht⟩ := TD.exists_mem_bag x.val
        ⟨t, hmemφ ht (hφ_fix x)⟩
      exists_adj_mem_bag := fun x y hxy => by
        rcases hxy with hxyG | ⟨hxS, hyS, _⟩
        · obtain ⟨t, htx, hty⟩ := TD.exists_adj_mem_bag hxyG
          exact ⟨t, hmemφ htx (hφ_fix x), hmemφ hty (hφ_fix y)⟩
        · -- The edge `b u` of `G` covers the clique edge `a b`, as `φ u = a`.
          obtain ⟨t, htb, htu⟩ := TD.exists_adj_mem_bag hbu
          have hS_mem : ∀ z : VC, z.val ∈ (({a, b} : Finset V) : Set V) → z ∈ bagC t := by
            intro z hz
            rcases (by simpa using hz : z.val = a ∨ z.val = b) with hz | hz
            · exact hmemφ htu (by simp [φ, Walk.start_mem_support, hz])
            · exact hmemφ htb (by simp [φ, hb_not_r, hz])
          exact ⟨t, hS_mem x hxS, hS_mem y hyS⟩
      preconnected_bag := fun x => by
        by_cases hxa : x.val = a
        · rw [show {t | x ∈ bagC t} = {t | ∃ y ∈ r.support, y ∈ TD.bag t} by
            ext t
            simp [bagC, hxa, hφa, and_comm]]
          exact tree_induce_union_walk_preconnected TD r
        · rw [show {t | x ∈ bagC t} = {t | x.val ∈ TD.bag t} by
            ext t
            simp [bagC, hφne hxa]]
          exact TD.preconnected_bag x.val }
  refine ((inducedPlusClique G _ _).treewidth_le_width TDC).trans (hTD_w ▸ TDC.width_le_iff.2
    fun t => ?_)
  exact (Finset.card_subtype _ _).trans_le ((Finset.card_filter_le _ _).trans
    (Finset.card_image_le.trans (TD.card_bag_le t)))

end SafeSeparators

end Cslib.SimpleGraph.TreeDecomposition
