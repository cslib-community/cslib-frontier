/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.HubGraph
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.MinMax -- `compress` is compiled with `List.argmin`.
import Mathlib.Algebra.BigOperators.Fin

/-!
# Compressing graphs by hubs

This file computes a graph with the same shortest distances between the given vertices and at most
as many arcs, by adding hubs. A search proposes hubs. One of them is accepted if it is not shorter
than any distance and if it replaces more arcs than it has. This is repeated until no proposed hub
is accepted. The search need not be correct: whatever it proposes, the distances are kept.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.Hub`: the weights into and out of a hub.
* `Cslib.Algorithms.ShortestPaths.compress`: the repeated addition of the best accepted hub.
* `Cslib.Algorithms.ShortestPaths.modularHubs`: a search for hubs. It proposes sets of sources and
  sinks on which the distances from any two sources differ by a constant.

## Main results

* `isDistanceRealization_graph_compress`: the result has the given shortest distances.
* `ncard_graph_compress_le`: it has at most as many arcs as the graph at the start.
* `ncard_graph_compress_lt`: it has fewer if the search proposes a hub that is accepted.
* `not_isUseful_of_mem_search`: at the end, the search proposes no hub that is accepted.
* `into_add_out_eq_of_mem_modularHubs`: every way through a hub of `modularHubs` is as long as the
  distance between its ends.

The result need not have the fewest arcs, even among graphs with hubs.
-/

public section

namespace Cslib.Algorithms.ShortestPaths

variable {V G : Type*}

/-- The weights of the arcs into and out of a hub, where `⊤` means that there is no arc. -/
structure Hub (V G : Type*) where
  /-- The weight of the arc from a vertex to the hub. -/
  into : V → WithTop G
  /-- The weight of the arc from the hub to a vertex. -/
  out : V → WithTop G

/-- Remaining arcs and added hubs. -/
structure Compression (V G : Type*) where
  /-- The remaining arcs between the given vertices. -/
  arcs : V → V → WithTop G
  /-- The added hubs. -/
  hubs : List (Hub V G)

/-- The graph with the remaining arcs and the added hubs. -/
@[expose] def Compression.graph (r : Compression V G) :
    V ⊕ Fin r.hubs.length → V ⊕ Fin r.hubs.length → WithTop G :=
  hubGraph r.arcs (fun i k => r.hubs[k].into i) fun k j => r.hubs[k].out j

section Count

variable [Fintype V] [DecidableEq G]

/-- The number of arcs. -/
@[expose] def arcCount (A : V → V → WithTop G) : ℕ :=
  (Finset.univ.filter fun e : V × V => A e.1 e.2 ≠ ⊤).card

/-- The number of arcs into and out of a hub. -/
@[expose] def Hub.size (h : Hub V G) : ℕ :=
  (Finset.univ.filter fun i => h.into i ≠ ⊤).card + (Finset.univ.filter fun j => h.out j ≠ ⊤).card

private theorem ncard_eq_arcCount (A : V → V → WithTop G) :
    {e : V × V | A e.1 e.2 ≠ ⊤}.ncard = arcCount A := by
  rw [Set.ncard_eq_toFinset_card', arcCount]
  congr 1
  ext
  simp

private theorem ncard_graph (r : Compression V G) :
    {e : _ × _ | r.graph e.1 e.2 ≠ ⊤}.ncard = arcCount r.arcs + (r.hubs.map Hub.size).sum := by
  have h₁ : {e : V × Fin r.hubs.length | r.hubs[e.2].into e.1 ≠ ⊤}.ncard =
      ∑ k : Fin r.hubs.length, (Finset.univ.filter fun i => r.hubs[k].into i ≠ ⊤).card := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    simp only [Finset.card_filter, Fintype.sum_prod_type_right]
  have h₂ : {e : Fin r.hubs.length × V | r.hubs[e.1].out e.2 ≠ ⊤}.ncard =
      ∑ k : Fin r.hubs.length, (Finset.univ.filter fun j => r.hubs[k].out j ≠ ⊤).card := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  rw [Compression.graph, ncard_hubGraph, h₁, h₂, ncard_eq_arcCount, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  exact Fin.sum_univ_fun_getElem r.hubs Hub.size

end Count

section Monoid

variable [AddCommMonoid G] [LinearOrder G]

/-- Remove all arcs for which the way through the hub is no longer. -/
@[expose] def Hub.remove (h : Hub V G) (A : V → V → WithTop G) (i j : V) : WithTop G :=
  if h.into i + h.out j ≤ A i j then ⊤ else A i j

section Compress

variable [Fintype V]

/-- No way through the hub is shorter than the distance between its ends, and the hub replaces more
arcs than it has. -/
@[expose] def Hub.IsUseful (d A : V → V → WithTop G) (h : Hub V G) : Prop :=
  (∀ i j, d i j ≤ h.into i + h.out j) ∧ arcCount (h.remove A) + h.size < arcCount A

instance (d A : V → V → WithTop G) : DecidablePred (Hub.IsUseful d A) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

private theorem isUseful_of_mem_argmin {d A : V → V → WithTop G} {l : List (Hub V G)} {h : Hub V G}
    (hh : h ∈ (l.filter fun h => h.IsUseful d A).argmin
      fun h => arcCount (h.remove A) + h.size) : h.IsUseful d A := by
  simpa using (List.mem_filter.mp (List.argmin_mem hh)).2

/-- **Compression by hubs**: add the useful hub that leaves the fewest arcs among those that
`search` proposes for the remaining arcs, until none of them is useful. The distances `d` stay the
same. -/
def compress (d : V → V → WithTop G) (search : (V → V → WithTop G) → List (Hub V G))
    (A : V → V → WithTop G) : Compression V G :=
  match _hh : ((search A).filter fun h => h.IsUseful d A).argmin
      fun h => arcCount (h.remove A) + h.size with
  | none => ⟨A, []⟩
  | some h =>
    let r := compress d search (h.remove A)
    ⟨r.arcs, h :: r.hubs⟩
termination_by arcCount A
decreasing_by exact (Nat.le_add_right _ _).trans_lt (isUseful_of_mem_argmin _hh).2

variable {d A D : V → V → WithTop G} {search : (V → V → WithTop G) → List (Hub V G)}

/-- At the end, no hub that the search proposes is useful. -/
theorem not_isUseful_of_mem_search {h : Hub V G} (hh : h ∈ search (compress d search A).arcs) :
    ¬ h.IsUseful d (compress d search A).arcs := by
  induction A using compress.induct d search with
  | case1 A hA =>
    rw [compress, hA] at hh ⊢
    intro hu
    rw [List.argmin_eq_none, List.filter_eq_nil_iff] at hA
    exact hA h hh (by simpa using hu)
  | case2 A k hk ih =>
    rw [compress, hk] at hh ⊢
    exact ih hh

/-- Hubs are not shorter than the distances, and every arc remains or is replaced by a hub. -/
private theorem compress_spec (hA : ∀ i j, d i j ≤ A i j) :
    (∀ i j, d i j ≤ (compress d search A).arcs i j) ∧
      (∀ h ∈ (compress d search A).hubs, ∀ i j, d i j ≤ h.into i + h.out j) ∧
      ∀ i j, (compress d search A).arcs i j ≤ A i j ∨
        ∃ h ∈ (compress d search A).hubs, h.into i + h.out j ≤ A i j := by
  induction A using compress.induct d search with
  | case1 A hn => rw [compress, hn]; exact ⟨hA, by simp, fun _ _ => .inl le_rfl⟩
  | case2 A k hk ih =>
    rw [compress, hk]
    obtain ⟨h₁, h₂, h₃⟩ := ih fun i j => by
      unfold Hub.remove
      split_ifs
      · exact le_top
      · exact hA i j
    refine ⟨h₁, List.forall_mem_cons.mpr ⟨(isUseful_of_mem_argmin hk).1, h₂⟩, fun i j => ?_⟩
    by_cases hij : k.into i + k.out j ≤ A i j
    · exact .inr ⟨k, List.mem_cons_self, hij⟩
    · have := h₃ i j
      rw [Hub.remove, ite_eq_right hij] at this
      exact this.imp_right fun ⟨h, hh, hle⟩ => ⟨h, List.mem_cons_of_mem _ hh, hle⟩

/-- Every hub reduces the number of arcs. -/
private theorem arcCount_compress_add_le (d A : V → V → WithTop G)
    (search : (V → V → WithTop G) → List (Hub V G)) :
    arcCount (compress d search A).arcs + ((compress d search A).hubs.map Hub.size).sum +
      (compress d search A).hubs.length ≤ arcCount A := by
  induction A using compress.induct d search with
  | case1 A hn => rw [compress, hn]; simp
  | case2 A k hk ih =>
    rw [compress, hk]
    have := (isUseful_of_mem_argmin hk).2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- **Compression does not add arcs.** -/
theorem ncard_graph_compress_le (d D : V → V → WithTop G)
    (search : (V → V → WithTop G) → List (Hub V G)) :
    {e : _ × _ | (compress d search D).graph e.1 e.2 ≠ ⊤}.ncard ≤
      {e : V × V | D e.1 e.2 ≠ ⊤}.ncard := by
  rw [ncard_graph, ncard_eq_arcCount]
  exact (Nat.le_add_right _ _).trans (arcCount_compress_add_le d D search)

/-- **Compression saves arcs if the search finds a useful hub.** -/
theorem ncard_graph_compress_lt {h : Hub V G} (hh : h ∈ search D) (hu : h.IsUseful d D) :
    {e : _ × _ | (compress d search D).graph e.1 e.2 ≠ ⊤}.ncard <
      {e : V × V | D e.1 e.2 ≠ ⊤}.ncard := by
  rw [ncard_graph, ncard_eq_arcCount]
  have hle := arcCount_compress_add_le d D search
  suffices (compress d search D).hubs ≠ [] by
    have := List.length_pos_iff.mpr this
    omega
  intro hnil
  rw [compress] at hnil
  split at hnil
  · next hn =>
    rw [List.argmin_eq_none, List.filter_eq_nil_iff] at hn
    exact hn h hh (by simpa using hu)
  · simp at hnil

/-- **Compression keeps the distances**, whatever hubs the search proposes. -/
theorem isDistanceRealization_graph_compress [IsOrderedAddMonoid G]
    (hd : IsShortestDistanceMatrix D d) (search : (V → V → WithTop G) → List (Hub V G)) :
    IsDistanceRealization (compress d search D).graph Sum.inl d := by
  obtain ⟨h₁, h₂, h₃⟩ := compress_spec (search := search) hd.le
  refine hd.isDistanceRealization_hubGraph (fun i k j => h₂ _ (List.getElem_mem _) i j) h₁
    fun i j => (h₃ i j).imp_right fun ⟨h, hh, hle⟩ => ?_
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hh
  exact ⟨⟨k, hk⟩, hle⟩

end Compress

end Monoid

section Group

variable [AddCommGroup G] [DecidableEq G] [DecidableEq V]

/-- For vertices `i₀`, `i₁` and `j₀`, the sinks are the vertices in `vs` at which the distances from
`i₀` and `i₁` differ as at `j₀`. The sources are the vertices whose distances to all sinks differ
from those of `i₀` by a constant. The way through the hub from a source to a sink is as long as the
distance between them. -/
@[expose] def modularHubs (vs : List V) (d : V → V → WithTop G) : List (Hub V G) :=
  vs.flatMap fun i₀ => vs.flatMap fun i₁ => vs.filterMap fun j₀ =>
    let sinks := vs.filter fun j =>
      d i₀ j ≠ ⊤ ∧ d i₁ j ≠ ⊤ ∧ d i₁ j + d i₀ j₀ = d i₀ j + d i₁ j₀
    if j₀ ∈ sinks then some
      { into i := if ∀ j ∈ sinks, d i j ≠ ⊤ ∧ d i j + d i₀ j₀ = d i₀ j + d i j₀ then d i j₀ else ⊤
        out j := if j ∈ sinks then ((d i₀ j).untopD 0 - (d i₀ j₀).untopD 0 : G) else ⊤ }
    else none

/-- Every way through a hub of `modularHubs` is as long as the distance between its ends. -/
theorem into_add_out_eq_of_mem_modularHubs {vs : List V} {d : V → V → WithTop G} {h : Hub V G}
    (hh : h ∈ modularHubs vs d) {i j : V} (hij : h.into i + h.out j ≠ ⊤) :
    h.into i + h.out j = d i j := by
  simp only [modularHubs, List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq] at hh
  obtain ⟨i₀, -, i₁, -, j₀, -, hj₀, rfl⟩ := hh
  obtain ⟨hi, hj⟩ := WithTop.add_ne_top.mp hij
  dsimp only at hi hj ⊢
  have hi := (ite_ne_right_iff.mp hi).1
  have hj := (ite_ne_right_iff.mp hj).1
  rw [ite_eq_left hi, ite_eq_left hj]
  obtain ⟨hd, heq⟩ := hi j hj
  have ha := (of_decide_eq_true (List.mem_filter.mp hj₀).2).1
  have hb := (of_decide_eq_true (List.mem_filter.mp hj).2).1
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp ha
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hb
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp (hi j₀ hj₀).1
  obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hd
  rw [← ha, ← hb, ← hc, ← hw] at heq
  rw [← ha, ← hb, ← hc, ← hw]
  norm_cast at heq ⊢
  simp only [WithTop.untopD_coe]
  rw [← add_sub_assoc, sub_eq_iff_eq_add, add_comm c, heq]

/-- No way through a hub of `modularHubs` is shorter than the distance between its ends. -/
theorem le_into_add_out_of_mem_modularHubs [Preorder G] {vs : List V} {d : V → V → WithTop G}
    {h : Hub V G} (hh : h ∈ modularHubs vs d) (i j : V) : d i j ≤ h.into i + h.out j := by
  by_cases hij : h.into i + h.out j = ⊤
  · exact hij ▸ le_top
  · exact (into_add_out_eq_of_mem_modularHubs hh hij).ge

end Group

end Cslib.Algorithms.ShortestPaths
