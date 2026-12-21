/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.MatchingTree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matching Switching Lemma via Razborov's encoding

This module proves Razborov's canonical-decision-tree **switching lemma** for disjunctions of small
partial matchings on any finite linearly ordered simple graph `G : SimpleGraph V`, together with its
specialization to the pigeonhole graph `K_{n+1,n}` (`bipartiteGraph (n + 1) n`) of
Pitassi–Beame–Impagliazzo / Krajíček–Pudlák–Woods / Fu–Urquhart:

1. **Canonical matching decision tree (`canonTree`)**: given a list `F` of partial matchings in `G`
   and a base partial matching `ρ`, repeatedly finds the first matching `π ∈ F` consistent with
   `ρ`, queries both endpoints of every unmatched edge of `π` via `queryVertexIfFree`, and recurses
   until either `ρ` extends some `π ∈ F` (`leaf true`) or `ρ` is inconsistent with every `π ∈ F`
   (`leaf false`).
2. **Leaf soundness (`canonTree_leaf_true_iff`, `canonTree_leaf_false_iff`)**: a leaf of
   `canonTree F ρ` is labeled `true` iff it extends some `π ∈ F`, and `false` iff it is
   inconsistent with every `π ∈ F`.
3. **Generic Razborov encoding & decoding (`card_bad_canonTree_ofSize_mul_pow_le`)**: assuming every
   `ρ ∈ ρ₀.extensionsOfSize k` has at most `M` free edges and every oriented free edge `e = (u, v)`
   (`u < v`) satisfies `|ρ.freeNeighbors u| ≤ d₁` and `|ρ.freeNeighbors v| ≤ d₂`, ranking branch
   answers inside the sorted `freeNeighbors` list yields an injective encoding into
   `ρ₀.extensionsOfSize (k + s) × (Fin s → AuxStep r d₁ d₂)`. Combined with
   `PartialMatching.card_extensionsOfSize_add_mul_pow_le`, this proves
   `#{ρ ∈ extensionsOfSize ρ₀ k | 2 * s ≤ (canonTree F ρ).height} * (k - ρ₀.size + 1) ^ s ≤`
   `#(extensionsOfSize ρ₀ k) * (2 * r * d₁ * d₂ * M) ^ s`,
   along with the generic `2 ^ (-s)` fraction bound (`two_pow_mul_card_bad_ofSize_le`) and
   union-bound existence theorem (`exists_extensionOfSize_canonTree_height_lt`).
4. **Pigeonhole specialization (`card_bad_canonTree_mul_pow_le`, `two_pow_mul_card_bad_le`,
   `exists_extension_canonTree_height_lt`)**: instantiating on `bipartiteGraph (n + 1) n` with
   `d₁ = ℓ`, `d₂ = ℓ + 1`, and `M = ℓ * (ℓ + 1)` recovers the exact factor
   `2 * r * (ℓ * (ℓ + 1)) ^ 2` and collapses any family of `< 2 ^ s` width-`≤ r` matching DNFs when
   `ℓ ≤ ρ₀.freeRight.card` and `32 * r * ℓ ^ 4 ≤ ρ₀.freeRight.card`.

## Main definitions

* `Cslib.Logic.PL.PHP.canonTree`: canonical vertex-querying decision tree for a list of partial
  matchings in `G`.

## Main results

* `Cslib.Logic.PL.PHP.canonTree_leaf_true_iff`, `Cslib.Logic.PL.PHP.canonTree_leaf_false_iff`:
  exact semantic characterization of `canonTree` leaves.
* `Cslib.Logic.PL.PHP.card_bad_canonTree_ofSize_mul_pow_le`,
  `Cslib.Logic.PL.PHP.two_pow_mul_card_bad_ofSize_le`,
  `Cslib.Logic.PL.PHP.exists_extensionOfSize_canonTree_height_lt`: generic Razborov switching
  counting bound, `2 ^ (-s)` fraction bound, and union-bound collapse on any finite linearly
  ordered `SimpleGraph V`.
* `Cslib.Logic.PL.PHP.card_bad_canonTree_mul_pow_le`,
  `Cslib.Logic.PL.PHP.two_pow_mul_card_bad_le`,
  `Cslib.Logic.PL.PHP.exists_extension_canonTree_height_lt`: pigeonhole switching lemma
  specializations on `bipartiteGraph (n + 1) n`.

## References

* [T. Pitassi, P. Beame, R. Impagliazzo, *Exponential lower bounds for the pigeonhole
  principle*][PitassiBeameImpagliazzo1993]
* [J. Krajíček, P. Pudlák, A. Woods, *An exponential lower bound to the size of bounded depth Frege
  proofs of the pigeonhole principle*][KrajicekPudlakWoods1995]
* [X. Fu, A. Urquhart, *Simplified lower bounds for propositional proofs*][FuUrquhart1996]
-/

public section

namespace Cslib.Logic.PL.PHP

open Finset

section Generic

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}

/-! ### Edge lists, batch erasure, and batch insertion -/

/-- Canonical duplicate-free list of oriented matched edges `(u, v)` (`u < v`) of `π`. -/
private def edgesOf (π : PartialMatching G) : List (V × V) :=
  ((Finset.univ : Finset V).sort (· ≤ ·)).filterMap fun u =>
    match π.toFun u with
    | some v => if u < v then some (u, v) else none
    | none => none

private theorem mem_edgesOf_iff {π : PartialMatching G} {e : V × V} :
    e ∈ edgesOf π ↔ e ∈ π.edges := by
  rcases e with ⟨u, v⟩
  simp only [edgesOf, List.mem_filterMap, Finset.mem_sort, mem_univ, true_and,
    PartialMatching.mem_edges_iff]
  grind

private theorem nodup_edgesOf (π : PartialMatching G) : (edgesOf π).Nodup := by
  refine List.Nodup.filterMap (fun u₁ u₂ e h₁ h₂ => ?_) (Finset.sort_nodup _ _)
  grind

private theorem length_edgesOf (π : PartialMatching G) : (edgesOf π).length = π.size := by
  rw [← List.toFinset_card_of_nodup (nodup_edgesOf π), PartialMatching.size]
  congr 1
  ext e
  simp only [List.mem_toFinset, mem_edgesOf_iff]

/-- Oriented edges of `π` whose first endpoint is unmatched in `ρ`. -/
private def unmatchedEdges (ρ π : PartialMatching G) : List (V × V) :=
  (edgesOf π).filter fun e => (ρ.toFun e.1).isNone

private theorem mem_unmatchedEdges_iff {ρ π : PartialMatching G} {e : V × V} :
    e ∈ unmatchedEdges ρ π ↔ e ∈ π.edges ∧ ρ.toFun e.1 = none := by
  simp only [unmatchedEdges, List.mem_filter, mem_edgesOf_iff, Option.isNone_iff_eq_none]

private theorem unmatchedEdges_eq_nil_iff {ρ π : PartialMatching G} (hcons : ρ.Consistent π) :
    unmatchedEdges ρ π = [] ↔ ρ.Extends π := by
  constructor
  · intro hnil u v hπ
    have hnot : ∀ a b, a < b → π.toFun a = some b → ρ.toFun a = some b := by
      intro a b hab ha
      cases hρ : ρ.toFun a with
      | none =>
        have hmem : (a, b) ∈ unmatchedEdges ρ π :=
          mem_unmatchedEdges_iff.mpr ⟨PartialMatching.mem_edges_iff.mpr ⟨hab, ha⟩, hρ⟩
        rw [hnil] at hmem
        cases hmem
      | some w => exact congrArg some (hcons a w b hρ ha)
    rcases lt_or_gt_of_ne (π.adj hπ).ne with hlt | hgt
    · exact hnot u v hlt hπ
    · exact ρ.symm (hnot v u hgt (π.symm hπ))
  · intro hext
    rw [List.eq_nil_iff_forall_not_mem]
    intro e hmem
    obtain ⟨he, hρ⟩ := mem_unmatchedEdges_iff.mp hmem
    have h := hext e.1 e.2 (PartialMatching.mem_edges_iff.mp he).2
    rw [hρ] at h
    cases h

/-- Erase the edges incident to every vertex in `ws`. -/
private def eraseVertices (ρ : PartialMatching G) : List V → PartialMatching G
  | [] => ρ
  | w :: ws => (eraseVertices ρ ws).eraseEdge w

omit [Fintype V] in
private theorem eraseVertices_toFun_of_mem {ρ : PartialMatching G} {ws : List V} {k : V}
    (hk : k ∈ ws) : (eraseVertices ρ ws).toFun k = none := by
  induction ws with
  | nil => cases hk
  | cons w ws ih =>
    rcases List.mem_cons.mp hk with rfl | htl
    · exact PartialMatching.eraseEdge_toFun_self _ _
    · exact PartialMatching.eraseEdge_toFun_eq_none _ w (ih htl)

omit [Fintype V] in
private theorem eraseVertices_toFun_of_none {ρ : PartialMatching G} (ws : List V) {k : V}
    (hk : ρ.toFun k = none) : (eraseVertices ρ ws).toFun k = none := by
  induction ws with
  | nil => exact hk
  | cons w _ ih => exact PartialMatching.eraseEdge_toFun_eq_none _ w ih

omit [Fintype V] in
private theorem eraseVertices_extends {σ ρ : PartialMatching G} (h : σ.Extends ρ) {ws : List V}
    (hws : ∀ w ∈ ws, ρ.toFun w = none) : (eraseVertices σ ws).Extends ρ := by
  induction ws with
  | nil => exact h
  | cons w ws ih =>
    exact (ih fun x hx => hws x (List.mem_cons_of_mem _ hx)).eraseEdge_of_none
      (hws w List.mem_cons_self)

omit [Fintype V] in
private theorem eraseVertices_eq_base {σ ρ : PartialMatching G} (hExt : σ.Extends ρ) {ws : List V}
    (hfree : ∀ w ∈ ws, ρ.toFun w = none) (hdiff : ∀ k, σ.toFun k ≠ ρ.toFun k → k ∈ ws) :
    eraseVertices σ ws = ρ := by
  refine PartialMatching.ext (funext fun k => ?_)
  by_cases hk : k ∈ ws
  · rw [eraseVertices_toFun_of_mem hk, hfree k hk]
  · have hEq : σ.toFun k = ρ.toFun k := by_contra fun hne => hk (hdiff k hne)
    cases hρk : ρ.toFun k with
    | none => exact eraseVertices_toFun_of_none ws (hEq.trans hρk)
    | some v => exact eraseVertices_extends hExt hfree k v hρk

variable [DecidableRel G.Adj]

/-- Batch-insert a list of candidate edges into `ρ`, skipping any pair that is not a free edge. -/
private def insertAllEdges (ρ : PartialMatching G) : List (V × V) → PartialMatching G
  | [] => ρ
  | e :: es =>
    let ρ' := insertAllEdges ρ es
    if hadj : G.Adj e.1 e.2 then
      if h1 : ρ'.toFun e.1 = none then
        if h2 : ρ'.toFun e.2 = none then ρ'.insertEdge e.1 e.2 hadj h1 h2 else ρ'
      else ρ'
    else ρ'

/-- Pairwise vertex-disjoint list of oriented free edges of `ρ`. -/
private structure FreshEdges (ρ : PartialMatching G) (es : List (V × V)) : Prop where
  memFree : ∀ e ∈ es, e ∈ ρ.freeEdges
  disjoint : es.Pairwise fun e₁ e₂ =>
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

private theorem FreshEdges.of_sublist {ρ : PartialMatching G} {es₁ es₂ : List (V × V)}
    (h : FreshEdges ρ es₂) (hsub : es₁.Sublist es₂) : FreshEdges ρ es₁ where
  memFree := fun e he => h.memFree e (hsub.subset he)
  disjoint := h.disjoint.sublist hsub

private theorem FreshEdges.of_extends {ρ σ : PartialMatching G} {es : List (V × V)}
    (h : FreshEdges σ es) (hExt : σ.Extends ρ) : FreshEdges ρ es where
  memFree := fun e he => hExt.freeEdges_subset (h.memFree e he)
  disjoint := h.disjoint

private theorem FreshEdges.ne_of_eq_some {ρ : PartialMatching G} {es : List (V × V)}
    (hf : FreshEdges ρ es) {w a : V} (hw : ρ.toFun w = some a) :
    ∀ e ∈ es, w ≠ e.1 ∧ w ≠ e.2 := fun e he => by
  obtain ⟨-, -, h1, h2⟩ := PartialMatching.mem_freeEdges_iff.mp (hf.memFree e he)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h, hw] at h1
    cases h1
  · rw [← h, hw] at h2
    cases h2

private theorem FreshEdges.of_unmatchedEdges {ρ π : PartialMatching G} (hcons : ρ.Consistent π) :
    FreshEdges ρ (unmatchedEdges ρ π) where
  memFree := fun e he => by
    obtain ⟨heπ, hρ1⟩ := mem_unmatchedEdges_iff.mp he
    obtain ⟨hlt, hπ⟩ := PartialMatching.mem_edges_iff.mp heπ
    exact PartialMatching.mem_freeEdges_iff.mpr
      ⟨hlt, π.adj hπ, hρ1, hcons.toFun_partner_none hπ hρ1⟩
  disjoint := ((nodup_edgesOf π).filter _).pairwise_of_forall_ne fun _ h₁ _ h₂ hne =>
    PartialMatching.endpoints_disjoint_of_mem_edges
      (mem_unmatchedEdges_iff.mp h₁).1 (mem_unmatchedEdges_iff.mp h₂).1 hne

omit [Fintype V] in
private theorem insertAllEdges_toFun_none {ρ : PartialMatching G} {es : List (V × V)} {w : V}
    (hwρ : ρ.toFun w = none) (hdisj : ∀ e ∈ es, w ≠ e.1 ∧ w ≠ e.2) :
    (insertAllEdges ρ es).toFun w = none := by
  induction es with
  | nil => exact hwρ
  | cons e es ih =>
    have hih := ih fun e' he' => hdisj e' (List.mem_cons_of_mem _ he')
    obtain ⟨hw1, hw2⟩ := hdisj e List.mem_cons_self
    unfold insertAllEdges
    dsimp only
    split_ifs with hadj h1 h2
    · rw [PartialMatching.insertEdge_toFun_ne _ hadj h1 h2 hw1 hw2]
      exact hih
    all_goals exact hih

private theorem insertAllEdges_cons_of_fresh {ρ : PartialMatching G} {e : V × V}
    {es : List (V × V)} (hf : FreshEdges ρ (e :: es)) :
    ∃ (hadj : G.Adj e.1 e.2) (h1 : (insertAllEdges ρ es).toFun e.1 = none)
      (h2 : (insertAllEdges ρ es).toFun e.2 = none),
      insertAllEdges ρ (e :: es) = (insertAllEdges ρ es).insertEdge e.1 e.2 hadj h1 h2 := by
  obtain ⟨-, hadj, he1, he2⟩ :=
    PartialMatching.mem_freeEdges_iff.mp (hf.memFree e List.mem_cons_self)
  have hpair := (List.pairwise_cons.mp hf.disjoint).1
  have h1 : (insertAllEdges ρ es).toFun e.1 = none :=
    insertAllEdges_toFun_none he1 fun e' he' => by
      obtain ⟨h11, h12, -, -⟩ := hpair e' he'
      exact ⟨h11, h12⟩
  have h2 : (insertAllEdges ρ es).toFun e.2 = none :=
    insertAllEdges_toFun_none he2 fun e' he' => by
      obtain ⟨-, -, h21, h22⟩ := hpair e' he'
      exact ⟨h21, h22⟩
  refine ⟨hadj, h1, h2, ?_⟩
  simp only [insertAllEdges, hadj, h1, h2, ↓reduceDIte]

private theorem insertAllEdges_toFun_eq_some_iff {ρ : PartialMatching G} {es : List (V × V)}
    (hf : FreshEdges ρ es) {u v : V} :
    (insertAllEdges ρ es).toFun u = some v ↔
      ρ.toFun u = some v ∨ (u, v) ∈ es ∨ (v, u) ∈ es := by
  induction es generalizing u v with
  | nil => simp [insertAllEdges]
  | cons e es ih =>
    rcases e with ⟨a, b⟩
    have hf' := hf.of_sublist (List.sublist_cons_self (a, b) es)
    obtain ⟨-, -, haρ, hbρ⟩ :=
      PartialMatching.mem_freeEdges_iff.mp (hf.memFree (a, b) List.mem_cons_self)
    have hpair := (List.pairwise_cons.mp hf.disjoint).1
    obtain ⟨hadj, h1, h2, hcons⟩ := insertAllEdges_cons_of_fresh hf
    dsimp only at haρ hbρ hpair hadj h1 h2 hcons
    rw [hcons]
    by_cases hua : u = a
    · subst hua
      simp only [PartialMatching.insertEdge_toFun_left, Option.some.injEq, haρ, List.mem_cons]
      grind
    · by_cases hub : u = b
      · subst hub
        simp only [PartialMatching.insertEdge_toFun_right, Option.some.injEq, hbρ, List.mem_cons]
        grind
      · rw [PartialMatching.insertEdge_toFun_ne _ hadj h1 h2 hua hub, ih hf']
        simp [hua, hub]

private theorem insertAllEdges_extends {ρ : PartialMatching G} {es : List (V × V)}
    (hf : FreshEdges ρ es) : (insertAllEdges ρ es).Extends ρ :=
  fun _ _ h => (insertAllEdges_toFun_eq_some_iff hf).mpr (Or.inl h)

private theorem size_insertAllEdges {ρ : PartialMatching G} {es : List (V × V)}
    (hf : FreshEdges ρ es) : (insertAllEdges ρ es).size = ρ.size + es.length := by
  induction es with
  | nil => simp [insertAllEdges]
  | cons e es ih =>
    obtain ⟨hadj, h1, h2, hcons⟩ := insertAllEdges_cons_of_fresh hf
    rw [hcons, PartialMatching.size_insertEdge _ hadj h1 h2,
      ih (hf.of_sublist (List.sublist_cons_self e es)), List.length_cons, Nat.add_assoc]

private theorem insertAllEdges_insertEdge_comm {ρ : PartialMatching G} {u v : V}
    (hadj : G.Adj u v) (hu : ρ.toFun u = none) (hv : ρ.toFun v = none) {future : List (V × V)}
    (hfut : FreshEdges (ρ.insertEdge u v hadj hu hv) future) :
    ∃ (huτ : (insertAllEdges ρ future).toFun u = none)
      (hvτ : (insertAllEdges ρ future).toFun v = none),
      insertAllEdges (ρ.insertEdge u v hadj hu hv) future =
        (insertAllEdges ρ future).insertEdge u v hadj huτ hvτ := by
  have huτ := insertAllEdges_toFun_none hu
    (hfut.ne_of_eq_some (PartialMatching.insertEdge_toFun_left ρ hadj hu hv))
  have hvτ := insertAllEdges_toFun_none hv
    (hfut.ne_of_eq_some (PartialMatching.insertEdge_toFun_right ρ hadj hu hv))
  have hfutρ := hfut.of_extends (PartialMatching.extends_insertEdge hadj hu hv)
  refine ⟨huτ, hvτ, PartialMatching.ext (funext fun x => ?_)⟩
  by_cases hxu : x = u
  · subst hxu
    rw [PartialMatching.insertEdge_toFun_left]
    exact (insertAllEdges_toFun_eq_some_iff hfut).mpr
      (Or.inl (PartialMatching.insertEdge_toFun_left ρ hadj hu hv))
  · by_cases hxv : x = v
    · subst hxv
      rw [PartialMatching.insertEdge_toFun_right]
      exact (insertAllEdges_toFun_eq_some_iff hfut).mpr
        (Or.inl (PartialMatching.insertEdge_toFun_right ρ hadj hu hv))
    · rw [PartialMatching.insertEdge_toFun_ne _ hadj huτ hvτ hxu hxv]
      refine Option.ext fun w => ?_
      simp only [insertAllEdges_toFun_eq_some_iff hfut,
        insertAllEdges_toFun_eq_some_iff hfutρ,
        PartialMatching.insertEdge_toFun_ne ρ hadj hu hv hxu hxv]

private theorem eraseVertices_insertAllEdges_append {ρ : PartialMatching G}
    {es₁ es₂ : List (V × V)} (hf : FreshEdges ρ (es₁ ++ es₂)) :
    eraseVertices (insertAllEdges ρ (es₁ ++ es₂)) (es₁.flatMap fun e => [e.1, e.2]) =
      insertAllEdges ρ es₂ := by
  have hf₂ := hf.of_sublist (List.sublist_append_right es₁ es₂)
  have hExt : (insertAllEdges ρ (es₁ ++ es₂)).Extends (insertAllEdges ρ es₂) := fun u v h => by
    rw [insertAllEdges_toFun_eq_some_iff hf]
    rcases (insertAllEdges_toFun_eq_some_iff hf₂).mp h with hρ | h1 | h2
    · exact Or.inl hρ
    · exact Or.inr (Or.inl (List.mem_append_right _ h1))
    · exact Or.inr (Or.inr (List.mem_append_right _ h2))
  have hfree : ∀ w ∈ es₁.flatMap fun e => [e.1, e.2], (insertAllEdges ρ es₂).toFun w = none := by
    intro w hw
    obtain ⟨e, he, hw'⟩ := List.mem_flatMap.mp hw
    obtain ⟨-, -, he1, he2⟩ :=
      PartialMatching.mem_freeEdges_iff.mp (hf.memFree e (List.mem_append_left _ he))
    obtain ⟨-, -, hcross⟩ := List.pairwise_append.mp hf.disjoint
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact insertAllEdges_toFun_none he1 fun e' he' => by
        obtain ⟨h11, h12, -, -⟩ := hcross e he e' he'
        exact ⟨h11, h12⟩
    · exact insertAllEdges_toFun_none he2 fun e' he' => by
        obtain ⟨-, -, h21, h22⟩ := hcross e he e' he'
        exact ⟨h21, h22⟩
  refine eraseVertices_eq_base hExt hfree fun k hne => ?_
  cases hk : (insertAllEdges ρ (es₁ ++ es₂)).toFun k with
  | none => exact absurd (hk.trans (hExt.toFun_eq_none hk).symm) hne
  | some z =>
    rcases (insertAllEdges_toFun_eq_some_iff hf).mp hk with hρ | hmem | hmem
    · exact absurd (hk.trans ((insertAllEdges_toFun_eq_some_iff hf₂).mpr (Or.inl hρ)).symm) hne
    · rcases List.mem_append.mp hmem with h1 | h2
      · exact List.mem_flatMap.mpr ⟨(k, z), h1, by simp⟩
      · exact absurd (hk.trans
          ((insertAllEdges_toFun_eq_some_iff hf₂).mpr (Or.inr (Or.inl h2))).symm) hne
    · rcases List.mem_append.mp hmem with h1 | h2
      · exact List.mem_flatMap.mpr ⟨(z, k), h1, by simp⟩
      · exact absurd (hk.trans
          ((insertAllEdges_toFun_eq_some_iff hf₂).mpr (Or.inr (Or.inr h2))).symm) hne

/-! ### Canonical matching decision tree (`canonTree`) -/

/-- The first partial matching in `F` consistent with `ρ`, if any. -/
private def firstConsistent (F : List (PartialMatching G)) (ρ : PartialMatching G) :
    Option (PartialMatching G) :=
  F.find? fun π => decide (ρ.Consistent π)

omit [DecidableRel G.Adj] in
private theorem firstConsistent_eq_none_iff {F : List (PartialMatching G)} {ρ : PartialMatching G} :
    firstConsistent F ρ = none ↔ ∀ π ∈ F, ¬ ρ.Consistent π := by
  simp [firstConsistent, List.find?_eq_none]

omit [DecidableRel G.Adj] in
private theorem firstConsistent_mem_and_consistent {F : List (PartialMatching G)}
    {ρ π : PartialMatching G} (h : firstConsistent F ρ = some π) :
    π ∈ F ∧ ρ.Consistent π := by
  unfold firstConsistent at h
  have hdec := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true hdec⟩

omit [DecidableRel G.Adj] in
private theorem firstConsistent_eq_of_extends {F : List (PartialMatching G)}
    {ρ σ π : PartialMatching G} (hfirst : firstConsistent F ρ = some π)
    (hσρ : σ.Extends ρ) (hcons : σ.Consistent π) :
    firstConsistent F σ = some π := by
  induction F with
  | nil => cases hfirst
  | cons π' rest ih =>
    simp only [firstConsistent, List.find?_cons] at hfirst ⊢
    by_cases hc : ρ.Consistent π'
    · simp only [decide_eq_true hc, Option.some.injEq] at hfirst
      subst hfirst
      simp [decide_eq_true hcons]
    · have hnotσ : ¬ σ.Consistent π' := fun hσ => hc (hσ.mono_left hσρ)
      simp only [decide_eq_false hc] at hfirst
      simp only [decide_eq_false hnotσ]
      exact ih hfirst

/-- Query vertex `v` if it is currently free in `ρ`, then continue with `cont`. -/
private def queryVertexIfFree (v : V) (cont : PartialMatching G → MatchingTree V)
    (ρ : PartialMatching G) : MatchingTree V :=
  match hv : ρ.toFun v with
  | some _ => cont ρ
  | none =>
    .queryVertex v fun v' =>
      if h : G.Adj v v' ∧ ρ.toFun v' = none then cont (ρ.insertEdge v v' h.1 hv h.2)
      else .leaf false

omit [Fintype V] in
private theorem queryVertexIfFree_matched {v u : V} {cont : PartialMatching G → MatchingTree V}
    {ρ : PartialMatching G} (h : ρ.toFun v = some u) :
    queryVertexIfFree v cont ρ = cont ρ := by
  unfold queryVertexIfFree
  split
  · rfl
  · rename_i hnone
    rw [h] at hnone
    cases hnone

omit [Fintype V] in
private theorem queryVertexIfFree_free {v : V} {cont : PartialMatching G → MatchingTree V}
    {ρ : PartialMatching G} (hv : ρ.toFun v = none) :
    queryVertexIfFree v cont ρ =
      .queryVertex v fun v' =>
        if h : G.Adj v v' ∧ ρ.toFun v' = none then cont (ρ.insertEdge v v' h.1 hv h.2)
        else .leaf false := by
  unfold queryVertexIfFree
  split
  · rename_i u hu
    rw [hv] at hu
    cases hu
  · rfl

/-- Query both endpoints of every edge in `es` sequentially, then continue with `cont`. -/
private def queryEdges : List (V × V) → (PartialMatching G → MatchingTree V) →
    PartialMatching G → MatchingTree V
  | [], cont, ρ => cont ρ
  | e :: es, cont, ρ => queryVertexIfFree e.1 (queryVertexIfFree e.2 (queryEdges es cont)) ρ

/-- Fuel-bounded canonical matching decision tree for a list of partial matchings `F`. -/
private def canonTreeAux (F : List (PartialMatching G)) :
    ℕ → PartialMatching G → MatchingTree V
  | 0, _ => .leaf false
  | fuel + 1, ρ =>
    match firstConsistent F ρ with
    | none => .leaf false
    | some π =>
      match unmatchedEdges ρ π with
      | [] => .leaf true
      | e :: es => queryEdges (e :: es) (canonTreeAux F fuel) ρ

/-- Canonical matching decision tree for a disjunction `F` of partial matchings in `G` starting from
base matching `ρ`. -/
def canonTree (F : List (PartialMatching G)) (ρ : PartialMatching G) : MatchingTree V :=
  canonTreeAux F (ρ.free.card + 1) ρ

private theorem leaves_queryVertexIfFree_spec {v : V} {cont : PartialMatching G → MatchingTree V}
    {ρ σ : PartialMatching G} {b : Bool}
    (hmem : (σ, b) ∈ MatchingTree.leaves ρ (queryVertexIfFree v cont ρ)) :
    ∃ ρ', ρ'.Extends ρ ∧ (σ, b) ∈ MatchingTree.leaves ρ' (cont ρ') ∧ (ρ'.toFun v).isSome := by
  cases hv : ρ.toFun v with
  | some u =>
    rw [queryVertexIfFree_matched hv] at hmem
    exact ⟨ρ, .refl ρ, hmem, by simp [hv]⟩
  | none =>
    rw [queryVertexIfFree_free hv] at hmem
    obtain ⟨v', h, hv'mem⟩ := (MatchingTree.mem_leaves_queryVertex_free_iff hv).mp hmem
    rw [dite_eq_left h] at hv'mem
    exact ⟨ρ.insertEdge v v' h.1 hv h.2, PartialMatching.extends_insertEdge h.1 hv h.2, hv'mem,
      by simp⟩

private theorem leaves_queryEdges_spec {es : List (V × V)}
    {cont : PartialMatching G → MatchingTree V} {ρ σ : PartialMatching G} {b : Bool}
    (hmem : (σ, b) ∈ MatchingTree.leaves ρ (queryEdges es cont ρ)) :
    ∃ ρ', ρ'.Extends ρ ∧ (σ, b) ∈ MatchingTree.leaves ρ' (cont ρ') ∧
      ∀ e ∈ es, (ρ'.toFun e.1).isSome := by
  induction es generalizing ρ with
  | nil => exact ⟨ρ, .refl ρ, hmem, fun _ h => by cases h⟩
  | cons e es ih =>
    rw [queryEdges] at hmem
    obtain ⟨ρ₁, hExt₁, hmem₁, hm₁⟩ := leaves_queryVertexIfFree_spec hmem
    obtain ⟨ρ₂, hExt₂, hmem₂, -⟩ := leaves_queryVertexIfFree_spec hmem₁
    obtain ⟨ρ', hExt₃, hcont, hall⟩ := ih hmem₂
    refine ⟨ρ', (hExt₃.trans hExt₂).trans hExt₁, hcont, fun e' he' => ?_⟩
    rcases List.mem_cons.mp he' with rfl | htl
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hm₁
      simp [hExt₃ _ _ (hExt₂ _ _ hu)]
    · exact hall e' htl

private theorem canonTreeAux_leaf_sound {F : List (PartialMatching G)} {fuel : ℕ}
    {ρ σ : PartialMatching G} {b : Bool} (hfuel : ρ.free.card < fuel)
    (hmem : (σ, b) ∈ MatchingTree.leaves ρ (canonTreeAux F fuel ρ)) :
    (b = true → ∃ π ∈ F, σ.Extends π) ∧ (b = false → ∀ π ∈ F, ¬ σ.Consistent π) := by
  induction fuel generalizing ρ with
  | zero => omega
  | succ fuel ih =>
    unfold canonTreeAux at hmem
    cases hfc : firstConsistent F ρ with
    | none =>
      simp only [hfc, MatchingTree.leaves_leaf, List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨fun h => Bool.noConfusion h, fun _ => firstConsistent_eq_none_iff.mp hfc⟩
    | some π =>
      obtain ⟨hπF, hπcons⟩ := firstConsistent_mem_and_consistent hfc
      simp only [hfc] at hmem
      cases hun : unmatchedEdges ρ π with
      | nil =>
        simp only [hun, MatchingTree.leaves_leaf, List.mem_singleton, Prod.mk.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        exact ⟨fun _ => ⟨π, hπF, (unmatchedEdges_eq_nil_iff hπcons).mp hun⟩,
          fun h => Bool.noConfusion h⟩
      | cons e es =>
        simp only [hun] at hmem
        obtain ⟨ρ', hExt, hcont, hall⟩ := leaves_queryEdges_spec hmem
        have heFree : e.1 ∈ ρ.free := PartialMatching.mem_free_iff.mpr
          (mem_unmatchedEdges_iff.mp (hun ▸ List.mem_cons_self)).2
        have heNotFree : e.1 ∉ ρ'.free := fun h => by
          have hs := hall e List.mem_cons_self
          rw [PartialMatching.mem_free_iff.mp h] at hs
          cases hs
        have hlt : ρ'.free.card < ρ.free.card :=
          Finset.card_lt_card (Finset.ssubset_iff_of_subset hExt.free_subset |>.mpr
            ⟨e.1, heFree, heNotFree⟩)
        exact ih (by omega) hcont

/-- A leaf `(σ, b)` of `canonTree F ρ` is labeled `true` iff `σ` extends some matching `π ∈ F`. -/
theorem canonTree_leaf_true_iff {F : List (PartialMatching G)} {ρ σ : PartialMatching G}
    {b : Bool} (hmem : (σ, b) ∈ MatchingTree.leaves ρ (canonTree F ρ)) :
    b = true ↔ ∃ π ∈ F, σ.Extends π := by
  obtain ⟨ht, hf⟩ := canonTreeAux_leaf_sound (Nat.lt_succ_self _) hmem
  refine ⟨ht, fun ⟨π, hπF, hExt⟩ => ?_⟩
  cases b with
  | true => rfl
  | false => exact absurd (PartialMatching.Consistent.of_extends (.refl σ) hExt) (hf rfl π hπF)

/-- A leaf `(σ, b)` of `canonTree F ρ` is labeled `false` iff `σ` is inconsistent with every
matching `π ∈ F`. -/
theorem canonTree_leaf_false_iff {F : List (PartialMatching G)} {ρ σ : PartialMatching G}
    {b : Bool} (hmem : (σ, b) ∈ MatchingTree.leaves ρ (canonTree F ρ)) :
    b = false ↔ ∀ π ∈ F, ¬ σ.Consistent π := by
  obtain ⟨ht, hf⟩ := canonTreeAux_leaf_sound (Nat.lt_succ_self _) hmem
  refine ⟨hf, fun hnot => ?_⟩
  cases b with
  | false => rfl
  | true =>
    obtain ⟨π, hπF, hExt⟩ := ht rfl
    exact absurd (PartialMatching.Consistent.of_extends (.refl σ) hExt) (hnot π hπF)

/-! ### Razborov encoding and decoding -/

/-- Single-vertex transition of `queryVertexIfFree`, recording whether a query was made (`0` or
`1`). -/
private inductive QueryVertexStep (v : V) :
    PartialMatching G → PartialMatching G → ℕ → Prop
  | skip {ρ} (hv : (ρ.toFun v).isSome) : QueryVertexStep v ρ ρ 0
  | insert {ρ} (hv : ρ.toFun v = none) {v' : V} (hadj : G.Adj v v') (hv' : ρ.toFun v' = none) :
      QueryVertexStep v ρ (ρ.insertEdge v v' hadj hv hv') 1

omit [Fintype V] [DecidableRel G.Adj] in
private theorem QueryVertexStep.extends {v : V} {ρ ρ' : PartialMatching G} {h : ℕ}
    (st : QueryVertexStep v ρ ρ' h) : ρ'.Extends ρ := by
  cases st with
  | skip _ => exact .refl _
  | insert hv hadj hv' => exact PartialMatching.extends_insertEdge hadj hv hv'

omit [Fintype V] [DecidableRel G.Adj] in
private theorem QueryVertexStep.height_le {v : V} {ρ ρ' : PartialMatching G} {h : ℕ}
    (st : QueryVertexStep v ρ ρ' h) : h ≤ 1 := by
  cases st <;> omega

omit [Fintype V] [DecidableRel G.Adj] in
private theorem QueryVertexStep.matched {v : V} {ρ ρ' : PartialMatching G} {h : ℕ}
    (st : QueryVertexStep v ρ ρ' h) : (ρ'.toFun v).isSome := by
  cases st with
  | skip hv => exact hv
  | insert _ _ _ => simp

/-- Valid single-stage trace of `queryEdges es` from `ρ` to `ρ'` with total query depth `h`. -/
private inductive QueryEdgesTrace :
    List (V × V) → PartialMatching G → PartialMatching G → ℕ → Prop
  | nil {ρ} : QueryEdgesTrace [] ρ ρ 0
  | cons {e es ρ ρ₁ ρ₂ ρ' h₁ h₂ h} :
      QueryVertexStep e.1 ρ ρ₁ h₁ → QueryVertexStep e.2 ρ₁ ρ₂ h₂ →
      QueryEdgesTrace es ρ₂ ρ' h → QueryEdgesTrace (e :: es) ρ ρ' (h₁ + h₂ + h)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem QueryEdgesTrace.extends {es : List (V × V)} {ρ ρ' : PartialMatching G} {h : ℕ}
    (tr : QueryEdgesTrace es ρ ρ' h) : ρ'.Extends ρ := by
  induction tr with
  | nil => exact .refl _
  | cons s₁ s₂ _ ih => exact (ih.trans s₂.extends).trans s₁.extends

omit [Fintype V] [DecidableRel G.Adj] in
private theorem QueryEdgesTrace.height_le {es : List (V × V)} {ρ ρ' : PartialMatching G} {h : ℕ}
    (tr : QueryEdgesTrace es ρ ρ' h) : h ≤ 2 * es.length := by
  induction tr with
  | nil => simp
  | cons s₁ s₂ _ ih =>
    have h₁ := s₁.height_le
    have h₂ := s₂.height_le
    simp only [List.length_cons]
    omega

omit [Fintype V] [DecidableRel G.Adj] in
private theorem QueryEdgesTrace.matched_all {es : List (V × V)} {ρ ρ' : PartialMatching G} {h : ℕ}
    (tr : QueryEdgesTrace es ρ ρ' h) :
    ∀ e ∈ es, (ρ'.toFun e.1).isSome ∧ (ρ'.toFun e.2).isSome := by
  induction tr with
  | nil =>
    intro _ hm
    cases hm
  | cons s₁ s₂ rest ih =>
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | htl
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp s₁.matched
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp s₂.matched
      exact ⟨by simp [rest.extends _ _ (s₂.extends _ _ ha)], by simp [rest.extends _ _ hb]⟩
    · exact ih e' htl

private theorem exists_queryVertexStep_of_height {v : V} {cont : PartialMatching G → MatchingTree V}
    {ρ : PartialMatching G} {k : ℕ} (hk : 2 ≤ k)
    (hle : k ≤ (queryVertexIfFree v cont ρ).height) :
    ∃ ρ₁ h, QueryVertexStep v ρ ρ₁ h ∧ k - h ≤ (cont ρ₁).height := by
  cases hv : ρ.toFun v with
  | some u =>
    rw [queryVertexIfFree_matched hv] at hle
    exact ⟨ρ, 0, .skip (by simp [hv]), hle⟩
  | none =>
    rw [queryVertexIfFree_free hv, MatchingTree.height_queryVertex] at hle
    have hsup : k - 1 ≤ Finset.univ.sup fun v' =>
        (if h : G.Adj v v' ∧ ρ.toFun v' = none then cont (ρ.insertEdge v v' h.1 hv h.2)
          else .leaf false).height := by omega
    have hpos : (⊥ : ℕ) < k - 1 := by
      change 0 < k - 1
      omega
    obtain ⟨v', -, hv'le⟩ := (Finset.le_sup_iff hpos).mp hsup
    split_ifs at hv'le with h
    · exact ⟨ρ.insertEdge v v' h.1 hv h.2, 1, .insert hv h.1 h.2, hv'le⟩
    · simp only [MatchingTree.height_leaf] at hv'le
      omega

private theorem exists_queryEdgesTrace_of_height {es : List (V × V)}
    {cont : PartialMatching G → MatchingTree V} {ρ : PartialMatching G} {k : ℕ}
    (hk : 2 * es.length < k) (hle : k ≤ (queryEdges es cont ρ).height) :
    ∃ ρ' h, QueryEdgesTrace es ρ ρ' h ∧ k - h ≤ (cont ρ').height := by
  induction es generalizing ρ k with
  | nil => exact ⟨ρ, 0, .nil, hle⟩
  | cons e es ih =>
    simp only [List.length_cons] at hk
    rw [queryEdges] at hle
    obtain ⟨ρ₁, h₁, s₁, hle₁⟩ := exists_queryVertexStep_of_height (by omega) hle
    have hh₁ := s₁.height_le
    obtain ⟨ρ₂, h₂, s₂, hle₂⟩ := exists_queryVertexStep_of_height (by omega) hle₁
    have hh₂ := s₂.height_le
    obtain ⟨ρ', h, rest, hcont⟩ := ih (by omega) hle₂
    exact ⟨ρ', h₁ + h₂ + h, .cons s₁ s₂ rest, by omega⟩

/-- Multi-stage witness extracted from a canonical tree of height at least `2 * need`. -/
private inductive BadWitness (F : List (PartialMatching G)) :
    ℕ → PartialMatching G → List (V × V) → Prop
  | last {need : ℕ} {ρ π : PartialMatching G}
      (hneed : 1 ≤ need) (hfc : firstConsistent F ρ = some π)
      (hlen : need ≤ (unmatchedEdges ρ π).length) :
      BadWitness F need ρ ((unmatchedEdges ρ π).take need)
  | step {need h : ℕ} {ρ ρ' π : PartialMatching G} {future : List (V × V)}
      (hfc : firstConsistent F ρ = some π) (hne : unmatchedEdges ρ π ≠ [])
      (hlt : (unmatchedEdges ρ π).length < need)
      (tr : QueryEdgesTrace (unmatchedEdges ρ π) ρ ρ' h)
      (rest : BadWitness F (need - (unmatchedEdges ρ π).length) ρ' future) :
      BadWitness F need ρ (unmatchedEdges ρ π ++ future)

private theorem exists_badWitness {F : List (PartialMatching G)} {fuel need : ℕ}
    {ρ : PartialMatching G} (hneed : 1 ≤ need)
    (hle : 2 * need ≤ (canonTreeAux F fuel ρ).height) :
    ∃ future, BadWitness F need ρ future := by
  induction fuel generalizing need ρ with
  | zero =>
    simp only [canonTreeAux, MatchingTree.height_leaf] at hle
    omega
  | succ fuel ih =>
    unfold canonTreeAux at hle
    cases hfc : firstConsistent F ρ with
    | none =>
      simp only [hfc, MatchingTree.height_leaf] at hle
      omega
    | some π =>
      simp only [hfc] at hle
      cases hun : unmatchedEdges ρ π with
      | nil =>
        simp only [hun, MatchingTree.height_leaf] at hle
        omega
      | cons e es =>
        simp only [hun] at hle
        have hne : unmatchedEdges ρ π ≠ [] := hun ▸ List.cons_ne_nil e es
        by_cases hlen : need ≤ (unmatchedEdges ρ π).length
        · exact ⟨(unmatchedEdges ρ π).take need, .last hneed hfc hlen⟩
        · push Not at hlen
          rw [← hun] at hle
          obtain ⟨ρ', h, tr, hcont⟩ :=
            exists_queryEdgesTrace_of_height (k := 2 * need) (by omega) hle
          have hhle := tr.height_le
          obtain ⟨future, hw⟩ :=
            ih (need := need - (unmatchedEdges ρ π).length) (ρ := ρ') (by omega) (by omega)
          exact ⟨unmatchedEdges ρ π ++ future, .step hfc hne hlen tr hw⟩

omit [DecidableRel G.Adj] in
private theorem BadWitness.length_eq {F : List (PartialMatching G)} {need : ℕ}
    {ρ : PartialMatching G} {future : List (V × V)} (w : BadWitness F need ρ future) :
    future.length = need := by
  induction w with
  | last _ _ hlen => simp [List.length_take, Nat.min_eq_left hlen]
  | step _ _ hlt _ _ ih =>
    simp only [List.length_append, ih]
    omega

private theorem BadWitness.freshEdges {F : List (PartialMatching G)} {need : ℕ}
    {ρ : PartialMatching G} {future : List (V × V)} (w : BadWitness F need ρ future) :
    FreshEdges ρ future := by
  induction w with
  | last _ hfc _ =>
    exact (FreshEdges.of_unmatchedEdges (firstConsistent_mem_and_consistent hfc).2).of_sublist
      (List.take_sublist ..)
  | @step _ _ _ ρ' _ _ hfc _ _ tr _ ih =>
    have hps := FreshEdges.of_unmatchedEdges (firstConsistent_mem_and_consistent hfc).2
    have hfutρ := ih.of_extends tr.extends
    refine ⟨fun e he => (List.mem_append.mp he).elim (hps.memFree e) (hfutρ.memFree e),
      List.pairwise_append.mpr ⟨hps.disjoint, hfutρ.disjoint, fun e₁ he₁ e₂ he₂ => ?_⟩⟩
    obtain ⟨hm₁, hm₂⟩ := tr.matched_all e₁ he₁
    obtain ⟨-, -, hf₁, hf₂⟩ := PartialMatching.mem_freeEdges_iff.mp (ih.memFree e₂ he₂)
    have hne : ∀ {x y : V}, (ρ'.toFun x).isSome → ρ'.toFun y = none → x ≠ y := by
      rintro x y hx hy rfl
      rw [hy] at hx
      cases hx
    exact ⟨hne hm₁ hf₁, hne hm₁ hf₂, hne hm₂ hf₁, hne hm₂ hf₂⟩

/-- Auxiliary record per encoded edge in Razborov's switching encoding, allowing distinct
free-degree bounds `d₁` and `d₂` on the smaller and larger endpoints of oriented edges. -/
private structure AuxStep (r d₁ d₂ : ℕ) where
  edgeIdx : Fin r
  endOfStage : Bool
  fstRank : Fin d₁
  sndRank : Fin d₂

private def auxStepEquiv (r d₁ d₂ : ℕ) : AuxStep r d₁ d₂ ≃ Fin r × Bool × Fin d₁ × Fin d₂ where
  toFun s := (s.edgeIdx, s.endOfStage, s.fstRank, s.sndRank)
  invFun := fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance (r d₁ d₂ : ℕ) : Fintype (AuxStep r d₁ d₂) :=
  Fintype.ofEquiv _ (auxStepEquiv r d₁ d₂).symm

private theorem card_auxStep (r d₁ d₂ : ℕ) :
    Fintype.card (AuxStep r d₁ d₂) = 2 * r * d₁ * d₂ := by
  rw [Fintype.card_congr (auxStepEquiv r d₁ d₂)]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Split a flat list of auxiliary steps into stage chunks delimited by `endOfStage = true`. -/
private def splitStages {r d₁ d₂ : ℕ} : List (AuxStep r d₁ d₂) → List (List (AuxStep r d₁ d₂))
  | [] => []
  | a :: as =>
    if a.endOfStage then [a] :: splitStages as
    else
      match splitStages as with
      | [] => [[a]]
      | c :: cs => (a :: c) :: cs

/-- Replay a single vertex query on `τ` using rank `rk` in `(τ.freeNeighbors v).sort (· ≤ ·)`. -/
private def replayVertex (v : V) (rk : ℕ) (τ : PartialMatching G) (ins : List V) :
    Option (PartialMatching G × List V) :=
  match hv : τ.toFun v with
  | some _ => some (τ, ins)
  | none =>
    match ((τ.freeNeighbors v).sort (· ≤ ·))[rk]? with
    | some v' =>
      if h : G.Adj v v' ∧ τ.toFun v' = none then
        some (τ.insertEdge v v' h.1 hv h.2, v :: v' :: ins)
      else none
    | none => none

private theorem replayVertex_matched {v a : V} {rk : ℕ} {τ : PartialMatching G} {ins : List V}
    (h : τ.toFun v = some a) : replayVertex v rk τ ins = some (τ, ins) := by
  unfold replayVertex
  split
  · rfl
  · rename_i hnone
    rw [h] at hnone
    cases hnone

private theorem replayVertex_free {v v' : V} {rk : ℕ} {τ : PartialMatching G} {ins : List V}
    (hv : τ.toFun v = none) (hrk : ((τ.freeNeighbors v).sort (· ≤ ·))[rk]? = some v')
    (hadj : G.Adj v v') (hv' : τ.toFun v' = none) :
    replayVertex v rk τ ins = some (τ.insertEdge v v' hadj hv hv', v :: v' :: ins) := by
  unfold replayVertex
  split
  · rename_i u hu
    rw [hv] at hu
    cases hu
  · simp only [hrk, hadj, hv', and_self, ↓reduceDIte]

/-- Replay one non-final stage's branch choices during decoding. -/
private def replayStage {r d₁ d₂ : ℕ} :
    List (AuxStep r d₁ d₂) → List (V × V) → PartialMatching G → List V →
    Option (PartialMatching G × List V)
  | [], [], τ, ins => some (τ, ins)
  | st :: ss, e :: es, τ, ins =>
    match replayVertex e.1 st.fstRank.val τ ins with
    | none => none
    | some (τ₁, ins₁) =>
      match replayVertex e.2 st.sndRank.val τ₁ ins₁ with
      | none => none
      | some (τ₂, ins₂) => replayStage ss es τ₂ ins₂
  | _, _, _, _ => none

/-- Decode a list of stage chunks starting from `τ` and accumulated inserted vertices `ins`. -/
private def decodeChunks {r d₁ d₂ : ℕ} (F : List (PartialMatching G)) :
    List (List (AuxStep r d₁ d₂)) → PartialMatching G → List V → Option (PartialMatching G)
  | [], _, _ => none
  | ch :: rest, τ, ins =>
    match firstConsistent F τ with
    | none => none
    | some π =>
      match ch.mapM fun st => (edgesOf π)[st.edgeIdx.val]? with
      | none => none
      | some ps =>
        let τ₀ := eraseVertices τ (ps.flatMap fun e => [e.1, e.2])
        match rest with
        | [] => some (eraseVertices τ₀ ins)
        | _ :: _ =>
          match replayStage ch ps τ₀ ins with
          | none => none
          | some (τNext, insNext) => decodeChunks F rest τNext insNext

/-- Full Razborov decoder from `(ρ*, aux)` back to `ρ`. -/
private def decode {r d₁ d₂ s : ℕ} (F : List (PartialMatching G))
    (code : PartialMatching G × (Fin s → AuxStep r d₁ d₂)) : Option (PartialMatching G) :=
  decodeChunks F (splitStages (List.ofFn code.2)) code.1 []

omit [DecidableRel G.Adj] in
private theorem idxOf_edgesOf_lt {r : ℕ} {π : PartialMatching G} (hπ : π.size ≤ r) {e : V × V}
    (he : e ∈ π.edges) : (edgesOf π).idxOf e < r :=
  (List.idxOf_lt_length_of_mem (mem_edgesOf_iff.mpr he)).trans_le
    ((length_edgesOf π).trans_le hπ)

omit [Fintype V] [LinearOrder V] [DecidableRel G.Adj] in
private theorem ins_compose {ρ₁ ρ₂ ρ₃ : PartialMatching G} {ins₁ ins₂ : List V}
    (hExt₁ : ρ₂.Extends ρ₁)
    (hfree₁ : ∀ k ∈ ins₁, ρ₁.toFun k = none)
    (hdiff₁ : ∀ k, ρ₂.toFun k ≠ ρ₁.toFun k → k ∈ ins₁)
    (hfree₂ : ∀ k ∈ ins₂, ρ₂.toFun k = none)
    (hdiff₂ : ∀ k, ρ₃.toFun k ≠ ρ₂.toFun k → k ∈ ins₂) :
    (∀ k ∈ ins₂ ++ ins₁, ρ₁.toFun k = none) ∧
      (∀ k, ρ₃.toFun k ≠ ρ₁.toFun k → k ∈ ins₂ ++ ins₁) := by
  refine ⟨fun k hk => (List.mem_append.mp hk).elim
    (fun h => hExt₁.toFun_eq_none (hfree₂ k h)) (hfree₁ k), fun k hne => ?_⟩
  by_cases h : ρ₂.toFun k = ρ₁.toFun k
  · exact List.mem_append_left _ (hdiff₂ k (h ▸ hne))
  · exact List.mem_append_right _ (hdiff₁ k h)

omit [DecidableRel G.Adj] in
private theorem encodeLastChunk {r d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {π : PartialMatching G} (hπ : π.size ≤ r) {ps : List (V × V)} (hne : ps ≠ [])
    (hsub : ∀ e ∈ ps, e ∈ π.edges) :
    ∃ ch : List (AuxStep r d₁ d₂),
      ch.length = ps.length ∧ splitStages ch = [ch] ∧
        (ch.mapM fun st => (edgesOf π)[st.edgeIdx.val]?) = some ps := by
  induction ps with
  | nil => exact absurd rfl hne
  | cons e ps ih =>
    have he : e ∈ π.edges := hsub e List.mem_cons_self
    have hmem : e ∈ edgesOf π := mem_edgesOf_iff.mpr he
    let mk (isLast : Bool) : AuxStep r d₁ d₂ :=
      ⟨⟨(edgesOf π).idxOf e, idxOf_edgesOf_lt hπ he⟩, isLast, ⟨0, hd₁⟩, ⟨0, hd₂⟩⟩
    cases ps with
    | nil =>
      exact ⟨[mk true], rfl, by simp [splitStages, mk],
        by simp [mk, List.getElem?_idxOf hmem]⟩
    | cons q qs =>
      obtain ⟨ch, hlen, hsplit, hmap⟩ :=
        ih (List.cons_ne_nil q qs) fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      exact ⟨mk false :: ch, by simp [hlen], by simp [splitStages, mk, hsplit],
        by simp [mk, List.getElem?_idxOf hmem, hmap]⟩

private theorem encodeVertexStep {d : ℕ} (hd : 1 ≤ d) {v : V} {ρ ρ₁ : PartialMatching G} {h : ℕ}
    (st : QueryVertexStep v ρ ρ₁ h) (hdeg : (ρ.freeNeighbors v).card ≤ d)
    {future : List (V × V)} (hfut : FreshEdges ρ₁ future) :
    ∃ (rk : Fin d) (stepIns : List V),
      (∀ k ∈ stepIns, ρ.toFun k = none) ∧
      (∀ k, ρ₁.toFun k ≠ ρ.toFun k → k ∈ stepIns) ∧
      ∀ ins : List V,
        replayVertex v rk.val (insertAllEdges ρ future) ins =
          some (insertAllEdges ρ₁ future, stepIns ++ ins) := by
  cases st with
  | skip hv =>
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hv
    exact ⟨⟨0, hd⟩, [], (fun _ h => by cases h), fun _ h => absurd rfl h,
      fun _ => replayVertex_matched (insertAllEdges_extends hfut v a ha)⟩
  | @insert hv v' hadj hv' =>
    have hfutρ := hfut.of_extends (PartialMatching.extends_insertEdge hadj hv hv')
    obtain ⟨hvτ, hv'τ, hcomm⟩ := insertAllEdges_insertEdge_comm hadj hv hv' hfut
    set l := ((insertAllEdges ρ future).freeNeighbors v).sort (· ≤ ·)
    have hmem : v' ∈ l := (Finset.mem_sort _).mpr
      (PartialMatching.mem_freeNeighbors_iff.mpr ⟨hadj, hv'τ⟩)
    have hlen : l.length ≤ d := by
      rw [Finset.length_sort]
      exact (Finset.card_le_card
        ((insertAllEdges_extends hfutρ).freeNeighbors_subset v)).trans hdeg
    refine ⟨⟨l.idxOf v', (List.idxOf_lt_length_of_mem hmem).trans_le hlen⟩, [v, v'], ?_, ?_, ?_⟩
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> assumption
    · intro k hne
      by_contra hnot
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
      exact hne (PartialMatching.insertEdge_toFun_ne ρ hadj hv hv' hnot.1 hnot.2)
    · intro ins
      rw [replayVertex_free hvτ (List.getElem?_idxOf hmem) hadj hv'τ, ← hcomm]
      rfl

private def StageChunkSpec {r d₁ d₂ : ℕ} (π ρ ρ' : PartialMatching G)
    (ps future : List (V × V)) (chunk : List (AuxStep r d₁ d₂)) : Prop :=
  chunk.length = ps.length ∧
  (∀ rest, splitStages (chunk ++ rest) = chunk :: splitStages rest) ∧
  (chunk.mapM fun st => (edgesOf π)[st.edgeIdx.val]?) = some ps ∧
  ∀ ins : List V, ∃ insNew : List V,
    replayStage chunk ps (insertAllEdges ρ future) ins =
      some (insertAllEdges ρ' future, insNew ++ ins) ∧
    (∀ k ∈ insNew, ρ.toFun k = none) ∧
    (∀ k, ρ'.toFun k ≠ ρ.toFun k → k ∈ insNew)

private theorem encodeStageChunk {r d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {π ρ ρ' : PartialMatching G} (hπ : π.size ≤ r) {ps future : List (V × V)} {h : ℕ}
    (tr : QueryEdgesTrace ps ρ ρ' h) (hne : ps ≠ [])
    (hsub : ∀ e ∈ ps, e ∈ π.edges)
    (hdeg : ∀ e ∈ ps, (ρ.freeNeighbors e.1).card ≤ d₁ ∧ (ρ.freeNeighbors e.2).card ≤ d₂)
    (hfut : FreshEdges ρ' future) :
    ∃ chunk : List (AuxStep r d₁ d₂), StageChunkSpec π ρ ρ' ps future chunk := by
  induction tr with
  | nil => exact absurd rfl hne
  | @cons e es ρ ρ₁ ρ₂ ρ' h₁ h₂ h s₁ s₂ rest ih =>
    have he : e ∈ π.edges := hsub e List.mem_cons_self
    have hmem : e ∈ edgesOf π := mem_edgesOf_iff.mpr he
    obtain ⟨he₁, he₂⟩ := hdeg e List.mem_cons_self
    have hfut₂ := hfut.of_extends rest.extends
    have hfut₁ := hfut₂.of_extends s₂.extends
    obtain ⟨rk₁, ins₁, hf₁, hdiff₁, hrep₁⟩ := encodeVertexStep hd₁ s₁ he₁ hfut₁
    have he₂' : (ρ₁.freeNeighbors e.2).card ≤ d₂ :=
      (Finset.card_le_card (s₁.extends.freeNeighbors_subset e.2)).trans he₂
    obtain ⟨rk₂, ins₂, hf₂, hdiff₂, hrep₂⟩ := encodeVertexStep hd₂ s₂ he₂' hfut₂
    obtain ⟨hf₁₂, hdiff₁₂⟩ := ins_compose s₁.extends hf₁ hdiff₁ hf₂ hdiff₂
    have hExt₁₂ : ρ₂.Extends ρ := s₂.extends.trans s₁.extends
    let mk (isLast : Bool) : AuxStep r d₁ d₂ :=
      ⟨⟨(edgesOf π).idxOf e, idxOf_edgesOf_lt hπ he⟩, isLast, rk₁, rk₂⟩
    have hstep : ∀ isLast ss ins,
        replayStage (mk isLast :: ss) (e :: es) (insertAllEdges ρ future) ins =
          replayStage ss es (insertAllEdges ρ₂ future) ((ins₂ ++ ins₁) ++ ins) := by
      intro isLast ss ins
      simp only [replayStage, mk, hrep₁ ins, hrep₂ (ins₁ ++ ins), List.append_assoc]
    cases es with
    | nil =>
      cases rest
      refine ⟨[mk true], rfl, fun _ => by simp [splitStages, mk],
        by simp [mk, List.getElem?_idxOf hmem], fun ins => ?_⟩
      exact ⟨ins₂ ++ ins₁, by rw [hstep, replayStage], hf₁₂, hdiff₁₂⟩
    | cons q qs =>
      have hdeg' : ∀ x ∈ q :: qs,
          (ρ₂.freeNeighbors x.1).card ≤ d₁ ∧ (ρ₂.freeNeighbors x.2).card ≤ d₂ := fun x hx => by
        obtain ⟨hx₁, hx₂⟩ := hdeg x (List.mem_cons_of_mem _ hx)
        exact ⟨(Finset.card_le_card (hExt₁₂.freeNeighbors_subset x.1)).trans hx₁,
          (Finset.card_le_card (hExt₁₂.freeNeighbors_subset x.2)).trans hx₂⟩
      obtain ⟨ch, hlen, hsplit, hmap, hrep⟩ := ih (List.cons_ne_nil q qs)
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hdeg' hfut
      refine ⟨mk false :: ch, by simp [hlen], fun tail => ?_,
        by simp [mk, List.getElem?_idxOf hmem, hmap], fun ins => ?_⟩
      · simp only [List.cons_append, splitStages, mk, Bool.false_eq_true, ↓reduceIte, hsplit tail]
      · obtain ⟨insNew, hrepEq, hfNew, hdiffNew⟩ := hrep ((ins₂ ++ ins₁) ++ ins)
        obtain ⟨hfAll, hdiffAll⟩ := ins_compose hExt₁₂ hf₁₂ hdiff₁₂ hfNew hdiffNew
        exact ⟨insNew ++ (ins₂ ++ ins₁),
          by rw [hstep, hrepEq, ← List.append_assoc insNew], hfAll, hdiffAll⟩

private def BadWitnessCodeSpec {r d₁ d₂ : ℕ} (F : List (PartialMatching G))
    (need : ℕ) (ρ : PartialMatching G) (future : List (V × V))
    (aux : List (AuxStep r d₁ d₂)) : Prop :=
  aux.length = need ∧ splitStages aux ≠ [] ∧
  ∀ (ρBase : PartialMatching G) (ins : List V),
    ρ.Extends ρBase →
    (∀ k ∈ ins, ρBase.toFun k = none) →
    (∀ k, ρ.toFun k ≠ ρBase.toFun k → k ∈ ins) →
    decodeChunks F (splitStages aux) (insertAllEdges ρ future) ins = some ρBase

private theorem encodeBadWitness_last {r d₁ d₂ need : ℕ} {F : List (PartialMatching G)}
    (hF : ∀ π ∈ F, π.size ≤ r) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {ρ π : PartialMatching G} (hneed : 1 ≤ need) (hfc : firstConsistent F ρ = some π)
    (hlen : need ≤ (unmatchedEdges ρ π).length) :
    ∃ aux : List (AuxStep r d₁ d₂),
      BadWitnessCodeSpec F need ρ ((unmatchedEdges ρ π).take need) aux := by
  obtain ⟨hπF, hπcons⟩ := firstConsistent_mem_and_consistent hfc
  set ps := (unmatchedEdges ρ π).take need
  have hfresh : FreshEdges ρ ps :=
    (FreshEdges.of_unmatchedEdges hπcons).of_sublist (List.take_sublist need _)
  have hpsSub : ∀ e ∈ ps, e ∈ π.edges := fun e he =>
    (mem_unmatchedEdges_iff.mp (List.mem_of_mem_take he)).1
  have hpsLen : ps.length = need := by simp [ps, List.length_take, Nat.min_eq_left hlen]
  obtain ⟨ch, hchLen, hsplit, hmap⟩ :=
    encodeLastChunk hd₁ hd₂ (hF π hπF) (List.ne_nil_of_length_pos (by omega)) hpsSub
  refine ⟨ch, hchLen.trans hpsLen, hsplit ▸ List.cons_ne_nil _ _,
    fun ρBase ins hExtBase hinsFree hinsDiff => ?_⟩
  have hconsτ : (insertAllEdges ρ ps).Consistent π := by
    intro u v w h₁ h₂
    rcases (insertAllEdges_toFun_eq_some_iff hfresh).mp h₁ with hρ | hm | hm
    · exact hπcons u v w hρ h₂
    · exact Option.some.inj ((PartialMatching.mem_edges_iff.mp (hpsSub _ hm)).2.symm.trans h₂)
    · exact Option.some.inj
        ((π.symm (PartialMatching.mem_edges_iff.mp (hpsSub _ hm)).2).symm.trans h₂)
  have hfcτ := firstConsistent_eq_of_extends hfc (insertAllEdges_extends hfresh) hconsτ
  have herase : eraseVertices (insertAllEdges ρ ps) (ps.flatMap fun e => [e.1, e.2]) = ρ := by
    simpa [insertAllEdges] using eraseVertices_insertAllEdges_append (ρ := ρ) (es₁ := ps)
      (es₂ := []) (by simpa using hfresh)
  rw [hsplit]
  simp only [decodeChunks, hfcτ, hmap, herase]
  exact congrArg some (eraseVertices_eq_base hExtBase hinsFree hinsDiff)

private theorem encodeBadWitness_step {r d₁ d₂ need h : ℕ} {F : List (PartialMatching G)}
    (hF : ∀ π ∈ F, π.size ≤ r) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {ρ ρ' π : PartialMatching G} {future : List (V × V)}
    (hdeg : ∀ e ∈ ρ.freeEdges, (ρ.freeNeighbors e.1).card ≤ d₁ ∧ (ρ.freeNeighbors e.2).card ≤ d₂)
    (hfc : firstConsistent F ρ = some π) (hne : unmatchedEdges ρ π ≠ [])
    (hlt : (unmatchedEdges ρ π).length < need)
    (tr : QueryEdgesTrace (unmatchedEdges ρ π) ρ ρ' h)
    (rest : BadWitness F (need - (unmatchedEdges ρ π).length) ρ' future)
    (ih : ∃ aux : List (AuxStep r d₁ d₂),
      BadWitnessCodeSpec F (need - (unmatchedEdges ρ π).length) ρ' future aux) :
    ∃ aux : List (AuxStep r d₁ d₂),
      BadWitnessCodeSpec F need ρ (unmatchedEdges ρ π ++ future) aux := by
  obtain ⟨hπF, hπcons⟩ := firstConsistent_mem_and_consistent hfc
  set ps := unmatchedEdges ρ π
  obtain ⟨auxRest, hauxLen, hauxSplitNe, hdecRest⟩ := ih
  have hpsFresh := FreshEdges.of_unmatchedEdges hπcons
  obtain ⟨ch, hchLen, hsplitAll, hmap, hrep⟩ :=
    encodeStageChunk hd₁ hd₂ (hF π hπF) tr hne
      (fun e he => (mem_unmatchedEdges_iff.mp he).1)
      (fun e he => hdeg e (hpsFresh.memFree e he)) rest.freshEdges
  have hsplit := hsplitAll auxRest
  refine ⟨ch ++ auxRest, ?_, hsplit ▸ List.cons_ne_nil _ _,
    fun ρBase ins hExtBase hinsFree hinsDiff => ?_⟩
  · simp only [List.length_append, hchLen, hauxLen]
    omega
  have hbigFresh : FreshEdges ρ (ps ++ future) :=
    (BadWitness.step hfc hne hlt tr rest).freshEdges
  have hτExtπ : (insertAllEdges ρ (ps ++ future)).Extends π := by
    intro u v hπ
    rw [insertAllEdges_toFun_eq_some_iff hbigFresh]
    cases hρu : ρ.toFun u with
    | some w => exact Or.inl (congrArg some (hπcons u w v hρu hπ))
    | none =>
      rcases lt_or_gt_of_ne (π.adj hπ).ne with hlt' | hgt'
      · exact Or.inr (Or.inl (List.mem_append_left future (mem_unmatchedEdges_iff.mpr
          ⟨PartialMatching.mem_edges_iff.mpr ⟨hlt', hπ⟩, hρu⟩)))
      · exact Or.inr (Or.inr (List.mem_append_left future (mem_unmatchedEdges_iff.mpr
          ⟨PartialMatching.mem_edges_iff.mpr ⟨hgt', π.symm hπ⟩,
            hπcons.toFun_partner_none hπ hρu⟩)))
  have hfcτ := firstConsistent_eq_of_extends hfc (insertAllEdges_extends hbigFresh)
    (PartialMatching.Consistent.of_extends (.refl _) hτExtπ)
  obtain ⟨insNew, hrepEq, hnewFree, hnewDiff⟩ := hrep ins
  cases hs : splitStages auxRest with
  | nil => exact absurd hs hauxSplitNe
  | cons c cs =>
    rw [hsplit, hs]
    conv_lhs => unfold decodeChunks
    simp only [hfcτ, hmap, eraseVertices_insertAllEdges_append hbigFresh, hrepEq]
    rw [← hs]
    obtain ⟨hf', hd'⟩ := ins_compose hExtBase hinsFree hinsDiff hnewFree hnewDiff
    exact hdecRest ρBase (insNew ++ ins) (tr.extends.trans hExtBase) hf' hd'

private theorem encodeBadWitness {r d₁ d₂ need : ℕ} {F : List (PartialMatching G)}
    (hF : ∀ π ∈ F, π.size ≤ r) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {ρ : PartialMatching G} {future : List (V × V)}
    (hdeg : ∀ e ∈ ρ.freeEdges, (ρ.freeNeighbors e.1).card ≤ d₁ ∧ (ρ.freeNeighbors e.2).card ≤ d₂)
    (w : BadWitness F need ρ future) :
    ∃ aux : List (AuxStep r d₁ d₂), BadWitnessCodeSpec F need ρ future aux := by
  induction w with
  | last hneed hfc hlen => exact encodeBadWitness_last hF hd₁ hd₂ hneed hfc hlen
  | @step _ _ _ ρ' _ _ hfc hne hlt tr rest ih =>
    have hdeg' : ∀ e ∈ ρ'.freeEdges,
        (ρ'.freeNeighbors e.1).card ≤ d₁ ∧ (ρ'.freeNeighbors e.2).card ≤ d₂ := fun e he => by
      obtain ⟨h₁, h₂⟩ := hdeg e (tr.extends.freeEdges_subset he)
      exact ⟨(Finset.card_le_card (tr.extends.freeNeighbors_subset e.1)).trans h₁,
        (Finset.card_le_card (tr.extends.freeNeighbors_subset e.2)).trans h₂⟩
    exact encodeBadWitness_step hF hd₁ hd₂ hdeg hfc hne hlt tr rest (ih hdeg')

private theorem card_bad_canonTree_ofSize_le {ρ₀ : PartialMatching G} {k s r d₁ d₂ : ℕ}
    {F : List (PartialMatching G)} (hF : ∀ π ∈ F, π.size ≤ r) (hs1 : 1 ≤ s)
    (hdeg : ∀ ρ ∈ ρ₀.extensionsOfSize k, ∀ e ∈ ρ.freeEdges,
      (ρ.freeNeighbors e.1).card ≤ d₁ ∧ (ρ.freeNeighbors e.2).card ≤ d₂) :
    ((ρ₀.extensionsOfSize k).filter fun ρ => 2 * s ≤ (canonTree F ρ).height).card ≤
      (ρ₀.extensionsOfSize (k + s)).card * (2 * r * d₁ * d₂) ^ s := by
  set bad := (ρ₀.extensionsOfSize k).filter fun ρ => 2 * s ≤ (canonTree F ρ).height
  have hex : ∀ ρ : bad, ∃ code : (ρ₀.extensionsOfSize (k + s)) × (Fin s → AuxStep r d₁ d₂),
      decode F (code.1.val, code.2) = some ρ.val := fun ρ => by
    obtain ⟨hρMem, hbad⟩ := Finset.mem_filter.mp ρ.property
    obtain ⟨hExt₀, hszρ⟩ := PartialMatching.mem_extensionsOfSize_iff.mp hρMem
    obtain ⟨future, hw⟩ := exists_badWitness hs1 hbad
    have hfresh := hw.freshEdges
    have hlen : future.length = s := hw.length_eq
    obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil future (List.ne_nil_of_length_pos (by omega))
    have he₀Free := hfresh.memFree e₀ he₀
    obtain ⟨-, hadj₀, hu₀, hv₀⟩ := PartialMatching.mem_freeEdges_iff.mp he₀Free
    obtain ⟨hbd₁, hbd₂⟩ := hdeg ρ.val hρMem e₀ he₀Free
    have hd₁ : 1 ≤ d₁ := (Finset.card_pos.mpr
      ⟨e₀.2, PartialMatching.mem_freeNeighbors_iff.mpr ⟨hadj₀, hv₀⟩⟩).trans_le hbd₁
    have hd₂ : 1 ≤ d₂ := (Finset.card_pos.mpr
      ⟨e₀.1, PartialMatching.mem_freeNeighbors_iff.mpr ⟨hadj₀.symm, hu₀⟩⟩).trans_le hbd₂
    obtain ⟨aux, hauxLen, -, hdec⟩ := encodeBadWitness hF hd₁ hd₂ (hdeg ρ.val hρMem) hw
    let f : Fin s → AuxStep r d₁ d₂ := fun i => aux[i.val]'(hauxLen ▸ i.isLt)
    have hfList : List.ofFn f = aux :=
      List.ext_getElem (by simp [hauxLen]) fun i _ _ => by simp [f]
    have hρStarMem : insertAllEdges ρ.val future ∈ ρ₀.extensionsOfSize (k + s) :=
      PartialMatching.mem_extensionsOfSize_iff.mpr
        ⟨(insertAllEdges_extends hfresh).trans hExt₀,
          by rw [size_insertAllEdges hfresh, hszρ, hlen]⟩
    refine ⟨(⟨insertAllEdges ρ.val future, hρStarMem⟩, f), ?_⟩
    unfold decode
    rw [hfList]
    exact hdec ρ.val [] (.refl ρ.val) (fun _ h => by cases h) (fun _ h => absurd rfl h)
  choose enc henc using hex
  have hle : bad.card ≤
      Fintype.card ((ρ₀.extensionsOfSize (k + s)) × (Fin s → AuxStep r d₁ d₂)) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective enc fun x y h =>
      Subtype.ext (Option.some.inj ((henc x).symm.trans (h ▸ henc y)))
  rwa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, card_auxStep, Fintype.card_fin]
    at hle

/-- **Generic matching switching lemma (counting form)**: for any disjunction `F` of partial
matchings in `G` of size at most `r`, if every size-`k` extension `ρ` of `ρ₀` has at most `M` free
edges and every oriented free edge `e ∈ ρ.freeEdges` has at most `d₁` free neighbors at `e.1` and
at most `d₂` free neighbors at `e.2`, then the number of size-`k` extensions with
`2 * s ≤ (canonTree F ρ).height` satisfies the Razborov switching bound. -/
theorem card_bad_canonTree_ofSize_mul_pow_le {ρ₀ : PartialMatching G} {k s r d₁ d₂ M : ℕ}
    {F : List (PartialMatching G)} (hF : ∀ π ∈ F, π.size ≤ r)
    (hdeg : ∀ ρ ∈ ρ₀.extensionsOfSize k, ∀ e ∈ ρ.freeEdges,
      (ρ.freeNeighbors e.1).card ≤ d₁ ∧ (ρ.freeNeighbors e.2).card ≤ d₂)
    (hM : ∀ ρ ∈ ρ₀.extensionsOfSize k, ρ.freeEdges.card ≤ M) :
    ((ρ₀.extensionsOfSize k).filter fun ρ => 2 * s ≤ (canonTree F ρ).height).card *
        (k - ρ₀.size + 1) ^ s ≤
      (ρ₀.extensionsOfSize k).card * (2 * r * d₁ * d₂ * M) ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · simp
  set bad := (ρ₀.extensionsOfSize k).filter fun ρ => 2 * s ≤ (canonTree F ρ).height
  rcases bad.eq_empty_or_nonempty with hemp | ⟨ρ, hρ⟩
  · simp [hemp]
  have hk : ρ₀.size ≤ k := by
    obtain ⟨hExt, hsz⟩ := PartialMatching.mem_extensionsOfSize_iff.mp (Finset.mem_filter.mp hρ).1
    exact hsz ▸ hExt.size_le
  have hinj := card_bad_canonTree_ofSize_le hF hs1 hdeg
  have hratio := PartialMatching.card_extensionsOfSize_add_mul_pow_le (s := s) hk hM
  calc bad.card * (k - ρ₀.size + 1) ^ s
      ≤ (ρ₀.extensionsOfSize (k + s)).card * (2 * r * d₁ * d₂) ^ s *
          (k - ρ₀.size + 1) ^ s := Nat.mul_le_mul_right _ hinj
    _ = (ρ₀.extensionsOfSize (k + s)).card * (k - ρ₀.size + 1) ^ s *
          (2 * r * d₁ * d₂) ^ s := by ring
    _ ≤ (ρ₀.extensionsOfSize k).card * M ^ s * (2 * r * d₁ * d₂) ^ s :=
        Nat.mul_le_mul_right _ hratio
    _ = (ρ₀.extensionsOfSize k).card * (2 * r * d₁ * d₂ * M) ^ s := by
        rw [mul_assoc, ← mul_pow, mul_comm M]

/-- **Generic `2 ^ (-s)` switching fraction bound**: when `4 * r * d₁ * d₂ * M ≤ k - ρ₀.size + 1`,
at most a `2 ^ (-s)` fraction of size-`k` extensions of `ρ₀` have canonical tree height at least
`2 * s`. -/
theorem two_pow_mul_card_bad_ofSize_le {ρ₀ : PartialMatching G} {k s r d₁ d₂ M : ℕ}
    {F : List (PartialMatching G)} (hF : ∀ π ∈ F, π.size ≤ r)
    (hdeg : ∀ ρ ∈ ρ₀.extensionsOfSize k, ∀ e ∈ ρ.freeEdges,
      (ρ.freeNeighbors e.1).card ≤ d₁ ∧ (ρ.freeNeighbors e.2).card ≤ d₂)
    (hM : ∀ ρ ∈ ρ₀.extensionsOfSize k, ρ.freeEdges.card ≤ M)
    (hparam : 4 * r * d₁ * d₂ * M ≤ k - ρ₀.size + 1) :
    2 ^ s * ((ρ₀.extensionsOfSize k).filter fun ρ => 2 * s ≤ (canonTree F ρ).height).card ≤
      (ρ₀.extensionsOfSize k).card := by
  set bad := (ρ₀.extensionsOfSize k).filter fun ρ => 2 * s ≤ (canonTree F ρ).height
  have hbase : 2 * (2 * r * d₁ * d₂ * M) ≤ k - ρ₀.size + 1 := by
    have : 2 * (2 * r * d₁ * d₂ * M) = 4 * r * d₁ * d₂ * M := by ring
    omega
  have hmul : (2 ^ s * bad.card) * (k - ρ₀.size + 1) ^ s ≤
      (ρ₀.extensionsOfSize k).card * (k - ρ₀.size + 1) ^ s :=
    calc (2 ^ s * bad.card) * (k - ρ₀.size + 1) ^ s
        = 2 ^ s * (bad.card * (k - ρ₀.size + 1) ^ s) := by ring
      _ ≤ 2 ^ s * ((ρ₀.extensionsOfSize k).card * (2 * r * d₁ * d₂ * M) ^ s) :=
          Nat.mul_le_mul_left _ (card_bad_canonTree_ofSize_mul_pow_le hF hdeg hM)
      _ = (ρ₀.extensionsOfSize k).card * (2 * (2 * r * d₁ * d₂ * M)) ^ s := by
          rw [← mul_assoc, mul_comm (2 ^ s), mul_assoc, ← mul_pow]
      _ ≤ (ρ₀.extensionsOfSize k).card * (k - ρ₀.size + 1) ^ s :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase s)
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (Nat.succ_pos _))

/-- **Generic union-bound switching lemma**: for any family `ℱ` of fewer than `2 ^ s` disjunctions
of partial matchings of size at most `r`, if `ρ₀.extensionsOfSize k` is nonempty and satisfies the
degree and free-edge bounds with `4 * r * d₁ * d₂ * M ≤ k - ρ₀.size + 1`, then some
`ρ ∈ ρ₀.extensionsOfSize k` collapses every `canonTree F ρ` (`F ∈ ℱ`) to height `< 2 * s`. -/
theorem exists_extensionOfSize_canonTree_height_lt {ρ₀ : PartialMatching G} {k s r d₁ d₂ M : ℕ}
    {ℱ : Finset (List (PartialMatching G))}
    (hℱwidth : ∀ F ∈ ℱ, ∀ π ∈ F, π.size ≤ r) (hℱcard : ℱ.card < 2 ^ s)
    (hne : (ρ₀.extensionsOfSize k).Nonempty)
    (hdeg : ∀ ρ ∈ ρ₀.extensionsOfSize k, ∀ e ∈ ρ.freeEdges,
      (ρ.freeNeighbors e.1).card ≤ d₁ ∧ (ρ.freeNeighbors e.2).card ≤ d₂)
    (hM : ∀ ρ ∈ ρ₀.extensionsOfSize k, ρ.freeEdges.card ≤ M)
    (hparam : 4 * r * d₁ * d₂ * M ≤ k - ρ₀.size + 1) :
    ∃ ρ ∈ ρ₀.extensionsOfSize k, ∀ F ∈ ℱ, (canonTree F ρ).height < 2 * s := by
  set badAll := ℱ.biUnion fun F =>
    (ρ₀.extensionsOfSize k).filter fun ρ => 2 * s ≤ (canonTree F ρ).height
  have hmul : 2 ^ s * badAll.card < 2 ^ s * (ρ₀.extensionsOfSize k).card :=
    calc 2 ^ s * badAll.card
        ≤ 2 ^ s * ∑ F ∈ ℱ, ((ρ₀.extensionsOfSize k).filter fun ρ =>
            2 * s ≤ (canonTree F ρ).height).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ F ∈ ℱ, 2 ^ s * ((ρ₀.extensionsOfSize k).filter fun ρ =>
            2 * s ≤ (canonTree F ρ).height).card := Finset.mul_sum ..
      _ ≤ ∑ _F ∈ ℱ, (ρ₀.extensionsOfSize k).card :=
          Finset.sum_le_sum fun F hF =>
            two_pow_mul_card_bad_ofSize_le (hℱwidth F hF) hdeg hM hparam
      _ = ℱ.card * (ρ₀.extensionsOfSize k).card := by simp
      _ < 2 ^ s * (ρ₀.extensionsOfSize k).card :=
          Nat.mul_lt_mul_of_pos_right hℱcard (Finset.card_pos.mpr hne)
  obtain ⟨ρ, hρmem, hρnot⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (Nat.lt_of_mul_lt_mul_left hmul)
  refine ⟨ρ, hρmem, fun F hF => ?_⟩
  by_contra hge
  push Not at hge
  exact hρnot (Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_filter.mpr ⟨hρmem, hge⟩⟩)

end Generic

/-! ### Pigeonhole specialization on `bipartiteGraph (n + 1) n` -/

section Bipartite

variable {n : ℕ}

private theorem php_freeNeighbors_le {ρ₀ : PartialMatching (bipartiteGraph (n + 1) n)} {ℓ : ℕ}
    (hℓn : ℓ ≤ n) :
    ∀ ρ ∈ ρ₀.extensionsOfSize (n - ℓ), ∀ e ∈ ρ.freeEdges,
      (ρ.freeNeighbors e.1).card ≤ ℓ ∧ (ρ.freeNeighbors e.2).card ≤ ℓ + 1 := by
  intro ρ hρ ⟨u, v⟩ he
  have hsz := (PartialMatching.mem_extensionsOfSize_iff.mp hρ).2
  obtain ⟨hlt, hadj, -, -⟩ := PartialMatching.mem_freeEdges_iff.mp he
  obtain ⟨i, j, rfl, rfl⟩ := bipartiteGraph_lt_and_adj_iff.mp ⟨hlt, hadj⟩
  have hl := ρ.card_freeLeft_add_size
  have hr := ρ.card_freeRight_add_size
  rw [ρ.card_freeNeighbors_inl i, ρ.card_freeNeighbors_inr j]
  omega

private theorem php_freeEdges_le {ρ₀ : PartialMatching (bipartiteGraph (n + 1) n)} {ℓ : ℕ}
    (hℓn : ℓ ≤ n) :
    ∀ ρ ∈ ρ₀.extensionsOfSize (n - ℓ), ρ.freeEdges.card ≤ ℓ * (ℓ + 1) := by
  intro ρ hρ
  have hsz := (PartialMatching.mem_extensionsOfSize_iff.mp hρ).2
  have hl := ρ.card_freeLeft_add_size
  have hr := ρ.card_freeRight_add_size
  rw [ρ.card_freeEdges_bipartite, show ρ.freeLeft.card = ℓ + 1 by omega,
    show ρ.freeRight.card = ℓ by omega, mul_comm]

private theorem php_param_le {ρ₀ : PartialMatching (bipartiteGraph (n + 1) n)} {r ℓ : ℕ}
    (hparam : 32 * r * ℓ ^ 4 ≤ ρ₀.freeRight.card) :
    4 * r * ℓ * (ℓ + 1) * (ℓ * (ℓ + 1)) ≤ n - ℓ - ρ₀.size + 1 := by
  have hρr := ρ₀.card_freeRight_add_size
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  have h1 : ℓ * (ℓ + 1) ≤ 2 * ℓ ^ 2 := by nlinarith
  have h2 : (ℓ * (ℓ + 1)) ^ 2 ≤ 4 * ℓ ^ 4 :=
    (Nat.pow_le_pow_left h1 2).trans_eq (by ring)
  have h4 : 4 * r * ℓ * (ℓ + 1) * (ℓ * (ℓ + 1)) ≤ 16 * r * ℓ ^ 4 :=
    calc 4 * r * ℓ * (ℓ + 1) * (ℓ * (ℓ + 1))
        = 4 * r * (ℓ * (ℓ + 1)) ^ 2 := by ring
      _ ≤ 4 * r * (4 * ℓ ^ 4) := Nat.mul_le_mul_left _ h2
      _ = 16 * r * ℓ ^ 4 := by ring
  have hℓ16 : ℓ ≤ 16 * r * ℓ ^ 4 :=
    (le_self_pow₀ hℓ (by decide)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have h32 : 32 * r * ℓ ^ 4 = 2 * (16 * r * ℓ ^ 4) := by ring
  omega

/-- **Pigeonhole Switching Lemma (counting form)**: for any disjunction `F` of partial matchings in
`K_{n+1,n}` each of size `≤ r`, the number of `ℓ`-free-hole extensions `ρ` of `ρ₀` whose canonical
tree has height `≥ 2 * s` satisfies the Razborov switching bound. -/
theorem card_bad_canonTree_mul_pow_le {ρ₀ : PartialMatching (bipartiteGraph (n + 1) n)}
    {ℓ s r : ℕ} {F : List (PartialMatching (bipartiteGraph (n + 1) n))}
    (hF : ∀ π ∈ F, π.size ≤ r) :
    ((ρ₀.extensions n ℓ).filter fun ρ => 2 * s ≤ (canonTree F ρ).height).card *
        (ρ₀.freeRight.card - ℓ + 1) ^ s ≤
      (ρ₀.extensions n ℓ).card * (2 * r * (ℓ * (ℓ + 1)) ^ 2) ^ s := by
  by_cases hℓn : ℓ ≤ n
  · have hρr := ρ₀.card_freeRight_add_size
    rw [ρ₀.extensions_eq_extensionsOfSize hℓn,
      show ρ₀.freeRight.card - ℓ + 1 = n - ℓ - ρ₀.size + 1 by omega,
      show 2 * r * (ℓ * (ℓ + 1)) ^ 2 = 2 * r * ℓ * (ℓ + 1) * (ℓ * (ℓ + 1)) by ring]
    exact card_bad_canonTree_ofSize_mul_pow_le hF (php_freeNeighbors_le hℓn) (php_freeEdges_le hℓn)
  · rw [PartialMatching.extensions_eq_empty_of_lt (by omega)]
    simp

/-- Half-probability switching corollary for `K_{n+1,n}`: when `32 * r * ℓ ^ 4 ≤ ρ₀.freeRight.card`,
at most a `2 ^ (-s)` fraction of `ℓ`-free-hole extensions have canonical tree height `≥ 2 * s`. -/
theorem two_pow_mul_card_bad_le {ρ₀ : PartialMatching (bipartiteGraph (n + 1) n)} {ℓ s r : ℕ}
    {F : List (PartialMatching (bipartiteGraph (n + 1) n))}
    (hF : ∀ π ∈ F, π.size ≤ r) (hparam : 32 * r * ℓ ^ 4 ≤ ρ₀.freeRight.card) :
    2 ^ s * ((ρ₀.extensions n ℓ).filter fun ρ => 2 * s ≤ (canonTree F ρ).height).card ≤
      (ρ₀.extensions n ℓ).card := by
  by_cases hℓn : ℓ ≤ n
  · rw [ρ₀.extensions_eq_extensionsOfSize hℓn]
    exact two_pow_mul_card_bad_ofSize_le hF (php_freeNeighbors_le hℓn) (php_freeEdges_le hℓn)
      (php_param_le hparam)
  · rw [PartialMatching.extensions_eq_empty_of_lt (by omega)]
    simp

/-- **Union-bound existence of a good matching restriction** for `K_{n+1,n}`: for any family `ℱ`
of `< 2 ^ s` disjunctions of partial matchings of size `≤ r`, when `ℓ ≤ ρ₀.freeRight.card` and
`32 * r * ℓ ^ 4 ≤ ρ₀.freeRight.card`, there exists `ρ ∈ ρ₀.extensions n ℓ` making every `F ∈ ℱ`
have canonical tree height strictly less than `2 * s`. -/
theorem exists_extension_canonTree_height_lt {ρ₀ : PartialMatching (bipartiteGraph (n + 1) n)}
    {ℓ s r : ℕ} {ℱ : Finset (List (PartialMatching (bipartiteGraph (n + 1) n)))}
    (hℱwidth : ∀ F ∈ ℱ, ∀ π ∈ F, π.size ≤ r) (hℱcard : ℱ.card < 2 ^ s)
    (hℓ : ℓ ≤ ρ₀.freeRight.card) (hparam : 32 * r * ℓ ^ 4 ≤ ρ₀.freeRight.card) :
    ∃ ρ ∈ ρ₀.extensions n ℓ, ∀ F ∈ ℱ, (canonTree F ρ).height < 2 * s := by
  have hρr := ρ₀.card_freeRight_add_size
  have hℓn : ℓ ≤ n := by omega
  have hne : (ρ₀.extensionsOfSize (n - ℓ)).Nonempty := by
    rw [← ρ₀.extensions_eq_extensionsOfSize hℓn]
    exact PartialMatching.bipartite_extensions_nonempty (Nat.le_succ n) ρ₀ hℓ
  rw [ρ₀.extensions_eq_extensionsOfSize hℓn]
  exact exists_extensionOfSize_canonTree_height_lt hℱwidth hℱcard hne
    (php_freeNeighbors_le hℓn) (php_freeEdges_le hℓn) (php_param_le hparam)

end Bipartite

end Cslib.Logic.PL.PHP
