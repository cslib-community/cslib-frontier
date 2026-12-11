/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Antichain
public import Mathlib.Order.Defs.PartialOrder

import CslibFrontier.Foundations.Combinatorics.SetFamily.HiltonMilnerGreeneKleitmanAndBaranyai.SplitFlow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Greene–Kleitman (1976) & Dilworth (1950) Finite Poset Min-Max Duality

Pure-Mathlib, strictly zero-`Real` (`assert_not_exists Real`) proof of Greene–Kleitman (1976)
min-max duality for finite posets via Frank's (1980) split-DAG minimum-cost flow and potential
argument, together with its `k = 1` specialization to Dilworth's (1950) chain-partition theorem.

For every finite poset `P` and every `k : ℕ`, the maximum cardinality of a disjoint union of `k`
antichains equals the minimum over all chain partitions `𝒞` of `∑ C ∈ 𝒞, min C.card k`.

## Main definitions

* `Cslib.Combinatorics.ExtremalSetFamily.IsPosetChainPartition`: a partition of a finite poset `P`
  into pairwise-disjoint nonempty chains.
* `Cslib.Combinatorics.ExtremalSetFamily.IsKAntichainFamily`: a finset `U` expressible as the
  disjoint union of `k` antichains.

## Main results

* `Cslib.Combinatorics.ExtremalSetFamily.greene_kleitman_duality`: Greene–Kleitman finite poset
  min-max duality for every `k : ℕ`.
* `Cslib.Combinatorics.ExtremalSetFamily.dilworth_chainPartition_duality`: Dilworth's chain
  partition theorem (`k = 1`).

## Implementation notes

The proof builds on the split-DAG flow network in `SplitFlow`: a minimum-cost flow `f` has no
negative simple residual cycles, yielding finite shortest-path potentials `d : SplitV n → ℤ`.
Clamping `d` at `vIn` and `vOut` to `[0, k]` defines `U = {x | pOut x < pIn x}` and partitions
`U` into `k` antichains by `pIn x - 1`, while the active-vertex flow decomposes into disjoint
chains along which `(pIn x - pOut x)` telescopes to `k`.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.ExtremalSetFamily

open Finset
open scoped BigOperators

universe u

/-- A partition of a finite poset `P` into pairwise-disjoint nonempty chains. -/
structure IsPosetChainPartition {P : Type u} [Fintype P] [DecidableEq P] [PartialOrder P]
    (𝒞 : Finset (Finset P)) : Prop where
  /-- Every block in the partition is nonempty. -/
  nonempty : ∀ C ∈ 𝒞, C.Nonempty
  /-- Every block in the partition is a chain. -/
  isChain : ∀ C ∈ 𝒞, IsChain (· ≤ ·) (C : Set P)
  /-- Distinct blocks are pairwise disjoint. -/
  pairwiseDisjoint : (𝒞 : Set (Finset P)).PairwiseDisjoint id
  /-- The blocks cover the entire poset. -/
  biUnion_eq_univ : 𝒞.biUnion id = univ

/-- `U` is the disjoint union of `k` antichains in a poset `P`. -/
@[expose] def IsKAntichainFamily {P : Type u} [DecidableEq P] [PartialOrder P]
    (k : ℕ) (U : Finset P) : Prop :=
  ∃ A : Fin k → Finset P,
    (∀ j : Fin k, IsAntichain (· ≤ ·) (A j : Set P)) ∧
    Pairwise (fun j₁ j₂ => Disjoint (A j₁) (A j₂)) ∧
    univ.biUnion A = U

section GreeneKleitmanHelpers

open SplitDAG

private theorem card_inter_le_one_of_antichain_chain {P : Type u} [DecidableEq P] [PartialOrder P]
    {A C : Finset P} (hA : IsAntichain (· ≤ ·) (A : Set P)) (hC : IsChain (· ≤ ·) (C : Set P)) :
    (A ∩ C).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  have hx' := Finset.mem_inter.mp hx
  have hy' := Finset.mem_inter.mp hy
  by_contra hne
  rcases hC.total hx'.right hy'.right with hle | hle
  · exact hA hx'.left hy'.left hne hle
  · exact hA hy'.left hx'.left (Ne.symm hne) hle

private theorem greene_kleitman_weak {P : Type u} [Fintype P] [DecidableEq P] [PartialOrder P]
    {k : ℕ} {U : Finset P} {𝒞 : Finset (Finset P)}
    (hU : IsKAntichainFamily k U) (h𝒞 : IsPosetChainPartition 𝒞) :
    U.card ≤ ∑ C ∈ 𝒞, min C.card k := by
  obtain ⟨A, hA_anti, hA_disj, hA_union⟩ := hU
  have hU_eq : U.card = ∑ C ∈ 𝒞, (U ∩ C).card := by
    have hbi : 𝒞.biUnion (fun C => U ∩ C) = U := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, hx, _⟩
        exact hx
      · intro hx
        have hmem : x ∈ 𝒞.biUnion id := h𝒞.biUnion_eq_univ.symm ▸ Finset.mem_univ x
        obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hmem
        exact ⟨C, hC, hx, hxC⟩
    have hdisj : (𝒞 : Set (Finset P)).PairwiseDisjoint (fun C => U ∩ C) := by
      intro C₁ h₁ C₂ h₂ hne
      exact (h𝒞.pairwiseDisjoint h₁ h₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    conv_lhs => rw [← hbi]
    exact Finset.card_biUnion hdisj
  rw [hU_eq]
  refine Finset.sum_le_sum fun C hC => ?_
  refine le_min (Finset.card_le_card Finset.inter_subset_right) ?_
  have hUC : U ∩ C = univ.biUnion fun j : Fin k => A j ∩ C := by
    rw [← hA_union]
    ext x
    simp [and_comm]
  have hdisj' : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (fun j => A j ∩ C) := by
    intro j₁ _ j₂ _ hne
    exact (hA_disj hne).mono Finset.inter_subset_left Finset.inter_subset_left
  calc (U ∩ C).card
      = ∑ j : Fin k, (A j ∩ C).card := by rw [hUC, Finset.card_biUnion hdisj']
    _ ≤ ∑ _j : Fin k, 1 := Finset.sum_le_sum fun j _ =>
        card_inter_le_one_of_antichain_chain (hA_anti j) (h𝒞.isChain C hC)
    _ = k := by simp

private lemma eq_one_or_existsUnique_of_add_sum_eq_one {α : Type*} [Fintype α]
    {a : ℕ} {g : α → ℕ} (hsum : a + ∑ z : α, g z = 1) :
    (a = 1 ∧ ∀ z, g z = 0) ∨ (a = 0 ∧ ∃! z, g z = 1) := by
  classical
  by_cases ha1 : a = 1
  · left
    exact ⟨ha1, fun z => Finset.sum_eq_zero_iff.mp (by omega : ∑ w : α, g w = 0) z (mem_univ z)⟩
  · right
    obtain ⟨y, _, hy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ z : α, g z ≠ 0)
    have hy1 : g y = 1 := by
      have hle := Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (mem_univ y)
      omega
    refine ⟨by omega, y, hy1, fun z hz => ?_⟩
    by_contra hne
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := g)
      (Finset.subset_univ ({y, z} : Finset α)) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (Ne.symm hne)] at hle
    omega

/-- Telescoping sum along a nonempty list whose consecutive entries satisfy `pIn b = pOut a`. -/
private lemma list_telescope_diff {α : Type*} (pIn pOut : α → ℕ) :
    ∀ (L : List α) (hL : L ≠ []),
      (∀ e ∈ walkEdges L, pIn e.snd = pOut e.fst) →
      (L.map fun x => (pIn x : ℤ) - (pOut x : ℤ)).sum =
        (pIn (L.head hL) : ℤ) - (pOut (L.getLast hL) : ℤ) := by
  intro L
  induction L with
  | nil =>
    intro h
    exact absurd rfl h
  | cons a t ihL =>
    intro _ hst
    cases t with
    | nil => simp
    | cons b t' =>
      have hstep_ab : pIn b = pOut a := hst (a, b) (by simp [walkEdges])
      have ih' := ihL (List.cons_ne_nil _ _) (fun e he => hst e (by simp [walkEdges, he]))
      simp only [List.map_cons, List.sum_cons, List.head_cons,
        List.getLast_cons (List.cons_ne_nil _ _)] at ih' ⊢
      rw [ih', hstep_ab]
      ring

section ChainDecomposition

variable {n : ℕ} {lt : Fin n → Fin n → Prop}

/-- Forward chain construction from any active vertex `x` (`f.fV x = 1`) along unique `fE = 1`
edges until reaching a sink-incident vertex `f.fT = 1`. -/
private lemma build_fwd_chain [DecidableRel lt] (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (hirr : ∀ x, ¬ lt x x) (f : SplitFlow n lt) :
    ∀ (m : ℕ) (x : Fin n),
      (univ.filter fun y : Fin n => lt x y).card = m → f.fV x = 1 →
      ∃ (l : List (Fin n)) (hl : l ≠ []), l.Pairwise lt ∧ l.head hl = x ∧
        (∀ y ∈ l, f.fV y = 1) ∧ f.fT (l.getLast hl) = 1 ∧
        (∀ e ∈ walkEdges l, f.fE e.fst e.snd = 1) ∧
        (∀ y z : Fin n, y ∈ l → f.fE y z = 1 → z ∈ l) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x hm hv1
    rcases eq_one_or_existsUnique_of_add_sum_eq_one ((f.hcons_out x).trans hv1) with
      ⟨hT1, hno⟩ | ⟨_, y, hy1, hy_uniq⟩
    · refine ⟨[x], by simp, by simp, rfl, by simp [hv1], hT1, by simp [walkEdges], ?_⟩
      intro a b ha he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      rw [hno b] at he
      cases he
    · have hy_lt : lt x y := f.he_lt x y (by omega)
      have hy_v1 : f.fV y = 1 := by
        have h1 : f.fE x y ≤ ∑ z : Fin n, f.fE z y :=
          Finset.single_le_sum (f := fun z => f.fE z y) (fun _ _ => Nat.zero_le _) (mem_univ x)
        have hcons := f.hcons_in y
        have hvle := f.hv_le y
        omega
      obtain ⟨t, ht_ne, ht_pw, ht_head, ht_v1, ht_T1, ht_edges, ht_closed⟩ :=
        ih _ (hm ▸ card_filter_rel_lt_of_trans htrans hirr hy_lt) y rfl hy_v1
      refine ⟨x :: t, List.cons_ne_nil _ _, ?_, rfl, ?_, ?_, ?_, ?_⟩
      · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ht_pw⟩
        cases t with
        | nil => exact absurd rfl ht_ne
        | cons y' t' =>
          simp only [List.head_cons] at ht_head
          subst y'
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hy_lt
          · exact htrans x y z hy_lt (List.rel_of_pairwise_cons ht_pw hz')
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hv1
        · exact ht_v1 z hz'
      · rw [List.getLast_cons ht_ne]
        exact ht_T1
      · intro e he
        cases t with
        | nil => exact absurd rfl ht_ne
        | cons y' t' =>
          simp only [List.head_cons] at ht_head
          subst y'
          rcases List.mem_cons.mp he with rfl | he'
          · exact hy1
          · exact ht_edges e he'
      · intro a b ha he
        rcases List.mem_cons.mp ha with hax | ha'
        · rw [hax] at he
          have hb : b = y := hy_uniq b he
          subst b
          exact List.mem_cons_of_mem x (ht_head ▸ List.head_mem ht_ne)
        · exact List.mem_cons_of_mem x (ht_closed a b ha' he)

/-- Backward reachability from any active vertex `x` (`f.fV x = 1`) to a source-incident start
vertex `s` (`f.fS s = 1`) along `fE = 1` edges. -/
private lemma reach_chain_start [DecidableRel lt] (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (hirr : ∀ x, ¬ lt x x) (f : SplitFlow n lt) :
    ∀ (m : ℕ) (x : Fin n),
      (univ.filter fun z : Fin n => lt z x).card = m → f.fV x = 1 →
      ∃ s : Fin n, f.fS s = 1 ∧
        (s = x ∨ ∃ (l : List (Fin n)) (hl : l ≠ []),
          l.head hl = s ∧ l.getLast hl = x ∧ ∀ e ∈ walkEdges l, f.fE e.fst e.snd = 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x hm hv1
    rcases eq_one_or_existsUnique_of_add_sum_eq_one ((f.hcons_in x).trans hv1) with
      ⟨hS1, _⟩ | ⟨_, z, hz1, _⟩
    · exact ⟨x, hS1, Or.inl rfl⟩
    · have hz_lt : lt z x := f.he_lt z x (by omega)
      have hz_v1 : f.fV z = 1 := by
        have h1 : f.fE z x ≤ ∑ y : Fin n, f.fE z y :=
          Finset.single_le_sum (f := fun y => f.fE z y) (fun _ _ => Nat.zero_le _) (mem_univ x)
        have hcons := f.hcons_out z
        have hvle := f.hv_le z
        omega
      have hlt_card : (univ.filter fun w : Fin n => lt w z).card < m := by
        rw [← hm]
        exact card_filter_rel_lt_of_trans (R := fun a b => lt b a)
          (fun a b c hab hbc => htrans c b a hbc hab) hirr hz_lt
      obtain ⟨s, hs1, hpath⟩ := ih _ hlt_card z rfl hz_v1
      refine ⟨s, hs1, Or.inr ?_⟩
      rcases hpath with hsz | ⟨l, hl_ne, hl_head, hl_last, hl_edges⟩
      · exact ⟨[z, x], by simp, hsz.symm, rfl, by simp [walkEdges, hz1]⟩
      · refine ⟨l ++ [x], by simp, by simp [List.head_append_of_ne_nil hl_ne, hl_head],
          by simp, fun e he => ?_⟩
        have hl_eq : l = l.dropLast ++ [z] := by
          rw [← hl_last]
          exact (List.dropLast_append_getLast hl_ne).symm
        rw [hl_eq, List.append_assoc] at he
        have he' : e ∈ walkEdges (l.dropLast ++ [z]) ++ walkEdges [z, x] := by
          rwa [← walkEdges_append l.dropLast [x] z]
        rcases List.mem_append.mp he' with h1 | h2
        · exact hl_edges e (hl_eq.symm ▸ h1)
        · simp only [walkEdges, List.mem_singleton] at h2
          subst h2
          exact hz1

/-- Active-vertex chain extraction: every `fV x = 1` vertex belongs to a unique chain starting at
`fS = 1` and ending at `fT = 1`, along which `fE x_i x_{i+1} = 1`. -/
private lemma splitFlow_chain_decomposition (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (hirr : ∀ x, ¬ lt x x) (f : SplitFlow n lt) :
    ∃ (𝒞 : Finset (Finset (Fin n))) (starts : Finset (Fin n)),
      (∀ x, x ∈ starts ↔ f.fS x = 1) ∧
      (∀ C ∈ 𝒞, C.Nonempty ∧ IsChain (fun a b => lt a b ∨ a = b) (C : Set (Fin n))) ∧
      (𝒞 : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      𝒞.biUnion id = univ ∧
      (∀ C ∈ 𝒞,
        (∃ x : Fin n, C = {x} ∧ f.fV x = 0) ∨
        (∃ (l : List (Fin n)) (hl : l ≠ []), l.Nodup ∧ C = l.toFinset ∧
          (∀ x ∈ l, f.fV x = 1) ∧
          f.fS (l.head hl) = 1 ∧
          f.fT (l.getLast hl) = 1 ∧
          ∀ e ∈ walkEdges l, f.fE e.fst e.snd = 1)) := by
  classical
  -- Phase 1: Construct a maximal forward chain from each source-incident start vertex.
  have huniq_prev : ∀ x : Fin n, f.fV x = 1 →
      (f.fS x = 1 ∧ ∀ z, f.fE z x = 0) ∨ (f.fS x = 0 ∧ ∃! z, f.fE z x = 1) := fun x hv1 =>
    eq_one_or_existsUnique_of_add_sum_eq_one ((f.hcons_in x).trans hv1)
  let starts := univ.filter fun x : Fin n => f.fS x = 1
  have hbuild_start : ∀ s ∈ starts,
      ∃ (l : List (Fin n)) (hl : l ≠ []), l.Pairwise lt ∧ l.head hl = s ∧
        (∀ y ∈ l, f.fV y = 1) ∧ f.fT (l.getLast hl) = 1 ∧
        (∀ e ∈ walkEdges l, f.fE e.fst e.snd = 1) ∧
        (∀ y z : Fin n, y ∈ l → f.fE y z = 1 → z ∈ l) := fun s hs => by
    have hS1 : f.fS s = 1 := (Finset.mem_filter.mp hs).right
    have hv1 : f.fV s = 1 := by
      have hcons := f.hcons_in s
      have hvle := f.hv_le s
      omega
    exact build_fwd_chain htrans hirr f _ s rfl hv1
  choose chainL hL_ne hL_pw hL_head hL_v1 hL_T1 hL_edges hL_closed using hbuild_start
  let activeChains : Finset (Finset (Fin n)) :=
    starts.attach.image fun s => (chainL s.val s.property).toFinset
  let inactiveChains : Finset (Finset (Fin n)) :=
    (univ.filter fun x : Fin n => f.fV x = 0).image fun x => {x}
  let 𝒞 := activeChains ∪ inactiveChains
  -- Phase 2: Show active chains from distinct starts are disjoint by unique predecessors.
  have hchain_disj : ∀ s₁ (h₁ : s₁ ∈ starts) s₂ (h₂ : s₂ ∈ starts), s₁ ≠ s₂ →
      Disjoint (chainL s₁ h₁).toFinset (chainL s₂ h₂).toFinset := by
    intro s₁ h₁ s₂ h₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    have hpred_in : ∀ (u : Fin n) s (hs : s ∈ starts), u ∈ chainL s hs →
        u = s ∨ ∃ z ∈ chainL s hs, f.fE z u = 1 := fun u s hs hu => by
      cases hEq : chainL s hs with
      | nil => exact absurd hEq (hL_ne s hs)
      | cons a t =>
        have ha : a = s := by simpa [hEq] using hL_head s hs
        rw [hEq] at hu
        rcases List.mem_cons.mp hu with rfl | hut
        · exact Or.inl ha
        · right
          have hpred : ∀ (hd : Fin n) (tl : List (Fin n)), u ∈ tl →
              (∀ e ∈ walkEdges (hd :: tl), f.fE e.fst e.snd = 1) →
              ∃ z ∈ hd :: tl, f.fE z u = 1 := fun hd tl hutl hed => by
            induction tl generalizing hd with
            | nil => cases hutl
            | cons b tl' ihtl =>
              rcases List.mem_cons.mp hutl with rfl | hutl'
              · exact ⟨hd, List.mem_cons_self, hed (hd, u) (by simp [walkEdges])⟩
              · obtain ⟨z, hz_mem, hz1⟩ :=
                  ihtl b hutl' (fun e he => hed e (by simp [walkEdges, he]))
                exact ⟨z, List.mem_cons_of_mem hd hz_mem, hz1⟩
          obtain ⟨z, hz_mem, hz1⟩ := hpred a t hut (hEq ▸ hL_edges s hs)
          exact ⟨z, hEq.symm ▸ hz_mem, hz1⟩
    have hback : ∀ (m : ℕ) (u : Fin n),
        (univ.filter fun z : Fin n => lt z u).card = m →
        u ∈ chainL s₁ h₁ → u ∈ chainL s₂ h₂ → False := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro u hm hu₁ hu₂
        have hv1 : f.fV u = 1 := hL_v1 s₁ h₁ u hu₁
        have hno_in_of_start : ∀ {s : Fin n} (hs : s ∈ starts) {z : Fin n},
            u = s → f.fE z u = 1 → False := by
          intro s hs z hus hze
          have hS1 : f.fS u = 1 := by
            rw [hus]
            exact (Finset.mem_filter.mp hs).right
          rcases huniq_prev u hv1 with ⟨_, hno⟩ | ⟨hS0, _⟩
          · rw [hno z] at hze
            cases hze
          · omega
        rcases hpred_in u s₁ h₁ hu₁ with hus1 | ⟨z₁, hz₁_mem, hz₁_e⟩
        · rcases hpred_in u s₂ h₂ hu₂ with hus2 | ⟨z₂, _, hz₂_e⟩
          · exact hne (hus1.symm.trans hus2)
          · exact hno_in_of_start h₁ hus1 hz₂_e
        · rcases hpred_in u s₂ h₂ hu₂ with hus2 | ⟨z₂, hz₂_mem, hz₂_e⟩
          · exact hno_in_of_start h₂ hus2 hz₁_e
          · have hz_eq : z₁ = z₂ := by
              rcases huniq_prev u hv1 with ⟨_, hno⟩ | ⟨_, z₀, _, huniq⟩
              · rw [hno z₁] at hz₁_e
                cases hz₁_e
              · exact (huniq z₁ hz₁_e).trans (huniq z₂ hz₂_e).symm
            subst hz_eq
            have hlt_z : lt z₁ u := f.he_lt z₁ u (by omega)
            exact ih _ (hm ▸ card_filter_rel_lt_of_trans (R := flip lt)
              (fun a b c hab hbc => htrans c b a hbc hab) hirr hlt_z) z₁ rfl hz₁_mem hz₂_mem
    exact hback _ x rfl (List.mem_toFinset.mp hx₁) (List.mem_toFinset.mp hx₂)
  -- Phase 3: Verify chainhood, pairwise disjointness, coverage, and structure of `𝒞`.
  refine ⟨𝒞, starts, fun x => by simp [starts], ?_, ?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_union.mp hC with hact | hinact
    · obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hact
      have hs_in : s ∈ chainL s hs := by simpa only [hL_head s hs] using List.head_mem (hL_ne s hs)
      refine ⟨⟨s, List.mem_toFinset.mpr hs_in⟩, ?_⟩
      intro a ha b hb _
      have hcomp : ∀ (L : List (Fin n)), L.Pairwise lt → a ∈ L → b ∈ L →
          lt a b ∨ a = b ∨ lt b a := fun L hL haL hbL => by
        induction L with
        | nil => cases haL
        | cons x t ihL =>
          rcases List.mem_cons.mp haL with rfl | hat <;> rcases List.mem_cons.mp hbL with rfl | hbt
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (List.rel_of_pairwise_cons hL hbt)
          · exact Or.inr (Or.inr (List.rel_of_pairwise_cons hL hat))
          · exact ihL (List.Pairwise.of_cons hL) hat hbt
      rcases hcomp _ (hL_pw s hs) (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) with
        h1 | rfl | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl h2)
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hinact
      exact ⟨Finset.singleton_nonempty x, by simp [IsChain]⟩
  · have hact_inact : ∀ s (hs : s ∈ starts) x, f.fV x = 0 →
        Disjoint (chainL s hs).toFinset {x} := fun s hs x h0 =>
      Finset.disjoint_right.mpr fun y hy hy1 => by
        have h1 := hL_v1 s hs x (List.mem_toFinset.mp (Finset.mem_singleton.mp hy ▸ hy1))
        omega
    intro C₁ h₁ C₂ h₂ hne
    rcases Finset.mem_union.mp h₁ with ha₁ | hi₁ <;> rcases Finset.mem_union.mp h₂ with ha₂ | hi₂
    · obtain ⟨⟨s₁, hs₁⟩, _, rfl⟩ := Finset.mem_image.mp ha₁
      obtain ⟨⟨s₂, hs₂⟩, _, rfl⟩ := Finset.mem_image.mp ha₂
      exact hchain_disj s₁ hs₁ s₂ hs₂ fun h => hne (by subst h; rfl)
    · obtain ⟨⟨s₁, hs₁⟩, _, rfl⟩ := Finset.mem_image.mp ha₁
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi₂
      exact hact_inact s₁ hs₁ x (Finset.mem_filter.mp hx).right
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi₁
      obtain ⟨⟨s₂, hs₂⟩, _, rfl⟩ := Finset.mem_image.mp ha₂
      exact (hact_inact s₂ hs₂ x (Finset.mem_filter.mp hx).right).symm
    · obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hi₁
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hi₂
      exact Finset.disjoint_singleton.mpr fun h => hne (h ▸ rfl)
  · ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    by_cases hv0 : f.fV x = 0
    · exact ⟨{x}, Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩, rfl⟩), Finset.mem_singleton_self x⟩
    · have hv1 : f.fV x = 1 := by
        have hvle := f.hv_le x
        omega
      obtain ⟨s, hs1, hpath⟩ := reach_chain_start htrans hirr f _ x rfl hv1
      have hs_mem : s ∈ starts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1⟩
      refine ⟨(chainL s hs_mem).toFinset, Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨s, hs_mem⟩, Finset.mem_attach _ _, rfl⟩),
        List.mem_toFinset.mpr ?_⟩
      have hs_in : s ∈ chainL s hs_mem := by
        simpa only [hL_head s hs_mem] using List.head_mem (hL_ne s hs_mem)
      rcases hpath with rfl | ⟨l, hl_ne, hl_head, hl_last, hl_edges⟩
      · exact hs_in
      · have hmem_all : ∀ (L : List (Fin n)) (hL : L ≠ []), L.head hL ∈ chainL s hs_mem →
            (∀ e ∈ walkEdges L, f.fE e.fst e.snd = 1) → L.getLast hL ∈ chainL s hs_mem := by
          intro L
          induction L with
          | nil =>
            intro h
            exact absurd rfl h
          | cons a t ihL =>
            intro _ ha hed
            cases t with
            | nil => exact ha
            | cons b t' =>
              have hb : b ∈ chainL s hs_mem :=
                hL_closed s hs_mem a b ha (hed (a, b) (by simp [walkEdges]))
              exact ihL (List.cons_ne_nil _ _) hb (fun e he => hed e (by simp [walkEdges, he]))
        rw [← hl_last]
        exact hmem_all l hl_ne (hl_head.symm ▸ hs_in) hl_edges
  · intro C hC
    rcases Finset.mem_union.mp hC with hact | hinact
    · obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hact
      right
      have hnd : (chainL s hs).Nodup :=
        List.Pairwise.imp (R := lt) (S := (· ≠ ·)) (fun hlt hab => hirr _ (hab ▸ hlt)) (hL_pw s hs)
      have hS_head : f.fS ((chainL s hs).head (hL_ne s hs)) = 1 := by
        rw [hL_head s hs]
        exact (Finset.mem_filter.mp hs).right
      exact ⟨chainL s hs, hL_ne s hs, hnd, rfl, hL_v1 s hs, hS_head, hL_T1 s hs, hL_edges s hs⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hinact
      exact Or.inl ⟨x, rfl, (Finset.mem_filter.mp hx).right⟩

/-- Existence of a global minimum-cost `SplitFlow` on `(Fin n, lt)`. -/
private lemma exists_min_cost_splitFlow (k : ℕ) :
    ∃ f : SplitFlow n lt, ∀ f' : SplitFlow n lt, f.cost k ≤ f'.cost k := by
  classical
  let Table := (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin n → Fin 2)
  let valid (t : Table) : Prop :=
    (∀ x y, 0 < (t.snd.snd.snd x y).val → lt x y) ∧
    (∀ x, (t.fst x).val + ∑ z : Fin n, (t.snd.snd.snd z x).val = (t.snd.snd.fst x).val) ∧
    (∀ x, (t.snd.fst x).val + ∑ y : Fin n, (t.snd.snd.snd x y).val = (t.snd.snd.fst x).val)
  let toFlow (t : Table) (ht : valid t) : SplitFlow n lt :=
    { fS := fun x => (t.fst x).val
      fT := fun x => (t.snd.fst x).val
      fV := fun x => (t.snd.snd.fst x).val
      fE := fun x y => (t.snd.snd.snd x y).val
      hv_le := fun x => Nat.le_of_lt_succ (t.snd.snd.fst x).isLt
      he_lt := ht.left
      hcons_in := ht.right.left
      hcons_out := ht.right.right }
  let ofFlow (f : SplitFlow n lt) : Table :=
    (fun x => ⟨f.fS x, Nat.lt_succ_of_le (f.fS_le_one x)⟩,
     fun x => ⟨f.fT x, Nat.lt_succ_of_le (f.fT_le_one x)⟩,
     fun x => ⟨f.fV x, Nat.lt_succ_of_le (f.hv_le x)⟩,
     fun x y => ⟨f.fE x y, Nat.lt_succ_of_le (f.fE_le_one x y)⟩)
  have hofFlow_valid : ∀ f : SplitFlow n lt, valid (ofFlow f) := fun f =>
    ⟨f.he_lt, f.hcons_in, f.hcons_out⟩
  let costT (t : Table) : ℤ :=
    (k : ℤ) * (∑ x : Fin n, ((t.fst x).val : ℤ)) - ∑ x : Fin n, ((t.snd.snd.fst x).val : ℤ)
  let zeroFlow : SplitFlow n lt :=
    { fS := fun _ => 0, fT := fun _ => 0, fV := fun _ => 0, fE := fun _ _ => 0
      hv_le := fun _ => by decide, he_lt := fun _ _ h => absurd h (by decide)
      hcons_in := fun _ => by simp, hcons_out := fun _ => by simp }
  let validSet : Finset Table := univ.filter valid
  have hvalid_ne : validSet.Nonempty :=
    ⟨ofFlow zeroFlow, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hofFlow_valid zeroFlow⟩⟩
  obtain ⟨t0, ht0_mem, ht0_min⟩ := validSet.exists_min_image costT hvalid_ne
  refine ⟨toFlow t0 (Finset.mem_filter.mp ht0_mem).right, fun f' => ?_⟩
  have h1 := ht0_min (ofFlow f')
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hofFlow_valid f'⟩)
  simpa [costT, SplitFlow.cost, toFlow, ofFlow] using h1

/-- Shortest-path potential `d : SplitV n → ℤ` in a residual graph with no negative simple cycles,
satisfying `d vS = d vT = 0` and the triangle inequality on every residual arc. -/
private lemma exists_shortest_walk_potential [DecidableRel lt] {k : ℕ}
    (htrans : ∀ a b c, lt a b → lt b c → lt a c) (hirr : ∀ x, ¬ lt x x)
    (f : SplitFlow n lt)
    (hno_neg : ∀ (v : SplitV n) (l : List (SplitV n)),
      IsResWalk k f (v :: l ++ [v]) → (v :: l).Nodup → 0 ≤ walkWt k f (v :: l ++ [v])) :
    ∃ d : SplitV n → ℤ,
      d vS = 0 ∧ d vT = 0 ∧
      ∀ u w : SplitV n, ∀ wt : ℤ, resWt k f u w = some wt → d w ≤ d u + wt := by
  classical
  let Nv : ℕ := Fintype.card (SplitV n)
  let simpleWalks (u : SplitV n) : Set ℤ :=
    {c : ℤ | ∃ w : List (SplitV n), w.Nodup ∧ IsResWalk k f w ∧
      w.head? = some vS ∧ w.getLast? = some u ∧ walkWt k f w = c}
  -- All nodup walks have length `≤ Nv`, so `simpleWalks u` achieves its minimum.
  have hsw_fin_ne : ∀ u : SplitV n, ∃ c : ℤ, c ∈ simpleWalks u ∧ ∀ c' ∈ simpleWalks u, c ≤ c' := by
    intro u
    let Widx := Σ L : Fin (Nv + 1), Fin L.val → SplitV n
    let toList (p : Widx) : List (SplitV n) := List.ofFn p.snd
    let good : Finset Widx := univ.filter fun p =>
      (toList p).Nodup ∧ IsResWalk k f (toList p) ∧
        (toList p).head? = some vS ∧ (toList p).getLast? = some u
    have hgood_ne : good.Nonempty := by
      obtain ⟨w₀, hw₀_ok, hw₀_h, hw₀_l⟩ := exists_resWalk_from_vS htrans hirr (k := k) f u
      obtain ⟨w, hw_nd, hw_ok, hw_h, hw_l, _⟩ :=
        exists_nodup_walk_le hno_neg w₀.length w₀ le_rfl hw₀_ok
      -- Nodup walks have length at most `Nv = |SplitV n|`.
      have hw_len : w.length ≤ Nv :=
        (List.toFinset_card_of_nodup hw_nd).symm.trans_le (Finset.card_le_univ _)
      let p : Widx := ⟨⟨w.length, Nat.lt_succ_of_le hw_len⟩, fun i => w[i.val]⟩
      have htl : toList p = w := List.ofFn_getElem
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [htl]
      exact ⟨hw_nd, hw_ok, hw_h.trans hw₀_h, hw_l.trans hw₀_l⟩
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := good.exists_min_image (fun p => walkWt k f (toList p)) hgood_ne
    obtain ⟨hnd0, hok0, hh0, hl0⟩ := (Finset.mem_filter.mp hp₀_mem).right
    refine ⟨walkWt k f (toList p₀), ⟨toList p₀, hnd0, hok0, hh0, hl0, rfl⟩, ?_⟩
    rintro c' ⟨w, hw_nd, hw_ok, hw_h, hw_l, rfl⟩
    have hw_len : w.length ≤ Nv :=
      (List.toFinset_card_of_nodup hw_nd).symm.trans_le (Finset.card_le_univ _)
    let p : Widx := ⟨⟨w.length, Nat.lt_succ_of_le hw_len⟩, fun i => w[i.val]⟩
    have htl : toList p = w := List.ofFn_getElem
    have hp_mem : p ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [htl]
      exact ⟨hw_nd, hw_ok, hw_h, hw_l⟩⟩
    simpa [htl] using hp₀_min p hp_mem
  choose d hd_mem hd_min using hsw_fin_ne
  -- Triangle inequality: appending a residual edge and excising cycles cannot increase cost.
  have hd_le : ∀ u w : SplitV n, ∀ wt : ℤ, resWt k f u w = some wt → d w ≤ d u + wt := by
    intro u w wt hwt
    obtain ⟨wl, _, hwl_ok, hwl_h, hwl_l, hwl_wt⟩ := hd_mem u
    have hwl_ne : wl ≠ [] := fun h => by simp [h] at hwl_h
    have hwl_eq : wl = wl.dropLast ++ [u] := by
      have hlast : wl.getLast hwl_ne = u := by
        rw [List.getLast?_eq_some_getLast hwl_ne, Option.some.injEq] at hwl_l
        exact hwl_l
      rw [← hlast]
      exact (List.dropLast_append_getLast hwl_ne).symm
    let wl' := wl.dropLast ++ [u, w]
    have hwl'_ok : IsResWalk k f wl' := by
      rw [hwl_eq] at hwl_ok
      exact (isResWalk_append k f wl.dropLast [w] u).mpr
        ⟨hwl_ok, ⟨by simp [hwt], trivial⟩⟩
    have hwl'_wt : walkWt k f wl' = d u + wt := by
      rw [walkWt_append, ← hwl_eq, hwl_wt]
      simp [walkWt, hwt]
    have hwl'_h : wl'.head? = some vS := by
      rw [hwl_eq] at hwl_h
      cases hdl : wl.dropLast with
      | nil =>
        simp only [hdl, List.nil_append, List.head?_cons] at hwl_h
        simp only [wl', hdl, List.nil_append, List.head?_cons, hwl_h]
      | cons a t =>
        simp only [hdl, List.cons_append, List.head?_cons] at hwl_h
        simp only [wl', hdl, List.cons_append, List.head?_cons, hwl_h]
    have hwl'_l : wl'.getLast? = some w := by simp [wl']
    obtain ⟨w', hw'_nd, hw'_ok, hw'_h, hw'_l, hw'_wt⟩ :=
      exists_nodup_walk_le hno_neg wl'.length wl' le_rfl hwl'_ok
    have hmem : walkWt k f w' ∈ simpleWalks w :=
      ⟨w', hw'_nd, hw'_ok, hw'_h.trans hwl'_h, hw'_l.trans hwl'_l, rfl⟩
    exact (hd_min w _ hmem).trans (hw'_wt.trans hwl'_wt.le)
  -- Normalize the potential: `d vS = 0` (no negative cycles) and `d vT = 0` (`vS ↔ vT` arcs).
  have hdS_eq : d vS = 0 := by
    have hle : d vS ≤ 0 := hd_min vS 0 ⟨[vS], by simp, trivial, rfl, rfl, rfl⟩
    obtain ⟨wl, hnd, hok, hh, hl, hwt⟩ := hd_mem vS
    have hge : 0 ≤ d vS := by
      cases wl with
      | nil => exact absurd hok id
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        cases t with
        | nil =>
          simp [walkWt] at hwt
          omega
        | cons b t' =>
          have hlast_eq : (vS :: b :: t').getLast (List.cons_ne_nil _ _) = vS := by
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at hl
            exact hl
          have hmem : vS ∈ b :: t' := hlast_eq ▸ List.getLast_mem (List.cons_ne_nil _ _)
          exact absurd hmem (List.nodup_cons.mp hnd).left
    omega
  have hdT_eq : d vT = 0 := by
    have h1 := hd_le vS vT 0 (by simp [resWt, vS, vT])
    have h2 := hd_le vT vS 0 (by simp [resWt, vS, vT])
    omega
  exact ⟨d, hdS_eq, hdT_eq, hd_le⟩

private lemma greene_kleitman_strong_pos {k : ℕ} (hk : 1 ≤ k)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c) (hirr : ∀ x, ¬ lt x x) :
    ∃ (A : Fin k → Finset (Fin n)) (𝒞 : Finset (Finset (Fin n))),
      (∀ j, ∀ x ∈ A j, ∀ y ∈ A j, ¬ lt x y) ∧
      Pairwise (fun j₁ j₂ => Disjoint (A j₁) (A j₂)) ∧
      (∀ C ∈ 𝒞, C.Nonempty ∧ IsChain (fun a b => lt a b ∨ a = b) (C : Set (Fin n))) ∧
      (𝒞 : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      𝒞.biUnion id = univ ∧
      ∑ C ∈ 𝒞, min C.card k ≤ (univ.biUnion A).card := by
  classical
  -- Phase 1: Choose a minimum-cost split flow and its shortest-path potential `d`.
  obtain ⟨f, hf_min⟩ := exists_min_cost_splitFlow (lt := lt) k
  have hno_neg : ∀ (v : SplitV n) (l : List (SplitV n)),
      IsResWalk k f (v :: l ++ [v]) → (v :: l).Nodup → 0 ≤ walkWt k f (v :: l ++ [v]) := by
    intro v l hw hnd
    obtain ⟨f', hf'_cost⟩ := exists_flow_cost_add_of_simple_cycle hirr f hw hnd
    have hle := hf_min f'
    linarith
  obtain ⟨d, hdS_eq, hdT_eq, hd_le⟩ := exists_shortest_walk_potential htrans hirr f hno_neg
  -- Phase 2: Clamp potentials to `[0, k]` and extract the `k` antichains `A`.
  let pIn (x : Fin n) : ℕ := (max 0 (d (vIn x))).toNat
  let pOut (x : Fin n) : ℕ := (min (k : ℤ) (d (vOut x))).toNat
  have hdIn_le : ∀ x, d (vIn x) ≤ k := fun x => by
    have h := hd_le vS (vIn x) k (by simp [resWt, vS, vIn])
    omega
  have hdOut_ge : ∀ x, 0 ≤ d (vOut x) := fun x => by
    have h := hd_le (vOut x) vT 0 (by simp [resWt, vOut, vT])
    omega
  have hpIn_le : ∀ x, pIn x ≤ k := fun x => by
    dsimp only [pIn]
    have h := hdIn_le x
    omega
  have hp_mono : ∀ x y : Fin n, lt x y → pIn y ≤ pOut x := fun x y hxy => by
    have hne : x ≠ y := fun h => hirr x (h ▸ hxy)
    have hle := hd_le (vOut x) (vIn y) 0 (by simp [resWt, vOut, vIn, hne, hxy])
    have h1 := hdIn_le y
    have h2 := hdOut_ge x
    dsimp only [pIn, pOut]
    omega
  let U : Finset (Fin n) := univ.filter fun x => pOut x < pIn x
  let A : Fin k → Finset (Fin n) := fun j => U.filter fun x => pIn x - 1 = j.val
  have hA_anti : ∀ j : Fin k, ∀ x ∈ A j, ∀ y ∈ A j, ¬ lt x y := fun j x hx y hy hxy => by
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    have hxU : pOut x < pIn x := (Finset.mem_filter.mp hx'.left).right
    have hyU : pOut y < pIn y := (Finset.mem_filter.mp hy'.left).right
    have hmono := hp_mono x y hxy
    omega
  have hA_disj : Pairwise fun j₁ j₂ => Disjoint (A j₁) (A j₂) := fun j₁ j₂ hne =>
    Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne (Fin.ext
      ((Finset.mem_filter.mp hx₁).right.symm.trans (Finset.mem_filter.mp hx₂).right))
  have hA_union : univ.biUnion A = U := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, A, Finset.mem_filter]
    constructor
    · rintro ⟨_, hxU, _⟩
      exact hxU
    · intro hxU
      have hltU : pOut x < pIn x := (Finset.mem_filter.mp hxU).right
      have hleK := hpIn_le x
      exact ⟨⟨pIn x - 1, by omega⟩, hxU, rfl⟩
  -- Phase 3: Extract the chain partition `𝒞` of `f` and verify `min C.card k ≤ (U ∩ C).card`.
  obtain ⟨𝒞, _, _, h𝒞_ch, h𝒞_disj, h𝒞_cover, h𝒞_struct⟩ :=
    splitFlow_chain_decomposition htrans hirr f
  have hU_ge : ∑ C ∈ 𝒞, min C.card k ≤ U.card := by
    have hU_eq : U.card = ∑ C ∈ 𝒞, (U ∩ C).card := by
      have hbi : 𝒞.biUnion (fun C => U ∩ C) = U := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · rintro ⟨_, _, hx, _⟩
          exact hx
        · intro hx
          obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp (h𝒞_cover.symm ▸ Finset.mem_univ x)
          exact ⟨C, hC, hx, hxC⟩
      have hdj : (𝒞 : Set (Finset (Fin n))).PairwiseDisjoint (fun C => U ∩ C) :=
        fun C₁ h₁ C₂ h₂ h =>
        (h𝒞_disj h₁ h₂ h).mono Finset.inter_subset_right Finset.inter_subset_right
      conv_lhs => rw [← hbi]
      exact Finset.card_biUnion hdj
    rw [hU_eq]
    refine Finset.sum_le_sum fun C hC => ?_
    rcases h𝒞_struct C hC with ⟨x, rfl, hv0⟩ | ⟨l, hne, hnd, rfl, hv1, hS1, hT1, hedges⟩
    · have hgap := hd_le (vIn x) (vOut x) (-1) (by simp [resWt, vIn, vOut, hv0])
      have h1 := hdIn_le x
      have h2 := hdOut_ge x
      have hxU_lt : pOut x < pIn x := by
        dsimp only [pIn, pOut]
        omega
      have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxU_lt⟩
      have hcap_x : U ∩ {x} = {x} := by
        ext y
        simp [hxU]
      rw [hcap_x, Finset.card_singleton]
      exact min_le_left _ _
    · -- Active chain `l`: telescoping `(pIn x : ℤ) - (pOut x : ℤ)` along `l` equals `k`.
      have hpIn_head : pIn (l.head hne) = k := by
        have h1 := hd_le (vIn (l.head hne)) vS (-(k : ℤ)) (by simp [resWt, vIn, vS, hS1])
        have h2 := hdIn_le (l.head hne)
        dsimp only [pIn]
        omega
      have hpOut_last : pOut (l.getLast hne) = 0 := by
        have h1 := hd_le vT (vOut (l.getLast hne)) 0 (by simp [resWt, vT, vOut, hT1])
        have h2 := hdOut_ge (l.getLast hne)
        dsimp only [pOut]
        omega
      have hp_step : ∀ e ∈ walkEdges l, pIn e.snd = pOut e.fst := fun e he => by
        have he1 := hedges e he
        have hlt_e : lt e.fst e.snd := f.he_lt e.fst e.snd (by omega)
        have hne_e : e.fst ≠ e.snd := fun h => hirr e.fst (h ▸ hlt_e)
        have h1 := hd_le (vOut e.fst) (vIn e.snd) 0 (by simp [resWt, vOut, vIn, hne_e, hlt_e])
        have h2 := hd_le (vIn e.snd) (vOut e.fst) 0 (by simp [resWt, vIn, vOut, Ne.symm hne_e, he1])
        have h3 := hdIn_le e.snd
        have h4 := hdOut_ge e.fst
        dsimp only [pIn, pOut]
        omega
      have hp_diff_le : ∀ x ∈ l, (pIn x : ℤ) - (pOut x : ℤ) ≤ 1 := fun x hx => by
        have h1 := hd_le (vOut x) (vIn x) 1 (by simp [resWt, vOut, vIn, hv1 x hx])
        have h2 := hdIn_le x
        have h3 := hdOut_ge x
        dsimp only [pIn, pOut]
        omega
      have hsum_eq_k : ∑ x ∈ l.toFinset, ((pIn x : ℤ) - (pOut x : ℤ)) = (k : ℤ) := by
        rw [List.sum_toFinset _ hnd, list_telescope_diff pIn pOut l hne hp_step, hpIn_head,
          hpOut_last]
        simp
      have hsum_le_card : ∑ x ∈ l.toFinset, ((pIn x : ℤ) - (pOut x : ℤ)) ≤
          ((U ∩ l.toFinset).card : ℤ) := by
        have hcard_sum : ((U ∩ l.toFinset).card : ℤ) =
            ∑ x ∈ l.toFinset, if x ∈ U then (1 : ℤ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2
          ext x
          simp [and_comm]
        rw [hcard_sum]
        refine Finset.sum_le_sum fun x hx => ?_
        have hxl : x ∈ l := List.mem_toFinset.mp hx
        have h1 := hp_diff_le x hxl
        by_cases hxU : x ∈ U
        · simp [hxU, h1]
        · simp only [hxU, ↓reduceIte]
          have hge : pIn x ≤ pOut x := by
            by_contra hlt'
            exact hxU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          omega
      have hk_le : k ≤ (U ∩ l.toFinset).card := by omega
      exact (min_le_right _ _).trans hk_le
  exact ⟨A, 𝒞, hA_anti, hA_disj, h𝒞_ch, h𝒞_disj, h𝒞_cover, hA_union.symm ▸ hU_ge⟩

end ChainDecomposition

end GreeneKleitmanHelpers

/-- **Greene–Kleitman (1976) Finite Poset Min-Max Duality:** for every finite poset `P` and every
`k : ℕ`, the maximum size of a union of `k` antichains equals the minimum over all chain partitions
`𝒞` of `∑ C ∈ 𝒞, min C.card k`. -/
theorem greene_kleitman_duality (P : Type u) [Fintype P] [DecidableEq P] [PartialOrder P]
    (k : ℕ) :
    (∀ (U : Finset P) (𝒞 : Finset (Finset P)),
      IsKAntichainFamily k U → IsPosetChainPartition 𝒞 →
        U.card ≤ ∑ C ∈ 𝒞, min C.card k) ∧
    (∃ (U : Finset P) (𝒞 : Finset (Finset P)),
      IsKAntichainFamily k U ∧ IsPosetChainPartition 𝒞 ∧
      U.card = ∑ C ∈ 𝒞, min C.card k) := by
  classical
  refine ⟨fun U 𝒞 hU h𝒞 => greene_kleitman_weak hU h𝒞, ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨∅, univ.image fun x : P => ({x} : Finset P),
      ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, by simp⟩,
      ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro C hC
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
      exact Finset.singleton_nonempty x
    · intro C hC
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
      simp [IsChain]
    · intro C₁ h₁ C₂ h₂ hne
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp h₂
      exact Finset.disjoint_singleton.mpr fun h => hne (h ▸ rfl)
    · ext x
      simp
    · simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    let n := Fintype.card P
    let e : P ≃ Fin n := Fintype.equivFin P
    let lt : Fin n → Fin n → Prop := fun a b => e.symm a < e.symm b
    obtain ⟨A, 𝒞, hA_anti, hA_disj, h𝒞_ch, h𝒞_disj, h𝒞_cover, hge⟩ :=
      greene_kleitman_strong_pos (lt := lt) hk1 (fun _ _ _ => lt_trans) (fun _ => lt_irrefl _)
    let A' : Fin k → Finset P := fun j => (A j).map e.symm.toEmbedding
    let U' : Finset P := univ.biUnion A'
    let 𝒞' : Finset (Finset P) := 𝒞.image fun C => C.map e.symm.toEmbedding
    have hU' : IsKAntichainFamily k U' := by
      refine ⟨A', fun j => ?_, fun j₁ j₂ hne => ?_, rfl⟩
      · intro x hx y hy hne hle
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
        have hlt' : e.symm a < e.symm b := lt_of_le_of_ne hle hne
        exact hA_anti j a ha b hb hlt'
      · refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp h2
        exact Finset.disjoint_left.mp (hA_disj hne) ha (e.symm.injective hab.symm ▸ hb)
    have h𝒞' : IsPosetChainPartition 𝒞' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro C' hC'
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
        exact (h𝒞_ch C hC).left.map
      · intro C' hC'
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
        obtain ⟨_, hCch⟩ := h𝒞_ch C hC
        intro x hx y hy _
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
        by_cases hab : a = b
        · exact Or.inl (hab ▸ le_rfl)
        · rcases hCch ha hb hab with (h1 | h1) | (h2 | h2)
          · exact Or.inl (le_of_lt h1)
          · exact Or.inl (h1 ▸ le_rfl)
          · exact Or.inr (le_of_lt h2)
          · exact Or.inr (h2 ▸ le_rfl)
      · intro C₁' h₁ C₂' h₂ hne
        obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp h₂
        refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx₁
        obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hx₂
        exact Finset.disjoint_left.mp (h𝒞_disj hC₁ hC₂ fun h => hne (h ▸ rfl)) ha
          (e.symm.injective hab.symm ▸ hb)
      · ext x
        simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, 𝒞', Finset.mem_image]
        obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp (h𝒞_cover.symm ▸ Finset.mem_univ (e x))
        exact ⟨C.map e.symm.toEmbedding, ⟨C, hC, rfl⟩,
          Finset.mem_map.mpr ⟨e x, hxC, e.symm_apply_apply x⟩⟩
    have hU'_card : U'.card = (univ.biUnion A).card := by
      have heq : U' = (univ.biUnion A).map e.symm.toEmbedding := by
        ext x
        simp [U', A']
      rw [heq, Finset.card_map]
    have hsum_eq : ∑ C' ∈ 𝒞', min C'.card k = ∑ C ∈ 𝒞, min C.card k := by
      rw [Finset.sum_image (fun C₁ _ C₂ _ h => Finset.map_injective _ h)]
      exact Finset.sum_congr rfl fun C _ => by rw [Finset.card_map]
    refine ⟨U', 𝒞', hU', h𝒞', le_antisymm (greene_kleitman_weak hU' h𝒞') ?_⟩
    rw [hU'_card, hsum_eq]
    exact hge

/-- **Dilworth's (1950) Chain-Partition Duality** (`k = 1` specialization of
`greene_kleitman_duality`): the maximum cardinality of an antichain in a finite poset `P` equals
the minimum number of nonempty chains partitioning `P`. -/
theorem dilworth_chainPartition_duality (P : Type u) [Fintype P] [DecidableEq P]
    [PartialOrder P] :
    (∀ (A : Finset P) (𝒞 : Finset (Finset P)),
      IsAntichain (· ≤ ·) (A : Set P) → IsPosetChainPartition 𝒞 → A.card ≤ 𝒞.card) ∧
    (∃ (A : Finset P) (𝒞 : Finset (Finset P)),
      IsAntichain (· ≤ ·) (A : Set P) ∧ IsPosetChainPartition 𝒞 ∧ A.card = 𝒞.card) := by
  have hGK := greene_kleitman_duality P 1
  have hsum_one : ∀ 𝒞 : Finset (Finset P), IsPosetChainPartition 𝒞 →
      ∑ C ∈ 𝒞, min C.card 1 = 𝒞.card := fun 𝒞 h𝒞 => by
    calc ∑ C ∈ 𝒞, min C.card 1
        = ∑ _C ∈ 𝒞, 1 := Finset.sum_congr rfl fun C hC =>
            min_eq_right (Finset.card_pos.mpr (h𝒞.nonempty C hC))
      _ = 𝒞.card := by simp
  constructor
  · intro A 𝒞 hA h𝒞
    have h1 : IsKAntichainFamily 1 A :=
      ⟨fun _ => A, fun _ => hA, fun i j h => absurd (Subsingleton.elim i j) h, by simp⟩
    have hle := hGK.left A 𝒞 h1 h𝒞
    rwa [hsum_one 𝒞 h𝒞] at hle
  · obtain ⟨U, 𝒞, ⟨A, hA_anti, _, hA_union⟩, h𝒞, heq⟩ := hGK.right
    have hAU : A 0 = U := by simpa using hA_union
    exact ⟨U, 𝒞, hAU ▸ hA_anti 0, h𝒞, heq.trans (hsum_one 𝒞 h𝒞)⟩

end Cslib.Combinatorics.ExtremalSetFamily
