/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Antichain
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greene–Kleitman Duality, Hilton–Milner, Katona, Skew Bollobás, and Baranyai

Pure-Mathlib, strictly zero-`Real` (`assert_not_exists Real`) development of four foundational
theorems of extremal poset, set-family, and hypergraph combinatorics:

1. **Greene–Kleitman (1976) & Dilworth (1950) finite poset duality** (`greene_kleitman_duality`,
   `dilworth_chainPartition_duality`): Frank's (1980) split-DAG minimum-cost flow and potential
   proof of `max |⋃_{j < k} A_j| = min_𝒞 ∑_{C ∈ 𝒞} min(|C|, k)` for every finite poset `P` and
   every `k : ℕ`, specializing at `k = 1` to Dilworth's chain-partition duality (complementing
   `CslibFrontier/Algorithms/Lean/MaxFlow/Dilworth.lean` and the dual
   `CslibFrontier/Foundations/Order/Mirsky.lean`).
2. **Erdős–Ko–Rado star rigidity, Cross-Intersecting & Hilton–Milner (1967), & Katona (1964)**
   (`erdos_ko_rado_card_le`, `cross_intersecting_hilton_milner`,
   `hilton_milner_card_le_and_attained`, `erdos_ko_rado_eq_iff_isStar_and_two_mul_counterexample`,
   `katona_shadow_binomial_ratio_le`, `katona_shadow_card_le`, `katona_t_intersecting_theorem`):
   Katona's circle proof of EKR, left-shifting proofs of Frankl–Tokushige cross-intersecting and
   Hilton–Milner bounds, star rigidity for `2 * k + 1 ≤ n` vs. non-star equality at `n = 2 * k`,
   Katona's (1964, Theorem 2) exact binomial-ratio `t`-intersecting shadow theorem for all
   `k - t ≤ ℓ ≤ k` (and its unweighted shadow corollary), and Katona's (1964, Theorem 1) exact
   `t`-intersecting theorem for both parities of `n + t`.
3. **Frankl (1982), Füredi (1984), & Alon (1985) weighted `t`-threshold skew Bollobás & strict
   separations** (`sum_choose_le_of_skew_card_inter_gt`, `skew_bollobas_alon_furedi_corollaries`,
   `exists_skew_not_symm_extremal_and_lym_violation`): Vandermonde-kernel reduction, Kronecker
   polynomial generic projection, and exterior-power linear independence over `ℚ`, combining
   Füredi's (1984) `t`-threshold subspace-projection bound with replication weighting in the
   Lovász (1977) / Frankl (1982) / Alon (1985) exterior-algebra framework (strictly generalizing
   `CslibFrontier/Foundations/Combinatorics/SetFamily/Bollobas.lean` from unweighted `t = 0` to
   weighted `t`-threshold).
4. **Baranyai's (1975) complete uniform hypergraph `1`-factorization**
   (`baranyai_complete_hypergraph_factorization`): Brouwer–Schrijver inductive `ℚ`-fractional
   weight construction and Hall's marriage theorem decomposing `K_n^{(k)}` (`k ∣ n`) into
   `(n - 1).choose (k - 1)` pairwise-disjoint perfect `1`-factors.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.ExtremalSetFamily

open Finset
open scoped BigOperators Matrix

universe u v

/-! ### 1. Greene–Kleitman (1976) & Dilworth (1950) finite poset min-max duality -/

/-- A partition of a finite poset `P` into pairwise-disjoint nonempty chains. -/
@[expose] def IsPosetChainPartition {P : Type u} [Fintype P] [DecidableEq P] [PartialOrder P]
    (𝒞 : Finset (Finset P)) : Prop :=
  (∀ C ∈ 𝒞, C.Nonempty ∧ IsChain (· ≤ ·) (C : Set P)) ∧
  (𝒞 : Set (Finset P)).PairwiseDisjoint id ∧
  𝒞.biUnion id = univ

/-- `U` is the disjoint union of `k` antichains in a poset `P`. -/
@[expose] def IsKAntichainFamily {P : Type u} [DecidableEq P] [PartialOrder P]
    (k : ℕ) (U : Finset P) : Prop :=
  ∃ A : Fin k → Finset P,
    (∀ j : Fin k, IsAntichain (· ≤ ·) (A j : Set P)) ∧
    Pairwise (fun j₁ j₂ => Disjoint (A j₁) (A j₂)) ∧
    univ.biUnion A = U

section GreeneKleitmanHelpers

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
  obtain ⟨h𝒞_ch, h𝒞_disj, h𝒞_cover⟩ := h𝒞
  have hU_eq : U.card = ∑ C ∈ 𝒞, (U ∩ C).card := by
    have hbi : 𝒞.biUnion (fun C => U ∩ C) = U := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, hx, _⟩; exact hx
      · intro hx
        have hmem : x ∈ 𝒞.biUnion id := h𝒞_cover.symm ▸ Finset.mem_univ x
        obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hmem
        exact ⟨C, hC, hx, hxC⟩
    have hdisj : (𝒞 : Set (Finset P)).PairwiseDisjoint (fun C => U ∩ C) := by
      intro C₁ h₁ C₂ h₂ hne
      exact (h𝒞_disj h₁ h₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    conv_lhs => rw [← hbi]
    exact Finset.card_biUnion hdisj
  rw [hU_eq]
  refine Finset.sum_le_sum fun C hC => ?_
  refine le_min (Finset.card_le_card Finset.inter_subset_right) ?_
  have hUC : U ∩ C = univ.biUnion fun j : Fin k => A j ∩ C := by
    rw [← hA_union]; ext x; simp [and_comm]
  have hdisj' : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (fun j => A j ∩ C) := by
    intro j₁ _ j₂ _ hne
    exact (hA_disj hne).mono Finset.inter_subset_left Finset.inter_subset_left
  calc (U ∩ C).card
      = ∑ j : Fin k, (A j ∩ C).card := by rw [hUC, Finset.card_biUnion hdisj']
    _ ≤ ∑ _j : Fin k, 1 := Finset.sum_le_sum fun j _ =>
        card_inter_le_one_of_antichain_chain (hA_anti j) (h𝒞_ch C hC).right
    _ = k := by simp

/-- Valid unit-capacity flow on the split DAG of a finite poset `(Fin n, lt)`. -/
private structure SplitFlow (n : ℕ) (lt : Fin n → Fin n → Prop) where
  fS : Fin n → ℕ
  fT : Fin n → ℕ
  fV : Fin n → ℕ
  fE : Fin n → Fin n → ℕ
  hv_le : ∀ x, fV x ≤ 1
  he_lt : ∀ x y, 0 < fE x y → lt x y
  hcons_in : ∀ x, fS x + ∑ z : Fin n, fE z x = fV x
  hcons_out : ∀ x, fT x + ∑ y : Fin n, fE x y = fV x

private def SplitFlow.cost {n : ℕ} {lt : Fin n → Fin n → Prop} (k : ℕ) (f : SplitFlow n lt) : ℤ :=
  (k : ℤ) * (∑ x : Fin n, (f.fS x : ℤ)) - ∑ x : Fin n, (f.fV x : ℤ)

private lemma SplitFlow.fS_le_one {n : ℕ} {lt : Fin n → Fin n → Prop} (f : SplitFlow n lt)
    (x : Fin n) : f.fS x ≤ 1 := by
  have := f.hcons_in x; have := f.hv_le x; omega

private lemma SplitFlow.fT_le_one {n : ℕ} {lt : Fin n → Fin n → Prop} (f : SplitFlow n lt)
    (x : Fin n) : f.fT x ≤ 1 := by
  have := f.hcons_out x; have := f.hv_le x; omega

private lemma SplitFlow.fE_le_one {n : ℕ} {lt : Fin n → Fin n → Prop} (f : SplitFlow n lt)
    (x y : Fin n) : f.fE x y ≤ 1 := by
  have h1 : f.fE x y ≤ ∑ z : Fin n, f.fE z y :=
    Finset.single_le_sum (f := fun z => f.fE z y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  have := f.hcons_in y; have := f.hv_le y; omega

/-- Vertex type `Bool ⊕ (Fin n × Bool)` of Frank's split-DAG residual network:
`inl false = S`, `inl true = T`, `inr (x, false) = x_in`, `inr (x, true) = x_out`. -/
private abbrev SplitV (n : ℕ) : Type := Bool ⊕ (Fin n × Bool)

private def vS {n : ℕ} : SplitV n := Sum.inl false
private def vT {n : ℕ} : SplitV n := Sum.inl true
private def vIn {n : ℕ} (x : Fin n) : SplitV n := Sum.inr (x, false)
private def vOut {n : ℕ} (x : Fin n) : SplitV n := Sum.inr (x, true)

/-- Residual arc weight in Frank's split-DAG network (with both `(S, T, 0)` and `(T, S, 0)`). -/
private def resWt {n : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt] (k : ℕ)
    (f : SplitFlow n lt) : SplitV n → SplitV n → Option ℤ
  | Sum.inl false, Sum.inl true => some 0
  | Sum.inl true, Sum.inl false => some 0
  | Sum.inl false, Sum.inr (_, false) => some (k : ℤ)
  | Sum.inr (x, false), Sum.inl false => if f.fS x = 1 then some (-(k : ℤ)) else none
  | Sum.inr (_, true), Sum.inl true => some 0
  | Sum.inl true, Sum.inr (x, true) => if f.fT x = 1 then some 0 else none
  | Sum.inr (x, false), Sum.inr (y, true) =>
      if x = y then (if f.fV x = 0 then some (-1) else none)
      else if f.fE y x = 1 then some 0 else none
  | Sum.inr (x, true), Sum.inr (y, false) =>
      if x = y then (if f.fV x = 1 then some 1 else none)
      else if lt x y then some 0 else none
  | _, _ => none

/-- A walk in the residual graph represented as a nonempty list of vertices `u :: l` where every
consecutive pair `(a, b)` has `resWt k f a b ≠ none`. -/
private def IsResWalk {n : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt] (k : ℕ)
    (f : SplitFlow n lt) : List (SplitV n) → Prop
  | [] => False
  | [_] => True
  | a :: b :: t => (resWt k f a b).isSome ∧ IsResWalk k f (b :: t)

private def walkWt {n : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt] (k : ℕ)
    (f : SplitFlow n lt) : List (SplitV n) → ℤ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (resWt k f a b).getD 0 + walkWt k f (b :: t)

private def walkEdges {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: walkEdges (b :: t)

private lemma walkWt_append {n : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt] (k : ℕ)
    (f : SplitFlow n lt) (l₁ l₂ : List (SplitV n)) (v : SplitV n) :
    walkWt k f (l₁ ++ v :: l₂) = walkWt k f (l₁ ++ [v]) + walkWt k f (v :: l₂) := by
  induction l₁ with
  | nil => simp [walkWt]
  | cons a t ih =>
    cases t with
    | nil => simp [walkWt]
    | cons b t' =>
      simp only [List.cons_append, walkWt] at ih ⊢
      linarith

private lemma isResWalk_append {n : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt] (k : ℕ)
    (f : SplitFlow n lt) (l₁ l₂ : List (SplitV n)) (v : SplitV n) :
    IsResWalk k f (l₁ ++ v :: l₂) ↔ IsResWalk k f (l₁ ++ [v]) ∧ IsResWalk k f (v :: l₂) := by
  induction l₁ with
  | nil => simp [IsResWalk]
  | cons a t ih =>
    cases t with
    | nil => simp [IsResWalk]
    | cons b t' =>
      simp only [List.cons_append, IsResWalk] at ih ⊢
      rw [ih, and_assoc]

private lemma walkEdges_append {α : Type*} (l₁ l₂ : List α) (v : α) :
    walkEdges (l₁ ++ v :: l₂) = walkEdges (l₁ ++ [v]) ++ walkEdges (v :: l₂) := by
  induction l₁ with
  | nil => simp [walkEdges]
  | cons a t ih =>
    cases t with
    | nil => simp [walkEdges]
    | cons b t' =>
      simp only [List.cons_append, walkEdges] at ih ⊢
      rw [ih]

private lemma walkEdges_nodup_of_cycle {α : Type*} {v : α} {l : List α}
    (hnodup : (v :: l).Nodup) : (walkEdges (v :: l ++ [v])).Nodup := by
  have hmap : (walkEdges (v :: l ++ [v])).map Prod.fst = v :: l := by
    suffices ∀ (a : α) (t : List α), (walkEdges (a :: t ++ [v])).map Prod.fst = a :: t from this v l
    intro a t
    induction t generalizing a with
    | nil => rfl
    | cons b t' ih =>
      simp only [List.cons_append, walkEdges, List.map_cons]
      exact congrArg (a :: ·) (ih b)
  exact List.Nodup.of_map Prod.fst (hmap.symm ▸ hnodup)

private lemma walkEdges_in_eq_out_of_cycle {α : Type*} [DecidableEq α] {v : α} {l : List α}
    (x : α) :
    ((walkEdges (v :: l ++ [v])).filter fun e => e.snd = x).length =
      ((walkEdges (v :: l ++ [v])).filter fun e => e.fst = x).length := by
  have h1 : (walkEdges (v :: l ++ [v])).map Prod.fst = v :: l := by
    suffices ∀ (a : α) (t : List α), (walkEdges (a :: t ++ [v])).map Prod.fst = a :: t from this v l
    intro a t
    induction t generalizing a with
    | nil => rfl
    | cons b t' ih =>
      simp only [List.cons_append, walkEdges, List.map_cons]
      exact congrArg (a :: ·) (ih b)
  have h2 : (walkEdges (v :: l ++ [v])).map Prod.snd = l ++ [v] := by
    suffices ∀ (a : α) (t : List α), (walkEdges (a :: t ++ [v])).map Prod.snd = t ++ [v] from
      this v l
    intro a t
    induction t generalizing a with
    | nil => rfl
    | cons b t' ih =>
      simp only [List.cons_append, walkEdges, List.map_cons]
      exact congrArg (b :: ·) (ih b)
  have hcount : ∀ (L : List (α × α)) (p : α × α → α),
      (L.filter fun e => p e = x).length = (L.map p).count x := fun L p => by
    induction L with
    | nil => simp
    | cons e t ih =>
      simp only [List.filter_cons, List.map_cons, List.count_cons, beq_iff_eq]
      by_cases h : p e = x <;> simp [h, ih]
  rw [hcount _ Prod.snd, hcount _ Prod.fst, h1, h2]
  simp [List.count_append, List.count_cons]

private lemma walkWt_eq_sum_edges {n : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt] (k : ℕ)
    (f : SplitFlow n lt) (w : List (SplitV n)) :
    walkWt k f w = ((walkEdges w).map fun e => (resWt k f e.fst e.snd).getD 0).sum := by
  match w with
  | [] => simp [walkWt, walkEdges]
  | [_] => simp [walkWt, walkEdges]
  | a :: b :: t =>
    simp only [walkWt, walkEdges, List.map_cons, List.sum_cons]
    rw [walkWt_eq_sum_edges k f (b :: t)]

private lemma resWt_isSome_of_mem_walkEdges {n : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt]
    {k : ℕ} {f : SplitFlow n lt} {w : List (SplitV n)} (hw : IsResWalk k f w)
    {e : SplitV n × SplitV n} (he : e ∈ walkEdges w) :
    (resWt k f e.fst e.snd).isSome := by
  match w with
  | [] => cases he
  | [_] => cases he
  | a :: b :: t =>
    simp only [walkEdges, List.mem_cons] at he
    rcases he with rfl | he'
    · exact hw.left
    · exact resWt_isSome_of_mem_walkEdges hw.right he'

/-- Augmenting a `SplitFlow` along a simple residual cycle `v :: l ++ [v]` produces a valid
`SplitFlow` whose cost changes by exactly the cycle weight. -/
private lemma exists_flow_cost_add_of_simple_cycle {n : ℕ} {lt : Fin n → Fin n → Prop}
    [DecidableRel lt] (hirr : ∀ x, ¬ lt x x) {k : ℕ} (f : SplitFlow n lt)
    {v : SplitV n} {l : List (SplitV n)}
    (hw : IsResWalk k f (v :: l ++ [v])) (hnodup : (v :: l).Nodup) :
    ∃ f' : SplitFlow n lt, f'.cost k = f.cost k + walkWt k f (v :: l ++ [v]) := by
  let E : Finset (SplitV n × SplitV n) := (walkEdges (v :: l ++ [v])).toFinset
  have hnd : (walkEdges (v :: l ++ [v])).Nodup := walkEdges_nodup_of_cycle hnodup
  have hE_ok : ∀ e ∈ E, (resWt k f e.fst e.snd).isSome := fun e he =>
    resWt_isSome_of_mem_walkEdges hw (List.mem_toFinset.mp he)
  have hindeg_eq_outdeg : ∀ u : SplitV n,
      (E.filter fun e => e.snd = u).card = (E.filter fun e => e.fst = u).card := fun u => by
    have hL : (E.filter fun e => e.snd = u).card =
        ((walkEdges (v :: l ++ [v])).filter fun e => decide (e.snd = u)).length := by
      have heq : E.filter (fun e => e.snd = u) =
          ((walkEdges (v :: l ++ [v])).filter fun e => decide (e.snd = u)).toFinset := by
        ext e; simp [E]
      rw [heq, List.toFinset_card_of_nodup (hnd.filter _)]
    have hR : (E.filter fun e => e.fst = u).card =
        ((walkEdges (v :: l ++ [v])).filter fun e => decide (e.fst = u)).length := by
      have heq : E.filter (fun e => e.fst = u) =
          ((walkEdges (v :: l ++ [v])).filter fun e => decide (e.fst = u)).toFinset := by
        ext e; simp [E]
      rw [heq, List.toFinset_card_of_nodup (hnd.filter _)]
    rw [hL, hR]
    exact walkEdges_in_eq_out_of_cycle u
  let ind (a b : SplitV n) : ℤ := if (a, b) ∈ E then 1 else 0
  let fSZ (x : Fin n) : ℤ := (f.fS x : ℤ) + ind vS (vIn x) - ind (vIn x) vS
  let fTZ (x : Fin n) : ℤ := (f.fT x : ℤ) + ind (vOut x) vT - ind vT (vOut x)
  let fVZ (x : Fin n) : ℤ := (f.fV x : ℤ) + ind (vIn x) (vOut x) - ind (vOut x) (vIn x)
  let fEZ (x y : Fin n) : ℤ := (f.fE x y : ℤ) + ind (vOut x) (vIn y) - ind (vIn y) (vOut x)
  have hfS_nn : ∀ x, 0 ≤ fSZ x := fun x => by
    dsimp only [fSZ, ind]
    split_ifs with h1 h2 h2
    · omega
    · omega
    · have hok := hE_ok (vIn x, vS) h2
      simp only [resWt, vIn, vS] at hok
      have h1 : f.fS x = 1 := by by_contra hne; simp [hne] at hok
      omega
    · omega
  have hfT_nn : ∀ x, 0 ≤ fTZ x := fun x => by
    dsimp only [fTZ, ind]
    split_ifs with h1 h2 h2
    · omega
    · omega
    · have hok := hE_ok (vT, vOut x) h2
      simp only [resWt, vOut, vT] at hok
      have h1 : f.fT x = 1 := by by_contra hne; simp [hne] at hok
      omega
    · omega
  have hfV_bounds : ∀ x, 0 ≤ fVZ x ∧ fVZ x ≤ 1 := fun x => by
    have hvle := f.hv_le x
    dsimp only [fVZ, ind]
    split_ifs with h1 h2 h2
    · have hok1 := hE_ok (vIn x, vOut x) h1
      have hok2 := hE_ok (vOut x, vIn x) h2
      simp only [resWt, vIn, vOut, ↓reduceIte] at hok1 hok2
      by_cases hv0 : f.fV x = 0 <;> simp [hv0] at hok1 hok2
    · have hok1 := hE_ok (vIn x, vOut x) h1
      simp only [resWt, vIn, vOut, ↓reduceIte] at hok1
      have hv0 : f.fV x = 0 := by by_contra hne; simp [hne] at hok1
      omega
    · have hok2 := hE_ok (vOut x, vIn x) h2
      simp only [resWt, vIn, vOut, ↓reduceIte] at hok2
      have hv1 : f.fV x = 1 := by by_contra hne; simp [hne] at hok2
      omega
    · omega
  -- Note: `fEZ x x` should be `0` identically (`lt` is irreflexive); we define `fE'` with `x ≠ y`.
  let fE' (x y : Fin n) : ℕ := if x = y then 0 else (fEZ x y).toNat
  have hcons_in_z : ∀ x : Fin n,
      fSZ x + ∑ z : Fin n, (if z = x then (0 : ℤ) else fEZ z x) = fVZ x := fun x => by
    have hin : ((E.filter fun e => e.snd = vIn x).card : ℤ) =
        ind vS (vIn x) + ind (vOut x) (vIn x) +
          ∑ z ∈ univ.erase x, ind (vOut z) (vIn x) := by
      have hcard : (E.filter fun e => e.snd = vIn x).card =
          ∑ u : SplitV n, if (u, vIn x) ∈ E then 1 else 0 := by
        rw [← Finset.card_filter]
        refine Finset.card_bij (fun e _ => e.fst) ?_ ?_ ?_
        · intro e he
          have he' := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← he'.right]; exact he'.left⟩
        · intro e₁ h₁ e₂ h₂ heq
          exact Prod.ext heq ((Finset.mem_filter.mp h₁).right.trans
            (Finset.mem_filter.mp h₂).right.symm)
        · intro u hu
          exact ⟨(u, vIn x), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).right, rfl⟩, rfl⟩
      rw [hcard, Nat.cast_sum]
      have hsum_cast : (∑ u : SplitV n, ((if (u, vIn x) ∈ E then 1 else 0 : ℕ) : ℤ)) =
          ∑ u : SplitV n, ind u (vIn x) := Finset.sum_congr rfl fun u _ => by
        dsimp only [ind]; split_ifs <;> rfl
      rw [hsum_cast, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type_right,
        Fintype.sum_bool]
      have hnoT : ind vT (vIn x) = 0 := by
        dsimp only [ind]; split_ifs with h
        · have hok := hE_ok _ h; simp [resWt, vT, vIn] at hok
        · rfl
      have hnoIn : ∀ z : Fin n, ind (vIn z) (vIn x) = 0 := fun z => by
        dsimp only [ind]; split_ifs with h
        · have hok := hE_ok _ h; simp [resWt, vIn] at hok
        · rfl
      change ind vT (vIn x) + ind vS (vIn x) +
          ((∑ z : Fin n, ind (vOut z) (vIn x)) + ∑ z : Fin n, ind (vIn z) (vIn x)) = _
      rw [hnoT, Finset.sum_eq_zero (fun z _ => hnoIn z), ← Finset.add_sum_erase _ _ (mem_univ x)]
      ring
    have hout : ((E.filter fun e => e.fst = vIn x).card : ℤ) =
        ind (vIn x) vS + ind (vIn x) (vOut x) +
          ∑ z ∈ univ.erase x, ind (vIn x) (vOut z) := by
      have hcard : (E.filter fun e => e.fst = vIn x).card =
          ∑ u : SplitV n, if (vIn x, u) ∈ E then 1 else 0 := by
        rw [← Finset.card_filter]
        refine Finset.card_bij (fun e _ => e.snd) ?_ ?_ ?_
        · intro e he
          have he' := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← he'.right]; exact he'.left⟩
        · intro e₁ h₁ e₂ h₂ heq
          exact Prod.ext ((Finset.mem_filter.mp h₁).right.trans
            (Finset.mem_filter.mp h₂).right.symm) heq
        · intro u hu
          exact ⟨(vIn x, u), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).right, rfl⟩, rfl⟩
      rw [hcard, Nat.cast_sum]
      have hsum_cast : (∑ u : SplitV n, ((if (vIn x, u) ∈ E then 1 else 0 : ℕ) : ℤ)) =
          ∑ u : SplitV n, ind (vIn x) u := Finset.sum_congr rfl fun u _ => by
        dsimp only [ind]; split_ifs <;> rfl
      rw [hsum_cast, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type_right,
        Fintype.sum_bool]
      have hnoT : ind (vIn x) vT = 0 := by
        dsimp only [ind]; split_ifs with h
        · have hok := hE_ok _ h; simp [resWt, vT, vIn] at hok
        · rfl
      have hnoIn : ∀ z : Fin n, ind (vIn x) (vIn z) = 0 := fun z => by
        dsimp only [ind]; split_ifs with h
        · have hok := hE_ok _ h; simp [resWt, vIn] at hok
        · rfl
      change ind (vIn x) vT + ind (vIn x) vS +
          ((∑ z : Fin n, ind (vIn x) (vOut z)) + ∑ z : Fin n, ind (vIn x) (vIn z)) = _
      rw [hnoT, Finset.sum_eq_zero (fun z _ => hnoIn z), ← Finset.add_sum_erase _ _ (mem_univ x)]
      ring
    have heq : ind vS (vIn x) + ind (vOut x) (vIn x) + ∑ z ∈ univ.erase x, ind (vOut z) (vIn x) =
        ind (vIn x) vS + ind (vIn x) (vOut x) + ∑ z ∈ univ.erase x, ind (vIn x) (vOut z) := by
      rw [← hin, ← hout, hindeg_eq_outdeg (vIn x)]
    have hsumE : ∑ z : Fin n, (if z = x then (0 : ℤ) else fEZ z x) =
        (∑ z : Fin n, (f.fE z x : ℤ)) + (∑ z ∈ univ.erase x, ind (vOut z) (vIn x)) -
          ∑ z ∈ univ.erase x, ind (vIn x) (vOut z) := by
      have hfxx : f.fE x x = 0 := by
        by_contra hne; exact hirr x (f.he_lt x x (Nat.pos_of_ne_zero hne))
      rw [← Finset.add_sum_erase _ _ (mem_univ x), ite_eq_left rfl, zero_add]
      have h1 : ∑ z ∈ univ.erase x, (if z = x then (0 : ℤ) else fEZ z x) =
          ∑ z ∈ univ.erase x, ((f.fE z x : ℤ) + ind (vOut z) (vIn x) - ind (vIn x) (vOut z)) :=
        Finset.sum_congr rfl fun z hz => by simp [Finset.ne_of_mem_erase hz, fEZ]
      rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h2 : ∑ z ∈ univ.erase x, (f.fE z x : ℤ) = ∑ z : Fin n, (f.fE z x : ℤ) := by
        rw [← Finset.add_sum_erase _ _ (mem_univ x), hfxx]; simp
      rw [h2]
    have horig : (f.fS x : ℤ) + ∑ z : Fin n, (f.fE z x : ℤ) = (f.fV x : ℤ) := by
      exact_mod_cast f.hcons_in x
    rw [hsumE]; dsimp only [fSZ, fVZ]; linarith
  have hcons_out_z : ∀ x : Fin n,
      fTZ x + ∑ y : Fin n, (if x = y then (0 : ℤ) else fEZ x y) = fVZ x := fun x => by
    have hin : ((E.filter fun e => e.snd = vOut x).card : ℤ) =
        ind vT (vOut x) + ind (vIn x) (vOut x) +
          ∑ y ∈ univ.erase x, ind (vIn y) (vOut x) := by
      have hcard : (E.filter fun e => e.snd = vOut x).card =
          ∑ u : SplitV n, if (u, vOut x) ∈ E then 1 else 0 := by
        rw [← Finset.card_filter]
        refine Finset.card_bij (fun e _ => e.fst) ?_ ?_ ?_
        · intro e he
          have he' := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← he'.right]; exact he'.left⟩
        · intro e₁ h₁ e₂ h₂ heq
          exact Prod.ext heq ((Finset.mem_filter.mp h₁).right.trans
            (Finset.mem_filter.mp h₂).right.symm)
        · intro u hu
          exact ⟨(u, vOut x), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).right, rfl⟩, rfl⟩
      rw [hcard, Nat.cast_sum]
      have hsum_cast : (∑ u : SplitV n, ((if (u, vOut x) ∈ E then 1 else 0 : ℕ) : ℤ)) =
          ∑ u : SplitV n, ind u (vOut x) := Finset.sum_congr rfl fun u _ => by
        dsimp only [ind]; split_ifs <;> rfl
      rw [hsum_cast, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type_right,
        Fintype.sum_bool]
      have hnoS : ind vS (vOut x) = 0 := by
        dsimp only [ind]; split_ifs with h
        · have hok := hE_ok _ h; simp [resWt, vS, vOut] at hok
        · rfl
      have hnoOut : ∀ y : Fin n, ind (vOut y) (vOut x) = 0 := fun y => by
        dsimp only [ind]; split_ifs with h
        · have hok := hE_ok _ h; simp [resWt, vOut] at hok
        · rfl
      change ind vT (vOut x) + ind vS (vOut x) +
          ((∑ y : Fin n, ind (vOut y) (vOut x)) + ∑ y : Fin n, ind (vIn y) (vOut x)) = _
      rw [hnoS, Finset.sum_eq_zero (fun y _ => hnoOut y), ← Finset.add_sum_erase _ _ (mem_univ x)]
      ring
    have hout : ((E.filter fun e => e.fst = vOut x).card : ℤ) =
        ind (vOut x) vT + ind (vOut x) (vIn x) +
          ∑ y ∈ univ.erase x, ind (vOut x) (vIn y) := by
      have hcard : (E.filter fun e => e.fst = vOut x).card =
          ∑ u : SplitV n, if (vOut x, u) ∈ E then 1 else 0 := by
        rw [← Finset.card_filter]
        refine Finset.card_bij (fun e _ => e.snd) ?_ ?_ ?_
        · intro e he
          have he' := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← he'.right]; exact he'.left⟩
        · intro e₁ h₁ e₂ h₂ heq
          exact Prod.ext ((Finset.mem_filter.mp h₁).right.trans
            (Finset.mem_filter.mp h₂).right.symm) heq
        · intro u hu
          exact ⟨(vOut x, u), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).right, rfl⟩, rfl⟩
      rw [hcard, Nat.cast_sum]
      have hsum_cast : (∑ u : SplitV n, ((if (vOut x, u) ∈ E then 1 else 0 : ℕ) : ℤ)) =
          ∑ u : SplitV n, ind (vOut x) u := Finset.sum_congr rfl fun u _ => by
        dsimp only [ind]; split_ifs <;> rfl
      rw [hsum_cast, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type_right,
        Fintype.sum_bool]
      have hnoS : ind (vOut x) vS = 0 := by
        dsimp only [ind]; split_ifs with h
        · have hok := hE_ok _ h; simp [resWt, vS, vOut] at hok
        · rfl
      have hnoOut : ∀ y : Fin n, ind (vOut x) (vOut y) = 0 := fun y => by
        dsimp only [ind]; split_ifs with h
        · have hok := hE_ok _ h; simp [resWt, vOut] at hok
        · rfl
      change ind (vOut x) vT + ind (vOut x) vS +
          ((∑ y : Fin n, ind (vOut x) (vOut y)) + ∑ y : Fin n, ind (vOut x) (vIn y)) = _
      rw [hnoS, Finset.sum_eq_zero (fun y _ => hnoOut y), ← Finset.add_sum_erase _ _ (mem_univ x)]
      ring
    have heq : ind vT (vOut x) + ind (vIn x) (vOut x) + ∑ y ∈ univ.erase x, ind (vIn y) (vOut x) =
        ind (vOut x) vT + ind (vOut x) (vIn x) + ∑ y ∈ univ.erase x, ind (vOut x) (vIn y) := by
      rw [← hin, ← hout, hindeg_eq_outdeg (vOut x)]
    have hsumE : ∑ y : Fin n, (if x = y then (0 : ℤ) else fEZ x y) =
        (∑ y : Fin n, (f.fE x y : ℤ)) + (∑ y ∈ univ.erase x, ind (vOut x) (vIn y)) -
          ∑ y ∈ univ.erase x, ind (vIn y) (vOut x) := by
      have hfxx : f.fE x x = 0 := by
        by_contra hne; exact hirr x (f.he_lt x x (Nat.pos_of_ne_zero hne))
      rw [← Finset.add_sum_erase _ _ (mem_univ x), ite_eq_left rfl, zero_add]
      have h1 : ∑ y ∈ univ.erase x, (if x = y then (0 : ℤ) else fEZ x y) =
          ∑ y ∈ univ.erase x, ((f.fE x y : ℤ) + ind (vOut x) (vIn y) - ind (vIn y) (vOut x)) :=
        Finset.sum_congr rfl fun y hy => by simp [(Finset.ne_of_mem_erase hy).symm, fEZ]
      rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h2 : ∑ y ∈ univ.erase x, (f.fE x y : ℤ) = ∑ y : Fin n, (f.fE x y : ℤ) := by
        rw [← Finset.add_sum_erase _ _ (mem_univ x), hfxx]; simp
      rw [h2]
    have horig : (f.fT x : ℤ) + ∑ y : Fin n, (f.fE x y : ℤ) = (f.fV x : ℤ) := by
      exact_mod_cast f.hcons_out x
    rw [hsumE]; dsimp only [fTZ, fVZ]; linarith
  have hfE'_nn : ∀ x y, x ≠ y → 0 ≤ fEZ x y := fun x y hxy => by
    dsimp only [fEZ, ind]
    split_ifs with h1 h2 h2
    · omega
    · omega
    · have hok := hE_ok (vIn y, vOut x) h2
      simp only [resWt, vIn, vOut, Ne.symm hxy, ↓reduceIte] at hok
      have h1 : f.fE x y = 1 := by by_contra hne; simp [hne] at hok
      omega
    · omega
  let f' : SplitFlow n lt :=
    { fS := fun x => (fSZ x).toNat
      fT := fun x => (fTZ x).toNat
      fV := fun x => (fVZ x).toNat
      fE := fE'
      hv_le := fun x => by have := hfV_bounds x; omega
      he_lt := fun x y hpos => by
        dsimp only [fE'] at hpos
        split_ifs at hpos with hxy
        · omega
        · by_cases hf0 : 0 < f.fE x y
          · exact f.he_lt x y hf0
          · have hf0' : f.fE x y = 0 := by omega
            have hmem : (vOut x, vIn y) ∈ E := by
              by_contra hnot
              dsimp only [fEZ, ind] at hpos
              simp only [hf0', hnot, ↓reduceIte] at hpos
              omega
            have hok := hE_ok _ hmem
            simp only [resWt, vOut, vIn, hxy, ↓reduceIte] at hok
            by_contra hnotlt; simp [hnotlt] at hok
      hcons_in := fun x => by
        have hz := hcons_in_z x
        have hcast : ∀ z : Fin n, (fE' z x : ℤ) = if z = x then 0 else fEZ z x := fun z => by
          dsimp only [fE']; split_ifs with hzx
          · rfl
          · exact Int.toNat_of_nonneg (hfE'_nn z x hzx)
        zify; simp_rw [hcast, Int.toNat_of_nonneg (hfS_nn x),
          Int.toNat_of_nonneg (hfV_bounds x).left]; exact hz
      hcons_out := fun x => by
        have hz := hcons_out_z x
        have hcast : ∀ y : Fin n, (fE' x y : ℤ) = if x = y then 0 else fEZ x y := fun y => by
          dsimp only [fE']; split_ifs with hxy
          · rfl
          · exact Int.toNat_of_nonneg (hfE'_nn x y hxy)
        zify; simp_rw [hcast, Int.toNat_of_nonneg (hfT_nn x),
          Int.toNat_of_nonneg (hfV_bounds x).left]; exact hz }
  refine ⟨f', ?_⟩
  rw [walkWt_eq_sum_edges]
  have hsum_E : ((walkEdges (v :: l ++ [v])).map fun e => (resWt k f e.fst e.snd).getD 0).sum =
      ∑ e ∈ E, (resWt k f e.fst e.snd).getD 0 := by
    rw [← List.sum_toFinset _ hnd]
  rw [hsum_E]
  have hwt_E : ∑ e ∈ E, (resWt k f e.fst e.snd).getD 0 =
      ∑ e : SplitV n × SplitV n, if e ∈ E then (resWt k f e.fst e.snd).getD 0 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext e; simp
  rw [hwt_E, Fintype.sum_prod_type]
  have hterm : ∀ u w : SplitV n,
      (if (u, w) ∈ E then (resWt k f u w).getD 0 else 0) =
        match u, w with
        | Sum.inl false, Sum.inr (x, false) => (k : ℤ) * ind vS (vIn x)
        | Sum.inr (x, false), Sum.inl false => -(k : ℤ) * ind (vIn x) vS
        | Sum.inr (x, false), Sum.inr (y, true) =>
            if x = y then -ind (vIn x) (vOut x) else 0
        | Sum.inr (x, true), Sum.inr (y, false) =>
            if x = y then ind (vOut x) (vIn x) else 0
        | _, _ => 0 := fun u w => by
    cases u with
    | inl b₁ =>
      cases w with
      | inl b₂ =>
        cases b₁ <;> cases b₂ <;> simp [resWt]
      | inr p₂ =>
        rcases p₂ with ⟨y, b₂⟩
        cases b₁ <;> cases b₂
        · dsimp only [ind, vS, vIn]; split_ifs <;> simp [resWt]
        · simp [resWt]
        · simp [resWt]
        · by_cases hT1 : f.fT y = 1 <;> split_ifs <;> simp [resWt, hT1]
    | inr p₁ =>
      rcases p₁ with ⟨x, b₁⟩
      cases w with
      | inl b₂ =>
        cases b₁ <;> cases b₂
        · dsimp only [ind, vS, vIn]
          split_ifs with h1
          · have hok := hE_ok (vIn x, vS) h1
            simp only [resWt, vIn, vS] at hok
            have hfS1 : f.fS x = 1 := by by_contra hne; simp [hne] at hok
            simp [resWt, hfS1]
          · simp
        · simp [resWt]
        · simp [resWt]
        · simp [resWt]
      | inr p₂ =>
        rcases p₂ with ⟨y, b₂⟩
        cases b₁ <;> cases b₂
        · simp [resWt]
        · dsimp only [ind, vIn, vOut]
          by_cases hxy : x = y
          · subst hxy
            by_cases h1 : (Sum.inr (x, false), Sum.inr (x, true)) ∈ E
            · have hok := hE_ok (vIn x, vOut x) h1
              simp only [resWt, vIn, vOut, ↓reduceIte] at hok
              have hv0 : f.fV x = 0 := by by_contra hne; simp [hne] at hok
              simp [resWt, hv0, h1]
            · simp [h1]
          · by_cases hE1 : f.fE y x = 1 <;> split_ifs <;> simp [resWt, hxy, hE1]
        · dsimp only [ind, vIn, vOut]
          by_cases hxy : x = y
          · subst hxy
            by_cases h1 : (Sum.inr (x, true), Sum.inr (x, false)) ∈ E
            · have hok := hE_ok (vOut x, vIn x) h1
              simp only [resWt, vIn, vOut, ↓reduceIte] at hok
              have hv1 : f.fV x = 1 := by by_contra hne; simp [hne] at hok
              simp [resWt, hv1, h1]
            · simp [h1]
          · by_cases hlt : lt x y <;> split_ifs <;> simp [resWt, hxy, hlt]
        · simp [resWt]
  simp_rw [hterm, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type_right,
    Fintype.sum_bool]
  simp only [Finset.sum_const_zero, add_zero, zero_add, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  dsimp only [SplitFlow.cost, f']
  have hcastS : ∀ x : Fin n, ((fSZ x).toNat : ℤ) = fSZ x := fun x =>
    Int.toNat_of_nonneg (hfS_nn x)
  have hcastV : ∀ x : Fin n, ((fVZ x).toNat : ℤ) = fVZ x := fun x =>
    Int.toNat_of_nonneg (hfV_bounds x).left
  simp_rw [hcastS, hcastV, fSZ, fVZ, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_neg_distrib]
  ring

/-- Every walk from `u` to `w` in a residual graph with no negative simple cycles can be shortened
to a simple (nodup) walk of weight `≤` the original walk weight. -/
private lemma exists_nodup_walk_le {n : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt] {k : ℕ}
    {f : SplitFlow n lt}
    (hno_neg : ∀ (v : SplitV n) (l : List (SplitV n)),
      IsResWalk k f (v :: l ++ [v]) → (v :: l).Nodup → 0 ≤ walkWt k f (v :: l ++ [v])) :
    ∀ (m : ℕ) (w : List (SplitV n)), w.length ≤ m → IsResWalk k f w →
      ∃ w' : List (SplitV n), w'.Nodup ∧ IsResWalk k f w' ∧
        w'.head? = w.head? ∧ w'.getLast? = w.getLast? ∧ walkWt k f w' ≤ walkWt k f w := by
  intro m
  induction m with
  | zero => intro w hw hok; cases w with | nil => exact absurd hok id | cons _ _ => simp at hw
  | succ m ih =>
    intro w hlen hok
    by_cases hnd : w.Nodup
    · exact ⟨w, hnd, hok, rfl, rfl, le_rfl⟩
    · -- Find a duplicate vertex to cut out a simple cycle.
      -- Take the shortest prefix `p` whose last vertex repeats earlier in `p`, or simply find a
      -- pair of indices `i < j` with `w[i] = w[j]` and minimal `j - i` so the subcycle is nodup!
      have hex : ∃ i j : Fin w.length, i.val < j.val ∧ w[i.val] = w[j.val] := by
        by_contra hno
        push Not at hno
        apply hnd
        rw [List.nodup_iff_injective_get]
        intro i j hij
        rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · exact absurd hij (hno i j hlt)
        · exact Fin.ext heq
        · exact absurd hij.symm (hno j i hgt)
      let S := (univ : Finset (Fin w.length × Fin w.length)).filter fun p =>
        p.fst.val < p.snd.val ∧ w[p.fst.val] = w[p.snd.val]
      have hS_ne : S.Nonempty := by
        obtain ⟨i, j, hlt, heq⟩ := hex
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, heq⟩⟩
      obtain ⟨⟨i, j⟩, hij_mem, hij_min⟩ := S.exists_min_image (fun p => p.snd.val - p.fst.val) hS_ne
      obtain ⟨hlt, heq⟩ := (Finset.mem_filter.mp hij_mem).right
      dsimp only at hlt heq
      let v := w[i.val]
      let pref := w.take i.val
      let mid := (w.drop (i.val + 1)).take (j.val - i.val - 1)
      let suff := w.drop (j.val + 1)
      have hw_split : w = pref ++ v :: (mid ++ v :: suff) := by
        have hi := i.isLt; have hj := j.isLt
        have hlp : pref.length = i.val := by
          dsimp only [pref]; rw [List.length_take, Nat.min_eq_left hi.le]
        have hlm : mid.length = j.val - i.val - 1 := by
          dsimp only [mid]; rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
        have hls : suff.length = w.length - (j.val + 1) := by
          dsimp only [suff]; rw [List.length_drop]
        apply List.ext_getElem
        · simp only [List.length_append, List.length_cons, hlp, hlm, hls]; omega
        · intro t ht1 ht2
          by_cases ht_i : t < i.val
          · rw [List.getElem_append_left (by omega)]
            simp [pref]
          · rw [List.getElem_append_right (by omega)]
            by_cases ht_eqi : t = i.val
            · subst ht_eqi; simp [hlp, v]
            · have hidx1 : t - pref.length = (t - i.val - 1) + 1 := by omega
              simp only [hidx1, List.getElem_cons_succ]
              by_cases ht_j : t < j.val
              · rw [List.getElem_append_left (by omega)]
                simp only [mid, List.getElem_take, List.getElem_drop]
                congr 1; omega
              · rw [List.getElem_append_right (by omega)]
                by_cases ht_eqj : t = j.val
                · subst ht_eqj
                  have hidx2 : j.val - i.val - 1 - mid.length = 0 := by omega
                  simp [hidx2, v, heq]
                · have hidx2 : t - i.val - 1 - mid.length = (t - j.val - 1) + 1 := by omega
                  simp only [hidx2, List.getElem_cons_succ, suff, List.getElem_drop]
                  congr 1; omega
      have hcycle_nd : (v :: mid).Nodup := by
        rw [List.nodup_iff_injective_get]
        intro a b hab
        have hi := i.isLt; have hj := j.isLt
        have hlm : mid.length = j.val - i.val - 1 := by
          dsimp only [mid]; rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
        have hvm_get : ∀ t : Fin (v :: mid).length, (v :: mid)[t.val] =
            w[i.val + t.val]'(by have := t.isLt; simp [hlm] at this; omega) := fun ⟨t', ht'⟩ => by
          cases t' with
          | zero => simp [v]
          | succ r =>
            have hr : r < mid.length := by simp at ht'; omega
            simp only [List.getElem_cons_succ, mid, List.getElem_take, List.getElem_drop]
            congr 1; omega
        change (v :: mid)[a.val] = (v :: mid)[b.val] at hab
        rw [hvm_get a, hvm_get b] at hab
        by_contra hne
        have hcontra : ∀ (x y : Fin (v :: mid).length), x.val < y.val →
            w[i.val + x.val]'(by have := x.isLt; simp [hlm] at this; omega) =
            w[i.val + y.val]'(by have := y.isLt; simp [hlm] at this; omega) → False := by
          intro x y hxy heqxy
          have hx_lt := x.isLt; have hy_lt := y.isLt; simp [hlm] at hx_lt hy_lt
          let p' : Fin w.length × Fin w.length :=
            (⟨i.val + x.val, by omega⟩, ⟨i.val + y.val, by omega⟩)
          have hp'_mem : p' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [p']; omega,
            heqxy⟩
          have hmin := hij_min p' hp'_mem
          dsimp only [p'] at hmin
          omega
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt_ab | hgt_ab
        · exact hcontra a b hlt_ab hab
        · exact hcontra b a hgt_ab hab.symm
      have hok_split : IsResWalk k f (pref ++ [v]) ∧ IsResWalk k f (v :: mid ++ [v]) ∧
          IsResWalk k f (v :: suff) := by
        rw [hw_split, isResWalk_append] at hok
        have hok2 := hok.right
        rw [show v :: (mid ++ v :: suff) = (v :: mid) ++ v :: suff from rfl,
          isResWalk_append] at hok2
        exact ⟨hok.left, hok2.left, hok2.right⟩
      have hcyc_nn : 0 ≤ walkWt k f (v :: mid ++ [v]) :=
        hno_neg v mid hok_split.right.left hcycle_nd
      let w_short := pref ++ v :: suff
      have hshort_ok : IsResWalk k f w_short :=
        (isResWalk_append k f pref suff v).mpr ⟨hok_split.left, hok_split.right.right⟩
      have hshort_wt : walkWt k f w_short ≤ walkWt k f w := by
        have hw1 : walkWt k f w = walkWt k f (pref ++ [v]) +
            walkWt k f (v :: mid ++ [v]) + walkWt k f (v :: suff) := by
          conv_lhs => rw [hw_split]
          rw [walkWt_append k f pref (mid ++ v :: suff) v,
            show v :: (mid ++ v :: suff) = (v :: mid) ++ v :: suff from rfl,
            walkWt_append k f (v :: mid) suff v]
          ring
        have hw2 : walkWt k f w_short = walkWt k f (pref ++ [v]) + walkWt k f (v :: suff) :=
          walkWt_append k f pref suff v
        linarith
      have hshort_len : w_short.length ≤ m := by
        have h1 : w.length = pref.length + 1 + mid.length + 1 + suff.length := by
          conv_lhs => rw [hw_split]
          simp [List.length_append]; omega
        have h2 : w_short.length = pref.length + 1 + suff.length := by
          simp [w_short, List.length_append]; omega
        omega
      have hhead : w_short.head? = w.head? := by
        rw [hw_split]; cases hpf : pref <;> simp [w_short, hpf]
      have hlast : w_short.getLast? = w.getLast? := by
        rw [hw_split]; dsimp only [w_short]
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        cases hsf : suff with
        | nil =>
          rw [show v :: (mid ++ [v]) = (v :: mid) ++ [v] from rfl,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        | cons a t =>
          rw [show v :: (mid ++ v :: a :: t) = (v :: mid) ++ v :: a :: t from rfl,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      obtain ⟨w', h1, h2, h3, h4, h5⟩ := ih w_short hshort_len hshort_ok
      exact ⟨w', h1, h2, h3.trans hhead, h4.trans hlast, h5.trans hshort_wt⟩

/-- Every vertex of Frank's residual graph is reachable from `vS` by a valid residual walk. -/
private lemma exists_resWalk_from_vS {n : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt]
    (htrans : ∀ a b c, lt a b → lt b c → lt a c) (hirr : ∀ x, ¬ lt x x)
    {k : ℕ} (f : SplitFlow n lt) (u : SplitV n) :
    ∃ w : List (SplitV n), IsResWalk k f w ∧ w.head? = some vS ∧ w.getLast? = some u := by
  -- Helper: from any active `x` (`fV x = 1`), walk backwards from `vT` to `vOut x`.
  have hreach_out_active : ∀ m : ℕ, ∀ x : Fin n,
      (univ.filter fun y : Fin n => lt x y).card ≤ m → f.fV x = 1 →
      ∃ w : List (SplitV n), IsResWalk k f w ∧ w.head? = some vS ∧ w.getLast? = some (vOut x) := by
    intro m
    induction m with
    | zero =>
      intro x hm hv1
      have hno_edge : ∀ y : Fin n, f.fE x y = 0 := fun y => by
        by_contra hne
        have hlt := f.he_lt x y (Nat.pos_of_ne_zero hne)
        have hpos : 0 < (univ.filter fun z : Fin n => lt x z).card :=
          Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
        omega
      have hfT1 : f.fT x = 1 := by
        have hc := f.hcons_out x
        rw [Finset.sum_eq_zero (fun y _ => hno_edge y), add_zero] at hc
        omega
      exact ⟨[vS, vT, vOut x], ⟨by simp [resWt, vS, vT], by simp [resWt, vT, vOut, hfT1], trivial⟩,
        rfl, rfl⟩
    | succ m ih =>
      intro x hm hv1
      by_cases hfT1 : f.fT x = 1
      · exact ⟨[vS, vT, vOut x],
          ⟨by simp [resWt, vS, vT], by simp [resWt, vT, vOut, hfT1], trivial⟩, rfl, rfl⟩
      · have hsum_pos : 0 < ∑ y : Fin n, f.fE x y := by
          have hc := f.hcons_out x; have := f.fT_le_one x; omega
        obtain ⟨y, _, hy_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_pos)
        have hy_lt : lt x y := f.he_lt x y (Nat.pos_of_ne_zero hy_pos)
        have hy_eq1 : f.fE x y = 1 := by have := f.fE_le_one x y; omega
        have hy_v1 : f.fV y = 1 := by
          have h1 : f.fE x y ≤ ∑ z : Fin n, f.fE z y :=
            Finset.single_le_sum (f := fun z => f.fE z y) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ x)
          have := f.hcons_in y; have := f.hv_le y; omega
        have hsub : (univ.filter fun z : Fin n => lt y z) ⊂ (univ.filter fun z : Fin n => lt x z) :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨fun z hz => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, htrans x y z hy_lt (Finset.mem_filter.mp hz).right⟩,
             fun heq => by
               have : y ∈ univ.filter fun z : Fin n => lt y z :=
                 heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_lt⟩
               exact hirr y (Finset.mem_filter.mp this).right⟩
        have hcard_lt : (univ.filter fun z : Fin n => lt y z).card ≤ m := by
          have := Finset.card_lt_card hsub; omega
        obtain ⟨w, hw_ok, hw_head, hw_last⟩ := ih y hcard_lt hy_v1
        have hw_ne : w ≠ [] := fun h => by simp [h] at hw_head
        let w' := w.dropLast ++ [vOut y, vIn y, vOut x]
        have hwy : w = w.dropLast ++ [vOut y] := by
          have hlast_eq : w.getLast hw_ne = vOut y := by
            rw [List.getLast?_eq_some_getLast hw_ne, Option.some.injEq] at hw_last; exact hw_last
          rw [← hlast_eq]; exact (List.dropLast_append_getLast hw_ne).symm
        have hne_yx : y ≠ x := fun h => hirr x (h ▸ hy_lt)
        refine ⟨w', ?_, ?_, ?_⟩
        · have hstep : IsResWalk k f [vOut y, vIn y, vOut x] :=
            ⟨by simp [resWt, vOut, vIn, hy_v1], by simp [resWt, vIn, vOut, hne_yx, hy_eq1], trivial⟩
          rw [hwy] at hw_ok
          exact (isResWalk_append k f w.dropLast [vIn y, vOut x] (vOut y)).mpr ⟨hw_ok, hstep⟩
        · rw [hwy] at hw_head
          cases hdl : w.dropLast with
          | nil =>
            simp only [hdl, List.nil_append, List.head?_cons] at hw_head
            simp only [w', hdl, List.nil_append, List.head?_cons, hw_head]
          | cons a t =>
            simp only [hdl, List.cons_append, List.head?_cons] at hw_head
            simp only [w', hdl, List.cons_append, List.head?_cons, hw_head]
        · simp [w']
  cases u with
  | inl b =>
    cases b
    · exact ⟨[vS], trivial, rfl, rfl⟩
    · exact ⟨[vS, vT], ⟨by simp [resWt, vS, vT], trivial⟩, rfl, rfl⟩
  | inr p =>
    rcases p with ⟨x, b⟩
    cases b
    · exact ⟨[vS, vIn x], ⟨by simp [resWt, vS, vIn], trivial⟩, rfl, rfl⟩
    · by_cases hv0 : f.fV x = 0
      · exact ⟨[vS, vIn x, vOut x],
          ⟨by simp [resWt, vS, vIn], by simp [resWt, vIn, vOut, hv0], trivial⟩, rfl, rfl⟩
      · have hv1 : f.fV x = 1 := by have := f.hv_le x; omega
        exact hreach_out_active (univ.filter fun y : Fin n => lt x y).card x le_rfl hv1

/-- Active-vertex chain extraction: every `fV x = 1` vertex belongs to a unique chain starting at
`fS = 1` and ending at `fT = 1`, along which `fE x_i x_{i+1} = 1`. -/
private lemma splitFlow_chain_decomposition {n : ℕ} {lt : Fin n → Fin n → Prop}
    (htrans : ∀ a b c, lt a b → lt b c → lt a c) (hirr : ∀ x, ¬ lt x x)
    (f : SplitFlow n lt) :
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
  -- Unique forward step `next? x` and unique backward step `prev? x` on active vertices.
  have huniq_next : ∀ x : Fin n, f.fV x = 1 →
      (f.fT x = 1 ∧ ∀ y, f.fE x y = 0) ∨ (f.fT x = 0 ∧ ∃! y, f.fE x y = 1) := fun x hv1 => by
    have hc := f.hcons_out x
    have hTle := f.fT_le_one x
    by_cases hT1 : f.fT x = 1
    · left; refine ⟨hT1, fun y => ?_⟩
      have h0 : ∑ z : Fin n, f.fE x z = 0 := by omega
      exact Finset.sum_eq_zero_iff.mp h0 y (Finset.mem_univ y)
    · right
      have hT0 : f.fT x = 0 := by omega
      refine ⟨hT0, ?_⟩
      have hsum1 : ∑ z : Fin n, f.fE x z = 1 := by omega
      obtain ⟨y, _, hy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ z, f.fE x z ≠ 0)
      have hy1 : f.fE x y = 1 := by have := f.fE_le_one x y; omega
      refine ⟨y, hy1, fun z hz => ?_⟩
      by_contra hne
      have hge : f.fE x y + f.fE x z ≤ ∑ w : Fin n, f.fE x w := by
        have hsub : ({y, z} : Finset (Fin n)) ⊆ univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w => f.fE x w) hsub
          (fun _ _ _ => Nat.zero_le _)
        rwa [Finset.sum_pair (Ne.symm hne)] at hle
      omega
  have huniq_prev : ∀ x : Fin n, f.fV x = 1 →
      (f.fS x = 1 ∧ ∀ z, f.fE z x = 0) ∨ (f.fS x = 0 ∧ ∃! z, f.fE z x = 1) := fun x hv1 => by
    have hc := f.hcons_in x
    have hSle := f.fS_le_one x
    by_cases hS1 : f.fS x = 1
    · left; refine ⟨hS1, fun z => ?_⟩
      have h0 : ∑ w : Fin n, f.fE w x = 0 := by omega
      exact Finset.sum_eq_zero_iff.mp h0 z (Finset.mem_univ z)
    · right
      have hS0 : f.fS x = 0 := by omega
      refine ⟨hS0, ?_⟩
      have hsum1 : ∑ w : Fin n, f.fE w x = 1 := by omega
      obtain ⟨z, _, hz_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ w, f.fE w x ≠ 0)
      have hz1 : f.fE z x = 1 := by have := f.fE_le_one z x; omega
      refine ⟨z, hz1, fun w hw => ?_⟩
      by_contra hne
      have hge : f.fE z x + f.fE w x ≤ ∑ u : Fin n, f.fE u x := by
        have hsub : ({z, w} : Finset (Fin n)) ⊆ univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u => f.fE u x) hsub
          (fun _ _ _ => Nat.zero_le _)
        rwa [Finset.sum_pair (Ne.symm hne)] at hle
      omega
  -- Build the strictly increasing forward list starting from any active `x`.
  have hbuild_fwd : ∀ m : ℕ, ∀ x : Fin n,
      (univ.filter fun y : Fin n => lt x y).card ≤ m → f.fV x = 1 →
      ∃ (l : List (Fin n)) (hl : l ≠ []), l.Pairwise lt ∧ l.head hl = x ∧
        (∀ y ∈ l, f.fV y = 1) ∧ f.fT (l.getLast hl) = 1 ∧
        (∀ e ∈ walkEdges l, f.fE e.fst e.snd = 1) ∧
        (∀ y z : Fin n, y ∈ l → f.fE y z = 1 → z ∈ l) := by
    intro m
    induction m with
    | zero =>
      intro x hm hv1
      have hno : ∀ y, f.fE x y = 0 := fun y => by
        by_contra hne
        have hlt := f.he_lt x y (Nat.pos_of_ne_zero hne)
        have hpos : 0 < (univ.filter fun z : Fin n => lt x z).card :=
          Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
        omega
      have hT1 : f.fT x = 1 := by
        rcases huniq_next x hv1 with ⟨h1, _⟩ | ⟨_, y, hy, _⟩
        · exact h1
        · rw [hno y] at hy; cases hy
      exact ⟨[x], by simp, by simp, rfl, by simp [hv1], hT1, by simp [walkEdges],
        fun y z hy he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          subst hy; rw [hno z] at he; cases he⟩
    | succ m ih =>
      intro x hm hv1
      rcases huniq_next x hv1 with ⟨hT1, hno⟩ | ⟨_, y, hy1, hy_uniq⟩
      · exact ⟨[x], by simp, by simp, rfl, by simp [hv1], hT1, by simp [walkEdges],
          fun a b ha he => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            subst ha; rw [hno b] at he; cases he⟩
      · have hy_lt : lt x y := f.he_lt x y (by omega)
        have hy_v1 : f.fV y = 1 := by
          have h1 : f.fE x y ≤ ∑ z : Fin n, f.fE z y :=
            Finset.single_le_sum (f := fun z => f.fE z y) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ x)
          have := f.hcons_in y; have := f.hv_le y; omega
        have hsub : (univ.filter fun z : Fin n => lt y z) ⊂ (univ.filter fun z : Fin n => lt x z) :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨fun z hz => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, htrans x y z hy_lt (Finset.mem_filter.mp hz).right⟩,
             fun heq => by
               have : y ∈ univ.filter fun z : Fin n => lt y z :=
                 heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_lt⟩
               exact hirr y (Finset.mem_filter.mp this).right⟩
        obtain ⟨t, ht_ne, ht_pw, ht_head, ht_v1, ht_T1, ht_edges, ht_closed⟩ :=
          ih y (by have := Finset.card_lt_card hsub; omega) hy_v1
        refine ⟨x :: t, List.cons_ne_nil _ _, ?_, rfl, ?_, ?_, ?_, ?_⟩
        · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ht_pw⟩
          cases t with
          | nil => exact absurd rfl ht_ne
          | cons y' t' =>
            simp only [List.head_cons] at ht_head; subst y'
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact hy_lt
            · exact htrans x y z hy_lt (List.rel_of_pairwise_cons ht_pw hz')
        · intro z hz; rcases List.mem_cons.mp hz with rfl | hz'
          · exact hv1
          · exact ht_v1 z hz'
        · rw [List.getLast_cons ht_ne]; exact ht_T1
        · intro e he
          cases t with
          | nil => exact absurd rfl ht_ne
          | cons y' t' =>
            simp only [List.head_cons] at ht_head; subst y'
            simp only [walkEdges, List.mem_cons] at he
            rcases he with rfl | he'
            · exact hy1
            · exact ht_edges e he'
        · intro a b ha he
          rcases List.mem_cons.mp ha with hax | ha'
          · rw [hax] at he
            have hb : b = y := hy_uniq b he
            subst b
            have hy_in : y ∈ t := by rw [← ht_head]; exact List.head_mem ht_ne
            exact List.mem_cons_of_mem x hy_in
          · exact List.mem_cons_of_mem x (ht_closed a b ha' he)
  -- Helper: every active `x` reaches some start `s` with `fS s = 1` walking backwards along `fE`.
  have hreach_start : ∀ m : ℕ, ∀ x : Fin n,
      (univ.filter fun z : Fin n => lt z x).card ≤ m → f.fV x = 1 →
      ∃ s : Fin n, f.fS s = 1 ∧ (s = x ∨ ∃ (l : List (Fin n)) (hl : l ≠ []), l.head hl = s ∧
        l.getLast hl = x ∧ ∀ e ∈ walkEdges l, f.fE e.fst e.snd = 1) := by
    intro m
    induction m with
    | zero =>
      intro x hm hv1
      have hno : ∀ z, f.fE z x = 0 := fun z => by
        by_contra hne
        have hlt := f.he_lt z x (Nat.pos_of_ne_zero hne)
        have hpos : 0 < (univ.filter fun w : Fin n => lt w x).card :=
          Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
        omega
      have hS1 : f.fS x = 1 := by
        rcases huniq_prev x hv1 with ⟨h1, _⟩ | ⟨_, z, hz, _⟩
        · exact h1
        · rw [hno z] at hz; cases hz
      exact ⟨x, hS1, Or.inl rfl⟩
    | succ m ih =>
      intro x hm hv1
      rcases huniq_prev x hv1 with ⟨hS1, _⟩ | ⟨_, z, hz1, _⟩
      · exact ⟨x, hS1, Or.inl rfl⟩
      · have hz_lt : lt z x := f.he_lt z x (by omega)
        have hz_v1 : f.fV z = 1 := by
          have h1 : f.fE z x ≤ ∑ y : Fin n, f.fE z y :=
            Finset.single_le_sum (f := fun y => f.fE z y) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ x)
          have := f.hcons_out z; have := f.hv_le z; omega
        have hsub : (univ.filter fun w : Fin n => lt w z) ⊂ (univ.filter fun w : Fin n => lt w x) :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨fun w hw => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, htrans w z x (Finset.mem_filter.mp hw).right hz_lt⟩,
             fun heq => by
               have : z ∈ univ.filter fun w : Fin n => lt w z :=
                 heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_lt⟩
               exact hirr z (Finset.mem_filter.mp this).right⟩
        obtain ⟨s, hs1, hpath⟩ := ih z (by have := Finset.card_lt_card hsub; omega) hz_v1
        refine ⟨s, hs1, Or.inr ?_⟩
        rcases hpath with hsz | ⟨l, hl_ne, hl_head, hl_last, hl_edges⟩
        · exact ⟨[z, x], by simp, hsz.symm, rfl, by simp [walkEdges, hz1]⟩
        · refine ⟨l ++ [x], by simp, by simp [List.head_append_of_ne_nil hl_ne, hl_head],
            by simp, fun e he => ?_⟩
          have hl_eq : l = l.dropLast ++ [z] := by
            rw [← hl_last]; exact (List.dropLast_append_getLast hl_ne).symm
          rw [hl_eq, List.append_assoc] at he
          have he' : e ∈ walkEdges (l.dropLast ++ [z]) ++ walkEdges [z, x] := by
            rwa [← walkEdges_append l.dropLast [x] z]
          rcases List.mem_append.mp he' with h1 | h2
          · exact hl_edges e (hl_eq.symm ▸ h1)
          · simp only [walkEdges, List.mem_singleton] at h2; subst h2; exact hz1
  let starts := univ.filter fun x : Fin n => f.fS x = 1
  have hbuild_start : ∀ s ∈ starts,
      ∃ (l : List (Fin n)) (hl : l ≠ []), l.Pairwise lt ∧ l.head hl = s ∧
        (∀ y ∈ l, f.fV y = 1) ∧ f.fT (l.getLast hl) = 1 ∧
        (∀ e ∈ walkEdges l, f.fE e.fst e.snd = 1) ∧
        (∀ y z : Fin n, y ∈ l → f.fE y z = 1 → z ∈ l) := fun s hs => by
    have hS1 : f.fS s = 1 := (Finset.mem_filter.mp hs).right
    have hv1 : f.fV s = 1 := by have := f.hcons_in s; have := f.hv_le s; omega
    exact hbuild_fwd (univ.filter fun y : Fin n => lt s y).card s le_rfl hv1
  choose chainL hL_ne hL_pw hL_head hL_v1 hL_T1 hL_edges hL_closed using hbuild_start
  let activeChains : Finset (Finset (Fin n)) :=
    starts.attach.image fun s => (chainL s.val s.property).toFinset
  let inactiveChains : Finset (Finset (Fin n)) :=
    (univ.filter fun x : Fin n => f.fV x = 0).image fun x => {x}
  let 𝒞 := activeChains ∪ inactiveChains
  -- Helper: if `x ∈ chainL s hs` and `y` reaches `x` along `fE = 1`, then `s` is uniquely
  -- determined.
  have hchain_disj : ∀ s₁ (h₁ : s₁ ∈ starts) s₂ (h₂ : s₂ ∈ starts), s₁ ≠ s₂ →
      Disjoint (chainL s₁ h₁).toFinset (chainL s₂ h₂).toFinset := by
    intro s₁ h₁ s₂ h₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    have hback : ∀ (m : ℕ) (u : Fin n),
        (univ.filter fun z : Fin n => lt z u).card ≤ m →
        u ∈ chainL s₁ h₁ → u ∈ chainL s₂ h₂ → False := by
      intro m
      induction m with
      | zero =>
        intro u hm hu₁ hu₂
        have hu_prev_none : ∀ z, f.fE z u = 0 := fun z => by
          by_contra hne0
          have hlt := f.he_lt z u (Nat.pos_of_ne_zero hne0)
          have hpos : 0 < (univ.filter fun w : Fin n => lt w u).card :=
            Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
          omega
        have hhead_eq : ∀ s (hs : s ∈ starts), u ∈ chainL s hs → u = s := fun s hs hu => by
          have hneL := hL_ne s hs
          cases hEq : chainL s hs with
          | nil => exact absurd hEq hneL
          | cons a t =>
            have ha : a = s := by simpa [hEq] using hL_head s hs
            rw [hEq] at hu
            rcases List.mem_cons.mp hu with rfl | hut
            · exact ha
            · -- Any element in `t` has a predecessor in `a :: t` with `fE = 1`!
              have hpred : ∀ (hd : Fin n) (tl : List (Fin n)), u ∈ tl →
                  (∀ e ∈ walkEdges (hd :: tl), f.fE e.fst e.snd = 1) →
                  ∃ z, f.fE z u = 1 := fun hd tl hutl hed => by
                induction tl generalizing hd with
                | nil => cases hutl
                | cons b tl' ihtl =>
                  rcases List.mem_cons.mp hutl with rfl | hutl'
                  · exact ⟨hd, hed (hd, u) (by simp [walkEdges])⟩
                  · exact ihtl b hutl' (fun e he => hed e (by simp [walkEdges, he]))
              obtain ⟨z, hz1⟩ := hpred a t hut (hEq ▸ hL_edges s hs)
              rw [hu_prev_none z] at hz1; cases hz1
        exact hne ((hhead_eq s₁ h₁ hu₁).symm.trans (hhead_eq s₂ h₂ hu₂))
      | succ m ih =>
        intro u hm hu₁ hu₂
        have hv1 : f.fV u = 1 := hL_v1 s₁ h₁ u hu₁
        have hpred_in : ∀ s (hs : s ∈ starts), u ∈ chainL s hs →
            u = s ∨ ∃ z ∈ chainL s hs, f.fE z u = 1 := fun s hs hu => by
          have hneL := hL_ne s hs
          cases hEq : chainL s hs with
          | nil => exact absurd hEq hneL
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
        rcases hpred_in s₁ h₁ hu₁ with hus1 | ⟨z₁, hz₁_mem, hz₁_e⟩
        · rcases hpred_in s₂ h₂ hu₂ with hus2 | ⟨z₂, _, hz₂_e⟩
          · exact hne (hus1.symm.trans hus2)
          · have hS1 : f.fS u = 1 := by rw [hus1]; exact (Finset.mem_filter.mp h₁).right
            rcases huniq_prev u hv1 with ⟨_, hno⟩ | ⟨hS0, _⟩
            · rw [hno z₂] at hz₂_e; cases hz₂_e
            · omega
        · rcases hpred_in s₂ h₂ hu₂ with hus2 | ⟨z₂, hz₂_mem, hz₂_e⟩
          · have hS2 : f.fS u = 1 := by rw [hus2]; exact (Finset.mem_filter.mp h₂).right
            rcases huniq_prev u hv1 with ⟨_, hno⟩ | ⟨hS0, _⟩
            · rw [hno z₁] at hz₁_e; cases hz₁_e
            · omega
          · have hz_eq : z₁ = z₂ := by
              rcases huniq_prev u hv1 with ⟨_, hno⟩ | ⟨_, z₀, _, huniq⟩
              · rw [hno z₁] at hz₁_e; cases hz₁_e
              · exact (huniq z₁ hz₁_e).trans (huniq z₂ hz₂_e).symm
            subst hz_eq
            have hlt_z : lt z₁ u := f.he_lt z₁ u (by omega)
            have hsub : (univ.filter fun w : Fin n => lt w z₁) ⊂
                (univ.filter fun w : Fin n => lt w u) :=
              Finset.ssubset_iff_subset_ne.mpr
                ⟨fun w hw => Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, htrans w z₁ u (Finset.mem_filter.mp hw).right hlt_z⟩,
                 fun heq => by
                   have : z₁ ∈ univ.filter fun w : Fin n => lt w z₁ :=
                     heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_z⟩
                   exact hirr z₁ (Finset.mem_filter.mp this).right⟩
            exact ih z₁ (by have := Finset.card_lt_card hsub; omega) hz₁_mem hz₂_mem
    exact hback (univ.filter fun z : Fin n => lt z x).card x le_rfl
      (List.mem_toFinset.mp hx₁) (List.mem_toFinset.mp hx₂)
  refine ⟨𝒞, starts, fun x => by simp [starts], ?_, ?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_union.mp hC with hact | hinact
    · obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hact
      have hs_in : s ∈ chainL s hs := by
        have h := List.head_mem (hL_ne s hs); rwa [hL_head s hs] at h
      refine ⟨⟨s, List.mem_toFinset.mpr hs_in⟩, ?_⟩
      intro a ha b hb _
      have ha' : a ∈ chainL s hs := List.mem_toFinset.mp ha
      have hb' : b ∈ chainL s hs := List.mem_toFinset.mp hb
      have hpw := hL_pw s hs
      -- In a `Pairwise lt` list, any two elements are comparable by `lt`.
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
      rcases hcomp _ hpw ha' hb' with h1 | rfl | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl h2)
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hinact
      exact ⟨Finset.singleton_nonempty x, by simp [IsChain]⟩
  · intro C₁ h₁ C₂ h₂ hne
    rcases Finset.mem_union.mp h₁ with ha₁ | hi₁ <;> rcases Finset.mem_union.mp h₂ with ha₂ | hi₂
    · obtain ⟨⟨s₁, hs₁⟩, _, rfl⟩ := Finset.mem_image.mp ha₁
      obtain ⟨⟨s₂, hs₂⟩, _, rfl⟩ := Finset.mem_image.mp ha₂
      have hsne : s₁ ≠ s₂ := fun h => hne (by subst h; rfl)
      exact hchain_disj s₁ hs₁ s₂ hs₂ hsne
    · obtain ⟨⟨s₁, hs₁⟩, _, rfl⟩ := Finset.mem_image.mp ha₁
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi₂
      refine Finset.disjoint_right.mpr fun y hy hy1 => ?_
      rw [Finset.mem_singleton.mp hy] at hy1
      have h0 : f.fV x = 0 := (Finset.mem_filter.mp hx).right
      have h1 : f.fV x = 1 := hL_v1 s₁ hs₁ x (List.mem_toFinset.mp hy1)
      omega
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi₁
      obtain ⟨⟨s₂, hs₂⟩, _, rfl⟩ := Finset.mem_image.mp ha₂
      refine Finset.disjoint_left.mpr fun y hy hy2 => ?_
      rw [Finset.mem_singleton.mp hy] at hy2
      have h0 : f.fV x = 0 := (Finset.mem_filter.mp hx).right
      have h1 : f.fV x = 1 := hL_v1 s₂ hs₂ x (List.mem_toFinset.mp hy2)
      omega
    · obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hi₁
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hi₂
      exact Finset.disjoint_singleton.mpr fun h => hne (h ▸ rfl)
  · ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    by_cases hv0 : f.fV x = 0
    · exact ⟨{x}, Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩, rfl⟩), Finset.mem_singleton_self x⟩
    · have hv1 : f.fV x = 1 := by have := f.hv_le x; omega
      obtain ⟨s, hs1, hpath⟩ := hreach_start (univ.filter fun z : Fin n => lt z x).card x le_rfl hv1
      have hs_mem : s ∈ starts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1⟩
      refine ⟨(chainL s hs_mem).toFinset, Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨s, hs_mem⟩, Finset.mem_attach _ _, rfl⟩),
        List.mem_toFinset.mpr ?_⟩
      have hs_in : s ∈ chainL s hs_mem := by
        have h := List.head_mem (hL_ne s hs_mem); rwa [hL_head s hs_mem] at h
      rcases hpath with rfl | ⟨l, hl_ne, hl_head, hl_last, hl_edges⟩
      · exact hs_in
      · have hmem_all : ∀ (L : List (Fin n)) (hL : L ≠ []), L.head hL ∈ chainL s hs_mem →
            (∀ e ∈ walkEdges L, f.fE e.fst e.snd = 1) → L.getLast hL ∈ chainL s hs_mem := by
          intro L
          induction L with
          | nil => intro h; exact absurd rfl h
          | cons a t ihL =>
            intro _ ha hed
            cases t with
            | nil => exact ha
            | cons b t' =>
              have hb : b ∈ chainL s hs_mem :=
                hL_closed s hs_mem a b ha (hed (a, b) (by simp [walkEdges]))
              exact ihL (List.cons_ne_nil _ _) hb (fun e he => hed e (by simp [walkEdges, he]))
        rw [← hl_last]
        exact hmem_all l hl_ne (by rw [hl_head]; exact hs_in) hl_edges
  · intro C hC
    rcases Finset.mem_union.mp hC with hact | hinact
    · obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hact
      right
      have hnd : (chainL s hs).Nodup :=
        List.Pairwise.imp (R := lt) (S := (· ≠ ·)) (fun hlt hab => hirr _ (hab ▸ hlt)) (hL_pw s hs)
      have hS_head : f.fS ((chainL s hs).head (hL_ne s hs)) = 1 := by
        rw [hL_head s hs]; exact (Finset.mem_filter.mp hs).right
      exact ⟨chainL s hs, hL_ne s hs, hnd, rfl, hL_v1 s hs, hS_head, hL_T1 s hs, hL_edges s hs⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hinact
      exact Or.inl ⟨x, rfl, (Finset.mem_filter.mp hx).right⟩

private lemma greene_kleitman_strong_pos {n k : ℕ} (hk : 1 ≤ k)
    (lt : Fin n → Fin n → Prop)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c) (hirr : ∀ x, ¬ lt x x) :
    ∃ (A : Fin k → Finset (Fin n)) (𝒞 : Finset (Finset (Fin n))),
      (∀ j, ∀ x ∈ A j, ∀ y ∈ A j, ¬ lt x y) ∧
      Pairwise (fun j₁ j₂ => Disjoint (A j₁) (A j₂)) ∧
      (∀ C ∈ 𝒞, C.Nonempty ∧ IsChain (fun a b => lt a b ∨ a = b) (C : Set (Fin n))) ∧
      (𝒞 : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      𝒞.biUnion id = univ ∧
      ∑ C ∈ 𝒞, min C.card k ≤ (univ.biUnion A).card := by
  classical
  -- Encode valid `SplitFlow n lt` into a finite type `Fin 2`-tables to pick a global min-cost flow.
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
  let f : SplitFlow n lt := toFlow t0 (Finset.mem_filter.mp ht0_mem).right
  have hf_min : ∀ f' : SplitFlow n lt, f.cost k ≤ f'.cost k := fun f' => by
    have h1 := ht0_min (ofFlow f')
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hofFlow_valid f'⟩)
    simpa [costT, SplitFlow.cost, f, toFlow, ofFlow] using h1
  -- Consequently `G_f` has NO negative simple cycle!
  have hno_neg : ∀ (v : SplitV n) (l : List (SplitV n)),
      IsResWalk k f (v :: l ++ [v]) → (v :: l).Nodup → 0 ≤ walkWt k f (v :: l ++ [v]) := by
    intro v l hw hnd
    obtain ⟨f', hf'_cost⟩ := exists_flow_cost_add_of_simple_cycle hirr f hw hnd
    have := hf_min f'
    linarith
  -- Shortest-path potential `d : SplitV n → ℤ` via minimum over nodup walks (length `≤ |SplitV
  -- n|`).
  let Nv : ℕ := Fintype.card (SplitV n)
  let simpleWalks (u : SplitV n) : Set ℤ :=
    {c : ℤ | ∃ w : List (SplitV n), w.Nodup ∧ IsResWalk k f w ∧
      w.head? = some vS ∧ w.getLast? = some u ∧ walkWt k f w = c}
  -- All nodup walks have length `≤ Nv`, so `simpleWalks u` is finite and nonempty!
  have hsw_fin_ne : ∀ u : SplitV n, ∃ c : ℤ, c ∈ simpleWalks u ∧ ∀ c' ∈ simpleWalks u, c ≤ c' := by
    intro u
    -- Embed nodup walks of length `≤ Nv` into `Σ L : Fin (Nv + 1), Fin L.val → SplitV n`.
    let Widx := Σ L : Fin (Nv + 1), Fin L.val → SplitV n
    let toList (p : Widx) : List (SplitV n) := List.ofFn p.snd
    let good : Finset Widx := univ.filter fun p =>
      (toList p).Nodup ∧ IsResWalk k f (toList p) ∧
        (toList p).head? = some vS ∧ (toList p).getLast? = some u
    have hgood_ne : good.Nonempty := by
      obtain ⟨w₀, hw₀_ok, hw₀_h, hw₀_l⟩ := exists_resWalk_from_vS htrans hirr (k := k) f u
      obtain ⟨w, hw_nd, hw_ok, hw_h, hw_l, _⟩ :=
        exists_nodup_walk_le hno_neg w₀.length w₀ le_rfl hw₀_ok
      have hw_len : w.length ≤ Nv := by
        calc w.length = w.toFinset.card := (List.toFinset_card_of_nodup hw_nd).symm
          _ ≤ Fintype.card (SplitV n) := Finset.card_le_univ _
      let p : Widx := ⟨⟨w.length, Nat.lt_succ_of_le hw_len⟩, fun i => w[i.val]⟩
      have htl : toList p = w := List.ofFn_getElem
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [htl]; exact ⟨hw_nd, hw_ok, hw_h.trans hw₀_h, hw_l.trans hw₀_l⟩
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := good.exists_min_image (fun p => walkWt k f (toList p)) hgood_ne
    obtain ⟨hnd0, hok0, hh0, hl0⟩ := (Finset.mem_filter.mp hp₀_mem).right
    refine ⟨walkWt k f (toList p₀), ⟨toList p₀, hnd0, hok0, hh0, hl0, rfl⟩, ?_⟩
    rintro c' ⟨w, hw_nd, hw_ok, hw_h, hw_l, rfl⟩
    have hw_len : w.length ≤ Nv := by
      calc w.length = w.toFinset.card := (List.toFinset_card_of_nodup hw_nd).symm
        _ ≤ Fintype.card (SplitV n) := Finset.card_le_univ _
    let p : Widx := ⟨⟨w.length, Nat.lt_succ_of_le hw_len⟩, fun i => w[i.val]⟩
    have htl : toList p = w := List.ofFn_getElem
    have hp_mem : p ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [htl]; exact ⟨hw_nd, hw_ok, hw_h, hw_l⟩⟩
    simpa [htl] using hp₀_min p hp_mem
  choose d hd_mem hd_min using hsw_fin_ne
  -- Triangle inequality `d w ≤ d u + wt` for every residual arc `(u, w, wt)`.
  have hd_le : ∀ u w : SplitV n, ∀ wt : ℤ, resWt k f u w = some wt → d w ≤ d u + wt := by
    intro u w wt hwt
    obtain ⟨wl, _, hwl_ok, hwl_h, hwl_l, hwl_wt⟩ := hd_mem u
    have hwl_ne : wl ≠ [] := fun h => by simp [h] at hwl_h
    have hwl_eq : wl = wl.dropLast ++ [u] := by
      have hlast : wl.getLast hwl_ne = u := by
        rw [List.getLast?_eq_some_getLast hwl_ne, Option.some.injEq] at hwl_l; exact hwl_l
      rw [← hlast]; exact (List.dropLast_append_getLast hwl_ne).symm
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
  have hdS_eq : d vS = 0 := by
    have hle : d vS ≤ 0 := hd_min vS 0 ⟨[vS], by simp, trivial, rfl, rfl, rfl⟩
    obtain ⟨wl, hnd, hok, hh, hl, hwt⟩ := hd_mem vS
    have hge : 0 ≤ d vS := by
      cases wl with
      | nil => exact absurd hok id
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        cases t with
        | nil => simp [walkWt] at hwt; omega
        | cons b t' =>
          have hlast_eq : (vS :: b :: t').getLast (List.cons_ne_nil _ _) = vS := by
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at hl
            exact hl
          have hmem : vS ∈ b :: t' := by
            rw [← hlast_eq]; exact List.getLast_mem (List.cons_ne_nil _ _)
          exact absurd hmem (List.nodup_cons.mp hnd).left
    omega
  have hdT_eq : d vT = 0 := by
    have h1 := hd_le vS vT 0 (by simp [resWt, vS, vT])
    have h2 := hd_le vT vS 0 (by simp [resWt, vS, vT])
    omega
  -- Clamped potentials `pIn x, pOut x ∈ [0, k]`.
  let pIn (x : Fin n) : ℕ := (max 0 (d (vIn x))).toNat
  let pOut (x : Fin n) : ℕ := (min (k : ℤ) (d (vOut x))).toNat
  have hdIn_le : ∀ x, d (vIn x) ≤ k := fun x => by
    have := hd_le vS (vIn x) k (by simp [resWt, vS, vIn]); omega
  have hdOut_ge : ∀ x, 0 ≤ d (vOut x) := fun x => by
    have := hd_le (vOut x) vT 0 (by simp [resWt, vOut, vT]); omega
  have hpIn_le : ∀ x, pIn x ≤ k := fun x => by
    dsimp only [pIn]; have := hdIn_le x; omega
  have hpOut_le : ∀ x, pOut x ≤ k := fun x => by
    dsimp only [pOut]; have := hdOut_ge x; omega
  have hp_mono : ∀ x y : Fin n, lt x y → pIn y ≤ pOut x := fun x y hxy => by
    have hne : x ≠ y := fun h => hirr x (h ▸ hxy)
    have hle := hd_le (vOut x) (vIn y) 0 (by simp [resWt, vOut, vIn, hne, hxy])
    have h1 := hdIn_le y; have h2 := hdOut_ge x
    dsimp only [pIn, pOut]; omega
  -- Define `U` and its partition into `k` antichains `A : Fin k → Finset (Fin n)`.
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
    · rintro ⟨_, hxU, _⟩; exact hxU
    · intro hxU
      have hltU : pOut x < pIn x := (Finset.mem_filter.mp hxU).right
      have hleK := hpIn_le x
      exact ⟨⟨pIn x - 1, by omega⟩, hxU, rfl⟩
  -- Extract the chain partition `𝒞` of `f` and verify `min C.card k ≤ (U ∩ C).card` for each `C`.
  obtain ⟨𝒞, _, _, h𝒞_ch, h𝒞_disj, h𝒞_cover, h𝒞_struct⟩ :=
    splitFlow_chain_decomposition htrans hirr f
  have hU_ge : ∑ C ∈ 𝒞, min C.card k ≤ U.card := by
    have hU_eq : U.card = ∑ C ∈ 𝒞, (U ∩ C).card := by
      have hbi : 𝒞.biUnion (fun C => U ∩ C) = U := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · rintro ⟨_, _, hx, _⟩; exact hx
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
      have h1 := hdIn_le x; have h2 := hdOut_ge x
      have hxU : x ∈ U :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [pIn, pOut]; omega⟩
      have hcap_x : U ∩ {x} = {x} := by ext y; simp [hxU]
      rw [hcap_x, Finset.card_singleton]; exact min_le_left _ _
    · -- Active chain `l`: telescoping `(pIn x : ℤ) - (pOut x : ℤ)` along `l` equals `k`!
      have hpIn_head : pIn (l.head hne) = k := by
        have h1 := hd_le (vIn (l.head hne)) vS (-(k : ℤ)) (by simp [resWt, vIn, vS, hS1])
        have h2 := hdIn_le (l.head hne)
        dsimp only [pIn]; omega
      have hpOut_last : pOut (l.getLast hne) = 0 := by
        have h1 := hd_le vT (vOut (l.getLast hne)) 0 (by simp [resWt, vT, vOut, hT1])
        have h2 := hdOut_ge (l.getLast hne)
        dsimp only [pOut]; omega
      have hp_step : ∀ e ∈ walkEdges l, pIn e.snd = pOut e.fst := fun e he => by
        have he1 := hedges e he
        have hlt_e : lt e.fst e.snd := f.he_lt e.fst e.snd (by omega)
        have hne_e : e.fst ≠ e.snd := fun h => hirr e.fst (h ▸ hlt_e)
        have h1 := hd_le (vOut e.fst) (vIn e.snd) 0 (by simp [resWt, vOut, vIn, hne_e, hlt_e])
        have h2 := hd_le (vIn e.snd) (vOut e.fst) 0 (by simp [resWt, vIn, vOut, Ne.symm hne_e, he1])
        have h3 := hdIn_le e.snd; have h4 := hdOut_ge e.fst
        dsimp only [pIn, pOut]; omega
      have hp_diff_le : ∀ x ∈ l, (pIn x : ℤ) - (pOut x : ℤ) ≤ 1 := fun x hx => by
        have h1 := hd_le (vOut x) (vIn x) 1 (by simp [resWt, vOut, vIn, hv1 x hx])
        have h2 := hdIn_le x; have h3 := hdOut_ge x
        dsimp only [pIn, pOut]; omega
      -- Telescoping lemma on lists.
      have htelescope : ∀ (L : List (Fin n)) (hL : L ≠ []),
          (∀ e ∈ walkEdges L, pIn e.snd = pOut e.fst) →
          (L.map fun x => (pIn x : ℤ) - (pOut x : ℤ)).sum =
            (pIn (L.head hL) : ℤ) - (pOut (L.getLast hL) : ℤ) := by
        intro L
        induction L with
        | nil => intro h; exact absurd rfl h
        | cons a t ihL =>
          intro _ hst
          cases t with
          | nil => simp
          | cons b t' =>
            have hstep_ab : pIn b = pOut a := hst (a, b) (by simp [walkEdges])
            have ih' := ihL (List.cons_ne_nil _ _) (fun e he => hst e (by simp [walkEdges, he]))
            simp only [List.map_cons, List.sum_cons, List.head_cons,
              List.getLast_cons (List.cons_ne_nil _ _)] at ih' ⊢
            rw [ih', hstep_ab]; ring
      have hsum_eq_k : ∑ x ∈ l.toFinset, ((pIn x : ℤ) - (pOut x : ℤ)) = (k : ℤ) := by
        rw [List.sum_toFinset _ hnd, htelescope l hne hp_step, hpIn_head, hpOut_last]; simp
      have hsum_le_card : ∑ x ∈ l.toFinset, ((pIn x : ℤ) - (pOut x : ℤ)) ≤
          ((U ∩ l.toFinset).card : ℤ) := by
        have hcard_sum : ((U ∩ l.toFinset).card : ℤ) =
            ∑ x ∈ l.toFinset, if x ∈ U then (1 : ℤ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext x; simp [and_comm]
        rw [hcard_sum]
        refine Finset.sum_le_sum fun x hx => ?_
        have hxl : x ∈ l := List.mem_toFinset.mp hx
        have h1 := hp_diff_le x hxl
        by_cases hxU : x ∈ U
        · simp [hxU, h1]
        · simp only [hxU, ↓reduceIte]
          have hge : pIn x ≤ pOut x := by
            by_contra hlt'; exact hxU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          omega
      have hk_le : k ≤ (U ∩ l.toFinset).card := by omega
      exact (min_le_right _ _).trans hk_le
  exact ⟨A, 𝒞, hA_anti, hA_disj, h𝒞_ch, h𝒞_disj, h𝒞_cover, hA_union.symm ▸ hU_ge⟩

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
      ⟨?_, ?_, ?_⟩, ?_⟩
    · intro C hC; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
      exact ⟨Finset.singleton_nonempty x, by simp [IsChain]⟩
    · intro C₁ h₁ C₂ h₂ hne
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp h₂
      exact Finset.disjoint_singleton.mpr fun h => hne (h ▸ rfl)
    · ext x; simp
    · simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    let n := Fintype.card P
    let e : P ≃ Fin n := Fintype.equivFin P
    let lt : Fin n → Fin n → Prop := fun a b => e.symm a < e.symm b
    obtain ⟨A, 𝒞, hA_anti, hA_disj, h𝒞_ch, h𝒞_disj, h𝒞_cover, hge⟩ :=
      greene_kleitman_strong_pos hk1 lt (fun _ _ _ => lt_trans) (fun _ => lt_irrefl _)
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
      refine ⟨?_, ?_, ?_⟩
      · intro C' hC'
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
        obtain ⟨hCne, hCch⟩ := h𝒞_ch C hC
        refine ⟨hCne.map, fun x hx y hy _ => ?_⟩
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
        ext x; simp [U', A']
      rw [heq, Finset.card_map]
    have hsum_eq : ∑ C' ∈ 𝒞', min C'.card k = ∑ C ∈ 𝒞, min C.card k := by
      rw [Finset.sum_image (fun C₁ _ C₂ _ h => Finset.map_injective _ h)]
      exact Finset.sum_congr rfl fun C _ => by rw [Finset.card_map]
    exact ⟨U', 𝒞', hU', h𝒞',
      le_antisymm (greene_kleitman_weak hU' h𝒞') (by rw [hU'_card, hsum_eq]; exact hge)⟩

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
            min_eq_right (Finset.card_pos.mpr (h𝒞.left C hC).left)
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

/-! ### 2. Erdős–Ko–Rado star rigidity, Hilton–Milner (1967), & Katona (1964) -/

/-- A family `ℱ` of finite sets is `t`-intersecting if every pair of members meets in at least `t`
elements. -/
@[expose] def IsTIntersecting {α : Type u} [DecidableEq α] (t : ℕ)
    (ℱ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, t ≤ (A ∩ B).card

/-- The canonical full `k`-uniform star centered at `x : Fin n`. -/
@[expose] def starUniformFamily (n k : ℕ) (x : Fin n) : Finset (Finset (Fin n)) :=
  (univ.powersetCard k).filter (fun A => x ∈ A)

/-- The canonical Hilton–Milner non-trivial `1`-intersecting `k`-uniform family on `Fin n`. -/
@[expose] def hiltonMilnerFamily (n k : ℕ) : Finset (Finset (Fin n)) :=
  let B₀ : Finset (Fin n) := univ.filter (fun x : Fin n => 1 ≤ x.val ∧ x.val ≤ k)
  insert B₀ ((univ.powersetCard k).filter fun A =>
    (A.filter fun x : Fin n => x.val = 0).Nonempty ∧ (A ∩ B₀).Nonempty)

/-- The `ℓ`-shadow of a set family `𝒢` on `Fin n`: all `ℓ`-element subsets of members of `𝒢`. -/
@[expose] def layerShadow {n : ℕ} (ℓ : ℕ) (𝒢 : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  𝒢.biUnion (fun A => A.powersetCard ℓ)

/-- Katona's exact maximum cardinality of a `t`-intersecting family in `𝒫(Fin n)` (`1 ≤ t ≤ n`). -/
@[expose] def katonaBound (n t : ℕ) : ℕ :=
  if (n + t) % 2 = 0 then
    ∑ i ∈ Finset.Icc ((n + t) / 2) n, n.choose i
  else
    2 * ∑ i ∈ Finset.Icc ((n + t - 1) / 2) (n - 1), (n - 1).choose i

/-- Matching extremal `t`-intersecting family on `Fin n` for both parities of `n + t`. -/
@[expose] def katonaExtremalFamily (n t : ℕ) : Finset (Finset (Fin n)) :=
  if (n + t) % 2 = 0 then
    univ.filter (fun A : Finset (Fin n) => (n + t) / 2 ≤ A.card)
  else
    univ.filter (fun A : Finset (Fin n) =>
      (n + t - 1) / 2 ≤ (A.filter (fun x : Fin n => 1 ≤ x.val)).card)

section LeftShiftingEngine

private def shiftSet {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  if j ∈ A ∧ i ∉ A then insert i (A.erase j) else A

private def shiftFam {n : ℕ} (i j : Fin n) (ℱ : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  ℱ.image fun A => if shiftSet i j A ∈ ℱ then A else shiftSet i j A

private def famWeight {n : ℕ} (ℱ : Finset (Finset (Fin n))) : ℕ :=
  ∑ A ∈ ℱ, ∑ x ∈ A, x.val

private lemma card_shiftSet {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) :
    (shiftSet i j A).card = A.card := by
  dsimp only [shiftSet]
  split_ifs with h
  · have hni : i ∉ A.erase j := fun hi => h.right (Finset.mem_of_mem_erase hi)
    rw [Finset.card_insert_of_notMem hni, Finset.card_erase_of_mem h.left]
    have := Finset.card_pos.mpr ⟨j, h.left⟩; omega
  · rfl

private lemma shiftSet_idemp {n : ℕ} {i j : Fin n} (A : Finset (Fin n)) :
    shiftSet i j (shiftSet i j A) = shiftSet i j A := by
  dsimp only [shiftSet]
  by_cases h1 : j ∈ A ∧ i ∉ A
  · simp [h1]
  · simp [h1]

private lemma shiftSet_eq_iff {n : ℕ} {i j : Fin n} {A B : Finset (Fin n)}
    (hA : j ∈ A ∧ i ∉ A) (hB : j ∈ B ∧ i ∉ B) :
    shiftSet i j A = shiftSet i j B → A = B := by
  intro heq
  dsimp only [shiftSet] at heq
  rw [ite_eq_left hA, ite_eq_left hB] at heq
  ext x
  by_cases hxi : x = i
  · subst hxi; simp [hA.right, hB.right]
  · by_cases hxj : x = j
    · subst hxj; simp [hA.left, hB.left]
    · have h1 := Finset.ext_iff.mp heq x
      simp only [Finset.mem_insert, Finset.mem_erase, hxi, hxj, false_or, ne_eq,
        not_false_eq_true, true_and] at h1
      exact h1

private lemma card_shiftFam {n : ℕ} {i j : Fin n} (ℱ : Finset (Finset (Fin n))) :
    (shiftFam i j ℱ).card = ℱ.card := by
  refine Finset.card_image_of_injOn fun A hA B hB heq => ?_
  split_ifs at heq with h1 h2 h2
  · exact heq
  · exfalso
    have hAs : shiftSet i j A = A := by rw [heq]; exact shiftSet_idemp B
    exact h2 (by rw [← heq, ← hAs]; exact h1)
  · exfalso
    have hBs : shiftSet i j B = B := by rw [← heq]; exact shiftSet_idemp A
    exact h1 (by rw [heq, ← hBs]; exact h2)
  · have hAj : j ∈ A ∧ i ∉ A := by
      by_contra hnot; have : shiftSet i j A = A := by simp [shiftSet, hnot]
      rw [this] at h1; exact h1 hA
    have hBj : j ∈ B ∧ i ∉ B := by
      by_contra hnot; have : shiftSet i j B = B := by simp [shiftSet, hnot]
      rw [this] at h2; exact h2 hB
    exact shiftSet_eq_iff hAj hBj heq

private lemma shiftFam_subset_powersetCard {n k : ℕ} (i j : Fin n)
    {ℱ : Finset (Finset (Fin n))} (hunif : ℱ ⊆ univ.powersetCard k) :
    shiftFam i j ℱ ⊆ univ.powersetCard k := by
  intro A' hA'
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
  have hAk : A.card = k := (Finset.mem_powersetCard.mp (hunif hA)).right
  refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
  split_ifs
  · exact hAk
  · rw [card_shiftSet, hAk]

private lemma mem_shiftFam_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {ℱ : Finset (Finset (Fin n))} {A' : Finset (Fin n)} :
    A' ∈ shiftFam i j ℱ ↔
      (A' ∈ ℱ ∧ shiftSet i j A' ∈ ℱ) ∨
      (A' ∉ ℱ ∧ i ∈ A' ∧ j ∉ A' ∧ insert j (A'.erase i) ∈ ℱ) := by
  constructor
  · intro hA'
    obtain ⟨A, hA, hEq⟩ := Finset.mem_image.mp hA'
    by_cases hs : shiftSet i j A ∈ ℱ
    · rw [ite_eq_left hs] at hEq; subst hEq; exact Or.inl ⟨hA, hs⟩
    · rw [ite_eq_right hs] at hEq; subst hEq
      have hAj : j ∈ A ∧ i ∉ A := by
        by_contra hnot; have : shiftSet i j A = A := by simp [shiftSet, hnot]
        rw [this] at hs; exact hs hA
      have hS : shiftSet i j A = insert i (A.erase j) := by simp [shiftSet, hAj]
      refine Or.inr ⟨hs, hS ▸ Finset.mem_insert_self i _, ?_, ?_⟩
      · rw [hS]; simp [hij.symm]
      · have hinv : insert j ((shiftSet i j A).erase i) = A := by
          rw [hS]; ext x
          by_cases hxi : x = i
          · subst hxi; simp [hij, hAj.right]
          · by_cases hxj : x = j
            · subst hxj; simp [hAj.left]
            · simp [hxi, hxj]
        rwa [hinv]
  · rintro (⟨hA, hs⟩ | ⟨hnot, hi, hj, hpre⟩)
    · exact Finset.mem_image.mpr ⟨A', hA, ite_eq_left hs⟩
    · have hS : shiftSet i j (insert j (A'.erase i)) = A' := by
        have hcond : j ∈ insert j (A'.erase i) ∧ i ∉ insert j (A'.erase i) :=
          ⟨Finset.mem_insert_self j _, by simp [hij]⟩
        simp only [shiftSet, hcond]
        ext x
        by_cases hxi : x = i
        · subst hxi; simp [hi]
        · by_cases hxj : x = j
          · subst hxj; simp [hij.symm, hj]
          · simp [hxi, hxj]
      exact Finset.mem_image.mpr ⟨insert j (A'.erase i), hpre, by rw [hS, ite_eq_right hnot]⟩

private lemma famWeight_shiftFam_le {n : ℕ} {i j : Fin n} (hij : i < j)
    (ℱ : Finset (Finset (Fin n))) :
    famWeight (shiftFam i j ℱ) ≤ famWeight ℱ ∧
      (shiftFam i j ℱ ≠ ℱ → famWeight (shiftFam i j ℱ) < famWeight ℱ) := by
  have hinj : Set.InjOn (fun A => if shiftSet i j A ∈ ℱ then A else shiftSet i j A) ℱ := by
    intro A hA B hB heq
    by_cases h1 : shiftSet i j A ∈ ℱ <;> by_cases h2 : shiftSet i j B ∈ ℱ <;>
      simp only [h1, h2, ↓reduceIte] at heq
    · exact heq
    · exfalso
      have hAs : shiftSet i j A = A := by rw [heq]; exact shiftSet_idemp B
      exact h2 (by rw [← heq, ← hAs]; exact h1)
    · exfalso
      have hBs : shiftSet i j B = B := by rw [← heq]; exact shiftSet_idemp A
      exact h1 (by rw [heq, ← hBs]; exact h2)
    · have hAj : j ∈ A ∧ i ∉ A := by
        by_contra hnot; have : shiftSet i j A = A := by simp [shiftSet, hnot]
        rw [this] at h1; exact h1 hA
      have hBj : j ∈ B ∧ i ∉ B := by
        by_contra hnot; have : shiftSet i j B = B := by simp [shiftSet, hnot]
        rw [this] at h2; exact h2 hB
      exact shiftSet_eq_iff hAj hBj heq
  have hwt_eq : famWeight (shiftFam i j ℱ) =
      ∑ A ∈ ℱ, ∑ x ∈ (if shiftSet i j A ∈ ℱ then A else shiftSet i j A), x.val :=
    Finset.sum_image hinj
  have hterm_le : ∀ A ∈ ℱ,
      ∑ x ∈ (if shiftSet i j A ∈ ℱ then A else shiftSet i j A), x.val ≤ ∑ x ∈ A, x.val := by
    intro A hA
    split_ifs with hs
    · exact le_rfl
    · have hAj : j ∈ A ∧ i ∉ A := by
        by_contra hnot; have : shiftSet i j A = A := by simp [shiftSet, hnot]
        rw [this] at hs; exact hs hA
      have hS : shiftSet i j A = insert i (A.erase j) := by simp [shiftSet, hAj]
      rw [hS, Finset.sum_insert (fun hi => hAj.right (Finset.mem_of_mem_erase hi))]
      have hsumA : ∑ x ∈ A, x.val = j.val + ∑ x ∈ A.erase j, x.val :=
        (Finset.add_sum_erase A (fun x : Fin n => x.val) hAj.left).symm
      rw [hsumA]; have : i.val < j.val := hij; omega
  refine ⟨by rw [hwt_eq]; exact Finset.sum_le_sum hterm_le, fun hne => ?_⟩
  have hex : ∃ A ∈ ℱ, shiftSet i j A ∉ ℱ := by
    by_contra hall
    push Not at hall
    apply hne
    ext A; simp only [shiftFam, Finset.mem_image]
    constructor
    · rintro ⟨B, hB, rfl⟩; rwa [ite_eq_left (hall B hB)]
    · intro hA; exact ⟨A, hA, ite_eq_left (hall A hA)⟩
  obtain ⟨A₀, hA₀, hA₀s⟩ := hex
  have hstrict : ∑ x ∈ (if shiftSet i j A₀ ∈ ℱ then A₀ else shiftSet i j A₀), x.val <
      ∑ x ∈ A₀, x.val := by
    rw [ite_eq_right hA₀s]
    have hAj : j ∈ A₀ ∧ i ∉ A₀ := by
      by_contra hnot; have : shiftSet i j A₀ = A₀ := by simp [shiftSet, hnot]
      rw [this] at hA₀s; exact hA₀s hA₀
    have hS : shiftSet i j A₀ = insert i (A₀.erase j) := by simp [shiftSet, hAj]
    rw [hS, Finset.sum_insert (fun hi => hAj.right (Finset.mem_of_mem_erase hi))]
    have hsumA : ∑ x ∈ A₀, x.val = j.val + ∑ x ∈ A₀.erase j, x.val :=
      (Finset.add_sum_erase A₀ (fun x : Fin n => x.val) hAj.left).symm
    rw [hsumA]; have : i.val < j.val := hij; omega
  rw [hwt_eq]
  exact Finset.sum_lt_sum hterm_le ⟨A₀, hA₀, hstrict⟩

private lemma shiftFam_isTIntersecting {n t : ℕ} {i j : Fin n} (hij : i ≠ j)
    {ℱ : Finset (Finset (Fin n))} (hinter : IsTIntersecting t ℱ) :
    IsTIntersecting t (shiftFam i j ℱ) := by
  intro A' hA' B' hB'
  rcases (mem_shiftFam_iff hij).mp hA' with ⟨hA, hAs⟩ | ⟨_, hiA, hjA, hApre⟩ <;>
    rcases (mem_shiftFam_iff hij).mp hB' with ⟨hB, hBs⟩ | ⟨_, hiB, hjB, hBpre⟩
  · exact hinter A' hA B' hB
  · -- `A' ∈ ℱ` (`shiftSet i j A' ∈ ℱ`), `B' = shiftSet i j B` (`B = insert j (B'.erase i) ∈ ℱ`).
    let B := insert j (B'.erase i)
    by_cases hcond : j ∈ A' ∧ i ∉ A'
    · -- `shiftSet i j A' ∈ ℱ` and `B ∈ ℱ`, and `|A' ∩ B'| = |shiftSet i j A' ∩ B|`? No:
      -- `i ∈ B'`, `j ∉ B'`, `j ∈ A'`, `i ∉ A'`, so `A' ∩ B'` misses BOTH `i` and `j`,
      -- while `(shiftSet i j A') ∩ B` ALSO misses both `i` and `j`? Wait: `i ∈ shiftSet A'`, `j ∈
      -- B`,
      -- `i ∉ B` (`hij`), `j ∉ shiftSet A'`, so `(shiftSet i j A') ∩ B = A' ∩ B'`!!
      have hEq : shiftSet i j A' ∩ B = A' ∩ B' := by
        have hS : shiftSet i j A' = insert i (A'.erase j) := by simp [shiftSet, hcond]
        rw [hS]; ext x
        by_cases hxi : x = i
        · subst hxi; simp [B, hij, hij.symm, hcond.right]
        · by_cases hxj : x = j
          · subst hxj; simp [B, hij.symm, hjB]
          · simp [B, hxi, hxj]
      rw [← hEq]; exact hinter _ hAs B hBpre
    · -- Either `j ∉ A'` or `i ∈ A'`, so `A' ∩ B ⊆ A' ∩ B'` (or `|A' ∩ B| ≤ |A' ∩ B'|`)!
      have hle : (A' ∩ B).card ≤ (A' ∩ B').card := by
        by_cases hjA' : j ∈ A'
        · have hiA' : i ∈ A' := by tauto
          -- Both `i, j ∈ A'`, `B` replaces `i` with `j` inside `B'`, so `|A' ∩ B| = |A' ∩ B'|`!
          have hbij : (A' ∩ B).card = (A' ∩ B').card := by
            have h1 : A' ∩ B = insert j ((A' ∩ B').erase i) := by
              ext x
              by_cases hxi : x = i
              · subst hxi; simp [B, hij]
              · by_cases hxj : x = j
                · subst hxj; simp [B, hjA']
                · simp [B, hxi, hxj]
            have hnj : j ∉ (A' ∩ B').erase i := fun h =>
              hjB (Finset.mem_inter.mp (Finset.mem_of_mem_erase h)).right
            have hi_in : i ∈ A' ∩ B' := Finset.mem_inter.mpr ⟨hiA', hiB⟩
            rw [h1, Finset.card_insert_of_notMem hnj, Finset.card_erase_of_mem hi_in]
            have := Finset.card_pos.mpr ⟨i, hi_in⟩; omega
          exact hbij.le
        · refine Finset.card_le_card fun x hx => ?_
          have hx' := Finset.mem_inter.mp hx
          have hxj : x ≠ j := fun h => hjA' (h ▸ hx'.left)
          have hxB' : x ∈ B' := by
            have := hx'.right; simp [B, hxj] at this; exact this.right
          exact Finset.mem_inter.mpr ⟨hx'.left, hxB'⟩
      exact (hinter A' hA B hBpre).trans hle
  · -- Symmetric to the previous case.
    let A := insert j (A'.erase i)
    by_cases hcond : j ∈ B' ∧ i ∉ B'
    · have hEq : A ∩ shiftSet i j B' = A' ∩ B' := by
        have hS : shiftSet i j B' = insert i (B'.erase j) := by simp [shiftSet, hcond]
        rw [hS]; ext x
        by_cases hxi : x = i
        · subst hxi; simp [A, hij, hcond.right]
        · by_cases hxj : x = j
          · subst hxj; simp [hij.symm, hjA]
          · simp [A, hxi, hxj]
      rw [← hEq]; exact hinter A hApre _ hBs
    · have hle : (A ∩ B').card ≤ (A' ∩ B').card := by
        by_cases hjB' : j ∈ B'
        · have hiB' : i ∈ B' := by tauto
          have hbij : (A ∩ B').card = (A' ∩ B').card := by
            have h1 : A ∩ B' = insert j ((A' ∩ B').erase i) := by
              ext x
              by_cases hxi : x = i
              · subst hxi; simp [A, hij]
              · by_cases hxj : x = j
                · subst hxj; simp [A, hjB']
                · simp [A, hxi, hxj]
            have hnj : j ∉ (A' ∩ B').erase i := fun h =>
              hjA (Finset.mem_inter.mp (Finset.mem_of_mem_erase h)).left
            have hi_in : i ∈ A' ∩ B' := Finset.mem_inter.mpr ⟨hiA, hiB'⟩
            rw [h1, Finset.card_insert_of_notMem hnj, Finset.card_erase_of_mem hi_in]
            have := Finset.card_pos.mpr ⟨i, hi_in⟩; omega
          exact hbij.le
        · refine Finset.card_le_card fun x hx => ?_
          have hx' := Finset.mem_inter.mp hx
          have hxj : x ≠ j := fun h => hjB' (h ▸ hx'.right)
          have hxA' : x ∈ A' := by
            have := hx'.left; simp [A, hxj] at this; exact this.right
          exact Finset.mem_inter.mpr ⟨hxA', hx'.right⟩
      exact (hinter A hApre B' hB).trans hle
  · -- Both `A', B'` were shifted (`i ∈ A' ∩ B'`, `j ∉ A' ∪ B'`), so `|A' ∩ B'| = |A ∩ B|`!
    let A := insert j (A'.erase i)
    let B := insert j (B'.erase i)
    have hEq : (A ∩ B).card = (A' ∩ B').card := by
      have h1 : A ∩ B = insert j ((A' ∩ B').erase i) := by
        ext x
        by_cases hxi : x = i
        · subst hxi; simp [A, B, hij]
        · by_cases hxj : x = j
          · subst hxj; simp [A, B]
          · simp [A, B, hxi, hxj]
      have hnj : j ∉ (A' ∩ B').erase i := fun h =>
        hjA (Finset.mem_inter.mp (Finset.mem_of_mem_erase h)).left
      have hi_in : i ∈ A' ∩ B' := Finset.mem_inter.mpr ⟨hiA, hiB⟩
      rw [h1, Finset.card_insert_of_notMem hnj, Finset.card_erase_of_mem hi_in]
      have := Finset.card_pos.mpr ⟨i, hi_in⟩; omega
    rw [← hEq]; exact hinter A hApre B hBpre

private lemma shiftFam_crossIntersecting {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {ℰ₀ ℰ₁ : Finset (Finset (Fin n))}
    (hcross : ∀ A ∈ ℰ₀, ∀ B ∈ ℰ₁, (A ∩ B).Nonempty) :
    ∀ A' ∈ shiftFam i j ℰ₀, ∀ B' ∈ shiftFam i j ℰ₁, (A' ∩ B').Nonempty := by
  intro A' hA' B' hB'
  rcases (mem_shiftFam_iff hij).mp hA' with ⟨hA, hAs⟩ | ⟨_, hiA, hjA, hApre⟩ <;>
    rcases (mem_shiftFam_iff hij).mp hB' with ⟨hB, hBs⟩ | ⟨_, hiB, hjB, hBpre⟩
  · exact hcross A' hA B' hB
  · let B := insert j (B'.erase i)
    by_cases hcond : j ∈ A' ∧ i ∉ A'
    · have hEq : shiftSet i j A' ∩ B = A' ∩ B' := by
        have hS : shiftSet i j A' = insert i (A'.erase j) := by simp [shiftSet, hcond]
        rw [hS]; ext x
        by_cases hxi : x = i
        · subst hxi; simp [B, hij, hcond.right]
        · by_cases hxj : x = j
          · subst hxj; simp [hij.symm, hjB]
          · simp [B, hxi, hxj]
      rw [← hEq]; exact hcross _ hAs B hBpre
    · obtain ⟨x, hx⟩ := hcross A' hA B hBpre
      have hx' := Finset.mem_inter.mp hx
      by_cases hxj : x = j
      · subst hxj
        have hiA' : i ∈ A' := by tauto
        exact ⟨i, Finset.mem_inter.mpr ⟨hiA', hiB⟩⟩
      · have hxB' : x ∈ B' := by
          have := hx'.right; simp [B, hxj] at this; exact this.right
        exact ⟨x, Finset.mem_inter.mpr ⟨hx'.left, hxB'⟩⟩
  · let A := insert j (A'.erase i)
    by_cases hcond : j ∈ B' ∧ i ∉ B'
    · have hEq : A ∩ shiftSet i j B' = A' ∩ B' := by
        have hS : shiftSet i j B' = insert i (B'.erase j) := by simp [shiftSet, hcond]
        rw [hS]; ext x
        by_cases hxi : x = i
        · subst hxi; simp [A, hij, hcond.right]
        · by_cases hxj : x = j
          · subst hxj; simp [hij.symm, hjA]
          · simp [A, hxi, hxj]
      rw [← hEq]; exact hcross A hApre _ hBs
    · obtain ⟨x, hx⟩ := hcross A hApre B' hB
      have hx' := Finset.mem_inter.mp hx
      by_cases hxj : x = j
      · subst hxj
        have hiB' : i ∈ B' := by tauto
        exact ⟨i, Finset.mem_inter.mpr ⟨hiA, hiB'⟩⟩
      · have hxA' : x ∈ A' := by
          have := hx'.left; simp [A, hxj] at this; exact this.right
        exact ⟨x, Finset.mem_inter.mpr ⟨hxA', hx'.right⟩⟩
  · exact ⟨i, Finset.mem_inter.mpr ⟨hiA, hiB⟩⟩

private lemma layerShadow_shiftFam_subset {n ℓ : ℕ} {i j : Fin n} (hij : i ≠ j)
    (𝒢 : Finset (Finset (Fin n))) :
    layerShadow ℓ (shiftFam i j 𝒢) ⊆ shiftFam i j (layerShadow ℓ 𝒢) := by
  intro E hE
  obtain ⟨A', hA', hEA'⟩ := Finset.mem_biUnion.mp hE
  obtain ⟨hEsub, hEcard⟩ := Finset.mem_powersetCard.mp hEA'
  rw [mem_shiftFam_iff hij]
  by_cases hE_in : E ∈ layerShadow ℓ 𝒢
  · left
    refine ⟨hE_in, ?_⟩
    by_cases hcond : j ∈ E ∧ i ∉ E
    · have hS : shiftSet i j E = insert i (E.erase j) := by simp [shiftSet, hcond]
      rcases (mem_shiftFam_iff hij).mp hA' with ⟨hA, hAs⟩ | ⟨_, hiA, hjA, _⟩
      · refine Finset.mem_biUnion.mpr ⟨shiftSet i j A', hAs,
          Finset.mem_powersetCard.mpr ⟨?_, by rw [card_shiftSet, hEcard]⟩⟩
        have hjA' : j ∈ A' := hEsub hcond.left
        by_cases hiA' : i ∈ A'
        · have hfix : shiftSet i j A' = A' := by simp [shiftSet, hiA']
          rw [hfix, hS]; intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hiA'
          · exact hEsub (Finset.mem_of_mem_erase hx')
        · have hSA : shiftSet i j A' = insert i (A'.erase j) := by simp [shiftSet, hjA', hiA']
          rw [hSA, hS]; intro x hx
          rcases Finset.mem_insert.mp hx with hxi | hx'
          · rw [hxi]; exact Finset.mem_insert_self i _
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨Finset.ne_of_mem_erase hx', hEsub (Finset.mem_of_mem_erase hx')⟩)
      · exact absurd (hEsub hcond.left) hjA
    · have : shiftSet i j E = E := by simp [shiftSet, hcond]
      rwa [this]
  · right
    rcases (mem_shiftFam_iff hij).mp hA' with ⟨hA, _⟩ | ⟨_, hiA, hjA, hApre⟩
    · exfalso; exact hE_in (Finset.mem_biUnion.mpr ⟨A', hA, hEA'⟩)
    · have hjE : j ∉ E := fun hj => hjA (hEsub hj)
      have hiE : i ∈ E := by
        by_contra hni
        apply hE_in
        refine Finset.mem_biUnion.mpr ⟨insert j (A'.erase i), hApre,
          Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, hEcard⟩⟩
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hni (h ▸ hx), hEsub hx⟩)
      refine ⟨hE_in, hiE, hjE, Finset.mem_biUnion.mpr ⟨insert j (A'.erase i), hApre,
        Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩⟩⟩
      · rcases Finset.mem_insert.mp hx with hxj | hx'
        · rw [hxj]; exact Finset.mem_insert_self j _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨Finset.ne_of_mem_erase hx', hEsub (Finset.mem_of_mem_erase hx')⟩)
      · have hnj : j ∉ E.erase i := fun h => hjE (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hnj, Finset.card_erase_of_mem hiE, hEcard]
        have := Finset.card_pos.mpr ⟨i, hiE⟩; omega

private lemma exists_shifted_family {n k t : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hunif : ℱ ⊆ univ.powersetCard k) (hinter : IsTIntersecting t ℱ) (ℓ : ℕ) :
    ∃ ℱ' : Finset (Finset (Fin n)),
      ℱ'.card = ℱ.card ∧ ℱ' ⊆ univ.powersetCard k ∧ IsTIntersecting t ℱ' ∧
      (layerShadow ℓ ℱ').card ≤ (layerShadow ℓ ℱ).card ∧
      ∀ i j : Fin n, i < j → ∀ A ∈ ℱ', shiftSet i j A ∈ ℱ' := by
  suffices ∀ w : ℕ, ∀ 𝒢 : Finset (Finset (Fin n)), famWeight 𝒢 ≤ w →
      𝒢 ⊆ univ.powersetCard k → IsTIntersecting t 𝒢 →
      ∃ ℱ' : Finset (Finset (Fin n)),
        ℱ'.card = 𝒢.card ∧ ℱ' ⊆ univ.powersetCard k ∧ IsTIntersecting t ℱ' ∧
        (layerShadow ℓ ℱ').card ≤ (layerShadow ℓ 𝒢).card ∧
        ∀ i j : Fin n, i < j → ∀ A ∈ ℱ', shiftSet i j A ∈ ℱ' from
    this (famWeight ℱ) ℱ le_rfl hunif hinter
  intro w
  induction w with
  | zero =>
    intro 𝒢 hw hu hi
    refine ⟨𝒢, rfl, hu, hi, le_rfl, fun i j hij A hA => ?_⟩
    by_contra hnot
    have hne : shiftFam i j 𝒢 ≠ 𝒢 := fun heq => by
      have hmem : shiftSet i j A ∈ shiftFam i j 𝒢 :=
        Finset.mem_image.mpr ⟨A, hA, ite_eq_right hnot⟩
      exact hnot (heq ▸ hmem)
    have hlt := (famWeight_shiftFam_le hij 𝒢).right hne
    omega
  | succ w ih =>
    intro 𝒢 hw hu hi
    by_cases hdone : ∀ i j : Fin n, i < j → ∀ A ∈ 𝒢, shiftSet i j A ∈ 𝒢
    · exact ⟨𝒢, rfl, hu, hi, le_rfl, hdone⟩
    · push Not at hdone
      obtain ⟨i, j, hij, A, hA, hnot⟩ := hdone
      have hne : shiftFam i j 𝒢 ≠ 𝒢 := fun heq => by
        have hmem : shiftSet i j A ∈ shiftFam i j 𝒢 :=
          Finset.mem_image.mpr ⟨A, hA, ite_eq_right hnot⟩
        exact hnot (heq ▸ hmem)
      have hlt := (famWeight_shiftFam_le hij 𝒢).right hne
      obtain ⟨ℱ', h1, h2, h3, h4, h5⟩ := ih (shiftFam i j 𝒢) (by omega)
        (shiftFam_subset_powersetCard i j hu) (shiftFam_isTIntersecting (ne_of_lt hij) hi)
      have hsh : (layerShadow ℓ (shiftFam i j 𝒢)).card ≤ (layerShadow ℓ 𝒢).card :=
        (Finset.card_le_card (layerShadow_shiftFam_subset (ne_of_lt hij) 𝒢)).trans
          (card_shiftFam _).le
      exact ⟨ℱ', h1.trans (card_shiftFam 𝒢), h2, h3, h4.trans hsh, h5⟩

private lemma exists_shifted_pair {n k : ℕ} {ℰ₀ ℰ₁ : Finset (Finset (Fin n))}
    (hu0 : ℰ₀ ⊆ univ.powersetCard k) (hu1 : ℰ₁ ⊆ univ.powersetCard k)
    (hcross : ∀ A ∈ ℰ₀, ∀ B ∈ ℰ₁, (A ∩ B).Nonempty) :
    ∃ ℰ₀' ℰ₁' : Finset (Finset (Fin n)),
      ℰ₀'.card = ℰ₀.card ∧ ℰ₁'.card = ℰ₁.card ∧
      ℰ₀' ⊆ univ.powersetCard k ∧ ℰ₁' ⊆ univ.powersetCard k ∧
      (∀ A ∈ ℰ₀', ∀ B ∈ ℰ₁', (A ∩ B).Nonempty) ∧
      (∀ i j : Fin n, i < j → ∀ A ∈ ℰ₀', shiftSet i j A ∈ ℰ₀') ∧
      (∀ i j : Fin n, i < j → ∀ B ∈ ℰ₁', shiftSet i j B ∈ ℰ₁') := by
  suffices ∀ w : ℕ, ∀ 𝒢₀ 𝒢₁ : Finset (Finset (Fin n)), famWeight 𝒢₀ + famWeight 𝒢₁ ≤ w →
      𝒢₀ ⊆ univ.powersetCard k → 𝒢₁ ⊆ univ.powersetCard k →
      (∀ A ∈ 𝒢₀, ∀ B ∈ 𝒢₁, (A ∩ B).Nonempty) →
      ∃ ℰ₀' ℰ₁' : Finset (Finset (Fin n)),
        ℰ₀'.card = 𝒢₀.card ∧ ℰ₁'.card = 𝒢₁.card ∧
        ℰ₀' ⊆ univ.powersetCard k ∧ ℰ₁' ⊆ univ.powersetCard k ∧
        (∀ A ∈ ℰ₀', ∀ B ∈ ℰ₁', (A ∩ B).Nonempty) ∧
        (∀ i j : Fin n, i < j → ∀ A ∈ ℰ₀', shiftSet i j A ∈ ℰ₀') ∧
        (∀ i j : Fin n, i < j → ∀ B ∈ ℰ₁', shiftSet i j B ∈ ℰ₁') from
    this (famWeight ℰ₀ + famWeight ℰ₁) ℰ₀ ℰ₁ le_rfl hu0 hu1 hcross
  intro w
  induction w with
  | zero =>
    intro 𝒢₀ 𝒢₁ hw h0 h1 hc
    have hst : ∀ (𝒢 : Finset (Finset (Fin n))), famWeight 𝒢 = 0 →
        ∀ i j : Fin n, i < j → ∀ A ∈ 𝒢, shiftSet i j A ∈ 𝒢 := fun 𝒢 h0w i j hij A hA => by
      by_contra hnot
      have hne : shiftFam i j 𝒢 ≠ 𝒢 := fun heq =>
        hnot (heq ▸ Finset.mem_image.mpr ⟨A, hA, ite_eq_right hnot⟩)
      have := (famWeight_shiftFam_le hij 𝒢).right hne; omega
    exact ⟨𝒢₀, 𝒢₁, rfl, rfl, h0, h1, hc, hst 𝒢₀ (by omega), hst 𝒢₁ (by omega)⟩
  | succ w ih =>
    intro 𝒢₀ 𝒢₁ hw h0 h1 hc
    by_cases hdone : (∀ i j : Fin n, i < j → ∀ A ∈ 𝒢₀, shiftSet i j A ∈ 𝒢₀) ∧
        (∀ i j : Fin n, i < j → ∀ B ∈ 𝒢₁, shiftSet i j B ∈ 𝒢₁)
    · exact ⟨𝒢₀, 𝒢₁, rfl, rfl, h0, h1, hc, hdone.left, hdone.right⟩
    · have hex : ∃ i j : Fin n, i < j ∧
          (shiftFam i j 𝒢₀ ≠ 𝒢₀ ∨ shiftFam i j 𝒢₁ ≠ 𝒢₁) := by
        by_contra hno; push Not at hno
        apply hdone; constructor <;> intro i j hij A hA <;> by_contra hnot
        · exact hnot ((hno i j hij).left ▸ Finset.mem_image.mpr ⟨A, hA, ite_eq_right hnot⟩)
        · exact hnot ((hno i j hij).right ▸ Finset.mem_image.mpr ⟨A, hA, ite_eq_right hnot⟩)
      obtain ⟨i, j, hij, hne⟩ := hex
      have hlt : famWeight (shiftFam i j 𝒢₀) + famWeight (shiftFam i j 𝒢₁) ≤ w := by
        have hle0 := (famWeight_shiftFam_le hij 𝒢₀).left
        have hle1 := (famWeight_shiftFam_le hij 𝒢₁).left
        rcases hne with hne0 | hne1
        · have := (famWeight_shiftFam_le hij 𝒢₀).right hne0; omega
        · have := (famWeight_shiftFam_le hij 𝒢₁).right hne1; omega
      obtain ⟨ℰ₀', ℰ₁', c0, c1, u0, u1, cr, s0, s1⟩ := ih (shiftFam i j 𝒢₀) (shiftFam i j 𝒢₁)
        hlt (shiftFam_subset_powersetCard i j h0) (shiftFam_subset_powersetCard i j h1)
        (shiftFam_crossIntersecting (ne_of_lt hij) hc)
      exact ⟨ℰ₀', ℰ₁', c0.trans (card_shiftFam 𝒢₀),
        c1.trans (card_shiftFam 𝒢₁), u0, u1, cr, s0, s1⟩

/-- Cardinality of the half-open `Fin n` coordinate interval
`{x : Fin n | a ≤ x.val ∧ x.val < b}`. -/
private lemma card_filter_fin_val_Ico {n a b : ℕ} (hbn : b ≤ n) :
    (univ.filter fun x : Fin n => a ≤ x.val ∧ x.val < b).card = b - a := by
  rw [← Nat.card_Ico]
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).right
  · intro x₁ _ x₂ _ h; exact Fin.ext h
  · intro t ht
    obtain ⟨hta, htb⟩ := Finset.mem_Ico.mp ht
    exact ⟨⟨t, lt_of_lt_of_le htb hbn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hta, htb⟩, rfl⟩

/-- If `ℱ` is fully left-shifted and contains a `k`-set `A`, then it contains `{0, …, k - 1}`. -/
private lemma initInterval_mem_of_shifted {n k : ℕ} (hkn : k ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsh : ∀ i j : Fin n, i < j → ∀ A ∈ ℱ, shiftSet i j A ∈ ℱ)
    {A : Finset (Fin n)} (hA : A ∈ ℱ) (hAk : A.card = k) :
    (univ.filter fun x : Fin n => x.val < k) ∈ ℱ := by
  suffices ∀ w : ℕ, ∀ B ∈ ℱ, B.card = k → (∑ x ∈ B, x.val) ≤ w →
      (univ.filter fun x : Fin n => x.val < k) ∈ ℱ from this (∑ x ∈ A, x.val) A hA hAk le_rfl
  intro w
  induction w with
  | zero =>
    intro B hB hBk hBw
    have heq : B = univ.filter fun x : Fin n => x.val < k := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · have h0 : x.val = 0 := Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ =>
            Nat.zero_le _) hx).trans hBw)
        have hkpos : 0 < k := by rw [← hBk]; exact Finset.card_pos.mpr ⟨x, hx⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · have hc : (univ.filter fun x : Fin n => x.val < k).card = k := by
          simpa only [Nat.zero_le, true_and, Nat.sub_zero] using
            card_filter_fin_val_Ico (n := n) (a := 0) (b := k) hkn
        omega
    rwa [← heq]
  | succ w ih =>
    intro B hB hBk hBw
    let I₀ := univ.filter fun x : Fin n => x.val < k
    have hI₀_card : I₀.card = k := by
      simpa only [Nat.zero_le, true_and, Nat.sub_zero] using
        card_filter_fin_val_Ico (n := n) (a := 0) (b := k) hkn
    by_cases heq : B = I₀
    · change I₀ ∈ ℱ; rwa [← heq]
    · have hex_out : ∃ j ∈ B, j ∉ I₀ := by
        by_contra hall; push Not at hall
        exact heq (Finset.eq_of_subset_of_card_le hall (by rw [hI₀_card, hBk]))
      have hex_in : ∃ i ∈ I₀, i ∉ B := by
        by_contra hall; push Not at hall
        exact heq (Finset.eq_of_subset_of_card_le hall (by rw [hBk, hI₀_card])).symm
      obtain ⟨j, hjB, hj_not⟩ := hex_out
      obtain ⟨i, hiI, hi_not⟩ := hex_in
      have hij : i < j := by
        have hi' : i.val < k := (Finset.mem_filter.mp hiI).right
        have hj' : ¬ j.val < k := fun h => hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact Fin.lt_def.mpr (by omega)
      have hB' : shiftSet i j B ∈ ℱ := hsh i j hij B hB
      have hS : shiftSet i j B = insert i (B.erase j) := by simp [shiftSet, hjB, hi_not]
      have hsum : ∑ x ∈ shiftSet i j B, x.val ≤ w := by
        rw [hS, Finset.sum_insert (fun hi => hi_not (Finset.mem_of_mem_erase hi))]
        have hsumB : ∑ x ∈ B, x.val = j.val + ∑ x ∈ B.erase j, x.val :=
          (Finset.add_sum_erase B (fun x : Fin n => x.val) hjB).symm
        have : i.val < j.val := hij
        omega
      exact ih (shiftSet i j B) hB' (by rw [card_shiftSet, hBk]) hsum

/-- If `ℱ` is fully left-shifted and contains a `k`-set `A` avoiding `0`, then it contains
`B₀ = {1, …, k}` (assuming `k + 1 ≤ n`). -/
private lemma shifted_interval_one_to_k_mem {n k : ℕ} (hk1 : k + 1 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsh : ∀ i j : Fin n, i < j → ∀ A ∈ ℱ, shiftSet i j A ∈ ℱ)
    {A : Finset (Fin n)} (hA : A ∈ ℱ) (hAk : A.card = k) (h0 : (⟨0, by omega⟩ : Fin n) ∉ A) :
    (univ.filter fun x : Fin n => 1 ≤ x.val ∧ x.val ≤ k) ∈ ℱ := by
  suffices ∀ w : ℕ, ∀ B ∈ ℱ, B.card = k → (⟨0, by omega⟩ : Fin n) ∉ B → (∑ x ∈ B, x.val) ≤ w →
      (univ.filter fun x : Fin n => 1 ≤ x.val ∧ x.val ≤ k) ∈ ℱ from
    this (∑ x ∈ A, x.val) A hA hAk h0 le_rfl
  intro w
  induction w with
  | zero =>
    intro B hB hBk hB0 hBw
    have hk0 : k = 0 := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      have hx0 : x.val = 0 := Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ =>
          Nat.zero_le _) hx).trans hBw)
      have hx_eq : x = ⟨0, by omega⟩ := Fin.ext hx0
      exact hB0 (hx_eq ▸ hx)
    subst hk0
    have hBe : B = ∅ := Finset.card_eq_zero.mp hBk
    have hIe : (univ.filter fun x : Fin n => 1 ≤ x.val ∧ x.val ≤ 0) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rwa [hIe, ← hBe]
  | succ w ih =>
    intro B hB hBk hB0 hBw
    let B₀ := univ.filter fun x : Fin n => 1 ≤ x.val ∧ x.val ≤ k
    have hB₀_card : B₀.card = k := by
      simpa only [Nat.lt_succ_iff, show k + 1 - 1 = k by omega] using
        card_filter_fin_val_Ico (n := n) (a := 1) (b := k + 1) hk1
    by_cases heq : B = B₀
    · change B₀ ∈ ℱ; rwa [← heq]
    · have hex_out : ∃ j ∈ B, j ∉ B₀ := by
        by_contra hall; push Not at hall
        exact heq (Finset.eq_of_subset_of_card_le hall (by rw [hB₀_card, hBk]))
      have hex_in : ∃ i ∈ B₀, i ∉ B := by
        by_contra hall; push Not at hall
        exact heq (Finset.eq_of_subset_of_card_le hall (by rw [hBk, hB₀_card])).symm
      obtain ⟨j, hjB, hj_not⟩ := hex_out
      obtain ⟨i, hiI, hi_not⟩ := hex_in
      have hj_pos : 1 ≤ j.val := by
        by_contra h0'
        have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hB0 (hj0 ▸ hjB)
      have hij : i < j := by
        have hi' := (Finset.mem_filter.mp hiI).right
        have hj' : ¬ (1 ≤ j.val ∧ j.val ≤ k) := fun h =>
          hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact Fin.lt_def.mpr (by omega)
      have hi_pos : 1 ≤ i.val := (Finset.mem_filter.mp hiI).right.left
      have hB' : shiftSet i j B ∈ ℱ := hsh i j hij B hB
      have hS : shiftSet i j B = insert i (B.erase j) := by simp [shiftSet, hjB, hi_not]
      have h0' : (⟨0, by omega⟩ : Fin n) ∉ shiftSet i j B := by
        rw [hS, Finset.mem_insert, not_or]
        refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
          fun h => hB0 (Finset.mem_of_mem_erase h)⟩
      have hsum : ∑ x ∈ shiftSet i j B, x.val ≤ w := by
        rw [hS, Finset.sum_insert (fun hi => hi_not (Finset.mem_of_mem_erase hi))]
        have hsumB : ∑ x ∈ B, x.val = j.val + ∑ x ∈ B.erase j, x.val :=
          (Finset.add_sum_erase B (fun x : Fin n => x.val) hjB).symm
        have : i.val < j.val := hij
        omega
      exact ih (shiftSet i j B) hB' (by rw [card_shiftSet, hBk]) h0' hsum

end LeftShiftingEngine

/-- **Erdős–Ko–Rado Theorem (1961; Katona 1972 circle proof):** every `1`-intersecting `k`-uniform
family on `Fin n` with `1 ≤ k` and `2 * k ≤ n` has size at most `(n - 1).choose (k - 1)`. -/
theorem erdos_ko_rado_card_le {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hunif : ℱ ⊆ univ.powersetCard k)
    (hinter : IsTIntersecting 1 ℱ) :
    ℱ.card ≤ (n - 1).choose (k - 1) := by
  have hn_pos : 0 < n := by omega
  let arc (σ : Equiv.Perm (Fin n)) (r : Fin n) : Finset (Fin n) :=
    (Finset.range k).image fun t => σ ⟨(r.val + t) % n, Nat.mod_lt _ hn_pos⟩
  let baseArc (r : Fin n) : Finset (Fin n) :=
    (Finset.range k).image fun t => ⟨(r.val + t) % n, Nat.mod_lt _ hn_pos⟩
  have hbase_card : ∀ r : Fin n, (baseArc r).card = k := fun r => by
    refine (Finset.card_image_of_injOn fun t₁ h₁ t₂ h₂ h => ?_).trans (Finset.card_range k)
    have ht1 := Finset.mem_range.mp h₁
    have ht2 := Finset.mem_range.mp h₂
    have hmod : (r.val + t₁) % n = (r.val + t₂) % n := congrArg Fin.val h
    have hr := r.isLt
    by_cases h1 : r.val + t₁ < n <;> by_cases h2 : r.val + t₂ < n
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt h2] at hmod; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  -- For fixed `σ`, at most `k` starting positions `r : Fin n` have `arc σ r ∈ ℱ`.
  have hper_perm : ∀ σ : Equiv.Perm (Fin n),
      (univ.filter fun r : Fin n => arc σ r ∈ ℱ).card ≤ k := by
    intro σ
    let S := univ.filter fun r : Fin n => arc σ r ∈ ℱ
    by_cases hemp : S = ∅
    · change S.card ≤ k; rw [hemp, Finset.card_empty]; exact Nat.zero_le k
    · obtain ⟨r₀, hr₀⟩ := Finset.ne_empty_iff_nonempty.mp hemp
      have hr₀_mem : arc σ r₀ ∈ ℱ := (Finset.mem_filter.mp hr₀).right
      -- Map each `r ∈ S` to its bucket in `Fin k`: `0` for `r = r₀`; for `t ∈ {1..k-1}`,
      -- `r₀ + t` and `r₀ + n - k + t` (mod `n`) map to `t` and are mutually exclusive!
      have hdisj_pair : ∀ t : ℕ, 1 ≤ t → t < k →
          Disjoint (baseArc ⟨(r₀.val + t) % n, Nat.mod_lt _ hn_pos⟩)
            (baseArc ⟨(r₀.val + n - k + t) % n, Nat.mod_lt _ hn_pos⟩) := by
        intro t ht1 htk
        refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨u₂, hu₂, hEq⟩ := Finset.mem_image.mp hx₂
        have h1 := Finset.mem_range.mp hu₁
        have h2 := Finset.mem_range.mp hu₂
        have hval : ((r₀.val + n - k + t) % n + u₂) % n = ((r₀.val + t) % n + u₁) % n :=
          congrArg Fin.val hEq
        have hmod1 : ((r₀.val + n - k + t) % n + u₂) % n = (r₀.val + n - k + t + u₂) % n := by
          rw [Nat.mod_add_mod]
        have hmod2 : ((r₀.val + t) % n + u₁) % n = (r₀.val + t + u₁) % n := by
          rw [Nat.mod_add_mod]
        rw [hmod1, hmod2] at hval
        -- Subtract `r₀.val + t` modulo `n`: `(n - k + u₂) ≡ u₁ (mod n)` impossible since
        -- `0 ≤ u₁ < k ≤ n - k ≤ n - k + u₂ < n`!
        have hsub : (r₀.val + t + (n - k + u₂)) % n = (r₀.val + t + u₁) % n := by
          have : r₀.val + n - k + t + u₂ = r₀.val + t + (n - k + u₂) := by omega
          rwa [← this]
        have hmod_eq : (n - k + u₂) % n = u₁ % n := by
          have h1' := congrArg (fun a => (a + (n - (r₀.val + t) % n)) % n) hsub
          have hcancel : ∀ m : ℕ, ((r₀.val + t + m) % n + (n - (r₀.val + t) % n)) % n = m % n := by
            intro m
            rw [Nat.mod_add_mod]
            have hle : (r₀.val + t) % n < n := Nat.mod_lt _ hn_pos
            have h1'' : r₀.val + t + m + (n - (r₀.val + t) % n) =
                ((r₀.val + t) / n + 1) * n + m := by
              have hdiv := Nat.div_add_mod (r₀.val + t) n
              have : ((r₀.val + t) / n + 1) * n = n * ((r₀.val + t) / n) + n := by ring
              omega
            rw [h1'', Nat.mul_add_mod_self_right]
          rwa [hcancel, hcancel] at h1'
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq
        omega
      -- Every `r ∈ S` has cyclic offset `d := (r.val + n - r₀.val) % n` in `{0..k-1} ∪
      -- {n-k+1..n-1}`.
      have hoff : ∀ r ∈ S,
          let d := (r.val + n - r₀.val) % n
          d < k ∨ n - k < d := by
        intro r hr d
        have hr_mem : arc σ r ∈ ℱ := (Finset.mem_filter.mp hr).right
        have hinter1 : (arc σ r₀ ∩ arc σ r).Nonempty :=
          Finset.card_pos.mp (by have := hinter _ hr₀_mem _ hr_mem; omega)
        obtain ⟨y, hy⟩ := hinter1
        obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hy1
        obtain ⟨u₂, hu₂, hEq⟩ := Finset.mem_image.mp hy2
        have h1 := Finset.mem_range.mp hu₁
        have h2 := Finset.mem_range.mp hu₂
        have hval : (r.val + u₂) % n = (r₀.val + u₁) % n := congrArg Fin.val (σ.injective hEq)
        have hd_add : (d + u₂) % n = u₁ % n := by
          have hr_lt := r.isLt; have hr0_lt := r₀.isLt
          have h1' : (d + u₂) % n = ((r.val + u₂) + (n - r₀.val)) % n := by
            dsimp only [d]; rw [Nat.mod_add_mod]
            congr 1; omega
          rw [h1', ← Nat.mod_add_mod, hval, Nat.mod_add_mod]
          have h2' : r₀.val + u₁ + (n - r₀.val) = n + u₁ := by omega
          rw [h2', Nat.add_mod_left]
        have hd_lt : d < n := Nat.mod_lt _ hn_pos
        have hu1_lt : u₁ < n := by omega
        rw [Nat.mod_eq_of_lt hu1_lt] at hd_add
        by_cases hsum : d + u₂ < n
        · rw [Nat.mod_eq_of_lt hsum] at hd_add; left; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hd_add; right; omega
      let bucket (r : Fin n) : Fin k :=
        let d := (r.val + n - r₀.val) % n
        if h1 : d < k then ⟨d, h1⟩
        else if h2 : n - k < d then
          ⟨d + k - n, by have := Nat.mod_lt (r.val + n - r₀.val) hn_pos; omega⟩
        else ⟨0, hk⟩
      have hinj : Set.InjOn bucket S := by
        intro r₁ h₁ r₂ h₂ hbeq
        have ho1 := hoff r₁ h₁
        have ho2 := hoff r₂ h₂
        set d₁ := (r₁.val + n - r₀.val) % n
        set d₂ := (r₂.val + n - r₀.val) % n
        have hd1_lt : d₁ < n := Nat.mod_lt _ hn_pos
        have hd2_lt : d₂ < n := Nat.mod_lt _ hn_pos
        have hreq : ∀ r : Fin n, r.val = (r₀.val + (r.val + n - r₀.val) % n) % n := fun r => by
          have hr := r.isLt; have hr0 := r₀.isLt
          rw [Nat.add_mod_mod]
          have : r₀.val + (r.val + n - r₀.val) = n + r.val := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
        have heq_of_d : d₁ = d₂ → r₁ = r₂ := fun hd =>
          Fin.ext (by rw [hreq r₁, hreq r₂]; change (r₀.val + d₁) % n = (r₀.val + d₂) % n; rw [hd])
        by_cases hlt1 : d₁ < k <;> by_cases hlt2 : d₂ < k
        · have hb : d₁ = d₂ := by
            simpa [bucket, d₁, d₂, hlt1, hlt2] using congrArg Fin.val hbeq
          exact heq_of_d hb
        · exfalso
          have hgt2 : n - k < d₂ := ho2.resolve_left hlt2
          have hb : d₁ = d₂ + k - n := by
            simpa [bucket, d₁, d₂, hlt1, hlt2, hgt2] using congrArg Fin.val hbeq
          have ht1 : 1 ≤ d₁ := by omega
          have hdisj := hdisj_pair d₁ ht1 hlt1
          have hr1_eq : r₁ = ⟨(r₀.val + d₁) % n, Nat.mod_lt _ hn_pos⟩ :=
            Fin.ext (hreq r₁)
          have hr2_eq : r₂ = ⟨(r₀.val + n - k + d₁) % n, Nat.mod_lt _ hn_pos⟩ := by
            apply Fin.ext
            rw [hreq r₂]
            have : r₀.val + n - k + d₁ = r₀.val + d₂ := by omega
            rw [this]
          have hne : (arc σ r₁ ∩ arc σ r₂).Nonempty :=
            Finset.card_pos.mp (by have := hinter _ (Finset.mem_filter.mp h₁).right
                                     _ (Finset.mem_filter.mp h₂).right; omega)
          obtain ⟨y, hy⟩ := hne
          obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
          obtain ⟨u₁, hu₁, hE1⟩ := Finset.mem_image.mp hy1
          obtain ⟨u₂, hu₂, hE2⟩ := Finset.mem_image.mp hy2
          have hx_in1 : σ.symm y ∈ baseArc r₁ :=
            Finset.mem_image.mpr ⟨u₁, hu₁, σ.injective (by rw [σ.apply_symm_apply, hE1])⟩
          have hx_in2 : σ.symm y ∈ baseArc r₂ :=
            Finset.mem_image.mpr ⟨u₂, hu₂, σ.injective (by rw [σ.apply_symm_apply, hE2])⟩
          rw [hr1_eq] at hx_in1; rw [hr2_eq] at hx_in2
          exact Finset.disjoint_left.mp hdisj hx_in1 hx_in2
        · exfalso
          have hgt1 : n - k < d₁ := ho1.resolve_left hlt1
          have hb : d₁ + k - n = d₂ := by
            simpa [bucket, d₁, d₂, hlt1, hlt2, hgt1] using congrArg Fin.val hbeq
          have ht2 : 1 ≤ d₂ := by omega
          have hdisj := hdisj_pair d₂ ht2 hlt2
          have hr2_eq : r₂ = ⟨(r₀.val + d₂) % n, Nat.mod_lt _ hn_pos⟩ :=
            Fin.ext (hreq r₂)
          have hr1_eq : r₁ = ⟨(r₀.val + n - k + d₂) % n, Nat.mod_lt _ hn_pos⟩ := by
            apply Fin.ext
            rw [hreq r₁]
            have : r₀.val + n - k + d₂ = r₀.val + d₁ := by omega
            rw [this]
          have hne : (arc σ r₂ ∩ arc σ r₁).Nonempty :=
            Finset.card_pos.mp (by have := hinter _ (Finset.mem_filter.mp h₂).right
                                     _ (Finset.mem_filter.mp h₁).right; omega)
          obtain ⟨y, hy⟩ := hne
          obtain ⟨hy2, hy1⟩ := Finset.mem_inter.mp hy
          obtain ⟨u₂, hu₂, hE2⟩ := Finset.mem_image.mp hy2
          obtain ⟨u₁, hu₁, hE1⟩ := Finset.mem_image.mp hy1
          have hx_in2 : σ.symm y ∈ baseArc r₂ :=
            Finset.mem_image.mpr ⟨u₂, hu₂, σ.injective (by rw [σ.apply_symm_apply, hE2])⟩
          have hx_in1 : σ.symm y ∈ baseArc r₁ :=
            Finset.mem_image.mpr ⟨u₁, hu₁, σ.injective (by rw [σ.apply_symm_apply, hE1])⟩
          rw [hr2_eq] at hx_in2; rw [hr1_eq] at hx_in1
          exact Finset.disjoint_left.mp hdisj hx_in2 hx_in1
        · have hgt1 : n - k < d₁ := ho1.resolve_left hlt1
          have hgt2 : n - k < d₂ := ho2.resolve_left hlt2
          have hb : d₁ + k - n = d₂ + k - n := by
            simpa [bucket, d₁, d₂, hlt1, hlt2, hgt1, hgt2] using congrArg Fin.val hbeq
          exact heq_of_d (by omega)
      calc S.card ≤ (univ : Finset (Fin k)).card :=
            Finset.card_le_card_of_injOn bucket (fun _ _ => Finset.mem_univ _) hinj
        _ = k := Finset.card_fin k
  -- For fixed `A ∈ ℱ` (`A.card = k`) and fixed `r : Fin n`, `#{σ | arc σ r = A} = k! * (n - k)!`.
  have hper_Ar : ∀ A ∈ ℱ, ∀ r : Fin n,
      (univ.filter fun σ : Equiv.Perm (Fin n) => arc σ r = A).card =
        k.factorial * (n - k).factorial := by
    intro A hA r
    have hAk : A.card = k := (Finset.mem_powersetCard.mp (hunif hA)).right
    have hIcard : (baseArc r).card = k := hbase_card r
    have hIc_card : (univ \ baseArc r).card = n - k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hIcard]
    have hAc_card : (univ \ A).card = n - k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hAk]
    -- Biject `{σ | arc σ r = A}` with `({x // x ∈ baseArc r} ≃ {y // y ∈ A}) × ({x // x ∉ baseArc
    -- r} ≃ {y // y ∉ A})`.
    have hchar : ∀ σ : Equiv.Perm (Fin n), arc σ r = A ↔ ∀ x : Fin n, x ∈ baseArc r ↔ σ x ∈ A := by
      intro σ
      have himg : arc σ r = (baseArc r).image σ := by
        ext y; simp [arc, baseArc]
      rw [himg]
      constructor
      · intro h x
        rw [← h]
        exact ⟨fun hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩,
          fun hx => by obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp hx; exact σ.injective hyEq ▸ hy⟩
      · intro h; ext y
        rw [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact (h x).mp hx
        · intro hy; exact ⟨σ.symm y, (h (σ.symm y)).mpr (by simpa using hy), σ.apply_symm_apply y⟩
    let T1 := {x : Fin n // x ∈ baseArc r} ≃ {y : Fin n // y ∈ A}
    let T2 := {x : Fin n // x ∈ univ \ baseArc r} ≃ {y : Fin n // y ∈ univ \ A}
    let ePerm : {σ : Equiv.Perm (Fin n) // arc σ r = A} ≃ T1 × T2 :=
      { toFun := fun ⟨σ, hσ⟩ =>
          (⟨fun x => ⟨σ x.val, ((hchar σ).mp hσ x.val).mp x.property⟩,
            fun y => ⟨σ.symm y.val, ((hchar σ).mp hσ (σ.symm y.val)).mpr (by simp [y.property])⟩,
            fun x => Subtype.ext (σ.symm_apply_apply x.val),
            fun y => Subtype.ext (σ.apply_symm_apply y.val)⟩,
           ⟨fun x => ⟨σ x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
              (Finset.mem_sdiff.mp x.property).right (((hchar σ).mp hσ x.val).mpr h)⟩⟩,
            fun y => ⟨σ.symm y.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
              (Finset.mem_sdiff.mp y.property).right
                (by simpa using ((hchar σ).mp hσ (σ.symm y.val)).mp h)⟩⟩,
            fun x => Subtype.ext (σ.symm_apply_apply x.val),
            fun y => Subtype.ext (σ.apply_symm_apply y.val)⟩)
        invFun := fun ⟨e₁, e₂⟩ =>
          ⟨⟨fun x => if hx : x ∈ baseArc r then (e₁ ⟨x, hx⟩).val
              else (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val,
            fun y => if hy : y ∈ A then (e₁.symm ⟨y, hy⟩).val
              else (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).val,
            fun x => by
              by_cases hx : x ∈ baseArc r
              · simp only [hx, ↓reduceDIte, (e₁ ⟨x, hx⟩).property, e₁.symm_apply_apply]
              · have hnot : (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val ∉ A :=
                  (Finset.mem_sdiff.mp (e₂ ⟨x, _⟩).property).right
                simp only [hx, hnot, ↓reduceDIte, e₂.symm_apply_apply],
            fun y => by
              by_cases hy : y ∈ A
              · simp only [hy, ↓reduceDIte, (e₁.symm ⟨y, hy⟩).property, e₁.apply_symm_apply]
              · have hnot : (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).val ∉
                    baseArc r := (Finset.mem_sdiff.mp (e₂.symm ⟨y, _⟩).property).right
                simp only [hy, hnot, ↓reduceDIte, e₂.apply_symm_apply]⟩,
           (hchar _).mpr fun x => by
             change x ∈ baseArc r ↔ (if hx : x ∈ baseArc r then (e₁ ⟨x, hx⟩).val
               else (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val) ∈ A
             by_cases hx : x ∈ baseArc r
             · simp only [hx, ↓reduceDIte, (e₁ ⟨x, hx⟩).property]
             · have hnot : (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val ∉ A :=
                 (Finset.mem_sdiff.mp (e₂ ⟨x, _⟩).property).right
               simp only [hx, hnot, ↓reduceDIte]⟩
        left_inv := fun ⟨σ, hσ⟩ => Subtype.ext (Equiv.ext fun x => by
          change (if hx : x ∈ baseArc r then σ x else σ x) = σ x
          split_ifs <;> rfl)
        right_inv := fun ⟨e₁, e₂⟩ => Prod.ext
          (Equiv.ext fun x => Subtype.ext (by
            change (if hx : x.val ∈ baseArc r then (e₁ ⟨x.val, hx⟩).val
              else (e₂ ⟨x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val) = (e₁ x).val
            simp only [x.property, ↓reduceDIte]))
          (Equiv.ext fun x => Subtype.ext (by
            change (if hx : x.val ∈ baseArc r then (e₁ ⟨x.val, hx⟩).val
              else (e₂ ⟨x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val) = (e₂ x).val
            have hnot : x.val ∉ baseArc r := (Finset.mem_sdiff.mp x.property).right
            simp only [hnot, ↓reduceDIte])) }
    have hcard_sub : (univ.filter fun σ : Equiv.Perm (Fin n) => arc σ r = A).card =
        Fintype.card {σ : Equiv.Perm (Fin n) // arc σ r = A} := by
      rw [Fintype.card_subtype]
    rw [hcard_sub, Fintype.card_congr ePerm, Fintype.card_prod]
    have hc1 : Fintype.card T1 = k.factorial := by
      have e1 : {x : Fin n // x ∈ baseArc r} ≃ Fin k :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIcard])
      have e2 : {y : Fin n // y ∈ A} ≃ Fin k :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAk])
      rw [Fintype.card_congr (Equiv.equivCongr e1 e2), Fintype.card_perm, Fintype.card_fin]
    have hc2 : Fintype.card T2 = (n - k).factorial := by
      have e1 : {x : Fin n // x ∈ univ \ baseArc r} ≃ Fin (n - k) :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIc_card])
      have e2 : {y : Fin n // y ∈ univ \ A} ≃ Fin (n - k) :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAc_card])
      rw [Fintype.card_congr (Equiv.equivCongr e1 e2), Fintype.card_perm, Fintype.card_fin]
    rw [hc1, hc2]
  -- Double-count `P := {(σ, r) : Perm (Fin n) × Fin n | arc σ r ∈ ℱ}`.
  let P := univ.filter fun p : Equiv.Perm (Fin n) × Fin n => arc p.fst p.snd ∈ ℱ
  have hP_le : P.card ≤ n.factorial * k := by
    have hsplit : P.card = ∑ σ : Equiv.Perm (Fin n),
        (univ.filter fun r : Fin n => arc σ r ∈ ℱ).card := by
      simp_rw [P, Finset.card_filter]; exact Fintype.sum_prod_type _
    rw [hsplit]
    calc ∑ σ : Equiv.Perm (Fin n), (univ.filter fun r : Fin n => arc σ r ∈ ℱ).card
        ≤ ∑ _σ : Equiv.Perm (Fin n), k := Finset.sum_le_sum fun σ _ => hper_perm σ
      _ = n.factorial * k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  have hP_eq : P.card = ℱ.card * (n * (k.factorial * (n - k).factorial)) := by
    have hfiber : P.card = ∑ A ∈ ℱ, (P.filter fun p => arc p.fst p.snd = A).card :=
      Finset.card_eq_sum_card_fiberwise (fun p hp => (Finset.mem_filter.mp hp).right)
    rw [hfiber]
    have hA_val : ∀ A ∈ ℱ, (P.filter fun p => arc p.fst p.snd = A).card =
        n * (k.factorial * (n - k).factorial) := fun A hA => by
      have hfilt : P.filter (fun p => arc p.fst p.snd = A) =
          univ.filter fun p : Equiv.Perm (Fin n) × Fin n => arc p.fst p.snd = A := by
        ext p; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.right, fun h => ⟨h.symm ▸ hA, h⟩⟩
      rw [hfilt]
      have hswap : (univ.filter fun p : Equiv.Perm (Fin n) × Fin n => arc p.fst p.snd = A).card =
          ∑ r : Fin n, (univ.filter fun σ : Equiv.Perm (Fin n) => arc σ r = A).card := by
        simp_rw [Finset.card_filter]; exact Fintype.sum_prod_type_right _
      rw [hswap]
      calc ∑ r : Fin n, (univ.filter fun σ : Equiv.Perm (Fin n) => arc σ r = A).card
          = ∑ _r : Fin n, k.factorial * (n - k).factorial :=
              Finset.sum_congr rfl fun r _ => hper_Ar A hA r
        _ = n * (k.factorial * (n - k).factorial) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_congr rfl hA_val, Finset.sum_const, smul_eq_mul]
  have hmul : ℱ.card * (n * (k.factorial * (n - k).factorial)) ≤
      (n - 1).choose (k - 1) * (n * (k.factorial * (n - k).factorial)) := by
    rw [← hP_eq]
    refine hP_le.trans (le_of_eq ?_)
    have hn_fac : n.factorial = n * (n - 1).factorial := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
      rw [Nat.sub_add_cancel (by omega)]
    have hk_fac : k.factorial = k * (k - 1).factorial := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
      rw [Nat.sub_add_cancel (by omega)]
    have hch := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ n - 1 by omega)
    have hsub : n - 1 - (k - 1) = n - k := by omega
    rw [hsub] at hch
    rw [hn_fac, hk_fac]
    calc n * (n - 1).factorial * k
        = n * ((n - 1).choose (k - 1) * (k - 1).factorial * (n - k).factorial) * k := by rw [← hch]
      _ = (n - 1).choose (k - 1) * (n * (k * (k - 1).factorial * (n - k).factorial)) := by ring
  have hpos : 0 < n * (k.factorial * (n - k).factorial) :=
    Nat.mul_pos hn_pos (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k)))
  exact Nat.le_of_mul_le_mul_right hmul hpos

section SplittingHelpers

/-- Computable restriction of a subset of `Fin (m + 1)` to `Fin m` via `Fin.castSucc`. -/
private def restrictCastSucc {m : ℕ} (A : Finset (Fin (m + 1))) : Finset (Fin m) :=
  univ.filter fun i : Fin m => i.castSucc ∈ A

/-- Split a `k`-uniform family `ℱ` on `Fin (m + 1)` at `Fin.last m` into the `k`-uniform family
`ℱ⁰` of sets avoiding `Fin.last m` and the `(k - 1)`-uniform family `ℱ¹` of sets containing
`Fin.last m` (with `Fin.last m` removed), both on `Fin m`. -/
private def splitZero {m : ℕ} (ℱ : Finset (Finset (Fin (m + 1)))) : Finset (Finset (Fin m)) :=
  (ℱ.filter fun A => Fin.last m ∉ A).image restrictCastSucc

private def splitOne {m : ℕ} (ℱ : Finset (Finset (Fin (m + 1)))) : Finset (Finset (Fin m)) :=
  (ℱ.filter fun A => Fin.last m ∈ A).image restrictCastSucc

private lemma card_splitZero_add_splitOne {m : ℕ} (ℱ : Finset (Finset (Fin (m + 1)))) :
    (splitZero ℱ).card + (splitOne ℱ).card = ℱ.card := by
  have h0 : (splitZero ℱ).card = (ℱ.filter fun A => Fin.last m ∉ A).card := by
    refine Finset.card_image_of_injOn fun A hA B hB heq => ?_
    have hAn : Fin.last m ∉ A := (Finset.mem_filter.mp hA).right
    have hBn : Fin.last m ∉ B := (Finset.mem_filter.mp hB).right
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [hAn, hBn]
    · have := Finset.ext_iff.mp heq i
      simpa [restrictCastSucc] using this
  have h1 : (splitOne ℱ).card = (ℱ.filter fun A => Fin.last m ∈ A).card := by
    refine Finset.card_image_of_injOn fun A hA B hB heq => ?_
    have hAn : Fin.last m ∈ A := (Finset.mem_filter.mp hA).right
    have hBn : Fin.last m ∈ B := (Finset.mem_filter.mp hB).right
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [hAn, hBn]
    · have := Finset.ext_iff.mp heq i
      simpa [restrictCastSucc] using this
  rw [h0, h1, add_comm]
  exact Finset.card_filter_add_card_filter_not (s := ℱ) (p := fun A => Fin.last m ∈ A)

private lemma map_castSucc_preimage_of_notMem {m : ℕ} {A : Finset (Fin (m + 1))}
    (hnot : Fin.last m ∉ A) :
    (restrictCastSucc A).map (Fin.castSuccEmb (n := m)) = A := by
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · simp [hnot, Fin.castSucc_ne_last]
  · simp [restrictCastSucc]

private lemma insert_last_map_preimage_of_mem {m : ℕ} {A : Finset (Fin (m + 1))}
    (hmem : Fin.last m ∈ A) :
    insert (Fin.last m) ((restrictCastSucc A).map (Fin.castSuccEmb (n := m))) = A := by
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · simp [hmem]
  · simp [restrictCastSucc, Fin.castSucc_ne_last]

private lemma splitZero_subset_powersetCard {m k : ℕ} {ℱ : Finset (Finset (Fin (m + 1)))}
    (hunif : ℱ ⊆ univ.powersetCard k) :
    splitZero ℱ ⊆ univ.powersetCard k := by
  intro E hE
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hE
  obtain ⟨hAℱ, hnot⟩ := Finset.mem_filter.mp hA
  have hAk : A.card = k := (Finset.mem_powersetCard.mp (hunif hAℱ)).right
  refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
  have hmap := congrArg Finset.card (map_castSucc_preimage_of_notMem hnot)
  rw [Finset.card_map, hAk] at hmap
  exact hmap

private lemma splitOne_subset_powersetCard {m k : ℕ} (hk : 1 ≤ k)
    {ℱ : Finset (Finset (Fin (m + 1)))} (hunif : ℱ ⊆ univ.powersetCard k) :
    splitOne ℱ ⊆ univ.powersetCard (k - 1) := by
  intro E hE
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hE
  obtain ⟨hAℱ, hmem⟩ := Finset.mem_filter.mp hA
  have hAk : A.card = k := (Finset.mem_powersetCard.mp (hunif hAℱ)).right
  refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
  have hmap := congrArg Finset.card (insert_last_map_preimage_of_mem hmem)
  have hnot_last : Fin.last m ∉ (restrictCastSucc A).map (Fin.castSuccEmb (n := m)) := by
    simp [Fin.castSucc_ne_last]
  rw [Finset.card_insert_of_notMem hnot_last, Finset.card_map, hAk] at hmap
  omega

private lemma mem_splitZero_iff {m : ℕ} {ℱ : Finset (Finset (Fin (m + 1)))}
    {E : Finset (Fin m)} :
    E ∈ splitZero ℱ ↔ E.map (Fin.castSuccEmb (n := m)) ∈ ℱ := by
  constructor
  · intro hE
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hAℱ, hnot⟩ := Finset.mem_filter.mp hA
    rwa [map_castSucc_preimage_of_notMem hnot]
  · intro hmem
    refine Finset.mem_image.mpr ⟨E.map (Fin.castSuccEmb (n := m)),
      Finset.mem_filter.mpr ⟨hmem, by simp [Fin.castSucc_ne_last]⟩, ?_⟩
    ext i; simp [restrictCastSucc]

private lemma mem_splitOne_iff {m : ℕ} {ℱ : Finset (Finset (Fin (m + 1)))}
    {E : Finset (Fin m)} :
    E ∈ splitOne ℱ ↔ insert (Fin.last m) (E.map (Fin.castSuccEmb (n := m))) ∈ ℱ := by
  constructor
  · intro hE
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hAℱ, hmem⟩ := Finset.mem_filter.mp hA
    rwa [insert_last_map_preimage_of_mem hmem]
  · intro hmem
    refine Finset.mem_image.mpr ⟨insert (Fin.last m) (E.map (Fin.castSuccEmb (n := m))),
      Finset.mem_filter.mpr ⟨hmem, Finset.mem_insert_self _ _⟩, ?_⟩
    ext i; simp [restrictCastSucc, Fin.castSucc_ne_last]

private lemma splitZero_isTIntersecting {m t : ℕ} {ℱ : Finset (Finset (Fin (m + 1)))}
    (hinter : IsTIntersecting t ℱ) : IsTIntersecting t (splitZero ℱ) := by
  intro E₁ h1 E₂ h2
  have h1' := mem_splitZero_iff.mp h1
  have h2' := mem_splitZero_iff.mp h2
  have hinter' := hinter _ h1' _ h2'
  have heq : E₁.map (Fin.castSuccEmb (n := m)) ∩ E₂.map (Fin.castSuccEmb (n := m)) =
      (E₁ ∩ E₂).map (Fin.castSuccEmb (n := m)) := by
    ext x; refine Fin.lastCases ?_ (fun i => ?_) x <;> simp [Fin.castSucc_ne_last]
  rwa [heq, Finset.card_map] at hinter'

private lemma splitOne_isTIntersecting_of_shifted {m k t : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hm : 2 * k - t ≤ m) {ℱ : Finset (Finset (Fin (m + 1)))}
    (hunif : ℱ ⊆ univ.powersetCard k) (hinter : IsTIntersecting t ℱ)
    (hsh : ∀ i j : Fin (m + 1), i < j → ∀ A ∈ ℱ, shiftSet i j A ∈ ℱ) :
    IsTIntersecting t (splitOne ℱ) := by
  intro E₁ h1 E₂ h2
  have h1' := mem_splitOne_iff.mp h1
  have h2' := mem_splitOne_iff.mp h2
  have hE1k : E₁.card = k - 1 :=
    (Finset.mem_powersetCard.mp (splitOne_subset_powersetCard (by omega) hunif h1)).right
  have hE2k : E₂.card = k - 1 :=
    (Finset.mem_powersetCard.mp (splitOne_subset_powersetCard (by omega) hunif h2)).right
  by_contra hlt
  have hle : (E₁ ∩ E₂).card ≤ t - 1 := by omega
  have hge : t - 1 ≤ (E₁ ∩ E₂).card := by
    have hcap := hinter _ h1' _ h2'
    have hcap_eq : insert (Fin.last m) (E₁.map (Fin.castSuccEmb (n := m))) ∩
        insert (Fin.last m) (E₂.map (Fin.castSuccEmb (n := m))) =
        insert (Fin.last m) ((E₁ ∩ E₂).map (Fin.castSuccEmb (n := m))) := by
      ext x
      refine Fin.lastCases ?_ (fun i => ?_) x
      · simp
      · simp [Fin.castSucc_ne_last]
    have hnot : Fin.last m ∉ (E₁ ∩ E₂).map (Fin.castSuccEmb (n := m)) := by
      simp [Fin.castSucc_ne_last]
    rw [hcap_eq, Finset.card_insert_of_notMem hnot, Finset.card_map] at hcap
    omega
  have hunion_lt : (E₁ ∪ E₂).card < m := by
    have hiu := Finset.card_union_add_card_inter E₁ E₂
    omega
  have hex : ∃ u : Fin m, u ∉ E₁ ∪ E₂ := by
    have hlt' : (E₁ ∪ E₂).card < (univ : Finset (Fin m)).card := by simpa using hunion_lt
    obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
    exact ⟨u, hu⟩
  obtain ⟨u, hu⟩ := hex
  have hu1 : u ∉ E₁ := fun h => hu (Finset.mem_union_left _ h)
  have hu2 : u ∉ E₂ := fun h => hu (Finset.mem_union_right _ h)
  let A₁ := insert (Fin.last m) (E₁.map (Fin.castSuccEmb (n := m)))
  have hshift_eq : shiftSet u.castSucc (Fin.last m) A₁ =
      insert u.castSucc (E₁.map (Fin.castSuccEmb (n := m))) := by
    have hcond : Fin.last m ∈ A₁ ∧ u.castSucc ∉ A₁ := by
      refine ⟨Finset.mem_insert_self _ _, ?_⟩
      simp [A₁, Fin.castSucc_ne_last, hu1]
    dsimp only [shiftSet]
    rw [ite_eq_left hcond]
    dsimp only [A₁]
    rw [Finset.erase_insert (by simp [Fin.castSucc_ne_last])]
  have hA₁s : insert u.castSucc (E₁.map (Fin.castSuccEmb (n := m))) ∈ ℱ :=
    hshift_eq ▸ hsh u.castSucc (Fin.last m) (Fin.castSucc_lt_last u) A₁ h1'
  have hinter' := hinter _ hA₁s _ h2'
  have hcap : insert u.castSucc (E₁.map (Fin.castSuccEmb (n := m))) ∩
      insert (Fin.last m) (E₂.map (Fin.castSuccEmb (n := m))) =
      (E₁ ∩ E₂).map (Fin.castSuccEmb (n := m)) := by
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [(Fin.castSucc_ne_last u).symm, Fin.castSucc_ne_last]
    · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
        Fin.castSucc_inj, exists_eq_right, Fin.castSucc_ne_last, false_or]
      constructor
      · rintro ⟨rfl | hi1, hi2⟩
        · exact absurd hi2 hu2
        · exact ⟨hi1, hi2⟩
      · rintro ⟨hi1, hi2⟩; exact ⟨Or.inr hi1, hi2⟩
  rw [hcap, Finset.card_map] at hinter'
  omega

private lemma splitOne_cross_of_shifted {m k : ℕ} (hk : 2 ≤ k) (hm : 2 * k - 1 ≤ m)
    {ℰ₀ ℰ₁ : Finset (Finset (Fin (m + 1)))}
    (hu0 : ℰ₀ ⊆ univ.powersetCard k) (hu1 : ℰ₁ ⊆ univ.powersetCard k)
    (hcross : ∀ A ∈ ℰ₀, ∀ B ∈ ℰ₁, (A ∩ B).Nonempty)
    (hsh0 : ∀ i j : Fin (m + 1), i < j → ∀ A ∈ ℰ₀, shiftSet i j A ∈ ℰ₀) :
    ∀ E ∈ splitOne ℰ₀, ∀ F ∈ splitOne ℰ₁, (E ∩ F).Nonempty := by
  intro E hE F hF
  have hE' := mem_splitOne_iff.mp hE
  have hF' := mem_splitOne_iff.mp hF
  have hEk : E.card = k - 1 :=
    (Finset.mem_powersetCard.mp (splitOne_subset_powersetCard (by omega) hu0 hE)).right
  have hFk : F.card = k - 1 :=
    (Finset.mem_powersetCard.mp (splitOne_subset_powersetCard (by omega) hu1 hF)).right
  have hunion_lt : (E ∪ F).card < m := by
    have := Finset.card_union_le E F; omega
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (E ∪ F).card < (univ : Finset (Fin m)).card by simpa using hunion_lt)
  have huE : u ∉ E := fun h => hu (Finset.mem_union_left _ h)
  have huF : u ∉ F := fun h => hu (Finset.mem_union_right _ h)
  let A := insert (Fin.last m) (E.map (Fin.castSuccEmb (n := m)))
  have hshift_eq : shiftSet u.castSucc (Fin.last m) A =
      insert u.castSucc (E.map (Fin.castSuccEmb (n := m))) := by
    have hcond : Fin.last m ∈ A ∧ u.castSucc ∉ A :=
      ⟨Finset.mem_insert_self _ _, by simp [A, Fin.castSucc_ne_last, huE]⟩
    dsimp only [shiftSet]
    rw [ite_eq_left hcond]
    dsimp only [A]
    rw [Finset.erase_insert (by simp [Fin.castSucc_ne_last])]
  have hAs : insert u.castSucc (E.map (Fin.castSuccEmb (n := m))) ∈ ℰ₀ :=
    hshift_eq ▸ hsh0 u.castSucc (Fin.last m) (Fin.castSucc_lt_last u) A hE'
  obtain ⟨x, hx⟩ := hcross _ hAs _ hF'
  have hx' := Finset.mem_inter.mp hx
  refine Fin.lastCases (fun hx'' => ?_) (fun i hx'' => ?_) x hx'
  · simp [(Fin.castSucc_ne_last u).symm, Fin.castSucc_ne_last] at hx''
  · simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj,
      exists_eq_right, Fin.castSucc_ne_last, false_or] at hx''
    rcases hx''.left with rfl | hiE
    · exact absurd hx''.right huF
    · exact ⟨i, Finset.mem_inter.mpr ⟨hiE, hx''.right⟩⟩

/-- Counting `r`-subsets of `U` intersecting a fixed subset `S ⊆ U`. -/
private lemma card_powersetCard_inter_nonempty {α : Type*} [DecidableEq α]
    {U S : Finset α} {r : ℕ} (hSU : S ⊆ U) :
    ((U.powersetCard r).filter fun A => (A ∩ S).Nonempty).card =
      U.card.choose r - (U.card - S.card).choose r := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := U.powersetCard r) (p := fun A => (A ∩ S).Nonempty)
  have hdisj_eq : (U.powersetCard r).filter (fun A => ¬ (A ∩ S).Nonempty) =
      (U \ S).powersetCard r := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard,
      Finset.not_nonempty_iff_eq_empty, Finset.subset_sdiff, Finset.disjoint_iff_inter_eq_empty]
    tauto
  rw [hdisj_eq, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset hSU] at hpart
  omega

/-- Counting `k`-subsets of `Fin n` containing `x` gives `(n - 1).choose (k - 1)`. -/
private lemma card_starUniformFamily {n k : ℕ} (hk : 1 ≤ k) (x : Fin n) :
    (starUniformFamily n k x).card = (n - 1).choose (k - 1) := by
  have hbij : (starUniformFamily n k x).card = ((univ.erase x).powersetCard (k - 1)).card := by
    refine Finset.card_bij (fun A _ => A.erase x) ?_ ?_ ?_
    · intro A hA
      obtain ⟨hAp, hxA⟩ := Finset.mem_filter.mp hA
      have hAk : A.card = k := (Finset.mem_powersetCard.mp hAp).right
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase x (Finset.subset_univ A), ?_⟩
      rw [Finset.card_erase_of_mem hxA, hAk]
    · intro A₁ h₁ A₂ h₂ heq
      have hx₁ : x ∈ A₁ := (Finset.mem_filter.mp h₁).right
      have hx₂ : x ∈ A₂ := (Finset.mem_filter.mp h₂).right
      rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, heq]
    · intro B hB
      obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hB
      have hnx : x ∉ B := fun hx => (Finset.mem_erase.mp (hBsub hx)).left rfl
      refine ⟨insert x B, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self x B⟩,
        Finset.erase_insert hnx⟩
      rw [Finset.card_insert_of_notMem hnx, hBcard]; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ, Fintype.card_fin]

end SplittingHelpers

/-- Pascal's identity written with predecessor subtractions for `1 ≤ a` and `1 ≤ b`. -/
private lemma choose_pascal_pred {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a.choose b = (a - 1).choose (b - 1) + (a - 1).choose b := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  exact Nat.choose_succ_succ a' b'

/-- **Frankl–Tokushige / Hilton–Milner Cross-Intersecting Sum Bound:** for `1 ≤ k` and `2 * k ≤ n`,
any two nonempty cross-intersecting `k`-uniform families on `Fin n` satisfy
`ℰ₀.card + ℰ₁.card ≤ n.choose k - (n - k).choose k + 1`, and this bound is attained. -/
theorem cross_intersecting_hilton_milner {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (∀ {ℰ₀ ℰ₁ : Finset (Finset (Fin n))},
      ℰ₀ ⊆ univ.powersetCard k → ℰ₁ ⊆ univ.powersetCard k →
      ℰ₀.Nonempty → ℰ₁.Nonempty →
      (∀ A ∈ ℰ₀, ∀ B ∈ ℰ₁, (A ∩ B).Nonempty) →
      ℰ₀.card + ℰ₁.card ≤ n.choose k - (n - k).choose k + 1) ∧
    (∃ ℰ₀ ℰ₁ : Finset (Finset (Fin n)),
      ℰ₀ ⊆ univ.powersetCard k ∧ ℰ₁ ⊆ univ.powersetCard k ∧
      ℰ₀.Nonempty ∧ ℰ₁.Nonempty ∧
      (∀ A ∈ ℰ₀, ∀ B ∈ ℰ₁, (A ∩ B).Nonempty) ∧
      ℰ₀.card + ℰ₁.card = n.choose k - (n - k).choose k + 1) := by
  have hbound : ∀ s : ℕ, ∀ n k : ℕ, n + k ≤ s → 1 ≤ k → 2 * k ≤ n →
      ∀ {ℰ₀ ℰ₁ : Finset (Finset (Fin n))},
        ℰ₀ ⊆ univ.powersetCard k → ℰ₁ ⊆ univ.powersetCard k →
        ℰ₀.Nonempty → ℰ₁.Nonempty →
        (∀ A ∈ ℰ₀, ∀ B ∈ ℰ₁, (A ∩ B).Nonempty) →
        ℰ₀.card + ℰ₁.card ≤ n.choose k - (n - k).choose k + 1 := by
    intro s
    induction s with
    | zero => intro n k hs hk'; omega
    | succ s ih =>
      intro n k hs hk' hn' ℰ₀ ℰ₁ hu0 hu1 hne0 hne1 hcross
      -- Base `k = 1`:
      by_cases hk1 : k = 1
      · subst hk1
        obtain ⟨A, hA⟩ := hne0
        have hA1 : A.card = 1 := (Finset.mem_powersetCard.mp (hu0 hA)).right
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA1
        have h1_sub : ℰ₁ ⊆ {{x}} := fun B hB => by
          have hB1 : B.card = 1 := (Finset.mem_powersetCard.mp (hu1 hB)).right
          obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hB1
          obtain ⟨z, hz⟩ := hcross {x} hA {y} hB
          have hz' := Finset.mem_inter.mp hz
          rw [Finset.mem_singleton.mp hz'.left] at hz'
          rw [Finset.mem_singleton, Finset.mem_singleton.mp hz'.right]
        obtain ⟨B, hB⟩ := hne1
        have hBx : B = {x} := Finset.mem_singleton.mp (h1_sub hB)
        have h0_sub : ℰ₀ ⊆ {{x}} := fun A' hA' => by
          have hA1' : A'.card = 1 := (Finset.mem_powersetCard.mp (hu0 hA')).right
          obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hA1'
          obtain ⟨z, hz⟩ := hcross {y} hA' B hB
          rw [hBx] at hz
          have hz' := Finset.mem_inter.mp hz
          rw [Finset.mem_singleton.mp hz'.right] at hz'
          rw [Finset.mem_singleton, Finset.mem_singleton.mp hz'.left]
        have hc0 : ℰ₀.card ≤ 1 := (Finset.card_le_card h0_sub).trans (by simp)
        have hc1 : ℰ₁.card ≤ 1 := (Finset.card_le_card h1_sub).trans (by simp)
        rw [Nat.choose_one_right, Nat.choose_one_right]; omega
      · -- Base `n = 2 * k`: complement pairing gives `ℰ₀.card + ℰ₁.card ≤ (2 * k).choose k`.
        by_cases hn2k : n = 2 * k
        · subst hn2k
          let complImg := ℰ₁.image fun B : Finset (Fin (2 * k)) => univ \ B
          have hdisj : Disjoint ℰ₀ complImg := by
            refine Finset.disjoint_left.mpr fun A hA hAc => ?_
            obtain ⟨B, hB, hEq⟩ := Finset.mem_image.mp hAc
            obtain ⟨x, hx⟩ := hcross A hA B hB
            have hx' := Finset.mem_inter.mp hx
            rw [← hEq] at hx'
            exact (Finset.mem_sdiff.mp hx'.left).right hx'.right
          have hsub : ℰ₀ ∪ complImg ⊆ univ.powersetCard k := by
            refine Finset.union_subset hu0 fun A hA => ?_
            obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
            have hBk : B.card = k := (Finset.mem_powersetCard.mp (hu1 hB)).right
            refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hBk]
            omega
          have hcompl_card : complImg.card = ℰ₁.card :=
            Finset.card_image_of_injective _ fun B₁ B₂ h => by
              ext x; have := Finset.ext_iff.mp h x; simpa [not_iff_not] using this
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, hcompl_card, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin] at hle
          have hsubk : 2 * k - k = k := by omega
          rw [hsubk, Nat.choose_self]
          have hpos : 1 ≤ (2 * k).choose k := Nat.choose_pos (by omega)
          omega
        · -- Inductive step: `k ≥ 2` and `n = m + 1` with `2 * k ≤ m`.
          have hk2 : 2 ≤ k := by omega
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have hm2k : 2 * k ≤ m := by omega
          -- Shift `(ℰ₀, ℰ₁)` simultaneously until fully shifted.
          obtain ⟨𝒢₀, 𝒢₁, hc0, hc1, gu0, gu1, gcross, gsh0, gsh1⟩ :=
            exists_shifted_pair hu0 hu1 hcross
          rw [← hc0, ← hc1]
          have gne0 : 𝒢₀.Nonempty := Finset.card_pos.mp (hc0.symm ▸ Finset.card_pos.mpr hne0)
          have gne1 : 𝒢₁.Nonempty := Finset.card_pos.mp (hc1.symm ▸ Finset.card_pos.mpr hne1)
          let I₀ : Finset (Fin (m + 1)) := univ.filter fun x => x.val < k
          have hI₀_0 : I₀ ∈ 𝒢₀ := by
            obtain ⟨A, hA⟩ := gne0
            exact initInterval_mem_of_shifted (by omega) gsh0 hA
              (Finset.mem_powersetCard.mp (gu0 hA)).right
          have hI₀_1 : I₀ ∈ 𝒢₁ := by
            obtain ⟨B, hB⟩ := gne1
            exact initInterval_mem_of_shifted (by omega) gsh1 hB
              (Finset.mem_powersetCard.mp (gu1 hB)).right
          have hlast_not : Fin.last m ∉ I₀ := by
            simp only [I₀, Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and]; omega
          let ℰ0_0 := splitZero 𝒢₀
          let ℰ1_0 := splitZero 𝒢₁
          let ℰ0_1 := splitOne 𝒢₀
          let ℰ1_1 := splitOne 𝒢₁
          have hne00 : ℰ0_0.Nonempty :=
            ⟨_, Finset.mem_image.mpr ⟨I₀, Finset.mem_filter.mpr ⟨hI₀_0, hlast_not⟩, rfl⟩⟩
          have hne10 : ℰ1_0.Nonempty :=
            ⟨_, Finset.mem_image.mpr ⟨I₀, Finset.mem_filter.mpr ⟨hI₀_1, hlast_not⟩, rfl⟩⟩
          have hcross0 : ∀ E ∈ ℰ0_0, ∀ F ∈ ℰ1_0, (E ∩ F).Nonempty := fun E hE F hF => by
            obtain ⟨x, hx⟩ := gcross _ (mem_splitZero_iff.mp hE) _ (mem_splitZero_iff.mp hF)
            have hx' := Finset.mem_inter.mp hx
            refine Fin.lastCases (fun h => by simp [Fin.castSucc_ne_last] at h)
              (fun i h => ⟨i, Finset.mem_inter.mpr ⟨by simpa using h.left, by simpa using h.right⟩⟩)
              x hx'
          have hIH0 : ℰ0_0.card + ℰ1_0.card ≤ m.choose k - (m - k).choose k + 1 :=
            ih m k (by omega) hk' hm2k (splitZero_subset_powersetCard gu0)
              (splitZero_subset_powersetCard gu1) hne00 hne10 hcross0
          have hcross1 : ∀ E ∈ ℰ0_1, ∀ F ∈ ℰ1_1, (E ∩ F).Nonempty :=
            splitOne_cross_of_shifted hk2 (by omega) gu0 gu1 gcross gsh0
          -- Show `ℰ0_1.card + ℰ1_1.card ≤ m.choose (k - 1) - (m - k).choose (k - 1)`.
          have hIH1 : ℰ0_1.card + ℰ1_1.card ≤ m.choose (k - 1) - (m - k).choose (k - 1) := by
            let I₀' : Finset (Fin m) := univ.filter fun x => x.val < k
            have hI₀'_card : I₀'.card = k := by
              simpa only [Nat.zero_le, true_and, Nat.sub_zero] using
                card_filter_fin_val_Ico (n := m) (a := 0) (b := k) (by omega)
            by_cases h1e : ℰ1_1 = ∅
            · rw [h1e, Finset.card_empty, add_zero]
              have hsub : ℰ0_1 ⊆ (univ.powersetCard (k - 1)).filter fun E => (E ∩ I₀').Nonempty :=
                by
                intro E hE
                refine Finset.mem_filter.mpr
                  ⟨splitOne_subset_powersetCard hk' gu0 hE, ?_⟩
                obtain ⟨x, hx⟩ := gcross _ (mem_splitOne_iff.mp hE) I₀ hI₀_1
                have hx' := Finset.mem_inter.mp hx
                refine Fin.lastCases (fun h => absurd h.right hlast_not) (fun i h => ?_) x hx'
                have hiE : i ∈ E := by
                  simpa [Fin.castSucc_ne_last] using h.left
                have hiI : i ∈ I₀' := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ i, (Finset.mem_filter.mp h.right).right⟩
                exact ⟨i, Finset.mem_inter.mpr ⟨hiE, hiI⟩⟩
              have hc := (Finset.card_le_card hsub).trans_eq
                (card_powersetCard_inter_nonempty (Finset.subset_univ I₀'))
              rwa [Finset.card_univ, Fintype.card_fin, hI₀'_card] at hc
            · by_cases h0e : ℰ0_1 = ∅
              · rw [h0e, Finset.card_empty, zero_add]
                have hsub : ℰ1_1 ⊆ (univ.powersetCard (k - 1)).filter fun F =>
                  (F ∩ I₀').Nonempty := by
                  intro F hF
                  refine Finset.mem_filter.mpr
                    ⟨splitOne_subset_powersetCard hk' gu1 hF, ?_⟩
                  obtain ⟨x, hx⟩ := gcross I₀ hI₀_0 _ (mem_splitOne_iff.mp hF)
                  have hx' := Finset.mem_inter.mp hx
                  refine Fin.lastCases (fun h => absurd h.left hlast_not) (fun i h => ?_) x hx'
                  have hiF : i ∈ F := by simpa [Fin.castSucc_ne_last] using h.right
                  have hiI : i ∈ I₀' := Finset.mem_filter.mpr
                    ⟨Finset.mem_univ i, (Finset.mem_filter.mp h.left).right⟩
                  exact ⟨i, Finset.mem_inter.mpr ⟨hiF, hiI⟩⟩
                have hc := (Finset.card_le_card hsub).trans_eq
                  (card_powersetCard_inter_nonempty (Finset.subset_univ I₀'))
                rwa [Finset.card_univ, Fintype.card_fin, hI₀'_card] at hc
              · have hIH1' := ih m (k - 1) (by omega) (by omega) (by omega)
                  (splitOne_subset_powersetCard hk' gu0) (splitOne_subset_powersetCard hk' gu1)
                  (Finset.ne_empty_iff_nonempty.mp h0e) (Finset.ne_empty_iff_nonempty.mp h1e)
                  hcross1
                have hpascal : (m - (k - 1)).choose (k - 1) =
                    (m - k).choose (k - 2) + (m - k).choose (k - 1) := by
                  simpa only [show m - (k - 1) - 1 = m - k by omega,
                    show k - 1 - 1 = k - 2 by omega] using
                    choose_pascal_pred (a := m - (k - 1)) (b := k - 1) (by omega) (by omega)
                have hpos : 1 ≤ (m - k).choose (k - 2) := Nat.choose_pos (by omega)
                have hle_m : (m - k).choose (k - 1) + (m - k).choose (k - 2) ≤ m.choose (k - 1) :=
                  by
                  rw [add_comm, ← hpascal]; exact Nat.choose_le_choose _ (by omega)
                rw [hpascal] at hIH1'
                dsimp only [ℰ0_1, ℰ1_1]; omega
          have htot : 𝒢₀.card + 𝒢₁.card = (ℰ0_0.card + ℰ1_0.card) + (ℰ0_1.card + ℰ1_1.card) := by
            have h0 := card_splitZero_add_splitOne 𝒢₀
            have h1 := card_splitZero_add_splitOne 𝒢₁
            dsimp only [ℰ0_0, ℰ1_0, ℰ0_1, ℰ1_1]; omega
          have hP1 : (m + 1).choose k = m.choose (k - 1) + m.choose k := by
            simpa only [Nat.add_sub_cancel] using
              choose_pascal_pred (a := m + 1) (b := k) (by omega) (by omega)
          have hP2 : (m + 1 - k).choose k = (m - k).choose (k - 1) + (m - k).choose k := by
            simpa only [show m + 1 - k - 1 = m - k by omega] using
              choose_pascal_pred (a := m + 1 - k) (b := k) (by omega) (by omega)
          have hleA : (m - k).choose k ≤ m.choose k := Nat.choose_le_choose _ (by omega)
          have hleB : (m - k).choose (k - 1) ≤ m.choose (k - 1) := Nat.choose_le_choose _ (by omega)
          omega
  refine
    ⟨fun hu0 hu1 hne0 hne1 hcross => hbound (n + k) n k le_rfl hk hn hu0 hu1 hne0 hne1 hcross, ?_⟩
  -- Attainment witness: `ℰ₀ = {I₀}`, `ℰ₁ = {B ∈ powersetCard k | (B ∩ I₀).Nonempty}`.
  let I₀ : Finset (Fin n) := univ.filter fun x => x.val < k
  have hI₀_card : I₀.card = k := by
    simpa only [Nat.zero_le, true_and, Nat.sub_zero] using
      card_filter_fin_val_Ico (n := n) (a := 0) (b := k) (by omega)
  let ℰ₀ : Finset (Finset (Fin n)) := {I₀}
  let ℰ₁ : Finset (Finset (Fin n)) := (univ.powersetCard k).filter fun B => (B ∩ I₀).Nonempty
  refine ⟨ℰ₀, ℰ₁, ?_, Finset.filter_subset _ _, Finset.singleton_nonempty I₀, ?_, ?_, ?_⟩
  · intro A hA; rw [Finset.mem_singleton.mp hA]
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI₀_card⟩
  · exact ⟨I₀, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI₀_card⟩,
      by rw [Finset.inter_self]; exact Finset.card_pos.mp (by omega)⟩⟩
  · intro A hA B hB
    rw [Finset.mem_singleton.mp hA, Finset.inter_comm]
    exact (Finset.mem_filter.mp hB).right
  · rw [Finset.card_singleton, card_powersetCard_inter_nonempty (Finset.subset_univ I₀),
      Finset.card_univ, Fintype.card_fin, hI₀_card, add_comm]

/-- Witness for non-triviality when `x ∈ {1..k}`: a `k`-set containing `0`, meeting `{1..k}`,
and avoiding `x` (used in both Hilton–Milner attainment and `n = 2 * k` EKR non-rigidity). -/
private lemma exists_mem_zero_inter_B₀_avoiding {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    {x : Fin n} (hx : 1 ≤ x.val ∧ x.val ≤ k) :
    ∃ A : Finset (Fin n), A.card = k ∧ (⟨0, by omega⟩ : Fin n) ∈ A ∧
      (∃ y ∈ A, 1 ≤ y.val ∧ y.val ≤ k) ∧ x ∉ A := by
  let z0 : Fin n := ⟨0, by omega⟩
  let y : Fin n := if x.val = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
  let tail : Finset (Fin n) := univ.filter fun z => k + 1 ≤ z.val ∧ z.val ≤ 2 * k - 2
  have htail_card : tail.card = k - 2 := by
    simpa only [Nat.lt_succ_iff, show 2 * k - 2 + 1 - (k + 1) = k - 2 by omega] using
      card_filter_fin_val_Ico (n := n) (a := k + 1) (b := 2 * k - 2 + 1) (by omega)
  have hy_val : 1 ≤ y.val ∧ y.val ≤ k := by dsimp only [y]; split_ifs <;> dsimp <;> omega
  have hy_ne_x : y ≠ x := by
    dsimp only [y]
    split_ifs <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
  have h0_ne_y : z0 ≠ y := fun h => by have := congrArg Fin.val h; dsimp [z0] at this; omega
  have h0_not_t : z0 ∉ tail := by
    simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and, z0]; omega
  have hy_not_t : y ∉ tail := by
    simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  refine ⟨insert z0 (insert y tail), ?_, Finset.mem_insert_self z0 _,
    ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_self y _), hy_val⟩, ?_⟩
  · rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, not_or]; exact ⟨h0_ne_y, h0_not_t⟩),
      Finset.card_insert_of_notMem hy_not_t, htail_card]; omega
  · simp only [Finset.mem_insert, not_or, tail, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => by have := congrArg Fin.val h; dsimp [z0] at this; omega,
      hy_ne_x.symm, by omega⟩

/-- **Hilton–Milner Theorem (1967) with Sharp Attainment:** for `2 ≤ k` and `2 * k + 1 ≤ n`,
every non-trivial `1`-intersecting `k`-uniform family on `Fin n` has size at most
`(n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 < (n - 1).choose (k - 1)`,
attained by `hiltonMilnerFamily n k`. -/
theorem hilton_milner_card_le_and_attained {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (∀ {ℱ : Finset (Finset (Fin n))},
      ℱ ⊆ univ.powersetCard k → IsTIntersecting 1 ℱ →
      (∀ x : Fin n, ∃ A ∈ ℱ, x ∉ A) →
      ℱ.card ≤ (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1) ∧
    (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 < (n - 1).choose (k - 1) ∧
    hiltonMilnerFamily n k ⊆ univ.powersetCard k ∧
    IsTIntersecting 1 (hiltonMilnerFamily n k) ∧
    (∀ x : Fin n, ∃ A ∈ hiltonMilnerFamily n k, x ∉ A) ∧
    (hiltonMilnerFamily n k).card = (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 := by
  -- Prove the upper bound for ALL `2 ≤ k` and `2 * k ≤ n` by induction on `n + k` (outer) and
  -- `famWeight ℱ` (inner).
  have hHM_bound : ∀ s : ℕ, ∀ n k : ℕ, n + k ≤ s → 2 ≤ k → 2 * k ≤ n →
      ∀ (ℱ : Finset (Finset (Fin n))),
        ℱ ⊆ univ.powersetCard k → IsTIntersecting 1 ℱ →
        (∀ x : Fin n, ∃ A ∈ ℱ, x ∉ A) →
        ℱ.card ≤ (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 := by
    intro s
    induction s with
    | zero => intro n k hs hk'; omega
    | succ s ih =>
      intro n k hs hk' hn'
      -- At `n = 2 * k`, `(n - k - 1).choose (k - 1) = (k - 1).choose (k - 1) = 1`, so EKR suffices!
      by_cases hn2k : n = 2 * k
      · intro ℱ hu hi _
        subst hn2k
        have hsub : 2 * k - k - 1 = k - 1 := by omega
        rw [hsub, Nat.choose_self]
        have hpos : 1 ≤ (2 * k - 1).choose (k - 1) := Nat.choose_pos (by omega)
        have hekr := erdos_ko_rado_card_le (by omega) le_rfl hu hi
        omega
      · -- `n ≥ 2 * k + 1`: inner induction on `famWeight ℱ`.
        have hn2k1 : 2 * k + 1 ≤ n := by omega
        suffices ∀ w : ℕ, ∀ (ℱ : Finset (Finset (Fin n))), famWeight ℱ ≤ w →
            ℱ ⊆ univ.powersetCard k → IsTIntersecting 1 ℱ →
            (∀ x : Fin n, ∃ A ∈ ℱ, x ∉ A) →
            ℱ.card ≤ (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 from
          fun ℱ hu hi hnt => this (famWeight ℱ) ℱ le_rfl hu hi hnt
        intro w
        induction w with
        | zero =>
          intro ℱ hw hu hi hnt
          exfalso
          obtain ⟨A, hA, _⟩ := hnt ⟨0, by omega⟩
          have hAk : A.card = k := (Finset.mem_powersetCard.mp (hu hA)).right
          have hsumA : ∑ x ∈ A, x.val = 0 :=
            Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hA).trans hw)
          have hsub0 : A ⊆ {⟨0, by omega⟩} := fun x hx => Finset.mem_singleton.mpr <| Fin.ext <|
            Nat.eq_zero_of_le_zero
              ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx).trans hsumA.le)
          have := (Finset.card_le_card hsub0).trans_eq (Finset.card_singleton _)
          omega
        | succ w ihw =>
          intro ℱ hw hu hi hnt
          by_cases hsh : ∀ i j : Fin n, i < j → ∀ A ∈ ℱ, shiftSet i j A ∈ ℱ
          · -- Case B: `ℱ` is fully left-shifted and non-trivial!
            let z0 : Fin n := ⟨0, by omega⟩
            obtain ⟨A₀, hA₀, hA₀_0⟩ := hnt z0
            have hB₀_mem : (univ.filter fun x : Fin n => 1 ≤ x.val ∧ x.val ≤ k) ∈ ℱ :=
              shifted_interval_one_to_k_mem (by omega) hsh hA₀
                (Finset.mem_powersetCard.mp (hu hA₀)).right hA₀_0
            by_cases hk2 : k = 2
            · -- `k = 2`: every `A ∈ ℱ` lies in `{z0, z1, z2}`, so `ℱ.card ≤ 3`.
              subst hk2
              let z1 : Fin n := ⟨1, by omega⟩
              let z2 : Fin n := ⟨2, by omega⟩
              have hB₀_eq : (univ.filter fun x : Fin n => 1 ≤ x.val ∧ x.val ≤ 2) = {z1, z2} := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Fin.ext_iff, z1, z2]; omega
              rw [hB₀_eq] at hB₀_mem
              have hall_le2 : ∀ A ∈ ℱ, ∀ x ∈ A, x.val ≤ 2 := by
                intro A hA x hx; by_contra hgt
                have hA2 : A.card = 2 := (Finset.mem_powersetCard.mp (hu hA)).right
                obtain ⟨y, hy⟩ := Finset.card_pos.mp
                  (show 0 < (A ∩ {z1, z2}).card by have := hi A hA {z1, z2} hB₀_mem; omega)
                obtain ⟨hyA, hy12⟩ := Finset.mem_inter.mp hy
                have hy12' : y.val = 1 ∨ y.val = 2 := by
                  simpa only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, z1, z2] using
                    hy12
                have hy_ne_x : y ≠ x := fun h => by subst h; omega
                have hA_eq : A = {y, x} := (Finset.eq_of_subset_of_card_le
                  (fun t ht => by
                    rcases Finset.mem_insert.mp ht with rfl | ht'
                    · exact hyA
                    · rw [Finset.mem_singleton.mp ht']; exact hx)
                  (by rw [Finset.card_pair hy_ne_x, hA2])).symm
                have h0_notA : z0 ∉ A := by
                  rw [hA_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
                    z0, not_or]; omega
                have hshift_mem : shiftSet z0 y A ∈ ℱ :=
                  hsh z0 y (Fin.lt_def.mpr (by dsimp [z0]; omega)) A hA
                have hshift_eq : shiftSet z0 y A = {z0, x} := by
                  dsimp only [shiftSet]
                  rw [ite_eq_left ⟨hyA, h0_notA⟩, hA_eq,
                    Finset.erase_insert (Finset.notMem_singleton.mpr hy_ne_x)]
                rw [hshift_eq] at hshift_mem
                have hinter0 := hi {z0, x} hshift_mem {z1, z2} hB₀_mem
                have hdisj : ({z0, x} : Finset (Fin n)) ∩ {z1, z2} = ∅ := by
                  ext t; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
                    Finset.notMem_empty, iff_false, not_and, not_or, Fin.ext_iff, z0, z1, z2]
                  omega
                rw [hdisj, Finset.card_empty] at hinter0; omega
              have hsub3 : ℱ ⊆ ({z0, z1, z2} : Finset (Fin n)).powersetCard 2 := fun A hA =>
                Finset.mem_powersetCard.mpr ⟨fun x hx => by
                  have := hall_le2 A hA x hx
                  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, z0, z1, z2]
                  omega,
                  (Finset.mem_powersetCard.mp (hu hA)).right⟩
              have hc3 : ℱ.card ≤ 3 := (Finset.card_le_card hsub3).trans <| by
                rw [Finset.card_powersetCard]
                exact (Nat.choose_le_choose 2 Finset.card_le_three).trans_eq (by decide)
              rw [Nat.choose_one_right, Nat.choose_one_right]; omega
            · -- `k ≥ 3` and `n = m + 1` with `2 * k ≤ m`: split at `Fin.last m`.
              have hk3 : 3 ≤ k := by omega
              obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
              let ℱ0 := splitZero ℱ
              let ℱ1 := splitOne ℱ
              let B₀ : Finset (Fin (m + 1)) := univ.filter fun x => 1 ≤ x.val ∧ x.val ≤ k
              have hlast_notB₀ : Fin.last m ∉ B₀ := by
                simp only [B₀, Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and]; omega
              let z0m : Fin m := ⟨0, by omega⟩
              have hnt0 : ∀ x : Fin m, ∃ E ∈ ℱ0, x ∉ E := by
                intro x
                by_cases hx : 1 ≤ x.val ∧ x.val ≤ k
                · have hsh_mem : shiftSet z0m.castSucc x.castSucc B₀ ∈ ℱ :=
                    hsh z0m.castSucc x.castSucc (Fin.lt_def.mpr (by dsimp [z0m]; omega)) B₀ hB₀_mem
                  have hsh_eq : shiftSet z0m.castSucc x.castSucc B₀ =
                      insert z0m.castSucc (B₀.erase x.castSucc) := by
                    dsimp only [shiftSet]
                    exact ite_eq_left ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, by
                      simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and,
                        Fin.val_castSucc, z0m]; omega⟩
                  have hlast_notS : Fin.last m ∉ shiftSet z0m.castSucc x.castSucc B₀ := by
                    rw [hsh_eq, Finset.mem_insert, not_or]
                    exact ⟨(Fin.castSucc_ne_last z0m).symm,
                      fun h => hlast_notB₀ (Finset.mem_of_mem_erase h)⟩
                  refine ⟨_, Finset.mem_image.mpr
                    ⟨_, Finset.mem_filter.mpr ⟨hsh_mem, hlast_notS⟩, rfl⟩, ?_⟩
                  simp only [restrictCastSucc, Finset.mem_filter, Finset.mem_univ, true_and,
                    hsh_eq, Finset.mem_insert, Fin.castSucc_inj, not_or]
                  exact ⟨fun h => by subst h; dsimp [z0m] at hx; omega, Finset.notMem_erase _ _⟩
                · refine ⟨_, Finset.mem_image.mpr
                    ⟨B₀, Finset.mem_filter.mpr ⟨hB₀_mem, hlast_notB₀⟩, rfl⟩, ?_⟩
                  simp only [restrictCastSucc, Finset.mem_filter, Finset.mem_univ, true_and, B₀]
                  exact hx
              have hIH0 : ℱ0.card ≤ (m - 1).choose (k - 1) - (m - k - 1).choose (k - 1) + 1 :=
                ih m k (by omega) hk' (by omega) ℱ0 (splitZero_subset_powersetCard hu)
                  (splitZero_isTIntersecting hi) hnt0
              have hi1 : IsTIntersecting 1 ℱ1 :=
                splitOne_isTIntersecting_of_shifted le_rfl (by omega) (by omega) hu hi hsh
              have hIH1 : ℱ1.card ≤ (m - 1).choose (k - 2) - (m - k - 1).choose (k - 2) := by
                by_cases hnt1 : ∀ x : Fin m, ∃ E ∈ ℱ1, x ∉ E
                · have hbound1 := ih m (k - 1) (by omega) (by omega) (by omega) ℱ1
                    (splitOne_subset_powersetCard (by omega) hu) hi1 hnt1
                  have hP : (m - (k - 1) - 1).choose (k - 2) =
                      (m - k - 1).choose (k - 3) + (m - k - 1).choose (k - 2) := by
                    simpa only [show m - (k - 1) - 1 - 1 = m - k - 1 by omega,
                      show k - 2 - 1 = k - 3 by omega] using
                      choose_pascal_pred (a := m - (k - 1) - 1) (b := k - 2) (by omega) (by omega)
                  have hpos : 1 ≤ (m - k - 1).choose (k - 3) := Nat.choose_pos (by omega)
                  have hle : (m - k - 1).choose (k - 3) + (m - k - 1).choose (k - 2) ≤
                      (m - 1).choose (k - 2) := by
                    rw [← hP]; exact Nat.choose_le_choose _ (by omega)
                  have hksub : k - 1 - 1 = k - 2 := by omega
                  rw [hksub, hP] at hbound1
                  omega
                · -- `ℱ1` is contained in a star centered at some `z : Fin m`; by left-shiftedness
                  -- `ℱ1` is also contained in the star centered at `0`!
                  push Not at hnt1
                  obtain ⟨z, hz⟩ := hnt1
                  have h0_all : ∀ E ∈ ℱ1, z0m ∈ E := by
                    intro E hE
                    by_cases hz0 : z.val = 0
                    · exact (Fin.ext hz0 : z = z0m) ▸ hz E hE
                    · by_contra h0not
                      let A := insert (Fin.last m) (E.map (Fin.castSuccEmb (n := m)))
                      have h0_notA : z0m.castSucc ∉ A := by
                        simp only [A, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
                          Fin.castSucc_inj, not_or, not_exists, not_and]
                        exact ⟨Fin.castSucc_ne_last z0m, fun i hi h => h0not (h ▸ hi)⟩
                      have hzA : z.castSucc ∈ A :=
                        Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨z, hz E hE, rfl⟩)
                      have hS_eq : shiftSet z0m.castSucc z.castSucc A =
                          insert z0m.castSucc (A.erase z.castSucc) := by
                        dsimp only [shiftSet]; exact ite_eq_left ⟨hzA, h0_notA⟩
                      have hS_mem : shiftSet z0m.castSucc z.castSucc A ∈ ℱ :=
                        hsh z0m.castSucc z.castSucc (Fin.lt_def.mpr (by dsimp [z0m]; omega)) A
                          (mem_splitOne_iff.mp hE)
                      have hlast_S : Fin.last m ∈ shiftSet z0m.castSucc z.castSucc A := by
                        rw [hS_eq]
                        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                          ⟨(Fin.castSucc_ne_last z).symm, Finset.mem_insert_self _ _⟩)
                      have hres_mem : restrictCastSucc (shiftSet z0m.castSucc z.castSucc A) ∈ ℱ1 :=
                        Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hS_mem, hlast_S⟩, rfl⟩
                      have hz_in := hz _ hres_mem
                      simp only [restrictCastSucc, Finset.mem_filter, Finset.mem_univ, true_and,
                        hS_eq, Finset.mem_insert, Fin.castSucc_inj] at hz_in
                      rcases hz_in with h | h
                      · exact hz0 (congrArg Fin.val h)
                      · exact Finset.notMem_erase _ _ h
                  let U : Finset (Fin m) := univ.erase z0m
                  let B₀m : Finset (Fin m) := univ.filter fun y => 1 ≤ y.val ∧ y.val ≤ k
                  have hB₀m_sub : B₀m ⊆ U := fun y hy => Finset.mem_erase.mpr
                    ⟨fun h => by
                      have := (Finset.mem_filter.mp hy).right
                      have := congrArg Fin.val h; dsimp [z0m] at this; omega,
                     Finset.mem_univ y⟩
                  have hB₀m_card : B₀m.card = k := by
                    simpa only [Nat.lt_succ_iff, show k + 1 - 1 = k by omega] using
                      card_filter_fin_val_Ico (n := m) (a := 1) (b := k + 1) (by omega)
                  have hsub_card : ℱ1.card ≤
                      ((U.powersetCard (k - 2)).filter fun T => (T ∩ B₀m).Nonempty).card := by
                    refine Finset.card_le_card_of_injOn (fun E => E.erase z0m) ?_ ?_
                    · intro E hE
                      have hEk : E.card = k - 1 :=
                        (Finset.mem_powersetCard.mp
                          (splitOne_subset_powersetCard (by omega) hu hE)).right
                      have h0E : z0m ∈ E := h0_all E hE
                      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                        ⟨Finset.erase_subset_erase z0m (Finset.subset_univ E),
                         by rw [Finset.card_erase_of_mem h0E, hEk]; omega⟩, ?_⟩
                      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 <
                        (insert (Fin.last m) (E.map (Fin.castSuccEmb (n := m))) ∩ B₀).card by
                          have := hi _ (mem_splitOne_iff.mp hE) B₀ hB₀_mem; omega)
                      obtain ⟨hxE, hxB₀⟩ := Finset.mem_inter.mp hx
                      obtain ⟨hx1, hxk⟩ := (Finset.mem_filter.mp hxB₀).right
                      rcases Finset.mem_insert.mp hxE with rfl | hxmap
                      · exact absurd hxB₀ hlast_notB₀
                      · obtain ⟨i, hiE, hiEq⟩ := Finset.mem_map.mp hxmap
                        have hi_val : i.val = x.val := congrArg Fin.val hiEq
                        refine ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr
                          ⟨fun h => by have := congrArg Fin.val h; dsimp [z0m] at this; omega, hiE⟩,
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩⟩
                    · intro E₁ h1 E₂ h2 heq
                      dsimp only at heq
                      rw [← Finset.insert_erase (h0_all E₁ h1),
                        ← Finset.insert_erase (h0_all E₂ h2), heq]
                  rw [card_powersetCard_inter_nonempty hB₀m_sub,
                    Finset.card_erase_of_mem (Finset.mem_univ z0m), Finset.card_univ,
                    Fintype.card_fin, hB₀m_card, show m - 1 - k = m - k - 1 by omega] at hsub_card
                  exact hsub_card
              have htot : ℱ.card = ℱ0.card + ℱ1.card := (card_splitZero_add_splitOne ℱ).symm
              have hP1 : m.choose (k - 1) = (m - 1).choose (k - 2) + (m - 1).choose (k - 1) := by
                simpa only [show k - 1 - 1 = k - 2 by omega] using
                  choose_pascal_pred (a := m) (b := k - 1) (by omega) (by omega)
              have hP2 : (m - k).choose (k - 1) =
                  (m - k - 1).choose (k - 2) + (m - k - 1).choose (k - 1) := by
                simpa only [show k - 1 - 1 = k - 2 by omega] using
                  choose_pascal_pred (a := m - k) (b := k - 1) (by omega) (by omega)
              have hleA : (m - k - 1).choose (k - 1) ≤ (m - 1).choose (k - 1) :=
                Nat.choose_le_choose _ (by omega)
              have hleB : (m - k - 1).choose (k - 2) ≤ (m - 1).choose (k - 2) :=
                Nat.choose_le_choose _ (by omega)
              rw [show m + 1 - 1 = m by omega, show m + 1 - k - 1 = m - k by omega]
              omega
          · -- Not fully shifted: pick `i < j` with `shiftFam i j ℱ ≠ ℱ`.
            push Not at hsh
            obtain ⟨i, j, hij, A₀, hA₀, hnot⟩ := hsh
            have hne : shiftFam i j ℱ ≠ ℱ := fun heq =>
              hnot (heq ▸ Finset.mem_image.mpr ⟨A₀, hA₀, ite_eq_right hnot⟩)
            have hwt_lt := (famWeight_shiftFam_le hij ℱ).right hne
            have hcard_eq := card_shiftFam (i := i) (j := j) ℱ
            have hu' := shiftFam_subset_powersetCard i j hu
            have hi' := shiftFam_isTIntersecting (ne_of_lt hij) hi
            by_cases hnt' : ∀ x : Fin n, ∃ A ∈ shiftFam i j ℱ, x ∉ A
            · rw [← hcard_eq]; exact ihw (shiftFam i j ℱ) (by omega) hu' hi' hnt'
            · -- Case A: `shiftFam i j ℱ` becomes trivial (`⊆ star z`), forcing `z = i` and
              -- `∀ A ∈ ℱ, i ∈ A ∨ j ∈ A`!
              push Not at hnt'
              obtain ⟨z, hz⟩ := hnt'
              have hzi : z = i := by
                by_contra hne_zi
                obtain ⟨A, hA, hzA⟩ := hnt z
                have hmem : (if shiftSet i j A ∈ ℱ then A else shiftSet i j A) ∈ shiftFam i j ℱ :=
                  Finset.mem_image.mpr ⟨A, hA, rfl⟩
                have hz_in := hz _ hmem
                split_ifs at hz_in with hs
                · exact hzA hz_in
                · dsimp only [shiftSet] at hz_in
                  split_ifs at hz_in with hc
                  · rcases Finset.mem_insert.mp hz_in with rfl | hz'
                    · exact hne_zi rfl
                    · exact hzA (Finset.mem_of_mem_erase hz')
                  · exact hzA hz_in
              subst z
              have hij_cover : ∀ A ∈ ℱ, i ∈ A ∨ j ∈ A := by
                intro A hA
                have hmem : (if shiftSet i j A ∈ ℱ then A else shiftSet i j A) ∈ shiftFam i j ℱ :=
                  Finset.mem_image.mpr ⟨A, hA, rfl⟩
                have hi_in := hz _ hmem
                split_ifs at hi_in with hs
                · exact Or.inl hi_in
                · by_cases hiA : i ∈ A
                  · exact Or.inl hiA
                  · by_cases hjA : j ∈ A
                    · exact Or.inr hjA
                    · simp [shiftSet, hjA, hiA] at hi_in
              -- Partition `ℱ` into `ℱ_ij` (`i ∈ A ∧ j ∈ A`), `ℱ_i` (`i ∈ A ∧ j ∉ A`), `ℱ_j` (`i ∉
              -- A ∧ j ∈ A`).
              let ℱ_ij := ℱ.filter fun A => i ∈ A ∧ j ∈ A
              let ℱ_i := ℱ.filter fun A => i ∈ A ∧ j ∉ A
              let ℱ_j := ℱ.filter fun A => j ∈ A ∧ i ∉ A
              have hpart_card : ℱ.card = ℱ_ij.card + ℱ_i.card + ℱ_j.card := by
                have h1 :=
                  (Finset.card_filter_add_card_filter_not (s := ℱ) (p := fun A => i ∈ A)).symm
                have h2 := (Finset.card_filter_add_card_filter_not
                  (s := ℱ.filter fun A => i ∈ A) (p := fun A => j ∈ A)).symm
                have heq_ij : (ℱ.filter fun A => i ∈ A).filter (fun A => j ∈ A) = ℱ_ij := by
                  ext A; simp only [ℱ_ij, Finset.mem_filter, and_assoc]
                have heq_i : (ℱ.filter fun A => i ∈ A).filter (fun A => j ∉ A) = ℱ_i := by
                  ext A; simp only [ℱ_i, Finset.mem_filter, and_assoc]
                have heq_j : ℱ.filter (fun A => i ∉ A) = ℱ_j := by
                  ext A; simp only [ℱ_j, Finset.mem_filter]
                  exact ⟨fun ⟨hA, hni⟩ => ⟨hA, (hij_cover A hA).resolve_left hni, hni⟩,
                    fun ⟨hA, _, hni⟩ => ⟨hA, hni⟩⟩
                rw [h1, h2, heq_ij, heq_i, heq_j]
              -- Reindex `univ.erase i |>.erase j ≃ Fin (n - 2)`.
              let R := (univ.erase i).erase j
              have hR_card : R.card = n - 2 := by
                have hj_mem : j ∈ univ.erase i :=
                  Finset.mem_erase.mpr ⟨(ne_of_lt hij).symm, Finset.mem_univ j⟩
                rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
                  Finset.card_univ, Fintype.card_fin]; omega
              let eR : {x : Fin n // x ∈ R} ≃ Fin (n - 2) :=
                Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR_card])
              let pack (S : Finset (Fin n)) : Finset (Fin (n - 2)) :=
                (S.subtype (· ∈ R)).map eR.toEmbedding
              have hpack_card : ∀ S : Finset (Fin n), S ⊆ R → (pack S).card = S.card :=
                fun S hS => by
                rw [Finset.card_map, Finset.card_subtype, Finset.filter_eq_self.mpr hS]
              have hpack_inj : ∀ S₁ S₂ : Finset (Fin n), S₁ ⊆ R → S₂ ⊆ R →
                  pack S₁ = pack S₂ → S₁ = S₂ := fun S₁ S₂ h1 h2 heq => by
                have heq' := Finset.map_injective eR.toEmbedding heq
                ext x
                by_cases hxR : x ∈ R
                · simpa only [Finset.mem_subtype, hxR] using Finset.ext_iff.mp heq' ⟨x, hxR⟩
                · simp only [show x ∉ S₁ from fun h => hxR (h1 h),
                    show x ∉ S₂ from fun h => hxR (h2 h)]
              have hpack_erase : ∀ (p q : Fin n), (p = i ∧ q = j ∨ p = j ∧ q = i) →
                  ((ℱ.filter fun A => p ∈ A ∧ q ∉ A).image fun A => pack (A.erase p)).card =
                    (ℱ.filter fun A => p ∈ A ∧ q ∉ A).card ∧
                  ((ℱ.filter fun A => p ∈ A ∧ q ∉ A).image fun A => pack (A.erase p)) ⊆
                    univ.powersetCard (k - 1) ∧
                  ((ℱ.filter fun A => p ∈ A ∧ q ∉ A).image fun A => pack (A.erase p)).Nonempty := by
                intro p q hpq
                set 𝒢 := ℱ.filter fun A => p ∈ A ∧ q ∉ A
                have hsub_R : ∀ A ∈ 𝒢, A.erase p ⊆ R := fun A hA x hx => by
                  have hqA : q ∉ A := (Finset.mem_filter.mp hA).right.right
                  have hxp : x ≠ p := Finset.ne_of_mem_erase hx
                  have hxq : x ≠ q := fun h => hqA (h ▸ Finset.mem_of_mem_erase hx)
                  have hne : x ≠ i ∧ x ≠ j := by
                    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨‹_›, ‹_›⟩
                  exact Finset.mem_erase.mpr
                    ⟨hne.right, Finset.mem_erase.mpr ⟨hne.left, Finset.mem_univ _⟩⟩
                refine ⟨?_, ?_, ?_⟩
                · refine Finset.card_image_of_injOn fun A₁ h1 A₂ h2 heq => ?_
                  have hE := hpack_inj _ _ (hsub_R A₁ h1) (hsub_R A₂ h2) heq
                  rw [← Finset.insert_erase (Finset.mem_filter.mp h1).right.left,
                    ← Finset.insert_erase (Finset.mem_filter.mp h2).right.left, hE]
                · intro E hE
                  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hE
                  obtain ⟨hAℱ, hpA, _⟩ := Finset.mem_filter.mp hA
                  have hAk : A.card = k := (Finset.mem_powersetCard.mp (hu hAℱ)).right
                  refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
                  rw [hpack_card _ (hsub_R A hA), Finset.card_erase_of_mem hpA, hAk]
                · obtain ⟨A, hA, hqA⟩ := hnt q
                  have hpA : p ∈ A := by
                    rcases hij_cover A hA with hiA | hjA <;>
                      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                      first | exact hiA | exact hjA | exact absurd hiA hqA | exact absurd hjA hqA
                  exact ⟨pack (A.erase p), Finset.mem_image.mpr
                    ⟨A, Finset.mem_filter.mpr ⟨hA, hpA, hqA⟩, rfl⟩⟩
              let ℰ₀ := ℱ_i.image fun A => pack (A.erase i)
              let ℰ₁ := ℱ_j.image fun A => pack (A.erase j)
              obtain ⟨hℰ₀_card, hℰ₀_unif, hℰ₀_ne⟩ := hpack_erase i j (Or.inl ⟨rfl, rfl⟩)
              obtain ⟨hℰ₁_card, hℰ₁_unif, hℰ₁_ne⟩ := hpack_erase j i (Or.inr ⟨rfl, rfl⟩)
              have hℰ_cross : ∀ E ∈ ℰ₀, ∀ F ∈ ℰ₁, (E ∩ F).Nonempty := by
                intro E hE F hF
                obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hE
                obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hF
                obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (A ∩ B).card by
                  have := hi A (Finset.mem_filter.mp hA).left B (Finset.mem_filter.mp hB).left
                  omega)
                obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
                have hxi : x ≠ i := fun h => (Finset.mem_filter.mp hB).right.right (h ▸ hxB)
                have hxj : x ≠ j := fun h => (Finset.mem_filter.mp hA).right.right (h ▸ hxA)
                have hxR : x ∈ R := Finset.mem_erase.mpr
                  ⟨hxj, Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩⟩
                refine ⟨eR ⟨x, hxR⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
                · exact Finset.mem_map.mpr
                    ⟨⟨x, hxR⟩, Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hxi, hxA⟩), rfl⟩
                · exact Finset.mem_map.mpr
                    ⟨⟨x, hxR⟩, Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hxj, hxB⟩), rfl⟩
              have hcross_le := (cross_intersecting_hilton_milner (n := n - 2) (k := k - 1)
                (by omega) (by omega)).left hℰ₀_unif hℰ₁_unif hℰ₀_ne hℰ₁_ne hℰ_cross
              rw [hℰ₀_card, hℰ₁_card] at hcross_le
              have hℱ_ij_le : ℱ_ij.card ≤ (n - 2).choose (k - 2) := by
                have hbij : ℱ_ij.card ≤ (R.powersetCard (k - 2)).card := by
                  refine Finset.card_le_card_of_injOn (fun A => (A.erase i).erase j) ?_ ?_
                  · intro A hA
                    obtain ⟨hAℱ, hiA, hjA⟩ := Finset.mem_filter.mp hA
                    have hAk : A.card = k := (Finset.mem_powersetCard.mp (hu hAℱ)).right
                    refine Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_erase.mpr
                      ⟨Finset.ne_of_mem_erase hx, Finset.mem_erase.mpr
                        ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx), Finset.mem_univ x⟩⟩,
                      ?_⟩
                    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(ne_of_lt hij).symm, hjA⟩),
                      Finset.card_erase_of_mem hiA, hAk]; omega
                  · intro A₁ h1 A₂ h2 heq
                    dsimp only at heq
                    obtain ⟨_, hi1, hj1⟩ := Finset.mem_filter.mp h1
                    obtain ⟨_, hi2, hj2⟩ := Finset.mem_filter.mp h2
                    have he1 : A₁.erase i = A₂.erase i := by
                      rw [← Finset.insert_erase (Finset.mem_erase.mpr ⟨(ne_of_lt hij).symm, hj1⟩),
                        ← Finset.insert_erase (Finset.mem_erase.mpr ⟨(ne_of_lt hij).symm, hj2⟩),
                        heq]
                    rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, he1]
                rwa [Finset.card_powersetCard, hR_card] at hbij
              have hP : (n - 1).choose (k - 1) =
                  (n - 2).choose (k - 2) + (n - 2).choose (k - 1) := by
                simpa only [show n - 1 - 1 = n - 2 by omega, show k - 1 - 1 = k - 2 by omega] using
                  choose_pascal_pred (a := n - 1) (b := k - 1) (by omega) (by omega)
              rw [show n - 2 - (k - 1) = n - k - 1 by omega] at hcross_le
              have hle_c : (n - k - 1).choose (k - 1) ≤ (n - 2).choose (k - 1) :=
                Nat.choose_le_choose _ (by omega)
              dsimp only [ℱ_i, ℱ_j] at hpart_card
              omega
  -- Now assemble all 6 conjuncts for `2 ≤ k` and `2 * k + 1 ≤ n`.
  let z0 : Fin n := ⟨0, by omega⟩
  let B₀ : Finset (Fin n) := univ.filter fun x => 1 ≤ x.val ∧ x.val ≤ k
  have hB₀_card : B₀.card = k := by
    simpa only [Nat.lt_succ_iff, show k + 1 - 1 = k by omega] using
      card_filter_fin_val_Ico (n := n) (a := 1) (b := k + 1) (by omega)
  have h0_iff : ∀ {A : Finset (Fin n)}, (A.filter fun x : Fin n => x.val = 0).Nonempty ↔ z0 ∈ A :=
    fun {A} => ⟨fun ⟨x, hx⟩ => (Fin.ext (Finset.mem_filter.mp hx).right : x = z0) ▸
      (Finset.mem_filter.mp hx).left, fun hz => ⟨z0, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩⟩
  refine ⟨fun {ℱ} hu hi hnt => hHM_bound (n + k) n k le_rfl hk (by omega) ℱ hu hi hnt, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- Strict gap: `1 < (n - k - 1).choose (k - 1)`.
    have hP : (n - k - 1).choose (k - 1) =
        (n - k - 2).choose (k - 2) + (n - k - 2).choose (k - 1) := by
      simpa only [show n - k - 1 - 1 = n - k - 2 by omega, show k - 1 - 1 = k - 2 by omega] using
        choose_pascal_pred (a := n - k - 1) (b := k - 1) (by omega) (by omega)
    have ha_pos : 1 ≤ (n - k - 2).choose (k - 2) := Nat.choose_pos (by omega)
    have hb_pos : 1 ≤ (n - k - 2).choose (k - 1) := Nat.choose_pos (by omega)
    have hle : (n - k - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
      Nat.choose_le_choose _ (by omega)
    omega
  · -- `hiltonMilnerFamily n k ⊆ univ.powersetCard k`.
    intro A hA
    dsimp only [hiltonMilnerFamily] at hA
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB₀_card⟩
    · exact (Finset.mem_filter.mp hA').left
  · -- `IsTIntersecting 1 (hiltonMilnerFamily n k)`.
    intro A hA B hB
    dsimp only [hiltonMilnerFamily] at hA hB
    rcases Finset.mem_insert.mp hA with rfl | hA' <;> rcases Finset.mem_insert.mp hB with rfl | hB'
    · rw [Finset.inter_self, hB₀_card]; omega
    · exact Finset.card_pos.mpr
        (by rw [Finset.inter_comm]; exact (Finset.mem_filter.mp hB').right.right)
    · exact Finset.card_pos.mpr (Finset.mem_filter.mp hA').right.right
    · exact Finset.card_pos.mpr ⟨z0, Finset.mem_inter.mpr
        ⟨h0_iff.mp (Finset.mem_filter.mp hA').right.left,
         h0_iff.mp (Finset.mem_filter.mp hB').right.left⟩⟩
  · -- Non-triviality: `∀ x : Fin n, ∃ A ∈ hiltonMilnerFamily n k, x ∉ A`.
    intro x
    by_cases hxB₀ : x ∈ B₀
    · obtain ⟨A, hAk, h0A, ⟨y, hyA, hy1, hyk⟩, hxA⟩ :=
        exists_mem_zero_inter_B₀_avoiding hk (by omega) (Finset.mem_filter.mp hxB₀).right
      exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAk⟩, h0_iff.mpr h0A,
         ⟨y, Finset.mem_inter.mpr ⟨hyA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1, hyk⟩⟩⟩⟩),
        hxA⟩
    · exact ⟨B₀, Finset.mem_insert_self B₀ _, hxB₀⟩
  · -- Exact cardinality of `hiltonMilnerFamily n k`.
    dsimp only [hiltonMilnerFamily]
    let rest := (univ.powersetCard k).filter fun A : Finset (Fin n) =>
      (A.filter fun x : Fin n => x.val = 0).Nonempty ∧ (A ∩ B₀).Nonempty
    have hnot : B₀ ∉ rest := fun hm => by
      have h0 := h0_iff.mp (Finset.mem_filter.mp hm).right.left
      have := (Finset.mem_filter.mp h0).right; dsimp [z0] at this; omega
    rw [Finset.card_insert_of_notMem hnot]
    let U : Finset (Fin n) := univ.erase z0
    have hB₀_sub : B₀ ⊆ U := fun x hx => Finset.mem_erase.mpr
      ⟨fun h => by have := (Finset.mem_filter.mp hx).right; subst h; dsimp [z0] at this; omega,
       Finset.mem_univ x⟩
    have hbij : rest.card =
        ((U.powersetCard (k - 1)).filter fun T => (T ∩ B₀).Nonempty).card := by
      refine Finset.card_nbij' (fun A => A.erase z0) (fun T => insert z0 T) ?_ ?_ ?_ ?_
      · intro A hA
        obtain ⟨hAp, h0ne, hBne⟩ := Finset.mem_filter.mp hA
        have h0A : z0 ∈ A := h0_iff.mp h0ne
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.erase_subset_erase z0 (Finset.subset_univ A),
           by rw [Finset.card_erase_of_mem h0A, (Finset.mem_powersetCard.mp hAp).right]⟩, ?_⟩
        obtain ⟨x, hx⟩ := hBne
        obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
        exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun h => by have := (Finset.mem_filter.mp hxB).right; subst h; dsimp [z0] at this; omega,
           hxA⟩, hxB⟩⟩
      · intro T hT
        obtain ⟨hTp, hTne⟩ := Finset.mem_filter.mp hT
        obtain ⟨hTU, hTk⟩ := Finset.mem_powersetCard.mp hTp
        have h0T : z0 ∉ T := fun hz => (Finset.mem_erase.mp (hTU hz)).left rfl
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          by rw [Finset.card_insert_of_notMem h0T, hTk]; omega⟩,
          h0_iff.mpr (Finset.mem_insert_self z0 T), ?_⟩
        obtain ⟨x, hx⟩ := hTne
        obtain ⟨hxT, hxB⟩ := Finset.mem_inter.mp hx
        exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hxT, hxB⟩⟩
      · intro A hA; exact Finset.insert_erase (h0_iff.mp (Finset.mem_filter.mp hA).right.left)
      · intro T hT
        exact Finset.erase_insert fun hz =>
          (Finset.mem_erase.mp
            ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).left).left hz)).left rfl
    rw [hbij, card_powersetCard_inter_nonempty hB₀_sub,
      Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin,
      hB₀_card, show n - 1 - k = n - k - 1 by omega]

/-- **Erdős–Ko–Rado Star Rigidity (`2 * k + 1 ≤ n`) & Sharp `n = 2 * k` Non-Star Counterexample:**
for `1 ≤ k` and `2 * k + 1 ≤
  n`, a `1`-intersecting `k`-uniform family achieves `(n - 1).choose (k - 1)`
iff it is a full star `starUniformFamily n k x`; whereas at `n = 2 * k` (`2 ≤ k`), non-star
families attain equality. -/
theorem erdos_ko_rado_eq_iff_isStar_and_two_mul_counterexample :
    (∀ {n k : ℕ}, 1 ≤ k → 2 * k + 1 ≤ n → ∀ {ℱ : Finset (Finset (Fin n))},
      ℱ ⊆ univ.powersetCard k → IsTIntersecting 1 ℱ →
      (ℱ.card = (n - 1).choose (k - 1) ↔ ∃ x : Fin n, ℱ = starUniformFamily n k x)) ∧
    (∀ {k : ℕ}, 2 ≤ k → ∃ ℱ : Finset (Finset (Fin (2 * k))),
      ℱ ⊆ univ.powersetCard k ∧ IsTIntersecting 1 ℱ ∧
      ℱ.card = (2 * k - 1).choose (k - 1) ∧
      ∀ x : Fin (2 * k), ∃ A ∈ ℱ, x ∉ A) := by
  constructor
  · intro n k hk hn ℱ hu hi
    constructor
    · intro hcard
      by_cases hk1 : k = 1
      · subst hk1
        rw [Nat.sub_self, Nat.choose_zero_right] at hcard
        obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp hcard
        have hA1 : A.card = 1 :=
          (Finset.mem_powersetCard.mp (hu (Finset.mem_singleton_self A))).right
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA1
        refine ⟨x, ?_⟩
        ext B; simp only [Finset.mem_singleton, starUniformFamily, Finset.mem_filter,
          Finset.mem_powersetCard, Finset.subset_univ, true_and]
        constructor
        · rintro rfl; exact ⟨Finset.card_singleton x, Finset.mem_singleton_self x⟩
        · rintro ⟨hB1, hxB⟩
          obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hB1
          rw [Finset.mem_singleton.mp hxB]
      · have hk2 : 2 ≤ k := by omega
        have hHM := hilton_milner_card_le_and_attained hk2 hn
        have hex_x : ∃ x : Fin n, ∀ A ∈ ℱ, x ∈ A := by
          by_contra hnt; push Not at hnt
          have hle := hHM.left hu hi hnt
          have hlt := hHM.right.left
          omega
        obtain ⟨x, hx⟩ := hex_x
        have hsub : ℱ ⊆ starUniformFamily n k x := fun A hA =>
          Finset.mem_filter.mpr ⟨hu hA, hx A hA⟩
        exact ⟨x, Finset.eq_of_subset_of_card_le hsub
          (by rw [card_starUniformFamily hk x, hcard])⟩
    · rintro ⟨x, rfl⟩
      exact card_starUniformFamily hk x
  · -- Sharp `n = 2 * k` (`k ≥ 2`) non-star EKR-extremal witness.
    intro k hk
    let z0 : Fin (2 * k) := ⟨0, by omega⟩
    let B₀ : Finset (Fin (2 * k)) := univ.filter fun x => 1 ≤ x.val ∧ x.val ≤ k
    have hB₀_card : B₀.card = k := by
      simpa only [Nat.lt_succ_iff, show k + 1 - 1 = k by omega] using
        card_filter_fin_val_Ico (n := 2 * k) (a := 1) (b := k + 1) (by omega)
    let B₀c : Finset (Fin (2 * k)) := univ \ B₀
    have hB₀c_mem : B₀c ∈ starUniformFamily (2 * k) k z0 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hB₀_card]
        omega
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [B₀, z0]⟩
    have hB₀_not_star : B₀ ∉ starUniformFamily (2 * k) k z0 := fun hm => by
      have h0 : z0 ∈ B₀ := (Finset.mem_filter.mp hm).right
      simp [B₀, z0] at h0
    let ℱ : Finset (Finset (Fin (2 * k))) := insert B₀ ((starUniformFamily (2 * k) k z0).erase B₀c)
    refine ⟨ℱ, ?_, ?_, ?_, ?_⟩
    · intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hA'
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB₀_card⟩
      · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hA')).left
    · intro A hA B hB
      rcases Finset.mem_insert.mp hA with rfl | hA' <;>
        rcases Finset.mem_insert.mp hB with rfl | hB'
      · rw [Finset.inter_self, hB₀_card]; omega
      · have hne : B ≠ B₀c := Finset.ne_of_mem_erase hB'
        have hBk : B.card = k :=
          (Finset.mem_powersetCard.mp
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hB')).left).right
        by_contra h0
        have hemp : B₀ ∩ B = ∅ := Finset.card_eq_zero.mp (by omega)
        have hsub : B ⊆ B₀c := fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxB => by
          have : x ∈ B₀ ∩ B := Finset.mem_inter.mpr ⟨hxB, hx⟩
          rw [hemp] at this; exact Finset.notMem_empty x this⟩
        have hB₀c_card : B₀c.card = k := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hB₀_card]
          omega
        exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hB₀c_card, hBk]))
      · have hne : A ≠ B₀c := Finset.ne_of_mem_erase hA'
        have hAk : A.card = k :=
          (Finset.mem_powersetCard.mp
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hA')).left).right
        by_contra h0
        have hemp : A ∩ B₀ = ∅ := Finset.card_eq_zero.mp (by omega)
        have hsub : A ⊆ B₀c := fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxB => by
          have : x ∈ A ∩ B₀ := Finset.mem_inter.mpr ⟨hx, hxB⟩
          rw [hemp] at this; exact Finset.notMem_empty x this⟩
        have hB₀c_card : B₀c.card = k := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hB₀_card]
          omega
        exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hB₀c_card, hAk]))
      · have h0A : z0 ∈ A := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hA')).right
        have h0B : z0 ∈ B := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hB')).right
        exact Finset.card_pos.mpr ⟨z0, Finset.mem_inter.mpr ⟨h0A, h0B⟩⟩
    · have hnot : B₀ ∉ (starUniformFamily (2 * k) k z0).erase B₀c := fun h =>
        hB₀_not_star (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hB₀c_mem,
        card_starUniformFamily (by omega) z0]
      have hpos : 1 ≤ (2 * k - 1).choose (k - 1) := Nat.choose_pos (by omega)
      omega
    · intro x
      by_cases hxB₀ : x ∈ B₀
      · obtain ⟨A, hAk, h0A, ⟨y, hyA, hy1, hyk⟩, hxA⟩ :=
          exists_mem_zero_inter_B₀_avoiding hk le_rfl (Finset.mem_filter.mp hxB₀).right
        have hA_ne_c : A ≠ B₀c := fun h =>
          (Finset.mem_sdiff.mp (h ▸ hyA)).right
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1, hyk⟩)
        exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hA_ne_c,
          Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAk⟩, h0A⟩⟩),
          hxA⟩
      · exact ⟨B₀, Finset.mem_insert_self B₀ _, hxB₀⟩

private lemma choose_two_step_mul {N r : ℕ} (hr1 : 1 ≤ r) (hrN : r < N) :
    N * (N - 1) * (N - 2).choose (r - 1) = r * (N - r) * N.choose r := by
  set j := r - 1
  set q := N - r - 1
  have hr_eq : r = j + 1 := by omega
  have hN_eq : N = j + q + 2 := by omega
  have hN1 : N - 1 = j + q + 1 := by omega
  have hN2 : N - 2 = j + q := by omega
  have hNr : N - r = q + 1 := by omega
  rw [hN1, hN2, hNr, hr_eq, hN_eq]
  have hA : (j + q + 2) * (j + q + 1).choose j = (j + q + 2).choose (j + 1) * (j + 1) :=
    Nat.add_one_mul_choose_eq (j + q + 1) j
  have hB : (j + q + 1) * (j + q).choose j = (j + q + 1).choose j * (q + 1) := by
    have h1 := Nat.add_one_mul_choose_eq (j + q) q
    have hs1 : (j + q).choose q = (j + q).choose j := Nat.choose_symm_add.symm
    have hs2 : (j + q + 1).choose (q + 1) = (j + q + 1).choose j := by
      have hcomm : j + q + 1 = j + (q + 1) := by omega
      rw [hcomm]; exact Nat.choose_symm_add.symm
    rw [hs1, hs2] at h1
    exact h1
  calc (j + q + 2) * (j + q + 1) * (j + q).choose j
      = (j + q + 2) * ((j + q + 1) * (j + q).choose j) := by ring
    _ = (j + q + 2) * ((j + q + 1).choose j * (q + 1)) := by rw [hB]
    _ = ((j + q + 2) * (j + q + 1).choose j) * (q + 1) := by ring
    _ = ((j + q + 2).choose (j + 1) * (j + 1)) * (q + 1) := by rw [hA]
    _ = (j + 1) * (q + 1) * (j + q + 2).choose (j + 1) := by ring

private lemma choose_katona_ratio_mono {k t ℓ : ℕ} (ht : 1 ≤ t) (htk : t + 1 ≤ k)
    (hℓ1 : k - t ≤ ℓ) (hℓ2 : ℓ ≤ k) :
    (2 * k - t).choose ℓ * (2 * (k - 1) - t).choose (k - 1) ≤
      (2 * k - t).choose k * (2 * (k - 1) - t).choose (ℓ - 1) := by
  set N := 2 * k - t
  have hN2 : 2 * (k - 1) - t = N - 2 := by omega
  rw [hN2]
  have hℓ_id := choose_two_step_mul (N := N) (r := ℓ) (by omega) (by omega)
  have hk_id := choose_two_step_mul (N := N) (r := k) (by omega) (by omega)
  have hquad : k * (N - k) ≤ ℓ * (N - ℓ) := by
    set a := k - t
    set b := ℓ - (k - t)
    set c := k - ℓ
    have hk_eq : k = a + b + c := by omega
    have hℓ_eq : ℓ = a + b := by omega
    have hNk : N - k = a := by omega
    have hNℓ : N - ℓ = a + c := by omega
    rw [hNk, hNℓ, hk_eq, hℓ_eq]
    nlinarith
  have hmul : N * (N - 1) * (N.choose ℓ * (N - 2).choose (k - 1)) ≤
      N * (N - 1) * (N.choose k * (N - 2).choose (ℓ - 1)) := by
    calc N * (N - 1) * (N.choose ℓ * (N - 2).choose (k - 1))
        = N.choose ℓ * (N * (N - 1) * (N - 2).choose (k - 1)) := by ring
      _ = N.choose ℓ * (k * (N - k) * N.choose k) := by rw [hk_id]
      _ = k * (N - k) * (N.choose ℓ * N.choose k) := by ring
      _ ≤ ℓ * (N - ℓ) * (N.choose ℓ * N.choose k) := Nat.mul_le_mul_right _ hquad
      _ = N.choose k * (ℓ * (N - ℓ) * N.choose ℓ) := by ring
      _ = N.choose k * (N * (N - 1) * (N - 2).choose (ℓ - 1)) := by rw [← hℓ_id]
      _ = N * (N - 1) * (N.choose k * (N - 2).choose (ℓ - 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) (by omega))

private lemma choose_le_choose_succ_of_two_mul_le {N r : ℕ} (hr : 2 * r + 1 ≤ N) :
    N.choose r ≤ N.choose (r + 1) := by
  set d := N - (r + 1)
  have hN : N = r + d + 1 := by omega
  have hrd : r ≤ d := by omega
  rw [hN]
  have h1 := Nat.add_one_mul_choose_eq (r + d) r
  have h2 := Nat.add_one_mul_choose_eq (r + d) d
  have hs1 : (r + d).choose d = (r + d).choose r := Nat.choose_symm_add.symm
  have hs2 : (r + d + 1).choose (d + 1) = (r + d + 1).choose r := by
    have hcomm : r + d + 1 = r + (d + 1) := by omega
    rw [hcomm]; exact Nat.choose_symm_add.symm
  rw [hs1, hs2] at h2
  have heq : (r + d + 1).choose (r + 1) * (r + 1) = (r + d + 1).choose r * (d + 1) :=
    h1.symm.trans h2
  have hle : (r + d + 1).choose r * (r + 1) ≤ (r + d + 1).choose (r + 1) * (r + 1) := by
    rw [heq]; exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos r)

private lemma choose_le_choose_of_symm_Icc {N a b : ℕ} (hab : a ≤ b) (hb : a + b ≤ N) :
    N.choose a ≤ N.choose b := by
  have hhalf : ∀ c : ℕ, a ≤ c → 2 * c ≤ N → N.choose a ≤ N.choose c := by
    intro c hac hc
    obtain ⟨d, rfl⟩ : ∃ d, c = a + d := ⟨c - a, by omega⟩
    induction d with
    | zero => simp
    | succ d ih =>
      exact (ih (by omega) (by omega)).trans
        (choose_le_choose_succ_of_two_mul_le (by omega))
  by_cases h2b : 2 * b ≤ N
  · exact hhalf b hab h2b
  · rw [← Nat.choose_symm (by omega : b ≤ N)]
    exact hhalf (N - b) (by omega) (by omega)

/-- **Katona's (1964, Theorem 2) Intersecting Shadow Theorem:** every `t`-intersecting `k`-uniform
family `𝒢` on `Fin n` with `1 ≤ t ≤ k` and `k - t ≤ ℓ ≤ k` satisfies the sharp binomial-ratio
shadow bound `𝒢.card * (2 * k - t).choose ℓ ≤ (layerShadow ℓ 𝒢).card * (2 * k - t).choose k`
(sharp on `univ.powersetCard k` for `n = 2 * k - t`). -/
theorem katona_shadow_binomial_ratio_le {n k t ℓ : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hℓ1 : k - t ≤ ℓ) (hℓ2 : ℓ ≤ k)
    {𝒢 : Finset (Finset (Fin n))} (hunif : 𝒢 ⊆ univ.powersetCard k)
    (hinter : IsTIntersecting t 𝒢) :
    𝒢.card * (2 * k - t).choose ℓ ≤ (layerShadow ℓ 𝒢).card * (2 * k - t).choose k := by
  suffices ∀ s : ℕ, ∀ n k ℓ : ℕ, n + k ≤ s → t ≤ k → k - t ≤ ℓ → ℓ ≤ k →
      ∀ {𝒢 : Finset (Finset (Fin n))}, 𝒢 ⊆ univ.powersetCard k → IsTIntersecting t 𝒢 →
      𝒢.card * (2 * k - t).choose ℓ ≤ (layerShadow ℓ 𝒢).card * (2 * k - t).choose k from
    this (n + k) n k ℓ le_rfl htk hℓ1 hℓ2 hunif hinter
  intro s
  induction s with
  | zero => intro n k ℓ hs htk' _ _; omega
  | succ s ih =>
    intro n k ℓ hs htk' hℓ1' hℓ2' 𝒢 hu hi
    -- Base `k = t`: `𝒢` has at most `1` element; if `A ∈ 𝒢`, `A.powersetCard ℓ ⊆ layerShadow ℓ 𝒢`.
    by_cases hkt : k = t
    · subst hkt
      have h2k : 2 * k - k = k := by omega
      rw [h2k, Nat.choose_self, mul_one]
      have hsub1 : 𝒢.card ≤ 1 := Finset.card_le_one.mpr fun A hA B hB => by
        have hAk : A.card = k := (Finset.mem_powersetCard.mp (hu hA)).right
        have hBk : B.card = k := (Finset.mem_powersetCard.mp (hu hB)).right
        have hcap : k ≤ (A ∩ B).card := hi A hA B hB
        have h1 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := A) (s₂ := B))
          (by omega)
        have h2 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := A) (s₂ := B))
          (by omega)
        exact h1.symm.trans h2
      by_cases hemp : 𝒢 = ∅
      · rw [hemp, Finset.card_empty, zero_mul]; exact Nat.zero_le _
      · obtain ⟨A, hA⟩ := Finset.ne_empty_iff_nonempty.mp hemp
        have hAk : A.card = k := (Finset.mem_powersetCard.mp (hu hA)).right
        have hpow_sub : A.powersetCard ℓ ⊆ layerShadow ℓ 𝒢 := fun E hE =>
          Finset.mem_biUnion.mpr ⟨A, hA, hE⟩
        have hsh_ge : k.choose ℓ ≤ (layerShadow ℓ 𝒢).card := by
          simpa [Finset.card_powersetCard, hAk] using Finset.card_le_card hpow_sub
        calc 𝒢.card * k.choose ℓ ≤ 1 * k.choose ℓ := Nat.mul_le_mul_right _ hsub1
          _ = k.choose ℓ := one_mul _
          _ ≤ (layerShadow ℓ 𝒢).card := hsh_ge
    · -- Case `n ≤ 2 * k - t`: direct double counting!
      by_cases hn_small : n ≤ 2 * k - t
      · by_cases hnk : n < k
        · have hemp : 𝒢 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun A hA => by
            have hAk : A.card = k := (Finset.mem_powersetCard.mp (hu hA)).right
            have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
            omega
          rw [hemp, Finset.card_empty, zero_mul]; exact Nat.zero_le _
        · let Sh := layerShadow ℓ 𝒢
          -- Double-count `{(A, E) ∈ 𝒢 ×ˢ Sh | E ⊆ A}`.
          let P := (𝒢 ×ˢ Sh).filter fun p => p.snd ⊆ p.fst
          have hL : P.card = 𝒢.card * k.choose ℓ := by
            have hsplit : P.card = ∑ A ∈ 𝒢, (Sh.filter fun E => E ⊆ A).card := by
              have hbij : P.card = ∑ A ∈ 𝒢, (P.filter fun p => p.fst = A).card :=
                Finset.card_eq_sum_card_fiberwise fun p hp =>
                  (Finset.mem_product.mp (Finset.mem_filter.mp hp).left).left
              rw [hbij]
              refine Finset.sum_congr rfl fun A hA => ?_
              refine Finset.card_bij (fun p _ => p.snd) ?_ ?_ ?_
              · intro p hp
                obtain ⟨hpP, hpA⟩ := Finset.mem_filter.mp hp
                obtain ⟨hprod, hsub⟩ := Finset.mem_filter.mp hpP
                exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).right, hpA ▸ hsub⟩
              · intro p₁ h₁ p₂ h₂ heq
                exact Prod.ext ((Finset.mem_filter.mp h₁).right.trans
                  (Finset.mem_filter.mp h₂).right.symm) heq
              · intro E hE
                obtain ⟨hESh, hEA⟩ := Finset.mem_filter.mp hE
                exact ⟨(A, E), Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA, hESh⟩, hEA⟩, rfl⟩, rfl⟩
            rw [hsplit]
            have hA_val : ∀ A ∈ 𝒢, (Sh.filter fun E => E ⊆ A).card = k.choose ℓ := fun A hA => by
              have heq : Sh.filter (fun E => E ⊆ A) = A.powersetCard ℓ := by
                ext E
                simp only [Finset.mem_filter, Finset.mem_powersetCard, Sh, layerShadow,
                  Finset.mem_biUnion]
                constructor
                · rintro ⟨⟨_, _, _, hEℓ⟩, hEA⟩; exact ⟨hEA, hEℓ⟩
                · rintro ⟨hEA, hEℓ⟩; exact ⟨⟨A, hA, hEA, hEℓ⟩, hEA⟩
              rw [heq, Finset.card_powersetCard, (Finset.mem_powersetCard.mp (hu hA)).right]
            rw [Finset.sum_congr rfl hA_val, Finset.sum_const, smul_eq_mul]
          have hR : P.card ≤ Sh.card * (n - ℓ).choose (k - ℓ) := by
            have hsplit : P.card = ∑ E ∈ Sh, (𝒢.filter fun A => E ⊆ A).card := by
              have hbij : P.card = ∑ E ∈ Sh, (P.filter fun p => p.snd = E).card :=
                Finset.card_eq_sum_card_fiberwise fun p hp =>
                  (Finset.mem_product.mp (Finset.mem_filter.mp hp).left).right
              rw [hbij]
              refine Finset.sum_congr rfl fun E hE => ?_
              refine Finset.card_bij (fun p _ => p.fst) ?_ ?_ ?_
              · intro p hp
                obtain ⟨hpP, hpE⟩ := Finset.mem_filter.mp hp
                obtain ⟨hprod, hsub⟩ := Finset.mem_filter.mp hpP
                exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).left, hpE ▸ hsub⟩
              · intro p₁ h₁ p₂ h₂ heq
                exact Prod.ext heq ((Finset.mem_filter.mp h₁).right.trans
                  (Finset.mem_filter.mp h₂).right.symm)
              · intro A hA
                obtain ⟨hA𝒢, hEA⟩ := Finset.mem_filter.mp hA
                exact ⟨(A, E), Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA𝒢, hE⟩, hEA⟩, rfl⟩, rfl⟩
            rw [hsplit]
            calc ∑ E ∈ Sh, (𝒢.filter fun A => E ⊆ A).card
                ≤ ∑ _E ∈ Sh, (n - ℓ).choose (k - ℓ) := Finset.sum_le_sum fun E hE => by
                  obtain ⟨_, _, hEA₀⟩ := Finset.mem_biUnion.mp hE
                  have hEℓ : E.card = ℓ := (Finset.mem_powersetCard.mp hEA₀).right
                  have hle : (𝒢.filter fun A => E ⊆ A).card ≤
                      ((univ \ E).powersetCard (k - ℓ)).card := by
                    refine Finset.card_le_card_of_injOn (fun A => A \ E) ?_ ?_
                    · intro A hA
                      obtain ⟨hA𝒢, hEA⟩ := Finset.mem_filter.mp hA
                      have hAk : A.card = k := (Finset.mem_powersetCard.mp (hu hA𝒢)).right
                      refine Finset.mem_powersetCard.mpr
                        ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ A)
                          (Finset.Subset.refl E), ?_⟩
                      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hEA, hAk, hEℓ]
                    · intro A₁ h₁ A₂ h₂ heq
                      dsimp only at heq
                      have h1 := (Finset.mem_filter.mp h₁).right
                      have h2 := (Finset.mem_filter.mp h₂).right
                      rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2,
                        heq]
                  rwa [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
                    Finset.card_univ, Fintype.card_fin, hEℓ] at hle
              _ = Sh.card * (n - ℓ).choose (k - ℓ) := by rw [Finset.sum_const, smul_eq_mul]
          have hcle : (n - ℓ).choose (k - ℓ) ≤ (2 * k - t - ℓ).choose (k - ℓ) :=
            Nat.choose_le_choose _ (by omega)
          have hiden : (2 * k - t).choose k * k.choose ℓ =
              (2 * k - t).choose ℓ * (2 * k - t - ℓ).choose (k - ℓ) :=
            Nat.choose_mul hℓ2'
          have hcpos : 0 < (2 * k - t - ℓ).choose (k - ℓ) := Nat.choose_pos (by omega)
          have hmul : (𝒢.card * (2 * k - t).choose ℓ) * (2 * k - t - ℓ).choose (k - ℓ) ≤
              (Sh.card * (2 * k - t).choose k) * (2 * k - t - ℓ).choose (k - ℓ) := by
            calc (𝒢.card * (2 * k - t).choose ℓ) * (2 * k - t - ℓ).choose (k - ℓ)
                = 𝒢.card * ((2 * k - t).choose ℓ * (2 * k - t - ℓ).choose (k - ℓ)) := by ring
              _ = 𝒢.card * ((2 * k - t).choose k * k.choose ℓ) := by rw [← hiden]
              _ = (2 * k - t).choose k * P.card := by rw [hL]; ring
              _ ≤ (2 * k - t).choose k * (Sh.card * (n - ℓ).choose (k - ℓ)) :=
                  Nat.mul_le_mul_left _ hR
              _ ≤ (2 * k - t).choose k * (Sh.card * (2 * k - t - ℓ).choose (k - ℓ)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcle)
              _ = (Sh.card * (2 * k - t).choose k) * (2 * k - t - ℓ).choose (k - ℓ) := by ring
          exact Nat.le_of_mul_le_mul_right hmul hcpos
      · -- Inductive step: `1 ≤ t`, `t + 1 ≤ k`, `1 ≤ ℓ`, and `2 * k - t + 1 ≤ n` (`n = m + 1`).
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        obtain ⟨𝒢', hc', hu', hi', hsh_le, hsh⟩ := exists_shifted_family hu hi ℓ
        rw [← hc']
        refine le_trans ?_ (Nat.mul_le_mul_right _ hsh_le)
        let 𝒢0 := splitZero 𝒢'
        let 𝒢1 := splitOne 𝒢'
        have hIH0 : 𝒢0.card * (2 * k - t).choose ℓ ≤
            (layerShadow ℓ 𝒢0).card * (2 * k - t).choose k :=
          ih m k ℓ (by omega) htk' hℓ1' hℓ2' (splitZero_subset_powersetCard hu')
            (splitZero_isTIntersecting hi')
        have hIH1_raw : 𝒢1.card * (2 * (k - 1) - t).choose (ℓ - 1) ≤
            (layerShadow (ℓ - 1) 𝒢1).card * (2 * (k - 1) - t).choose (k - 1) :=
          ih m (k - 1) (ℓ - 1) (by omega) (by omega) (by omega) (by omega)
            (splitOne_subset_powersetCard (by omega) hu')
            (splitOne_isTIntersecting_of_shifted ht htk' (by omega) hu' hi' hsh)
        have hIH1 : 𝒢1.card * (2 * k - t).choose ℓ ≤
            (layerShadow (ℓ - 1) 𝒢1).card * (2 * k - t).choose k := by
          have hmono := choose_katona_ratio_mono ht (by omega) hℓ1' hℓ2'
          have hpos : 0 < (2 * (k - 1) - t).choose (ℓ - 1) := Nat.choose_pos (by omega)
          have hmul : (𝒢1.card * (2 * k - t).choose ℓ) * (2 * (k - 1) - t).choose (ℓ - 1) ≤
              ((layerShadow (ℓ - 1) 𝒢1).card * (2 * k - t).choose k) *
                (2 * (k - 1) - t).choose (ℓ - 1) := by
            calc (𝒢1.card * (2 * k - t).choose ℓ) * (2 * (k - 1) - t).choose (ℓ - 1)
                = (𝒢1.card * (2 * (k - 1) - t).choose (ℓ - 1)) * (2 * k - t).choose ℓ := by ring
              _ ≤ ((layerShadow (ℓ - 1) 𝒢1).card * (2 * (k - 1) - t).choose (k - 1)) *
                    (2 * k - t).choose ℓ := Nat.mul_le_mul_right _ hIH1_raw
              _ = (layerShadow (ℓ - 1) 𝒢1).card *
                    ((2 * k - t).choose ℓ * (2 * (k - 1) - t).choose (k - 1)) := by ring
              _ ≤ (layerShadow (ℓ - 1) 𝒢1).card *
                    ((2 * k - t).choose k * (2 * (k - 1) - t).choose (ℓ - 1)) :=
                  Nat.mul_le_mul_left _ hmono
              _ = ((layerShadow (ℓ - 1) 𝒢1).card * (2 * k - t).choose k) *
                    (2 * (k - 1) - t).choose (ℓ - 1) := by ring
          exact Nat.le_of_mul_le_mul_right hmul hpos
        -- Partition `layerShadow ℓ 𝒢'` into sets avoiding `Fin.last m` (containing
        -- `layerShadow ℓ 𝒢0`) and sets containing `Fin.last m` (containing
        -- `layerShadow (ℓ - 1) 𝒢1`).
        let Sh0 := (layerShadow ℓ 𝒢0).image fun E => E.map (Fin.castSuccEmb (n := m))
        let Sh1 := (layerShadow (ℓ - 1) 𝒢1).image fun E =>
          insert (Fin.last m) (E.map (Fin.castSuccEmb (n := m)))
        have hdisj : Disjoint Sh0 Sh1 := by
          refine Finset.disjoint_left.mpr fun S h0 h1 => ?_
          obtain ⟨E, _, rfl⟩ := Finset.mem_image.mp h0
          obtain ⟨F, _, hEq⟩ := Finset.mem_image.mp h1
          have hlast : Fin.last m ∈ E.map (Fin.castSuccEmb (n := m)) :=
            hEq ▸ Finset.mem_insert_self _ _
          simp [Fin.castSucc_ne_last] at hlast
        have hsub : Sh0 ∪ Sh1 ⊆ layerShadow ℓ 𝒢' := by
          refine Finset.union_subset ?_ ?_
          · intro S hS
            obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hS
            obtain ⟨A₀, hA₀, hEA₀⟩ := Finset.mem_biUnion.mp hE
            obtain ⟨hsubE, hcardE⟩ := Finset.mem_powersetCard.mp hEA₀
            refine Finset.mem_biUnion.mpr ⟨A₀.map (Fin.castSuccEmb (n := m)),
              mem_splitZero_iff.mp hA₀, Finset.mem_powersetCard.mpr
                ⟨Finset.map_subset_map.mpr hsubE, by rw [Finset.card_map, hcardE]⟩⟩
          · intro S hS
            obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hS
            obtain ⟨A₁, hA₁, hEA₁⟩ := Finset.mem_biUnion.mp hE
            obtain ⟨hsubE, hcardE⟩ := Finset.mem_powersetCard.mp hEA₁
            have hnot_last : Fin.last m ∉ E.map (Fin.castSuccEmb (n := m)) := by
              simp [Fin.castSucc_ne_last]
            refine Finset.mem_biUnion.mpr
              ⟨insert (Fin.last m) (A₁.map (Fin.castSuccEmb (n := m))),
              mem_splitOne_iff.mp hA₁, Finset.mem_powersetCard.mpr
                ⟨Finset.insert_subset_insert _ (Finset.map_subset_map.mpr hsubE),
                 by rw [Finset.card_insert_of_notMem hnot_last, Finset.card_map, hcardE]; omega⟩⟩
        have hc0 : Sh0.card = (layerShadow ℓ 𝒢0).card :=
          Finset.card_image_of_injective _ (Finset.map_injective _)
        have hc1 : Sh1.card = (layerShadow (ℓ - 1) 𝒢1).card := by
          refine Finset.card_image_of_injective _ fun E₁ E₂ heq => ?_
          ext i
          have h := Finset.ext_iff.mp heq i.castSucc
          simpa [Fin.castSucc_ne_last] using h
        calc 𝒢'.card * (2 * k - t).choose ℓ
            = (𝒢0.card + 𝒢1.card) * (2 * k - t).choose ℓ := by
                rw [card_splitZero_add_splitOne]
          _ = 𝒢0.card * (2 * k - t).choose ℓ + 𝒢1.card * (2 * k - t).choose ℓ :=
                Nat.add_mul _ _ _
          _ ≤ (layerShadow ℓ 𝒢0).card * (2 * k - t).choose k +
                (layerShadow (ℓ - 1) 𝒢1).card * (2 * k - t).choose k :=
                Nat.add_le_add hIH0 hIH1
          _ = ((layerShadow ℓ 𝒢0).card + (layerShadow (ℓ - 1) 𝒢1).card) *
                (2 * k - t).choose k := (Nat.add_mul _ _ _).symm
          _ = (Sh0 ∪ Sh1).card * (2 * k - t).choose k := by
                rw [Finset.card_union_of_disjoint hdisj, hc0, hc1]
          _ ≤ (layerShadow ℓ 𝒢').card * (2 * k - t).choose k :=
                Nat.mul_le_mul_right _ (Finset.card_le_card hsub)

/-- **Unweighted Shadow Corollary of Katona's (1964, Theorem 2) Intersecting Shadow Theorem:**
every `t`-intersecting `k`-uniform family `𝒢` on `Fin n` with `1 ≤ t ≤ k` and `k - t ≤ ℓ ≤ k`
satisfies `𝒢.card ≤ (layerShadow ℓ 𝒢).card` (derived from `katona_shadow_binomial_ratio_le` via
unimodality `(2 * k - t).choose k ≤ (2 * k - t).choose ℓ`; at `t = 1, ℓ = k - 1` this gives the
classical intersecting shadow bound `𝒢.card ≤ (layerShadow (k - 1) 𝒢).card`). -/
theorem katona_shadow_card_le {n k t ℓ : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hℓ1 : k - t ≤ ℓ) (hℓ2 : ℓ ≤ k)
    {𝒢 : Finset (Finset (Fin n))} (hunif : 𝒢 ⊆ univ.powersetCard k)
    (hinter : IsTIntersecting t 𝒢) :
    𝒢.card ≤ (layerShadow ℓ 𝒢).card := by
  have hratio := katona_shadow_binomial_ratio_le ht htk hℓ1 hℓ2 hunif hinter
  have hcle : (2 * k - t).choose k ≤ (2 * k - t).choose ℓ := by
    have hsymm : (2 * k - t).choose k = (2 * k - t).choose (k - t) := by
      have heq : 2 * k - t - k = k - t := by omega
      rw [← heq, Nat.choose_symm (by omega)]
    rw [hsymm]
    exact choose_le_choose_of_symm_Icc hℓ1 (by omega)
  have hcpos : 0 < (2 * k - t).choose k := Nat.choose_pos (by omega)
  have hmul : 𝒢.card * (2 * k - t).choose k ≤ (layerShadow ℓ 𝒢).card * (2 * k - t).choose k :=
    (Nat.mul_le_mul_left _ hcle).trans hratio
  exact Nat.le_of_mul_le_mul_right hmul hcpos

/-- **Katona's (1964) Exact `t`-Intersecting Theorem (`1 ≤ t ≤ n`, both parities):** every
`t`-intersecting family `ℱ ⊆ 𝒫(Fin n)` has size at most `katonaBound n t`, attained by
`katonaExtremalFamily n t`. -/
theorem katona_t_intersecting_theorem {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    (∀ ℱ : Finset (Finset (Fin n)), IsTIntersecting t ℱ → ℱ.card ≤ katonaBound n t) ∧
    IsTIntersecting t (katonaExtremalFamily n t) ∧
    (katonaExtremalFamily n t).card = katonaBound n t := by
  -- Step 1: Push bottom layers upward while `∃ A ∈ ℱ, 2 * A.card < n + t - 1`.
  have hpush : ∀ d : ℕ, ∀ ℱ : Finset (Finset (Fin n)), IsTIntersecting t ℱ →
      (∀ A ∈ ℱ, n + t - 1 - 2 * A.card ≤ d) →
      ∃ ℱ' : Finset (Finset (Fin n)),
        ℱ.card ≤ ℱ'.card ∧ IsTIntersecting t ℱ' ∧
        ∀ A ∈ ℱ', n + t - 1 ≤ 2 * A.card := by
    intro d
    induction d with
    | zero =>
      intro ℱ hi hd
      exact ⟨ℱ, le_rfl, hi, fun A hA => by have := hd A hA; omega⟩
    | succ d ih =>
      intro ℱ hi hd
      by_cases hdone : ∀ A ∈ ℱ, n + t - 1 ≤ 2 * A.card
      · exact ⟨ℱ, le_rfl, hi, hdone⟩
      · push Not at hdone
        have hne : ℱ.Nonempty := by obtain ⟨A, hA, _⟩ := hdone; exact ⟨A, hA⟩
        obtain ⟨A_min, hA_min, hmin⟩ := ℱ.exists_min_image Finset.card hne
        set k := A_min.card
        have hk_small : 2 * k < n + t - 1 := by
          obtain ⟨A, hA, hAlt⟩ := hdone
          have := hmin A hA; omega
        have htk : t ≤ k := by have := hi A_min hA_min A_min hA_min; rwa [Finset.inter_self] at this
        let ℱ_k := ℱ.filter fun A => A.card = k
        let Sh := layerShadow (k - t + 1) ℱ_k
        let 𝒞_k := Sh.image fun E => univ \ E
        have hℱ_k_unif : ℱ_k ⊆ univ.powersetCard k := fun A hA =>
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hA).right⟩
        have hℱ_k_inter : IsTIntersecting t ℱ_k := fun A hA B hB =>
          hi A (Finset.mem_filter.mp hA).left B (Finset.mem_filter.mp hB).left
        have h𝒞_card : ℱ_k.card ≤ 𝒞_k.card := by
          have hinj : Function.Injective (fun E : Finset (Fin n) => univ \ E) := fun E₁ E₂ h => by
            ext x; have := Finset.ext_iff.mp h x; simpa [not_iff_not] using this
          rw [Finset.card_image_of_injective _ hinj]
          exact katona_shadow_card_le ht htk (by omega) (by omega) hℱ_k_unif hℱ_k_inter
        have hdisj : Disjoint (ℱ \ ℱ_k) 𝒞_k := by
          refine Finset.disjoint_right.mpr fun B hB hBℱ => ?_
          obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hB
          obtain ⟨A, hA, hEA⟩ := Finset.mem_biUnion.mp hE
          obtain ⟨hEAsub, hEcard⟩ := Finset.mem_powersetCard.mp hEA
          have hAℱ : A ∈ ℱ := (Finset.mem_filter.mp hA).left
          have hAk : A.card = k := (Finset.mem_filter.mp hA).right
          have hBℱ' : univ \ E ∈ ℱ := (Finset.mem_sdiff.mp hBℱ).left
          have hcap := hi A hAℱ (univ \ E) hBℱ'
          have hcap_eq : A ∩ (univ \ E) = A \ E := by ext x; simp
          rw [hcap_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hEAsub, hAk, hEcard] at hcap
          omega
        let ℱ₁ := (ℱ \ ℱ_k) ∪ 𝒞_k
        have hℱ₁_card : ℱ.card ≤ ℱ₁.card := by
          have hsub : ℱ_k ⊆ ℱ := Finset.filter_subset _ _
          have h1 : (ℱ \ ℱ_k).card + ℱ_k.card = ℱ.card := Finset.card_sdiff_add_card_eq_card hsub
          rw [Finset.card_union_of_disjoint hdisj]; omega
        have hℱ₁_inter : IsTIntersecting t ℱ₁ := by
          have h𝒞_size : ∀ C ∈ 𝒞_k, C.card = n - (k - t + 1) := fun C hC => by
            obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC
            obtain ⟨_, _, hEA⟩ := Finset.mem_biUnion.mp hE
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
              (Finset.mem_powersetCard.mp hEA).right]
          intro A hA B hB
          rcases Finset.mem_union.mp hA with hA1 | hA2 <;>
            rcases Finset.mem_union.mp hB with hB1 | hB2
          · exact hi A (Finset.mem_sdiff.mp hA1).left B (Finset.mem_sdiff.mp hB1).left
          · have hAℱ : A ∈ ℱ := (Finset.mem_sdiff.mp hA1).left
            have hA_ne : A.card ≠ k := fun h =>
              (Finset.mem_sdiff.mp hA1).right (Finset.mem_filter.mpr ⟨hAℱ, h⟩)
            have hA_ge : k + 1 ≤ A.card := by have := hmin A hAℱ; omega
            have hBc := h𝒞_size B hB2
            have hu := Finset.card_union_add_card_inter A B
            have hle : (A ∪ B).card ≤ n := by simpa using Finset.card_le_univ (A ∪ B)
            omega
          · have hBℱ : B ∈ ℱ := (Finset.mem_sdiff.mp hB1).left
            have hB_ne : B.card ≠ k := fun h =>
              (Finset.mem_sdiff.mp hB1).right (Finset.mem_filter.mpr ⟨hBℱ, h⟩)
            have hB_ge : k + 1 ≤ B.card := by have := hmin B hBℱ; omega
            have hAc := h𝒞_size A hA2
            have hu := Finset.card_union_add_card_inter A B
            have hle : (A ∪ B).card ≤ n := by simpa using Finset.card_le_univ (A ∪ B)
            omega
          · have hAc := h𝒞_size A hA2
            have hBc := h𝒞_size B hB2
            have hu := Finset.card_union_add_card_inter A B
            have hle : (A ∪ B).card ≤ n := by simpa using Finset.card_le_univ (A ∪ B)
            omega
        have hℱ₁_d : ∀ A ∈ ℱ₁, n + t - 1 - 2 * A.card ≤ d := by
          intro A hA
          rcases Finset.mem_union.mp hA with hA1 | hA2
          · have hAℱ : A ∈ ℱ := (Finset.mem_sdiff.mp hA1).left
            have hA_ne : A.card ≠ k := fun h =>
              (Finset.mem_sdiff.mp hA1).right (Finset.mem_filter.mpr ⟨hAℱ, h⟩)
            have hA_ge : k + 1 ≤ A.card := by have := hmin A hAℱ; omega
            have hmin_d := hd A_min hA_min
            omega
          · obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hA2
            obtain ⟨_, _, hEA⟩ := Finset.mem_biUnion.mp hE
            have hCc : (univ \ E).card = n - (k - t + 1) := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
                (Finset.mem_powersetCard.mp hEA).right]
            rw [hCc]; omega
        obtain ⟨ℱ', hle', hi', hge'⟩ := ih ℱ₁ hℱ₁_inter hℱ₁_d
        exact ⟨ℱ', hℱ₁_card.trans hle', hi', hge'⟩
  -- Helper: cardinality of `{A : Finset (Fin n) | s ≤ A.card}` equals `∑ i ∈ Icc s n, n.choose i`.
  have hcard_ge : ∀ (m s : ℕ),
      (univ.filter fun A : Finset (Fin m) => s ≤ A.card).card =
        ∑ i ∈ Finset.Icc s m, m.choose i := fun m s => by
    have hbi : univ.filter (fun A : Finset (Fin m) => s ≤ A.card) =
        (Finset.Icc s m).biUnion fun i => univ.powersetCard i := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun h => ⟨A.card, ⟨h, by simpa using Finset.card_le_univ A⟩, rfl⟩,
        fun ⟨_, ⟨h1, _⟩, h2⟩ => h2 ▸ h1⟩
    have hdisj : (Finset.Icc s m : Set ℕ).PairwiseDisjoint
      (fun i => (univ : Finset (Fin m)).powersetCard i) :=
      fun i _ j _ hij => Finset.disjoint_left.mpr fun A h1 h2 =>
        hij ((Finset.mem_powersetCard.mp h1).right.symm.trans (Finset.mem_powersetCard.mp h2).right)
    rw [hbi, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun i _ =>
      by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  refine ⟨?_, ?_, ?_⟩
  · -- Upper bound.
    intro ℱ hi
    obtain ⟨ℱ', hle', hi', hge'⟩ := hpush (n + t - 1) ℱ hi (fun A _ => Nat.sub_le _ _)
    refine hle'.trans ?_
    dsimp only [katonaBound]
    split_ifs with heven
    · -- Even `n + t = 2 * s`.
      have hsub : ℱ' ⊆ univ.filter fun A : Finset (Fin n) => (n + t) / 2 ≤ A.card := fun A hA =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := hge' A hA; omega⟩
      exact (Finset.card_le_card hsub).trans (le_of_eq (hcard_ge n ((n + t) / 2)))
    · -- Odd `n + t = 2 * r + 1`.
      set r := (n + t - 1) / 2
      have hpart :=
        (Finset.card_filter_add_card_filter_not (s := ℱ') (p := fun A => A.card = r)).symm
      -- Layer `ℱ'_r`: complements form a `1`-intersecting `(n - r)`-uniform family!
      let ℱ_r := ℱ'.filter fun A => A.card = r
      let 𝒞_r := ℱ_r.image fun A => univ \ A
      have hinj_c : Function.Injective (fun A : Finset (Fin n) => univ \ A) := fun A B h => by
        ext x; have := Finset.ext_iff.mp h x; simpa [not_iff_not] using this
      have h𝒞_r_unif : 𝒞_r ⊆ univ.powersetCard (n - r) := fun C hC => by
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hC
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          (Finset.mem_filter.mp hA).right]
      have h𝒞_r_inter : IsTIntersecting 1 𝒞_r := fun C₁ h1 C₂ h2 => by
        obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp h2
        have hc1 : A₁.card = r := (Finset.mem_filter.mp hA₁).right
        have hc2 : A₂.card = r := (Finset.mem_filter.mp hA₂).right
        have hcap := hi' A₁ (Finset.mem_filter.mp hA₁).left A₂ (Finset.mem_filter.mp hA₂).left
        have hunion := Finset.card_union_add_card_inter A₁ A₂
        have heq : (univ \ A₁) ∩ (univ \ A₂) = univ \ (A₁ ∪ A₂) := by ext x; simp
        rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      have hℱ_r_le : ℱ_r.card ≤ (n - 1).choose r := by
        have hekr := erdos_ko_rado_card_le (n := n) (k := n - r) (by omega) (by omega)
          h𝒞_r_unif h𝒞_r_inter
        rw [Finset.card_image_of_injective _ hinj_c] at hekr
        have hsym : (n - 1).choose (n - r - 1) = (n - 1).choose r := by
          have h1 : n - 1 - (n - r - 1) = r := by omega
          conv_rhs => rw [← h1]
          exact (Nat.choose_symm (by omega)).symm
        rwa [hsym] at hekr
      -- Upper layers `A.card ≥ r + 1`:
      have hhi_sub : ℱ'.filter (fun A => ¬ A.card = r) ⊆
          univ.filter fun A : Finset (Fin n) => r + 1 ≤ A.card := fun A hA => by
        obtain ⟨hAℱ, hne⟩ := Finset.mem_filter.mp hA
        have := hge' A hAℱ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hhi_le : (ℱ'.filter fun A => ¬ A.card = r).card ≤
        ∑ i ∈ Finset.Icc (r + 1) n, n.choose i :=
        (Finset.card_le_card hhi_sub).trans (le_of_eq (hcard_ge n (r + 1)))
      -- Pascal telescope: `(n - 1).choose r + ∑_{i ∈ Icc (r + 1) n} n.choose i = 2 * ∑_{j ∈ Icc r
      -- (n - 1)} (n - 1).choose j`.
      have hpascal_sum : (n - 1).choose r + ∑ i ∈ Finset.Icc (r + 1) n, n.choose i =
          2 * ∑ j ∈ Finset.Icc r (n - 1), (n - 1).choose j := by
        have hterm : ∀ i ∈ Finset.Icc (r + 1) n,
            n.choose i = (n - 1).choose (i - 1) + (n - 1).choose i := fun i hi => by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
          exact choose_pascal_pred (by omega) (by omega)
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        have hshift : ∑ i ∈ Finset.Icc (r + 1) n, (n - 1).choose (i - 1) =
            ∑ j ∈ Finset.Icc r (n - 1), (n - 1).choose j := by
          refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
          · intro i hi; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro i₁ h₁ i₂ h₂ heq
            have := (Finset.mem_Icc.mp h₁).left; have := (Finset.mem_Icc.mp h₂).left; omega
          · intro j hj; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
            exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        have htail : (n - 1).choose r + ∑ i ∈ Finset.Icc (r + 1) n, (n - 1).choose i =
            ∑ j ∈ Finset.Icc r (n - 1), (n - 1).choose j := by
          have htop : (n - 1).choose n = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have hsplit_top : Finset.Icc (r + 1) n = insert n (Finset.Icc (r + 1) (n - 1)) := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot_n : n ∉ Finset.Icc (r + 1) (n - 1) := by simp; omega
          rw [hsplit_top, Finset.sum_insert hnot_n, htop, zero_add]
          have hsplit_bot : Finset.Icc r (n - 1) = insert r (Finset.Icc (r + 1) (n - 1)) := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot_r : r ∉ Finset.Icc (r + 1) (n - 1) := by simp
          rw [hsplit_bot, Finset.sum_insert hnot_r]
        rw [hshift]; linarith
      dsimp only [ℱ_r] at hℱ_r_le
      omega
  · -- `IsTIntersecting t (katonaExtremalFamily n t)`.
    dsimp only [katonaExtremalFamily]
    split_ifs with heven
    · intro A hA B hB
      have hAc : (n + t) / 2 ≤ A.card := (Finset.mem_filter.mp hA).right
      have hBc : (n + t) / 2 ≤ B.card := (Finset.mem_filter.mp hB).right
      have hu := Finset.card_union_add_card_inter A B
      have hle : (A ∪ B).card ≤ n := by simpa using Finset.card_le_univ (A ∪ B)
      omega
    · intro A hA B hB
      let A' := A.filter fun x : Fin n => 1 ≤ x.val
      let B' := B.filter fun x : Fin n => 1 ≤ x.val
      have hAc : (n + t - 1) / 2 ≤ A'.card := (Finset.mem_filter.mp hA).right
      have hBc : (n + t - 1) / 2 ≤ B'.card := (Finset.mem_filter.mp hB).right
      have hu := Finset.card_union_add_card_inter A' B'
      have hsub : A' ∪ B' ⊆ univ.erase ⟨0, by omega⟩ := fun x hx => by
        have h1 : 1 ≤ x.val := by
          rcases Finset.mem_union.mp hx with h | h
          · exact (Finset.mem_filter.mp h).right
          · exact (Finset.mem_filter.mp h).right
        exact Finset.mem_erase.mpr
          ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ x⟩
      have hle : (A' ∪ B').card ≤ n - 1 := by
        have := Finset.card_le_card hsub
        rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at
          this
      have hcap_le : (A' ∩ B').card ≤ (A ∩ B).card :=
        Finset.card_le_card (Finset.inter_subset_inter (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      omega
  · -- `(katonaExtremalFamily n t).card = katonaBound n t`.
    dsimp only [katonaExtremalFamily, katonaBound]
    split_ifs with heven
    · exact hcard_ge n ((n + t) / 2)
    · -- Biject `katonaExtremalFamily` with `Bool × {T : Finset (Fin (n - 1)) | r ≤ T.card}`.
      set r := (n + t - 1) / 2
      let emb : Fin (n - 1) ↪ Fin n :=
        ⟨fun y => ⟨y.val + 1, by have := y.isLt; omega⟩,
         fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hemb_val : ∀ y : Fin (n - 1), (emb y).val = y.val + 1 := fun _ => rfl
      let tail (A : Finset (Fin n)) : Finset (Fin (n - 1)) := univ.filter fun y => emb y ∈ A
      let S_tail := univ.filter fun T : Finset (Fin (n - 1)) => r ≤ T.card
      have hbij : (univ.filter fun A : Finset (Fin n) =>
          r ≤ (A.filter fun x : Fin n => 1 ≤ x.val).card).card =
          ((univ : Finset Bool) ×ˢ S_tail).card := by
        refine Finset.card_bij (fun A _ =>
            (decide ((⟨0, by omega⟩ : Fin n) ∈ A), tail A)) ?_ ?_ ?_
        · intro A hA
          have hcard_eq : (tail A).card =
              (A.filter fun x : Fin n => 1 ≤ x.val).card := by
            refine Finset.card_bij (fun y _ => emb y) ?_ ?_ ?_
            · intro y hy
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).right, by rw [hemb_val]; omega⟩
            · intro a _ b _ h; exact emb.injective h
            · intro x hx
              obtain ⟨hxA, hx1⟩ := Finset.mem_filter.mp hx
              have hlt : x.val - 1 < n - 1 := by have := x.isLt; omega
              have heq : emb ⟨x.val - 1, hlt⟩ = x := Fin.ext (by rw [hemb_val]; dsimp; omega)
              exact ⟨⟨x.val - 1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [heq]⟩, heq⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hcard_eq ▸ (Finset.mem_filter.mp hA).right⟩⟩
        · intro A₁ _ A₂ _ heq
          have hb : decide ((⟨0, by omega⟩ : Fin n) ∈ A₁) = decide ((⟨0, by omega⟩ : Fin n) ∈ A₂) :=
            congrArg Prod.fst heq
          have hp : tail A₁ = tail A₂ := congrArg Prod.snd heq
          ext x
          by_cases hx0 : x.val = 0
          · have hx_eq : x = ⟨0, by omega⟩ := Fin.ext hx0; rw [hx_eq]
            simpa using hb
          · have hlt : x.val - 1 < n - 1 := by have := x.isLt; omega
            have h := Finset.ext_iff.mp hp ⟨x.val - 1, hlt⟩
            have heqx : emb ⟨x.val - 1, hlt⟩ = x := Fin.ext (by rw [hemb_val]; dsimp; omega)
            simpa [tail, heqx] using h
        · intro ⟨b, T⟩ hbt
          have hT : r ≤ T.card := (Finset.mem_filter.mp (Finset.mem_product.mp hbt).right).right
          let A := if b then insert (⟨0, by omega⟩ : Fin n) (T.map emb) else T.map emb
          have hpre : tail A = T := by
            ext y; dsimp only [tail, A]
            cases b
            · simp
            · simp only [↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_map, Fin.ext_iff, hemb_val]
              constructor
              · rintro (h0 | ⟨u, hu, huEq⟩)
                · omega
                · have huy : u = y := Fin.ext (by omega)
                  exact huy ▸ hu
              · intro hy; exact Or.inr ⟨y, hy, rfl⟩
          have hfilt_card : (A.filter fun x : Fin n => 1 ≤ x.val).card = T.card := by
            have heq : A.filter (fun x : Fin n => 1 ≤ x.val) = T.map emb := by
              ext x; dsimp only [A]
              cases b
              · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_filter, Finset.mem_map,
                  and_iff_left_iff_imp]
                rintro ⟨y, _, rfl⟩; rw [hemb_val]; omega
              · simp only [↓reduceIte, Finset.mem_filter, Finset.mem_insert, Finset.mem_map]
                constructor
                · rintro ⟨rfl | h, h1⟩
                  · simp at h1
                  · exact h
                · rintro ⟨y, hy, rfl⟩
                  exact ⟨Or.inr ⟨y, hy, rfl⟩, by rw [hemb_val]; omega⟩
            rw [heq, Finset.card_map]
          have h0_mem : decide ((⟨0, by omega⟩ : Fin n) ∈ A) = b := by
            dsimp only [A]; cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
              intro h; obtain ⟨y, _, hyEq⟩ := Finset.mem_map.mp h
              have hv := congrArg Fin.val hyEq; rw [hemb_val] at hv; dsimp at hv; omega
            · simp
          exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfilt_card ▸ hT⟩,
            Prod.ext h0_mem hpre⟩
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, hcard_ge (n - 1) r]

/-! ### 3. Alon–Füredi weighted & `t`-threshold skew Bollobás + strict separations -/

section SkewBollobasHelpers

/-- Base-`M` positional encoding `f ↦ ∑ r : Fin m, (f r).val * M ^ r.val` is injective whenever
every digit `(f r).val < M`. -/
private lemma base_digits_injective {m K M : ℕ} (hKM : K ≤ M) :
    Function.Injective fun f : Fin m → Fin K => ∑ r : Fin m, (f r).val * M ^ r.val := by
  induction m with
  | zero => intro f g _; ext r; exact r.elim0
  | succ m ih =>
    intro f g heq
    have hMpos : 0 < M := by
      rcases eq_or_ne K 0 with rfl | hK
      · exact False.elim ((f 0).elim0)
      · omega
    have hsplit : ∀ h : Fin (m + 1) → Fin K,
        ∑ r : Fin (m + 1), (h r).val * M ^ r.val =
          (h 0).val + M * ∑ r : Fin m, (h r.succ).val * M ^ r.val := fun h => by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fin.val_succ, pow_succ']; ring
    dsimp only at heq
    rw [hsplit f, hsplit g] at heq
    have hf0 : (f 0).val < M := lt_of_lt_of_le (f 0).isLt hKM
    have hg0 : (g 0).val < M := lt_of_lt_of_le (g 0).isLt hKM
    have hmod := congrArg (· % M) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hf0, Nat.mod_eq_of_lt hg0] at hmod
    have hdiv := congrArg (· / M) heq
    rw [Nat.add_mul_div_left _ _ hMpos, Nat.add_mul_div_left _ _ hMpos,
      Nat.div_eq_of_lt hf0, Nat.div_eq_of_lt hg0, zero_add, zero_add] at hdiv
    have htail := ih hdiv
    ext r
    refine Fin.cases ?_ (fun i => ?_) r
    · exact hmod
    · exact congrArg (fun h => (h i).val) htail

/-- Given a `K × m` rational matrix `B` whose `m` columns are linearly independent, there exists a
row selection `f₀ : Fin m → Fin K` such that the `m × m` submatrix `B.submatrix f₀ id` has
nonzero determinant. -/
private lemma exists_row_submatrix_det_ne_zero {K m : ℕ} (B : Matrix (Fin K) (Fin m) ℚ)
    (hcol : LinearIndependent ℚ fun j : Fin m => fun i : Fin K => B i j) :
    ∃ f₀ : Fin m → Fin K, (B.submatrix f₀ id).det ≠ 0 := by
  -- The linear map `x ↦ B.transpose *ᵥ x` from `Fin K → ℚ` to `Fin m → ℚ` is surjective, because
  -- its dual `y ↦ B *ᵥ y` is injective (`hcol`)!
  have hsurj : Function.Surjective (Matrix.mulVecLin B.transpose) := by
    have hinj : Function.Injective (Matrix.mulVecLin B) := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have hlin : ∑ j : Fin m, y j • (fun i : Fin K => B i j) = 0 := by
        ext i
        have hi := congrFun hy i
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hi
      ext j
      exact Fintype.linearIndependent_iff.mp hcol y hlin j
    -- `finrank (range Bᵀ) = finrank (Fin m → ℚ) = m` since `ker Bᵀ` is orthogonal to `range B`
    -- (or directly `rowRank = colRank`: `range Bᵀ = ⊤` because if `v ∈ (range Bᵀ)ᗮ`, `B *ᵥ v = 0`).
    have hrange_top : LinearMap.range (Matrix.mulVecLin B.transpose) = ⊤ := by
      -- For any `y : Fin m → ℚ` orthogonal to `range Bᵀ`, `B *ᵥ y = 0` so `y = 0`.
      -- Hence `finrank (range Bᵀ) = m` (if `< m`, pick a nonzero functional vanishing on `range
      -- Bᵀ`!).
      by_contra hne
      have hlt : Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin B.transpose)) <
          Module.finrank ℚ (Fin m → ℚ) := by
        have h1 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
        rwa [finrank_top] at h1
      -- Pick a linear functional `φ : (Fin m → ℚ) →ₗ[ℚ] ℚ` vanishing on `range Bᵀ` with `φ ≠ 0`.
      have hquot_pos : 0 < Module.finrank ℚ
          ((Fin m → ℚ) ⧸ LinearMap.range (Matrix.mulVecLin B.transpose)) := by
        have h := Submodule.finrank_quotient_add_finrank
          (LinearMap.range (Matrix.mulVecLin B.transpose))
        omega
      obtain ⟨q, hq⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hquot_pos
      let bQ := Module.Basis.ofVectorSpace ℚ
        ((Fin m → ℚ) ⧸ LinearMap.range (Matrix.mulVecLin B.transpose))
      have hex_i : ∃ i, bQ.repr q i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hq
        rw [← bQ.repr.map_eq_zero_iff]
        ext i; exact hall i
      obtain ⟨i₀, hi₀⟩ := hex_i
      let φ : (Fin m → ℚ) →ₗ[ℚ] ℚ :=
        (bQ.coord i₀).comp (LinearMap.range (Matrix.mulVecLin B.transpose)).mkQ
      let y : Fin m → ℚ := fun j => φ (Pi.single j 1)
      have hy_ne : y ≠ 0 := by
        intro hy0
        have hφ0 : φ = 0 := by
          apply LinearMap.ext; intro v
          have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : ℚ) := by
            ext k; simp [Finset.sum_apply, Pi.single_apply]
          rw [hv, map_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [map_smul, show φ (Pi.single j 1) = y j from rfl, hy0]; simp
        have hq0 : bQ.coord i₀ q = 0 := by
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          change φ v = 0; rw [hφ0]; rfl
        exact hi₀ hq0
      have hBy0 : Matrix.mulVecLin B y = 0 := by
        ext i
        have hrow : φ (Matrix.mulVecLin B.transpose (Pi.single i 1)) = 0 := by
          dsimp only [φ, LinearMap.comp_apply]
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr
            (LinearMap.mem_range_self _ _), map_zero]
        have heval : φ (Matrix.mulVecLin B.transpose (Pi.single i 1)) = (Matrix.mulVecLin B y) i :=
          by
          have hvec : Matrix.mulVecLin B.transpose (Pi.single i 1) =
              ∑ j : Fin m, B i j • Pi.single j (1 : ℚ) := by
            ext j
            simp [Pi.single_apply, Finset.sum_apply]
          rw [hvec, map_sum]
          simp only [map_smul, smul_eq_mul, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, y]
        rw [← heval]; exact hrow
      exact hy_ne (hinj (hBy0.trans (map_zero _).symm))
    exact LinearMap.range_eq_top.mp hrange_top
  -- Therefore the rows `{B i | i : Fin K}` span `Fin m → ℚ`; extract a basis `f₀ : Fin m → Fin K`.
  have hspan : Submodule.span ℚ (Set.range fun i : Fin K => fun j : Fin m => B i j) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨x, rfl⟩ := hsurj v
    have hx : Matrix.mulVecLin B.transpose x =
        ∑ i : Fin K, x i • (fun j : Fin m => B i j) := by
      ext j
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨s, hs_sub, hs_sp, hs_li⟩ := exists_linearIndependent ℚ
    (Set.range fun i : Fin K => fun j : Fin m => B i j)
  rw [hspan] at hs_sp
  have hfin_s : s.Finite := (Set.finite_range _).subset hs_sub
  let _ : Fintype s := hfin_s.fintype
  let b := Module.Basis.mk hs_li (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_sp])
  have hcard_s : Fintype.card s = m := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi] at h1
    simpa [Fintype.card_fin] using h1.symm
  let e : Fin m ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  have hpick : ∀ r : Fin m, ∃ c : Fin K, (fun j : Fin m => B c j) = (e r).val := fun r =>
    hs_sub (e r).property
  choose f₀ hf₀ using hpick
  refine ⟨f₀, ?_⟩
  have hli_rows : LinearIndependent ℚ fun r : Fin m => (B.submatrix f₀ id) r := by
    have heq : (fun r : Fin m => (B.submatrix f₀ id) r) = (fun r : Fin m => (e r).val) :=
      funext fun r => hf₀ r
    rw [heq]
    exact hs_li.comp e e.injective
  intro hdet0
  obtain ⟨w, hw_ne, hw0⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := (B.submatrix f₀ id).transpose)).mpr
    (by rw [Matrix.det_transpose]; exact hdet0)
  have hlin : ∑ r : Fin m, w r • (B.submatrix f₀ id) r = 0 := by
    ext j
    have hj := congrFun hw0 j
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, mul_comm] using hj
  apply hw_ne
  ext r
  exact Fintype.linearIndependent_iff.mp hli_rows w hlin r

/-- **Kronecker Generic Rational Projection:** given a finite family of full-column-rank
`K × m` rational matrices `B p`, there exists an `m × K` rational matrix `π` such that
`(π * B p).det ≠ 0` for every `p`. -/
private lemma exists_rat_proj_det_ne_zero {J : Type*} [Finite J] {K m : ℕ}
    (B : J → Matrix (Fin K) (Fin m) ℚ)
    (hcol : ∀ p : J, LinearIndependent ℚ fun j : Fin m => fun i : Fin K => B p i j) :
    ∃ π : Matrix (Fin m) (Fin K) ℚ, ∀ p : J, (π * B p).det ≠ 0 := by
  let _ : Fintype J := Fintype.ofFinite J
  set M₀ : ℕ := max 2 K
  let MX : Matrix (Fin m) (Fin K) (Polynomial ℚ) :=
    Matrix.of fun r c => Polynomial.X ^ (c.val * M₀ ^ r.val)
  let polyDet (p : J) : Polynomial ℚ :=
    (MX * (B p).map Polynomial.C).det
  have hpoly_ne : ∀ p : J, polyDet p ≠ 0 := by
    intro p
    obtain ⟨f₀, hf₀⟩ := exists_row_submatrix_det_ne_zero (B p) (hcol p)
    -- Expand `det (MX * (B p).map C)` by row-multilinearity (`Matrix.detRowAlternating`).
    have hexpand : polyDet p = ∑ f : Fin m → Fin K,
        Polynomial.C ((B p).submatrix f id).det *
          Polynomial.X ^ (∑ r : Fin m, (f r).val * M₀ ^ r.val) := by
      let rowVec (r : Fin m) (c : Fin K) : Fin m → Polynomial ℚ :=
        ((Polynomial.X (R := ℚ)) ^ (c.val * M₀ ^ r.val)) • fun j => Polynomial.C (B p c j)
      have hrows : (MX * (B p).map Polynomial.C) =
          fun r => ∑ c : Fin K, rowVec r c := by
        ext r j
        simp only [Matrix.mul_apply, MX, Matrix.of_apply, Matrix.map_apply, Finset.sum_apply,
          rowVec, Pi.smul_apply, smul_eq_mul]
      dsimp only [polyDet]
      change Matrix.detRowAlternating (MX * (B p).map Polynomial.C) = _
      rw [hrows]
      change Matrix.detRowAlternating.toMultilinearMap (fun r => ∑ c : Fin K, rowVec r c) = _
      rw [MultilinearMap.map_sum_finset]
      refine Finset.sum_congr rfl fun f _ => ?_
      change Matrix.detRowAlternating
        (fun r => ((Polynomial.X (R := ℚ)) ^ ((f r).val * M₀ ^ r.val)) •
          fun j => Polynomial.C (B p (f r) j)) = _
      rw [AlternatingMap.map_smul_univ]
      change (∏ r : Fin m, (Polynomial.X (R := ℚ)) ^ ((f r).val * M₀ ^ r.val)) *
          (Polynomial.C.mapMatrix ((B p).submatrix f id)).det = _
      rw [← RingHom.map_det Polynomial.C, ← Finset.prod_pow_eq_pow_sum, mul_comm]
    -- Read off the coefficient at `E₀ := ∑ r, (f₀ r).val * M₀ ^ r.val`.
    let E₀ : ℕ := ∑ r : Fin m, (f₀ r).val * M₀ ^ r.val
    have hcoeff : (polyDet p).coeff E₀ = ((B p).submatrix f₀ id).det := by
      change Polynomial.lcoeff ℚ E₀ (polyDet p) = _
      rw [hexpand, map_sum]
      rw [Finset.sum_eq_single f₀]
      · simp [E₀, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro f _ hne
        have hExpNe : ∑ r : Fin m, (f r).val * M₀ ^ r.val ≠ E₀ := fun h =>
          hne (base_digits_injective (le_max_right 2 K) h)
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hExpNe.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact hf₀ hcoeff.symm
  let P_all : Polynomial ℚ := ∏ p : J, polyDet p
  have hPall_ne : P_all ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => hpoly_ne p
  obtain ⟨q₀, hq₀⟩ := Infinite.exists_notMem_finset P_all.roots.toFinset
  have hPall_eval : P_all.eval q₀ ≠ 0 := by
    intro h0
    apply hq₀
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPall_ne]
    exact h0
  let π : Matrix (Fin m) (Fin K) ℚ := MX.map (Polynomial.eval q₀)
  refine ⟨π, fun p => ?_⟩
  have heval_det : (π * B p).det = (polyDet p).eval q₀ := by
    let ev : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom q₀
    have hmat : π * B p = ev.mapMatrix (MX * (B p).map Polynomial.C) := by
      ext r j
      simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, π]
      change _ = ev (∑ c : Fin K, MX r c * Polynomial.C (B p c j))
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul]
      simp [ev, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    rw [hmat, ← RingHom.map_det ev]
    rfl
  rw [heval_det]
  intro h0
  apply hPall_eval
  dsimp only [P_all]
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ p) h0

/-- Coordinate-support subspace `{w : Fin N → ℚ | ∀ x ∉ S, w x = 0}`. -/
private def coordSubspace {N : ℕ} (S : Finset (Fin N)) : Submodule ℚ (Fin N → ℚ) where
  carrier := {w : Fin N → ℚ | ∀ x ∉ S, w x = 0}
  zero_mem' _ _ := rfl
  add_mem' {u v} hu hv x hx := by simp [hu x hx, hv x hx]
  smul_mem' c u hu x hx := by simp [hu x hx]

private lemma finrank_coordSubspace {N : ℕ} (S : Finset (Fin N)) :
    Module.finrank ℚ (coordSubspace S) = S.card := by
  let eW : coordSubspace S ≃ₗ[ℚ] (S → ℚ) :=
    { toFun := fun w x => w.val x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun u => ⟨fun x => if hx : x ∈ S then u ⟨x, hx⟩ else 0, fun x hx => by simp [hx]⟩
      left_inv := fun w => Subtype.ext (funext fun x => by
        by_cases hx : x ∈ S
        · simp [hx]
        · simp [hx, w.property x hx])
      right_inv := fun u => funext fun x => by simp [x.property] }
  rw [eW.finrank_eq, Module.finrank_pi, Fintype.card_coe]

private lemma coordSubspace_inf {N : ℕ} (S₁ S₂ : Finset (Fin N)) :
    coordSubspace S₁ ⊓ coordSubspace S₂ = coordSubspace (S₁ ∩ S₂) := by
  ext w
  simp only [Submodule.mem_inf, coordSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Finset.mem_inter, not_and_or]
  exact ⟨fun ⟨h1, h2⟩ x hx => hx.elim (h1 x) (h2 x),
    fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩⟩

/-- Vandermonde moment map `(Fin N → ℚ) →ₗ[ℚ] (Fin t → ℚ)`. -/
private def vandermondeMomentMap (N t : ℕ) : (Fin N → ℚ) →ₗ[ℚ] (Fin t → ℚ) where
  toFun w r := ∑ x : Fin N, ((x.val : ℚ) ^ r.val) * w x
  map_add' u v := by ext r; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring

/-- Key Vandermonde-kernel dimension formula: `finrank (coordSubspace S ⊓ ker Φ) = S.card - t`. -/
private lemma vandermonde_ker_finrank (N t : ℕ) (S : Finset (Fin N)) :
    Module.finrank ℚ ↥(coordSubspace S ⊓ LinearMap.ker (vandermondeMomentMap N t)) = S.card - t :=
      by
  let Φ := vandermondeMomentMap N t
  let H := LinearMap.ker Φ
  let ψ : coordSubspace S →ₗ[ℚ] (Fin t → ℚ) := Φ.comp (coordSubspace S).subtype
  have hker : LinearMap.ker ψ = (coordSubspace S ⊓ H).comap (coordSubspace S).subtype := by
    ext ⟨w, hw⟩; simp [ψ, H]
  have hker_fr : Module.finrank ℚ (LinearMap.ker ψ) = Module.finrank ℚ ↥(coordSubspace S ⊓ H) := by
    rw [hker]
    have hmap : ((coordSubspace S ⊓ H).comap (coordSubspace S).subtype).map
        (coordSubspace S).subtype = coordSubspace S ⊓ H :=
      Submodule.map_comap_eq_self (by simp)
    have heq := (Submodule.equivMapOfInjective (coordSubspace S).subtype Subtype.val_injective
      ((coordSubspace S ⊓ H).comap (coordSubspace S).subtype)).finrank_eq
    rwa [hmap] at heq
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [finrank_coordSubspace S, hker_fr] at hrn
  by_cases hSt : S.card ≤ t
  · have hker0 : coordSubspace S ⊓ H = ⊥ := by
      rw [eq_bot_iff]
      intro w ⟨hwS, hwH⟩
      simp only [Submodule.mem_bot]
      let eS : Fin S.card ≃ S := S.equivFin.symm
      let v : Fin S.card → ℚ := fun j => ((eS j).val.val : ℚ)
      have hv_inj : Function.Injective v := fun j₁ j₂ h =>
        eS.injective (Subtype.ext (Fin.ext (Nat.cast_injective h)))
      let u : Fin S.card → ℚ := fun j => w (eS j).val
      have hVmul : (Matrix.vandermonde v).transpose *ᵥ u = 0 := by
        ext r
        have hr_lt : r.val < t := lt_of_lt_of_le r.isLt hSt
        have hΦ0 : ∑ x : Fin N, ((x.val : ℚ) ^ r.val) * w x = 0 := by
          simpa [Φ, vandermondeMomentMap] using congrFun hwH ⟨r.val, hr_lt⟩
        have hsum_eq : ∑ x : Fin N, ((x.val : ℚ) ^ r.val) * w x =
            ∑ j : Fin S.card, (v j ^ r.val) * u j := by
          rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by simp [hwS x hx])]
          rw [← Finset.sum_coe_sort S (fun x => ((x.val : ℚ) ^ r.val) * w x)]
          exact (Equiv.sum_comp eS (fun x : S => ((x.val.val : ℚ) ^ r.val) * w x.val)).symm
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
          hsum_eq] using hΦ0
      have hdet_ne : (Matrix.vandermonde v).transpose.det ≠ 0 := by
        rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]; exact hv_inj
      have hu0 : u = 0 := by
        by_contra hne
        exact hdet_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hne, hVmul⟩)
      ext x
      by_cases hxS : x ∈ S
      · have h0 := congrFun hu0 (eS.symm ⟨x, hxS⟩)
        simpa [u] using h0
      · exact hwS x hxS
    rw [hker0, finrank_bot]; omega
  · obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (show t ≤ S.card by omega)
    have hsurj : LinearMap.range ψ = ⊤ := by
      rw [eq_top_iff]
      intro y _
      let eT : Fin t ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTc])).symm
      let v : Fin t → ℚ := fun j => ((eT j).val.val : ℚ)
      have hv_inj : Function.Injective v := fun j₁ j₂ h =>
        eT.injective (Subtype.ext (Fin.ext (Nat.cast_injective h)))
      let M : Matrix (Fin t) (Fin t) ℚ := (Matrix.vandermonde v).transpose
      have hdet_ne : M.det ≠ 0 := by
        dsimp only [M]; rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]; exact hv_inj
      have hM_inj : Function.Injective (Matrix.mulVecLin M) := by
        rw [injective_iff_map_eq_zero]
        intro u hu
        by_contra hne
        exact hdet_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hne, hu⟩)
      obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hM_inj) y
      let w : Fin N → ℚ := fun x => if hx : x ∈ T then u (eT.symm ⟨x, hx⟩) else 0
      have hwS : w ∈ coordSubspace S := fun x hx => by
        have hxT : x ∉ T := fun h => hx (hTS h)
        simp [w, hxT]
      refine ⟨⟨w, hwS⟩, ?_⟩
      ext r
      have hsum_eq : ∑ x : Fin N, ((x.val : ℚ) ^ r.val) * w x = (M *ᵥ u) r := by
        rw [← Finset.sum_subset (Finset.subset_univ T) (fun x _ hx => by simp [w, hx])]
        rw [← Finset.sum_coe_sort T (fun x => ((x.val : ℚ) ^ r.val) * w x), ← Equiv.sum_comp eT]
        simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
          v, w, (eT _).property, ↓reduceDIte]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : (⟨(eT j).val, (eT j).property⟩ : T) = eT j := rfl
        rw [hsub, Equiv.symm_apply_apply]
      simpa [ψ, Φ, vandermondeMomentMap, hsum_eq] using congrFun hu r
    rw [hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin] at hrn
    dsimp only [H, Φ] at hrn; omega

end SkewBollobasHelpers

/-- **Unified Weighted `t`-Threshold Skew Bollobás Theorem (`0 Real`, after Frankl 1982, Füredi
1984, and Alon 1985):** combines Füredi's (1984) `t`-threshold subspace-projection bound with
replication weighting in the Lovász (1977) / Frankl (1982) / Alon (1985) exterior-algebra
framework. If `(A i).card ≤ a`, `(B i).card ≤ b`, `(A i ∩ B i).card ≤ t` (`t ≤ a`, `t ≤ b`), and
`i < j → t < (A i ∩ B j).card`, then
`∑ i, ((a - max (A i).card t) + (b - max (B i).card t)).choose (a - max (A i).card t)` is at most
`(a + b - 2 * t).choose (a - t)`. -/
theorem sum_choose_le_of_skew_card_inter_gt {ι : Type u} {α : Type v} [Fintype ι] [LinearOrder ι]
    [DecidableEq α] {A B : ι → Finset α} {a b t : ℕ} (hta : t ≤ a) (htb : t ≤ b)
    (hA : ∀ i : ι, (A i).card ≤ a) (hB : ∀ i : ι, (B i).card ≤ b)
    (hdiag : ∀ i : ι, (A i ∩ B i).card ≤ t)
    (hskew : ∀ {i j : ι}, i < j → t < (A i ∩ B j).card) :
    ∑ i : ι, ((a - max (A i).card t) + (b - max (B i).card t)).choose (a - max (A i).card t) ≤
      (a + b - 2 * t).choose (a - t) := by
  classical
  -- Step 1: Enumerate ground set `S_univ = ⋃ i, A i ∪ B i ≃ Fin N`.
  let S_univ : Finset α := univ.biUnion fun i => A i ∪ B i
  set N : ℕ := S_univ.card
  let eU : {x : α // x ∈ S_univ} ≃ Fin N := Fintype.equivFinOfCardEq (Fintype.card_coe S_univ)
  let pack (S : Finset α) : Finset (Fin N) := univ.filter fun x => (eU.symm x).val ∈ S
  have hpack_card : ∀ S : Finset α, S ⊆ S_univ → (pack S).card = S.card := fun S hS => by
    refine Finset.card_bij (fun x _ => (eU.symm x).val) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).right
    · intro x₁ _ x₂ _ h; exact eU.symm.injective (Subtype.ext h)
    · intro y hy
      exact ⟨eU ⟨y, hS hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩, by simp⟩
  have hpack_inter : ∀ S₁ S₂ : Finset α, pack (S₁ ∩ S₂) = pack S₁ ∩ pack S₂ := fun S₁ S₂ => by
    ext x; simp [pack]
  have hA_sub : ∀ i, A i ⊆ S_univ := fun i x hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hx⟩
  have hB_sub : ∀ i, B i ⊆ S_univ := fun i x hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hx⟩
  let A' : ι → Finset (Fin N) := fun i => pack (A i)
  let B' : ι → Finset (Fin N) := fun i => pack (B i)
  -- Step 2: Vandermonde-kernel subspace `H := ker (vandermondeMomentMap N t)`.
  let H : Submodule ℚ (Fin N → ℚ) := LinearMap.ker (vandermondeMomentMap N t)
  -- Step 3: Set `a' := a - t`, `b' := b - t`, `m := a' + b'`, `K := N + m`, and build Alon
  -- replication!
  set a' : ℕ := a - t
  set b' : ℕ := b - t
  set m : ℕ := a' + b'
  set K : ℕ := N + m
  let U : ι → Submodule ℚ (Fin N → ℚ) := fun i => coordSubspace (A' i) ⊓ H
  let V : ι → Submodule ℚ (Fin N → ℚ) := fun i => coordSubspace (B' i) ⊓ H
  have hU_fr : ∀ i, Module.finrank ℚ (U i) = (A i).card - t := fun i => by
    rw [vandermonde_ker_finrank, hpack_card _ (hA_sub i)]
  have hV_fr : ∀ i, Module.finrank ℚ (V i) = (B i).card - t := fun i => by
    rw [vandermonde_ker_finrank, hpack_card _ (hB_sub i)]
  have hUV_diag : ∀ i, U i ⊓ V i = ⊥ := fun i => by
    have heq : U i ⊓ V i = coordSubspace (A' i ∩ B' i) ⊓ H := by
      dsimp only [U, V]; rw [← coordSubspace_inf]; ac_rfl
    have hfr0 : Module.finrank ℚ ↥(U i ⊓ V i) = 0 := by
      rw [heq, vandermonde_ker_finrank, ← hpack_inter,
        hpack_card _ (Finset.inter_subset_left.trans (hA_sub i))]
      have := hdiag i; omega
    exact Submodule.finrank_eq_zero.mp hfr0
  have hUV_skew : ∀ {i j : ι}, i < j → U i ⊓ V j ≠ ⊥ := fun {i j} hij => by
    have heq : U i ⊓ V j = coordSubspace (A' i ∩ B' j) ⊓ H := by
      dsimp only [U, V]; rw [← coordSubspace_inf]; ac_rfl
    have hfr_pos : 0 < Module.finrank ℚ ↥(U i ⊓ V j) := by
      rw [heq, vandermonde_ker_finrank, ← hpack_inter,
        hpack_card _ (Finset.inter_subset_left.trans (hA_sub i))]
      have := hskew hij; omega
    intro hbot; rw [hbot, finrank_bot] at hfr_pos; omega
  let da (i : ι) : ℕ := a - max (A i).card t
  let db (i : ι) : ℕ := b - max (B i).card t
  have hda_eq : ∀ i, da i + Module.finrank ℚ (U i) = a' := fun i => by
    rw [hU_fr i]; have := hA i; dsimp only [da, a']; omega
  have hdb_eq : ∀ i, db i + Module.finrank ℚ (V i) = b' := fun i => by
    rw [hV_fr i]; have := hB i; dsimp only [db, b']; omega
  let D (i : ι) : ℕ := da i + db i
  have hD_le : ∀ i, D i ≤ m := fun i => by
    have := hda_eq i; have := hdb_eq i; dsimp only [D, m]; omega
  let Fiber (i : ι) : Type := {P : Finset (Fin (D i)) // P.card = da i}
  let J : Type u := Σ i : ι, ULift.{u} (Fiber i)
  have hcard_J : Fintype.card J = ∑ i : ι, (D i).choose (da i) := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.card_ulift]
    have heq : Fintype.card (Fiber i) = ((univ : Finset (Fin (D i))).powersetCard (da i)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨P, hP⟩ => ⟨P, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hP⟩⟩
          invFun := fun ⟨P, hP⟩ => ⟨P, (Finset.mem_powersetCard.mp hP).right⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Equip `J` with a linear order extending `<` on `ι`.
  let eF (i : ι) : Fiber i ≃ Fin (Fintype.card (Fiber i)) := Fintype.equivFin (Fiber i)
  let keyJ (p : J) : ι ×ₗ ℕ := toLex (p.fst, (eF p.fst p.snd.down).val)
  have hkeyJ_inj : Function.Injective keyJ := fun p₁ p₂ h => by
    have h1 : p₁.fst = p₂.fst := congrArg (fun x => (ofLex x).fst) h
    rcases p₁ with ⟨i₁, ⟨P₁⟩⟩; rcases p₂ with ⟨i₂, ⟨P₂⟩⟩
    dsimp only at h1; subst h1
    have h2 : (eF i₁ P₁).val = (eF i₁ P₂).val := congrArg (fun x => (ofLex x).snd) h
    have hP : P₁ = P₂ := (eF i₁).injective (Fin.ext h2)
    subst hP; rfl
  let _ : LinearOrder J := LinearOrder.lift' keyJ hkeyJ_inj
  -- Embed `(Fin N → ℚ)` and `(Fin m → ℚ)` into `E_tot := Fin K → ℚ` (`K = N + m`).
  let embL : (Fin N → ℚ) →ₗ[ℚ] (Fin K → ℚ) :=
    { toFun := fun u x => if hx : x.val < N then u ⟨x.val, hx⟩ else 0
      map_add' := fun u v => by ext x; by_cases hx : x.val < N <;> simp [hx]
      map_smul' := fun c u => by ext x; by_cases hx : x.val < N <;> simp [hx] }
  let embR : (Fin m → ℚ) →ₗ[ℚ] (Fin K → ℚ) :=
    { toFun := fun u x => if hx : N ≤ x.val then u ⟨x.val - N, by have := x.isLt; omega⟩ else 0
      map_add' := fun u v => by ext x; by_cases hx : N ≤ x.val <;> simp [hx]
      map_smul' := fun c u => by ext x; by_cases hx : N ≤ x.val <;> simp [hx] }
  have hembL_inj : Function.Injective embL := fun u v h => by
    ext j
    have h' := congrFun h ⟨j.val, by have := j.isLt; omega⟩
    simpa [embL, j.isLt] using h'
  have hembR_inj : Function.Injective embR := fun u v h => by
    ext j
    have h' := congrFun h ⟨N + j.val, by have := j.isLt; omega⟩
    have hge : N ≤ N + j.val := Nat.le_add_right N j.val
    have hsub : (⟨N + j.val - N, by have := j.isLt; omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
    simpa [embR, hge, hsub] using h'
  have hLR_disj : LinearMap.range embL ⊓ LinearMap.range embR = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
    simp only [Submodule.mem_bot]
    ext x
    by_cases hx : x.val < N
    · have h0 := congrFun hv x
      have hnge : ¬ N ≤ x.val := by omega
      simp only [embL, embR, LinearMap.coe_mk, AddHom.coe_mk, hx, hnge, ↓reduceDIte,
        Pi.zero_apply] at h0 ⊢
      exact h0.symm
    · simp [embL, hx]
  let coordSub (S : Finset (Fin m)) : Submodule ℚ (Fin m → ℚ) :=
    { carrier := {w : Fin m → ℚ | ∀ x ∉ S, w x = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {u v} hu hv x hx => by simp [hu x hx, hv x hx]
      smul_mem' := fun c u hu x hx => by simp [hu x hx] }
  have hcoordSub_fr : ∀ S : Finset (Fin m), Module.finrank ℚ (coordSub S) = S.card := fun S => by
    let eC : coordSub S ≃ₗ[ℚ] (S → ℚ) :=
      { toFun := fun w x => w.val x.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun u => ⟨fun x => if hx : x ∈ S then u ⟨x, hx⟩ else 0, fun x hx => by simp [hx]⟩
        left_inv := fun w => Subtype.ext (funext fun x => by
          by_cases hx : x ∈ S <;> simp [hx, fun h => w.property x h])
        right_inv := fun u => funext fun x => by simp [x.property] }
    rw [eC.finrank_eq, Module.finrank_pi, Fintype.card_coe]
  let castD (i : ι) : Fin (D i) ↪ Fin m := Fin.castLEEmb (hD_le i)
  let Utilde (p : J) : Submodule ℚ (Fin K → ℚ) :=
    (U p.fst).map embL ⊔ (coordSub (p.snd.down.val.map (castD p.fst))).map embR
  let Vtilde (p : J) : Submodule ℚ (Fin K → ℚ) :=
    (V p.fst).map embL ⊔ (coordSub ((univ \ p.snd.down.val).map (castD p.fst))).map embR
  have hdisj_LR : ∀ (A₁ : Submodule ℚ (Fin N → ℚ)) (A₂ : Submodule ℚ (Fin m → ℚ)),
      A₁.map embL ⊓ A₂.map embR = ⊥ := fun A₁ A₂ => by
    rw [eq_bot_iff]
    rintro w ⟨⟨u, _, rfl⟩, ⟨v, _, hv⟩⟩
    have hm : embL u ∈ LinearMap.range embL ⊓ LinearMap.range embR :=
      ⟨LinearMap.mem_range_self _ _, hv ▸ LinearMap.mem_range_self _ _⟩
    rwa [hLR_disj] at hm
  have hUt_fr : ∀ p : J, Module.finrank ℚ (Utilde p) = a' := fun p => by
    have h := Submodule.finrank_sup_add_finrank_inf_eq ((U p.fst).map embL)
      ((coordSub (p.snd.down.val.map (castD p.fst))).map embR)
    have hL_fr : Module.finrank ℚ ((U p.fst).map embL) = Module.finrank ℚ (U p.fst) :=
      (Submodule.equivMapOfInjective embL hembL_inj (U p.fst)).finrank_eq.symm
    have hR_fr : Module.finrank ℚ ((coordSub (p.snd.down.val.map (castD p.fst))).map embR) =
        Module.finrank ℚ (coordSub (p.snd.down.val.map (castD p.fst))) :=
      (Submodule.equivMapOfInjective embR hembR_inj _).finrank_eq.symm
    rw [hdisj_LR, finrank_bot, add_zero, hL_fr, hR_fr, hcoordSub_fr, Finset.card_map,
      p.snd.down.property] at h
    have := hda_eq p.fst; dsimp only [Utilde]; omega
  have hVt_fr : ∀ p : J, Module.finrank ℚ (Vtilde p) = b' := fun p => by
    have h := Submodule.finrank_sup_add_finrank_inf_eq ((V p.fst).map embL)
      ((coordSub ((univ \ p.snd.down.val).map (castD p.fst))).map embR)
    have hL_fr : Module.finrank ℚ ((V p.fst).map embL) = Module.finrank ℚ (V p.fst) :=
      (Submodule.equivMapOfInjective embL hembL_inj (V p.fst)).finrank_eq.symm
    have hR_fr : Module.finrank ℚ
      ((coordSub ((univ \ p.snd.down.val).map (castD p.fst))).map embR) =
        Module.finrank ℚ (coordSub ((univ \ p.snd.down.val).map (castD p.fst))) :=
      (Submodule.equivMapOfInjective embR hembR_inj _).finrank_eq.symm
    rw [hdisj_LR, finrank_bot, add_zero, hL_fr, hR_fr, hcoordSub_fr, Finset.card_map,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      p.snd.down.property] at h
    have hdb := hdb_eq p.fst
    have hD_def : D p.fst = da p.fst + db p.fst := rfl
    dsimp only [Vtilde]; omega
  have hUVt_diag : ∀ p : J, Utilde p ⊓ Vtilde p = ⊥ := fun p => by
    rw [eq_bot_iff]
    intro w ⟨hwU, hwV⟩
    simp only [Submodule.mem_bot]
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hwU
    obtain ⟨u₁, hu₁, rfl⟩ := Submodule.mem_map.mp hw₁
    obtain ⟨u₂, hu₂, rfl⟩ := Submodule.mem_map.mp hw₂
    obtain ⟨w₃, hw₃, w₄, hw₄, hEq⟩ := Submodule.mem_sup.mp hwV
    obtain ⟨v₁, hv₁, rfl⟩ := Submodule.mem_map.mp hw₃
    obtain ⟨v₂, hv₂, rfl⟩ := Submodule.mem_map.mp hw₄
    have hL_eq : embL (u₁ - v₁) = embR (v₂ - u₂) := by
      ext x; have h := congrFun hEq x
      simp only [map_sub, Pi.sub_apply, Pi.add_apply] at h ⊢; linarith
    have hL0 : embL (u₁ - v₁) = 0 := by
      have hm : embL (u₁ - v₁) ∈ LinearMap.range embL ⊓ LinearMap.range embR :=
        ⟨LinearMap.mem_range_self _ _, hL_eq ▸ LinearMap.mem_range_self _ _⟩
      rwa [hLR_disj, Submodule.mem_bot] at hm
    have hu1_eq : u₁ = v₁ := sub_eq_zero.mp (hembL_inj (hL0.trans (map_zero _).symm))
    have hu2_eq : u₂ = v₂ := (sub_eq_zero.mp (hembR_inj
      ((hL_eq.symm.trans hL0).trans (map_zero _).symm))).symm
    have hu1_0 : u₁ = 0 := by
      have hm : u₁ ∈ U p.fst ⊓ V p.fst := ⟨hu₁, hu1_eq ▸ hv₁⟩
      rwa [hUV_diag p.fst, Submodule.mem_bot] at hm
    have hu2_0 : u₂ = 0 := by
      ext x
      by_cases hx : x ∈ p.snd.down.val.map (castD p.fst)
      · have hxnot : x ∉ (univ \ p.snd.down.val).map (castD p.fst) := by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
          simp [hy]
        rw [hu2_eq]; exact hv₂ x hxnot
      · exact hu₂ x hx
    rw [hu1_0, hu2_0, map_zero, map_zero, add_zero]
  have hUVt_skew : ∀ {p q : J}, p < q → Utilde p ⊓ Vtilde q ≠ ⊥ := by
    intro p q hpq
    have hlex : keyJ p < keyJ q := hpq
    rw [Prod.Lex.lt_iff] at hlex
    rcases hlex with hlt | ⟨hfst, hsnd⟩
    · have hne := hUV_skew hlt
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      intro hbot
      have hmem : embL u ∈ Utilde p ⊓ Vtilde q :=
        ⟨Submodule.mem_sup_left (Submodule.mem_map_of_mem hu.left),
         Submodule.mem_sup_left (Submodule.mem_map_of_mem hu.right)⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hu0 (hembL_inj (hmem.trans (map_zero _).symm))
    · rcases p with ⟨i₁, ⟨P₁⟩⟩; rcases q with ⟨i₂, ⟨P₂⟩⟩
      change i₁ = i₂ at hfst
      subst hfst
      change (eF i₁ P₁).val < (eF i₁ P₂).val at hsnd
      have hPne : P₁.val ≠ P₂.val := fun h => by
        have : P₁ = P₂ := Subtype.ext h; rw [this] at hsnd; omega
      have hex : ∃ x ∈ P₁.val, x ∉ P₂.val := by
        by_contra hall; push Not at hall
        have hc1 : P₁.val.card = da i₁ := P₁.property
        have hc2 : P₂.val.card = da i₁ := P₂.property
        exact hPne (Finset.eq_of_subset_of_card_le hall (by omega))
      obtain ⟨x, hx1, hx2⟩ := hex
      let e : Fin m → ℚ := Pi.single (castD i₁ x) 1
      have heU : e ∈ coordSub (P₁.val.map (castD i₁)) := fun y hy => by
        have hne : y ≠ castD i₁ x := fun h => hy (h ▸ Finset.mem_map_of_mem _ hx1)
        simp [e, Pi.single_eq_of_ne hne]
      have heV : e ∈ coordSub ((univ \ P₂.val).map (castD i₁)) := fun y hy => by
        have hne : y ≠ castD i₁ x := fun h =>
          hy (h ▸ Finset.mem_map_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx2⟩))
        simp [e, Pi.single_eq_of_ne hne]
      intro hbot
      have hmem : embR e ∈ Utilde ⟨i₁, ⟨P₁⟩⟩ ⊓ Vtilde ⟨i₁, ⟨P₂⟩⟩ :=
        ⟨Submodule.mem_sup_right (Submodule.mem_map_of_mem heU),
         Submodule.mem_sup_right (Submodule.mem_map_of_mem heV)⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have he0 : e = 0 := hembR_inj (hmem.trans (map_zero _).symm)
      have h10 : (1 : ℚ) = 0 := by simpa [e] using congrFun he0 (castD i₁ x)
      exact one_ne_zero h10
  -- Step 4: Pick bases `bU p : Fin a' → Utilde p`, `bV p : Fin b' → Vtilde p`, form `K × m`
  -- matrices
  -- `Bp p`, apply `exists_rat_proj_det_ne_zero`, and finish via `exteriorPower`!
  let bU (p : J) : Module.Basis (Fin a') ℚ (Utilde p) :=
    (Module.Basis.ofVectorSpace ℚ (Utilde p)).reindex
      (Fintype.equivFinOfCardEq (by
        have := Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace ℚ (Utilde p))
        rw [hUt_fr p] at this; exact this.symm))
  let bV (p : J) : Module.Basis (Fin b') ℚ (Vtilde p) :=
    (Module.Basis.ofVectorSpace ℚ (Vtilde p)).reindex
      (Fintype.equivFinOfCardEq (by
        have := Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace ℚ (Vtilde p))
        rw [hVt_fr p] at this; exact this.symm))
  let cols (p : J) : Fin m → (Fin K → ℚ) :=
    Fin.append (fun r => (bU p r).val) (fun s => (bV p s).val)
  have hcols_li : ∀ p : J, LinearIndependent ℚ (cols p) := fun p => by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : ∑ j : Fin m, c j • cols p j =
        (∑ r : Fin a', c (Fin.castAdd b' r) • (bU p r).val) +
        (∑ s : Fin b', c (Fin.natAdd a' s) • (bV p s).val) := by
      dsimp only [cols, m]
      rw [Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_
      · simp [Fin.append_left]
      · simp [Fin.append_right]
    rw [hsplit] at hc
    set xU : Fin K → ℚ := ∑ r : Fin a', c (Fin.castAdd b' r) • (bU p r).val
    set xV : Fin K → ℚ := ∑ s : Fin b', c (Fin.natAdd a' s) • (bV p s).val
    have hxU_mem : xU ∈ Utilde p := Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ (bU p r).property
    have hxV_mem : xV ∈ Vtilde p := Submodule.sum_mem _ fun s _ =>
      Submodule.smul_mem _ _ (bV p s).property
    have hxU_eq : xU = -xV := eq_neg_of_add_eq_zero_left hc
    have hxU_0 : xU = 0 := by
      have hm : xU ∈ Utilde p ⊓ Vtilde p := ⟨hxU_mem, hxU_eq ▸ Submodule.neg_mem _ hxV_mem⟩
      rwa [hUVt_diag p, Submodule.mem_bot] at hm
    have hxV_0 : xV = 0 := by rw [hxU_0] at hc; simpa using hc
    have hcU : ∀ r : Fin a', c (Fin.castAdd b' r) = 0 := fun r => by
      have h0 : (∑ r' : Fin a', c (Fin.castAdd b' r') • bU p r') = 0 := by
        apply Subtype.ext; simpa [xU] using hxU_0
      exact Fintype.linearIndependent_iff.mp (bU p).linearIndependent _ h0 r
    have hcV : ∀ s : Fin b', c (Fin.natAdd a' s) = 0 := fun s => by
      have h0 : (∑ s' : Fin b', c (Fin.natAdd a' s') • bV p s') = 0 := by
        apply Subtype.ext; simpa [xV] using hxV_0
      exact Fintype.linearIndependent_iff.mp (bV p).linearIndependent _ h0 s
    intro j
    exact Fin.addCases hcU hcV j
  let Bp (p : J) : Matrix (Fin K) (Fin m) ℚ := Matrix.of fun i j => cols p j i
  obtain ⟨π, hπ_det⟩ := exists_rat_proj_det_ne_zero Bp hcols_li
  let πLin : (Fin K → ℚ) →ₗ[ℚ] (Fin m → ℚ) := Matrix.mulVecLin π
  let aVec (p : J) : Fin a' → (Fin m → ℚ) := fun r => πLin (bU p r).val
  let bVec (q : J) : Fin b' → (Fin m → ℚ) := fun s => πLin (bV q s).val
  let detForm : ExteriorAlgebra ℚ (Fin m → ℚ) →ₗ[ℚ] ℚ :=
    ExteriorAlgebra.liftAlternating fun k =>
      if hk : k = m then
        (Matrix.detRowAlternating (R := ℚ) (n := Fin m)).domDomCongr (finCongr hk.symm)
      else 0
  let aExt (p : J) : ExteriorAlgebra ℚ (Fin m → ℚ) := ExteriorAlgebra.ιMulti ℚ a' (aVec p)
  let w (q : J) : ⋀[ℚ]^b' (Fin m → ℚ) := exteriorPower.ιMulti ℚ b' (bVec q)
  let φ (p : J) : (⋀[ℚ]^b' (Fin m → ℚ)) →ₗ[ℚ] ℚ :=
    detForm.comp ((LinearMap.mulLeft ℚ (aExt p)).comp (⋀[ℚ]^b' (Fin m → ℚ)).subtype)
  have hφ_eval : ∀ p q : J, φ p (w q) = (Matrix.of (Fin.append (aVec p) (bVec q))).det := by
    intro p q
    have hm_eq : a' + b' = m := rfl
    simp only [φ, detForm, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.mulLeft_apply,
      w, exteriorPower.ιMulti_apply_coe, aExt, ExteriorAlgebra.ιMulti_mul_ιMulti,
      ExteriorAlgebra.liftAlternating_apply_ιMulti, hm_eq, ↓reduceDIte,
      AlternatingMap.domDomCongr_apply]
    have hrow : Fin.append (aVec p) (bVec q) ∘ ⇑(finCongr hm_eq.symm) =
        Fin.append (aVec p) (bVec q) :=
      funext fun x => by simp [finCongr]
    rw [hrow]; rfl
  have hφ_diag : ∀ p : J, φ p (w p) ≠ 0 := fun p => by
    rw [hφ_eval]
    have hmat : Matrix.of (Fin.append (aVec p) (bVec p)) = (π * Bp p).transpose := by
      ext j k
      refine Fin.addCases (fun r => ?_) (fun s => ?_) j
      · simp [aVec, πLin, Matrix.mulVec, dotProduct, Bp, cols,
          Matrix.mul_apply, Matrix.transpose_apply, Fin.append_left]
      · simp [bVec, πLin, Matrix.mulVec, dotProduct, Bp, cols,
          Matrix.mul_apply, Matrix.transpose_apply, Fin.append_right]
    rw [hmat, Matrix.det_transpose]
    exact hπ_det p
  have hφ_upper : ∀ {p q : J}, p < q → φ p (w q) = 0 := by
    intro p q hpq
    rw [hφ_eval]
    obtain ⟨x, hx_mem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hUVt_skew hpq)
    have hπ_inj_U : ∀ u ∈ Utilde p, πLin u = 0 → u = 0 := fun u hu h0 => by
      let cU : Fin a' → ℚ := (bU p).repr ⟨u, hu⟩
      have hu_eq : u = ∑ r : Fin a', cU r • (bU p r).val := by
        calc u = (⟨u, hu⟩ : Utilde p).val := rfl
          _ = (∑ r : Fin a', cU r • bU p r).val :=
                congrArg Subtype.val ((bU p).sum_repr ⟨u, hu⟩).symm
          _ = ∑ r : Fin a', cU r • (bU p r).val := by
                simp only [Submodule.coe_sum, SetLike.val_smul]
      let c : Fin m → ℚ := Fin.append cU (fun _ => 0)
      have hmul0 : (π * Bp p) *ᵥ c = 0 := by
        ext k
        have h1 : (Bp p *ᵥ c) = u := by
          ext i
          rw [hu_eq]
          simp only [Matrix.mulVec, dotProduct, Bp, Matrix.of_apply, c, cols, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, m]
          rw [Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right, mul_zero, Finset.sum_const_zero, add_zero]
          exact Finset.sum_congr rfl fun r _ => mul_comm _ _
        rw [← Matrix.mulVec_mulVec, h1]; exact congrFun h0 k
      have hc0 : c = 0 := by
        by_contra hne
        exact hπ_det p (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne, hmul0⟩)
      rw [hu_eq]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hr0 : cU r = 0 := by simpa [c, Fin.append_left] using congrFun hc0 (Fin.castAdd b' r)
      rw [hr0, zero_smul]
    have hπx_ne : πLin x ≠ 0 := fun h0 => hx0 (hπ_inj_U x hx_mem.left h0)
    -- Express `x` in `bU p` and `bV q` to get a nontrivial linear dependence among the rows of
    -- `Fin.append (aVec p) (bVec q)`.
    let cU : Fin a' → ℚ := (bU p).repr ⟨x, hx_mem.left⟩
    let cV : Fin b' → ℚ := (bV q).repr ⟨x, hx_mem.right⟩
    have hxU : x = ∑ r : Fin a', cU r • (bU p r).val := by
      calc x = (⟨x, hx_mem.left⟩ : Utilde p).val := rfl
        _ = (∑ r : Fin a', cU r • bU p r).val :=
              congrArg Subtype.val ((bU p).sum_repr ⟨x, hx_mem.left⟩).symm
        _ = ∑ r : Fin a', cU r • (bU p r).val := by
              simp only [Submodule.coe_sum, SetLike.val_smul]
    have hxV : x = ∑ s : Fin b', cV s • (bV q s).val := by
      calc x = (⟨x, hx_mem.right⟩ : Vtilde q).val := rfl
        _ = (∑ s : Fin b', cV s • bV q s).val :=
              congrArg Subtype.val ((bV q).sum_repr ⟨x, hx_mem.right⟩).symm
        _ = ∑ s : Fin b', cV s • (bV q s).val := by
              simp only [Submodule.coe_sum, SetLike.val_smul]
    let coeff : Fin m → ℚ := Fin.append cU (fun s => -cV s)
    have hcoeff_ne : coeff ≠ 0 := by
      intro h0
      apply hπx_ne
      rw [hxU, map_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hr0 : cU r = 0 := by simpa [coeff, Fin.append_left] using congrFun h0 (Fin.castAdd b' r)
      rw [hr0, zero_smul, map_zero]
    have hdep : (Matrix.of (Fin.append (aVec p) (bVec q))).transpose *ᵥ coeff = 0 := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, coeff, m]
      rw [Fin.sum_univ_add]
      have hL : ∑ r : Fin a', aVec p r k * cU r = (πLin x) k := by
        conv_rhs => rw [hxU, map_sum]
        simp only [aVec, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun r _ => mul_comm _ _
      have hR : ∑ s : Fin b', bVec q s k * (-cV s) = -(πLin x) k := by
        conv_rhs => rw [hxV, map_sum]
        simp only [bVec, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_neg]
        rw [Finset.sum_neg_distrib]
        congr 1; exact Finset.sum_congr rfl fun s _ => mul_comm _ _
      simp only [Fin.append_left, Fin.append_right]
      rw [hL, hR, add_neg_cancel]; rfl
    rw [← Matrix.det_transpose]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨coeff, hcoeff_ne, hdep⟩
  -- Upper-triangular linear independence (`S.min' hS_ne`, matching `Bollobas.lean`).
  have hlin : LinearIndependent ℚ w := Fintype.linearIndependent_iff.mpr fun c hc i => by
    by_contra hci
    let S : Finset J := univ.filter fun j => c j ≠ 0
    have hS_ne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩⟩
    let i₀ : J := S.min' hS_ne
    have hzero : ∑ j : J, c j * φ i₀ (w j) = 0 := by
      simpa [map_sum, smul_eq_mul] using congrArg (φ i₀) hc
    rw [Finset.sum_eq_single i₀ (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ _) h)] at hzero
    · exact (mul_eq_zero.mp hzero).elim
        (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).right (hφ_diag i₀)
    · rcases lt_trichotomy j i₀ with hlt | rfl | hgt
      · exact mul_eq_zero_of_left (by_contra fun hcj => not_lt_of_ge
          (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩)) hlt) _
      · exact absurd rfl hj
      · exact mul_eq_zero_of_right _ (hφ_upper hgt)
  have hfinal : Fintype.card J ≤ m.choose a' := by
    calc Fintype.card J
        ≤ Module.finrank ℚ (⋀[ℚ]^b' (Fin m → ℚ)) := hlin.fintype_card_le_finrank
      _ = (Module.finrank ℚ (Fin m → ℚ)).choose b' :=
        exteriorPower.finrank_eq ℚ (Fin m → ℚ) (n := b')
      _ = m.choose b' := by simp
      _ = m.choose a' := Nat.choose_symm_add.symm
  have hm_eq : m = a + b - 2 * t := by dsimp only [m, a', b']; omega
  rw [hcard_J, hm_eq] at hfinal
  exact hfinal

/-- **Weighted `t = 0` & Füredi (1984) `t`-Threshold Skew Bollobás Corollaries** (extending Frankl
1982 and Alon 1985's exterior-algebra skew framework) with matching extremal families for all
`t ≤ a, t ≤ b`. -/
theorem skew_bollobas_alon_furedi_corollaries :
    (∀ {ι : Type u} {α : Type v} [Fintype ι] [LinearOrder ι] [DecidableEq α]
      {A B : ι → Finset α} {a b : ℕ},
      (∀ i, (A i).card ≤ a) → (∀ i, (B i).card ≤ b) →
      (∀ i, Disjoint (A i) (B i)) → (∀ {i j}, i < j → (A i ∩ B j).Nonempty) →
      ∑ i : ι, ((a - (A i).card) + (b - (B i).card)).choose (a - (A i).card) ≤
        (a + b).choose a) ∧
    (∀ {a b t : ℕ}, t ≤ a → t ≤ b →
      (∀ {m : ℕ} {α : Type v} [DecidableEq α] (A B : Fin m → Finset α),
        (∀ i, (A i).card ≤ a) → (∀ i, (B i).card ≤ b) →
        (∀ i, (A i ∩ B i).card ≤ t) → (∀ i j, i < j → t < (A i ∩ B j).card) →
        m ≤ (a + b - 2 * t).choose (a - t)) ∧
      ∃ A B : Fin ((a + b - 2 * t).choose (a - t)) → Finset (Fin (a + b - t)),
        (∀ i, (A i).card = a ∧ (B i).card = b ∧ (A i ∩ B i).card = t) ∧
        (∀ i j, i < j → t < (A i ∩ B j).card)) := by
  constructor
  · intro ι α _ _ _ A B a b hA hB hdisj hskew
    have h := sum_choose_le_of_skew_card_inter_gt (t := 0) (Nat.zero_le a) (Nat.zero_le b)
      hA hB (fun i => by rw [Finset.disjoint_iff_inter_eq_empty.mp (hdisj i)]; simp)
      (fun {i j} hij => Finset.card_pos.mpr (hskew hij))
    simpa using h
  · intro a b t hta htb
    constructor
    · intro m α _ A B hA hB hdiag hskew
      have h := sum_choose_le_of_skew_card_inter_gt hta htb hA hB hdiag (fun {i j} => hskew i j)
      have hge : m ≤ ∑ i : Fin m,
          ((a - max (A i).card t) + (b - max (B i).card t)).choose (a - max (A i).card t) := by
        calc m = ∑ _i : Fin m, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.choose_pos (Nat.le_add_right _ _)
      exact hge.trans h
    · -- Extremal family on `Fin (a + b - t)`: fix core `T = {0..t-1}`, pair `(a - t)`-subsets of
      -- `R = {t..a+b-t-1}` with their complements in `R`.
      let T : Finset (Fin (a + b - t)) := univ.filter fun x => x.val < t
      let R : Finset (Fin (a + b - t)) := univ \ T
      have hT_card : T.card = t := by
        simpa only [Nat.zero_le, true_and, Nat.sub_zero] using
          card_filter_fin_val_Ico (n := a + b - t) (a := 0) (b := t) (by omega)
      have hR_card : R.card = a + b - 2 * t := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hT_card]
        omega
      let Ps := R.powersetCard (a - t)
      have hPs_card : Ps.card = (a + b - 2 * t).choose (a - t) := by
        rw [Finset.card_powersetCard, hR_card]
      let ePs : Fin ((a + b - 2 * t).choose (a - t)) ≃ Ps :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hPs_card])).symm
      let A : Fin ((a + b - 2 * t).choose (a - t)) → Finset (Fin (a + b - t)) :=
        fun i => T ∪ (ePs i).val
      let B : Fin ((a + b - 2 * t).choose (a - t)) → Finset (Fin (a + b - t)) :=
        fun i => T ∪ (R \ (ePs i).val)
      have hTR_disj : Disjoint T R := disjoint_sdiff_self_right
      refine ⟨A, B, fun i => ?_, fun i j hij => ?_⟩
      · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (ePs i).property
        have hdisjA : Disjoint T (ePs i).val := hTR_disj.mono_right hsub
        have hdisjB : Disjoint T (R \ (ePs i).val) := hTR_disj.mono_right Finset.sdiff_subset
        have hcap : A i ∩ B i = T := by
          ext x; simp only [A, B, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          tauto
        refine ⟨?_, ?_, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisjA, hT_card, hcard]; omega
        · rw [Finset.card_union_of_disjoint hdisjB, hT_card, Finset.card_sdiff,
            Finset.inter_eq_left.mpr hsub, hR_card, hcard]; omega
        · rw [hcap, hT_card]
      · obtain ⟨hsub_i, hcard_i⟩ := Finset.mem_powersetCard.mp (ePs i).property
        obtain ⟨hsub_j, hcard_j⟩ := Finset.mem_powersetCard.mp (ePs j).property
        have hne : (ePs i).val ≠ (ePs j).val := fun h =>
          (ne_of_lt hij) (ePs.injective (Subtype.ext h))
        have hex : ∃ x ∈ (ePs i).val, x ∉ (ePs j).val := by
          by_contra hall; push Not at hall
          exact hne (Finset.eq_of_subset_of_card_le hall (by rw [hcard_i, hcard_j]))
        obtain ⟨x, hxi, hxj⟩ := hex
        have hxT : x ∉ T := Finset.disjoint_right.mp hTR_disj (hsub_i hxi)
        have hsub : insert x T ⊆ A i ∩ B j := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyT
          · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hxi,
              Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hsub_i hxi, hxj⟩)⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hyT, Finset.mem_union_left _ hyT⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hxT, hT_card] at hle
        omega

/-- **Strict Skew-vs-Symmetric Bollobás Separations:** for all `1 ≤ a, 1 ≤ b`:
(1) a uniform `(a, b)`-family of maximum size `(a + b).choose a` satisfies the skew hypothesis
`i < j → (A i ∩ B j).Nonempty` while strictly violating symmetry; and
(2) a `2`-pair skew family has symmetric Bollobás LYM sum equal to `2 > 1`. -/
theorem exists_skew_not_symm_extremal_and_lym_violation {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∃ A B : Fin ((a + b).choose a) → Finset (Fin (a + b + 1)),
      (∀ i, (A i).card = a ∧ (B i).card = b ∧ Disjoint (A i) (B i)) ∧
      (∀ i j, i < j → (A i ∩ B j).Nonempty) ∧
      (∃ i j, i < j ∧ Disjoint (A j) (B i))) ∧
    (∃ A B : Fin 2 → Finset (Fin (max a b)),
      (∀ i, (A i).card ≤ a ∧ (B i).card ≤ b ∧ Disjoint (A i) (B i)) ∧
      (∀ i j, i < j → (A i ∩ B j).Nonempty) ∧
      (∑ i : Fin 2, (((((A i).card + (B i).card).choose (A i).card : ℕ) : ℚ))⁻¹ = 2)) := by
  constructor
  · -- Part 1: Take all `a`-subsets of `Fin (a + b)` embedded into `Fin (a + b + 1)`, with `S_0`
    -- paired with `(Fin (a + b) \ S_0)` except replacing one `y₀ ∈ B 0` by `Fin.last (a + b)`.
    let M := (a + b).choose a
    have hM_ge2 : 2 ≤ M := by
      have hP : (a + b).choose a = (a + b - 1).choose (a - 1) + (a + b - 1).choose a :=
        choose_pascal_pred (by omega) ha
      have h1 : 1 ≤ (a + b - 1).choose (a - 1) := Nat.choose_pos (by omega)
      have h2 : 1 ≤ (a + b - 1).choose a := Nat.choose_pos (by omega)
      omega
    let Ps := (univ : Finset (Fin (a + b))).powersetCard a
    have hPs_card : Ps.card = M := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    let ePs : Fin M ≃ Ps := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hPs_card])).symm
    let i0 : Fin M := ⟨0, by omega⟩
    let S0 : Finset (Fin (a + b)) := (ePs i0).val
    have hS0_card : S0.card = a := (Finset.mem_powersetCard.mp (ePs i0).property).right
    have hS0c_card : (univ \ S0).card = b := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS0_card]; omega
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < S0.card)
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < (univ \ S0).card)
    have hy₀_not : y₀ ∉ S0 := (Finset.mem_sdiff.mp hy₀).right
    let emb : Fin (a + b) ↪ Fin (a + b + 1) := Fin.castSuccEmb
    let A : Fin M → Finset (Fin (a + b + 1)) := fun i => (ePs i).val.map emb
    let B : Fin M → Finset (Fin (a + b + 1)) := fun i =>
      if i = i0 then insert (Fin.last (a + b)) (((univ \ S0).erase y₀).map emb)
      else (univ \ (ePs i).val).map emb
    refine ⟨A, B, fun i => ?_, fun i j hij => ?_, ?_⟩
    · have hSi_card : (ePs i).val.card = a := (Finset.mem_powersetCard.mp (ePs i).property).right
      refine ⟨by rw [Finset.card_map, hSi_card], ?_, ?_⟩
      · dsimp only [B]; split_ifs with h0
        · have hnot : Fin.last (a + b) ∉ ((univ \ S0).erase y₀).map emb := by
            simp [emb, Fin.castSucc_ne_last]
          rw [Finset.card_insert_of_notMem hnot, Finset.card_map,
            Finset.card_erase_of_mem hy₀, hS0c_card]; omega
        · rw [Finset.card_map, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
            Fintype.card_fin, hSi_card]; omega
      · dsimp only [A, B]; split_ifs with h0
        · subst h0
          refine Finset.disjoint_right.mpr fun z hzB hzA => ?_
          rcases Finset.mem_insert.mp hzB with rfl | hzmap
          · simp [emb, Fin.castSucc_ne_last] at hzA
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hzmap
            obtain ⟨v, hv, hvEq⟩ := Finset.mem_map.mp hzA
            have huv : u = v := emb.injective hvEq.symm
            exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hu)).right (huv ▸ hv)
        · refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h1
          obtain ⟨v, hv, hvEq⟩ := Finset.mem_map.mp h2
          exact (Finset.mem_sdiff.mp (emb.injective hvEq ▸ hv)).right hu
    · have hj_ne0 : j ≠ i0 := fun h => by
        have := Fin.lt_def.mp hij; rw [h] at this; dsimp [i0] at this; omega
      have hne : (ePs i).val ≠ (ePs j).val := fun h =>
        (ne_of_lt hij) (ePs.injective (Subtype.ext h))
      have hci : (ePs i).val.card = a := (Finset.mem_powersetCard.mp (ePs i).property).right
      have hcj : (ePs j).val.card = a := (Finset.mem_powersetCard.mp (ePs j).property).right
      have hex : ∃ u ∈ (ePs i).val, u ∉ (ePs j).val := by
        by_contra hall; push Not at hall
        exact hne (Finset.eq_of_subset_of_card_le hall (by rw [hci, hcj]))
      obtain ⟨u, hui, huj⟩ := hex
      refine ⟨emb u, Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem emb hui, ?_⟩⟩
      simp only [B, hj_ne0, ↓reduceIte]
      exact Finset.mem_map_of_mem emb (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huj⟩)
    · -- Witness `j > i0` with `(ePs j).val = insert y₀ (S0.erase x₀)` disjoint from `B i0`.
      let S1 : Finset (Fin (a + b)) := insert y₀ (S0.erase x₀)
      have hS1_card : S1.card = a := by
        have hny : y₀ ∉ S0.erase x₀ := fun h => hy₀_not (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hny, Finset.card_erase_of_mem hx₀, hS0_card]; omega
      let j1 : Fin M := ePs.symm ⟨S1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS1_card⟩⟩
      have hj1_ne : j1 ≠ i0 := fun h => by
        have hS1_eq : S1 = S0 := by
          have := congrArg (fun k => (ePs k).val) h
          simpa [j1, S0] using this
        exact hy₀_not (hS1_eq ▸ Finset.mem_insert_self y₀ _)
      have hi0_lt : i0 < j1 := Fin.lt_def.mpr (by
        have hne : j1.val ≠ 0 := fun h => hj1_ne (Fin.ext h)
        dsimp [i0]; omega)
      refine ⟨i0, j1, hi0_lt, ?_⟩
      refine Finset.disjoint_right.mpr fun z hzB hzA => ?_
      simp only [B, ↓reduceIte] at hzB
      rcases Finset.mem_insert.mp hzB with rfl | hzmap
      · simp [A, emb, Fin.castSucc_ne_last] at hzA
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hzmap
        have hu_in : u ∈ S1 := by
          have : emb u ∈ S1.map emb := by simpa [A, j1] using hzA
          obtain ⟨v, hv, hvEq⟩ := Finset.mem_map.mp this
          exact emb.injective hvEq ▸ hv
        rcases Finset.mem_insert.mp hu_in with rfl | huS0
        · exact (Finset.mem_erase.mp hu).left rfl
        · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hu)).right
            (Finset.mem_of_mem_erase huS0)
  · -- Part 2: `A 0 = {0}, B 0 = ∅, A 1 = ∅, B 1 = {0}` in `Fin (max a b)` gives LYM sum `= 2`.
    let z0 : Fin (max a b) := ⟨0, by omega⟩
    let A : Fin 2 → Finset (Fin (max a b)) := fun i => if i = 0 then {z0} else ∅
    let B : Fin 2 → Finset (Fin (max a b)) := fun i => if i = 0 then ∅ else {z0}
    refine ⟨A, B, fun i => ?_, fun i j hij => ?_, ?_⟩
    · fin_cases i
      · simp [A, B, ha]
      · simp [A, B, hb]
    · fin_cases i <;> fin_cases j <;> simp at hij
      exact ⟨z0, by simp [A, B]⟩
    · rw [Fin.sum_univ_two]
      simp [A, B]; norm_num

/-! ### 4. Baranyai's (1975) complete uniform hypergraph `1`-factorization theorem -/

/-- A perfect `1`-factor (regular exact partition) of the complete `k`-uniform hypergraph on
`Fin n`: every edge has size `k` and every vertex `x : Fin n` lies in a unique edge of `M`. -/
@[expose] def IsHypergraphOneFactor (n k : ℕ) (M : Finset (Finset (Fin n))) : Prop :=
  M ⊆ univ.powersetCard k ∧ ∀ x : Fin n, ∃! e : Finset (Fin n), e ∈ M ∧ x ∈ e

section BaranyaiHelpers

/-- Inductive `r`-stage Baranyai multiplicity table on `Fin r` (`0 ≤ r ≤ n`). -/
private structure AlmostFactor (n k m M r : ℕ) where
  a : Fin M → Finset (Fin r) → ℕ
  hcard_le : ∀ i S, 0 < a i S → S.card ≤ k
  hrow_sum : ∀ i : Fin M, ∑ S : Finset (Fin r), a i S = m
  hvert_deg : ∀ (i : Fin M) (x : Fin r), ∑ S ∈ univ.filter (fun S => x ∈ S), a i S = 1
  hcol_sum : ∀ S : Finset (Fin r), S.card ≤ k →
    ∑ i : Fin M, a i S = (n - r).choose (k - S.card)

/-- Brouwer–Schrijver `ℚ`-fractional Hall step advancing `AlmostFactor n k m M r` to `r + 1`. -/
private lemma almostFactor_step {n k m M r : ℕ} (hkm : k * m = n) (hr : r < n)
    (af : AlmostFactor n k m M r) :
    Nonempty (AlmostFactor n k m M (r + 1)) := by
  -- Clone type `R := Σ S : {S : Finset (Fin r) // S.card < k}, Fin (d S.val)`.
  let d (S : Finset (Fin r)) : ℕ := (n - r - 1).choose (k - S.card - 1)
  let Small := {S : Finset (Fin r) // S.card < k}
  let R := Σ S : Small, Fin (d S.val)
  let Nbd (i : Fin M) : Finset R := univ.filter fun y : R => 1 ≤ af.a i y.fst.val
  let wt (i : Fin M) (y : R) : ℚ :=
    ((af.a i y.fst.val * (k - y.fst.val.card) : ℕ) : ℚ) /
      (((n - r) * d y.fst.val : ℕ) : ℚ)
  -- Helper: whenever `S.card < k` and `d S = 0`, we also have `(n - r).choose (k - S.card) = 0`
  -- and therefore `af.a i S = 0` for every `i : Fin M`.
  have ha_zero_of_d_zero : ∀ (S : Finset (Fin r)), S.card < k → d S = 0 →
      ∀ i : Fin M, af.a i S = 0 := by
    intro S hSk hd0 i
    have hlt : n - r - 1 < k - S.card - 1 := by
      by_contra hge
      have hpos : 0 < d S := Nat.choose_pos (by omega)
      omega
    have hch0 : (n - r).choose (k - S.card) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hsum0 := af.hcol_sum S hSk.le
    rw [hch0] at hsum0
    exact Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
  -- Helper: `∑ S : Finset (Fin r), af.a i S * (k - S.card) = n - r` for every `i : Fin M`.
  have hrow_deficit : ∀ i : Fin M, ∑ S : Finset (Fin r), af.a i S * (k - S.card) = n - r := by
    intro i
    have hsum_k : ∑ S : Finset (Fin r), af.a i S * k = n := by
      rw [← Finset.sum_mul, af.hrow_sum i, mul_comm, hkm]
    have hsum_card : ∑ S : Finset (Fin r), af.a i S * S.card = r := by
      have h1 : ∀ S : Finset (Fin r), af.a i S * S.card =
          ∑ x : Fin r, if x ∈ S then af.a i S else 0 := fun S => by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
        congr 2; ext x; simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      calc ∑ x : Fin r, ∑ S : Finset (Fin r), (if x ∈ S then af.a i S else 0)
          = ∑ x : Fin r, ∑ S ∈ univ.filter (fun S : Finset (Fin r) => x ∈ S), af.a i S :=
              Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm
        _ = ∑ _x : Fin r, 1 := Finset.sum_congr rfl fun x _ => af.hvert_deg i x
        _ = r := by simp
    have hle_term : ∀ S : Finset (Fin r), af.a i S * S.card ≤ af.a i S * k := fun S => by
      by_cases h0 : af.a i S = 0
      · simp [h0]
      · exact Nat.mul_le_mul_left _ (af.hcard_le i S (Nat.pos_of_ne_zero h0))
    have hadd : (∑ S : Finset (Fin r), af.a i S * (k - S.card)) +
        (∑ S : Finset (Fin r), af.a i S * S.card) = ∑ S : Finset (Fin r), af.a i S * k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases h0 : af.a i S = 0
      · simp [h0]
      · have hSk := af.hcard_le i S (Nat.pos_of_ne_zero h0)
        rw [← Nat.mul_add, Nat.sub_add_cancel hSk]
    omega
  -- Row sum of `wt` equals `1` for every `i : Fin M`.
  have hwt_row : ∀ i : Fin M, ∑ y : R, wt i y = 1 := by
    intro i
    rw [Fintype.sum_sigma]
    have hfiber : ∀ S : Small,
        ∑ _c : Fin (d S.val), wt i ⟨S, _c⟩ =
          ((af.a i S.val * (k - S.val.card) : ℕ) : ℚ) / ((n - r : ℕ) : ℚ) := fun S => by
      by_cases hd0 : d S.val = 0
      · have ha0 : af.a i S.val = 0 := ha_zero_of_d_zero S.val S.property hd0 i
        have hemp : IsEmpty (Fin (d S.val)) := by rw [hd0]; infer_instance
        rw [Fintype.sum_empty, ha0]; simp
      · have hconst : ∀ c : Fin (d S.val), wt i ⟨S, c⟩ =
            ((af.a i S.val * (k - S.val.card) : ℕ) : ℚ) / (((n - r) * d S.val : ℕ) : ℚ) :=
          fun _ => rfl
        simp_rw [hconst]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hd_ne : (d S.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
        have hnr_ne : ((n - r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hd_ne, hnr_ne]
    simp_rw [hfiber, ← Finset.sum_div]
    have hsum_small : ∑ S : Small, ((af.a i S.val * (k - S.val.card) : ℕ) : ℚ) =
        ((n - r : ℕ) : ℚ) := by
      rw [← Nat.cast_sum]
      congr 1
      have h1 : ∑ S : Small, af.a i S.val * (k - S.val.card) =
          ∑ S : Finset (Fin r), af.a i S * (k - S.card) := by
        let filt := univ.filter fun S : Finset (Fin r) => S.card < k
        have heq : ∑ S : Small, af.a i S.val * (k - S.val.card) =
            ∑ S : {S : Finset (Fin r) // S ∈ filt}, af.a i S.val * (k - S.val.card) :=
          Fintype.sum_equiv
            { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
              invFun := fun ⟨S, hS⟩ => ⟨S, (Finset.mem_filter.mp hS).right⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl } _ _ (fun _ => rfl)
        rw [heq, Finset.sum_coe_sort filt (fun S => af.a i S * (k - S.card))]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => ?_
        have hge : k ≤ S.card := by
          by_contra hlt; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        simp [Nat.sub_eq_zero_of_le hge]
      rw [h1, hrow_deficit i]
    rw [hsum_small]
    exact div_self (Nat.cast_ne_zero.mpr (by omega))
  -- Column sum of `wt` equals `1` for every `y : R`.
  have hwt_col : ∀ y : R, ∑ i : Fin M, wt i y = 1 := by
    intro ⟨S, c⟩
    have hd_pos : 0 < d S.val := Nat.pos_of_ne_zero (fun h0 => by
      have := c.isLt; omega)
    have hnr_pos : 0 < n - r := by omega
    have hks_pos : 0 < k - S.val.card := by have := S.property; omega
    dsimp only [wt]
    rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.sum_mul, af.hcol_sum S.val S.property.le]
    have habs : (n - r).choose (k - S.val.card) * (k - S.val.card) = (n - r) * d S.val := by
      have h1 : n - r = (n - r - 1) + 1 := by omega
      have h2 : k - S.val.card = (k - S.val.card - 1) + 1 := by omega
      have h := Nat.add_one_mul_choose_eq (n - r - 1) (k - S.val.card - 1)
      rw [← h1, ← h2] at h
      exact h.symm
    rw [habs]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos hnr_pos hd_pos)))
  have hwt_nn : ∀ i y, 0 ≤ wt i y := fun i y => by dsimp only [wt]; positivity
  have hwt_zero_of_notMem : ∀ i y, y ∉ Nbd i → wt i y = 0 := fun i y hnot => by
    have ha0 : af.a i y.fst.val = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩)
    simp [wt, ha0]
  -- Card equality `Fintype.card R = M` from double-summing `wt`.
  have hcard_R : Fintype.card R = M := by
    have hL : ∑ i : Fin M, ∑ y : R, wt i y = (M : ℚ) := by
      simp_rw [hwt_row, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hR : ∑ y : R, ∑ i : Fin M, wt i y = (Fintype.card R : ℚ) := by
      simp_rw [hwt_col, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have heq : (M : ℚ) = (Fintype.card R : ℚ) := by rw [← hL, Finset.sum_comm, hR]
    exact (Nat.cast_injective heq).symm
  -- Hall's condition `X.card ≤ (X.biUnion Nbd).card` for all `X : Finset (Fin M)`.
  have hHall : ∀ X : Finset (Fin M), X.card ≤ (X.biUnion Nbd).card := by
    intro X
    have hQ : (X.card : ℚ) ≤ ((X.biUnion Nbd).card : ℚ) := by
      calc (X.card : ℚ)
          = ∑ i ∈ X, ∑ y : R, wt i y := by
              simp_rw [hwt_row, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = ∑ i ∈ X, ∑ y ∈ X.biUnion Nbd, wt i y := Finset.sum_congr rfl fun i hi => by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun y _ hnot => ?_
              exact hwt_zero_of_notMem i y (fun h => hnot (Finset.mem_biUnion.mpr ⟨i, hi, h⟩))
        _ = ∑ y ∈ X.biUnion Nbd, ∑ i ∈ X, wt i y := Finset.sum_comm
        _ ≤ ∑ y ∈ X.biUnion Nbd, ∑ i : Fin M, wt i y := Finset.sum_le_sum fun y _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) (fun i _ _ => hwt_nn i y)
        _ = ((X.biUnion Nbd).card : ℚ) := by
              simp_rw [hwt_col, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mp hQ
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' Nbd).mp hHall
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hcard_R]⟩
  have hf_ge1 : ∀ i : Fin M, 1 ≤ af.a i (f i).fst.val := fun i =>
    (Finset.mem_filter.mp (hf_mem i)).right
  -- Fiber count: for every `S : Finset (Fin r)`, `#{i : Fin M | (f i).fst.val = S}` equals
  -- `d S` if `S.card < k` else `0`.
  have hfiber_f : ∀ S : Finset (Fin r),
      (univ.filter fun i : Fin M => (f i).fst.val = S).card = if S.card < k then d S else 0 := by
    intro S
    split_ifs with hSk
    · rw [← Finset.card_fin (d S)]
      refine Finset.card_bij (fun i hi =>
        cast (congrArg (fun T : Small => Fin (d T.val))
          (show (f i).fst =
            ⟨S, hSk⟩ from Subtype.ext (Finset.mem_filter.mp hi).right)) (f i).snd) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ h1 i₂ h2 heq
        have hs1 : (f i₁).fst = ⟨S, hSk⟩ := Subtype.ext (Finset.mem_filter.mp h1).right
        have hs2 : (f i₂).fst = ⟨S, hSk⟩ := Subtype.ext (Finset.mem_filter.mp h2).right
        apply hf_inj
        refine Sigma.ext (hs1.trans hs2.symm) ?_
        have h1' : HEq (f i₁).snd
          (cast (congrArg (fun T : Small => Fin (d T.val)) hs1) (f i₁).snd) :=
          (cast_heq _ _).symm
        have h2' : HEq (f i₂).snd
          (cast (congrArg (fun T : Small => Fin (d T.val)) hs2) (f i₂).snd) :=
          (cast_heq _ _).symm
        exact h1'.trans (heq_of_eq heq |>.trans h2'.symm)
      · intro c _
        obtain ⟨i, hi⟩ := hf_bij.right ⟨⟨S, hSk⟩, c⟩
        have hfst : (f i).fst.val = S := congrArg (fun y : R => y.fst.val) hi
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst⟩, ?_⟩
        apply eq_of_heq
        have h1' : HEq (cast (congrArg (fun T : Small => Fin (d T.val))
            (show (f i).fst = ⟨S, hSk⟩ from Subtype.ext hfst)) (f i).snd) (f i).snd := cast_heq _ _
        have h2' : HEq (f i).snd c := (Sigma.ext_iff.mp hi).right
        exact h1'.trans h2'
    · rw [Finset.card_eq_zero]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro heq; exact hSk (heq ▸ (f i).fst.property)
  -- Define `a'` on `Finset (Fin (r + 1))` using `restrictCastSucc`.
  let proj (T : Finset (Fin (r + 1))) : Finset (Fin r) := restrictCastSucc T
  let a' (i : Fin M) (T : Finset (Fin (r + 1))) : ℕ :=
    if Fin.last r ∈ T then (if (f i).fst.val = proj T then 1 else 0)
    else af.a i (proj T) - (if (f i).fst.val = proj T then 1 else 0)
  -- Equivalence `Finset (Fin (r + 1)) ≃ Bool × Finset (Fin r)` splitting on `Fin.last r`.
  let eSet : Finset (Fin (r + 1)) ≃ Bool × Finset (Fin r) :=
    { toFun := fun T => (decide (Fin.last r ∈ T), proj T)
      invFun := fun p => if p.fst then insert (Fin.last r) (p.snd.map (Fin.castSuccEmb (n := r)))
        else p.snd.map (Fin.castSuccEmb (n := r))
      left_inv := fun T => by
        dsimp only
        by_cases h : Fin.last r ∈ T
        · simp only [h, decide_true, ↓reduceIte]; exact insert_last_map_preimage_of_mem h
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact map_castSucc_preimage_of_notMem h
      right_inv := fun ⟨b, S⟩ => by
        dsimp only; cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, decide_eq_false_iff_not]
          refine ⟨by simp [Fin.castSucc_ne_last], ?_⟩
          ext x; simp [proj, restrictCastSucc]
        · simp only [↓reduceIte, Prod.mk.injEq, decide_eq_true_eq]
          refine ⟨Finset.mem_insert_self _ _, ?_⟩
          ext x; simp [proj, restrictCastSucc, Fin.castSucc_ne_last] }
  have hcard_T : ∀ T : Finset (Fin (r + 1)),
      T.card = (proj T).card + if Fin.last r ∈ T then 1 else 0 := fun T => by
    by_cases h : Fin.last r ∈ T
    · have heq := congrArg Finset.card (insert_last_map_preimage_of_mem h)
      have hnot : Fin.last r ∉ (proj T).map (Fin.castSuccEmb (n := r)) := by
        simp [Fin.castSucc_ne_last]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at heq
      rw [ite_eq_left h, ← heq]
    · have heq := congrArg Finset.card (map_castSucc_preimage_of_notMem h)
      rw [Finset.card_map] at heq
      rw [ite_eq_right h, add_zero, ← heq]
  refine ⟨⟨a', ?_, ?_, ?_, ?_⟩⟩
  · -- (1) `0 < a' i T → T.card ≤ k`.
    intro i T hpos
    have hT := hcard_T T
    dsimp only [a'] at hpos
    split_ifs at hpos with hlast hfeq hfeq
    · have hSk : (proj T).card < k := hfeq ▸ (f i).fst.property
      rw [hT, ite_eq_left hlast]; omega
    · omega
    · have hS : (proj T).card ≤ k := af.hcard_le i (proj T) (by omega)
      rw [hT, ite_eq_right hlast, add_zero]; exact hS
    · have hS : (proj T).card ≤ k := af.hcard_le i (proj T) (by omega)
      rw [hT, ite_eq_right hlast, add_zero]; exact hS
  · -- (2) `∑ T, a' i T = m`.
    intro i
    rw [← Equiv.sum_comp eSet.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    have hterm_true : ∀ S : Finset (Fin r),
        a' i (eSet.symm (true, S)) = if (f i).fst.val = S then 1 else 0 := fun S => by
      have h1 : Fin.last r ∈ eSet.symm (true, S) := by simp [eSet]
      have h2 : proj (eSet.symm (true, S)) = S := by
        ext x; simp [eSet, proj, restrictCastSucc, Fin.castSucc_ne_last]
      simp [a', h1, h2]
    have hterm_false : ∀ S : Finset (Fin r),
        a' i (eSet.symm (false, S)) = af.a i S - (if (f i).fst.val = S then 1 else 0) := fun S => by
      have h1 : Fin.last r ∉ eSet.symm (false, S) := by simp [eSet, Fin.castSucc_ne_last]
      have h2 : proj (eSet.symm (false, S)) = S := by
        ext x; simp [eSet, proj, restrictCastSucc]
      simp [a', h1, h2]
    simp_rw [hterm_true, hterm_false]
    rw [← Finset.sum_add_distrib]
    calc ∑ S : Finset (Fin r),
            ((if (f i).fst.val = S then 1 else 0) +
              (af.a i S - if (f i).fst.val = S then 1 else 0))
        = ∑ S : Finset (Fin r), af.a i S := Finset.sum_congr rfl fun S _ => by
            split_ifs with heq
            · have := hf_ge1 i; rw [heq] at this; omega
            · omega
      _ = m := af.hrow_sum i
  · -- (3) Vertex degree `= 1` for every `x : Fin (r + 1)`.
    intro i x
    rw [Finset.sum_filter, ← Equiv.sum_comp eSet.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    refine Fin.lastCases ?_ (fun y => ?_) x
    · -- `x = Fin.last r`: only `b = true` contributes, summing to `1` at `S = (f i).fst.val`.
      have hT : ∀ S : Finset (Fin r),
          (if Fin.last r ∈ eSet.symm (true, S) then a' i (eSet.symm (true, S)) else 0) =
            if (f i).fst.val = S then 1 else 0 := fun S => by
        have h1 : Fin.last r ∈ eSet.symm (true, S) := by simp [eSet]
        have h2 : proj (eSet.symm (true, S)) = S := by
          ext z; simp [eSet, proj, restrictCastSucc, Fin.castSucc_ne_last]
        simp [a', h1, h2]
      have hF : ∀ S : Finset (Fin r),
          (if Fin.last r ∈ eSet.symm (false, S) then a' i (eSet.symm (false, S)) else 0) = 0 :=
        fun S => by simp [eSet, Fin.castSucc_ne_last]
      simp only [hT, hF, Finset.sum_const_zero, add_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    · -- `x = y.castSucc`: pairs `(true, S)` and `(false, S)` sum back to `af.a i S` for `y ∈ S`!
      have hT : ∀ S : Finset (Fin r),
          (if y.castSucc ∈ eSet.symm (true, S) then a' i (eSet.symm (true, S)) else 0) =
            if y ∈ S then (if (f i).fst.val = S then 1 else 0) else 0 := fun S => by
        have h1 : Fin.last r ∈ eSet.symm (true, S) := by simp [eSet]
        have h2 : proj (eSet.symm (true, S)) = S := by
          ext z; simp [eSet, proj, restrictCastSucc, Fin.castSucc_ne_last]
        have h3 : y.castSucc ∈ eSet.symm (true, S) ↔ y ∈ S := by
          simp [eSet, Fin.castSucc_ne_last]
        simp [a', h1, h2, h3]
      have hF : ∀ S : Finset (Fin r),
          (if y.castSucc ∈ eSet.symm (false, S) then a' i (eSet.symm (false, S)) else 0) =
            if y ∈ S then af.a i S - (if (f i).fst.val = S then 1 else 0) else 0 := fun S => by
        have h1 : Fin.last r ∉ eSet.symm (false, S) := by simp [eSet, Fin.castSucc_ne_last]
        have h2 : proj (eSet.symm (false, S)) = S := by
          ext z; simp [eSet, proj, restrictCastSucc]
        have h3 : y.castSucc ∈ eSet.symm (false, S) ↔ y ∈ S := by simp [eSet]
        simp [a', h1, h2, h3]
      simp_rw [hT, hF]
      rw [← Finset.sum_add_distrib]
      have hcomb : ∀ S : Finset (Fin r),
          (if y ∈ S then (if (f i).fst.val = S then 1 else 0) else 0) +
          (if y ∈ S then af.a i S - (if (f i).fst.val = S then 1 else 0) else 0) =
            if y ∈ S then af.a i S else 0 := fun S => by
        by_cases hy : y ∈ S
        · simp only [hy, ↓reduceIte]
          split_ifs with heq
          · have := hf_ge1 i; rw [heq] at this; omega
          · omega
        · simp [hy]
      simp_rw [hcomb, ← Finset.sum_filter]
      exact af.hvert_deg i y
  · -- (4) Column sum `∑ i, a' i T = (n - (r + 1)).choose (k - T.card)` for `T.card ≤ k`.
    intro T hTk
    set S := proj T
    have hT := hcard_T T
    by_cases hlast : Fin.last r ∈ T
    · have hT' : T.card = S.card + 1 := by rw [ite_eq_left hlast] at hT; exact hT
      have hSk : S.card < k := by omega
      have hterm : ∀ i : Fin M, a' i T = if (f i).fst.val = S then 1 else 0 := fun i => by
        simp [a', hlast, S]
      simp_rw [hterm, ← Finset.card_filter]
      rw [hfiber_f S, ite_eq_left hSk]
      dsimp only [d]
      rw [show n - (r + 1) = n - r - 1 by omega,
        show k - T.card = k - S.card - 1 by omega]
    · have hTcard : T.card = S.card := by rw [ite_eq_right hlast, add_zero] at hT; exact hT
      have hSk_le : S.card ≤ k := by omega
      have hterm : ∀ i : Fin M, a' i T = af.a i S - (if (f i).fst.val = S then 1 else 0) :=
        fun i => by
        simp [a', hlast, S]
      simp_rw [hterm]
      have hadd : (∑ i : Fin M, (af.a i S - if (f i).fst.val = S then 1 else 0)) +
          (∑ i : Fin M, if (f i).fst.val = S then 1 else 0) = ∑ i : Fin M, af.a i S := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with heq
        · have := hf_ge1 i; rw [heq] at this; omega
        · omega
      rw [← Finset.card_filter, hfiber_f S, af.hcol_sum S hSk_le] at hadd
      rw [hTcard]
      by_cases hSk : S.card < k
      · rw [ite_eq_left hSk] at hadd
        have hP : (n - r).choose (k - S.card) =
            (n - (r + 1)).choose (k - S.card - 1) + (n - (r + 1)).choose (k - S.card) := by
          simpa only [show n - r - 1 = n - (r + 1) by omega] using
            choose_pascal_pred (a := n - r) (b := k - S.card) (by omega) (by omega)
        have hd_eq : d S = (n - (r + 1)).choose (k - S.card - 1) := by
          dsimp only [d]; rw [show n - r - 1 = n - (r + 1) by omega]
        omega
      · have hSeq : S.card = k := by omega
        rw [ite_eq_right hSk, add_zero] at hadd
        rw [hSeq, Nat.sub_self, Nat.choose_zero_right] at hadd ⊢
        exact hadd

end BaranyaiHelpers

/-- **Baranyai's (1975) Complete Uniform Hypergraph `1`-Factorization Theorem (`0 Real`):**
whenever `1 ≤ k`, `k ≤ n`, and `k ∣ n`, the complete `k`-uniform hypergraph `univ.powersetCard k`
on `Fin n` decomposes into `(n - 1).choose (k - 1)` pairwise-disjoint perfect `1`-factors, each
of size `n / k`. -/
theorem baranyai_complete_hypergraph_factorization {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hdvd : k ∣ n) :
    ∃ F : Fin ((n - 1).choose (k - 1)) → Finset (Finset (Fin n)),
      (∀ i, IsHypergraphOneFactor n k (F i) ∧ (F i).card = n / k) ∧
      Pairwise (fun i j => Disjoint (F i) (F j)) ∧
      univ.biUnion F = univ.powersetCard k := by
  set m : ℕ := n / k
  set M : ℕ := (n - 1).choose (k - 1)
  have hkm : k * m = n := Nat.mul_div_cancel' hdvd
  have hMm : M * m = n.choose k := by
    have habs : k * n.choose k = n * M := by
      have h1 : n = (n - 1) + 1 := by omega
      have h2 : k = (k - 1) + 1 := by omega
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      rw [← h1, ← h2] at h
      rw [mul_comm]; exact h.symm
    have hmul : k * (M * m) = k * n.choose k := by
      rw [habs]; calc k * (M * m) = (k * m) * M := by ring
        _ = n * M := by rw [hkm]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hmul
  -- Build `AlmostFactor n k m M r` for all `r ≤ n` by induction on `r`.
  have hbuild : ∀ r : ℕ, r ≤ n → Nonempty (AlmostFactor n k m M r) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨⟨fun _ _ => m, fun _ S _ => ?_, fun _ => ?_, fun _ x => x.elim0, fun S hSk => ?_⟩⟩
      · have hS0 : S = ∅ := Finset.eq_empty_of_isEmpty S
        rw [hS0, Finset.card_empty]; exact Nat.zero_le k
      · have huniv : (univ : Finset (Finset (Fin 0))) = {∅} := by
          ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Finset.eq_empty_of_isEmpty S
        rw [huniv, Finset.sum_singleton]
      · have hS0 : S = ∅ := Finset.eq_empty_of_isEmpty S
        rw [hS0, Finset.card_empty, Nat.sub_zero, Nat.sub_zero, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, hMm]
    | succ r ih =>
      intro hr
      obtain ⟨af⟩ := ih (by omega)
      exact almostFactor_step hkm (by omega) af
  obtain ⟨af⟩ := hbuild n le_rfl
  -- At `r = n`: `S.card < k → af.a i S = 0`, and `S.card = k → ∑ i, af.a i S = 1`.
  have ha_zero_lt : ∀ (S : Finset (Fin n)), S.card < k → ∀ i : Fin M, af.a i S = 0 := by
    intro S hSk i
    have hsum := af.hcol_sum S hSk.le
    rw [Nat.sub_self, Nat.choose_eq_zero_of_lt (by omega)] at hsum
    exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
  have ha_zero_gt : ∀ (S : Finset (Fin n)), k < S.card → ∀ i : Fin M, af.a i S = 0 := by
    intro S hSk i
    by_contra hne
    have := af.hcard_le i S (Nat.pos_of_ne_zero hne)
    omega
  have ha_uniq : ∀ S : Finset (Fin n), S.card = k →
      ∃! i : Fin M, af.a i S = 1 ∧ ∀ j : Fin M, j ≠ i → af.a j S = 0 := by
    intro S hSk
    have hsum := af.hcol_sum S hSk.le
    rw [Nat.sub_self, hSk, Nat.sub_self, Nat.choose_zero_right] at hsum
    obtain ⟨i, _, hi_ne⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ j : Fin M, af.a j S ≠ 0)
    have hi_le : af.a i S ≤ 1 := by
      have := Finset.single_le_sum (fun j _ => Nat.zero_le (af.a j S)) (Finset.mem_univ i)
      omega
    have hi1 : af.a i S = 1 := by omega
    have hrest0 : ∀ j : Fin M, j ≠ i → af.a j S = 0 := by
      intro j hji
      have h0 : ∑ u ∈ univ.erase i, af.a u S = 0 := by
        have hadd := Finset.add_sum_erase univ (fun u : Fin M => af.a u S) (Finset.mem_univ i)
        omega
      exact Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    refine ⟨i, ⟨hi1, hrest0⟩, fun j ⟨hj1, _⟩ => ?_⟩
    by_contra hji
    have := hrest0 j hji; omega
  have ha_zero_or_one : ∀ (i : Fin M) (S : Finset (Fin n)), af.a i S = 0 ∨ af.a i S = 1 := by
    intro i S
    rcases lt_trichotomy S.card k with hlt | heq | hgt
    · exact Or.inl (ha_zero_lt S hlt i)
    · obtain ⟨i₀, ⟨hi0, hrest⟩, _⟩ := ha_uniq S heq
      by_cases hi : i = i₀
      · exact Or.inr (hi ▸ hi0)
      · exact Or.inl (hrest i hi)
    · exact Or.inl (ha_zero_gt S hgt i)
  let F : Fin M → Finset (Finset (Fin n)) := fun i =>
    (univ.powersetCard k).filter fun S => af.a i S = 1
  have hmem_F : ∀ (i : Fin M) (S : Finset (Fin n)), S ∈ F i ↔ af.a i S = 1 := fun i S => by
    simp only [F, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      and_iff_right_iff_imp]
    intro h1
    rcases lt_trichotomy S.card k with hlt | heq | hgt
    · rw [ha_zero_lt S hlt i] at h1; omega
    · exact heq
    · rw [ha_zero_gt S hgt i] at h1; omega
  refine ⟨F, fun i => ⟨⟨Finset.filter_subset _ _, fun x => ?_⟩, ?_⟩, ?_, ?_⟩
  · -- Unique edge of `F i` containing `x`.
    have hdeg := af.hvert_deg i x
    obtain ⟨e, he_mem, he_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by omega : ∑ S ∈ univ.filter (fun S : Finset (Fin n) => x ∈ S), af.a i S ≠ 0)
    have hx_in : x ∈ e := (Finset.mem_filter.mp he_mem).right
    have he1 : af.a i e = 1 := (ha_zero_or_one i e).resolve_left he_ne
    refine ⟨e, ⟨(hmem_F i e).mpr he1, hx_in⟩, fun e' ⟨he'F, hxe'⟩ => ?_⟩
    by_contra hne
    have he'1 : af.a i e' = 1 := (hmem_F i e').mp he'F
    have hsub : ({e, e'} : Finset (Finset (Fin n))) ⊆ univ.filter fun S => x ∈ S := by
      intro S hS; rcases Finset.mem_insert.mp hS with rfl | hS'
      · exact he_mem
      · rw [Finset.mem_singleton.mp hS']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxe'⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun S => af.a i S) hsub
      (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (Ne.symm hne), he1, he'1] at hle
    omega
  · -- `(F i).card = m = n / k`.
    have hsum := af.hrow_sum i
    have hterm : ∀ S : Finset (Fin n), af.a i S = if S ∈ F i then 1 else 0 := fun S => by
      rcases ha_zero_or_one i S with h0 | h1
      · have hnot : S ∉ F i := fun h => by have := (hmem_F i S).mp h; omega
        simp [h0, hnot]
      · simp [h1, (hmem_F i S).mpr h1]
    simp_rw [hterm, ← Finset.card_filter] at hsum
    have heq : univ.filter (fun S => S ∈ F i) = F i := by ext S; simp
    rwa [heq] at hsum
  · -- Pairwise disjoint `F i`.
    intro i j hij
    refine Finset.disjoint_left.mpr fun S hiS hjS => ?_
    have hSk : S.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hiS).left).right
    obtain ⟨i₀, ⟨_, hrest⟩, huniq⟩ := ha_uniq S hSk
    have hi1 : af.a i S = 1 := (hmem_F i S).mp hiS
    have hj1 : af.a j S = 1 := (hmem_F j S).mp hjS
    have h1 : i = i₀ := by by_contra h; have := hrest i h; omega
    have h2 : j = i₀ := by by_contra h; have := hrest j h; omega
    exact hij (h1.trans h2.symm)
  · -- `univ.biUnion F = univ.powersetCard k`.
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · rintro ⟨i, hiS⟩
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hiS).left).right
    · intro hSk
      obtain ⟨i, ⟨hi1, _⟩, _⟩ := ha_uniq S hSk
      exact ⟨i, (hmem_F i S).mpr hi1⟩

end Cslib.Combinatorics.ExtremalSetFamily
