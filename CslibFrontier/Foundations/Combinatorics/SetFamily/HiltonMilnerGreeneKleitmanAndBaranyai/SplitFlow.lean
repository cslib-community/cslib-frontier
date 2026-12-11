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
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frank's Split-DAG Flow Network for Poset Duality

Minimum-cost flow infrastructure on the split-vertex directed acyclic graph of a finite strict
partial order `(Fin n, lt)`, following Frank (1980) for the proof of Greene–Kleitman (1976)
min-max duality.

Each element `x : Fin n` is split into an incoming vertex `vIn x` and an outgoing vertex `vOut x`
between a source `vS` and sink `vT`. A `SplitFlow` carries unit-capacity integer flow through
active vertices (`fV x = 1`) with cost `k * ∑ fS - ∑ fV`. Residual cycles preserve flow validity
while shifting cost by their total residual weight, so a minimum-cost flow admits no negative
simple residual cycles and therefore supports finite shortest-path potentials.

## Main definitions

* `Cslib.Combinatorics.ExtremalSetFamily.SplitDAG.SplitFlow`: unit-capacity flow on the split DAG.
* `Cslib.Combinatorics.ExtremalSetFamily.SplitDAG.SplitFlow.cost`: linear objective
  `k * ∑ fS - ∑ fV`.
* `Cslib.Combinatorics.ExtremalSetFamily.SplitDAG.SplitV`, `vS`, `vT`, `vIn`, `vOut`: vertices of
  the split residual network.
* `Cslib.Combinatorics.ExtremalSetFamily.SplitDAG.resWt`, `IsResWalk`, `walkWt`, `walkEdges`:
  residual arc weights and walks.

## Main results

* `Cslib.Combinatorics.ExtremalSetFamily.SplitDAG.exists_flow_cost_add_of_simple_cycle`:
  augmenting along a simple residual cycle produces a valid flow whose cost changes by the cycle
  weight.
* `Cslib.Combinatorics.ExtremalSetFamily.SplitDAG.exists_nodup_walk_le`: in a residual graph
  without negative simple cycles, every walk can be shortened to a simple walk of weight at most
  the original.
* `Cslib.Combinatorics.ExtremalSetFamily.SplitDAG.exists_resWalk_from_vS`: every vertex of the
  residual network is reachable from `vS`.

## Implementation notes

The residual graph includes both zero-cost arcs `(vS, vT)` and `(vT, vS)` so that shortest-path
potentials satisfy `d vS = d vT = 0` automatically. Reachability from `vS` to active outgoing
vertices walks backward from `vT` along active flow edges using strict decrease of the strict
upper-set cardinality (`card_filter_rel_lt_of_trans`).
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.ExtremalSetFamily.SplitDAG

open Finset
open scoped BigOperators

/-- Valid unit-capacity flow on the split DAG of a finite poset `(Fin n, lt)`. -/
structure SplitFlow (n : ℕ) (lt : Fin n → Fin n → Prop) where
  /-- Source-to-`x_in` flow. -/
  fS : Fin n → ℕ
  /-- `x_out`-to-sink flow. -/
  fT : Fin n → ℕ
  /-- Internal `x_in`-to-`x_out` vertex flow. -/
  fV : Fin n → ℕ
  /-- Comparability-edge `x_out`-to-`y_in` flow. -/
  fE : Fin n → Fin n → ℕ
  /-- Unit vertex capacity. -/
  hv_le : ∀ x, fV x ≤ 1
  /-- Flow travels only along strict comparabilities. -/
  he_lt : ∀ x y, 0 < fE x y → lt x y
  /-- Flow conservation at `x_in`. -/
  hcons_in : ∀ x, fS x + ∑ z : Fin n, fE z x = fV x
  /-- Flow conservation at `x_out`. -/
  hcons_out : ∀ x, fT x + ∑ y : Fin n, fE x y = fV x

/-- Vertex type `Bool ⊕ (Fin n × Bool)` of Frank's split-DAG residual network:
`inl false = S`, `inl true = T`, `inr (x, false) = x_in`, `inr (x, true) = x_out`. -/
abbrev SplitV (n : ℕ) : Type := Bool ⊕ (Fin n × Bool)

/-- Source vertex `S` of the split residual network. -/
@[expose] def vS {n : ℕ} : SplitV n := Sum.inl false

/-- Sink vertex `T` of the split residual network. -/
@[expose] def vT {n : ℕ} : SplitV n := Sum.inl true

/-- Incoming split vertex `x_in`. -/
@[expose] def vIn {n : ℕ} (x : Fin n) : SplitV n := Sum.inr (x, false)

/-- Outgoing split vertex `x_out`. -/
@[expose] def vOut {n : ℕ} (x : Fin n) : SplitV n := Sum.inr (x, true)

/-- Consecutive directed edges traversed by a vertex list. -/
@[expose] def walkEdges {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: walkEdges (b :: t)

/-- Edge lists concatenate at a shared vertex `v`. -/
lemma walkEdges_append {α : Type*} (l₁ l₂ : List α) (v : α) :
    walkEdges (l₁ ++ v :: l₂) = walkEdges (l₁ ++ [v]) ++ walkEdges (v :: l₂) := by
  induction l₁ with
  | nil => simp [walkEdges]
  | cons a t ih =>
    cases t with
    | nil => simp [walkEdges]
    | cons b t' =>
      simp only [List.cons_append, walkEdges] at ih ⊢
      rw [ih]

section BasicFlow

variable {n : ℕ} {lt : Fin n → Fin n → Prop}

/-- Objective cost `k * ∑ fS - ∑ fV` of a split-DAG flow. -/
@[expose] def SplitFlow.cost (k : ℕ) (f : SplitFlow n lt) : ℤ :=
  (k : ℤ) * (∑ x : Fin n, (f.fS x : ℤ)) - ∑ x : Fin n, (f.fV x : ℤ)

/-- Source arcs have flow at most `1`. -/
lemma SplitFlow.fS_le_one (f : SplitFlow n lt) (x : Fin n) : f.fS x ≤ 1 := by
  have hcons := f.hcons_in x
  have hv := f.hv_le x
  omega

/-- Sink arcs have flow at most `1`. -/
lemma SplitFlow.fT_le_one (f : SplitFlow n lt) (x : Fin n) : f.fT x ≤ 1 := by
  have hcons := f.hcons_out x
  have hv := f.hv_le x
  omega

/-- Comparability arcs have flow at most `1`. -/
lemma SplitFlow.fE_le_one (f : SplitFlow n lt) (x y : Fin n) : f.fE x y ≤ 1 := by
  have h1 : f.fE x y ≤ ∑ z : Fin n, f.fE z y :=
    Finset.single_le_sum (f := fun z => f.fE z y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  have hcons := f.hcons_in y
  have hv := f.hv_le y
  omega

/-- Residual arc weight in Frank's split-DAG network (with both `(S, T, 0)` and `(T, S, 0)`). -/
@[expose] def resWt [DecidableRel lt] (k : ℕ) (f : SplitFlow n lt) :
    SplitV n → SplitV n → Option ℤ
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
consecutive pair `(a, b)` has `(resWt k f a b).isSome`. -/
@[expose] def IsResWalk [DecidableRel lt] (k : ℕ) (f : SplitFlow n lt) : List (SplitV n) → Prop
  | [] => False
  | [_] => True
  | a :: b :: t => (resWt k f a b).isSome ∧ IsResWalk k f (b :: t)

/-- Total residual weight of a walk. -/
@[expose] def walkWt [DecidableRel lt] (k : ℕ) (f : SplitFlow n lt) : List (SplitV n) → ℤ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (resWt k f a b).getD 0 + walkWt k f (b :: t)

/-- Walk weight adds across concatenation at a shared vertex `v`. -/
lemma walkWt_append [DecidableRel lt] (k : ℕ) (f : SplitFlow n lt) (l₁ l₂ : List (SplitV n))
    (v : SplitV n) :
    walkWt k f (l₁ ++ v :: l₂) = walkWt k f (l₁ ++ [v]) + walkWt k f (v :: l₂) := by
  induction l₁ with
  | nil => simp [walkWt]
  | cons a t ih =>
    cases t with
    | nil => simp [walkWt]
    | cons b t' =>
      simp only [List.cons_append, walkWt] at ih ⊢
      linarith

/-- Residual walk validity splits across concatenation at a shared vertex `v`. -/
lemma isResWalk_append [DecidableRel lt] (k : ℕ) (f : SplitFlow n lt) (l₁ l₂ : List (SplitV n))
    (v : SplitV n) :
    IsResWalk k f (l₁ ++ v :: l₂) ↔ IsResWalk k f (l₁ ++ [v]) ∧ IsResWalk k f (v :: l₂) := by
  induction l₁ with
  | nil => simp [IsResWalk]
  | cons a t ih =>
    cases t with
    | nil => simp [IsResWalk]
    | cons b t' =>
      simp only [List.cons_append, IsResWalk] at ih ⊢
      rw [ih, and_assoc]

end BasicFlow

section CycleAndWalkHelpers

private lemma walkEdges_map_fst {α : Type*} (v : α) (a : α) (t : List α) :
    (walkEdges (a :: t ++ [v])).map Prod.fst = a :: t := by
  induction t generalizing a with
  | nil => rfl
  | cons b t' ih =>
    simp only [List.cons_append, walkEdges, List.map_cons]
    exact congrArg (a :: ·) (ih b)

private lemma walkEdges_nodup_of_cycle {α : Type*} {v : α} {l : List α}
    (hnodup : (v :: l).Nodup) : (walkEdges (v :: l ++ [v])).Nodup :=
  List.Nodup.of_map Prod.fst ((walkEdges_map_fst v v l).symm ▸ hnodup)

private lemma walkEdges_in_eq_out_of_cycle {α : Type*} [DecidableEq α] {v : α} {l : List α}
    (x : α) :
    ((walkEdges (v :: l ++ [v])).filter fun e => e.snd = x).length =
      ((walkEdges (v :: l ++ [v])).filter fun e => e.fst = x).length := by
  have hmap_snd : ∀ (a : α) (t : List α), (walkEdges (a :: t ++ [v])).map Prod.snd = t ++ [v] := by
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
  rw [hcount _ Prod.snd, hcount _ Prod.fst, walkEdges_map_fst, hmap_snd]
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

private lemma sum_splitV_eq {n : ℕ} (g : SplitV n → ℤ) :
    (∑ u : SplitV n, g u) =
      g vT + g vS + ((∑ z : Fin n, g (vOut z)) + ∑ z : Fin n, g (vIn z)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type_right, Fintype.sum_bool]
  rfl

private lemma sum_ite_erase_sub {n : ℕ} (x : Fin n) (a b c : Fin n → ℤ) (hax : a x = 0) :
    (∑ z : Fin n, if z = x then (0 : ℤ) else a z + b z - c z) =
      (∑ z : Fin n, a z) + (∑ z ∈ univ.erase x, b z) - ∑ z ∈ univ.erase x, c z := by
  rw [← Finset.add_sum_erase _ _ (mem_univ x), ite_eq_left rfl, zero_add,
    Finset.sum_congr rfl fun z hz => ite_eq_right (Finset.ne_of_mem_erase hz),
    Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.add_sum_erase univ a (mem_univ x), hax, zero_add]

private lemma card_filter_proj_eq {n : ℕ} (E : Finset (SplitV n × SplitV n)) (v : SplitV n)
    (q : SplitV n → SplitV n × SplitV n) (proj : SplitV n × SplitV n → SplitV n)
    (hq : Function.Injective q) (hproj : ∀ u, proj (q u) = v)
    (hsurj : ∀ e, proj e = v → ∃ u, q u = e) :
    ((E.filter fun e => proj e = v).card : ℤ) =
      ∑ u : SplitV n, if q u ∈ E then (1 : ℤ) else 0 := by
  have heq : (E.filter fun e => proj e = v) = (univ.filter fun u => q u ∈ E).image q := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨he, hp⟩
      obtain ⟨u, hu⟩ := hsurj e hp
      exact ⟨u, hu.symm ▸ he, hu⟩
    · rintro ⟨u, hu, he⟩
      exact he ▸ ⟨hu, hproj u⟩
  rw [heq, Finset.card_image_of_injective _ hq, ← Finset.sum_boole]

/-- Augmenting a `SplitFlow` along a simple residual cycle `v :: l ++ [v]` produces a valid
`SplitFlow` whose cost changes by exactly the cycle weight. -/
lemma exists_flow_cost_add_of_simple_cycle {n : ℕ} {lt : Fin n → Fin n → Prop}
    [DecidableRel lt] (hirr : ∀ x, ¬ lt x x) {k : ℕ} (f : SplitFlow n lt)
    {v : SplitV n} {l : List (SplitV n)}
    (hw : IsResWalk k f (v :: l ++ [v])) (hnodup : (v :: l).Nodup) :
    ∃ f' : SplitFlow n lt, f'.cost k = f.cost k + walkWt k f (v :: l ++ [v]) := by
  -- Phase 1: Edge set of the cycle and in-degree = out-degree balance at every vertex.
  let E : Finset (SplitV n × SplitV n) := (walkEdges (v :: l ++ [v])).toFinset
  have hnd : (walkEdges (v :: l ++ [v])).Nodup := walkEdges_nodup_of_cycle hnodup
  have hE_ok : ∀ e ∈ E, (resWt k f e.fst e.snd).isSome := fun e he =>
    resWt_isSome_of_mem_walkEdges hw (List.mem_toFinset.mp he)
  have hindeg_eq_outdeg : ∀ u : SplitV n,
      (E.filter fun e => e.snd = u).card = (E.filter fun e => e.fst = u).card := fun u => by
    have hcard_filt : ∀ p : SplitV n × SplitV n → Bool,
        (E.filter fun e => p e = true).card =
          ((walkEdges (v :: l ++ [v])).filter p).length := fun p => by
      have heq : E.filter (fun e => p e = true) =
          ((walkEdges (v :: l ++ [v])).filter p).toFinset := by
        ext e
        simp [E]
      rw [heq, List.toFinset_card_of_nodup (hnd.filter _)]
    have hL := hcard_filt (fun e => decide (e.snd = u))
    have hR := hcard_filt (fun e => decide (e.fst = u))
    simp only [decide_eq_true_eq] at hL hR
    rw [hL, hR]
    exact walkEdges_in_eq_out_of_cycle u
  let ind (a b : SplitV n) : ℤ := if (a, b) ∈ E then 1 else 0
  have hind_zero : ∀ a b : SplitV n, resWt k f a b = none → ind a b = 0 := fun a b hnone => by
    dsimp only [ind]
    split_ifs with h
    · have hok := hE_ok _ h
      rw [hnone] at hok
      cases hok
    · rfl
  -- Phase 2: Define signed augmented flow entries and verify nonnegativity and capacity bounds.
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
      have h1 : f.fS x = 1 := by
        by_contra hne
        simp [hne] at hok
      omega
    · omega
  have hfT_nn : ∀ x, 0 ≤ fTZ x := fun x => by
    dsimp only [fTZ, ind]
    split_ifs with h1 h2 h2
    · omega
    · omega
    · have hok := hE_ok (vT, vOut x) h2
      simp only [resWt, vOut, vT] at hok
      have h1 : f.fT x = 1 := by
        by_contra hne
        simp [hne] at hok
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
      have hv0 : f.fV x = 0 := by
        by_contra hne
        simp [hne] at hok1
      omega
    · have hok2 := hE_ok (vOut x, vIn x) h2
      simp only [resWt, vIn, vOut, ↓reduceIte] at hok2
      have hv1 : f.fV x = 1 := by
        by_contra hne
        simp [hne] at hok2
      omega
    · omega
  have hfxx : ∀ x : Fin n, f.fE x x = 0 := fun x => by
    by_contra hne
    exact hirr x (f.he_lt x x (Nat.pos_of_ne_zero hne))
  -- Phase 3: Derive signed flow conservation at `vIn x` and `vOut x` from degree balance.
  have hdeg_split : ∀ (u sA sB : SplitV n) (fA fB : Fin n → SplitV n) (x : Fin n),
      (∀ g : SplitV n → ℤ, (∑ w : SplitV n, g w) =
        g sA + g sB + ((∑ z : Fin n, g (fA z)) + ∑ z : Fin n, g (fB z))) →
      ind sB u = 0 → ind u sB = 0 →
      (∀ z, ind (fB z) u = 0) → (∀ z, ind u (fB z) = 0) →
      ind sA u + ind (fA x) u + ∑ z ∈ univ.erase x, ind (fA z) u =
        ind u sA + ind u (fA x) + ∑ z ∈ univ.erase x, ind u (fA z) :=
    fun u sA sB fA fB x hsum hsB1 hsB2 hfB1 hfB2 => by
      have hin : ((E.filter fun e => e.snd = u).card : ℤ) =
          ind sA u + ind (fA x) u + ∑ z ∈ univ.erase x, ind (fA z) u := by
        rw [card_filter_proj_eq E u (fun w => (w, u)) Prod.snd
            (fun _ _ h => (Prod.mk.inj h).left) (fun _ => rfl)
            (fun e he => ⟨e.fst, Prod.ext rfl he.symm⟩),
          hsum (fun w => ind w u), hsB1, Finset.sum_eq_zero fun z _ => hfB1 z,
          ← Finset.add_sum_erase _ _ (mem_univ x)]
        ring
      have hout : ((E.filter fun e => e.fst = u).card : ℤ) =
          ind u sA + ind u (fA x) + ∑ z ∈ univ.erase x, ind u (fA z) := by
        rw [card_filter_proj_eq E u (fun w => (u, w)) Prod.fst
            (fun _ _ h => (Prod.mk.inj h).right) (fun _ => rfl)
            (fun e he => ⟨e.snd, Prod.ext he.symm rfl⟩),
          hsum (fun w => ind u w), hsB2, Finset.sum_eq_zero fun z _ => hfB2 z,
          ← Finset.add_sum_erase _ _ (mem_univ x)]
        ring
      rw [← hin, ← hout, hindeg_eq_outdeg u]
  let fE' (x y : Fin n) : ℕ := if x = y then 0 else (fEZ x y).toNat
  have hcons_in_z : ∀ x : Fin n,
      fSZ x + ∑ z : Fin n, (if z = x then (0 : ℤ) else fEZ z x) = fVZ x := fun x => by
    have heq := hdeg_split (vIn x) vS vT vOut vIn x (fun g => by
        rw [sum_splitV_eq]
        ring)
      (hind_zero vT (vIn x) rfl) (hind_zero (vIn x) vT rfl)
      (fun z => hind_zero (vIn z) (vIn x) rfl) (fun z => hind_zero (vIn x) (vIn z) rfl)
    have hsumE := sum_ite_erase_sub x (fun z => (f.fE z x : ℤ))
      (fun z => ind (vOut z) (vIn x)) (fun z => ind (vIn x) (vOut z)) (by simp [hfxx x])
    have horig : (f.fS x : ℤ) + ∑ z : Fin n, (f.fE z x : ℤ) = (f.fV x : ℤ) := by
      exact_mod_cast f.hcons_in x
    change fSZ x + (∑ z : Fin n, if z = x then (0 : ℤ) else
      (f.fE z x : ℤ) + ind (vOut z) (vIn x) - ind (vIn x) (vOut z)) = fVZ x
    rw [hsumE]
    dsimp only [fSZ, fVZ]
    linarith
  have hcons_out_z : ∀ x : Fin n,
      fTZ x + ∑ y : Fin n, (if x = y then (0 : ℤ) else fEZ x y) = fVZ x := fun x => by
    have heq := hdeg_split (vOut x) vT vS vIn vOut x (fun g => by
        rw [sum_splitV_eq]
        ring)
      (hind_zero vS (vOut x) rfl) (hind_zero (vOut x) vS rfl)
      (fun y => hind_zero (vOut y) (vOut x) rfl) (fun y => hind_zero (vOut x) (vOut y) rfl)
    have hsumE : (∑ y : Fin n, if x = y then (0 : ℤ) else fEZ x y) =
        (∑ y : Fin n, (f.fE x y : ℤ)) + (∑ y ∈ univ.erase x, ind (vOut x) (vIn y)) -
          ∑ y ∈ univ.erase x, ind (vIn y) (vOut x) := by
      simpa only [eq_comm (a := x)] using sum_ite_erase_sub x (fun y => (f.fE x y : ℤ))
        (fun y => ind (vOut x) (vIn y)) (fun y => ind (vIn y) (vOut x)) (by simp [hfxx x])
    have horig : (f.fT x : ℤ) + ∑ y : Fin n, (f.fE x y : ℤ) = (f.fV x : ℤ) := by
      exact_mod_cast f.hcons_out x
    rw [hsumE]
    dsimp only [fTZ, fVZ]
    linarith
  have hfE'_nn : ∀ x y, x ≠ y → 0 ≤ fEZ x y := fun x y hxy => by
    dsimp only [fEZ, ind]
    split_ifs with h1 h2 h2
    · omega
    · omega
    · have hok := hE_ok (vIn y, vOut x) h2
      simp only [resWt, vIn, vOut, Ne.symm hxy, ↓reduceIte] at hok
      have h1 : f.fE x y = 1 := by
        by_contra hne
        simp [hne] at hok
      omega
    · omega
  -- Phase 4: Package the augmented `SplitFlow` and compute its cost delta.
  let f' : SplitFlow n lt :=
    { fS := fun x => (fSZ x).toNat
      fT := fun x => (fTZ x).toNat
      fV := fun x => (fVZ x).toNat
      fE := fE'
      hv_le := fun x => by
        have hv := hfV_bounds x
        omega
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
            by_contra hnotlt
            simp [hnotlt] at hok
      hcons_in := fun x => by
        have hz := hcons_in_z x
        have hcast : ∀ z : Fin n, (fE' z x : ℤ) = if z = x then 0 else fEZ z x := fun z => by
          dsimp only [fE']
          split_ifs with hzx
          · rfl
          · exact Int.toNat_of_nonneg (hfE'_nn z x hzx)
        zify
        simp_rw [hcast, Int.toNat_of_nonneg (hfS_nn x), Int.toNat_of_nonneg (hfV_bounds x).left]
        exact hz
      hcons_out := fun x => by
        have hz := hcons_out_z x
        have hcast : ∀ y : Fin n, (fE' x y : ℤ) = if x = y then 0 else fEZ x y := fun y => by
          dsimp only [fE']
          split_ifs with hxy
          · rfl
          · exact Int.toNat_of_nonneg (hfE'_nn x y hxy)
        zify
        simp_rw [hcast, Int.toNat_of_nonneg (hfT_nn x), Int.toNat_of_nonneg (hfV_bounds x).left]
        exact hz }
  refine ⟨f', ?_⟩
  rw [walkWt_eq_sum_edges, ← List.sum_toFinset _ hnd]
  have hwt_E : ∑ e ∈ E, (resWt k f e.fst e.snd).getD 0 =
      ∑ e : SplitV n × SplitV n, if e ∈ E then (resWt k f e.fst e.snd).getD 0 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext e
    simp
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
    rcases u with b₁ | ⟨x, b₁⟩ <;> rcases w with b₂ | ⟨y, b₂⟩
    · cases b₁ <;> cases b₂ <;> simp [resWt]
    · cases b₁ <;> cases b₂
      · dsimp only [ind, vS, vIn]
        split_ifs <;> simp [resWt]
      · simp [resWt]
      · simp [resWt]
      · by_cases hT1 : f.fT y = 1 <;> split_ifs <;> simp [resWt, hT1]
    · cases b₁ <;> cases b₂
      · dsimp only [ind, vS, vIn]
        split_ifs with h1
        · have hok := hE_ok (vIn x, vS) h1
          simp only [resWt, vIn, vS] at hok
          have hfS1 : f.fS x = 1 := by
            by_contra hne
            simp [hne] at hok
          simp [resWt, hfS1]
        · simp
      · simp [resWt]
      · simp [resWt]
      · simp [resWt]
    · cases b₁ <;> cases b₂
      · simp [resWt]
      · dsimp only [ind, vIn, vOut]
        by_cases hxy : x = y
        · subst hxy
          by_cases h1 : (Sum.inr (x, false), Sum.inr (x, true)) ∈ E
          · have hok := hE_ok (vIn x, vOut x) h1
            simp only [resWt, vIn, vOut, ↓reduceIte] at hok
            have hv0 : f.fV x = 0 := by
              by_contra hne
              simp [hne] at hok
            simp [resWt, hv0, h1]
          · simp [h1]
        · by_cases hE1 : f.fE y x = 1 <;> split_ifs <;> simp [resWt, hxy, hE1]
      · dsimp only [ind, vIn, vOut]
        by_cases hxy : x = y
        · subst hxy
          by_cases h1 : (Sum.inr (x, true), Sum.inr (x, false)) ∈ E
          · have hok := hE_ok (vOut x, vIn x) h1
            simp only [resWt, vIn, vOut, ↓reduceIte] at hok
            have hv1 : f.fV x = 1 := by
              by_contra hne
              simp [hne] at hok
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

/-- Splitting a list at two equal entries `w[i] = w[j]` (`i < j`). -/
private lemma list_split_at_dup {α : Type*} (w : List α) {i j : Fin w.length}
    (hlt : i.val < j.val) (heq : w[i.val] = w[j.val]) :
    w = w.take i.val ++ w[i.val] :: ((w.drop (i.val + 1)).take (j.val - i.val - 1) ++
      w[i.val] :: w.drop (j.val + 1)) := by
  have hi := i.isLt
  have hj := j.isLt
  have hlt' : j.val - i.val - 1 < (w.drop (i.val + 1)).length := by
    rw [List.length_drop]
    omega
  have hget : (w.drop (i.val + 1))[j.val - i.val - 1] = w[i.val] := by
    rw [List.getElem_drop, heq]
    congr 1
    omega
  have hdd : (w.drop (i.val + 1)).drop (j.val - i.val - 1 + 1) = w.drop (j.val + 1) := by
    rw [List.drop_drop]
    congr 1
    omega
  conv_lhs => rw [← List.take_append_drop i.val w, List.drop_eq_getElem_cons hi]
  congr 2
  conv_lhs =>
    rw [← List.take_append_drop (j.val - i.val - 1) (w.drop (i.val + 1)),
      List.drop_eq_getElem_cons hlt', hget, hdd]

/-- Every walk from `u` to `w` in a residual graph with no negative simple cycles can be shortened
to a simple (nodup) walk of weight at most the original walk weight. -/
lemma exists_nodup_walk_le {n : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt] {k : ℕ}
    {f : SplitFlow n lt}
    (hno_neg : ∀ (v : SplitV n) (l : List (SplitV n)),
      IsResWalk k f (v :: l ++ [v]) → (v :: l).Nodup → 0 ≤ walkWt k f (v :: l ++ [v])) :
    ∀ (m : ℕ) (w : List (SplitV n)), w.length ≤ m → IsResWalk k f w →
      ∃ w' : List (SplitV n), w'.Nodup ∧ IsResWalk k f w' ∧
        w'.head? = w.head? ∧ w'.getLast? = w.getLast? ∧ walkWt k f w' ≤ walkWt k f w := by
  intro m
  induction m with
  | zero =>
    intro w hw hok
    cases w with
    | nil => exact absurd hok id
    | cons _ _ => simp at hw
  | succ m ih =>
    intro w hlen hok
    by_cases hnd : w.Nodup
    · exact ⟨w, hnd, hok, rfl, rfl, le_rfl⟩
    · -- Phase 1: Pick a closest repeated pair `(i, j)` with `i < j` and `w[i] = w[j]`.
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
      obtain ⟨i₀, j₀, hlt₀, heq₀⟩ := hex
      have hS_ne : S.Nonempty := ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt₀, heq₀⟩⟩
      obtain ⟨⟨i, j⟩, hij_mem, hij_min⟩ := S.exists_min_image (fun p => p.snd.val - p.fst.val) hS_ne
      obtain ⟨hlt, heq⟩ := (Finset.mem_filter.mp hij_mem).right
      dsimp only at hlt heq
      let v := w[i.val]
      let pref := w.take i.val
      let mid := (w.drop (i.val + 1)).take (j.val - i.val - 1)
      let suff := w.drop (j.val + 1)
      have hw_split : w = pref ++ v :: (mid ++ v :: suff) := list_split_at_dup w hlt heq
      -- Phase 2: Minimality of `j - i` guarantees the extracted subcycle `v :: mid` is simple.
      have hcycle_nd : (v :: mid).Nodup := by
        rw [List.nodup_iff_injective_get]
        intro a b hab
        have hi := i.isLt
        have hj := j.isLt
        have hlm : mid.length = j.val - i.val - 1 := by
          dsimp only [mid]
          rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
        have hidx_lt : ∀ t : Fin (v :: mid).length, i.val + t.val < w.length := fun t => by
          have ht := t.isLt
          simp only [List.length_cons, hlm] at ht
          omega
        have hvm_get : ∀ t : Fin (v :: mid).length, (v :: mid)[t.val] =
            w[i.val + t.val]'(hidx_lt t) := fun ⟨t', ht'⟩ => by
          cases t' with
          | zero => simp [v]
          | succ r =>
            have hr : r < mid.length := by
              simp only [List.length_cons] at ht'
              omega
            simp only [List.getElem_cons_succ, mid, List.getElem_take, List.getElem_drop]
            congr 1
            omega
        change (v :: mid)[a.val] = (v :: mid)[b.val] at hab
        rw [hvm_get a, hvm_get b] at hab
        by_contra hne
        have hcontra : ∀ (x y : Fin (v :: mid).length), x.val < y.val →
            w[i.val + x.val]'(hidx_lt x) = w[i.val + y.val]'(hidx_lt y) → False := by
          intro x y hxy heqxy
          have hx_lt := x.isLt
          have hy_lt := y.isLt
          simp only [List.length_cons, hlm] at hx_lt hy_lt
          let p' : Fin w.length × Fin w.length :=
            (⟨i.val + x.val, by omega⟩, ⟨i.val + y.val, by omega⟩)
          have hp'_lt : p'.fst.val < p'.snd.val := Nat.add_lt_add_left hxy i.val
          have hp'_mem : p' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'_lt, heqxy⟩
          have hmin := hij_min p' hp'_mem
          dsimp only [p'] at hmin
          omega
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt_ab | hgt_ab
        · exact hcontra a b hlt_ab hab
        · exact hcontra b a hgt_ab hab.symm
      -- Phase 3: Excise the nonnegative subcycle and recurse on the strictly shorter walk.
      have hok_split : IsResWalk k f (pref ++ [v]) ∧ IsResWalk k f (v :: mid ++ [v]) ∧
          IsResWalk k f (v :: suff) := by
        rw [hw_split, isResWalk_append] at hok
        have hok2 := hok.right
        rw [← List.cons_append, isResWalk_append] at hok2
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
          rw [walkWt_append k f pref (mid ++ v :: suff) v, ← List.cons_append,
            walkWt_append k f (v :: mid) suff v]
          ring
        have hw2 : walkWt k f w_short = walkWt k f (pref ++ [v]) + walkWt k f (v :: suff) :=
          walkWt_append k f pref suff v
        linarith
      have hshort_len : w_short.length ≤ m := by
        have h1 : w.length = pref.length + 1 + mid.length + 1 + suff.length := by
          conv_lhs => rw [hw_split]
          simp [List.length_append]
          omega
        have h2 : w_short.length = pref.length + 1 + suff.length := by
          simp [w_short, List.length_append]
          omega
        omega
      have hhead : w_short.head? = w.head? := by
        rw [hw_split]
        cases hpf : pref <;> simp [w_short, hpf]
      have hlast : w_short.getLast? = w.getLast? := by
        rw [hw_split]
        dsimp only [w_short]
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        cases hsf : suff with
        | nil =>
          rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        | cons a t =>
          rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      obtain ⟨w', h1, h2, h3, h4, h5⟩ := ih w_short hshort_len hshort_ok
      exact ⟨w', h1, h2, h3.trans hhead, h4.trans hlast, h5.trans hshort_wt⟩

/-- For a strict partial order `R` on a finite type, `R x y` strictly decreases the cardinality of
the strict upper set `{z | R · z}`. -/
lemma card_filter_rel_lt_of_trans {α : Type*} [Fintype α] {R : α → α → Prop}
    [DecidableRel R] (htrans : ∀ a b c, R a b → R b c → R a c) (hirr : ∀ x, ¬ R x x)
    {x y : α} (hxy : R x y) :
    (univ.filter fun z : α => R y z).card < (univ.filter fun z : α => R x z).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨fun z hz => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, htrans x y z hxy (Finset.mem_filter.mp hz).right⟩,
     fun heq => hirr y (Finset.mem_filter.mp
       (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)).right⟩)

/-- From any active vertex `x` (`f.fV x = 1`), `vOut x` is reachable from `vS` by walking backward
from `vT` along active flow arcs. -/
private lemma reach_vOut_of_active {n : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt]
    (htrans : ∀ a b c, lt a b → lt b c → lt a c) (hirr : ∀ x, ¬ lt x x)
    {k : ℕ} (f : SplitFlow n lt) :
    ∀ m : ℕ, ∀ x : Fin n,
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
        have hc := f.hcons_out x
        have hTle := f.fT_le_one x
        omega
      obtain ⟨y, _, hy_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_pos)
      have hy_lt : lt x y := f.he_lt x y (Nat.pos_of_ne_zero hy_pos)
      have hy_eq1 : f.fE x y = 1 := by
        have hle := f.fE_le_one x y
        omega
      have hy_v1 : f.fV y = 1 := by
        have h1 : f.fE x y ≤ ∑ z : Fin n, f.fE z y :=
          Finset.single_le_sum (f := fun z => f.fE z y) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ x)
        have hcons := f.hcons_in y
        have hvle := f.hv_le y
        omega
      have hcard_lt : (univ.filter fun z : Fin n => lt y z).card ≤ m :=
        Nat.le_of_lt_succ ((card_filter_rel_lt_of_trans htrans hirr hy_lt).trans_le hm)
      obtain ⟨w, hw_ok, hw_head, hw_last⟩ := ih y hcard_lt hy_v1
      have hw_ne : w ≠ [] := fun h => by simp [h] at hw_head
      let w' := w.dropLast ++ [vOut y, vIn y, vOut x]
      have hwy : w = w.dropLast ++ [vOut y] := by
        have hlast_eq : w.getLast hw_ne = vOut y := by
          rw [List.getLast?_eq_some_getLast hw_ne, Option.some.injEq] at hw_last
          exact hw_last
        rw [← hlast_eq]
        exact (List.dropLast_append_getLast hw_ne).symm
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

/-- Every vertex of Frank's residual graph is reachable from `vS` by a valid residual walk. -/
lemma exists_resWalk_from_vS {n : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt]
    (htrans : ∀ a b c, lt a b → lt b c → lt a c) (hirr : ∀ x, ¬ lt x x)
    {k : ℕ} (f : SplitFlow n lt) (u : SplitV n) :
    ∃ w : List (SplitV n), IsResWalk k f w ∧ w.head? = some vS ∧ w.getLast? = some u := by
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
      · have hv1 : f.fV x = 1 := by
          have hvle := f.hv_le x
          omega
        exact reach_vOut_of_active htrans hirr f
          (univ.filter fun y : Fin n => lt x y).card x le_rfl hv1

end CycleAndWalkHelpers

end Cslib.Combinatorics.ExtremalSetFamily.SplitDAG
