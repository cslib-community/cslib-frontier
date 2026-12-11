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
potentials satisfy `d vS = d vT = 0` automatically. Reachability from `vS` to any active outgoing
vertex `vOut x` takes two residual edges: `[vS, vT, vOut x]` if `f.fT x = 1`, or
`[vS, vIn y, vOut x]` along any outgoing flow edge `f.fE x y = 1`.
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
    | cons b t' ih => exact congrArg (b :: ·) (ih b)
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

private lemma resWt_vIn_vS_isSome {n k : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt]
    {f : SplitFlow n lt} {x : Fin n} (h : (resWt k f (vIn x) vS).isSome) : f.fS x = 1 := by
  by_contra hne
  simp [resWt, vIn, vS, hne] at h

private lemma resWt_vT_vOut_isSome {n k : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt]
    {f : SplitFlow n lt} {x : Fin n} (h : (resWt k f vT (vOut x)).isSome) : f.fT x = 1 := by
  by_contra hne
  simp [resWt, vT, vOut, hne] at h

private lemma resWt_vIn_vOut_self_isSome {n k : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt]
    {f : SplitFlow n lt} {x : Fin n} (h : (resWt k f (vIn x) (vOut x)).isSome) : f.fV x = 0 := by
  by_contra hne
  simp [resWt, vIn, vOut, hne] at h

private lemma resWt_vOut_vIn_self_isSome {n k : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt]
    {f : SplitFlow n lt} {x : Fin n} (h : (resWt k f (vOut x) (vIn x)).isSome) : f.fV x = 1 := by
  by_contra hne
  simp [resWt, vOut, vIn, hne] at h

private lemma resWt_vIn_vOut_ne_isSome {n k : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt]
    {f : SplitFlow n lt} {x y : Fin n} (hxy : x ≠ y) (h : (resWt k f (vIn y) (vOut x)).isSome) :
    f.fE x y = 1 := by
  by_contra hne
  simp [resWt, vIn, vOut, Ne.symm hxy, hne] at h

private lemma resWt_vOut_vIn_ne_isSome {n k : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt]
    {f : SplitFlow n lt} {x y : Fin n} (hxy : x ≠ y) (h : (resWt k f (vOut x) (vIn y)).isSome) :
    lt x y := by
  by_contra hne
  simp [resWt, vOut, vIn, hxy, hne] at h

private lemma int_add_ite_sub_ite_nonneg {a : ℕ} {p q : Prop} [Decidable p] [Decidable q]
    (hq : q → 1 ≤ a) :
    0 ≤ (a : ℤ) + ((if p then (1 : ℤ) else 0) - if q then 1 else 0) := by
  by_cases hq' : q
  · have := hq hq'
    split_ifs <;> omega
  · split_ifs <;> omega

private lemma sum_splitV_eq {n : ℕ} (g : SplitV n → ℤ) :
    (∑ u : SplitV n, g u) =
      g vT + g vS + ((∑ z : Fin n, g (vOut z)) + ∑ z : Fin n, g (vIn z)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type_right, Fintype.sum_bool]
  rfl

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
  -- Phase 1: Edge set of the cycle and net degree balance `∑ w, net w u = 0` at every vertex.
  let E : Finset (SplitV n × SplitV n) := (walkEdges (v :: l ++ [v])).toFinset
  have hnd : (walkEdges (v :: l ++ [v])).Nodup := walkEdges_nodup_of_cycle hnodup
  have hE_ok : ∀ e ∈ E, (resWt k f e.fst e.snd).isSome := fun e he =>
    resWt_isSome_of_mem_walkEdges hw (List.mem_toFinset.mp he)
  let ind (a b : SplitV n) : ℤ := if (a, b) ∈ E then 1 else 0
  let net (a b : SplitV n) : ℤ := ind a b - ind b a
  have hnet_zero_of_none : ∀ a b : SplitV n,
      resWt k f a b = none → resWt k f b a = none → net a b = 0 := fun a b h1 h2 => by
    have h0 : ∀ u w, resWt k f u w = none → ind u w = 0 := fun u w hnone => by
      dsimp only [ind]
      split_ifs with h
      · have hok := hE_ok _ h
        rw [hnone] at hok
        cases hok
      · rfl
    dsimp only [net]
    rw [h0 a b h1, h0 b a h2, sub_self]
  have hnet_bal : ∀ u : SplitV n, ∑ w : SplitV n, net w u = 0 := fun u => by
    have hcard_filt : ∀ p : SplitV n × SplitV n → Bool,
        (E.filter fun e => p e = true).card = ((walkEdges (v :: l ++ [v])).filter p).length :=
      fun p => by
        have heq : E.filter (fun e => p e = true) =
            ((walkEdges (v :: l ++ [v])).filter p).toFinset := by
          ext e
          simp [E]
        rw [heq, List.toFinset_card_of_nodup (hnd.filter _)]
    have hL := hcard_filt (fun e => decide (e.snd = u))
    have hR := hcard_filt (fun e => decide (e.fst = u))
    simp only [decide_eq_true_eq] at hL hR
    have hin : ((E.filter fun e => e.snd = u).card : ℤ) = ∑ w : SplitV n, ind w u :=
      card_filter_proj_eq E u (fun w => (w, u)) Prod.snd (fun _ _ h => (Prod.mk.inj h).left)
        (fun _ => rfl) (fun e he => ⟨e.fst, Prod.ext rfl he.symm⟩)
    have hout : ((E.filter fun e => e.fst = u).card : ℤ) = ∑ w : SplitV n, ind u w :=
      card_filter_proj_eq E u (fun w => (u, w)) Prod.fst (fun _ _ h => (Prod.mk.inj h).right)
        (fun _ => rfl) (fun e he => ⟨e.snd, Prod.ext he.symm rfl⟩)
    rw [Finset.sum_sub_distrib, ← hin, ← hout, hL, hR, walkEdges_in_eq_out_of_cycle u, sub_self]
  -- Phase 2: Define signed augmented entries and verify bounds and conservation.
  let fSZ (x : Fin n) : ℤ := (f.fS x : ℤ) + net vS (vIn x)
  let fTZ (x : Fin n) : ℤ := (f.fT x : ℤ) + net (vOut x) vT
  let fVZ (x : Fin n) : ℤ := (f.fV x : ℤ) + net (vIn x) (vOut x)
  let fEZ (x y : Fin n) : ℤ := (f.fE x y : ℤ) + net (vOut x) (vIn y)
  have hfS_nn : ∀ x, 0 ≤ fSZ x := fun x =>
    int_add_ite_sub_ite_nonneg fun h => (resWt_vIn_vS_isSome (hE_ok _ h)).ge
  have hfT_nn : ∀ x, 0 ≤ fTZ x := fun x =>
    int_add_ite_sub_ite_nonneg fun h => (resWt_vT_vOut_isSome (hE_ok _ h)).ge
  have hfV_nn : ∀ x, 0 ≤ fVZ x := fun x =>
    int_add_ite_sub_ite_nonneg fun h => (resWt_vOut_vIn_self_isSome (hE_ok _ h)).ge
  have hfV_le : ∀ x, fVZ x ≤ 1 := fun x => by
    have hv := f.hv_le x
    dsimp only [fVZ, net, ind]
    by_cases h1 : (vIn x, vOut x) ∈ E
    · have hv0 := resWt_vIn_vOut_self_isSome (hE_ok _ h1)
      split_ifs <;> omega
    · split_ifs <;> omega
  have hfE_nn : ∀ x y, x ≠ y → 0 ≤ fEZ x y := fun x y hxy =>
    int_add_ite_sub_ite_nonneg fun h => (resWt_vIn_vOut_ne_isSome hxy (hE_ok _ h)).ge
  have hfxx : ∀ x : Fin n, f.fE x x = 0 := fun x => by
    by_contra hne
    exact hirr x (f.he_lt x x (Nat.pos_of_ne_zero hne))
  let fE' (x y : Fin n) : ℕ := if x = y then 0 else (fEZ x y).toNat
  have hcastE : ∀ a b : Fin n, (fE' a b : ℤ) = if a = b then 0 else fEZ a b := fun a b => by
    dsimp only [fE']
    split_ifs with hab
    · rfl
    · exact Int.toNat_of_nonneg (hfE_nn a b hab)
  have hcons_of_net : ∀ (x : Fin n) (aV bV : ℕ) (eV : Fin n → ℕ)
      (sNet : ℤ) (eNet : Fin n → ℤ) (vNet : ℤ),
      aV + ∑ z : Fin n, eV z = bV → eV x = 0 →
      sNet + ∑ z ∈ univ.erase x, eNet z = vNet →
      ((aV : ℤ) + sNet) + ∑ z : Fin n, (if z = x then (0 : ℤ) else (eV z : ℤ) + eNet z) =
        (bV : ℤ) + vNet := fun x aV bV eV sNet eNet vNet horig hx0 hbal => by
    have hsum : (∑ z : Fin n, if z = x then (0 : ℤ) else (eV z : ℤ) + eNet z) =
        (∑ z : Fin n, (eV z : ℤ)) + ∑ z ∈ univ.erase x, eNet z := by
      rw [← Finset.add_sum_erase _ _ (mem_univ x), ite_eq_left rfl, zero_add,
        Finset.sum_congr rfl fun z hz => ite_eq_right (Finset.ne_of_mem_erase hz),
        Finset.sum_add_distrib, ← Finset.add_sum_erase univ (fun z => (eV z : ℤ)) (mem_univ x),
        hx0, Nat.cast_zero, zero_add]
    have horigZ : (aV : ℤ) + ∑ z : Fin n, (eV z : ℤ) = (bV : ℤ) := by exact_mod_cast horig
    linarith
  have hcons_side : ∀ (x : Fin n) (u sA sB : SplitV n) (fA fB : Fin n → SplitV n) (sgn : ℤ),
      (∀ g : SplitV n → ℤ, (∑ w : SplitV n, g w) =
        g sA + g sB + ((∑ z : Fin n, g (fA z)) + ∑ z : Fin n, g (fB z))) →
      resWt k f sB u = none → resWt k f u sB = none →
      (∀ z, resWt k f (fB z) u = none) → (∀ z, resWt k f u (fB z) = none) →
      sgn * net sA u + ∑ z ∈ univ.erase x, sgn * net (fA z) u = -(sgn * net (fA x) u) :=
    fun x u sA sB fA fB sgn hsum hsB1 hsB2 hfB1 hfB2 => by
      have h0 := hnet_bal u
      rw [hsum (fun w => net w u), hnet_zero_of_none sB u hsB1 hsB2,
        Finset.sum_eq_zero fun z _ => hnet_zero_of_none (fB z) u (hfB1 z) (hfB2 z),
        ← Finset.add_sum_erase _ _ (mem_univ x)] at h0
      rw [← Finset.mul_sum]
      have h0' : net sA u + ∑ z ∈ univ.erase x, net (fA z) u = -net (fA x) u := by linarith
      calc sgn * net sA u + sgn * ∑ z ∈ univ.erase x, net (fA z) u
          = sgn * (net sA u + ∑ z ∈ univ.erase x, net (fA z) u) := by ring
        _ = -(sgn * net (fA x) u) := by
          rw [h0']
          ring
  have hnet_swap : ∀ a b : SplitV n, -net a b = net b a := fun a b => by
    dsimp only [net]
    ring
  -- Phase 3: Package `f'` and compute its cost delta.
  let f' : SplitFlow n lt :=
    { fS := fun x => (fSZ x).toNat
      fT := fun x => (fTZ x).toNat
      fV := fun x => (fVZ x).toNat
      fE := fE'
      hv_le := fun x => by
        have hv := hfV_le x
        omega
      he_lt := fun x y hpos => by
        dsimp only [fE'] at hpos
        split_ifs at hpos with hxy
        · omega
        · by_cases hf0 : 0 < f.fE x y
          · exact f.he_lt x y hf0
          · have hmem : (vOut x, vIn y) ∈ E := by
              by_contra hnot
              dsimp only [fEZ, net, ind] at hpos
              simp only [show f.fE x y = 0 by omega, hnot, ↓reduceIte] at hpos
              omega
            exact resWt_vOut_vIn_ne_isSome hxy (hE_ok _ hmem)
      hcons_in := fun x => by
        have hbal := hcons_side x (vIn x) vS vT vOut vIn 1
          (fun g => by
            rw [sum_splitV_eq]
            ring) rfl rfl (fun _ => rfl) (fun _ => rfl)
        simp only [one_mul, hnet_swap] at hbal
        zify
        simp_rw [hcastE, Int.toNat_of_nonneg (hfS_nn x), Int.toNat_of_nonneg (hfV_nn x)]
        exact hcons_of_net x _ _ (fun z => f.fE z x) _ _ _ (f.hcons_in x) (hfxx x) hbal
      hcons_out := fun x => by
        have hbal := hcons_side x (vOut x) vT vS vIn vOut (-1)
          (fun g => by
            rw [sum_splitV_eq]
            ring) rfl rfl (fun _ => rfl) (fun _ => rfl)
        simp only [neg_one_mul, hnet_swap] at hbal
        zify
        simp_rw [hcastE, Int.toNat_of_nonneg (hfT_nn x), Int.toNat_of_nonneg (hfV_nn x),
          eq_comm (a := x)]
        exact hcons_of_net x _ _ (fun y => f.fE x y) _ _ _ (f.hcons_out x) (hfxx x) hbal }
  refine ⟨f', ?_⟩
  have hwt_E : ∑ e ∈ E, (resWt k f e.fst e.snd).getD 0 =
      ∑ e : SplitV n × SplitV n, if e ∈ E then (resWt k f e.fst e.snd).getD 0 else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [walkWt_eq_sum_edges, ← List.sum_toFinset _ hnd, hwt_E, Fintype.sum_prod_type]
  have hterm : ∀ u w : SplitV n,
      (if (u, w) ∈ E then (resWt k f u w).getD 0 else 0) =
        match u, w with
        | Sum.inl false, Sum.inr (x, false) => (k : ℤ) * ind vS (vIn x)
        | Sum.inr (x, false), Sum.inl false => -(k : ℤ) * ind (vIn x) vS
        | Sum.inr (x, false), Sum.inr (y, true) => if x = y then -ind (vIn x) (vOut x) else 0
        | Sum.inr (x, true), Sum.inr (y, false) => if x = y then ind (vOut x) (vIn x) else 0
        | _, _ => 0 := fun u w => by
    rcases u with b₁ | ⟨x, b₁⟩ <;> rcases w with b₂ | ⟨y, b₂⟩
    · cases b₁ <;> cases b₂ <;> simp [resWt]
    · cases b₁ <;> cases b₂
      · dsimp only [ind, vS, vIn]
        split_ifs <;> simp [resWt]
      · simp [resWt]
      · simp [resWt]
      · simp only [resWt]
        split_ifs <;> rfl
    · cases b₁ <;> cases b₂ <;> simp [resWt]
      dsimp only [ind, vIn, vS]
      by_cases h1 : (Sum.inr (x, false), Sum.inl false) ∈ E
      · have hfS1 : f.fS x = 1 := resWt_vIn_vS_isSome (hE_ok _ h1)
        simp [h1, hfS1]
      · simp [h1]
    · cases b₁ <;> cases b₂ <;> simp [resWt]
      · dsimp only [ind, vIn, vOut]
        by_cases hxy : x = y
        · subst hxy
          by_cases h1 : (Sum.inr (x, false), Sum.inr (x, true)) ∈ E
          · have hv0 : f.fV x = 0 := resWt_vIn_vOut_self_isSome (hE_ok _ h1)
            simp [h1, hv0]
          · simp [h1]
        · simp only [hxy, ↓reduceIte]
          split_ifs <;> rfl
      · dsimp only [ind, vIn, vOut]
        by_cases hxy : x = y
        · subst hxy
          by_cases h1 : (Sum.inr (x, true), Sum.inr (x, false)) ∈ E
          · have hv1 : f.fV x = 1 := resWt_vOut_vIn_self_isSome (hE_ok _ h1)
            simp [h1, hv1]
          · simp [h1]
        · simp only [hxy, ↓reduceIte]
          split_ifs <;> rfl
  simp_rw [hterm, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type_right,
    Fintype.sum_bool]
  simp only [Finset.sum_const_zero, add_zero, zero_add, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  dsimp only [SplitFlow.cost, f']
  have hcastS : ∀ x : Fin n, ((fSZ x).toNat : ℤ) = fSZ x := fun x => Int.toNat_of_nonneg (hfS_nn x)
  have hcastV : ∀ x : Fin n, ((fVZ x).toNat : ℤ) = fVZ x := fun x => Int.toNat_of_nonneg (hfV_nn x)
  simp_rw [hcastS, hcastV, fSZ, fVZ, net, Finset.sum_add_distrib, Finset.sum_sub_distrib,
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

/-- Every walk in a residual graph with no negative simple cycles can be shortened to a simple
(nodup) walk with the same endpoints and weight at most the original walk weight. -/
lemma exists_nodup_walk_le {n : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt] {k : ℕ}
    {f : SplitFlow n lt}
    (hno_neg : ∀ (v : SplitV n) (l : List (SplitV n)),
      IsResWalk k f (v :: l ++ [v]) → (v :: l).Nodup → 0 ≤ walkWt k f (v :: l ++ [v]))
    {w : List (SplitV n)} (hok : IsResWalk k f w) :
    ∃ w' : List (SplitV n), w'.Nodup ∧ IsResWalk k f w' ∧
      w'.head? = w.head? ∧ w'.getLast? = w.getLast? ∧ walkWt k f w' ≤ walkWt k f w := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind m ih =>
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
      obtain ⟨⟨i, j⟩, hij_mem, hij_min⟩ :=
        S.exists_min_image (fun p => p.snd.val - p.fst.val)
          ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt₀, heq₀⟩⟩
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
        have hlm : mid.length = j.val - i.val - 1 := by
          dsimp only [mid]
          rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
        have hidx_lt : ∀ t : Fin (v :: mid).length, i.val + t.val < w.length := fun t => by
          have ht := t.isLt
          have hj := j.isLt
          simp only [List.length_cons, hlm] at ht
          omega
        have hvm_get : ∀ t : Fin (v :: mid).length,
            (v :: mid)[t.val] = w[i.val + t.val]'(hidx_lt t) := fun ⟨t', ht'⟩ => by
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
            (⟨i.val + x.val, hidx_lt x⟩, ⟨i.val + y.val, hidx_lt y⟩)
          have hmin := hij_min p'
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.add_lt_add_left hxy i.val, heqxy⟩)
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
        rw [walkWt_append k f pref suff v]
        linarith
      have hshort_len : w_short.length < m := by
        have h1 : w.length = pref.length + 1 + mid.length + 1 + suff.length := by
          conv_lhs => rw [hw_split]
          simp only [List.length_append, List.length_cons]
          omega
        simp only [w_short, List.length_append, List.length_cons]
        omega
      have hhead : w_short.head? = w.head? := by
        rw [hw_split]
        cases hpf : pref <;> simp [w_short, hpf]
      have hlast : w_short.getLast? = w.getLast? := by
        rw [hw_split]
        dsimp only [w_short]
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), ← List.cons_append,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      obtain ⟨w', h1, h2, h3, h4, h5⟩ := ih w_short.length hshort_len hshort_ok rfl
      exact ⟨w', h1, h2, h3.trans hhead, h4.trans hlast, h5.trans hshort_wt⟩

/-- Every vertex of Frank's residual graph is reachable from `vS` by a valid residual walk. -/
lemma exists_resWalk_from_vS {n : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt]
    (hirr : ∀ x, ¬ lt x x) {k : ℕ} (f : SplitFlow n lt) (u : SplitV n) :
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
      · by_cases hfT1 : f.fT x = 1
        · exact ⟨[vS, vT, vOut x],
            ⟨by simp [resWt, vS, vT], by simp [resWt, vT, vOut, hfT1], trivial⟩, rfl, rfl⟩
        · have hsum_ne : ∑ y : Fin n, f.fE x y ≠ 0 := by
            have hc := f.hcons_out x
            have hTle := f.fT_le_one x
            have hvle := f.hv_le x
            omega
          obtain ⟨y, _, hy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
          have hy_eq1 : f.fE x y = 1 := by
            have hle := f.fE_le_one x y
            omega
          have hne : y ≠ x := fun h => hirr x (h ▸ f.he_lt x y (Nat.pos_of_ne_zero hy_ne))
          exact ⟨[vS, vIn y, vOut x],
            ⟨by simp [resWt, vS, vIn], by simp [resWt, vIn, vOut, hne, hy_eq1], trivial⟩, rfl, rfl⟩

end CycleAndWalkHelpers

end Cslib.Combinatorics.ExtremalSetFamily.SplitDAG
