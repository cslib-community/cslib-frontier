/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Memory.Triple
public import CslibFrontier.DataStructure.StateTransition.StepFunction
public import Mathlib.Data.Nat.Log

import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.Foundations.Data.Nat.Fib

/-!
# Holm–de Lichtenberg–Thorup Dynamic Connectivity (Part 1/3): Spec, Arena, and AVL Euler-Tour Trees

This module is Part 1 of 3 in the Word-RAM formalization of Holm, de Lichtenberg, and Thorup's
deterministic fully dynamic undirected graph connectivity algorithm
[HolmDeLichtenbergThorup2001] (with amortized hierarchy accounting following [CLRS2009] and
dynamic connectivity specification conventions following [PatrascuDemaine2006]). Parts 2–3 (#13865)
build the Euler-tour forest, level promotion, and full Word-RAM realization atop the primitives
proved here; this module covers:

1. **Abstract Dynamic Connectivity Specification:** `ConnectivityState`, `ConnectivityOp`,
   `connectivityValid`, computable BFS reachability `reachBool` with soundness/completeness
   (`reachBool_eq_true_iff`), `connectivityStep`, `connectivitySpec`, and `holmSpace`.
2. **Pure AVL Trees & Height/Halving Bounds:** `NodeTree`, height balance `NodeTree.Balanced`,
   Fibonacci size bounds (`NodeTree.ht_le_two_log_add_five`, `NodeTree.ht_le_four_of_size_le_nine`,
   `hlt_binary_halving`, `hlt_level_succ_le_log2`).
3. **Flat Word-RAM Arena & AVL `Memory.Prog` Operations:** `LevelMem`, `OnlyModNodes`, layout
   offsets (`nodeCount`, `levelStride`, `levelBase`, `slotBase`, `edgeBase`), and top-level AVL
   Euler-tour `Memory.Prog` primitives (`findRootP`, `findFlaggedP`, `updateAncestorsP`, `joinP`,
   `splitAtP`, `join2P`).
4. **AVL Tree Verification (`Memory.Triple`):** `findRootP_spec`, `findFlaggedP_spec`,
   `updateAncestorsP_spec`, `joinP_spec`, `splitAtP_spec`, and `join2P_spec`.

## Main definitions

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.ConnectivityState`,
  `ConnectivityOp`, `connectivityValid`, `reachBool`, `connectivityStep`, `connectivitySpec`,
  `holmSpace`: handle-addressed fully dynamic undirected connectivity specification and space
  footprint.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.NodeTree`, `LevelMem`, `OnlyModNodes`:
  augmented AVL Euler-tour tree model, level memory view, and level-scoped framing predicate.

## Main results

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.reachBool_eq_true_iff`: computable BFS
  matches undirected graph reachability.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.NodeTree.ht_le_two_log_add_five`:
  height of every balanced AVL tree is `O(log |T|)`.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.findRootP_spec`, `findFlaggedP_spec`,
  `updateAncestorsP_spec`, `joinP_spec`, `splitAtP_spec`, `join2P_spec`: verified height-linear
  (and hence `O(log n)` for balanced trees via `NodeTree.ht_le_two_log_add_five`) AVL Euler-tour
  primitives over `Memory.Prog` in canonical `Memory.Triple` form.

## References

* [J. Holm, K. de Lichtenberg, and M. Thorup, *Poly-Logarithmic Deterministic Fully-Dynamic
  Algorithms for Connectivity, Minimum Spanning Tree, 2-Edge, and Biconnectivity*, J. ACM
  48(4):723–760, 2001][HolmDeLichtenbergThorup2001]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  3rd ed., MIT Press, 2009][CLRS2009]
* [M. Pătraşcu and E. D. Demaine, *Logarithmic Lower Bounds in the Cell-Probe Model*,
  SIAM J. Comput. 35(4):932–963, 2006][PatrascuDemaine2006]
-/

public section

namespace Cslib.DataStructure.DynamicGraph.HolmConnectivity

open Cslib.WordRAM
open Cslib.DataStructure

/-! ## Part 1: Fully Dynamic Undirected Connectivity Specification -/

/-- Abstract state of a handle-addressed dynamic undirected multigraph on `Fin n` with handle
capacity `mCap`. Self-loops are excluded at insertion (`u ≠ v`). -/
structure ConnectivityState (n mCap : ℕ) where
  /-- Active edge endpoints indexed by edge handle. -/
  edges : Fin mCap → Option (Fin n × Fin n)
  /-- Active edges have distinct endpoints. -/
  irrefl : ∀ eid p, edges eid = some p → p.fst ≠ p.snd

/-- Empty `n`-vertex dynamic graph with all `mCap` edge handles free. -/
@[expose] def ConnectivityState.empty (n mCap : ℕ) : ConnectivityState n mCap where
  edges _ := none
  irrefl _ _ h := nomatch h

/-- Operations of handle-addressed fully dynamic connectivity. -/
inductive ConnectivityOp (n mCap : ℕ) where
  /-- Insert an undirected edge `{u, v}` (`u ≠ v`) at free handle `eid`. -/
  | insertEdge (eid : Fin mCap) (u v : Fin n)
  /-- Delete the active edge at handle `eid`. -/
  | deleteEdge (eid : Fin mCap)
  /-- Test undirected reachability between `u` and `v`. -/
  | connected (u v : Fin n)
  deriving DecidableEq, Repr

/-- Operation result types (`PUnit` for updates, `Bool` reachability answer for `connected`). -/
abbrev ConnectivityOp.Result {n mCap : ℕ} : ConnectivityOp n mCap → Type
  | .insertEdge _ _ _ => PUnit
  | .deleteEdge _ => PUnit
  | .connected _ _ => Bool

instance {n mCap : ℕ} (o : ConnectivityOp n mCap) : Inhabited o.Result :=
  match o with
  | .insertEdge _ _ _ => ⟨PUnit.unit⟩
  | .deleteEdge _ => ⟨PUnit.unit⟩
  | .connected _ _ => ⟨false⟩

/-- Admissibility precondition on `ConnectivityOp`. -/
@[expose] def connectivityValid {n mCap : ℕ} (s : ConnectivityState n mCap) :
    ConnectivityOp n mCap → Prop
  | .insertEdge eid u v => (s.edges eid).isNone ∧ u ≠ v
  | .deleteEdge eid => (s.edges eid).isSome
  | .connected _ _ => True

/-- Single-step undirected adjacency relation of `s`. -/
@[expose] def AdjRel {n mCap : ℕ} (s : ConnectivityState n mCap) (a b : Fin n) : Prop :=
  ∃ eid, s.edges eid = some (a, b) ∨ s.edges eid = some (b, a)

/-- Undirected reachability relation of `s`. -/
@[expose] def ReachRel {n mCap : ℕ} (s : ConnectivityState n mCap) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (AdjRel s) u v

/-- Computable single-step undirected adjacency check on `ConnectivityState n mCap`. -/
@[expose] def adjBool {n mCap : ℕ} (s : ConnectivityState n mCap) (a b : Fin n) : Bool :=
  (List.finRange mCap).any fun eid =>
    s.edges eid == some (a, b) || s.edges eid == some (b, a)

/-- Iterate one BFS frontier expansion `k` times on `Fin n → Bool`. -/
@[expose] def reachIter {n mCap : ℕ} (s : ConnectivityState n mCap) :
    ℕ → (Fin n → Bool) → (Fin n → Bool)
  | 0, vis => vis
  | k + 1, vis =>
      reachIter s k fun b => vis b || (List.finRange n).any fun a => vis a && adjBool s a b

/-- Computable undirected reachability on `ConnectivityState n mCap`. -/
@[expose] def reachBool {n mCap : ℕ} (s : ConnectivityState n mCap) (u v : Fin n) : Bool :=
  reachIter s n (fun x => x == u) v

private theorem adjBool_eq_true_iff {n mCap : ℕ} (s : ConnectivityState n mCap) (a b : Fin n) :
    adjBool s a b = true ↔ AdjRel s a b := by
  simp only [adjBool, AdjRel, List.any_eq_true, List.mem_finRange, true_and,
    Bool.or_eq_true, beq_iff_eq]

private def BoundedWalk {n mCap : ℕ} (s : ConnectivityState n mCap) : ℕ → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | k + 1, u, v => BoundedWalk s k u v ∨ ∃ w, BoundedWalk s k u w ∧ AdjRel s w v

private theorem boundedWalk_head {n mCap : ℕ} {s : ConnectivityState n mCap}
    {k : ℕ} {a w v : Fin n} (hadj : AdjRel s a w) (hwalk : BoundedWalk s k w v) :
    BoundedWalk s (k + 1) a v := by
  induction k generalizing v with
  | zero =>
    cases hwalk
    exact Or.inr ⟨a, rfl, hadj⟩
  | succ m ihm =>
    rcases hwalk with h | ⟨x, hx, hxv⟩
    · exact Or.inl (ihm h)
    · exact Or.inr ⟨x, ihm hx, hxv⟩

private theorem boundedWalk_split_head {n mCap : ℕ} {s : ConnectivityState n mCap}
    {m : ℕ} {x y : Fin n} (h : BoundedWalk s (m + 1) x y) :
    BoundedWalk s m x y ∨ ∃ z, AdjRel s x z ∧ BoundedWalk s m z y := by
  induction m generalizing y with
  | zero =>
    rcases h with rfl | ⟨w, rfl, hadj⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, hadj, rfl⟩
  | succ m ihm =>
    rcases h with h | ⟨w, hw, hwy⟩
    · rcases ihm h with h1 | ⟨z, hxz, hzy⟩
      · exact Or.inl (Or.inl h1)
      · exact Or.inr ⟨z, hxz, Or.inl hzy⟩
    · rcases ihm hw with h1 | ⟨z, hxz, hzw⟩
      · exact Or.inl (Or.inr ⟨w, h1, hwy⟩)
      · exact Or.inr ⟨z, hxz, Or.inr ⟨w, hzw, hwy⟩⟩

private theorem reachIter_eq_true_iff {n mCap : ℕ} (s : ConnectivityState n mCap)
    (k : ℕ) (vis : Fin n → Bool) (v : Fin n) :
    reachIter s k vis v = true ↔ ∃ w, vis w = true ∧ BoundedWalk s k w v := by
  induction k generalizing vis with
  | zero =>
    exact ⟨fun h => ⟨v, h, rfl⟩, fun ⟨_, hw, h⟩ => h ▸ hw⟩
  | succ k ih =>
    simp only [reachIter, ih]
    constructor
    · rintro ⟨w, hw, hwalk⟩
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
        Bool.and_eq_true, adjBool_eq_true_iff] at hw
      rcases hw with hw | ⟨a, ha, hadj⟩
      · exact ⟨w, hw, Or.inl hwalk⟩
      · exact ⟨a, ha, boundedWalk_head hadj hwalk⟩
    · rintro ⟨a, ha, hwalk⟩
      rcases boundedWalk_split_head hwalk with h0 | ⟨z, haz, hzv⟩
      · exact ⟨a, by simp only [Bool.or_eq_true, ha, true_or], h0⟩
      · refine ⟨z, ?_, hzv⟩
        simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
          Bool.and_eq_true, adjBool_eq_true_iff]
        exact Or.inr ⟨a, ha, haz⟩

private theorem boundedWalk_to_reach {n mCap : ℕ} {s : ConnectivityState n mCap}
    {k : ℕ} {u v : Fin n} (h : BoundedWalk s k u v) : ReachRel s u v := by
  induction k generalizing v with
  | zero =>
    cases h
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    rcases h with h | ⟨w, hw, hwv⟩
    · exact ih h
    · exact Relation.ReflTransGen.tail (ih hw) hwv

private theorem boundedWalk_mono {n mCap : ℕ} {s : ConnectivityState n mCap}
    {k m : ℕ} {u v : Fin n} (hkm : k ≤ m) (h : BoundedWalk s k u v) :
    BoundedWalk s m u v := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    exact h
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · exact h
    · exact Or.inl (ih (by omega))

private theorem boundedWalk_of_list {n mCap : ℕ} {s : ConnectivityState n mCap}
    {u v : Fin n} (l : List (Fin n)) (hchain : l.IsChain (AdjRel s))
    (hhead : l.head? = some u) (hlast : l.getLast? = some v) :
    BoundedWalk s (l.length - 1) u v := by
  induction l generalizing u with
  | nil => simp at hhead
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact rfl
    | cons b r =>
      rw [List.isChain_cons_cons] at hchain
      have hlast' : (b :: r).getLast? = some v := by
        simpa only [List.getLast?_cons_cons] using hlast
      have hlen : (a :: b :: r).length - 1 = (b :: r).length - 1 + 1 := by
        simp only [List.length_cons]
        omega
      rw [hlen]
      exact boundedWalk_head hchain.1 (ih hchain.2 rfl hlast')

private theorem exists_nodup_chain_of_reach {n mCap : ℕ} {s : ConnectivityState n mCap}
    {u v : Fin n} (h : ReachRel s u v) :
    ∃ l : List (Fin n), l.Nodup ∧ l.IsChain (AdjRel s) ∧
      l.head? = some u ∧ l.getLast? = some v := by
  induction h with
  | refl => exact ⟨[u], List.nodup_singleton u, List.isChain_singleton u, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨l, hnd, hch, hhd, hlt⟩ := ih
    by_cases hc : c ∈ l
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hc
      have hne : l₁ ++ [c] ≠ [] := by simp
      have hsplit : l₁ ++ c :: l₂ = (l₁ ++ [c]) ++ l₂ := by simp
      rw [hsplit] at hnd hch hhd
      refine ⟨l₁ ++ [c], (List.nodup_append.mp hnd).1, (List.isChain_append.mp hch).1, ?_, by simp⟩
      rwa [List.head?_append_of_ne_nil (l₁ := l₁ ++ [c]) hne] at hhd
    · have hne : l ≠ [] := fun hl => by
        subst hl
        simp at hhd
      refine ⟨l ++ [c], ?_, ?_, ?_, by simp⟩
      · rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton c, fun x hx y hy hxy => ?_⟩
        simp only [List.mem_singleton] at hy
        exact hc (hy ▸ hxy ▸ hx)
      · rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton c, fun y hy z hz => ?_⟩
        rw [List.getLast?_eq_some_getLast hne] at hlt hy
        simp only [Option.mem_def, Option.some.injEq] at hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
        rw [← hy, Option.some.inj hlt, ← hz]
        exact hbc
      · rwa [List.head?_append_of_ne_nil (l₁ := l) hne]

/-- Computable `reachBool s u v` holds iff `u` and `v` are connected by an undirected walk in `s`.
-/
theorem reachBool_eq_true_iff {n mCap : ℕ} (s : ConnectivityState n mCap) (u v : Fin n) :
    reachBool s u v = true ↔ ReachRel s u v := by
  rw [reachBool, reachIter_eq_true_iff]
  constructor
  · rintro ⟨w, hw, hwalk⟩
    simp only [beq_iff_eq] at hw
    subst hw
    exact boundedWalk_to_reach hwalk
  · intro hreach
    obtain ⟨l, hnd, hch, hhd, hlt⟩ := exists_nodup_chain_of_reach hreach
    have hlen : l.length ≤ n := by
      have hcard := List.Nodup.length_le_card hnd
      simpa only [Fintype.card_fin] using hcard
    refine ⟨u, by simp, ?_⟩
    exact boundedWalk_mono (by omega) (boundedWalk_of_list l hch hhd hlt)

/-- Deterministic step function for `connectivitySpec`. -/
@[expose] def connectivityStep {n mCap : ℕ} (s : ConnectivityState n mCap) :
    (o : ConnectivityOp n mCap) → ConnectivityState n mCap × o.Result
  | .insertEdge eid u v =>
      if huv : u ≠ v then
        ({ edges := Function.update s.edges eid (some (u, v))
           irrefl := fun e' p hp => by
             by_cases h : e' = eid
             · subst h
               simp only [Function.update_self, Option.some.injEq] at hp
               exact hp ▸ huv
             · rw [Function.update_of_ne h] at hp
               exact s.irrefl e' p hp }, PUnit.unit)
      else (s, PUnit.unit)
  | .deleteEdge eid =>
      ({ edges := Function.update s.edges eid none
         irrefl := fun e' p hp => by
           by_cases h : e' = eid
           · subst h
             simp only [Function.update_self, reduceCtorEq] at hp
           · rw [Function.update_of_ne h] at hp
             exact s.irrefl e' p hp }, PUnit.unit)
  | .connected u v => (s, reachBool s u v)

/-- Canonical `StateTransitionSpec` for fully dynamic graph connectivity. -/
abbrev connectivitySpec (n mCap : ℕ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn
    (State := ConnectivityState n mCap)
    (Op := ConnectivityOp n mCap)
    (Result := ConnectivityOp.Result)
    connectivityStep connectivityValid

/-- Exact arena footprint `O(mCap + n log n)` words: `(L + 1)` array-backed AVL Euler-tour forests
plus a shared `2 * n`-word tree-edge slot pool and a `10 * mCap`-word edge table inside
`28 * n * (Nat.log 2 n + 1) + 10 * mCap + 32` words. -/
@[expose] def holmSpace (n mCap : ℕ) : ℕ :=
  28 * n * (Nat.log 2 n + 1) + 10 * mCap + 32

/-! ## Part 2: Pure Mathematical AVL Tree, Zipper, and HLT Hierarchy Lemmas -/

/-- Pure binary tree of 1-based Euler-tour node IDs modeling one AVL tree at a fixed level. -/
inductive NodeTree where
  | nil : NodeTree
  | node (id : ℕ) (l r : NodeTree) : NodeTree
  deriving DecidableEq

/-- Root node ID of a `NodeTree`, or `0` for the empty tree. -/
@[expose] def NodeTree.root : NodeTree → ℕ
  | .nil => 0
  | .node x _ _ => x

/-- Inorder sequence of node IDs in a `NodeTree`. -/
@[expose] def NodeTree.inorder : NodeTree → List ℕ
  | .nil => []
  | .node x l r => l.inorder ++ [x] ++ r.inorder

/-- Height of a `NodeTree` (`0` for `.nil`). -/
@[expose] def NodeTree.ht : NodeTree → ℕ
  | .nil => 0
  | .node _ l r => max l.ht r.ht + 1

/-- Total number of nodes in a `NodeTree`. -/
@[expose] def NodeTree.size : NodeTree → ℕ
  | .nil => 0
  | .node _ l r => l.size + 1 + r.size

/-- Count of vertex representative nodes (`1 ≤ x ≤ n`) in a `NodeTree`. -/
@[expose] def NodeTree.vertCount (n : ℕ) : NodeTree → ℕ
  | .nil => 0
  | .node x l r => l.vertCount n + (if 1 ≤ x ∧ x ≤ n then 1 else 0) + r.vertCount n

/-- Bitwise-OR aggregate of per-node flags `own` across all nodes of a `NodeTree`. -/
@[expose] def NodeTree.aggMask (own : ℕ → ℕ) : NodeTree → ℕ
  | .nil => 0
  | .node x l r => l.aggMask own ||| own x ||| r.aggMask own

/-- Standard AVL height-balance invariant (`|h(l) - h(r)| ≤ 1` at every node). -/
@[expose] def NodeTree.Balanced : NodeTree → Prop
  | .nil => True
  | .node _ l r => l.Balanced ∧ r.Balanced ∧ l.ht ≤ r.ht + 1 ∧ r.ht ≤ l.ht + 1

/-- The node count of a `NodeTree` equals the length of its inorder traversal. -/
theorem NodeTree.size_eq_length_inorder (t : NodeTree) :
    t.size = t.inorder.length := by
  induction t with
  | nil => rfl
  | node x l r ihl ihr =>
    simp only [NodeTree.size, NodeTree.inorder, List.length_append, List.length_singleton, ihl, ihr]

/-- Fibonacci lower bound on the size of a balanced AVL `NodeTree`:
`Nat.fib (t.ht + 2) ≤ t.size + 1`. -/
private theorem NodeTree.fib_le_size_add_one :
    ∀ t : NodeTree, t.Balanced → Nat.fib (t.ht + 2) ≤ t.size + 1
  | .nil, _ => by decide
  | .node _ l r, ⟨hlb, hrb, hlr, hrl⟩ => by
    have hl := l.fib_le_size_add_one hlb
    have hr := r.fib_le_size_add_one hrb
    have hstep := Nat.fib_max_add_three_le hlr hrl
    simp only [NodeTree.size]
    change Nat.fib (max l.ht r.ht + 3) ≤ _
    omega

/-- Every balanced AVL `NodeTree` with at most `3 * n` nodes has height at most
`2 * Nat.log 2 n + 5`. -/
theorem NodeTree.ht_le_two_log_add_five {n : ℕ} {t : NodeTree}
    (hb : t.Balanced) (hsz : t.size ≤ 3 * n) :
    t.ht ≤ 2 * Nat.log 2 n + 5 := by
  have hfib : Nat.fib (t.ht + 2) ≤ 3 * n + 1 := (t.fib_le_size_add_one hb).trans (by omega)
  have hlog : t.ht ≤ 2 * Nat.log 2 (3 * n + 1) := Nat.le_two_mul_log_of_fib_le hfib
  cases n with
  | zero =>
    have h1 : Nat.log 2 (3 * 0 + 1) = 0 := by decide
    omega
  | succ m =>
    have hle : 3 * (m + 1) + 1 ≤ (m + 1) * 2 ^ 2 := by omega
    have hlog2 : Nat.log 2 (3 * (m + 1) + 1) ≤ Nat.log 2 (m + 1) + 2 := by
      have h1 := Nat.log_mono_right (b := 2) hle
      have h2 : Nat.log 2 ((m + 1) * 2 ^ 2) = Nat.log 2 (m + 1) + 2 := by
        rw [pow_succ, pow_one, ← Nat.mul_assoc,
          Nat.log_mul_base (by decide) (by omega),
          Nat.log_mul_base (by decide) (by omega)]
      omega
    omega

/-- Any balanced AVL `NodeTree` of size at most `9` has height at most `4`. -/
theorem NodeTree.ht_le_four_of_size_le_nine {t : NodeTree}
    (hb : t.Balanced) (hsz : t.size ≤ 9) : t.ht ≤ 4 := by
  by_contra hgt
  have h7 : 7 ≤ t.ht + 2 := by omega
  have hfib : Nat.fib 7 ≤ t.size + 1 := (Nat.fib_mono h7).trans (t.fib_le_size_add_one hb)
  have h7val : Nat.fib 7 = 13 := by decide
  omega

/-- Binary halving ceiling in HLT: if `2 ^ ℓ * (a + b) ≤ n` and `a ≤ b`, then
`2 ^ (ℓ + 1) * a ≤ n`. -/
theorem hlt_binary_halving {n ℓ a b : ℕ}
    (hsum : 2 ^ ℓ * (a + b) ≤ n) (hle : a ≤ b) :
    2 ^ (ℓ + 1) * a ≤ n := by
  have h1 : 2 ^ (ℓ + 1) * a = 2 ^ ℓ * (a + a) := by
    rw [pow_succ]
    ring
  rw [h1]
  exact (Nat.mul_le_mul_left (2 ^ ℓ) (by omega : a + a ≤ a + b)).trans hsum

/-- Promotion level bound preventing `Nat.sub` underflow: if `2 ^ (ℓ + 1) * s ≤ n` and `0 < s`,
then `ℓ + 1 ≤ Nat.log 2 n`. -/
theorem hlt_level_succ_le_log2 {n ℓ s : ℕ}
    (hcap : 2 ^ (ℓ + 1) * s ≤ n) (hs : 0 < s) :
    ℓ + 1 ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by decide) ((Nat.le_mul_of_pos_right _ hs).trans hcap)

/-- Zipper frame recording one step along the path from a focus subtree to the root. -/
private inductive Side where
  | left
  | right
  deriving DecidableEq

/-- One frame of a binary tree zipper along a root-to-focus path. -/
private structure ZipperFrame where
  /-- Whether the focused subtree is the left or right child of `node`. -/
  side : Side
  /-- Parent node ID at this step. -/
  node : ℕ
  /-- Sibling subtree attached to the other side of `node`. -/
  sibling : NodeTree

/-- Reconstructs the full `NodeTree` by plugging a focused subtree into a zipper context. -/
private def plug : List ZipperFrame → NodeTree → NodeTree
  | [], t => t
  | ⟨.left, x, r⟩ :: ctx, t => plug ctx (.node x t r)
  | ⟨.right, x, l⟩ :: ctx, t => plug ctx (.node x l t)

private theorem plug_inorder (ctx : List ZipperFrame) (t : NodeTree) :
    ∃ pre suf : List ℕ, (plug ctx t).inorder = pre ++ t.inorder ++ suf := by
  induction ctx generalizing t with
  | nil => exact ⟨[], [], by simp [plug]⟩
  | cons f ctx ih =>
    cases f with
    | mk side x sib =>
      cases side with
      | left =>
        obtain ⟨pre, suf, h⟩ := ih (.node x t sib)
        refine ⟨pre, [x] ++ sib.inorder ++ suf, ?_⟩
        simpa only [plug, NodeTree.inorder, List.append_assoc] using h
      | right =>
        obtain ⟨pre, suf, h⟩ := ih (.node x sib t)
        refine ⟨pre ++ sib.inorder ++ [x], suf, ?_⟩
        simpa only [plug, NodeTree.inorder, List.append_assoc] using h

private theorem plug_append (c₁ c₂ : List ZipperFrame) (t : NodeTree) :
    plug (c₁ ++ c₂) t = plug c₂ (plug c₁ t) := by
  induction c₁ generalizing t with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | mk s z sib => cases s <;> simpa only [List.cons_append, plug] using ih _

private theorem exists_zipper_of_mem_inorder {t : NodeTree} {x : ℕ} (hx : x ∈ t.inorder) :
    ∃ ctx l r, plug ctx (.node x l r) = t := by
  induction t with
  | nil => simp [NodeTree.inorder] at hx
  | node y l r ihl ihr =>
    simp only [NodeTree.inorder, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hl | rfl) | hr
    · obtain ⟨ctx, lx, rx, h⟩ := ihl hl
      exact ⟨ctx ++ [⟨.left, y, r⟩], lx, rx, by rw [plug_append, h]; rfl⟩
    · exact ⟨[], l, r, rfl⟩
    · obtain ⟨ctx, lx, rx, h⟩ := ihr hr
      exact ⟨ctx ++ [⟨.right, y, l⟩], lx, rx, by rw [plug_append, h]; rfl⟩

private theorem length_add_ht_le_plug_ht (ctx : List ZipperFrame) (t : NodeTree) :
    ctx.length + t.ht ≤ (plug ctx t).ht := by
  induction ctx generalizing t with
  | nil => simp [plug]
  | cons f ctx ih =>
    cases f with
    | mk s x sib =>
      cases s with
      | left =>
        have h := ih (.node x t sib)
        simp only [List.length_cons, plug, NodeTree.ht] at h ⊢
        omega
      | right =>
        have h := ih (.node x sib t)
        simp only [List.length_cons, plug, NodeTree.ht] at h ⊢
        omega


/-! ## Part 3: Memory Arena Layout, `LevelMem`, and HLT `Memory.Prog` Implementation -/

open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM

/-- Number of node slots per level (`3 * n + 1`, with `0` = NIL). -/
@[expose] def nodeCount (n : ℕ) : ℕ := 3 * n + 1

/-- Words per level (`7 * (3 * n + 1) + n = 22 * n + 7`). -/
@[expose] def levelStride (n : ℕ) : ℕ := 22 * n + 7

/-- Starting address of level `ℓ`'s array block. -/
@[expose] def levelBase (base n ℓ : ℕ) : ℕ := base + 16 + ℓ * levelStride n

/-- Starting address of the global `2 * n`-word tree-slot pool (`freeStack` and `slotToEid`). -/
@[expose] def slotBase (base n : ℕ) : ℕ := base + 16 + (Nat.log 2 n + 1) * levelStride n

/-- Starting address of the `10 * mCap`-word edge metadata table. -/
@[expose] def edgeBase (base n : ℕ) : ℕ := slotBase base n + 2 * n

theorem edgeBase_add_edges_le_space {n mCap base : ℕ} :
    edgeBase base n + 10 * mCap ≤ base + holmSpace n mCap := by
  unfold edgeBase slotBase levelStride holmSpace
  set L := Nat.log 2 n
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · have hL : L = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hlt)
    rw [hL]
    omega
  · have h2 : (L + 1) * (22 * n + 7) ≤ (L + 1) * (26 * n) :=
      Nat.mul_le_mul_left (L + 1) (by omega)
    have h3 : 2 * n ≤ (L + 1) * (2 * n) := Nat.le_mul_of_pos_left _ (Nat.succ_pos L)
    have h4 : (L + 1) * (26 * n) + (L + 1) * (2 * n) = 28 * n * (L + 1) := by
      rw [← Nat.mul_add, Nat.mul_comm]
      have : 26 * n + 2 * n = 28 * n := by omega
      rw [this]
    omega

/-- Every level `ℓ ≤ Nat.log 2 n` fits strictly before `slotBase base n`. -/
theorem level_end_le_slotBase {n base ℓ : ℕ} (hℓ : ℓ ≤ Nat.log 2 n) :
    levelBase base n ℓ + levelStride n ≤ slotBase base n := by
  unfold levelBase slotBase
  have h1 : (ℓ + 1) * levelStride n ≤ (Nat.log 2 n + 1) * levelStride n :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Every node field offset `k * nodeCount n + i` (`k < 7`, `i < nodeCount n`) fits in
`levelStride n`. -/
theorem field_addr_lt_levelStride {n k i : ℕ} (hk : k < 7) (hi : i < nodeCount n) :
    k * nodeCount n + i < levelStride n := by
  have h7 : k * nodeCount n + i < 7 * nodeCount n :=
    (Nat.add_lt_add_left hi _).trans_le ((Nat.succ_mul k _).symm ▸ Nat.mul_le_mul_right _ hk)
  dsimp only [nodeCount, levelStride] at h7 ⊢
  omega

/-- Every non-tree adjacency list head offset `7 * nodeCount n + v` (`v < n`) fits in
`levelStride n`. -/
theorem ntHead_addr_lt_levelStride {n v : ℕ} (hv : v < n) :
    7 * nodeCount n + v < levelStride n := by
  dsimp only [nodeCount, levelStride]
  omega

private theorem field_addr_inj {base n ℓ k₁ k₂ i₁ i₂ : ℕ}
    (hi₁ : i₁ < nodeCount n) (hi₂ : i₂ < nodeCount n)
    (heq : levelBase base n ℓ + k₁ * nodeCount n + i₁ =
           levelBase base n ℓ + k₂ * nodeCount n + i₂) :
    k₁ = k₂ ∧ i₁ = i₂ := by
  rw [Nat.add_assoc, Nat.add_assoc] at heq
  have h := Nat.add_left_cancel heq
  have hk : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have := (Nat.add_lt_add_left hi₁ _).trans_le
        ((Nat.succ_mul k₁ _).symm ▸ Nat.mul_le_mul_right _ hlt)
      omega
    · rfl
    · have := (Nat.add_lt_add_left hi₂ _).trans_le
        ((Nat.succ_mul k₂ _).symm ▸ Nat.mul_le_mul_right _ hgt)
      omega
  subst hk
  exact ⟨rfl, Nat.add_left_cancel h⟩

/-- Projection of level `ℓ`'s arrays from raw RAM memory `mem : ℕ → ℕ`. -/
structure LevelMem (n : ℕ) where
  /-- Left child pointer array (`0` for nil). -/
  left : ℕ → ℕ
  /-- Right child pointer array (`0` for nil). -/
  right : ℕ → ℕ
  /-- Parent pointer array (`0` for root). -/
  parent : ℕ → ℕ
  /-- Cached subtree height array. -/
  height : ℕ → ℕ
  /-- Cached subtree vertex-representative count array. -/
  sz : ℕ → ℕ
  /-- Cached bitwise-OR subtree flag mask array. -/
  mask : ℕ → ℕ
  /-- Per-node flag bits (`bit 0` = level-`ℓ` tree edge, `bit 1` = incident non-tree edge). -/
  ownMask : ℕ → ℕ
  /-- Head pointer of each vertex's doubly-linked level-`ℓ` non-tree half-edge list. -/
  ntHead : ℕ → ℕ

/-- Projects raw Word-RAM memory `mem` onto the level-`ℓ` `LevelMem` arrays. -/
@[expose] def LevelMem.ofMem (n base ℓ : ℕ) (mem : ℕ → ℕ) : LevelMem n where
  left i := if i < nodeCount n then mem (levelBase base n ℓ + i) else 0
  right i := if i < nodeCount n then mem (levelBase base n ℓ + nodeCount n + i) else 0
  parent i := if i < nodeCount n then mem (levelBase base n ℓ + 2 * nodeCount n + i) else 0
  height i := if i < nodeCount n then mem (levelBase base n ℓ + 3 * nodeCount n + i) else 0
  sz i := if i < nodeCount n then mem (levelBase base n ℓ + 4 * nodeCount n + i) else 0
  mask i := if i < nodeCount n then mem (levelBase base n ℓ + 5 * nodeCount n + i) else 0
  ownMask i := if i < nodeCount n then mem (levelBase base n ℓ + 6 * nodeCount n + i) else 0
  ntHead v := if v < n then mem (levelBase base n ℓ + 7 * nodeCount n + v) else 0

/-- Updates field `k ∈ {0, …, 6}` at node index `i` of a `LevelMem` to value `v`. -/
@[expose] def LevelMem.setF {n : ℕ} (M : LevelMem n) (k i v : ℕ) : LevelMem n where
  left j := if k = 0 ∧ j = i then v else M.left j
  right j := if k = 1 ∧ j = i then v else M.right j
  parent j := if k = 2 ∧ j = i then v else M.parent j
  height j := if k = 3 ∧ j = i then v else M.height j
  sz j := if k = 4 ∧ j = i then v else M.sz j
  mask j := if k = 5 ∧ j = i then v else M.mask j
  ownMask j := if k = 6 ∧ j = i then v else M.ownMask j
  ntHead := M.ntHead

/-- Sentinel invariant stating that slot `0` stores `0` in all seven node-field arrays. -/
structure LevelMem.NilZero {n : ℕ} (M : LevelMem n) : Prop where
  left0 : M.left 0 = 0
  right0 : M.right 0 = 0
  parent0 : M.parent 0 = 0
  height0 : M.height 0 = 0
  sz0 : M.sz 0 = 0
  mask0 : M.mask 0 = 0
  ownMask0 : M.ownMask 0 = 0

/-- Faithfulness relation stating that pure `NodeTree` matches level memory `M` with parent
`par`. -/
@[expose] def NodeTree.Matches (n : ℕ) (M : LevelMem n) (par : ℕ) : NodeTree → Prop
  | .nil => True
  | .node x l r =>
      1 ≤ x ∧ x ≤ 3 * n ∧
      M.left x = l.root ∧ M.right x = r.root ∧ M.parent x = par ∧
      M.height x = (NodeTree.node x l r).ht ∧
      M.sz x = (NodeTree.node x l r).vertCount n ∧
      M.mask x = (NodeTree.node x l r).aggMask M.ownMask ∧
      l.Matches n M x ∧ r.Matches n M x

/-- Updating field `k < 7` of node `i < nodeCount n` at level `ℓ` updates only that single field in
`LevelMem.ofMem`. -/
theorem LevelMem.ofMem_update_field {n base ℓ k i v : ℕ} {mem : ℕ → ℕ}
    (hk : k < 7) (hi : i < nodeCount n) :
    LevelMem.ofMem n base ℓ (Function.update mem (levelBase base n ℓ + k * nodeCount n + i) v) =
      (LevelMem.ofMem n base ℓ mem).setF k i v := by
  have hcell : ∀ k' < 7, ∀ j,
      (if j < nodeCount n then
        Function.update mem (levelBase base n ℓ + k * nodeCount n + i) v
          (levelBase base n ℓ + k' * nodeCount n + j) else 0) =
      if k = k' ∧ j = i then v
      else (if j < nodeCount n then mem (levelBase base n ℓ + k' * nodeCount n + j) else 0) := by
    intro k' _ j
    by_cases hj : j < nodeCount n
    · simp only [hj, ↓reduceIte]
      by_cases heq : k = k' ∧ j = i
      · obtain ⟨rfl, rfl⟩ := heq; simp only [and_self, ↓reduceIte, Function.update_self]
      · simp only [heq, ↓reduceIte]
        rw [Function.update_of_ne]
        intro haddr; obtain ⟨h1, h2⟩ := field_addr_inj hj hi haddr; exact heq ⟨h1.symm, h2⟩
    · simp only [hj, ↓reduceIte, show ¬(k = k' ∧ j = i) from fun ⟨_, h⟩ => hj (h ▸ hi)]
  simp only [LevelMem.ofMem, LevelMem.setF, LevelMem.mk.injEq]
  refine ⟨funext fun j => by simpa only [Nat.zero_mul, Nat.add_zero] using hcell 0 (by decide) j,
    funext fun j => by simpa only [Nat.one_mul] using hcell 1 (by decide) j,
    funext fun j => hcell 2 (by decide) j, funext fun j => hcell 3 (by decide) j,
    funext fun j => hcell 4 (by decide) j, funext fun j => hcell 5 (by decide) j,
    funext fun j => hcell 6 (by decide) j, funext fun u => ?_⟩
  split_ifs with hu
  · rw [Function.update_of_ne]
    have h7 : k * nodeCount n + i < 7 * nodeCount n :=
      (Nat.add_lt_add_left hi _).trans_le ((Nat.succ_mul k _).symm ▸ Nat.mul_le_mul_right _ hk)
    omega
  · rfl

/-! ### High-level `Memory.Prog` AVL Euler-tour & HLT Operations -/

/-- `recomputeNodeP ![lb, nodeN, n, id]`: updates `height`, `sz`, and `mask` of `id`. -/
private def recomputeNodeP (d : Fin 4 → ℕ) : Memory.Prog Unit := do
  let l ← Memory.read (d 0 + d 3)
  let r ← Memory.read (d 0 + d 1 + d 3)
  let hL ← Memory.read (d 0 + 3 * d 1 + l)
  let hR ← Memory.read (d 0 + 3 * d 1 + r)
  let sL ← Memory.read (d 0 + 4 * d 1 + l)
  let sR ← Memory.read (d 0 + 4 * d 1 + r)
  let mL ← Memory.read (d 0 + 5 * d 1 + l)
  let mR ← Memory.read (d 0 + 5 * d 1 + r)
  let ow ← Memory.read (d 0 + 6 * d 1 + d 3)
  Memory.write (d 0 + 3 * d 1 + d 3) ((if hL < hR then hR else hL) + 1)
  Memory.write (d 0 + 4 * d 1 + d 3) (if d 2 < d 3 then sL + sR else sL + sR + 1)
  Memory.write (d 0 + 5 * d 1 + d 3) ((mL ||| mR) ||| ow)

/-- Pointer-rewiring prefix shared by `rotLeftP` (`aF = 0, bF = 1`) and `rotRightP`
(`aF = 1, bF = 0`). -/
private def rotPreP (aF bF : ℕ) (d : Fin 4 → ℕ) : Memory.Prog ℕ := do
  let y ← Memory.read (d 0 + bF * d 1 + d 3)
  let b ← Memory.read (d 0 + aF * d 1 + y)
  let p ← Memory.read (d 0 + 2 * d 1 + d 3)
  Memory.write (d 0 + bF * d 1 + d 3) b
  if 0 < b then Memory.write (d 0 + 2 * d 1 + b) (d 3) else pure ()
  Memory.write (d 0 + aF * d 1 + y) (d 3)
  Memory.write (d 0 + 2 * d 1 + d 3) y
  Memory.write (d 0 + 2 * d 1 + y) p
  if 0 < p then do
    let pL ← Memory.read (d 0 + p)
    if pL = d 3 then Memory.write (d 0 + p) y else Memory.write (d 0 + d 1 + p) y
  else pure ()
  pure y

/-- `rotLeftP ![lb, nodeN, n, id]`: single left rotation at `id`, returning new root `y`. -/
private def rotLeftP (d : Fin 4 → ℕ) : Memory.Prog ℕ := do
  let y ← rotPreP 0 1 d
  recomputeNodeP ![d 0, d 1, d 2, d 3]
  recomputeNodeP ![d 0, d 1, d 2, y]
  pure y

/-- `rotRightP ![lb, nodeN, n, id]`: single right rotation at `id`, returning new root `y`. -/
private def rotRightP (d : Fin 4 → ℕ) : Memory.Prog ℕ := do
  let y ← rotPreP 1 0 d
  recomputeNodeP ![d 0, d 1, d 2, d 3]
  recomputeNodeP ![d 0, d 1, d 2, y]
  pure y

/-- `rebalanceP ![lb, nodeN, n, id]`: local AVL rebalance at `id`, returning new subtree root. -/
private def rebalanceP (d : Fin 4 → ℕ) : Memory.Prog ℕ := do
  recomputeNodeP d
  let l ← Memory.read (d 0 + d 3)
  let r ← Memory.read (d 0 + d 1 + d 3)
  let hL ← Memory.read (d 0 + 3 * d 1 + l)
  let hR ← Memory.read (d 0 + 3 * d 1 + r)
  if hL + 1 < hR then do
    let rL ← Memory.read (d 0 + r)
    let rR ← Memory.read (d 0 + d 1 + r)
    let hrL ← Memory.read (d 0 + 3 * d 1 + rL)
    let hrR ← Memory.read (d 0 + 3 * d 1 + rR)
    if hrR < hrL then do
      let _ ← rotRightP ![d 0, d 1, d 2, r]
      rotLeftP d
    else rotLeftP d
  else if hR + 1 < hL then do
    let lL ← Memory.read (d 0 + l)
    let lR ← Memory.read (d 0 + d 1 + l)
    let hlL ← Memory.read (d 0 + 3 * d 1 + lL)
    let hlR ← Memory.read (d 0 + 3 * d 1 + lR)
    if hlL < hlR then do
      let _ ← rotLeftP ![d 0, d 1, d 2, l]
      rotRightP d
    else rotRightP d
  else pure (d 3)

/-- One parent-pointer hop for `findRootP`. -/
private def findRootStepP (d : (Fin 4 → ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (env, (_, p)) := d
  do
  let gp ← Memory.read (env 0 + 2 * env 1 + p)
  pure (p, gp)

/-- `findRootP ![lb, nodeN, n, x]`: read-only parent walk returning the root of `x`'s tree. -/
def findRootP (d : Fin 4 → ℕ) : Memory.Prog ℕ := do
  let p ← Memory.read (d 0 + 2 * d 1 + d 3)
  let res ← boundedWhile (fun _ st => 0 < st.2) findRootStepP d (3 * d 2 + 1) (d 3, p)
  pure res.1

/-- One descent step for `findFlaggedP` (`d.1 = ![lb, nodeN, n, root, bit]`, state `(cur, active)`).
-/
private def findFlaggedStepP (d : (Fin 5 → ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (env, (cur, _)) := d
  do
  let l ← Memory.read (env 0 + cur)
  let mL ← Memory.read (env 0 + 5 * env 1 + l)
  if 0 < (mL &&& env 4) then pure (l, 1)
  else do
    let ow ← Memory.read (env 0 + 6 * env 1 + cur)
    if 0 < (ow &&& env 4) then pure (cur, 0)
    else do
      let r ← Memory.read (env 0 + env 1 + cur)
      pure (r, 1)

/-- `findFlaggedP ![lb, nodeN, n, root, bit]`: read-only descent to a node with `bit` set in
`ownMask`. -/
def findFlaggedP (d : Fin 5 → ℕ) : Memory.Prog ℕ := do
  let res ← boundedWhile (fun _ st => 0 < st.2) findFlaggedStepP d (3 * d 2 + 1) (d 3, 1)
  pure res.1

/-- One mask-refresh step for `updateAncestorsP`. -/
private def updateAncStepP (d : (Fin 4 → ℕ) × ℕ) : Memory.Prog ℕ := do
  let l ← Memory.read (d.1 0 + d.2)
  let r ← Memory.read (d.1 0 + d.1 1 + d.2)
  let mL ← Memory.read (d.1 0 + 5 * d.1 1 + l)
  let mR ← Memory.read (d.1 0 + 5 * d.1 1 + r)
  let ow ← Memory.read (d.1 0 + 6 * d.1 1 + d.2)
  Memory.write (d.1 0 + 5 * d.1 1 + d.2) ((mL ||| mR) ||| ow)
  Memory.read (d.1 0 + 2 * d.1 1 + d.2)

/-- `updateAncestorsP ![lb, nodeN, n, id]`: walks up from `id` refreshing `mask`. -/
def updateAncestorsP (d : Fin 4 → ℕ) : Memory.Prog Unit := do
  let _ ← boundedWhile (fun _ cur => 0 < cur) updateAncStepP d (3 * d 2 + 1) (d 3)
  pure ()

/-- Right-spine descent step for `joinP` (`d.1 = (lb, nodeN, n, hTarget)`, state `(c, p, hc)`). -/
private def joinDescRStepP (d : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) :=
  let ((lb, nodeN, _, _), (cur, _, _)) := d
  do
  let nxt ← Memory.read (lb + nodeN + cur)
  let hn ← Memory.read (lb + 3 * nodeN + nxt)
  pure (nxt, cur, hn)

/-- Left-spine descent step for `joinP` (`d.1 = (lb, nodeN, n, hTarget)`, state `(c, p, hc)`). -/
private def joinDescLStepP (d : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) :=
  let ((lb, nodeN, _, _), (cur, _, _)) := d
  do
  let nxt ← Memory.read (lb + cur)
  let hn ← Memory.read (lb + 3 * nodeN + nxt)
  pure (nxt, cur, hn)

/-- Rebalancing ascent step for `joinP` (`d.1 = ![lb, nodeN, n]`, state `(cur, lastRoot)`). -/
private def joinAscStepP (d : (Fin 3 → ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (env, (cur, _)) := d
  do
  let nr ← rebalanceP ![env 0, env 1, env 2, cur]
  let gp ← Memory.read (env 0 + 2 * env 1 + nr)
  pure (gp, nr)

/-- Splice helper shared by all 3 branches of `joinP`: links `m`'s children `(L, R)` and parent
`par`, updates child parent pointers, and recomputes `m`'s metadata. -/
private def joinLinkBlockP (d : Fin 7 → ℕ) : Memory.Prog Unit := do
  Memory.write (d 0 + d 4) (d 3)
  Memory.write (d 0 + d 1 + d 4) (d 5)
  Memory.write (d 0 + 2 * d 1 + d 4) (d 6)
  let _ ← (if 0 < d 3 then Memory.write (d 0 + 2 * d 1 + d 3) (d 4) else pure ())
  let _ ← (if 0 < d 5 then Memory.write (d 0 + 2 * d 1 + d 5) (d 4) else pure ())
  recomputeNodeP ![d 0, d 1, d 2, d 4]

/-- `joinP ![lb, nodeN, n, A, m, B]`: joins balanced AVL trees `A` and `B` around isolated node `m`,
returning the new balanced root in `O(1 + |h(A) - h(B)|)` memory operations. -/
def joinP (d : Fin 6 → ℕ) : Memory.Prog ℕ := do
  let hA ← Memory.read (d 0 + 3 * d 1 + d 3)
  let hB ← Memory.read (d 0 + 3 * d 1 + d 5)
  if hB + 1 < hA then do
    let desc ← boundedWhile (fun (_, _, _, hT) (_, _, hc) => hT < hc) joinDescRStepP
      (d 0, d 1, d 2, hB + 1) (3 * d 2 + 1) (d 3, 0, hA)
    let (c, p, _) := desc
    joinLinkBlockP ![d 0, d 1, d 2, c, d 4, d 5, p]
    Memory.write (d 0 + d 1 + p) (d 4)
    let asc ← boundedWhile (fun _ st => 0 < st.1) joinAscStepP
      ![d 0, d 1, d 2] (3 * d 2 + 1) (p, p)
    pure asc.2
  else if hA + 1 < hB then do
    let desc ← boundedWhile (fun (_, _, _, hT) (_, _, hc) => hT < hc) joinDescLStepP
      (d 0, d 1, d 2, hA + 1) (3 * d 2 + 1) (d 5, 0, hB)
    let (c, p, _) := desc
    joinLinkBlockP ![d 0, d 1, d 2, d 3, d 4, c, p]
    Memory.write (d 0 + p) (d 4)
    let asc ← boundedWhile (fun _ st => 0 < st.1) joinAscStepP
      ![d 0, d 1, d 2] (3 * d 2 + 1) (p, p)
    pure asc.2
  else do
    joinLinkBlockP ![d 0, d 1, d 2, d 3, d 4, d 5, 0]
    pure (d 4)

/-- Bottom-up split step (`d.1 = ![lb, nodeN, n]`, state `(L, R, cur, p)`). -/
private def splitAtStepP (d : (Fin 3 → ℕ) × (ℕ × ℕ × ℕ × ℕ)) :
    Memory.Prog (ℕ × ℕ × ℕ × ℕ) :=
  let (env, (sL, sR, cur, p)) := d
  do
  let gp ← Memory.read (env 0 + 2 * env 1 + p)
  let pL ← Memory.read (env 0 + p)
  let pR ← Memory.read (env 0 + env 1 + p)
  Memory.write (env 0 + p) 0
  Memory.write (env 0 + env 1 + p) 0
  Memory.write (env 0 + 2 * env 1 + p) 0
  if cur = pR then do
    let _ ← (if 0 < pL then Memory.write (env 0 + 2 * env 1 + pL) 0 else pure ())
    let l' ← joinP ![env 0, env 1, env 2, pL, p, sL]
    pure (l', sR, p, gp)
  else do
    let _ ← (if 0 < pR then Memory.write (env 0 + 2 * env 1 + pR) 0 else pure ())
    let r' ← joinP ![env 0, env 1, env 2, sR, p, pR]
    pure (sL, r', p, gp)

/-- `splitAtP ![lb, nodeN, n, x]`: isolates `x` and splits its AVL tree into `(L, R)` in
`O(h)` memory operations via telescoping `joinP`. -/
def splitAtP (d : Fin 4 → ℕ) : Memory.Prog (ℕ × ℕ) := do
  let l ← Memory.read (d 0 + d 3)
  let r ← Memory.read (d 0 + d 1 + d 3)
  let p ← Memory.read (d 0 + 2 * d 1 + d 3)
  let _ ← (if 0 < l then Memory.write (d 0 + 2 * d 1 + l) 0 else pure ())
  let _ ← (if 0 < r then Memory.write (d 0 + 2 * d 1 + r) 0 else pure ())
  Memory.write (d 0 + d 3) 0
  Memory.write (d 0 + d 1 + d 3) 0
  Memory.write (d 0 + 2 * d 1 + d 3) 0
  let res ← boundedWhile (fun _ (_, _, _, p) => 0 < p) splitAtStepP
    ![d 0, d 1, d 2] (3 * d 2 + 1) (l, r, d 3, p)
  let (resL, resR, _, _) := res
  pure (resL, resR)

/-- Rightmost-node walk step for `join2P`. -/
private def rightmostStepP (d : (Fin 3 → ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (env, (_, cur)) := d
  do
  let rr ← Memory.read (env 0 + env 1 + cur)
  pure (cur, rr)

/-- `join2P ![lb, nodeN, n, A, B]`: joins balanced AVL trees `A` and `B` without a middle node. -/
def join2P (d : Fin 5 → ℕ) : Memory.Prog ℕ := do
  if d 3 = 0 then pure (d 4)
  else if d 4 = 0 then pure (d 3)
  else do
    let r0 ← Memory.read (d 0 + d 1 + d 3)
    let rm ← boundedWhile (fun _ st => 0 < st.2) rightmostStepP
      ![d 0, d 1, d 2] (3 * d 2 + 1) (d 3, r0)
    let sp ← splitAtP ![d 0, d 1, d 2, rm.1]
    joinP ![d 0, d 1, d 2, sp.1, rm.1, d 4]

/-! ## Part 4: Pure `Memory.State` Verification of AVL Operations, Euler-Tour Forests & HLT -/

/-- A non-empty `NodeTree` has duplicate-free inorder traversal iff its root is absent from both
subtrees and the subtrees are duplicate-free and disjoint. -/
private theorem NodeTree.nodup_node_iff {id : ℕ} {l r : NodeTree} :
    (NodeTree.node id l r).inorder.Nodup ↔
      id ∉ l.inorder ∧ id ∉ r.inorder ∧ l.inorder.Nodup ∧ r.inorder.Nodup ∧
        ∀ a ∈ l.inorder, a ∉ r.inorder := by
  rw [NodeTree.inorder, List.nodup_append, List.nodup_append]
  constructor
  · rintro ⟨⟨hl, _, h1⟩, hr, h2⟩
    refine ⟨fun h => h1 id h id (List.mem_singleton_self id) rfl,
      fun h => h2 id (List.mem_append_right _ (List.mem_singleton_self id)) id h rfl, hl, hr,
      fun a ha har => h2 a (List.mem_append_left _ ha) a har rfl⟩
  · rintro ⟨hnl, hnr, hl, hr, hlr⟩
    refine ⟨⟨hl, List.nodup_singleton id, fun a ha b hb h => by
        simp only [List.mem_singleton] at hb; subst hb; subst h; exact hnl ha⟩, hr,
      fun a ha b hb h => by
        subst h; rw [List.mem_append] at ha
        rcases ha with hal | har
        · exact hlr a hal hb
        · simp only [List.mem_singleton] at har; subst har; exact hnr hb⟩

/-- The stored height at the root of a matching `NodeTree` equals `t.ht`. -/
theorem NodeTree.Matches.root_height {n : ℕ} {M : LevelMem n} {par : ℕ} {t : NodeTree}
    (hnil : M.NilZero) (hm : t.Matches n M par) : M.height t.root = t.ht := by
  cases t with
  | nil => exact hnil.height0
  | node _ _ _ => obtain ⟨_, _, _, _, _, hH, _, _, _, _⟩ := hm; exact hH

/-- The stored vertex count at the root of a matching `NodeTree` equals `t.vertCount n`. -/
theorem NodeTree.Matches.root_sz {n : ℕ} {M : LevelMem n} {par : ℕ} {t : NodeTree}
    (hnil : M.NilZero) (hm : t.Matches n M par) : M.sz t.root = t.vertCount n := by
  cases t with
  | nil => exact hnil.sz0
  | node _ _ _ => obtain ⟨_, _, _, _, _, _, hS, _, _, _⟩ := hm; exact hS

private theorem NodeTree.Matches.root_mask {n : ℕ} {M : LevelMem n} {par : ℕ} {t : NodeTree}
    (hnil : M.NilZero) (hm : t.Matches n M par) : M.mask t.root = t.aggMask M.ownMask := by
  cases t with
  | nil => exact hnil.mask0
  | node _ _ _ => obtain ⟨_, _, _, _, _, _, _, hM, _, _⟩ := hm; exact hM

/-- The root ID of a matching `NodeTree` is strictly less than `nodeCount n`. -/
theorem NodeTree.Matches.root_lt_nodeCount {n : ℕ} {M : LevelMem n} {par : ℕ}
    {t : NodeTree} (hm : t.Matches n M par) : t.root < nodeCount n := by
  cases t with
  | nil => simp only [NodeTree.root, nodeCount]; omega
  | node _ _ _ => obtain ⟨_, h2, _⟩ := hm; simp only [NodeTree.root, nodeCount]; omega

/-- Every node ID in a matching `NodeTree` lies in `[1, 3 * n]`. -/
theorem NodeTree.Matches.mem_bounds {n : ℕ} {M : LevelMem n} {par : ℕ} {t : NodeTree}
    (hm : t.Matches n M par) {y : ℕ} (hy : y ∈ t.inorder) : 1 ≤ y ∧ y ≤ 3 * n := by
  induction t generalizing par with
  | nil => simp [NodeTree.inorder] at hy
  | node z l r ihl ihr =>
    obtain ⟨h1, h2, _, _, _, _, _, _, hml, hmr⟩ := hm
    simp only [NodeTree.inorder, List.mem_append, List.mem_singleton] at hy
    rcases hy with (hl | rfl) | hr
    · exact ihl hml hl
    · exact ⟨h1, h2⟩
    · exact ihr hmr hr

/-- `NodeTree.Matches` depends only on the fields of nodes present in `t.inorder`. -/
theorem NodeTree.Matches.congr {n : ℕ} {M₁ M₂ : LevelMem n} {par : ℕ} {t : NodeTree}
    (h : ∀ x ∈ t.inorder,
      M₂.left x = M₁.left x ∧ M₂.right x = M₁.right x ∧ M₂.parent x = M₁.parent x ∧
      M₂.height x = M₁.height x ∧ M₂.sz x = M₁.sz x ∧ M₂.mask x = M₁.mask x ∧
      M₂.ownMask x = M₁.ownMask x)
    (hm : t.Matches n M₁ par) : t.Matches n M₂ par := by
  induction t generalizing par with
  | nil => trivial
  | node x l r ihl ihr =>
    obtain ⟨h1, h2, hL, hR, hP, hH, hS, hM, hml, hmr⟩ := hm
    obtain ⟨hxL, hxR, hxP, hxH, hxS, hxM, _⟩ := h x (by simp [NodeTree.inorder])
    have hagg : ∀ t' : NodeTree, (∀ y ∈ t'.inorder, M₂.ownMask y = M₁.ownMask y) →
        t'.aggMask M₂.ownMask = t'.aggMask M₁.ownMask := by
      intro t' ht'
      induction t' with
      | nil => rfl
      | node z tl tr ihtl ihtr =>
        simp only [NodeTree.aggMask]
        rw [ihtl (fun y hy => ht' y (by simp [NodeTree.inorder, hy])),
            ht' z (by simp [NodeTree.inorder]),
            ihtr (fun y hy => ht' y (by simp [NodeTree.inorder, hy]))]
    refine ⟨h1, h2, hxL.trans hL, hxR.trans hR, hxP.trans hP, hxH.trans hH, hxS.trans hS,
      ?_, ihl (fun y hy => h y (by simp [NodeTree.inorder, hy])) hml,
      ihr (fun y hy => h y (by simp [NodeTree.inorder, hy])) hmr⟩
    rw [hxM, hM]
    exact (hagg (.node x l r) fun y hy => by
      obtain ⟨_, _, _, _, _, _, hyO⟩ := h y hy; exact hyO).symm

private theorem LevelMem.matches_setF_of_notMem {n k i v par : ℕ} {M : LevelMem n} {t : NodeTree}
    (hk : k < 6) (hi : i ∉ t.inorder) (hm : t.Matches n M par) :
    t.Matches n (M.setF k i v) par := by
  apply NodeTree.Matches.congr _ hm
  intro y hy
  have hne : y ≠ i := fun h => hi (h ▸ hy)
  simp [LevelMem.setF, hne, show k ≠ 6 by omega]

private theorem LevelMem.matches_setF_parent_root {n par par' : ℕ} {M : LevelMem n} {t : NodeTree}
    (ht : t ≠ .nil) (hnd : t.inorder.Nodup) (hm : t.Matches n M par) :
    t.Matches n (M.setF 2 t.root par') par' := by
  cases t with
  | nil => exact absurd rfl ht
  | node id l r =>
    obtain ⟨h1, h2, hL, hR, _, hH, hS, hM, hml, hmr⟩ := hm
    obtain ⟨hnl, hnr, _, _, _⟩ := NodeTree.nodup_node_iff.mp hnd
    have hown : (M.setF 2 id par').ownMask = M.ownMask := rfl
    refine ⟨h1, h2, by simp [NodeTree.root, LevelMem.setF, hL],
      by simp [NodeTree.root, LevelMem.setF, hR],
      by simp [NodeTree.root, LevelMem.setF],
      by simp [NodeTree.root, LevelMem.setF, hH],
      by simp [NodeTree.root, LevelMem.setF, hS],
      by simp only [NodeTree.root]; rw [hown]; simp [LevelMem.setF, hM],
      LevelMem.matches_setF_of_notMem (by decide) hnl hml,
      LevelMem.matches_setF_of_notMem (by decide) hnr hmr⟩

private theorem or_le_three {a b : ℕ} (ha : a ≤ 3) (hb : b ≤ 3) : a ||| b ≤ 3 := by
  have h := Nat.or_lt_two_pow (x := a) (y := b) (n := 2) (by omega) (by omega)
  omega

private theorem NodeTree.aggMask_le_three {own : ℕ → ℕ} (hown : ∀ i, own i ≤ 3) (t : NodeTree) :
    t.aggMask own ≤ 3 := by
  induction t with
  | nil => simp [NodeTree.aggMask]
  | node x l r ihl ihr =>
    exact or_le_three (or_le_three ihl (hown x)) ihr

private theorem nodup_length_le_of_bounds {k : ℕ} {l : List ℕ}
    (hnd : l.Nodup) (hb : ∀ x ∈ l, 1 ≤ x ∧ x ≤ k) : l.length ≤ k := by
  let f : {x // x ∈ l} → Fin k := fun ⟨x, hx⟩ => ⟨x - 1, by have := hb x hx; omega⟩
  have hf : Function.Injective f := fun ⟨a, ha⟩ ⟨b, hb'⟩ h => by
    have h1 := hb a ha
    have h2 := hb b hb'
    have hv : (f ⟨a, ha⟩).val = (f ⟨b, hb'⟩).val := congrArg Fin.val h
    dsimp only [f] at hv
    exact Subtype.ext (show a = b by omega)
  have hcard := List.Nodup.length_le_card ((List.nodup_attach.mpr hnd).map hf)
  simpa only [List.length_map, List.length_attach, Fintype.card_fin] using hcard

private theorem NodeTree.Matches.ht_le {n par : ℕ} {M : LevelMem n} {t : NodeTree}
    (hm : t.Matches n M par) : t.ht ≤ 3 * n := by
  have hpath : ∀ {par : ℕ} (u : NodeTree), u.Matches n M par →
      ∃ p : List ℕ, p.length = u.ht ∧ p.Nodup ∧
        ∀ x ∈ p, 1 ≤ x ∧ x ≤ 3 * n ∧ M.height x ≤ u.ht := by
    intro par u
    induction u generalizing par with
    | nil => exact fun _ => ⟨[], rfl, List.nodup_nil, fun _ h => nomatch h⟩
    | node x l r ihl ihr =>
      intro ⟨hx1, hx2, _, _, _, hH, _, _, hml, hmr⟩
      have hchild : ∃ p : List ℕ, p.length = max l.ht r.ht ∧ p.Nodup ∧
          ∀ y ∈ p, 1 ≤ y ∧ y ≤ 3 * n ∧ M.height y ≤ max l.ht r.ht := by
        by_cases hlr : r.ht ≤ l.ht
        · simpa only [Nat.max_eq_left hlr] using ihl hml
        · simpa only [Nat.max_eq_right (show l.ht ≤ r.ht by omega)] using ihr hmr
      obtain ⟨p, hlen, hnd, hall⟩ := hchild
      refine ⟨x :: p, by simp [NodeTree.ht, hlen],
        List.nodup_cons.mpr ⟨fun hx => ?_, hnd⟩, ?_⟩
      · have := (hall x hx).2.2
        simp only [NodeTree.ht] at hH
        omega
      · rintro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨hx1, hx2, hH.le⟩
        · obtain ⟨h1, h2, h3⟩ := hall y hy'
          exact ⟨h1, h2, by simp only [NodeTree.ht]; omega⟩
  obtain ⟨p, hlen, hnd, hall⟩ := hpath t hm
  exact hlen ▸ nodup_length_le_of_bounds hnd fun x hx => ⟨(hall x hx).1, (hall x hx).2.1⟩

private theorem vertCount_eq_filter_inorder (n : ℕ) (u : NodeTree) :
    u.vertCount n = (u.inorder.filter fun i => 1 ≤ i ∧ i ≤ n).length := by
  induction u with
  | nil => rfl
  | node x l r ihl ihr =>
    simp only [NodeTree.vertCount, NodeTree.inorder, List.filter_append,
      List.length_append, List.filter_cons, List.filter_nil, ihl, ihr]
    by_cases hx : 1 ≤ x ∧ x ≤ n <;> simp [hx]

private theorem NodeTree.vertCount_le_of_nodup (n : ℕ) {t : NodeTree} (hnd : t.inorder.Nodup) :
    t.vertCount n ≤ n := by
  rw [vertCount_eq_filter_inorder]
  refine nodup_length_le_of_bounds (hnd.filter _) fun x hx => ?_
  simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp hx).2

private theorem nodup_of_plug {ctx : List ZipperFrame} {sub : NodeTree}
    (hnd : (plug ctx sub).inorder.Nodup) : sub.inorder.Nodup := by
  obtain ⟨pre, suf, heq⟩ := plug_inorder ctx sub
  rw [heq] at hnd
  exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1

/-- All node IDs belonging to the zipper frames `ctx` (spine nodes + sibling subtrees). -/
private def zipperNodes : List ZipperFrame → List ℕ
  | [] => []
  | f :: ctx => f.node :: f.sibling.inorder ++ zipperNodes ctx

private theorem mem_plug_inorder_iff (ctx : List ZipperFrame) (sub : NodeTree) (i : ℕ) :
    i ∈ (plug ctx sub).inorder ↔ i ∈ sub.inorder ∨ i ∈ zipperNodes ctx := by
  induction ctx generalizing sub with
  | nil => simp [plug, zipperNodes]
  | cons f ctx ih =>
    cases f with
    | mk side id sib =>
      cases side <;> simp only [plug, zipperNodes, ih, NodeTree.inorder, List.mem_append,
        List.mem_cons] <;> tauto

private theorem mem_zipperNodes_of_mem_map_node {ctx : List ZipperFrame} {i : ℕ}
    (hi : i ∈ ctx.map (·.node)) : i ∈ zipperNodes ctx := by
  induction ctx with
  | nil => simp at hi
  | cons f cs ih =>
    simp only [List.map_cons, List.mem_cons] at hi
    rcases hi with rfl | h
    · simp [zipperNodes]
    · simp [zipperNodes, ih h]

private theorem disjoint_sub_zipperNodes {ctx : List ZipperFrame} {sub : NodeTree}
    (hnd : (plug ctx sub).inorder.Nodup) :
    ∀ i ∈ sub.inorder, i ∉ zipperNodes ctx := by
  induction ctx generalizing sub with
  | nil =>
    intro _ _ h
    simp [zipperNodes] at h
  | cons f ctx ih =>
    cases f with
    | mk side id sib =>
      let t' : NodeTree :=
        match side with | .left => .node id sub sib | .right => .node id sib sub
      have hnd' : (plug ctx t').inorder.Nodup := by cases side <;> exact hnd
      have hnd_mid : t'.inorder.Nodup := nodup_of_plug hnd'
      intro i hi hiz
      simp only [zipperNodes, List.mem_append, List.mem_cons] at hiz
      rcases hiz with (h_eq | h_sib) | h_rest
      · cases side with
        | left => exact (NodeTree.nodup_node_iff.mp hnd_mid).1 (h_eq ▸ hi)
        | right => exact (NodeTree.nodup_node_iff.mp hnd_mid).2.1 (h_eq ▸ hi)
      · cases side with
        | left => exact (NodeTree.nodup_node_iff.mp hnd_mid).2.2.2.2 i hi h_sib
        | right => exact (NodeTree.nodup_node_iff.mp hnd_mid).2.2.2.2 i h_sib hi
      · exact ih hnd' i (by cases side <;> simp [t', NodeTree.inorder, hi]) h_rest

private theorem plug_inorder_congr (c : List ZipperFrame) {a b : NodeTree}
    (hab : a.inorder = b.inorder) : (plug c a).inorder = (plug c b).inorder := by
  induction c generalizing a b with
  | nil => exact hab
  | cons g cs ihc =>
    cases g with
    | mk gs gid gsib => cases gs <;> exact ihc (by simp [NodeTree.inorder, hab])

private theorem all_of_filter_ne_zero {P : ℕ → Prop} {L : List ℕ}
    (h : ∀ i ∈ L, P i) : ∀ i ∈ L.filter (· ≠ 0), P i := fun i hi =>
  h i (List.mem_filter.mp hi).1

/-- Framing predicate on raw memory `ℕ → ℕ`: `m₂` differs from `m₁` only on structural node fields
`k < 6` of nodes in `S` at level `ℓ`. -/
@[expose] def OnlyModNodes (base n ℓ : ℕ) (S : List ℕ) (m₁ m₂ : ℕ → ℕ) : Prop :=
  ∀ a, m₂ a ≠ m₁ a → ∃ k < 6, ∃ i ∈ S, a = levelBase base n ℓ + k * nodeCount n + i

/-- Reflexivity of `OnlyModNodes`. -/
theorem OnlyModNodes.refl {base n ℓ : ℕ} {S : List ℕ} (m : ℕ → ℕ) :
    OnlyModNodes base n ℓ S m m := fun _ h => absurd rfl h

private theorem OnlyModNodes.of_update {base n ℓ k i v : ℕ} {S : List ℕ} {m : ℕ → ℕ}
    (hk : k < 6) (hi : i ∈ S) :
    OnlyModNodes base n ℓ S m (Function.update m (levelBase base n ℓ + k * nodeCount n + i) v) := by
  intro a hne
  by_cases ha : a = levelBase base n ℓ + k * nodeCount n + i
  · exact ⟨k, hk, i, hi, ha⟩
  · exact absurd (Function.update_of_ne ha ..) hne

/-- Transitivity of `OnlyModNodes`, concatenating modified node lists. -/
theorem OnlyModNodes.trans {base n ℓ : ℕ} {S₁ S₂ : List ℕ} {m₁ m₂ m₃ : ℕ → ℕ}
    (h₁ : OnlyModNodes base n ℓ S₁ m₁ m₂) (h₂ : OnlyModNodes base n ℓ S₂ m₂ m₃) :
    OnlyModNodes base n ℓ (S₁ ++ S₂) m₁ m₃ := by
  intro a hne
  by_cases h12 : m₂ a = m₁ a
  · rw [← h12] at hne
    obtain ⟨k, hk, i, hi, ha⟩ := h₂ a hne
    exact ⟨k, hk, i, List.mem_append_right S₁ hi, ha⟩
  · obtain ⟨k, hk, i, hi, ha⟩ := h₁ a h12
    exact ⟨k, hk, i, List.mem_append_left S₂ hi, ha⟩

/-- Monotonicity of `OnlyModNodes` under node-list inclusion. -/
theorem OnlyModNodes.mono {base n ℓ : ℕ} {S₁ S₂ : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hsub : ∀ i ∈ S₁, i ∈ S₂) (h : OnlyModNodes base n ℓ S₁ m₁ m₂) :
    OnlyModNodes base n ℓ S₂ m₁ m₂ := by
  intro a ha
  obtain ⟨k, hk, i, hi, hEq⟩ := h a ha
  exact ⟨k, hk, i, hsub i hi, hEq⟩

/-- `OnlyModNodes` preserves `Matches` for any tree disjoint from `S`. -/
theorem OnlyModNodes.preserves_tree {base n ℓ : ℕ} {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    {t : NodeTree} {par : ℕ} (hS : ∀ i ∈ S, i < nodeCount n) (hdisj : ∀ i ∈ t.inorder, i ∉ S)
    (hmod : OnlyModNodes base n ℓ S m₁ m₂) (hm : t.Matches n (LevelMem.ofMem n base ℓ m₁) par) :
    t.Matches n (LevelMem.ofMem n base ℓ m₂) par := by
  apply NodeTree.Matches.congr _ hm
  intro i hi
  have hiN : i < nodeCount n := Nat.lt_succ_of_le (hm.mem_bounds hi).2
  have hcell : ∀ k < 7, m₂ (levelBase base n ℓ + k * nodeCount n + i) =
      m₁ (levelBase base n ℓ + k * nodeCount n + i) := fun k _ => by
    by_contra hne
    obtain ⟨_, _, j, hj, hEq⟩ := hmod _ hne
    obtain ⟨_, rfl⟩ := field_addr_inj hiN (hS j hj) hEq
    exact hdisj i hi hj
  simp only [LevelMem.ofMem, hiN, ↓reduceIte]
  exact ⟨by simpa only [Nat.zero_mul, Nat.add_zero] using hcell 0 (by decide),
    by simpa only [Nat.one_mul] using hcell 1 (by decide),
    hcell 2 (by decide), hcell 3 (by decide), hcell 4 (by decide),
    hcell 5 (by decide), hcell 6 (by decide)⟩

/-- `OnlyModNodes` preserves `NilZero` whenever `0 ∉ S`. -/
theorem OnlyModNodes.preserves_nilZero {base n ℓ : ℕ} {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hS : ∀ i ∈ S, i < nodeCount n) (h0 : 0 ∉ S) (hmod : OnlyModNodes base n ℓ S m₁ m₂)
    (hnil : (LevelMem.ofMem n base ℓ m₁).NilZero) :
    (LevelMem.ofMem n base ℓ m₂).NilZero := by
  have h0N : 0 < nodeCount n := Nat.succ_pos _
  have hcell : ∀ k < 7, m₂ (levelBase base n ℓ + k * nodeCount n + 0) =
      m₁ (levelBase base n ℓ + k * nodeCount n + 0) := fun k _ => by
    by_contra hne
    obtain ⟨_, _, j, hj, hEq⟩ := hmod _ hne
    obtain ⟨_, rfl⟩ := field_addr_inj h0N (hS j hj) hEq
    exact h0 hj
  obtain ⟨h0', h1', h2', h3', h4', h5', h6'⟩ := hnil
  simp only [LevelMem.ofMem, h0N, ↓reduceIte] at h0' h1' h2' h3' h4' h5' h6'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [LevelMem.ofMem, h0N, ↓reduceIte, Nat.add_zero] at h0' ⊢
    have := hcell 0 (by decide); simp only [Nat.zero_mul, Nat.add_zero] at this; rw [this, h0']
  · simp only [LevelMem.ofMem, h0N, ↓reduceIte]
    have := hcell 1 (by decide); simp only [Nat.one_mul] at this; rw [this, h1']
  · simp only [LevelMem.ofMem, h0N, ↓reduceIte]; rw [hcell 2 (by decide), h2']
  · simp only [LevelMem.ofMem, h0N, ↓reduceIte]; rw [hcell 3 (by decide), h3']
  · simp only [LevelMem.ofMem, h0N, ↓reduceIte]; rw [hcell 4 (by decide), h4']
  · simp only [LevelMem.ofMem, h0N, ↓reduceIte]; rw [hcell 5 (by decide), h5']
  · simp only [LevelMem.ofMem, h0N, ↓reduceIte]; rw [hcell 6 (by decide), h6']

/-- `OnlyModNodes` leaves the `ownMask` array (field `6`) unchanged. -/
theorem OnlyModNodes.preserves_ownMask {base n ℓ : ℕ} {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hS : ∀ i ∈ S, i < nodeCount n) (hmod : OnlyModNodes base n ℓ S m₁ m₂) :
    (LevelMem.ofMem n base ℓ m₂).ownMask = (LevelMem.ofMem n base ℓ m₁).ownMask := by
  funext i; simp only [LevelMem.ofMem]
  split_ifs with hiN
  · by_contra hne
    obtain ⟨k, hk, j, hj, hEq⟩ := hmod _ hne
    have := (field_addr_inj hiN (hS j hj) hEq).1; omega
  · rfl

/-- `OnlyModNodes` leaves the non-tree adjacency-list head array unchanged. -/
theorem OnlyModNodes.preserves_ntHead {base n ℓ : ℕ} {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hS : ∀ i ∈ S, i < nodeCount n) (hmod : OnlyModNodes base n ℓ S m₁ m₂) :
    (LevelMem.ofMem n base ℓ m₂).ntHead = (LevelMem.ofMem n base ℓ m₁).ntHead := by
  funext v; simp only [LevelMem.ofMem]
  split_ifs with hv
  · by_contra hne
    obtain ⟨k, hk, j, hj, hEq⟩ := hmod _ hne
    have hlt : k * nodeCount n + j < 7 * nodeCount n := by
      have : (k + 1) * nodeCount n ≤ 7 * nodeCount n := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; have := hS j hj; omega
    omega
  · rfl

/-- `OnlyModNodes` leaves every memory cell outside level `ℓ` unchanged. -/
theorem OnlyModNodes.preserves_outside_level {base n ℓ : ℕ} {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hS : ∀ i ∈ S, i < nodeCount n) (hmod : OnlyModNodes base n ℓ S m₁ m₂) {a : ℕ}
    (ha : a < levelBase base n ℓ ∨ levelBase base n ℓ + levelStride n ≤ a) : m₂ a = m₁ a := by
  by_contra hne
  obtain ⟨k, hk, i, hi, rfl⟩ := hmod a hne
  have := field_addr_lt_levelStride (by omega : k < 7) (hS i hi); omega

/-- Any `OnlyModNodes` update at a valid level `ℓ ≤ Nat.log 2 n` lies inside the `holmSpace`
arena footprint. -/
theorem OnlyModNodes.to_modifies {base n mCap ℓ : ℕ} {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hℓ : ℓ ≤ Nat.log 2 n) (hS : ∀ i ∈ S, i < nodeCount n)
    (hmod : OnlyModNodes base n ℓ S m₁ m₂) :
    Modifies (Block.mk base (holmSpace n mCap)).footprint m₁ m₂ := by
  intro a ha
  by_contra hne
  obtain ⟨k, hk, i, hi, rfl⟩ := hmod a hne
  have h1 := field_addr_lt_levelStride (by omega : k < 7) (hS i hi)
  have h2 := level_end_le_slotBase (base := base) hℓ
  have h3 := edgeBase_add_edges_le_space (n := n) (mCap := mCap) (base := base)
  unfold edgeBase levelBase at *
  exact ha (Block.mem_footprint.mpr (by dsimp only [Block.Owns]; omega))

private theorem OnlyModNodes.ofMem_eq_of_notMem {base n ℓ : ℕ} {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hS : ∀ i ∈ S, i < nodeCount n) (hmod : OnlyModNodes base n ℓ S m₁ m₂) {j : ℕ} (hj : j ∉ S) :
    (LevelMem.ofMem n base ℓ m₂).left j = (LevelMem.ofMem n base ℓ m₁).left j ∧
    (LevelMem.ofMem n base ℓ m₂).right j = (LevelMem.ofMem n base ℓ m₁).right j ∧
    (LevelMem.ofMem n base ℓ m₂).parent j = (LevelMem.ofMem n base ℓ m₁).parent j ∧
    (LevelMem.ofMem n base ℓ m₂).height j = (LevelMem.ofMem n base ℓ m₁).height j ∧
    (LevelMem.ofMem n base ℓ m₂).sz j = (LevelMem.ofMem n base ℓ m₁).sz j ∧
    (LevelMem.ofMem n base ℓ m₂).mask j = (LevelMem.ofMem n base ℓ m₁).mask j ∧
    (LevelMem.ofMem n base ℓ m₂).ownMask j = (LevelMem.ofMem n base ℓ m₁).ownMask j := by
  by_cases hjN : j < nodeCount n
  · have hcell : ∀ k < 7, m₂ (levelBase base n ℓ + k * nodeCount n + j) =
        m₁ (levelBase base n ℓ + k * nodeCount n + j) := fun k _ => by
      by_contra hne
      obtain ⟨_, _, i, hi, hEq⟩ := hmod _ hne
      obtain ⟨_, rfl⟩ := field_addr_inj hjN (hS i hi) hEq
      exact hj hi
    simp only [LevelMem.ofMem, hjN, ↓reduceIte]
    exact ⟨by simpa only [Nat.zero_mul, Nat.add_zero] using hcell 0 (by decide),
      by simpa only [Nat.one_mul] using hcell 1 (by decide),
      hcell 2 (by decide), hcell 3 (by decide), hcell 4 (by decide),
      hcell 5 (by decide), hcell 6 (by decide)⟩
  · simp [LevelMem.ofMem, hjN]

private theorem OnlyModNodes.preserves_nilZero_ownMask {base n ℓ : ℕ} {S : List ℕ}
    {m₁ m₂ : ℕ → ℕ} (hS : ∀ i ∈ S, i < nodeCount n) (h0 : 0 ∉ S)
    (hmod : OnlyModNodes base n ℓ S m₁ m₂)
    (hnil : (LevelMem.ofMem n base ℓ m₁).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ m₁).ownMask i ≤ 3) :
    (LevelMem.ofMem n base ℓ m₂).NilZero ∧
      ∀ i, (LevelMem.ofMem n base ℓ m₂).ownMask i ≤ 3 :=
  ⟨hmod.preserves_nilZero hS h0 hnil, fun i => by
    rw [hmod.preserves_ownMask hS]
    exact hown i⟩

private theorem OnlyModNodes.preserves_tree_single {base n ℓ x : ℕ} {m₁ m₂ : ℕ → ℕ}
    {t : NodeTree} {par : ℕ} (hxN : x < nodeCount n) (hnot : x ∉ t.inorder)
    (hmod : OnlyModNodes base n ℓ [x] m₁ m₂) (hm : t.Matches n (LevelMem.ofMem n base ℓ m₁) par) :
    t.Matches n (LevelMem.ofMem n base ℓ m₂) par :=
  hmod.preserves_tree (fun _ hi => (List.mem_singleton.mp hi) ▸ hxN)
    (fun _ hi h => hnot (List.mem_singleton.mp h ▸ hi)) hm

private theorem boundedWhile_unfold_pos {δ σ : Type} {guard : δ → σ → Prop}
    [∀ d a, Decidable (guard d a)] {body : δ × σ → Memory.Prog σ}
    {d : δ} {fuel : ℕ} {st : σ} (hg : guard d st) :
    boundedWhile guard body d (fuel + 1) st =
      (body (d, st) >>= boundedWhile guard body d fuel) := by
  simp [boundedWhile, hg, ← PFunctor.FreeM.bind_eq_bind]

/-! ### Internal Hoare-Triple Combinator (`ProgSpec`) Bridging to `Memory.Triple` -/

private def ProgSpec {α : Type} (w : ℕ) (p : Memory.Prog α) (s : Memory.State) (C : ℕ)
    (Post : α → Memory.State → Prop) : Prop :=
  (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
  memoryCost p s ≤ C ∧
  Post ((Memory.spec 0).clientResult s p) ((Memory.spec 0).clientState s p)

private theorem ProgSpec.to_triple {α : Type} {w C : ℕ} {p : Memory.Prog α} {s : Memory.State}
    {Post : α → Memory.State → Prop} (h : ProgSpec w p s C Post) :
    Memory.Triple w s p C Post :=
  Realization.triple_iff_realization.mpr h

private theorem ProgSpec.of_triple {α : Type} {w C : ℕ} {p : Memory.Prog α} {s : Memory.State}
    {Post : α → Memory.State → Prop} (h : Memory.Triple w s p C Post) :
    ProgSpec w p s C Post :=
  Realization.triple_iff_realization.mp h

private theorem ProgSpec.pure {α : Type} {w : ℕ} {a : α} {s : Memory.State}
    {Post : α → Memory.State → Prop} (h : Post a s) : ProgSpec w (pure a) s 0 Post :=
  ⟨validHistory_pure w s a, by rw [memoryCost_pure], h⟩

private theorem ProgSpec.read {w a : ℕ} {s : Memory.State} {Post : ℕ → Memory.State → Prop}
    (ha : a < s.frontier) (h : Post (s.mem a) s) : ProgSpec w (Memory.read a) s 1 Post :=
  ⟨validHistory_read ha, by rw [memoryCost_read], h⟩

private theorem ProgSpec.write {w a v : ℕ} {s : Memory.State} {Post : Unit → Memory.State → Prop}
    (ha : a < s.frontier) (hv : Fits w v) (h : Post () ⟨Function.update s.mem a v, s.frontier⟩) :
    ProgSpec w (Memory.write a v) s 1 Post :=
  ⟨validHistory_write ha hv, by rw [memoryCost_write], h⟩

private theorem ProgSpec.bind {α β : Type} {w C₁ C₂ : ℕ} {p : Memory.Prog α}
    {q : α → Memory.Prog β} {s : Memory.State} {Q : α → Memory.State → Prop}
    {Post : β → Memory.State → Prop} (hp : ProgSpec w p s C₁ Q)
    (hq : ∀ a s₁, Q a s₁ → ProgSpec w (q a) s₁ C₂ Post) :
    ProgSpec w (p >>= q) s (C₁ + C₂) Post := by
  obtain ⟨hv1, hc1, hq1⟩ := hp
  obtain ⟨hv2, hc2, hq2⟩ := hq _ _ hq1
  refine ⟨validHistory_bind_step hv1 hv2, ?_, ?_⟩
  · rw [memoryCost_bind']
    omega
  · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind]
    exact hq2

private theorem ProgSpec.read_bind {β : Type} {w a C : ℕ} {q : ℕ → Memory.Prog β}
    {s : Memory.State} {Post : β → Memory.State → Prop} (ha : a < s.frontier)
    (hq : ProgSpec w (q (s.mem a)) s C Post) : ProgSpec w (Memory.read a >>= q) s (1 + C) Post :=
  (ProgSpec.read (Post := fun r s' => r = s.mem a ∧ s' = s) ha ⟨rfl, rfl⟩).bind fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩
    exact hq

private theorem ProgSpec.write_bind {β : Type} {w a v C : ℕ} {q : Unit → Memory.Prog β}
    {s : Memory.State} {Post : β → Memory.State → Prop} (ha : a < s.frontier) (hv : Fits w v)
    (hq : ProgSpec w (q ()) ⟨Function.update s.mem a v, s.frontier⟩ C Post) :
    ProgSpec w (Memory.write a v >>= q) s (1 + C) Post :=
  (ProgSpec.write (Post := fun r s' => r = () ∧ s' = ⟨Function.update s.mem a v, s.frontier⟩)
    ha hv ⟨rfl, rfl⟩).bind fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩
    exact hq

private theorem ProgSpec.bind_dep {α β : Type} {w C₁ C : ℕ} {p : Memory.Prog α}
    {q : α → Memory.Prog β} {s : Memory.State} {Q : α → Memory.State → Prop}
    {Post : β → Memory.State → Prop} (hp : ProgSpec w p s C₁ Q)
    (hq : ∀ a s₁, Q a s₁ → ∃ C₂, C₁ + C₂ ≤ C ∧ ProgSpec w (q a) s₁ C₂ Post) :
    ProgSpec w (p >>= q) s C Post := by
  obtain ⟨hv1, hc1, hq1⟩ := hp
  obtain ⟨C₂, hle, hv2, hc2, hq2⟩ := hq _ _ hq1
  refine ⟨validHistory_bind_step hv1 hv2, ?_, ?_⟩
  · rw [memoryCost_bind']
    omega
  · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind]
    exact hq2

private theorem ProgSpec.weaken {α : Type} {w C₁ C₂ : ℕ} {p : Memory.Prog α} {s : Memory.State}
    {P Q : α → Memory.State → Prop} (hC : C₁ ≤ C₂) (hPQ : ∀ a s', P a s' → Q a s')
    (h : ProgSpec w p s C₁ P) : ProgSpec w p s C₂ Q :=
  ⟨h.1, h.2.1.trans hC, hPQ _ _ h.2.2⟩

/-- Parent-child link invariant for rotations at level `ℓ`. -/
private def ParentLink (n : ℕ) (M : LevelMem n) (par : ℕ) (t : NodeTree) (isLeft : Bool) : Prop :=
  par = 0 ∨ (1 ≤ par ∧ par ≤ 3 * n ∧ par ∉ t.inorder ∧
    (if isLeft then M.left par = t.root else M.right par = t.root ∧ M.left par ∉ t.inorder))

/-- Parent metadata and opposite child pointer preserved across a local rotation or rebalance. -/
private def ParPreserved {n : ℕ} (M₀ M₁ : LevelMem n) (par : ℕ) (isLeft : Bool) : Prop :=
  par ≠ 0 →
    M₁.parent par = M₀.parent par ∧ M₁.height par = M₀.height par ∧
    M₁.sz par = M₀.sz par ∧ M₁.mask par = M₀.mask par ∧
    (if isLeft then M₁.right par = M₀.right par else M₁.left par = M₀.left par)

private theorem ParPreserved.trans_eq {n par : ℕ} {M₀ M₁ M₂ : LevelMem n} {isLeft : Bool}
    (hL1 : M₁.left par = M₀.left par) (hR1 : M₁.right par = M₀.right par)
    (hP1 : M₁.parent par = M₀.parent par) (hH1 : M₁.height par = M₀.height par)
    (hS1 : M₁.sz par = M₀.sz par) (hM1 : M₁.mask par = M₀.mask par)
    (hfin : ParPreserved M₁ M₂ par isLeft) : ParPreserved M₀ M₂ par isLeft := by
  intro hp0
  obtain ⟨a1, a2, a3, a4, a5⟩ := hfin hp0
  refine ⟨a1.trans hP1, a2.trans hH1, a3.trans hS1, a4.trans hM1, ?_⟩
  cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at a5 ⊢
  · exact a5.trans hL1
  · exact a5.trans hR1

private theorem parentLink_of_mem_eq_inorder {n par : ℕ} {M₁ M₂ : LevelMem n}
    {t₁ t₂ : NodeTree} {isLeft : Bool}
    (hpl : ParentLink n M₁ par t₁ isLeft) (hin : t₂.inorder = t₁.inorder)
    (hrt : t₂.root = t₁.root)
    (hL : M₂.left par = M₁.left par) (hR : M₂.right par = M₁.right par) :
    ParentLink n M₂ par t₂ isLeft := by
  rcases hpl with rfl | ⟨hp1, hp2, hnot, hpe⟩
  · exact Or.inl rfl
  · right
    refine ⟨hp1, hp2, hin ▸ hnot, ?_⟩
    cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpe ⊢
    · exact ⟨hR.trans (hpe.1.trans hrt.symm), by rw [hL, hin]; exact hpe.2⟩
    · exact hL.trans (hpe.trans hrt.symm)

private theorem field_addr_lt_frontier {base n ℓ : ℕ} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (k : ℕ) (hk : k < 7) (i : ℕ) (hi : i < nodeCount n) :
    levelBase base n ℓ + k * nodeCount n + i < s.frontier := by
  have := field_addr_lt_levelStride (n := n) hk hi
  omega

private theorem mem_left_of_ofMem {base n ℓ i v : ℕ} {m : ℕ → ℕ}
    (hi : i < nodeCount n) (h : (LevelMem.ofMem n base ℓ m).left i = v) :
    m (levelBase base n ℓ + i) = v := by
  simpa only [LevelMem.ofMem, hi, ↓reduceIte] using h

private theorem mem_right_of_ofMem {base n ℓ i v : ℕ} {m : ℕ → ℕ}
    (hi : i < nodeCount n) (h : (LevelMem.ofMem n base ℓ m).right i = v) :
    m (levelBase base n ℓ + nodeCount n + i) = v := by
  simpa only [LevelMem.ofMem, hi, ↓reduceIte] using h

private theorem ProgSpec.read_children_bind {β : Type} {w base n ℓ x l r C : ℕ}
    {q : ℕ → ℕ → Memory.Prog β} {s : Memory.State} {Post : β → Memory.State → Prop}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hxN : x < nodeCount n)
    (hL : (LevelMem.ofMem n base ℓ s.mem).left x = l)
    (hR : (LevelMem.ofMem n base ℓ s.mem).right x = r)
    (hq : ProgSpec w (q l r) s C Post) :
    ProgSpec w (Memory.read (levelBase base n ℓ + x) >>= fun lv =>
      Memory.read (levelBase base n ℓ + nodeCount n + x) >>= fun rv => q lv rv) s
      (1 + (1 + C)) Post := by
  have hlt := field_addr_lt_frontier hfr
  refine ProgSpec.read_bind
    (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) x hxN) ?_
  rw [mem_left_of_ofMem hxN hL]
  refine ProgSpec.read_bind
    (by simpa only [Nat.one_mul] using hlt 1 (by decide) x hxN) ?_
  rw [mem_right_of_ofMem hxN hR]
  exact hq

private theorem mem_parent_of_ofMem {base n ℓ i v : ℕ} {m : ℕ → ℕ}
    (hi : i < nodeCount n) (h : (LevelMem.ofMem n base ℓ m).parent i = v) :
    m (levelBase base n ℓ + 2 * nodeCount n + i) = v := by
  simpa only [LevelMem.ofMem, hi, ↓reduceIte] using h

private theorem mem_height_of_matches {base n ℓ par : ℕ} {m : ℕ → ℕ} {t : NodeTree}
    (hnil : (LevelMem.ofMem n base ℓ m).NilZero)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ m) par) :
    m (levelBase base n ℓ + 3 * nodeCount n + t.root) = t.ht := by
  have hN := hm.root_lt_nodeCount
  have := hm.root_height hnil
  simpa only [LevelMem.ofMem, hN, ↓reduceIte] using this

private theorem mem_sz_of_matches {base n ℓ par : ℕ} {m : ℕ → ℕ} {t : NodeTree}
    (hnil : (LevelMem.ofMem n base ℓ m).NilZero)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ m) par) :
    m (levelBase base n ℓ + 4 * nodeCount n + t.root) = t.vertCount n := by
  have hN := hm.root_lt_nodeCount
  have := hm.root_sz hnil
  simpa only [LevelMem.ofMem, hN, ↓reduceIte] using this

private theorem mem_mask_of_matches {base n ℓ par : ℕ} {m : ℕ → ℕ} {t : NodeTree}
    (hnil : (LevelMem.ofMem n base ℓ m).NilZero)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ m) par) :
    m (levelBase base n ℓ + 5 * nodeCount n + t.root) =
      t.aggMask (LevelMem.ofMem n base ℓ m).ownMask := by
  have hN := hm.root_lt_nodeCount
  have := hm.root_mask hnil
  simpa only [LevelMem.ofMem, hN, ↓reduceIte] using this

private theorem mem_ownMask_ofMem {base n ℓ i : ℕ} {m : ℕ → ℕ} (hi : i < nodeCount n) :
    m (levelBase base n ℓ + 6 * nodeCount n + i) = (LevelMem.ofMem n base ℓ m).ownMask i := by
  simp only [LevelMem.ofMem, hi, ↓reduceIte]

private theorem root_mem_inorder_of_ne_zero {t : NodeTree} (h : t.root ≠ 0) :
    t.root ∈ t.inorder := by
  cases t with
  | nil => exact absurd rfl h
  | node _ _ _ => simp [NodeTree.root, NodeTree.inorder]

private theorem onlyModNodes_write3 {base n ℓ x v0 v1 v2 : ℕ} {m : ℕ → ℕ} :
    OnlyModNodes base n ℓ [x] m
      (Function.update (Function.update (Function.update m
        (levelBase base n ℓ + x) v0)
        (levelBase base n ℓ + nodeCount n + x) v1)
        (levelBase base n ℓ + 2 * nodeCount n + x) v2) := by
  have h0 : OnlyModNodes base n ℓ [x] m (Function.update m (levelBase base n ℓ + x) v0) := by
    simpa only [Nat.zero_mul, Nat.add_zero] using
      OnlyModNodes.of_update (base := base) (n := n) (ℓ := ℓ) (k := 0) (v := v0) (m := m)
        (by decide) (List.mem_singleton.mpr rfl)
  have h1 : OnlyModNodes base n ℓ [x] (Function.update m (levelBase base n ℓ + x) v0)
      (Function.update (Function.update m (levelBase base n ℓ + x) v0)
        (levelBase base n ℓ + nodeCount n + x) v1) := by
    simpa only [Nat.one_mul] using
      OnlyModNodes.of_update (base := base) (n := n) (ℓ := ℓ) (k := 1) (v := v1) (by decide)
        (List.mem_singleton.mpr rfl)
  exact ((h0.trans h1).trans
    (OnlyModNodes.of_update (by decide) (List.mem_singleton.mpr rfl))).mono (by simp)

private theorem onlyModNodes_set3_ofMem {base n ℓ x v0 v1 v2 : ℕ} {m : ℕ → ℕ}
    (hxN : x < nodeCount n) :
    LevelMem.ofMem n base ℓ
      (Function.update (Function.update (Function.update m
        (levelBase base n ℓ + x) v0)
        (levelBase base n ℓ + nodeCount n + x) v1)
        (levelBase base n ℓ + 2 * nodeCount n + x) v2) =
      (((LevelMem.ofMem n base ℓ m).setF 0 x v0).setF 1 x v1).setF 2 x v2 := by
  have h0 := LevelMem.ofMem_update_field (n := n) (base := base) (ℓ := ℓ) (k := 0) (i := x)
    (v := v0) (mem := m) (by decide) hxN
  simp only [Nat.zero_mul, Nat.add_zero] at h0
  have h1 := LevelMem.ofMem_update_field (n := n) (base := base) (ℓ := ℓ) (k := 1) (i := x)
    (v := v1) (mem := Function.update m (levelBase base n ℓ + x) v0) (by decide) hxN
  simp only [Nat.one_mul] at h1
  rw [LevelMem.ofMem_update_field (by decide) hxN, h1, h0]

private theorem matches_setF3_of_notMem {n x v0 v1 v2 par : ℕ} {M : LevelMem n} {t : NodeTree}
    (hx : x ∉ t.inorder) (hm : t.Matches n M par) :
    t.Matches n (((M.setF 0 x v0).setF 1 x v1).setF 2 x v2) par :=
  LevelMem.matches_setF_of_notMem (by decide) hx
    (LevelMem.matches_setF_of_notMem (by decide) hx
      (LevelMem.matches_setF_of_notMem (by decide) hx hm))

private theorem setRootParent_spec {w base n ℓ v par : ℕ} {t : NodeTree} {S : List ℕ}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hfit : Fits w v) (hnd : t.inorder.Nodup)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ s.mem) par)
    (hS : t.root ≠ 0 → t.root ∈ S) :
    ProgSpec w (if 0 < t.root then Memory.write (levelBase base n ℓ + 2 * nodeCount n + t.root) v
      else pure ()) s 1 fun _ s' =>
      s'.frontier = s.frontier ∧ OnlyModNodes base n ℓ S s.mem s'.mem ∧
      LevelMem.ofMem n base ℓ s'.mem =
        (if t.root = 0 then LevelMem.ofMem n base ℓ s.mem
         else (LevelMem.ofMem n base ℓ s.mem).setF 2 t.root v) ∧
      t.Matches n (LevelMem.ofMem n base ℓ s'.mem) v := by
  have htN := hm.root_lt_nodeCount
  by_cases hp : 0 < t.root
  · simp only [hp, ↓reduceIte]
    have hne : t.root ≠ 0 := by omega
    refine ProgSpec.write (field_addr_lt_frontier hfr 2 (by decide) t.root htN) hfit
      ⟨rfl, OnlyModNodes.of_update (by decide) (hS hne),
       by simp only [hne, ↓reduceIte]; exact LevelMem.ofMem_update_field (by decide) htN, ?_⟩
    rw [LevelMem.ofMem_update_field (by decide) htN]
    cases t with
    | nil => simp [NodeTree.root] at hp
    | node _ _ _ => exact LevelMem.matches_setF_parent_root (by simp) hnd hm
  · simp only [hp, ↓reduceIte]
    have ht0 : t = .nil := by
      cases t with
      | nil => rfl
      | node _ _ _ =>
        obtain ⟨h1, _⟩ := hm
        simp [NodeTree.root] at hp
        omega
    exact ProgSpec.weaken (C₁ := 0) (by decide) (fun _ _ h => h)
      (ProgSpec.pure ⟨rfl, OnlyModNodes.refl s.mem, by simp [ht0, NodeTree.root],
        by rw [ht0]; trivial⟩)

private theorem setRootParent_preserves_disj {n v par : ℕ} {M₁ M₂ : LevelMem n}
    {t u : NodeTree}
    (hM : M₂ = if t.root = 0 then M₁ else M₁.setF 2 t.root v)
    (hdisj : ∀ i ∈ t.inorder, i ∉ u.inorder)
    (hm : u.Matches n M₁ par) : u.Matches n M₂ par := by
  rw [hM]
  by_cases h0 : t.root = 0
  · simp only [h0, ↓reduceIte]
    exact hm
  · simp only [h0, ↓reduceIte]
    exact LevelMem.matches_setF_of_notMem (by decide)
      (hdisj t.root (root_mem_inorder_of_ne_zero h0)) hm

private def Side.field : Side → ℕ
  | .left => 0
  | .right => 1

private def Side.flip : Side → Side
  | .left => .right
  | .right => .left

private def Side.rotProg : Side → (Fin 4 → ℕ) → Memory.Prog ℕ
  | .left => rotLeftP
  | .right => rotRightP

private def Side.pick {α : Type} : Side → α → α → α
  | .right, onRight, _ => onRight
  | .left, _, onLeft => onLeft

private def Side.rebalanceTail (dir : Side) (lb N n id cid hcL hcR : ℕ) : Memory.Prog ℕ :=
  match dir with
  | .left =>
    if hcR < hcL then do
      let _ ← rotRightP ![lb, N, n, cid]
      rotLeftP ![lb, N, n, id]
    else rotLeftP ![lb, N, n, id]
  | .right =>
    if hcL < hcR then do
      let _ ← rotLeftP ![lb, N, n, cid]
      rotRightP ![lb, N, n, id]
    else rotRightP ![lb, N, n, id]

private def Side.descStepP : Side → (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ)
  | .right => joinDescRStepP
  | .left => joinDescLStepP

private def LevelMem.child {n : ℕ} (M : LevelMem n) : Side → ℕ → ℕ
  | .left => M.left
  | .right => M.right

private theorem Side.field_lt_two (dir : Side) : dir.field < 2 := by cases dir <;> decide

private theorem Side.flip_field_ne (dir : Side) : dir.flip.field ≠ dir.field := by
  cases dir <;> decide

private theorem LevelMem.setF_child_ne_field {n k i v j : ℕ} {dir : Side} {M : LevelMem n}
    (hk : k ≠ dir.field) : (M.setF k i v).child dir j = M.child dir j := by
  cases dir <;> exact ite_eq_right fun h => hk h.1

private theorem LevelMem.setF_child_ne_node {n k i v j : ℕ} {dir : Side} {M : LevelMem n}
    (hj : j ≠ i) : (M.setF k i v).child dir j = M.child dir j := by
  cases dir <;> exact ite_eq_right fun h => hj h.2

private theorem LevelMem.setF_child_self {n i v : ℕ} {dir : Side} {M : LevelMem n} :
    (M.setF dir.field i v).child dir i = v := by cases dir <;> exact ite_eq_left ⟨rfl, rfl⟩

private theorem LevelMem.setF_parent_ne_field {n k i v j : ℕ} {M : LevelMem n} (hk : k ≠ 2) :
    (M.setF k i v).parent j = M.parent j := ite_eq_right fun h => hk h.1

private theorem LevelMem.setF_parent_ne_node {n k i v j : ℕ} {M : LevelMem n} (hj : j ≠ i) :
    (M.setF k i v).parent j = M.parent j := ite_eq_right fun h => hj h.2

private theorem LevelMem.setF_parent_self {n i v : ℕ} {M : LevelMem n} :
    (M.setF 2 i v).parent i = v := ite_eq_left ⟨rfl, rfl⟩

private theorem LevelMem.setF_aux_of_lt_three {n k i v j : ℕ} {M : LevelMem n} (hk : k < 3) :
    (M.setF k i v).height j = M.height j ∧
    (M.setF k i v).sz j = M.sz j ∧
    (M.setF k i v).mask j = M.mask j :=
  ⟨ite_eq_right fun h => by omega, ite_eq_right fun h => by omega, ite_eq_right fun h => by omega⟩

private theorem LevelMem.apply_ite_setF {n k i v : ℕ} {P : Prop} [Decidable P] {M : LevelMem n}
    (f : LevelMem n → ℕ) (h : f (M.setF k i v) = f M) :
    f (if P then M else M.setF k i v) = f M := by split_ifs <;> [rfl; exact h]

private theorem LevelMem.apply_ite_par {n par yid : ℕ} {isLeft : Bool} {M : LevelMem n}
    (f : LevelMem n → ℕ) (h0 : f (M.setF 0 par yid) = f M) (h1 : f (M.setF 1 par yid) = f M) :
    f (if par = 0 then M else if isLeft then M.setF 0 par yid else M.setF 1 par yid) = f M := by
  split_ifs <;> [rfl; exact h0; exact h1]

private theorem LevelMem.rotM1_id_fields {n id yid broot par : ℕ} {dir : Side} {isLeft : Bool}
    {M₀ : LevelMem n} (hne : id ≠ yid) (hpi : par ≠ id) :
    let M_b := if broot = 0 then M₀.setF dir.flip.field id broot
      else (M₀.setF dir.flip.field id broot).setF 2 broot id
    let M_2 := ((M_b.setF dir.field yid id).setF 2 id yid).setF 2 yid par
    let M₁ := if par = 0 then M_2 else if isLeft then M_2.setF 0 par yid else M_2.setF 1 par yid
    M₁.child dir id = M₀.child dir id ∧ M₁.child dir.flip id = broot ∧ M₁.parent id = yid := by
  have hd2 := Nat.ne_of_gt dir.field_lt_two
  have hdf2 := Nat.ne_of_gt dir.flip.field_lt_two
  refine ⟨?_, ?_, ?_⟩
  · rw [apply_ite_par (·.child dir id) (setF_child_ne_node hpi.symm) (setF_child_ne_node hpi.symm),
      setF_child_ne_node hne, setF_child_ne_field hd2, setF_child_ne_node hne,
      apply_ite_setF (·.child dir id) (setF_child_ne_field hd2),
      setF_child_ne_field dir.flip_field_ne]
  · rw [apply_ite_par (·.child dir.flip id) (setF_child_ne_node hpi.symm)
        (setF_child_ne_node hpi.symm), setF_child_ne_node hne, setF_child_ne_field hdf2,
      setF_child_ne_node hne, apply_ite_setF (·.child dir.flip id) (setF_child_ne_field hdf2),
      setF_child_self]
  · rw [apply_ite_par (·.parent id) (setF_parent_ne_field (by decide))
        (setF_parent_ne_field (by decide)), setF_parent_ne_node hne, setF_parent_self]

private theorem LevelMem.rotM1_yid_fields {n id yid broot par : ℕ} {dir : Side} {isLeft : Bool}
    {M₀ : LevelMem n} (hne : id ≠ yid) (hpy : par ≠ yid) :
    let M_b := if broot = 0 then M₀.setF dir.flip.field id broot
      else (M₀.setF dir.flip.field id broot).setF 2 broot id
    let M_2 := ((M_b.setF dir.field yid id).setF 2 id yid).setF 2 yid par
    let M₁ := if par = 0 then M_2 else if isLeft then M_2.setF 0 par yid else M_2.setF 1 par yid
    M₁.child dir yid = id ∧ M₁.child dir.flip yid = M₀.child dir.flip yid ∧
      M₁.parent yid = par := by
  have hd2 := Nat.ne_of_gt dir.field_lt_two
  have hdf2 := Nat.ne_of_gt dir.flip.field_lt_two
  refine ⟨?_, ?_, ?_⟩
  · rw [apply_ite_par (·.child dir yid) (setF_child_ne_node hpy.symm) (setF_child_ne_node hpy.symm),
      setF_child_ne_field hd2, setF_child_ne_field hd2, setF_child_self]
  · rw [apply_ite_par (·.child dir.flip yid) (setF_child_ne_node hpy.symm)
        (setF_child_ne_node hpy.symm), setF_child_ne_field hdf2, setF_child_ne_field hdf2,
      setF_child_ne_field dir.flip_field_ne.symm,
      apply_ite_setF (·.child dir.flip yid) (setF_child_ne_field hdf2),
      setF_child_ne_node hne.symm]
  · rw [apply_ite_par (·.parent yid) (setF_parent_ne_field (by decide))
        (setF_parent_ne_field (by decide)), setF_parent_self]

private theorem LevelMem.linkBlock_fields {n m lr rr par : ℕ} {M₀ M₃ M₄ M₅ : LevelMem n}
    (hM3 : M₃ = ((M₀.setF 0 m lr).setF 1 m rr).setF 2 m par)
    (hM4 : M₄ = if lr = 0 then M₃ else M₃.setF 2 lr m)
    (hM5 : M₅ = if rr = 0 then M₄ else M₄.setF 2 rr m)
    (hl : m ≠ lr) (hr : m ≠ rr) :
    M₅.left m = lr ∧ M₅.right m = rr ∧ M₅.parent m = par := by
  refine ⟨?_, ?_, ?_⟩
  · change M₅.child .left m = lr
    rw [hM5, apply_ite_setF (fun M => M.child .left m) (setF_child_ne_field (by decide)),
      hM4, apply_ite_setF (fun M => M.child .left m) (setF_child_ne_field (by decide)),
      hM3, setF_child_ne_field (by decide), setF_child_ne_field (by decide)]
    exact setF_child_self (dir := .left)
  · change M₅.child .right m = rr
    rw [hM5, apply_ite_setF (fun M => M.child .right m) (setF_child_ne_field (by decide)),
      hM4, apply_ite_setF (fun M => M.child .right m) (setF_child_ne_field (by decide)),
      hM3, setF_child_ne_field (by decide)]
    exact setF_child_self (dir := .right)
  · rw [hM5, apply_ite_setF (·.parent m) (setF_parent_ne_node hr),
      hM4, apply_ite_setF (·.parent m) (setF_parent_ne_node hl), hM3, setF_parent_self]

private def mkPair (dir : Side) (x : ℕ) (a b : NodeTree) : NodeTree :=
  match dir with
  | .left => .node x a b
  | .right => .node x b a

private theorem mem_child_of_ofMem {base n ℓ i v : ℕ} {m : ℕ → ℕ} (dir : Side)
    (hi : i < nodeCount n) (h : (LevelMem.ofMem n base ℓ m).child dir i = v) :
    m (levelBase base n ℓ + dir.field * nodeCount n + i) = v := by
  cases dir
  · simpa only [Side.field, Nat.zero_mul, Nat.add_zero] using mem_left_of_ofMem hi h
  · simpa only [Side.field, Nat.one_mul] using mem_right_of_ofMem hi h

private theorem mkPair_root (dir : Side) (x : ℕ) (a b : NodeTree) :
    (mkPair dir x a b).root = x := by
  cases dir <;> rfl

private theorem mkPair_ht (dir : Side) (x : ℕ) (a b : NodeTree) :
    (mkPair dir x a b).ht = max a.ht b.ht + 1 := by
  cases dir with
  | left => rfl
  | right => simp [mkPair, NodeTree.ht, Nat.max_comm]

private theorem mkPair_vertCount (dir : Side) (n x : ℕ) (a b : NodeTree) :
    (mkPair dir x a b).vertCount n =
      a.vertCount n + b.vertCount n + (if 1 ≤ x ∧ x ≤ n then 1 else 0) := by
  cases dir <;> (simp only [mkPair, NodeTree.vertCount]; omega)

private theorem mkPair_balanced_iff (dir : Side) (x : ℕ) (a b : NodeTree) :
    (mkPair dir x a b).Balanced ↔ a.Balanced ∧ b.Balanced ∧ a.ht ≤ b.ht + 1 ∧ b.ht ≤ a.ht + 1 := by
  cases dir with
  | left => rfl
  | right =>
    simp only [mkPair, NodeTree.Balanced]
    tauto

private theorem mkPair_nodup_iff (dir : Side) (x : ℕ) (a b : NodeTree) :
    (mkPair dir x a b).inorder.Nodup ↔
      x ∉ a.inorder ∧ x ∉ b.inorder ∧ a.inorder.Nodup ∧ b.inorder.Nodup ∧
        ∀ u ∈ a.inorder, u ∉ b.inorder := by
  cases dir with
  | left => exact NodeTree.nodup_node_iff
  | right =>
    rw [mkPair, NodeTree.nodup_node_iff]
    exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h2, h1, h4, h3, fun u hu hb => h5 u hb hu⟩,
      fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h2, h1, h4, h3, fun u hu ha => h5 u ha hu⟩⟩

private theorem mkPair_mem_inorder_iff (dir : Side) (x i : ℕ) (a b : NodeTree) :
    i ∈ (mkPair dir x a b).inorder ↔ i ∈ a.inorder ∨ i = x ∨ i ∈ b.inorder := by
  cases dir <;> (simp only [mkPair, NodeTree.inorder, List.mem_append, List.mem_singleton]; tauto)

private theorem mkPair_rot_inorder (dir : Side) (id yid : ℕ) (a b c : NodeTree) :
    (mkPair dir yid (mkPair dir id a b) c).inorder =
      (mkPair dir id a (mkPair dir yid b c)).inorder := by
  cases dir <;> simp [mkPair, NodeTree.inorder, List.append_assoc]

private theorem mkPair_matches_iff {n par x : ℕ} {M : LevelMem n} {dir : Side} {a b : NodeTree} :
    (mkPair dir x a b).Matches n M par ↔
      1 ≤ x ∧ x ≤ 3 * n ∧
      M.child dir x = a.root ∧ M.child dir.flip x = b.root ∧ M.parent x = par ∧
      M.height x = (mkPair dir x a b).ht ∧
      M.sz x = (mkPair dir x a b).vertCount n ∧
      M.mask x = (mkPair dir x a b).aggMask M.ownMask ∧
      a.Matches n M x ∧ b.Matches n M x := by
  cases dir
  · rfl
  · simp only [mkPair, Side.flip, LevelMem.child, NodeTree.Matches]
    tauto

/-- Pure `Memory.State` specification of `recomputeNodeP` (`memoryCost ≤ 12`). -/
private theorem recomputeNodeP_spec {w base n ℓ par id : ℕ} {l r : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hL : (LevelMem.ofMem n base ℓ s.mem).left id = l.root)
    (hR : (LevelMem.ofMem n base ℓ s.mem).right id = r.root)
    (hP : (LevelMem.ofMem n base ℓ s.mem).parent id = par)
    (hml : l.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hmr : r.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hnotl : id ∉ l.inorder) (hnotr : id ∉ r.inorder)
    (hhl : l.ht ≤ 3 * n + 8) (hhr : r.ht ≤ 3 * n + 8)
    (hsz : l.vertCount n + r.vertCount n + 1 ≤ 4 * n + 32) :
    ProgSpec w (recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, id]) s 12 fun _ s' =>
      s'.frontier = s.frontier ∧
      OnlyModNodes base n ℓ [id] s.mem s'.mem ∧
      (NodeTree.node id l r).Matches n (LevelMem.ofMem n base ℓ s'.mem) par := by
  have hidN : id < nodeCount n := Nat.lt_succ_of_le hid2
  have hlt := field_addr_lt_frontier hfr
  have hHl := mem_height_of_matches hnil hml
  have hHr := mem_height_of_matches hnil hmr
  have hSl := mem_sz_of_matches hnil hml
  have hSr := mem_sz_of_matches hnil hmr
  have hMl := mem_mask_of_matches hnil hml
  have hMr := mem_mask_of_matches hnil hmr
  have hOw := mem_ownMask_ofMem (base := base) (ℓ := ℓ) (m := s.mem) hidN
  have hmask_le : (l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask |||
      r.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask) |||
      (LevelMem.ofMem n base ℓ s.mem).ownMask id ≤ 3 :=
    or_le_three (or_le_three (NodeTree.aggMask_le_three hown l) (NodeTree.aggMask_le_three hown r))
      (hown id)
  let lb := levelBase base n ℓ
  let N := nodeCount n
  let d4 : Fin 4 → ℕ := ![lb, N, n, id]
  have hd0 : d4 0 = lb := rfl
  have hd1 : d4 1 = N := rfl
  have hd2 : d4 2 = n := rfl
  have hd3 : d4 3 = id := rfl
  change ProgSpec w (recomputeNodeP d4) s 12 _
  dsimp only [recomputeNodeP]
  rw [hd0, hd1, hd2, hd3]
  refine ProgSpec.weaken
    (C₁ := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))))
    (by decide) (fun _ _ h => h) ?_
  refine ProgSpec.read_children_bind hfr hidN hL hR ?_
  refine ProgSpec.read_bind (hlt 3 (by decide) l.root hml.root_lt_nodeCount) ?_
  rw [hHl]
  refine ProgSpec.read_bind (hlt 3 (by decide) r.root hmr.root_lt_nodeCount) ?_
  rw [hHr]
  refine ProgSpec.read_bind (hlt 4 (by decide) l.root hml.root_lt_nodeCount) ?_
  rw [hSl]
  refine ProgSpec.read_bind (hlt 4 (by decide) r.root hmr.root_lt_nodeCount) ?_
  rw [hSr]
  refine ProgSpec.read_bind (hlt 5 (by decide) l.root hml.root_lt_nodeCount) ?_
  rw [hMl]
  refine ProgSpec.read_bind (hlt 5 (by decide) r.root hmr.root_lt_nodeCount) ?_
  rw [hMr]
  refine ProgSpec.read_bind (hlt 6 (by decide) id hidN) ?_
  rw [hOw]
  have hfit_h : Fits w ((if l.ht < r.ht then r.ht else l.ht) + 1) := by split_ifs <;> fits
  have hfit_s : Fits w
      (if n < id then l.vertCount n + r.vertCount n else l.vertCount n + r.vertCount n + 1) := by
    split_ifs <;> fits
  refine ProgSpec.write_bind (hlt 3 (by decide) id hidN) hfit_h ?_
  refine ProgSpec.write_bind (hlt 4 (by decide) id hidN) hfit_s ?_
  refine ProgSpec.write (hlt 5 (by decide) id hidN) (by fits [hmask_le]) ?_
  dsimp only
  set m' := Function.update (Function.update (Function.update s.mem
    (lb + 3 * N + id) ((if l.ht < r.ht then r.ht else l.ht) + 1))
    (lb + 4 * N + id)
      (if n < id then l.vertCount n + r.vertCount n else l.vertCount n + r.vertCount n + 1))
    (lb + 5 * N + id) ((l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask |||
      r.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask) |||
      (LevelMem.ofMem n base ℓ s.mem).ownMask id)
  have hmod : OnlyModNodes base n ℓ [id] s.mem m' :=
    (((OnlyModNodes.of_update (by decide) (List.mem_singleton_self id)).trans
      (OnlyModNodes.of_update (by decide) (List.mem_singleton_self id))).trans
      (OnlyModNodes.of_update (by decide) (List.mem_singleton_self id))).mono (by simp)
  have hM' : LevelMem.ofMem n base ℓ m' =
      (((LevelMem.ofMem n base ℓ s.mem).setF 3 id ((if l.ht < r.ht then r.ht else l.ht) + 1)).setF 4
        id (if n < id then l.vertCount n + r.vertCount n else l.vertCount n + r.vertCount n + 1)
      ).setF 5 id ((l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask |||
        r.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask) |||
        (LevelMem.ofMem n base ℓ s.mem).ownMask id) := by
    rw [LevelMem.ofMem_update_field (by decide) hidN,
        LevelMem.ofMem_update_field (by decide) hidN,
        LevelMem.ofMem_update_field (by decide) hidN]
  refine ⟨rfl, hmod, hid1, hid2, ?_, ?_, ?_, ?_, ?_, ?_,
    hmod.preserves_tree_single hidN hnotl hml, hmod.preserves_tree_single hidN hnotr hmr⟩
  all_goals rw [hM']
  · simp [LevelMem.setF, hL]
  · simp [LevelMem.setF, hR]
  · simp [LevelMem.setF, hP]
  · simp only [LevelMem.setF, and_self, ↓reduceIte, NodeTree.ht]
    split_ifs <;> omega
  · simp only [LevelMem.setF, and_self, ↓reduceIte, NodeTree.vertCount]
    split_ifs <;> omega
  · simp only [LevelMem.setF, and_self, ↓reduceIte, NodeTree.aggMask, Nat.reduceEqDiff, false_and]
    rw [Nat.or_assoc, Nat.or_comm (r.aggMask _), ← Nat.or_assoc]

private theorem recomputeNodeP_spec_mkPair {w base n ℓ par id : ℕ} {dir : Side} {a b : NodeTree}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hA : (LevelMem.ofMem n base ℓ s.mem).child dir id = a.root)
    (hB : (LevelMem.ofMem n base ℓ s.mem).child dir.flip id = b.root)
    (hP : (LevelMem.ofMem n base ℓ s.mem).parent id = par)
    (hma : a.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hmb : b.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hnota : id ∉ a.inorder) (hnotb : id ∉ b.inorder)
    (hha : a.ht ≤ 3 * n + 8) (hhb : b.ht ≤ 3 * n + 8)
    (hsz : a.vertCount n + b.vertCount n + 1 ≤ 4 * n + 32) :
    ProgSpec w (recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, id]) s 12 fun _ s' =>
      s'.frontier = s.frontier ∧
      OnlyModNodes base n ℓ [id] s.mem s'.mem ∧
      (mkPair dir id a b).Matches n (LevelMem.ofMem n base ℓ s'.mem) par := by
  cases dir with
  | left =>
    exact recomputeNodeP_spec hfr hwords hnil hown hid1 hid2 hA hB hP hma hmb hnota hnotb hha hhb
      hsz
  | right =>
    exact recomputeNodeP_spec hfr hwords hnil hown hid1 hid2 hB hA hP hmb hma hnotb hnota hhb hha
      (by omega)

/-- Parent-pointer relinking tail of `rotPreP`. -/
private theorem rotPre_linkPar_spec {w base n ℓ id yid par : ℕ} {isLeft : Bool} {S : List ℕ}
    {m₂ : ℕ → ℕ} {fr : ℕ} {M₂ : LevelMem n}
    (hfr : levelBase base n ℓ + levelStride n ≤ fr)
    (hfit_y : Fits w yid) (hparN : par < nodeCount n)
    (hpS : 0 < par → par ∈ S)
    (hM2 : LevelMem.ofMem n base ℓ m₂ = M₂)
    (hm2_left : m₂ (levelBase base n ℓ + par) = M₂.left par)
    (hpl : par = 0 ∨ (if isLeft then M₂.left par = id else M₂.left par ≠ id)) :
    ProgSpec w (do
        if 0 < par then do
          let pL ← Memory.read (levelBase base n ℓ + par)
          if pL = id then Memory.write (levelBase base n ℓ + par) yid
          else Memory.write (levelBase base n ℓ + nodeCount n + par) yid
        else pure ()
        pure yid) ⟨m₂, fr⟩ 2 fun res s' =>
      res = yid ∧
      s'.frontier = fr ∧
      OnlyModNodes base n ℓ S m₂ s'.mem ∧
      LevelMem.ofMem n base ℓ s'.mem =
        (if par = 0 then M₂ else if isLeft then M₂.setF 0 par yid else M₂.setF 1 par yid) := by
  have hlt := field_addr_lt_frontier (s := ⟨m₂, fr⟩) hfr
  by_cases hpp : 0 < par
  · have hp0 : par ≠ 0 := by omega
    simp only [hpp, ↓reduceIte]
    refine ProgSpec.weaken (C₁ := 1 + (1 + 0)) (by decide) (fun _ _ h => h) ?_
    refine ProgSpec.read_bind
      (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) par hparN) ?_
    dsimp only
    rw [hm2_left]
    rcases hpl with rfl | hpl_eq
    · omega
    · cases isLeft with
      | true =>
        simp only [↓reduceIte] at hpl_eq ⊢
        rw [hpl_eq]
        simp only [↓reduceIte]
        refine ProgSpec.write_bind
          (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) par hparN) hfit_y ?_
        refine ProgSpec.pure ⟨rfl, rfl, ?_, ?_⟩
        · simpa only [Nat.zero_mul, Nat.add_zero] using
            OnlyModNodes.of_update (base := base) (n := n) (ℓ := ℓ) (k := 0) (v := yid) (m := m₂)
              (by decide) (hpS hpp)
        · simp only [hp0, ↓reduceIte]
          have hu := LevelMem.ofMem_update_field (n := n) (base := base) (ℓ := ℓ) (k := 0)
            (i := par) (v := yid) (mem := m₂) (by decide) hparN
          simp only [Nat.zero_mul, Nat.add_zero] at hu
          exact hu.trans (by rw [hM2])
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hpl_eq ⊢
        simp only [hpl_eq, ↓reduceIte]
        refine ProgSpec.write_bind
          (by simpa only [Nat.one_mul] using hlt 1 (by decide) par hparN) hfit_y ?_
        refine ProgSpec.pure ⟨rfl, rfl, ?_, ?_⟩
        · simpa only [Nat.one_mul] using
            OnlyModNodes.of_update (base := base) (n := n) (ℓ := ℓ) (k := 1) (v := yid) (m := m₂)
              (by decide) (hpS hpp)
        · simp only [hp0, ↓reduceIte]
          have hu := LevelMem.ofMem_update_field (n := n) (base := base) (ℓ := ℓ) (k := 1)
            (i := par) (v := yid) (mem := m₂) (by decide) hparN
          simp only [Nat.one_mul] at hu
          exact hu.trans (by rw [hM2])
  · have hp0 : par = 0 := by omega
    simp only [hpp, ↓reduceIte]
    exact ProgSpec.weaken (C₁ := 0) (by decide) (fun _ _ h => h)
      (ProgSpec.pure ⟨rfl, rfl, OnlyModNodes.refl m₂, by simp only [hp0, ↓reduceIte, hM2]⟩)

/-- Shared pointer-rewiring specification for `rotPreP aF bF` (`aF, bF < 2`),
used by `rotP_spec` for both left and right rotations. -/
private theorem rotPreP_spec {w base n ℓ aF bF id yid bid par : ℕ} {isLeft : Bool}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (haF : aF < 2) (hbF : bF < 2)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n) (hy1 : 1 ≤ yid) (hy2 : yid ≤ 3 * n)
    (hbid : bid ≤ 3 * n) (hpar : par ≤ 3 * n)
    (hpar_ne_id : par ≠ id) (hpar_ne_y : par ≠ yid)
    (hy_eq : s.mem (levelBase base n ℓ + bF * nodeCount n + id) = yid)
    (hb_eq : s.mem (levelBase base n ℓ + aF * nodeCount n + yid) = bid)
    (hp_eq : s.mem (levelBase base n ℓ + 2 * nodeCount n + id) = par)
    (hpl : par = 0 ∨ (if isLeft then (LevelMem.ofMem n base ℓ s.mem).left par = id
                      else (LevelMem.ofMem n base ℓ s.mem).left par ≠ id)) :
    let M1 := if bid = 0 then (LevelMem.ofMem n base ℓ s.mem).setF bF id bid
      else ((LevelMem.ofMem n base ℓ s.mem).setF bF id bid).setF 2 bid id
    let M2 := ((M1.setF aF yid id).setF 2 id yid).setF 2 yid par
    ProgSpec w (rotPreP aF bF ![levelBase base n ℓ, nodeCount n, n, id]) s 12 fun res s₁ =>
      res = yid ∧
      s₁.frontier = s.frontier ∧
      OnlyModNodes base n ℓ ([id, yid, bid, par].filter (· ≠ 0)) s.mem s₁.mem ∧
      LevelMem.ofMem n base ℓ s₁.mem =
        (if par = 0 then M2 else if isLeft then M2.setF 0 par yid else M2.setF 1 par yid) := by
  have hidN : id < nodeCount n := Nat.lt_succ_of_le hid2
  have hyN : yid < nodeCount n := Nat.lt_succ_of_le hy2
  have hbN : bid < nodeCount n := Nat.lt_succ_of_le hbid
  have hparN : par < nodeCount n := Nat.lt_succ_of_le hpar
  have hlt := field_addr_lt_frontier hfr
  set S := ([id, yid, bid, par].filter (· ≠ 0))
  have hidS : id ∈ S := by simp [S]; omega
  have hyS : yid ∈ S := by simp [S]; omega
  let lb := levelBase base n ℓ
  let N := nodeCount n
  let M1 := if bid = 0 then (LevelMem.ofMem n base ℓ s.mem).setF bF id bid
    else ((LevelMem.ofMem n base ℓ s.mem).setF bF id bid).setF 2 bid id
  let M2 := ((M1.setF aF yid id).setF 2 id yid).setF 2 yid par
  let d4 : Fin 4 → ℕ := ![lb, N, n, id]
  change ProgSpec w (rotPreP aF bF d4) s 12 _
  dsimp only [rotPreP, d4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + 0)))))))))
    (by decide) (fun _ _ h => h) ?_
  refine ProgSpec.read_bind (hlt bF (by omega) id hidN) ?_
  rw [hy_eq]
  refine ProgSpec.read_bind (hlt aF (by omega) yid hyN) ?_
  rw [hb_eq]
  refine ProgSpec.read_bind (hlt 2 (by decide) id hidN) ?_
  rw [hp_eq]
  refine ProgSpec.write_bind (hlt bF (by omega) id hidN) (by fits) ?_
  set m0 := Function.update s.mem (lb + bF * N + id) bid
  have hM0 : LevelMem.ofMem n base ℓ m0 = (LevelMem.ofMem n base ℓ s.mem).setF bF id bid :=
    LevelMem.ofMem_update_field (by omega) hidN
  have hmod0 : OnlyModNodes base n ℓ S s.mem m0 := OnlyModNodes.of_update (by omega) hidS
  have htail : ∀ (m₁ : ℕ → ℕ), OnlyModNodes base n ℓ S s.mem m₁ →
      LevelMem.ofMem n base ℓ m₁ = M1 →
      ProgSpec w (do
        Memory.write (lb + aF * N + yid) id
        Memory.write (lb + 2 * N + id) yid
        Memory.write (lb + 2 * N + yid) par
        if 0 < par then do
          let pL ← Memory.read (lb + par)
          if pL = id then Memory.write (lb + par) yid else Memory.write (lb + N + par) yid
        else pure ()
        pure yid) ⟨m₁, s.frontier⟩ (1 + (1 + (1 + 2))) fun res s' =>
        res = yid ∧ s'.frontier = s.frontier ∧ OnlyModNodes base n ℓ S s.mem s'.mem ∧
        LevelMem.ofMem n base ℓ s'.mem =
          (if par = 0 then M2 else if isLeft then M2.setF 0 par yid else M2.setF 1 par yid) := by
    intro m₁ hmod1 hM1
    refine ProgSpec.write_bind (hlt aF (by omega) yid hyN) (by fits) ?_
    refine ProgSpec.write_bind (hlt 2 (by decide) id hidN) (by fits) ?_
    refine ProgSpec.write_bind (hlt 2 (by decide) yid hyN) (by fits) ?_
    dsimp only
    set m2 := Function.update (Function.update (Function.update m₁ (lb + aF * N + yid) id)
      (lb + 2 * N + id) yid) (lb + 2 * N + yid) par
    have hM2 : LevelMem.ofMem n base ℓ m2 = M2 := by
      rw [LevelMem.ofMem_update_field (by decide) hyN,
          LevelMem.ofMem_update_field (by decide) hidN,
          LevelMem.ofMem_update_field (by omega) hyN, hM1]
    have hmod2 : OnlyModNodes base n ℓ S s.mem m2 :=
      (((hmod1.trans (OnlyModNodes.of_update (by omega) hyS)).trans
        (OnlyModNodes.of_update (by decide) hidS)).trans
        (OnlyModNodes.of_update (by decide) hyS)).mono (by simp)
    have hM2_left : M2.left par = (LevelMem.ofMem n base ℓ s.mem).left par := by
      change M2.child .left par = (LevelMem.ofMem n base ℓ s.mem).child .left par
      rw [LevelMem.setF_child_ne_node hpar_ne_y, LevelMem.setF_child_ne_node hpar_ne_id,
        LevelMem.setF_child_ne_node hpar_ne_y,
        LevelMem.apply_ite_setF (fun M => M.child .left par)
          (LevelMem.setF_child_ne_field (by decide)),
        LevelMem.setF_child_ne_node hpar_ne_id]
    have hm2_left : m2 (lb + par) = M2.left par := by
      have hpar_eq := congrFun (congrArg LevelMem.left hM2) par
      simpa only [LevelMem.ofMem, hparN, ↓reduceIte] using hpar_eq
    refine (rotPre_linkPar_spec (id := id) (yid := yid) (par := par) (S := S) hfr
      (hwords.of_le (by omega)) hparN (fun h => by simp [S]; omega) hM2 hm2_left
      (hM2_left ▸ hpl)).weaken le_rfl ?_
    rintro res s₂ ⟨hres, hfr2, hmodp, hM_fin⟩
    exact ⟨hres, hfr2, (hmod2.trans hmodp).mono (by simp), hM_fin⟩
  by_cases hbp : 0 < bid
  · have hb0 : bid ≠ 0 := by omega
    simp only [hbp, ↓reduceIte]
    refine ProgSpec.write_bind (hlt 2 (by decide) bid hbN) (hwords.of_le (by omega)) ?_
    refine htail _ ((hmod0.trans (OnlyModNodes.of_update (S := S) (by decide)
      (by simp [S, hb0]))).mono (by simp)) ?_
    rw [LevelMem.ofMem_update_field (by decide) hbN, hM0]
    simp only [M1, hb0, ↓reduceIte]
  · have hb0 : bid = 0 := by omega
    simp only [hbp, ↓reduceIte]
    refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + 2))) (by decide) (fun _ _ h => h) ?_
    exact htail m0 hmod0 (by simp only [M1, hb0, ↓reduceIte, hM0])

/-- Disjointness consequences of `Nodup` for a rotation configuration `mkPair dir id a (mkPair dir
yid b c)`. -/
private theorem mkPair_rot_nodup {dir : Side} {id yid : ℕ} {a b c : NodeTree}
    (hnd : (mkPair dir id a (mkPair dir yid b c)).inorder.Nodup) :
    id ≠ yid ∧ id ∉ a.inorder ∧ id ∉ b.inorder ∧ id ∉ c.inorder ∧
    yid ∉ a.inorder ∧ yid ∉ b.inorder ∧ yid ∉ c.inorder ∧
    b.inorder.Nodup ∧ (∀ x ∈ a.inorder, x ∉ b.inorder) ∧ (∀ x ∈ b.inorder, x ∉ c.inorder) := by
  obtain ⟨hni_a, hni_r, _, hnd_r, ha_r⟩ := (mkPair_nodup_iff dir id a _).mp hnd
  obtain ⟨hny_b, hny_c, hnd_b, _, hb_c⟩ := (mkPair_nodup_iff dir yid b c).mp hnd_r
  refine ⟨fun h => hni_r ((mkPair_mem_inorder_iff dir yid _ b c).mpr (Or.inr (Or.inl h))),
    hni_a,
    fun h => hni_r ((mkPair_mem_inorder_iff dir yid _ b c).mpr (Or.inl h)),
    fun h => hni_r ((mkPair_mem_inorder_iff dir yid _ b c).mpr (Or.inr (Or.inr h))),
    fun h => ha_r yid h ((mkPair_mem_inorder_iff dir yid _ b c).mpr (Or.inr (Or.inl rfl))),
    hny_b, hny_c, hnd_b,
    fun x hx hb => ha_r x hx ((mkPair_mem_inorder_iff dir yid _ b c).mpr (Or.inl hb)),
    hb_c⟩

/-- Matches-preservation helper after `rotPreP`, parameterized by rotation direction `dir`. -/
private theorem rotP_pre_matches {w base n ℓ id yid par : ℕ} {dir : Side} {isLeft : Bool}
    {a b c : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hnd : (mkPair dir id a (mkPair dir yid b c)).inorder.Nodup)
    (hpl : ParentLink n (LevelMem.ofMem n base ℓ s.mem) par
      (mkPair dir id a (mkPair dir yid b c)) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n) (hy1 : 1 ≤ yid) (hy2 : yid ≤ 3 * n)
    (hBx : (LevelMem.ofMem n base ℓ s.mem).child dir.flip id = yid)
    (hPx : (LevelMem.ofMem n base ℓ s.mem).parent id = par)
    (hAy : (LevelMem.ofMem n base ℓ s.mem).child dir yid = b.root)
    (hma : a.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hmb : b.Matches n (LevelMem.ofMem n base ℓ s.mem) yid)
    (hmc : c.Matches n (LevelMem.ofMem n base ℓ s.mem) yid) :
    let M1 := if b.root = 0 then (LevelMem.ofMem n base ℓ s.mem).setF dir.flip.field id b.root
      else ((LevelMem.ofMem n base ℓ s.mem).setF dir.flip.field id b.root).setF 2 b.root id
    let M2 := ((M1.setF dir.field yid id).setF 2 id yid).setF 2 yid par
    par ≠ id ∧ par ≠ yid ∧ par ∉ b.inorder ∧
    ProgSpec w (rotPreP dir.field dir.flip.field ![levelBase base n ℓ, nodeCount n, n, id]) s 12
      fun res s₁ =>
        res = yid ∧ s₁.frontier = s.frontier ∧
        OnlyModNodes base n ℓ ([id, yid, b.root, par].filter (· ≠ 0)) s.mem s₁.mem ∧
        LevelMem.ofMem n base ℓ s₁.mem =
          (if par = 0 then M2 else if isLeft then M2.setF 0 par yid else M2.setF 1 par yid) ∧
        (LevelMem.ofMem n base ℓ s₁.mem).NilZero ∧
        (∀ i, (LevelMem.ofMem n base ℓ s₁.mem).ownMask i ≤ 3) ∧
        a.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id ∧
        b.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id ∧
        c.Matches n (LevelMem.ofMem n base ℓ s₁.mem) yid := by
  obtain ⟨_, hni_a, hni_b, hni_c, hny_a, hny_b, hny_c, hnd_b, ha_b, hb_c⟩ := mkPair_rot_nodup hnd
  have hb_na : b.root ∉ a.inorder := fun h =>
    ha_b _ h (root_mem_inorder_of_ne_zero (by have := (hma.mem_bounds h).1; omega))
  have hb_nc : b.root ∉ c.inorder := fun h =>
    hb_c _ (root_mem_inorder_of_ne_zero (by have := (hmc.mem_bounds h).1; omega)) h
  have hin_mem : ∀ x, x ∈ (mkPair dir id a (mkPair dir yid b c)).inorder ↔
      x ∈ a.inorder ∨ x = id ∨ x ∈ b.inorder ∨ x = yid ∨ x ∈ c.inorder := fun x => by
    rw [mkPair_mem_inorder_iff, mkPair_mem_inorder_iff]
  have hidN : id < nodeCount n := Nat.lt_succ_of_le hid2
  have hyN : yid < nodeCount n := Nat.lt_succ_of_le hy2
  have hbN := hmb.root_lt_nodeCount
  have hb3 : b.root ≤ 3 * n := Nat.le_of_lt_succ hbN
  have hpar3 : par ≤ 3 * n := by rcases hpl with rfl | ⟨_, h2, _⟩ <;> omega
  have hparN : par < nodeCount n := Nat.lt_succ_of_le hpar3
  have hpar_not : par ∉ (mkPair dir id a (mkPair dir yid b c)).inorder := by
    rcases hpl with rfl | ⟨_, _, hn', _⟩
    · intro h
      have h0 : 1 ≤ 0 := by
        rcases (hin_mem 0).mp h with ha | h1 | hb | h2 | hc
        · exact (hma.mem_bounds ha).1
        · omega
        · exact (hmb.mem_bounds hb).1
        · omega
        · exact (hmc.mem_bounds hc).1
      omega
    · exact hn'
  have hpar_ne_id : par ≠ id := fun h => hpar_not ((hin_mem par).mpr (Or.inr (Or.inl h)))
  have hpar_ne_y : par ≠ yid := fun h =>
    hpar_not ((hin_mem par).mpr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hpar_na : par ∉ a.inorder := fun h => hpar_not ((hin_mem par).mpr (Or.inl h))
  have hpar_nb : par ∉ b.inorder := fun h =>
    hpar_not ((hin_mem par).mpr (Or.inr (Or.inr (Or.inl h))))
  have hpar_nc : par ∉ c.inorder := fun h =>
    hpar_not ((hin_mem par).mpr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hS_sub : ∀ i ∈ [id, yid, b.root, par].filter (· ≠ 0), i < nodeCount n :=
    all_of_filter_ne_zero fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> assumption
  have hpre := rotPreP_spec (w := w) (aF := dir.field) (bF := dir.flip.field) (id := id)
    (yid := yid) (bid := b.root) (par := par) (isLeft := isLeft) hfr hwords
    (by cases dir <;> decide) (by cases dir <;> decide) hid1 hid2 hy1 hy2 hb3 hpar3
    hpar_ne_id hpar_ne_y (mem_child_of_ofMem dir.flip hidN hBx) (mem_child_of_ofMem dir hyN hAy)
    (mem_parent_of_ofMem hidN hPx)
    (by
      rcases hpl with rfl | ⟨_, _, _, hpe⟩
      · exact Or.inl rfl
      · right
        rw [mkPair_root] at hpe
        cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpe ⊢
        · exact fun h => hpe.2 ((hin_mem _).mpr (Or.inr (Or.inl h)))
        · exact hpe)
  refine ⟨hpar_ne_id, hpar_ne_y, hpar_nb, hpre.weaken le_rfl ?_⟩
  rintro res s₁ ⟨hres, hfr1, hmod1, hM1_eq⟩
  obtain ⟨hnil1, hown1⟩ := hmod1.preserves_nilZero_ownMask hS_sub (by simp) hnil hown
  have hmb1 : b.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id := by
    rw [hM1_eq]
    have hm1 : b.Matches n (if b.root = 0 then
        (LevelMem.ofMem n base ℓ s.mem).setF dir.flip.field id b.root
      else ((LevelMem.ofMem n base ℓ s.mem).setF dir.flip.field id b.root).setF 2 b.root id)
      id := by
      cases b with
      | nil => trivial
      | node bid bl br =>
        have hb0 : bid ≠ 0 := by obtain ⟨h1, _⟩ := hmb; omega
        simp only [NodeTree.root, hb0, ↓reduceIte]
        exact LevelMem.matches_setF_parent_root (by simp) hnd_b
          (LevelMem.matches_setF_of_notMem (by cases dir <;> decide) hni_b hmb)
    have hm2 := LevelMem.matches_setF_of_notMem (k := 2) (v := par) (by decide) hny_b
      (LevelMem.matches_setF_of_notMem (k := 2) (v := yid) (by decide) hni_b
        (LevelMem.matches_setF_of_notMem (k := dir.field) (v := id)
          (by cases dir <;> decide) hny_b hm1))
    by_cases hp0 : par = 0
    · simp only [hp0, ↓reduceIte]
      simpa only [hp0] using hm2
    · cases isLeft <;> simp only [hp0, Bool.false_eq_true, ↓reduceIte] <;>
        exact LevelMem.matches_setF_of_notMem (by decide) hpar_nb hm2
  have hpres_disj : ∀ {t : NodeTree} {p : ℕ}, id ∉ t.inorder → yid ∉ t.inorder →
      b.root ∉ t.inorder → par ∉ t.inorder →
      t.Matches n (LevelMem.ofMem n base ℓ s.mem) p →
      t.Matches n (LevelMem.ofMem n base ℓ s₁.mem) p :=
    fun h1 h2 h3 h4 ht => hmod1.preserves_tree hS_sub (fun i hi hmem => by
      simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem.1 with rfl | rfl | rfl | rfl
      · exact h1 hi
      · exact h2 hi
      · exact h3 hi
      · exact h4 hi) ht
  exact ⟨hres, hfr1, hmod1, hM1_eq, hnil1, hown1,
    hpres_disj hni_a hny_a hb_na hpar_na hma, hmb1,
    hpres_disj hni_c hny_c hb_nc hpar_nc hmc⟩

/-- Parent-link and parent-preservation check after a rotation in direction `dir`. -/
private theorem rotP_post_parentLink {n id yid par : ℕ} {dir : Side} {isLeft : Bool}
    {b tOrig tNew : NodeTree} {M₀ M₁ M_fin : LevelMem n}
    (hpar_ne_id : par ≠ id) (hpar_ne_y : par ≠ yid) (hpar_nb : par ∉ b.inorder)
    (hpl : ParentLink n M₀ par tOrig isLeft)
    (hin_eq : tNew.inorder = tOrig.inorder) (hrt_new : tNew.root = yid)
    (hM1_eq : M₁ =
      let M_b := if b.root = 0 then M₀.setF dir.flip.field id b.root
        else (M₀.setF dir.flip.field id b.root).setF 2 b.root id
      let M_2 := ((M_b.setF dir.field yid id).setF 2 id yid).setF 2 yid par
      if par = 0 then M_2 else if isLeft then M_2.setF 0 par yid else M_2.setF 1 par yid)
    (hpL : M_fin.left par = M₁.left par) (hpR : M_fin.right par = M₁.right par)
    (hpP : M_fin.parent par = M₁.parent par) (hpH : M_fin.height par = M₁.height par)
    (hpS : M_fin.sz par = M₁.sz par) (hpM : M_fin.mask par = M₁.mask par) :
    ParentLink n M_fin par tNew isLeft ∧ ParPreserved M₀ M_fin par isLeft := by
  let M_b := if b.root = 0 then M₀.setF dir.flip.field id b.root
    else (M₀.setF dir.flip.field id b.root).setF 2 b.root id
  let M_2 := ((M_b.setF dir.field yid id).setF 2 id yid).setF 2 yid par
  change M₁ = if par = 0 then M_2 else if isLeft then M_2.setF 0 par yid else M_2.setF 1 par yid
    at hM1_eq
  have h2L : M_2.left par = M₀.left par := by
    change M_2.child .left par = M₀.child .left par
    rw [LevelMem.setF_child_ne_node hpar_ne_y, LevelMem.setF_child_ne_node hpar_ne_id,
      LevelMem.setF_child_ne_node hpar_ne_y,
      LevelMem.apply_ite_setF (fun M => M.child .left par)
        (LevelMem.setF_child_ne_field (by decide)),
      LevelMem.setF_child_ne_node hpar_ne_id]
  have h2R : M_2.right par = M₀.right par := by
    change M_2.child .right par = M₀.child .right par
    rw [LevelMem.setF_child_ne_node hpar_ne_y, LevelMem.setF_child_ne_node hpar_ne_id,
      LevelMem.setF_child_ne_node hpar_ne_y,
      LevelMem.apply_ite_setF (fun M => M.child .right par)
        (LevelMem.setF_child_ne_field (by decide)),
      LevelMem.setF_child_ne_node hpar_ne_id]
  have h2aux : ∀ f : LevelMem n → ℕ,
      (∀ (M : LevelMem n) k i v, k < 3 → f (M.setF k i v) = f M) → f M_2 = f M₀ := fun f hf => by
    rw [hf _ _ _ _ (by decide), hf _ _ _ _ (by decide),
      hf _ _ _ _ (Nat.lt_succ_of_lt dir.field_lt_two),
      LevelMem.apply_ite_setF f (hf _ _ _ _ (by decide)),
      hf _ _ _ _ (Nat.lt_succ_of_lt dir.flip.field_lt_two)]
  have h2H : M_2.height par = M₀.height par :=
    h2aux (·.height par) fun _ _ _ _ hk => (LevelMem.setF_aux_of_lt_three hk).1
  have h2S : M_2.sz par = M₀.sz par :=
    h2aux (·.sz par) fun _ _ _ _ hk => (LevelMem.setF_aux_of_lt_three hk).2.1
  have h2M : M_2.mask par = M₀.mask par :=
    h2aux (·.mask par) fun _ _ _ _ hk => (LevelMem.setF_aux_of_lt_three hk).2.2
  have h2P : par ≠ 0 → M_2.parent par = M₀.parent par := fun hp0 => by
    have hne_b : par ≠ b.root := fun h => hpar_nb (h ▸ root_mem_inorder_of_ne_zero (h ▸ hp0))
    rw [LevelMem.setF_parent_ne_node hpar_ne_y, LevelMem.setF_parent_ne_node hpar_ne_id,
      LevelMem.setF_parent_ne_node hpar_ne_y,
      LevelMem.apply_ite_setF (·.parent par) (LevelMem.setF_parent_ne_node hne_b),
      LevelMem.setF_parent_ne_node hpar_ne_id]
  constructor
  · rcases hpl with rfl | ⟨hp1, hp2, hpnot, hpl_eq⟩
    · exact Or.inl rfl
    · right
      have hp0 : par ≠ 0 := by omega
      refine ⟨hp1, hp2, hin_eq ▸ hpnot, ?_⟩
      cases isLeft with
      | true =>
        simp only [↓reduceIte]
        rw [hrt_new, hpL, hM1_eq]
        simp [hp0, LevelMem.setF]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hpl_eq ⊢
        rw [hrt_new]
        refine ⟨by rw [hpR, hM1_eq]; simp [hp0, LevelMem.setF], ?_⟩
        rw [hin_eq, hpL, hM1_eq]
        simp only [hp0, Bool.false_eq_true, ↓reduceIte, LevelMem.setF, Nat.one_ne_zero,
          false_and, h2L]
        exact hpl_eq.2
  · intro hp0
    rw [hpP, hpH, hpS, hpM, hM1_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · cases isLeft <;> simp [hp0, LevelMem.setF, h2P hp0]
    · cases isLeft <;> simp [hp0, LevelMem.setF, h2H]
    · cases isLeft <;> simp [hp0, LevelMem.setF, h2S]
    · cases isLeft <;> simp [hp0, LevelMem.setF, h2M]
    · cases isLeft with
      | true =>
        simp only [↓reduceIte]
        rw [hpR, hM1_eq]
        simp [hp0, LevelMem.setF, h2R]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hpL, hM1_eq]
        simp [hp0, LevelMem.setF, h2L]

/-- Unified specification of `rotLeftP` (`dir = .left`) and `rotRightP` (`dir = .right`),
with `memoryCost ≤ 36`. -/
private theorem rotP_spec {w base n ℓ id yid par : ℕ} {dir : Side} {isLeft : Bool}
    {a b c : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hnd : (mkPair dir id a (mkPair dir yid b c)).inorder.Nodup)
    (hpl : ParentLink n (LevelMem.ofMem n base ℓ s.mem) par
      (mkPair dir id a (mkPair dir yid b c)) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n) (hy1 : 1 ≤ yid) (hy2 : yid ≤ 3 * n)
    (hAx : (LevelMem.ofMem n base ℓ s.mem).child dir id = a.root)
    (hBx : (LevelMem.ofMem n base ℓ s.mem).child dir.flip id = yid)
    (hPx : (LevelMem.ofMem n base ℓ s.mem).parent id = par)
    (hAy : (LevelMem.ofMem n base ℓ s.mem).child dir yid = b.root)
    (hBy : (LevelMem.ofMem n base ℓ s.mem).child dir.flip yid = c.root)
    (hma : a.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hmb : b.Matches n (LevelMem.ofMem n base ℓ s.mem) yid)
    (hmc : c.Matches n (LevelMem.ofMem n base ℓ s.mem) yid)
    (hht : a.ht ≤ 3 * n + 8 ∧ b.ht ≤ 3 * n + 8 ∧ c.ht ≤ 3 * n + 8 ∧
      max a.ht b.ht + 1 ≤ 3 * n + 8)
    (hsz : a.vertCount n + b.vertCount n + c.vertCount n + 2 ≤ 4 * n + 32) :
    ProgSpec w (dir.rotProg ![levelBase base n ℓ, nodeCount n, n, id]) s 36 fun res s' =>
      res = yid ∧
      s'.frontier = s.frontier ∧
      OnlyModNodes base n ℓ ([id, yid, b.root, par].filter (· ≠ 0)) s.mem s'.mem ∧
      (mkPair dir yid (mkPair dir id a b) c).Matches n (LevelMem.ofMem n base ℓ s'.mem) par ∧
      ParentLink n (LevelMem.ofMem n base ℓ s'.mem) par
        (mkPair dir yid (mkPair dir id a b) c) isLeft ∧
      ParPreserved (LevelMem.ofMem n base ℓ s.mem) (LevelMem.ofMem n base ℓ s'.mem) par isLeft := by
  obtain ⟨hid_ne_y, hni_a, hni_b, hni_c, hny_a, hny_b, hny_c, _, _, _⟩ := mkPair_rot_nodup hnd
  have hidN : id < nodeCount n := Nat.lt_succ_of_le hid2
  have hyN : yid < nodeCount n := Nat.lt_succ_of_le hy2
  obtain ⟨hpar_ne_id, hpar_ne_y, hpar_nb, hpre⟩ :=
    rotP_pre_matches hfr hwords hnil hown hnd hpl hid1 hid2 hy1 hy2 hBx hPx hAy hma hmb hmc
  have hprog : dir.rotProg ![levelBase base n ℓ, nodeCount n, n, id] = (do
      let y ← rotPreP dir.field dir.flip.field ![levelBase base n ℓ, nodeCount n, n, id]
      recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, id]
      recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, y]
      pure y) := by
    cases dir <;> simp [Side.rotProg, Side.field, Side.flip, rotLeftP, rotRightP]
  rw [hprog]
  refine ProgSpec.weaken (C₁ := 12 + (12 + (12 + 0))) (by decide) (fun _ _ h => h) ?_
  refine ProgSpec.bind hpre ?_
  rintro yres s₁ ⟨hyres, hfr1, hmod1, hM1_eq, hnil1, hown1, hma1, hmb1, hmc1⟩
  rw [hyres]
  obtain ⟨hidA1, hidB1, hidP1⟩ :=
    LevelMem.rotM1_id_fields (broot := b.root) (dir := dir) (isLeft := isLeft)
      (M₀ := LevelMem.ofMem n base ℓ s.mem) hid_ne_y hpar_ne_id
  rw [← hM1_eq, hAx] at hidA1
  rw [← hM1_eq] at hidB1 hidP1
  refine ProgSpec.bind (recomputeNodeP_spec_mkPair (dir := dir) (hfr1 ▸ hfr) hwords hnil1 hown1
    hid1 hid2 hidA1 hidB1 hidP1 hma1 hmb1 hni_a hni_b hht.1 hht.2.1 (by omega)) ?_
  rintro _ s₂ ⟨hfr2, hmod2, hm_id⟩
  have hS_id : ∀ i ∈ [id], i < nodeCount n := fun _ hi => (List.mem_singleton.mp hi) ▸ hidN
  obtain ⟨hnil2, hown2⟩ := hmod2.preserves_nilZero_ownMask hS_id (by simp; omega) hnil1 hown1
  have hmc2 := hmod2.preserves_tree_single hidN hni_c hmc1
  obtain ⟨hyL2, hyR2, hyP2, _, _, _, _⟩ :=
    hmod2.ofMem_eq_of_notMem hS_id (j := yid) (by simp [hid_ne_y.symm])
  obtain ⟨hyA1, hyB1, hyP1⟩ :=
    LevelMem.rotM1_yid_fields (broot := b.root) (dir := dir) (isLeft := isLeft)
      (M₀ := LevelMem.ofMem n base ℓ s.mem) hid_ne_y hpar_ne_y
  rw [← hM1_eq] at hyA1 hyB1 hyP1
  have hyA2 : (LevelMem.ofMem n base ℓ s₂.mem).child dir yid = (mkPair dir id a b).root := by
    cases dir <;> [exact hyL2.trans (hyA1.trans (mkPair_root ..).symm);
      exact hyR2.trans (hyA1.trans (mkPair_root ..).symm)]
  have hyB2 : (LevelMem.ofMem n base ℓ s₂.mem).child dir.flip yid = c.root := by
    cases dir <;> [exact hyR2.trans (hyB1.trans hBy); exact hyL2.trans (hyB1.trans hBy)]
  have hyP2' : (LevelMem.ofMem n base ℓ s₂.mem).parent yid = par := hyP2.trans hyP1
  have hny_ab : yid ∉ (mkPair dir id a b).inorder := fun h => by
    rcases (mkPair_mem_inorder_iff dir id yid a b).mp h with h1 | h2 | h3
    · exact hny_a h1
    · exact hid_ne_y h2.symm
    · exact hny_b h3
  refine ProgSpec.bind (recomputeNodeP_spec_mkPair (dir := dir) (hfr2 ▸ hfr1 ▸ hfr) hwords
    hnil2 hown2 hy1 hy2 hyA2 hyB2 hyP2' hm_id hmc2 hny_ab hny_c
    (by rw [mkPair_ht]; exact hht.2.2.2) hht.2.2.1
    (by rw [mkPair_vertCount]; split_ifs <;> omega)) ?_
  rintro _ s₃ ⟨hfr3, hmod3, hm_y⟩
  have hmod_all : OnlyModNodes base n ℓ ([id, yid, b.root, par].filter (· ≠ 0)) s.mem s₃.mem :=
    ((hmod1.trans hmod2).trans hmod3).mono fun i hi => by
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with (h | rfl) | rfl
      · exact h
      · simp; omega
      · simp; omega
  obtain ⟨hpL, hpR, hpP, hpH, hpS, hpM, _⟩ :=
    ((hmod2.trans hmod3).mono (S₂ := [id, yid]) (by simp)).ofMem_eq_of_notMem
      (fun _ hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> assumption)
      (j := par) (by simp [hpar_ne_id, hpar_ne_y])
  obtain ⟨hpl', hpres'⟩ := rotP_post_parentLink hpar_ne_id hpar_ne_y hpar_nb hpl
    (mkPair_rot_inorder dir id yid a b c) (mkPair_root dir yid _ c) hM1_eq
    hpL hpR hpP hpH hpS hpM
  exact ProgSpec.pure ⟨rfl, hfr3.trans (hfr2.trans hfr1), hmod_all, hm_y, hpl', hpres'⟩

/-- Helper: parent of `sub` inside `plug ctx sub` when `plug ctx sub` matches `M` at parent `0`. -/
private theorem zipper_parent_root {n : ℕ} {M : LevelMem n} {ctx : List ZipperFrame}
    {sub : NodeTree} (hm : (plug ctx sub).Matches n M 0) :
    match ctx with
    | [] => sub.Matches n M 0
    | f :: ctx' =>
      1 ≤ f.node ∧ f.node ≤ 3 * n ∧
      sub.Matches n M f.node ∧
      (match f.side with
       | .left => (plug ctx' (.node f.node sub f.sibling)).Matches n M 0
       | .right => (plug ctx' (.node f.node f.sibling sub)).Matches n M 0) := by
  cases ctx with
  | nil => exact hm
  | cons f ctx' =>
    have hplug : ∀ (c : List ZipperFrame) (t : NodeTree) (p : ℕ),
        (plug c t).Matches n M p → ∃ p', t.Matches n M p' := by
      intro c
      induction c with
      | nil => intro t p ht; exact ⟨p, ht⟩
      | cons g cs ih =>
        intro t p ht
        cases g with
        | mk side x sib =>
          cases side <;>
            (obtain ⟨p', hp'⟩ := ih _ p ht
             exact ⟨x, by first | exact hp'.2.2.2.2.2.2.2.2.1 | exact hp'.2.2.2.2.2.2.2.2.2⟩)
    cases f with
    | mk side x sib =>
      cases side with
      | left =>
        obtain ⟨p', hp'⟩ := hplug ctx' (.node x sub sib) 0 hm
        exact ⟨hp'.1, hp'.2.1, hp'.2.2.2.2.2.2.2.2.1, hm⟩
      | right =>
        obtain ⟨p', hp'⟩ := hplug ctx' (.node x sib sub) 0 hm
        exact ⟨hp'.1, hp'.2.1, hp'.2.2.2.2.2.2.2.2.2, hm⟩

/-- Helper: walking up `ctx` with `findRootStepP` reaches `(plug ctx sub).root` in `≤ ctx.length`
reads without modifying memory. -/
private theorem findRootLoop_spec {w base n ℓ : ℕ} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) :
    ∀ (ctx : List ZipperFrame) (fuel x0 : ℕ) (sub : NodeTree),
      ctx.length ≤ fuel → sub ≠ .nil → (plug ctx sub).Matches n (LevelMem.ofMem n base ℓ s.mem) 0 →
      let d : Fin 4 → ℕ := ![levelBase base n ℓ, nodeCount n, n, x0]
      let p0 := s.mem (levelBase base n ℓ + 2 * nodeCount n + sub.root)
      ProgSpec w (boundedWhile (fun _ st => 0 < st.2) findRootStepP d fuel (sub.root, p0)) s
        ctx.length fun res s' => s' = s ∧ res.1 = (plug ctx sub).root := by
  intro ctx
  induction ctx with
  | nil =>
    intro fuel x0 sub _ hne hm
    cases sub with
    | nil => exact absurd rfl hne
    | node x l r =>
      have hxN : x < nodeCount n := Nat.lt_succ_of_le hm.2.1
      have hp0 := mem_parent_of_ofMem hxN hm.2.2.2.2.1
      dsimp only [NodeTree.root]
      rw [hp0, boundedWhile_of_not (fun _ (st : ℕ × ℕ) => 0 < st.2) _ _ _ _ (by simp)]
      exact ProgSpec.pure ⟨rfl, rfl⟩
  | cons f ctx' ih =>
    intro fuel x0 sub hle hne hm
    cases fuel with
    | zero => simp at hle
    | succ fuel' =>
      obtain ⟨hf1, hf2, hmsub, _⟩ := zipper_parent_root hm
      cases sub with
      | nil => exact absurd rfl hne
      | node x l r =>
        have hxN : x < nodeCount n := Nat.lt_succ_of_le hmsub.2.1
        have hfN : f.node < nodeCount n := Nat.lt_succ_of_le hf2
        have hpx := mem_parent_of_ofMem hxN hmsub.2.2.2.2.1
        set nxt : NodeTree := match f.side with
          | .left => .node f.node (.node x l r) f.sibling
          | .right => .node f.node f.sibling (.node x l r)
        have hnxt_ne : nxt ≠ .nil := by cases hfs : f.side <;> simp [nxt, hfs]
        have hnxt_root : nxt.root = f.node := by
          cases hfs : f.side <;> simp [nxt, hfs, NodeTree.root]
        have hnxt_plug : plug ctx' nxt = plug (f :: ctx') (.node x l r) := by
          cases f with | mk side fid sib => cases side <;> rfl
        have hih := ih fuel' x0 nxt (by simp at hle; omega) hnxt_ne (hnxt_plug.symm ▸ hm)
        let d : Fin 4 → ℕ := ![levelBase base n ℓ, nodeCount n, n, x0]
        dsimp only [NodeTree.root]
        rw [hpx]
        change ProgSpec w (boundedWhile (fun _ st => 0 < st.2) findRootStepP d (fuel' + 1)
          (x, f.node)) s _ _
        rw [boundedWhile_unfold_pos (guard := fun _ (st : ℕ × ℕ) => 0 < st.2) (by omega)]
        refine ProgSpec.weaken (C₁ := (1 + 0) + ctx'.length) (by simp; omega) (fun _ _ h => h) ?_
        refine ProgSpec.bind (Q := fun q s₁ =>
            q = (f.node, s.mem (levelBase base n ℓ + 2 * nodeCount n + f.node)) ∧ s₁ = s) ?_ ?_
        · dsimp only [findRootStepP, d]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ProgSpec.read_bind (field_addr_lt_frontier hfr 2 (by decide) f.node hfN)
            (ProgSpec.pure ⟨rfl, rfl⟩)
        · rintro _ _ ⟨rfl, rfl⟩
          rw [← hnxt_root]
          exact hih.weaken le_rfl fun _ _ ⟨hs, hr⟩ =>
            ⟨hs, hr.trans (congrArg NodeTree.root hnxt_plug)⟩

/-- Canonical `Memory.Triple` specification of `findRootP` (read-only, `cost ≤ t.ht + 1`). -/
theorem findRootP_spec {w base n ℓ x : ℕ} {t : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hx : x ∈ t.inorder) :
    Memory.Triple w s (findRootP ![levelBase base n ℓ, nodeCount n, n, x]) (t.ht + 1)
      fun res s' => s' = s ∧ res = t.root := by
  refine ProgSpec.to_triple ?_
  have hht : t.ht ≤ 3 * n := hm.ht_le
  obtain ⟨ctx, l, r, hplug⟩ := exists_zipper_of_mem_inorder hx
  have hxN : x < nodeCount n := Nat.lt_succ_of_le (hm.mem_bounds hx).2
  have hlen : ctx.length + 1 ≤ t.ht := by
    have h1 := length_add_ht_le_plug_ht ctx (.node x l r)
    rw [hplug] at h1
    simp only [NodeTree.ht] at h1
    omega
  have hloop := findRootLoop_spec (w := w) hfr ctx (3 * n + 1) x (.node x l r) (by omega)
    (by simp) (hplug ▸ hm)
  let d : Fin 4 → ℕ := ![levelBase base n ℓ, nodeCount n, n, x]
  change ProgSpec w (findRootP d) s _ _
  dsimp only [findRootP, d]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 1 + (ctx.length + 0)) (by omega) (fun _ _ h => h) ?_
  refine ProgSpec.read_bind (field_addr_lt_frontier hfr 2 (by decide) x hxN) ?_
  refine ProgSpec.bind hloop ?_
  rintro res _ ⟨rfl, hr⟩
  exact ProgSpec.pure ⟨rfl, hr.trans (congrArg NodeTree.root hplug)⟩

/-- Helper: descent loop of `findFlaggedP` finds a flagged node in `≤ 4 * t.ht` reads. -/
private theorem findFlaggedLoop_spec {w base n ℓ bit : ℕ} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero) :
    ∀ (t : NodeTree) (fuel par : ℕ), t.ht ≤ fuel →
      t.Matches n (LevelMem.ofMem n base ℓ s.mem) par →
      0 < (t.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit) →
      ∀ (r0 : ℕ),
      let d : Fin 5 → ℕ := ![levelBase base n ℓ, nodeCount n, n, r0, bit]
      Memory.Triple w s (boundedWhile (fun _ st => 0 < st.2) findFlaggedStepP d fuel (t.root, 1))
        (4 * t.ht) fun res s' =>
          s' = s ∧
          res.1 ∈ t.inorder ∧
          0 < ((LevelMem.ofMem n base ℓ s.mem).ownMask res.1 &&& bit) ∧
          res.2 = 0 := by
  intro t fuel par hle hm hmask r0
  refine ProgSpec.to_triple ?_
  revert fuel par hle hm hmask r0
  induction t with
  | nil =>
    intro _ _ _ _ hmask _
    simp [NodeTree.aggMask] at hmask
  | node x l r ihl ihr =>
    intro fuel par hle hm hmask r0
    cases fuel with
    | zero => simp [NodeTree.ht] at hle
    | succ fuel' =>
      obtain ⟨_, hx2, hLx, hRx, _, _, _, _, hml, hmr⟩ := hm
      have hxN : x < nodeCount n := Nat.lt_succ_of_le hx2
      have hlt := field_addr_lt_frontier hfr
      let d : Fin 5 → ℕ := ![levelBase base n ℓ, nodeCount n, n, r0, bit]
      dsimp only [NodeTree.root]
      change ProgSpec w (boundedWhile (fun _ st => 0 < st.2) findFlaggedStepP d (fuel' + 1) (x, 1))
        s _ _
      rw [boundedWhile_unfold_pos
        (guard := fun (_ : Fin 5 → ℕ) (st : ℕ × ℕ) => 0 < st.2) Nat.zero_lt_one]
      have hstep : ProgSpec w (findFlaggedStepP (d, (x, 1))) s 4 fun q s₁ =>
          s₁ = s ∧
          (if 0 < (l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit) then q = (l.root, 1)
           else if 0 < ((LevelMem.ofMem n base ℓ s.mem).ownMask x &&& bit) then q = (x, 0)
           else q = (r.root, 1)) := by
        dsimp only [findFlaggedStepP, d]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine ProgSpec.weaken (C₁ := 1 + (1 + 2)) (by decide) (fun _ _ h => h) ?_
        refine ProgSpec.read_bind
          (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) x hxN) ?_
        rw [mem_left_of_ofMem hxN hLx]
        refine ProgSpec.read_bind (hlt 5 (by decide) l.root hml.root_lt_nodeCount) ?_
        rw [mem_mask_of_matches hnil hml]
        by_cases hLpos : 0 < (l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit)
        · simp only [hLpos, ↓reduceIte]
          exact ProgSpec.weaken (C₁ := 0) (by decide) (fun _ _ h => h) (ProgSpec.pure ⟨rfl, rfl⟩)
        · simp only [hLpos, ↓reduceIte]
          refine ProgSpec.weaken (C₁ := 1 + 1) (by decide) (fun _ _ h => h) ?_
          refine ProgSpec.read_bind (hlt 6 (by decide) x hxN) ?_
          rw [mem_ownMask_ofMem (base := base) (ℓ := ℓ) (m := s.mem) hxN]
          by_cases hOwpos : 0 < ((LevelMem.ofMem n base ℓ s.mem).ownMask x &&& bit)
          · simp only [hOwpos, ↓reduceIte]
            exact ProgSpec.weaken (C₁ := 0) (by decide) (fun _ _ h => h) (ProgSpec.pure ⟨rfl, rfl⟩)
          · simp only [hOwpos, ↓reduceIte]
            refine ProgSpec.weaken (C₁ := 1 + 0) (by decide) (fun _ _ h => h) ?_
            refine ProgSpec.read_bind
              (by simpa only [Nat.one_mul] using hlt 1 (by decide) x hxN) ?_
            rw [mem_right_of_ofMem hxN hRx]
            exact ProgSpec.pure ⟨rfl, rfl⟩
      refine ProgSpec.bind_dep hstep ?_
      rintro q s₁ ⟨hs1, hq⟩
      rw [hs1]
      by_cases hLpos : 0 < (l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit)
      · simp only [hLpos, ↓reduceIte] at hq
        rw [hq]
        refine ⟨4 * l.ht, by simp [NodeTree.ht]; omega,
          (ihl fuel' x (by simp [NodeTree.ht] at hle; omega) hml hLpos r0).weaken le_rfl ?_⟩
        rintro _ _ ⟨hs2, hm', hb', hz'⟩
        exact ⟨hs2, List.mem_append_left _ (List.mem_append_left _ hm'), hb', hz'⟩
      · simp only [hLpos, ↓reduceIte] at hq
        by_cases hOwpos : 0 < ((LevelMem.ofMem n base ℓ s.mem).ownMask x &&& bit)
        · simp only [hOwpos, ↓reduceIte] at hq
          rw [hq, boundedWhile_of_not (fun _ (st : ℕ × ℕ) => 0 < st.2) _ _ _ _ (by simp)]
          exact ⟨0, by simp only [NodeTree.ht]; omega,
            ProgSpec.pure ⟨rfl, by simp [NodeTree.inorder], hOwpos, rfl⟩⟩
        · simp only [hOwpos, ↓reduceIte] at hq
          have hRpos : 0 < (r.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit) := by
            have hL0 : l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit = 0 := by omega
            have hO0 : (LevelMem.ofMem n base ℓ s.mem).ownMask x &&& bit = 0 := by omega
            simp only [NodeTree.aggMask] at hmask
            rw [Nat.and_comm, Nat.and_or_distrib_left, Nat.and_or_distrib_left,
              Nat.and_comm bit, Nat.and_comm bit, Nat.and_comm bit, hL0, hO0,
              Nat.zero_or, Nat.zero_or] at hmask
            exact hmask
          rw [hq]
          refine ⟨4 * r.ht, by simp [NodeTree.ht]; omega,
            (ihr fuel' x (by simp [NodeTree.ht] at hle; omega) hmr hRpos r0).weaken le_rfl ?_⟩
          rintro _ _ ⟨hs2, hm', hb', hz'⟩
          exact ⟨hs2, List.mem_append_right _ hm', hb', hz'⟩

/-- Canonical `Memory.Triple` specification of `findFlaggedP` (read-only, `cost ≤ 4 * t.ht`). -/
theorem findFlaggedP_spec {w base n ℓ bit par : ℕ} {t : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ s.mem) par)
    (hmask : 0 < (t.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit)) :
    Memory.Triple w s (findFlaggedP ![levelBase base n ℓ, nodeCount n, n, t.root, bit])
      (4 * t.ht) fun res s' =>
        s' = s ∧
        res ∈ t.inorder ∧
        0 < ((LevelMem.ofMem n base ℓ s.mem).ownMask res &&& bit) := by
  refine ProgSpec.to_triple ?_
  have hht : t.ht ≤ 3 * n := hm.ht_le
  have hloop := ProgSpec.of_triple
    (findFlaggedLoop_spec (w := w) hfr hnil t (3 * n + 1) par (by omega) hm hmask t.root)
  let d : Fin 5 → ℕ := ![levelBase base n ℓ, nodeCount n, n, t.root, bit]
  change ProgSpec w (findFlaggedP d) s _ _
  dsimp only [findFlaggedP, d]
  simp only [Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 4 * t.ht + 0) (by omega) (fun _ _ h => h) ?_
  refine ProgSpec.bind hloop ?_
  rintro res _ ⟨rfl, hmem, hbit, _⟩
  exact ProgSpec.pure ⟨rfl, hmem, hbit⟩

/-- Every frame on the zipper `ctx` matches `M` in `left`, `right`, `parent`, `height`, `sz`, and
sibling subtrees (leaving only `mask` along the spine unverified). -/
private def SpineMatches (n : ℕ) (M : LevelMem n) : List ZipperFrame → NodeTree → Prop
  | [], _ => True
  | ⟨.left, id, sib⟩ :: ctx, child =>
    1 ≤ id ∧ id ≤ 3 * n ∧ M.left id = child.root ∧ M.right id = sib.root ∧
    M.parent id = (match ctx with | [] => 0 | g :: _ => g.node) ∧
    M.height id = max child.ht sib.ht + 1 ∧
    M.sz id = child.vertCount n + (if 1 ≤ id ∧ id ≤ n then 1 else 0) + sib.vertCount n ∧
    sib.Matches n M id ∧ SpineMatches n M ctx (.node id child sib)
  | ⟨.right, id, sib⟩ :: ctx, child =>
    1 ≤ id ∧ id ≤ 3 * n ∧ M.left id = sib.root ∧ M.right id = child.root ∧
    M.parent id = (match ctx with | [] => 0 | g :: _ => g.node) ∧
    M.height id = max sib.ht child.ht + 1 ∧
    M.sz id = sib.vertCount n + (if 1 ≤ id ∧ id ≤ n then 1 else 0) + child.vertCount n ∧
    sib.Matches n M id ∧ SpineMatches n M ctx (.node id sib child)

private theorem SpineMatches.congr {n x : ℕ} {M₁ M₂ : LevelMem n}
    (hnode : ∀ i, M₂.left i = M₁.left i ∧ M₂.right i = M₁.right i ∧ M₂.parent i = M₁.parent i ∧
      M₂.height i = M₁.height i ∧ M₂.sz i = M₁.sz i)
    (hsib : ∀ (u : NodeTree) (p : ℕ), x ∉ u.inorder → u.Matches n M₁ p → u.Matches n M₂ p) :
    ∀ {ctx : List ZipperFrame} {child : NodeTree},
      (plug ctx child).inorder.Nodup → x ∈ child.inorder →
      SpineMatches n M₁ ctx child → SpineMatches n M₂ ctx child
  | [], _, _, _, _ => trivial
  | ⟨side, id, sib⟩ :: ctx, child, hnd, hx, hsp => by
    let parentTree : NodeTree :=
      match side with | .left => .node id child sib | .right => .node id sib child
    have hnd' : (plug ctx parentTree).inorder.Nodup := by cases side <;> exact hnd
    have hmid := nodup_of_plug hnd'
    have hnx : x ∉ sib.inorder := by
      cases side with
      | left => exact (NodeTree.nodup_node_iff.mp hmid).2.2.2.2 x hx
      | right => exact fun hs => (NodeTree.nodup_node_iff.mp hmid).2.2.2.2 x hs hx
    obtain ⟨d1, d2, d3, d4, d5⟩ := hnode id
    cases side with
    | left =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hsp
      exact ⟨h1, h2, d1.trans h3, d2.trans h4, d3.trans h5, d4.trans h6, d5.trans h7,
        hsib sib id hnx h8,
        SpineMatches.congr hnode hsib hnd (by simp [NodeTree.inorder, hx]) h9⟩
    | right =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hsp
      exact ⟨h1, h2, d1.trans h3, d2.trans h4, d3.trans h5, d4.trans h6, d5.trans h7,
        hsib sib id hnx h8,
        SpineMatches.congr hnode hsib hnd (by simp [NodeTree.inorder, hx]) h9⟩

private theorem spineMatches_setF_mask {n x v : ℕ} {M : LevelMem n}
    {ctx : List ZipperFrame} {child : NodeTree}
    (hnd : (plug ctx child).inorder.Nodup) (hx : x ∈ child.inorder)
    (hsp : SpineMatches n M ctx child) : SpineMatches n (M.setF 5 x v) ctx child :=
  SpineMatches.congr (fun _ => by simp [LevelMem.setF])
    (fun _ _ hnx hu => LevelMem.matches_setF_of_notMem (by decide) hnx hu) hnd hx hsp

/-- Extract `SpineMatches` from a full `NodeTree.Matches` along any zipper decomposition. -/
private theorem matches_to_spine {n : ℕ} {M : LevelMem n} :
    ∀ (ctx : List ZipperFrame) (sub : NodeTree),
      (plug ctx sub).Matches n M 0 →
      sub.Matches n M (match ctx with | [] => 0 | g :: _ => g.node) ∧ SpineMatches n M ctx sub
  | [], sub, hm => ⟨hm, trivial⟩
  | ⟨.left, id, sib⟩ :: ctx, sub, hm => by
    obtain ⟨hm', hsp⟩ := matches_to_spine ctx (.node id sub sib) hm
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, hml, hmr⟩ := hm'
    exact ⟨hml, h1, h2, h3, h4, h5, h6, h7, hmr, hsp⟩
  | ⟨.right, id, sib⟩ :: ctx, sub, hm => by
    obtain ⟨hm', hsp⟩ := matches_to_spine ctx (.node id sib sub) hm
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, hml, hmr⟩ := hm'
    exact ⟨hmr, h1, h2, h3, h4, h5, h6, h7, hml, hsp⟩

/-- One step of `updateAncStepP` refreshes `mask` at `x` and returns its parent `par`. -/
private theorem updateAncStepP_spec {w base n ℓ x par x0 : ℕ} {l r : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 3 * n) (hnl : x ∉ l.inorder) (hnr : x ∉ r.inorder)
    (hLx : (LevelMem.ofMem n base ℓ s.mem).left x = l.root)
    (hRx : (LevelMem.ofMem n base ℓ s.mem).right x = r.root)
    (hPx : (LevelMem.ofMem n base ℓ s.mem).parent x = par)
    (hHx : (LevelMem.ofMem n base ℓ s.mem).height x = max l.ht r.ht + 1)
    (hSx : (LevelMem.ofMem n base ℓ s.mem).sz x =
      l.vertCount n + (if 1 ≤ x ∧ x ≤ n then 1 else 0) + r.vertCount n)
    (hml : l.Matches n (LevelMem.ofMem n base ℓ s.mem) x)
    (hmr : r.Matches n (LevelMem.ofMem n base ℓ s.mem) x) :
    ProgSpec w (updateAncStepP (![levelBase base n ℓ, nodeCount n, n, x0], x)) s 7 fun res s' =>
      res = par ∧
      s'.frontier = s.frontier ∧
      OnlyModNodes base n ℓ [x] s.mem s'.mem ∧
      (∃ v, LevelMem.ofMem n base ℓ s'.mem = (LevelMem.ofMem n base ℓ s.mem).setF 5 x v) ∧
      (NodeTree.node x l r).Matches n (LevelMem.ofMem n base ℓ s'.mem) par := by
  have hxN : x < nodeCount n := Nat.lt_succ_of_le hx2
  have hlt := field_addr_lt_frontier hfr
  set newM := (l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask |||
    r.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask) |||
    (LevelMem.ofMem n base ℓ s.mem).ownMask x
  have hfitM : Fits w newM := hwords.of_le ((or_le_three
    (or_le_three (NodeTree.aggMask_le_three hown l) (NodeTree.aggMask_le_three hown r))
    (hown x)).trans (by omega))
  let d : Fin 4 → ℕ := ![levelBase base n ℓ, nodeCount n, n, x0]
  change ProgSpec w (updateAncStepP (d, x)) s 7 _
  dsimp only [updateAncStepP, d]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + (1 + (1 + 1)))))) (by decide)
    (fun _ _ h => h) ?_
  refine ProgSpec.read_children_bind hfr hxN hLx hRx ?_
  refine ProgSpec.read_bind (hlt 5 (by decide) l.root hml.root_lt_nodeCount) ?_
  rw [mem_mask_of_matches hnil hml]
  refine ProgSpec.read_bind (hlt 5 (by decide) r.root hmr.root_lt_nodeCount) ?_
  rw [mem_mask_of_matches hnil hmr]
  refine ProgSpec.read_bind (hlt 6 (by decide) x hxN) ?_
  rw [mem_ownMask_ofMem (base := base) (ℓ := ℓ) (m := s.mem) hxN]
  refine ProgSpec.write_bind (hlt 5 (by decide) x hxN) hfitM ?_
  refine ProgSpec.read (hlt 2 (by decide) x hxN) ?_
  have hPx' : Function.update s.mem (levelBase base n ℓ + 5 * nodeCount n + x) newM
      (levelBase base n ℓ + 2 * nodeCount n + x) = par := by
    rw [Function.update_of_ne (fun h => by have := (field_addr_inj hxN hxN h).1; omega)]
    exact mem_parent_of_ofMem hxN hPx
  have hof := LevelMem.ofMem_update_field (n := n) (base := base) (ℓ := ℓ) (k := 5) (i := x)
    (v := newM) (mem := s.mem) (by decide) hxN
  refine ⟨hPx', rfl, OnlyModNodes.of_update (by decide) (List.mem_singleton_self x),
    ⟨newM, hof⟩, ?_⟩
  rw [hof]
  refine ⟨hx1, hx2, by simp [LevelMem.setF, hLx], by simp [LevelMem.setF, hRx],
    by simp [LevelMem.setF, hPx], by simp [LevelMem.setF, hHx, NodeTree.ht],
    by simp [LevelMem.setF, hSx, NodeTree.vertCount], ?_,
    LevelMem.matches_setF_of_notMem (by decide) hnl hml,
    LevelMem.matches_setF_of_notMem (by decide) hnr hmr⟩
  have hown_eq : ((LevelMem.ofMem n base ℓ s.mem).setF 5 x newM).ownMask =
      (LevelMem.ofMem n base ℓ s.mem).ownMask := rfl
  rw [hown_eq]
  simp only [LevelMem.setF, and_self, ↓reduceIte, NodeTree.aggMask, newM]
  rw [Nat.or_assoc, Nat.or_comm (r.aggMask _), ← Nat.or_assoc]

/-- Loop specification of `updateAncestorsP`: refreshes `mask` along `x :: ctx` in
`≤ 7 * (ctx.length + 1)` memory operations. -/
private theorem updateAncestorsLoop_spec {w base n ℓ x0 : ℕ} (hwords : Fits w (4 * n + 32)) :
    ∀ (ctx : List ZipperFrame) (fuel x : ℕ) (l r : NodeTree) (s : Memory.State),
      ctx.length + 1 ≤ fuel →
      levelBase base n ℓ + levelStride n ≤ s.frontier →
      (LevelMem.ofMem n base ℓ s.mem).NilZero →
      (∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3) →
      (plug ctx (.node x l r)).inorder.Nodup →
      1 ≤ x → x ≤ 3 * n →
      (LevelMem.ofMem n base ℓ s.mem).left x = l.root →
      (LevelMem.ofMem n base ℓ s.mem).right x = r.root →
      (LevelMem.ofMem n base ℓ s.mem).parent x = (match ctx with | [] => 0 | g :: _ => g.node) →
      (LevelMem.ofMem n base ℓ s.mem).height x = max l.ht r.ht + 1 →
      (LevelMem.ofMem n base ℓ s.mem).sz x =
        l.vertCount n + (if 1 ≤ x ∧ x ≤ n then 1 else 0) + r.vertCount n →
      l.Matches n (LevelMem.ofMem n base ℓ s.mem) x →
      r.Matches n (LevelMem.ofMem n base ℓ s.mem) x →
      SpineMatches n (LevelMem.ofMem n base ℓ s.mem) ctx (.node x l r) →
      ProgSpec w (boundedWhile (fun _ cur => 0 < cur) updateAncStepP
        ![levelBase base n ℓ, nodeCount n, n, x0] fuel x) s (7 * (ctx.length + 1)) fun _ s' =>
          s'.frontier = s.frontier ∧
          OnlyModNodes base n ℓ (x :: ctx.map (·.node)) s.mem s'.mem ∧
          (plug ctx (.node x l r)).Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  intro ctx
  induction ctx with
  | nil =>
    intro fuel x l r s hle hfr hnil hown hnd hx1 hx2 hLx hRx hPx hHx hSx hml hmr _
    cases fuel with
    | zero => omega
    | succ fuel' =>
      obtain ⟨hnl, hnr, _, _, _⟩ := NodeTree.nodup_node_iff.mp hnd
      rw [boundedWhile_unfold_pos (guard := fun _ cur => 0 < cur) (by omega)]
      refine ProgSpec.weaken (C₁ := 7 + 0) (by simp) (fun _ _ h => h) ?_
      refine ProgSpec.bind (updateAncStepP_spec hfr hwords hnil hown hx1 hx2 hnl hnr
        hLx hRx hPx hHx hSx hml hmr) ?_
      rintro res s₁ ⟨hres, hfr1, hmod1, _, hm1⟩
      rw [hres, boundedWhile_of_not (fun _ cur => 0 < cur) _ _ _ _ (by decide)]
      exact ProgSpec.pure ⟨hfr1, hmod1, hm1⟩
  | cons f ctx' ih =>
    intro fuel x l r s hle hfr hnil hown hnd hx1 hx2 hLx hRx hPx hHx hSx hml hmr hsp
    cases fuel with
    | zero => omega
    | succ fuel' =>
      obtain ⟨hnl, hnr, _, _, _⟩ := NodeTree.nodup_node_iff.mp (nodup_of_plug hnd)
      rw [boundedWhile_unfold_pos (guard := fun _ cur => 0 < cur) (by omega)]
      refine ProgSpec.weaken (C₁ := 7 + 7 * (ctx'.length + 1))
        (by simp; omega) (fun _ _ h => h) ?_
      refine ProgSpec.bind (updateAncStepP_spec hfr hwords hnil hown hx1 hx2 hnl hnr
        hLx hRx hPx hHx hSx hml hmr) ?_
      rintro res s₁ ⟨hres, hfr1, hmod1, ⟨v, hM1⟩, hm1⟩
      rw [hres]
      have hxN : x < nodeCount n := Nat.lt_succ_of_le hx2
      have hS_x : ∀ i ∈ [x], i < nodeCount n := fun _ hi => (List.mem_singleton.mp hi) ▸ hxN
      obtain ⟨hnil1, hown1⟩ := hmod1.preserves_nilZero_ownMask hS_x (by simp; omega) hnil hown
      have hsp1 : SpineMatches n (LevelMem.ofMem n base ℓ s₁.mem) (f :: ctx') (.node x l r) := by
        rw [hM1]
        exact spineMatches_setF_mask hnd (by simp [NodeTree.inorder]) hsp
      cases f with
      | mk side fid sib =>
        have hrec : ProgSpec w (boundedWhile (fun _ cur => 0 < cur) updateAncStepP
            ![levelBase base n ℓ, nodeCount n, n, x0] fuel' fid) s₁ (7 * (ctx'.length + 1))
            fun _ s₂ =>
              s₂.frontier = s₁.frontier ∧
              OnlyModNodes base n ℓ (fid :: ctx'.map (·.node)) s₁.mem s₂.mem ∧
              (plug (⟨side, fid, sib⟩ :: ctx') (.node x l r)).Matches n
                (LevelMem.ofMem n base ℓ s₂.mem) 0 := by
          cases side with
          | left =>
            obtain ⟨hf1, hf2, hfL, hfR, hfP, hfH, hfS, hmsib, hsp'⟩ := hsp1
            exact ih fuel' fid (.node x l r) sib s₁ (by simp at hle; omega) (hfr1 ▸ hfr)
              hnil1 hown1 hnd hf1 hf2 hfL hfR hfP hfH hfS hm1 hmsib hsp'
          | right =>
            obtain ⟨hf1, hf2, hfL, hfR, hfP, hfH, hfS, hmsib, hsp'⟩ := hsp1
            exact ih fuel' fid sib (.node x l r) s₁ (by simp at hle; omega) (hfr1 ▸ hfr)
              hnil1 hown1 hnd hf1 hf2 hfL hfR hfP hfH hfS hmsib hm1 hsp'
        refine hrec.weaken le_rfl fun _ _ ⟨hfr2, hmod2, hm2⟩ =>
          ⟨hfr2.trans hfr1, (hmod1.trans hmod2).mono (by simp), hm2⟩

/-- Canonical `Memory.Triple` specification of `updateAncestorsP` after updating `ownMask[x]`:
restores `t.Matches` in `≤ 7 * t.ht` memory operations. -/
theorem updateAncestorsP_spec {w base n ℓ x : ℕ} {t : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hnd : t.inorder.Nodup) (hx : x ∈ t.inorder)
    {M_old : LevelMem n} (hm_old : t.Matches n M_old 0)
    (hM_diff : ∀ i, (LevelMem.ofMem n base ℓ s.mem).left i = M_old.left i ∧
      (LevelMem.ofMem n base ℓ s.mem).right i = M_old.right i ∧
      (LevelMem.ofMem n base ℓ s.mem).parent i = M_old.parent i ∧
      (LevelMem.ofMem n base ℓ s.mem).height i = M_old.height i ∧
      (LevelMem.ofMem n base ℓ s.mem).sz i = M_old.sz i ∧
      (LevelMem.ofMem n base ℓ s.mem).mask i = M_old.mask i)
    (hown_diff : ∀ i, i ≠ x → (LevelMem.ofMem n base ℓ s.mem).ownMask i = M_old.ownMask i) :
    Memory.Triple w s (updateAncestorsP ![levelBase base n ℓ, nodeCount n, n, x]) (7 * t.ht)
      fun _ s' =>
        s'.frontier = s.frontier ∧
        OnlyModNodes base n ℓ t.inorder s.mem s'.mem ∧
        t.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  refine ProgSpec.to_triple ?_
  have hht : t.ht ≤ 3 * n := hm_old.ht_le
  obtain ⟨ctx, l, r, hplug⟩ := exists_zipper_of_mem_inorder hx
  have hlen : ctx.length + 1 ≤ t.ht := by
    have h1 := length_add_ht_le_plug_ht ctx (.node x l r)
    rw [hplug] at h1
    simp only [NodeTree.ht] at h1
    omega
  have hm_congr_no_x : ∀ (u : NodeTree) (p : ℕ), x ∉ u.inorder →
      u.Matches n M_old p → u.Matches n (LevelMem.ofMem n base ℓ s.mem) p :=
    fun u p hnx hu => NodeTree.Matches.congr (fun i hi => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hM_diff i
      exact ⟨h1, h2, h3, h4, h5, h6, hown_diff i fun h => hnx (h ▸ hi)⟩) hu
  obtain ⟨hmx_old, hsp_old⟩ := matches_to_spine ctx (.node x l r) (hplug ▸ hm_old)
  obtain ⟨hx1, hx2, hLx, hRx, hPx, hHx, hSx, _, hml_old, hmr_old⟩ := hmx_old
  obtain ⟨dx1, dx2, dx3, dx4, dx5, _⟩ := hM_diff x
  have hnd' : (plug ctx (.node x l r)).inorder.Nodup := hplug ▸ hnd
  obtain ⟨hnl, hnr, _, _, _⟩ := NodeTree.nodup_node_iff.mp (nodup_of_plug hnd')
  have hsp_new : SpineMatches n (LevelMem.ofMem n base ℓ s.mem) ctx (.node x l r) :=
    SpineMatches.congr (fun i => by obtain ⟨a, b, c, d, e, _⟩ := hM_diff i; exact ⟨a, b, c, d, e⟩)
      hm_congr_no_x hnd' (by simp [NodeTree.inorder]) hsp_old
  have hloop := updateAncestorsLoop_spec (w := w) (x0 := x) hwords ctx (3 * n + 1) x l r s
    (by omega) hfr hnil hown hnd' hx1 hx2 (dx1.trans hLx) (dx2.trans hRx) (dx3.trans hPx)
    (dx4.trans hHx) (dx5.trans hSx) (hm_congr_no_x l x hnl hml_old) (hm_congr_no_x r x hnr hmr_old)
    hsp_new
  let d : Fin 4 → ℕ := ![levelBase base n ℓ, nodeCount n, n, x]
  change ProgSpec w (updateAncestorsP d) s _ _
  dsimp only [updateAncestorsP, d]
  simp only [Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 7 * (ctx.length + 1) + 0) (by omega) (fun _ _ h => h) ?_
  refine ProgSpec.bind hloop ?_
  rintro _ s' ⟨hfr', hmod, hm'⟩
  refine ProgSpec.pure ⟨hfr', hmod.mono fun i hi => ?_, hplug ▸ hm'⟩
  rw [← hplug, mem_plug_inorder_iff]
  simp only [List.mem_cons] at hi
  rcases hi with rfl | hi'
  · exact Or.inl (by simp [NodeTree.inorder])
  · exact Or.inr (mem_zipperNodes_of_mem_map_node hi')

private theorem rebalance_read_child_hts {w base n ℓ cid C : ℕ} {l r : NodeTree}
    {s : Memory.State} {Post : ℕ → Memory.State → Prop}
    {k : ℕ → ℕ → ℕ → ℕ → Memory.Prog ℕ}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero) (hcN : cid < nodeCount n)
    (hL : (LevelMem.ofMem n base ℓ s.mem).left cid = l.root)
    (hR : (LevelMem.ofMem n base ℓ s.mem).right cid = r.root)
    (hml : l.Matches n (LevelMem.ofMem n base ℓ s.mem) cid)
    (hmr : r.Matches n (LevelMem.ofMem n base ℓ s.mem) cid)
    (hcont : ProgSpec w (k l.root r.root l.ht r.ht) s C Post) :
    ProgSpec w (do
      let cL ← Memory.read (levelBase base n ℓ + cid)
      let cR ← Memory.read (levelBase base n ℓ + nodeCount n + cid)
      let hcL ← Memory.read (levelBase base n ℓ + 3 * nodeCount n + cL)
      let hcR ← Memory.read (levelBase base n ℓ + 3 * nodeCount n + cR)
      k cL cR hcL hcR) s (4 + C) Post := by
  refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + C)))) (by omega) (fun _ _ h => h) ?_
  refine ProgSpec.read_bind
    (by simpa only [Nat.zero_mul, Nat.add_zero] using
      field_addr_lt_frontier hfr 0 (by decide) cid hcN) ?_
  rw [mem_left_of_ofMem hcN hL]
  refine ProgSpec.read_bind
    (by simpa only [Nat.one_mul] using field_addr_lt_frontier hfr 1 (by decide) cid hcN) ?_
  rw [mem_right_of_ofMem hcN hR]
  refine ProgSpec.read_bind
    (field_addr_lt_frontier hfr 3 (by decide) l.root hml.root_lt_nodeCount) ?_
  rw [mem_height_of_matches hnil hml]
  refine ProgSpec.read_bind
    (field_addr_lt_frontier hfr 3 (by decide) r.root hmr.root_lt_nodeCount) ?_
  rw [mem_height_of_matches hnil hmr]
  exact hcont

private theorem rebalance_onlyMod_single {base n ℓ id cid par : ℕ} {t mid : NodeTree}
    {m₀ m₁ m₂ : ℕ → ℕ}
    (hmod1 : OnlyModNodes base n ℓ [id] m₀ m₁)
    (hmod2 : OnlyModNodes base n ℓ ([id, cid, mid.root, par].filter (· ≠ 0)) m₁ m₂)
    (hid : id ∈ t.inorder) (hcid : cid ∈ t.inorder)
    (hmid : ∀ i ∈ mid.inorder, i ∈ t.inorder) :
    OnlyModNodes base n ℓ (t.inorder ++ [par].filter (· ≠ 0)) m₀ m₂ :=
  (hmod1.trans hmod2).mono fun i hi => by
    simp only [List.mem_append, List.mem_filter, List.mem_cons,
      List.not_mem_nil, or_false, decide_eq_true_eq] at hi ⊢
    rcases hi with rfl | ⟨h1, hne⟩
    · exact Or.inl hid
    · rcases h1 with rfl | rfl | rfl | rfl
      · exact Or.inl hid
      · exact Or.inl hcid
      · exact Or.inl (hmid _ (root_mem_inorder_of_ne_zero hne))
      · exact Or.inr ⟨rfl, hne⟩

private theorem rebalance_onlyMod_double {base n ℓ id cid zid par : ℕ} {t m1 m2 : NodeTree}
    {s₀ s₁ s₂ s₃ : ℕ → ℕ}
    (hmod1 : OnlyModNodes base n ℓ [id] s₀ s₁)
    (hmod2 : OnlyModNodes base n ℓ ([cid, zid, m1.root, id].filter (· ≠ 0)) s₁ s₂)
    (hmod3 : OnlyModNodes base n ℓ ([id, zid, m2.root, par].filter (· ≠ 0)) s₂ s₃)
    (hid : id ∈ t.inorder) (hcid : cid ∈ t.inorder) (hzid : zid ∈ t.inorder)
    (hm1 : ∀ i ∈ m1.inorder, i ∈ t.inorder) (hm2 : ∀ i ∈ m2.inorder, i ∈ t.inorder) :
    OnlyModNodes base n ℓ (t.inorder ++ [par].filter (· ≠ 0)) s₀ s₃ :=
  ((hmod1.trans hmod2).trans hmod3).mono fun i hi => by
    simp only [List.mem_append, List.mem_filter, List.mem_cons,
      List.not_mem_nil, or_false, decide_eq_true_eq] at hi ⊢
    rcases hi with (rfl | ⟨h1, hne⟩) | ⟨h2, hne⟩
    · exact Or.inl hid
    · rcases h1 with rfl | rfl | rfl | rfl
      · exact Or.inl hcid
      · exact Or.inl hzid
      · exact Or.inl (hm1 _ (root_mem_inorder_of_ne_zero hne))
      · exact Or.inl hid
    · rcases h2 with rfl | rfl | rfl | rfl
      · exact Or.inl hid
      · exact Or.inl hzid
      · exact Or.inl (hm2 _ (root_mem_inorder_of_ne_zero hne))
      · exact Or.inr ⟨rfl, hne⟩

private theorem parPreserved_child_outer {n id : ℕ} {dir : Side} {M₁ M₂ : LevelMem n}
    (hid1 : 1 ≤ id) (hpres : ParPreserved M₁ M₂ id (dir == .right)) :
    M₂.parent id = M₁.parent id ∧ M₂.child dir id = M₁.child dir id := by
  obtain ⟨hP, _, _, _, hOut⟩ := hpres (by omega)
  refine ⟨hP, ?_⟩
  cases dir with
  | left =>
    have hbeq : (Side.left == Side.right) = false := by decide
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hOut
    exact hOut
  | right =>
    have hbeq : (Side.right == Side.right) = true := by decide
    simp only [hbeq, ↓reduceIte] at hOut
    exact hOut

private theorem parentLink_child_inner {n id : ℕ} {dir : Side} {t : NodeTree} {M : LevelMem n}
    (hid1 : 1 ≤ id) (hpl : ParentLink n M id t (dir == .right)) :
    M.child dir.flip id = t.root := by
  rcases hpl with h0 | ⟨_, _, _, hpe⟩
  · omega
  · cases dir with
    | left =>
      have hbeq : (Side.left == Side.right) = false := by decide
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hpe
      exact hpe.1
    | right =>
      have hbeq : (Side.right == Side.right) = true := by decide
      simp only [hbeq, ↓reduceIte] at hpe
      exact hpe

private theorem rot_double_mid_preserve {base n ℓ id cid zid par : ℕ} {dir : Side}
    {outer m1 m2 far : NodeTree} {m₁ m₂ : ℕ → ℕ} {isLeft : Bool}
    (hmod2 : OnlyModNodes base n ℓ ([cid, zid, m2.root, id].filter (· ≠ 0)) m₁ m₂)
    (hnil1 : (LevelMem.ofMem n base ℓ m₁).NilZero)
    (hown1 : ∀ i, (LevelMem.ofMem n base ℓ m₁).ownMask i ≤ 3)
    (hcidN : cid < nodeCount n) (hzidN : zid < nodeCount n) (hm2N : m2.root < nodeCount n)
    (hidN : id < nodeCount n)
    (hnd : (mkPair dir id outer (mkPair dir cid (mkPair dir zid m1 m2) far)).inorder.Nodup)
    (hother : outer.Matches n (LevelMem.ofMem n base ℓ m₁) id)
    (hpl : ParentLink n (LevelMem.ofMem n base ℓ m₁) par
      (mkPair dir id outer (mkPair dir cid (mkPair dir zid m1 m2) far)) isLeft) :
    (LevelMem.ofMem n base ℓ m₂).NilZero ∧
    (∀ i, (LevelMem.ofMem n base ℓ m₂).ownMask i ≤ 3) ∧
    outer.Matches n (LevelMem.ofMem n base ℓ m₂) id ∧
    (LevelMem.ofMem n base ℓ m₂).left par = (LevelMem.ofMem n base ℓ m₁).left par ∧
    (LevelMem.ofMem n base ℓ m₂).right par = (LevelMem.ofMem n base ℓ m₁).right par ∧
    (LevelMem.ofMem n base ℓ m₂).parent par = (LevelMem.ofMem n base ℓ m₁).parent par ∧
    (LevelMem.ofMem n base ℓ m₂).height par = (LevelMem.ofMem n base ℓ m₁).height par ∧
    (LevelMem.ofMem n base ℓ m₂).sz par = (LevelMem.ofMem n base ℓ m₁).sz par ∧
    (LevelMem.ofMem n base ℓ m₂).mask par = (LevelMem.ofMem n base ℓ m₁).mask par := by
  obtain ⟨hni_o, _, _, _, ho_c⟩ := (mkPair_nodup_iff dir id outer _).mp hnd
  have hS_sub : ∀ i ∈ [cid, zid, m2.root, id].filter (· ≠ 0), i < nodeCount n :=
    all_of_filter_ne_zero fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> assumption
  have hmem_hv : ∀ i ∈ [cid, zid, m2.root].filter (· ≠ 0),
      i ∈ (mkPair dir cid (mkPair dir zid m1 m2) far).inorder := fun i hi => by
    simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq] at hi
    rw [mkPair_mem_inorder_iff, mkPair_mem_inorder_iff]
    rcases hi.1 with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr (root_mem_inorder_of_ne_zero hi.2)))
  have hpar_nS : par ∉ [cid, zid, m2.root, id].filter (· ≠ 0) := fun hmem => by
    rcases hpl with rfl | ⟨_, _, hnot, _⟩
    · simp at hmem
    · simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq] at hmem
      apply hnot
      rw [mkPair_mem_inorder_iff]
      rcases hmem.1 with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (hmem_hv _ (by simp [hmem.2])))
      · exact Or.inr (Or.inr (hmem_hv _ (by simp [hmem.2])))
      · exact Or.inr (Or.inr (hmem_hv _ (by simp [hmem.2])))
      · exact Or.inr (Or.inl rfl)
  obtain ⟨hpL2, hpR2, hpP2, hpH2, hpS2, hpM2, _⟩ := hmod2.ofMem_eq_of_notMem hS_sub hpar_nS
  obtain ⟨hnil2, hown2⟩ := hmod2.preserves_nilZero_ownMask hS_sub (by simp) hnil1 hown1
  refine ⟨hnil2, hown2,
    hmod2.preserves_tree hS_sub (fun i hi hmem => by
      simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq] at hmem
      rcases hmem.1 with rfl | rfl | rfl | rfl
      · exact ho_c _ hi (hmem_hv _ (by simp [hmem.2]))
      · exact ho_c _ hi (hmem_hv _ (by simp [hmem.2]))
      · exact ho_c _ hi (hmem_hv _ (by simp [hmem.2]))
      · exact hni_o hi) hother,
    hpL2, hpR2, hpP2, hpH2, hpS2, hpM2⟩

/-- Postcondition shared across rebalance branches for `t` with child heights `h1, h2`. -/
private def RebalancePost (base n ℓ par : ℕ) (isLeft : Bool) (t : NodeTree)
    (h1 h2 : ℕ) (s : Memory.State) (res : ℕ) (s' : Memory.State) : Prop :=
  s'.frontier = s.frontier ∧
  OnlyModNodes base n ℓ (t.inorder ++ [par].filter (· ≠ 0)) s.mem s'.mem ∧
  ∃ t' : NodeTree,
    t'.Balanced ∧ t'.inorder = t.inorder ∧ t'.root = res ∧
    (if h1 + 1 < h2 ∨ h2 + 1 < h1 then max h1 h2 ≤ t'.ht else t'.ht = max h1 h2 + 1) ∧
    t'.ht ≤ max h1 h2 + 1 ∧
    t'.Matches n (LevelMem.ofMem n base ℓ s'.mem) par ∧
    ParentLink n (LevelMem.ofMem n base ℓ s'.mem) par t' isLeft ∧
    ParPreserved (LevelMem.ofMem n base ℓ s.mem) (LevelMem.ofMem n base ℓ s'.mem) par isLeft

private theorem mkPair_child_parentLink {n id : ℕ} {M : LevelMem n} {dir : Side}
    {outer heavy : NodeTree}
    (hnd : (mkPair dir id outer heavy).inorder.Nodup)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hOut : M.child dir id = outer.root) (hHv : M.child dir.flip id = heavy.root)
    (hmHv : heavy.Matches n M id) :
    ParentLink n M id heavy (dir == .right) := by
  obtain ⟨_, hni_h, _, _, ho_h⟩ := (mkPair_nodup_iff dir id outer heavy).mp hnd
  right
  refine ⟨hid1, hid2, hni_h, ?_⟩
  cases dir with
  | left =>
    have hbeq : (Side.left == Side.right) = false := by decide
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simpa only [LevelMem.child, Side.flip] using hHv, fun hmem => ?_⟩
    cases outer with
    | nil =>
      have := (hmHv.mem_bounds hmem).1
      simp only [LevelMem.child, NodeTree.root] at hOut
      omega
    | node oid _ _ =>
      simp only [LevelMem.child, NodeTree.root] at hOut
      rw [hOut] at hmem
      exact ho_h oid (by simp [NodeTree.inorder]) hmem
  | right =>
    have hbeq : (Side.right == Side.right) = true := by decide
    simp only [hbeq, ↓reduceIte]
    simpa only [LevelMem.child, Side.flip] using hHv

/-- Common post-`recomputeNodeP` state invariants shared across the rebalance branch specs. -/
private structure RebalancePre (w base n ℓ id par : ℕ) (s s₁ : Memory.State) : Prop where
  fr_s1 : levelBase base n ℓ + levelStride n ≤ s₁.frontier
  fr1 : s₁.frontier = s.frontier
  words : Fits w (4 * n + 32)
  nil1 : (LevelMem.ofMem n base ℓ s₁.mem).NilZero
  own1 : ∀ i, (LevelMem.ofMem n base ℓ s₁.mem).ownMask i ≤ 3
  mod1 : OnlyModNodes base n ℓ [id] s.mem s₁.mem
  pL1 : (LevelMem.ofMem n base ℓ s₁.mem).left par = (LevelMem.ofMem n base ℓ s.mem).left par
  pR1 : (LevelMem.ofMem n base ℓ s₁.mem).right par = (LevelMem.ofMem n base ℓ s.mem).right par
  pP1 : (LevelMem.ofMem n base ℓ s₁.mem).parent par = (LevelMem.ofMem n base ℓ s.mem).parent par
  pH1 : (LevelMem.ofMem n base ℓ s₁.mem).height par = (LevelMem.ofMem n base ℓ s.mem).height par
  pS1 : (LevelMem.ofMem n base ℓ s₁.mem).sz par = (LevelMem.ofMem n base ℓ s.mem).sz par
  pM1 : (LevelMem.ofMem n base ℓ s₁.mem).mask par = (LevelMem.ofMem n base ℓ s.mem).mask par

/-- Double-rotation case of `rebalanceP`, unified across right-heavy (`dir = .left`) and
left-heavy (`dir = .right`) imbalances. -/
private theorem rebalanceDouble_spec {w base n ℓ id par cid zid : ℕ} {dir : Side} {isLeft : Bool}
    {outer m1 m2 far : NodeTree} {s s₁ : Memory.State}
    (hpre : RebalancePre w base n ℓ id par s s₁)
    (hout_b : outer.Balanced) (hm1_b : m1.Balanced) (hm2_b : m2.Balanced) (hfar_b : far.Balanced)
    (hmb_d : m1.ht ≤ m2.ht + 1 ∧ m2.ht ≤ m1.ht + 1)
    (hcb_d : (mkPair dir zid m1 m2).ht ≤ far.ht + 1 ∧ far.ht ≤ (mkPair dir zid m1 m2).ht + 1)
    (hdiff : (mkPair dir cid (mkPair dir zid m1 m2) far).ht ≤ outer.ht + 2)
    (hbig : outer.ht + 1 < (mkPair dir cid (mkPair dir zid m1 m2) far).ht)
    (hmid_big : far.ht < (mkPair dir zid m1 m2).ht)
    (hnd : (mkPair dir id outer (mkPair dir cid (mkPair dir zid m1 m2) far)).inorder.Nodup)
    (hpl1 : ParentLink n (LevelMem.ofMem n base ℓ s₁.mem) par
      (mkPair dir id outer (mkPair dir cid (mkPair dir zid m1 m2) far)) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hOut1 : (LevelMem.ofMem n base ℓ s₁.mem).child dir id = outer.root)
    (hHv1 : (LevelMem.ofMem n base ℓ s₁.mem).child dir.flip id = cid)
    (hP1 : (LevelMem.ofMem n base ℓ s₁.mem).parent id = par)
    (hmOut1 : outer.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id)
    (hmHv1 : (mkPair dir cid (mkPair dir zid m1 m2) far).Matches n (LevelMem.ofMem n base ℓ s₁.mem)
      id)
    (hht : outer.ht ≤ 3 * n + 7 ∧ (mkPair dir cid (mkPair dir zid m1 m2) far).ht ≤ 3 * n + 7)
    (hsz : outer.vertCount n + (mkPair dir cid (mkPair dir zid m1 m2) far).vertCount n + 2 ≤
      4 * n + 32) :
    ProgSpec w (do
        let _ ← dir.flip.rotProg ![levelBase base n ℓ, nodeCount n, n, cid]
        dir.rotProg ![levelBase base n ℓ, nodeCount n, n, id]) s₁ 72
      (RebalancePost base n ℓ par isLeft
        (mkPair dir id outer (mkPair dir cid (mkPair dir zid m1 m2) far))
        outer.ht (mkPair dir cid (mkPair dir zid m1 m2) far).ht s) := by
  have hflip_in : mkPair dir.flip cid far (mkPair dir.flip zid m2 m1) =
      mkPair dir cid (mkPair dir zid m1 m2) far := by cases dir <;> rfl
  have hflip_out : mkPair dir.flip zid (mkPair dir.flip cid far m2) m1 =
      mkPair dir zid m1 (mkPair dir cid m2 far) := by cases dir <;> rfl
  obtain ⟨_, _, _, hnd_c, _⟩ := (mkPair_nodup_iff dir id outer _).mp hnd
  obtain ⟨hc1, hc2, hAc, hBc, hPc, _, _, _, hmMid, hmFar⟩ := mkPair_matches_iff.mp hmHv1
  obtain ⟨hz1, hz2, hAz, hBz, _, _, _, _, hm1, hm2⟩ := mkPair_matches_iff.mp hmMid
  have hidN : id < nodeCount n := Nat.lt_succ_of_le hid2
  have hcidN : cid < nodeCount n := Nat.lt_succ_of_le hc2
  have hzidN : zid < nodeCount n := Nat.lt_succ_of_le hz2
  have hpl_c := mkPair_child_parentLink hnd hid1 hid2 hOut1
    (by rw [mkPair_root]; exact hHv1) hmHv1
  have hht_c : far.ht ≤ 3 * n + 8 ∧ m2.ht ≤ 3 * n + 8 ∧ m1.ht ≤ 3 * n + 8 ∧
      max far.ht m2.ht + 1 ≤ 3 * n + 8 := by
    rw [mkPair_ht, mkPair_ht] at hht hdiff
    omega
  have hsz_c : far.vertCount n + m2.vertCount n + m1.vertCount n + 2 ≤ 4 * n + 32 := by
    rw [mkPair_vertCount, mkPair_vertCount] at hsz
    omega
  have hrot1 := rotP_spec (w := w) (dir := dir.flip) (a := far) (b := m2) (c := m1)
    hpre.fr_s1 hpre.words hpre.nil1 hpre.own1 (hflip_in ▸ hnd_c) (hflip_in ▸ hpl_c) hc1 hc2 hz1 hz2
    (by cases dir <;> simpa only [Side.flip, LevelMem.child] using hBc)
    (by cases dir <;> simpa only [Side.flip, LevelMem.child, mkPair_root] using hAc) hPc
    (by cases dir <;> simpa only [Side.flip, LevelMem.child] using hBz)
    (by cases dir <;> simpa only [Side.flip, LevelMem.child] using hAz)
    hmFar hm2 hm1 hht_c hsz_c
  refine ProgSpec.weaken (C₁ := 36 + 36) (by decide) (fun _ _ h => h) ?_
  refine ProgSpec.bind hrot1 ?_
  rintro _ s₂ ⟨_, hfr2, hmod2, hm_z, hpl2, hid_pres⟩
  obtain ⟨hnil2, hown2, hmOut2, hpL2, hpR2, hpP2, hpH2, hpS2, hpM2⟩ :=
    rot_double_mid_preserve hmod2 hpre.nil1 hpre.own1 hcidN hzidN hm2.root_lt_nodeCount hidN hnd
      hmOut1 hpl1
  have hm_z' : (mkPair dir zid m1 (mkPair dir cid m2 far)).Matches n
      (LevelMem.ofMem n base ℓ s₂.mem) id := hflip_out ▸ hm_z
  have hin_mid : (mkPair dir id outer (mkPair dir zid m1 (mkPair dir cid m2 far))).inorder =
      (mkPair dir id outer (mkPair dir cid (mkPair dir zid m1 m2) far)).inorder := by
    cases dir <;> simp [mkPair, NodeTree.inorder, List.append_assoc]
  have hpl_mid := parentLink_of_mem_eq_inorder hpl1 hin_mid (by simp [mkPair_root]) hpL2 hpR2
  obtain ⟨hidP2, hidOut2⟩ := parPreserved_child_outer hid1 hid_pres
  have hHv2 : (LevelMem.ofMem n base ℓ s₂.mem).child dir.flip id = zid := by
    simpa only [mkPair_root] using parentLink_child_inner hid1 hpl2
  obtain ⟨_, _, hAz2, hBz2, _, _, _, _, hm1_2, hmc_2⟩ := mkPair_matches_iff.mp hm_z'
  have hht_o : outer.ht ≤ 3 * n + 8 ∧ m1.ht ≤ 3 * n + 8 ∧
      (mkPair dir cid m2 far).ht ≤ 3 * n + 8 ∧ max outer.ht m1.ht + 1 ≤ 3 * n + 8 := by
    rw [mkPair_ht, mkPair_ht] at hht hdiff
    rw [mkPair_ht]
    omega
  have hsz_o : outer.vertCount n + m1.vertCount n + (mkPair dir cid m2 far).vertCount n + 2 ≤
      4 * n + 32 := by
    rw [mkPair_vertCount, mkPair_vertCount] at hsz
    rw [mkPair_vertCount]
    omega
  refine (rotP_spec (w := w) (dir := dir) (a := outer) (b := m1) (c := mkPair dir cid m2 far)
    (hfr2 ▸ hpre.fr_s1) hpre.words hnil2 hown2 (hin_mid ▸ hnd) hpl_mid hid1 hid2 hz1 hz2
    (hidOut2.trans hOut1) hHv2 (hidP2.trans hP1) hAz2 hBz2 hmOut2 hm1_2 hmc_2 hht_o hsz_o).weaken
    le_rfl ?_
  rintro res s₃ ⟨hres, hfr3, hmod3, hm_fin, hpl_fin, hpar_fin⟩
  have hmem_m : ∀ (u : NodeTree), u ∈ [m2, m1] → ∀ i ∈ u.inorder,
      i ∈ (mkPair dir id outer (mkPair dir cid (mkPair dir zid m1 m2) far)).inorder := by
    intro u hu i hi
    rw [mkPair_mem_inorder_iff, mkPair_mem_inorder_iff, mkPair_mem_inorder_iff]
    rcases List.mem_cons.mp hu with rfl | h1
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr hi))))
    · rw [List.mem_singleton.mp h1] at hi
      exact Or.inr (Or.inr (Or.inl (Or.inl hi)))
  refine ⟨hfr3.trans (hfr2.trans hpre.fr1),
    rebalance_onlyMod_double hpre.mod1 hmod2 hmod3
      (by rw [mkPair_mem_inorder_iff]; exact Or.inr (Or.inl rfl))
      (by
        rw [mkPair_mem_inorder_iff, mkPair_mem_inorder_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (by
        rw [mkPair_mem_inorder_iff, mkPair_mem_inorder_iff, mkPair_mem_inorder_iff]
        exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl rfl)))))
      (hmem_m m2 (by simp)) (hmem_m m1 (by simp)),
    mkPair dir zid (mkPair dir id outer m1) (mkPair dir cid m2 far), ?_,
    (mkPair_rot_inorder dir id zid outer m1 _).trans hin_mid,
    (mkPair_root dir zid _ _).trans hres.symm, ?_, ?_,
    hm_fin, hpl_fin,
    ParPreserved.trans_eq (hpL2.trans hpre.pL1) (hpR2.trans hpre.pR1) (hpP2.trans hpre.pP1)
      (hpH2.trans hpre.pH1) (hpS2.trans hpre.pS1) (hpM2.trans hpre.pM1) hpar_fin⟩
  · simp only [mkPair_balanced_iff, mkPair_ht] at hcb_d hdiff hbig hmid_big ⊢
    exact ⟨⟨hout_b, hm1_b, by omega, by omega⟩, ⟨hm2_b, hfar_b, by omega, by omega⟩,
      by omega, by omega⟩
  · simp only [hbig, true_or, ↓reduceIte]
    simp only [mkPair_ht] at hcb_d hdiff hbig hmid_big ⊢
    omega
  · simp only [mkPair_ht] at hcb_d hdiff hbig hmid_big ⊢
    omega

/-- Single-rotation case of `rebalanceP`, unified across right-heavy (`dir = .left`) and
left-heavy (`dir = .right`) imbalances. -/
private theorem rebalanceSingle_spec {w base n ℓ id par cid : ℕ} {dir : Side} {isLeft : Bool}
    {outer mid far : NodeTree} {s s₁ : Memory.State}
    (hpre : RebalancePre w base n ℓ id par s s₁)
    (hout_b : outer.Balanced) (hmid_b : mid.Balanced) (hfar_b : far.Balanced)
    (hcb_d : mid.ht ≤ far.ht + 1 ∧ far.ht ≤ mid.ht + 1)
    (hdiff : (mkPair dir cid mid far).ht ≤ outer.ht + 2)
    (hbig : outer.ht + 1 < (mkPair dir cid mid far).ht)
    (hnot_mid : ¬far.ht < mid.ht)
    (hnd : (mkPair dir id outer (mkPair dir cid mid far)).inorder.Nodup)
    (hpl1 : ParentLink n (LevelMem.ofMem n base ℓ s₁.mem) par
      (mkPair dir id outer (mkPair dir cid mid far)) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hOut1 : (LevelMem.ofMem n base ℓ s₁.mem).child dir id = outer.root)
    (hHv1 : (LevelMem.ofMem n base ℓ s₁.mem).child dir.flip id = cid)
    (hP1 : (LevelMem.ofMem n base ℓ s₁.mem).parent id = par)
    (hmOut1 : outer.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id)
    (hmHv1 : (mkPair dir cid mid far).Matches n (LevelMem.ofMem n base ℓ s₁.mem) id)
    (hht : outer.ht ≤ 3 * n + 7 ∧ (mkPair dir cid mid far).ht ≤ 3 * n + 7)
    (hsz : outer.vertCount n + (mkPair dir cid mid far).vertCount n + 2 ≤ 4 * n + 32) :
    ProgSpec w (dir.rotProg ![levelBase base n ℓ, nodeCount n, n, id]) s₁ 72
      (RebalancePost base n ℓ par isLeft
        (mkPair dir id outer (mkPair dir cid mid far))
        outer.ht (mkPair dir cid mid far).ht s) := by
  obtain ⟨hc1, hc2, hAc, hBc, _, _, _, _, hmMid, hmFar⟩ := mkPair_matches_iff.mp hmHv1
  have hht_o : outer.ht ≤ 3 * n + 8 ∧ mid.ht ≤ 3 * n + 8 ∧ far.ht ≤ 3 * n + 8 ∧
      max outer.ht mid.ht + 1 ≤ 3 * n + 8 := by
    rw [mkPair_ht] at hht hdiff
    omega
  have hsz_o : outer.vertCount n + mid.vertCount n + far.vertCount n + 2 ≤ 4 * n + 32 := by
    rw [mkPair_vertCount] at hsz
    omega
  refine (rotP_spec (w := w) (dir := dir) (a := outer) (b := mid) (c := far)
    hpre.fr_s1 hpre.words hpre.nil1 hpre.own1 hnd hpl1 hid1 hid2 hc1 hc2 hOut1 hHv1 hP1 hAc hBc
    hmOut1 hmMid hmFar hht_o hsz_o).weaken (by decide) ?_
  rintro res s₂ ⟨hres, hfr2, hmod2, hm_fin, hpl_fin, hpar_fin⟩
  refine ⟨hfr2.trans hpre.fr1,
    rebalance_onlyMod_single hpre.mod1 hmod2
      (by rw [mkPair_mem_inorder_iff]; exact Or.inr (Or.inl rfl))
      (by
        rw [mkPair_mem_inorder_iff, mkPair_mem_inorder_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (fun _ h => by
        rw [mkPair_mem_inorder_iff, mkPair_mem_inorder_iff]
        exact Or.inr (Or.inr (Or.inl h))),
    mkPair dir cid (mkPair dir id outer mid) far, ?_,
    mkPair_rot_inorder dir id cid outer mid far,
    (mkPair_root dir cid _ far).trans hres.symm, ?_, ?_,
    hm_fin, hpl_fin,
    ParPreserved.trans_eq hpre.pL1 hpre.pR1 hpre.pP1 hpre.pH1 hpre.pS1 hpre.pM1 hpar_fin⟩
  · simp only [mkPair_balanced_iff, mkPair_ht] at hdiff hbig hnot_mid ⊢
    exact ⟨⟨hout_b, hmid_b, by omega, by omega⟩, hfar_b, by omega, by omega⟩
  · simp only [hbig, true_or, ↓reduceIte]
    simp only [mkPair_ht] at hdiff hbig hnot_mid ⊢
    omega
  · simp only [mkPair_ht] at hdiff hbig hnot_mid ⊢
    omega

/-- Heavy-branch dispatcher of `rebalanceP`, unified across right-heavy (`dir = .left`) and
left-heavy (`dir = .right`) imbalances. -/
private theorem rebalanceHeavy_spec {w base n ℓ id par : ℕ} {dir : Side} {isLeft : Bool}
    {outer hv : NodeTree} {s s₁ : Memory.State}
    (hpre : RebalancePre w base n ℓ id par s s₁)
    (hout_b : outer.Balanced) (hhv_b : hv.Balanced)
    (hdiff : hv.ht ≤ outer.ht + 2) (hbig : outer.ht + 1 < hv.ht)
    (hnd : (mkPair dir id outer hv).inorder.Nodup)
    (hpl1 : ParentLink n (LevelMem.ofMem n base ℓ s₁.mem) par (mkPair dir id outer hv) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hOut1 : (LevelMem.ofMem n base ℓ s₁.mem).child dir id = outer.root)
    (hHv1 : (LevelMem.ofMem n base ℓ s₁.mem).child dir.flip id = hv.root)
    (hP1 : (LevelMem.ofMem n base ℓ s₁.mem).parent id = par)
    (hmOut1 : outer.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id)
    (hmHv1 : hv.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id)
    (hht : outer.ht ≤ 3 * n + 7 ∧ hv.ht ≤ 3 * n + 7)
    (hsz : outer.vertCount n + hv.vertCount n + 2 ≤ 4 * n + 32) :
    ProgSpec w (do
        let cL ← Memory.read (levelBase base n ℓ + hv.root)
        let cR ← Memory.read (levelBase base n ℓ + nodeCount n + hv.root)
        let hcL ← Memory.read (levelBase base n ℓ + 3 * nodeCount n + cL)
        let hcR ← Memory.read (levelBase base n ℓ + 3 * nodeCount n + cR)
        dir.rebalanceTail (levelBase base n ℓ) (nodeCount n) n id hv.root hcL hcR) s₁ 76
      (RebalancePost base n ℓ par isLeft (mkPair dir id outer hv) outer.ht hv.ht s) := by
  cases hv with
  | nil => simp [NodeTree.ht] at hbig
  | node cid cA cB =>
    have hmHv1_saved := hmHv1
    obtain ⟨_, hc2, hLc, hRc, _, _, _, _, hmA, hmB⟩ := hmHv1
    have hcidN : cid < nodeCount n := Nat.lt_succ_of_le hc2
    refine rebalance_read_child_hts (C := 72) hpre.fr_s1 hpre.nil1 hcidN hLc hRc hmA hmB ?_
    let mid : NodeTree := dir.pick cB cA
    let far : NodeTree := dir.pick cA cB
    have hhv_eq : NodeTree.node cid cA cB = mkPair dir cid mid far := by cases dir <;> rfl
    have hprog : dir.rebalanceTail (levelBase base n ℓ) (nodeCount n) n id cid cA.ht cB.ht =
        (if far.ht < mid.ht then do
          let _ ← dir.flip.rotProg ![levelBase base n ℓ, nodeCount n, n, cid]
          dir.rotProg ![levelBase base n ℓ, nodeCount n, n, id]
        else dir.rotProg ![levelBase base n ℓ, nodeCount n, n, id]) := by
      cases dir <;> rfl
    dsimp only [NodeTree.root]
    rw [hprog]
    rw [hhv_eq] at hhv_b hdiff hbig hnd hpl1 hmHv1_saved hht hsz ⊢
    obtain ⟨hmid_b, hfar_b, hcb_d1, hcb_d2⟩ := (mkPair_balanced_iff dir cid mid far).mp hhv_b
    by_cases hmid_big : far.ht < mid.ht
    · simp only [hmid_big, ↓reduceIte]
      rcases hmid_def : mid with _ | ⟨zid, mA, mB⟩
      · simp [hmid_def, NodeTree.ht] at hmid_big
      · let m1 : NodeTree := dir.pick mB mA
        let m2 : NodeTree := dir.pick mA mB
        have hmid_eq : NodeTree.node zid mA mB = mkPair dir zid m1 m2 := by cases dir <;> rfl
        rw [hmid_def] at hmid_b hcb_d1 hcb_d2 hdiff hbig hmid_big hnd hpl1 hmHv1_saved hht hsz
        rw [hmid_eq] at hmid_b hcb_d1 hcb_d2 hdiff hbig hmid_big hnd hpl1 hmHv1_saved hht hsz ⊢
        obtain ⟨hm1_b, hm2_b, hmb_d1, hmb_d2⟩ := (mkPair_balanced_iff dir zid m1 m2).mp hmid_b
        exact rebalanceDouble_spec hpre hout_b hm1_b hm2_b hfar_b ⟨hmb_d1, hmb_d2⟩
          ⟨hcb_d1, hcb_d2⟩ hdiff hbig hmid_big hnd hpl1 hid1 hid2 hOut1 hHv1 hP1 hmOut1
          hmHv1_saved hht hsz
    · simp only [hmid_big, ↓reduceIte]
      exact rebalanceSingle_spec hpre hout_b hmid_b hfar_b ⟨hcb_d1, hcb_d2⟩ hdiff hbig hmid_big
        hnd hpl1 hid1 hid2 hOut1 hHv1 hP1 hmOut1 hmHv1_saved hht hsz

/-- Pure `Memory.State` specification of `rebalanceP` (`memoryCost ≤ 96`). -/
private theorem rebalanceP_spec {w base n ℓ id par : ℕ} {isLeft : Bool} {l r : NodeTree}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hlb : l.Balanced) (hrb : r.Balanced)
    (hdiff : l.ht ≤ r.ht + 2 ∧ r.ht ≤ l.ht + 2)
    (hnd : (NodeTree.node id l r).inorder.Nodup)
    (hpl : ParentLink n (LevelMem.ofMem n base ℓ s.mem) par (.node id l r) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hL : (LevelMem.ofMem n base ℓ s.mem).left id = l.root)
    (hR : (LevelMem.ofMem n base ℓ s.mem).right id = r.root)
    (hP : (LevelMem.ofMem n base ℓ s.mem).parent id = par)
    (hml : l.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hmr : r.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hht : l.ht ≤ 3 * n + 7 ∧ r.ht ≤ 3 * n + 7)
    (hsz : l.vertCount n + r.vertCount n + 2 ≤ 4 * n + 32) :
    ProgSpec w (rebalanceP ![levelBase base n ℓ, nodeCount n, n, id]) s 96
      (RebalancePost base n ℓ par isLeft (.node id l r) l.ht r.ht s) := by
  obtain ⟨hni_l, hni_r, _, _, _⟩ := NodeTree.nodup_node_iff.mp hnd
  have hidN : id < nodeCount n := Nat.lt_succ_of_le hid2
  have hpar_ne_id : par ≠ id := by
    rcases hpl with rfl | ⟨_, _, hnot, _⟩
    · omega
    · exact fun h => hnot (by simp [NodeTree.inorder, h])
  have hS_id : ∀ i ∈ [id], i < nodeCount n := fun _ hi => (List.mem_singleton.mp hi) ▸ hidN
  let d4 : Fin 4 → ℕ := ![levelBase base n ℓ, nodeCount n, n, id]
  change ProgSpec w (rebalanceP d4) s 96 _
  dsimp only [rebalanceP, d4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 12 + (4 + 76)) (by decide) (fun _ _ h => h) ?_
  refine ProgSpec.bind (recomputeNodeP_spec hfr hwords hnil hown hid1 hid2 hL hR hP hml hmr
    hni_l hni_r (by omega) (by omega) (by omega)) ?_
  rintro _ s₁ ⟨hfr1, hmod1, hm1⟩
  have hfr_s1 : levelBase base n ℓ + levelStride n ≤ s₁.frontier := hfr1 ▸ hfr
  obtain ⟨hnil1, hown1⟩ := hmod1.preserves_nilZero_ownMask hS_id (by simp; omega) hnil hown
  obtain ⟨hpL1, hpR1, hpP1, hpH1, hpS1, hpM1, _⟩ :=
    hmod1.ofMem_eq_of_notMem hS_id (j := par) (by simp [hpar_ne_id])
  have hpl1 := parentLink_of_mem_eq_inorder hpl rfl rfl hpL1 hpR1
  have hm1_saved := hm1
  obtain ⟨_, _, hL1, hR1, hP1, _, _, _, hml1, hmr1⟩ := hm1
  have hpre : RebalancePre w base n ℓ id par s s₁ :=
    ⟨hfr_s1, hfr1, hwords, hnil1, hown1, hmod1, hpL1, hpR1, hpP1, hpH1, hpS1, hpM1⟩
  refine rebalance_read_child_hts (C := 76) hfr_s1 hnil1 hidN hL1 hR1 hml1 hmr1 ?_
  by_cases hRbig : l.ht + 1 < r.ht
  · simp only [hRbig, ↓reduceIte]
    exact rebalanceHeavy_spec (dir := .left) hpre hlb hrb hdiff.2 hRbig hnd hpl1 hid1 hid2 hL1 hR1
      hP1 hml1 hmr1 hht hsz
  · simp only [hRbig, ↓reduceIte]
    by_cases hLbig : r.ht + 1 < l.ht
    · simp only [hLbig, ↓reduceIte]
      refine (rebalanceHeavy_spec (dir := .right) (outer := r) (hv := l) hpre
        hrb hlb hdiff.1 hLbig hnd hpl1 hid1 hid2 hR1 hL1 hP1 hmr1 hml1
        ⟨hht.2, hht.1⟩ (by omega)).weaken le_rfl ?_
      rintro res s' ⟨h1, h2, t', hb', hin', hrt', hlo', hhi', hm', hpl', hpr'⟩
      refine ⟨h1, h2, t', hb', hin', hrt', ?_, ?_, hm', hpl', hpr'⟩
      · simp only [hLbig, or_true, true_or, ↓reduceIte] at hlo' ⊢
        omega
      · omega
    · simp only [hLbig, ↓reduceIte]
      refine ProgSpec.weaken (C₁ := 0) (by decide) (fun _ _ h => h) (ProgSpec.pure ?_)
      refine ⟨hfr1, hmod1.mono (by simp [NodeTree.inorder]), .node id l r,
        ⟨hlb, hrb, by omega⟩, rfl, rfl, by simp [NodeTree.ht], by simp [NodeTree.ht],
        hm1_saved, hpl1, fun _ => ⟨hpP1, hpH1, hpS1, hpM1, by cases isLeft <;> simp [hpL1, hpR1]⟩⟩

/-- Parent node ID at the bottom of a zipper (`0` if root). -/
private def ctxParent : List ZipperFrame → ℕ
  | [] => 0
  | f :: _ => f.node

/-- Whether the bottom frame of a zipper descends left (`true` if root). -/
private def ctxIsLeft : List ZipperFrame → Bool
  | [] => true
  | f :: _ => f.side == .left

/-- Zipper invariant for `joinAscStepP`, indexed only by the child root ID `childRoot` and the
original height `origHt` of the subtree replaced by `sub`. -/
private def JoinAscInv (n : ℕ) (M : LevelMem n) : List ZipperFrame → ℕ → ℕ → Prop
  | [], _, _ => True
  | ⟨.left, id, sib⟩ :: ctx, childRoot, origHt =>
    1 ≤ id ∧ id ≤ 3 * n ∧ sib.Balanced ∧
    origHt ≤ sib.ht + 1 ∧ sib.ht ≤ origHt + 1 ∧
    M.left id = childRoot ∧ M.right id = sib.root ∧
    M.parent id = ctxParent ctx ∧
    sib.Matches n M id ∧
    JoinAscInv n M ctx id (max origHt sib.ht + 1)
  | ⟨.right, id, sib⟩ :: ctx, childRoot, origHt =>
    1 ≤ id ∧ id ≤ 3 * n ∧ sib.Balanced ∧
    origHt ≤ sib.ht + 1 ∧ sib.ht ≤ origHt + 1 ∧
    M.left id = sib.root ∧ M.right id = childRoot ∧
    M.parent id = ctxParent ctx ∧
    sib.Matches n M id ∧
    JoinAscInv n M ctx id (max origHt sib.ht + 1)

/-- Original tree height obtained by plugging height `h` into zipper `ctx`. -/
private def plugOrigHt : List ZipperFrame → ℕ → ℕ
  | [], h => h
  | f :: ctx, h => plugOrigHt ctx (max h f.sibling.ht + 1)

private theorem plugOrigHt_eq_plug_ht (ctx : List ZipperFrame) (sub : NodeTree) :
    plugOrigHt ctx sub.ht = (plug ctx sub).ht := by
  induction ctx generalizing sub with
  | nil => rfl
  | cons f ctx ih =>
    cases f with
    | mk side id sib =>
      cases side <;> simp only [plugOrigHt, plug]
      · exact ih (.node id sub sib)
      · rw [Nat.max_comm]
        exact ih (.node id sib sub)

private theorem le_plugOrigHt (ctx : List ZipperFrame) (h : ℕ) : h ≤ plugOrigHt ctx h := by
  induction ctx generalizing h with
  | nil => exact le_rfl
  | cons f ctx ih => exact (by omega : h ≤ max h f.sibling.ht + 1).trans (ih _)

private theorem vertCount_le_plug (n : ℕ) (ctx : List ZipperFrame) (u : NodeTree) :
    u.vertCount n ≤ (plug ctx u).vertCount n := by
  induction ctx generalizing u with
  | nil => exact le_rfl
  | cons f ctx ih =>
    cases f with
    | mk side gid gsib =>
      cases side <;>
        exact (by simp only [NodeTree.vertCount]; omega : u.vertCount n ≤ _).trans (ih _)

private theorem joinAscInv_head {n fid r oh : ℕ} {side : Side} {sib : NodeTree}
    {ctx : List ZipperFrame} {M : LevelMem n}
    (hinv : JoinAscInv n M (⟨side, fid, sib⟩ :: ctx) r oh) :
    1 ≤ fid ∧ fid ≤ 3 * n ∧ sib.Balanced ∧ oh ≤ sib.ht + 1 ∧ sib.ht ≤ oh + 1 ∧
    M.child side fid = r ∧ M.child side.flip fid = sib.root ∧
    M.parent fid = ctxParent ctx ∧ sib.Matches n M fid ∧
    JoinAscInv n M ctx fid (max oh sib.ht + 1) := by
  cases side with
  | left => exact hinv
  | right =>
    obtain ⟨h1, h2, h3, h4, h5, hL, hR, hP, hm, hrest⟩ := hinv
    exact ⟨h1, h2, h3, h4, h5, hR, hL, hP, hm, hrest⟩

private theorem joinAscInv_pres {base n ℓ : ℕ} {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hS : ∀ i ∈ S, i < nodeCount n) (hmod : OnlyModNodes base n ℓ S m₁ m₂) :
    ∀ {ctx : List ZipperFrame} {r oh : ℕ},
      (∀ i ∈ zipperNodes ctx, i ∉ S) →
      JoinAscInv n (LevelMem.ofMem n base ℓ m₁) ctx r oh →
      JoinAscInv n (LevelMem.ofMem n base ℓ m₂) ctx r oh
  | [], _, _, _, _ => trivial
  | ⟨side, id, sib⟩ :: ctx, r, oh, hdisj, hinv => by
    obtain ⟨hL, hR, hP, _, _, _, _⟩ := hmod.ofMem_eq_of_notMem hS
      (hdisj id (by simp [zipperNodes]))
    have hms (hm : sib.Matches n (LevelMem.ofMem n base ℓ m₁) id) :
        sib.Matches n (LevelMem.ofMem n base ℓ m₂) id :=
      hmod.preserves_tree hS (fun i hi => hdisj i (by simp [zipperNodes, hi])) hm
    have hrest (h : JoinAscInv n (LevelMem.ofMem n base ℓ m₁) ctx id (max oh sib.ht + 1)) :
        JoinAscInv n (LevelMem.ofMem n base ℓ m₂) ctx id (max oh sib.ht + 1) :=
      joinAscInv_pres hS hmod (fun i hi => hdisj i (by simp [zipperNodes, hi])) h
    cases side with
    | left =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hinv
      exact ⟨h1, h2, h3, h4, h5, hL.trans h6, hR.trans h7, hP.trans h8, hms h9, hrest h10⟩
    | right =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hinv
      exact ⟨h1, h2, h3, h4, h5, hL.trans h6, hR.trans h7, hP.trans h8, hms h9, hrest h10⟩

private theorem joinAscInv_to_parentLink {n fid oh : ℕ} {M : LevelMem n}
    {ctx : List ZipperFrame} {curTree : NodeTree}
    (hnd : (plug ctx curTree).inorder.Nodup)
    (hpos : ∀ i ∈ curTree.inorder, 1 ≤ i) (hrt : curTree.root = fid)
    (hinv : JoinAscInv n M ctx fid oh) :
    ParentLink n M (ctxParent ctx) curTree (ctxIsLeft ctx) := by
  cases ctx with
  | nil => exact Or.inl rfl
  | cons g ctx'' =>
    have hdisj := disjoint_sub_zipperNodes hnd
    have hgn : g.node ∉ curTree.inorder := fun h => hdisj g.node h (by simp [zipperNodes])
    cases g with
    | mk gs gid gsib =>
      cases gs with
      | left =>
        obtain ⟨hg1, hg2, _, _, _, hgL, _, _, _, _⟩ := hinv
        have hbeq : (Side.left == Side.left) = true := by decide
        right
        exact ⟨hg1, hg2, hgn,
          by simpa only [ctxIsLeft, ctxParent, hbeq, hrt, ↓reduceIte] using hgL⟩
      | right =>
        obtain ⟨hg1, hg2, _, _, _, hgL, hgR, _, _, _⟩ := hinv
        right
        refine ⟨hg1, hg2, hgn, ?_⟩
        dsimp only [ctxIsLeft, ctxParent]
        have hbeq : (Side.right == Side.left) = false := by decide
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hrt]
        refine ⟨hgR, fun hmem => ?_⟩
        cases gsib with
        | nil =>
          have := hpos _ hmem
          rw [hgL] at this
          simp [NodeTree.root] at this
        | node gsid _ _ =>
          rw [hgL] at hmem
          exact hdisj gsid hmem (by simp [zipperNodes, NodeTree.inorder])

private theorem joinAscInv_after_rebalance {base n ℓ fid oh' : ℕ}
    {ctx' : List ZipperFrame} {curTree t₁ : NodeTree} {m₁ m₂ : ℕ → ℕ}
    (hnd' : (plug ctx' curTree).inorder.Nodup)
    (hmod1 : OnlyModNodes base n ℓ (curTree.inorder ++ [ctxParent ctx'].filter (· ≠ 0)) m₁ m₂)
    (hS1_sub : ∀ i ∈ curTree.inorder ++ [ctxParent ctx'].filter (· ≠ 0), i < nodeCount n)
    (hinv' : JoinAscInv n (LevelMem.ofMem n base ℓ m₁) ctx' fid oh')
    (hpl1 : ParentLink n (LevelMem.ofMem n base ℓ m₂) (ctxParent ctx') t₁ (ctxIsLeft ctx'))
    (hpres1 : ParPreserved (LevelMem.ofMem n base ℓ m₁) (LevelMem.ofMem n base ℓ m₂)
      (ctxParent ctx') (ctxIsLeft ctx')) :
    JoinAscInv n (LevelMem.ofMem n base ℓ m₂) ctx' t₁.root oh' := by
  cases ctx' with
  | nil => trivial
  | cons g ctx'' =>
    have hdisj := disjoint_sub_zipperNodes hnd'
    cases g with
    | mk gs gid gsib =>
      have hgid0 : gid ≠ 0 := by cases gs <;> (have := hinv'.1; omega)
      obtain ⟨hgP, _, _, _, hother⟩ := hpres1 hgid0
      have hnd_p : (plug ctx'' (mkPair gs gid curTree gsib)).inorder.Nodup := by
        cases gs <;> exact hnd'
      have hnd_g : (mkPair gs gid curTree gsib).inorder.Nodup := nodup_of_plug hnd_p
      have hnsib : ∀ i ∈ gsib.inorder,
          i ∉ curTree.inorder ++ [ctxParent (⟨gs, gid, gsib⟩ :: ctx'')].filter (· ≠ 0) :=
        fun i hi hiS => by
          simp only [List.mem_append, List.mem_filter, List.mem_singleton, ctxParent] at hiS
          rcases hiS with hcur | ⟨rfl, _⟩
          · exact hdisj i hcur (by simp [zipperNodes, hi])
          · exact ((mkPair_nodup_iff gs i curTree gsib).mp hnd_g).2.1 hi
      have hnc'' : ∀ i ∈ zipperNodes ctx'',
          i ∉ curTree.inorder ++ [ctxParent (⟨gs, gid, gsib⟩ :: ctx'')].filter (· ≠ 0) :=
        fun i hi hiS => by
          simp only [List.mem_append, List.mem_filter, List.mem_singleton, ctxParent] at hiS
          rcases hiS with hcur | ⟨rfl, _⟩
          · exact hdisj i hcur (by simp [zipperNodes, hi])
          · exact disjoint_sub_zipperNodes hnd_p i
              ((mkPair_mem_inorder_iff gs i i curTree gsib).mpr (Or.inr (Or.inl rfl))) hi
      rcases hpl1 with h0 | ⟨_, _, _, hpe⟩
      · exact absurd h0 hgid0
      · cases gs with
        | left =>
          obtain ⟨hg1, hg2, hgb, hgd1, hgd2, _, hgR, hgP0, hm_gsib, hinv''⟩ := hinv'
          have hbeq : (Side.left == Side.left) = true := by decide
          simp only [ctxIsLeft, ctxParent, hbeq, ↓reduceIte] at hpe hother hgP
          exact ⟨hg1, hg2, hgb, hgd1, hgd2, hpe, hother.trans hgR, hgP.trans hgP0,
            hmod1.preserves_tree hS1_sub hnsib hm_gsib, joinAscInv_pres hS1_sub hmod1 hnc'' hinv''⟩
        | right =>
          obtain ⟨hg1, hg2, hgb, hgd1, hgd2, hgL, _, hgP0, hm_gsib, hinv''⟩ := hinv'
          have hbeq : (Side.right == Side.left) = false := by decide
          simp only [ctxIsLeft, ctxParent, hbeq, Bool.false_eq_true, ↓reduceIte] at hpe hother hgP
          exact ⟨hg1, hg2, hgb, hgd1, hgd2, hother.trans hgL, hpe.1, hgP.trans hgP0,
            hmod1.preserves_tree hS1_sub hnsib hm_gsib, joinAscInv_pres hS1_sub hmod1 hnc'' hinv''⟩

/-- Single ascent step of `joinAscStepP` on frame `⟨side, fid, sib⟩`, calling `rebalanceP` and
reading the new root's parent (`memoryCost ≤ 97`). -/
private theorem joinAscStepP_spec {w base n ℓ fid oh lastR : ℕ} {side : Side}
    {sib sub : NodeTree} {ctx' : List ZipperFrame} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hsb : sub.Balanced) (hlo : oh ≤ sub.ht) (hhi : sub.ht ≤ oh + 1)
    (hnd : (plug (⟨side, fid, sib⟩ :: ctx') sub).inorder.Nodup)
    (hht_lim : plugOrigHt (⟨side, fid, sib⟩ :: ctx') oh ≤ 3 * n + 6)
    (hsz_lim : (plug (⟨side, fid, sib⟩ :: ctx') sub).vertCount n + 2 ≤ 4 * n + 32)
    (hm : sub.Matches n (LevelMem.ofMem n base ℓ s.mem) fid)
    (hinv : JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) (⟨side, fid, sib⟩ :: ctx') sub.root oh) :
    let curTree := mkPair side fid sub sib
    let par := ctxParent ctx'
    ProgSpec w (joinAscStepP (![levelBase base n ℓ, nodeCount n, n], (fid, lastR))) s 97
      fun q s₁ =>
        s₁.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (curTree.inorder ++ [par].filter (· ≠ 0)) s.mem s₁.mem ∧
        ∃ t₁ : NodeTree,
          q = (par, t₁.root) ∧ t₁.Balanced ∧ t₁.inorder = curTree.inorder ∧
          max oh sib.ht + 1 ≤ t₁.ht ∧ t₁.ht ≤ max oh sib.ht + 1 + 1 ∧
          t₁.Matches n (LevelMem.ofMem n base ℓ s₁.mem) par ∧
          ParentLink n (LevelMem.ofMem n base ℓ s₁.mem) par t₁ (ctxIsLeft ctx') ∧
          ParPreserved (LevelMem.ofMem n base ℓ s.mem) (LevelMem.ofMem n base ℓ s₁.mem)
            par (ctxIsLeft ctx') := by
  set curTree := mkPair side fid sub sib
  let tl : NodeTree := side.pick sib sub
  let tr : NodeTree := side.pick sub sib
  have hcur_eq : curTree = .node fid tl tr := by cases side <;> rfl
  have hplug_eq : plug (⟨side, fid, sib⟩ :: ctx') sub = plug ctx' curTree := by cases side <;> rfl
  have hnd' : (plug ctx' curTree).inorder.Nodup := hplug_eq ▸ hnd
  have hnd_cur : (NodeTree.node fid tl tr).inorder.Nodup := hcur_eq ▸ nodup_of_plug hnd'
  obtain ⟨hf1, hf2, hsib_b, h1, h2, hSub, hSib, hPf, hmsib, hinv'⟩ := joinAscInv_head hinv
  have hLf : (LevelMem.ofMem n base ℓ s.mem).left fid = tl.root := by
    cases side <;> [exact hSub; exact hSib]
  have hRf : (LevelMem.ofMem n base ℓ s.mem).right fid = tr.root := by
    cases side <;> [exact hSib; exact hSub]
  have hml : tl.Matches n (LevelMem.ofMem n base ℓ s.mem) fid := by
    cases side
    · exact hm
    · exact hmsib
  have hmr : tr.Matches n (LevelMem.ofMem n base ℓ s.mem) fid := by
    cases side
    · exact hmsib
    · exact hm
  have hbl : tl.Balanced := by cases side <;> assumption
  have hbr : tr.Balanced := by cases side <;> assumption
  have hoh_b : max oh sib.ht + 1 ≤ 3 * n + 6 := (le_plugOrigHt ctx' _).trans hht_lim
  have hht_lr : tl.ht ≤ 3 * n + 7 ∧ tr.ht ≤ 3 * n + 7 := by
    cases side <;> dsimp only [tl, tr, Side.pick] <;> omega
  have hvc_cur : tl.vertCount n + tr.vertCount n + 2 ≤ 4 * n + 32 := by
    have hvc := Nat.add_le_add_right (vertCount_le_plug n ctx' curTree) 2 |>.trans
      (hplug_eq ▸ hsz_lim)
    rw [hcur_eq] at hvc
    simp only [NodeTree.vertCount] at hvc
    split_ifs at hvc <;> omega
  have hpl_cur : ParentLink n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx')
      (.node fid tl tr) (ctxIsLeft ctx') := by
    rw [← hcur_eq]
    refine joinAscInv_to_parentLink hnd' (fun i hi => ?_) (mkPair_root ..) hinv'
    rw [hcur_eq] at hi
    simp only [NodeTree.inorder, List.mem_append, List.mem_singleton] at hi
    rcases hi with (ha | rfl) | hb
    · exact (hml.mem_bounds ha).1
    · exact hf1
    · exact (hmr.mem_bounds hb).1
  let d3 : Fin 3 → ℕ := ![levelBase base n ℓ, nodeCount n, n]
  change ProgSpec w (joinAscStepP (d3, (fid, lastR))) s 97 _
  dsimp only [joinAscStepP, d3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 96 + (1 + 0)) (by decide) (fun _ _ h => h) ?_
  refine ProgSpec.bind (rebalanceP_spec hfr hwords hnil hown hbl hbr
    (by cases side <;> dsimp only [tl, tr, Side.pick] <;> omega)
    hnd_cur hpl_cur hf1 hf2 hLf hRf hPf hml hmr hht_lr hvc_cur) ?_
  rintro nr s₁ ⟨hfr1, hmod1, t₁, hb1, hin1, hrt1, hlo1, hhi1, hm1, hpl1, hpres1⟩
  have hnrN : nr < nodeCount n := hrt1 ▸ hm1.root_lt_nodeCount
  refine ProgSpec.read_bind (field_addr_lt_frontier (hfr1 ▸ hfr) 2 (by decide) nr hnrN) ?_
  have hgp_eq : s₁.mem (levelBase base n ℓ + 2 * nodeCount n + nr) = ctxParent ctx' := by
    cases t₁ with
    | nil =>
      have : (NodeTree.node fid tl tr).inorder = [] := hin1.symm
      simp [NodeTree.inorder] at this
    | node y _ _ =>
      simp only [NodeTree.root] at hrt1
      subst hrt1
      exact mem_parent_of_ofMem hnrN hm1.2.2.2.2.1
  rw [hgp_eq]
  rw [← hcur_eq] at hmod1 hin1
  refine ProgSpec.pure ⟨hfr1, hmod1, t₁, by rw [hrt1], hb1, hin1, ?_,
    by cases side <;> dsimp only [tl, tr, Side.pick] at hhi1 ⊢ <;> omega, hm1, hpl1, hpres1⟩
  cases side <;> simp only [tl, tr, Side.pick] at hlo1 ⊢ <;> split_ifs at hlo1 <;> omega

/-- Rebalancing ascent loop of `joinP`: walks `ctx` upward calling `rebalanceP`, restoring a
balanced tree with height in `[plugOrigHt ctx oh, plugOrigHt ctx oh + 1]` in `≤ 97 * ctx.length`
memory operations. -/
private theorem joinAscLoop_spec {w base n ℓ : ℕ} (hwords : Fits w (4 * n + 32)) :
    ∀ (ctx : List ZipperFrame) (fuel : ℕ) (sub : NodeTree) (oh lastR : ℕ) (s : Memory.State),
      ctx.length ≤ fuel →
      levelBase base n ℓ + levelStride n ≤ s.frontier →
      (LevelMem.ofMem n base ℓ s.mem).NilZero →
      (∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3) →
      sub.Balanced → oh ≤ sub.ht → sub.ht ≤ oh + 1 →
      (plug ctx sub).inorder.Nodup →
      plugOrigHt ctx oh ≤ 3 * n + 6 →
      (plug ctx sub).vertCount n + 2 ≤ 4 * n + 32 →
      sub.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx) →
      JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx sub.root oh →
      ProgSpec w (boundedWhile (fun _ st => 0 < st.1) joinAscStepP
        ![levelBase base n ℓ, nodeCount n, n] fuel (ctxParent ctx, lastR)) s (97 * ctx.length)
        fun res s' =>
        res.1 = 0 ∧
        s'.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (plug ctx sub).inorder s.mem s'.mem ∧
        ∃ t' : NodeTree,
          t'.Balanced ∧ t'.inorder = (plug ctx sub).inorder ∧
          (if ctx = [] then t' = sub ∧ res.2 = lastR else t'.root = res.2) ∧
          plugOrigHt ctx oh ≤ t'.ht ∧ t'.ht ≤ plugOrigHt ctx oh + 1 ∧
          t'.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  intro ctx
  induction ctx with
  | nil =>
    intro fuel sub oh lastR s _ _ _ _ hsb hlo hhi _ _ _ hm _
    dsimp only [ctxParent]
    rw [boundedWhile_of_not (fun _ (st : ℕ × ℕ) => 0 < st.1) _ _ _ _ (by simp)]
    exact ProgSpec.pure ⟨rfl, rfl, OnlyModNodes.refl s.mem, sub, hsb, rfl, ⟨rfl, rfl⟩, hlo, hhi, hm⟩
  | cons f ctx' ih =>
    intro fuel sub oh lastR s hle hfr hnil hown hsb hlo hhi hnd hht_lim hsz_lim hm hinv
    cases fuel with
    | zero => simp at hle
    | succ fuel' =>
      cases f with
      | mk side fid sib =>
        set curTree := mkPair side fid sub sib
        have hplug_eq : plug (⟨side, fid, sib⟩ :: ctx') sub = plug ctx' curTree := by
          cases side <;> rfl
        have hnd' : (plug ctx' curTree).inorder.Nodup := hplug_eq ▸ hnd
        have hf1 : 1 ≤ fid := by cases side <;> exact hinv.1
        have hinv' : JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx' fid (max oh sib.ht + 1) := by
          cases side <;> exact hinv.2.2.2.2.2.2.2.2.2
        dsimp only [ctxParent]
        rw [boundedWhile_unfold_pos (guard := fun _ (st : ℕ × ℕ) => 0 < st.1) (by omega)]
        refine ProgSpec.weaken (C₁ := 97 + 97 * ctx'.length) (by simp; omega) (fun _ _ h => h) ?_
        refine ProgSpec.bind (joinAscStepP_spec (lastR := lastR) hfr hwords hnil hown
          hsb hlo hhi hnd hht_lim hsz_lim hm hinv) ?_
        rintro ⟨gp, nr⟩ s₁ ⟨hfr1, hmod1, t₁, heq, hb1, hin1, hlo1, hhi1, hm1, hpl1, hpres1⟩
        injection heq with hgp_e hnr_e
        subst hgp_e
        subst hnr_e
        set S₁ := curTree.inorder ++ [ctxParent ctx'].filter (· ≠ 0)
        have hS1_sub : ∀ i ∈ S₁, i < nodeCount n := fun i hi => by
          simp only [S₁, List.mem_append, List.mem_filter, List.mem_singleton,
            decide_eq_true_eq] at hi
          rcases hi with hcur | ⟨rfl, hne⟩
          · exact Nat.lt_succ_of_le (hm1.mem_bounds (hin1.symm ▸ hcur)).2
          · cases ctx' with
            | nil => exact absurd rfl hne
            | cons g _ =>
              cases g with
              | mk gs gid _ =>
                have hg2 : gid ≤ 3 * n := by cases gs <;> exact hinv'.2.1
                exact Nat.lt_succ_of_le hg2
        have h0_nS1 : 0 ∉ S₁ := fun h => by
          simp only [S₁, List.mem_append, List.mem_filter, List.mem_singleton,
            decide_eq_true_eq] at h
          rcases h with hcur | ⟨_, hne⟩
          · have := (hm1.mem_bounds (hin1.symm ▸ hcur)).1
            omega
          · exact hne rfl
        obtain ⟨hnil1, hown1⟩ := hmod1.preserves_nilZero_ownMask hS1_sub h0_nS1 hnil hown
        have hplug_in_eq : (plug ctx' t₁).inorder = (plug ctx' curTree).inorder :=
          plug_inorder_congr ctx' hin1
        have hvc_eq : (plug ctx' t₁).vertCount n = (plug ctx' curTree).vertCount n := by
          rw [vertCount_eq_filter_inorder, vertCount_eq_filter_inorder, hplug_in_eq]
        have hinv1 := joinAscInv_after_rebalance hnd' hmod1 hS1_sub hinv' hpl1 hpres1
        refine (ih fuel' t₁ (max oh sib.ht + 1) t₁.root s₁ (by simp at hle; omega) (hfr1 ▸ hfr)
          hnil1 hown1 hb1 hlo1 hhi1 (hplug_in_eq ▸ hnd') hht_lim (hvc_eq ▸ hplug_eq ▸ hsz_lim)
          hm1 hinv1).weaken le_rfl ?_
        rintro res s₂ ⟨hz2, hfr2, hmod2, t₂, hb2, hin2, hrt2, hlo2, hhi2, hm2⟩
        refine ⟨hz2, hfr2.trans hfr1, ?_, t₂, hb2, hin2.trans (hplug_in_eq.trans
          (congrArg NodeTree.inorder hplug_eq.symm)), ?_, hlo2, hhi2, hm2⟩
        · rw [hplug_eq]
          refine (hmod1.trans hmod2).mono fun i hi => ?_
          simp only [List.mem_append, S₁, List.mem_filter, List.mem_singleton,
            decide_eq_true_eq] at hi
          rcases hi with (hcur | ⟨rfl, hne⟩) | h2
          · exact (mem_plug_inorder_iff ctx' curTree i).mpr (Or.inl hcur)
          · cases ctx' with
            | nil => exact absurd rfl hne
            | cons g _ =>
              exact (mem_plug_inorder_iff (g :: _) curTree _).mpr
                (Or.inr (by simp [zipperNodes, ctxParent]))
          · exact hplug_in_eq ▸ h2
        · simp only [List.cons_ne_nil, ↓reduceIte]
          cases ctx' with
          | nil =>
            simp only [↓reduceIte] at hrt2
            rw [hrt2.1, hrt2.2]
          | cons _ _ =>
            simp only [List.cons_ne_nil, ↓reduceIte] at hrt2
            exact hrt2

/-- Single read-only step of `joinDescRStepP` / `joinDescLStepP`. -/
private theorem joinDescStep_spec {w base n ℓ hT x par : ℕ} (side : Side) {l r : NodeTree}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hxN : x < nodeCount n)
    (hL : (LevelMem.ofMem n base ℓ s.mem).left x = l.root)
    (hR : (LevelMem.ofMem n base ℓ s.mem).right x = r.root)
    (hml : l.Matches n (LevelMem.ofMem n base ℓ s.mem) x)
    (hmr : r.Matches n (LevelMem.ofMem n base ℓ s.mem) x) :
    let child := side.pick r l
    ProgSpec w (side.descStepP ((levelBase base n ℓ, nodeCount n, n, hT),
        (x, par, (NodeTree.node x l r).ht))) s 2
      (fun q s₁ => q = (child.root, x, child.ht) ∧ s₁ = s) := by
  cases side with
  | right =>
    dsimp only [Side.descStepP, Side.pick, joinDescRStepP]
    refine ProgSpec.weaken (C₁ := 1 + (1 + 0)) (by decide) (fun _ _ h => h) ?_
    refine ProgSpec.read_bind
      (by simpa only [Nat.one_mul] using field_addr_lt_frontier hfr 1 (by decide) x hxN) ?_
    rw [mem_right_of_ofMem hxN hR]
    refine ProgSpec.read_bind
      (field_addr_lt_frontier hfr 3 (by decide) r.root hmr.root_lt_nodeCount) ?_
    rw [mem_height_of_matches hnil hmr]
    exact ProgSpec.pure ⟨rfl, rfl⟩
  | left =>
    dsimp only [Side.descStepP, Side.pick, joinDescLStepP]
    refine ProgSpec.weaken (C₁ := 1 + (1 + 0)) (by decide) (fun _ _ h => h) ?_
    refine ProgSpec.read_bind
      (by simpa only [Nat.zero_mul, Nat.add_zero] using
        field_addr_lt_frontier hfr 0 (by decide) x hxN) ?_
    rw [mem_left_of_ofMem hxN hL]
    refine ProgSpec.read_bind
      (field_addr_lt_frontier hfr 3 (by decide) l.root hml.root_lt_nodeCount) ?_
    rw [mem_height_of_matches hnil hml]
    exact ProgSpec.pure ⟨rfl, rfl⟩

/-- Spine descent loop of `joinP`, unified over right-spine (`side = .right`) and left-spine
(`side = .left`) traversal (`memoryCost ≤ 2 * (t.ht - hT)`). -/
private theorem joinDescLoop_spec {w base n ℓ hT : ℕ} {s : Memory.State} (side : Side)
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero) :
    ∀ (t : NodeTree) (fuel : ℕ) (ctx : List ZipperFrame),
      t.ht ≤ fuel → t.Balanced →
      t.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx) →
      JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx t.root t.ht →
      (∀ f ∈ ctx, f.side = side) →
      (ctx = [] ∨ hT ≤ t.ht + 1) →
      ProgSpec w (boundedWhile (fun (_, _, _, hTarget) (_, _, hc) => hTarget < hc)
        side.descStepP (levelBase base n ℓ, nodeCount n, n, hT) fuel
        (t.root, ctxParent ctx, t.ht)) s (2 * (t.ht - hT)) fun res s' =>
        let (rc, rp, _) := res
        s' = s ∧ ∃ c ctx',
          c.Balanced ∧ c.ht ≤ hT ∧ (∀ f ∈ ctx', f.side = side) ∧
          ((ctx ≠ [] ∨ hT < t.ht) → ctx' ≠ [] ∧ hT ≤ c.ht + 1) ∧
          rc = c.root ∧ rp = ctxParent ctx' ∧
          ctx'.length ≤ ctx.length + (t.ht - hT) ∧
          plug ctx' c = plug ctx t ∧
          c.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx') ∧
          JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx' c.root c.ht := by
  intro t
  have hstop : ∀ (u : NodeTree) (f : ℕ) (c0 : List ZipperFrame),
      ¬ hT < u.ht → u.Balanced →
      u.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent c0) →
      JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) c0 u.root u.ht →
      (∀ g ∈ c0, g.side = side) → (c0 = [] ∨ hT ≤ u.ht + 1) →
      ProgSpec w (boundedWhile (fun (_, _, _, hTarget) (_, _, hc) => hTarget < hc)
        side.descStepP (levelBase base n ℓ, nodeCount n, n, hT) f
        (u.root, ctxParent c0, u.ht)) s (2 * (u.ht - hT)) fun res s' =>
        let (rc, rp, _) := res
        s' = s ∧ ∃ c ctx',
          c.Balanced ∧ c.ht ≤ hT ∧ (∀ g ∈ ctx', g.side = side) ∧
          ((c0 ≠ [] ∨ hT < u.ht) → ctx' ≠ [] ∧ hT ≤ c.ht + 1) ∧
          rc = c.root ∧ rp = ctxParent ctx' ∧
          ctx'.length ≤ c0.length + (u.ht - hT) ∧
          plug ctx' c = plug c0 u ∧
          c.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx') ∧
          JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx' c.root c.ht := by
    intro u f c0 hng hub hum huinv huhall hulow
    rw [boundedWhile_of_not
      (fun (e : ℕ × ℕ × ℕ × ℕ) (st : ℕ × ℕ × ℕ) => e.2.2.2 < st.2.2) _ _ _ _ hng]
    exact ProgSpec.weaken (C₁ := 0) (Nat.zero_le _) (fun _ _ h => h)
      (ProgSpec.pure ⟨rfl, u, c0, hub, by omega, huhall,
        fun h => by
          rcases hulow with rfl | h1
          · rcases h with hne | hlt
            · exact absurd rfl hne
            · exact absurd hlt hng
          · exact ⟨h.elim id (fun hlt => absurd hlt hng), h1⟩,
        rfl, rfl, Nat.le_add_right _ _, rfl, hum, huinv⟩)
  induction t with
  | nil =>
    intro fuel ctx _ hb hm hinv hall hlow
    exact hstop .nil fuel ctx (by simp [NodeTree.ht]) hb hm hinv hall hlow
  | node x l r ihl ihr =>
    intro fuel ctx hle hb hm hinv hall hlow
    by_cases hgt : hT < (NodeTree.node x l r).ht
    · cases fuel with
      | zero => simp [NodeTree.ht] at hle
      | succ fuel' =>
        obtain ⟨hbl, hbr, hbd⟩ := hb
        obtain ⟨hx1, hx2, hLx, hRx, hPx, _, _, _, hml, hmr⟩ := hm
        have hxN : x < nodeCount n := Nat.lt_succ_of_le hx2
        let d4 : ℕ × ℕ × ℕ × ℕ := (levelBase base n ℓ, nodeCount n, n, hT)
        dsimp only [NodeTree.root]
        rw [boundedWhile_unfold_pos
          (guard := fun (e : ℕ × ℕ × ℕ × ℕ) (st : ℕ × ℕ × ℕ) => e.2.2.2 < st.2.2) hgt]
        let child : NodeTree := side.pick r l
        let sib : NodeTree := side.pick l r
        have hall' : ∀ g ∈ (⟨side, x, sib⟩ :: ctx), g.side = side := fun g hg => by
          rcases List.mem_cons.mp hg with rfl | h
          · rfl
          · exact hall g h
        refine ProgSpec.weaken (C₁ := 2 + 2 * (child.ht - hT))
          (by cases side <;> simp [child, Side.pick, NodeTree.ht] at hgt ⊢ <;> omega)
          (fun _ _ h => h) ?_
        refine ProgSpec.bind (joinDescStep_spec side hfr hnil hxN hLx hRx hml hmr) ?_
        rintro _ s₁ ⟨rfl, hs1⟩
        rw [hs1]
        have hih : ProgSpec w (boundedWhile (fun (_, _, _, hTarget) (_, _, hc) => hTarget < hc)
            side.descStepP d4 fuel' (child.root, x, child.ht)) s (2 * (child.ht - hT))
            fun res s' =>
            let (rc, rp, _) := res
            s' = s ∧ ∃ c ctx',
              c.Balanced ∧ c.ht ≤ hT ∧ (∀ f ∈ ctx', f.side = side) ∧
              ((⟨side, x, sib⟩ :: ctx ≠ [] ∨ hT < child.ht) → ctx' ≠ [] ∧ hT ≤ c.ht + 1) ∧
              rc = c.root ∧ rp = ctxParent ctx' ∧
              ctx'.length ≤ (⟨side, x, sib⟩ :: ctx).length + (child.ht - hT) ∧
              plug ctx' c = plug (⟨side, x, sib⟩ :: ctx) child ∧
              c.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx') ∧
              JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx' c.root c.ht := by
          cases side with
          | right =>
            exact ihr fuel' (⟨.right, x, l⟩ :: ctx) (by simp [NodeTree.ht] at hle; omega) hbr hmr
              ⟨hx1, hx2, hbl, by omega, by omega, hLx, hRx, hPx, hml,
                by simpa only [NodeTree.root, NodeTree.ht, Nat.max_comm] using hinv⟩
              hall' (Or.inr (by simp [NodeTree.ht] at hgt hbd; omega))
          | left =>
            exact ihl fuel' (⟨.left, x, r⟩ :: ctx) (by simp [NodeTree.ht] at hle; omega) hbl hml
              ⟨hx1, hx2, hbr, by omega, by omega, hLx, hRx, hPx, hmr,
                by simpa only [NodeTree.root, NodeTree.ht] using hinv⟩
              hall' (Or.inr (by simp [NodeTree.ht] at hgt hbd; omega))
        refine hih.weaken le_rfl ?_
        rintro res s' ⟨rfl, c, ctx', hcb, hcle, hall'', hgt_c, hr1, hr2, hlen, hplg, hcm, hci⟩
        refine ⟨rfl, c, ctx', hcb, hcle, hall'', fun _ => hgt_c (Or.inl (by simp)), hr1, hr2,
          by cases side <;>
               simp only [child, Side.pick, List.length_cons, NodeTree.ht] at hlen hgt ⊢ <;> omega,
          by cases side <;> exact hplg, hcm, hci⟩
    · exact hstop (.node x l r) fuel ctx hgt hb hm hinv hall hlow

/-- Shared splice block inside `joinP`: wires `m`'s children `(tL, tR)` and parent `par`, updates
children's parent pointers, and recomputes `m`'s metadata (`memoryCost ≤ 17`). -/
private theorem joinLinkBlock_spec {w base n ℓ m par parL parR : ℕ} {tL tR : NodeTree}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 3 * n) (hpar : par ≤ 3 * n)
    (hnd : (NodeTree.node m tL tR).inorder.Nodup)
    (hml : tL.Matches n (LevelMem.ofMem n base ℓ s.mem) parL)
    (hmr : tR.Matches n (LevelMem.ofMem n base ℓ s.mem) parR)
    (hhl : tL.ht ≤ 3 * n + 8) (hhr : tR.ht ≤ 3 * n + 8)
    (hsz : tL.vertCount n + tR.vertCount n + 1 ≤ 4 * n + 32) :
    ProgSpec w (joinLinkBlockP ![levelBase base n ℓ, nodeCount n, n, tL.root, m, tR.root, par])
      s 17 fun _ s' =>
      s'.frontier = s.frontier ∧
      OnlyModNodes base n ℓ ([m, tL.root, tR.root].filter (· ≠ 0)) s.mem s'.mem ∧
      (NodeTree.node m tL tR).Matches n (LevelMem.ofMem n base ℓ s'.mem) par := by
  obtain ⟨hnm_l, hnm_r, hnd_l, hnd_r, hl_r⟩ := NodeTree.nodup_node_iff.mp hnd
  have hmN : m < nodeCount n := Nat.lt_succ_of_le hm2
  have hlN := hml.root_lt_nodeCount
  have hrN := hmr.root_lt_nodeCount
  have hlt := field_addr_lt_frontier hfr
  have hfit_l : Fits w tL.root := hwords.of_le (by dsimp only [nodeCount] at hlN; omega)
  have hfit_r : Fits w tR.root := hwords.of_le (by dsimp only [nodeCount] at hrN; omega)
  have hfit_p : Fits w par := by fits
  have hfit_m : Fits w m := by fits
  let lb := levelBase base n ℓ
  let N := nodeCount n
  let d7 : Fin 7 → ℕ := ![lb, N, n, tL.root, m, tR.root, par]
  change ProgSpec w (joinLinkBlockP d7) s 17 _
  dsimp only [joinLinkBlockP, d7]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set S := [m, tL.root, tR.root].filter (· ≠ 0)
  have hmS : m ∈ S := by simp [S]; omega
  refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + (1 + 12))))) (by decide) (fun _ _ h => h) ?_
  refine ProgSpec.write_bind
    (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) m hmN) hfit_l ?_
  refine ProgSpec.write_bind
    (by simpa only [Nat.one_mul] using hlt 1 (by decide) m hmN) hfit_r ?_
  refine ProgSpec.write_bind (hlt 2 (by decide) m hmN) hfit_p ?_
  dsimp only
  set m3 := Function.update (Function.update (Function.update s.mem (lb + m) tL.root)
    (lb + N + m) tR.root) (lb + 2 * N + m) par
  have hM3 : LevelMem.ofMem n base ℓ m3 =
      (((LevelMem.ofMem n base ℓ s.mem).setF 0 m tL.root).setF 1 m tR.root).setF 2 m par :=
    onlyModNodes_set3_ofMem hmN
  have hmod3 : OnlyModNodes base n ℓ S s.mem m3 := onlyModNodes_write3.mono (by simp [hmS])
  have hml3 : tL.Matches n (LevelMem.ofMem n base ℓ m3) parL :=
    hM3 ▸ matches_setF3_of_notMem hnm_l hml
  have hmr3 : tR.Matches n (LevelMem.ofMem n base ℓ m3) parR :=
    hM3 ▸ matches_setF3_of_notMem hnm_r hmr
  refine ProgSpec.bind (setRootParent_spec (s := ⟨m3, s.frontier⟩) (S := S) hfr hfit_m hnd_l hml3
    (fun h => by simp [S, h])) ?_
  rintro _ s₄ ⟨hfr4, hmodL, hM4, hml4⟩
  have hmr4 := setRootParent_preserves_disj hM4 hl_r hmr3
  refine ProgSpec.bind (setRootParent_spec (S := S) (hfr4 ▸ hfr) hfit_m hnd_r hmr4
    (fun h => by simp [S, h])) ?_
  rintro _ s₅ ⟨hfr5, hmodR, hM5, hmr5⟩
  have hmod5 : OnlyModNodes base n ℓ S s.mem s₅.mem :=
    ((hmod3.trans hmodL).trans hmodR).mono (by simp)
  have hfr5 : s₅.frontier = s.frontier := hfr5.trans hfr4
  have hS_sub : ∀ i ∈ S, i < nodeCount n :=
    all_of_filter_ne_zero fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> assumption
  obtain ⟨hnil5, hown5⟩ := hmod5.preserves_nilZero_ownMask hS_sub (by simp [S]) hnil hown
  have hne_lm : tL.root ≠ m := fun h => hnm_l (h ▸ root_mem_inorder_of_ne_zero (by omega))
  have hne_rm : tR.root ≠ m := fun h => hnm_r (h ▸ root_mem_inorder_of_ne_zero (by omega))
  have hml5 := setRootParent_preserves_disj hM5 (fun i h1 h2 => hl_r i h2 h1) hml4
  obtain ⟨hL5, hR5, hP5⟩ := LevelMem.linkBlock_fields hM3 hM4 hM5 hne_lm.symm hne_rm.symm
  refine (recomputeNodeP_spec (w := w) (par := par) (hfr5 ▸ hfr) hwords hnil5 hown5 hm1 hm2
    hL5 hR5 hP5
    hml5 hmr5 hnm_l hnm_r hhl hhr hsz).weaken le_rfl ?_
  rintro _ s₆ ⟨hfr6, hmod6, hm6⟩
  exact ⟨hfr6.trans hfr5,
    (hmod5.trans hmod6).mono fun i hi => by
      rcases List.mem_append.mp hi with h | h
      · exact h
      · exact (List.mem_singleton.mp h) ▸ hmS,
    hm6⟩

private theorem plug_inorder_uniform_side (m : ℕ) (side : Side) (ctx : List ZipperFrame)
    (u v : NodeTree) (hall : ∀ f ∈ ctx, f.side = side) :
    (plug ctx (.node m u v)).inorder =
      match side with
      | .right => (plug ctx u).inorder ++ [m] ++ v.inorder
      | .left => u.inorder ++ [m] ++ (plug ctx v).inorder := by
  induction ctx generalizing u v with
  | nil => cases side <;> rfl
  | cons f cs ih =>
    cases f with
    | mk fs fid sib =>
      have hfs : fs = side := hall _ (List.mem_cons_self ..)
      subst fs
      have hcs : ∀ g ∈ cs, g.side = side := fun g hg => hall g (List.mem_cons_of_mem _ hg)
      cases side with
      | right =>
        exact (plug_inorder_congr cs (by simp [NodeTree.inorder, List.append_assoc])).trans
          (ih (.node fid sib u) v hcs)
      | left =>
        exact (plug_inorder_congr cs (by simp [NodeTree.inorder, List.append_assoc])).trans
          (ih u (.node fid v sib) hcs)

private theorem joinAscInv_set_child {base n ℓ m p oldR oh : ℕ} {side : Side}
    {sib tL tR : NodeTree} {ctx' : List ZipperFrame} {m₂ m₃ : ℕ → ℕ}
    (hpN : p < nodeCount n)
    (hnd_all : (plug (⟨side, p, sib⟩ :: ctx') (.node m tL tR)).inorder.Nodup)
    (hinv2 : JoinAscInv n (LevelMem.ofMem n base ℓ m₂) (⟨side, p, sib⟩ :: ctx') oldR oh)
    (hu : LevelMem.ofMem n base ℓ m₃ = (LevelMem.ofMem n base ℓ m₂).setF side.field p m)
    (hu_mod : OnlyModNodes base n ℓ [p] m₂ m₃) :
    JoinAscInv n (LevelMem.ofMem n base ℓ m₃) (⟨side, p, sib⟩ :: ctx') m oh := by
  have hnd_p : (plug ctx' (mkPair side p (.node m tL tR) sib)).inorder.Nodup := by
    cases side <;> exact hnd_all
  have hnd_top : (mkPair side p (.node m tL tR) sib).inorder.Nodup := nodup_of_plug hnd_p
  have hp_nsib : p ∉ sib.inorder := ((mkPair_nodup_iff side p _ sib).mp hnd_top).2.1
  have hp_nc' : ∀ i ∈ zipperNodes ctx', i ∉ [p] := fun i hi hip =>
    disjoint_sub_zipperNodes hnd_p i
      ((mkPair_mem_inorder_iff side p i _ sib).mpr
        (Or.inr (Or.inl (List.mem_singleton.mp hip)))) hi
  have hSp : ∀ i ∈ [p], i < nodeCount n := fun _ hi => (List.mem_singleton.mp hi) ▸ hpN
  cases side with
  | right =>
    obtain ⟨hp1, hp2, hsb, hd1, hd2, hpL, _, hpP, hmsib, hci'⟩ := hinv2
    refine ⟨hp1, hp2, hsb, hd1, hd2, ?_, ?_, ?_, ?_, joinAscInv_pres hSp hu_mod hp_nc' hci'⟩
    · rw [hu]
      simp [Side.field, LevelMem.setF, hpL]
    · rw [hu]
      simp [Side.field, LevelMem.setF]
    · rw [hu]
      simp [Side.field, LevelMem.setF, hpP]
    · rw [hu]
      exact LevelMem.matches_setF_of_notMem (by decide) hp_nsib hmsib
  | left =>
    obtain ⟨hp1, hp2, hsb, hd1, hd2, _, hpR, hpP, hmsib, hci'⟩ := hinv2
    refine ⟨hp1, hp2, hsb, hd1, hd2, ?_, ?_, ?_, ?_, joinAscInv_pres hSp hu_mod hp_nc' hci'⟩
    · rw [hu]
      simp [Side.field, LevelMem.setF]
    · rw [hu]
      simp [Side.field, LevelMem.setF, hpR]
    · rw [hu]
      simp [Side.field, LevelMem.setF, hpP]
    · rw [hu]
      exact LevelMem.matches_setF_of_notMem (by decide) hp_nsib hmsib

/-- Links `m` to `(tL, tR)` with parent `p` and attaches `p`'s `side`-child pointer to `m`,
establishing the ascent loop preconditions (`memoryCost ≤ 18`). -/
private theorem joinP_splice_link_spec {w base n ℓ m p : ℕ} {side : Side}
    {sib c tA tB : NodeTree} {ctx' : List ZipperFrame} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 3 * n)
    (hhtA : tA.ht ≤ 3 * n) (hhtB : tB.ht ≤ 3 * n)
    (hnd_all : (plug (⟨side, p, sib⟩ :: ctx')
      (.node m (side.pick c tA) (side.pick tB c))).inorder.Nodup)
    (hmA : tA.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmB : tB.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hplg : plug (⟨side, p, sib⟩ :: ctx') c = side.pick tA tB)
    (hcm : c.Matches n (LevelMem.ofMem n base ℓ s.mem) p)
    (hci : JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) (⟨side, p, sib⟩ :: ctx') c.root c.ht) :
    let lb := levelBase base n ℓ
    let N := nodeCount n
    let tL := side.pick c tA
    let tR := side.pick tB c
    let addr := side.pick (lb + N + p) (lb + p)
    ProgSpec w (do
        joinLinkBlockP ![lb, N, n, tL.root, m, tR.root, p]
        Memory.write addr m)
      s 18 fun _ s₃ =>
        s₃.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (p :: [m, tL.root, tR.root].filter (· ≠ 0)) s.mem s₃.mem ∧
        (LevelMem.ofMem n base ℓ s₃.mem).NilZero ∧
        (∀ i, (LevelMem.ofMem n base ℓ s₃.mem).ownMask i ≤ 3) ∧
        (NodeTree.node m tL tR).Matches n (LevelMem.ofMem n base ℓ s₃.mem) p ∧
        JoinAscInv n (LevelMem.ofMem n base ℓ s₃.mem) (⟨side, p, sib⟩ :: ctx') m c.ht := by
  let lb := levelBase base n ℓ
  let N := nodeCount n
  let tL := side.pick c tA
  let tR := side.pick tB c
  let addr := side.pick (lb + N + p) (lb + p)
  have hnd_m : (NodeTree.node m tL tR).inorder.Nodup := nodup_of_plug hnd_all
  obtain ⟨hp1, hp2, _, _, _, _, _, _, _, _⟩ := joinAscInv_head hci
  have hpN : p < nodeCount n := Nat.lt_succ_of_le hp2
  have hmN : m < nodeCount n := Nat.lt_succ_of_le hm2
  have hht_c : c.ht ≤ (side.pick tA tB).ht := by
    have := length_add_ht_le_plug_ht (⟨side, p, sib⟩ :: ctx') c
    rw [hplg] at this
    omega
  have hvc_m : tL.vertCount n + tR.vertCount n + 1 ≤ 4 * n + 32 := by
    have := NodeTree.vertCount_le_of_nodup n hnd_m
    simp only [NodeTree.vertCount] at this
    split_ifs at this <;> omega
  have hlink := joinLinkBlock_spec (w := w) (m := m) (par := p)
    (parL := side.pick p 0) (parR := side.pick 0 p)
    hfr hwords hnil hown hm1 hm2 hp2 hnd_m
    (by cases side <;> assumption) (by cases side <;> assumption)
    (by cases side <;> simp only [tL, Side.pick] at hht_c ⊢ <;> omega)
    (by cases side <;> simp only [tR, Side.pick] at hht_c ⊢ <;> omega) hvc_m
  refine ProgSpec.weaken (C₁ := 17 + 1) (by decide) (fun _ _ h => h) ?_
  refine ProgSpec.bind hlink ?_
  rintro _ s₂ ⟨hfr2, hmod2, hm_m2⟩
  have haddr_eq : addr = lb + side.field * N + p := by
    cases side <;> simp [addr, Side.pick, Side.field, lb, N]
  have hk_lt : side.field < 6 := by cases side <;> decide
  have hfit_m : Fits w m := by fits
  have hlt_addr : addr < s₂.frontier := by
    rw [haddr_eq]
    exact field_addr_lt_frontier (hfr2 ▸ hfr) side.field (by omega) p hpN
  refine ProgSpec.write hlt_addr hfit_m ?_
  set s₃ : Memory.State := ⟨Function.update s₂.mem addr m, s₂.frontier⟩
  set S₂ := [m, tL.root, tR.root].filter (· ≠ 0)
  have hS2_sub : ∀ i ∈ S₂, i < nodeCount n :=
    all_of_filter_ne_zero fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      have hAN := hmA.root_lt_nodeCount
      have hBN := hmB.root_lt_nodeCount
      have hcN := hcm.root_lt_nodeCount
      cases side <;> simp only [tL, tR, Side.pick] at hi <;>
        (rcases hi with rfl | rfl | rfl <;> assumption)
  have hdisj2 := disjoint_sub_zipperNodes hnd_all
  have hS2_nz : ∀ i ∈ zipperNodes (⟨side, p, sib⟩ :: ctx'), i ∉ S₂ := fun i hi hiS => by
    simp only [S₂, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq] at hiS
    rcases hiS.1 with rfl | rfl | rfl
    · exact hdisj2 _ (by simp [NodeTree.inorder]) hi
    · exact hdisj2 _ (by
        rw [NodeTree.inorder]
        exact List.mem_append_left _
          (List.mem_append_left _ (root_mem_inorder_of_ne_zero hiS.2))) hi
    · exact hdisj2 _ (by
        rw [NodeTree.inorder]
        exact List.mem_append_right _ (root_mem_inorder_of_ne_zero hiS.2)) hi
  have hu_mod : OnlyModNodes base n ℓ [p] s₂.mem s₃.mem := by
    dsimp only [s₃]
    rw [haddr_eq]
    exact OnlyModNodes.of_update hk_lt (List.mem_singleton.mpr rfl)
  have hmod23 : OnlyModNodes base n ℓ (p :: S₂) s.mem s₃.mem :=
    (hmod2.trans hu_mod).mono fun i hi => by
      rcases List.mem_append.mp hi with h | h
      · exact List.mem_cons_of_mem _ h
      · exact (List.mem_singleton.mp h) ▸ List.mem_cons_self ..
  have hS23_sub : ∀ i ∈ p :: S₂, i < nodeCount n := fun i hi => by
    rcases List.mem_cons.mp hi with rfl | h
    · exact hpN
    · exact hS2_sub i h
  obtain ⟨hnil3, hown3⟩ := hmod23.preserves_nilZero_ownMask hS23_sub (by simp [S₂]; omega) hnil hown
  have hu : LevelMem.ofMem n base ℓ s₃.mem = (LevelMem.ofMem n base ℓ s₂.mem).setF side.field p m :=
    by
      dsimp only [s₃]
      rw [haddr_eq]
      exact LevelMem.ofMem_update_field (by omega) hpN
  exact ⟨hfr2, hmod23, hnil3, hown3,
    hu ▸ LevelMem.matches_setF_of_notMem hk_lt (fun h => hdisj2 p h (by simp [zipperNodes])) hm_m2,
    joinAscInv_set_child hpN hnd_all (joinAscInv_pres hS2_sub hmod2 hS2_nz hci) hu hu_mod⟩

/-- Splice-and-ascend tail of `joinP`, unified across right-spine (`side = .right`, `tA` deeper)
and left-spine (`side = .left`, `tB` deeper) branches. -/
private theorem joinP_splice_asc_spec {w base n ℓ m p : ℕ} {side : Side}
    {sib c tA tB : NodeTree} {ctx' : List ZipperFrame} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 3 * n) (hbA : tA.Balanced) (hbB : tB.Balanced)
    (hnd : (NodeTree.node m tA tB).inorder.Nodup)
    (hmA : tA.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmB : tB.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hcb : c.Balanced)
    (hcle : c.ht ≤ side.pick (tB.ht + 1) (tA.ht + 1))
    (hcge : side.pick (tB.ht + 1) (tA.ht + 1) ≤ c.ht + 1)
    (hbig : match side with | .right => tB.ht + 1 < tA.ht | .left => tA.ht + 1 < tB.ht)
    (hall : ∀ f ∈ (⟨side, p, sib⟩ :: ctx'), f.side = side)
    (hlen : (⟨side, p, sib⟩ :: ctx').length ≤
      side.pick (tA.ht - (tB.ht + 1)) (tB.ht - (tA.ht + 1)))
    (hplg : plug (⟨side, p, sib⟩ :: ctx') c = side.pick tA tB)
    (hcm : c.Matches n (LevelMem.ofMem n base ℓ s.mem) p)
    (hci : JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) (⟨side, p, sib⟩ :: ctx') c.root c.ht) :
    let lb := levelBase base n ℓ
    let N := nodeCount n
    let tL := side.pick c tA
    let tR := side.pick tB c
    let addr := side.pick (lb + N + p) (lb + p)
    let hT := side.pick (tB.ht + 1) (tA.ht + 1)
    let tDeep := side.pick tA tB
    ProgSpec w (do
        joinLinkBlockP ![lb, N, n, tL.root, m, tR.root, p]
        Memory.write addr m
        let asc ← boundedWhile (fun _ st => 0 < st.1) joinAscStepP ![lb, N, n] (3 * n + 1) (p, p)
        pure asc.2)
      s (17 + (1 + (97 * (tDeep.ht - hT) + 0)))
      fun res s₄ =>
        s₄.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (NodeTree.node m tA tB).inorder s.mem s₄.mem ∧
        ∃ t' : NodeTree,
          t'.Balanced ∧ t'.inorder = (NodeTree.node m tA tB).inorder ∧ t'.root = res ∧
          max tA.ht tB.ht ≤ t'.ht ∧ t'.ht ≤ max tA.ht tB.ht + 1 ∧
          t'.Matches n (LevelMem.ofMem n base ℓ s₄.mem) 0 := by
  let lb := levelBase base n ℓ
  let N := nodeCount n
  let tL := side.pick c tA
  let tR := side.pick tB c
  let addr := side.pick (lb + N + p) (lb + p)
  let tDeep := side.pick tA tB
  have hhtA : tA.ht ≤ 3 * n := hmA.ht_le
  have hhtB : tB.ht ≤ 3 * n := hmB.ht_le
  have hin_all : (plug (⟨side, p, sib⟩ :: ctx') (.node m tL tR)).inorder =
      (NodeTree.node m tA tB).inorder := by
    cases side <;>
      (rw [plug_inorder_uniform_side m _ _ _ _ hall]; dsimp only [tL, tR, Side.pick] at hplg ⊢;
        rw [hplg]; rfl)
  have hnd_all : (plug (⟨side, p, sib⟩ :: ctx') (.node m tL tR)).inorder.Nodup := hin_all ▸ hnd
  have hvc_all : (NodeTree.node m tA tB).vertCount n ≤ n := NodeTree.vertCount_le_of_nodup n hnd
  have horig : plugOrigHt (⟨side, p, sib⟩ :: ctx') c.ht = tDeep.ht := by
    rw [plugOrigHt_eq_plug_ht, hplg]
  change ProgSpec w (do
      joinLinkBlockP ![lb, N, n, tL.root, m, tR.root, p]
      Memory.write addr m
      let asc ← boundedWhile (fun _ st => 0 < st.1) joinAscStepP ![lb, N, n] (3 * n + 1) (p, p)
      pure asc.2) s _ _
  have hprog : (do
        joinLinkBlockP ![lb, N, n, tL.root, m, tR.root, p]
        Memory.write addr m
        let asc ← boundedWhile (fun _ st => 0 < st.1) joinAscStepP ![lb, N, n] (3 * n + 1) (p, p)
        pure asc.2) =
      ((do joinLinkBlockP ![lb, N, n, tL.root, m, tR.root, p]; Memory.write addr m) >>= fun _ => do
        let asc ← boundedWhile (fun _ st => 0 < st.1) joinAscStepP ![lb, N, n] (3 * n + 1) (p, p)
        pure asc.2) := by
    simp [bind_assoc]
  rw [hprog]
  refine ProgSpec.weaken (C₁ := 18 + (97 * (⟨side, p, sib⟩ :: ctx').length + 0))
    (by cases side <;> simp only [Side.pick] at hlen ⊢ <;> omega) (fun _ _ h => h) ?_
  refine ProgSpec.bind (joinP_splice_link_spec hfr hwords hnil hown hm1 hm2 hhtA hhtB hnd_all
    hmA hmB hplg hcm hci) ?_
  rintro _ s₃ ⟨hfr3, hmod23, hnil3, hown3, hm_m3, hinv3⟩
  have hasc := joinAscLoop_spec (w := w) hwords (⟨side, p, sib⟩ :: ctx') (3 * n + 1)
    (.node m tL tR) c.ht p s₃ (by cases side <;> simp only [Side.pick] at hlen <;> omega)
    (hfr3 ▸ hfr) hnil3 hown3
    (by cases side <;> simp only [tL, tR, Side.pick] at hcle hcge ⊢ <;>
        exact ⟨by assumption, by assumption, by omega⟩)
    (by cases side <;> simp only [tL, tR, Side.pick, NodeTree.ht] <;> omega)
    (by cases side <;> simp only [tL, tR, Side.pick, NodeTree.ht] at hcle hcge ⊢ <;> omega) hnd_all
    (by rw [horig]; cases side <;> simp only [tDeep, Side.pick] <;> omega)
    (by
      rw [vertCount_eq_filter_inorder, hin_all, ← vertCount_eq_filter_inorder]
      omega)
    hm_m3 hinv3
  dsimp only [ctxParent] at hasc
  refine ProgSpec.bind hasc ?_
  rintro asc s₄ ⟨_, hfr4, hmod4, t', hb', hin', hrt', hlo', hhi', hm'⟩
  simp only [List.cons_ne_nil, ↓reduceIte] at hrt'
  refine ProgSpec.pure ⟨hfr4.trans hfr3, ?_, t', hb', hin'.trans hin_all, hrt', ?_, ?_, hm'⟩
  · refine (hmod23.trans hmod4).mono fun i hi => ?_
    simp only [List.mem_append, List.mem_cons, List.mem_filter, List.not_mem_nil, or_false,
      decide_eq_true_eq] at hi
    rcases hi with (rfl | ⟨h2, hne⟩) | h4
    · rw [← hin_all]
      exact (mem_plug_inorder_iff _ _ _).mpr (Or.inr (by simp [zipperNodes]))
    · rw [← hin_all]
      refine (mem_plug_inorder_iff _ _ _).mpr (Or.inl ?_)
      rcases h2 with rfl | rfl | rfl
      · simp [NodeTree.inorder]
      · rw [NodeTree.inorder]
        exact List.mem_append_left _ (List.mem_append_left _ (root_mem_inorder_of_ne_zero hne))
      · rw [NodeTree.inorder]
        exact List.mem_append_right _ (root_mem_inorder_of_ne_zero hne)
    · exact hin_all ▸ h4
  · rw [horig] at hlo'
    cases side <;> simp only [tDeep, Side.pick] at hlo' <;> omega
  · rw [horig] at hhi'
    cases side <;> simp only [tDeep, Side.pick] at hhi' <;> omega

/-- Unified deep-side branch of `joinP`: descends `tDeep` along `side`, splices `m`, and ascends
via `joinP_splice_asc_spec`. -/
private theorem joinP_deep_branch_spec {w base n ℓ m : ℕ} (side : Side)
    {tA tB : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 3 * n) (hbA : tA.Balanced) (hbB : tB.Balanced)
    (hnd : (NodeTree.node m tA tB).inorder.Nodup)
    (hmA : tA.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmB : tB.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hbig : match side with | .right => tB.ht + 1 < tA.ht | .left => tA.ht + 1 < tB.ht) :
    let lb := levelBase base n ℓ
    let N := nodeCount n
    let hT := side.pick (tB.ht + 1) (tA.ht + 1)
    let tDeep := side.pick tA tB
    ProgSpec w (do
        let desc ← boundedWhile (fun (_, _, _, hTarget) (_, _, hc) => hTarget < hc) side.descStepP
          (lb, N, n, hT) (3 * n + 1) (tDeep.root, 0, tDeep.ht)
        joinLinkBlockP ![lb, N, n, side.pick desc.1 tA.root, m, side.pick tB.root desc.1, desc.2.1]
        Memory.write (side.pick (lb + N + desc.2.1) (lb + desc.2.1)) m
        let asc ← boundedWhile (fun _ st => 0 < st.1) joinAscStepP ![lb, N, n] (3 * n + 1)
          (desc.2.1, desc.2.1)
        pure asc.2)
      s (105 * (1 + (tA.ht - tB.ht) + (tB.ht - tA.ht)) - 2)
      fun res s₄ =>
        s₄.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (NodeTree.node m tA tB).inorder s.mem s₄.mem ∧
        ∃ t' : NodeTree,
          t'.Balanced ∧ t'.inorder = (NodeTree.node m tA tB).inorder ∧ t'.root = res ∧
          max tA.ht tB.ht ≤ t'.ht ∧ t'.ht ≤ max tA.ht tB.ht + 1 ∧
          t'.Matches n (LevelMem.ofMem n base ℓ s₄.mem) 0 := by
  let lb := levelBase base n ℓ
  let N := nodeCount n
  let hT := side.pick (tB.ht + 1) (tA.ht + 1)
  let tDeep := side.pick tA tB
  have hhtA : tA.ht ≤ 3 * n := hmA.ht_le
  have hhtB : tB.ht ≤ 3 * n := hmB.ht_le
  have hdesc := joinDescLoop_spec (w := w) (hT := hT) side hfr hnil tDeep (3 * n + 1) []
    (by cases side <;> simp only [tDeep, Side.pick] <;> omega)
    (by cases side <;> assumption) (by cases side <;> assumption)
    trivial (fun _ h => nomatch h) (Or.inl rfl)
  refine ProgSpec.weaken
    (C₁ := 2 * (tDeep.ht - hT) + (17 + (1 + (97 * (tDeep.ht - hT) + 0))))
    (by cases side <;> simp only [tDeep, hT, Side.pick] <;> omega) (fun _ _ h => h) ?_
  refine ProgSpec.bind hdesc ?_
  rintro desc s₁ ⟨rfl, c, ctx, hcb, hcle, hall, hgt_c, hr1, hr2, hlen, hplg, hcm, hci⟩
  obtain ⟨hctx_ne, hcge⟩ := hgt_c (Or.inr (by cases side <;> exact hbig))
  cases ctx with
  | nil => exact absurd rfl hctx_ne
  | cons f ctx' =>
    cases f with
    | mk fs p sib =>
      have hfs : fs = side := hall _ (List.mem_cons_self ..)
      subst fs
      simp only [List.length_nil, Nat.zero_add] at hlen
      dsimp only [ctxParent] at hr2 hcm
      rw [hr1, hr2]
      have hrootL : side.pick c.root tA.root = (side.pick c tA).root := by cases side <;> rfl
      have hrootR : side.pick tB.root c.root = (side.pick tB c).root := by cases side <;> rfl
      rw [hrootL, hrootR]
      exact joinP_splice_asc_spec (w := w) (side := side) (sib := sib) (c := c) (p := p)
        hfr hwords hnil hown hm1 hm2 hbA hbB hnd hmA hmB hcb hcle hcge
        (by cases side <;> exact hbig) hall (by cases side <;> exact hlen) hplg hcm hci

/-- Canonical `Memory.Triple` specification of `joinP`: joins balanced trees `tA` and `tB` around
`m` in `≤ 105 * (1 + (tA.ht - tB.ht) + (tB.ht - tA.ht))` memory operations. -/
theorem joinP_spec {w base n ℓ m : ℕ} {tA tB : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 3 * n)
    (hbA : tA.Balanced) (hbB : tB.Balanced)
    (hnd : (NodeTree.node m tA tB).inorder.Nodup)
    (hmA : tA.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmB : tB.Matches n (LevelMem.ofMem n base ℓ s.mem) 0) :
    Memory.Triple w s (joinP ![levelBase base n ℓ, nodeCount n, n, tA.root, m, tB.root])
      (105 * (1 + (tA.ht - tB.ht) + (tB.ht - tA.ht))) fun res s' =>
        s'.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (NodeTree.node m tA tB).inorder s.mem s'.mem ∧
        ∃ t' : NodeTree,
          t'.Balanced ∧ t'.inorder = (NodeTree.node m tA tB).inorder ∧ t'.root = res ∧
          max tA.ht tB.ht ≤ t'.ht ∧ t'.ht ≤ max tA.ht tB.ht + 1 ∧
          t'.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  refine ProgSpec.to_triple ?_
  have hlt := field_addr_lt_frontier hfr
  let lb := levelBase base n ℓ
  let N := nodeCount n
  let d6 : Fin 6 → ℕ := ![lb, N, n, tA.root, m, tB.root]
  change ProgSpec w (joinP d6) s _ _
  dsimp only [joinP, d6]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 1 + (1 + (105 * (1 + (tA.ht - tB.ht) + (tB.ht - tA.ht)) - 2)))
    (by omega) (fun _ _ h => h) ?_
  refine ProgSpec.read_bind (hlt 3 (by decide) tA.root hmA.root_lt_nodeCount) ?_
  rw [mem_height_of_matches hnil hmA]
  refine ProgSpec.read_bind (hlt 3 (by decide) tB.root hmB.root_lt_nodeCount) ?_
  rw [mem_height_of_matches hnil hmB]
  by_cases hAbig : tB.ht + 1 < tA.ht
  · simp only [hAbig, ↓reduceIte]
    exact joinP_deep_branch_spec .right hfr hwords hnil hown hm1 hm2 hbA hbB hnd hmA hmB hAbig
  · simp only [hAbig, ↓reduceIte]
    by_cases hBbig : tA.ht + 1 < tB.ht
    · simp only [hBbig, ↓reduceIte]
      exact joinP_deep_branch_spec .left hfr hwords hnil hown hm1 hm2 hbA hbB hnd hmA hmB hBbig
    · simp only [hBbig, ↓reduceIte]
      obtain ⟨_, _, hndA, hndB, _⟩ := NodeTree.nodup_node_iff.mp hnd
      have hhtA : tA.ht ≤ 3 * n := hmA.ht_le
      have hhtB : tB.ht ≤ 3 * n := hmB.ht_le
      have hvc : tA.vertCount n + tB.vertCount n + 1 ≤ 4 * n + 32 := by
        have h1 := NodeTree.vertCount_le_of_nodup n hndA
        have h2 := NodeTree.vertCount_le_of_nodup n hndB
        omega
      have hlink := joinLinkBlock_spec (w := w) (m := m) (par := 0) (parL := 0) (parR := 0)
        hfr hwords hnil hown hm1 hm2 (Nat.zero_le _) hnd hmA hmB (by omega) (by omega) hvc
      refine ProgSpec.weaken (C₁ := 17 + 0) (by omega) (fun _ _ h => h) ?_
      refine ProgSpec.bind hlink ?_
      rintro _ s₁ ⟨hfr1, hmod1, hm1'⟩
      refine ProgSpec.pure ⟨hfr1, hmod1.mono fun i hi => ?_, .node m tA tB,
        ⟨hbA, hbB, by omega⟩, rfl, rfl, by simp [NodeTree.ht], by simp [NodeTree.ht], hm1'⟩
      simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq] at hi
      rcases hi.1 with rfl | rfl | rfl
      · simp [NodeTree.inorder]
      · simp [NodeTree.inorder, root_mem_inorder_of_ne_zero hi.2]
      · simp [NodeTree.inorder, root_mem_inorder_of_ne_zero hi.2]

/-- Extract `JoinAscInv` from a balanced matching tree along any zipper decomposition. -/
private theorem balanced_matches_to_joinAscInv {n : ℕ} {M : LevelMem n} :
    ∀ (ctx : List ZipperFrame) (sub : NodeTree),
      (plug ctx sub).Balanced → (plug ctx sub).Matches n M 0 →
      sub.Balanced ∧ sub.Matches n M (ctxParent ctx) ∧ JoinAscInv n M ctx sub.root sub.ht
  | [], sub, hb, hm => ⟨hb, hm, trivial⟩
  | ⟨.left, id, sib⟩ :: ctx, sub, hb, hm => by
    obtain ⟨hb', hm', hinv'⟩ := balanced_matches_to_joinAscInv ctx (.node id sub sib) hb hm
    obtain ⟨hbl, hbr, hbd⟩ := hb'
    obtain ⟨h1, h2, hL, hR, hP, _, _, _, hml, hmr⟩ := hm'
    exact ⟨hbl, hml, h1, h2, hbr, by omega, by omega, hL, hR, hP, hmr,
      by simpa only [NodeTree.root, NodeTree.ht] using hinv'⟩
  | ⟨.right, id, sib⟩ :: ctx, sub, hb, hm => by
    obtain ⟨hb', hm', hinv'⟩ := balanced_matches_to_joinAscInv ctx (.node id sib sub) hb hm
    obtain ⟨hbl, hbr, hbd⟩ := hb'
    obtain ⟨h1, h2, hL, hR, hP, _, _, _, hml, hmr⟩ := hm'
    exact ⟨hbr, hmr, h1, h2, hbl, by omega, by omega, hL, hR, hP, hml,
      by simpa only [NodeTree.root, NodeTree.ht, Nat.max_comm] using hinv'⟩

/-- Clears node `p`'s link fields and disconnects `sib.root`'s parent pointer before joining in
`splitAtStepP`. -/
private theorem splitAtStep_clear_spec {w base n ℓ p : ℕ} {sib tL tR orig : NodeTree}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 3 * n)
    (hnd_sib : sib.inorder.Nodup) (hp_nsib : p ∉ sib.inorder) (hp_norig : p ∉ orig.inorder)
    (hdisj_so : ∀ i ∈ sib.inorder, i ∉ orig.inorder)
    (hsubL : ∀ i ∈ tL.inorder, i ∈ orig.inorder) (hsubR : ∀ i ∈ tR.inorder, i ∈ orig.inorder)
    (hmsib : sib.Matches n (LevelMem.ofMem n base ℓ s.mem) p)
    (hmL : tL.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmR : tR.Matches n (LevelMem.ofMem n base ℓ s.mem) 0) :
    let lb := levelBase base n ℓ
    let N := nodeCount n
    let s₁ : Memory.State := ⟨Function.update (Function.update (Function.update s.mem
      (lb + p) 0) (lb + N + p) 0) (lb + 2 * N + p) 0, s.frontier⟩
    ProgSpec w (if 0 < sib.root then Memory.write (lb + 2 * N + sib.root) 0 else pure ()) s₁ 1
      fun _ s₂ =>
        s₂.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (p :: [sib.root].filter (· ≠ 0)) s.mem s₂.mem ∧
        (LevelMem.ofMem n base ℓ s₂.mem).NilZero ∧
        (∀ i, (LevelMem.ofMem n base ℓ s₂.mem).ownMask i ≤ 3) ∧
        sib.Matches n (LevelMem.ofMem n base ℓ s₂.mem) 0 ∧
        tL.Matches n (LevelMem.ofMem n base ℓ s₂.mem) 0 ∧
        tR.Matches n (LevelMem.ofMem n base ℓ s₂.mem) 0 := by
  have hpN : p < nodeCount n := Nat.lt_succ_of_le hp2
  have hsibN := hmsib.root_lt_nodeCount
  have hfit0 : Fits w 0 := hwords.of_le (Nat.zero_le _)
  set lb := levelBase base n ℓ
  set N := nodeCount n
  set s₁ : Memory.State := ⟨Function.update (Function.update (Function.update s.mem
    (lb + p) 0) (lb + N + p) 0) (lb + 2 * N + p) 0, s.frontier⟩
  have hmod1 : OnlyModNodes base n ℓ [p] s.mem s₁.mem := onlyModNodes_write3
  have hSp : ∀ i ∈ [p], i < nodeCount n := fun _ hi => (List.mem_singleton.mp hi) ▸ hpN
  obtain ⟨hnil1, hown1⟩ := hmod1.preserves_nilZero_ownMask hSp (by simp; omega) hnil hown
  have hmL1 := hmod1.preserves_tree_single hpN (fun h => hp_norig (hsubL _ h)) hmL
  have hmR1 := hmod1.preserves_tree_single hpN (fun h => hp_norig (hsubR _ h)) hmR
  have hmsib1 := hmod1.preserves_tree_single hpN hp_nsib hmsib
  refine (setRootParent_spec (s := s₁) (S := [sib.root].filter (· ≠ 0)) hfr hfit0 hnd_sib
    hmsib1 (fun h => by simp [h])).weaken le_rfl ?_
  rintro _ s₂ ⟨hfr2, hmodu, hM2, hmsib2⟩
  have hS_sub : ∀ i ∈ [sib.root].filter (· ≠ 0), i < nodeCount n :=
    all_of_filter_ne_zero fun _ hi => (List.mem_singleton.mp hi) ▸ hsibN
  obtain ⟨hnil2, hown2⟩ := hmodu.preserves_nilZero_ownMask hS_sub (by simp) hnil1 hown1
  exact ⟨hfr2, (hmod1.trans hmodu).mono (by simp), hnil2, hown2, hmsib2,
    setRootParent_preserves_disj hM2 (fun i h1 h2 => hdisj_so i h1 (hsubL i h2)) hmL1,
    setRootParent_preserves_disj hM2 (fun i h1 h2 => hdisj_so i h1 (hsubR i h2)) hmR1⟩

/-- Combinatorial disjointness and non-collision facts for one `splitAtStepP` join. -/
private theorem splitAtStep_nodup_ne {n p xMid : ℕ} {side : Side} {sib tL tR orig : NodeTree}
    {M : LevelMem n} (hxMid1 : 1 ≤ xMid) (horig_ne : orig ≠ .nil)
    (hnd_p : (mkPair side p orig sib).inorder.Nodup)
    (hin : tL.inorder ++ [xMid] ++ tR.inorder = orig.inorder)
    (hmL : tL.Matches n M 0) (hmR : tR.Matches n M 0) :
    (NodeTree.node p (side.pick sib tR) (side.pick tL sib)).inorder.Nodup ∧
      (side = .left → orig.root ≠ sib.root) := by
  obtain ⟨hp_norig, hp_nsib, hnd_orig, hnd_sib, hdisj_os⟩ :=
    (mkPair_nodup_iff side p orig sib).mp hnd_p
  have hdisj_so : ∀ i ∈ sib.inorder, i ∉ orig.inorder := fun i hs ho => hdisj_os i ho hs
  have hsubL : ∀ i ∈ tL.inorder, i ∈ orig.inorder := fun _ h => by rw [← hin]; simp [h]
  have hsubR : ∀ i ∈ tR.inorder, i ∈ orig.inorder := fun _ h => by rw [← hin]; simp [h]
  refine ⟨?_, fun hside h => ?_⟩
  · rw [NodeTree.nodup_node_iff]
    rw [← hin] at hnd_orig
    cases side with
    | right =>
      exact ⟨hp_nsib, fun h => hp_norig (hsubL _ h), hnd_sib,
        (List.nodup_append.mp (List.nodup_append.mp hnd_orig).1).1,
        fun i hs hL => hdisj_so i hs (hsubL i hL)⟩
    | left =>
      exact ⟨fun h => hp_norig (hsubR _ h), hp_nsib, (List.nodup_append.mp hnd_orig).2.1, hnd_sib,
        fun i hR hs => hdisj_so i hs (hsubR i hR)⟩
  · subst hside
    cases orig with
    | nil => exact absurd rfl horig_ne
    | node oid ol or_ =>
      have hoid_in : oid ∈ (NodeTree.node oid ol or_).inorder := by simp [NodeTree.inorder]
      cases sib with
      | nil =>
        rw [← hin] at hoid_in
        have h1 : 1 ≤ oid := by
          simp only [List.mem_append, List.mem_singleton] at hoid_in
          rcases hoid_in with (hL | rfl) | hR
          · exact (hmL.mem_bounds hL).1
          · exact hxMid1
          · exact (hmR.mem_bounds hR).1
        simp only [NodeTree.root] at h
        omega
      | node sid _ _ =>
        simp only [NodeTree.root] at h
        exact hdisj_so oid (by simp [NodeTree.inorder, h]) hoid_in

/-- Single ascent step of `splitAtStepP` on frame `⟨side, p, sib⟩`, unified across left and right
zipper sides (`memoryCost ≤ 7 + 105 * (1 + |aT.ht - bT.ht|)`). -/
private theorem splitAtStepP_spec {w base n ℓ p xMid : ℕ} {side : Side}
    {sib tL tR orig : NodeTree} {ctx' : List ZipperFrame} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hxMid1 : 1 ≤ xMid) (horig_ne : orig ≠ .nil)
    (hbL : tL.Balanced) (hbR : tR.Balanced)
    (hnd : (plug (⟨side, p, sib⟩ :: ctx') orig).inorder.Nodup)
    (hin : tL.inorder ++ [xMid] ++ tR.inorder = orig.inorder)
    (hmL : tL.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmR : tR.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hinv : JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) (⟨side, p, sib⟩ :: ctx') orig.root
      orig.ht) :
    let aT := side.pick sib tR
    let bT := side.pick tL sib
    ProgSpec w (splitAtStepP (![levelBase base n ℓ, nodeCount n, n],
        (tL.root, tR.root, orig.root, p))) s
      (7 + 105 * (1 + (aT.ht - bT.ht) + (bT.ht - aT.ht))) fun q s₃ =>
        s₃.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (NodeTree.node p aT bT).inorder s.mem s₃.mem ∧
        ∃ J' : NodeTree,
          J'.Balanced ∧ J'.inorder = (NodeTree.node p aT bT).inorder ∧
          q = ((if side = .right then J'.root else tL.root),
               (if side = .right then tR.root else J'.root), p, ctxParent ctx') ∧
          max aT.ht bT.ht ≤ J'.ht ∧ J'.ht ≤ max aT.ht bT.ht + 1 ∧
          J'.Matches n (LevelMem.ofMem n base ℓ s₃.mem) 0 := by
  let aT := side.pick sib tR
  let bT := side.pick tL sib
  obtain ⟨hp1, hp2, hsb_sib, _, _, hOrigC, hSibC, hpP, hmsib, _⟩ := joinAscInv_head hinv
  have hpN : p < nodeCount n := Nat.lt_succ_of_le hp2
  have hlt := field_addr_lt_frontier hfr
  have hfit0 : Fits w 0 := hwords.of_le (Nat.zero_le _)
  have hnd_p : (mkPair side p orig sib).inorder.Nodup := nodup_of_plug (by cases side <;> exact hnd)
  obtain ⟨hp_norig, hp_nsib, _, hnd_sib, hdisj_os⟩ := (mkPair_nodup_iff side p orig sib).mp hnd_p
  obtain ⟨hnd_J, hne_left⟩ := splitAtStep_nodup_ne hxMid1 horig_ne hnd_p hin hmL hmR
  let lb := levelBase base n ℓ
  let N := nodeCount n
  let d3 : Fin 3 → ℕ := ![lb, N, n]
  change ProgSpec w (splitAtStepP (d3, (tL.root, tR.root, orig.root, p))) s _ _
  dsimp only [splitAtStepP, d3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + (1 + (1 +
    (1 + (105 * (1 + (aT.ht - bT.ht) + (bT.ht - aT.ht)) + 0))))))))
    (by dsimp only [aT, bT]; omega) (fun _ _ h => h) ?_
  refine ProgSpec.read_bind (hlt 2 (by decide) p hpN) ?_
  rw [mem_parent_of_ofMem hpN hpP]
  refine ProgSpec.read_bind
    (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) p hpN) ?_
  refine ProgSpec.read_bind
    (by simpa only [Nat.one_mul] using hlt 1 (by decide) p hpN) ?_
  refine ProgSpec.write_bind
    (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) p hpN) hfit0 ?_
  refine ProgSpec.write_bind (by simpa only [Nat.one_mul] using hlt 1 (by decide) p hpN) hfit0 ?_
  refine ProgSpec.write_bind (hlt 2 (by decide) p hpN) hfit0 ?_
  dsimp only
  have hbranch :
      ((if orig.root = s.mem (lb + N + p) then do
        let _ ← (if 0 < s.mem (lb + p) then Memory.write (lb + 2 * N + s.mem (lb + p)) 0
          else pure ())
        let l' ← joinP ![lb, N, n, s.mem (lb + p), p, tL.root]
        pure (l', tR.root, p, ctxParent ctx')
      else do
        let _ ← (if 0 < s.mem (lb + N + p) then Memory.write (lb + 2 * N + s.mem (lb + N + p)) 0
          else pure ())
        let r' ← joinP ![lb, N, n, tR.root, p, s.mem (lb + N + p)]
        pure (tL.root, r', p, ctxParent ctx')) : Memory.Prog (ℕ × ℕ × ℕ × ℕ)) =
      (do
        let _ ← (if 0 < sib.root then Memory.write (lb + 2 * N + sib.root) 0 else pure ())
        let j' ← joinP ![lb, N, n, aT.root, p, bT.root]
        pure ((if side = .right then j' else tL.root),
          (if side = .right then tR.root else j'), p, ctxParent ctx')) := by
    cases side with
    | right =>
      rw [mem_left_of_ofMem hpN hSibC, mem_right_of_ofMem hpN hOrigC]
      simp [aT, bT, Side.pick]
    | left =>
      rw [mem_right_of_ofMem hpN hSibC]
      simp [hne_left rfl, aT, bT, Side.pick]
  rw [hbranch]
  refine ProgSpec.bind (splitAtStep_clear_spec hfr hwords hnil hown hp1 hp2 hnd_sib hp_nsib
    hp_norig (fun i hs ho => hdisj_os i ho hs) (fun _ h => by rw [← hin]; simp [h])
    (fun _ h => by rw [← hin]; simp [h]) hmsib hmL hmR) ?_
  rintro _ s₂ ⟨hfr2, hmod2, hnil2, hown2, hmsib2, hmL2, hmR2⟩
  have hj := ProgSpec.of_triple (joinP_spec (w := w) (hfr2 ▸ hfr) hwords hnil2 hown2 hp1 hp2
    (by cases side <;> assumption) (by cases side <;> assumption) hnd_J
    (by cases side <;> assumption) (by cases side <;> assumption))
  refine ProgSpec.bind hj ?_
  rintro j' s₃ ⟨hfr3, hmod3, J', hbJ', hinJ', hrtJ', hloJ', hhiJ', hmJ'⟩
  refine ProgSpec.pure ⟨hfr3.trans hfr2, ?_, J', hbJ', hinJ', by rw [hrtJ'], hloJ', hhiJ', hmJ'⟩
  refine (hmod2.trans hmod3).mono fun i hi => ?_
  simp only [List.mem_append, List.mem_cons, List.mem_filter, List.not_mem_nil, or_false,
    decide_eq_true_eq] at hi
  rcases hi with (rfl | ⟨rfl, hne⟩) | h3
  · simp [NodeTree.inorder]
  · rw [NodeTree.inorder]
    cases side with
    | right =>
      exact List.mem_append_left _ (List.mem_append_left _ (root_mem_inorder_of_ne_zero hne))
    | left =>
      exact List.mem_append_right _ (root_mem_inorder_of_ne_zero hne)
  · exact h3

/-- Frame preservation across one `splitAtStepP` join: lifts `NilZero`, `ownMask`, the untouched
split half, and the remaining zipper invariant `JoinAscInv`. -/
private theorem splitAtLoop_step_frame {base n ℓ p xMid : ℕ} {side : Side}
    {sib tL tR orig J' : NodeTree} {ctx' : List ZipperFrame} {m₁ m₂ : ℕ → ℕ}
    (hnil : (LevelMem.ofMem n base ℓ m₁).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ m₁).ownMask i ≤ 3)
    (hnd : (plug ctx' (mkPair side p orig sib)).inorder.Nodup)
    (hin : tL.inorder ++ [xMid] ++ tR.inorder = orig.inorder)
    (hmL : tL.Matches n (LevelMem.ofMem n base ℓ m₁) 0)
    (hmR : tR.Matches n (LevelMem.ofMem n base ℓ m₁) 0)
    (hinv' : JoinAscInv n (LevelMem.ofMem n base ℓ m₁) ctx' p (mkPair side p orig sib).ht)
    (hmod3 : OnlyModNodes base n ℓ
      (NodeTree.node p (side.pick sib tR) (side.pick tL sib)).inorder m₁ m₂)
    (hinJ' : J'.inorder = (NodeTree.node p (side.pick sib tR) (side.pick tL sib)).inorder)
    (hmJ' : J'.Matches n (LevelMem.ofMem n base ℓ m₂) 0) :
    let aT := side.pick sib tR
    let bT := side.pick tL sib
    (∀ i ∈ (NodeTree.node p aT bT).inorder, i ∈ (mkPair side p orig sib).inorder) ∧
    (LevelMem.ofMem n base ℓ m₂).NilZero ∧
    (∀ i, (LevelMem.ofMem n base ℓ m₂).ownMask i ≤ 3) ∧
    (if side = .right then tR else tL).Matches n (LevelMem.ofMem n base ℓ m₂) 0 ∧
    JoinAscInv n (LevelMem.ofMem n base ℓ m₂) ctx' p (mkPair side p orig sib).ht := by
  set aT := side.pick sib tR
  set bT := side.pick tL sib
  obtain ⟨hp_norig, _, hnd_orig, _, hdisj_os⟩ :=
    (mkPair_nodup_iff side p orig sib).mp (nodup_of_plug hnd)
  have hS3_sub : ∀ i ∈ (NodeTree.node p aT bT).inorder, i < nodeCount n := fun i hi =>
    Nat.lt_succ_of_le (hmJ'.mem_bounds (hinJ'.symm ▸ hi)).2
  have h0_nS3 : 0 ∉ (NodeTree.node p aT bT).inorder := fun h => by
    have := (hmJ'.mem_bounds (hinJ'.symm ▸ h)).1
    omega
  obtain ⟨hnil3, hown3⟩ := hmod3.preserves_nilZero_ownMask hS3_sub h0_nS3 hnil hown
  have hjoin_in_p : ∀ i ∈ (NodeTree.node p aT bT).inorder, i ∈ (mkPair side p orig sib).inorder :=
    fun i hi => by
      rw [mkPair_mem_inorder_iff]
      simp only [NodeTree.inorder, List.mem_append, List.mem_singleton] at hi
      cases side <;> simp only [aT, bT, Side.pick] at hi <;>
        rcases hi with (h1 | rfl) | h2
      · exact Or.inl (by rw [← hin]; simp [h1])
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (by rw [← hin]; simp [h2])
  have hdisj_other : ∀ i ∈ (if side = .right then tR else tL).inorder,
      i ∉ (NodeTree.node p aT bT).inorder := fun i hi h3 => by
    rw [← hin] at hnd_orig
    simp only [NodeTree.inorder, List.mem_append, List.mem_singleton] at h3
    cases side with
    | right =>
      simp only [↓reduceIte] at hi
      simp only [aT, bT, Side.pick] at h3
      rcases h3 with (h1 | rfl) | h2
      · exact hdisj_os i (by rw [← hin]; simp [hi]) h1
      · exact hp_norig (by rw [← hin]; simp [hi])
      · exact (List.nodup_append.mp hnd_orig).2.2 i (by simp [h2]) i hi rfl
    | left =>
      simp only [reduceCtorEq, ↓reduceIte] at hi
      simp only [aT, bT, Side.pick] at h3
      rcases h3 with (h1 | rfl) | h2
      · exact (List.nodup_append.mp hnd_orig).2.2 i (by simp [hi]) i h1 rfl
      · exact hp_norig (by rw [← hin]; simp [hi])
      · exact hdisj_os i (by rw [← hin]; simp [hi]) h2
  exact ⟨hjoin_in_p, hnil3, hown3,
    hmod3.preserves_tree hS3_sub hdisj_other
      (by cases side <;> simp only [reduceCtorEq, ↓reduceIte] <;> assumption),
    joinAscInv_pres hS3_sub hmod3
      (fun i hi h3 => disjoint_sub_zipperNodes hnd i (hjoin_in_p i h3) hi) hinv'⟩

/-- Bottom-up split loop of `splitAtP`: ascends `ctx` joining siblings into `(tL, tR)` with
telescoping cost `≤ 220 * ctx.length + 105 * (H - tL.ht) + 105 * (H - tR.ht)` where
`H = (plug ctx orig).ht`. -/
private theorem splitAtLoop_spec {w base n ℓ : ℕ} (hwords : Fits w (4 * n + 32)) :
    ∀ (ctx : List ZipperFrame) (fuel : ℕ) (tL tR orig : NodeTree) (xMid : ℕ) (s : Memory.State),
      ctx.length ≤ fuel →
      levelBase base n ℓ + levelStride n ≤ s.frontier →
      (LevelMem.ofMem n base ℓ s.mem).NilZero →
      (∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3) →
      1 ≤ xMid → orig ≠ .nil →
      tL.Balanced → tR.Balanced →
      tL.ht ≤ orig.ht → tR.ht ≤ orig.ht →
      (plug ctx orig).inorder.Nodup →
      tL.inorder ++ [xMid] ++ tR.inorder = orig.inorder →
      tL.Matches n (LevelMem.ofMem n base ℓ s.mem) 0 →
      tR.Matches n (LevelMem.ofMem n base ℓ s.mem) 0 →
      JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx orig.root orig.ht →
      let H := (plug ctx orig).ht
      ProgSpec w (boundedWhile (fun _ st => 0 < st.2.2.2) splitAtStepP
        ![levelBase base n ℓ, nodeCount n, n] fuel (tL.root, tR.root, orig.root, ctxParent ctx)) s
        (220 * ctx.length + 105 * (H - tL.ht) + 105 * (H - tR.ht)) fun res s' =>
          s'.frontier = s.frontier ∧
          OnlyModNodes base n ℓ (plug ctx orig).inorder s.mem s'.mem ∧
          ∃ Lf Rf : NodeTree,
            Lf.Balanced ∧ Rf.Balanced ∧ Lf.root = res.1 ∧ Rf.root = res.2.1 ∧
            Lf.ht ≤ H ∧ Rf.ht ≤ H ∧
            Lf.inorder ++ [xMid] ++ Rf.inorder = (plug ctx orig).inorder ∧
            Lf.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 ∧
            Rf.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  intro ctx
  induction ctx with
  | nil =>
    intro fuel tL tR orig xMid s _ _ _ _ _ _ hbL hbR hLle hRle _ hin hmL hmR _
    dsimp only [ctxParent]
    rw [boundedWhile_of_not (fun _ (st : ℕ × ℕ × ℕ × ℕ) => 0 < st.2.2.2) _ _ _ _ (by simp)]
    exact ProgSpec.weaken (C₁ := 0) (Nat.zero_le _) (fun _ _ h => h)
      (ProgSpec.pure ⟨rfl, OnlyModNodes.refl s.mem, tL, tR, hbL, hbR, rfl, rfl,
        hLle, hRle, hin, hmL, hmR⟩)
  | cons f ctx' ih =>
    intro fuel tL tR orig xMid s hle hfr hnil hown hxMid1 horig_ne hbL hbR hLle hRle hnd hin
      hmL hmR hinv
    cases fuel with
    | zero => simp at hle
    | succ fuel' =>
      cases f with
      | mk side p sib =>
        set pTree := mkPair side p orig sib
        obtain ⟨hp1, _, _, hpd1, hpd2, _, _, _, _, hinv0⟩ := joinAscInv_head hinv
        have hplug_eq : plug (⟨side, p, sib⟩ :: ctx') orig = plug ctx' pTree := by
          cases side <;> rfl
        have hinv' : JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx' p pTree.ht := by
          cases side with
          | left => exact hinv0
          | right => simpa only [pTree, mkPair, NodeTree.ht, Nat.max_comm] using hinv0
        have hH_ge : pTree.ht ≤ (plug ctx' pTree).ht := by
          have := length_add_ht_le_plug_ht ctx' pTree
          omega
        dsimp only [ctxParent]
        rw [boundedWhile_unfold_pos
          (guard := fun _ (st : ℕ × ℕ × ℕ × ℕ) => 0 < st.2.2.2) (show 0 < p by omega)]
        refine ProgSpec.bind_dep (splitAtStepP_spec hfr hwords hnil hown hxMid1 horig_ne
          hbL hbR hnd hin hmL hmR hinv) ?_
        rintro q s₃ ⟨hfr3, hmod3, J', hbJ', hinJ', hq, hloJ', hhiJ', hmJ'⟩
        rw [hq]
        obtain ⟨hjoin_in_p, hnil3, hown3, hmOther3, hinv3⟩ := splitAtLoop_step_frame hnil hown
          (hplug_eq ▸ hnd) hin hmL hmR hinv' hmod3 hinJ' hmJ'
        let L' : NodeTree := if side = .right then J' else tL
        let R' : NodeTree := if side = .right then tR else J'
        have hih := ih fuel' L' R' pTree xMid s₃ (by simp at hle; omega) (hfr3 ▸ hfr) hnil3 hown3
          hxMid1 (by cases side <;> simp [pTree, mkPair])
          (by cases side <;> simp only [L', reduceCtorEq, ↓reduceIte] <;> assumption)
          (by cases side <;> simp only [R', reduceCtorEq, ↓reduceIte] <;> assumption)
          (by cases side <;>
                (simp only [L', Side.pick, pTree, mkPair_ht, reduceCtorEq, ↓reduceIte] at hhiJ' ⊢
                 omega))
          (by cases side <;>
                (simp only [R', Side.pick, pTree, mkPair_ht, reduceCtorEq, ↓reduceIte] at hhiJ' ⊢
                 omega))
          (hplug_eq ▸ hnd)
          (by cases side <;> simp [L', R', Side.pick, pTree, mkPair, hinJ',
                NodeTree.inorder, List.append_assoc, ← hin])
          (by cases side <;> simp only [L', reduceCtorEq, ↓reduceIte] at hmOther3 ⊢ <;> assumption)
          (by cases side <;> simp only [R', reduceCtorEq, ↓reduceIte] at hmOther3 ⊢ <;> assumption)
          (by simpa only [pTree, mkPair_root] using hinv3)
        refine ⟨220 * ctx'.length + 105 * ((plug ctx' pTree).ht - L'.ht) +
            105 * ((plug ctx' pTree).ht - R'.ht), ?_, ?_⟩
        · rw [hplug_eq]
          simp only [List.length_cons]
          cases side <;>
            (simp only [L', R', Side.pick, pTree, mkPair_ht, reduceCtorEq,
              ↓reduceIte] at hloJ' hhiJ' hH_ge ⊢
             omega)
        · have hL'_rt : (if side = .right then J'.root else tL.root) = L'.root := by
            cases side <;> rfl
          have hR'_rt : (if side = .right then tR.root else J'.root) = R'.root := by
            cases side <;> rfl
          have hpTree_rt : pTree.root = p := mkPair_root ..
          rw [hL'_rt, hR'_rt, ← hpTree_rt]
          refine (show ProgSpec w (boundedWhile (fun _ st => 0 < st.2.2.2) splitAtStepP
              ![levelBase base n ℓ, nodeCount n, n] fuel'
              (L'.root, R'.root, pTree.root, ctxParent ctx')) s₃ _ _ from hih).weaken le_rfl ?_
          rintro res s₄ ⟨hfr4, hmod4, Lf, Rf, hbLf, hbRf, hrtLf, hrtRf, hleLf, hleRf, hin4,
            hmLf, hmRf⟩
          rw [hpTree_rt, hplug_eq]
          refine ⟨hfr4.trans hfr3, ?_, Lf, Rf, hbLf, hbRf, hrtLf, hrtRf, hleLf, hleRf, hin4,
            hmLf, hmRf⟩
          exact (hmod3.trans hmod4).mono fun i hi => by
            rcases List.mem_append.mp hi with h3 | h4
            · exact (mem_plug_inorder_iff ctx' pTree i).mpr (Or.inl (hjoin_in_p i h3))
            · exact h4

/-- Canonical `Memory.Triple` specification of `splitAtP`: isolates `x` and splits `t` into
balanced `(L, R)` with `L.inorder ++ [x] ++ R.inorder = t.inorder` in `≤ 440 * t.ht + 10`
memory operations. -/
theorem splitAtP_spec {w base n ℓ x : ℕ} {t : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hbt : t.Balanced) (hnd : t.inorder.Nodup) (hx : x ∈ t.inorder)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ s.mem) 0) :
    Memory.Triple w s (splitAtP ![levelBase base n ℓ, nodeCount n, n, x]) (440 * t.ht + 10)
      fun res s' =>
        s'.frontier = s.frontier ∧
        OnlyModNodes base n ℓ t.inorder s.mem s'.mem ∧
        ∃ Lf Rf : NodeTree,
          Lf.Balanced ∧ Rf.Balanced ∧ Lf.root = res.1 ∧ Rf.root = res.2 ∧
          Lf.ht ≤ t.ht ∧ Rf.ht ≤ t.ht ∧
          Lf.inorder ++ [x] ++ Rf.inorder = t.inorder ∧
          Lf.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 ∧
          Rf.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  refine ProgSpec.to_triple ?_
  have hht : t.ht ≤ 3 * n := hm.ht_le
  obtain ⟨ctx, l, r, hplug⟩ := exists_zipper_of_mem_inorder hx
  subst hplug
  obtain ⟨hb_x, hm_x, hinv_x⟩ := balanced_matches_to_joinAscInv ctx (.node x l r) hbt hm
  obtain ⟨hbl, hbr, _⟩ := hb_x
  obtain ⟨hx1, hx2, hLx, hRx, hPx, _, _, _, hml, hmr⟩ := hm_x
  have hxN : x < nodeCount n := Nat.lt_succ_of_le hx2
  have hlN := hml.root_lt_nodeCount
  have hrN := hmr.root_lt_nodeCount
  have hlt := field_addr_lt_frontier hfr
  have hfit0 : Fits w 0 := hwords.of_le (Nat.zero_le _)
  obtain ⟨hx_nl, hx_nr, hnd_l, hnd_r, hl_r⟩ := NodeTree.nodup_node_iff.mp (nodup_of_plug hnd)
  have hlen := length_add_ht_le_plug_ht ctx (.node x l r)
  let lb := levelBase base n ℓ
  let N := nodeCount n
  let d4 : Fin 4 → ℕ := ![lb, N, n, x]
  change ProgSpec w (splitAtP d4) s _ _
  dsimp only [splitAtP, d4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
    ((220 * ctx.length + 105 * ((plug ctx (.node x l r)).ht - l.ht) +
      105 * ((plug ctx (.node x l r)).ht - r.ht)) + 0))))))))) (by omega) (fun _ _ h => h) ?_
  refine ProgSpec.read_children_bind hfr hxN hLx hRx ?_
  refine ProgSpec.read_bind (hlt 2 (by decide) x hxN) ?_
  rw [mem_parent_of_ofMem hxN hPx]
  set S0 := [l.root, r.root, x].filter (· ≠ 0)
  have hS0_sub : ∀ i ∈ S0, i < nodeCount n :=
    all_of_filter_ne_zero fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> assumption
  refine ProgSpec.bind (setRootParent_spec (S := S0) hfr hfit0 hnd_l hml
    (fun h => by simp [S0, h])) ?_
  rintro _ s₁ ⟨hfr1, hmod1, hM1, hmL1⟩
  have hmR1 := setRootParent_preserves_disj hM1 hl_r hmr
  refine ProgSpec.bind (setRootParent_spec (S := S0) (hfr1 ▸ hfr) hfit0 hnd_r hmR1
    (fun h => by simp [S0, h])) ?_
  rintro _ s₂ ⟨hfr2, hmodR, hM2, hmR2⟩
  have hfr2 : s₂.frontier = s.frontier := hfr2.trans hfr1
  have hmod2 : OnlyModNodes base n ℓ S0 s.mem s₂.mem := (hmod1.trans hmodR).mono (by simp)
  have hmL2 := setRootParent_preserves_disj hM2 (fun i h1 h2 => hl_r i h2 h1) hmL1
  refine ProgSpec.write_bind
    (hfr2.symm ▸ by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) x hxN) hfit0 ?_
  refine ProgSpec.write_bind
    (hfr2.symm ▸ by simpa only [Nat.one_mul] using hlt 1 (by decide) x hxN) hfit0 ?_
  refine ProgSpec.write_bind (hfr2.symm ▸ hlt 2 (by decide) x hxN) hfit0 ?_
  dsimp only
  set s₃ : Memory.State := ⟨Function.update (Function.update (Function.update s₂.mem (lb + x) 0)
    (lb + N + x) 0) (lb + 2 * N + x) 0, s₂.frontier⟩
  have hmod23 : OnlyModNodes base n ℓ [x] s₂.mem s₃.mem := onlyModNodes_write3
  have hmod03 : OnlyModNodes base n ℓ S0 s.mem s₃.mem :=
    (hmod2.trans hmod23).mono fun i hi => by
      rcases List.mem_append.mp hi with h | h
      · exact h
      · simp [S0, List.mem_singleton.mp h]
        omega
  obtain ⟨hnil3, hown3⟩ := hmod03.preserves_nilZero_ownMask hS0_sub (by simp [S0]) hnil hown
  have hmL3 := hmod23.preserves_tree_single hxN hx_nl hmL2
  have hmR3 := hmod23.preserves_tree_single hxN hx_nr hmR2
  have hS0_nz : ∀ i ∈ zipperNodes ctx, i ∉ S0 := fun i hi hiS => by
    simp only [S0, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq] at hiS
    have hdisj := disjoint_sub_zipperNodes hnd
    rcases hiS.1 with rfl | rfl | rfl
    · exact hdisj _ (by simp [NodeTree.inorder, root_mem_inorder_of_ne_zero hiS.2]) hi
    · exact hdisj _ (by simp [NodeTree.inorder, root_mem_inorder_of_ne_zero hiS.2]) hi
    · exact hdisj _ (by simp [NodeTree.inorder]) hi
  have hinv3 := joinAscInv_pres hS0_sub hmod03 hS0_nz hinv_x
  refine ProgSpec.bind (splitAtLoop_spec (w := w) hwords ctx (3 * n + 1) l r (.node x l r) x s₃
    (by omega) (hfr2 ▸ hfr) hnil3 hown3 hx1 (by simp) hbl hbr
    (by simp only [NodeTree.ht]; omega) (by simp only [NodeTree.ht]; omega) hnd rfl hmL3 hmR3
    hinv3) ?_
  rintro res s₄ ⟨hfr4, hmod4, Lf, Rf, hbLf, hbRf, hrtLf, hrtRf, hleLf, hleRf, hin4, hmLf, hmRf⟩
  refine ProgSpec.pure ⟨hfr4.trans hfr2, ?_, Lf, Rf, hbLf, hbRf, hrtLf, hrtRf, hleLf, hleRf,
    hin4, hmLf, hmRf⟩
  refine (hmod03.trans hmod4).mono fun i hi => ?_
  simp only [List.mem_append, S0, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq] at hi
  rcases hi with ⟨h1, hne⟩ | h4
  · refine (mem_plug_inorder_iff ctx (.node x l r) i).mpr (Or.inl ?_)
    rcases h1 with rfl | rfl | rfl
    · simp [NodeTree.inorder, root_mem_inorder_of_ne_zero hne]
    · simp [NodeTree.inorder, root_mem_inorder_of_ne_zero hne]
    · simp [NodeTree.inorder]
  · exact h4

/-- Rightmost-node descent loop of `join2P`: finds the last node of `t.inorder` in `≤ t.ht` reads.
-/
private theorem rightmostLoop_spec {w base n ℓ : ℕ} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) :
    ∀ (t : NodeTree) (fuel par : ℕ), t ≠ .nil → t.ht ≤ fuel →
      t.Matches n (LevelMem.ofMem n base ℓ s.mem) par →
      ProgSpec w (boundedWhile (fun _ st => 0 < st.2) rightmostStepP
        ![levelBase base n ℓ, nodeCount n, n] fuel
        (t.root, s.mem (levelBase base n ℓ + nodeCount n + t.root))) s t.ht fun res s' =>
          res.2 = 0 ∧ s' = s ∧ res.1 ∈ t.inorder ∧ ∃ pre, t.inorder = pre ++ [res.1] := by
  intro t
  induction t with
  | nil =>
    intro _ _ h
    exact absurd rfl h
  | node x l r _ ihr =>
    intro fuel par _ hle hm
    obtain ⟨_, hx2, _, hRx, _, _, _, _, _, hmr⟩ := hm
    have hxN : x < nodeCount n := Nat.lt_succ_of_le hx2
    have hRx' := mem_right_of_ofMem hxN hRx
    cases r with
    | nil =>
      dsimp only [NodeTree.root]
      rw [hRx', show NodeTree.nil.root = 0 from rfl,
        boundedWhile_of_not (fun _ (st : ℕ × ℕ) => 0 < st.2) _ _ _ _ (by simp)]
      exact ProgSpec.weaken (C₁ := 0) (Nat.zero_le _) (fun _ _ h => h)
        (ProgSpec.pure ⟨rfl, rfl, by simp [NodeTree.inorder], l.inorder,
          by simp [NodeTree.inorder]⟩)
    | node rx rl rr =>
      cases fuel with
      | zero => simp [NodeTree.ht] at hle
      | succ fuel' =>
        have hrx1 : 1 ≤ rx := hmr.1
        have hrxN : rx < nodeCount n := Nat.lt_succ_of_le hmr.2.1
        let d3 : Fin 3 → ℕ := ![levelBase base n ℓ, nodeCount n, n]
        dsimp only [NodeTree.root]
        rw [hRx', show (NodeTree.node rx rl rr).root = rx from rfl]
        change ProgSpec w (boundedWhile (fun _ st => 0 < st.2) rightmostStepP d3 (fuel' + 1)
          (x, rx)) s _ _
        rw [boundedWhile_unfold_pos (guard := fun _ (st : ℕ × ℕ) => 0 < st.2) (by omega)]
        have hht_eq : (NodeTree.node x l (NodeTree.node rx rl rr)).ht =
            max l.ht (NodeTree.node rx rl rr).ht + 1 := rfl
        have hle' : (NodeTree.node rx rl rr).ht ≤ fuel' := by omega
        refine ProgSpec.weaken (C₁ := (1 + 0) + (NodeTree.node rx rl rr).ht)
          (by omega) (fun _ _ h => h) ?_
        refine ProgSpec.bind (Q := fun q s₁ =>
            q = (rx, s.mem (levelBase base n ℓ + nodeCount n + rx)) ∧ s₁ = s) ?_ ?_
        · dsimp only [rightmostStepP, d3]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ProgSpec.read_bind
            (by simpa only [Nat.one_mul] using field_addr_lt_frontier hfr 1 (by decide) rx hrxN)
            (ProgSpec.pure ⟨rfl, rfl⟩)
        · rintro _ _ ⟨rfl, rfl⟩
          refine (ihr fuel' x (by simp) hle' hmr).weaken le_rfl ?_
          rintro res s' ⟨hz, rfl, hmem, pre, hpre⟩
          exact ⟨hz, rfl, List.mem_append_right _ hmem, l.inorder ++ [x] ++ pre,
            by rw [NodeTree.inorder, hpre]; simp only [List.append_assoc]⟩

private theorem nodup_split_at_last_nil {x : ℕ} {pre : List ℕ} {Lf Rf : NodeTree}
    (hnd : (Lf.inorder ++ [x] ++ Rf.inorder).Nodup)
    (heq : Lf.inorder ++ [x] ++ Rf.inorder = pre ++ [x]) : Rf = .nil := by
  cases Rf with
  | nil => rfl
  | node z zl zr =>
    exfalso
    have hne : Lf.inorder ++ [x] ++ (NodeTree.node z zl zr).inorder ≠ [] := by
      simp [NodeTree.inorder]
    have hlast_eq : (Lf.inorder ++ [x] ++ (NodeTree.node z zl zr).inorder).getLast hne = x := by
      have h1 := congrArg List.getLast? heq
      rw [List.getLast?_eq_some_getLast hne,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at h1
      exact Option.some.inj h1
    have hlast_in : (Lf.inorder ++ [x] ++ (NodeTree.node z zl zr).inorder).getLast hne ∈
        (NodeTree.node z zl zr).inorder := by
      rw [List.getLast_append_of_ne_nil _ (by simp [NodeTree.inorder])]
      exact List.getLast_mem _
    rw [hlast_eq] at hlast_in
    exact (List.nodup_append.mp hnd).2.2 x (by simp) x hlast_in rfl

/-- Canonical `Memory.Triple` specification of `join2P`: joins balanced trees `tA` and `tB`
without a middle node in `≤ 550 * (tA.ht + tB.ht + 1) + 20` memory operations. -/
theorem join2P_spec {w base n ℓ : ℕ} {tA tB : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hbA : tA.Balanced) (hbB : tB.Balanced)
    (hnd : (tA.inorder ++ tB.inorder).Nodup)
    (hmA : tA.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmB : tB.Matches n (LevelMem.ofMem n base ℓ s.mem) 0) :
    Memory.Triple w s (join2P ![levelBase base n ℓ, nodeCount n, n, tA.root, tB.root])
      (550 * (tA.ht + tB.ht + 1) + 20) fun res s' =>
        s'.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (tA.inorder ++ tB.inorder) s.mem s'.mem ∧
        ∃ t' : NodeTree,
          t'.Balanced ∧ t'.inorder = tA.inorder ++ tB.inorder ∧ t'.root = res ∧
          t'.ht ≤ max tA.ht tB.ht + 1 ∧
          t'.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  refine ProgSpec.to_triple ?_
  let lb := levelBase base n ℓ
  let N := nodeCount n
  let d5 : Fin 5 → ℕ := ![lb, N, n, tA.root, tB.root]
  change ProgSpec w (join2P d5) s _ _
  dsimp only [join2P, d5]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  cases tA with
  | nil =>
    simp only [NodeTree.root, ↓reduceIte]
    exact ProgSpec.weaken (C₁ := 0) (Nat.zero_le _) (fun _ _ h => h)
      (ProgSpec.pure ⟨rfl, OnlyModNodes.refl s.mem, tB, hbB, rfl, rfl, by simp [NodeTree.ht], hmB⟩)
  | node aid al ar =>
    have ha0 : aid ≠ 0 := by have := hmA.1; omega
    simp only [NodeTree.root, ha0, ↓reduceIte]
    cases tB with
    | nil =>
      simp only [↓reduceIte]
      exact ProgSpec.weaken (C₁ := 0) (Nat.zero_le _) (fun _ _ h => h)
        (ProgSpec.pure ⟨rfl, OnlyModNodes.refl s.mem, .node aid al ar, hbA,
          by simp [NodeTree.inorder], rfl, by simp [NodeTree.ht], hmA⟩)
    | node bid bl br =>
      have hb0 : bid ≠ 0 := by have := hmB.1; omega
      simp only [hb0, ↓reduceIte]
      set tA' := NodeTree.node aid al ar
      set tB' := NodeTree.node bid bl br
      have haN : aid < nodeCount n := Nat.lt_succ_of_le hmA.2.1
      have hnd_A : tA'.inorder.Nodup := (List.nodup_append.mp hnd).1
      have hhtA : tA'.ht ≤ 3 * n := hmA.ht_le
      have hAB_disj : ∀ i ∈ tA'.inorder, i ∉ tB'.inorder :=
        fun i hA hB => (List.nodup_append.mp hnd).2.2 i hA i hB rfl
      refine ProgSpec.weaken (C₁ := 1 + (tA'.ht + ((440 * tA'.ht + 10) +
        (105 * (1 + tA'.ht + tB'.ht))))) (by omega) (fun _ _ h => h) ?_
      refine ProgSpec.read_bind
        (by simpa only [Nat.one_mul] using field_addr_lt_frontier hfr 1 (by decide) aid haN) ?_
      refine ProgSpec.bind (rightmostLoop_spec (w := w) hfr tA' (3 * n + 1) 0 (by simp [tA'])
        (by omega) hmA) ?_
      rintro rm _ ⟨_, rfl, hrm_mem, pre, hpre⟩
      refine ProgSpec.bind (ProgSpec.of_triple
        (splitAtP_spec (w := w) hfr hwords hnil hown hbA hnd_A hrm_mem hmA)) ?_
      rintro sp s₁ ⟨hfr1, hmod1, Lf, Rf, hbLf, _, hrtLf, _, hleLf, _, hin_sp, hmLf, _⟩
      have hRf_nil := nodup_split_at_last_nil (hin_sp.symm ▸ hnd_A) (hin_sp.trans hpre)
      have hLf_in : Lf.inorder ++ [rm.1] = tA'.inorder := by
        simpa [hRf_nil, NodeTree.inorder] using hin_sp
      have hSA_sub : ∀ i ∈ tA'.inorder, i < nodeCount n := fun i hi =>
        Nat.lt_succ_of_le (hmA.mem_bounds hi).2
      have h0_nSA : 0 ∉ tA'.inorder := fun h => by
        have := (hmA.mem_bounds h).1
        omega
      obtain ⟨hnil1, hown1⟩ := hmod1.preserves_nilZero_ownMask hSA_sub h0_nSA hnil hown
      have hmB1 := hmod1.preserves_tree hSA_sub (fun i hi hA => hAB_disj i hA hi) hmB
      have hrm_b := hmA.mem_bounds hrm_mem
      have hnd_j : (NodeTree.node rm.1 Lf tB').inorder.Nodup := by
        simpa only [NodeTree.inorder, hLf_in] using hnd
      rw [← hrtLf]
      refine (ProgSpec.of_triple (joinP_spec (w := w) (hfr1 ▸ hfr) hwords hnil1 hown1
        hrm_b.1 hrm_b.2 hbLf hbB hnd_j hmLf hmB1)).weaken (by omega) ?_
      rintro res s₂ ⟨hfr2, hmod2, t', hb', hin', hrt', _, hhi', hm'⟩
      refine ⟨hfr2.trans hfr1, ?_, t', hb', by simpa [NodeTree.inorder, hLf_in] using hin',
        hrt', by omega, hm'⟩
      exact (hmod1.trans hmod2).mono fun i hi => by
        simp only [List.mem_append, NodeTree.inorder, hLf_in] at hi ⊢
        rcases hi with h1 | (h2 | h3)
        · exact Or.inl h1
        · exact Or.inl h2
        · exact Or.inr h3

end Cslib.DataStructure.DynamicGraph.HolmConnectivity
