/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Omega.ParityGameDeterminacy
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Universal Trees, Quasipolynomial Value Iteration, and the Tight Universal-Tree Pincer

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
formalization of the quasipolynomial parity-game breakthrough ([CaludeJainKhoussainovLiStephan2017],
[JurdzinskiLazic2017]) and the matching universal-tree lower bound
([CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]):

1. **Ordered & Unordered `(n, h)`-Universal Trees:** `OrdTree`, `OrdTree.WellTrimmed`,
   `OrdTree.Embeds`, `OrdTree.UnorderedEmbeds`, `OrdTree.Embeds.toUnordered`, `IsUniversalTree`,
   `IsUnorderedUniversalTree`, and `IsUniversalTree.toUnordered`.
2. **Completeness & Combinatorial Lift-Trace Value Iteration:** Exact `ParityGame.winEven`
   characterization via `TreeMeasure` and choice-free `ParityGame.treeValueIter` whose lifting
   trace obeys the combinatorial lifted-vertex out-degree sum bound
   `(res.2.map G.outDeg).sum ≤ G.edgeCount * T.leafCount` (this bounds the lifted-vertex
   out-degree sum along `res.2`, not literal scan work inside `ParityGame.treeValueIterFrom` /
   `ParityGame.liftEdge` nor a `WordRAM` / `MultiTapeTM` runtime bound).
3. **Jurdziński–Lazić Succinct Tree & Quasipolynomial / Logarithmic-Priority Bounds:** `jlTree`
   achieving `leafCount ≤ n * C(⌊log₂ n⌋ + h, h)`, `≤ n ^ (⌊log₂ h⌋ + 2)` (`h ≥ 1`), and
   `≤ n ^ 3` in the logarithmic-priority regime `h ≤ ⌊log₂ n⌋` (note:
   [CaludeJainKhoussainovLiStephan2017] achieved `d = O(log n) ⇒ P` via play-summary automata
   rather than `jlTree`), driving `ParityGame.quasiPoly_solver_bound`.
4. **Czerwiński et al. Unordered Lower Bound & Two-Sided Binomial Pincer:** `universalTreeLB`
   lower-bounds every **unordered** `(n, h)`-universal tree (`universalTreeLB_le_leafCount`) and is
   achieved with exact equality by `unorderedUnivTree`, matching `jlTree` from above in
   `universalTree_tight_quasipoly_pincer`.

## Main definitions

* `Cslib.Automata.Omega.OrdTree`, `Cslib.Automata.Omega.OrdTree.leafCount`,
  `Cslib.Automata.Omega.OrdTree.WellTrimmed`, `Cslib.Automata.Omega.OrdTree.leaves`:
  uniform-depth finite ordered rooted trees and their reverse-lex leaf lists.
* `Cslib.Automata.Omega.OrdTree.Embeds`, `Cslib.Automata.Omega.OrdTree.UnorderedEmbeds`,
  `Cslib.Automata.Omega.IsUniversalTree`, `Cslib.Automata.Omega.IsUnorderedUniversalTree`:
  ordered and unordered tree embeddings and `(n, h)`-universality predicates.
* `Cslib.Automata.Omega.TreeMeasure`, `Cslib.Automata.Omega.ParityGame.IsTreeProgressMeasure`,
  `Cslib.Automata.Omega.ParityGame.treeValueIter`: universal-tree progress measures and
  deterministic choice-free monotone value iteration.
* `Cslib.Automata.Omega.jlTree`, `Cslib.Automata.Omega.universalTreeLB`,
  `Cslib.Automata.Omega.unorderedUnivTree`: Jurdziński–Lazić balanced succinct universal trees,
  Czerwiński et al. recursive lower bound, and canonical minimal unordered universal trees.

## Main results

* `Cslib.Automata.Omega.ParityGame.mem_winEven_iff_treeProgressMeasure`: completeness of
  universal-tree progress measures.
* `Cslib.Automata.Omega.ParityGame.treeValueIter_correct_and_edgeWork`: correctness and
  lifted-vertex out-degree sum bound for `ParityGame.treeValueIter`.
* `Cslib.Automata.Omega.jlTree_isUniversalTree`, `Cslib.Automata.Omega.jlTree_leafCount_le_choose`,
  `Cslib.Automata.Omega.jlTree_leafCount_quasipoly_and_logPoly`,
  `Cslib.Automata.Omega.ParityGame.quasiPoly_solver_bound`: Jurdziński–Lazić succinct tree bounds
  and quasipolynomial lift-trace solver bound.
* `Cslib.Automata.Omega.universalTreeLB_le_leafCount`,
  `Cslib.Automata.Omega.unorderedUnivTree_isUniversal_and_exact`,
  `Cslib.Automata.Omega.universalTree_tight_quasipoly_pincer`: Czerwiński et al. matching
  unordered lower bound, sharpness, and superpolynomial barrier.

## References

* [CaludeJainKhoussainovLiStephan2017]
* [JurdzinskiLazic2017]
* [CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]
* [Jurdzinski2000]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Automata.Omega

open Finset
open scoped BigOperators

/-! ### Part 1: Uniform-depth ordered rooted trees, embeddings, and universality -/

/-- Finite ordered rooted tree of uniform height `h`. -/
@[expose] def OrdTree : ℕ → Type
  | 0 => Unit
  | h + 1 => List (OrdTree h)

namespace OrdTree

/-- Single leaf at height `0`. -/
@[match_pattern] abbrev leaf : OrdTree 0 := ()

/-- Internal node at height `h + 1` with ordered children of height `h`. -/
@[match_pattern] abbrev node {h : ℕ} (children : List (OrdTree h)) : OrdTree (h + 1) :=
  children

/-- Number of leaves of an ordered tree `T : OrdTree h`. -/
@[expose] def leafCount : {h : ℕ} → OrdTree h → ℕ
  | 0, .leaf => 1
  | _ + 1, .node cs => (cs.map leafCount).sum

/-- Every internal node strictly below the root has at least one leaf. -/
@[expose] def WellTrimmed : {h : ℕ} → OrdTree h → Prop
  | 0, .leaf => True
  | _ + 1, .node cs => ∀ c ∈ cs, 0 < c.leafCount ∧ c.WellTrimmed

/-- Ordered list of leaf coordinate tuples `Fin h → ℕ` (strictly sorted in reverse-lex order). -/
@[expose] def leaves : {h : ℕ} → OrdTree h → List (Fin h → ℕ)
  | 0, .leaf => [fun i => i.elim0]
  | h + 1, .node cs =>
    (List.finRange cs.length).flatMap fun idx =>
      (cs[idx].leaves).map fun sub i =>
        if hi : i.val < h then sub ⟨i.val, hi⟩ else idx.val

private def emptyTree : (h : ℕ) → OrdTree h
  | 0 => .leaf
  | _ + 1 => .node []

private def snocNat {h : ℕ} (sub : Fin h → ℕ) (x : ℕ) : Fin (h + 1) → ℕ :=
  fun i => if hi : i.val < h then sub ⟨i.val, hi⟩ else x

private theorem snocNat_lt {h : ℕ} (sub : Fin h → ℕ) (x : ℕ) (i : Fin (h + 1))
    (hi : i.val < h) : snocNat sub x i = sub ⟨i.val, hi⟩ := by
  dsimp only [snocNat]
  exact dite_eq_left hi

private theorem snocNat_last {h : ℕ} (sub : Fin h → ℕ) (x : ℕ) (i : Fin (h + 1))
    (hi : i.val = h) : snocNat sub x i = x := by
  dsimp only [snocNat]
  exact dite_eq_right (by omega)

private theorem snocNat_tupleEq_and_lt {h : ℕ} (p : ℕ)
    {x y x' y' : Fin h → ℕ} {a b a' b' : ℕ}
    (ha_eq : a = b → a' = b') (ha_lt : a < b → a' < b')
    (heq : a = b → tupleEqAbove p x y → tupleEqAbove p x' y')
    (hlt : a = b → tupleLtAbove p x y → tupleLtAbove p x' y') :
    (tupleEqAbove p (snocNat x a) (snocNat y b) →
      tupleEqAbove p (snocNat x' a') (snocNat y' b')) ∧
    (tupleLtAbove p (snocNat x a) (snocNat y b) →
      tupleLtAbove p (snocNat x' a') (snocNat y' b')) := by
  constructor
  · intro hEq i hi
    by_cases hlt_i : i.val < h
    · have hab : a = b := by
        have hlast := hEq ⟨h, Nat.lt_succ_self h⟩ (by dsimp only; omega)
        rwa [snocNat_last x a ⟨h, Nat.lt_succ_self h⟩ rfl,
          snocNat_last y b ⟨h, Nat.lt_succ_self h⟩ rfl] at hlast
      have hsub : tupleEqAbove p x y := fun j hj => by
        have := hEq ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hj
        rwa [snocNat_lt x a ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ j.isLt,
          snocNat_lt y b ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ j.isLt] at this
      rw [snocNat_lt x' a' i hlt_i, snocNat_lt y' b' i hlt_i]
      exact heq hab hsub ⟨i.val, hlt_i⟩ hi
    · have hi_eq : i.val = h := by
        have := i.isLt
        omega
      have hab : a = b := by
        have hlast := hEq i hi
        rwa [snocNat_last x a i hi_eq, snocNat_last y b i hi_eq] at hlast
      rw [snocNat_last x' a' i hi_eq, snocNat_last y' b' i hi_eq]
      exact ha_eq hab
  · rintro ⟨i, hi, hlt_i, hhi⟩
    by_cases hilt : i.val < h
    · have hab : a = b := by
        have hlast := hhi ⟨h, Nat.lt_succ_self h⟩ (by exact hilt)
        rwa [snocNat_last x a ⟨h, Nat.lt_succ_self h⟩ rfl,
          snocNat_last y b ⟨h, Nat.lt_succ_self h⟩ rfl] at hlast
      have hsub_lt : tupleLtAbove p x y := by
        refine ⟨⟨i.val, hilt⟩, hi, ?_, fun j hj => ?_⟩
        · rwa [snocNat_lt x a i hilt, snocNat_lt y b i hilt] at hlt_i
        · have := hhi ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hj
          rwa [snocNat_lt x a ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ j.isLt,
            snocNat_lt y b ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ j.isLt] at this
      obtain ⟨j, hj_p, hj_lt, hj_hi⟩ := hlt hab hsub_lt
      refine ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj_p, ?_, fun k hk => ?_⟩
      · rw [snocNat_lt x' a' _ j.isLt, snocNat_lt y' b' _ j.isLt]
        exact hj_lt
      · by_cases hklt : k.val < h
        · rw [snocNat_lt x' a' k hklt, snocNat_lt y' b' k hklt]
          exact hj_hi ⟨k.val, hklt⟩ hk
        · have hk_eq : k.val = h := by
            have := k.isLt
            omega
          rw [snocNat_last x' a' k hk_eq, snocNat_last y' b' k hk_eq]
          exact ha_eq hab
    · have hi_eq : i.val = h := by
        have := i.isLt
        omega
      have hab : a < b := by
        rwa [snocNat_last x a i hi_eq, snocNat_last y b i hi_eq] at hlt_i
      refine ⟨⟨h, Nat.lt_succ_self h⟩, by dsimp only; omega, ?_,
        fun j hj => absurd hj (not_lt.mpr (Nat.lt_succ_iff.mp j.isLt))⟩
      rw [snocNat_last x' a' ⟨h, Nat.lt_succ_self h⟩ rfl,
        snocNat_last y' b' ⟨h, Nat.lt_succ_self h⟩ rfl]
      exact ha_lt hab

private theorem list_sum_map_finRange {α : Type*} (L : List α) (f : α → ℕ) :
    ((List.finRange L.length).map fun i => f L[i]).sum = (L.map f).sum := by
  have hmap : (List.finRange L.length).map (fun i => L[i]) = L := by
    simpa only [Fin.getElem_fin] using List.map_getElem_finRange L
  conv_rhs => rw [← hmap, List.map_map]
  rfl

/-- `T.leaves.length = T.leafCount` and `T.leaves` is strictly sorted under `tupleLtAbove 0`. -/
theorem leaves_length_and_sorted {h : ℕ} (T : OrdTree h) :
    T.leaves.length = T.leafCount ∧ T.leaves.Pairwise (tupleLtAbove 0) := by
  induction h with
  | zero =>
    cases T
    exact ⟨rfl, List.pairwise_singleton _ _⟩
  | succ h ih =>
    let cs : List (OrdTree h) := T
    have hT : T = .node cs := rfl
    rw [hT]
    constructor
    · simp only [leaves, leafCount, List.length_flatMap, List.length_map]
      have hlen : ((List.finRange cs.length).map fun idx => cs[idx].leaves.length) =
          (List.finRange cs.length).map fun idx => cs[idx].leafCount := by
        apply List.map_congr_left
        intro idx _
        exact (ih cs[idx]).1
      rw [hlen, list_sum_map_finRange]
    · simp only [leaves]
      rw [List.pairwise_flatMap]
      refine ⟨fun idx _ => ?_, ?_⟩
      · have hpw := (ih cs[idx]).2
        refine hpw.map _ fun x y hxy => ?_
        obtain ⟨i, _, hlt, hhi⟩ := hxy
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, Nat.zero_le _, ?_, fun j hj => ?_⟩
        · change snocNat x idx.val ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ <
            snocNat y idx.val ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          rw [snocNat_lt _ _ _ i.isLt, snocNat_lt _ _ _ i.isLt]
          exact hlt
        · change snocNat x idx.val j = snocNat y idx.val j
          by_cases hjlt : j.val < h
          · rw [snocNat_lt _ _ _ hjlt, snocNat_lt _ _ _ hjlt]
            exact hhi ⟨j.val, hjlt⟩ hj
          · have hjeq : j.val = h := by
              have := j.isLt
              omega
            rw [snocNat_last _ _ _ hjeq, snocNat_last _ _ _ hjeq]
      · refine (List.pairwise_lt_finRange (n := cs.length)).imp
          fun {i₁ i₂} hlt x hx y hy => ?_
        obtain ⟨sx, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨sy, _, rfl⟩ := List.mem_map.mp hy
        refine ⟨⟨h, Nat.lt_succ_self h⟩, Nat.zero_le _, ?_,
          fun j hj => absurd hj (not_lt.mpr (Nat.lt_succ_iff.mp j.isLt))⟩
        change snocNat sx i₁.val ⟨h, Nat.lt_succ_self h⟩ <
          snocNat sy i₂.val ⟨h, Nat.lt_succ_self h⟩
        rw [snocNat_last sx i₁.val ⟨h, Nat.lt_succ_self h⟩ rfl,
          snocNat_last sy i₂.val ⟨h, Nat.lt_succ_self h⟩ rfl]
        exact hlt

/-- Order- and depth-preserving embedding of ordered rooted trees of height `h`. -/
inductive Embeds : {h : ℕ} → OrdTree h → OrdTree h → Prop where
  /-- Base embedding at height `0`. -/
  | leaf : Embeds .leaf .leaf
  /-- Root-preserving embedding via a strictly monotone child map `f`. -/
  | node {h : ℕ} {cs ds : List (OrdTree h)} (f : Fin cs.length → Fin ds.length)
      (hmono : StrictMono f) (hsub : ∀ i : Fin cs.length, Embeds cs[i] ds[f i]) :
      Embeds (.node cs) (.node ds)

/-- Unordered (injective, depth-preserving) embedding of rooted trees of height `h`. -/
inductive UnorderedEmbeds : {h : ℕ} → OrdTree h → OrdTree h → Prop where
  /-- Base embedding at height `0`. -/
  | leaf : UnorderedEmbeds .leaf .leaf
  /-- Root-preserving embedding via an injective child map `f`. -/
  | node {h : ℕ} {cs ds : List (OrdTree h)} (f : Fin cs.length → Fin ds.length)
      (hinj : Function.Injective f) (hsub : ∀ i : Fin cs.length, UnorderedEmbeds cs[i] ds[f i]) :
      UnorderedEmbeds (.node cs) (.node ds)

/-- Every ordered tree embedding forgets order to yield an unordered embedding. -/
theorem Embeds.toUnordered {h : ℕ} {S T : OrdTree h} (he : S.Embeds T) : S.UnorderedEmbeds T := by
  induction he with
  | leaf => exact .leaf
  | node f hmono _ ih => exact .node f hmono.injective ih

private theorem flatten_getElem_decomp {α : Type*} :
    ∀ (L : List (List α)) (i : Fin L.flatten.length),
      ∃ (k : Fin L.length) (r : Fin L[k].length), L.flatten[i] = L[k][r]
  | [], i => Fin.elim0 i
  | xs :: rest, i => by
    by_cases hi : i.val < xs.length
    · refine ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨i.val, hi⟩, ?_⟩
      simp only [Fin.getElem_fin, List.flatten_cons, List.getElem_append_left hi,
        List.getElem_cons_zero]
    · have hi' : i.val - xs.length < rest.flatten.length := by
        have := i.isLt
        simp only [List.flatten_cons, List.length_append] at this
        omega
      obtain ⟨k, r, hkr⟩ := flatten_getElem_decomp rest ⟨i.val - xs.length, hi'⟩
      refine ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, r, ?_⟩
      have hge : xs.length ≤ i.val := by omega
      simp only [Fin.getElem_fin, List.flatten_cons, List.getElem_append_right hge,
        List.getElem_cons_succ]
      exact hkr

private theorem flatten_exists_index {α : Type*} :
    ∀ (L : List (List α)) (k : Fin L.length) (r : Fin L[k].length),
      ∃ (i : Fin L.flatten.length), L.flatten[i] = L[k][r]
  | [], k, _ => Fin.elim0 k
  | xs :: rest, ⟨0, _⟩, r =>
    ⟨⟨r.val, by
        have hr : r.val < xs.length := r.isLt
        simp only [List.flatten_cons, List.length_append]
        omega⟩, by
      have hr : r.val < xs.length := r.isLt
      simp only [Fin.getElem_fin, List.flatten_cons, List.getElem_append_left hr,
        List.getElem_cons_zero]⟩
  | xs :: rest, ⟨k + 1, hk⟩, r => by
    obtain ⟨j, hj⟩ := flatten_exists_index rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩ r
    have hlt : xs.length + j.val < (xs :: rest).flatten.length := by
      simp only [List.flatten_cons, List.length_append]
      omega
    refine ⟨⟨xs.length + j.val, hlt⟩, ?_⟩
    simp only [Fin.getElem_fin, List.flatten_cons,
      List.getElem_append_right (Nat.le_add_right xs.length j.val),
      Nat.add_sub_cancel_left, List.getElem_cons_succ]
    exact hj

private def nodeBlocks {h : ℕ} (cs : List (OrdTree h)) : List (List (Fin (h + 1) → ℕ)) :=
  (List.finRange cs.length).map fun idx => cs[idx].leaves.map (snocNat · idx.val)

private theorem node_leaves_eq_flatten_blocks {h : ℕ} (cs : List (OrdTree h)) :
    (OrdTree.node cs).leaves = (nodeBlocks cs).flatten := by
  simp only [leaves, nodeBlocks, List.flatMap_def]
  rfl

private theorem node_leaves_decomp {h : ℕ} (cs : List (OrdTree h))
    (i : Fin (OrdTree.node cs).leaves.length) :
    ∃ (k : Fin cs.length) (r : Fin cs[k].leaves.length),
      (OrdTree.node cs).leaves[i] = snocNat cs[k].leaves[r] k.val := by
  have hflat := node_leaves_eq_flatten_blocks cs
  obtain ⟨kb, rb, hkr⟩ := flatten_getElem_decomp (nodeBlocks cs) ⟨i.val, hflat ▸ i.isLt⟩
  have hkb : kb.val < cs.length := by
    simpa only [nodeBlocks, List.length_map, List.length_finRange] using kb.isLt
  have hblk : (nodeBlocks cs)[kb] = cs[kb.val].leaves.map (snocNat · kb.val) := by
    rw [Fin.getElem_fin]
    simp only [nodeBlocks, List.getElem_map, List.getElem_finRange, Fin.getElem_fin, Fin.val_cast]
  have hrb : rb.val < cs[kb.val].leaves.length := by
    simpa only [hblk, List.length_map] using rb.isLt
  refine ⟨⟨kb.val, hkb⟩, ⟨rb.val, hrb⟩, ?_⟩
  have hval : (OrdTree.node cs).leaves[i] = (nodeBlocks cs).flatten[i.val]'(hflat ▸ i.isLt) := by
    simp only [Fin.getElem_fin, hflat]
  have hkr' : (nodeBlocks cs).flatten[i.val]'(hflat ▸ i.isLt) = (nodeBlocks cs)[kb][rb] := hkr
  have hrb_map : rb.val < (cs[kb.val].leaves.map (snocNat · kb.val)).length := by
    simp only [List.length_map]
    exact hrb
  have hget : (nodeBlocks cs)[kb][rb] =
      (cs[kb.val].leaves.map (snocNat · kb.val))[rb.val]'hrb_map := by
    simp only [Fin.getElem_fin, hblk]
  rw [hval, hkr', hget, List.getElem_map]
  rfl

private theorem node_leaves_index {h : ℕ} (cs : List (OrdTree h))
    (k : Fin cs.length) (r : Fin cs[k].leaves.length) :
    ∃ (i : Fin (OrdTree.node cs).leaves.length),
      (OrdTree.node cs).leaves[i] = snocNat cs[k].leaves[r] k.val := by
  have hflat := node_leaves_eq_flatten_blocks cs
  have hkb : k.val < (nodeBlocks cs).length := by
    simp only [nodeBlocks, List.length_map, List.length_finRange]
    exact k.isLt
  have hblk : (nodeBlocks cs)[k.val]'hkb = cs[k].leaves.map (snocNat · k.val) := by
    simp only [nodeBlocks, List.getElem_map, List.getElem_finRange, Fin.getElem_fin, Fin.val_cast]
  have hrb : r.val < ((nodeBlocks cs)[k.val]'hkb).length := by
    rw [hblk, List.length_map]
    exact r.isLt
  obtain ⟨j, hj⟩ := flatten_exists_index (nodeBlocks cs) ⟨k.val, hkb⟩ ⟨r.val, hrb⟩
  refine ⟨⟨j.val, hflat.symm ▸ j.isLt⟩, ?_⟩
  have hval :
      (OrdTree.node cs).leaves[j.val]'(hflat.symm ▸ j.isLt) = (nodeBlocks cs).flatten[j] := by
    simp only [Fin.getElem_fin, hflat]
  have hj' : (nodeBlocks cs).flatten[j] = ((nodeBlocks cs)[k.val]'hkb)[r.val]'hrb := hj
  have hrb_map : r.val < (cs[k].leaves.map (snocNat · k.val)).length := by
    simp only [List.length_map]
    exact r.isLt
  have hget : ((nodeBlocks cs)[k.val]'hkb)[r.val]'hrb =
      (cs[k].leaves.map (snocNat · k.val))[r.val]'hrb_map := by
    simp only [hblk]
  change (OrdTree.node cs).leaves[j.val]'(hflat.symm ▸ j.isLt) = _
  rw [hval, hj', hget, List.getElem_map]
  rfl

/-- Every ordered tree embedding induces a `ProgStep`-preserving map on leaf indices. -/
theorem Embeds.exists_leaf_map {h : ℕ} {S T : OrdTree h} (he : S.Embeds T) :
    ∃ g : Fin S.leaves.length → Fin T.leaves.length,
      ∀ (p : ℕ) (i j : Fin S.leaves.length),
        (tupleEqAbove p S.leaves[i] S.leaves[j] → tupleEqAbove p T.leaves[g i] T.leaves[g j]) ∧
        (tupleLtAbove p S.leaves[i] S.leaves[j] → tupleLtAbove p T.leaves[g i] T.leaves[g j]) := by
  classical
  induction he with
  | leaf =>
    refine ⟨id, fun _ _ _ => ⟨fun _ k => Fin.elim0 k, fun ⟨k, _⟩ => Fin.elim0 k⟩⟩
  | @node h cs ds f hmono _ ih =>
    choose gsub hgsub using ih
    have hex : ∀ i : Fin (OrdTree.node cs).leaves.length,
        ∃ (k : Fin cs.length) (r : Fin cs[k].leaves.length)
          (j : Fin (OrdTree.node ds).leaves.length),
          (OrdTree.node cs).leaves[i] = snocNat cs[k].leaves[r] k.val ∧
          (OrdTree.node ds).leaves[j] = snocNat ds[f k].leaves[gsub k r] (f k).val := by
      intro i
      obtain ⟨k, r, hi⟩ := node_leaves_decomp cs i
      obtain ⟨j, hj⟩ := node_leaves_index ds (f k) (gsub k r)
      exact ⟨k, r, j, hi, hj⟩
    choose kOf rOf g hS_eq hT_eq using hex
    have hsub_both : ∀ (p : ℕ) (k₁ k₂ : Fin cs.length) (r₁ : Fin cs[k₁].leaves.length)
        (r₂ : Fin cs[k₂].leaves.length), k₁ = k₂ →
        (tupleEqAbove p cs[k₁].leaves[r₁] cs[k₂].leaves[r₂] →
          tupleEqAbove p ds[f k₁].leaves[gsub k₁ r₁] ds[f k₂].leaves[gsub k₂ r₂]) ∧
        (tupleLtAbove p cs[k₁].leaves[r₁] cs[k₂].leaves[r₂] →
          tupleLtAbove p ds[f k₁].leaves[gsub k₁ r₁] ds[f k₂].leaves[gsub k₂ r₂]) := by
      rintro p k₁ k₂ r₁ r₂ rfl
      exact hgsub k₁ p r₁ r₂
    refine ⟨g, fun p i j => ?_⟩
    rw [hS_eq i, hS_eq j, hT_eq i, hT_eq j]
    refine snocNat_tupleEq_and_lt p (fun heq => ?_) (fun hlt => hmono hlt)
      (fun heq => (hsub_both p (kOf i) (kOf j) (rOf i) (rOf j) (Fin.ext heq)).1)
      (fun heq => (hsub_both p (kOf i) (kOf j) (rOf i) (rOf j) (Fin.ext heq)).2)
    have hki : kOf i = kOf j := Fin.ext heq
    rw [hki]

end OrdTree

/-- `T : OrdTree h` is ordered `(n, h)`-universal if every well-trimmed `S` with `≤ n` leaves
embeds order- and depth-preservingly into `T`
([JurdzinskiLazic2017], [CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]). -/
@[expose] def IsUniversalTree (n h : ℕ) (T : OrdTree h) : Prop :=
  ∀ S : OrdTree h, S.WellTrimmed → S.leafCount ≤ n → S.Embeds T

/-- `T : OrdTree h` is unordered `(n, h)`-universal if every well-trimmed `S` with `≤ n` leaves
embeds injectively and depth-preservingly into `T`
([CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]). -/
@[expose] def IsUnorderedUniversalTree (n h : ℕ) (T : OrdTree h) : Prop :=
  ∀ S : OrdTree h, S.WellTrimmed → S.leafCount ≤ n → S.UnorderedEmbeds T

/-- Every ordered `(n, h)`-universal tree is also unordered `(n, h)`-universal. -/
theorem IsUniversalTree.toUnordered {n h : ℕ} {T : OrdTree h} (hT : IsUniversalTree n h T) :
    IsUnorderedUniversalTree n h T :=
  fun S hwt hcnt => (hT S hwt hcnt).toUnordered

/-! ### Part 2: Universal-tree progress measures and deterministic value iteration -/

/-- `T`-valued progress measure (`k < T.leaves.length` for leaf `k`, `T.leaves.length` for `⊤`). -/
abbrev TreeMeasure (V : Type*) {h : ℕ} (T : OrdTree h) : Type _ :=
  V → Fin (T.leaves.length + 1)

/-- Decode a `TreeMeasure` entry as `Option (Fin h → ℕ)` (`none` when `k = T.leaves.length`). -/
@[expose] def OrdTree.decodeVal {h : ℕ} (T : OrdTree h) (k : Fin (T.leaves.length + 1)) :
    Option (Fin h → ℕ) :=
  if hk : k.val < T.leaves.length then some (T.leaves[k.val]'hk) else none

namespace ParityGame

/-- `μ` is a valid `T`-progress measure for `G`. -/
@[expose] def IsTreeProgressMeasure {V : Type*} (G : ParityGame V) {h : ℕ} (T : OrdTree h)
    (μ : TreeMeasure V T) : Prop :=
  ∀ u : V,
    if G.owner u = true then
      ∃ v : V, G.adj u v ∧ ProgStep (G.prio u) (T.decodeVal (μ u)) (T.decodeVal (μ v))
    else
      ∀ v : V, G.adj u v → ProgStep (G.prio u) (T.decodeVal (μ u)) (T.decodeVal (μ v))

private theorem tupleLtAbove_trans_le {h : ℕ} {p : ℕ} {x y z : Fin h → ℕ}
    (hxy : tupleLtAbove p x y) (hyz : tupleLeAbove p y z) : tupleLtAbove p x z := by
  obtain ⟨i, hi, hlt, hhi⟩ := hxy
  rcases hyz with hEq | ⟨j, hj, hltj, hhij⟩
  · refine ⟨i, hi, hEq i hi ▸ hlt, fun k hk => (hhi k hk).trans (hEq k ?_)⟩
    change i.val < k.val at hk
    omega
  · rcases lt_trichotomy i j with hij | rfl | hji
    · refine ⟨j, hj, ?_, fun k hk => (hhi k (lt_trans hij hk)).trans (hhij k hk)⟩
      rw [hhi j hij]
      exact hltj
    · exact ⟨i, hi, lt_trans hlt hltj, fun k hk => (hhi k hk).trans (hhij k hk)⟩
    · refine ⟨i, hi, ?_, fun k hk => (hhi k hk).trans (hhij k (lt_trans hji hk))⟩
      rw [← hhij i hji]
      exact hlt

private theorem tupleLeAbove_trans_lt {h : ℕ} {p : ℕ} {x y z : Fin h → ℕ}
    (hxy : tupleLeAbove p x y) (hyz : tupleLtAbove p y z) : tupleLtAbove p x z := by
  rcases hxy with hEq | hLt
  · obtain ⟨i, hi, hlt, hhi⟩ := hyz
    refine ⟨i, hi, hEq i hi ▸ hlt, fun k hk => (hEq k ?_).trans (hhi k hk)⟩
    change i.val < k.val at hk
    omega
  · exact tupleLtAbove_trans_le hLt (Or.inr hyz)

private theorem tupleLeAbove_trans {h : ℕ} {p : ℕ} {x y z : Fin h → ℕ}
    (hxy : tupleLeAbove p x y) (hyz : tupleLeAbove p y z) : tupleLeAbove p x z := by
  rcases hxy with hEq | hLt
  · rcases hyz with hEq' | hLt'
    · exact Or.inl fun i hi => (hEq i hi).trans (hEq' i hi)
    · exact Or.inr (tupleLeAbove_trans_lt (Or.inl hEq) hLt')
  · exact Or.inr (tupleLtAbove_trans_le hLt hyz)

private theorem treeProgressMeasure_play_fin {V : Type*} (G : ParityGame V) {h : ℕ}
    {T : OrdTree h} {μ : TreeMeasure V T} {σ : PosStrategy V} {τ : HistStrategy V} {v₀ : V}
    (hμ : G.IsTreeProgressMeasure T μ) (hσ_adj : ∀ u : V, G.adj u (σ u))
    (hσ_prog : ∀ u : V, G.owner u = true →
      G.adj u (σ u) ∧ ProgStep (G.prio u) (T.decodeVal (μ u)) (T.decodeVal (μ (σ u))))
    (hτ : G.IsLegalHist false τ) (hv₀ : (μ v₀).val < T.leaves.length) :
    ∀ k : ℕ,
      (μ (G.playOf (PosStrategy.toHist σ) τ v₀ k)).val < T.leaves.length ∧
      ProgStep (G.prio (G.playOf (PosStrategy.toHist σ) τ v₀ k))
        (T.decodeVal (μ (G.playOf (PosStrategy.toHist σ) τ v₀ k)))
        (T.decodeVal (μ (G.playOf (PosStrategy.toHist σ) τ v₀ (k + 1)))) := by
  let π := G.playOf (PosStrategy.toHist σ) τ v₀
  have hstep : ∀ k : ℕ,
      ProgStep (G.prio (π k)) (T.decodeVal (μ (π k))) (T.decodeVal (μ (π (k + 1)))) := by
    intro k
    have hadj : G.adj (π k) (π (k + 1)) := G.playOf_adj (fun _ _ => hσ_adj _) hτ v₀ k
    by_cases ho : G.owner (π k) = true
    · have hnxt : π (k + 1) = σ (π k) := by
        dsimp only [π]
        rw [G.playOf_succ, ite_eq_left ho]
        rfl
      rw [hnxt]
      exact (hσ_prog (π k) ho).2
    · have hu := hμ (π k)
      rw [ite_eq_right ho] at hu
      exact hu (π (k + 1)) hadj
  have hfin : ∀ k : ℕ, (μ (π k)).val < T.leaves.length := by
    intro k
    induction k with
    | zero => exact hv₀
    | succ k ih =>
      have hs := hstep k
      have hdec_k : T.decodeVal (μ (π k)) = some (T.leaves[(μ (π k)).val]'ih) := by
        dsimp only [OrdTree.decodeVal]
        exact dite_eq_left ih
      by_contra hge
      have hdec_next : T.decodeVal (μ (π (k + 1))) = none := by
        dsimp only [OrdTree.decodeVal]
        exact dite_eq_right hge
      rw [hdec_k, hdec_next] at hs
      exact hs
  exact fun k => ⟨hfin k, hstep k⟩

private theorem winEven_of_treeProgressMeasure {V : Type*} [Finite V] (G : ParityGame V)
    {h : ℕ} {T : OrdTree h} {μ : TreeMeasure V T} {v₀ : V}
    (hμ : G.IsTreeProgressMeasure T μ) (hv₀ : (μ v₀).val < T.leaves.length) :
    v₀ ∈ G.winEven := by
  classical
  have hex_E : ∀ u : V, ∃ v : V,
      (G.owner u = true → G.adj u v ∧
        ProgStep (G.prio u) (T.decodeVal (μ u)) (T.decodeVal (μ v))) ∧
      G.adj u v := by
    intro u
    by_cases ho : G.owner u = true
    · have hu := hμ u
      rw [ite_eq_left ho] at hu
      obtain ⟨v, hadj, hps⟩ := hu
      exact ⟨v, fun _ => ⟨hadj, hps⟩, hadj⟩
    · obtain ⟨v, hadj⟩ := G.sinkFree u
      exact ⟨v, fun h => absurd h ho, hadj⟩
  choose σ hσ_prog hσ_adj using hex_E
  refine ⟨PosStrategy.toHist σ, fun _ _ => hσ_adj _, fun τ hτ => ?_⟩
  let π := G.playOf (PosStrategy.toHist σ) τ v₀
  have hplay := G.treeProgressMeasure_play_fin hμ hσ_adj hσ_prog hτ hv₀
  let B : ℕ := (univ.sup fun j : Fin T.leaves.length => univ.sup fun i : Fin h => T.leaves[j] i) + 1
  have hltB : ∀ (j : Fin T.leaves.length) (i : Fin h), T.leaves[j] i < B := fun j i => by
    have h1 : T.leaves[j] i ≤ univ.sup fun i' : Fin h => T.leaves[j] i' := le_sup (mem_univ i)
    have h2 : (univ.sup fun i' : Fin h => T.leaves[j] i') ≤
        univ.sup fun j' : Fin T.leaves.length => univ.sup fun i' : Fin h => T.leaves[j'] i' :=
      le_sup (f := fun j' : Fin T.leaves.length =>
        univ.sup fun i' : Fin h => T.leaves[j'] i') (mem_univ j)
    omega
  let tup (k : ℕ) : Fin h → ℕ := T.leaves[(μ (π k)).val]'(hplay k).1
  refine G.evenWinsPlay_of_bounded_progStep tup
    (fun k i => hltB ⟨(μ (π k)).val, (hplay k).1⟩ i) fun k => ?_
  have hs := (hplay k).2
  have hdk : T.decodeVal (μ (π k)) = some (tup k) := by
    dsimp only [OrdTree.decodeVal, tup]
    exact dite_eq_left (hplay k).1
  have hdn : T.decodeVal (μ (π (k + 1))) = some (tup (k + 1)) := by
    dsimp only [OrdTree.decodeVal, tup]
    exact dite_eq_left (hplay (k + 1)).1
  rwa [hdk, hdn] at hs

private def tupleTop {h : ℕ} (x : Fin (h + 1) → ℕ) : ℕ :=
  x ⟨h, Nat.lt_succ_self h⟩

private def tupleInit {h : ℕ} (x : Fin (h + 1) → ℕ) : Fin h → ℕ :=
  fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

private theorem snocNat_init_top {h : ℕ} (x : Fin (h + 1) → ℕ) :
    x = OrdTree.snocNat (tupleInit x) (tupleTop x) := by
  funext i
  by_cases hi : i.val < h
  · rw [OrdTree.snocNat_lt _ _ i hi]
    rfl
  · have hieq : i.val = h := by
      have := i.isLt
      omega
    rw [OrdTree.snocNat_last _ _ i hieq]
    exact congrArg x (Fin.ext hieq)

private theorem exists_tree_of_tuples_step {h : ℕ} (F : Finset (Fin (h + 1) → ℕ))
    (ih : ∀ G : Finset (Fin h → ℕ), G.Nonempty →
      ∃ S : OrdTree h, S.WellTrimmed ∧ S.leafCount = G.card ∧
        ∃ idx : (x : Fin h → ℕ) → x ∈ G → Fin S.leaves.length,
          ∀ (p : ℕ) (x : Fin h → ℕ) (hx : x ∈ G) (y : Fin h → ℕ) (hy : y ∈ G),
            (tupleEqAbove p x y → tupleEqAbove p S.leaves[idx x hx] S.leaves[idx y hy]) ∧
            (tupleLtAbove p x y → tupleLtAbove p S.leaves[idx x hx] S.leaves[idx y hy])) :
    let Tset : Finset ℕ := F.image tupleTop
    let tops : List ℕ := Tset.sort (· ≤ ·)
    ∃ childOf : ℕ → OrdTree h,
      (OrdTree.node (tops.map childOf)).WellTrimmed ∧
      (OrdTree.node (tops.map childOf)).leafCount = F.card ∧
      ∀ t ∈ Tset,
        ∃ idx : (x : Fin h → ℕ) →
            x ∈ (F.filter fun y => tupleTop y = t).image tupleInit →
            Fin (childOf t).leaves.length,
          ∀ (p : ℕ) (x : Fin h → ℕ)
            (hx : x ∈ (F.filter fun y => tupleTop y = t).image tupleInit)
            (y : Fin h → ℕ)
            (hy : y ∈ (F.filter fun y => tupleTop y = t).image tupleInit),
            (tupleEqAbove p x y →
              tupleEqAbove p (childOf t).leaves[idx x hx] (childOf t).leaves[idx y hy]) ∧
            (tupleLtAbove p x y →
              tupleLtAbove p (childOf t).leaves[idx x hx] (childOf t).leaves[idx y hy]) := by
  classical
  intro Tset tops
  let fiber (t : ℕ) : Finset (Fin h → ℕ) := (F.filter fun x => tupleTop x = t).image tupleInit
  have hfiber_ne : ∀ t ∈ Tset, (fiber t).Nonempty := fun t ht => by
    obtain ⟨x, hxF, hxt⟩ := mem_image.mp ht
    exact ⟨tupleInit x, mem_image.mpr ⟨x, mem_filter.mpr ⟨hxF, hxt⟩, rfl⟩⟩
  have hfiber_card : ∀ t : ℕ, (fiber t).card = (F.filter fun x => tupleTop x = t).card := fun t =>
    card_image_of_injOn fun x hx y hy hxy => by
      rw [snocNat_init_top x, snocNat_init_top y, hxy, (mem_filter.mp hx).2, (mem_filter.mp hy).2]
  have hex_child : ∀ t : ℕ, ∃ S : OrdTree h,
      (t ∈ Tset → S.WellTrimmed ∧ S.leafCount = (fiber t).card ∧
        ∃ idx : (x : Fin h → ℕ) → x ∈ fiber t → Fin S.leaves.length,
          ∀ (p : ℕ) (x : Fin h → ℕ) (hx : x ∈ fiber t) (y : Fin h → ℕ) (hy : y ∈ fiber t),
            (tupleEqAbove p x y → tupleEqAbove p S.leaves[idx x hx] S.leaves[idx y hy]) ∧
            (tupleLtAbove p x y → tupleLtAbove p S.leaves[idx x hx] S.leaves[idx y hy])) := by
    intro t
    by_cases ht : t ∈ Tset
    · obtain ⟨S, hwt, hcnt, idx, hidx⟩ := ih (fiber t) (hfiber_ne t ht)
      exact ⟨S, fun _ => ⟨hwt, hcnt, idx, hidx⟩⟩
    · exact ⟨OrdTree.emptyTree h, fun hh => absurd hh ht⟩
  choose childOf hchild using hex_child
  have htops_mem : ∀ t : ℕ, t ∈ tops ↔ t ∈ Tset := fun t => mem_sort (· ≤ ·)
  have htops_nd : tops.Nodup := Tset.sort_nodup (· ≤ ·)
  refine ⟨childOf, fun c hc => ?_, ?_, fun t ht => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have htT : t ∈ Tset := (htops_mem t).mp ht
    obtain ⟨hwt_t, hcnt_t, _⟩ := hchild t htT
    exact ⟨hcnt_t ▸ (hfiber_ne t htT).card_pos, hwt_t⟩
  · change ((tops.map childOf).map OrdTree.leafCount).sum = F.card
    simp only [List.map_map]
    have hsum_eq : (tops.map (OrdTree.leafCount ∘ childOf)).sum =
        (tops.map fun t => (F.filter fun x => tupleTop x = t).card).sum := by
      congr 1
      refine List.map_congr_left fun t ht => ?_
      obtain ⟨_, hcnt_t, _⟩ := hchild t ((htops_mem t).mp ht)
      rw [Function.comp_apply, hcnt_t, hfiber_card t]
    have hto : tops.toFinset = Tset := by
      ext t
      rw [List.mem_toFinset, htops_mem]
    rw [hsum_eq, ← List.sum_toFinset _ htops_nd, hto]
    exact (card_eq_sum_card_fiberwise fun x hx => mem_image_of_mem tupleTop hx).symm
  · obtain ⟨_, _, hres⟩ := hchild t ht
    exact hres

private theorem sort_nat_pairwise_lt (Tset : Finset ℕ) :
    (Tset.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := pairwise_sort Tset (· ≤ ·)
  have hnd := Tset.sort_nodup (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle ⊢
  exact fun i j hi hj hij => lt_of_le_of_ne (hle i j hi hj hij)
    (fun heq => ne_of_lt hij ((List.Nodup.getElem_inj_iff hnd).mp heq))

private theorem exists_tree_of_tuples_succ_pos {h : ℕ} (F : Finset (Fin (h + 1) → ℕ))
    (childOf : ℕ → OrdTree h)
    (idxOf : ∀ t ∈ F.image tupleTop,
      (x : Fin h → ℕ) → x ∈ (F.filter fun y => tupleTop y = t).image tupleInit →
        Fin (childOf t).leaves.length) :
    let tops : List ℕ := (F.image tupleTop).sort (· ≤ ·)
    let S : OrdTree (h + 1) := .node (tops.map childOf)
    ∀ (x : Fin (h + 1) → ℕ) (hx : x ∈ F),
      ∃ (k : Fin tops.length) (pos : Fin S.leaves.length) (hk : tops[k] = tupleTop x)
        (r : Fin (childOf tops[k]).leaves.length),
        r = idxOf tops[k] ((mem_sort (· ≤ ·)).mp (List.getElem_mem k.isLt))
          (tupleInit x) (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hk.symm⟩, rfl⟩) ∧
        S.leaves[pos] = OrdTree.snocNat (childOf tops[k]).leaves[r] k.val := by
  intro tops S x hx
  have htops_mem : ∀ t : ℕ, t ∈ tops ↔ t ∈ F.image tupleTop := fun t => mem_sort (· ≤ ·)
  obtain ⟨k_val, hk_lt, hk_eq⟩ :=
    List.mem_iff_getElem.mp ((htops_mem _).mpr (mem_image_of_mem tupleTop hx))
  let k : Fin tops.length := ⟨k_val, hk_lt⟩
  let r := idxOf tops[k] ((htops_mem _).mp (List.getElem_mem k.isLt))
    (tupleInit x) (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hk_eq.symm⟩, rfl⟩)
  have hcs_len : k.val < (tops.map childOf).length := by
    simp only [List.length_map]
    exact k.isLt
  have hcs_eq : (tops.map childOf)[k.val]'hcs_len = childOf tops[k] := by
    simp only [List.getElem_map, Fin.getElem_fin]
  obtain ⟨pos, hpos⟩ := OrdTree.node_leaves_index (tops.map childOf) ⟨k.val, hcs_len⟩
    (r.cast (congrArg (fun T => T.leaves.length) hcs_eq.symm))
  exact ⟨k, pos, hk_eq, r, rfl,
    by simpa only [S, hcs_eq, Fin.getElem_fin, Fin.val_cast] using hpos⟩

private theorem exists_tree_of_tuples_succ_idx {h : ℕ} (F : Finset (Fin (h + 1) → ℕ))
    (childOf : ℕ → OrdTree h)
    (hchild : ∀ t ∈ F.image tupleTop,
      ∃ idx : (x : Fin h → ℕ) →
          x ∈ (F.filter fun y => tupleTop y = t).image tupleInit →
          Fin (childOf t).leaves.length,
        ∀ (p : ℕ) (x : Fin h → ℕ)
          (hx : x ∈ (F.filter fun y => tupleTop y = t).image tupleInit)
          (y : Fin h → ℕ)
          (hy : y ∈ (F.filter fun y => tupleTop y = t).image tupleInit),
          (tupleEqAbove p x y →
            tupleEqAbove p (childOf t).leaves[idx x hx] (childOf t).leaves[idx y hy]) ∧
          (tupleLtAbove p x y →
            tupleLtAbove p (childOf t).leaves[idx x hx] (childOf t).leaves[idx y hy])) :
    let S : OrdTree (h + 1) := .node (((F.image tupleTop).sort (· ≤ ·)).map childOf)
    ∃ idx : (x : Fin (h + 1) → ℕ) → x ∈ F → Fin S.leaves.length,
      ∀ (p : ℕ) (x : Fin (h + 1) → ℕ) (hx : x ∈ F) (y : Fin (h + 1) → ℕ) (hy : y ∈ F),
        (tupleEqAbove p x y → tupleEqAbove p S.leaves[idx x hx] S.leaves[idx y hy]) ∧
        (tupleLtAbove p x y → tupleLtAbove p S.leaves[idx x hx] S.leaves[idx y hy]) := by
  classical
  let Tset : Finset ℕ := F.image tupleTop
  let tops : List ℕ := Tset.sort (· ≤ ·)
  let S : OrdTree (h + 1) := .node (tops.map childOf)
  have htops_mem : ∀ t : ℕ, t ∈ tops ↔ t ∈ Tset := fun t => mem_sort (· ≤ ·)
  have htops_nd : tops.Nodup := Tset.sort_nodup (· ≤ ·)
  have htops_pw : tops.Pairwise (· < ·) := sort_nat_pairwise_lt Tset
  choose idxOf hidxOf using hchild
  choose kOf posOf hk_eq rOf hr_eq hpos_eq using exists_tree_of_tuples_succ_pos F childOf idxOf
  refine ⟨posOf, fun p x hx y hy => ?_⟩
  rw [hpos_eq x hx, hpos_eq y hy]
  have htop_inj : ∀ a b : Fin tops.length, tops[a] = tops[b] → a = b :=
    fun a b hab => Fin.ext ((List.Nodup.getElem_inj_iff htops_nd).mp hab)
  have htop_mono : ∀ a b : Fin tops.length, tops[a] < tops[b] → a.val < b.val := fun a b hab => by
    by_contra hge
    rcases lt_or_eq_of_le (not_lt.mp hge) with hba | hba
    · exact not_lt_of_gt hab
        ((List.pairwise_iff_getElem.mp htops_pw) b.val a.val b.isLt a.isLt hba)
    · exact ne_of_lt hab (congrArg (fun i : Fin tops.length => tops[i]) (Fin.ext hba.symm))
  have hsub_both : tupleTop x = tupleTop y →
      (tupleEqAbove p (tupleInit x) (tupleInit y) →
        tupleEqAbove p (childOf tops[kOf x hx]).leaves[rOf x hx]
          (childOf tops[kOf y hy]).leaves[rOf y hy]) ∧
      (tupleLtAbove p (tupleInit x) (tupleInit y) →
        tupleLtAbove p (childOf tops[kOf x hx]).leaves[rOf x hx]
          (childOf tops[kOf y hy]).leaves[rOf y hy]) := by
    intro heq
    have hk := htop_inj _ _ ((hk_eq x hx).trans (heq.trans (hk_eq y hy).symm))
    have haux : ∀ (k₁ k₂ : Fin tops.length) (hk1 : tops[k₁] = tupleTop x)
        (hk2 : tops[k₂] = tupleTop y)
        (r₁ : Fin (childOf tops[k₁]).leaves.length) (r₂ : Fin (childOf tops[k₂]).leaves.length),
        k₁ = k₂ →
        r₁ = idxOf tops[k₁] ((htops_mem _).mp (List.getElem_mem k₁.isLt))
          (tupleInit x) (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hk1.symm⟩, rfl⟩) →
        r₂ = idxOf tops[k₂] ((htops_mem _).mp (List.getElem_mem k₂.isLt))
          (tupleInit y) (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hk2.symm⟩, rfl⟩) →
        (tupleEqAbove p (tupleInit x) (tupleInit y) →
          tupleEqAbove p (childOf tops[k₁]).leaves[r₁] (childOf tops[k₂]).leaves[r₂]) ∧
        (tupleLtAbove p (tupleInit x) (tupleInit y) →
          tupleLtAbove p (childOf tops[k₁]).leaves[r₁] (childOf tops[k₂]).leaves[r₂]) := by
      rintro k₁ _ hk1 hk2 r₁ r₂ rfl rfl rfl
      exact hidxOf tops[k₁] ((htops_mem _).mp (List.getElem_mem k₁.isLt)) p
        (tupleInit x) (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hk1.symm⟩, rfl⟩)
        (tupleInit y) (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hk2.symm⟩, rfl⟩)
    exact haux (kOf x hx) (kOf y hy) (hk_eq x hx) (hk_eq y hy)
      (rOf x hx) (rOf y hy) hk (hr_eq x hx) (hr_eq y hy)
  have hboth := OrdTree.snocNat_tupleEq_and_lt p
    (x := tupleInit x) (y := tupleInit y) (a := tupleTop x) (b := tupleTop y)
    (x' := (childOf tops[kOf x hx]).leaves[rOf x hx])
    (y' := (childOf tops[kOf y hy]).leaves[rOf y hy])
    (a' := (kOf x hx).val) (b' := (kOf y hy).val)
    (fun heq =>
      congrArg Fin.val (htop_inj _ _ ((hk_eq x hx).trans (heq.trans (hk_eq y hy).symm))))
    (fun hlt => htop_mono _ _ ((hk_eq x hx).symm ▸ (hk_eq y hy).symm ▸ hlt))
    (fun heq => (hsub_both heq).1) (fun heq => (hsub_both heq).2)
  exact ⟨fun hEq => hboth.1 (snocNat_init_top x ▸ snocNat_init_top y ▸ hEq),
    fun hLt => hboth.2 (snocNat_init_top x ▸ snocNat_init_top y ▸ hLt)⟩

private theorem exists_tree_of_tuples :
    ∀ (h : ℕ) (F : Finset (Fin h → ℕ)), F.Nonempty →
      ∃ S : OrdTree h, S.WellTrimmed ∧ S.leafCount = F.card ∧
        ∃ idx : (x : Fin h → ℕ) → x ∈ F → Fin S.leaves.length,
          ∀ (p : ℕ) (x : Fin h → ℕ) (hx : x ∈ F) (y : Fin h → ℕ) (hy : y ∈ F),
            (tupleEqAbove p x y → tupleEqAbove p S.leaves[idx x hx] S.leaves[idx y hy]) ∧
            (tupleLtAbove p x y → tupleLtAbove p S.leaves[idx x hx] S.leaves[idx y hy]) := by
  classical
  intro h
  induction h with
  | zero =>
    intro F ⟨x₀, hx₀⟩
    have hcard : F.card = 1 := by
      have hFeq : F = {x₀} := by
        ext x
        simp only [mem_singleton]
        exact ⟨fun _ => funext fun i => i.elim0, fun h => h ▸ hx₀⟩
      rw [hFeq, card_singleton]
    refine ⟨.leaf, trivial, hcard.symm, fun _ _ => ⟨0, Nat.zero_lt_one⟩,
      fun _ _ _ _ _ => ⟨fun _ i => i.elim0, fun ⟨i, _⟩ => i.elim0⟩⟩
  | succ h ih =>
    intro F _
    obtain ⟨childOf, hwt, hcnt, hchild⟩ := exists_tree_of_tuples_step F ih
    obtain ⟨idx, hidx⟩ := exists_tree_of_tuples_succ_idx F childOf hchild
    exact ⟨_, hwt, hcnt, idx, hidx⟩

private theorem treeProgressMeasure_of_smallProgressMeasure {V : Type*} [Fintype V]
    (G : ParityGame V) {h : ℕ} {T : OrdTree h} (hUniv : IsUniversalTree (Fintype.card V) h T)
    {μ₀ : SmallMeasure V h} {v : V} (hμ₀ : G.IsSmallProgressMeasure h μ₀) (hv₀ : (μ₀ v).isSome) :
    ∃ μ : TreeMeasure V T, G.IsTreeProgressMeasure T μ ∧ (μ v).val < T.leaves.length := by
  classical
  let W : Finset V := univ.filter fun u : V => (μ₀ u).isSome
  have hvW : v ∈ W := mem_filter.mpr ⟨mem_univ v, hv₀⟩
  let valOf (u : V) : Fin h → ℕ :=
    match μ₀ u with
    | some f => fun i => (f i).val
    | none => fun _ => 0
  have hvalAt_eq : ∀ u ∈ W, μ₀.valAt u = some (valOf u) := by
    intro u hu
    have hs := (mem_filter.mp hu).2
    cases hmu : μ₀ u with
    | none => simp only [hmu, Option.isSome_none, Bool.false_eq_true] at hs
    | some f => simp only [SmallMeasure.valAt, valOf, hmu, Option.map_some]
  have hvalAt_none : ∀ u ∉ W, μ₀.valAt u = none := by
    intro u hu
    have hns : ¬ (μ₀ u).isSome := fun hs => hu (mem_filter.mpr ⟨mem_univ u, hs⟩)
    have hnone : μ₀ u = none := Option.not_isSome_iff_eq_none.mp hns
    simp only [SmallMeasure.valAt, hnone, Option.map_none]
  let F : Finset (Fin h → ℕ) := W.image valOf
  obtain ⟨S, hS_wt, hS_cnt, idx, hidx⟩ :=
    exists_tree_of_tuples h F ⟨valOf v, mem_image_of_mem valOf hvW⟩
  have hS_le : S.leafCount ≤ Fintype.card V :=
    hS_cnt ▸ le_trans card_image_le (card_le_univ W)
  obtain ⟨g, hg⟩ := (hUniv S hS_wt hS_le).exists_leaf_map
  let μ : TreeMeasure V T := fun u =>
    if hu : u ∈ W then
      ⟨(g (idx (valOf u) (mem_image_of_mem valOf hu))).val, Nat.lt_succ_of_lt (g _).isLt⟩
    else ⟨T.leaves.length, Nat.lt_succ_self _⟩
  have hpres : ∀ (p : ℕ) (u w : V),
      ProgStep p (μ₀.valAt u) (μ₀.valAt w) →
      ProgStep p (T.decodeVal (μ u)) (T.decodeVal (μ w)) := by
    intro p u w hps
    by_cases hu : u ∈ W
    · by_cases hw : w ∈ W
      · rw [hvalAt_eq u hu, hvalAt_eq w hw] at hps
        simp only [OrdTree.decodeVal, μ, hu, hw, ↓reduceDIte, Fin.isLt]
        have h1 := hidx p (valOf w) (mem_image_of_mem valOf hw)
          (valOf u) (mem_image_of_mem valOf hu)
        have h2 := hg p (idx (valOf w) (mem_image_of_mem valOf hw))
          (idx (valOf u) (mem_image_of_mem valOf hu))
        dsimp only [ProgStep] at hps ⊢
        split_ifs at hps ⊢
        · rcases hps with hEq | hLt
          · exact Or.inl (h2.1 (h1.1 hEq))
          · exact Or.inr (h2.2 (h1.2 hLt))
        · exact h2.2 (h1.2 hps)
      · rw [hvalAt_eq u hu, hvalAt_none w hw] at hps
        exact hps.elim
    · simp only [OrdTree.decodeVal, μ, hu, ↓reduceDIte, Nat.lt_irrefl]
      trivial
  refine ⟨μ, fun u => ?_, ?_⟩
  · have hu := hμ₀.2 u
    split_ifs at hu ⊢
    · obtain ⟨w, hadj, hps⟩ := hu
      exact ⟨w, hadj, hpres (G.prio u) u w hps⟩
    · intro w hadj
      exact hpres (G.prio u) u w (hu w hadj)
  · simp only [μ, hvW, ↓reduceDIte]
    exact (g _).isLt

/-- Universal-tree progress-measure completeness theorem
([JurdzinskiLazic2017], [CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]). -/
theorem mem_winEven_iff_treeProgressMeasure {V : Type*} [Fintype V] (G : ParityGame V)
    {h : ℕ} (hPrio : ∀ u : V, G.prio u < 2 * h) {T : OrdTree h}
    (hUniv : IsUniversalTree (Fintype.card V) h T) (v : V) :
    v ∈ G.winEven ↔
      ∃ μ : TreeMeasure V T, G.IsTreeProgressMeasure T μ ∧ (μ v).val < T.leaves.length := by
  constructor
  · intro hv
    obtain ⟨μ₀, hμ₀, hv₀⟩ := (G.mem_winEven_iff_smallProgressMeasure hPrio v).mp hv
    exact G.treeProgressMeasure_of_smallProgressMeasure hUniv hμ₀ hv₀
  · rintro ⟨μ, hμ, hv⟩
    exact G.winEven_of_treeProgressMeasure hμ hv

/-- Out-degree of vertex `u` in a finite parity game. -/
@[expose] def outDeg {V : Type*} [Fintype V] (G : ParityGame V) [DecidableRel G.adj] (u : V) : ℕ :=
  (univ.filter fun v : V => G.adj u v).card

/-- Total number of directed edges `∑ u, G.outDeg u` in `G`. -/
@[expose] def edgeCount {V : Type*} [Fintype V] (G : ParityGame V) [DecidableRel G.adj] : ℕ :=
  ∑ u : V, G.outDeg u

/-- Least `a : Fin (T.leaves.length + 1)` obeying `ProgStep p (T.decodeVal a) (T.decodeVal b)`. -/
@[expose] def liftEdge {h : ℕ} (T : OrdTree h) (p : ℕ)
    (b : Fin (T.leaves.length + 1)) : Fin (T.leaves.length + 1) :=
  match (List.finRange T.leaves.length).find? fun a =>
      progStepBool p (some T.leaves[a]) (T.decodeVal b) with
  | some a => ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
  | none => ⟨T.leaves.length, Nat.lt_succ_self T.leaves.length⟩

/-- Single-vertex Bellman/Jurdziński target update on `T` at vertex `u` (`100%` choice-free). -/
@[expose] def targetVal {V : Type*} [Fintype V] (G : ParityGame V) [DecidableRel G.adj]
    {h : ℕ} (T : OrdTree h) (μ : TreeMeasure V T) (u : V) : Fin (T.leaves.length + 1) :=
  let nbrs := univ.filter fun v : V => G.adj u v
  have hne : nbrs.Nonempty := (G.sinkFree u).imp fun v hv => mem_filter.mpr ⟨mem_univ v, hv⟩
  if G.owner u = true then
    nbrs.inf' hne fun v => liftEdge T (G.prio u) (μ v)
  else
    nbrs.sup' hne fun v => liftEdge T (G.prio u) (μ v)

private theorem potential_lt_of_update {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (μ : V → Fin (n + 1)) {u : V} {x : Fin (n + 1)} (hlt : μ u < x) :
    (∑ w : V, (n - (Function.update μ u x w).val)) < ∑ w : V, (n - (μ w).val) := by
  refine sum_lt_sum (fun w _ => ?_) ⟨u, mem_univ u, ?_⟩
  · by_cases hwu : w = u
    · subst hwu
      rw [Function.update_self]
      exact Nat.sub_le_sub_left (Nat.le_of_lt hlt) n
    · rw [Function.update_of_ne hwu]
  · rw [Function.update_self]
    have hx : x.val ≤ n := Nat.lt_succ_iff.mp x.isLt
    have hltv : (μ u).val < x.val := hlt
    omega

/-- Computable monotone value-iteration loop returning the least valid `T`-progress measure above
`μ` and the exact trace of lifted vertices. -/
@[expose] def treeValueIterFrom {V : Type*} [Fintype V] [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {h : ℕ} (T : OrdTree h) (vList : List V)
    (μ : TreeMeasure V T) : TreeMeasure V T × List V :=
  match _hfind : vList.find? fun u => decide (μ u < G.targetVal T μ u) with
  | none => (μ, [])
  | some u =>
    let res := G.treeValueIterFrom T vList (Function.update μ u (G.targetVal T μ u))
    (res.1, u :: res.2)
termination_by ∑ w : V, (T.leaves.length - (μ w).val)
decreasing_by
  have hdec : decide (μ u < G.targetVal T μ u) = true :=
    List.find?_some (p := fun u => decide (μ u < G.targetVal T μ u)) _hfind
  exact potential_lt_of_update μ (of_decide_eq_true hdec)

/-- Deterministic choice-free universal-tree value-iteration solver ([JurdzinskiLazic2017]). -/
@[expose] def treeValueIter {V : Type*} [Fintype V] [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {h : ℕ} (T : OrdTree h) (vList : List V) : TreeMeasure V T × List V :=
  G.treeValueIterFrom T vList fun _ => ⟨0, Nat.zero_lt_succ T.leaves.length⟩

private theorem leaves_tupleLtAbove_of_lt {h : ℕ} (T : OrdTree h)
    {i j : Fin T.leaves.length} (hij : i < j) :
    tupleLtAbove 0 T.leaves[i] T.leaves[j] :=
  (List.pairwise_iff_getElem.mp T.leaves_length_and_sorted.2) i.val j.val i.isLt j.isLt hij

private theorem progStep_mono_left {h : ℕ} (T : OrdTree h) (p : ℕ)
    {a₁ a₂ b : Fin (T.leaves.length + 1)} (ha : a₁ ≤ a₂)
    (hstep : ProgStep p (T.decodeVal a₁) (T.decodeVal b)) :
    ProgStep p (T.decodeVal a₂) (T.decodeVal b) := by
  by_cases ha₂ : a₂.val < T.leaves.length
  · have ha₁ : a₁.val < T.leaves.length := lt_of_le_of_lt ha ha₂
    by_cases hb : b.val < T.leaves.length
    · simp only [OrdTree.decodeVal, ha₁, ha₂, hb, ↓reduceDIte] at hstep ⊢
      rcases lt_or_eq_of_le ha with hlt | heq
      · have hord := tupleLeAbove_mono (Nat.zero_le p)
          (Or.inr (leaves_tupleLtAbove_of_lt T (i := ⟨a₁.val, ha₁⟩) (j := ⟨a₂.val, ha₂⟩) hlt))
        dsimp only [ProgStep] at hstep ⊢
        split_ifs at hstep ⊢
        · exact tupleLeAbove_trans hstep hord
        · exact tupleLtAbove_trans_le hstep hord
      · subst heq
        exact hstep
    · simp only [OrdTree.decodeVal, ha₁, hb, ↓reduceDIte] at hstep
      exact hstep.elim
  · simp only [OrdTree.decodeVal, ha₂, ↓reduceDIte]
    trivial

private theorem progStep_anti_right {h : ℕ} (T : OrdTree h) (p : ℕ)
    {a b₁ b₂ : Fin (T.leaves.length + 1)} (hb : b₁ ≤ b₂)
    (hstep : ProgStep p (T.decodeVal a) (T.decodeVal b₂)) :
    ProgStep p (T.decodeVal a) (T.decodeVal b₁) := by
  by_cases ha : a.val < T.leaves.length
  · by_cases hb₂ : b₂.val < T.leaves.length
    · have hb₁ : b₁.val < T.leaves.length := lt_of_le_of_lt hb hb₂
      simp only [OrdTree.decodeVal, ha, hb₁, hb₂, ↓reduceDIte] at hstep ⊢
      rcases lt_or_eq_of_le hb with hlt | heq
      · have hord := tupleLeAbove_mono (Nat.zero_le p)
          (Or.inr (leaves_tupleLtAbove_of_lt T (i := ⟨b₁.val, hb₁⟩) (j := ⟨b₂.val, hb₂⟩) hlt))
        dsimp only [ProgStep] at hstep ⊢
        split_ifs at hstep ⊢
        · exact tupleLeAbove_trans hord hstep
        · exact tupleLeAbove_trans_lt hord hstep
      · subst heq
        exact hstep
    · simp only [OrdTree.decodeVal, ha, hb₂, ↓reduceDIte] at hstep
      exact hstep.elim
  · simp only [OrdTree.decodeVal, ha, ↓reduceDIte]
    trivial

private theorem progStep_liftEdge {h : ℕ} (T : OrdTree h) (p : ℕ)
    (b : Fin (T.leaves.length + 1)) :
    ProgStep p (T.decodeVal (liftEdge T p b)) (T.decodeVal b) := by
  dsimp only [liftEdge]
  cases hf : (List.finRange T.leaves.length).find? fun a =>
      progStepBool p (some T.leaves[a]) (T.decodeVal b) with
  | none =>
    simp only [OrdTree.decodeVal, Nat.lt_irrefl, ↓reduceDIte]
    trivial
  | some a =>
    have hpb := List.find?_some hf
    simp only [OrdTree.decodeVal, a.isLt, ↓reduceDIte]
    exact (progStepBool_eq_true_iff _ _ _).mp hpb

private theorem liftEdge_le_iff {h : ℕ} (T : OrdTree h) (p : ℕ)
    (a b : Fin (T.leaves.length + 1)) :
    liftEdge T p b ≤ a ↔ ProgStep p (T.decodeVal a) (T.decodeVal b) := by
  constructor
  · intro hle
    exact progStep_mono_left T p hle (progStep_liftEdge T p b)
  · intro hps
    dsimp only [liftEdge]
    cases hf : (List.finRange T.leaves.length).find? fun x =>
        progStepBool p (some T.leaves[x]) (T.decodeVal b) with
    | none =>
      by_cases ha : a.val < T.leaves.length
      · have hnone := List.find?_eq_none.mp hf ⟨a.val, ha⟩ (List.mem_finRange _)
        have hda : T.decodeVal a = some (T.leaves[a.val]'ha) := by
          simp only [OrdTree.decodeVal, ha, ↓reduceDIte]
        rw [hda] at hps
        have hpb := (progStepBool_eq_true_iff _ _ _).mpr hps
        simp only [Fin.getElem_fin] at hnone
        exact (hnone hpb).elim
      · change T.leaves.length ≤ a.val
        omega
    | some x =>
      change x.val ≤ a.val
      by_contra hlt
      have ha_lt : a.val < T.leaves.length := lt_of_lt_of_le (not_le.mp hlt) (Nat.le_of_lt x.isLt)
      let aFin : Fin T.leaves.length := ⟨a.val, ha_lt⟩
      have hps' : progStepBool p (some T.leaves[aFin]) (T.decodeVal b) = true := by
        have hda : T.decodeVal a = some T.leaves[aFin] := by
          simp only [OrdTree.decodeVal, ha_lt, ↓reduceDIte, aFin, Fin.getElem_fin]
        rw [hda] at hps
        exact (progStepBool_eq_true_iff _ _ _).mpr hps
      obtain ⟨_, pre, suf, hsplit, hpre⟩ := List.find?_eq_some_iff_append.mp hf
      have ha_mem : aFin ∈ List.finRange T.leaves.length := List.mem_finRange _
      rw [hsplit] at ha_mem
      rcases List.mem_append.mp ha_mem with h1 | h2
      · have hfalse := hpre aFin h1
        rw [hps'] at hfalse
        exact Bool.noConfusion hfalse
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact hlt le_rfl
        · have hpw := List.pairwise_lt_finRange (n := T.leaves.length)
          rw [hsplit, List.pairwise_append] at hpw
          obtain ⟨_, hcons, _⟩ := hpw
          have hxa : x < aFin := (List.pairwise_cons.mp hcons).1 aFin h3
          exact hlt (Nat.le_of_lt hxa)

private theorem liftEdge_mono {h : ℕ} (T : OrdTree h) (p : ℕ)
    {b₁ b₂ : Fin (T.leaves.length + 1)} (hb : b₁ ≤ b₂) :
    liftEdge T p b₁ ≤ liftEdge T p b₂ :=
  (liftEdge_le_iff T p _ b₁).mpr (progStep_anti_right T p hb (progStep_liftEdge T p b₂))

private theorem targetVal_eq_inf' {V : Type*} [Fintype V] (G : ParityGame V) [DecidableRel G.adj]
    {h : ℕ} (T : OrdTree h) (μ : TreeMeasure V T) {u : V} (ho : G.owner u = true)
    (hne : (univ.filter fun v : V => G.adj u v).Nonempty) :
    G.targetVal T μ u =
      (univ.filter fun v : V => G.adj u v).inf' hne fun v => liftEdge T (G.prio u) (μ v) := by
  simp only [targetVal, ho, ↓reduceIte]

private theorem targetVal_eq_sup' {V : Type*} [Fintype V] (G : ParityGame V) [DecidableRel G.adj]
    {h : ℕ} (T : OrdTree h) (μ : TreeMeasure V T) {u : V} (ho : G.owner u ≠ true)
    (hne : (univ.filter fun v : V => G.adj u v).Nonempty) :
    G.targetVal T μ u =
      (univ.filter fun v : V => G.adj u v).sup' hne fun v => liftEdge T (G.prio u) (μ v) := by
  simp only [targetVal, ho]
  rfl

private theorem targetVal_le_iff {V : Type*} [Fintype V] (G : ParityGame V) [DecidableRel G.adj]
    {h : ℕ} (T : OrdTree h) (μ : TreeMeasure V T) (u : V) :
    G.targetVal T μ u ≤ μ u ↔
      if G.owner u = true then
        ∃ v : V, G.adj u v ∧ ProgStep (G.prio u) (T.decodeVal (μ u)) (T.decodeVal (μ v))
      else
        ∀ v : V, G.adj u v → ProgStep (G.prio u) (T.decodeVal (μ u)) (T.decodeVal (μ v)) := by
  have hne : (univ.filter fun v : V => G.adj u v).Nonempty :=
    (G.sinkFree u).imp fun v hv => mem_filter.mpr ⟨mem_univ v, hv⟩
  by_cases ho : G.owner u = true
  · rw [G.targetVal_eq_inf' T μ ho hne, ite_eq_left ho, inf'_le_iff]
    constructor
    · rintro ⟨v, hv, hle⟩
      exact ⟨v, (mem_filter.mp hv).2, (liftEdge_le_iff T (G.prio u) (μ u) (μ v)).mp hle⟩
    · rintro ⟨v, hadj, hps⟩
      exact ⟨v, mem_filter.mpr ⟨mem_univ v, hadj⟩,
        (liftEdge_le_iff T (G.prio u) (μ u) (μ v)).mpr hps⟩
  · rw [G.targetVal_eq_sup' T μ ho hne, ite_eq_right ho, sup'_le_iff]
    constructor
    · intro hle v hadj
      exact (liftEdge_le_iff T (G.prio u) (μ u) (μ v)).mp
        (hle v (mem_filter.mpr ⟨mem_univ v, hadj⟩))
    · intro hps v hv
      exact (liftEdge_le_iff T (G.prio u) (μ u) (μ v)).mpr (hps v (mem_filter.mp hv).2)

private theorem targetVal_mono {V : Type*} [Fintype V] (G : ParityGame V) [DecidableRel G.adj]
    {h : ℕ} (T : OrdTree h) {μ₁ μ₂ : TreeMeasure V T} (hμ : ∀ w, μ₁ w ≤ μ₂ w) (u : V) :
    G.targetVal T μ₁ u ≤ G.targetVal T μ₂ u := by
  have hne : (univ.filter fun v : V => G.adj u v).Nonempty :=
    (G.sinkFree u).imp fun v hv => mem_filter.mpr ⟨mem_univ v, hv⟩
  by_cases ho : G.owner u = true
  · rw [G.targetVal_eq_inf' T μ₁ ho hne, G.targetVal_eq_inf' T μ₂ ho hne]
    exact le_inf' hne _ fun v hv => le_trans (inf'_le _ hv) (liftEdge_mono T (G.prio u) (hμ v))
  · rw [G.targetVal_eq_sup' T μ₁ ho hne, G.targetVal_eq_sup' T μ₂ ho hne]
    exact sup'_le hne _ fun v hv =>
      le_trans (liftEdge_mono T (G.prio u) (hμ v))
        (le_sup' (f := fun v => liftEdge T (G.prio u) (μ₂ v)) hv)

private theorem treeValueIterFrom_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : ParityGame V) [DecidableRel G.adj] {h : ℕ} (T : OrdTree h)
    (vList : List V) (hvList : ∀ u : V, u ∈ vList) :
    ∀ μ : TreeMeasure V T,
      let res := G.treeValueIterFrom T vList μ
      G.IsTreeProgressMeasure T res.1 ∧
      (∀ w : V, μ w ≤ res.1 w) ∧
      (∀ ν : TreeMeasure V T, G.IsTreeProgressMeasure T ν → (∀ w, μ w ≤ ν w) →
        ∀ w, res.1 w ≤ ν w) ∧
      (∀ w : V, res.2.count w ≤ (res.1 w).val - (μ w).val) := by
  intro μ
  induction hpot : ∑ w : V, (T.leaves.length - (μ w).val)
      using Nat.strong_induction_on generalizing μ with
  | _ n ih =>
    rw [treeValueIterFrom]
    cases hf : vList.find? fun u => decide (μ u < G.targetVal T μ u) with
    | none =>
      refine ⟨fun u => (G.targetVal_le_iff T μ u).mp ?_, fun _ => le_rfl,
        fun _ _ hle => hle, fun _ => Nat.zero_le _⟩
      have hnot := List.find?_eq_none.mp hf u (hvList u)
      exact not_lt.mp fun hlt => hnot (decide_eq_true hlt)
    | some u =>
      dsimp only
      have hfb : decide (μ u < G.targetVal T μ u) = true :=
        List.find?_some (p := fun u => decide (μ u < G.targetVal T μ u)) hf
      have hlt : μ u < G.targetVal T μ u := of_decide_eq_true hfb
      let μ' := Function.update μ u (G.targetVal T μ u)
      have hdec : ∑ w : V, (T.leaves.length - (μ' w).val) < n :=
        hpot ▸ potential_lt_of_update μ hlt
      obtain ⟨hpm, hge, hmin, hcnt⟩ := ih _ hdec μ' rfl
      refine ⟨hpm, fun w => ?_, fun ν hν hle => ?_, fun w => ?_⟩
      · refine le_trans ?_ (hge w)
        dsimp only [μ']
        by_cases hwu : w = u
        · subst hwu
          rw [Function.update_self]
          exact Nat.le_of_lt hlt
        · rw [Function.update_of_ne hwu]
      · refine hmin ν hν fun w => ?_
        dsimp only [μ']
        by_cases hwu : w = u
        · subst hwu
          rw [Function.update_self]
          exact le_trans (G.targetVal_mono T hle w) ((G.targetVal_le_iff T ν w).mpr (hν w))
        · rw [Function.update_of_ne hwu]
          exact hle w
      · have hcw := hcnt w
        by_cases hwu : w = u
        · subst hwu
          rw [List.count_cons_self]
          have h1 : (μ w).val < (μ' w).val := by
            dsimp only [μ']
            rw [Function.update_self]
            exact hlt
          have h2 : (μ' w).val ≤ ((G.treeValueIterFrom T vList μ').1 w).val := hge w
          dsimp only [μ'] at h1 h2 hcw
          omega
        · rw [List.count_cons_of_ne (Ne.symm hwu)]
          simpa only [μ', Function.update_of_ne hwu] using hcw

private theorem list_sum_map_eq_sum_count {V : Type*} [Fintype V] [DecidableEq V]
    (L : List V) (f : V → ℕ) :
    (L.map f).sum = ∑ w : V, L.count w * f w := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hpt : ∀ w : V, (a :: rest).count w * f w =
        rest.count w * f w + (if w = a then f w else 0) := by
      intro w
      by_cases hwa : w = a
      · subst hwa
        simp only [List.count_cons_self, ↓reduceIte, Nat.add_mul, Nat.one_mul]
      · simp only [List.count_cons_of_ne (Ne.symm hwa), hwa, ↓reduceIte, add_zero]
    simp_rw [hpt]
    rw [sum_add_distrib, sum_ite_eq' univ a, ite_eq_left (mem_univ a), Nat.add_comm]

/-- Exact correctness and combinatorial lifted-vertex out-degree sum bound
`(res.2.map G.outDeg).sum ≤ G.edgeCount * T.leafCount` for universal-tree value iteration
([JurdzinskiLazic2017]) — bounding the out-degree sum along the lifting trace `res.2`, not literal
scan steps in `treeValueIterFrom`/`liftEdge` nor a `WordRAM`/`MultiTapeTM` runtime bound. -/
theorem treeValueIter_correct_and_edgeWork {V : Type*} [Fintype V] [DecidableEq V]
    (G : ParityGame V) [DecidableRel G.adj] {h : ℕ} (hPrio : ∀ u : V, G.prio u < 2 * h)
    {T : OrdTree h} (hUniv : IsUniversalTree (Fintype.card V) h T)
    (vList : List V) (hvList : ∀ u : V, u ∈ vList) :
    let res := G.treeValueIter T vList
    G.IsTreeProgressMeasure T res.1 ∧
    (∀ v : V, (res.1 v).val < T.leaves.length ↔ v ∈ G.winEven) ∧
    res.2.length ≤ Fintype.card V * T.leafCount ∧
    (res.2.map G.outDeg).sum ≤ G.edgeCount * T.leafCount := by
  let μ₀ : TreeMeasure V T := fun _ => ⟨0, Nat.zero_lt_succ T.leaves.length⟩
  obtain ⟨hpm, _, hmin, hcnt⟩ := G.treeValueIterFrom_spec T vList hvList μ₀
  have hlen_eq : T.leaves.length = T.leafCount := T.leaves_length_and_sorted.1
  have hcnt_le : ∀ w : V, (G.treeValueIter T vList).2.count w ≤ T.leafCount := fun w => by
    have h1 :
        (G.treeValueIter T vList).2.count w ≤ ((G.treeValueIter T vList).1 w).val - 0 := hcnt w
    have h2 : ((G.treeValueIter T vList).1 w).val ≤ T.leaves.length :=
      Nat.lt_succ_iff.mp ((G.treeValueIter T vList).1 w).isLt
    omega
  refine ⟨hpm, fun v => ?_, ?_, ?_⟩
  · constructor
    · intro hv
      exact (G.mem_winEven_iff_treeProgressMeasure hPrio hUniv v).mpr ⟨_, hpm, hv⟩
    · intro hv
      obtain ⟨ν, hν, hvν⟩ := (G.mem_winEven_iff_treeProgressMeasure hPrio hUniv v).mp hv
      have hle := hmin ν hν (fun _ => Nat.zero_le _) v
      exact lt_of_le_of_lt hle hvν
  · have hlen : (G.treeValueIter T vList).2.length =
        ∑ w : V, (G.treeValueIter T vList).2.count w := by
      have := list_sum_map_eq_sum_count (G.treeValueIter T vList).2 (fun _ => 1)
      simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_one]
        using this
    rw [hlen]
    calc ∑ w : V, (G.treeValueIter T vList).2.count w
        ≤ ∑ _w : V, T.leafCount := sum_le_sum fun w _ => hcnt_le w
      _ = Fintype.card V * T.leafCount := by
          simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
  · rw [list_sum_map_eq_sum_count]
    calc ∑ w : V, (G.treeValueIter T vList).2.count w * G.outDeg w
        ≤ ∑ w : V, T.leafCount * G.outDeg w :=
          sum_le_sum fun w _ => Nat.mul_le_mul_right _ (hcnt_le w)
      _ = T.leafCount * ∑ w : V, G.outDeg w := (mul_sum univ _ _).symm
      _ = G.edgeCount * T.leafCount := Nat.mul_comm _ _

end ParityGame

/-! ### Part 3: Jurdziński–Lazić succinct balanced `(n, h)`-universal tree and quasipoly solver -/

/-- Jurdziński–Lazić succinct balanced `(n, h)`-universal tree via 3-way median splitting
([JurdzinskiLazic2017]). -/
@[expose] def jlTree : (n h : ℕ) → OrdTree h
  | _, 0 => .leaf
  | 0, _ + 1 => .node []
  | n + 1, h + 1 =>
    let csL := match jlTree ((n + 1) / 2) (h + 1) with | .node cs => cs
    let csR := match jlTree (n - (n + 1) / 2) (h + 1) with | .node cs => cs
    .node (csL ++ [jlTree (n + 1) h] ++ csR)
termination_by n h => (h, n)

private theorem jlTree_leafCount_zero_succ (h : ℕ) : (jlTree 0 (h + 1)).leafCount = 0 := by
  rw [jlTree]
  rfl

private theorem jlTree_leafCount_succ (n h : ℕ) :
    (jlTree (n + 1) (h + 1)).leafCount =
      (jlTree ((n + 1) / 2) (h + 1)).leafCount +
      (jlTree (n + 1) h).leafCount +
      (jlTree (n - (n + 1) / 2) (h + 1)).leafCount := by
  rw [jlTree]
  let csL : List (OrdTree h) := jlTree ((n + 1) / 2) (h + 1)
  let csR : List (OrdTree h) := jlTree (n - (n + 1) / 2) (h + 1)
  change ((csL ++ [jlTree (n + 1) h] ++ csR).map OrdTree.leafCount).sum =
    (csL.map OrdTree.leafCount).sum + (jlTree (n + 1) h).leafCount +
    (csR.map OrdTree.leafCount).sum
  simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]

private theorem jlTree_leafCount_pos {n : ℕ} (hn : 1 ≤ n) (h : ℕ) :
    0 < (jlTree n h).leafCount := by
  induction h with
  | zero =>
    rw [jlTree]
    exact Nat.zero_lt_one
  | succ h ih =>
    cases n with
    | zero => omega
    | succ m =>
      rw [jlTree_leafCount_succ]
      omega

private theorem exists_median_split {h : ℕ} (cs : List (OrdTree h)) (t : ℕ)
    (ht : t < (cs.map OrdTree.leafCount).sum) :
    ∃ m : Fin cs.length,
      ((cs.take m.val).map OrdTree.leafCount).sum ≤ t ∧
      t < ((cs.take (m.val + 1)).map OrdTree.leafCount).sum := by
  induction cs generalizing t with
  | nil => simp at ht
  | cons c rest ih =>
    by_cases hc : t < c.leafCount
    · refine ⟨⟨0, Nat.zero_lt_succ _⟩, by simp, ?_⟩
      simpa only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero] using hc
    · have ht' : t - c.leafCount < (rest.map OrdTree.leafCount).sum := by
        simp only [List.map_cons, List.sum_cons] at ht
        omega
      obtain ⟨m, hm1, hm2⟩ := ih (t - c.leafCount) ht'
      refine ⟨⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        omega
      · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        omega

private theorem eq_nil_of_wellTrimmed_leafCount_zero {h : ℕ} {S : OrdTree (h + 1)}
    (hwt : S.WellTrimmed) (hcnt : S.leafCount ≤ 0) : S = .node [] := by
  let cs : List (OrdTree h) := S
  change cs = []
  cases hcs : cs with
  | nil => rfl
  | cons c _ =>
    have hc_mem : c ∈ cs := by
      rw [hcs]
      exact List.mem_cons_self
    have hpos := (hwt c hc_mem).1
    change (cs.map OrdTree.leafCount).sum ≤ 0 at hcnt
    rw [hcs, List.map_cons, List.sum_cons] at hcnt
    omega

private theorem jlTree_embeds_left {h : ℕ} {cs csL csR : List (OrdTree h)} {mid : OrdTree h}
    (hEmbL : (OrdTree.node cs).Embeds (.node csL)) :
    (OrdTree.node cs).Embeds (.node (csL ++ [mid] ++ csR)) := by
  cases hEmbL with
  | node fL hfL_mono hfL_sub =>
    have hfL_lt : ∀ i : Fin cs.length, (fL i).val < (csL ++ [mid] ++ csR).length := fun i => by
      have hi : (fL i).val < csL.length := (fL i).isLt
      simp only [List.length_append]
      omega
    refine .node (fun i => ⟨(fL i).val, hfL_lt i⟩) (fun _ _ hij => hfL_mono hij) (fun i => ?_)
    have hget : (csL ++ [mid] ++ csR)[(fL i).val]'(hfL_lt i) = csL[fL i] := by
      have hlt1 : (fL i).val < (csL ++ [mid]).length := by
        have hi : (fL i).val < csL.length := (fL i).isLt
        simp only [List.length_append]
        omega
      rw [List.getElem_append_left hlt1, List.getElem_append_left (fL i).isLt]
      rfl
    simp only [Fin.getElem_fin, hget]
    exact hfL_sub i

private def threeWayMap {h : ℕ} {cs csL csR : List (OrdTree h)} {mid : OrdTree h}
    (m : Fin cs.length)
    (fL : Fin (cs.take m.val).length → Fin csL.length)
    (fR : Fin (cs.drop (m.val + 1)).length → Fin csR.length) :
    Fin cs.length → Fin (csL ++ [mid] ++ csR).length := fun i =>
  if hiL : i.val < m.val then
    let idx := fL ⟨i.val, by
      rw [List.length_take_of_le (Nat.le_of_lt m.isLt)]
      exact hiL⟩
    ⟨idx.val, by
      have := idx.isLt
      simp only [List.length_append]
      omega⟩
  else if _hiM : i.val = m.val then
    ⟨csL.length, by
      simp only [List.length_append, List.length_singleton]
      omega⟩
  else
    let idx := fR ⟨i.val - (m.val + 1), by
      rw [List.length_drop]
      omega⟩
    ⟨csL.length + 1 + idx.val, by
      have := idx.isLt
      simp only [List.length_append, List.length_singleton]
      omega⟩

private theorem threeWayMap_strictMono {h : ℕ} {cs csL csR : List (OrdTree h)} {mid : OrdTree h}
    (m : Fin cs.length)
    {fL : Fin (cs.take m.val).length → Fin csL.length} (hfL_mono : StrictMono fL)
    {fR : Fin (cs.drop (m.val + 1)).length → Fin csR.length} (hfR_mono : StrictMono fR) :
    StrictMono (threeWayMap (mid := mid) m fL fR) := by
  intro i j hij
  have hpre_len : (cs.take m.val).length = m.val := List.length_take_of_le (Nat.le_of_lt m.isLt)
  have hsuf_len : (cs.drop (m.val + 1)).length = cs.length - (m.val + 1) := List.length_drop
  dsimp only [threeWayMap]
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact hfL_mono hij
  · exact (fL ⟨i.val, hpre_len.symm ▸ h1⟩).isLt
  · have hltL : (fL ⟨i.val, hpre_len.symm ▸ h1⟩).val < csL.length :=
      (fL ⟨i.val, hpre_len.symm ▸ h1⟩).isLt
    change (fL ⟨i.val, hpre_len.symm ▸ h1⟩).val < csL.length + 1 + _
    omega
  · omega
  · omega
  · change csL.length < csL.length + 1 + _
    omega
  · omega
  · omega
  · have hi_r : i.val - (m.val + 1) < (cs.drop (m.val + 1)).length := by omega
    have hj_r : j.val - (m.val + 1) < (cs.drop (m.val + 1)).length := by omega
    have hlt_r : (⟨i.val - (m.val + 1), hi_r⟩ : Fin (cs.drop (m.val + 1)).length) <
        ⟨j.val - (m.val + 1), hj_r⟩ := by
      change i.val - (m.val + 1) < j.val - (m.val + 1)
      omega
    have hmono_r := hfR_mono hlt_r
    change csL.length + 1 + (fR ⟨i.val - (m.val + 1), hi_r⟩).val <
      csL.length + 1 + (fR ⟨j.val - (m.val + 1), hj_r⟩).val
    omega

private theorem jlTree_embeds_three_way {h : ℕ} {cs csL csR : List (OrdTree h)} {mid : OrdTree h}
    (m : Fin cs.length)
    (hEmbL : (OrdTree.node (cs.take m.val)).Embeds (.node csL))
    (hEmbM : cs[m].Embeds mid)
    (hEmbR : (OrdTree.node (cs.drop (m.val + 1))).Embeds (.node csR)) :
    (OrdTree.node cs).Embeds (.node (csL ++ [mid] ++ csR)) := by
  cases hEmbL with
  | node fL hfL_mono hfL_sub =>
    cases hEmbR with
    | node fR hfR_mono hfR_sub =>
      refine .node (threeWayMap m fL fR) (threeWayMap_strictMono m hfL_mono hfR_mono) fun i => ?_
      dsimp only [threeWayMap]
      split_ifs with hiL hiM
      · have hpre_lt : i.val < (cs.take m.val).length := by
          rw [List.length_take_of_le (Nat.le_of_lt m.isLt)]
          exact hiL
        have hsub := hfL_sub ⟨i.val, hpre_lt⟩
        have hpre_get : (cs.take m.val)[i.val]'hpre_lt = cs[i] := List.getElem_take
        simp only [Fin.getElem_fin] at hsub
        rw [hpre_get] at hsub
        have hlt0 : (fL ⟨i.val, hpre_lt⟩).val < csL.length := (fL _).isLt
        have hlt1 : (fL ⟨i.val, hpre_lt⟩).val < (csL ++ [mid]).length := by
          simp only [List.length_append]
          omega
        simp only [Fin.getElem_fin, List.getElem_append_left hlt1, List.getElem_append_left hlt0]
        exact hsub
      · have him : i = m := Fin.ext hiM
        subst him
        have hlt1 : csL.length < (csL ++ [mid]).length := by
          simp only [List.length_append, List.length_singleton]
          omega
        simp only [Fin.getElem_fin, List.getElem_append_left hlt1,
          List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        exact hEmbM
      · have hiR : i.val - (m.val + 1) < (cs.drop (m.val + 1)).length := by
          rw [List.length_drop]
          omega
        have hsub := hfR_sub ⟨i.val - (m.val + 1), hiR⟩
        have hsuf_get : (cs.drop (m.val + 1))[i.val - (m.val + 1)]'hiR = cs[i] := by
          simp only [List.getElem_drop]
          congr 1
          omega
        simp only [Fin.getElem_fin] at hsub
        rw [hsuf_get] at hsub
        have hle1 : (csL ++ [mid]).length ≤
            csL.length + 1 + (fR ⟨i.val - (m.val + 1), hiR⟩).val := by
          simp only [List.length_append, List.length_singleton]
          omega
        have hsub_idx :
            csL.length + 1 + (fR ⟨i.val - (m.val + 1), hiR⟩).val - (csL ++ [mid]).length =
            (fR ⟨i.val - (m.val + 1), hiR⟩).val := by
          simp only [List.length_append, List.length_singleton]
          omega
        simp only [Fin.getElem_fin, List.getElem_append_right hle1, hsub_idx]
        exact hsub

/-- `jlTree n h` is well-trimmed and ordered `(n, h)`-universal for all `n, h : ℕ`
([JurdzinskiLazic2017]). -/
theorem jlTree_isUniversalTree (n h : ℕ) :
    (jlTree n h).WellTrimmed ∧ IsUniversalTree n h (jlTree n h) := by
  induction h generalizing n with
  | zero =>
    refine ⟨?_, fun S _ _ => ?_⟩
    · rw [jlTree]
      trivial
    · cases S
      rw [jlTree]
      exact .leaf
  | succ h ihH =>
    induction n using Nat.strong_induction_on with
    | _ n ihN =>
      cases n with
      | zero =>
        rw [jlTree]
        refine ⟨fun _ h => absurd h List.not_mem_nil, fun S hwt hcnt => ?_⟩
        rw [eq_nil_of_wellTrimmed_leafCount_zero hwt hcnt]
        exact .node Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      | succ n =>
        obtain ⟨hL_wt, hL_univ⟩ := ihN ((n + 1) / 2) (Nat.div_lt_self (Nat.succ_pos n) (by decide))
        obtain ⟨hR_wt, hR_univ⟩ := ihN (n - (n + 1) / 2) (by omega)
        obtain ⟨hM_wt, hM_univ⟩ := ihH (n + 1)
        let csL : List (OrdTree h) := jlTree ((n + 1) / 2) (h + 1)
        let csR : List (OrdTree h) := jlTree (n - (n + 1) / 2) (h + 1)
        let mid : OrdTree h := jlTree (n + 1) h
        rw [show jlTree (n + 1) (h + 1) = .node (csL ++ [mid] ++ csR) by rw [jlTree]]
        refine ⟨fun c hc => ?_, fun S hS_wt hS_cnt => ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with (hcL | rfl) | hcR
          · exact hL_wt c hcL
          · exact ⟨jlTree_leafCount_pos (Nat.succ_pos n) h, hM_wt⟩
          · exact hR_wt c hcR
        · let cs : List (OrdTree h) := S
          change (OrdTree.node cs).Embeds (.node (csL ++ [mid] ++ csR))
          by_cases hsum : (cs.map OrdTree.leafCount).sum ≤ (n + 1) / 2
          · exact jlTree_embeds_left (hL_univ (.node cs) hS_wt hsum)
          · obtain ⟨m, hm1, hm2⟩ := exists_median_split cs ((n + 1) / 2) (not_le.mp hsum)
            have hsuf_cnt : (OrdTree.node (cs.drop (m.val + 1))).leafCount ≤ n - (n + 1) / 2 := by
              have hsum_eq : (cs.map OrdTree.leafCount).sum =
                  ((cs.take (m.val + 1)).map OrdTree.leafCount).sum +
                  ((cs.drop (m.val + 1)).map OrdTree.leafCount).sum := by
                conv_lhs =>
                  rw [← List.take_append_drop (m.val + 1) cs, List.map_append, List.sum_append]
              change ((cs.drop (m.val + 1)).map OrdTree.leafCount).sum ≤ n - (n + 1) / 2
              change (cs.map OrdTree.leafCount).sum ≤ n + 1 at hS_cnt
              omega
            have hmid_cnt : cs[m].leafCount ≤ n + 1 :=
              le_trans (List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem m.isLt))) hS_cnt
            exact jlTree_embeds_three_way m
              (hL_univ (.node (cs.take m.val)) (fun c hc => hS_wt c (List.mem_of_mem_take hc)) hm1)
              (hM_univ cs[m] (hS_wt _ (List.getElem_mem m.isLt)).2 hmid_cnt)
              (hR_univ (.node (cs.drop (m.val + 1)))
                (fun c hc => hS_wt c (List.mem_of_mem_drop hc)) hsuf_cnt)

/-- Sharp binomial upper bound on `jlTree n h` (`n ≥ 1, h ≥ 0`) ([JurdzinskiLazic2017]). -/
theorem jlTree_leafCount_le_choose {n : ℕ} (hn : 1 ≤ n) (h : ℕ) :
    (jlTree n h).leafCount ≤ n * Nat.choose (Nat.log 2 n + h) h := by
  induction h generalizing n with
  | zero =>
    rw [jlTree]
    simp only [OrdTree.leafCount, Nat.add_zero, Nat.choose_zero_right, mul_one]
    exact hn
  | succ h ihH =>
    induction n using Nat.strong_induction_on with
    | _ n ihN =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
      rw [jlTree_leafCount_succ]
      by_cases hm0 : m = 0
      · subst hm0
        have h0 : (0 + 1) / 2 = 0 := rfl
        have h1 : 0 - (0 + 1) / 2 = 0 := rfl
        rw [h0, h1, jlTree_leafCount_zero_succ, zero_add, add_zero]
        have hmid := ihH le_rfl
        simpa only [Nat.log_one_right, zero_add, Nat.choose_self, mul_one] using hmid
      · have hlog_half : ∀ a : ℕ, 1 ≤ a → 2 * a ≤ m + 1 →
            Nat.log 2 a + 1 ≤ Nat.log 2 (m + 1) := fun a ha h2a => by
          rw [show Nat.log 2 a + 1 = Nat.log 2 (2 * a) by
            rw [Nat.mul_comm 2 a, Nat.log_mul_base (by decide) (by omega)]]
          exact Nat.log_mono_right h2a
        let a := (m + 1) / 2
        let b := m - (m + 1) / 2
        have hhalf_le : ∀ x : ℕ, 2 * x ≤ m + 1 →
            (jlTree x (h + 1)).leafCount ≤
              x * Nat.choose (Nat.log 2 (m + 1) + h) (h + 1) := fun x h2x => by
          by_cases hx0 : x = 0
          · rw [hx0, jlTree_leafCount_zero_succ]
            exact Nat.zero_le _
          · have hx1 : 1 ≤ x := by omega
            have h1 := ihN x (by omega) hx1
            have hlog_x : Nat.log 2 x + (h + 1) ≤ Nat.log 2 (m + 1) + h := by
              have := hlog_half x hx1 h2x
              omega
            exact le_trans h1 (Nat.mul_le_mul_left x (Nat.choose_le_choose (h + 1) hlog_x))
        have hL_le := hhalf_le a (by omega)
        have hR_le := hhalf_le b (by omega)
        have hM_le : (jlTree (m + 1) h).leafCount ≤
            (m + 1) * Nat.choose (Nat.log 2 (m + 1) + h) h := ihH hn
        have hab : a + b ≤ m + 1 := by omega
        calc (jlTree a (h + 1)).leafCount + (jlTree (m + 1) h).leafCount +
              (jlTree b (h + 1)).leafCount
            ≤ a * Nat.choose (Nat.log 2 (m + 1) + h) (h + 1) +
              (m + 1) * Nat.choose (Nat.log 2 (m + 1) + h) h +
              b * Nat.choose (Nat.log 2 (m + 1) + h) (h + 1) := by omega
          _ = (a + b) * Nat.choose (Nat.log 2 (m + 1) + h) (h + 1) +
              (m + 1) * Nat.choose (Nat.log 2 (m + 1) + h) h := by ring
          _ ≤ (m + 1) * Nat.choose (Nat.log 2 (m + 1) + h) (h + 1) +
              (m + 1) * Nat.choose (Nat.log 2 (m + 1) + h) h :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ hab) _
          _ = (m + 1) * (Nat.choose (Nat.log 2 (m + 1) + h) h +
              Nat.choose (Nat.log 2 (m + 1) + h) (h + 1)) := by ring
          _ = (m + 1) * Nat.choose (Nat.log 2 (m + 1) + (h + 1)) (h + 1) := by
              rw [← Nat.add_assoc, Nat.choose_succ_succ]

private theorem choose_add_le_pow {h M : ℕ} (hM : h + 1 ≤ M) :
    ∀ k : ℕ, Nat.choose (k + h) k ≤ M ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := choose_add_le_pow hM k
    have hmul : (k + 1) * Nat.choose (k + 1 + h) (k + 1) =
        (k + 1 + h) * Nat.choose (k + h) k := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ k + 1 + h by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ k + h by omega)
      have hsub1 : k + 1 + h - (k + 1) = h := by omega
      have hsub2 : k + h - k = h := by omega
      rw [hsub1] at h1
      rw [hsub2] at h2
      have hfac : (k + 1 + h).factorial = (k + 1 + h) * (k + h).factorial := by
        have : k + 1 + h = (k + h).succ := by omega
        rw [this, Nat.factorial_succ]
      have hfac_k : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      have hpos : 0 < k.factorial * h.factorial :=
        Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos h)
      have heq : (k + 1) * Nat.choose (k + 1 + h) (k + 1) * (k.factorial * h.factorial) =
          (k + 1 + h) * Nat.choose (k + h) k * (k.factorial * h.factorial) := by
        calc (k + 1) * Nat.choose (k + 1 + h) (k + 1) * (k.factorial * h.factorial)
            = Nat.choose (k + 1 + h) (k + 1) * ((k + 1) * k.factorial) * h.factorial := by ring
          _ = Nat.choose (k + 1 + h) (k + 1) * (k + 1).factorial * h.factorial := by rw [← hfac_k]
          _ = (k + 1 + h).factorial := h1
          _ = (k + 1 + h) * (k + h).factorial := hfac
          _ = (k + 1 + h) * (Nat.choose (k + h) k * k.factorial * h.factorial) := by rw [← h2]
          _ = (k + 1 + h) * Nat.choose (k + h) k * (k.factorial * h.factorial) := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos heq
    have hstep : k + 1 + h ≤ M * (k + 1) := by
      have hM1 : 1 ≤ M := by omega
      calc k + 1 + h = k + (h + 1) := by omega
        _ ≤ M * k + M := Nat.add_le_add (Nat.le_mul_of_pos_left k hM1) hM
        _ = M * (k + 1) := by rw [Nat.mul_succ]
    have hle : (k + 1) * Nat.choose (k + 1 + h) (k + 1) ≤ (k + 1) * M ^ (k + 1) := by
      calc (k + 1) * Nat.choose (k + 1 + h) (k + 1)
          = (k + 1 + h) * Nat.choose (k + h) k := hmul
        _ ≤ (M * (k + 1)) * M ^ k := Nat.mul_le_mul hstep ih
        _ = (k + 1) * M ^ (k + 1) := by ring
    exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos k)

/-- Unconditional quasipolynomial bound `|jlTree n h| ≤ n ^ (⌊log₂ h⌋ + 2)` (`h ≥ 1`) paired with
the cubic logarithmic-priority polynomial bound `≤ n ^ 3` when `h ≤ ⌊log₂ n⌋` on `jlTree`
([JurdzinskiLazic2017]; note: [CaludeJainKhoussainovLiStephan2017] established `d = O(log n) ⇒ P`
via play-summary automata rather than `jlTree`; this is a logarithmic-priority polynomial regime,
not a general `f(h) · n ^ O(1)` FPT bound for all `n`). -/
theorem jlTree_leafCount_quasipoly_and_logPoly (n h : ℕ) :
    (1 ≤ h → (jlTree n h).leafCount ≤ n ^ (Nat.log 2 h + 2)) ∧
    (1 ≤ n → h ≤ Nat.log 2 n → (jlTree n h).leafCount ≤ n ^ 3) := by
  constructor
  · intro hh
    cases n with
    | zero =>
      obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := h) (by omega)
      rw [jlTree_leafCount_zero_succ]
      exact Nat.zero_le _
    | succ n =>
      have hn : 1 ≤ n + 1 := Nat.succ_pos n
      have hchoose := jlTree_leafCount_le_choose hn h
      have hM : h + 1 ≤ 2 ^ (Nat.log 2 h + 1) :=
        Nat.lt_pow_succ_log_self (by decide) h
      have hpow : Nat.choose (Nat.log 2 (n + 1) + h) h ≤ (n + 1) ^ (Nat.log 2 h + 1) := by
        rw [← Nat.choose_symm_add]
        calc Nat.choose (Nat.log 2 (n + 1) + h) (Nat.log 2 (n + 1))
            ≤ (2 ^ (Nat.log 2 h + 1)) ^ (Nat.log 2 (n + 1)) := choose_add_le_pow hM _
          _ = (2 ^ (Nat.log 2 (n + 1))) ^ (Nat.log 2 h + 1) := by
              rw [← pow_mul, ← pow_mul, Nat.mul_comm]
          _ ≤ (n + 1) ^ (Nat.log 2 h + 1) :=
              Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
      calc (jlTree (n + 1) h).leafCount
          ≤ (n + 1) * Nat.choose (Nat.log 2 (n + 1) + h) h := hchoose
        _ ≤ (n + 1) * (n + 1) ^ (Nat.log 2 h + 1) := Nat.mul_le_mul_left _ hpow
        _ = (n + 1) ^ (Nat.log 2 h + 2) := by rw [← pow_succ']
  · intro hn hle
    have hchoose := jlTree_leafCount_le_choose hn h
    have hbin : Nat.choose (Nat.log 2 n + h) h ≤ 2 ^ (Nat.log 2 n + h) := by
      have hsum := Nat.sum_range_choose (Nat.log 2 n + h)
      rw [← hsum]
      exact single_le_sum (f := fun i => Nat.choose (Nat.log 2 n + h) i)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    have h2 : 2 ^ (Nat.log 2 n + h) ≤ n ^ 2 := by
      calc 2 ^ (Nat.log 2 n + h)
          = 2 ^ Nat.log 2 n * 2 ^ h := pow_add 2 _ _
        _ ≤ 2 ^ Nat.log 2 n * 2 ^ Nat.log 2 n :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hle)
        _ ≤ n * n := Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega))
            (Nat.pow_log_le_self 2 (by omega))
        _ = n ^ 2 := (sq n).symm
    calc (jlTree n h).leafCount
        ≤ n * Nat.choose (Nat.log 2 n + h) h := hchoose
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_left n (le_trans hbin h2)
      _ = n ^ 3 := by ring

/-- Quasipolynomial combinatorial lifted-vertex out-degree sum bound for deterministic
universal-tree value iteration on `jlTree` ([JurdzinskiLazic2017]): bounds
`(res.2.map G.outDeg).sum` along the lifting trace `res.2` (not literal scan steps inside
`treeValueIterFrom`/`liftEdge` nor a `WordRAM`/`MultiTapeTM` runtime bound). -/
theorem ParityGame.quasiPoly_solver_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : ParityGame V) [DecidableRel G.adj] {h : ℕ}
    (hPrio : ∀ u : V, G.prio u < 2 * h) (vList : List V) (hvList : ∀ u : V, u ∈ vList) :
    let res := G.treeValueIter (jlTree (Fintype.card V) h) vList
    (∀ v : V, (res.1 v).val < (jlTree (Fintype.card V) h).leaves.length ↔ v ∈ G.winEven) ∧
    (res.2.map G.outDeg).sum ≤
      G.edgeCount * (Fintype.card V * Nat.choose (Nat.log 2 (Fintype.card V) + h) h) ∧
    (res.2.map G.outDeg).sum ≤ G.edgeCount * Fintype.card V ^ (Nat.log 2 h + 2) := by
  have hUniv := (jlTree_isUniversalTree (Fintype.card V) h).2
  obtain ⟨_, hwin, _, hwork⟩ := G.treeValueIter_correct_and_edgeWork hPrio hUniv vList hvList
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    have hE : G.edgeCount = 0 := by simp [ParityGame.edgeCount]
    have hsum0 : ((G.treeValueIter (jlTree (Fintype.card V) h) vList).2.map G.outDeg).sum = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [hE] using hwork)
    exact ⟨hwin, by simp [hsum0], by simp [hsum0]⟩
  · have hn : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hV
    obtain ⟨u₀⟩ := Fintype.card_pos_iff.mp hn
    have hh : 1 ≤ h := by
      have := hPrio u₀
      omega
    exact ⟨hwin,
      le_trans hwork (Nat.mul_le_mul_left _ (jlTree_leafCount_le_choose hn h)),
      le_trans hwork
        (Nat.mul_le_mul_left _ ((jlTree_leafCount_quasipoly_and_logPoly _ h).1 hh))⟩

/-! ### Part 4: Czerwiński et al. recursive lower bound and tight universal-tree pincer -/

/-- Exact recursive universal-tree leaf lower bound `g(n, h) = ∑_{δ=1}^n g(⌊n / δ⌋, h - 1)`
([CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]). -/
@[expose] def universalTreeLB : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 1
  | n + 1, h + 1 => ∑ δ ∈ Icc 1 (n + 1), universalTreeLB ((n + 1) / δ) h

/-- Canonical minimal unordered `(n, h)`-universal tree attaining `universalTreeLB n h` exactly
([CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]). -/
@[expose] def unorderedUnivTree : (n h : ℕ) → OrdTree h
  | _, 0 => .leaf
  | 0, _ + 1 => .node []
  | n + 1, h + 1 =>
    .node ((List.range (n + 1)).map fun k => unorderedUnivTree ((n + 1) / (k + 1)) h)

private def inflateLeaves (δ : ℕ) : {h : ℕ} → OrdTree h → OrdTree (h + 1)
  | 0, .leaf => .node (List.replicate δ .leaf)
  | _ + 1, .node cs => .node (cs.map (inflateLeaves δ))

private theorem inflateLeaves_leafCount (δ : ℕ) :
    ∀ {h : ℕ} (S : OrdTree h), (inflateLeaves δ S).leafCount = δ * S.leafCount
  | 0, .leaf => by
    simp only [inflateLeaves, OrdTree.leafCount, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, mul_one]
  | _ + 1, .node cs => by
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      change (inflateLeaves δ c).leafCount +
          ((rest.map (inflateLeaves δ)).map OrdTree.leafCount).sum =
        δ * (c.leafCount + (rest.map OrdTree.leafCount).sum)
      rw [inflateLeaves_leafCount δ c, Nat.mul_add]
      exact congrArg _ ih

private theorem inflateLeaves_wellTrimmed {δ : ℕ} (hδ : 1 ≤ δ) :
    ∀ {h : ℕ} {S : OrdTree h}, S.WellTrimmed → (inflateLeaves δ S).WellTrimmed
  | 0, .leaf, _ => fun c hc => by
    obtain rfl := List.eq_of_mem_replicate hc
    exact ⟨Nat.zero_lt_one, trivial⟩
  | _ + 1, .node cs, hwt => fun c hc => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hpos, hswt⟩ := hwt s hs
    refine ⟨?_, inflateLeaves_wellTrimmed hδ hswt⟩
    rw [inflateLeaves_leafCount]
    exact Nat.mul_pos hδ hpos

private def pruneBottom (δ : ℕ) : {h : ℕ} → OrdTree (h + 2) → OrdTree (h + 1)
  | 0, .node cs => .node ((cs.filter fun c => decide (δ ≤ c.leafCount)).map fun _ => .leaf)
  | _ + 1, .node cs => .node (cs.map (pruneBottom δ))

private theorem list_sum_map_eq_fin_sum {α : Type*} (L : List α) (f : α → ℕ) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i] := by
  rw [← OrdTree.list_sum_map_finRange L f, ← List.sum_toFinset _ (List.nodup_finRange _)]
  congr 1
  ext i
  simp

/-- An unordered embedding cannot decrease leaf count. -/
theorem leafCount_le_of_unorderedEmbeds {h : ℕ} {S T : OrdTree h} (he : S.UnorderedEmbeds T) :
    S.leafCount ≤ T.leafCount := by
  induction he with
  | leaf => exact le_rfl
  | @node _ cs ds f hinj _ ih =>
    change (cs.map OrdTree.leafCount).sum ≤ (ds.map OrdTree.leafCount).sum
    rw [list_sum_map_eq_fin_sum cs OrdTree.leafCount, list_sum_map_eq_fin_sum ds OrdTree.leafCount]
    calc ∑ i : Fin cs.length, cs[i].leafCount
        ≤ ∑ i : Fin cs.length, ds[f i].leafCount := sum_le_sum fun i _ => ih i
      _ = ∑ j ∈ univ.image f, ds[j].leafCount :=
          (sum_image (f := fun j : Fin ds.length => ds[j].leafCount)
            fun _ _ _ _ h => hinj h).symm
      _ ≤ ∑ j : Fin ds.length, ds[j].leafCount :=
          sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private theorem filter_length_eq_card_fin {α : Type*} (p : α → Bool) :
    ∀ ds : List α, (ds.filter p).length = (univ.filter fun j : Fin ds.length => p ds[j] = true).card
  | [] => by simp
  | a :: rest => by
    have ih := filter_length_eq_card_fin p rest
    have hcard_cons :
        (univ.filter fun j : Fin (a :: rest).length => p (a :: rest)[j] = true).card =
        (if p a = true then 1 else 0) +
        (univ.filter fun j : Fin rest.length => p rest[j] = true).card := by
      rw [card_filter, card_filter]
      change ∑ j : Fin (rest.length + 1), (if p (a :: rest)[j] = true then 1 else 0) = _
      rw [Fin.univ_succ, sum_cons, sum_map]
      rfl
    have hlen_cons : ((a :: rest).filter p).length =
        (if p a = true then 1 else 0) + (rest.filter p).length := by
      simp only [List.filter_cons]
      split_ifs <;> simp [Nat.add_comm]
    rw [hlen_cons, hcard_cons, ih]

private theorem injective_filter_index {α : Type*} (ds : List α) (p : α → Bool)
    (k : ℕ) (f : Fin k → Fin ds.length) (hinj : Function.Injective f)
    (hp : ∀ i : Fin k, p ds[f i] = true) :
    ∃ g : Fin k → Fin (ds.filter p).length, Function.Injective g := by
  have hcard : k ≤ (ds.filter p).length := by
    rw [filter_length_eq_card_fin]
    have hsub : univ.image f ⊆ univ.filter fun j : Fin ds.length => p ds[j] = true := fun j hj => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _, hp i⟩
    calc k = (univ : Finset (Fin k)).card := (card_fin k).symm
      _ = (univ.image f).card := (card_image_of_injective univ hinj).symm
      _ ≤ (univ.filter fun j : Fin ds.length => p ds[j] = true).card := card_le_card hsub
  exact ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩,
    fun _ _ h => Fin.ext (Fin.mk.inj h)⟩

private theorem unorderedEmbeds_pruneBottom_zero {δ : ℕ} {cs : List (OrdTree 0)}
    {ds : List (OrdTree 1)} (he : (inflateLeaves δ (.node cs)).UnorderedEmbeds (.node ds)) :
    (OrdTree.node cs).UnorderedEmbeds (pruneBottom δ (.node ds)) := by
  cases he with
  | node f hinj hsub =>
    have hp : ∀ i : Fin (cs.map (inflateLeaves δ)).length,
        decide (δ ≤ ds[f i].leafCount) = true := fun i => by
      have hle := leafCount_le_of_unorderedEmbeds (hsub i)
      have hi : i.val < cs.length := by simpa only [List.length_map] using i.isLt
      have hget : (cs.map (inflateLeaves δ))[i] = inflateLeaves δ (cs[i.val]'hi) := by
        simp only [Fin.getElem_fin, List.getElem_map]
      rw [hget, inflateLeaves_leafCount] at hle
      cases hci : cs[i.val]'hi
      rw [hci, OrdTree.leafCount, mul_one] at hle
      exact decide_eq_true hle
    obtain ⟨g, hg⟩ := injective_filter_index ds (fun c => decide (δ ≤ c.leafCount))
      (cs.map (inflateLeaves δ)).length f hinj hp
    change (OrdTree.node cs).UnorderedEmbeds
      (.node ((ds.filter fun c => decide (δ ≤ c.leafCount)).map fun _ => .leaf))
    have hlen_cs : ∀ i : Fin cs.length, i.val < (cs.map (inflateLeaves δ)).length := fun i => by
      simp only [List.length_map]
      exact i.isLt
    have hlen_g : ∀ i : Fin cs.length,
        (g ⟨i.val, hlen_cs i⟩).val <
          ((ds.filter fun c => decide (δ ≤ c.leafCount)).map fun _ => OrdTree.leaf).length := by
      intro i
      simp only [List.length_map]
      exact (g _).isLt
    refine .node (fun i => ⟨(g ⟨i.val, hlen_cs i⟩).val, hlen_g i⟩)
      (fun _ _ hij => Fin.ext (Fin.mk.inj (hg (Fin.ext (Fin.mk.inj hij))))) (fun i => ?_)
    have hcs_leaf : cs[i] = .leaf := by
      cases cs[i]
      rfl
    rw [hcs_leaf]
    simp only [Fin.getElem_fin, List.getElem_map]
    exact .leaf

private theorem unorderedEmbeds_pruneBottom_of_inflate {δ : ℕ} :
    ∀ {h : ℕ} {S : OrdTree (h + 1)} {T : OrdTree (h + 2)},
      (inflateLeaves δ S).UnorderedEmbeds T → S.UnorderedEmbeds (pruneBottom δ T)
  | 0, .node cs, .node ds, he => unorderedEmbeds_pruneBottom_zero he
  | k + 1, .node cs, .node ds, he => by
    cases he with
    | node f hinj hsub =>
      change (OrdTree.node cs).UnorderedEmbeds (.node (ds.map (pruneBottom δ)))
      have hlen_cs : ∀ i : Fin cs.length, i.val < (cs.map (inflateLeaves δ)).length := fun i => by
        simp only [List.length_map]
        exact i.isLt
      have hlen_f : ∀ i : Fin cs.length,
          (f ⟨i.val, hlen_cs i⟩).val < (ds.map (pruneBottom δ)).length := fun i => by
        simp only [List.length_map]
        exact (f _).isLt
      refine .node (fun i => ⟨(f ⟨i.val, hlen_cs i⟩).val, hlen_f i⟩)
        (fun _ _ hij => Fin.ext (Fin.mk.inj (hinj (Fin.ext (Fin.mk.inj hij))))) (fun i => ?_)
      have h1 := hsub ⟨i.val, hlen_cs i⟩
      have hL : (cs.map (inflateLeaves δ))[i.val]'(hlen_cs i) = inflateLeaves δ cs[i] := by
        simp only [Fin.getElem_fin, List.getElem_map]
      have hR : (ds.map (pruneBottom δ))[(f ⟨i.val, hlen_cs i⟩).val]'(hlen_f i) =
          pruneBottom δ ds[f ⟨i.val, hlen_cs i⟩] := by
        simp only [Fin.getElem_fin, List.getElem_map]
      simp only [Fin.getElem_fin] at h1 ⊢
      rw [hL] at h1
      rw [hR]
      exact unorderedEmbeds_pruneBottom_of_inflate h1

private theorem sum_pruneBottom_leafCount_le (N : ℕ) :
    ∀ {h : ℕ} (T : OrdTree (h + 2)),
      ∑ δ ∈ Icc 1 N, (pruneBottom δ T).leafCount ≤ T.leafCount
  | 0, .node cs => by
    induction cs with
    | nil =>
      have h0 : ∀ δ ∈ Icc 1 N,
          (pruneBottom δ (OrdTree.node ([] : List (OrdTree 1)))).leafCount = 0 := fun _ _ => rfl
      rw [sum_eq_zero h0]
      exact Nat.zero_le _
    | cons c rest ih =>
      have hstep : ∀ δ : ℕ, (pruneBottom δ (.node (c :: rest))).leafCount =
          (if δ ≤ c.leafCount then 1 else 0) + (pruneBottom δ (.node rest)).leafCount := by
        intro δ
        change ((((c :: rest).filter fun x => decide (δ ≤ x.leafCount)).map
            fun _ => OrdTree.leaf).map OrdTree.leafCount).sum = _
        rw [List.filter_cons]
        by_cases hc : δ ≤ c.leafCount
        · rw [ite_eq_left hc]
          simp only [decide_eq_true hc, ↓reduceIte, List.map_cons, List.sum_cons]
          rfl
        · rw [ite_eq_right hc, zero_add]
          simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
          rfl
      simp_rw [hstep, sum_add_distrib]
      have hc_sum : (∑ δ ∈ Icc 1 N, if δ ≤ c.leafCount then 1 else 0) ≤ c.leafCount := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
        calc ((Icc 1 N).filter fun δ => δ ≤ c.leafCount).card
            ≤ (Icc 1 c.leafCount).card := card_le_card fun δ hδ => by
              have ⟨h1, h2⟩ := mem_filter.mp hδ
              exact mem_Icc.mpr ⟨(mem_Icc.mp h1).1, h2⟩
          _ = c.leafCount := by
              rw [Nat.card_Icc]
              omega
      have hrest : (OrdTree.node (c :: rest)).leafCount =
          c.leafCount + (OrdTree.node rest).leafCount := rfl
      rw [hrest]
      exact Nat.add_le_add hc_sum ih
  | k + 1, .node cs => by
    induction cs with
    | nil =>
      have h0 : ∀ δ ∈ Icc 1 N,
          (pruneBottom δ (OrdTree.node ([] : List (OrdTree (k + 2))))).leafCount = 0 :=
        fun _ _ => rfl
      rw [sum_eq_zero h0]
      exact Nat.zero_le _
    | cons c rest ih =>
      have hstep : ∀ δ : ℕ, (pruneBottom δ (.node (c :: rest))).leafCount =
          (pruneBottom δ c).leafCount + (pruneBottom δ (.node rest)).leafCount := fun _ => rfl
      simp_rw [hstep, sum_add_distrib]
      have hrest : (OrdTree.node (c :: rest)).leafCount =
          c.leafCount + (OrdTree.node rest).leafCount := rfl
      rw [hrest]
      exact Nat.add_le_add (sum_pruneBottom_leafCount_le N c) ih

/-- Recursive lower bound for every **unordered** `(n, h)`-universal tree `T`, meeting
`unorderedUnivTree_isUniversal_and_exact` on the same predicate
([CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]). -/
theorem universalTreeLB_le_leafCount {n h : ℕ} {T : OrdTree h}
    (hT : IsUnorderedUniversalTree n h T) :
    universalTreeLB n h ≤ T.leafCount := by
  induction h generalizing n with
  | zero =>
    cases T
    cases n <;> simp [universalTreeLB, OrdTree.leafCount]
  | succ h ih =>
    cases h with
    | zero =>
      cases n with
      | zero => simp [universalTreeLB]
      | succ n =>
        have hlb : universalTreeLB (n + 1) 1 = n + 1 := by
          simp only [universalTreeLB]
          have h1 : ∀ δ ∈ Icc 1 (n + 1), universalTreeLB ((n + 1) / δ) 0 = 1 := fun δ hδ => by
            have hpos : 0 < (n + 1) / δ :=
              Nat.div_pos (mem_Icc.mp hδ).2 (mem_Icc.mp hδ).1
            obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
            rw [hq, universalTreeLB]
          rw [sum_congr rfl h1, sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.cast_id, mul_one]
          omega
        rw [hlb]
        let S : OrdTree 1 := .node (List.replicate (n + 1) .leaf)
        have hS_wt : S.WellTrimmed := fun c hc => by
          obtain rfl := List.eq_of_mem_replicate hc
          exact ⟨Nat.zero_lt_one, trivial⟩
        have hS_cnt : S.leafCount = n + 1 := by
          simp only [S, OrdTree.leafCount, List.map_replicate, List.sum_replicate,
            nsmul_eq_mul, Nat.cast_id, mul_one]
        exact hS_cnt ▸ leafCount_le_of_unorderedEmbeds (hT S hS_wt (le_of_eq hS_cnt))
    | succ k =>
      cases n with
      | zero => simp [universalTreeLB]
      | succ n =>
        rw [universalTreeLB]
        calc ∑ δ ∈ Icc 1 (n + 1), universalTreeLB ((n + 1) / δ) (k + 1)
            ≤ ∑ δ ∈ Icc 1 (n + 1), (pruneBottom δ T).leafCount := by
              refine sum_le_sum fun δ hδ => ih (T := pruneBottom δ T) ?_
              intro S hS_wt hS_cnt
              have hδ1 : 1 ≤ δ := (mem_Icc.mp hδ).1
              have hinf_cnt : (inflateLeaves δ S).leafCount ≤ n + 1 := by
                rw [inflateLeaves_leafCount]
                exact le_trans (Nat.mul_le_mul_left δ hS_cnt) (Nat.mul_div_le (n + 1) δ)
              exact unorderedEmbeds_pruneBottom_of_inflate
                (hT _ (inflateLeaves_wellTrimmed hδ1 hS_wt) hinf_cnt)
          _ ≤ T.leafCount := sum_pruneBottom_leafCount_le (n + 1) T

private theorem list_length_mul_le_sum_of_le {α : Type*} (L : List α) (f : α → ℕ) (c : ℕ)
    (hL : ∀ x ∈ L, c ≤ f x) : L.length * c ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a tl ihl =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    have := Nat.add_le_add (hL a List.mem_cons_self)
      (ihl fun x hx => hL x (List.mem_cons_of_mem a hx))
    omega

private theorem sorted_prefix_mul_le_sum {α : Type*} (L : List α) (f : α → ℕ)
    (hpw : L.Pairwise fun a b => f b ≤ f a) (r : Fin L.length) :
    (r.val + 1) * f L[r] ≤ (L.map f).sum := by
  have htake_le : ((L.take (r.val + 1)).map f).sum ≤ (L.map f).sum := by
    conv_rhs => rw [← List.take_append_drop (r.val + 1) L, List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  have hge_each : ∀ x ∈ L.take (r.val + 1), f L[r] ≤ f x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_take]
    have hj_lt : j < r.val + 1 := by
      have := List.length_take_le (r.val + 1) L
      omega
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj_lt) with hlt | rfl
    · exact (List.pairwise_iff_getElem.mp hpw) j r.val (by omega) r.isLt hlt
    · exact le_rfl
  have hge_l := list_length_mul_le_sum_of_le (L.take (r.val + 1)) f (f L[r]) hge_each
  rw [List.length_take_of_le r.isLt] at hge_l
  exact le_trans hge_l htake_le

private theorem unorderedUnivTree_sorted_rank_bound {h n : ℕ} (cs : List (OrdTree h))
    (hS_wt : (OrdTree.node cs).WellTrimmed) (hS_cnt : (OrdTree.node cs).leafCount ≤ n + 1) :
    ∃ rank : Fin cs.length → Fin (n + 1),
      Function.Injective rank ∧
      ∀ i : Fin cs.length, cs[i].leafCount ≤ (n + 1) / ((rank i).val + 1) := by
  let le : Fin cs.length → Fin cs.length → Bool :=
    fun i j => decide (cs[j].leafCount ≤ cs[i].leafCount)
  let sorted : List (Fin cs.length) := (List.finRange cs.length).mergeSort le
  have hperm : sorted.Perm (List.finRange cs.length) := List.mergeSort_perm _ _
  have hpw_bool : sorted.Pairwise (fun i j => le i j = true) :=
    List.pairwise_mergeSort (le := le)
      (fun _ _ _ hab hbc => decide_eq_true
        (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
      (fun a b => by
        rw [Bool.or_eq_true]
        rcases le_total cs[a].leafCount cs[b].leafCount with h1 | h2
        · exact Or.inr (decide_eq_true h1)
        · exact Or.inl (decide_eq_true h2)) _
  have hpw : sorted.Pairwise fun i j => cs[j].leafCount ≤ cs[i].leafCount :=
    hpw_bool.imp fun h => of_decide_eq_true h
  have hsum_sorted : (sorted.map fun i => cs[i].leafCount).sum =
      (cs.map OrdTree.leafCount).sum := by
    rw [(hperm.map _).sum_eq, OrdTree.list_sum_map_finRange]
  have hbound_idx : ∀ r : Fin sorted.length,
      (r.val + 1) * cs[sorted[r]].leafCount ≤ n + 1 := fun r => by
    have hsum_le : (sorted.map fun i => cs[i].leafCount).sum ≤ n + 1 := by
      rw [hsum_sorted]
      exact hS_cnt
    exact le_trans (sorted_prefix_mul_le_sum sorted (fun i => cs[i].leafCount) hpw r) hsum_le
  have hex_rank : ∀ i : Fin cs.length, ∃ r : Fin sorted.length, sorted[r] = i := fun i => by
    obtain ⟨r, hr, hreq⟩ := List.mem_iff_getElem.mp (hperm.mem_iff.mpr (List.mem_finRange i))
    exact ⟨⟨r, hr⟩, hreq⟩
  choose rank hrank using hex_rank
  have hbound_of_i : ∀ i : Fin cs.length,
      ((rank i).val + 1) * cs[i].leafCount ≤ n + 1 := fun i => by
    simpa only [hrank i] using hbound_idx (rank i)
  have hrank_lt : ∀ i : Fin cs.length, (rank i).val < n + 1 := fun i => by
    have h1 := hbound_of_i i
    have hpos := (hS_wt cs[i] (List.getElem_mem i.isLt)).1
    have : (rank i).val * 1 ≤ (rank i).val * cs[i].leafCount := Nat.mul_le_mul_left _ hpos
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  refine ⟨fun i => ⟨(rank i).val, hrank_lt i⟩, fun i j hij => ?_, fun i => ?_⟩
  · have hreq : rank i = rank j := Fin.ext (Fin.mk.inj hij)
    rw [← hrank i, ← hrank j, hreq]
  · have h1 := hbound_of_i i
    rw [Nat.mul_comm] at h1
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr h1

private theorem unorderedUnivTree_isUniversal (n h : ℕ) :
    IsUnorderedUniversalTree n h (unorderedUnivTree n h) := by
  induction h generalizing n with
  | zero =>
    intro S _ _
    cases S
    rw [unorderedUnivTree]
    exact .leaf
  | succ h ih =>
    cases n with
    | zero =>
      intro S hS_wt hS_cnt
      rw [eq_nil_of_wellTrimmed_leafCount_zero hS_wt hS_cnt, unorderedUnivTree]
      exact .node Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    | succ n =>
      intro S hS_wt hS_cnt
      let cs : List (OrdTree h) := S
      obtain ⟨rank, hrank_inj, hrank_le⟩ := unorderedUnivTree_sorted_rank_bound cs hS_wt hS_cnt
      change (OrdTree.node cs).UnorderedEmbeds (unorderedUnivTree (n + 1) (h + 1))
      rw [unorderedUnivTree]
      let ds := (List.range (n + 1)).map fun k => unorderedUnivTree ((n + 1) / (k + 1)) h
      have hlen_ds : ∀ i : Fin cs.length, (rank i).val < ds.length := fun i => by
        simp only [ds, List.length_map, List.length_range]
        exact (rank i).isLt
      let f : Fin cs.length → Fin ds.length := fun i => ⟨(rank i).val, hlen_ds i⟩
      refine .node f (fun _ _ hij => hrank_inj (Fin.ext (Fin.mk.inj hij))) (fun i => ?_)
      have hget : ds[f i] = unorderedUnivTree ((n + 1) / ((rank i).val + 1)) h := by
        simp only [ds, f, Fin.getElem_fin, List.getElem_map, List.getElem_range]
      rw [hget]
      exact ih ((n + 1) / ((rank i).val + 1)) cs[i]
        (hS_wt cs[i] (List.getElem_mem i.isLt)).2 (hrank_le i)

private theorem unorderedUnivTree_leafCount_eq (n h : ℕ) (hnh : 1 ≤ n ∨ 1 ≤ h) :
    (unorderedUnivTree n h).leafCount = universalTreeLB n h := by
  induction h generalizing n with
  | zero =>
    rcases hnh with hn | hh
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
      simp [unorderedUnivTree, universalTreeLB, OrdTree.leafCount]
    · exact absurd hh (Nat.not_succ_le_zero 0)
  | succ h ih =>
    cases n with
    | zero => simp [unorderedUnivTree, universalTreeLB, OrdTree.leafCount]
    | succ n =>
      rw [unorderedUnivTree, OrdTree.leafCount, universalTreeLB, List.map_map]
      have hlist : ((List.range (n + 1)).map
            (OrdTree.leafCount ∘ fun k => unorderedUnivTree ((n + 1) / (k + 1)) h)).sum =
          ∑ k ∈ range (n + 1), universalTreeLB ((n + 1) / (k + 1)) h := by
        have hmap : (List.range (n + 1)).map
              (OrdTree.leafCount ∘ fun k => unorderedUnivTree ((n + 1) / (k + 1)) h) =
            (List.range (n + 1)).map fun k => universalTreeLB ((n + 1) / (k + 1)) h := by
          refine List.map_congr_left fun k hk => ?_
          exact ih ((n + 1) / (k + 1))
            (Or.inl (Nat.div_pos (List.mem_range.mp hk) (Nat.succ_pos k)))
        rw [hmap, ← List.sum_toFinset _ List.nodup_range]
        have hto : (List.range (n + 1)).toFinset = range (n + 1) := by
          ext k
          simp
        rw [hto]
      rw [hlist]
      refine sum_bij (fun k _ => k + 1)
        (fun k hk => mem_Icc.mpr ⟨Nat.succ_pos k, List.mem_range.mp (by simpa using hk)⟩)
        (fun _ _ _ _ h => Nat.succ.inj h)
        (fun δ hδ => ⟨δ - 1, mem_range.mpr ?_, ?_⟩) (fun _ _ => rfl)
      · have := mem_Icc.mp hδ
        omega
      · have := mem_Icc.mp hδ
        omega

/-- Exact sharpness of `universalTreeLB` for unordered universality across all `(n, h) ≠ (0, 0)`,
meeting `universalTreeLB_le_leafCount` on the exact same predicate `IsUnorderedUniversalTree`
([CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]). -/
theorem unorderedUnivTree_isUniversal_and_exact (n h : ℕ) :
    IsUnorderedUniversalTree n h (unorderedUnivTree n h) ∧
    (1 ≤ n ∨ 1 ≤ h → (unorderedUnivTree n h).leafCount = universalTreeLB n h) :=
  ⟨unorderedUnivTree_isUniversal n h, unorderedUnivTree_leafCount_eq n h⟩

private theorem universalTreeLB_one (h : ℕ) : universalTreeLB 1 h = 1 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [universalTreeLB, ih]

private theorem universalTreeLB_ge_add_half {n : ℕ} (hn : 2 ≤ n) (h : ℕ) :
    universalTreeLB n h + universalTreeLB (n / 2) (h + 1) ≤ universalTreeLB n (h + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (n := (m + 1) / 2) (by omega)
  rw [universalTreeLB]
  have hsplit : ∑ δ ∈ Icc 1 (m + 1), universalTreeLB ((m + 1) / δ) h =
      universalTreeLB (m + 1) h + ∑ δ ∈ Icc 2 (m + 1), universalTreeLB ((m + 1) / δ) h := by
    have hIcc : Icc 1 (m + 1) = insert 1 (Icc 2 (m + 1)) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hIcc, sum_insert (by simp), Nat.div_one]
  rw [hsplit]
  refine Nat.add_le_add_left ?_ _
  have hhalf_eq : universalTreeLB ((m + 1) / 2) (h + 1) =
      ∑ γ ∈ Icc 1 ((m + 1) / 2), universalTreeLB (((m + 1) / 2) / γ) h := by
    rw [hq, universalTreeLB]
  rw [hhalf_eq]
  have heven : ∑ γ ∈ Icc 1 ((m + 1) / 2), universalTreeLB (((m + 1) / 2) / γ) h =
      ∑ δ ∈ (Icc 1 ((m + 1) / 2)).image (fun γ => 2 * γ), universalTreeLB ((m + 1) / δ) h := by
    rw [sum_image fun _ _ _ _ hab => by omega]
    refine sum_congr rfl fun γ _ => ?_
    rw [Nat.div_div_eq_div_mul]
  rw [heven]
  refine sum_le_sum_of_subset_of_nonneg (fun δ hδ => ?_) (fun _ _ _ => Nat.zero_le _)
  obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hδ
  have ⟨hγ1, hγ2⟩ := mem_Icc.mp hγ
  exact mem_Icc.mpr ⟨by omega, by omega⟩

private theorem choose_le_universalTreeLB (h : ℕ) :
    ∀ {n : ℕ}, 1 ≤ n → Nat.choose (Nat.log 2 n + h) h ≤ universalTreeLB n h := by
  induction h with
  | zero =>
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
    simp [universalTreeLB]
  | succ h ihH =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihN =>
      intro hn
      by_cases hn1 : n = 1
      · subst hn1
        simp [universalTreeLB_one]
      · have hn2 : 2 ≤ n := by omega
        have hhalf_pos : 1 ≤ n / 2 := by omega
        have hhalf_lt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        have hlog_half : Nat.log 2 (n / 2) + 1 = Nat.log 2 n := by
          rw [Nat.log_of_one_lt_of_le (by decide) hn2, Nat.add_comm]
        have h1 := ihH hn
        have h2 := ihN (n / 2) hhalf_lt hhalf_pos
        have harg : Nat.log 2 (n / 2) + (h + 1) = Nat.log 2 n + h := by omega
        rw [harg] at h2
        calc Nat.choose (Nat.log 2 n + (h + 1)) (h + 1)
            = Nat.choose (Nat.log 2 n + h) h + Nat.choose (Nat.log 2 n + h) (h + 1) := by
              rw [← Nat.add_assoc, Nat.choose_succ_succ]
          _ ≤ universalTreeLB n h + universalTreeLB (n / 2) (h + 1) := Nat.add_le_add h1 h2
          _ ≤ universalTreeLB n (h + 1) := universalTreeLB_ge_add_half hn2 h

private theorem pow_le_choose_mul (q k : ℕ) : q ^ k ≤ Nat.choose (q * k) k := by
  by_cases hq : q = 0
  · subst hq
    cases k with
    | zero => simp
    | succ k => simp
  · have hq1 : 1 ≤ q := by omega
    have hdesc : ∀ r : ℕ, r ≤ k →
        q ^ r * Nat.descFactorial k r ≤ Nat.descFactorial (q * k) r := by
      intro r
      induction r with
      | zero =>
        intro _
        simp
      | succ r ih =>
        intro hr
        have h1 := ih (Nat.le_of_succ_le hr)
        rw [pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
        have hfac : q * (k - r) ≤ q * k - r := by
          rw [Nat.mul_sub_left_distrib]
          exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_left r hq1) (q * k)
        calc q ^ r * q * ((k - r) * k.descFactorial r)
            = q * (k - r) * (q ^ r * k.descFactorial r) := by ring
          _ ≤ (q * k - r) * (q * k).descFactorial r := Nat.mul_le_mul hfac h1
    have hfull := hdesc k le_rfl
    rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm] at hfull
    exact Nat.le_of_mul_le_mul_left hfull (Nat.factorial_pos k)

private theorem le_two_pow_half_ceil : ∀ k : ℕ, 4 ≤ k → k ≤ 2 ^ (k - k / 2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hlt : k < 6
    · have : k = 4 ∨ k = 5 := by omega
      rcases this with rfl | rfl <;> decide
    · have hk2 : 4 ≤ k - 2 := by omega
      have hih := ih (k - 2) (by omega) hk2
      have hexp : k - k / 2 = (k - 2 - (k - 2) / 2) + 1 := by omega
      rw [hexp, pow_succ]
      omega

/-- Two-sided all-`(n, h)` binomial pincer (`C(⌊log₂ n⌋ + h, h) ≤ T.leafCount` for every
**unordered** `(n, h)`-universal tree `T`, matched from above by `jlTree n h` with
`≤ n * C(⌊log₂ n⌋ + h, h)`), quasipolynomial lower bound, and explicit superpolynomial barrier
`n ^ d < T.leafCount` for all `n ≥ 2 ^ (2 * d + 4)` on unordered `(n, n)`-universal trees
([JurdzinskiLazic2017], [CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]). -/
theorem universalTree_tight_quasipoly_pincer :
    (∀ {n h : ℕ} {T : OrdTree h}, 1 ≤ n → IsUnorderedUniversalTree n h T →
      Nat.choose (Nat.log 2 n + h) h ≤ T.leafCount) ∧
    (∀ {n h : ℕ}, 1 ≤ n →
      IsUniversalTree n h (jlTree n h) ∧
      (jlTree n h).leafCount ≤ n * Nat.choose (Nat.log 2 n + h) h) ∧
    (∀ {n h : ℕ} {T : OrdTree h}, 2 ≤ n → IsUnorderedUniversalTree n h T →
      ((Nat.log 2 n + h) / Nat.log 2 n) ^ Nat.log 2 n ≤ T.leafCount) ∧
    (∀ (d n : ℕ) (T : OrdTree n), 2 ^ (2 * d + 4) ≤ n → IsUnorderedUniversalTree n n T →
      n ^ d < T.leafCount) := by
  have hA : ∀ {n h : ℕ} {T : OrdTree h}, 1 ≤ n → IsUnorderedUniversalTree n h T →
      Nat.choose (Nat.log 2 n + h) h ≤ T.leafCount := fun {n h T} hn hT =>
    le_trans (choose_le_universalTreeLB h hn) (universalTreeLB_le_leafCount hT)
  have hB : ∀ {n h : ℕ} {T : OrdTree h}, 2 ≤ n → IsUnorderedUniversalTree n h T →
      ((Nat.log 2 n + h) / Nat.log 2 n) ^ Nat.log 2 n ≤ T.leafCount := by
    intro n h T hn hT
    let k := Nat.log 2 n
    let q := (k + h) / k
    have hqk : q * k ≤ k + h := Nat.div_mul_le_self (k + h) k
    calc q ^ k ≤ Nat.choose (q * k) k := pow_le_choose_mul q k
      _ ≤ Nat.choose (k + h) k := Nat.choose_le_choose k hqk
      _ = Nat.choose (k + h) h := Nat.choose_symm_add
      _ ≤ T.leafCount := hA (by omega) hT
  refine ⟨@hA, fun {n h} hn => ⟨(jlTree_isUniversalTree n h).2, jlTree_leafCount_le_choose hn h⟩,
    @hB, fun d n T hn hT => ?_⟩
  let k := Nat.log 2 n
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hn
  have hk_ge : 2 * d + 4 ≤ k := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hn
  have hk4 : 4 ≤ k := by omega
  have h2k_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hdiv_ge : 2 ^ (k / 2) ≤ (k + n) / k := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 2 ^ (k / 2) * k
        ≤ 2 ^ (k / 2) * 2 ^ (k - k / 2) := Nat.mul_le_mul_left _ (le_two_pow_half_ceil k hk4)
      _ = 2 ^ k := by rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self k 2)]
      _ ≤ k + n := by omega
  have hexp_lt : (k + 1) * d < (k / 2) * k := by
    have hk_half : d + 2 ≤ k / 2 := by omega
    calc (k + 1) * d = d * k + d := by ring
      _ < d * k + 2 * k := Nat.add_lt_add_left (by omega) _
      _ = (d + 2) * k := by ring
      _ ≤ (k / 2) * k := Nat.mul_le_mul_right k hk_half
  have h2_le_n : 2 ≤ n := le_trans (by decide : 2 ≤ 2 ^ 4)
    (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hn)
  calc n ^ d ≤ (2 ^ (k + 1)) ^ d := Nat.pow_le_pow_left (Nat.le_of_lt hn_lt) d
    _ = 2 ^ ((k + 1) * d) := (pow_mul 2 (k + 1) d).symm
    _ < 2 ^ ((k / 2) * k) := Nat.pow_lt_pow_right (by decide) hexp_lt
    _ = (2 ^ (k / 2)) ^ k := pow_mul 2 (k / 2) k
    _ ≤ ((k + n) / k) ^ k := Nat.pow_le_pow_left hdiv_ge k
    _ ≤ T.leafCount := hB h2_le_n hT

end Cslib.Automata.Omega
