/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Composition
public import CslibFrontier.Computability.DecisionTree.Cost
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Log

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local algorithms for the `Missing-String` problem

This module formalizes the `Missing-String` total search problem and the local query algorithms
of [Vyas and Williams][VyasWilliams2023] (ITCS 2023, LIPIcs vol. 251, pp. 99:1–99:26):

1. **Problem specification and exact combinatorial boundaries**
   (`Cslib.Complexity.MissingString.AvoidsTable`,
   `Cslib.Complexity.MissingString.exists_avoidsTable`,
   `Cslib.Complexity.MissingString.not_exists_avoidsTable_of_surjective`,
   `Cslib.Complexity.MissingString.unique_avoidsTable_of_card_pred`):
   given a table `L : Fin M → Fin N → Bool` of `M` binary strings of length `N`, a solution is a
   string `y : Fin N → Bool` not appearing in `L`. A solution always exists when `M < 2 ^ N`,
   fails to exist when `L` is surjective (e.g. `M = 2 ^ N`), and is unique when `L` is injective
   with `M + 1 = 2 ^ N`.
2. **Adaptive bit-query decision trees** (`Cslib.DecisionTree (Fin M × Fin N) α`):
   reuses canonical `Cslib.DecisionTree` to probe individual entries `(row, col)` of
   `L : Fin M → Fin N → Bool` (uncurried as `fun p => L p.1 p.2`), with exact per-input query count
   `DecisionTree.cost` and worst-case depth `DecisionTree.depth`.
3. **Greedy minority-bit algorithm (`≤ 2 * M` probes)**
   (`Cslib.Complexity.MissingString.greedyColsTree`,
   `Cslib.Complexity.MissingString.greedyMissingTree`):
   iterating over columns, probing all surviving strings, and keeping the minority half yields a
   missing string whenever `M < 2 ^ N` in worst-case depth at most `2 * M` (strictly `≤ 2 * M - 1`
   when `1 ≤ M`).
4. **Block-partitioned `O(K log K)`-probe local algorithm**
   (`Cslib.Complexity.MissingString.blockLen`,
   `Cslib.Complexity.MissingString.localMissingBitTree`,
   `Cslib.Complexity.MissingString.localMissingString`):
   when `M ≤ K * N` (`1 ≤ K`, `blockLen K ≤ N`), partitioning the `N` coordinates into
   `B = N / blockLen K` blocks of length `blockLen K = O(log K)` and assigning string `j` to block
   `j % B` computes any individual output bit `i : Fin N` of a single canonical missing string
   using at most `4 * K * blockLen K ≤ 8 * K * (Nat.log 2 (K + 1) + 4)` bit probes.
5. **Dyadic block variant and non-uniform lower-bound bridge**
   (`Cslib.Complexity.MissingString.dyadicBlockExp`,
   `Cslib.Complexity.MissingString.dyadicBlockLen`,
   `Cslib.Complexity.MissingString.greedyMinorityStep`,
   `Cslib.Complexity.MissingString.greedyMinorityRun`,
   `Cslib.Complexity.MissingString.exists_hard_function_of_localMissing`):
   power-of-two block parameters `2 ^ (Nat.log 2 (α + β + 2) + 2)` and pure list-level halving
   invariants consumed by `Hierarchy.AdviceTime`, together with the direct local-algorithm bridge
   producing a single family-oblivious decision-tree family
   `T : BitString n → DecisionTree (Fin M × Fin (2 ^ n)) Bool` of depth `O(K log K)` whose
   evaluation yields a Boolean function outside any `M`-element class (`M ≤ K * 2 ^ n`).

## Main definitions

* `Cslib.Complexity.MissingString.AvoidsTable`: a length-`N` bit string missing from an
  `M`-row table `L`.
* `Cslib.Complexity.MissingString.probeColumn`: `DecisionTree (Fin M × Fin N)` subroutine probing a
  single column across an active row list.
* `Cslib.Complexity.MissingString.greedyMissingTree`: greedy minority-bit missing-string tree.
* `Cslib.Complexity.MissingString.blockLen`, `Cslib.Complexity.MissingString.localMissingBitTree`,
  `Cslib.Complexity.MissingString.localMissingString`: `O(K log K)`-probe local missing-string
  algorithm.
* `Cslib.Complexity.MissingString.dyadicBlockExp`, `Cslib.Complexity.MissingString.dyadicBlockLen`,
  `Cslib.Complexity.MissingString.greedyMinorityRun`: dyadic-block parameters and list-level
  greedy halving specification.

## Main results

* `Cslib.Complexity.MissingString.exists_avoidsTable`,
  `Cslib.Complexity.MissingString.not_exists_avoidsTable_of_surjective`,
  `Cslib.Complexity.MissingString.unique_avoidsTable_of_card_pred`: totality and sharp boundaries.
* `Cslib.Complexity.MissingString.greedyMissingTree_avoids`,
  `Cslib.Complexity.MissingString.greedyMissingTree_depth_le`,
  `Cslib.Complexity.MissingString.greedyMissingTree_depth_le_pred`: exact `≤ 2 * M` (`≤ 2 * M - 1`
  for `M ≥ 1`) greedy algorithm.
* `Cslib.Complexity.MissingString.two_mul_mul_blockLen_lt_two_pow`,
  `Cslib.Complexity.MissingString.localMissingString_avoids`,
  `Cslib.Complexity.MissingString.localMissingBitTree_depth_le`,
  `Cslib.Complexity.MissingString.localMissingBitTree_depth_le_log`: `O(K log K)`-probe local
  algorithm for `M ≤ K * N`.
* `Cslib.Complexity.MissingString.exists_hard_function_of_localMissing`: local `Missing-String` to
  non-uniform Boolean-function lower-bound transfer.

## References

* [N. Vyas, R. R. Williams, *On Oracles and Algorithmic Methods for Proving Lower Bounds*,
  ITCS 2023, LIPIcs vol. 251, pp. 99:1–99:26][VyasWilliams2023]
-/

public section

namespace Cslib.Complexity.MissingString

open Cslib.Circuits.Boolean

/-! ### 1. The `Missing-String` problem and exact combinatorial boundaries -/

/-- A string `y : Fin N → Bool` solves `Missing-String` on a list `L : Fin M → Fin N → Bool` when
`y` does not equal any row `L j`. -/
@[expose] def AvoidsTable {M N : ℕ} (L : Fin M → Fin N → Bool) (y : Fin N → Bool) : Prop :=
  ∀ j : Fin M, y ≠ L j

/-- Totality of `Missing-String` whenever `M < 2 ^ N` (pigeonhole principle). -/
theorem exists_avoidsTable {M N : ℕ} (L : Fin M → Fin N → Bool) (h : M < 2 ^ N) :
    ∃ y : Fin N → Bool, AvoidsTable L y := by
  by_contra hno
  unfold AvoidsTable at hno
  push Not at hno
  have hsurj : Function.Surjective L := fun y => by
    obtain ⟨j, hj⟩ := hno y
    exact ⟨j, hj.symm⟩
  have hcard := Fintype.card_le_of_surjective L hsurj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  omega

/-- Exact upper boundary: if `L` is surjective onto `Fin N → Bool` (possible when `M ≥ 2 ^ N`),
no missing string exists. -/
theorem not_exists_avoidsTable_of_surjective {M N : ℕ} {L : Fin M → Fin N → Bool}
    (hsurj : Function.Surjective L) : ¬ ∃ y : Fin N → Bool, AvoidsTable L y := by
  rintro ⟨y, hy⟩
  obtain ⟨j, hj⟩ := hsurj y
  exact hy j hj.symm

/-- Exact uniqueness boundary: if `L : Fin M → Fin N → Bool` is injective with `M + 1 = 2 ^ N`,
there is a unique missing string `y : Fin N → Bool`. -/
theorem unique_avoidsTable_of_card_pred {M N : ℕ} {L : Fin M → Fin N → Bool}
    (hinj : Function.Injective L) (hM : M + 1 = 2 ^ N) :
    ∃! y : Fin N → Bool, AvoidsTable L y := by
  classical
  obtain ⟨y, hy⟩ := exists_avoidsTable L (by omega)
  refine ⟨y, hy, fun z hz => ?_⟩
  by_contra hne
  let img : Finset (Fin N → Bool) := Finset.univ.image L
  have himg_card : img.card = M := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hy_not : y ∉ img := by
    simp only [img, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun j hj => hy j hj.symm
  have hz_not : z ∉ img := by
    simp only [img, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun j hj => hz j hj.symm
  have hsub : insert z (insert y img) ⊆ Finset.univ := Finset.subset_univ _
  have hz_not' : z ∉ insert y img := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hne, hz_not⟩
  have hcard_le : (insert z (insert y img)).card ≤ (Finset.univ : Finset (Fin N → Bool)).card :=
    Finset.card_le_card hsub
  have huniv : (Finset.univ : Finset (Fin N → Bool)).card = 2 ^ N := by
    simp [Fintype.card_bool, Fintype.card_fin]
  finset_card

/-! ### 2. Column-probing decision-tree subroutine over `Cslib.DecisionTree` -/

private def treeLeaves {ι β : Type*} : DecisionTree ι β → List β
  | .leaf a => [a]
  | .node _ onFalse onTrue => treeLeaves onFalse ++ treeLeaves onTrue

private theorem mem_treeLeaves_map {ι α β : Type*} {f : α → β} {t : DecisionTree ι α} {b : β}
    (hb : b ∈ treeLeaves (t.map f)) : ∃ a ∈ treeLeaves t, f a = b := by
  induction t with
  | leaf a =>
    simp only [DecisionTree.map, treeLeaves, List.mem_singleton] at hb ⊢
    exact ⟨a, rfl, hb.symm⟩
  | node _ _ _ ihF ihT =>
    simp only [DecisionTree.map, treeLeaves, List.mem_append] at hb ⊢
    rcases hb with hF | hT
    · obtain ⟨a, ha, rfl⟩ := ihF hF
      exact ⟨a, Or.inl ha, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := ihT hT
      exact ⟨a, Or.inr ha, rfl⟩

private theorem depth_bind_le_of_mem_treeLeaves {ι α β : Type*} (t : DecisionTree ι α)
    (k : α → DecisionTree ι β) {B : ℕ}
    (hk : ∀ a ∈ treeLeaves t, (k a).depth ≤ B) :
    (t.bind k).depth ≤ t.depth + B := by
  induction t with
  | leaf a =>
    simpa only [DecisionTree.leaf_bind, DecisionTree.depth_leaf, Nat.zero_add] using
      hk a (by simp [treeLeaves])
  | node _ _ _ ihF ihT =>
    simp only [DecisionTree.node_bind, DecisionTree.depth_node]
    have hF := ihF fun a ha => hk a (List.mem_append_left _ ha)
    have hT := ihT fun a ha => hk a (List.mem_append_right _ ha)
    omega

/-- Probe column `col` on every row in `active`, partitioning `active` into
`(zeros, ones)` in exactly `active.length` queries using canonical `Cslib.DecisionTree`. -/
@[expose] def probeColumn {M N : ℕ} (col : Fin N) :
    List (Fin M) → DecisionTree (Fin M × Fin N) (List (Fin M) × List (Fin M))
  | [] => .leaf ([], [])
  | j :: rest =>
      .node (j, col)
        ((probeColumn col rest).map fun p => (j :: p.1, p.2))
        ((probeColumn col rest).map fun p => (p.1, j :: p.2))

theorem depth_probeColumn {M N : ℕ} (col : Fin N) (active : List (Fin M)) :
    (probeColumn col active).depth = active.length := by
  induction active with
  | nil => rfl
  | cons j rest ih =>
    simp only [probeColumn, DecisionTree.depth_node, DecisionTree.depth_map, ih, max_self,
      List.length_cons]

theorem eval_probeColumn {M N : ℕ} (col : Fin N) (active : List (Fin M))
    (L : Fin M → Fin N → Bool) :
    (probeColumn col active).eval (fun p => L p.1 p.2) =
      (active.filter fun j => !L j col, active.filter fun j => L j col) := by
  induction active with
  | nil => rfl
  | cons j rest ih =>
    simp only [probeColumn, DecisionTree.eval_node, DecisionTree.eval_map, ih, List.filter_cons]
    cases h : L j col <;> simp

private theorem treeLeaves_probeColumn_length_add {M N : ℕ} (col : Fin N) (active : List (Fin M)) :
    ∀ p ∈ treeLeaves (probeColumn col active), p.1.length + p.2.length = active.length := by
  induction active with
  | nil =>
    intro p hp
    simp only [probeColumn, treeLeaves, List.mem_singleton] at hp
    subst hp
    rfl
  | cons j rest ih =>
    intro p hp
    simp only [probeColumn, treeLeaves, List.mem_append] at hp
    rcases hp with hF | hT
    · obtain ⟨q, hq, rfl⟩ := mem_treeLeaves_map hF
      have := ih q hq
      simp only [List.length_cons]
      omega
    · obtain ⟨q, hq, rfl⟩ := mem_treeLeaves_map hT
      have := ih q hq
      simp only [List.length_cons]
      omega

/-! ### 3. List-level greedy minority-bit halving and `≤ 2 * M`-probe tree -/

/-- One greedy minority-bit step on a list of active elements `active` with Boolean predicate `bit`:
chooses `true` iff strictly fewer active elements evaluate to `true` than to `false`, and returns
`(chosenBit, survivingActive)`. -/
@[expose] def greedyMinorityStep {α : Type*} (bit : α → Bool) (active : List α) :
    Bool × List α :=
  let zeros := active.filter fun a => !bit a
  let ones := active.filter fun a => bit a
  if ones.length < zeros.length then (true, ones) else (false, zeros)

theorem greedyMinorityStep_length_le_div_two {α : Type*} (bit : α → Bool) (active : List α) :
    (greedyMinorityStep bit active).2.length ≤ active.length / 2 := by
  have hsum : (active.filter fun a => !bit a).length + (active.filter fun a => bit a).length =
      active.length := by
    induction active with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.filter_cons, List.length_cons]
      cases bit a <;> simp <;> omega
  simp only [greedyMinorityStep]
  split_ifs <;> dsimp only <;> omega

theorem mem_greedyMinorityStep_snd_iff {α : Type*} (bit : α → Bool) (active : List α) (a : α) :
    a ∈ (greedyMinorityStep bit active).2 ↔
      a ∈ active ∧ bit a = (greedyMinorityStep bit active).1 := by
  simp only [greedyMinorityStep]
  split_ifs <;> simp [List.mem_filter]

/-- Iterated greedy minority-bit run over a sequence of predicates `bits : List (α → Bool)`,
returning `(chosenBits, finalActive)`. -/
@[expose] def greedyMinorityRun {α : Type*} :
    List (α → Bool) → List α → List Bool × List α
  | [], active => ([], active)
  | bit :: rest, active =>
      if active.isEmpty then
        (List.replicate (rest.length + 1) false, [])
      else
        let step := greedyMinorityStep bit active
        let tail := greedyMinorityRun rest step.2
        (step.1 :: tail.1, tail.2)

theorem length_greedyMinorityRun_fst {α : Type*} (bits : List (α → Bool)) (active : List α) :
    (greedyMinorityRun bits active).1.length = bits.length := by
  induction bits generalizing active with
  | nil => rfl
  | cons bit rest ih =>
    simp only [greedyMinorityRun]
    split_ifs
    · simp
    · simp only [List.length_cons, ih]

theorem length_greedyMinorityRun_snd_le {α : Type*} (bits : List (α → Bool)) (active : List α) :
    (greedyMinorityRun bits active).2.length ≤ active.length / 2 ^ bits.length := by
  induction bits generalizing active with
  | nil => simp [greedyMinorityRun]
  | cons bit rest ih =>
    simp only [greedyMinorityRun]
    split_ifs
    · simp
    · have h1 := ih (greedyMinorityStep bit active).2
      have h2 := greedyMinorityStep_length_le_div_two bit active
      have h3 : (greedyMinorityStep bit active).2.length / 2 ^ rest.length ≤
          (active.length / 2) / 2 ^ rest.length := Nat.div_le_div_right h2
      rw [Nat.div_div_eq_div_mul, mul_comm, ← pow_succ] at h3
      simpa only [List.length_cons] using h1.trans h3

theorem greedyMinorityRun_snd_eq_nil_of_lt {α : Type*} (bits : List (α → Bool)) (active : List α)
    (hlt : active.length < 2 ^ bits.length) :
    (greedyMinorityRun bits active).2 = [] := by
  have hle := length_greedyMinorityRun_snd_le bits active
  have hzero : active.length / 2 ^ bits.length = 0 := Nat.div_eq_of_lt hlt
  exact List.eq_nil_of_length_eq_zero (by omega)

theorem mem_greedyMinorityRun_snd_of_agrees {α : Type*} (bits : List (α → Bool)) (active : List α)
    {a : α} (ha : a ∈ active)
    (hagree : ∀ k (hk : k < bits.length),
      bits[k] a = (greedyMinorityRun bits active).1.getD k false) :
    a ∈ (greedyMinorityRun bits active).2 := by
  induction bits generalizing active with
  | nil => simpa [greedyMinorityRun] using ha
  | cons bit rest ih =>
    have hne : active.isEmpty = false := by
      cases active with
      | nil => simp at ha
      | cons _ _ => rfl
    simp only [greedyMinorityRun, hne, Bool.false_eq_true, ↓reduceIte] at hagree ⊢
    have h0 : bit a = (greedyMinorityStep bit active).1 := by
      have h := hagree 0 (Nat.zero_lt_succ _)
      simpa only [List.getElem_cons_zero, List.getD_cons_zero] using h
    have ha' : a ∈ (greedyMinorityStep bit active).2 :=
      (mem_greedyMinorityStep_snd_iff bit active a).2 ⟨ha, h0⟩
    refine ih (greedyMinorityStep bit active).2 ha' fun k hk => ?_
    have h := hagree (k + 1) (Nat.succ_lt_succ hk)
    simpa only [List.getElem_cons_succ, List.getD_cons_succ] using h

/-- If `active.length < 2 ^ bits.length`, then for every `a ∈ active`, some coordinate `k` of
`greedyMinorityRun bits active` disagrees with `bits[k] a`. -/
theorem exists_disagree_greedyMinorityRun {α : Type*} (bits : List (α → Bool)) (active : List α)
    (hlt : active.length < 2 ^ bits.length) {a : α} (ha : a ∈ active) :
    ∃ (k : ℕ) (hk : k < bits.length),
      bits[k] a ≠ (greedyMinorityRun bits active).1.getD k false := by
  by_contra h
  push Not at h
  have hmem := mem_greedyMinorityRun_snd_of_agrees bits active ha h
  rw [greedyMinorityRun_snd_eq_nil_of_lt bits active hlt] at hmem
  simp at hmem

/-- Greedy minority-bit query tree over an explicit active row list `active` and column list
`cols`, returning the list of chosen bits (of length `cols.length`). When `active = []`, terminates
immediately with `0` probes. -/
@[expose] def greedyColsTree {M N : ℕ} :
    List (Fin N) → List (Fin M) → DecisionTree (Fin M × Fin N) (List Bool)
  | [], _ => .leaf []
  | col :: rest, active =>
      if active.isEmpty then
        .leaf (List.replicate (rest.length + 1) false)
      else
        (probeColumn col active).bind fun p =>
          let b := decide (p.2.length < p.1.length)
          let nextActive := if b then p.2 else p.1
          (greedyColsTree rest nextActive).map (b :: ·)

theorem eval_greedyColsTree {M N : ℕ} (cols : List (Fin N)) (active : List (Fin M))
    (L : Fin M → Fin N → Bool) :
    (greedyColsTree cols active).eval (fun p => L p.1 p.2) =
      (greedyMinorityRun (cols.map fun c j => L j c) active).1 := by
  induction cols generalizing active with
  | nil => rfl
  | cons col rest ih =>
    simp only [greedyColsTree, greedyMinorityRun, List.map_cons]
    split_ifs with hempty
    · simp only [DecisionTree.eval_leaf, List.length_map]
    · simp only [DecisionTree.eval_bind, eval_probeColumn, DecisionTree.eval_map,
        greedyMinorityStep]
      by_cases hlt :
          (active.filter fun j => L j col).length < (active.filter fun j => !L j col).length
      · simp [hlt, ih]
      · simp [hlt, ih]

private theorem depth_greedyColsTree_aux {M N : ℕ} (cols : List (Fin N)) (active : List (Fin M)) :
    (greedyColsTree cols active).depth ≤ if active.isEmpty then 0 else 2 * active.length - 1 := by
  induction cols generalizing active with
  | nil =>
    simp only [greedyColsTree, DecisionTree.depth_leaf]
    split_ifs <;> omega
  | cons col rest ih =>
    simp only [greedyColsTree]
    split_ifs with hempty
    · simp [DecisionTree.depth_leaf]
    · have hne : active ≠ [] := by
        cases active with
        | nil => simp at hempty
        | cons _ _ => exact List.cons_ne_nil _ _
      have hpos : 1 ≤ active.length := List.length_pos_of_ne_nil hne
      set B := if active.length / 2 = 0 then 0 else 2 * (active.length / 2) - 1
      have hbind := depth_bind_le_of_mem_treeLeaves (probeColumn col active)
        (fun p =>
          (greedyColsTree rest (if decide (p.2.length < p.1.length) = true then p.2 else p.1)).map
            (decide (p.2.length < p.1.length) :: ·))
        (B := B)
        (fun p hp => by
          have hsum := treeLeaves_probeColumn_length_add col active p hp
          rw [DecisionTree.depth_map]
          set nextActive := if decide (p.2.length < p.1.length) = true then p.2 else p.1
          have hnext_le : nextActive.length ≤ active.length / 2 := by
            dsimp only [nextActive]
            by_cases hlt : p.2.length < p.1.length
            · simp only [hlt, decide_true, ↓reduceIte]; omega
            · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
          have hrec := ih nextActive
          by_cases hnext_empty : nextActive.isEmpty = true
          · simp only [hnext_empty, ↓reduceIte] at hrec
            exact hrec.trans (Nat.zero_le B)
          · have hrec' : (greedyColsTree rest nextActive).depth ≤ 2 * nextActive.length - 1 := by
              simpa [hnext_empty] using hrec
            have hnext_pos : 1 ≤ nextActive.length := by
              cases hna : nextActive with
              | nil => simp [hna] at hnext_empty
              | cons _ _ => simp
            have hdiv_ne : active.length / 2 ≠ 0 := by omega
            have hB : B = 2 * (active.length / 2) - 1 := by
              simp only [B, hdiv_ne, ↓reduceIte]
            omega)
      rw [depth_probeColumn] at hbind
      by_cases hdiv : active.length / 2 = 0
      · have hB : B = 0 := by simp only [B, hdiv, ↓reduceIte]
        omega
      · have hB : B = 2 * (active.length / 2) - 1 := by simp only [B, hdiv, ↓reduceIte]
        omega

/-- Worst-case probe bound for `greedyColsTree`: at most `2 * active.length` probes. -/
theorem depth_greedyColsTree_le {M N : ℕ} (cols : List (Fin N)) (active : List (Fin M)) :
    (greedyColsTree cols active).depth ≤ 2 * active.length := by
  have h := depth_greedyColsTree_aux cols active
  split_ifs at h <;> omega

/-- Sharp worst-case probe bound for `greedyColsTree` on non-empty `active`: strictly at most
`2 * active.length - 1` probes. -/
theorem depth_greedyColsTree_le_pred {M N : ℕ} (cols : List (Fin N)) (active : List (Fin M))
    (hne : active ≠ []) :
    (greedyColsTree cols active).depth ≤ 2 * active.length - 1 := by
  have h := depth_greedyColsTree_aux cols active
  have hne' : active.isEmpty = false := by
    cases active with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  simpa only [hne', Bool.false_eq_true, ↓reduceIte] using h

/-- Full greedy minority-bit missing-string query tree on `M` strings of length `N`
([Vyas and Williams][VyasWilliams2023]). -/
@[expose] def greedyMissingTree (M N : ℕ) : DecisionTree (Fin M × Fin N) (Fin N → Bool) :=
  (greedyColsTree (List.finRange N) (List.finRange M)).map fun bits i => bits.getD i.val false

/-- Correctness of `greedyMissingTree`: whenever `M < 2 ^ N`, the returned string avoids `L`. -/
theorem greedyMissingTree_avoids {M N : ℕ} (L : Fin M → Fin N → Bool) (h : M < 2 ^ N) :
    AvoidsTable L ((greedyMissingTree M N).eval (fun p => L p.1 p.2)) := by
  intro j heq
  have hlt : (List.finRange M).length < 2 ^ ((List.finRange N).map fun c j => L j c).length := by
    simpa only [List.length_finRange, List.length_map] using h
  obtain ⟨k, hk, hdis⟩ := exists_disagree_greedyMinorityRun
    ((List.finRange N).map fun c j => L j c) (List.finRange M) hlt (List.mem_finRange j)
  have hkN : k < N := by simpa only [List.length_map, List.length_finRange] using hk
  have hget : ((List.finRange N).map fun c j => L j c)[k] j = L j ⟨k, hkN⟩ := by
    simp
  rw [hget] at hdis
  have heval : ((greedyMissingTree M N).eval (fun p => L p.1 p.2)) ⟨k, hkN⟩ =
      (greedyMinorityRun ((List.finRange N).map fun c j => L j c) (List.finRange M)).1.getD k
        false := by
    simp only [greedyMissingTree, DecisionTree.eval_map, eval_greedyColsTree]
  have hjk : ((greedyMissingTree M N).eval (fun p => L p.1 p.2)) ⟨k, hkN⟩ = L j ⟨k, hkN⟩ :=
    congrFun heq ⟨k, hkN⟩
  exact hdis (hjk.symm.trans heval)

/-- Worst-case query bound for `greedyMissingTree`: at most `2 * M` probes. -/
theorem greedyMissingTree_depth_le (M N : ℕ) :
    (greedyMissingTree M N).depth ≤ 2 * M := by
  simpa only [greedyMissingTree, DecisionTree.depth_map, List.length_finRange] using
    depth_greedyColsTree_le (List.finRange N) (List.finRange M)

/-- Sharp worst-case query bound for `greedyMissingTree` (`M ≥ 1`): at most `2 * M - 1` probes. -/
theorem greedyMissingTree_depth_le_pred {M N : ℕ} (hM : 1 ≤ M) :
    (greedyMissingTree M N).depth ≤ 2 * M - 1 := by
  have hne : List.finRange M ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_finRange, List.length_nil] at this
    omega
  simpa only [greedyMissingTree, DecisionTree.depth_map, List.length_finRange] using
    depth_greedyColsTree_le_pred (List.finRange N) (List.finRange M) hne

/-! ### 4. Block-partitioned `O(K log K)`-probe local algorithm (`VyasWilliams2023`) -/

/-- Explicit block length `ℓ(K) = ⌊log₂(K + 1)⌋ + ⌊log₂(⌊log₂(K + 1)⌋ + 4)⌋ + 4 = O(log K)` for
the block-partitioned local `Missing-String` algorithm. -/
@[expose] def blockLen (K : ℕ) : ℕ :=
  Nat.log 2 (K + 1) + Nat.log 2 (Nat.log 2 (K + 1) + 4) + 4

theorem four_le_blockLen (K : ℕ) : 4 ≤ blockLen K := by
  unfold blockLen; omega

theorem blockLen_le (K : ℕ) : blockLen K ≤ 2 * (Nat.log 2 (K + 1) + 4) := by
  unfold blockLen
  have hlog : Nat.log 2 (Nat.log 2 (K + 1) + 4) ≤ Nat.log 2 (K + 1) + 4 :=
    Nat.log_le_self 2 _
  omega

/-- Key block-sizing inequality: `2 * K * blockLen K < 2 ^ blockLen K` for every `K : ℕ`. -/
theorem two_mul_mul_blockLen_lt_two_pow (K : ℕ) :
    2 * K * blockLen K < 2 ^ blockLen K := by
  set a := Nat.log 2 (K + 1)
  set b := Nat.log 2 (a + 4)
  have hpow_a : K + 1 < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by decide) (K + 1)
  have hpow_b : a + 4 < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) (a + 4)
  have hbl : blockLen K ≤ 2 * (a + 4) := blockLen_le K
  have h1 : 2 * K * blockLen K < 4 * (K + 1) * (a + 4) := by
    have hKlt : 2 * K < 2 * (K + 1) := by omega
    have h2 : 2 * K * blockLen K ≤ 2 * K * (2 * (a + 4)) := Nat.mul_le_mul_left _ hbl
    have h3 : 2 * K * (2 * (a + 4)) < 2 * (K + 1) * (2 * (a + 4)) :=
      Nat.mul_lt_mul_of_pos_right hKlt (by omega)
    linarith
  have h2 : 4 * (K + 1) * (a + 4) ≤ 2 ^ (a + b + 4) := by
    have hmul : (K + 1) * (a + 4) ≤ 2 ^ (a + 1) * 2 ^ (b + 1) :=
      Nat.mul_le_mul hpow_a.le hpow_b.le
    calc 4 * (K + 1) * (a + 4) = 4 * ((K + 1) * (a + 4)) := by ring
      _ ≤ 4 * (2 ^ (a + 1) * 2 ^ (b + 1)) := Nat.mul_le_mul_left 4 hmul
      _ = 2 ^ (a + b + 4) := by rw [← pow_add]; ring
  exact h1.trans_le h2

/-- Number of full length-`blockLen K` blocks inside `N` coordinates. -/
@[expose] def numBlocks (N K : ℕ) : ℕ := N / blockLen K

/-- Rows assigned to block `g`: all `j : Fin M` with `j.val % numBlocks N K = g`. -/
@[expose] def blockGroup (M N K g : ℕ) : List (Fin M) :=
  (List.finRange M).filter fun j => j.val % numBlocks N K == g

private theorem length_filter_mod_eq_le (M B g : ℕ) :
    ((List.finRange M).filter fun j => j.val % B == g).length ≤ M / B + 1 := by
  have hcard :
      ((List.finRange M).filter fun j => j.val % B == g).length ≤
        (Finset.univ.filter fun j : Fin M => j.val % B = g).card := by
    have hnodup : ((List.finRange M).filter fun j => j.val % B == g).Nodup :=
      (List.nodup_finRange M).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_le_card fun j hj => ?_
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hj
  refine hcard.trans ?_
  let f : {j : Fin M // j.val % B = g} → Fin (M / B + 1) :=
    fun j => ⟨j.val.val / B, Nat.lt_succ_of_le (Nat.div_le_div_right j.val.isLt.le)⟩
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Fin.ext
    have hq : a.val.val / B = b.val.val / B := congrArg Fin.val hab
    have hr : a.val.val % B = b.val.val % B := a.property.trans b.property.symm
    have ha := Nat.div_add_mod a.val.val B
    have hb := Nat.div_add_mod b.val.val B
    rw [← ha, ← hb, hq, hr]
  have hsub := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_subtype, Fintype.card_fin] at hsub
  exact hsub

/-- Each block group has at most `2 * K * blockLen K` rows when `1 ≤ K`, `M ≤ K * N`, and
`blockLen K ≤ N`. -/
theorem length_blockGroup_le {M N K : ℕ} (hK : 1 ≤ K) (hM : M ≤ K * N) (hN : blockLen K ≤ N)
    (g : ℕ) :
    (blockGroup M N K g).length ≤ 2 * K * blockLen K := by
  set ℓ := blockLen K
  set B := numBlocks N K
  have hℓpos : 0 < ℓ := by have := four_le_blockLen K; omega
  have hBpos : 0 < B := Nat.div_pos hN hℓpos
  have h1 := length_filter_mod_eq_le M B g
  have hN_lt : N < (B + 1) * ℓ := by
    have hdm : B * ℓ + N % ℓ = N := by
      rw [mul_comm]
      exact Nat.div_add_mod N ℓ
    have hmod : N % ℓ < ℓ := Nat.mod_lt N hℓpos
    have hadd : (B + 1) * ℓ = B * ℓ + ℓ := by ring
    omega
  have hN_lt2 : N < 2 * B * ℓ := by
    have hle : (B + 1) * ℓ ≤ 2 * B * ℓ := by
      have : B + 1 ≤ 2 * B := by omega
      calc (B + 1) * ℓ ≤ (2 * B) * ℓ := Nat.mul_le_mul_right ℓ this
        _ = 2 * B * ℓ := by ring
    exact hN_lt.trans_le hle
  have hM_lt : M < B * (2 * K * ℓ) := by
    calc M ≤ K * N := hM
      _ < K * (2 * B * ℓ) := Nat.mul_lt_mul_of_pos_left hN_lt2 (by omega)
      _ = B * (2 * K * ℓ) := by ring
  have hdiv : M / B < 2 * K * ℓ := (Nat.div_lt_iff_lt_mul hBpos).2 (by rw [mul_comm]; exact hM_lt)
  exact h1.trans (Nat.succ_le_of_lt hdiv)

/-- The `blockLen K` column coordinates belonging to block `g`. -/
@[expose] def blockCols (N K g : ℕ) (hg : (g + 1) * blockLen K ≤ N) : List (Fin N) :=
  (List.finRange (blockLen K)).map fun off =>
    ⟨g * blockLen K + off.val, by
      have hoff := off.isLt
      have : (g + 1) * blockLen K = g * blockLen K + blockLen K := by ring
      omega⟩

theorem length_blockCols (N K g : ℕ) (hg : (g + 1) * blockLen K ≤ N) :
    (blockCols N K g hg).length = blockLen K := by
  simp [blockCols]

/-- Local bit-query algorithm for `Missing-String` ([Vyas and Williams][VyasWilliams2023]):
computes the single output bit at coordinate `i : Fin N` using only rows assigned to
block `i.val / blockLen K`. -/
@[expose] def localMissingBitTree (M N K : ℕ) (i : Fin N) :
    DecisionTree (Fin M × Fin N) Bool :=
  let ℓ := blockLen K
  let g := i.val / ℓ
  let off := i.val % ℓ
  if hg : (g + 1) * ℓ ≤ N then
    (greedyColsTree (blockCols N K g hg) (blockGroup M N K g)).map fun bits =>
      bits.getD off false
  else
    .leaf false

/-- The global `N`-bit string assembled coordinatewise from `localMissingBitTree`. -/
@[expose] def localMissingString (M N K : ℕ) (L : Fin M → Fin N → Bool) : Fin N → Bool :=
  fun i => (localMissingBitTree M N K i).eval (fun p => L p.1 p.2)

/-- Correctness of the `O(K log K)`-probe local algorithm ([Vyas and Williams][VyasWilliams2023]):
for every `1 ≤ K`, `M ≤ K * N`, and `blockLen K ≤ N`, `localMissingString M N K L`
avoids every row of `L`. -/
theorem localMissingString_avoids {M N K : ℕ} (hK : 1 ≤ K) (hM : M ≤ K * N) (hN : blockLen K ≤ N)
    (L : Fin M → Fin N → Bool) :
    AvoidsTable L (localMissingString M N K L) := by
  intro j heq
  set ℓ := blockLen K
  set B := numBlocks N K
  have hℓpos : 0 < ℓ := by have := four_le_blockLen K; omega
  have hBpos : 0 < B := Nat.div_pos hN hℓpos
  set g := j.val % B
  have hg_lt : g < B := Nat.mod_lt j.val hBpos
  have hg_bound : (g + 1) * ℓ ≤ N := by
    have hle : (g + 1) * ℓ ≤ B * ℓ := Nat.mul_le_mul_right ℓ hg_lt
    exact hle.trans (Nat.div_mul_le_self N ℓ)
  have hj_mem : j ∈ blockGroup M N K g := by
    simp only [blockGroup, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
    rfl
  have hgrp_lt : (blockGroup M N K g).length <
      2 ^ ((blockCols N K g hg_bound).map fun c r => L r c).length := by
    rw [List.length_map, length_blockCols]
    exact (length_blockGroup_le hK hM hN g).trans_lt (two_mul_mul_blockLen_lt_two_pow K)
  obtain ⟨k, hk, hdis⟩ := exists_disagree_greedyMinorityRun
    ((blockCols N K g hg_bound).map fun c r => L r c) (blockGroup M N K g) hgrp_lt hj_mem
  have hkℓ : k < ℓ := by simpa only [List.length_map, length_blockCols] using hk
  have hi_lt : g * ℓ + k < N := by
    have : (g + 1) * ℓ = g * ℓ + ℓ := by ring
    omega
  let i : Fin N := ⟨g * ℓ + k, hi_lt⟩
  have hi_div : i.val / ℓ = g := by
    dsimp only [i]
    rw [mul_comm g ℓ, Nat.mul_add_div hℓpos, Nat.div_eq_of_lt hkℓ, add_zero]
  have hi_mod : i.val % ℓ = k := by
    dsimp only [i]
    rw [mul_comm g ℓ, Nat.mul_add_mod, Nat.mod_eq_of_lt hkℓ]
  have hget : ((blockCols N K g hg_bound).map fun c r => L r c)[k] j = L j i := by
    rw [List.getElem_map]
    congr 1
    apply Fin.ext
    simp [blockCols, i, ℓ]
  rw [hget] at hdis
  have hloc : localMissingString M N K L i =
      (greedyMinorityRun ((blockCols N K g hg_bound).map fun c r => L r c)
        (blockGroup M N K g)).1.getD k false := by
    dsimp only [localMissingString, localMissingBitTree]
    change ((if hg : (i.val / ℓ + 1) * ℓ ≤ N then
        (greedyColsTree (blockCols N K (i.val / ℓ) hg) (blockGroup M N K (i.val / ℓ))).map
          fun bits => bits.getD (i.val % ℓ) false
      else .leaf false).eval (fun p => L p.1 p.2)) = _
    rw [hi_div, hi_mod]
    simp only [hg_bound, ↓reduceDIte, DecisionTree.eval_map, eval_greedyColsTree]
  have hij : localMissingString M N K L i = L j i := congrFun heq i
  exact hdis (hij.symm.trans hloc)

/-- Exact worst-case probe bound for `localMissingBitTree`: every individual output bit `i : Fin N`
is computed using at most `4 * K * blockLen K` bit probes. -/
theorem localMissingBitTree_depth_le {M N K : ℕ} (hK : 1 ≤ K) (hM : M ≤ K * N)
    (hN : blockLen K ≤ N) (i : Fin N) :
    (localMissingBitTree M N K i).depth ≤ 4 * K * blockLen K := by
  simp only [localMissingBitTree]
  split_ifs with hg
  · rw [DecisionTree.depth_map]
    have h1 := depth_greedyColsTree_le (blockCols N K (i.val / blockLen K) hg)
      (blockGroup M N K (i.val / blockLen K))
    have h2 := length_blockGroup_le hK hM hN (i.val / blockLen K)
    have h3 : 2 * (2 * K * blockLen K) = 4 * K * blockLen K := by ring
    omega
  · simp [DecisionTree.depth_leaf]

/-- Explicit `O(K log K)` probe bound for `localMissingBitTree`
([Vyas and Williams][VyasWilliams2023]). -/
theorem localMissingBitTree_depth_le_log {M N K : ℕ} (hK : 1 ≤ K) (hM : M ≤ K * N)
    (hN : blockLen K ≤ N) (i : Fin N) :
    (localMissingBitTree M N K i).depth ≤ 8 * K * (Nat.log 2 (K + 1) + 4) := by
  have h1 := localMissingBitTree_depth_le hK hM hN i
  have h2 := blockLen_le K
  have h3 : 4 * K * blockLen K ≤ 4 * K * (2 * (Nat.log 2 (K + 1) + 4)) :=
    Nat.mul_le_mul_left (4 * K) h2
  linarith

/-! ### 5. Dyadic block parameters and non-uniform lower-bound bridge -/

/-- Dyadic block exponent `r(α, β) = ⌊log₂(α + β + 2)⌋ + 2` for power-of-two blocks of length
`2 ^ r(α, β)` used in the native `MultiTapeTM` advice time hierarchy (`Hierarchy.AdviceTime`). -/
@[expose] def dyadicBlockExp (α β : ℕ) : ℕ :=
  Nat.log 2 (α + β + 2) + 2

/-- Dyadic block length `L(α, β) = 2 ^ dyadicBlockExp α β`. -/
@[expose] def dyadicBlockLen (α β : ℕ) : ℕ :=
  2 ^ dyadicBlockExp α β

theorem two_le_dyadicBlockExp (α β : ℕ) : 2 ≤ dyadicBlockExp α β := by
  unfold dyadicBlockExp; omega

/-- Every dyadic block has length strictly exceeding `α + β + 1 + dyadicBlockExp α β`, ensuring
that `2 ^ (α + β + 1 + r) < 2 ^ (2 ^ r)` candidates per block are completely eliminated by the
greedy minority-bit run. -/
theorem add_dyadicBlockExp_lt_dyadicBlockLen (α β : ℕ) :
    α + β + 1 + dyadicBlockExp α β < dyadicBlockLen α β := by
  unfold dyadicBlockLen dyadicBlockExp
  set u := α + β + 2
  have hu : 2 ≤ u := by omega
  have hpow : u < 2 ^ (Nat.log 2 u + 1) := Nat.lt_pow_succ_log_self (by decide) u
  have hlog : Nat.log 2 u < u := Nat.log_lt_self 2 (by omega)
  have h2 : 2 ^ (Nat.log 2 u + 2) = 2 * 2 ^ (Nat.log 2 u + 1) := by rw [pow_succ]; ring
  omega

/-- Linear upper bound on the dyadic block length: `2 ^ dyadicBlockExp α β ≤ 4 * (α + β + 2)`. -/
theorem dyadicBlockLen_le (α β : ℕ) : dyadicBlockLen α β ≤ 4 * (α + β + 2) := by
  unfold dyadicBlockLen dyadicBlockExp
  have hpow : 2 ^ Nat.log 2 (α + β + 2) ≤ α + β + 2 :=
    Nat.pow_log_le_self 2 (by omega)
  have h2 : 2 ^ (Nat.log 2 (α + β + 2) + 2) = 4 * 2 ^ Nat.log 2 (α + β + 2) := by
    rw [pow_add]; ring
  omega

/-- **Local `Missing-String` to non-uniform Boolean-function lower-bound transfer**
([Vyas and Williams][VyasWilliams2023]): for `1 ≤ K`, `M ≤ K * 2 ^ n`, and
`blockLen K ≤ 2 ^ n`, there exists a single family-oblivious adaptive query-tree family
`T : BitString n → DecisionTree (Fin M × Fin (2 ^ n)) Bool` of depth at most
`8 * K * (Nat.log 2 (K + 1) + 4)` such that, for *every* `M`-element family
`F : Fin M → BooleanFunction n`, evaluating `T` against the truth-table oracle of `F` yields a
Boolean function `f_F : BooleanFunction n` outside `Set.range F`. -/
theorem exists_hard_function_of_localMissing {n M K : ℕ}
    (hK : 1 ≤ K) (hM : M ≤ K * 2 ^ n) (hN : blockLen K ≤ 2 ^ n) :
    ∃ T : BitString n → DecisionTree (Fin M × Fin (2 ^ n)) Bool,
      (∀ x : BitString n, (T x).depth ≤ 8 * K * (Nat.log 2 (K + 1) + 4)) ∧
      ∀ F : Fin M → BooleanFunction n,
        ∀ j : Fin M,
          (fun x => (T x).eval (fun p => F p.1 ((BitString.equivFin n).symm p.2))) ≠ F j := by
  refine ⟨fun x => localMissingBitTree M (2 ^ n) K (BitString.equivFin n x),
    fun x => localMissingBitTree_depth_le_log hK hM hN (BitString.equivFin n x), ?_⟩
  intro F j hfj
  let L : Fin M → Fin (2 ^ n) → Bool := fun r i => F r ((BitString.equivFin n).symm i)
  apply localMissingString_avoids hK hM hN L j
  funext i
  have hx := congrFun hfj ((BitString.equivFin n).symm i)
  simpa only [localMissingString, L, Equiv.apply_symm_apply] using hx

end Cslib.Complexity.MissingString
