/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.MachineSimulation
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds

import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.Word
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Pippenger–Fischer (1979) `O((n + t) log(n + t))` circuit simulation of multi-tape Turing machines

Any deterministic `k`-tape Turing machine running in time `t(n)` on inputs of length `n` is
simulated by a De Morgan circuit—and hence also by a full binary-basis `B₂` circuit—of size
`O((n + t n + 2) * (⌊log₂(n + t n + 2)⌋ + 1))` [PippengerFischer1979, Sections 3–4],
[Wegener1987, Theorem 9.2.3], improving the `O((n + t n + 1) ^ 2)` tableau bound of
`CslibFrontier.Computability.Circuit.Boolean.MachineSimulation` [AroraBarak09, Theorem 6.6].
In particular, `DTIME(t) ⊆ SIZE(O((n + t) log(n + t)))`
(`Cslib.Circuits.Boolean.PippengerFischer.exists_mem_SIZE_nlogn_of_mem_DTIME`).

## Scope

This module directly synthesizes the `O((n + t) log(n + t))` Boolean circuit family using an
internal 2-adic hierarchical-tape circuit staging (`SimCfg`, parameterized by input length `n` and
step budget `T`). It does **not** formalize [PippengerFischer1979, Section 3]'s intermediate
oblivious-`MultiTapeTM` predicate or Turing-machine-to-oblivious-Turing-machine simulation.

## Construction overview

1. **Uniform bidirectional tapes:** The read-only input tape (with clamped boundary moves at
   positions `0` and `n + 1`) is represented over a 4-symbol alphabet (`InCell`: left boundary,
   right boundary, `false`, `true`) so boundary clamping is purely local to the cell under the
   head. The input tape and all `k` work tapes then share one symmetric tape structure
   `HierTape α K` (`head`, `left`, `right`), where each half-tape `HalfTape α K` partitions its
   cells into `K + 1` hierarchical levels `j = 0, …, K` of `5` slots holding `2 ^ j`-cell chunks
   with occupancy count `cnt ∈ {0, 1, 2, 3, 4, 5}`.
2. **2-adic rebalance schedule and exact invariant:** Setting `K := Nat.clog 2 (n + T + 4)` (so
   `T < 2 ^ K` and the initial tape holds `2 * (2 ^ (K + 1) - 1) ≥ n` cells), each step `s`
   (`1 ≤ s ≤ T`) performs:
   - a fixed-cost local TM transition and level-`0` shift (`O(1)` gates per tape);
   - for each level `j < K` with `2 ^ (j + 1) ∣ s`, a fixed-schedule rebalance between levels `j`
     and `j + 1` (`O(2 ^ j)` gates) that borrows one `2 ^ (j + 1)`-chunk when `cnt j ∈ {0, 1}` or
     pushes two `2 ^ j`-chunks when `cnt j ∈ {4, 5}`, preserving the concatenated cell list
     identically and restoring `cnt j ∈ {2, 3}`.
   By induction on `t`, every level satisfies `2 - levelBound t j ≤ cnt j ≤ 3 + levelBound t j`
   where `levelBound t j = (t % 2 ^ (j + 1)) / 2 ^ j ∈ {0, 1}`, ruling out underflow and overflow.
3. **Amortized circuit size `O((n + T) log(n + T))`:** Across `T` steps, level `j` is rebalanced
   exactly `T / 2 ^ (j + 1)` times at cost `O(2 ^ j)` each, summing to `O(K · T)` across all
   levels `j < K`, plus `O(2 ^ K) = O(n + T)` initialization gates. Lifting to `B₂`
   (`Cslib.Circuits.fullInterpretation (k := 2)`) uses `fullInterpretation_simulatesWithCost` at
   unit cost per gate.

## Main results

* `Cslib.Circuits.Boolean.PippengerFischer.complexity_slice_acceptedWithin_le_nlogn`:
  `O((n + t n + 2) * (⌊log₂(n + t n + 2)⌋ + 1))` De Morgan circuit simulation of
  `MachineSimulation.acceptedWithin tm t`.
* `Cslib.Circuits.Boolean.PippengerFischer.exists_complexity_slice_nlogn_of_computableInTime`:
  every Boolean function in `ComputableInTimeAndSpaceOfLength f enc encBool t s` agrees along `enc`
  with a language of De Morgan circuit complexity `O((n + t n + 2) * (⌊log₂(n + t n + 2)⌋ + 1))`.
* `Cslib.Circuits.Boolean.PippengerFischer.exists_mem_SIZE_nlogn_of_mem_DTIME`:
  canonical complexity-class inclusion
  `L ∈ DTIME encBits t → ∃ C, L ∈ SIZE (fun n => C * (n + t n + 2) * (⌊log₂(n + t n + 2)⌋ + 1))`.
* `Cslib.Circuits.Boolean.PippengerFischer.complexity_fullInterpretation_le_deMorgan`: full binary
  basis `B₂` complexity is at most De Morgan complexity.
* `Cslib.Circuits.Boolean.PippengerFischer.complexity_b2_slice_le_nlogn_of_computableInLinearTime`:
  linear-time `MultiTapeTM` decidability implies `O((n + 2) * (⌊log₂(n + 2)⌋ + 1))` `B₂` circuit
  complexity (`DTIME(O(n)) ⊆ SIZE_{B₂}(O(n log n))`).

## References

* [N. Pippenger, M. J. Fischer, *Relations Among Complexity Measures*, Sections 3–4, JACM
  26(2):361–381][PippengerFischer1979]
* [I. Wegener, *The Complexity of Boolean Functions*, Theorem 9.2.3][Wegener1987]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Theorem 6.6][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Boolean.PippengerFischer

open Turing Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Part 1: Hierarchical 2-adic tape blocks and exact list semantics -/

/-- A `2 ^ j`-cell tape chunk at level `j`. -/
private abbrev Chunk (α : Type*) (j : ℕ) : Type _ := Fin (2 ^ j) → α

/-- Split a level-`(j + 1)` chunk into its first (head-side) level-`j` half. -/
private def splitChunk₀ {α : Type*} {j : ℕ} (c : Chunk α (j + 1)) : Chunk α j :=
  fun i => c ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))⟩

/-- Split a level-`(j + 1)` chunk into its second (far-side) level-`j` half. -/
private def splitChunk₁ {α : Type*} {j : ℕ} (c : Chunk α (j + 1)) : Chunk α j :=
  fun i => c ⟨2 ^ j + i.val, by
    have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
    omega⟩

/-- Merge two level-`j` chunks into one level-`(j + 1)` chunk. -/
private def mergeChunk {α : Type*} {j : ℕ} (c₀ c₁ : Chunk α j) : Chunk α (j + 1) :=
  fun i => if h : i.val < 2 ^ j then c₀ ⟨i.val, h⟩
    else c₁ ⟨i.val - 2 ^ j, by
      have hi := i.isLt
      have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
      omega⟩

private theorem ofFn_splitChunk {α : Type*} {j : ℕ} (c : Chunk α (j + 1)) :
    List.ofFn (splitChunk₀ c) ++ List.ofFn (splitChunk₁ c) = List.ofFn c := by
  refine List.ext_getElem (by simp [pow_succ, mul_two]) fun i h₁ h₂ => ?_
  by_cases hi : i < 2 ^ j
  · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn, List.getElem_ofFn]
    rfl
  · have hlt : i < 2 ^ (j + 1) := by simpa using h₂
    have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
    rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn, List.getElem_ofFn]
    simp only [List.length_ofFn, splitChunk₁]
    congr 1
    exact Fin.ext (by dsimp only; omega)

private theorem ofFn_mergeChunk {α : Type*} {j : ℕ} (c₀ c₁ : Chunk α j) :
    List.ofFn (mergeChunk c₀ c₁) = List.ofFn c₀ ++ List.ofFn c₁ := by
  refine List.ext_getElem (by simp [pow_succ, mul_two]) fun i h₁ h₂ => ?_
  rw [List.getElem_ofFn]
  by_cases hi : i < 2 ^ j
  · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
    simp [mergeChunk, hi]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
    simp [mergeChunk, hi]

/-- A level-`j` block holding `cnt ∈ {0..5}` active chunks of width `2 ^ j` in slots `0..cnt-1`. -/
private structure Block (α : Type*) (j : ℕ) where
  cnt : Fin 6
  slots : Fin 5 → Chunk α j

/-- The active cells stored in a `Block`, ordered closest-to-head first. -/
private def Block.toList {α : Type*} {j : ℕ} (b : Block α j) : List α :=
  ((List.finRange 5).take b.cnt.val).flatMap fun r => List.ofFn (b.slots r)

private theorem Block.toList_eq_two {α : Type*} {j : ℕ} {b : Block α j} (h : b.cnt.val = 2) :
    b.toList = List.ofFn (b.slots 0) ++ List.ofFn (b.slots 1) := by
  simp [Block.toList, h, List.finRange_succ]

/-- Push a single cell onto the front of a level-0 block (safe whenever `b.cnt < 5`). -/
private def Block.push0 {α : Type*} (a : α) (b : Block α 0) : Block α 0 where
  cnt := if h : b.cnt.val < 5 then ⟨b.cnt.val + 1, by omega⟩ else b.cnt
  slots r :=
    match r with
    | ⟨0, _⟩ => fun _ => a
    | ⟨1, _⟩ => b.slots 0
    | ⟨2, _⟩ => b.slots 1
    | ⟨3, _⟩ => b.slots 2
    | ⟨4, _⟩ => b.slots 3

/-- Pop the front cell of a level-0 block (safe whenever `1 ≤ b.cnt`). -/
private def Block.pop0 {α : Type*} (b : Block α 0) : Block α 0 where
  cnt := if b.cnt.val > 0 then ⟨b.cnt.val - 1, by omega⟩ else b.cnt
  slots r :=
    match r with
    | ⟨0, _⟩ => b.slots 1
    | ⟨1, _⟩ => b.slots 2
    | ⟨2, _⟩ => b.slots 3
    | ⟨3, _⟩ => b.slots 4
    | ⟨4, _⟩ => b.slots 4

private theorem Block.toList_push0 {α : Type*} (a : α) {b : Block α 0} (hb : b.cnt.val ≤ 4) :
    (b.push0 a).toList = a :: b.toList := by
  rcases b with ⟨c, s⟩
  fin_cases c
  · simp [Block.toList, Block.push0, List.finRange_succ]
  · simp [Block.toList, Block.push0, List.finRange_succ]
  · simp [Block.toList, Block.push0, List.finRange_succ]
  · simp [Block.toList, Block.push0, List.finRange_succ]
  · simp [Block.toList, Block.push0, List.finRange_succ]
  · simp at hb

private theorem Block.toList_pop0 {α : Type*} {b : Block α 0} (hb : 1 ≤ b.cnt.val) :
    b.toList = b.slots 0 0 :: b.pop0.toList := by
  rcases b with ⟨c, s⟩
  fin_cases c
  · simp at hb
  · simp [Block.toList, Block.pop0, List.finRange_succ]
  · simp [Block.toList, Block.pop0, List.finRange_succ]
  · simp [Block.toList, Block.pop0, List.finRange_succ]
  · simp [Block.toList, Block.pop0, List.finRange_succ]
  · simp [Block.toList, Block.pop0, List.finRange_succ]

private def rebalanceFstCnt (cb : Fin 6) : Fin 6 :=
  match cb with
  | ⟨0, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => ⟨3, by omega⟩

private def rebalanceFstSlots {α : Type*} {j : ℕ} (cb : Fin 6) (sb : Fin 5 → Chunk α j)
    (sp0 : Chunk α (j + 1)) : Fin 5 → Chunk α j
  | ⟨0, _⟩ => if cb.val = 0 then splitChunk₀ sp0 else sb 0
  | ⟨1, _⟩ => if cb.val = 0 then splitChunk₁ sp0 else if cb.val = 1 then splitChunk₀ sp0 else sb 1
  | ⟨2, _⟩ => if cb.val = 1 then splitChunk₁ sp0 else sb 2
  | ⟨3, _⟩ => sb 3
  | ⟨4, _⟩ => sb 4

private def rebalanceSndCnt (cb cp : Fin 6) : Fin 6 :=
  if cb.val ≤ 1 then
    if cp.val > 0 then ⟨cp.val - 1, by omega⟩ else cp
  else if cb.val ≥ 4 then
    if h : cp.val < 5 then ⟨cp.val + 1, by omega⟩ else cp
  else cp

private def rebalanceSndSlots {α : Type*} {j : ℕ} (cb : Fin 6) (sb : Fin 5 → Chunk α j)
    (sp : Fin 5 → Chunk α (j + 1)) : Fin 5 → Chunk α (j + 1)
  | ⟨0, _⟩ =>
    if cb.val ≤ 1 then sp 1
    else if cb.val = 4 then mergeChunk (sb 2) (sb 3)
    else if cb.val = 5 then mergeChunk (sb 3) (sb 4)
    else sp 0
  | ⟨1, _⟩ => if cb.val ≤ 1 then sp 2 else if cb.val ≥ 4 then sp 0 else sp 1
  | ⟨2, _⟩ => if cb.val ≤ 1 then sp 3 else if cb.val ≥ 4 then sp 1 else sp 2
  | ⟨3, _⟩ => if cb.val ≤ 1 then sp 4 else if cb.val ≥ 4 then sp 2 else sp 3
  | ⟨4, _⟩ => if cb.val ≥ 4 then sp 3 else sp 4

/-- Rebalance adjacent levels `j` and `j + 1`: borrows `1` parent chunk (split into `2` child
chunks) when `b.cnt ∈ {0, 1}`, leaves unchanged when `b.cnt ∈ {2, 3}`, and merges `2` child chunks
into `1` parent chunk pushed onto the front of `p` when `b.cnt ∈ {4, 5}`. -/
private def rebalancePair {α : Type*} {j : ℕ} (b : Block α j) (p : Block α (j + 1)) :
    Block α j × Block α (j + 1) :=
  (⟨rebalanceFstCnt b.cnt, rebalanceFstSlots b.cnt b.slots (p.slots 0)⟩,
   ⟨rebalanceSndCnt b.cnt p.cnt, rebalanceSndSlots b.cnt b.slots p.slots⟩)

private theorem rebalancePair_cnt_fst {α : Type*} {j : ℕ} (b : Block α j) (p : Block α (j + 1)) :
    2 ≤ (rebalancePair b p).1.cnt.val ∧ (rebalancePair b p).1.cnt.val ≤ 3 := by
  rcases b with ⟨cb, sb⟩
  fin_cases cb <;> simp [rebalancePair, rebalanceFstCnt]

private theorem rebalancePair_cnt_snd {α : Type*} {j : ℕ} (b : Block α j) (p : Block α (j + 1))
    (hp1 : 1 ≤ p.cnt.val) (hp4 : p.cnt.val ≤ 4) :
    p.cnt.val - 1 ≤ (rebalancePair b p).2.cnt.val ∧
      (rebalancePair b p).2.cnt.val ≤ p.cnt.val + 1 := by
  rcases b with ⟨cb, sb⟩
  rcases p with ⟨cp, sp⟩
  fin_cases cb <;> fin_cases cp <;> simp [rebalancePair, rebalanceSndCnt] at hp1 hp4 ⊢

private theorem rebalancePair_toList {α : Type*} {j : ℕ} (b : Block α j) (p : Block α (j + 1))
    (hp1 : 1 ≤ p.cnt.val) (hp4 : p.cnt.val ≤ 4) :
    (rebalancePair b p).1.toList ++ (rebalancePair b p).2.toList = b.toList ++ p.toList := by
  rcases b with ⟨cb, sb⟩
  rcases p with ⟨cp, sp⟩
  have hsplit := ofFn_splitChunk (sp 0)
  have hm4 := ofFn_mergeChunk (sb 2) (sb 3)
  have hm5 := ofFn_mergeChunk (sb 3) (sb 4)
  fin_cases cb <;> fin_cases cp <;>
    simp [rebalancePair, rebalanceFstCnt, rebalanceFstSlots, rebalanceSndCnt,
      rebalanceSndSlots, Block.toList, List.finRange_succ, hsplit, hm4, hm5,
      List.append_assoc] at hp1 hp4 ⊢

/-- A one-sided hierarchical half-tape of height `K` (levels `0, …, K`). -/
private abbrev HalfTape (α : Type*) (K : ℕ) : Type _ := (j : Fin (K + 1)) → Block α j

/-- The cells of a half-tape, ordered closest-to-head first across levels `0, …, K`. -/
private def HalfTape.toList {α : Type*} {K : ℕ} (ht : HalfTape α K) : List α :=
  (List.finRange (K + 1)).flatMap fun j => (ht j).toList

/-- Apply `rebalancePair` at level `j` (`j < K`) and its parent `j + 1`. -/
private def rebalanceOne {α : Type*} {K : ℕ} (ht : HalfTape α K) (j : ℕ) (hj : j < K) :
    HalfTape α K :=
  let pair := rebalancePair (ht ⟨j, by omega⟩) (ht ⟨j + 1, by omega⟩)
  fun m =>
    if hm : m.val = j then hm ▸ pair.1
    else if hm' : m.val = j + 1 then hm' ▸ pair.2
    else ht m

private theorem rebalanceOne_apply_eq {α : Type*} {K : ℕ} (ht : HalfTape α K) (j : ℕ)
    (hj : j < K) :
    rebalanceOne ht j hj ⟨j, by omega⟩ =
      (rebalancePair (ht ⟨j, by omega⟩) (ht ⟨j + 1, by omega⟩)).1 := by
  simp [rebalanceOne]

private theorem rebalanceOne_apply_succ {α : Type*} {K : ℕ} (ht : HalfTape α K) (j : ℕ)
    (hj : j < K) :
    rebalanceOne ht j hj ⟨j + 1, by omega⟩ =
      (rebalancePair (ht ⟨j, by omega⟩) (ht ⟨j + 1, by omega⟩)).2 := by
  simp [rebalanceOne]

private theorem rebalanceOne_apply_ne {α : Type*} {K : ℕ} (ht : HalfTape α K) (j : ℕ)
    (hj : j < K) (m : Fin (K + 1)) (h1 : m.val ≠ j) (h2 : m.val ≠ j + 1) :
    rebalanceOne ht j hj m = ht m := by
  simp [rebalanceOne, h1, h2]

private theorem flatMap_finRange_split {α : Type*} {N : ℕ} (f : Fin N → List α) {j : ℕ}
    (hj : j + 1 < N) :
    (List.finRange N).flatMap f =
      ((List.finRange N).take j).flatMap f ++
        (f ⟨j, by omega⟩ ++ f ⟨j + 1, hj⟩) ++
        ((List.finRange N).drop (j + 2)).flatMap f := by
  have h1 : List.finRange N = (List.finRange N).take j ++
      ([⟨j, by omega⟩, ⟨j + 1, hj⟩] ++ (List.finRange N).drop (j + 2)) := by
    refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
    simp only [List.getElem_finRange]
    by_cases hij : i < j
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_finRange]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_take, List.length_finRange, Nat.min_eq_left (by omega : j ≤ N)]
      by_cases hij0 : i = j
      · subst hij0
        simp
      · by_cases hij1 : i = j + 1
        · subst hij1
          simp [show j + 1 - j = 1 by omega]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_drop, List.getElem_finRange]
          exact Fin.ext (by simp; omega)
  conv_lhs => rw [h1]
  simp [List.flatMap_append, List.append_assoc]

private theorem HalfTape.toList_rebalanceOne {α : Type*} {K : ℕ} (ht : HalfTape α K) {j : ℕ}
    (hj : j < K) (hp1 : 1 ≤ (ht ⟨j + 1, by omega⟩).cnt.val)
    (hp4 : (ht ⟨j + 1, by omega⟩).cnt.val ≤ 4) :
    (rebalanceOne ht j hj).toList = ht.toList := by
  unfold HalfTape.toList
  rw [flatMap_finRange_split _ (show j + 1 < K + 1 by omega),
    flatMap_finRange_split (fun m => (ht m).toList) (show j + 1 < K + 1 by omega)]
  have hleft : ((List.finRange (K + 1)).take j).flatMap (fun m => (rebalanceOne ht j hj m).toList) =
      ((List.finRange (K + 1)).take j).flatMap (fun m => (ht m).toList) := by
    refine List.flatMap_congr fun m hm => ?_
    have hlt : m.val < j := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      simp only [List.length_take, List.length_finRange,
        Nat.min_eq_left (by omega : j ≤ K + 1)] at hi
      simp only [List.getElem_take, List.getElem_finRange]
      exact hi
    rw [rebalanceOne_apply_ne ht j hj m (by omega) (by omega)]
  have hright : ((List.finRange (K + 1)).drop (j + 2)).flatMap
      (fun m => (rebalanceOne ht j hj m).toList) =
      ((List.finRange (K + 1)).drop (j + 2)).flatMap (fun m => (ht m).toList) := by
    refine List.flatMap_congr fun m hm => ?_
    have hgt : j + 2 ≤ m.val := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      simp only [List.getElem_drop, List.getElem_finRange]
      exact Nat.le_add_right _ _
    rw [rebalanceOne_apply_ne ht j hj m (by omega) (by omega)]
  rw [hleft, hright, rebalanceOne_apply_eq, rebalanceOne_apply_succ,
    rebalancePair_toList _ _ hp1 hp4]

/-- Rebalance levels `0, …, m - 1` whenever `2 ^ (j + 1) ∣ stepNum`. -/
private def rebalanceUpTo {α : Type*} {K : ℕ} (stepNum : ℕ) :
    (m : ℕ) → m ≤ K → HalfTape α K → HalfTape α K
  | 0, _, ht => ht
  | m + 1, hm, ht =>
    let ht' := rebalanceUpTo stepNum m (by omega) ht
    if 2 ^ (m + 1) ∣ stepNum then rebalanceOne ht' m (by omega) else ht'

private def rebalanceHalfTape {α : Type*} {K : ℕ} (stepNum : ℕ) (ht : HalfTape α K) :
    HalfTape α K :=
  rebalanceUpTo stepNum K le_rfl ht

/-- Update level `0` of a half-tape. -/
private def HalfTape.update0 {α : Type*} {K : ℕ} (ht : HalfTape α K) (b0 : Block α 0) :
    HalfTape α K :=
  fun j => if hj : j.val = 0 then hj ▸ b0 else ht j

private theorem HalfTape.toList_update0 {α : Type*} {K : ℕ} (ht : HalfTape α K) (b0 : Block α 0) :
    (ht.update0 b0).toList = b0.toList ++ ((List.finRange (K + 1)).drop 1).flatMap
      fun j => (ht j).toList := by
  unfold HalfTape.toList
  conv_lhs => rw [List.finRange_succ, List.flatMap_cons]
  have h0 : (ht.update0 b0 0).toList = b0.toList := by simp [HalfTape.update0]
  have hdrop : (List.finRange (K + 1)).drop 1 = (List.finRange K).map Fin.succ := by
    rw [List.finRange_succ]
    simp
  have hrest : ((List.finRange K).map Fin.succ).flatMap (fun j => (ht.update0 b0 j).toList) =
      ((List.finRange K).map Fin.succ).flatMap (fun j => (ht j).toList) := by
    refine List.flatMap_congr fun j hj => ?_
    obtain ⟨j', _, rfl⟩ := List.mem_map.1 hj
    simp [HalfTape.update0]
  rw [h0, hdrop, hrest]

private theorem HalfTape.toList_cons_tail {α : Type*} {K : ℕ} (ht : HalfTape α K) :
    ht.toList = (ht 0).toList ++ ((List.finRange (K + 1)).drop 1).flatMap
      fun j => (ht j).toList := by
  have hupd : ht.update0 (ht 0) = ht := funext fun j => by
    rcases j with ⟨v, hv⟩
    cases v with
    | zero => simp only [HalfTape.update0, ↓reduceDIte]; rfl
    | succ _ => simp [HalfTape.update0]
  conv_lhs => rw [← hupd]
  exact HalfTape.toList_update0 ht (ht 0)

/-! ### Part 2: Exact 2-adic count invariant `levelBound` -/

/-- The 2-adic slack at time `t` and level `j`: `0` when `t % 2 ^ (j + 1) < 2 ^ j` and `1`
otherwise. After step `t`, every level satisfies `2 - levelBound t j ≤ cnt j ≤ 3 + levelBound t j`.
-/
private def levelBound (t j : ℕ) : ℕ :=
  (t % 2 ^ (j + 1)) / 2 ^ j

private theorem levelBound_le_one (t j : ℕ) : levelBound t j ≤ 1 := by
  unfold levelBound
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
  have hlt : t % 2 ^ (j + 1) < 2 * 2 ^ j := hpow ▸ Nat.mod_lt t (by positivity)
  have hdiv : (t % 2 ^ (j + 1)) / 2 ^ j < 2 :=
    (Nat.div_lt_iff_lt_mul (by positivity)).2 (by omega)
  omega

private theorem levelBound_zero (j : ℕ) : levelBound 0 j = 0 := by
  simp [levelBound]

private theorem levelBound_eq_one_of_dvd_succ {t j : ℕ} (hdvd : 2 ^ (j + 1) ∣ t + 1) :
    levelBound t j = 1 ∧ levelBound (t + 1) j = 0 := by
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · simp at hq
    · exact h
  have hrem : t % 2 ^ (j + 1) = 2 ^ (j + 1) - 1 := by
    have ht : t = 2 ^ (j + 1) * (q - 1) + (2 ^ (j + 1) - 1) := by
      have h1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
      have h2 : 2 ^ (j + 1) * q = 2 ^ (j + 1) * (q - 1) + 2 ^ (j + 1) := by
        cases q with
        | zero => omega
        | succ q' => simp [Nat.mul_succ]
      omega
    rw [ht, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.one_le_two_pow (n := j + 1); omega)]
  have hrem' : (t + 1) % 2 ^ (j + 1) = 0 := Nat.mod_eq_zero_of_dvd ⟨q, hq⟩
  refine ⟨?_, by simp [levelBound, hrem']⟩
  unfold levelBound
  rw [hrem]
  have h1 : 2 ^ j ≤ 2 ^ (j + 1) - 1 := by
    have := Nat.one_le_two_pow (n := j)
    rw [pow_succ, mul_two]
    omega
  have h2 : 2 ^ (j + 1) - 1 < 2 * 2 ^ j := by
    rw [pow_succ, mul_comm]
    have := Nat.one_le_two_pow (n := j + 1)
    omega
  have hge : 1 ≤ (2 ^ (j + 1) - 1) / 2 ^ j := (Nat.le_div_iff_mul_le (by positivity)).2 (by simpa)
  have hlt : (2 ^ (j + 1) - 1) / 2 ^ j < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by omega)
  omega

private theorem levelBound_eq_zero_of_dvd_not_succ {t j : ℕ} (hdvd : 2 ^ j ∣ t + 1)
    (hndvd : ¬ 2 ^ (j + 1) ∣ t + 1) :
    levelBound t j = 0 ∧ levelBound (t + 1) j = 1 := by
  obtain ⟨q, hq⟩ := hdvd
  have hq_odd : q % 2 = 1 := by
    by_contra h
    have h0 : q % 2 = 0 := by omega
    obtain ⟨q', rfl⟩ := Nat.dvd_of_mod_eq_zero h0
    apply hndvd
    refine ⟨q', ?_⟩
    rw [hq, pow_succ]
    ring
  have ht1 : t + 1 = 2 ^ (j + 1) * (q / 2) + 2 ^ j := by
    have hq_eq : q = 2 * (q / 2) + 1 := by omega
    conv_lhs => rw [hq, hq_eq]
    rw [pow_succ]
    ring
  have hlt_j : 2 ^ j < 2 ^ (j + 1) := by
    have := Nat.one_le_two_pow (n := j)
    rw [pow_succ, mul_two]
    omega
  have hrem' : (t + 1) % 2 ^ (j + 1) = 2 ^ j := by
    rw [ht1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_j]
  have hrem : t % 2 ^ (j + 1) = 2 ^ j - 1 := by
    have ht : t = 2 ^ (j + 1) * (q / 2) + (2 ^ j - 1) := by
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      omega
    rw [ht, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_⟩
  · unfold levelBound
    rw [hrem]
    exact Nat.div_eq_of_lt (by have := Nat.one_le_two_pow (n := j); omega)
  · unfold levelBound
    rw [hrem', Nat.div_self (by positivity)]

private theorem levelBound_eq_of_not_dvd {t j : ℕ} (hndvd : ¬ 2 ^ j ∣ t + 1) :
    levelBound (t + 1) j = levelBound t j := by
  have hndvd' : ¬ 2 ^ (j + 1) ∣ t + 1 := fun h =>
    hndvd (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ j)) h)
  have hmod : (t + 1) % 2 ^ (j + 1) = t % 2 ^ (j + 1) + 1 := by
    have h1 := Nat.mod_lt t (show 0 < 2 ^ (j + 1) by positivity)
    have h2 : 1 < 2 ^ (j + 1) := by
      have := Nat.one_le_two_pow (n := j)
      rw [pow_succ, mul_two]
      omega
    by_cases htop : t % 2 ^ (j + 1) + 1 = 2 ^ (j + 1)
    · exfalso
      apply hndvd'
      exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mod_eq_of_lt h2, htop, Nat.mod_self])
    · rw [Nat.add_mod, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega)]
  have hmodj : (t % 2 ^ (j + 1) + 1) / 2 ^ j = (t % 2 ^ (j + 1)) / 2 ^ j := by
    have hnd : ¬ 2 ^ j ∣ t % 2 ^ (j + 1) + 1 := by
      intro hd
      apply hndvd
      have hd1 : 2 ^ j ∣ 2 ^ (j + 1) := Nat.pow_dvd_pow 2 (Nat.le_succ j)
      have hsplit : t + 1 = 2 ^ (j + 1) * (t / 2 ^ (j + 1)) + (t % 2 ^ (j + 1) + 1) := by
        have := Nat.div_add_mod t (2 ^ (j + 1))
        omega
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_left hd1 _) hd
    exact Nat.succ_div_of_not_dvd hnd
  unfold levelBound
  rw [hmod, hmodj]

/-- The half-tape count invariant at time `t`. -/
private def HalfTape.ValidAt {α : Type*} {K : ℕ} (t : ℕ) (ht : HalfTape α K) : Prop :=
  ∀ j : Fin (K + 1), 2 - levelBound t j.val ≤ (ht j).cnt.val ∧
    (ht j).cnt.val ≤ 3 + levelBound t j.val

private theorem HalfTape.validAt_le_bounds {α : Type*} {K t : ℕ} {ht : HalfTape α K}
    (hv : ht.ValidAt t) (j : Fin (K + 1)) :
    1 ≤ (ht j).cnt.val ∧ (ht j).cnt.val ≤ 4 := by
  have ⟨h1, h2⟩ := hv j
  have hb := levelBound_le_one t j.val
  omega

/-- Combined induction proving both `toList` preservation and `ValidAt (t + 1)` across
`rebalanceUpTo (t + 1) m` after a level-0 shift of magnitude `≤ 1`. -/
private theorem rebalanceUpTo_spec {α : Type*} {K t : ℕ} {ht : HalfTape α K}
    (hstep : t + 1 < 2 ^ K)
    (h0 : 2 - levelBound t 0 - 1 ≤ (ht 0).cnt.val ∧ (ht 0).cnt.val ≤ 3 + levelBound t 0 + 1)
    (hrest : ∀ j : Fin (K + 1), 0 < j.val →
      2 - levelBound t j.val ≤ (ht j).cnt.val ∧ (ht j).cnt.val ≤ 3 + levelBound t j.val) :
    ∀ (m : ℕ) (hm : m ≤ K),
      (rebalanceUpTo (t + 1) m hm ht).toList = ht.toList ∧
      (∀ j : Fin (K + 1), j.val < m →
        2 - levelBound (t + 1) j.val ≤ (rebalanceUpTo (t + 1) m hm ht j).cnt.val ∧
        (rebalanceUpTo (t + 1) m hm ht j).cnt.val ≤ 3 + levelBound (t + 1) j.val) ∧
      (2 ^ m ∣ t + 1 →
        2 - levelBound t m - 1 ≤ (rebalanceUpTo (t + 1) m hm ht ⟨m, by omega⟩).cnt.val ∧
        (rebalanceUpTo (t + 1) m hm ht ⟨m, by omega⟩).cnt.val ≤ 3 + levelBound t m + 1) ∧
      (∀ j : Fin (K + 1), (if 2 ^ m ∣ t + 1 then m < j.val else m ≤ j.val) →
        rebalanceUpTo (t + 1) m hm ht j = ht j)
  | 0, hm => by
    refine ⟨rfl, fun j hj => by omega, fun _ => h0, fun j _ => rfl⟩
  | m + 1, hm => by
    obtain ⟨ih_list, ih_lt, ih_m, ih_gt⟩ := rebalanceUpTo_spec hstep h0 hrest m (by omega)
    set ht' := rebalanceUpTo (t + 1) m (by omega) ht
    by_cases hdvd : 2 ^ (m + 1) ∣ t + 1
    · have hdvd_m : 2 ^ m ∣ t + 1 := dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ m)) hdvd
      have hm1_eq : ht' ⟨m + 1, by omega⟩ = ht ⟨m + 1, by omega⟩ :=
        ih_gt ⟨m + 1, by omega⟩ (by simp [hdvd_m])
      have hp_valid := hrest ⟨m + 1, by omega⟩ (Nat.succ_pos m)
      dsimp only at hp_valid
      have hp_b : 1 ≤ (ht' ⟨m + 1, by omega⟩).cnt.val ∧ (ht' ⟨m + 1, by omega⟩).cnt.val ≤ 4 := by
        rw [hm1_eq]
        have ⟨hp1, hp2⟩ := hp_valid
        have := levelBound_le_one t (m + 1)
        omega
      have hlist : (rebalanceOne ht' m (by omega)).toList = ht.toList :=
        (HalfTape.toList_rebalanceOne ht' (by omega) hp_b.1 hp_b.2).trans ih_list
      have hlb_m := levelBound_eq_one_of_dvd_succ hdvd
      refine ⟨by simpa [rebalanceUpTo, hdvd] using hlist, ?_, ?_, ?_⟩
      · intro j hj
        simp only [rebalanceUpTo, hdvd, ↓reduceIte]
        by_cases hjm : j.val = m
        · have hj_eq : j = ⟨m, by omega⟩ := Fin.ext hjm
          rw [hj_eq, rebalanceOne_apply_eq, hlb_m.2]
          exact rebalancePair_cnt_fst _ _
        · rw [rebalanceOne_apply_ne ht' m (by omega) j hjm (by omega)]
          exact ih_lt j (by omega)
      · intro _
        have hcnt := rebalancePair_cnt_snd (ht' ⟨m, by omega⟩) (ht' ⟨m + 1, by omega⟩)
          hp_b.1 hp_b.2
        rw [hm1_eq] at hcnt
        have ⟨hp1, hp2⟩ := hp_valid
        have := levelBound_le_one t (m + 1)
        simp only [rebalanceUpTo, hdvd, ↓reduceIte]
        change 2 - levelBound t (m + 1) - 1 ≤
            (rebalanceOne ht' m (by omega) ⟨m + 1, by omega⟩).cnt.val ∧
          (rebalanceOne ht' m (by omega) ⟨m + 1, by omega⟩).cnt.val ≤
            3 + levelBound t (m + 1) + 1
        rw [rebalanceOne_apply_succ, hm1_eq]
        omega
      · intro j hj
        simp only [rebalanceUpTo, hdvd, ↓reduceIte] at hj ⊢
        rw [rebalanceOne_apply_ne ht' m (by omega) j (by omega) (by omega)]
        exact ih_gt j (by simp only [hdvd_m, ↓reduceIte]; omega)
    · refine ⟨by simpa [rebalanceUpTo, hdvd] using ih_list, ?_, fun h => absurd h hdvd, ?_⟩
      · intro j hj
        simp only [rebalanceUpTo, hdvd, ↓reduceIte]
        by_cases hjm : j.val = m
        · have hj_eq : j = ⟨m, by omega⟩ := Fin.ext hjm
          rw [hj_eq]
          by_cases hdvd_m : 2 ^ m ∣ t + 1
          · have hlb := levelBound_eq_zero_of_dvd_not_succ hdvd_m hdvd
            have hm_b := ih_m hdvd_m
            rw [hlb.1] at hm_b
            rw [hlb.2]
            omega
          · have hm_eq : ht' ⟨m, by omega⟩ = ht ⟨m, by omega⟩ :=
              ih_gt ⟨m, by omega⟩ (by simp [hdvd_m])
            have hm_pos : 0 < m := by
              rcases Nat.eq_zero_or_pos m with rfl | h
              · simp at hdvd_m
              · exact h
            change 2 - levelBound (t + 1) m ≤ (ht' ⟨m, by omega⟩).cnt.val ∧
              (ht' ⟨m, by omega⟩).cnt.val ≤ 3 + levelBound (t + 1) m
            rw [hm_eq, levelBound_eq_of_not_dvd hdvd_m]
            exact hrest ⟨m, by omega⟩ hm_pos
        · exact ih_lt j (by omega)
      · intro j hj
        simp only [rebalanceUpTo, hdvd, ↓reduceIte] at hj ⊢
        by_cases hdvd_m : 2 ^ m ∣ t + 1
        · exact ih_gt j (by simp only [hdvd_m, ↓reduceIte]; omega)
        · exact ih_gt j (by simp only [hdvd_m, ↓reduceIte]; omega)

private theorem rebalanceHalfTape_spec {α : Type*} {K t : ℕ} {ht : HalfTape α K}
    (hstep : t + 1 < 2 ^ K)
    (h0 : 2 - levelBound t 0 - 1 ≤ (ht 0).cnt.val ∧ (ht 0).cnt.val ≤ 3 + levelBound t 0 + 1)
    (hrest : ∀ j : Fin (K + 1), 0 < j.val →
      2 - levelBound t j.val ≤ (ht j).cnt.val ∧ (ht j).cnt.val ≤ 3 + levelBound t j.val) :
    (rebalanceHalfTape (t + 1) ht).toList = ht.toList ∧
      (rebalanceHalfTape (t + 1) ht).ValidAt (t + 1) := by
  obtain ⟨hlist, hlt, -, hgt⟩ := rebalanceUpTo_spec hstep h0 hrest K le_rfl
  refine ⟨hlist, fun j => ?_⟩
  by_cases hj : j.val < K
  · exact hlt j hj
  · have hjK : j.val = K := by omega
    have hndvd : ¬ 2 ^ K ∣ t + 1 := fun hd =>
      (Nat.le_of_dvd (Nat.succ_pos t) hd).not_gt hstep
    have hK_pos : 0 < K := by
      rcases Nat.eq_zero_or_pos K with rfl | h
      · simp at hstep
      · exact h
    have heq : rebalanceHalfTape (t + 1) ht j = ht j :=
      hgt j (by simp only [hndvd, ↓reduceIte]; omega)
    rw [heq]
    have hlb : levelBound (t + 1) j.val = levelBound t j.val := by
      rw [hjK]
      exact levelBound_eq_of_not_dvd hndvd
    rw [hlb]
    exact hrest j (by omega)

/-- Initialize a `HalfTape` with `cnt = 2` at every level `j ≤ K`, storing `f 0, f 1, …`. -/
private def initHalfTape {α : Type*} (f : ℕ → α) (blank : α) (K : ℕ) : HalfTape α K :=
  fun j =>
    { cnt := ⟨2, by omega⟩
      slots := fun r idx =>
        if r.val < 2 then f (2 * (2 ^ j.val - 1) + r.val * 2 ^ j.val + idx.val) else blank }

private theorem initHalfTape_validAt_zero {α : Type*} (f : ℕ → α) (blank : α) (K : ℕ) :
    (initHalfTape f blank K).ValidAt 0 := fun j => by
  simp [initHalfTape, levelBound_zero]

private theorem toList_initHalfTape {α : Type*} (f : ℕ → α) (blank : α) (K : ℕ) :
    (initHalfTape f blank K).toList =
      List.ofFn fun i : Fin (2 * (2 ^ (K + 1) - 1)) => f i.val := by
  induction K with
  | zero =>
    simp [HalfTape.toList, initHalfTape, Block.toList, List.finRange_succ]
  | succ K ih =>
    unfold HalfTape.toList
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton]
    have hpref : ((List.finRange (K + 1)).map Fin.castSucc).flatMap
        (fun j => (initHalfTape f blank (K + 1) j).toList) =
        (initHalfTape f blank K).toList := by
      rw [List.flatMap_map]
      rfl
    rw [hpref, ih]
    have hlast : (initHalfTape f blank (K + 1) (Fin.last (K + 1))).toList =
        List.ofFn (fun i : Fin (2 ^ (K + 1)) => f (2 * (2 ^ (K + 1) - 1) + i.val)) ++
        List.ofFn (fun i : Fin (2 ^ (K + 1)) =>
          f (2 * (2 ^ (K + 1) - 1) + 2 ^ (K + 1) + i.val)) := by
      rw [Block.toList_eq_two rfl]
      simp [initHalfTape]
    rw [hlast]
    refine List.ext_getElem ?_ fun i hi₁ hi₂ => ?_
    · simp only [List.length_append, List.length_ofFn]
      have h1 : 1 ≤ 2 ^ (K + 1) := Nat.one_le_two_pow
      have h2 : 2 ^ (K + 2) = 2 * 2 ^ (K + 1) := by rw [pow_succ, mul_comm]
      omega
    · rw [List.getElem_ofFn]
      by_cases h1 : i < 2 * (2 ^ (K + 1) - 1)
      · rw [List.getElem_append_left (by simp [h1]), List.getElem_ofFn]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn]
        by_cases h2 : i - 2 * (2 ^ (K + 1) - 1) < 2 ^ (K + 1)
        · rw [List.getElem_append_left (by simp [h2]), List.getElem_ofFn]
          congr 1; dsimp only; omega
        · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
          simp only [List.length_ofFn]
          have h1 : 1 ≤ 2 ^ (K + 1) := Nat.one_le_two_pow
          have h2 : 2 ^ (K + 2) = 2 * 2 ^ (K + 1) := by rw [pow_succ, mul_comm]
          congr 1; omega

/-! ### Part 3: Bidirectional hierarchical tape and input/work tape semantics -/

/-- Bidirectional hierarchical tape centered at the head cell `head`. -/
private structure HierTape (α : Type*) (K : ℕ) where
  head : α
  left : HalfTape α K
  right : HalfTape α K

private def HierTape.ValidAt {α : Type*} {K : ℕ} (t : ℕ) (ht : HierTape α K) : Prop :=
  ht.left.ValidAt t ∧ ht.right.ValidAt t

/-- Write `w` at the head and move by `m ∈ {-1, 0, +1}` (updating only level `0`). -/
private def HierTape.shift {α : Type*} {K : ℕ} (ht : HierTape α K) (w : α) (m : SignType) :
    HierTape α K :=
  match m with
  | .zero => { ht with head := w }
  | .pos  => { head := (ht.right 0).slots 0 0,
               left := ht.left.update0 ((ht.left 0).push0 w),
               right := ht.right.update0 (ht.right 0).pop0 }
  | .neg  => { head := (ht.left 0).slots 0 0,
               left := ht.left.update0 (ht.left 0).pop0,
               right := ht.right.update0 ((ht.right 0).push0 w) }

/-- Rebalance both halves of a `HierTape` at step `stepNum`. -/
private def HierTape.rebalance {α : Type*} {K : ℕ} (stepNum : ℕ) (ht : HierTape α K) :
    HierTape α K :=
  { ht with left := rebalanceHalfTape stepNum ht.left,
            right := rebalanceHalfTape stepNum ht.right }

/-- Evaluate a `HierTape` at head-relative offset `d : ℤ`, with left/right defaults `bL`, `bR`. -/
private def HierTape.evalAt {α : Type*} {K : ℕ} (bL bR : α) (ht : HierTape α K) (d : ℤ) : α :=
  if d = 0 then ht.head
  else if 0 < d then ht.right.toList.getD (d.toNat - 1) bR
  else ht.left.toList.getD ((-d).toNat - 1) bL

private theorem HalfTape.toList_cons_pop0 {α : Type*} {K : ℕ} (ht : HalfTape α K)
    (hpos : 1 ≤ (ht 0).cnt.val) :
    ht.toList = (ht 0).slots 0 0 :: (ht.update0 (ht 0).pop0).toList := by
  rw [HalfTape.toList_cons_tail ht, HalfTape.toList_update0, ← List.cons_append]
  exact congrArg (· ++ _) (Block.toList_pop0 (b := ht 0) hpos)

private theorem HalfTape.toList_push0 {α : Type*} {K : ℕ} (ht : HalfTape α K) (w : α)
    (hle : (ht 0).cnt.val ≤ 4) :
    (ht.update0 ((ht 0).push0 w)).toList = w :: ht.toList := by
  rw [HalfTape.toList_update0, HalfTape.toList_cons_tail ht, ← List.cons_append]
  exact congrArg (· ++ _) (Block.toList_push0 w (b := ht 0) hle)

private theorem HierTape.evalAt_rebalance {α : Type*} {K t : ℕ} (bL bR : α)
    {ht : HierTape α K} (hv : ht.ValidAt t) (hstep : t + 1 < 2 ^ K)
    (w : α) (m : SignType) :
    (ht.shift w m |>.rebalance (t + 1)).ValidAt (t + 1) ∧
      ∀ d : ℤ, (ht.shift w m |>.rebalance (t + 1)).evalAt bL bR d =
        if d + (m : ℤ) = 0 then w else ht.evalAt bL bR (d + (m : ℤ)) := by
  have hL0 : 2 - levelBound t 0 ≤ (ht.left 0).cnt.val ∧
      (ht.left 0).cnt.val ≤ 3 + levelBound t 0 := hv.1 0
  have hR0 : 2 - levelBound t 0 ≤ (ht.right 0).cnt.val ∧
      (ht.right 0).cnt.val ≤ 3 + levelBound t 0 := hv.2 0
  have hL0_b := HalfTape.validAt_le_bounds hv.1 0
  have hR0_b := HalfTape.validAt_le_bounds hv.2 0
  have hstepL :
      (ht.shift w m).left.toList = (rebalanceHalfTape (t + 1) (ht.shift w m).left).toList ∧
      (rebalanceHalfTape (t + 1) (ht.shift w m).left).ValidAt (t + 1) := by
    have ⟨hl, hv'⟩ := rebalanceHalfTape_spec (ht := (ht.shift w m).left) hstep
      (by
        cases m with
        | zero => simp only [HierTape.shift]; omega
        | neg =>
          simp only [HierTape.shift, HalfTape.update0, Fin.val_zero, ↓reduceDIte, Block.pop0]
          have hpos : 0 < (ht.left 0).cnt.val := hL0_b.1
          simp only [gt_iff_lt, hpos, ↓reduceIte]
          omega
        | pos =>
          simp only [HierTape.shift, HalfTape.update0, Fin.val_zero, ↓reduceDIte, Block.push0]
          have hlt5 : (ht.left 0).cnt.val < 5 := by omega
          simp only [hlt5, ↓reduceDIte]
          omega)
      (fun j hj => by
        cases m <;> simp only [HierTape.shift, HalfTape.update0, show j.val ≠ 0 by omega,
          ↓reduceDIte] <;> exact hv.1 j)
    exact ⟨hl.symm, hv'⟩
  have hstepR :
      (ht.shift w m).right.toList = (rebalanceHalfTape (t + 1) (ht.shift w m).right).toList ∧
      (rebalanceHalfTape (t + 1) (ht.shift w m).right).ValidAt (t + 1) := by
    have ⟨hr, hv'⟩ := rebalanceHalfTape_spec (ht := (ht.shift w m).right) hstep
      (by
        cases m with
        | zero => simp only [HierTape.shift]; omega
        | neg =>
          simp only [HierTape.shift, HalfTape.update0, Fin.val_zero, ↓reduceDIte, Block.push0]
          have hlt5 : (ht.right 0).cnt.val < 5 := by omega
          simp only [hlt5, ↓reduceDIte]
          omega
        | pos =>
          simp only [HierTape.shift, HalfTape.update0, Fin.val_zero, ↓reduceDIte, Block.pop0]
          have hpos : 0 < (ht.right 0).cnt.val := hR0_b.1
          simp only [gt_iff_lt, hpos, ↓reduceIte]
          omega)
      (fun j hj => by
        cases m <;> simp only [HierTape.shift, HalfTape.update0, show j.val ≠ 0 by omega,
          ↓reduceDIte] <;> exact hv.2 j)
    exact ⟨hr.symm, hv'⟩
  refine ⟨⟨hstepL.2, hstepR.2⟩, fun d => ?_⟩
  simp only [HierTape.rebalance, HierTape.evalAt, ← hstepL.1, ← hstepR.1]
  cases m with
  | zero =>
    simp only [HierTape.shift, SignType.zero_eq_zero, SignType.coe_zero, add_zero]
    by_cases hd0 : d = 0 <;> simp [hd0]
  | neg =>
    simp only [HierTape.shift, SignType.neg_eq_neg_one, SignType.coe_neg_one]
    have hL_split := ht.left.toList_cons_pop0 hL0_b.1
    rw [ht.right.toList_push0 w hR0_b.2]
    by_cases hd0 : d = 0
    · subst hd0; rw [hL_split]; simp
    · by_cases hdpos : 0 < d
      · by_cases hd1 : d = 1
        · subst hd1; simp
        · have hidx : d.toNat - 1 = ((d + -1).toNat - 1) + 1 := by omega
          simp only [hd0, hdpos, ↓reduceIte, show d + -1 ≠ 0 by omega, show 0 < d + -1 by omega,
            hidx, List.getD_cons_succ]
      · have hidx : (-(d + -1)).toNat - 1 = ((-d).toNat - 1) + 1 := by omega
        rw [hL_split]
        simp only [hd0, hdpos, ↓reduceIte, show d + -1 ≠ 0 by omega, show ¬ 0 < d + -1 by omega,
          hidx, List.getD_cons_succ]
  | pos =>
    simp only [HierTape.shift, SignType.pos_eq_one, SignType.coe_one]
    have hR_split := ht.right.toList_cons_pop0 hR0_b.1
    rw [ht.left.toList_push0 w hL0_b.2]
    by_cases hd0 : d = 0
    · subst hd0; rw [hR_split]; simp
    · by_cases hdpos : 0 < d
      · have hidx : (d + 1).toNat - 1 = (d.toNat - 1) + 1 := by omega
        rw [hR_split]
        simp only [hd0, hdpos, ↓reduceIte, show d + 1 ≠ 0 by omega, show 0 < d + 1 by omega,
          hidx, List.getD_cons_succ]
      · by_cases hdm1 : d = -1
        · subst hdm1; simp
        · have hidx : (-d).toNat - 1 = (-(d + 1)).toNat - 1 + 1 := by omega
          simp only [hd0, hdpos, ↓reduceIte, show d + 1 ≠ 0 by omega, show ¬ 0 < d + 1 by omega,
            hidx, List.getD_cons_succ]

/-! ### Part 4: Input tape cell alphabet and pure functional simulator `SimCfg` -/

/-- Four-valued input tape cell carrying local left/right boundary markers. -/
private inductive InCell : Type where
  | leftEnd
  | rightEnd
  | bit (b : Bool)
  deriving DecidableEq, Fintype

private def InCell.toSymbol : InCell → Option Bool
  | .leftEnd | .rightEnd => none
  | .bit b => some b

/-- Clamping an attempted input-head move locally using `InCell`. -/
private def clampInputMove (c : InCell) (m : SignType) : SignType :=
  match c, m with
  | .leftEnd, .neg => .zero
  | .rightEnd, .pos => .zero
  | _, m => m

/-- The infinite input tape with boundary markers at `z ≤ 0` and `z ≥ n + 1`. -/
private def inTapeFun {n : ℕ} (x : BitString n) (z : ℤ) : InCell :=
  if z ≤ 0 then .leftEnd
  else if h : (z - 1).toNat < n then .bit (x ⟨(z - 1).toNat, h⟩)
  else .rightEnd

private theorem inTapeFun_toSymbol {n : ℕ} (x : BitString n) (p : Fin (n + 2)) :
    (inTapeFun x p.val).toSymbol = inputAt (List.ofFn x) p.val := by
  have hp := p.isLt
  by_cases h0 : p.val = 0
  · simp [inTapeFun, h0, InCell.toSymbol, inputAt]
  · by_cases hn : p.val = n + 1
    · have hc : inTapeFun x p.val = .rightEnd := by simp [inTapeFun, hn]
      rw [hc]
      simp [InCell.toSymbol, inputAt, hn]
    · have hlt : p.val - 1 < n := by omega
      have htoNat : ((p.val : ℤ) - 1).toNat = p.val - 1 := by omega
      simp [inTapeFun, htoNat, hlt, InCell.toSymbol, inputAt, h0]

private theorem clampInputMove_eq {n : ℕ} (x : BitString n) (p : Fin (n + 2)) (m : SignType) :
    ((moveInputPos p m).val : ℤ) = (p.val : ℤ) + (clampInputMove (inTapeFun x p.val) m : ℤ) := by
  rw [val_moveInputPos_eq]
  have hp := p.isLt
  by_cases h0 : p.val = 0
  · have hc : inTapeFun x p.val = .leftEnd := by simp [inTapeFun, h0]
    rw [hc, h0]
    cases m with
    | zero => simp only [clampInputMove, SignType.zero_eq_zero, SignType.coe_zero]; omega
    | neg => simp only [clampInputMove, SignType.neg_eq_neg_one, SignType.coe_neg_one,
        SignType.zero_eq_zero, SignType.coe_zero]; omega
    | pos => simp only [clampInputMove, SignType.pos_eq_one, SignType.coe_one]; omega
  · by_cases hn : p.val = n + 1
    · have hc : inTapeFun x p.val = .rightEnd := by simp [inTapeFun, hn]
      rw [hc, hn]
      cases m with
      | zero => simp [clampInputMove]
      | neg => simp only [clampInputMove, SignType.neg_eq_neg_one, SignType.coe_neg_one]; omega
      | pos => simp only [clampInputMove, SignType.pos_eq_one, SignType.coe_one,
          SignType.zero_eq_zero, SignType.coe_zero]; omega
    · have hp0 : p ≠ 0 := fun h => h0 (congrArg Fin.val h)
      have hlt : p.val - 1 < n := by omega
      have htoNat : ((p.val : ℤ) - 1).toNat = p.val - 1 := by omega
      have hc : inTapeFun x p.val = .bit (x ⟨p.val - 1, hlt⟩) := by
        simp [inTapeFun, hp0, htoNat, hlt]
      rw [hc]
      cases m with
      | zero => simp only [clampInputMove, SignType.zero_eq_zero, SignType.coe_zero]; omega
      | neg => simp only [clampInputMove, SignType.neg_eq_neg_one, SignType.coe_neg_one]; omega
      | pos => simp only [clampInputMove, SignType.pos_eq_one, SignType.coe_one]; omega

/-- Full configuration of the oblivious hierarchical-tape simulator. -/
private structure SimCfg (k : ℕ) (State : Type) (K : ℕ) where
  state : Option State
  out : OutView
  inTape : HierTape InCell K
  workTapes : Fin k → HierTape (Option Bool) K

private def initSimCfg {k n : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) (K : ℕ)
    (x : BitString n) : SimCfg k State K where
  state := some tm.q₀
  out := .empty
  inTape := {
    head := inTapeFun x 1
    left := initHalfTape (fun _ => .leftEnd) .leftEnd K
    right := initHalfTape (fun r => inTapeFun x (2 + r)) .rightEnd K }
  workTapes _ := {
    head := none
    left := initHalfTape (fun _ => none) none K
    right := initHalfTape (fun _ => none) none K }

/-- Phase A of step `t + 1`: local TM transition + level-0 shifts on all `k + 1` tapes. -/
private noncomputable def localStep {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) {K : ℕ}
    (sc : SimCfg k State K) : SimCfg k State K :=
  match sc.state with
  | none => sc
  | some q =>
    let act := tm.tr q sc.inTape.head.toSymbol (fun i => (sc.workTapes i).head)
    { state := act.state
      out := sc.out.push act.output
      inTape := sc.inTape.shift sc.inTape.head (clampInputMove sc.inTape.head act.inputTape)
      workTapes i :=
        (sc.workTapes i).shift ((act.workTapes i).1.getD (sc.workTapes i).head)
          (act.workTapes i).2 }

/-- Phase B of step `t + 1`: oblivious 2-adic rebalancing on all `k + 1` tapes. -/
private def rebalanceSimCfg {k : ℕ} {State : Type} {K : ℕ} (stepNum : ℕ)
    (sc : SimCfg k State K) : SimCfg k State K :=
  { sc with
    inTape := sc.inTape.rebalance stepNum
    workTapes i := (sc.workTapes i).rebalance stepNum }

/-- Run the oblivious hierarchical-tape simulator for `t` steps. -/
private noncomputable def simRun {k n : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) (K : ℕ)
    (x : BitString n) : ℕ → SimCfg k State K
  | 0 => initSimCfg tm K x
  | t + 1 => rebalanceSimCfg (t + 1) (localStep tm (simRun tm K x t))

/-- Exact step-by-step correspondence between `simRun` and `MachineSimulation.cfgAt`. -/
private theorem simRun_correct {k n : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) {K : ℕ}
    (hK_n : n ≤ 2 * (2 ^ (K + 1) - 1)) (x : BitString n) :
    ∀ t : ℕ, t < 2 ^ K →
      let sc := simRun tm K x t
      let cfg := MachineSimulation.cfgAt tm t x
      sc.state = cfg.state ∧
      sc.out = OutView.ofList cfg.output ∧
      sc.inTape.ValidAt t ∧
      (∀ d : ℤ, sc.inTape.evalAt .leftEnd .rightEnd d = inTapeFun x (cfg.inputPos.val + d)) ∧
      (∀ i, (sc.workTapes i).ValidAt t) ∧
      (∀ i (d : ℤ), (sc.workTapes i).evalAt none none d =
        cfg.workTapes i (cfg.workTapePos i + d))
  | 0, _ => by
    refine ⟨rfl, rfl,
      ⟨initHalfTape_validAt_zero _ _ _, initHalfTape_validAt_zero _ _ _⟩,
      fun d => ?_,
      fun _ => ⟨initHalfTape_validAt_zero _ _ _, initHalfTape_validAt_zero _ _ _⟩,
      fun i d => ?_⟩
    · have hcfg0 : MachineSimulation.cfgAt tm 0 x = Cfg.init tm.q₀ (List.ofFn x) := rfl
      rw [hcfg0]
      simp only [simRun, initSimCfg, Cfg.init, HierTape.evalAt, toList_initHalfTape]
      have hpos1 : ((1 : Fin ((List.ofFn x).length + 2)).val : ℤ) = 1 := by simp
      rw [hpos1]
      by_cases hd0 : d = 0
      · subst hd0; simp
      · by_cases hdpos : 0 < d
        · simp only [hd0, hdpos, ↓reduceIte, List.getD_eq_getElem?_getD]
          by_cases hlt : d.toNat - 1 < 2 * (2 ^ (K + 1) - 1)
          · simp only [List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some]
            congr 1; omega
          · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]
            have hbig : ¬ (1 + d ≤ 0) := by omega
            have hge : ¬ ((1 + d - 1).toNat < n) := by omega
            simp only [inTapeFun, hbig, hge, ↓reduceIte, ↓reduceDIte]
        · simp only [hd0, hdpos, ↓reduceIte, List.getD_eq_getElem?_getD]
          have hle : 1 + d ≤ 0 := by omega
          by_cases hlt : (-d).toNat - 1 < 2 * (2 ^ (K + 1) - 1)
          · simp [hlt, inTapeFun, hle]
          · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]
            simp [inTapeFun, hle]
    · have hcfg0 : MachineSimulation.cfgAt tm 0 x = Cfg.init tm.q₀ (List.ofFn x) := rfl
      rw [hcfg0]
      simp only [simRun, initSimCfg, Cfg.init, HierTape.evalAt, toList_initHalfTape]
      by_cases hd0 : d = 0
      · simp [hd0]
      · by_cases hdpos : 0 < d
        · simp only [hd0, hdpos, ↓reduceIte, List.getD_eq_getElem?_getD]
          by_cases hlt : d.toNat - 1 < 2 * (2 ^ (K + 1) - 1)
          · simp [hlt]
          · rw [List.getElem?_eq_none (by simp; omega)]; rfl
        · simp only [hd0, hdpos, ↓reduceIte, List.getD_eq_getElem?_getD]
          by_cases hlt : (-d).toNat - 1 < 2 * (2 ^ (K + 1) - 1)
          · simp [hlt]
          · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  | t + 1, ht => by
    obtain ⟨hst, hout, hinV, hinE, hwkV, hwkE⟩ := simRun_correct tm hK_n x t (by omega)
    set sc := simRun tm K x t
    set cfg := MachineSimulation.cfgAt tm t x
    have hcfg' : MachineSimulation.cfgAt tm (t + 1) x = tm.step cfg :=
      MachineSimulation.cfgAt_succ tm t x
    have hsc' : simRun tm K x (t + 1) = rebalanceSimCfg (t + 1) (localStep tm sc) := rfl
    dsimp only
    rw [hcfg', hsc']
    rcases hq : cfg.state with _ | q
    · have hsc_none : sc.state = none := hst.trans hq
      have htm_halt : tm.step cfg = cfg := MultiTapeTM.step_of_halt hq
      rw [htm_halt]
      have hloc : localStep tm sc = sc := by simp [localStep, hsc_none]
      have hin0 := HierTape.evalAt_rebalance .leftEnd .rightEnd hinV ht sc.inTape.head .zero
      have hwk0 (i : Fin k) :=
        HierTape.evalAt_rebalance (none : Option Bool) none (hwkV i) ht (sc.workTapes i).head .zero
      have hshIn : sc.inTape.shift sc.inTape.head .zero = sc.inTape := by
        cases sc.inTape; rfl
      have hshWk (i : Fin k) : (sc.workTapes i).shift (sc.workTapes i).head .zero =
          sc.workTapes i := by
        cases sc.workTapes i; rfl
      rw [hshIn] at hin0
      simp only [hshWk] at hwk0
      rw [hloc]
      refine ⟨hst, hout, hin0.1, fun d => ?_, fun i => (hwk0 i).1, fun i d => ?_⟩
      · simp only [rebalanceSimCfg, hin0.2 d, SignType.zero_eq_zero, SignType.coe_zero, add_zero]
        by_cases hd0 : d = 0
        · subst hd0
          simpa [HierTape.evalAt] using hinE 0
        · simp [hd0, hinE d]
      · simp only [rebalanceSimCfg, (hwk0 i).2 d, SignType.zero_eq_zero, SignType.coe_zero,
          add_zero]
        by_cases hd0 : d = 0
        · subst hd0
          simpa [HierTape.evalAt] using hwkE i 0
        · simp [hd0, hwkE i d]
    · have hsc_q : sc.state = some q := hst.trans hq
      have hin_head : sc.inTape.head = inTapeFun x cfg.inputPos.val := by
        simpa [HierTape.evalAt] using hinE 0
      have hin_sym : sc.inTape.head.toSymbol = cfg.inputSymbol := by
        rw [hin_head, Cfg.inputSymbol_eq_inputAt]
        exact inTapeFun_toSymbol x (cfg.inputPos.cast (by simp))
      have hwk_head : (fun i => (sc.workTapes i).head) = cfg.workTapeSymbols := by
        funext i
        simpa [HierTape.evalAt, Cfg.workTapeSymbols] using hwkE i 0
      have htm_step : tm.step cfg =
          (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg :=
        MultiTapeTM.step_of_state hq
      rw [htm_step]
      set act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
      have hloc_eq : localStep tm sc =
          { state := act.state
            out := sc.out.push act.output
            inTape := sc.inTape.shift sc.inTape.head (clampInputMove sc.inTape.head act.inputTape)
            workTapes i :=
              (sc.workTapes i).shift ((act.workTapes i).1.getD (sc.workTapes i).head)
                (act.workTapes i).2 } := by
        simp [localStep, hsc_q, hin_sym, hwk_head, act]
      have hin_step := HierTape.evalAt_rebalance .leftEnd .rightEnd hinV ht
        sc.inTape.head (clampInputMove sc.inTape.head act.inputTape)
      have hwk_step (i : Fin k) := HierTape.evalAt_rebalance (none : Option Bool) none (hwkV i) ht
        ((act.workTapes i).1.getD (sc.workTapes i).head) (act.workTapes i).2
      rw [hloc_eq]
      refine ⟨rfl, by simp [rebalanceSimCfg, hout, OutView.ofList_append_toList],
        hin_step.1, fun d => ?_, fun i => (hwk_step i).1, fun i d => ?_⟩
      · simp only [rebalanceSimCfg, hin_step.2 d, Action.apply_inputPos]
        have hmove := clampInputMove_eq x (cfg.inputPos.cast (by simp)) act.inputTape
        have hpos_eq : ((moveInputPos cfg.inputPos act.inputTape).val : ℤ) =
            (cfg.inputPos.val : ℤ) + (clampInputMove sc.inTape.head act.inputTape : ℤ) := by
          rw [hin_head]
          simpa [val_moveInputPos_eq] using hmove
        rw [hpos_eq, add_assoc, add_comm (clampInputMove sc.inTape.head act.inputTape : ℤ) d]
        by_cases h0 : d + (clampInputMove sc.inTape.head act.inputTape : ℤ) = 0
        · simp only [h0, ↓reduceIte, add_zero]
          exact hin_head
        · simp [h0, hinE]
      · simp only [rebalanceSimCfg, (hwk_step i).2 d, Action.apply_workTapes_eq_ite,
          Action.apply_workTapePos]
        have hwk_i : (sc.workTapes i).head = cfg.workTapes i (cfg.workTapePos i) := by
          simpa [HierTape.evalAt] using hwkE i 0
        have hadd : cfg.workTapePos i + ((act.workTapes i).2 : ℤ) + d =
            cfg.workTapePos i + (d + ((act.workTapes i).2 : ℤ)) := by ring
        rw [hadd]
        by_cases h0 : d + ((act.workTapes i).2 : ℤ) = 0
        · simp [h0, hwk_i]
        · have hne : cfg.workTapePos i + (d + ((act.workTapes i).2 : ℤ)) ≠ cfg.workTapePos i := by
            omega
          simp [h0, hne, hwkE i]

/-! ### Part 5: De Morgan circuit synthesis of `simRun` with `O((n + T) log(n + T))` gates -/

/-- 2-bit encoding of a 4-element (or smaller) cell alphabet. -/
private structure BitPairCode (α : Type*) where
  encode : α → Bool × Bool
  decode : Bool × Bool → α
  decode_encode : ∀ a, decode (encode a) = a

private def inCellCode : BitPairCode InCell where
  encode
    | .leftEnd => (false, false)
    | .rightEnd => (false, true)
    | .bit false => (true, false)
    | .bit true => (true, true)
  decode
    | (false, false) => .leftEnd
    | (false, true) => .rightEnd
    | (true, false) => .bit false
    | (true, true) => .bit true
  decode_encode a := by cases a with | bit b => cases b <;> rfl | _ => rfl

private def optBoolCode : BitPairCode (Option Bool) where
  encode
    | none => (false, false)
    | some false => (true, false)
    | some true => (true, true)
  decode
    | (false, _) => none
    | (true, false) => some false
    | (true, true) => some true
  decode_encode a := by rcases a with _ | (_ | _) <;> rfl

/-- Synthesis of a 2-level `if c₁ then a else if c₂ then b else d` in 8 gates. -/
private theorem synthesis_mux2 {n : ℕ} {s : Set (BooleanFunction n)}
    {c₁ c₂ a b d : BooleanFunction n} (hc₁ : c₁ ∈ s) (hc₂ : c₂ ∈ s)
    (ha : a ∈ s) (hb : b ∈ s) (hd : d ∈ s) :
    Synthesis interpretation s {fun x => if c₁ x then a x else if c₂ x then b x else d x} 8 :=
  (Synthesis.mux hc₂ hb hd).trans
    (Synthesis.mux (Or.inl hc₁) (Or.inl ha) (Or.inr rfl))

/-- Synthesis of a 3-level `if c₁ then a₁ else if c₂ then a₂ else if c₃ then a₃ else a₄` in 12
gates. -/
private theorem synthesis_mux3 {n : ℕ} {s : Set (BooleanFunction n)}
    {c₁ c₂ c₃ a₁ a₂ a₃ a₄ : BooleanFunction n}
    (hc₁ : c₁ ∈ s) (hc₂ : c₂ ∈ s) (hc₃ : c₃ ∈ s)
    (ha₁ : a₁ ∈ s) (ha₂ : a₂ ∈ s) (ha₃ : a₃ ∈ s) (ha₄ : a₄ ∈ s) :
    Synthesis interpretation s
      {fun x => if c₁ x then a₁ x else if c₂ x then a₂ x else if c₃ x then a₃ x else a₄ x} 12 :=
  (synthesis_mux2 hc₂ hc₃ ha₂ ha₃ ha₄).trans
    (Synthesis.mux (Or.inl hc₁) (Or.inl ha₁) (Or.inr rfl))

/-- Wire set representing a family of level-`j` blocks: `6` one-hot count bits plus `10 * 2 ^ j`
cell bits (`2` bits per cell across `5` slots of width `2 ^ j`). -/
private def blockWires {α : Type*} {n j : ℕ} (code : BitPairCode α)
    (b : BitString n → Block α j) : Set (BooleanFunction n) :=
  (Set.range fun r : Fin 6 => fun x => decide ((b x).cnt = r)) ∪
  (Set.range fun p : Fin 5 × Fin (2 ^ j) × Bool =>
    fun x => if p.2.2 then (code.encode ((b x).slots p.1 p.2.1)).2
             else (code.encode ((b x).slots p.1 p.2.1)).1)

private theorem cnt_mem_blockWires {α : Type*} {n j : ℕ} (code : BitPairCode α)
    (b : BitString n → Block α j) (r : Fin 6) :
    (fun x => decide ((b x).cnt = r)) ∈ blockWires code b :=
  Or.inl ⟨r, rfl⟩

private theorem slot_mem_blockWires {α : Type*} {n j : ℕ} (code : BitPairCode α)
    (b : BitString n → Block α j) (r : Fin 5) (i : Fin (2 ^ j)) (bit : Bool) :
    (fun x => if bit then (code.encode ((b x).slots r i)).2
              else (code.encode ((b x).slots r i)).1) ∈ blockWires code b :=
  Or.inr ⟨(r, i, bit), rfl⟩

/-- Wire set representing a `HalfTape α K`: union of `blockWires` across levels `0..K`. -/
private def halfTapeWires {α : Type*} {n K : ℕ} (code : BitPairCode α)
    (ht : BitString n → HalfTape α K) : Set (BooleanFunction n) :=
  ⋃ j : Fin (K + 1), blockWires code fun x => ht x j

/-- Wire set representing a `HierTape α K`: `2` head bits plus both half-tapes. -/
private def hierTapeWires {α : Type*} {n K : ℕ} (code : BitPairCode α)
    (ht : BitString n → HierTape α K) : Set (BooleanFunction n) :=
  (Set.range fun bit : Bool => fun x =>
    if bit then (code.encode (ht x).head).2 else (code.encode (ht x).head).1) ∪
  halfTapeWires code (fun x => (ht x).left) ∪
  halfTapeWires code (fun x => (ht x).right)

/-- Wire set representing a `SimCfg k State K`. -/
private def simWires {k n K : ℕ} {State : Type} [DecidableEq State]
    (sc : BitString n → SimCfg k State K) : Set (BooleanFunction n) :=
  (Set.range fun q : Option State => fun x => decide ((sc x).state = q)) ∪
  (Set.range fun o : OutView => fun x => decide ((sc x).out = o)) ∪
  hierTapeWires inCellCode (fun x => (sc x).inTape) ∪
  ⋃ i : Fin k, hierTapeWires optBoolCode (fun x => (sc x).workTapes i)

private theorem synthesis_range {n : ℕ} {ι : Type*} [Fintype ι] {s : Set (BooleanFunction n)}
    (f : ι → BooleanFunction n) (c : ι → ℕ)
    (h : ∀ i : ι, Synthesis interpretation s {f i} (c i)) :
    Synthesis interpretation s (Set.range f) (∑ i : ι, c i) :=
  (Synthesis.biUnion (I := interpretation) Finset.univ (fun i => {f i}) c
    (fun i _ => h i)).mono .rfl
    (fun _ ⟨i, hi⟩ => Set.mem_biUnion (Finset.mem_univ i) hi.symm) le_rfl

private theorem synthesis_range_const {n : ℕ} {ι : Type*} [Fintype ι]
    {s : Set (BooleanFunction n)} (f : ι → BooleanFunction n) (c : ℕ)
    (h : ∀ i : ι, Synthesis interpretation s {f i} c) :
    Synthesis interpretation s (Set.range f) (Fintype.card ι * c) :=
  (synthesis_range f (fun _ => c) h).mono .rfl .rfl (by simp)

private theorem synthesis_iUnion_const {n : ℕ} {ι : Type*} [Fintype ι]
    {s : Set (BooleanFunction n)} (t : ι → Set (BooleanFunction n)) (c : ℕ)
    (h : ∀ i : ι, Synthesis interpretation s (t i) c) :
    Synthesis interpretation s (⋃ i : ι, t i) (Fintype.card ι * c) :=
  (Synthesis.biUnion (I := interpretation) Finset.univ t (fun _ => c)
    (fun i _ => h i)).mono .rfl
    (fun _ hf => let ⟨i, hi⟩ := Set.mem_iUnion.1 hf; Set.mem_biUnion (Finset.mem_univ i) hi)
    (by simp)

private def stepFin6 (dec inc : Bool) (c : Fin 6) : Fin 6 :=
  if dec then (if c.val > 0 then ⟨c.val - 1, by omega⟩ else c)
  else if inc then (if h : c.val < 5 then ⟨c.val + 1, by omega⟩ else c)
  else c

/-- Shared one-hot `Fin 6` count update (decrement on `isDec`, increment on `isInc`, else keep). -/
private theorem synthesis_blockCnt_step {n : ℕ} {s : Set (BooleanFunction n)}
    (cnt cnt' : BitString n → Fin 6) (isDec isInc : BooleanFunction n)
    (hcnt : ∀ r : Fin 6, (fun x => decide (cnt x = r)) ∈ s)
    (hDec : isDec ∈ s) (hInc : isInc ∈ s)
    (hspec : ∀ x, cnt' x = stepFin6 (isDec x) (isInc x) (cnt x)) :
    Synthesis interpretation s (Set.range fun r : Fin 6 => fun x => decide (cnt' x = r)) 60 := by
  refine (synthesis_range_const (fun r : Fin 6 => fun x => decide (cnt' x = r)) 10
    fun r => ?_).mono .rfl .rfl (by simp)
  let isB (q : Fin 6) : BooleanFunction n := fun x => decide (cnt x = q)
  let fDec : BooleanFunction n :=
    if r.val = 0 then fun x => isB 0 x || isB 1 x
    else if h : r.val + 1 < 6 then isB ⟨r.val + 1, h⟩
    else fun _ => false
  let fInc : BooleanFunction n :=
    if r.val = 5 then fun x => isB 4 x || isB 5 x
    else if r.val = 0 then fun _ => false
    else isB ⟨r.val - 1, by omega⟩
  have hfDec : Synthesis interpretation s {fDec} 1 := by
    dsimp only [fDec]
    split_ifs
    · exact (Synthesis.of_mem (hcnt 0)).or (Synthesis.of_mem (hcnt 1))
    · exact (Synthesis.of_mem (hcnt _)).mono .rfl .rfl (by omega)
    · exact Synthesis.const false
  have hfInc : Synthesis interpretation s {fInc} 1 := by
    dsimp only [fInc]
    split_ifs
    · exact (Synthesis.of_mem (hcnt 4)).or (Synthesis.of_mem (hcnt 5))
    · exact Synthesis.const false
    · exact (Synthesis.of_mem (hcnt _)).mono .rfl .rfl (by omega)
  have hcomb := (hfDec.union hfInc).trans (synthesis_mux2 (Or.inl hDec) (Or.inl hInc)
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl (hcnt r)))
  refine (Synthesis.congr_iff hcomb fun x => ?_).mono .rfl .rfl (by omega)
  rw [hspec x]
  rcases hc : cnt x with ⟨v, hv⟩
  cases isDec x with
  | false =>
    cases isInc x <;> fin_cases r <;> interval_cases v <;>
      simp [stepFin6, isB, fDec, fInc, hc]
  | true =>
    fin_cases r <;> interval_cases v <;> simp [stepFin6, isB, fDec, hc]

private theorem synthesis_rebalancePair_fstSlots {α : Type*} {n j : ℕ} (code : BitPairCode α)
    {s : Set (BooleanFunction n)}
    (b : BitString n → Block α j) (p : BitString n → Block α (j + 1))
    (hb : blockWires code b ⊆ s) (hp : blockWires code p ⊆ s) :
    Synthesis interpretation s
      (Set.range fun q : Fin 5 × Fin (2 ^ j) × Bool =>
        fun x => if q.2.2 then (code.encode ((rebalancePair (b x) (p x)).1.slots q.1 q.2.1)).2
                 else (code.encode ((rebalancePair (b x) (p x)).1.slots q.1 q.2.1)).1)
      (32 * 2 ^ j) := by
  let costFn : Fin 5 × Fin (2 ^ j) × Bool → ℕ := fun q =>
    match q.1.val with
    | 0 => 4
    | 1 => 8
    | 2 => 4
    | _ => 0
  have hsum : ∑ q : Fin 5 × Fin (2 ^ j) × Bool, costFn q = 32 * 2 ^ j := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_five, costFn]
    ring
  refine (synthesis_range _ costFn fun ⟨r, i, bit⟩ => ?_).mono .rfl .rfl (by rw [hsum])
  have hisC (c : Fin 6) : (fun x => decide ((b x).cnt = c)) ∈ s := hb (cnt_mem_blockWires code b c)
  have hslotB (r' : Fin 5) (i' : Fin (2 ^ j)) :
      (fun x => if bit then (code.encode ((b x).slots r' i')).2
                else (code.encode ((b x).slots r' i')).1) ∈ s :=
    hb (slot_mem_blockWires code b r' i' bit)
  have hslotP (r' : Fin 5) (i' : Fin (2 ^ (j + 1))) :
      (fun x => if bit then (code.encode ((p x).slots r' i')).2
                else (code.encode ((p x).slots r' i')).1) ∈ s :=
    hp (slot_mem_blockWires code p r' i' bit)
  let i0 : Fin (2 ^ (j + 1)) :=
    ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))⟩
  let i1 : Fin (2 ^ (j + 1)) := ⟨2 ^ j + i.val, by
    have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
    omega⟩
  fin_cases r
  · refine Synthesis.congr_iff
      (Synthesis.mux (hisC 0) (hslotP 0 i0) (hslotB 0 i)) fun x => ?_
    rcases h : (b x).cnt with ⟨v, hv⟩
    cases bit <;> interval_cases v <;>
      simp [rebalancePair, rebalanceFstSlots, splitChunk₀, i0, h]
  · refine Synthesis.congr_iff
      (synthesis_mux2 (hisC 0) (hisC 1) (hslotP 0 i1) (hslotP 0 i0) (hslotB 1 i)) fun x => ?_
    rcases h : (b x).cnt with ⟨v, hv⟩
    cases bit <;> interval_cases v <;>
      simp [rebalancePair, rebalanceFstSlots, splitChunk₀, splitChunk₁, i0, i1, h]
  · refine Synthesis.congr_iff
      (Synthesis.mux (hisC 1) (hslotP 0 i1) (hslotB 2 i)) fun x => ?_
    rcases h : (b x).cnt with ⟨v, hv⟩
    cases bit <;> interval_cases v <;>
      simp [rebalancePair, rebalanceFstSlots, splitChunk₁, i1, h]
  · exact Synthesis.of_mem (hslotB 3 i)
  · exact Synthesis.of_mem (hslotB 4 i)

private theorem synthesis_rebalancePair_sndSlots {α : Type*} {n j : ℕ} (code : BitPairCode α)
    {s : Set (BooleanFunction n)}
    (b : BitString n → Block α j) (p : BitString n → Block α (j + 1))
    (hb : blockWires code b ⊆ s) (hp : blockWires code p ⊆ s)
    (hBor : (fun x => decide ((b x).cnt = 0) || decide ((b x).cnt = 1)) ∈ s)
    (hPush : (fun x => decide ((b x).cnt = 4) || decide ((b x).cnt = 5)) ∈ s) :
    Synthesis interpretation s
      (Set.range fun q : Fin 5 × Fin (2 ^ (j + 1)) × Bool =>
        fun x => if q.2.2 then (code.encode ((rebalancePair (b x) (p x)).2.slots q.1 q.2.1)).2
                 else (code.encode ((rebalancePair (b x) (p x)).2.slots q.1 q.2.1)).1)
      (160 * 2 ^ j) := by
  let costFn : Fin 5 × Fin (2 ^ (j + 1)) × Bool → ℕ := fun q =>
    match q.1.val with
    | 0 => 12
    | 1 => 8
    | 2 => 8
    | 3 => 8
    | _ => 4
  have hsum : ∑ q : Fin 5 × Fin (2 ^ (j + 1)) × Bool, costFn q = 160 * 2 ^ j := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_five, costFn, pow_succ]
    ring
  refine (synthesis_range _ costFn fun ⟨r, i, bit⟩ => ?_).mono .rfl .rfl (by rw [hsum])
  have hisC (c : Fin 6) : (fun x => decide ((b x).cnt = c)) ∈ s := hb (cnt_mem_blockWires code b c)
  have hslotB (r' : Fin 5) (i' : Fin (2 ^ j)) :
      (fun x => if bit then (code.encode ((b x).slots r' i')).2
                else (code.encode ((b x).slots r' i')).1) ∈ s :=
    hb (slot_mem_blockWires code b r' i' bit)
  have hslotP (r' : Fin 5) :
      (fun x => if bit then (code.encode ((p x).slots r' i)).2
                else (code.encode ((p x).slots r' i)).1) ∈ s :=
    hp (slot_mem_blockWires code p r' i bit)
  fin_cases r
  · by_cases hi : i.val < 2 ^ j
    · let i' : Fin (2 ^ j) := ⟨i.val, hi⟩
      refine Synthesis.congr_iff
        (synthesis_mux3 hBor (hisC 4) (hisC 5)
          (hslotP 1) (hslotB 2 i') (hslotB 3 i') (hslotP 0)) fun x => ?_
      rcases h : (b x).cnt with ⟨v, hv⟩
      cases bit <;> interval_cases v <;>
        simp [rebalancePair, rebalanceSndSlots, mergeChunk, hi, i', h]
    · let i' : Fin (2 ^ j) := ⟨i.val - 2 ^ j, by
        have := i.isLt
        have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
        omega⟩
      refine Synthesis.congr_iff
        (synthesis_mux3 hBor (hisC 4) (hisC 5)
          (hslotP 1) (hslotB 3 i') (hslotB 4 i') (hslotP 0)) fun x => ?_
      rcases h : (b x).cnt with ⟨v, hv⟩
      cases bit <;> interval_cases v <;>
        simp [rebalancePair, rebalanceSndSlots, mergeChunk, hi, i', h]
  · refine Synthesis.congr_iff
      (synthesis_mux2 hBor hPush (hslotP 2) (hslotP 0) (hslotP 1)) fun x => ?_
    rcases h : (b x).cnt with ⟨v, hv⟩
    cases bit <;> interval_cases v <;> simp [rebalancePair, rebalanceSndSlots, h]
  · refine Synthesis.congr_iff
      (synthesis_mux2 hBor hPush (hslotP 3) (hslotP 1) (hslotP 2)) fun x => ?_
    rcases h : (b x).cnt with ⟨v, hv⟩
    cases bit <;> interval_cases v <;> simp [rebalancePair, rebalanceSndSlots, h]
  · refine Synthesis.congr_iff
      (synthesis_mux2 hBor hPush (hslotP 4) (hslotP 2) (hslotP 3)) fun x => ?_
    rcases h : (b x).cnt with ⟨v, hv⟩
    cases bit <;> interval_cases v <;> simp [rebalancePair, rebalanceSndSlots, h]
  · refine Synthesis.congr_iff (Synthesis.mux hPush (hslotP 3) (hslotP 4)) fun x => ?_
    rcases h : (b x).cnt with ⟨v, hv⟩
    cases bit <;> interval_cases v <;> simp [rebalancePair, rebalanceSndSlots, h]

/-- **Gate count of one `rebalancePair` at level `j`**: at most `270 * 2 ^ j` De Morgan gates. -/
private theorem synthesis_rebalancePair {α : Type*} {n j : ℕ} (code : BitPairCode α)
    {s : Set (BooleanFunction n)}
    (b : BitString n → Block α j) (p : BitString n → Block α (j + 1))
    (hb : blockWires code b ⊆ s) (hp : blockWires code p ⊆ s) :
    Synthesis interpretation s
      (blockWires code (fun x => (rebalancePair (b x) (p x)).1) ∪
        blockWires code (fun x => (rebalancePair (b x) (p x)).2))
      (270 * 2 ^ j) := by
  let isC (r : Fin 6) : BooleanFunction n := fun x => decide ((b x).cnt = r)
  have hisC (r : Fin 6) : isC r ∈ s := hb (cnt_mem_blockWires code b r)
  let isBorrow : BooleanFunction n := fun x => isC 0 x || isC 1 x
  let isPush : BooleanFunction n := fun x => isC 4 x || isC 5 x
  have hflags : Synthesis interpretation s {isBorrow, isPush} 2 := by
    have h1 : Synthesis interpretation s {isBorrow} 1 :=
      (Synthesis.of_mem (hisC 0)).or (Synthesis.of_mem (hisC 1))
    have h2 : Synthesis interpretation s {isPush} 1 :=
      (Synthesis.of_mem (hisC 4)).or (Synthesis.of_mem (hisC 5))
    exact (h1.union h2).mono .rfl (by rw [Set.insert_eq]) le_rfl
  set s1 := s ∪ {isBorrow, isPush}
  have hb1 : blockWires code b ⊆ s1 := hb.trans Set.subset_union_left
  have hp1 : blockWires code p ⊆ s1 := hp.trans Set.subset_union_left
  have hisC1 (r : Fin 6) : isC r ∈ s1 := Or.inl (hisC r)
  have hBor1 : isBorrow ∈ s1 := Or.inr (Or.inl rfl)
  have hPush1 : isPush ∈ s1 := Or.inr (Or.inr rfl)
  have hbCnt : Synthesis interpretation s1
      (Set.range fun r : Fin 6 => fun x => decide ((rebalancePair (b x) (p x)).1.cnt = r)) 12 := by
    refine (synthesis_range_const _ 2 fun r : Fin 6 => ?_).mono .rfl .rfl (by simp)
    have hconst (hr : r.val ≠ 2 ∧ r.val ≠ 3) :
        Synthesis interpretation s1 {fun x => decide ((rebalancePair (b x) (p x)).1.cnt = r)} 2 :=
      (Synthesis.of_forall_eq_const false fun x => by
        rcases h : (b x).cnt with ⟨v, hv⟩
        fin_cases r <;> interval_cases v <;>
          simp [rebalancePair, rebalanceFstCnt, h] at hr ⊢).mono .rfl .rfl (by omega)
    fin_cases r
    · exact hconst (by decide)
    · exact hconst (by decide)
    · refine Synthesis.congr_iff (((Synthesis.of_mem (hisC1 0)).or (Synthesis.of_mem (hisC1 2))).or
        (Synthesis.of_mem (hisC1 4))) fun x => ?_
      rcases h : (b x).cnt with ⟨v, hv⟩
      interval_cases v <;> simp [rebalancePair, rebalanceFstCnt, isC, h]
    · refine Synthesis.congr_iff (((Synthesis.of_mem (hisC1 1)).or (Synthesis.of_mem (hisC1 3))).or
        (Synthesis.of_mem (hisC1 5))) fun x => ?_
      rcases h : (b x).cnt with ⟨v, hv⟩
      interval_cases v <;> simp [rebalancePair, rebalanceFstCnt, isC, h]
    · exact hconst (by decide)
    · exact hconst (by decide)
  have hpCnt : Synthesis interpretation s1
      (Set.range fun r : Fin 6 => fun x => decide ((rebalancePair (b x) (p x)).2.cnt = r)) 60 :=
    synthesis_blockCnt_step (fun x => (p x).cnt) (fun x => (rebalancePair (b x) (p x)).2.cnt)
      isBorrow isPush (fun r => hp1 (cnt_mem_blockWires code p r)) hBor1 hPush1 fun x => by
        rcases hb' : (b x).cnt with ⟨vb, hvb⟩
        interval_cases vb <;>
          simp [rebalancePair, rebalanceSndCnt, stepFin6, isBorrow, isPush, isC, hb']
  have hbSlots := synthesis_rebalancePair_fstSlots code b p hb1 hp1
  have hpSlots := synthesis_rebalancePair_sndSlots code b p hb1 hp1 hBor1 hPush1
  have hall := hflags.trans ((hbCnt.union hbSlots).union (hpCnt.union hpSlots))
  refine hall.mono .rfl (by simp only [blockWires]; rfl) ?_
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  omega

/-- Rebalancing one level `j < K` of a half-tape costs at most `270 * 2 ^ j` gates (untouched
levels remain in `s` at zero cost). -/
private theorem synthesis_rebalanceOne {α : Type*} {n K j : ℕ} (code : BitPairCode α)
    (hj : j < K) {s : Set (BooleanFunction n)} (ht : BitString n → HalfTape α K)
    (hht : halfTapeWires code ht ⊆ s) :
    Synthesis interpretation s (halfTapeWires code fun x => rebalanceOne (ht x) j hj)
      (270 * 2 ^ j) := by
  have hpair := synthesis_rebalancePair code (fun x => ht x ⟨j, by omega⟩)
    (fun x => ht x ⟨j + 1, by omega⟩)
    ((Set.subset_iUnion _ ⟨j, by omega⟩).trans hht)
    ((Set.subset_iUnion _ ⟨j + 1, by omega⟩).trans hht)
  refine (hpair.trans (Synthesis.of_subset (s := s ∪ _)
    (t := halfTapeWires code fun x => rebalanceOne (ht x) j hj) ?_)).mono .rfl .rfl (by omega)
  rintro f hf
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hf
  by_cases hmj : m.val = j
  · have hm_eq : m = ⟨j, Nat.lt_succ_of_lt hj⟩ := Fin.ext hmj
    subst hm_eq
    have hfun : (fun x => rebalanceOne (ht x) j hj ⟨j, Nat.lt_succ_of_lt hj⟩) =
        fun x => (rebalancePair (ht x ⟨j, by omega⟩) (ht x ⟨j + 1, by omega⟩)).1 :=
      funext fun x => rebalanceOne_apply_eq (ht x) j hj
    rw [hfun] at hm
    exact Or.inr (Or.inl hm)
  · by_cases hmj1 : m.val = j + 1
    · have hm_eq : m = ⟨j + 1, Nat.succ_lt_succ hj⟩ := Fin.ext hmj1
      subst hm_eq
      have hfun : (fun x => rebalanceOne (ht x) j hj ⟨j + 1, Nat.succ_lt_succ hj⟩) =
          fun x => (rebalancePair (ht x ⟨j, by omega⟩) (ht x ⟨j + 1, by omega⟩)).2 :=
        funext fun x => rebalanceOne_apply_succ (ht x) j hj
      rw [hfun] at hm
      exact Or.inr (Or.inr hm)
    · have hfun : (fun x => rebalanceOne (ht x) j hj m) = fun x => ht x m :=
        funext fun x => rebalanceOne_apply_ne (ht x) j hj m hmj hmj1
      rw [hfun] at hm
      exact Or.inl (hht (Set.mem_iUnion.2 ⟨m, hm⟩))

/-- Gate cost of rebalancing a single half-tape at step `stepNum`. -/
private def rebalanceCost (K stepNum : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, if 2 ^ (j + 1) ∣ stepNum then 270 * 2 ^ j else 0

private theorem synthesis_rebalanceUpTo {α : Type*} {n K : ℕ} (code : BitPairCode α)
    (stepNum : ℕ) {s : Set (BooleanFunction n)} (ht : BitString n → HalfTape α K)
    (hht : halfTapeWires code ht ⊆ s) :
    ∀ (m : ℕ) (hm : m ≤ K),
      Synthesis interpretation s (halfTapeWires code fun x => rebalanceUpTo stepNum m hm (ht x))
        (∑ j ∈ Finset.range m, if 2 ^ (j + 1) ∣ stepNum then 270 * 2 ^ j else 0)
  | 0, _ => by
    simpa [rebalanceUpTo] using Synthesis.of_subset (I := interpretation) hht
  | m + 1, hm => by
    have ih := synthesis_rebalanceUpTo code stepNum ht hht m (by omega)
    rw [Finset.sum_range_succ]
    by_cases hdvd : 2 ^ (m + 1) ∣ stepNum
    · simp only [rebalanceUpTo, hdvd, ↓reduceIte]
      exact ih.trans (synthesis_rebalanceOne code (by omega)
        (fun x => rebalanceUpTo stepNum m (by omega) (ht x)) Set.subset_union_right)
    · simp only [rebalanceUpTo, hdvd, ↓reduceIte, add_zero]
      exact ih

private theorem synthesis_rebalanceHalfTape {α : Type*} {n K : ℕ} (code : BitPairCode α)
    (stepNum : ℕ) {s : Set (BooleanFunction n)} (ht : BitString n → HalfTape α K)
    (hht : halfTapeWires code ht ⊆ s) :
    Synthesis interpretation s (halfTapeWires code fun x => rebalanceHalfTape stepNum (ht x))
      (rebalanceCost K stepNum) :=
  synthesis_rebalanceUpTo code stepNum ht hht K le_rfl

/-- Synthesize a shifted level-0 block (`pop` / `push w` / keep) in `132` gates. -/
private theorem synthesis_block0_shift {α : Type*} {n : ℕ} (code : BitPairCode α)
    {s : Set (BooleanFunction n)} (w : BitString n → α)
    (hw_bit : ∀ bit : Bool,
      (fun x => if bit then (code.encode (w x)).2 else (code.encode (w x)).1) ∈ s)
    (b : BitString n → Block α 0) (isPop isPush : BooleanFunction n)
    (hb : blockWires code b ⊆ s) (hPop : isPop ∈ s) (hPush : isPush ∈ s)
    (hdisj : ∀ x, ¬ (isPop x = true ∧ isPush x = true)) :
    Synthesis interpretation s
      (blockWires code fun x =>
        if isPop x then (b x).pop0 else if isPush x then (b x).push0 (w x) else b x) 132 := by
  let b' : BitString n → Block α 0 := fun x =>
    if isPop x then (b x).pop0 else if isPush x then (b x).push0 (w x) else b x
  have hcnt : Synthesis interpretation s
      (Set.range fun r : Fin 6 => fun x => decide ((b' x).cnt = r)) 60 :=
    synthesis_blockCnt_step (fun x => (b x).cnt) (fun x => (b' x).cnt) isPop isPush
      (fun r => hb (cnt_mem_blockWires code b r)) hPop hPush fun x => by
        cases h1 : isPop x with
        | false => cases h2 : isPush x <;> simp [b', Block.pop0, Block.push0, stepFin6, h1, h2]
        | true => simp [b', Block.pop0, stepFin6, h1]
  have hslots : Synthesis interpretation s
      (Set.range fun q : Fin 5 × Fin (2 ^ 0) × Bool => fun x =>
        if q.2.2 then (code.encode ((b' x).slots q.1 q.2.1)).2
        else (code.encode ((b' x).slots q.1 q.2.1)).1) 72 := by
    let costFn : Fin 5 × Fin (2 ^ 0) × Bool → ℕ := fun q => if q.1.val = 4 then 4 else 8
    have hsum : ∑ q : Fin 5 × Fin (2 ^ 0) × Bool, costFn q = 72 := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_five, costFn]
    refine (synthesis_range _ costFn fun ⟨r, i, bit⟩ => ?_).mono .rfl .rfl (by rw [hsum])
    have hi0 : i = 0 := Fin.ext (by have := i.isLt; simp at this; omega)
    subst hi0
    have hb_slot (r' : Fin 5) :
        (fun x => if bit then (code.encode ((b x).slots r' 0)).2
                  else (code.encode ((b x).slots r' 0)).1) ∈ s :=
      hb (slot_mem_blockWires code b r' 0 bit)
    have hmux {fPop fPush fKeep : BooleanFunction n}
        (h1 : fPop ∈ s) (h2 : fPush ∈ s) (h3 : fKeep ∈ s)
        (hspec : ∀ x,
          (if bit then (code.encode ((b' x).slots r 0)).2
           else (code.encode ((b' x).slots r 0)).1) =
          if isPop x then fPop x else if isPush x then fPush x else fKeep x) :
        Synthesis interpretation s {fun x =>
          if bit then (code.encode ((b' x).slots r 0)).2
          else (code.encode ((b' x).slots r 0)).1} 8 :=
      Synthesis.congr_iff (synthesis_mux2 hPop hPush h1 h2 h3) fun x => by rw [hspec x]
    fin_cases r
    · exact hmux (hb_slot 1) (hw_bit bit) (hb_slot 0) fun x => by
        cases h1 : isPop x <;> cases h2 : isPush x <;> cases bit <;>
          simp [b', Block.pop0, Block.push0, h1, h2]
    · exact hmux (hb_slot 2) (hb_slot 0) (hb_slot 1) fun x => by
        cases h1 : isPop x <;> cases h2 : isPush x <;> cases bit <;>
          simp [b', Block.pop0, Block.push0, h1, h2]
    · exact hmux (hb_slot 3) (hb_slot 1) (hb_slot 2) fun x => by
        cases h1 : isPop x <;> cases h2 : isPush x <;> cases bit <;>
          simp [b', Block.pop0, Block.push0, h1, h2]
    · exact hmux (hb_slot 4) (hb_slot 2) (hb_slot 3) fun x => by
        cases h1 : isPop x <;> cases h2 : isPush x <;> cases bit <;>
          simp [b', Block.pop0, Block.push0, h1, h2]
    · refine Synthesis.congr_iff (Synthesis.mux hPush (hb_slot 3) (hb_slot 4)) fun x => ?_
      cases h1 : isPop x with
      | false =>
        cases h2 : isPush x <;> cases bit <;> simp [b', Block.pop0, Block.push0, h1, h2]
      | true =>
        have h2 : isPush x = false := Bool.eq_false_iff.2 fun h => hdisj x ⟨h1, h⟩
        cases bit <;> simp [b', Block.pop0, Block.push0, h1, h2]
  exact (hcnt.union hslots).mono .rfl (by simp only [blockWires, b']; rfl) (by omega)

/-- Synthesis of one `HierTape.shift` (writing `w` and moving by `m`) in at most `280` gates. -/
private theorem synthesis_hierTape_shift {α : Type*} {n K : ℕ} (code : BitPairCode α)
    {s : Set (BooleanFunction n)}
    (ht : BitString n → HierTape α K)
    (w : BitString n → α) (m : BitString n → SignType)
    (hht : hierTapeWires code ht ⊆ s)
    (hw0 : (fun x => (code.encode (w x)).1) ∈ s)
    (hw1 : (fun x => (code.encode (w x)).2) ∈ s)
    (hmNeg : (fun x => decide (m x = .neg)) ∈ s)
    (hmPos : (fun x => decide (m x = .pos)) ∈ s) :
    Synthesis interpretation s (hierTapeWires code fun x => (ht x).shift (w x) (m x)) 280 := by
  let isNeg : BooleanFunction n := fun x => decide (m x = .neg)
  let isPos : BooleanFunction n := fun x => decide (m x = .pos)
  have hL0 : blockWires code (fun x => (ht x).left 0) ⊆ s :=
    ((Set.subset_iUnion _ (0 : Fin (K + 1))).trans (Set.subset_union_right.trans
      Set.subset_union_left)).trans hht
  have hR0 : blockWires code (fun x => (ht x).right 0) ⊆ s :=
    ((Set.subset_iUnion _ (0 : Fin (K + 1))).trans Set.subset_union_right).trans hht
  have hw_bit (bit : Bool) :
      (fun x => if bit then (code.encode (w x)).2 else (code.encode (w x)).1) ∈ s := by
    cases bit <;> simpa using ‹_›
  have hhead : Synthesis interpretation s
      (Set.range fun bit : Bool => fun x =>
        if bit then (code.encode ((ht x).shift (w x) (m x)).head).2
        else (code.encode ((ht x).shift (w x) (m x)).head).1) 16 := by
    refine (synthesis_range_const _ 8 fun bit : Bool => ?_).mono .rfl .rfl (by simp)
    refine Synthesis.congr_iff
      (synthesis_mux2 hmNeg hmPos (hL0 (slot_mem_blockWires code _ 0 0 bit))
        (hR0 (slot_mem_blockWires code _ 0 0 bit)) (hw_bit bit)) fun x => ?_
    cases m x <;> cases bit <;> simp [HierTape.shift]
  have hL0' := synthesis_block0_shift code w hw_bit (fun x => (ht x).left 0) isNeg isPos
    hL0 hmNeg hmPos fun x ⟨h1, h2⟩ => by
      simp only [isNeg, isPos, decide_eq_true_eq] at h1 h2
      rw [h1] at h2
      cases h2
  have hR0' := synthesis_block0_shift code w hw_bit (fun x => (ht x).right 0) isPos isNeg
    hR0 hmPos hmNeg fun x ⟨h1, h2⟩ => by
      simp only [isNeg, isPos, decide_eq_true_eq] at h1 h2
      rw [h1] at h2
      cases h2
  have hall := (hhead.union (hL0'.union hR0')).trans (Synthesis.of_subset
    (t := hierTapeWires code fun x => (ht x).shift (w x) (m x)) ?_)
  · exact hall.mono .rfl .rfl (by omega)
  rintro f ((⟨bit, rfl⟩ | hfL) | hfR)
  · exact Or.inr (Or.inl ⟨bit, rfl⟩)
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hfL
    by_cases hj0 : j.val = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      have hfun : (fun x => ((ht x).shift (w x) (m x)).left 0) =
          fun x => if isNeg x then ((ht x).left 0).pop0
                   else if isPos x then ((ht x).left 0).push0 (w x)
                   else (ht x).left 0 :=
        funext fun x => by
          cases hm : m x with
          | zero =>
            simp only [HierTape.shift, isNeg, isPos, hm, reduceCtorEq, decide_false,
              Bool.false_eq_true, ↓reduceIte]
          | neg => simp [HierTape.shift, HalfTape.update0, isNeg, hm]
          | pos => simp [HierTape.shift, HalfTape.update0, isNeg, isPos, hm]
      rw [hfun] at hj
      exact Or.inr (Or.inr (Or.inl hj))
    · have hfun : (fun x => ((ht x).shift (w x) (m x)).left j) = fun x => (ht x).left j :=
        funext fun x => by cases m x <;> simp [HierTape.shift, HalfTape.update0, hj0]
      rw [hfun] at hj
      exact Or.inl (hht (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨j, hj⟩))))
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hfR
    by_cases hj0 : j.val = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      have hfun : (fun x => ((ht x).shift (w x) (m x)).right 0) =
          fun x => if isPos x then ((ht x).right 0).pop0
                   else if isNeg x then ((ht x).right 0).push0 (w x)
                   else (ht x).right 0 :=
        funext fun x => by
          cases hm : m x with
          | zero =>
            simp only [HierTape.shift, isNeg, isPos, hm, reduceCtorEq, decide_false,
              Bool.false_eq_true, ↓reduceIte]
          | neg => simp [HierTape.shift, HalfTape.update0, isNeg, isPos, hm]
          | pos => simp [HierTape.shift, HalfTape.update0, isPos, hm]
      rw [hfun] at hj
      exact Or.inr (Or.inr (Or.inr hj))
    · have hfun : (fun x => ((ht x).shift (w x) (m x)).right j) = fun x => (ht x).right j :=
        funext fun x => by cases m x <;> simp [HierTape.shift, HalfTape.update0, hj0]
      rw [hfun] at hj
      exact Or.inl (hht (Or.inr (Set.mem_iUnion.2 ⟨j, hj⟩)))

/-- Synthesis of the initial configuration `initSimCfg tm K` from `inputs n`:
every cell bit is either a constant (`1` gate) or an input wire (`0` gates). -/
private theorem synthesis_inTapeFun_bit {n : ℕ} (z : ℤ) (bit : Bool) :
    Synthesis interpretation (inputs n)
      {fun x : BitString n => if bit then (inCellCode.encode (inTapeFun x z)).2
                              else (inCellCode.encode (inTapeFun x z)).1} 1 := by
  by_cases hz : z ≤ 0
  · exact Synthesis.of_forall_eq_const false fun x => by
      cases bit <;> simp [inTapeFun, hz, inCellCode]
  · by_cases hlt : (z - 1).toNat < n
    · cases bit
      · exact Synthesis.of_forall_eq_const true fun x => by
          have hcell : inTapeFun x z = .bit (x ⟨(z - 1).toNat, hlt⟩) := by
            simp only [inTapeFun, hz, ↓reduceIte, hlt, ↓reduceDIte]
          rw [hcell]; cases x ⟨(z - 1).toNat, hlt⟩ <;> rfl
      · refine (Synthesis.congr_iff (Synthesis.of_mem (s := inputs n) ⟨⟨(z - 1).toNat, hlt⟩, rfl⟩)
          fun x => ?_).mono .rfl .rfl (Nat.zero_le 1)
        have hcell : inTapeFun x z = .bit (x ⟨(z - 1).toNat, hlt⟩) := by
          simp only [inTapeFun, hz, ↓reduceIte, hlt, ↓reduceDIte]
        rw [hcell]
        dsimp only
        cases x ⟨(z - 1).toNat, hlt⟩ <;> rfl
    · exact Synthesis.of_forall_eq_const bit fun x => by
        have hcell : inTapeFun x z = .rightEnd := by
          simp only [inTapeFun, hz, ↓reduceIte, hlt, ↓reduceDIte]
        rw [hcell]; cases bit <;> rfl

private def halfTapeInitCost (K : ℕ) : ℕ :=
  6 * (K + 1) + 10 * (2 ^ (K + 1) - 1)

private theorem synthesis_initHalfTape {α : Type*} {n K : ℕ} (code : BitPairCode α)
    (f : BitString n → ℕ → α) (blank : α)
    (hf : ∀ (r : ℕ) (bit : Bool), Synthesis interpretation (inputs n)
      {fun x => if bit then (code.encode (f x r)).2 else (code.encode (f x r)).1} 1) :
    Synthesis interpretation (inputs n)
      (halfTapeWires code fun x => initHalfTape (f x) blank K) (halfTapeInitCost K) := by
  have hblk (j : Fin (K + 1)) :
      Synthesis interpretation (inputs n)
        (blockWires code fun x => initHalfTape (f x) blank K j) (6 + 10 * 2 ^ j.val) := by
    have hcnt : Synthesis interpretation (inputs n)
        (Set.range fun r : Fin 6 =>
          fun x => decide ((initHalfTape (f x) blank K j).cnt = r)) 6 := by
      refine (Synthesis.biUnion (I := interpretation) (Finset.univ : Finset (Fin 6))
        (fun r => {fun x => decide ((initHalfTape (f x) blank K j).cnt = r)})
        (fun _ => 1) fun r _ => Synthesis.of_forall_eq_const (decide (⟨2, by omega⟩ = r))
          fun _ => rfl).mono .rfl
        (by intro _ ⟨r, hr⟩; exact Set.mem_biUnion (Finset.mem_univ r) hr.symm) (by simp)
    have hslots : Synthesis interpretation (inputs n)
        (Set.range fun q : Fin 5 × Fin (2 ^ j.val) × Bool => fun x =>
          if q.2.2 then (code.encode ((initHalfTape (f x) blank K j).slots q.1 q.2.1)).2
          else (code.encode ((initHalfTape (f x) blank K j).slots q.1 q.2.1)).1)
        (10 * 2 ^ j.val) := by
      refine (Synthesis.biUnion (I := interpretation) Finset.univ
        (fun q : Fin 5 × Fin (2 ^ j.val) × Bool => {fun x =>
          if q.2.2 then (code.encode ((initHalfTape (f x) blank K j).slots q.1 q.2.1)).2
          else (code.encode ((initHalfTape (f x) blank K j).slots q.1 q.2.1)).1})
        (fun _ => 1) fun q _ => ?_).mono .rfl
        (by intro _ ⟨q, hq⟩; exact Set.mem_biUnion (Finset.mem_univ q) hq.symm)
        (by simp [Fintype.card_prod]; omega)
      rcases q with ⟨r, idx, bit⟩
      by_cases hr : r.val < 2
      · simpa only [initHalfTape, hr, ↓reduceIte] using
          hf (2 * (2 ^ j.val - 1) + r.val * 2 ^ j.val + idx.val) bit
      · exact Synthesis.of_forall_eq_const
          (if bit then (code.encode blank).2 else (code.encode blank).1) fun _ => by
            simp only [initHalfTape, hr, ↓reduceIte]
    exact (hcnt.union hslots).mono .rfl (by simp only [blockWires]; rfl) le_rfl
  refine (Synthesis.biUnion (I := interpretation) (Finset.univ : Finset (Fin (K + 1)))
    (fun j => blockWires code fun x => initHalfTape (f x) blank K j)
    (fun j => 6 + 10 * 2 ^ j.val) fun j _ => hblk j).mono .rfl
    (by
      intro _ hf'
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hf'
      exact Set.mem_biUnion (Finset.mem_univ j) hj)
    ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm (K + 1) 6, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => 2 ^ j),
    Nat.geomSum_eq (by decide : 2 ≤ 2) (K + 1)]
  simp only [Nat.reduceSub, Nat.div_one, halfTapeInitCost, le_rfl]

private def initCost (k : ℕ) (State : Type) [Fintype State] (K : ℕ) : ℕ :=
  (Fintype.card State + 1) + 4 + (k + 1) * (2 + 2 * halfTapeInitCost K)

private theorem synthesis_initSimCfg {k n : ℕ} {State : Type} [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM k Bool State) (K : ℕ) :
    Synthesis interpretation (inputs n) (simWires fun x : BitString n => initSimCfg tm K x)
      (initCost k State K) := by
  have hst : Synthesis interpretation (inputs n)
      (Set.range fun q : Option State =>
        fun x : BitString n => decide ((initSimCfg tm K x).state = q))
      (Fintype.card State + 1) :=
    (synthesis_range_const _ 1 fun q : Option State =>
      Synthesis.of_forall_eq_const (decide (some tm.q₀ = q)) fun _ => rfl).mono .rfl .rfl
      (by simp [Fintype.card_option])
  have hout : Synthesis interpretation (inputs n)
      (Set.range fun o : OutView => fun x : BitString n => decide ((initSimCfg tm K x).out = o))
      4 :=
    (synthesis_range_const _ 1 fun o : OutView =>
      Synthesis.of_forall_eq_const (decide (OutView.empty = o)) fun _ => rfl).mono .rfl .rfl
      (by simp)
  have hin : Synthesis interpretation (inputs n)
      (hierTapeWires inCellCode fun x : BitString n => (initSimCfg tm K x).inTape)
      (2 + 2 * halfTapeInitCost K) := by
    have hh : Synthesis interpretation (inputs n)
        (Set.range fun bit : Bool => fun x : BitString n =>
          if bit then (inCellCode.encode (initSimCfg tm K x).inTape.head).2
          else (inCellCode.encode (initSimCfg tm K x).inTape.head).1) 2 :=
      (synthesis_range_const _ 1 fun bit : Bool => synthesis_inTapeFun_bit 1 bit).mono .rfl .rfl
        (by simp)
    have hL := synthesis_initHalfTape (n := n) (K := K) inCellCode (fun _ _ => .leftEnd) .leftEnd
      fun _ bit => Synthesis.of_forall_eq_const
        (if bit then (inCellCode.encode .leftEnd).2
         else (inCellCode.encode .leftEnd).1) fun _ => rfl
    have hR := synthesis_initHalfTape (n := n) (K := K) inCellCode
      (fun x r => inTapeFun x (2 + r)) .rightEnd fun r bit => synthesis_inTapeFun_bit (2 + r) bit
    exact ((hh.union hL).union hR).mono .rfl (by simp only [hierTapeWires]; rfl) (by omega)
  have hwk : Synthesis interpretation (inputs n)
      (⋃ i : Fin k,
        hierTapeWires optBoolCode fun x : BitString n => (initSimCfg tm K x).workTapes i)
      (k * (2 + 2 * halfTapeInitCost K)) := by
    refine (synthesis_iUnion_const _ (2 + 2 * halfTapeInitCost K) fun i : Fin k => ?_).mono
      .rfl .rfl (by simp)
    have hh : Synthesis interpretation (inputs n)
        (Set.range fun bit : Bool => fun x : BitString n =>
          if bit then (optBoolCode.encode ((initSimCfg tm K x).workTapes i).head).2
          else (optBoolCode.encode ((initSimCfg tm K x).workTapes i).head).1) 2 :=
      (synthesis_range_const _ 1 fun bit : Bool => Synthesis.of_forall_eq_const
        (if bit then (optBoolCode.encode none).2 else (optBoolCode.encode none).1)
        fun _ => rfl).mono .rfl .rfl (by simp)
    have hL := synthesis_initHalfTape (n := n) (K := K) optBoolCode (fun _ _ => none) none
      fun _ bit => Synthesis.of_forall_eq_const
        (if bit then (optBoolCode.encode none).2 else (optBoolCode.encode none).1) fun _ => rfl
    have hR := synthesis_initHalfTape (n := n) (K := K) optBoolCode (fun _ _ => none) none
      fun _ bit => Synthesis.of_forall_eq_const
        (if bit then (optBoolCode.encode none).2 else (optBoolCode.encode none).1) fun _ => rfl
    exact ((hh.union hL).union hR).mono .rfl (by simp only [hierTapeWires]; rfl) (by omega)
  refine (((hst.union hout).union hin).union hwk).mono .rfl (by simp only [simWires]; rfl) ?_
  unfold initCost
  ring_nf
  omega

/-- Constant gate budget for Phase A (`localStep`), independent of `n`, `T`, and `K`. -/
private def localStepCost (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  let S := Fintype.card (Situation k State)
  15 + 9 * k + S * (k + 3) +
  (Fintype.card State + 1) * (S + 3) +
  4 * (4 * S * 2 + 4) +
  2 * (4 * S * 2 + 1) +
  k * (2 * (3 * S * 2 + 4) + 2 * (S + 1)) +
  (k + 1) * 280

/-- Helper: decode a 2-bit-encoded value `v` to a 1-hot predicate `decide (v x = a)` (`3` gates). -/
private theorem synthesis_bitPair_eq {α : Type*} [DecidableEq α] {n : ℕ}
    {s : Set (BooleanFunction n)}
    (code : BitPairCode α) (v : BitString n → α) (a : α)
    (h0 : (fun x => (code.encode (v x)).1) ∈ s) (h1 : (fun x => (code.encode (v x)).2) ∈ s) :
    Synthesis interpretation s {fun x => decide (v x = a)} 3 := by
  have heq : ∀ x, decide (v x = a) = true ↔
      (decide ((code.encode (v x)).1 = (code.encode a).1) &&
        decide ((code.encode (v x)).2 = (code.encode a).2)) = true := fun x => by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h1', h2'⟩ => ?_⟩
    have hp : code.encode (v x) = code.encode a := Prod.ext h1' h2'
    have := congrArg code.decode hp
    simpa only [code.decode_encode] using this
  exact Synthesis.congr_iff ((Synthesis.literal h0 (code.encode a).1).and
    (Synthesis.literal h1 (code.encode a).2)) fun x => (heq x).symm

/-- Phase A helper (Steps 1–2): decode head symbols and one-hot situation indicators. -/
private theorem synthesis_localStep_reads {k n K : ℕ} {State : Type}
    [Fintype State] [DecidableEq State] (sc : BitString n → SimCfg k State K) :
    let inCellIs (c : InCell) : BooleanFunction n := fun x => decide ((sc x).inTape.head = c)
    let inSymIs (sym : Option Bool) : BooleanFunction n :=
      fun x => decide ((sc x).inTape.head.toSymbol = sym)
    let wkSymIs (i : Fin k) (sym : Option Bool) : BooleanFunction n :=
      fun x => decide (((sc x).workTapes i).head = sym)
    let sitIs (y : Situation k State) : BooleanFunction n :=
      fun x => decide ((sc x).state = some y.1 ∧ (sc x).inTape.head.toSymbol = y.2.1 ∧
        ∀ i, ((sc x).workTapes i).head = y.2.2 i)
    Synthesis interpretation (simWires sc)
      (Set.range inCellIs ∪ Set.range inSymIs ∪
        (Set.range fun p : Fin k × Option Bool => wkSymIs p.1 p.2) ∪ Set.range sitIs)
      (12 + 3 + 9 * k + Fintype.card (Situation k State) * (k + 3)) := by
  intro inCellIs inSymIs wkSymIs sitIs
  set s0 := simWires sc
  have hst0 (q : Option State) : (fun x => decide ((sc x).state = q)) ∈ s0 :=
    Or.inl (Or.inl (Or.inl ⟨q, rfl⟩))
  have hinTape0 : hierTapeWires inCellCode (fun x => (sc x).inTape) ⊆ s0 :=
    Set.subset_union_right.trans Set.subset_union_left
  have hwkTape0 (i : Fin k) : hierTapeWires optBoolCode (fun x => (sc x).workTapes i) ⊆ s0 :=
    fun _ hf => Or.inr (Set.mem_iUnion.2 ⟨i, hf⟩)
  have hInCell : Synthesis interpretation s0 (Set.range inCellIs) 12 :=
    (synthesis_range_const inCellIs 3 fun c =>
      synthesis_bitPair_eq inCellCode (fun x => (sc x).inTape.head) c
        (hinTape0 (Or.inl (Or.inl ⟨false, rfl⟩)))
        (hinTape0 (Or.inl (Or.inl ⟨true, rfl⟩)))).mono .rfl .rfl (by rfl)
  have hInSym : Synthesis interpretation (s0 ∪ Set.range inCellIs) (Set.range inSymIs) 3 := by
    refine (synthesis_range_const inSymIs 1 fun sym => ?_).mono .rfl .rfl
      (by simp [Fintype.card_option])
    rcases sym with _ | b
    · refine Synthesis.congr_iff ((Synthesis.of_mem (Or.inr ⟨.leftEnd, rfl⟩)).or
        (Synthesis.of_mem (Or.inr ⟨.rightEnd, rfl⟩))) fun x => ?_
      cases hc : (sc x).inTape.head <;> simp [inCellIs, inSymIs, InCell.toSymbol, hc]
    · refine (Synthesis.congr_iff (Synthesis.of_mem (Or.inr ⟨.bit b, rfl⟩)) fun x => ?_).mono
        .rfl .rfl (Nat.zero_le 1)
      cases hc : (sc x).inTape.head with
      | bit b' => cases b <;> cases b' <;> simp [inCellIs, inSymIs, InCell.toSymbol, hc]
      | _ => simp [inCellIs, inSymIs, InCell.toSymbol, hc]
  have hWkSym : Synthesis interpretation (s0 ∪ Set.range inCellIs ∪ Set.range inSymIs)
      (Set.range fun p : Fin k × Option Bool => wkSymIs p.1 p.2) (9 * k) :=
    (synthesis_range_const (fun p : Fin k × Option Bool => wkSymIs p.1 p.2) 3 fun p =>
      synthesis_bitPair_eq optBoolCode (fun x => ((sc x).workTapes p.1).head) p.2
        (Or.inl (Or.inl (hwkTape0 p.1 (Or.inl (Or.inl ⟨false, rfl⟩)))))
        (Or.inl (Or.inl (hwkTape0 p.1 (Or.inl (Or.inl ⟨true, rfl⟩)))))).mono .rfl .rfl
      (by simp [Fintype.card_prod, Fintype.card_option]; omega)
  have hReads := (hInCell.comp hInSym).comp
    (hWkSym.mono (by simp only [Set.union_assoc]; exact .rfl) .rfl le_rfl)
  set sR := s0 ∪ Set.range inCellIs ∪ Set.range inSymIs ∪
    Set.range fun p : Fin k × Option Bool => wkSymIs p.1 p.2
  have hSits : Synthesis interpretation sR (Set.range sitIs)
      (Fintype.card (Situation k State) * (k + 3)) := by
    refine synthesis_range_const sitIs (k + 3) fun y => ?_
    obtain ⟨g, hg, hsyn⟩ := Synthesis.exists_forall_mem (s := sR) (Finset.univ : Finset (Fin k))
      (fun i => wkSymIs i (y.2.2 i)) (c := 0) (m := k) (by simp)
      fun i _ => Synthesis.of_mem (Or.inr ⟨(i, y.2.2 i), rfl⟩)
    have h1 := ((Synthesis.of_mem (s := sR) (Or.inl (Or.inl (Or.inl (hst0 (some y.1)))))).and
      (Synthesis.of_mem (Or.inl (Or.inr ⟨y.2.1, rfl⟩)))).and hsyn
    refine (Synthesis.congr_iff h1 fun x => ?_).mono .rfl .rfl (by omega)
    simp only [Bool.and_eq_true, hg, decide_eq_true_eq, Finset.mem_univ, true_implies,
      sitIs, inSymIs, wkSymIs, and_assoc]
  exact (hReads.comp (hSits.mono (by simp only [sR, Set.union_assoc]; exact .rfl) .rfl le_rfl)).mono
    .rfl (by simp only [Set.union_assoc]; exact .rfl) (by omega)

/-- Phase A helper (Step 6): synthesize work-tape writes and head-move indicators for all `k`
work tapes from the situation and head-symbol wires. -/
private theorem synthesis_localStep_wkCtrl {k n K : ℕ} {State : Type}
    [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM k Bool State) (sc : BitString n → SimCfg k State K)
    {sS : Set (BooleanFunction n)}
    (hstS : (fun x => decide ((sc x).state = none)) ∈ sS)
    (hwkHeadS : ∀ (i : Fin k) (bit : Bool),
      (fun x => if bit then (optBoolCode.encode ((sc x).workTapes i).head).2
                else (optBoolCode.encode ((sc x).workTapes i).head).1) ∈ sS)
    (hwkSymS : ∀ (i : Fin k) (sym : Option Bool),
      (fun x => decide (((sc x).workTapes i).head = sym)) ∈ sS)
    (hSitS : ∀ y : Situation k State,
      (fun x => decide ((sc x).state = some y.1 ∧ (sc x).inTape.head.toSymbol = y.2.1 ∧
        ∀ i, ((sc x).workTapes i).head = y.2.2 i)) ∈ sS) :
    let wkWrite (i : Fin k) (x : BitString n) : Option Bool :=
      match (sc x).state with
      | none => ((sc x).workTapes i).head
      | some q =>
        ((tm.tr q (sc x).inTape.head.toSymbol
          (fun j => ((sc x).workTapes j).head)).workTapes i).1.getD (((sc x).workTapes i).head)
    let wkMove (i : Fin k) (x : BitString n) : SignType :=
      match (sc x).state with
      | none => .zero
      | some q =>
        ((tm.tr q (sc x).inTape.head.toSymbol (fun j => ((sc x).workTapes j).head)).workTapes i).2
    let wkCtrlWires (i : Fin k) : Set (BooleanFunction n) :=
      (Set.range fun bit : Bool => fun x =>
        if bit then (optBoolCode.encode (wkWrite i x)).2
        else (optBoolCode.encode (wkWrite i x)).1) ∪
      {fun x => decide (wkMove i x = .neg), fun x => decide (wkMove i x = .pos)}
    Synthesis interpretation sS (⋃ i : Fin k, wkCtrlWires i)
      (k * (2 * (3 * Fintype.card (Situation k State) * 2 + 4) +
        2 * (Fintype.card (Situation k State) + 1))) := by
  intro wkWrite wkMove wkCtrlWires
  set S := Fintype.card (Situation k State)
  let wkSymIs (i : Fin k) (sym : Option Bool) : BooleanFunction n :=
    fun x => decide (((sc x).workTapes i).head = sym)
  let sitIs (y : Situation k State) : BooleanFunction n :=
    fun x => decide ((sc x).state = some y.1 ∧ (sc x).inTape.head.toSymbol = y.2.1 ∧
      ∀ i, ((sc x).workTapes i).head = y.2.2 i)
  have hSit_iff (x : BitString n) {q : State} (hq : (sc x).state = some q) (y : Situation k State) :
      sitIs y x = true ↔
        y = (q, (sc x).inTape.head.toSymbol, fun i => ((sc x).workTapes i).head) := by
    obtain ⟨q', s', r'⟩ := y
    simp only [sitIs, hq, decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq, funext_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, fun i => (h3 i).symm⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, fun i => (h3 i).symm⟩⟩
  refine (synthesis_iUnion_const wkCtrlWires (2 * (3 * S * 2 + 4) + 2 * (S + 1)) fun i => ?_).mono
    .rfl .rfl (by simp)
  have hW : Synthesis interpretation sS
      (Set.range fun bit : Bool => fun x =>
        if bit then (optBoolCode.encode (wkWrite i x)).2
        else (optBoolCode.encode (wkWrite i x)).1)
      (2 * (3 * S * 2 + 4)) := by
    refine (synthesis_range_const _ (3 * S * 2 + 4) fun bit : Bool => ?_).mono .rfl .rfl (by simp)
    let bitOf (sym : Option Bool) : Bool :=
      if bit then (optBoolCode.encode sym).2 else (optBoolCode.encode sym).1
    let idx := (Finset.univ : Finset (Option Bool × Situation k State)).filter
      fun sy => bitOf (((tm.actionOf sy.2).workTapes i).1.getD sy.1) = true
    obtain ⟨g, hg, hsyn⟩ := Synthesis.exists_exists_mem (s := sS) idx
      (fun sy x => wkSymIs i sy.1 x && sitIs sy.2 x) (c := 1) (m := 3 * S)
      ((Finset.card_filter_le _ _).trans (by simp [S, Fintype.card_option]))
      fun sy _ => (Synthesis.of_mem (hwkSymS i sy.1)).and (Synthesis.of_mem (hSitS sy.2))
    have hhalt := (Synthesis.of_mem hstS).and (Synthesis.of_mem (hwkHeadS i bit))
    refine (Synthesis.congr_iff (hhalt.or hsyn) fun x => ?_).mono .rfl .rfl (by omega)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hg, idx, Finset.mem_filter,
      Finset.mem_univ, true_and, wkSymIs]
    rcases hq : (sc x).state with _ | q
    · simp [wkWrite, hq, sitIs, bitOf]
    · simp only [wkWrite, hq, reduceCtorEq, false_and, false_or, hSit_iff x hq, bitOf]
      exact ⟨fun ⟨⟨sym, y⟩, hbit, hsym, hy⟩ => by rw [← hsym, hy] at hbit; exact hbit,
        fun h => ⟨(((sc x).workTapes i).head,
          (q, (sc x).inTape.head.toSymbol, fun j => ((sc x).workTapes j).head)), h, rfl, rfl⟩⟩
  have hM : Synthesis interpretation sS
      ({fun x => decide (wkMove i x = .neg), fun x => decide (wkMove i x = .pos)})
      (2 * (S + 1)) := by
    have hdir (d : SignType) (hd0 : d ≠ .zero) :
        Synthesis interpretation sS {fun x => decide (wkMove i x = d)} (S + 1) := by
      let idx := (Finset.univ : Finset (Situation k State)).filter
        fun y => ((tm.actionOf y).workTapes i).2 = d
      obtain ⟨g, hg, hsyn⟩ := Synthesis.exists_exists_mem (s := sS) idx sitIs (c := 0) (m := S)
        (Finset.card_filter_le _ _) fun y _ => Synthesis.of_mem (hSitS y)
      refine (Synthesis.congr_iff hsyn fun x => ?_).mono .rfl .rfl (by omega)
      simp only [hg, idx, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      rcases hq : (sc x).state with _ | q
      · simp only [wkMove, hq, sitIs, reduceCtorEq, false_and, decide_false, Bool.false_eq_true,
          and_false, exists_false]
        exact ⟨False.elim, fun h => hd0 h.symm⟩
      · simp [wkMove, hq, hSit_iff x hq, actionOf]
    exact ((hdir .neg (by decide)).union (hdir .pos (by decide))).mono .rfl
      (by rw [Set.insert_eq]) (by omega)
  exact hW.union hM

/-- **Phase A (`localStep`) costs a constant number of gates independent of `n`, `T`, and `K`.** -/
private theorem synthesis_localStep {k n K : ℕ} {State : Type} [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM k Bool State) (sc : BitString n → SimCfg k State K) :
    Synthesis interpretation (simWires sc) (simWires fun x => localStep tm (sc x))
      (localStepCost k State) := by
  set S := Fintype.card (Situation k State)
  set s0 := simWires sc
  have hst0 (q : Option State) : (fun x => decide ((sc x).state = q)) ∈ s0 :=
    Or.inl (Or.inl (Or.inl ⟨q, rfl⟩))
  have hout0 (o : OutView) : (fun x => decide ((sc x).out = o)) ∈ s0 :=
    Or.inl (Or.inl (Or.inr ⟨o, rfl⟩))
  have hinTape0 : hierTapeWires inCellCode (fun x => (sc x).inTape) ⊆ s0 :=
    Set.subset_union_right.trans Set.subset_union_left
  have hwkTape0 (i : Fin k) : hierTapeWires optBoolCode (fun x => (sc x).workTapes i) ⊆ s0 :=
    fun _ hf => Or.inr (Set.mem_iUnion.2 ⟨i, hf⟩)
  let inCellIs (c : InCell) : BooleanFunction n := fun x => decide ((sc x).inTape.head = c)
  let inSymIs (sym : Option Bool) : BooleanFunction n :=
    fun x => decide ((sc x).inTape.head.toSymbol = sym)
  let wkSymIs (i : Fin k) (sym : Option Bool) : BooleanFunction n :=
    fun x => decide (((sc x).workTapes i).head = sym)
  let sitIs (y : Situation k State) : BooleanFunction n :=
    fun x => decide ((sc x).state = some y.1 ∧ (sc x).inTape.head.toSymbol = y.2.1 ∧
      ∀ i, ((sc x).workTapes i).head = y.2.2 i)
  have hReadsSits := synthesis_localStep_reads sc
  set sS := s0 ∪ (Set.range inCellIs ∪ Set.range inSymIs ∪
    (Set.range fun p : Fin k × Option Bool => wkSymIs p.1 p.2) ∪ Set.range sitIs)
  have hstS (q : Option State) : (fun x => decide ((sc x).state = q)) ∈ sS := Or.inl (hst0 q)
  have houtS (o : OutView) : (fun x => decide ((sc x).out = o)) ∈ sS := Or.inl (hout0 o)
  have hinCellS (c : InCell) : inCellIs c ∈ sS := Or.inr (Or.inl (Or.inl (Or.inl ⟨c, rfl⟩)))
  have hwkSymS (i : Fin k) (sym : Option Bool) : wkSymIs i sym ∈ sS :=
    Or.inr (Or.inl (Or.inr ⟨(i, sym), rfl⟩))
  have hSitS (y : Situation k State) : sitIs y ∈ sS := Or.inr (Or.inr ⟨y, rfl⟩)
  have hSit_iff (x : BitString n) {q : State} (hq : (sc x).state = some q) (y : Situation k State) :
      sitIs y x = true ↔
        y = (q, (sc x).inTape.head.toSymbol, fun i => ((sc x).workTapes i).head) := by
    obtain ⟨q', s', r'⟩ := y
    simp only [sitIs, hq, decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq, funext_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, fun i => (h3 i).symm⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, fun i => (h3 i).symm⟩⟩
  have hState' : Synthesis interpretation sS
      (Set.range fun q' : Option State => fun x => decide ((localStep tm (sc x)).state = q'))
      ((Fintype.card State + 1) * (S + 3)) := by
    refine (synthesis_range_const _ (S + 3) fun q' : Option State => ?_).mono .rfl .rfl
      (by simp [Fintype.card_option])
    let idx := (Finset.univ : Finset (Situation k State)).filter fun y => (tm.actionOf y).state = q'
    obtain ⟨g, hg, hsyn⟩ := Synthesis.exists_exists_mem (s := sS) idx sitIs (c := 0) (m := S)
      (Finset.card_filter_le _ _) fun y _ => Synthesis.of_mem (hSitS y)
    by_cases hqn : q' = none
    · subst hqn
      refine (Synthesis.congr_iff ((Synthesis.of_mem (hstS none)).or hsyn) fun x => ?_).mono
        .rfl .rfl (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq, hg, idx, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rcases hq : (sc x).state with _ | q
      · simp [localStep, hq]
      · simp [localStep, hq, hSit_iff x hq, actionOf]
    · refine (Synthesis.congr_iff hsyn fun x => ?_).mono .rfl .rfl (by omega)
      simp only [decide_eq_true_eq, hg, idx, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hq : (sc x).state with _ | q
      · simp [localStep, hq, sitIs, Ne.symm hqn]
      · simp [localStep, hq, hSit_iff x hq, actionOf]
  have hOut' : Synthesis interpretation sS
      (Set.range fun o' : OutView => fun x => decide ((localStep tm (sc x)).out = o'))
      (4 * (4 * S * 2 + 4)) := by
    refine (synthesis_range_const _ (4 * S * 2 + 4) fun o' : OutView => ?_).mono .rfl .rfl (by simp)
    let idx := (Finset.univ : Finset (OutView × Situation k State)).filter
      fun oy => oy.1.push (tm.actionOf oy.2).output = o'
    obtain ⟨g, hg, hsyn⟩ := Synthesis.exists_exists_mem (s := sS) idx
      (fun oy x => decide ((sc x).out = oy.1) && sitIs oy.2 x) (c := 1) (m := 4 * S)
      ((Finset.card_filter_le _ _).trans (by simp [S]))
      fun oy _ => (Synthesis.of_mem (houtS oy.1)).and (Synthesis.of_mem (hSitS oy.2))
    have hhalt := (Synthesis.of_mem (hstS none)).and (Synthesis.of_mem (houtS o'))
    refine (Synthesis.congr_iff (hhalt.or hsyn) fun x => ?_).mono .rfl .rfl (by omega)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hg, idx, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rcases hq : (sc x).state with _ | q
    · simp [localStep, hq, sitIs]
    · simp only [localStep, hq, reduceCtorEq, false_and, false_or, hSit_iff x hq]
      exact ⟨fun ⟨⟨o, y⟩, hpush, ho, hy⟩ => by rw [← ho, hy] at hpush; exact hpush,
        fun h => ⟨((sc x).out,
          (q, (sc x).inTape.head.toSymbol, fun i => ((sc x).workTapes i).head)),
          h, rfl, rfl⟩⟩
  let inMove (x : BitString n) : SignType :=
    match (sc x).state with
    | none => .zero
    | some q =>
      clampInputMove (sc x).inTape.head
        (tm.tr q (sc x).inTape.head.toSymbol (fun i => ((sc x).workTapes i).head)).inputTape
  have hInMove : Synthesis interpretation sS
      ({fun x => decide (inMove x = .neg), fun x => decide (inMove x = .pos)})
      (2 * (4 * S * 2 + 1)) := by
    have hdir (d : SignType) (hd0 : d ≠ .zero) :
        Synthesis interpretation sS {fun x => decide (inMove x = d)} (4 * S * 2 + 1) := by
      let idx := (Finset.univ : Finset (InCell × Situation k State)).filter
        fun cy => clampInputMove cy.1 (tm.actionOf cy.2).inputTape = d
      obtain ⟨g, hg, hsyn⟩ := Synthesis.exists_exists_mem (s := sS) idx
        (fun cy x => inCellIs cy.1 x && sitIs cy.2 x) (c := 1) (m := 4 * S)
        ((Finset.card_filter_le _ _).trans (by simp [S, show Fintype.card InCell = 4 from rfl]))
        fun cy _ => (Synthesis.of_mem (hinCellS cy.1)).and (Synthesis.of_mem (hSitS cy.2))
      refine Synthesis.congr_iff hsyn fun x => ?_
      simp only [hg, idx, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq, inCellIs]
      rcases hq : (sc x).state with _ | q
      · simp only [inMove, hq, sitIs, reduceCtorEq, false_and, decide_false, Bool.false_eq_true,
          and_false, exists_false]
        exact ⟨False.elim, fun h => hd0 h.symm⟩
      · simp only [inMove, hq, hSit_iff x hq]
        exact ⟨fun ⟨⟨c, y⟩, hcl, hc, hy⟩ => by rw [← hc, hy] at hcl; exact hcl,
          fun h => ⟨((sc x).inTape.head,
            (q, (sc x).inTape.head.toSymbol, fun i => ((sc x).workTapes i).head)), h, rfl, rfl⟩⟩
    exact ((hdir .neg (by decide)).union (hdir .pos (by decide))).mono .rfl
      (by rw [Set.insert_eq]) (by omega)
  have hWkCtrl := synthesis_localStep_wkCtrl tm sc (hstS none)
    (fun i bit => Or.inl (hwkTape0 i (Or.inl (Or.inl ⟨bit, rfl⟩)))) hwkSymS hSitS
  let wkWrite (i : Fin k) (x : BitString n) : Option Bool :=
    match (sc x).state with
    | none => ((sc x).workTapes i).head
    | some q =>
      ((tm.tr q (sc x).inTape.head.toSymbol
        (fun j => ((sc x).workTapes j).head)).workTapes i).1.getD (((sc x).workTapes i).head)
  let wkMove (i : Fin k) (x : BitString n) : SignType :=
    match (sc x).state with
    | none => .zero
    | some q =>
      ((tm.tr q (sc x).inTape.head.toSymbol (fun j => ((sc x).workTapes j).head)).workTapes i).2
  let wkCtrlWires (i : Fin k) : Set (BooleanFunction n) :=
    (Set.range fun bit : Bool => fun x =>
      if bit then (optBoolCode.encode (wkWrite i x)).2 else (optBoolCode.encode (wkWrite i x)).1) ∪
    {fun x => decide (wkMove i x = .neg), fun x => decide (wkMove i x = .pos)}
  have hCtrl := hReadsSits.trans ((hState'.union hOut').union (hInMove.union hWkCtrl))
  set sC := s0 ∪
    ((Set.range fun q' : Option State => fun x => decide ((localStep tm (sc x)).state = q')) ∪
    (Set.range fun o' : OutView => fun x => decide ((localStep tm (sc x)).out = o')) ∪
    ({fun x => decide (inMove x = .neg), fun x => decide (inMove x = .pos)} ∪
      ⋃ i : Fin k, wkCtrlWires i))
  have hShiftIn : Synthesis interpretation sC
      (hierTapeWires inCellCode fun x => (localStep tm (sc x)).inTape) 280 := by
    have heq : (fun x => (localStep tm (sc x)).inTape) =
        fun x => (sc x).inTape.shift (sc x).inTape.head (inMove x) := funext fun x => by
      rcases hq : (sc x).state with _ | q
      · simp only [localStep, inMove, hq]
        cases (sc x).inTape
        rfl
      · simp [localStep, inMove, hq]
    rw [heq]
    exact synthesis_hierTape_shift inCellCode (fun x => (sc x).inTape)
      (fun x => (sc x).inTape.head) inMove
      (hinTape0.trans Set.subset_union_left)
      (Or.inl (hinTape0 (Or.inl (Or.inl ⟨false, rfl⟩))))
      (Or.inl (hinTape0 (Or.inl (Or.inl ⟨true, rfl⟩))))
      (Or.inr (Or.inr (Or.inl (Or.inl rfl))))
      (Or.inr (Or.inr (Or.inl (Or.inr rfl))))
  have hShiftWk : Synthesis interpretation sC
      (⋃ i : Fin k, hierTapeWires optBoolCode fun x => (localStep tm (sc x)).workTapes i)
      (k * 280) := by
    refine (synthesis_iUnion_const _ 280 fun i : Fin k => ?_).mono .rfl .rfl (by simp)
    have heq : (fun x => (localStep tm (sc x)).workTapes i) =
        fun x => ((sc x).workTapes i).shift (wkWrite i x) (wkMove i x) := funext fun x => by
      rcases hq : (sc x).state with _ | q
      · simp only [localStep, wkWrite, wkMove, hq]
        cases (sc x).workTapes i
        rfl
      · simp [localStep, wkWrite, wkMove, hq]
    rw [heq]
    exact synthesis_hierTape_shift optBoolCode (fun x => (sc x).workTapes i)
      (wkWrite i) (wkMove i)
      ((hwkTape0 i).trans Set.subset_union_left)
      (Or.inr (Or.inr (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inl ⟨false, rfl⟩⟩))))
      (Or.inr (Or.inr (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inl ⟨true, rfl⟩⟩))))
      (Or.inr (Or.inr (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inr (Or.inl rfl)⟩))))
      (Or.inr (Or.inr (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inr (Or.inr rfl)⟩))))
  have hAll := (hCtrl.comp (hShiftIn.union hShiftWk)).trans
    (Synthesis.of_subset (t := simWires fun x => localStep tm (sc x)) ?_)
  · refine hAll.mono .rfl .rfl ?_
    unfold localStepCost
    dsimp only [S]
    ring_nf
    omega
  rintro f (((hfSt | hfOut) | hfIn) | hfWk)
  · exact Or.inr (Or.inl (Or.inl (Or.inl hfSt)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr hfOut)))
  · exact Or.inr (Or.inr (Or.inl hfIn))
  · exact Or.inr (Or.inr (Or.inr hfWk))

/-- **Phase B (`rebalanceSimCfg`)** costs `2 * (k + 1) * rebalanceCost K stepNum` gates. -/
private theorem synthesis_rebalanceSimCfg {k n K : ℕ} {State : Type} [DecidableEq State]
    (stepNum : ℕ) (sc : BitString n → SimCfg k State K) :
    Synthesis interpretation (simWires sc) (simWires fun x => rebalanceSimCfg stepNum (sc x))
      (2 * (k + 1) * rebalanceCost K stepNum) := by
  have hInL := synthesis_rebalanceHalfTape (s := simWires sc) inCellCode stepNum
    (fun x => (sc x).inTape.left)
    (Set.subset_union_right.trans (Set.subset_union_left.trans
      (Set.subset_union_right.trans Set.subset_union_left)))
  have hInR := synthesis_rebalanceHalfTape (s := simWires sc) inCellCode stepNum
    (fun x => (sc x).inTape.right)
    (Set.subset_union_right.trans (Set.subset_union_right.trans Set.subset_union_left))
  have hWk : Synthesis interpretation (simWires sc)
      (⋃ i : Fin k,
        halfTapeWires optBoolCode (fun x => rebalanceHalfTape stepNum ((sc x).workTapes i).left) ∪
        halfTapeWires optBoolCode (fun x => rebalanceHalfTape stepNum ((sc x).workTapes i).right))
      (k * (2 * rebalanceCost K stepNum)) := by
    refine (Synthesis.biUnion (I := interpretation) (Finset.univ : Finset (Fin k))
      (fun i =>
        halfTapeWires optBoolCode (fun x => rebalanceHalfTape stepNum ((sc x).workTapes i).left) ∪
        halfTapeWires optBoolCode (fun x => rebalanceHalfTape stepNum ((sc x).workTapes i).right))
      (fun _ => 2 * rebalanceCost K stepNum) fun i _ => ?_).mono .rfl
      (by
        intro _ hf
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hf
        exact Set.mem_biUnion (Finset.mem_univ i) hi)
      (by simp)
    have hL := synthesis_rebalanceHalfTape (s := simWires sc) optBoolCode stepNum
      (fun x => ((sc x).workTapes i).left)
      (fun _ hf => Or.inr (Set.mem_iUnion.2 ⟨i, Or.inl (Or.inr hf)⟩))
    have hR := synthesis_rebalanceHalfTape (s := simWires sc) optBoolCode stepNum
      (fun x => ((sc x).workTapes i).right)
      (fun _ hf => Or.inr (Set.mem_iUnion.2 ⟨i, Or.inr hf⟩))
    exact (hL.union hR).mono .rfl .rfl (by omega)
  have hAll := ((hInL.union hInR).union hWk).trans
    (Synthesis.of_subset (t := simWires fun x => rebalanceSimCfg stepNum (sc x)) ?_)
  · exact hAll.mono .rfl .rfl (by ring_nf; omega)
  rintro f (((hfSt | hfOut) | ((hfInH | hfInL) | hfInR)) | hfWk)
  · exact Or.inl (Or.inl (Or.inl (Or.inl hfSt)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hfOut)))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl hfInH))))
  · exact Or.inr (Or.inl (Or.inl hfInL))
  · exact Or.inr (Or.inl (Or.inr hfInR))
  · obtain ⟨i, ((hH | hL) | hR)⟩ := Set.mem_iUnion.1 hfWk
    · exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inl (Or.inl hH)⟩))
    · exact Or.inr (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inl hL⟩))
    · exact Or.inr (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inr hR⟩))

/-- Full `t`-step circuit synthesis of `simRun tm K · t`. -/
private theorem synthesis_simRun {k n K : ℕ} {State : Type} [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM k Bool State) :
    ∀ t : ℕ, Synthesis interpretation (inputs n) (simWires fun x : BitString n => simRun tm K x t)
      (initCost k State K + t * localStepCost k State +
        ∑ s ∈ Finset.range t, 2 * (k + 1) * rebalanceCost K (s + 1))
  | 0 => by simpa [simRun] using synthesis_initSimCfg tm K
  | t + 1 => by
    have ih := synthesis_simRun (n := n) (K := K) tm t
    have hstep := (synthesis_localStep tm (fun x : BitString n => simRun tm K x t)).trans
      ((synthesis_rebalanceSimCfg (t + 1)
          (fun x : BitString n => localStep tm (simRun tm K x t))).mono
        Set.subset_union_right .rfl le_rfl)
    refine (ih.trans (hstep.mono Set.subset_union_right .rfl le_rfl)).mono .rfl .rfl ?_
    rw [Finset.sum_range_succ, Nat.add_mul, one_mul]
    omega

/-! ### Part 6: Amortized `O(K · T)` sum and main headlines -/

private theorem sum_rebalanceCost_le (K T : ℕ) :
    ∑ s ∈ Finset.range T, rebalanceCost K (s + 1) ≤ 270 * K * T := by
  unfold rebalanceCost
  rw [Finset.sum_comm]
  calc ∑ j ∈ Finset.range K, ∑ s ∈ Finset.range T,
        (if 2 ^ (j + 1) ∣ s + 1 then 270 * 2 ^ j else 0)
      = ∑ j ∈ Finset.range K,
          ((Finset.range T).filter fun s => 2 ^ (j + 1) ∣ s + 1).card * (270 * 2 ^ j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    _ = ∑ j ∈ Finset.range K, (T / 2 ^ (j + 1)) * (270 * 2 ^ j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.card_multiples]
    _ ≤ ∑ _j ∈ Finset.range K, 270 * T := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hdiv : (T / 2 ^ (j + 1)) * 2 ^ j ≤ T := by
          have h1 : (T / 2 ^ (j + 1)) * 2 ^ (j + 1) ≤ T := Nat.div_mul_le_self T _
          have h2 : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)
          exact (Nat.mul_le_mul_left _ h2).trans h1
        calc (T / 2 ^ (j + 1)) * (270 * 2 ^ j) = 270 * ((T / 2 ^ (j + 1)) * 2 ^ j) := by ring
          _ ≤ 270 * T := Nat.mul_le_mul_left 270 hdiv
    _ = 270 * K * T := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring

private theorem clog_add_four_le_three_mul_log (m : ℕ) :
    Nat.clog 2 (m + 4) ≤ 3 * (Nat.log 2 (m + 2) + 1) := by
  have h1 : m + 4 ≤ 4 * (m + 2) := by omega
  have h2 : m + 2 < 2 ^ (Nat.log 2 (m + 2) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (m + 2)
  have h3 : m + 4 ≤ 2 ^ (Nat.log 2 (m + 2) + 3) := by
    calc m + 4 ≤ 4 * (m + 2) := h1
      _ ≤ 4 * 2 ^ (Nat.log 2 (m + 2) + 1) := Nat.mul_le_mul_left 4 h2.le
      _ = 2 ^ (Nat.log 2 (m + 2) + 3) := by ring
  have hclog : Nat.clog 2 (m + 4) ≤ Nat.log 2 (m + 2) + 3 := Nat.clog_le_of_le_pow h3
  omega

private theorem two_pow_clog_add_four_le (m : ℕ) :
    2 ^ Nat.clog 2 (m + 4) ≤ 4 * (m + 2) := by
  have hpos : 0 < Nat.clog 2 (m + 4) := Nat.clog_pos (by norm_num) (by omega)
  have hpred := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < m + 4)
  obtain ⟨r, hr⟩ : ∃ r, Nat.clog 2 (m + 4) = r + 1 := ⟨Nat.clog 2 (m + 4) - 1, by omega⟩
  rw [hr, Nat.pred_succ] at hpred
  rw [hr, pow_succ']
  omega

/-- **Pippenger–Fischer (1979) `O((n + t) log(n + t))` circuit simulation (De Morgan basis)**
[PippengerFischer1979, Sections 3–4], [Wegener1987, Theorem 9.2.3]: for any deterministic `k`-tape
Turing machine with finitely many states, there is a single constant `C` such that for every step
bound `t : ℕ → ℕ` and input length `n`, the slice `(MachineSimulation.acceptedWithin tm t).slice n`
is simulated by a De Morgan circuit of size at most
`C * (n + t n + 2) * (⌊log₂(n + t n + 2)⌋ + 1)`. -/
theorem complexity_slice_acceptedWithin_le_nlogn
    {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (tm : MultiTapeTM k Bool State) :
    ∃ C : ℕ, ∀ (t : ℕ → ℕ) (n : ℕ),
      complexity interpretation (single ((MachineSimulation.acceptedWithin tm t).slice n)) ≤
        C * (n + t n + 2) * (Nat.log 2 (n + t n + 2) + 1) := by
  have := Fintype.ofFinite State
  let C : ℕ := (Fintype.card State + 1) + 4 + (k + 1) * 210 + localStepCost k State +
    1620 * (k + 1)
  refine ⟨C, fun t n => ?_⟩
  set T := t n
  set m := n + T
  set K := Nat.clog 2 (m + 4)
  have h2K_ge : m + 4 ≤ 2 ^ K := Nat.le_pow_clog (by norm_num) (m + 4)
  have hT_lt : T < 2 ^ K := by omega
  have hK_n : n ≤ 2 * (2 ^ (K + 1) - 1) := by
    have : 2 ^ K ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)
    omega
  have hsyn := synthesis_simRun (n := n) (K := K) tm T
  have hout_eq : (MachineSimulation.acceptedWithin tm t).slice n =
      fun x : BitString n => decide ((simRun tm K x T).out = .one true) := by
    funext x
    rw [MachineSimulation.acceptedWithin, Language.slice_ofSlices, Bool.eq_iff_iff,
      decide_eq_true_eq]
    have hcorr := (simRun_correct tm hK_n x T hT_lt).2.1
    rw [MachineSimulation.featureFn, decide_eq_true_eq, Feature.holds_out, hcorr]
  have hout_mem : (fun x : BitString n => decide ((simRun tm K x T).out = .one true)) ∈
      simWires (fun x : BitString n => simRun tm K x T) :=
    Or.inl (Or.inl (Or.inr ⟨.one true, rfl⟩))
  have hcomp :
      complexity interpretation (single ((MachineSimulation.acceptedWithin tm t).slice n)) ≤
      initCost k State K + T * localStepCost k State +
        ∑ s ∈ Finset.range T, 2 * (k + 1) * rebalanceCost K (s + 1) := by
    rw [hout_eq]
    exact (hsyn.mono .rfl (Set.singleton_subset_iff.2 hout_mem) le_rfl).complexity_le
  -- Bound each of the three terms by `C * (m + 2) * (log₂(m + 2) + 1)`.
  set L := Nat.log 2 (m + 2) + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hK_le : K ≤ 3 * L := clog_add_four_le_three_mul_log m
  have h2K_le : 2 ^ K ≤ 4 * (m + 2) := two_pow_clog_add_four_le m
  have hhalf_le : 2 + 2 * halfTapeInitCost K ≤ 210 * (m + 2) := by
    unfold halfTapeInitCost
    have hK_m : K + 1 ≤ 2 ^ K := Nat.lt_two_pow_self
    have h2K1 : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ, mul_comm]
    omega
  have hinit_le : initCost k State K ≤
      ((Fintype.card State + 1) + 4 + (k + 1) * 210) * (m + 2) := by
    unfold initCost
    have hm1 : 1 ≤ m + 2 := by omega
    have h1 : Fintype.card State + 1 + 4 ≤ (Fintype.card State + 1 + 4) * (m + 2) :=
      Nat.le_mul_of_pos_right _ hm1
    have h2 : (k + 1) * (2 + 2 * halfTapeInitCost K) ≤ (k + 1) * (210 * (m + 2)) :=
      Nat.mul_le_mul_left _ hhalf_le
    calc Fintype.card State + 1 + 4 + (k + 1) * (2 + 2 * halfTapeInitCost K)
        ≤ (Fintype.card State + 1 + 4) * (m + 2) + (k + 1) * (210 * (m + 2)) :=
          Nat.add_le_add h1 h2
      _ = ((Fintype.card State + 1) + 4 + (k + 1) * 210) * (m + 2) := by ring
  have hloc_le : T * localStepCost k State ≤ localStepCost k State * (m + 2) := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hreb_le : ∑ s ∈ Finset.range T, 2 * (k + 1) * rebalanceCost K (s + 1) ≤
      1620 * (k + 1) * (m + 2) * L := by
    rw [← Finset.mul_sum]
    calc 2 * (k + 1) * ∑ s ∈ Finset.range T, rebalanceCost K (s + 1)
        ≤ 2 * (k + 1) * (270 * K * T) := Nat.mul_le_mul_left _ (sum_rebalanceCost_le K T)
      _ ≤ 2 * (k + 1) * (270 * (3 * L) * (m + 2)) := by
          gcongr
          omega
      _ = 1620 * (k + 1) * (m + 2) * L := by ring
  refine hcomp.trans ?_
  have hsum12 : initCost k State K + T * localStepCost k State ≤
      ((Fintype.card State + 1) + 4 + (k + 1) * 210 + localStepCost k State) * (m + 2) * L := by
    calc initCost k State K + T * localStepCost k State
        ≤ ((Fintype.card State + 1) + 4 + (k + 1) * 210) * (m + 2) +
            localStepCost k State * (m + 2) := Nat.add_le_add hinit_le hloc_le
      _ = ((Fintype.card State + 1) + 4 + (k + 1) * 210 + localStepCost k State) * (m + 2) := by
          ring
      _ ≤ ((Fintype.card State + 1) + 4 + (k + 1) * 210 + localStepCost k State) * (m + 2) * L :=
          Nat.le_mul_of_pos_right _ hL1
  calc initCost k State K + T * localStepCost k State +
        ∑ s ∈ Finset.range T, 2 * (k + 1) * rebalanceCost K (s + 1)
      ≤ ((Fintype.card State + 1) + 4 + (k + 1) * 210 + localStepCost k State) * (m + 2) * L +
          1620 * (k + 1) * (m + 2) * L := Nat.add_le_add hsum12 hreb_le
    _ = C * (n + t n + 2) * (Nat.log 2 (n + t n + 2) + 1) := by
        dsimp only [C, m, T, L]
        ring

/-- **Pippenger–Fischer (1979) time-to-circuit bound for any encoding**
[PippengerFischer1979, Sections 3–4]: a Boolean function computable in deterministic time `t n` on
length-`n` encodings agrees along `enc` with a language of De Morgan circuit complexity
`O((n + t n + 2) * (⌊log₂(n + t n + 2)⌋ + 1))`. -/
theorem exists_complexity_slice_nlogn_of_computableInTime {α : Type*} {enc : α ↪ List Bool}
    {f : α → Bool} {t s : ℕ → ℕ} (hf : ComputableInTimeAndSpaceOfLength f enc encBool t s) :
    ∃ (L : Language Bool) (C : ℕ), (∀ a, f a = true ↔ enc a ∈ L) ∧
      ∀ n, complexity interpretation (single (L.slice n)) ≤
        C * (n + t n + 2) * (Nat.log 2 (n + t n + 2) + 1) := by
  obtain ⟨k, State, hfin, tm, htm⟩ := hf
  have := Fintype.ofFinite State
  classical
  obtain ⟨C, hC⟩ := complexity_slice_acceptedWithin_le_nlogn tm
  refine ⟨MachineSimulation.acceptedWithin tm t, C, fun a => ?_, hC t⟩
  rw [MachineSimulation.mem_acceptedWithin_iff, ((htm a).runFrom_of_le le_rfl).2, encBool_apply]
  simp [OutView.ofList]

private theorem log_add_one_le_mul_of_le_mul {a b K : ℕ} (hK : 1 ≤ K) (hb : 1 ≤ b)
    (hle : a ≤ K * b) :
    Nat.log 2 a + 1 ≤ (Nat.log 2 K + 2) * (Nat.log 2 b + 1) := by
  have hmono : Nat.log 2 a ≤ Nat.log 2 (K * b) := Nat.log_mono_right hle
  have hlt : K * b < 2 ^ (Nat.log 2 K + Nat.log 2 b + 2) := by
    have hK' : K < 2 ^ (Nat.log 2 K + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
    have hb' : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
    calc K * b < 2 ^ (Nat.log 2 K + 1) * 2 ^ (Nat.log 2 b + 1) := Nat.mul_lt_mul'' hK' hb'
      _ = 2 ^ (Nat.log 2 K + Nat.log 2 b + 2) := by rw [← pow_add]; ring_nf
  have hpos : K * b ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hlogK : Nat.log 2 (K * b) < Nat.log 2 K + Nat.log 2 b + 2 :=
    (Nat.log_lt_iff_lt_pow (by norm_num) hpos).2 hlt
  have h1 : 1 ≤ Nat.log 2 b + 1 := Nat.succ_pos _
  nlinarith

/-- **Pippenger–Fischer (1979) `DTIME(t) ⊆ SIZE(O((n + t) log(n + t)))`**
[PippengerFischer1979, Sections 3–4], [Wegener1987, Theorem 9.2.3]: every language `L` decidable in
deterministic multi-tape time `O(t n)` (`L ∈ DTIME encBits t`) lies in
`SIZE (fun n => C * (n + t n + 2) * (⌊log₂(n + t n + 2)⌋ + 1))` for a constant `C` independent of
`n`. -/
theorem exists_mem_SIZE_nlogn_of_mem_DTIME {L : Language Bool} {t : ℕ → ℕ}
    (hL : L ∈ Cslib.Complexity.DTIME encBits t) :
    ∃ C : ℕ, L ∈ SIZE (fun n => C * (n + t n + 2) * (Nat.log 2 (n + t n + 2) + 1)) := by
  obtain ⟨c₁, c₂, s, htm⟩ := hL
  obtain ⟨L', C₀, hEq, hC₀⟩ := exists_complexity_slice_nlogn_of_computableInTime
    (t := fun n => c₁ * t n + c₂) (s := s) htm
  have hLL' : L = L' := Set.ext fun w =>
    ((MultiTapeTM.indicator_eq_iff (A := (L : Set (List Bool)))).1 rfl w).trans (hEq w)
  let K : ℕ := c₁ + c₂ + 1
  have hlin (n : ℕ) : n + (c₁ * t n + c₂) + 2 ≤ K * (n + t n + 2) := by
    dsimp only [K]; nlinarith
  have hlog (n : ℕ) : Nat.log 2 (n + (c₁ * t n + c₂) + 2) + 1 ≤
      (Nat.log 2 K + 2) * (Nat.log 2 (n + t n + 2) + 1) :=
    log_add_one_le_mul_of_le_mul (by dsimp only [K]; omega) (by omega) (hlin n)
  refine ⟨C₀ * K * (Nat.log 2 K + 2), fun n => ?_⟩
  rw [hLL']
  calc complexity Boolean.interpretation (single (L'.slice n))
      ≤ C₀ * (n + (c₁ * t n + c₂) + 2) * (Nat.log 2 (n + (c₁ * t n + c₂) + 2) + 1) := hC₀ n
    _ ≤ C₀ * (K * (n + t n + 2)) * ((Nat.log 2 K + 2) * (Nat.log 2 (n + t n + 2) + 1)) := by
        gcongr
        · exact hlin n
        · exact hlog n
    _ = C₀ * K * (Nat.log 2 K + 2) * (n + t n + 2) * (Nat.log 2 (n + t n + 2) + 1) := by ring

/-- **Full binary basis `B₂` simulates De Morgan at unit cost per gate**: for every Boolean
function, its `B₂` circuit complexity (`fullInterpretation (k := 2)`) is at most its De Morgan
circuit complexity (`Boolean.interpretation`). -/
theorem complexity_fullInterpretation_le_deMorgan {n m : ℕ} (f : (Fin n → Bool) → Fin m → Bool) :
    complexity (fullInterpretation (k := 2)) f ≤ complexity Boolean.interpretation f := by
  have hsim : (fullInterpretation (k := 2)).SimulatesWithCost Boolean.interpretation (fun _ => 1) :=
    fullInterpretation_simulatesWithCost Boolean.interpretation fun op => by
      cases op with
      | const _ => simp
      | not => simp
      | and => simp
      | or => simp
  obtain ⟨c, hc, hcs⟩ := exists_computes_size_eq_complexity (I := Boolean.interpretation) (f := f)
  obtain ⟨d, hd, hds⟩ := c.exists_simulation_le hsim
  refine (complexity_le_of_computes d fun x => (congrFun hd x).trans (hc x)).trans ?_
  simpa [hcs] using hds

/-- **Linear-time to `O(n log n)` `B₂` circuits** (`DTIME(O(n)) ⊆ SIZE_{B₂}(O(n log n))`)
[PippengerFischer1979, Sections 3–4]: every Boolean function computable in linear time `O(|enc a|)`
on a deterministic multi-tape Turing machine agrees along `enc` with a language of `B₂` circuit
complexity `O((n + 2) * (⌊log₂(n + 2)⌋ + 1))`. -/
theorem complexity_b2_slice_le_nlogn_of_computableInLinearTime
    {α : Type*} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInO f enc encBool (fun a => (enc a).length) (fun a => (enc a).length)) :
    ∃ (L : Language Bool) (C : ℕ), (∀ a, f a = true ↔ enc a ∈ L) ∧
      ∀ n, complexity (fullInterpretation (k := 2)) (single (L.slice n)) ≤
        C * (n + 2) * (Nat.log 2 (n + 2) + 1) := by
  obtain ⟨c₀, htm, -⟩ := hf
  obtain ⟨L, C₀, hL, hC₀⟩ := exists_complexity_slice_nlogn_of_computableInTime
    (t := fun n => c₀ * (n + 1)) (s := fun n => c₀ * (n + 1)) htm
  let K : ℕ := c₀ + 1
  have hlin (n : ℕ) : n + c₀ * (n + 1) + 2 ≤ K * (n + 2) := by
    dsimp only [K]; nlinarith
  have hlog (n : ℕ) : Nat.log 2 (n + c₀ * (n + 1) + 2) + 1 ≤
      (Nat.log 2 K + 2) * (Nat.log 2 (n + 2) + 1) :=
    log_add_one_le_mul_of_le_mul (by dsimp only [K]; omega) (by omega) (hlin n)
  refine ⟨L, C₀ * K * (Nat.log 2 K + 2), hL, fun n => ?_⟩
  calc complexity (fullInterpretation (k := 2)) (single (L.slice n))
      ≤ complexity Boolean.interpretation (single (L.slice n)) :=
        complexity_fullInterpretation_le_deMorgan _
    _ ≤ C₀ * (n + c₀ * (n + 1) + 2) * (Nat.log 2 (n + c₀ * (n + 1) + 2) + 1) := hC₀ n
    _ ≤ C₀ * (K * (n + 2)) * ((Nat.log 2 K + 2) * (Nat.log 2 (n + 2) + 1)) := by
        gcongr
        · exact hlin n
        · exact hlog n
    _ = C₀ * K * (Nat.log 2 K + 2) * (n + 2) * (Nat.log 2 (n + 2) + 1) := by ring

end Cslib.Circuits.Boolean.PippengerFischer


