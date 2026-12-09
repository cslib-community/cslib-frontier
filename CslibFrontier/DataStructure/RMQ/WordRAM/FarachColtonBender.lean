/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.ListOutput
public import Mathlib.Data.Nat.Log

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Farach-Colton–Bender `⟨O(n), O(1)⟩` RMQ and LCA on the Word RAM

This module formalizes the Bender and Farach-Colton (LATIN 2000) `⟨O(n), O(1)⟩` exact Range
Minimum Query (RMQ) and rooted-tree Lowest Common Ancestor (LCA) data structure and algorithms,
together with a deterministic, width-blind (`¬ReadsWidth`, `IsRandFree`) Word-RAM realization
over `Cslib.WordRAM.Basis.standard`.

## Architecture

1. **Pure-math core:**
   - Exact RMQ specification (`IsRMQ`, `rmqArgmin`) and linear block/table size bounds for
     `b = max 1 (⌊log₂ m / 2⌋)`: `2^(b - 1) * b^2 ≤ m` and `(⌊log₂ ⌈m / b⌉⌋ + 1) * ⌈m / b⌉ ≤ 4m`.
   - Four-Russians `±1` RMQ engine (`padDepth`, `relDepth`, `blockMask`, `microEntry`,
     `macroTable`, `pm1Query`) with exact correctness (`isRMQ_pm1Query`) from at most three
     logical range lookups (left partial block, macro sparse table, right partial block).
   - Ordered rooted trees (`RootedTree`), ancestor and LCA specifications (`IsAncestor`, `IsLCA`,
     `lca`), Euler tour (`eulerTour`, `eulerDepth`, `firstOcc`) of exact length `2n - 1` with the
     `±1` adjacent-depth invariant (`eulerDepth_pm1`), and exact reduction
     `eulerTour[argmin_{[first u, first v]} eulerDepth] = lca u v` (`eulerTour_eq_lca_of_isRMQ`).
   - Linear-time right-spine monotonic-stack Cartesian tree construction (`cartesianTree`)
     satisfying both index-BST and min-heap invariants, reducing general array RMQ to LCA
     (`isRMQ_lca_cartesianTree`).

2. **Canonical Word-RAM realization (`Basis.standard`, `Fin 28`):**
   - `pm1PreprocCode` (`O(m)` preprocessing time, `≤ 10m + 1` workspace words) and loop-free
     `pm1QueryCode` (`O(1)` worst-case query time, read-only on memory).
   - `eulerTourCode` (`O(n)` iterative stack DFS on CSR rooted trees matching `eulerTour`,
     `eulerDepth`, and `firstOcc`) and `cartesianBuildCode` / `cartesianToCSRCode` (`O(n)` via
     potential function).
   - Canonical batch programs `pm1RmqProgram`, `lcaProgram`, and `rmqProgram` running from
     `State.init` / `Data.init` via `Program.ComputesListInTime` in `O(m + q)` / `O(n + q)`
     worst-case instructions with honest linear word-size bounds, `¬ReadsWidth`, and `IsRandFree`.

## Main definitions

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.IsRMQ`: range minimum query witness.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.RootedTree`: ordered rooted tree on `Fin n`.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.RootedTree.eulerTour`, `eulerDepth`,
  `firstOcc`: Euler tour representation of a rooted tree.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.cartesianTree`: Cartesian tree of an array.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1Query`: Four-Russians `±1` RMQ function.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1RmqProgram`, `lcaProgram`, `rmqProgram`:
  canonical `Basis.standard` Word-RAM programs for `±1` RMQ, LCA, and general RMQ.

## Main results

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.isRMQ_pm1Query`: exact correctness of the
  block/sparse-table/Four-Russians `±1` RMQ algorithm.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.RootedTree.eulerTour_eq_lca_of_isRMQ`:
  exact LCA to `±1` RMQ reduction via the Euler tour.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.isRMQ_lca_cartesianTree`: exact general RMQ
  to Cartesian-tree LCA reduction.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1QueryCode_spec`: `O(1)` worst-case
  Word-RAM `±1` RMQ query execution.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1RmqProgram_computesListInTime`,
  `lcaProgram_computesListInTime`, `rmqProgram_computesListInTime`: end-to-end `O(n + q)`
  Word-RAM certificates from `State.init`.
-/

public section

namespace Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender

open Cslib.WordRAM

/-! ## Section 1: Pure RMQ Specification and Linear Block-Size Bounds -/

/-- `IsRMQ A l r idx` states that `idx` lies in `[l, r]` and achieves the minimum of `A` on
`[l, r]`. -/
@[expose] def IsRMQ (A : ℕ → ℕ) (l r idx : ℕ) : Prop :=
  l ≤ idx ∧ idx ≤ r ∧ ∀ k, l ≤ k → k ≤ r → A idx ≤ A k

/-- Auxiliary recursion computing the leftmost minimum index of `A` on `[l, l + d]`. -/
@[expose] def rmqArgminAux (A : ℕ → ℕ) (l : ℕ) : ℕ → ℕ
  | 0 => l
  | d + 1 =>
    let best := rmqArgminAux A l d
    if A (l + d + 1) < A best then l + d + 1 else best

/-- Canonical leftmost argmin of `A` on the closed interval `[l, r]`. -/
@[expose] def rmqArgmin (A : ℕ → ℕ) (l r : ℕ) : ℕ :=
  rmqArgminAux A l (r - l)

private theorem isRMQ_rmqArgminAux (A : ℕ → ℕ) (l d : ℕ) :
    IsRMQ A l (l + d) (rmqArgminAux A l d) := by
  induction d with
  | zero =>
    refine ⟨le_rfl, le_rfl, fun k hk1 hk2 => ?_⟩
    have : k = l := by omega
    subst this
    exact le_rfl
  | succ d ih =>
    obtain ⟨h1, h2, hmin⟩ := ih
    dsimp only [rmqArgminAux]
    split_ifs with hlt
    · refine ⟨by omega, by omega, fun k hk1 hk2 => ?_⟩
      by_cases hkeq : k = l + d + 1
      · subst hkeq; exact le_rfl
      · exact le_trans (le_of_lt hlt) (hmin k hk1 (by omega))
    · refine ⟨h1, by omega, fun k hk1 hk2 => ?_⟩
      by_cases hkeq : k = l + d + 1
      · subst hkeq; omega
      · exact hmin k hk1 (by omega)

/-- `rmqArgmin A l r` satisfies `IsRMQ A l r` whenever `l ≤ r`. -/
theorem isRMQ_rmqArgmin (A : ℕ → ℕ) {l r : ℕ} (hlr : l ≤ r) :
    IsRMQ A l r (rmqArgmin A l r) := by
  have h := isRMQ_rmqArgminAux A l (r - l)
  rwa [Nat.add_sub_of_le hlr] at h

/-- Combine two candidate RMQ indices over overlapping or contiguous subranges covering `[l, r]`. -/
theorem isRMQ_choose_two {A : ℕ → ℕ} {l r a b i j : ℕ}
    (hi : IsRMQ A l a i) (hj : IsRMQ A b r j) (hab : b ≤ a + 1) (hlb : l ≤ b) (har : a ≤ r) :
    IsRMQ A l r (if A j < A i then j else i) := by
  obtain ⟨hi1, hi2, himin⟩ := hi
  obtain ⟨hj1, hj2, hjmin⟩ := hj
  split_ifs with hlt
  · refine ⟨by omega, hj2, fun k hk1 hk2 => ?_⟩
    by_cases hka : k ≤ a
    · exact le_trans (le_of_lt hlt) (himin k hk1 hka)
    · exact hjmin k (by omega) hk2
  · refine ⟨hi1, by omega, fun k hk1 hk2 => ?_⟩
    by_cases hka : k ≤ a
    · exact himin k hk1 hka
    · exact le_trans (Nat.le_of_not_lt hlt) (hjmin k (by omega) hk2)

/-- Farach-Colton–Bender micro-block size `b = max 1 (⌊log₂ m / 2⌋)`. -/
@[expose] def blockSize (m : ℕ) : ℕ := max 1 (Nat.log 2 m / 2)

/-- Number of blocks `⌈m / b⌉` covering `[0, m)`. -/
@[expose] def numBlocks (m : ℕ) : ℕ := (m + blockSize m - 1) / blockSize m

/-- Padded array length `numBlocks m * blockSize m` so every block has exact length `b`. -/
@[expose] def paddedLen (m : ℕ) : ℕ := numBlocks m * blockSize m

/-- Maximum sparse-table level `⌊log₂ (numBlocks m)⌋`. -/
@[expose] def maxLog (m : ℕ) : ℕ := Nat.log 2 (numBlocks m)

/-- Number of normalized `±1` block bitmasks `2^(b - 1)`. -/
@[expose] def numMasks (m : ℕ) : ℕ := 2 ^ (blockSize m - 1)

/-- Elementary exponential-vs-quadratic bound `b^2 ≤ 2^(b + 1)` for every `b : ℕ`. -/
theorem sq_le_two_pow_succ (b : ℕ) : b * b ≤ 2 ^ (b + 1) := by
  induction b with
  | zero => decide
  | succ b ih =>
    rcases b with _ | _ | _ | b
    · decide
    · decide
    · decide
    · have h2 : (b + 3 + 1) * (b + 3 + 1) ≤ 2 * ((b + 3) * (b + 3)) := by nlinarith
      have hpow : 2 ^ (b + 3 + 1 + 1) = 2 * 2 ^ (b + 3 + 1) := by
        rw [pow_succ]; ring
      rw [hpow]
      exact le_trans h2 (Nat.mul_le_mul_left 2 ih)

/-- The block size is always at least `1`. -/
theorem blockSize_pos (m : ℕ) : 1 ≤ blockSize m := le_max_left 1 _

/-- For `m ≥ 1`, the block size never exceeds `m`. -/
theorem blockSize_le {m : ℕ} (hm : 1 ≤ m) : blockSize m ≤ m := by
  unfold blockSize
  refine max_le hm ?_
  have hlog : Nat.log 2 m < m := Nat.log_lt_self 2 (by omega)
  omega

/-- For `m ≥ 1`, there is at least one block. -/
theorem numBlocks_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ numBlocks m := by
  unfold numBlocks
  have hb := blockSize_pos m
  exact Nat.div_pos (by omega) hb

/-- The number of blocks is at most `m`. -/
theorem numBlocks_le {m : ℕ} (hm : 1 ≤ m) : numBlocks m ≤ m := by
  unfold numBlocks
  have hb := blockSize_pos m
  have hlt : m + blockSize m - 1 < (m + 1) * blockSize m := by
    have : m ≤ m * blockSize m := Nat.le_mul_of_pos_right m hb
    have : (m + 1) * blockSize m = m * blockSize m + blockSize m := by ring
    omega
  have := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hlt)
  omega

/-- The padded length covers `[0, m)`. -/
theorem le_paddedLen {m : ℕ} (hm : 1 ≤ m) : m ≤ paddedLen m := by
  unfold paddedLen numBlocks
  have hb := blockSize_pos m
  have hdiv := Nat.div_add_mod (m + blockSize m - 1) (blockSize m)
  have hmod : (m + blockSize m - 1) % blockSize m < blockSize m := Nat.mod_lt _ hb
  rw [Nat.mul_comm]
  omega

/-- The padded length is strictly less than `m + blockSize m` and hence `< 2 * m`. -/
theorem paddedLen_lt_two_mul {m : ℕ} (hm : 1 ≤ m) : paddedLen m < 2 * m := by
  unfold paddedLen numBlocks
  have hb := blockSize_pos m
  have hbm := blockSize_le hm
  have hmul : (m + blockSize m - 1) / blockSize m * blockSize m ≤ m + blockSize m - 1 :=
    Nat.div_mul_le_self _ _
  omega

/-- **Four-Russians micro-block table size bound:** for every `m ≥ 1`, the entire lookup table
`2^(b - 1) * b^2` has at most `m` entries. -/
theorem microTableSize_le {m : ℕ} (hm : 1 ≤ m) :
    numMasks m * (blockSize m * blockSize m) ≤ m := by
  unfold numMasks
  set b := blockSize m with hb_def
  have hb_pos : 1 ≤ b := blockSize_pos m
  rcases eq_or_lt_of_le hb_pos with hb1 | hb2
  · rw [← hb1]; simpa using hm
  · have hlog_eq : b = Nat.log 2 m / 2 := by
      have : blockSize m = max 1 (Nat.log 2 m / 2) := rfl
      omega
    have h2b : 2 * b ≤ Nat.log 2 m := by omega
    have hpow_le : 2 ^ (2 * b) ≤ m :=
      le_trans (Nat.pow_le_pow_right (by decide) h2b) (Nat.pow_log_le_self 2 (by omega))
    have hsq := sq_le_two_pow_succ b
    calc 2 ^ (b - 1) * (b * b)
        ≤ 2 ^ (b - 1) * 2 ^ (b + 1) := Nat.mul_le_mul_left _ hsq
      _ = 2 ^ (2 * b) := by
          rw [← pow_add]
          congr 1
          omega
      _ ≤ m := hpow_le

/-- **Macro sparse-table size bound:** for every `m ≥ 1`, the sparse table has at most `4 * m`
cells. -/
theorem sparseTableSize_le {m : ℕ} (hm : 1 ≤ m) :
    (maxLog m + 1) * numBlocks m ≤ 4 * m := by
  set b := blockSize m with hb_def
  set nb := numBlocks m with hnb_def
  have hb_pos : 1 ≤ b := blockSize_pos m
  have hnb_le : nb ≤ m := numBlocks_le hm
  have hml_le : maxLog m ≤ Nat.log 2 m := Nat.log_mono_right hnb_le
  rcases eq_or_lt_of_le hb_pos with hb1 | hb2
  · have hlog_le3 : Nat.log 2 m ≤ 3 := by
      have : blockSize m = max 1 (Nat.log 2 m / 2) := rfl
      omega
    have hml3 : maxLog m + 1 ≤ 4 := by omega
    calc (maxLog m + 1) * nb ≤ 4 * nb := Nat.mul_le_mul_right nb hml3
      _ ≤ 4 * m := Nat.mul_le_mul_left 4 hnb_le
  · have hlog_eq : b = Nat.log 2 m / 2 := by
      have : blockSize m = max 1 (Nat.log 2 m / 2) := rfl
      omega
    have hml3b : maxLog m + 1 ≤ 3 * b := by omega
    have hnb_div : nb * b ≤ m + b - 1 := by
      rw [hnb_def, numBlocks]
      exact Nat.div_mul_le_self _ _
    have h4b_le : 4 * b ≤ m := by
      have h2b : 2 * b ≤ Nat.log 2 m := by omega
      have hpow : 2 ^ (2 * b) ≤ m :=
        le_trans (Nat.pow_le_pow_right (by decide) h2b) (Nat.pow_log_le_self 2 (by omega))
      have h4b_pow : 4 * b ≤ 2 ^ (2 * b) := by
        have hsq := sq_le_two_pow_succ b
        have h1 : 4 * b ≤ 2 * (b * b) := by nlinarith
        have h3 : 2 * (b * b) ≤ 2 ^ (2 * b) := by
          have : b * b ≤ 2 ^ (2 * b - 1) := by
            by_cases hb2' : b = 2
            · rw [hb2']; decide
            · exact le_trans hsq (Nat.pow_le_pow_right (by decide) (by omega))
          calc 2 * (b * b) ≤ 2 * 2 ^ (2 * b - 1) := Nat.mul_le_mul_left 2 this
            _ = 2 ^ (2 * b) := by
                rw [mul_comm, ← pow_succ]
                congr 1
                omega
        exact le_trans h1 h3
      exact le_trans h4b_pow hpow
    calc (maxLog m + 1) * nb
        ≤ (3 * b) * nb := Nat.mul_le_mul_right nb hml3b
      _ = 3 * (nb * b) := by ring
      _ ≤ 3 * (m + b - 1) := Nat.mul_le_mul_left 3 hnb_div
      _ ≤ 4 * m := by omega

/-! ## Section 2: Pure Four-Russians `±1` RMQ Engine -/

/-- A function `D : ℕ → ℕ` satisfies the `±1` adjacent-difference property on `[0, m)`. -/
@[expose] def IsPM1 (D : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ i, i + 1 < m → D (i + 1) = D i + 1 ∨ D i = D (i + 1) + 1

/-- Extend `D` past `m` by `+1` steps so every block in `[0, paddedLen m)` has full length `b`
and no padded entry can ever beat `D (m - 1)`. -/
@[expose] def padDepth (D : ℕ → ℕ) (m i : ℕ) : ℕ :=
  if i < m then D i else D (m - 1) + (i - (m - 1))

/-- `padDepth D m` agrees with `D` on `[0, m)`. -/
theorem padDepth_of_lt (D : ℕ → ℕ) {m i : ℕ} (hi : i < m) :
    padDepth D m i = D i := by simp [padDepth, hi]

/-- `padDepth D m` satisfies the `±1` property on every finite prefix `[0, N)`. -/
theorem isPM1_padDepth {D : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m) (hpm1 : IsPM1 D m) (N : ℕ) :
    IsPM1 (padDepth D m) N := by
  intro i hi
  by_cases him : i + 1 < m
  · simp only [padDepth, him, Nat.lt_of_succ_lt him, ↓reduceIte]
    exact hpm1 i him
  · by_cases hi' : i < m
    · have hieq : i = m - 1 := by omega
      simp only [padDepth, hi', him, ↓reduceIte]
      left
      rw [hieq]
      omega
    · simp only [padDepth, hi', him, ↓reduceIte]
      left
      omega

/-- Normalized relative depth profile for a `(b - 1)`-bit `±1` block mask, shifted by `+ b` to
remain strictly positive in `ℕ`. -/
@[expose] def relDepth (b mask : ℕ) : ℕ → ℕ
  | 0 => b
  | j + 1 => if mask.testBit j then relDepth b mask j + 1 else relDepth b mask j - 1

/-- Relative depth stays within `[b - j, b + j]` for `j ≤ b`. -/
theorem relDepth_bounds (b mask : ℕ) :
    ∀ j ≤ b, b - j ≤ relDepth b mask j ∧ relDepth b mask j ≤ b + j := by
  intro j
  induction j with
  | zero => intro _; simp [relDepth]
  | succ j ih =>
    intro hj
    obtain ⟨hlo, hhi⟩ := ih (by omega)
    dsimp only [relDepth]
    split_ifs <;> omega

/-- Construct the `(b - 1)`-bit block mask of `P` starting at `start` (bit `t` is `1` iff
`P (start + t) < P (start + t + 1)`). -/
@[expose] def blockMaskAux (P : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    let prev := blockMaskAux P start t
    if P (start + t) < P (start + t + 1) then prev ||| (1 <<< t) else prev

/-- The `(b - 1)`-bit block type mask for a block of length `b` starting at `start`. -/
@[expose] def blockMask (P : ℕ → ℕ) (b start : ℕ) : ℕ :=
  blockMaskAux P start (b - 1)

/-- `blockMaskAux` produces a number strictly less than `2^k`. -/
theorem blockMaskAux_lt (P : ℕ → ℕ) (start k : ℕ) :
    blockMaskAux P start k < 2 ^ k := by
  induction k with
  | zero => simp [blockMaskAux]
  | succ k ih =>
    dsimp only [blockMaskAux]
    have hpow_lt : 2 ^ k < 2 ^ (k + 1) :=
      Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
    split_ifs with hlt
    · have h1 : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
      rw [h1]
      exact Nat.or_lt_two_pow (lt_trans ih hpow_lt) hpow_lt
    · exact lt_trans ih hpow_lt

/-- Bit `j` of `blockMaskAux P start k` for `j < k` records whether
`P (start + j) < P (start + j + 1)`. -/
theorem testBit_blockMaskAux (P : ℕ → ℕ) (start k j : ℕ) (hj : j < k) :
    (blockMaskAux P start k).testBit j = decide (P (start + j) < P (start + j + 1)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    dsimp only [blockMaskAux]
    by_cases hjk : j < k
    · split_ifs with hlt
      · rw [Nat.testBit_or, ih hjk]
        have hbit : (1 <<< k).testBit j = false := by
          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
          simp [Nat.ne_of_gt hjk]
        rw [hbit, Bool.or_false]
      · exact ih hjk
    · have hjeq : j = k := by omega
      subst hjeq
      have hprev : (blockMaskAux P start j).testBit j = false :=
        Nat.testBit_lt_two_pow (blockMaskAux_lt P start j)
      split_ifs with hlt
      · rw [Nat.testBit_or, hprev, Bool.false_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        simp [hlt]
      · rw [hprev]
        simp [hlt]

/-- `blockMask P b start` is strictly less than `2^(b - 1)`. -/
theorem blockMask_lt (P : ℕ → ℕ) (b start : ℕ) : blockMask P b start < 2 ^ (b - 1) :=
  blockMaskAux_lt P start (b - 1)

/-- Shifted equality between a `±1` block and its normalized `relDepth` profile. -/
theorem padDepth_add_eq_relDepth {P : ℕ → ℕ} {b start N : ℕ}
    (hpm1 : IsPM1 P N) (hN : start + b ≤ N) :
    ∀ j < b, P (start + j) + b = P start + relDepth b (blockMask P b start) j := by
  intro j
  induction j with
  | zero => intro _; simp [relDepth]
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have hstep := hpm1 (start + j) (by omega)
    have hbit : (blockMask P b start).testBit j =
        decide (P (start + j) < P (start + j + 1)) :=
      testBit_blockMaskAux P start (b - 1) j (by omega)
    have hrel_lo := (relDepth_bounds b (blockMask P b start) j (by omega)).1
    dsimp only [relDepth]
    rw [hbit]
    rcases hstep with hup | hdn
    · have hlt : P (start + j) < P (start + j + 1) := by omega
      simp only [decide_eq_true hlt, ↓reduceIte]
      have hadd : start + (j + 1) = start + j + 1 := by omega
      rw [hadd]
      omega
    · have hnlt : ¬(P (start + j) < P (start + j + 1)) := by omega
      simp only [decide_eq_false hnlt, Bool.false_eq_true, ↓reduceIte]
      have hadd : start + (j + 1) = start + j + 1 := by omega
      rw [hadd]
      omega

/-- Exact Four-Russians micro-block table entry: leftmost argmin of `relDepth b mask` on `[i, j]`.
-/
@[expose] def microEntry (b mask i j : ℕ) : ℕ :=
  rmqArgmin (relDepth b mask) i j

/-- `microEntry` produces an exact RMQ index on any `±1` block with matching mask. -/
theorem isRMQ_microEntry {P : ℕ → ℕ} {b start N i j : ℕ}
    (hpm1 : IsPM1 P N) (hN : start + b ≤ N) (hij : i ≤ j) (hjb : j < b) :
    IsRMQ P (start + i) (start + j) (start + microEntry b (blockMask P b start) i j) := by
  unfold microEntry
  obtain ⟨h1, h2, hmin⟩ := isRMQ_rmqArgmin (relDepth b (blockMask P b start)) hij
  refine ⟨by omega, by omega, fun k hk1 hk2 => ?_⟩
  have hrel1 := padDepth_add_eq_relDepth hpm1 hN (rmqArgmin (relDepth b (blockMask P b start)) i j)
    (by omega)
  have hrel2 := padDepth_add_eq_relDepth hpm1 hN (k - start) (by omega)
  have hk_eq : start + (k - start) = k := by omega
  rw [hk_eq] at hrel2
  have hle := hmin (k - start) (by omega) (by omega)
  omega

/-- Macro sparse table entry `macroTable P m k i`: an index in `[i * b, (i + 2^k) * b)` achieving
the minimum of `P` over that block span. -/
@[expose] def macroTable (P : ℕ → ℕ) (m : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i * blockSize m + microEntry (blockSize m) (blockMask P (blockSize m) (i * blockSize m))
      0 (blockSize m - 1)
  | k + 1, i =>
    let p1 := macroTable P m k i
    let p2 := macroTable P m k (i + 2 ^ k)
    if P p2 < P p1 then p2 else p1

/-- Every valid cell `macroTable P m k i` (with `i + 2^k ≤ numBlocks m`) is an exact RMQ witness
for `P` over `[i * b, (i + 2^k) * b - 1]`. -/
theorem isRMQ_macroTable {P : ℕ → ℕ} {m : ℕ} (hpm1 : IsPM1 P (paddedLen m)) :
    ∀ k i, i + 2 ^ k ≤ numBlocks m →
      IsRMQ P (i * blockSize m) ((i + 2 ^ k) * blockSize m - 1) (macroTable P m k i) := by
  intro k
  have hb := blockSize_pos m
  induction k with
  | zero =>
    intro i hi
    dsimp only [macroTable]
    have hN : i * blockSize m + blockSize m ≤ paddedLen m := by
      unfold paddedLen
      have : (i + 1) * blockSize m ≤ numBlocks m * blockSize m :=
        Nat.mul_le_mul_right _ (by simpa using hi)
      linarith
    have h := isRMQ_microEntry hpm1 hN (Nat.zero_le (blockSize m - 1)) (by omega)
    have hl : i * blockSize m + 0 = i * blockSize m := by omega
    have hr : i * blockSize m + (blockSize m - 1) = (i + 2 ^ 0) * blockSize m - 1 := by
      have : (i + 1) * blockSize m = i * blockSize m + blockSize m := by ring
      simp only [pow_zero]
      omega
    rw [hl, hr] at h
    exact h
  | succ k ih =>
    intro i hi
    dsimp only [macroTable]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hi1 : i + 2 ^ k ≤ numBlocks m := by omega
    have hi2 : i + 2 ^ k + 2 ^ k ≤ numBlocks m := by omega
    have h1 := ih i hi1
    have h2 := ih (i + 2 ^ k) hi2
    have hspan : (i + 2 ^ k + 2 ^ k) * blockSize m - 1 = (i + 2 ^ (k + 1)) * blockSize m - 1 := by
      rw [hpow]; ring_nf
    rw [hspan] at h2
    have hpos_span : 1 ≤ 2 ^ k * blockSize m :=
      Nat.mul_pos (Nat.two_pow_pos k) hb
    have h_mul1 : (i + 2 ^ k) * blockSize m = i * blockSize m + 2 ^ k * blockSize m := by ring
    have h_mul2 : (i + 2 ^ (k + 1)) * blockSize m =
        (i + 2 ^ k) * blockSize m + 2 ^ k * blockSize m := by
      rw [hpow]; ring
    exact isRMQ_choose_two h1 h2 (by omega) (by omega) (by omega)

/-- Exact `O(1)` Four-Russians + sparse-table `±1` RMQ query on `[l, r] ⊆ [0, m)`. -/
@[expose] def pm1Query (D : ℕ → ℕ) (m l r : ℕ) : ℕ :=
  let P := padDepth D m
  let b := blockSize m
  let bl := l / b
  let il := l % b
  let br := r / b
  let ir := r % b
  if bl = br then
    bl * b + microEntry b (blockMask P b (bl * b)) il ir
  else
    let pLeft := bl * b + microEntry b (blockMask P b (bl * b)) il (b - 1)
    let pRight := br * b + microEntry b (blockMask P b (br * b)) 0 ir
    let best0 := if P pRight < P pLeft then pRight else pLeft
    if bl + 1 < br then
      let L := bl + 1
      let len := br - L
      let k := Nat.log 2 len
      let q1 := macroTable P m k L
      let q2 := macroTable P m k (br - 2 ^ k)
      let best1 := if P q1 < P best0 then q1 else best0
      if P q2 < P best1 then q2 else best1
    else
      best0

/-- **Correctness of the Farach-Colton–Bender `±1` RMQ query:** for every `±1` array `D` of length
`m ≥ 1` and valid range `l ≤ r < m`, `pm1Query D m l r` is an exact RMQ index of `D` on `[l, r]`. -/
theorem isRMQ_pm1Query {D : ℕ → ℕ} {m l r : ℕ} (hm : 1 ≤ m) (hpm1 : IsPM1 D m)
    (hlr : l ≤ r) (hr : r < m) :
    IsRMQ D l r (pm1Query D m l r) := by
  set P := padDepth D m
  set b := blockSize m
  have hb : 1 ≤ b := blockSize_pos m
  have hP_pm1 : IsPM1 P (paddedLen m) := isPM1_padDepth hm hpm1 (paddedLen m)
  have hmp : m ≤ paddedLen m := le_paddedLen hm
  have hP_eq : ∀ k, l ≤ k → k ≤ r → P k = D k := fun k _ hk2 =>
    padDepth_of_lt D (by omega)
  suffices hP_rmq : IsRMQ P l r (pm1Query D m l r) by
    obtain ⟨h1, h2, hmin⟩ := hP_rmq
    refine ⟨h1, h2, fun k hk1 hk2 => ?_⟩
    rw [← hP_eq (pm1Query D m l r) h1 h2, ← hP_eq k hk1 hk2]
    exact hmin k hk1 hk2
  set bl := l / b
  set il := l % b
  set br := r / b
  set ir := r % b
  have hl_eq : bl * b + il = l := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod l b
  have hr_eq : br * b + ir = r := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod r b
  have hil : il < b := Nat.mod_lt l hb
  have hir : ir < b := Nat.mod_lt r hb
  have hbl_le_br : bl ≤ br := Nat.div_le_div_right hlr
  have hbr_lt : br < numBlocks m := by
    have : r < numBlocks m * b := lt_of_lt_of_le hr hmp
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hbl_N : bl * b + b ≤ paddedLen m := by
    have : (bl + 1) * b ≤ numBlocks m * b := Nat.mul_le_mul_right b (by omega)
    unfold paddedLen; linarith
  have hbr_N : br * b + b ≤ paddedLen m := by
    have : (br + 1) * b ≤ numBlocks m * b := Nat.mul_le_mul_right b (by omega)
    unfold paddedLen; linarith
  unfold pm1Query
  change IsRMQ P l r
    (if bl = br then
       bl * b + microEntry b (blockMask P b (bl * b)) il ir
     else
       let pLeft := bl * b + microEntry b (blockMask P b (bl * b)) il (b - 1)
       let pRight := br * b + microEntry b (blockMask P b (br * b)) 0 ir
       let best0 := if P pRight < P pLeft then pRight else pLeft
       if bl + 1 < br then
         let L := bl + 1
         let len := br - L
         let k := Nat.log 2 len
         let q1 := macroTable P m k L
         let q2 := macroTable P m k (br - 2 ^ k)
         let best1 := if P q1 < P best0 then q1 else best0
         if P q2 < P best1 then q2 else best1
       else
         best0)
  dsimp only
  by_cases hsame : bl = br
  · simp only [hsame, ↓reduceIte]
    have hil_le_ir : il ≤ ir := by
      have : bl * b + il ≤ br * b + ir := by omega
      rw [hsame] at this; omega
    have h := isRMQ_microEntry hP_pm1 hbl_N hil_le_ir hir
    have hr_bl : bl * b + ir = r := by rw [hsame]; exact hr_eq
    rw [hl_eq, hr_bl] at h
    simpa only [hsame] using h
  · simp only [hsame, ↓reduceIte]
    have hleft := isRMQ_microEntry hP_pm1 hbl_N (by omega : il ≤ b - 1) (by omega)
    rw [hl_eq] at hleft
    have hright := isRMQ_microEntry hP_pm1 hbr_N (Nat.zero_le ir) hir
    rw [Nat.add_zero, hr_eq] at hright
    by_cases hmid : bl + 1 < br
    · simp only [hmid, ↓reduceIte]
      set L := bl + 1 with hL_def
      set len := br - L with hlen_def
      set k := Nat.log 2 len
      have hlen_add : bl + 1 + len = br := Nat.add_sub_of_le (Nat.le_of_lt hmid)
      have hlen_pos : 1 ≤ len := by omega
      have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hpow_le : 2 ^ k ≤ len := Nat.pow_log_le_self 2 (by omega)
      have hlt_pow : len < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) len
      have h2k_eq : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      have h2k_le_br : 2 ^ k ≤ br := by linarith
      have hL_2k : L + 2 ^ k ≤ br := by linarith
      have hbr_sub_2k : L ≤ br - 2 ^ k := by omega
      have hbr_cov : br - 2 ^ k ≤ L + 2 ^ k := by
        have : len < 2 ^ k + 2 ^ k := by linarith
        omega
      have hq1 : IsRMQ P (L * b) ((L + 2 ^ k) * b - 1) (macroTable P m k L) :=
        isRMQ_macroTable hP_pm1 k L (by omega)
      have hq2 : IsRMQ P ((br - 2 ^ k) * b) ((br - 2 ^ k + 2 ^ k) * b - 1)
          (macroTable P m k (br - 2 ^ k)) :=
        isRMQ_macroTable hP_pm1 k (br - 2 ^ k) (by omega)
      have hbr_sub : (br - 2 ^ k + 2 ^ k) * b - 1 = br * b - 1 := by
        congr 1; congr 1; omega
      rw [hbr_sub] at hq2
      set pLeft := bl * b + microEntry b (blockMask P b (bl * b)) il (b - 1)
      set pRight := br * b + microEntry b (blockMask P b (br * b)) 0 ir
      set best0 := if P pRight < P pLeft then pRight else pLeft
      set q1 := macroTable P m k L
      set q2 := macroTable P m k (br - 2 ^ k)
      set best1 := if P q1 < P best0 then q1 else best0
      set best2 := if P q2 < P best1 then q2 else best1
      change IsRMQ P l r best2
      have hLb : L * b = bl * b + b := by rw [hL_def]; ring
      have hq1_le : l ≤ q1 ∧ q1 ≤ r := by
        obtain ⟨a, c, _⟩ := hq1
        have h1 : (L + 2 ^ k) * b ≤ br * b := Nat.mul_le_mul_right b hL_2k
        omega
      have hq2_le : l ≤ q2 ∧ q2 ≤ r := by
        obtain ⟨a, c, _⟩ := hq2
        have h1 : L * b ≤ (br - 2 ^ k) * b := Nat.mul_le_mul_right b hbr_sub_2k
        omega
      have hleft_le : l ≤ pLeft ∧ pLeft ≤ r := by
        obtain ⟨a, c, _⟩ := hleft
        have : (bl + 1) * b ≤ br * b := Nat.mul_le_mul_right b (by omega)
        have : bl * b + b = (bl + 1) * b := by ring
        omega
      have hright_le : l ≤ pRight ∧ pRight ≤ r := by
        obtain ⟨a, c, _⟩ := hright
        have : (bl + 1) * b ≤ br * b := Nat.mul_le_mul_right b (by omega)
        have : bl * b + b = (bl + 1) * b := by ring
        omega
      have hbest0_mem : l ≤ best0 ∧ best0 ≤ r := by
        dsimp only [best0]; split_ifs <;> assumption
      have hbest1_mem : l ≤ best1 ∧ best1 ≤ r := by
        dsimp only [best1]; split_ifs <;> assumption
      have hbest2_mem : l ≤ best2 ∧ best2 ≤ r := by
        dsimp only [best2]; split_ifs <;> assumption
      have hbest2_le_pLeft : P best2 ≤ P pLeft := by
        have h0 : P best0 ≤ P pLeft := by dsimp only [best0]; split_ifs <;> omega
        have h1 : P best1 ≤ P best0 := by dsimp only [best1]; split_ifs <;> omega
        have h2 : P best2 ≤ P best1 := by dsimp only [best2]; split_ifs <;> omega
        omega
      have hbest2_le_pRight : P best2 ≤ P pRight := by
        have h0 : P best0 ≤ P pRight := by dsimp only [best0]; split_ifs <;> omega
        have h1 : P best1 ≤ P best0 := by dsimp only [best1]; split_ifs <;> omega
        have h2 : P best2 ≤ P best1 := by dsimp only [best2]; split_ifs <;> omega
        omega
      have hbest2_le_q1 : P best2 ≤ P q1 := by
        have h1 : P best1 ≤ P q1 := by dsimp only [best1]; split_ifs <;> omega
        have h2 : P best2 ≤ P best1 := by dsimp only [best2]; split_ifs <;> omega
        omega
      have hbest2_le_q2 : P best2 ≤ P q2 := by
        dsimp only [best2]; split_ifs <;> omega
      refine ⟨hbest2_mem.1, hbest2_mem.2, fun x hx1 hx2 => ?_⟩
      by_cases hxL : x ≤ bl * b + (b - 1)
      · exact le_trans hbest2_le_pLeft (hleft.2.2 x hx1 hxL)
      · by_cases hxR : br * b ≤ x
        · exact le_trans hbest2_le_pRight (hright.2.2 x hxR hx2)
        · by_cases hxQ1 : x ≤ (L + 2 ^ k) * b - 1
          · exact le_trans hbest2_le_q1 (hq1.2.2 x (by omega) hxQ1)
          · have hcov : (br - 2 ^ k) * b ≤ (L + 2 ^ k) * b :=
              Nat.mul_le_mul_right b hbr_cov
            have hx_ge : (br - 2 ^ k) * b ≤ x := by omega
            have hx_le : x ≤ br * b - 1 := by omega
            exact le_trans hbest2_le_q2 (hq2.2.2 x hx_ge hx_le)
    · simp only [hmid, ↓reduceIte]
      have hbr_eq : br = bl + 1 := by omega
      have htouch : br * b ≤ bl * b + (b - 1) + 1 := by
        rw [hbr_eq]; have : (bl + 1) * b = bl * b + b := by ring
        omega
      have hbr_ge_l : l ≤ br * b := by
        have : bl * b + b = (bl + 1) * b := by ring
        rw [hbr_eq]; omega
      have hbl_le_r : bl * b + (b - 1) ≤ r := by
        have : bl * b + b = (bl + 1) * b := by ring
        rw [hbr_eq] at hr_eq; omega
      exact isRMQ_choose_two hleft hright htouch hbr_ge_l hbl_le_r

/-! ## Section 3: Rooted Trees, LCA, and the Euler Tour Reduction -/

/-- An ordered rooted tree on vertex set `Fin n` (hence `0 < n`), equipped with its ordered child
lists, parent function, and depths. -/
structure RootedTree (n : ℕ) where
  /-- Root vertex of the tree. -/
  root : Fin n
  /-- Ordered list of children of each vertex. -/
  children : Fin n → List (Fin n)
  /-- Parent pointer (`parent root = root`). -/
  parent : Fin n → Fin n
  /-- Depth of each vertex (`depth root = 0`). -/
  depth : Fin n → ℕ
  /-- The root is its own parent. -/
  parent_root : parent root = root
  /-- The root has depth `0`. -/
  depth_root : depth root = 0
  /-- `children u` lists precisely the non-root vertices whose parent is `u`. -/
  mem_children_iff : ∀ u v : Fin n, v ∈ children u ↔ v ≠ root ∧ parent v = u
  /-- Each vertex's child list contains no duplicates. -/
  children_nodup : ∀ u : Fin n, (children u).Nodup
  /-- Every non-root vertex has depth one greater than its parent. -/
  depth_of_ne_root : ∀ v : Fin n, v ≠ root → depth v = depth (parent v) + 1

namespace RootedTree

variable {n : ℕ} (T : RootedTree n)

/-- Iterated parent walk `k` steps upward from `v`. -/
@[expose] def ancestorUp (k : ℕ) (v : Fin n) : Fin n :=
  Nat.iterate T.parent k v

/-- `v` is at depth `0` if and only if `v = T.root`. -/
theorem depth_eq_zero_iff (v : Fin n) : T.depth v = 0 ↔ v = T.root := by
  constructor
  · intro h
    by_contra hne
    have := T.depth_of_ne_root v hne
    omega
  · rintro rfl; exact T.depth_root

/-- Taking `k ≤ T.depth v` parent steps decreases depth by `k`. -/
theorem depth_ancestorUp (v : Fin n) :
    ∀ k ≤ T.depth v, T.depth (T.ancestorUp k v) = T.depth v - k := by
  intro k
  induction k with
  | zero => intro _; simp [ancestorUp]
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hne : T.ancestorUp k v ≠ T.root := by
      intro heq
      rw [heq, T.depth_root] at hprev
      omega
    have hstep : T.ancestorUp (k + 1) v = T.parent (T.ancestorUp k v) :=
      Function.iterate_succ_apply' T.parent k v
    rw [hstep]
    have hdp := T.depth_of_ne_root (T.ancestorUp k v) hne
    omega

/-- Walking `T.depth v` parent steps from `v` reaches `T.root`. -/
theorem ancestorUp_depth (v : Fin n) : T.ancestorUp (T.depth v) v = T.root := by
  apply (T.depth_eq_zero_iff _).mp
  have := T.depth_ancestorUp v (T.depth v) le_rfl
  omega

/-- Every vertex in a rooted tree on `Fin n` has depth strictly less than `n`. -/
theorem depth_lt (v : Fin n) : T.depth v < n := by
  by_contra hge
  have hle : n ≤ T.depth v := by omega
  let f : Fin (n + 1) → Fin n := fun k => T.ancestorUp k.val v
  have hinj : Function.Injective f := by
    intro a b hab
    have hda := T.depth_ancestorUp v a.val (by omega)
    have hdb := T.depth_ancestorUp v b.val (by omega)
    have hdeq : T.depth (f a) = T.depth (f b) := congrArg T.depth hab
    dsimp only [f] at hdeq
    ext
    omega
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- `IsAncestor T a u` holds when `a` lies on the path from `u` to `T.root`. -/
@[expose] def IsAncestor (a u : Fin n) : Prop :=
  T.depth a ≤ T.depth u ∧ T.ancestorUp (T.depth u - T.depth a) u = a

/-- `IsAncestor` is decidable. -/
instance decidableIsAncestor (a u : Fin n) : Decidable (T.IsAncestor a u) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Reflexivity of `IsAncestor`. -/
theorem isAncestor_refl (u : Fin n) : T.IsAncestor u u :=
  ⟨le_rfl, by simp [ancestorUp]⟩

/-- The root is an ancestor of every vertex. -/
theorem isAncestor_root (u : Fin n) : T.IsAncestor T.root u :=
  ⟨by rw [T.depth_root]; exact Nat.zero_le _, by
    rw [T.depth_root, Nat.sub_zero]; exact T.ancestorUp_depth u⟩

/-- Transitivity of `IsAncestor`. -/
theorem isAncestor_trans {a b c : Fin n} (hab : T.IsAncestor a b) (hbc : T.IsAncestor b c) :
    T.IsAncestor a c := by
  refine ⟨le_trans hab.1 hbc.1, ?_⟩
  have hsplit : T.depth c - T.depth a = (T.depth b - T.depth a) + (T.depth c - T.depth b) := by
    have := hab.1; have := hbc.1; omega
  rw [hsplit, ancestorUp, Function.iterate_add_apply]
  change T.ancestorUp (T.depth b - T.depth a) (T.ancestorUp (T.depth c - T.depth b) c) = a
  rw [hbc.2, hab.2]

/-- Antisymmetry of `IsAncestor`. -/
theorem isAncestor_antisymm {a b : Fin n} (hab : T.IsAncestor a b) (hba : T.IsAncestor b a) :
    a = b := by
  have hd : T.depth a = T.depth b := le_antisymm hab.1 hba.1
  have h := hab.2
  rw [hd, Nat.sub_self] at h
  simpa [ancestorUp] using h.symm

/-- Parent step relation for `IsAncestor`: `a` is a strict ancestor of `u` iff `u ≠ root` and
`a` is an ancestor of `parent u`. -/
theorem isAncestor_iff_eq_or_parent (a u : Fin n) :
    T.IsAncestor a u ↔ a = u ∨ (u ≠ T.root ∧ T.IsAncestor a (T.parent u)) := by
  constructor
  · intro ⟨hd, hup⟩
    rcases eq_or_lt_of_le hd with heq | hlt
    · left
      rw [heq, Nat.sub_self] at hup
      simpa [ancestorUp] using hup.symm
    · right
      have hne : u ≠ T.root := by
        intro hr; rw [hr, T.depth_root] at hlt; omega
      have hdp := T.depth_of_ne_root u hne
      refine ⟨hne, by omega, ?_⟩
      have hsub : T.depth u - T.depth a = (T.depth (T.parent u) - T.depth a) + 1 := by omega
      rw [hsub, ancestorUp, Function.iterate_succ_apply] at hup
      exact hup
  · rintro (rfl | ⟨hne, hd, hup⟩)
    · exact T.isAncestor_refl a
    · have hdp := T.depth_of_ne_root u hne
      refine ⟨by omega, ?_⟩
      have hsub : T.depth u - T.depth a = (T.depth (T.parent u) - T.depth a) + 1 := by omega
      rw [hsub, ancestorUp, Function.iterate_succ_apply]
      exact hup

/-- Two ancestors of the same vertex `u` are comparable by `IsAncestor`. -/
theorem isAncestor_total {a b u : Fin n} (ha : T.IsAncestor a u) (hb : T.IsAncestor b u) :
    T.IsAncestor a b ∨ T.IsAncestor b a := by
  rcases le_total (T.depth a) (T.depth b) with hle | hle
  · left
    refine ⟨hle, ?_⟩
    have hsplit : T.depth u - T.depth a = (T.depth b - T.depth a) + (T.depth u - T.depth b) := by
      have := ha.1; have := hb.1; omega
    have h := ha.2
    rw [hsplit, ancestorUp, Function.iterate_add_apply] at h
    change T.ancestorUp (T.depth b - T.depth a) (T.ancestorUp (T.depth u - T.depth b) u) = a at h
    rwa [hb.2] at h
  · right
    refine ⟨hle, ?_⟩
    have hsplit : T.depth u - T.depth b = (T.depth a - T.depth b) + (T.depth u - T.depth a) := by
      have := ha.1; have := hb.1; omega
    have h := hb.2
    rw [hsplit, ancestorUp, Function.iterate_add_apply] at h
    change T.ancestorUp (T.depth a - T.depth b) (T.ancestorUp (T.depth u - T.depth a) u) = b at h
    rwa [ha.2] at h

/-- `IsLCA T u v w` states that `w` is the lowest common ancestor of `u` and `v`. -/
@[expose] def IsLCA (u v w : Fin n) : Prop :=
  T.IsAncestor w u ∧ T.IsAncestor w v ∧
    ∀ a, T.IsAncestor a u → T.IsAncestor a v → T.IsAncestor a w

/-- The lowest common ancestor is unique. -/
theorem isLCA_unique {u v w₁ w₂ : Fin n} (h1 : T.IsLCA u v w₁) (h2 : T.IsLCA u v w₂) :
    w₁ = w₂ :=
  T.isAncestor_antisymm (h2.2.2 w₁ h1.1 h1.2.1) (h1.2.2 w₂ h2.1 h2.2.1)

/-- Auxiliary recursion lifting two equal-depth vertices until they meet at their LCA. -/
@[expose] def lcaLift (T : RootedTree n) : ℕ → Fin n → Fin n → Fin n
  | 0, u, _ => u
  | k + 1, u, v => if u = v then u else T.lcaLift k (T.parent u) (T.parent v)

/-- Lowest common ancestor of `u` and `v` in `T`. -/
@[expose] def lca (u v : Fin n) : Fin n :=
  let d := min (T.depth u) (T.depth v)
  let u' := T.ancestorUp (T.depth u - d) u
  let v' := T.ancestorUp (T.depth v - d) v
  T.lcaLift d u' v'

private theorem isLCA_lcaLift :
    ∀ k (u v : Fin n), T.depth u = k → T.depth v = k → T.IsLCA u v (T.lcaLift k u v) := by
  intro k
  induction k with
  | zero =>
    intro u v hu hv
    have hur : u = T.root := (T.depth_eq_zero_iff u).mp hu
    have hvr : v = T.root := (T.depth_eq_zero_iff v).mp hv
    subst hur; subst hvr
    refine ⟨T.isAncestor_refl _, T.isAncestor_refl _, fun a ha _ => ha⟩
  | succ k ih =>
    intro u v hu hv
    dsimp only [lcaLift]
    split_ifs with heq
    · subst heq
      exact ⟨T.isAncestor_refl _, T.isAncestor_refl _, fun a ha _ => ha⟩
    · have hu_ne : u ≠ T.root := fun hr => by rw [hr, T.depth_root] at hu; omega
      have hv_ne : v ≠ T.root := fun hr => by rw [hr, T.depth_root] at hv; omega
      have hpu : T.depth (T.parent u) = k := by have := T.depth_of_ne_root u hu_ne; omega
      have hpv : T.depth (T.parent v) = k := by have := T.depth_of_ne_root v hv_ne; omega
      obtain ⟨h1, h2, hmax⟩ := ih (T.parent u) (T.parent v) hpu hpv
      refine ⟨(T.isAncestor_iff_eq_or_parent _ u).mpr (Or.inr ⟨hu_ne, h1⟩),
        (T.isAncestor_iff_eq_or_parent _ v).mpr (Or.inr ⟨hv_ne, h2⟩), fun a hau hav => ?_⟩
      rcases (T.isAncestor_iff_eq_or_parent a u).mp hau with rfl | ⟨_, hapu⟩
      · have hle := hav.1
        rw [hu, hv] at hle
        have hup := hav.2
        rw [hu, hv, Nat.sub_self] at hup
        exact absurd (by simpa [ancestorUp] using hup.symm) heq
      · rcases (T.isAncestor_iff_eq_or_parent a v).mp hav with rfl | ⟨_, hapv⟩
        · have hle := hapu.1
          omega
        · exact hmax a hapu hapv

/-- `T.lca u v` satisfies `T.IsLCA u v (T.lca u v)`. -/
theorem isLCA_lca (u v : Fin n) : T.IsLCA u v (T.lca u v) := by
  unfold lca
  set d := min (T.depth u) (T.depth v)
  have hdu_le : d ≤ T.depth u := min_le_left _ _
  have hdv_le : d ≤ T.depth v := min_le_right _ _
  set u' := T.ancestorUp (T.depth u - d) u
  set v' := T.ancestorUp (T.depth v - d) v
  have hdu' : T.depth u' = d := by
    rw [show u' = T.ancestorUp (T.depth u - d) u from rfl,
      T.depth_ancestorUp u (T.depth u - d) (Nat.sub_le _ _)]; omega
  have hdv' : T.depth v' = d := by
    rw [show v' = T.ancestorUp (T.depth v - d) v from rfl,
      T.depth_ancestorUp v (T.depth v - d) (Nat.sub_le _ _)]; omega
  have hu'_anc : T.IsAncestor u' u := ⟨by omega, by
    show T.ancestorUp (T.depth u - T.depth u') u = u'; rw [hdu']⟩
  have hv'_anc : T.IsAncestor v' v := ⟨by omega, by
    show T.ancestorUp (T.depth v - T.depth v') v = v'; rw [hdv']⟩
  obtain ⟨h1, h2, hmax⟩ := T.isLCA_lcaLift d u' v' hdu' hdv'
  refine ⟨T.isAncestor_trans h1 hu'_anc, T.isAncestor_trans h2 hv'_anc, fun a hau hav => ?_⟩
  have hda : T.depth a ≤ d := le_min hau.1 hav.1
  have hau' : T.IsAncestor a u' := by
    rcases T.isAncestor_total hau hu'_anc with h | h
    · exact h
    · have : T.depth a = T.depth u' := le_antisymm (by omega) h.1
      have : a = u' := T.isAncestor_antisymm
        (by
          have hup := h.2
          rw [← this, Nat.sub_self] at hup
          have : u' = a := by simpa [ancestorUp] using hup.symm
          rw [this]; exact T.isAncestor_refl _) h
      rw [this]; exact T.isAncestor_refl _
  have hav' : T.IsAncestor a v' := by
    rcases T.isAncestor_total hav hv'_anc with h | h
    · exact h
    · have : T.depth a = T.depth v' := le_antisymm (by omega) h.1
      have : a = v' := T.isAncestor_antisymm
        (by
          have hup := h.2
          rw [← this, Nat.sub_self] at hup
          have : v' = a := by simpa [ancestorUp] using hup.symm
          rw [this]; exact T.isAncestor_refl _) h
      rw [this]; exact T.isAncestor_refl _
  exact hmax a hau' hav'

/-- Total number of edges in `T` equals `n - 1`. -/
theorem sum_children_length :
    ((List.finRange n).map fun u => (T.children u).length).sum = n - 1 := by
  have hnodup : ((List.finRange n).flatMap T.children).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => T.children_nodup u, ?_⟩
    refine List.Pairwise.imp_of_mem (fun {u v} _ _ hne x hxu hxv => ?_)
      (List.nodup_finRange n)
    have h1 := (T.mem_children_iff u x).mp hxu
    have h2 := (T.mem_children_iff v x).mp hxv
    exact hne (h1.2.symm.trans h2.2)
  have hmem : ∀ v : Fin n, v ∈ (List.finRange n).flatMap T.children ↔ v ≠ T.root := by
    intro v
    simp only [List.mem_flatMap, List.mem_finRange, true_and, T.mem_children_iff]
    exact ⟨fun ⟨_, hne, _⟩ => hne, fun hne => ⟨T.parent v, hne, rfl⟩⟩
  have hperm : ((List.finRange n).flatMap T.children).Perm
      ((List.finRange n).erase T.root) := by
    rw [List.perm_ext_iff_of_nodup hnodup ((List.nodup_finRange n).erase T.root)]
    intro v
    rw [hmem, (List.nodup_finRange n).mem_erase_iff]
    simp
  have hlen := hperm.length_eq
  rw [List.length_flatMap, List.length_erase_of_mem (List.mem_finRange T.root),
    List.length_finRange] at hlen
  exact hlen

/-- Auxiliary fuel-indexed Euler tour of the subtree rooted at `u`. For `fuel ≥ n - T.depth u`,
this computes the exact Euler tour of `u`'s subtree. -/
@[expose] def eulerSubtreeFuel (T : RootedTree n) : ℕ → Fin n → List (Fin n)
  | 0, u => [u]
  | fuel + 1, u => u :: (T.children u).flatMap (fun c => T.eulerSubtreeFuel fuel c ++ [u])

/-- Euler tour of the subtree rooted at `u`. -/
@[expose] def eulerSubtree (u : Fin n) : List (Fin n) :=
  T.eulerSubtreeFuel (n - 1 - T.depth u) u

/-- Fuel independence of `eulerSubtreeFuel` once `fuel ≥ n - 1 - T.depth u`. -/
theorem eulerSubtreeFuel_eq (u : Fin n) :
    ∀ fuel, n - 1 - T.depth u ≤ fuel → T.eulerSubtreeFuel fuel u = T.eulerSubtree u := by
  suffices ∀ d (u : Fin n), n - 1 - T.depth u ≤ d →
      ∀ fuel, n - 1 - T.depth u ≤ fuel → T.eulerSubtreeFuel fuel u = T.eulerSubtree u from
    this (n - 1 - T.depth u) u le_rfl
  intro d
  induction d with
  | zero =>
    intro u hd fuel _
    have hleaf : T.children u = [] := by
      by_contra hne
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
      have hc_ne := ((T.mem_children_iff u c).mp hc).1
      have hc_par := ((T.mem_children_iff u c).mp hc).2
      have hdc : T.depth c = T.depth u + 1 := by rw [T.depth_of_ne_root c hc_ne, hc_par]
      have := T.depth_lt c
      omega
    have h0 : n - 1 - T.depth u = 0 := by omega
    unfold eulerSubtree
    rw [h0]
    cases fuel with
    | zero => rfl
    | succ f => simp [eulerSubtreeFuel, hleaf]
  | succ d ih =>
    intro u hd fuel hle
    have hlt := T.depth_lt u
    by_cases hleaf : T.children u = []
    · unfold eulerSubtree
      cases fuel <;> cases (n - 1 - T.depth u) <;> simp [eulerSubtreeFuel, hleaf]
    · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hleaf
      have hc_ne := ((T.mem_children_iff u c).mp hc).1
      have hc_par := ((T.mem_children_iff u c).mp hc).2
      have hdc : T.depth c = T.depth u + 1 := by rw [T.depth_of_ne_root c hc_ne, hc_par]
      have hclt := T.depth_lt c
      cases fuel with
      | zero => omega
      | succ f =>
        unfold eulerSubtree
        cases hrem : n - 1 - T.depth u with
        | zero => omega
        | succ k =>
          dsimp only [eulerSubtreeFuel]
          congr 1
          refine List.flatMap_congr fun x hx => ?_
          have hx_ne := ((T.mem_children_iff u x).mp hx).1
          have hx_par := ((T.mem_children_iff u x).mp hx).2
          have hdx : T.depth x = T.depth u + 1 := by rw [T.depth_of_ne_root x hx_ne, hx_par]
          rw [ih x (by omega) f (by omega), ih x (by omega) k (by omega)]

/-- Unfolding equation for `eulerSubtree`. -/
theorem eulerSubtree_eq (u : Fin n) :
    T.eulerSubtree u = u :: (T.children u).flatMap (fun c => T.eulerSubtree c ++ [u]) := by
  have hlt := T.depth_lt u
  have h1 := (T.eulerSubtreeFuel_eq u (n - T.depth u) (by omega)).symm
  rw [h1]
  have hpos : ∃ k, n - T.depth u = k + 1 := ⟨n - 1 - T.depth u, by omega⟩
  obtain ⟨k, hk⟩ := hpos
  rw [hk]
  dsimp only [eulerSubtreeFuel]
  congr 1
  refine List.flatMap_congr fun c hc => ?_
  have hc_ne := ((T.mem_children_iff u c).mp hc).1
  have hc_par := ((T.mem_children_iff u c).mp hc).2
  have hdc : T.depth c = T.depth u + 1 := by
    rw [T.depth_of_ne_root c hc_ne, hc_par]
  rw [T.eulerSubtreeFuel_eq c k (by omega)]

/-- The full Euler tour of `T`. -/
@[expose] def eulerTour : List (Fin n) := T.eulerSubtree T.root

/-- The Euler depth array of `T` (padded by `0` out of bounds). -/
@[expose] def eulerDepth (i : ℕ) : ℕ :=
  match T.eulerTour[i]? with
  | some u => T.depth u
  | none => 0

/-- First occurrence index of vertex `u` in `T.eulerTour`. -/
@[expose] def firstOcc (u : Fin n) : ℕ :=
  T.eulerTour.idxOf u

/-- `eulerSubtree u` is nonempty, starting and ending at `u`. -/
theorem eulerSubtree_head_last (u : Fin n) :
    ∃ mid, T.eulerSubtree u = u :: mid ∧ (u :: mid).getLast (List.cons_ne_nil _ _) = u := by
  rw [T.eulerSubtree_eq u]
  refine ⟨_, rfl, ?_⟩
  generalize T.children u = cs
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    have hne : (T.eulerSubtree c ++ (u :: cs.flatMap fun x => T.eulerSubtree x ++ [u])) ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    rw [List.getLast_cons hne, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact ih

/-- Membership in `eulerSubtree u` characterizes the descendants of `u`. -/
theorem mem_eulerSubtree_iff (u x : Fin n) :
    x ∈ T.eulerSubtree u ↔ T.IsAncestor u x := by
  suffices ∀ d (u x : Fin n), n - 1 - T.depth u ≤ d →
      (x ∈ T.eulerSubtree u ↔ T.IsAncestor u x) from
    this (n - 1 - T.depth u) u x le_rfl
  intro d
  induction d with
  | zero =>
    intro u x hd
    rw [T.eulerSubtree_eq u]
    have hleaf : T.children u = [] := by
      by_contra hne
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
      have hc_ne := ((T.mem_children_iff u c).mp hc).1
      have hc_par := ((T.mem_children_iff u c).mp hc).2
      have hdc : T.depth c = T.depth u + 1 := by
        rw [T.depth_of_ne_root c hc_ne, hc_par]
      have := T.depth_lt c
      omega
    rw [hleaf]
    simp only [List.flatMap_nil, List.mem_singleton]
    constructor
    · rintro rfl; exact T.isAncestor_refl x
    · intro hanc
      by_contra hne
      have hgt : T.depth u < T.depth x := by
        rcases eq_or_lt_of_le hanc.1 with heq | hlt
        · have := hanc.2; rw [heq, Nat.sub_self] at this
          exact absurd (by simpa [ancestorUp] using this) hne
        · exact hlt
      have := T.depth_lt x
      omega
  | succ d ih =>
    intro u x hd
    rw [T.eulerSubtree_eq u]
    simp only [List.mem_cons, List.mem_flatMap, List.mem_append, List.not_mem_nil, or_false]
    constructor
    · rintro (hux | ⟨c, hc, hxc | hux⟩)
      · subst hux; exact T.isAncestor_refl x
      · have hc_ne := ((T.mem_children_iff u c).mp hc).1
        have hc_par := ((T.mem_children_iff u c).mp hc).2
        have hdc : T.depth c = T.depth u + 1 := by
          rw [T.depth_of_ne_root c hc_ne, hc_par]
        have hcx : T.IsAncestor c x := (ih c x (by omega)).mp hxc
        have huc : T.IsAncestor u c :=
          (T.isAncestor_iff_eq_or_parent u c).mpr (Or.inr ⟨hc_ne, hc_par ▸ T.isAncestor_refl u⟩)
        exact T.isAncestor_trans huc hcx
      · subst hux; exact T.isAncestor_refl x
    · intro hanc
      by_cases hux : x = u
      · exact Or.inl hux
      · right
        have hgt : T.depth u < T.depth x := by
          rcases eq_or_lt_of_le hanc.1 with heq | hlt
          · have := hanc.2; rw [heq, Nat.sub_self] at this
            exact absurd (by simpa [ancestorUp] using this) hux
          · exact hlt
        set c := T.ancestorUp (T.depth x - (T.depth u + 1)) x
        have hdc : T.depth c = T.depth u + 1 := by
          rw [show c = T.ancestorUp (T.depth x - (T.depth u + 1)) x from rfl,
            T.depth_ancestorUp x (T.depth x - (T.depth u + 1)) (by omega)]
          omega
        have hc_ne : c ≠ T.root := fun hr => by rw [hr, T.depth_root] at hdc; omega
        have hc_par : T.parent c = u := by
          have h1 : T.depth x - T.depth u = (T.depth x - (T.depth u + 1)) + 1 := by omega
          have h2 := hanc.2
          rw [h1, ancestorUp, Function.iterate_succ_apply'] at h2
          exact h2
        have hc_mem : c ∈ T.children u := (T.mem_children_iff u c).mpr ⟨hc_ne, hc_par⟩
        have hcx : T.IsAncestor c x := ⟨by omega, by
          show T.ancestorUp (T.depth x - T.depth c) x = c
          rw [hdc]⟩
        exact ⟨c, hc_mem, Or.inl ((ih c x (by omega)).mpr hcx)⟩

/-- Every vertex appears in `T.eulerTour`. -/
theorem mem_eulerTour (u : Fin n) : u ∈ T.eulerTour :=
  (T.mem_eulerSubtree_iff T.root u).mpr (T.isAncestor_root u)

/-- Subtree vertex count `subtreeSize u` via `Finset.filter`. -/
private def subtreeSize (T : RootedTree n) (u : Fin n) : ℕ :=
  (Finset.univ.filter fun x => T.IsAncestor u x).card

private theorem length_eulerSubtree (u : Fin n) :
    (T.eulerSubtree u).length = 2 * T.subtreeSize u - 1 := by
  suffices ∀ d (u : Fin n), n - 1 - T.depth u ≤ d →
      (T.eulerSubtree u).length = 2 * T.subtreeSize u - 1 from
    this (n - 1 - T.depth u) u le_rfl
  intro d
  induction d with
  | zero =>
    intro u hd
    have hleaf : T.children u = [] := by
      by_contra hne
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
      have hc_ne := ((T.mem_children_iff u c).mp hc).1
      have hc_par := ((T.mem_children_iff u c).mp hc).2
      have hdc : T.depth c = T.depth u + 1 := by
        rw [T.depth_of_ne_root c hc_ne, hc_par]
      have := T.depth_lt c
      omega
    have hsub : T.subtreeSize u = 1 := by
      unfold subtreeSize
      have : (Finset.univ.filter fun x => T.IsAncestor u x) = {u} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          ← T.mem_eulerSubtree_iff]
        rw [T.eulerSubtree_eq u, hleaf]
        simp
      rw [this, Finset.card_singleton]
    rw [T.eulerSubtree_eq u, hleaf, hsub]
    simp
  | succ d ih =>
    intro u hd
    rw [T.eulerSubtree_eq u, List.length_cons, List.length_flatMap]
    have hchild_len : ∀ c ∈ T.children u,
        (T.eulerSubtree c ++ [u]).length = 2 * T.subtreeSize c := by
      intro c hc
      have hc_ne := ((T.mem_children_iff u c).mp hc).1
      have hc_par := ((T.mem_children_iff u c).mp hc).2
      have hdc : T.depth c = T.depth u + 1 := by
        rw [T.depth_of_ne_root c hc_ne, hc_par]
      have hpos : 1 ≤ T.subtreeSize c := by
        unfold subtreeSize
        exact Finset.card_pos.mpr ⟨c, by simp [T.isAncestor_refl]⟩
      rw [List.length_append, List.length_singleton, ih c (by omega)]
      omega
    have hmap : ((T.children u).map fun c => (T.eulerSubtree c ++ [u]).length).sum =
        2 * ((T.children u).map fun c => T.subtreeSize c).sum := by
      rw [List.map_congr_left hchild_len]
      generalize T.children u = cs
      induction cs with
      | nil => simp
      | cons c cs ihc => simp [ihc]; ring
    rw [hmap]
    have hpart : T.subtreeSize u = 1 + ((T.children u).map fun c => T.subtreeSize c).sum := by
      unfold subtreeSize
      have hdisj_union : (Finset.univ.filter fun x => T.IsAncestor u x) =
          insert u ((T.children u).toFinset.biUnion fun c =>
            Finset.univ.filter fun x => T.IsAncestor c x) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_biUnion, List.mem_toFinset, ← T.mem_eulerSubtree_iff]
        rw [T.eulerSubtree_eq u]
        simp only [List.mem_cons, List.mem_flatMap, List.mem_append, List.not_mem_nil, or_false]
        constructor
        · rintro (rfl | ⟨c, hc, hxc | rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨c, hc, hxc⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨c, hc, hxc⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨c, hc, Or.inl hxc⟩
      have hunot : u ∉ (T.children u).toFinset.biUnion fun c =>
          Finset.univ.filter fun x => T.IsAncestor c x := by
        simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ,
          true_and, not_exists, not_and]
        intro c hc hcu
        have hc_ne := ((T.mem_children_iff u c).mp hc).1
        have hc_par := ((T.mem_children_iff u c).mp hc).2
        have hdc : T.depth c = T.depth u + 1 := by
          rw [T.depth_of_ne_root c hc_ne, hc_par]
        have := hcu.1
        omega
      have hpw : Set.PairwiseDisjoint (↑(T.children u).toFinset : Set (Fin n))
          (fun c => Finset.univ.filter fun x => T.IsAncestor c x) := by
        intro c₁ hc₁ c₂ hc₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_coe, List.mem_toFinset] at hc₁ hc₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        have hc1_ne := ((T.mem_children_iff u c₁).mp hc₁).1
        have hc1_par := ((T.mem_children_iff u c₁).mp hc₁).2
        have hc2_ne := ((T.mem_children_iff u c₂).mp hc₂).1
        have hc2_par := ((T.mem_children_iff u c₂).mp hc₂).2
        have hd1 : T.depth c₁ = T.depth u + 1 := by rw [T.depth_of_ne_root c₁ hc1_ne, hc1_par]
        have hd2 : T.depth c₂ = T.depth u + 1 := by rw [T.depth_of_ne_root c₂ hc2_ne, hc2_par]
        rcases T.isAncestor_total hx₁ hx₂ with h | h
        · have hup := h.2
          rw [hd1, hd2, Nat.sub_self] at hup
          exact hne (by simpa [ancestorUp] using hup.symm)
        · have hup := h.2
          rw [hd1, hd2, Nat.sub_self] at hup
          exact hne (by simpa [ancestorUp] using hup)
      rw [hdisj_union, Finset.card_insert_of_notMem hunot, Finset.card_biUnion hpw, Nat.add_comm]
      congr 1
      exact List.sum_toFinset _ (T.children_nodup u)
    rw [hpart]
    omega

/-- **Exact Euler tour length:** `(T.eulerTour).length = 2 * n - 1`. -/
theorem length_eulerTour : T.eulerTour.length = 2 * n - 1 := by
  unfold eulerTour
  rw [T.length_eulerSubtree T.root]
  unfold subtreeSize
  have : (Finset.univ.filter fun x => T.IsAncestor T.root x) = Finset.univ := by
    ext x; simp [T.isAncestor_root]
  rw [this, Finset.card_univ, Fintype.card_fin]

/-- Adjacent entries in a list differ in `T.depth` by `±1`. -/
private def ListPM1 (T : RootedTree n) (l : List (Fin n)) : Prop :=
  ∀ i (hi : i + 1 < l.length),
    T.depth l[i + 1] = T.depth l[i] + 1 ∨ T.depth l[i] = T.depth l[i + 1] + 1

private theorem listPM1_append {l₁ l₂ : List (Fin n)} (h1 : T.ListPM1 l₁) (h2 : T.ListPM1 l₂)
    (hcross : ∀ (hne1 : l₁ ≠ []) (hne2 : l₂ ≠ []),
      T.depth (l₂.head hne2) = T.depth (l₁.getLast hne1) + 1 ∨
      T.depth (l₁.getLast hne1) = T.depth (l₂.head hne2) + 1) :
    T.ListPM1 (l₁ ++ l₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < l₁.length
  · simp only [List.getElem_append_left hlt, List.getElem_append_left (Nat.lt_of_succ_lt hlt)]
    exact h1 i hlt
  · by_cases hi1 : i < l₁.length
    · have hieq : i = l₁.length - 1 := by omega
      have hne1 : l₁ ≠ [] := by intro h; rw [h] at hi1; simp at hi1
      have hne2 : l₂ ≠ [] := by intro h; rw [h] at hi; simp at hi; omega
      have ha : (l₁ ++ l₂)[i]'(by rw [List.length_append]; omega) = l₁.getLast hne1 := by
        rw [List.getElem_append_left hi1, List.getLast_eq_getElem]
        congr 1
      have hb : (l₁ ++ l₂)[i + 1]'(by rw [List.length_append]; omega) = l₂.head hne2 := by
        rw [List.getElem_append_right (by omega), List.head_eq_getElem_zero]
        congr 1
        omega
      rw [ha, hb]
      exact hcross hne1 hne2
    · simp only [List.getElem_append_right (by omega : l₁.length ≤ i),
        List.getElem_append_right (by omega : l₁.length ≤ i + 1)]
      have hsub : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
      simp only [hsub]
      exact h2 (i - l₁.length) (by omega)

private theorem listPM1_eulerSubtree (u : Fin n) : T.ListPM1 (T.eulerSubtree u) := by
  suffices ∀ d (u : Fin n), n - 1 - T.depth u ≤ d → T.ListPM1 (T.eulerSubtree u) from
    this (n - 1 - T.depth u) u le_rfl
  intro d
  induction d with
  | zero =>
    intro u hd
    have hleaf : T.children u = [] := by
      by_contra hne
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
      have hc_ne := ((T.mem_children_iff u c).mp hc).1
      have hc_par := ((T.mem_children_iff u c).mp hc).2
      have hdc : T.depth c = T.depth u + 1 := by rw [T.depth_of_ne_root c hc_ne, hc_par]
      have := T.depth_lt c
      omega
    rw [T.eulerSubtree_eq u, hleaf]
    intro i hi; simp at hi
  | succ d ih =>
    intro u hd
    rw [T.eulerSubtree_eq u]
    have hchildren : ∀ c ∈ T.children u,
        T.ListPM1 (T.eulerSubtree c) ∧ T.depth c = T.depth u + 1 := by
      intro c hc
      have hc_ne := ((T.mem_children_iff u c).mp hc).1
      have hc_par := ((T.mem_children_iff u c).mp hc).2
      have hdc : T.depth c = T.depth u + 1 := by rw [T.depth_of_ne_root c hc_ne, hc_par]
      exact ⟨ih c (by omega), hdc⟩
    have hflat : ∀ cs : List (Fin n),
        (∀ c ∈ cs, T.ListPM1 (T.eulerSubtree c) ∧ T.depth c = T.depth u + 1) →
        T.ListPM1 (u :: cs.flatMap fun c => T.eulerSubtree c ++ [u]) := by
      intro cs
      induction cs with
      | nil => intro _ i hi; simp at hi
      | cons c cs ihc =>
        intro hcs
        obtain ⟨hpm_c, hdc⟩ := hcs c (List.mem_cons_self ..)
        have htail := ihc fun x hx => hcs x (List.mem_cons_of_mem c hx)
        obtain ⟨mid, hce, hclast⟩ := T.eulerSubtree_head_last c
        have h1 : T.ListPM1 ([u] ++ T.eulerSubtree c) := by
          refine T.listPM1_append (fun _ hi => by simp at hi) hpm_c fun _ hne2 => ?_
          rw [List.getLast_singleton]
          have hhd : (T.eulerSubtree c).head hne2 = c := by simp [hce]
          rw [hhd]
          exact Or.inl hdc
        have h2 : T.ListPM1 (([u] ++ T.eulerSubtree c) ++
            (u :: cs.flatMap fun x => T.eulerSubtree x ++ [u])) := by
          refine T.listPM1_append h1 htail fun hne1 _ => ?_
          have hlast : ([u] ++ T.eulerSubtree c).getLast hne1 = c := by
            have hne_c : T.eulerSubtree c ≠ [] := by rw [hce]; exact List.cons_ne_nil _ _
            rw [List.getLast_append_of_ne_nil _ hne_c]
            simpa [hce] using hclast
          rw [hlast, List.head_cons]
          exact Or.inr hdc
        simpa [List.flatMap_cons, List.append_assoc] using h2
    exact hflat (T.children u) hchildren

/-- **Exact `±1` adjacent-depth invariant of the Euler tour.** -/
theorem eulerDepth_pm1 : IsPM1 T.eulerDepth (2 * n - 1) := by
  intro i hi
  have hlen : (T.eulerSubtree T.root).length = 2 * n - 1 := T.length_eulerTour
  have hpm := T.listPM1_eulerSubtree T.root i (by omega)
  have h1 : T.eulerDepth i = T.depth (T.eulerSubtree T.root)[i] := by
    unfold eulerDepth eulerTour
    rw [List.getElem?_eq_getElem (by omega)]
  have h2 : T.eulerDepth (i + 1) = T.depth (T.eulerSubtree T.root)[i + 1] := by
    unfold eulerDepth eulerTour
    rw [List.getElem?_eq_getElem (by omega)]
  rw [h1, h2]
  exact hpm

/-- Any slice of `eulerSubtree w` containing two vertices `u` and `v` whose LCA is `w` contains
only descendants of `w` and contains `w` itself between any occurrence of `u` and any occurrence
of `v`. -/
private theorem eulerSubtree_between_contains {w : Fin n} :
    ∀ {u v : Fin n}, T.IsLCA u v w →
    ∀ {i j : ℕ} (hi : i < (T.eulerSubtree w).length) (hj : j < (T.eulerSubtree w).length),
      (T.eulerSubtree w)[i] = u → (T.eulerSubtree w)[j] = v →
      ∃ k, min i j ≤ k ∧ k ≤ max i j ∧
        ∃ hk : k < (T.eulerSubtree w).length, (T.eulerSubtree w)[k] = w := by
  intro u v hlca i j hi hj hiu hjv
  by_cases huw : u = w
  · refine ⟨i, min_le_left i j, le_max_left i j, hi, hiu.trans huw⟩
  · by_cases hvw : v = w
    · refine ⟨j, min_le_right i j, le_max_right i j, hj, hjv.trans hvw⟩
    · -- `u` and `v` lie in distinct child subtrees `c₁ ≠ c₂` of `w`.
      have hget_eq : ∀ {l : List (Fin n)} {p : ℕ} (hp : p < l.length), l[p] ∈ l :=
        fun hp => List.getElem_mem hp
      have hsub_eq := T.eulerSubtree_eq w
      have hi_pos : 0 < i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        subst hi0
        have : (T.eulerSubtree w)[0] = w := by simp [hsub_eq]
        exact huw (hiu.symm.trans this)
      have hj_pos : 0 < j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        subst hj0
        have : (T.eulerSubtree w)[0] = w := by simp [hsub_eq]
        exact hvw (hjv.symm.trans this)
      -- Split `cs.flatMap (fun c => eulerSubtree c ++ [w])` at the child subtrees
      -- containing `u` and `v`.
      have hflat : ∀ (cs : List (Fin n)),
          cs.Nodup →
          (∀ c ∈ cs, c ∈ T.children w) →
          ∀ {p q : ℕ}
            (hp : p < (cs.flatMap fun c => T.eulerSubtree c ++ [w]).length)
            (hq : q < (cs.flatMap fun c => T.eulerSubtree c ++ [w]).length),
            (cs.flatMap fun c => T.eulerSubtree c ++ [w])[p] = u →
            (cs.flatMap fun c => T.eulerSubtree c ++ [w])[q] = v →
            ∃ k, min p q ≤ k ∧ k ≤ max p q ∧
              ∃ hk : k < (cs.flatMap fun c => T.eulerSubtree c ++ [w]).length,
                (cs.flatMap fun c => T.eulerSubtree c ++ [w])[k] = w := by
        intro cs
        induction cs with
        | nil => intro _ _ p _ hp; simp at hp
        | cons c cs ih =>
          intro hnod hmem p q hp hq hpu hqv
          simp only [List.flatMap_cons] at hp hq hpu hqv ⊢
          set blk := T.eulerSubtree c ++ [w]
          set rest := cs.flatMap fun x => T.eulerSubtree x ++ [w]
          have hblk_pos : 0 < blk.length := by simp [blk]
          have hblk_last : blk[blk.length - 1]'(by omega) = w := by
            simp [blk]
          change p < (blk ++ rest).length at hp
          change q < (blk ++ rest).length at hq
          change (blk ++ rest)[p]'hp = u at hpu
          change (blk ++ rest)[q]'hq = v at hqv
          by_cases hp_in : p < blk.length
          · by_cases hq_in : q < blk.length
            · have hpu' : blk[p]'hp_in = u := by rwa [List.getElem_append_left hp_in] at hpu
              have hqv' : blk[q]'hq_in = v := by rwa [List.getElem_append_left hq_in] at hqv
              have hu_mem : u ∈ T.eulerSubtree c := by
                have hm : u ∈ blk := hpu' ▸ List.getElem_mem hp_in
                simp only [blk, List.mem_append, List.mem_singleton] at hm
                exact hm.resolve_right huw
              have hv_mem : v ∈ T.eulerSubtree c := by
                have hm : v ∈ blk := hqv' ▸ List.getElem_mem hq_in
                simp only [blk, List.mem_append, List.mem_singleton] at hm
                exact hm.resolve_right hvw
              have hcu := (T.mem_eulerSubtree_iff c u).mp hu_mem
              have hcv := (T.mem_eulerSubtree_iff c v).mp hv_mem
              have hcw := hlca.2.2 c hcu hcv
              have hc_ch := hmem c (List.mem_cons_self ..)
              have hc_ne := ((T.mem_children_iff w c).mp hc_ch).1
              have hc_par := ((T.mem_children_iff w c).mp hc_ch).2
              have hdc : T.depth c = T.depth w + 1 := by
                rw [T.depth_of_ne_root c hc_ne, hc_par]
              have := hcw.1
              omega
            · have hk_lt : blk.length - 1 < (blk ++ rest).length := by
                have := List.length_append (as := blk) (bs := rest); omega
              have hmin_eq : min p q = p := min_eq_left (by omega)
              have hmax_eq : max p q = q := max_eq_right (by omega)
              refine ⟨blk.length - 1, by omega, by omega, hk_lt, ?_⟩
              change (blk ++ rest)[blk.length - 1]'hk_lt = w
              rw [List.getElem_append_left (by omega : blk.length - 1 < blk.length)]
              exact hblk_last
          · by_cases hq_in : q < blk.length
            · have hk_lt : blk.length - 1 < (blk ++ rest).length := by
                have := List.length_append (as := blk) (bs := rest); omega
              have hmin_eq : min p q = q := min_eq_right (by omega)
              have hmax_eq : max p q = p := max_eq_left (by omega)
              refine ⟨blk.length - 1, by omega, by omega, hk_lt, ?_⟩
              change (blk ++ rest)[blk.length - 1]'hk_lt = w
              rw [List.getElem_append_left (by omega : blk.length - 1 < blk.length)]
              exact hblk_last
            · rw [List.getElem_append_right (by omega)] at hpu hqv
              obtain ⟨k, hk1, hk2, hkl, hkw⟩ :=
                ih (List.nodup_cons.mp hnod).2
                  (fun x hx => hmem x (List.mem_cons_of_mem c hx))
                  (by have := List.length_append (as := blk) (bs := rest); omega)
                  (by have := List.length_append (as := blk) (bs := rest); omega) hpu hqv
              have hk_lt : blk.length + k < (blk ++ rest).length := by
                have := List.length_append (as := blk) (bs := rest); omega
              have hmin_sub : min p q = blk.length + min (p - blk.length) (q - blk.length) := by
                rcases le_total p q with h | h <;> simp only [min_eq_left, min_eq_right, h,
                  Nat.sub_le_sub_right] <;> omega
              have hmax_sub : max p q = blk.length + max (p - blk.length) (q - blk.length) := by
                rcases le_total p q with h | h <;> simp only [max_eq_left, max_eq_right, h,
                  Nat.sub_le_sub_right] <;> omega
              refine ⟨blk.length + k, by omega, by omega, hk_lt, ?_⟩
              change (blk ++ rest)[blk.length + k]'hk_lt = w
              rw [List.getElem_append_right (by omega : blk.length ≤ blk.length + k)]
              simpa [Nat.add_sub_cancel_left] using hkw
      have hp_lt : i - 1 < ((T.children w).flatMap fun c => T.eulerSubtree c ++ [w]).length := by
        rw [hsub_eq, List.length_cons] at hi; omega
      have hq_lt : j - 1 < ((T.children w).flatMap fun c => T.eulerSubtree c ++ [w]).length := by
        rw [hsub_eq, List.length_cons] at hj; omega
      have hpu : ((T.children w).flatMap fun c => T.eulerSubtree c ++ [w])[i - 1] = u := by
        have hi_eq : i = (i - 1) + 1 := by omega
        have h1 : (T.eulerSubtree w)[i]? = some u := by rw [List.getElem?_eq_getElem hi, hiu]
        rw [hsub_eq, hi_eq, List.getElem?_cons_succ, List.getElem?_eq_getElem hp_lt] at h1
        exact Option.some.inj h1
      have hqv : ((T.children w).flatMap fun c => T.eulerSubtree c ++ [w])[j - 1] = v := by
        have hj_eq : j = (j - 1) + 1 := by omega
        have h1 : (T.eulerSubtree w)[j]? = some v := by rw [List.getElem?_eq_getElem hj, hjv]
        rw [hsub_eq, hj_eq, List.getElem?_cons_succ, List.getElem?_eq_getElem hq_lt] at h1
        exact Option.some.inj h1
      obtain ⟨k, hk1, hk2, hkl, hkw⟩ :=
        hflat (T.children w) (T.children_nodup w) (fun _ h => h) hp_lt hq_lt hpu hqv
      have hk1_lt : k + 1 < (T.eulerSubtree w).length := by
        rw [hsub_eq, List.length_cons]; omega
      refine ⟨k + 1, by omega, by omega, hk1_lt, ?_⟩
      have h1 : (T.eulerSubtree w)[k + 1]? = some w := by
        rw [hsub_eq, List.getElem?_cons_succ, List.getElem?_eq_getElem hkl, hkw]
      rw [List.getElem?_eq_getElem hk1_lt] at h1
      exact Option.some.inj h1

/-- Every vertex `w` owns a contiguous slice `[start, start + (eulerSubtree w).length)` of
`T.eulerTour` containing all and only the occurrences of descendants of `w`. -/
private theorem eulerTour_subtree_slice (w : Fin n) :
    ∃ pre suf : List (Fin n),
      T.eulerTour = pre ++ T.eulerSubtree w ++ suf ∧
      (∀ x ∈ pre, ¬T.IsAncestor w x) ∧
      (∀ x ∈ suf, ¬T.IsAncestor w x) := by
  suffices ∀ d (r w : Fin n), T.depth w - T.depth r ≤ d → T.IsAncestor r w →
      ∃ pre suf : List (Fin n),
        T.eulerSubtree r = pre ++ T.eulerSubtree w ++ suf ∧
        (∀ x ∈ pre, ¬T.IsAncestor w x) ∧
        (∀ x ∈ suf, ¬T.IsAncestor w x) from
    this (T.depth w) T.root w (by rw [T.depth_root]; omega) (T.isAncestor_root w)
  intro d
  induction d with
  | zero =>
    intro r w hd hrw
    have heq : r = w := by
      have := hrw.1
      have hup := hrw.2
      have hsub : T.depth w - T.depth r = 0 := by omega
      rw [hsub] at hup
      simpa [ancestorUp] using hup.symm
    subst heq
    exact ⟨[], [], by simp, by simp, by simp⟩
  | succ d ih =>
    intro r w hd hrw
    by_cases heq : r = w
    · subst heq; exact ⟨[], [], by simp, by simp, by simp⟩
    · have hgt : T.depth r < T.depth w := by
        rcases eq_or_lt_of_le hrw.1 with h | h
        · have hup := hrw.2; rw [h, Nat.sub_self] at hup
          exact absurd (by simpa [ancestorUp] using hup.symm) heq
        · exact h
      set c := T.ancestorUp (T.depth w - (T.depth r + 1)) w
      have hdc : T.depth c = T.depth r + 1 := by
        rw [show c = T.ancestorUp (T.depth w - (T.depth r + 1)) w from rfl,
          T.depth_ancestorUp w (T.depth w - (T.depth r + 1)) (by omega)]
        omega
      have hc_ne : c ≠ T.root := fun hr => by rw [hr, T.depth_root] at hdc; omega
      have hc_par : T.parent c = r := by
        have h1 : T.depth w - T.depth r = (T.depth w - (T.depth r + 1)) + 1 := by omega
        have h2 := hrw.2
        rw [h1, ancestorUp, Function.iterate_succ_apply'] at h2
        exact h2
      have hc_mem : c ∈ T.children r := (T.mem_children_iff r c).mpr ⟨hc_ne, hc_par⟩
      have hcw : T.IsAncestor c w := ⟨by omega, by
        show T.ancestorUp (T.depth w - T.depth c) w = c; rw [hdc]⟩
      obtain ⟨pre_c, suf_c, hsub_c, hpre_c, hsuf_c⟩ := ih c w (by omega) hcw
      obtain ⟨cs₁, cs₂, hcs_eq⟩ := List.append_of_mem hc_mem
      have hnod := T.children_nodup r
      rw [hcs_eq, List.nodup_append] at hnod
      have hc_not1 : ∀ x ∈ cs₁, x ≠ c := fun x hx he => by
        rw [he] at hx; exact hnod.2.2 c hx c (List.mem_cons_self ..) rfl
      have hc_not2 : ∀ x ∈ cs₂, x ≠ c := fun x hx he => by
        rw [he] at hx; exact (List.nodup_cons.mp hnod.2.1).1 hx
      have hdisj_other : ∀ c' ∈ T.children r, c' ≠ c →
          ∀ x ∈ T.eulerSubtree c' ++ [r], ¬T.IsAncestor w x := by
        intro c' hc' hne x hx hwx
        have hc'_ne := ((T.mem_children_iff r c').mp hc').1
        have hc'_par := ((T.mem_children_iff r c').mp hc').2
        have hdc' : T.depth c' = T.depth r + 1 := by rw [T.depth_of_ne_root c' hc'_ne, hc'_par]
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx' | rfl
        · have hc'x := (T.mem_eulerSubtree_iff c' x).mp hx'
          have hcx := T.isAncestor_trans hcw hwx
          rcases T.isAncestor_total hc'x hcx with h | h
          · have hup := h.2; rw [hdc, hdc', Nat.sub_self] at hup
            exact hne (by simpa [ancestorUp] using hup.symm)
          · have hup := h.2; rw [hdc, hdc', Nat.sub_self] at hup
            exact hne (by simpa [ancestorUp] using hup)
        · have := hwx.1; omega
      refine ⟨r :: (cs₁.flatMap (fun c' => T.eulerSubtree c' ++ [r]) ++ pre_c),
        suf_c ++ [r] ++ cs₂.flatMap (fun c' => T.eulerSubtree c' ++ [r]), ?_, ?_, ?_⟩
      · rw [T.eulerSubtree_eq r, hcs_eq]
        simp only [List.flatMap_append, List.flatMap_cons, hsub_c, List.cons_append,
          List.append_assoc]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx1
        · intro hwr; have := hwr.1; omega
        · rcases List.mem_append.mp hx1 with hx2 | hx2
          · obtain ⟨c', hc', hx'⟩ := List.mem_flatMap.mp hx2
            exact hdisj_other c' (hcs_eq ▸ List.mem_append_left _ hc') (hc_not1 c' hc') x hx'
          · exact hpre_c x hx2
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · rcases List.mem_append.mp hx1 with hx' | hxr
          · exact hsuf_c x hx'
          · rw [List.mem_singleton.mp hxr]; intro hwr; have := hwr.1; omega
        · obtain ⟨c', hc', hx'⟩ := List.mem_flatMap.mp hx2
          exact hdisj_other c' (hcs_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem c hc'))
            (hc_not2 c' hc') x hx'

/-- **Exact LCA-to-`±1`-RMQ reduction:** for any `u, v : Fin n` and ANY index `k` achieving the
minimum of `T.eulerDepth` on `[min (firstOcc u) (firstOcc v), max (firstOcc u) (firstOcc v)]`,
`T.eulerTour[k] = T.lca u v`. -/
theorem eulerTour_eq_lca_of_isRMQ (u v : Fin n) {k : ℕ}
    (hk : IsRMQ T.eulerDepth (min (T.firstOcc u) (T.firstOcc v))
      (max (T.firstOcc u) (T.firstOcc v)) k) :
    ∃ hkl : k < T.eulerTour.length, T.eulerTour[k] = T.lca u v := by
  set w := T.lca u v
  have hlca : T.IsLCA u v w := T.isLCA_lca u v
  have hu_lt : T.firstOcc u < T.eulerTour.length :=
    List.idxOf_lt_length_of_mem (T.mem_eulerTour u)
  have hv_lt : T.firstOcc v < T.eulerTour.length :=
    List.idxOf_lt_length_of_mem (T.mem_eulerTour v)
  have hu_get : T.eulerTour[T.firstOcc u] = u := List.getElem_idxOf hu_lt
  have hv_get : T.eulerTour[T.firstOcc v] = v := List.getElem_idxOf hv_lt
  have hkl : k < T.eulerTour.length := by
    have := hk.2.1; omega
  obtain ⟨pre, suf, hslice, hpre, hsuf⟩ := T.eulerTour_subtree_slice w
  have hu_in : pre.length ≤ T.firstOcc u ∧
      T.firstOcc u < pre.length + (T.eulerSubtree w).length := by
    have h1 : ¬T.firstOcc u < pre.length := by
      intro hlt
      have hm : u ∈ pre := by
        have : T.eulerTour[T.firstOcc u] = pre[T.firstOcc u] := by
          simp only [hslice, List.append_assoc, List.getElem_append_left hlt]
        rw [← hu_get, this]; exact List.getElem_mem hlt
      exact hpre u hm hlca.1
    have h2 : T.firstOcc u < pre.length + (T.eulerSubtree w).length := by
      by_contra hge
      have hlen : T.eulerTour.length = pre.length + (T.eulerSubtree w).length + suf.length := by
        rw [hslice, List.length_append, List.length_append]
      have hle_pw : (pre ++ T.eulerSubtree w).length ≤ T.firstOcc u := by
        rw [List.length_append]; omega
      have hm : u ∈ suf := by
        have hget : T.eulerTour[T.firstOcc u] =
            suf[T.firstOcc u - (pre.length + (T.eulerSubtree w).length)]'(by omega) := by
          simp only [hslice, List.getElem_append_right hle_pw, List.length_append]
        rw [← hu_get, hget]
        exact List.getElem_mem _
      exact hsuf u hm hlca.1
    omega
  have hv_in : pre.length ≤ T.firstOcc v ∧
      T.firstOcc v < pre.length + (T.eulerSubtree w).length := by
    have h1 : ¬T.firstOcc v < pre.length := by
      intro hlt
      have hm : v ∈ pre := by
        have : T.eulerTour[T.firstOcc v] = pre[T.firstOcc v] := by
          simp only [hslice, List.append_assoc, List.getElem_append_left hlt]
        rw [← hv_get, this]; exact List.getElem_mem hlt
      exact hpre v hm hlca.2.1
    have h2 : T.firstOcc v < pre.length + (T.eulerSubtree w).length := by
      by_contra hge
      have hlen : T.eulerTour.length = pre.length + (T.eulerSubtree w).length + suf.length := by
        rw [hslice, List.length_append, List.length_append]
      have hle_pw : (pre ++ T.eulerSubtree w).length ≤ T.firstOcc v := by
        rw [List.length_append]; omega
      have hm : v ∈ suf := by
        have hget : T.eulerTour[T.firstOcc v] =
            suf[T.firstOcc v - (pre.length + (T.eulerSubtree w).length)]'(by omega) := by
          simp only [hslice, List.getElem_append_right hle_pw, List.length_append]
        rw [← hv_get, hget]
        exact List.getElem_mem _
      exact hsuf v hm hlca.2.1
    omega
  have hi_sub : T.firstOcc u - pre.length < (T.eulerSubtree w).length := by omega
  have hj_sub : T.firstOcc v - pre.length < (T.eulerSubtree w).length := by omega
  have hget_sub : ∀ (p : ℕ) (hp1 : pre.length ≤ p)
      (hp2 : p < pre.length + (T.eulerSubtree w).length),
      T.eulerTour[p]'(by rw [hslice, List.length_append, List.length_append]; omega) =
        (T.eulerSubtree w)[p - pre.length]'(by omega) := by
    intro p hp1 hp2
    have hlt_pw : p < (pre ++ T.eulerSubtree w).length := by rw [List.length_append]; omega
    simp only [hslice, List.getElem_append_left hlt_pw, List.getElem_append_right hp1]
  have hiu_sub : (T.eulerSubtree w)[T.firstOcc u - pre.length]'hi_sub = u := by
    rw [← hget_sub (T.firstOcc u) hu_in.1 hu_in.2, hu_get]
  have hjv_sub : (T.eulerSubtree w)[T.firstOcc v - pre.length]'hj_sub = v := by
    rw [← hget_sub (T.firstOcc v) hv_in.1 hv_in.2, hv_get]
  obtain ⟨kw, hkw1, hkw2, hkw_lt, hkw_eq⟩ :=
    T.eulerSubtree_between_contains hlca hi_sub hj_sub hiu_sub hjv_sub
  have hk_in : pre.length ≤ k ∧ k < pre.length + (T.eulerSubtree w).length := by
    have := hk.1; have := hk.2.1; omega
  have hxk_mem : T.eulerTour[k] ∈ T.eulerSubtree w := by
    rw [hget_sub k hk_in.1 hk_in.2]
    exact List.getElem_mem _
  have hxk_anc : T.IsAncestor w T.eulerTour[k] := (T.mem_eulerSubtree_iff w _).mp hxk_mem
  have hdk_le : T.depth T.eulerTour[k] ≤ T.depth w := by
    have hkw_range1 : min (T.firstOcc u) (T.firstOcc v) ≤ pre.length + kw := by omega
    have hkw_range2 : pre.length + kw ≤ max (T.firstOcc u) (T.firstOcc v) := by omega
    have hle := hk.2.2 (pre.length + kw) hkw_range1 hkw_range2
    have h1 : T.eulerDepth k = T.depth T.eulerTour[k] := by
      unfold eulerDepth; rw [List.getElem?_eq_getElem hkl]
    have h2 : T.eulerDepth (pre.length + kw) = T.depth w := by
      unfold eulerDepth
      have hlt' : pre.length + kw < T.eulerTour.length := by
        rw [hslice, List.length_append, List.length_append]; omega
      rw [List.getElem?_eq_getElem hlt', hget_sub (pre.length + kw) (by omega) (by omega)]
      simp only [Nat.add_sub_cancel_left, hkw_eq]
    omega
  have hdeq : T.depth T.eulerTour[k] = T.depth w := le_antisymm hdk_le hxk_anc.1
  refine ⟨hkl, ?_⟩
  have hup := hxk_anc.2
  rw [hdeq, Nat.sub_self] at hup
  simpa [ancestorUp] using hup

/-- Remaining Euler tour suffix to be emitted by an iterative DFS stack of
`(vertex, remainingChildren)` frames. Used to prove equivalence between the Word-RAM iterative
DFS and `T.eulerTour`. -/
@[expose] def eulerRem (T : RootedTree n) : List (Fin n × List (Fin n)) → List (Fin n)
  | [] => []
  | [(u, cs)] => cs.flatMap fun c => T.eulerSubtree c ++ [u]
  | (u, cs) :: (p, ps) :: rest =>
      (cs.flatMap fun c => T.eulerSubtree c ++ [u]) ++ [p] ++ T.eulerRem ((p, ps) :: rest)

/-- Initial stack equation: emitting `T.root` followed by `T.eulerRem [(T.root, T.children T.root)]`
equals `T.eulerTour`. -/
theorem eulerRem_init : T.root :: T.eulerRem [(T.root, T.children T.root)] = T.eulerTour := by
  unfold eulerTour
  rw [T.eulerSubtree_eq T.root]
  rfl

/-- Descent transition of `eulerRem`: pushing child `c` onto the stack peels `c` off `eulerRem`. -/
theorem eulerRem_push (u c : Fin n) (cs : List (Fin n)) (rest : List (Fin n × List (Fin n))) :
    T.eulerRem ((u, c :: cs) :: rest) =
      c :: T.eulerRem ((c, T.children c) :: (u, cs) :: rest) := by
  cases rest with
  | nil =>
    simp only [eulerRem, List.flatMap_cons, T.eulerSubtree_eq c, List.cons_append,
      List.append_assoc]
  | cons hd tl =>
    simp only [eulerRem, List.flatMap_cons, T.eulerSubtree_eq c, List.cons_append,
      List.append_assoc]

/-- Pop transition of `eulerRem` when returning to parent `p`. -/
theorem eulerRem_pop (u p : Fin n) (ps : List (Fin n)) (rest : List (Fin n × List (Fin n))) :
    T.eulerRem ((u, []) :: (p, ps) :: rest) = p :: T.eulerRem ((p, ps) :: rest) := by
  simp [eulerRem]

/-- Termination equation of `eulerRem` at the root. -/
theorem eulerRem_done (u : Fin n) : T.eulerRem [(u, [])] = [] := by
  simp [eulerRem]

/-- CSR cumulative child offset for `T`. -/
@[expose] def childOffset (u : ℕ) : ℕ :=
  (((List.finRange n).take u).map fun x => (T.children x).length).sum

/-- Flat CSR child array for `T`. -/
@[expose] def flatChildren : List (Fin n) :=
  (List.finRange n).flatMap T.children

/-- Length of `T.flatChildren` is `n - 1`. -/
theorem length_flatChildren : T.flatChildren.length = n - 1 := by
  rw [flatChildren, List.length_flatMap]
  exact T.sum_children_length

/-- `childOffset 0 = 0`. -/
theorem childOffset_zero : T.childOffset 0 = 0 := by simp [childOffset]

/-- `childOffset (u + 1) = childOffset u + (children u).length`. -/
theorem childOffset_succ {u : ℕ} (hu : u < n) :
    T.childOffset (u + 1) = T.childOffset u + (T.children ⟨u, hu⟩).length := by
  have hl : u < (List.finRange n).length := by simpa using hu
  simp [childOffset, List.take_add_one, List.getElem?_eq_getElem hl]

/-- `childOffset n = n - 1`. -/
theorem childOffset_n : T.childOffset n = n - 1 := by
  rw [childOffset, List.take_of_length_le (by simp)]
  exact T.sum_children_length

/-- `childOffset` is monotone. -/
theorem childOffset_mono {u v : ℕ} (h : u ≤ v) : T.childOffset u ≤ T.childOffset v :=
  ((List.take_sublist_take_left h).map _).sum_le_sum fun _ _ => Nat.zero_le _

/-- Reading entry `childOffset u + i` of `flatChildren` returns `(T.children u)[i]`. -/
theorem flatChildren_getElem (u : Fin n) {i : ℕ} (hi : i < (T.children u).length) :
    ∃ hlt : T.childOffset u.val + i < T.flatChildren.length,
      T.flatChildren[T.childOffset u.val + i] = (T.children u)[i] := by
  have hu : u.val < (List.finRange n).length := by simp
  have hsplit : T.flatChildren =
      ((List.finRange n).take u.val).flatMap T.children ++
      (T.children u ++ ((List.finRange n).drop (u.val + 1)).flatMap T.children) := by
    unfold flatChildren
    conv_lhs => rw [← List.take_append_drop u.val (List.finRange n),
      List.drop_eq_getElem_cons hu]
    simp [List.flatMap_append]
  have hoff : T.childOffset u.val = (((List.finRange n).take u.val).flatMap T.children).length := by
    simp [childOffset, List.length_flatMap]
  have hlt : T.childOffset u.val + i < T.flatChildren.length := by
    rw [hsplit, List.length_append, List.length_append, ← hoff]
    omega
  refine ⟨hlt, ?_⟩
  simp only [hsplit, hoff, List.getElem_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem_append_left hi]

end RootedTree

/-! ## Section 4: Linear-Time Monotonic-Stack Cartesian Tree & RMQ-to-LCA Reduction -/

/-- State of the linear-time right-spine monotonic-stack Cartesian tree construction on `Fin n`.
`stack` stores the current right spine from deepest (head/top) to root (last). -/
structure CartesianState (n : ℕ) where
  /-- Left child pointer (`none` if absent). -/
  left : Fin n → Option (Fin n)
  /-- Right child pointer (`none` if absent). -/
  right : Fin n → Option (Fin n)
  /-- Parent pointer (`none` for the current root and unprocessed vertices). -/
  parent : Fin n → Option (Fin n)
  /-- Left endpoint of the BST interval `[lo u, hi u)` owned by `u`. -/
  lo : Fin n → ℕ
  /-- Right endpoint (exclusive) of the BST interval `[lo u, hi u)` owned by `u`. -/
  hi : Fin n → ℕ
  /-- Current right spine, with top of stack at the head. -/
  stack : List (Fin n)

/-- Pop elements from `stack` while `A i < A top`, returning `(lastPopped, remainingStack)`. -/
@[expose] def popWhileGt {n : ℕ} (A : Fin n → ℕ) (i : Fin n) :
    List (Fin n) → Option (Fin n) → Option (Fin n) × List (Fin n)
  | [], last => (last, [])
  | top :: rest, last =>
    if A i < A top then popWhileGt A i rest (some top) else (last, top :: rest)

/-- One outer iteration of the monotonic-stack Cartesian tree builder at index `i`. -/
@[expose] def cartesianStep {n : ℕ} (A : Fin n → ℕ) (st : CartesianState n) (i : Fin n) :
    CartesianState n :=
  let (last, rem) := popWhileGt A i st.stack none
  let left' := Function.update st.left i last
  let right' := match rem with
    | [] => st.right
    | p :: _ => Function.update st.right p (some i)
  let parent1 := match rem with
    | [] => Function.update st.parent i none
    | p :: _ => Function.update st.parent i (some p)
  let parent' := match last with
    | none => parent1
    | some c => Function.update parent1 c (some i)
  let lo_i := match last with
    | none => i.val
    | some c => st.lo c
  let lo' := Function.update st.lo i lo_i
  let hi' := fun u =>
    if u = i then i.val + 1
    else if u ∈ rem then i.val + 1
    else st.hi u
  ⟨left', right', parent', lo', hi', i :: rem⟩

/-- Initial empty Cartesian tree state before processing any index. -/
@[expose] def cartesianInit (n : ℕ) : CartesianState n :=
  ⟨fun _ => none, fun _ => none, fun _ => none, fun u => u.val, fun u => u.val + 1, []⟩

/-- Run `cartesianStep` sequentially on indices `0, 1, ..., k - 1`. -/
@[expose] def cartesianRun {n : ℕ} (A : Fin n → ℕ) : ∀ k ≤ n, CartesianState n
  | 0, _ => cartesianInit n
  | k + 1, hk => cartesianStep A (cartesianRun A k (Nat.le_of_succ_le hk)) ⟨k, hk⟩

/-- Structural invariant of `CartesianState` after processing prefix `[0, k)`. -/
private structure CartesianInv {n : ℕ} (A : Fin n → ℕ) (k : ℕ) (st : CartesianState n) : Prop where
  /-- Every stack element lies in `[0, k)`. -/
  stack_lt : ∀ u ∈ st.stack, u.val < k
  /-- If `k > 0`, the stack is nonempty. -/
  stack_ne : 0 < k → st.stack ≠ []
  /-- Stack indices strictly decrease from top (head) to bottom (root). -/
  stack_sorted : st.stack.Pairwise (fun a b => b.val < a.val)
  /-- Stack values are non-increasing from top to bottom (i.e., increasing along root-to-top). -/
  stack_val : st.stack.Pairwise (fun a b => A b ≤ A a)
  /-- Stack parent/right-child spine links. -/
  stack_links : ∀ j (hj : j + 1 < st.stack.length),
    st.parent st.stack[j] = some st.stack[j + 1] ∧
    st.right st.stack[j + 1] = some st.stack[j]
  /-- Top of stack has no right child. -/
  stack_head_right : ∀ hne : st.stack ≠ [], st.right (st.stack.head hne) = none
  /-- Bottom of stack has no parent. -/
  stack_last_parent : ∀ hne : st.stack ≠ [], st.parent (st.stack.getLast hne) = none
  /-- Every processed node `u < k` has a valid interval `[lo u, hi u) ⊆ [0, k)` containing `u`. -/
  interval_valid : ∀ u : Fin n, u.val < k → st.lo u ≤ u.val ∧ u.val < st.hi u ∧ st.hi u ≤ k
  /-- A processed node lies on the stack iff its right endpoint equals `k`. -/
  mem_stack_iff : ∀ u : Fin n, u.val < k → (u ∈ st.stack ↔ st.hi u = k)
  /-- Left-child interval and parent link for processed nodes. -/
  left_inv : ∀ u : Fin n, u.val < k →
    match st.left u with
    | none => st.lo u = u.val
    | some l => l.val < u.val ∧ st.parent l = some u ∧ st.lo l = st.lo u ∧ st.hi l = u.val
  /-- Right-child interval and parent link for processed nodes. -/
  right_inv : ∀ u : Fin n, u.val < k →
    match st.right u with
    | none => st.hi u = u.val + 1
    | some r => u.val < r.val ∧ r.val < k ∧ st.parent r = some u ∧
        st.lo r = u.val + 1 ∧ st.hi r = st.hi u
  /-- Every processed node with `parent u = some p` is a child of `p` with `A p ≤ A u`. -/
  parent_inv : ∀ u : Fin n, u.val < k →
    match st.parent u with
    | none => ∃ hne : st.stack ≠ [], u = st.stack.getLast hne
    | some p => p.val < k ∧ A p ≤ A u ∧ (st.left p = some u ∨ st.right p = some u)
  /-- Unprocessed nodes have `none` links. -/
  unproc : ∀ u : Fin n, k ≤ u.val → st.left u = none ∧ st.right u = none ∧ st.parent u = none

private theorem popWhileGt_spec {n : ℕ} (A : Fin n → ℕ) (i : Fin n) :
    ∀ (stk : List (Fin n)) (acc : Option (Fin n)),
      ∃ popped : List (Fin n),
        stk = popped ++ (popWhileGt A i stk acc).2 ∧
        (∀ x ∈ popped, A i < A x) ∧
        (match (popWhileGt A i stk acc).2 with
         | [] => True
         | p :: _ => A p ≤ A i) ∧
        (popWhileGt A i stk acc).1 =
          match popped.getLast? with
          | none => acc
          | some c => some c := by
  intro stk
  induction stk with
  | nil =>
    intro acc
    exact ⟨[], rfl, by simp, trivial, by simp [popWhileGt]⟩
  | cons top rest ih =>
    intro acc
    dsimp only [popWhileGt]
    split_ifs with hlt
    · obtain ⟨popped, hsplit, hall, hrem, hlast⟩ := ih (some top)
      refine ⟨top :: popped, congrArg (top :: ·) hsplit, ?_, hrem, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hlt
        · exact hall x hx'
      · rw [hlast]
        cases popped with
        | nil => rfl
        | cons x xs =>
          simp only [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)]
    · exact ⟨[], rfl, by simp, Nat.le_of_not_lt hlt, rfl⟩

private theorem cartesianInv_init {n : ℕ} (A : Fin n → ℕ) :
    CartesianInv A 0 (cartesianInit n) where
  stack_lt _ h := by simp [cartesianInit] at h
  stack_ne h := by omega
  stack_sorted := List.Pairwise.nil
  stack_val := List.Pairwise.nil
  stack_links _ hj := by simp [cartesianInit] at hj
  stack_head_right hne := absurd rfl hne
  stack_last_parent hne := absurd rfl hne
  interval_valid _ hu := by omega
  mem_stack_iff _ hu := by omega
  left_inv _ hu := by omega
  right_inv _ hu := by omega
  parent_inv _ hu := by omega
  unproc _ _ := ⟨rfl, rfl, rfl⟩

private theorem cartesianInv_step {n : ℕ} (A : Fin n → ℕ) {k : ℕ} (hk : k < n)
    {st : CartesianState n} (hinv : CartesianInv A k st) :
    CartesianInv A (k + 1) (cartesianStep A st ⟨k, hk⟩) := by
  set i : Fin n := ⟨k, hk⟩
  obtain ⟨popped, hstk_eq, hpop_gt, hrem_le, hlast_eq⟩ := popWhileGt_spec A i st.stack none
  rcases hpair : popWhileGt A i st.stack none with ⟨last, rem⟩
  rw [hpair] at hstk_eq hrem_le hlast_eq
  dsimp only at hstk_eq hrem_le hlast_eq
  have hrem_sub : ∀ x ∈ rem, x ∈ st.stack := fun x hx => hstk_eq ▸ List.mem_append_right _ hx
  have hpop_sub : ∀ x ∈ popped, x ∈ st.stack := fun x hx => hstk_eq ▸ List.mem_append_left _ hx
  have hnod_stk : st.stack.Nodup :=
    hinv.stack_sorted.imp fun h => Fin.ne_of_gt h
  have hdisj : ∀ x ∈ popped, x ∉ rem := by
    rw [hstk_eq, List.nodup_append] at hnod_stk
    exact fun x hx hxr => hnod_stk.2.2 x hx x hxr rfl
  have hlast_none : last = none →
      popped = [] ∧ (rem = [] → k = 0) ∧
        (∀ p ps, rem = p :: ps → st.right p = none ∧ st.hi p = k) := by
    intro hln
    have hpop : popped = [] := by
      by_contra hne_pop
      rw [hln, List.getLast?_eq_some_getLast hne_pop] at hlast_eq
      cases hlast_eq
    refine ⟨hpop, ?_, ?_⟩
    · intro hrem
      by_contra hk0
      have hne := hinv.stack_ne (by omega)
      rw [hstk_eq, hpop, hrem] at hne
      exact hne rfl
    · intro p ps hrem
      have hstk_p : st.stack = p :: ps := by rw [hstk_eq, hpop, hrem, List.nil_append]
      have hne : st.stack ≠ [] := by rw [hstk_p]; exact List.cons_ne_nil _ _
      have hhd : st.stack.head hne = p := by simp [hstk_p]
      have hrp := hinv.stack_head_right hne
      rw [hhd] at hrp
      have hhip := (hinv.mem_stack_iff p (hinv.stack_lt p (hstk_p ▸ List.mem_cons_self ..))).mp
        (hstk_p ▸ List.mem_cons_self ..)
      exact ⟨hrp, hhip⟩
  have hlast_some : ∀ c, last = some c →
      c ∈ popped ∧ A i < A c ∧ st.hi c = k ∧
        (rem = [] → st.parent c = none ∧ st.lo c = 0) ∧
        (∀ p ps, rem = p :: ps →
          st.parent c = some p ∧ st.right p = some c ∧ st.lo c = p.val + 1) := by
    intro c hls
    have hne_pop : popped ≠ [] := by
      intro hpop; rw [hls, hpop] at hlast_eq; cases hlast_eq
    have hc_eq : c = popped.getLast hne_pop := by
      rw [hls, List.getLast?_eq_some_getLast hne_pop] at hlast_eq
      exact Option.some.inj hlast_eq
    have hc_mem : c ∈ popped := hc_eq ▸ List.getLast_mem hne_pop
    have hc_stk : c ∈ st.stack := hpop_sub c hc_mem
    have hc_lt : c.val < k := hinv.stack_lt c hc_stk
    have hhic : st.hi c = k := (hinv.mem_stack_iff c hc_lt).mp hc_stk
    refine ⟨hc_mem, hpop_gt c hc_mem, hhic, ?_, ?_⟩
    · intro hrem
      have hstk_p : st.stack = popped := by rw [hstk_eq, hrem, List.append_nil]
      have hne_stk : st.stack ≠ [] := by rw [hstk_p]; exact hne_pop
      have hlast_stk : st.stack.getLast hne_stk = c := by rw [hc_eq]; simp [hstk_p]
      have hpc : st.parent c = none := hlast_stk ▸ hinv.stack_last_parent hne_stk
      have hlo0 : st.lo c = 0 := by
        by_contra hpos
        have h0_lt : 0 < k := by omega
        let z : Fin n := ⟨0, by omega⟩
        have hup : ∀ (fuel : ℕ) (v : Fin n), v.val < k → st.lo v = 0 →
            k - (st.hi v - st.lo v) ≤ fuel → st.lo c = 0 := by
          intro fuel
          induction fuel with
          | zero =>
            intro v hv hlov hgap
            have hhi := (hinv.interval_valid v hv).2.2
            have hvp := hinv.parent_inv v hv
            cases hpar : st.parent v with
            | none =>
              rw [hpar] at hvp
              obtain ⟨_, hv_last⟩ := hvp
              exact (hv_last.trans hlast_stk) ▸ hlov
            | some p =>
              rw [hpar] at hvp
              obtain ⟨hp_lt, _, hchild⟩ := hvp
              have hp_iv := hinv.interval_valid p hp_lt
              rcases hchild with hL | hR
              · have hli := hinv.left_inv p hp_lt; rw [hL] at hli; omega
              · have hri := hinv.right_inv p hp_lt; rw [hR] at hri; omega
          | succ fuel ihf =>
            intro v hv hlov hgap
            have hvp := hinv.parent_inv v hv
            cases hpar : st.parent v with
            | none =>
              rw [hpar] at hvp
              obtain ⟨_, hv_last⟩ := hvp
              exact (hv_last.trans hlast_stk) ▸ hlov
            | some p =>
              rw [hpar] at hvp
              obtain ⟨hp_lt, _, hchild⟩ := hvp
              have hp_iv := hinv.interval_valid p hp_lt
              rcases hchild with hL | hR
              · have hli := hinv.left_inv p hp_lt; rw [hL] at hli
                exact ihf p hp_lt (by omega) (by omega)
              · have hri := hinv.right_inv p hp_lt; rw [hR] at hri; omega
        have hz_iv : st.lo z ≤ 0 ∧ 0 < st.hi z ∧ st.hi z ≤ k := hinv.interval_valid z h0_lt
        exact hpos (hup k z h0_lt (by omega) (by omega))
      exact ⟨hpc, hlo0⟩
    · intro p ps hrem
      have hpop_pos : 0 < popped.length := List.length_pos_of_ne_nil hne_pop
      have hidx_c : popped.length - 1 < popped.length := by omega
      have hidx_p : popped.length - 1 + 1 < st.stack.length := by
        rw [hstk_eq, hrem, List.length_append, List.length_cons]; omega
      have hget_c : st.stack[popped.length - 1] = c := by
        simp only [hstk_eq, List.getElem_append_left hidx_c]
        rw [hc_eq]; exact (List.getLast_eq_getElem hne_pop).symm
      have hget_p : st.stack[popped.length - 1 + 1] = p := by
        have heq_len : popped.length - 1 + 1 = popped.length := by omega
        simp only [hstk_eq, hrem, heq_len, List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_cons_zero]
      obtain ⟨hpc, hrp⟩ := hinv.stack_links (popped.length - 1) hidx_p
      rw [hget_c, hget_p] at hpc hrp
      have hp_lt : p.val < k :=
        hinv.stack_lt p (hrem_sub p (by rw [hrem]; exact List.mem_cons_self ..))
      have hri := hinv.right_inv p hp_lt
      rw [hrp] at hri
      exact ⟨hpc, hrp, hri.2.2.2.1⟩
  have hrem_lt : ∀ x ∈ rem, x.val < k := fun x hx => hinv.stack_lt x (hrem_sub x hx)
  have hrem_ne_i : ∀ x ∈ rem, x ≠ i := fun x hx he => by
    have := hrem_lt x hx; subst he; simp [i] at this
  have hrem_sorted : rem.Pairwise (fun a b => b.val < a.val) := by
    have := hinv.stack_sorted; rw [hstk_eq, List.pairwise_append] at this; exact this.2.1
  have hrem_val : rem.Pairwise (fun a b => A b ≤ A a) := by
    have := hinv.stack_val; rw [hstk_eq, List.pairwise_append] at this; exact this.2.1
  have hhead_le : ∀ x ∈ rem, A x ≤ A i := by
    cases hrem : rem with
    | nil => simp
    | cons p ps =>
      rw [hrem] at hrem_le hrem_val
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxp
      · exact hrem_le
      · exact le_trans ((List.pairwise_cons.mp hrem_val).1 x hxp) hrem_le
  set st' := cartesianStep A st i
  have hst'_left : ∀ u, st'.left u = Function.update st.left i last u := fun u => by
    simp [st', cartesianStep, hpair]
  have hst'_right_nil : rem = [] → ∀ u, st'.right u = st.right u := fun hrem u => by
    simp [st', cartesianStep, hpair, hrem]
  have hst'_right_cons : ∀ p ps, rem = p :: ps →
      ∀ u, st'.right u = Function.update st.right p (some i) u := fun p ps hrem u => by
    simp [st', cartesianStep, hpair, hrem]
  have hst'_parent_i : st'.parent i = rem.head? := by
    have hstep : st'.parent i =
        (match last with
         | none => match rem with
             | [] => Function.update st.parent i none
             | p :: _ => Function.update st.parent i (some p)
         | some c => Function.update
             (match rem with
              | [] => Function.update st.parent i none
              | p :: _ => Function.update st.parent i (some p)) c (some i)) i := by
      simp [st', cartesianStep, hpair]
    rw [hstep]
    cases hlast : last with
    | none => cases hrem : rem <;> simp
    | some c =>
      have hci : i ≠ c := fun he => by
        have := hinv.stack_lt c (hpop_sub c (hlast_some c hlast).1); subst he; simp [i] at this
      dsimp only
      rw [Function.update_of_ne hci]
      cases hrem : rem <;> simp
  have hst'_parent_last : ∀ c, last = some c → st'.parent c = some i := fun c hlast => by
    simp [st', cartesianStep, hpair, hlast]
  have hst'_parent_other : ∀ u, u ≠ i → last ≠ some u → st'.parent u = st.parent u := by
    intro u hui huc
    have hstep : st'.parent u =
        (match last with
         | none => match rem with
             | [] => Function.update st.parent i none
             | p :: _ => Function.update st.parent i (some p)
         | some c => Function.update
             (match rem with
              | [] => Function.update st.parent i none
              | p :: _ => Function.update st.parent i (some p)) c (some i)) u := by
      simp [st', cartesianStep, hpair]
    rw [hstep]
    cases hlast : last with
    | none => cases hrem : rem <;> exact Function.update_of_ne hui _ _
    | some c =>
      have hne_c : u ≠ c := fun he => huc (by rw [hlast, he])
      dsimp only
      rw [Function.update_of_ne hne_c]
      cases hrem : rem <;> exact Function.update_of_ne hui _ _
  have hst'_lo : ∀ u, st'.lo u =
      Function.update st.lo i (last.elim k st.lo) u := fun u => by
    cases hlast : last <;> simp [st', cartesianStep, hpair, hlast, i]
  have hst'_hi : ∀ u, st'.hi u =
      if u = i then k + 1 else if u ∈ rem then k + 1 else st.hi u := fun u => by
    simp [st', cartesianStep, hpair, i]
  have hst'_stack : st'.stack = i :: rem := by
    simp [st', cartesianStep, hpair]
  refine
    { stack_lt := fun u hu => by
        rw [hst'_stack] at hu
        rcases List.mem_cons.mp hu with rfl | hur
        · exact Nat.lt_succ_self k
        · exact Nat.lt_succ_of_lt (hrem_lt u hur)
      stack_ne := fun _ => by rw [hst'_stack]; exact List.cons_ne_nil _ _
      stack_sorted := by
        rw [hst'_stack]
        exact List.pairwise_cons.mpr ⟨fun b hb => hrem_lt b hb, hrem_sorted⟩
      stack_val := by
        rw [hst'_stack]
        exact List.pairwise_cons.mpr ⟨hhead_le, hrem_val⟩
      stack_links := fun j hj => ?_
      stack_head_right := fun hne => ?_
      stack_last_parent := fun hne => ?_
      interval_valid := fun u hu => ?_
      mem_stack_iff := fun u hu => ?_
      left_inv := fun u hu => ?_
      right_inv := fun u hu => ?_
      parent_inv := fun u hu => ?_
      unproc := fun u hu => ?_ }
  · -- stack_links
    cases hrem : rem with
    | nil =>
      rw [hst'_stack, hrem] at hj; simp at hj
    | cons p ps =>
      have hst_get : ∀ m (hm : m < st'.stack.length),
          st'.stack[m]'hm = (i :: p :: ps)[m]'(by rwa [hst'_stack, hrem] at hm) := fun m hm => by
        simp [hst'_stack, hrem]
      rw [hst_get j (by omega), hst_get (j + 1) hj]
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact ⟨by rw [hst'_parent_i, hrem]; rfl, by rw [hst'_right_cons p ps hrem]; simp⟩
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hj_rem : j + 1 < rem.length := by rw [hst'_stack] at hj; simpa using hj
        have hj_stk : popped.length + j + 1 < st.stack.length := by
          rw [hstk_eq, List.length_append]; omega
        obtain ⟨hpar_old, hrig_old⟩ := hinv.stack_links (popped.length + j) hj_stk
        have hget1 : st.stack[popped.length + j] = (p :: ps)[j]'(by rw [← hrem]; omega) := by
          simp [hstk_eq, hrem, List.getElem_append_right]
        have hget2 : st.stack[popped.length + j + 1] =
            (p :: ps)[j + 1]'(by rw [← hrem]; exact hj_rem) := by
          have : popped.length + j + 1 = popped.length + (j + 1) := by omega
          simp [hstk_eq, hrem, this, List.getElem_append_right]
        rw [hget1, hget2] at hpar_old hrig_old
        have hj_pps : j < (p :: ps).length := by rw [← hrem]; omega
        have hmem_j : (p :: ps)[j]'hj_pps ∈ rem := by
          let x := (p :: ps)[j]'hj_pps
          have hm : x ∈ p :: ps := List.getElem_mem hj_pps
          change x ∈ rem
          rwa [hrem]
        have hne1 : (p :: ps)[j]'hj_pps ≠ i := hrem_ne_i _ hmem_j
        have hnot_last : last ≠ some ((p :: ps)[j]'hj_pps) := fun hls =>
          hdisj _ (hlast_some _ hls).1 hmem_j
        have hj_ps : j < ps.length := by rw [hrem] at hj_rem; simpa using hj_rem
        have hne2 : ps[j]'hj_ps ≠ p := by
          have hps : (p :: ps).Pairwise (fun a b => b.val < a.val) := by rwa [← hrem]
          exact Fin.ne_of_lt ((List.pairwise_cons.mp hps).1 _ (List.getElem_mem hj_ps))
        constructor
        · rw [hst'_parent_other _ hne1 hnot_last]; exact hpar_old
        · rw [hst'_right_cons p ps hrem, Function.update_of_ne hne2]; exact hrig_old
  · -- stack_head_right
    have hhd : st'.stack.head hne = i := by simp [hst'_stack]
    rw [hhd]
    have hri_none := (hinv.unproc i le_rfl).2.1
    cases hrem : rem with
    | nil => rw [hst'_right_nil hrem]; exact hri_none
    | cons p ps =>
      have hne_ip : i ≠ p := (hrem_ne_i p (by rw [hrem]; exact List.mem_cons_self ..)).symm
      rw [hst'_right_cons p ps hrem, Function.update_of_ne hne_ip]; exact hri_none
  · -- stack_last_parent
    cases hrem : rem with
    | nil =>
      have hgl : st'.stack.getLast hne = i := by simp [hst'_stack, hrem]
      rw [hgl, hst'_parent_i, hrem]; rfl
    | cons p ps =>
      have hne_rem : (p :: ps) ≠ [] := List.cons_ne_nil _ _
      set root := (p :: ps).getLast hne_rem
      have hgl : st'.stack.getLast hne = root := by simp [hst'_stack, hrem, root]
      rw [hgl]
      have hroot_rem : root ∈ rem := by rw [hrem]; exact List.getLast_mem hne_rem
      have hroot_ne_i : root ≠ i := hrem_ne_i root hroot_rem
      have hnot_last : last ≠ some root := fun hls => hdisj root (hlast_some root hls).1 hroot_rem
      have hne_stk : st.stack ≠ [] := by
        rw [hstk_eq, hrem]; exact List.append_ne_nil_of_right_ne_nil _ hne_rem
      have hroot_stk : st.stack.getLast hne_stk = root := by
        simp [hstk_eq, hrem, List.getLast_append_of_ne_nil _ hne_rem, root]
      rw [hst'_parent_other root hroot_ne_i hnot_last]
      exact hroot_stk ▸ hinv.stack_last_parent hne_stk
  · -- interval_valid
    rw [hst'_lo, hst'_hi]
    by_cases hui : u = i
    · subst hui
      simp only [Function.update_self, ↓reduceIte]
      cases hlast : last with
      | none => exact ⟨le_rfl, Nat.lt_succ_self k, le_rfl⟩
      | some c =>
        have hc_lt : c.val < k := hinv.stack_lt c (hpop_sub c (hlast_some c hlast).1)
        have hci := hinv.interval_valid c hc_lt
        simp only [Option.elim]
        exact ⟨by change st.lo c ≤ k; omega, Nat.lt_succ_self k, le_rfl⟩
    · have hu_lt : u.val < k := by
        have : u.val ≠ k := fun h => hui (Fin.ext h)
        omega
      have huv := hinv.interval_valid u hu_lt
      simp only [Function.update_of_ne hui, hui, ↓reduceIte]
      split_ifs <;> omega
  · -- mem_stack_iff
    rw [hst'_stack, hst'_hi]
    by_cases hui : u = i
    · subst hui; simp
    · have hu_lt : u.val < k := by
        have : u.val ≠ k := fun h => hui (Fin.ext h)
        omega
      have huv := hinv.interval_valid u hu_lt
      simp only [List.mem_cons, hui, false_or, ↓reduceIte]
      split_ifs with hur
      · simp [hur]
      · simp only [hur, false_iff]; omega
  · -- left_inv
    rw [hst'_left]
    by_cases hui : u = i
    · subst hui
      rw [Function.update_self]
      cases hlast : last with
      | none =>
        rw [hst'_lo, Function.update_self, hlast]
        rfl
      | some c =>
        have hcs := hlast_some c hlast
        have hc_lt : c.val < k := hinv.stack_lt c (hpop_sub c hcs.1)
        have hc_ne_i : c ≠ i := Fin.ne_of_lt hc_lt
        have hc_not_rem : c ∉ rem := hdisj c hcs.1
        refine ⟨hc_lt, hst'_parent_last c hlast, ?_, ?_⟩
        · rw [hst'_lo, hst'_lo, Function.update_of_ne hc_ne_i, Function.update_self, hlast]
          rfl
        · rw [hst'_hi]; simp only [hc_ne_i, hc_not_rem, ↓reduceIte]; exact hcs.2.2.1
    · have hu_lt : u.val < k := by
        have : u.val ≠ k := fun h => hui (Fin.ext h)
        omega
      rw [Function.update_of_ne hui]
      have hli := hinv.left_inv u hu_lt
      cases hlu : st.left u with
      | none =>
        rw [hlu] at hli
        rw [hst'_lo, Function.update_of_ne hui]
        exact hli
      | some l =>
        rw [hlu] at hli
        obtain ⟨hl_lt, hpl, hlol, hhil⟩ := hli
        have hl_ne_i : l ≠ i := Fin.ne_of_lt (lt_trans hl_lt hu_lt)
        have hl_not_stk : l ∉ st.stack := by
          intro hls
          have := (hinv.mem_stack_iff l (lt_trans hl_lt hu_lt)).mp hls
          omega
        have hl_not_rem : l ∉ rem := fun h => hl_not_stk (hrem_sub l h)
        have hl_not_last : last ≠ some l := fun hls => hl_not_stk (hpop_sub l (hlast_some l hls).1)
        refine ⟨hl_lt, ?_, ?_, ?_⟩
        · rw [hst'_parent_other l hl_ne_i hl_not_last]; exact hpl
        · rw [hst'_lo, hst'_lo, Function.update_of_ne hl_ne_i, Function.update_of_ne hui]
          exact hlol
        · rw [hst'_hi]; simp only [hl_ne_i, hl_not_rem, ↓reduceIte]; exact hhil
  · -- right_inv
    by_cases hui : u = i
    · subst hui
      have hri_none := (hinv.unproc i le_rfl).2.1
      have hru' : st'.right i = none := by
        cases hrem : rem with
        | nil => rw [hst'_right_nil hrem]; exact hri_none
        | cons p ps =>
          have hne_ip : i ≠ p := (hrem_ne_i p (by rw [hrem]; exact List.mem_cons_self ..)).symm
          rw [hst'_right_cons p ps hrem, Function.update_of_ne hne_ip]; exact hri_none
      rw [hru', hst'_hi]; simp [i]
    · have hu_lt : u.val < k := by
        have : u.val ≠ k := fun h => hui (Fin.ext h)
        omega
      cases hrem : rem with
      | nil =>
        rw [hst'_right_nil hrem]
        have hri := hinv.right_inv u hu_lt
        cases hru : st.right u with
        | none =>
          rw [hru] at hri
          rw [hst'_hi]; simp only [hui, hrem, List.not_mem_nil, ↓reduceIte]; exact hri
        | some r =>
          rw [hru] at hri
          obtain ⟨hr1, hr2, hpr, hlor, hhir⟩ := hri
          have hr_ne_i : r ≠ i := Fin.ne_of_lt hr2
          have hr_not_last : last ≠ some r := fun hls => by
            have := ((hlast_some r hls).2.2.2.1 hrem).1
            rw [this] at hpr; cases hpr
          refine ⟨hr1, Nat.lt_succ_of_lt hr2, ?_, ?_, ?_⟩
          · rw [hst'_parent_other r hr_ne_i hr_not_last]; exact hpr
          · rw [hst'_lo, Function.update_of_ne hr_ne_i]; exact hlor
          · rw [hst'_hi, hst'_hi]; simp only [hr_ne_i, hui, hrem, List.not_mem_nil, ↓reduceIte]
            exact hhir
      | cons p ps =>
        rw [hst'_right_cons p ps hrem]
        by_cases hup : u = p
        · subst hup
          rw [Function.update_self]
          refine ⟨hu_lt, Nat.lt_succ_self k, ?_, ?_, ?_⟩
          · rw [hst'_parent_i, hrem]; rfl
          · rw [hst'_lo, Function.update_self]
            cases hlast : last with
            | none =>
              have hri := hinv.right_inv u hu_lt
              rw [((hlast_none hlast).2.2 u ps hrem).1] at hri
              have := ((hlast_none hlast).2.2 u ps hrem).2
              simp only [Option.elim]
              omega
            | some c =>
              exact ((hlast_some c hlast).2.2.2.2 u ps hrem).2.2
          · rw [hst'_hi, hst'_hi]; simp [hui, hrem]
        · rw [Function.update_of_ne hup]
          have hri := hinv.right_inv u hu_lt
          cases hru : st.right u with
          | none =>
            rw [hru] at hri
            have hu_not_rem : u ∉ rem := by
              rw [hrem]
              intro hum
              rcases List.mem_cons.mp hum with rfl | hups
              · exact hup rfl
              · obtain ⟨j, hj, hju⟩ := List.getElem_of_mem hups
                have hj_stk : popped.length + j + 1 < st.stack.length := by
                  rw [hstk_eq, hrem, List.length_append, List.length_cons]; omega
                have hr_stk := (hinv.stack_links (popped.length + j) hj_stk).2
                have hget : st.stack[popped.length + j + 1] = u := by
                  have : popped.length + j + 1 = popped.length + (j + 1) := by omega
                  simp [hstk_eq, hrem, this, List.getElem_append_right, hju]
                rw [hget, hru] at hr_stk
                cases hr_stk
            rw [hst'_hi]; simp only [hui, hu_not_rem, ↓reduceIte]; exact hri
          | some r =>
            rw [hru] at hri
            obtain ⟨hr1, hr2, hpr, hlor, hhir⟩ := hri
            have hr_ne_i : r ≠ i := Fin.ne_of_lt hr2
            have hr_not_last : last ≠ some r := fun hls => by
              have := ((hlast_some r hls).2.2.2.2 p ps hrem).1
              rw [this] at hpr
              exact hup (Option.some.inj hpr).symm
            refine ⟨hr1, Nat.lt_succ_of_lt hr2, ?_, ?_, ?_⟩
            · rw [hst'_parent_other r hr_ne_i hr_not_last]; exact hpr
            · rw [hst'_lo, Function.update_of_ne hr_ne_i]; exact hlor
            · rw [hst'_hi, hst'_hi]
              simp only [hr_ne_i, hui, ↓reduceIte]
              have hr_iff_u : r ∈ rem ↔ u ∈ rem := by
                constructor
                · intro hrm
                  have hhir_k : st.hi r = k := (hinv.mem_stack_iff r hr2).mp (hrem_sub r hrm)
                  have hhiu_k : st.hi u = k := by omega
                  have hu_stk : u ∈ st.stack := (hinv.mem_stack_iff u hu_lt).mpr hhiu_k
                  rw [hstk_eq, List.mem_append] at hu_stk
                  rcases hu_stk with hupop | hurem
                  · have hpw := hinv.stack_sorted
                    rw [hstk_eq, List.pairwise_append] at hpw
                    have := hpw.2.2 u hupop r hrm
                    omega
                  · exact hurem
                · intro hum
                  have hhiu_k : st.hi u = k := (hinv.mem_stack_iff u hu_lt).mp (hrem_sub u hum)
                  have hhir_k : st.hi r = k := by omega
                  have hr_stk : r ∈ st.stack := (hinv.mem_stack_iff r hr2).mpr hhir_k
                  rw [hstk_eq, List.mem_append] at hr_stk
                  rcases hr_stk with hrpop | hrrem
                  · have hne_pop : popped ≠ [] := List.ne_nil_of_mem hrpop
                    set c := popped.getLast hne_pop
                    have hlast_c : last = some c := by
                      rw [hlast_eq, List.getLast?_eq_some_getLast hne_pop]
                    obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hrpop
                    by_cases hlast_idx : idx = popped.length - 1
                    · have hrc : r = c := by
                        rw [← hidx_eq]
                        change popped[idx] = popped.getLast hne_pop
                        rw [List.getLast_eq_getElem hne_pop]
                        congr 1
                      rw [hrc, ((hlast_some c hlast_c).2.2.2.2 p ps hrem).1] at hpr
                      exact absurd (Option.some.inj hpr).symm hup
                    · have hidx_stk : idx + 1 < st.stack.length := by
                        rw [hstk_eq, List.length_append]; omega
                      have hpar_idx := (hinv.stack_links idx hidx_stk).1
                      have hget1 : st.stack[idx] = r := by
                        simp [hstk_eq, List.getElem_append_left hidx, hidx_eq]
                      have hget2 : st.stack[idx + 1] = popped[idx + 1]'(by omega) := by
                        have hlt_pop : idx + 1 < popped.length := by omega
                        simp [hstk_eq, List.getElem_append_left hlt_pop]
                      rw [hget1, hget2, hpr] at hpar_idx
                      have hu_pop : u ∈ popped := Option.some.inj hpar_idx ▸ List.getElem_mem _
                      exact absurd hum (hdisj u hu_pop)
                  · exact hrrem
              by_cases hrm : r ∈ rem <;> by_cases hum : u ∈ rem
              · simp [hrm, hum]
              · exact absurd (hr_iff_u.mp hrm) hum
              · exact absurd (hr_iff_u.mpr hum) hrm
              · simp [hrm, hum, hhir]
  · -- parent_inv
    by_cases hui : u = i
    · subst hui
      rw [hst'_parent_i]
      cases hrem : rem with
      | nil =>
        refine ⟨by rw [hst'_stack]; exact List.cons_ne_nil _ _, ?_⟩
        simp [hst'_stack, hrem]
      | cons p ps =>
        rw [hrem] at hrem_le
        refine ⟨Nat.lt_succ_of_lt (hrem_lt p (by rw [hrem]; exact List.mem_cons_self ..)), hrem_le,
          Or.inr (by rw [hst'_right_cons p ps hrem, Function.update_self])⟩
    · have hu_lt : u.val < k := by
        have : u.val ≠ k := fun h => hui (Fin.ext h)
        omega
      by_cases huc : last = some u
      · rw [hst'_parent_last u huc]
        exact ⟨Nat.lt_succ_self k, le_of_lt (hlast_some u huc).2.1,
          Or.inl (by rw [hst'_left, Function.update_self, huc])⟩
      · rw [hst'_parent_other u hui huc]
        have hpi := hinv.parent_inv u hu_lt
        cases hpu : st.parent u with
        | none =>
          rw [hpu] at hpi
          obtain ⟨hne_old, hu_last⟩ := hpi
          cases hrem : rem with
          | nil =>
            have hstk_p : st.stack = popped := by rw [hstk_eq, hrem, List.append_nil]
            have hne_pop : popped ≠ [] := hstk_p ▸ hne_old
            have hlast_u : last = some u := by
              rw [hlast_eq, List.getLast?_eq_some_getLast hne_pop, hu_last]
              simp [hstk_p]
            exact absurd hlast_u huc
          | cons p ps =>
            refine ⟨by rw [hst'_stack]; exact List.cons_ne_nil _ _, ?_⟩
            have : st.stack.getLast hne_old = (p :: ps).getLast (List.cons_ne_nil _ _) := by
              simp [hstk_eq, hrem, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            simpa [hst'_stack, hrem] using hu_last.trans this
        | some p =>
          rw [hpu] at hpi
          obtain ⟨hp_lt, hAp, hchild⟩ := hpi
          have hp_ne_i : p ≠ i := Fin.ne_of_lt hp_lt
          refine ⟨Nat.lt_succ_of_lt hp_lt, hAp, ?_⟩
          rcases hchild with hL | hR
          · exact Or.inl (by rw [hst'_left, Function.update_of_ne hp_ne_i]; exact hL)
          · right
            cases hrem : rem with
            | nil => rw [hst'_right_nil hrem]; exact hR
            | cons p' ps =>
              rw [hst'_right_cons p' ps hrem]
              by_cases hpp' : p = p'
              · subst hpp'
                cases hlast : last with
                | none =>
                  rw [((hlast_none hlast).2.2 p ps hrem).1] at hR; cases hR
                | some c =>
                  rw [((hlast_some c hlast).2.2.2.2 p ps hrem).2.1] at hR
                  exact absurd (by rw [hlast, Option.some.inj hR]) huc
              · rw [Function.update_of_ne hpp']; exact hR
  · -- unproc
    have hu_ge : k ≤ u.val := by omega
    have hu_ne_i : u ≠ i := fun he => by subst he; simp [i] at hu
    obtain ⟨hL, hR, hP⟩ := hinv.unproc u hu_ge
    refine ⟨by rw [hst'_left, Function.update_of_ne hu_ne_i]; exact hL, ?_, ?_⟩
    · cases hrem : rem with
      | nil => rw [hst'_right_nil hrem]; exact hR
      | cons p ps =>
        have hup : u ≠ p := fun he => by
          have := hrem_lt p (by rw [hrem]; exact List.mem_cons_self ..); subst he; omega
        rw [hst'_right_cons p ps hrem, Function.update_of_ne hup]; exact hR
    · have hu_not_last : last ≠ some u := fun hls => by
        have := hinv.stack_lt u (hpop_sub u (hlast_some u hls).1); omega
      rw [hst'_parent_other u hu_ne_i hu_not_last]; exact hP

private theorem cartesianInv_run {n : ℕ} (A : Fin n → ℕ) :
    ∀ k (hk : k ≤ n), CartesianInv A k (cartesianRun A k hk) := by
  intro k
  induction k with
  | zero => intro _; exact cartesianInv_init A
  | succ k ih => intro hk; exact cartesianInv_step A hk (ih (Nat.le_of_succ_le hk))

/-- Auxiliary recursion computing node depth from `CartesianState` via strictly increasing
interval width `hi u - lo u`. -/
private def cartesianDepthAux {n : ℕ} (st : CartesianState n) : ℕ → Fin n → ℕ
  | 0, _ => 0
  | fuel + 1, u =>
    match st.parent u with
    | none => 0
    | some p => cartesianDepthAux st fuel p + 1

private theorem cartesianDepthAux_of_none {n : ℕ} (st : CartesianState n) (f : ℕ) (u : Fin n)
    (h : st.parent u = none) : cartesianDepthAux st f u = 0 := by
  cases f with
  | zero => rfl
  | succ f => simp [cartesianDepthAux, h]

private theorem cartesianDepthAux_of_some {n : ℕ} (st : CartesianState n) {f : ℕ} (hf : 0 < f)
    {u p : Fin n} (h : st.parent u = some p) :
    cartesianDepthAux st f u = cartesianDepthAux st (f - 1) p + 1 := by
  cases f with
  | zero => omega
  | succ f => simp [cartesianDepthAux, h]

private theorem cartesianDepthAux_eq {n : ℕ} {A : Fin n → ℕ} {st : CartesianState n}
    (hinv : CartesianInv A n st) :
    ∀ d (u : Fin n), n - (st.hi u - st.lo u) ≤ d →
      ∀ fuel, n - (st.hi u - st.lo u) ≤ fuel →
        cartesianDepthAux st fuel u = cartesianDepthAux st n u := by
  intro d
  induction d with
  | zero =>
    intro u hd fuel _
    have huv := hinv.interval_valid u u.isLt
    have hpar := hinv.parent_inv u u.isLt
    cases hp : st.parent u with
    | none => rw [cartesianDepthAux_of_none st fuel u hp, cartesianDepthAux_of_none st n u hp]
    | some p =>
      rw [hp] at hpar
      obtain ⟨_, _, hch⟩ := hpar
      have hpv := hinv.interval_valid p p.isLt
      rcases hch with hL | hR
      · have hli := hinv.left_inv p p.isLt; rw [hL] at hli; omega
      · have hri := hinv.right_inv p p.isLt; rw [hR] at hri; omega
  | succ d ih =>
    intro u hd fuel hle
    have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
    have hpar := hinv.parent_inv u u.isLt
    cases hp : st.parent u with
    | none => rw [cartesianDepthAux_of_none st fuel u hp, cartesianDepthAux_of_none st n u hp]
    | some p =>
      rw [hp] at hpar
      obtain ⟨_, _, hch⟩ := hpar
      have huv := hinv.interval_valid u u.isLt
      have hpv := hinv.interval_valid p p.isLt
      have hstrict : st.hi u - st.lo u < st.hi p - st.lo p := by
        rcases hch with hL | hR
        · have hli := hinv.left_inv p p.isLt; rw [hL] at hli; omega
        · have hri := hinv.right_inv p p.isLt; rw [hR] at hri; omega
      have hf_pos : 0 < fuel := by omega
      rw [cartesianDepthAux_of_some st hf_pos hp, cartesianDepthAux_of_some st hn_pos hp]
      congr 1
      rw [ih p (by omega) (fuel - 1) (by omega), ih p (by omega) (n - 1) (by omega)]

/-- Child list of a vertex in `CartesianState`: `[left, right]` omitting `none`. -/
@[expose] def cartesianChildren {n : ℕ} (st : CartesianState n) (u : Fin n) : List (Fin n) :=
  (st.left u).toList ++ (st.right u).toList

/-- **Cartesian tree of `A : Fin n → ℕ` (`0 < n`),** packaged as a `RootedTree n`. -/
def cartesianTree {n : ℕ} (A : Fin n → ℕ) (hn : 0 < n) : RootedTree n :=
  let st := cartesianRun A n le_rfl
  let hinv : CartesianInv A n st := cartesianInv_run A n le_rfl
  let hne := hinv.stack_ne hn
  let rt := st.stack.getLast hne
  { root := rt
    children := cartesianChildren st
    parent := fun u => (st.parent u).getD rt
    depth := cartesianDepthAux st n
    parent_root := by
      have hp : st.parent rt = none := hinv.stack_last_parent hne
      simp [hp]
    depth_root := cartesianDepthAux_of_none st n rt (hinv.stack_last_parent hne)
    mem_children_iff := fun u v => by
      simp only [cartesianChildren, List.mem_append, Option.mem_toList]
      constructor
      · rintro (hL | hR)
        · have hli := hinv.left_inv u u.isLt; rw [hL] at hli; dsimp only at hli
          have hpar_rt : st.parent rt = none := hinv.stack_last_parent hne
          have hne_rt : v ≠ rt := fun he => by
            subst he; rw [hpar_rt] at hli; cases hli.2.1
          exact ⟨hne_rt, by simp [hli.2.1]⟩
        · have hri := hinv.right_inv u u.isLt; rw [hR] at hri; dsimp only at hri
          have hpar_rt : st.parent rt = none := hinv.stack_last_parent hne
          have hne_rt : v ≠ rt := fun he => by
            subst he; rw [hpar_rt] at hri; cases hri.2.2.1
          exact ⟨hne_rt, by simp [hri.2.2.1]⟩
      · rintro ⟨hne_rt, hpar⟩
        have hpi := hinv.parent_inv v v.isLt
        cases hpv : st.parent v with
        | none =>
          rw [hpv] at hpi
          obtain ⟨_, hv_rt⟩ := hpi
          exact absurd hv_rt hne_rt
        | some p =>
          rw [hpv] at hpi hpar
          simp only [Option.getD_some] at hpar
          subst hpar
          exact hpi.2.2
    children_nodup := fun u => by
      unfold cartesianChildren
      have hli := hinv.left_inv u u.isLt
      have hri := hinv.right_inv u u.isLt
      cases hL : st.left u <;> cases hR : st.right u <;> simp only [Option.toList, List.append_nil,
        List.nil_append, List.nodup_nil, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
        and_self]
      rw [hL] at hli; rw [hR] at hri
      simp [List.nodup_cons, Fin.ne_of_lt (lt_trans hli.1 hri.1)]
    depth_of_ne_root := fun v hne_rt => by
      have hpi := hinv.parent_inv v v.isLt
      cases hpv : st.parent v with
      | none =>
        rw [hpv] at hpi
        obtain ⟨_, hv_rt⟩ := hpi
        exact absurd hv_rt hne_rt
      | some p =>
        simp only [Option.getD_some]
        rw [cartesianDepthAux_of_some st hn hpv]
        congr 1
        rw [hpv] at hpi
        obtain ⟨_, _, hch⟩ := hpi
        have hvv := hinv.interval_valid v v.isLt
        have hpvv := hinv.interval_valid p p.isLt
        have hstrict : st.hi v - st.lo v < st.hi p - st.lo p := by
          rcases hch with hL | hR
          · have hli := hinv.left_inv p p.isLt; rw [hL] at hli; omega
          · have hri := hinv.right_inv p p.isLt; rw [hR] at hri; omega
        exact cartesianDepthAux_eq hinv (n - (st.hi p - st.lo p)) p le_rfl (n - 1) (by omega) }

/-- Min-heap monotonicity along ancestors in `cartesianTree A hn`. -/
theorem cartesianTree_ancestor_le {n : ℕ} (A : Fin n → ℕ) (hn : 0 < n) {a u : Fin n}
    (hanc : (cartesianTree A hn).IsAncestor a u) : A a ≤ A u := by
  suffices ∀ d (u : Fin n), (cartesianTree A hn).depth u ≤ d →
      (cartesianTree A hn).IsAncestor a u → A a ≤ A u from
    this ((cartesianTree A hn).depth u) u le_rfl hanc
  intro d
  induction d with
  | zero =>
    intro u hd ha
    have heq : a = u := by
      have h1 := ha.1; have hup := ha.2
      rw [show (cartesianTree A hn).depth u - (cartesianTree A hn).depth a = 0 by omega] at hup
      simpa [RootedTree.ancestorUp] using hup.symm
    subst heq; exact le_rfl
  | succ d ih =>
    intro u hd ha
    rcases ((cartesianTree A hn).isAncestor_iff_eq_or_parent a u).mp ha with rfl | ⟨hne, hap⟩
    · exact le_rfl
    · have hdp := (cartesianTree A hn).depth_of_ne_root u hne
      have hle1 := ih ((cartesianTree A hn).parent u) (by omega) hap
      set st := cartesianRun A n le_rfl
      have hinv : CartesianInv A n st := cartesianInv_run A n le_rfl
      have hpi := hinv.parent_inv u u.isLt
      have hpar_eq : (cartesianTree A hn).parent u = (st.parent u).getD (cartesianTree A hn).root :=
        rfl
      cases hp : st.parent u with
      | none =>
        rw [hp] at hpi
        obtain ⟨_, hur⟩ := hpi
        exact absurd hur hne
      | some p =>
        rw [hp] at hpi hpar_eq
        simp only [Option.getD_some] at hpar_eq
        rw [hpar_eq] at hle1
        exact le_trans hle1 hpi.2.1

/-- Strengthened interval nesting: if `u` is an ancestor of `v` in `cartesianTree A hn`, then
`[lo v, hi v) ⊆ [lo u, hi u)`. -/
private theorem cartesianTree_interval_sub {n : ℕ} (A : Fin n → ℕ) (hn : 0 < n)
    {u v : Fin n} (hanc : (cartesianTree A hn).IsAncestor u v) :
    (cartesianRun A n le_rfl).lo u ≤ (cartesianRun A n le_rfl).lo v ∧
    (cartesianRun A n le_rfl).hi v ≤ (cartesianRun A n le_rfl).hi u := by
  set st := cartesianRun A n le_rfl
  have hinv : CartesianInv A n st := cartesianInv_run A n le_rfl
  suffices ∀ d (v : Fin n), (cartesianTree A hn).depth v ≤ d →
      (cartesianTree A hn).IsAncestor u v → st.lo u ≤ st.lo v ∧ st.hi v ≤ st.hi u from
    this ((cartesianTree A hn).depth v) v le_rfl hanc
  intro d
  induction d with
  | zero =>
    intro v hd huv
    have heq : u = v := by
      have h1 := huv.1; have hup := huv.2
      rw [show (cartesianTree A hn).depth v - (cartesianTree A hn).depth u = 0 by omega] at hup
      simpa [RootedTree.ancestorUp] using hup.symm
    subst heq; exact ⟨le_rfl, le_rfl⟩
  | succ d ih =>
    intro v hd huv
    rcases ((cartesianTree A hn).isAncestor_iff_eq_or_parent u v).mp huv with rfl | ⟨hne, hup⟩
    · exact ⟨le_rfl, le_rfl⟩
    · have hdp := (cartesianTree A hn).depth_of_ne_root v hne
      have hrec := ih ((cartesianTree A hn).parent v) (by omega) hup
      have hpi := hinv.parent_inv v v.isLt
      have hpar_eq : (cartesianTree A hn).parent v = (st.parent v).getD (cartesianTree A hn).root :=
        rfl
      cases hp : st.parent v with
      | none =>
        rw [hp] at hpi
        obtain ⟨_, hvr⟩ := hpi
        exact absurd hvr hne
      | some p =>
        rw [hp] at hpi hpar_eq
        simp only [Option.getD_some] at hpar_eq
        rw [hpar_eq] at hrec
        have hpv := hinv.interval_valid p p.isLt
        rcases hpi.2.2 with hL | hR
        · have hli := hinv.left_inv p p.isLt; rw [hL] at hli; omega
        · have hri := hinv.right_inv p p.isLt; rw [hR] at hri; omega

/-- Every index `x` in `u`'s BST interval `[lo u, hi u)` is a descendant of `u` in
`cartesianTree A hn`. -/
private theorem cartesianTree_ancestor_of_mem_interval {n : ℕ} (A : Fin n → ℕ) (hn : 0 < n)
    {u x : Fin n} (hlo : (cartesianRun A n le_rfl).lo u ≤ x.val)
    (hhi : x.val < (cartesianRun A n le_rfl).hi u) :
    (cartesianTree A hn).IsAncestor u x := by
  set st := cartesianRun A n le_rfl
  have hinv : CartesianInv A n st := cartesianInv_run A n le_rfl
  suffices ∀ d (u : Fin n), st.hi u - st.lo u ≤ d → st.lo u ≤ x.val → x.val < st.hi u →
      (cartesianTree A hn).IsAncestor u x from
    this (st.hi u - st.lo u) u le_rfl hlo hhi
  intro d
  induction d with
  | zero => intro u hd hl hh; omega
  | succ d ih =>
    intro u hd hl hh
    rcases lt_trichotomy x.val u.val with hlt | heq | hgt
    · have hli := hinv.left_inv u u.isLt
      cases hL : st.left u with
      | none => rw [hL] at hli; omega
      | some l =>
        rw [hL] at hli
        have huv := hinv.interval_valid u u.isLt
        have hlc : l ∈ (cartesianTree A hn).children u := by
          change l ∈ cartesianChildren st u
          simp [cartesianChildren, hL]
        have hne_l := (((cartesianTree A hn).mem_children_iff u l).mp hlc).1
        have hpar_l := (((cartesianTree A hn).mem_children_iff u l).mp hlc).2
        have hul : (cartesianTree A hn).IsAncestor u l :=
          ((cartesianTree A hn).isAncestor_iff_eq_or_parent u l).mpr
            (Or.inr ⟨hne_l, hpar_l ▸ (cartesianTree A hn).isAncestor_refl u⟩)
        exact (cartesianTree A hn).isAncestor_trans hul
          (ih l (by omega) (by omega) (by omega))
    · have : u = x := Fin.ext heq.symm
      subst this; exact (cartesianTree A hn).isAncestor_refl u
    · have hri := hinv.right_inv u u.isLt
      cases hR : st.right u with
      | none => rw [hR] at hri; omega
      | some r =>
        rw [hR] at hri
        have huv := hinv.interval_valid u u.isLt
        have hrc : r ∈ (cartesianTree A hn).children u := by
          change r ∈ cartesianChildren st u
          simp [cartesianChildren, hR]
        have hne_r := (((cartesianTree A hn).mem_children_iff u r).mp hrc).1
        have hpar_r := (((cartesianTree A hn).mem_children_iff u r).mp hrc).2
        have hur : (cartesianTree A hn).IsAncestor u r :=
          ((cartesianTree A hn).isAncestor_iff_eq_or_parent u r).mpr
            (Or.inr ⟨hne_r, hpar_r ▸ (cartesianTree A hn).isAncestor_refl u⟩)
        exact (cartesianTree A hn).isAncestor_trans hur
          (ih r (by omega) (by omega) (by omega))

/-- **Exact general-RMQ-to-Cartesian-tree-LCA reduction:** for any `A : Fin n → ℕ` (`0 < n`) and
`l ≤ r < n`, the LCA of `l` and `r` in `cartesianTree A hn` is an exact RMQ index of `A` on
`[l, r]`. -/
theorem isRMQ_lca_cartesianTree {n : ℕ} (A : Fin n → ℕ) (hn : 0 < n) {l r : ℕ}
    (hlr : l ≤ r) (hr : r < n) :
    IsRMQ (fun i => if hi : i < n then A ⟨i, hi⟩ else 0) l r
      ((cartesianTree A hn).lca ⟨l, by omega⟩ ⟨r, hr⟩).val := by
  set T := cartesianTree A hn
  set st := cartesianRun A n le_rfl
  have hinv : CartesianInv A n st := cartesianInv_run A n le_rfl
  set u : Fin n := ⟨l, by omega⟩
  set v : Fin n := ⟨r, hr⟩
  set w := T.lca u v
  have hlca : T.IsLCA u v w := T.isLCA_lca u v
  have hwu_iv : st.lo w ≤ st.lo u ∧ st.hi u ≤ st.hi w := cartesianTree_interval_sub A hn hlca.1
  have hwv_iv : st.lo w ≤ st.lo v ∧ st.hi v ≤ st.hi w := cartesianTree_interval_sub A hn hlca.2.1
  have hu_iv := hinv.interval_valid u u.isLt
  have hv_iv := hinv.interval_valid v v.isLt
  have hu_val : u.val = l := rfl
  have hv_val : v.val = r := rfl
  have hchild_not_both : ∀ (c : Fin n), c ∈ T.children w →
      ¬(st.lo c ≤ u.val ∧ u.val < st.hi c ∧ st.lo c ≤ v.val ∧ v.val < st.hi c) := by
    intro c hc ⟨hcu1, hcu2, hcv1, hcv2⟩
    have hc_u : T.IsAncestor c u := cartesianTree_ancestor_of_mem_interval A hn hcu1 hcu2
    have hc_v : T.IsAncestor c v := cartesianTree_ancestor_of_mem_interval A hn hcv1 hcv2
    have hc_w : T.IsAncestor c w := hlca.2.2 c hc_u hc_v
    have hc_ne := ((T.mem_children_iff w c).mp hc).1
    have hc_par := ((T.mem_children_iff w c).mp hc).2
    have hdw : T.depth c = T.depth w + 1 := by rw [T.depth_of_ne_root c hc_ne, hc_par]
    have := hc_w.1
    omega
  have hw_ge_l : l ≤ w.val := by
    by_contra hlt
    have hri := hinv.right_inv w w.isLt
    cases hR : st.right w with
    | none => rw [hR] at hri; omega
    | some rc =>
      rw [hR] at hri
      exact hchild_not_both rc (by change rc ∈ cartesianChildren st w; simp [cartesianChildren, hR])
        ⟨by omega, by omega, by omega, by omega⟩
  have hw_le_r : w.val ≤ r := by
    by_contra hgt
    have hli := hinv.left_inv w w.isLt
    cases hL : st.left w with
    | none => rw [hL] at hli; omega
    | some lc =>
      rw [hL] at hli
      exact hchild_not_both lc (by change lc ∈ cartesianChildren st w; simp [cartesianChildren, hL])
        ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨hw_ge_l, hw_le_r, fun k hk1 hk2 => ?_⟩
  have hk_lt : k < n := by omega
  simp only [w.isLt, hk_lt, ↓reduceDIte]
  have hwk : T.IsAncestor w ⟨k, hk_lt⟩ :=
    cartesianTree_ancestor_of_mem_interval A hn
      (show st.lo w ≤ (⟨k, hk_lt⟩ : Fin n).val by dsimp only; omega)
      (show (⟨k, hk_lt⟩ : Fin n).val < st.hi w by dsimp only; omega)
  exact cartesianTree_ancestor_le A hn hwk

/-! ## Section 5: Canonical Word-RAM `±1` RMQ Engine (`Basis.standard`, `Fin 28`) -/

/-! ### Register layout (`Fin 28`) -/

namespace Reg

/-- Constant `0`. -/
abbrev zero : Fin 28 := 0
/-- Constant `1`. -/
abbrev one : Fin 28 := 1
/-- Constant `2`. -/
abbrev two : Fin 28 := 2
/-- Length `m` of the `±1` array (`m ≥ 1`). -/
abbrev mLen : Fin 28 := 3
/-- Micro-block size `b = blockSize m`. -/
abbrev blkSize : Fin 28 := 4
/-- Squared block size `b * b`. -/
abbrev blkSq : Fin 28 := 5
/-- Number of blocks `numBlocks m`. -/
abbrev numBlk : Fin 28 := 6
/-- Base address of the padded `±1` depth array `padD[0 .. paddedLen m - 1]`. -/
abbrev padBase : Fin 28 := 7
/-- Base address of the precomputed floor-log₂ table `log2Tab[0 .. numBlocks m]`. -/
abbrev logBase : Fin 28 := 8
/-- Base address of the Four-Russians micro-block table `microTab`. -/
abbrev microBase : Fin 28 := 9
/-- Base address of the block type masks `blockType[0 .. numBlocks m - 1]`. -/
abbrev typeBase : Fin 28 := 10
/-- Base address of the macro sparse table `st[0 .. (maxLog m + 1) * numBlocks m - 1]`. -/
abbrev stBase : Fin 28 := 11
/-- Number of vertices / array elements `n` in LCA and general RMQ programs. -/
abbrev nVerts : Fin 28 := 12
/-- Base address of the Euler tour array `tour[0 .. 2n - 2]`. -/
abbrev tourBase : Fin 28 := 13
/-- Base address of the first-occurrence array `firstOcc[0 .. n - 1]`. -/
abbrev firstBase : Fin 28 := 14
/-- Base address of the query-pair array `queries[0 .. 2q - 1]`. -/
abbrev qBase : Fin 28 := 15
/-- Number of queries `q`. -/
abbrev qCount : Fin 28 := 16
/-- Address of the length-prefixed output list returned by `halt out`. -/
abbrev out : Fin 28 := 17
/-- Working / argument register `w0`. -/
abbrev w0 : Fin 28 := 18
/-- Working / argument register `w1`. -/
abbrev w1 : Fin 28 := 19
/-- Working / return-value register `w2`. -/
abbrev w2 : Fin 28 := 20
/-- Scratch register `w3`. -/
abbrev w3 : Fin 28 := 21
/-- Scratch register `w4`. -/
abbrev w4 : Fin 28 := 22
/-- Scratch register `w5`. -/
abbrev w5 : Fin 28 := 23
/-- Scratch register `w6`. -/
abbrev w6 : Fin 28 := 24
/-- Scratch register `w7`. -/
abbrev w7 : Fin 28 := 25
/-- Scratch register `w8`. -/
abbrev w8 : Fin 28 := 26
/-- Scratch register `w9`. -/
abbrev w9 : Fin 28 := 27

end Reg

open Reg

/-- Output decoder for batch RMQ / LCA answers: returns the decoded answer list unchanged. -/
@[expose] def decodeAnswers (out : List ℕ) : List ℕ := out

/-- Output decoder for the `i`-th answer in a returned answer list. -/
@[expose] def decodeAnswer (out : List ℕ) (i : ℕ) : Option ℕ := out[i]?

/-- Batch `±1` RMQ input instance: a `±1` array `depth` of length `len ≥ 1` and a list of valid
closed range queries `(l, r)`. -/
structure PM1RMQInput where
  /-- Length of the `±1` array (`len ≥ 1`). -/
  len : ℕ
  /-- Positivity of `len`. -/
  len_pos : 0 < len
  /-- Entries of the `±1` array. -/
  depth : Fin len → ℕ
  /-- Adjacent entries differ by exactly `1`. -/
  pm1 : ∀ i : ℕ, (hi : i + 1 < len) →
    depth ⟨i + 1, hi⟩ = depth ⟨i, Nat.lt_of_succ_lt hi⟩ + 1 ∨
    depth ⟨i, Nat.lt_of_succ_lt hi⟩ = depth ⟨i + 1, hi⟩ + 1
  /-- Batch of range queries `(l, r)` with `l ≤ r < len`. -/
  queries : List (ℕ × ℕ)
  /-- Every query is a valid closed subrange of `[0, len)`. -/
  queries_valid : ∀ p ∈ queries, p.1 ≤ p.2 ∧ p.2 < len

/-- Total function view of `inp.depth` (0 outside `[0, inp.len)`). -/
@[expose] def PM1RMQInput.depthFn (inp : PM1RMQInput) (i : ℕ) : ℕ :=
  if hi : i < inp.len then inp.depth ⟨i, hi⟩ else 0

/-- `inp.depthFn` satisfies `IsPM1` on `[0, inp.len)`. -/
theorem PM1RMQInput.isPM1_depthFn (inp : PM1RMQInput) : IsPM1 inp.depthFn inp.len := by
  intro i hi
  have hi' : i < inp.len := Nat.lt_of_succ_lt hi
  simp only [depthFn, hi, hi', ↓reduceDIte]
  exact inp.pm1 i hi

/-- Canonical word-list encoding of a `PM1RMQInput`: `[len, q, depth[0..len-1], queries...]`. -/
@[expose] def encodePM1Input (inp : PM1RMQInput) : List ℕ :=
  inp.len :: inp.queries.length ::
    (List.ofFn inp.depth ++ inp.queries.flatMap fun p => [p.1, p.2])

/-- Ground-truth batch answers computed by `pm1Query` on `inp`. -/
@[expose] def pm1BatchAnswers (inp : PM1RMQInput) : List ℕ :=
  inp.queries.map fun p => pm1Query inp.depthFn inp.len p.1 p.2

/-- Length of `encodePM1Input inp` equals `2 + inp.len + 2 * inp.queries.length`. -/
theorem length_encodePM1Input (inp : PM1RMQInput) :
    (encodePM1Input inp).length = 2 + inp.len + 2 * inp.queries.length := by
  have hflat : (inp.queries.flatMap fun p : ℕ × ℕ => [p.1, p.2]).length =
      2 * inp.queries.length := by
    induction inp.queries with
    | nil => simp
    | cons _ qs ih => simp [ih]; omega
  simp only [encodePM1Input, List.length_cons, List.length_append, List.length_ofFn, hflat]
  omega

/-- Length of `pm1BatchAnswers inp` equals `inp.queries.length`. -/
theorem length_pm1BatchAnswers (inp : PM1RMQInput) :
    (pm1BatchAnswers inp).length = inp.queries.length := by
  simp [pm1BatchAnswers]

/-- Every decoded answer in `pm1BatchAnswers inp` satisfies `IsRMQ`. -/
theorem isRMQ_decodeAnswer_pm1Batch (inp : PM1RMQInput) {j : ℕ} (hj : j < inp.queries.length) :
    ∃ idx, decodeAnswer (pm1BatchAnswers inp) j = some idx ∧
      IsRMQ inp.depthFn inp.queries[j].1 inp.queries[j].2 idx := by
  refine ⟨pm1Query inp.depthFn inp.len inp.queries[j].1 inp.queries[j].2, ?_, ?_⟩
  · simp [decodeAnswer, pm1BatchAnswers, hj]
  · have hv := inp.queries_valid inp.queries[j] (List.getElem_mem hj)
    exact isRMQ_pm1Query inp.len_pos inp.isPM1_depthFn hv.1 hv.2

/-- Memory invariant describing a completely constructed Farach-Colton–Bender `±1` RMQ index for
`D` of length `m ≥ 1` starting at `base`. -/
structure PM1IndexMem (D : ℕ → ℕ) (m base : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Padded depth array `padD[0 .. paddedLen m - 1]` stored at `base`. -/
  pad_eq : ∀ i < paddedLen m, mem (base + i) = padDepth D m i
  /-- Floor-log₂ table `log2Tab[0 .. numBlocks m]` stored at `base + paddedLen m`. -/
  log_eq : ∀ i ≤ numBlocks m, mem (base + paddedLen m + i) = Nat.log 2 i
  /-- Four-Russians micro-block table `microTab` stored at
  `base + paddedLen m + numBlocks m + 1 + blockSize m`. -/
  micro_eq : ∀ mask < numMasks m, ∀ i < blockSize m, ∀ j < blockSize m, i ≤ j →
    mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
      (mask * blockSize m + i) * blockSize m + j) = microEntry (blockSize m) mask i j
  /-- Block type masks `blockType[0 .. numBlocks m - 1]`. -/
  type_eq : ∀ blk < numBlocks m,
    mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
      numMasks m * (blockSize m * blockSize m) + blk) =
      blockMask (padDepth D m) (blockSize m) (blk * blockSize m)
  /-- Macro sparse table `st[k, i]` for `k ≤ maxLog m` and `i + 2^k ≤ numBlocks m`. -/
  st_eq : ∀ k ≤ maxLog m, ∀ i, i + 2 ^ k ≤ numBlocks m →
    mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
      numMasks m * (blockSize m * blockSize m) + numBlocks m +
      k * numBlocks m + i) = macroTable (padDepth D m) m k i

/-- Total memory words occupied by the `±1` RMQ index of length `m`. -/
@[expose] def pm1IndexSpace (m : ℕ) : ℕ :=
  paddedLen m + (numBlocks m + 1) + blockSize m +
    numMasks m * (blockSize m * blockSize m) + numBlocks m +
    (maxLog m + 1) * numBlocks m

/-- Linear space bound: for every `m ≥ 1`, `pm1IndexSpace m ≤ 10 * m + 1`. -/
theorem pm1IndexSpace_le {m : ℕ} (hm : 1 ≤ m) : pm1IndexSpace m ≤ 10 * m + 1 := by
  unfold pm1IndexSpace
  have h1 := paddedLen_lt_two_mul hm
  have h2 := numBlocks_le hm
  have h3 := blockSize_le hm
  have h4 := microTableSize_le hm
  have h5 := sparseTableSize_le hm
  omega

/-- Register invariant matching `PM1IndexMem D m base` during `±1` RMQ queries. -/
structure PM1Regs (m base : ℕ) (regs : Fin 28 → ℕ) : Prop where
  /-- `zero = 0`. -/
  h0 : regs zero = 0
  /-- `one = 1`. -/
  h1 : regs one = 1
  /-- `two = 2`. -/
  h2 : regs two = 2
  /-- `mLen = m`. -/
  hm : regs mLen = m
  /-- `blkSize = blockSize m`. -/
  hb : regs blkSize = blockSize m
  /-- `blkSq = blockSize m * blockSize m`. -/
  hbSq : regs blkSq = blockSize m * blockSize m
  /-- `numBlk = numBlocks m`. -/
  hnb : regs numBlk = numBlocks m
  /-- `padBase = base`. -/
  hpad : regs padBase = base
  /-- `logBase = base + paddedLen m`. -/
  hlog : regs logBase = base + paddedLen m
  /-- `microBase = base + paddedLen m + (numBlocks m + 1) + blockSize m`. -/
  hmicro : regs microBase = base + paddedLen m + (numBlocks m + 1) + blockSize m
  /-- `typeBase = microBase + numMasks m * (blockSize m * blockSize m)`. -/
  htype : regs typeBase = base + paddedLen m + (numBlocks m + 1) + blockSize m +
    numMasks m * (blockSize m * blockSize m)
  /-- `stBase = typeBase + numBlocks m`. -/
  hst : regs stBase = base + paddedLen m + (numBlocks m + 1) + blockSize m +
    numMasks m * (blockSize m * blockSize m) + numBlocks m

/-! ### 5.1 Word-RAM `±1` RMQ Preprocessing Subprograms -/

/-- Phase 5.1: compute `b = blockSize m`, `b^2`, `numBlocks m`, `paddedLen m` (in `w4`),
`padBase`, and `logBase`. -/
private def pm1BlockParamsCode : Code .standard 28 := ram[
  w3 ← mLen;
  w4 ← zero;
  while one < w3 do [
    w3 ← w3 >>> one;
    w4 ← w4 + one
  ];
  blkSize ← w4 / two;
  if blkSize < one then [ blkSize ← one ] else [ blkSize ← blkSize ];
  blkSq ← blkSize * blkSize;
  w3 ← mLen + blkSize;
  w3 ← w3 - one;
  numBlk ← w3 / blkSize;
  w4 ← numBlk * blkSize;
  padBase ← w1;
  logBase ← padBase + w4 ]

/-- Phase 5.2: copy `D[0..m-1]` from `w0` to `padBase[0..m-1]` and pad `[m..mPad-1]` with `+1`
steps. -/
private def pm1PadCopyCode : Code .standard 28 := ram[
  w3 ← zero;
  while w3 < mLen do [
    w5 ← w0 + w3;
    w6 ← *w5;
    w5 ← padBase + w3;
    *w5 ← w6;
    w3 ← w3 + one
  ];
  w5 ← padBase + mLen;
  w5 ← w5 - one;
  w6 ← *w5;
  while w3 < w4 do [
    w6 ← w6 + one;
    w5 ← padBase + w3;
    *w5 ← w6;
    w3 ← w3 + one
  ] ]

/-- Phase 5.3: precompute `log2Tab[0..numBlk]` at `logBase`. -/
private def pm1LogTableCode : Code .standard 28 := ram[
  *logBase ← zero;
  w3 ← logBase + one;
  *w3 ← zero;
  w3 ← two;
  w4 ← numBlk + one;
  while w3 < w4 do [
    w5 ← w3 >>> one;
    w6 ← logBase + w5;
    w6 ← *w6;
    w6 ← w6 + one;
    w5 ← logBase + w3;
    *w5 ← w6;
    w3 ← w3 + one
  ] ]

/-- Inner loop of Phase 5.4: fill `rel[0..b-1]` at `w0` for mask `w2`. -/
private def pm1RelFillCode : Code .standard 28 := ram[
  *w0 ← blkSize;
  w3 ← zero;
  w4 ← blkSize - one;
  w6 ← blkSize;
  while w3 < w4 do [
    w5 ← w2 >>> w3;
    w5 ← w5 &&& one;
    if w5 = one then [ w6 ← w6 + one ] else [ w6 ← w6 - one ];
    w3 ← w3 + one;
    w5 ← w0 + w3;
    *w5 ← w6
  ] ]

/-- Innermost `j`-loop of Phase 5.4: fill `microTab[mask, i, i..b-1]` at row `w7`. -/
private def pm1MicroJLoop : Code .standard 28 := ram[
  w8 ← w0 + w3;
  w6 ← *w8;
  w5 ← w3;
  w4 ← w3;
  while w4 < blkSize do [
    w8 ← w0 + w4;
    w8 ← *w8;
    if w8 < w6 then [
      w6 ← w8;
      w5 ← w4
    ] else [
      w6 ← w6
    ];
    w9 ← w7 + w4;
    *w9 ← w5;
    w4 ← w4 + one
  ] ]

/-- Middle `i`-loop of Phase 5.4: fill all `(i, j)` entries for mask `w2`. -/
private def pm1MicroILoop : Code .standard 28 := ram[
  w3 ← zero;
  w7 ← w2 * blkSq;
  w7 ← microBase + w7;
  while w3 < blkSize do [
    ⟪pm1MicroJLoop⟫;
    w7 ← w7 + blkSize;
    w3 ← w3 + one
  ] ]

/-- Phase 5.4: build the Four-Russians micro-block table `microTab` for all masks `0..2^(b-1)-1`
and `0 ≤ i ≤ j < b`. -/
private def pm1MicroTableCode : Code .standard 28 := ram[
  w0 ← logBase + numBlk;
  w0 ← w0 + one;
  microBase ← w0 + blkSize;
  w8 ← blkSize - one;
  w1 ← one <<< w8;
  w8 ← w1 * blkSq;
  typeBase ← microBase + w8;
  w2 ← zero;
  while w2 < w1 do [
    ⟪pm1RelFillCode⟫;
    ⟪pm1MicroILoop⟫;
    w2 ← w2 + one
  ] ]

/-- Inner bit-loop of Phase 5.5: compute `(b - 1)`-bit block mask for block starting at `w1`. -/
private def pm1MaskBitLoop : Code .standard 28 := ram[
  w2 ← zero;
  w3 ← zero;
  while w3 < w9 do [
    w4 ← w1 + w3;
    w5 ← padBase + w4;
    w6 ← *w5;
    w5 ← w5 + one;
    w7 ← *w5;
    if w6 < w7 then [
      w8 ← one <<< w3;
      w2 ← w2 ||| w8
    ] else [
      w2 ← w2
    ];
    w3 ← w3 + one
  ] ]

/-- Phase 5.5: compute each block's `(b - 1)`-bit type mask at `typeBase` and initialize level `0`
of the macro sparse table at `stBase`. -/
private def pm1BlockTypeCode : Code .standard 28 := ram[
  stBase ← typeBase + numBlk;
  w0 ← zero;
  w1 ← zero;
  w9 ← blkSize - one;
  while w0 < numBlk do [
    ⟪pm1MaskBitLoop⟫;
    w4 ← typeBase + w0;
    *w4 ← w2;
    w5 ← w2 * blkSq;
    w5 ← w5 + w9;
    w5 ← microBase + w5;
    w5 ← *w5;
    w5 ← w1 + w5;
    w4 ← stBase + w0;
    *w4 ← w5;
    w1 ← w1 + blkSize;
    w0 ← w0 + one
  ] ]

/-- Inner column loop of Phase 5.6: fill one sparse-table level `k` (`rowCur` in `w6`). -/
private def pm1StColLoop : Code .standard 28 := ram[
  w8 ← zero;
  while w8 < w7 do [
    w9 ← w5 + w8;
    w0 ← *w9;
    w0 ← padBase + w0;
    w0 ← *w0;
    w9 ← w9 + w4;
    w2 ← *w9;
    w9 ← padBase + w2;
    w9 ← *w9;
    if w9 < w0 then [
      w9 ← w6 + w8;
      *w9 ← w2
    ] else [
      w9 ← w5 + w8;
      w2 ← *w9;
      w9 ← w6 + w8;
      *w9 ← w2
    ];
    w8 ← w8 + one
  ] ]

/-- Phase 5.6: build levels `1 .. maxLog` of the macro sparse table at `stBase`, leaving the end
address `pm1Base + pm1IndexSpace m` in `w2`. -/
private def pm1SparseTableCode : Code .standard 28 := ram[
  w0 ← logBase + numBlk;
  w0 ← *w0;
  w1 ← w0 + one;
  w3 ← one;
  w4 ← one;
  w5 ← stBase;
  w6 ← stBase + numBlk;
  while w3 < w1 do [
    w7 ← w4 + w4;
    w7 ← numBlk - w7;
    w7 ← w7 + one;
    ⟪pm1StColLoop⟫;
    w4 ← w4 + w4;
    w5 ← w6;
    w6 ← w6 + numBlk;
    w3 ← w3 + one
  ];
  w2 ← w6 ]

/-- Complete `O(m)` Farach-Colton–Bender `±1` RMQ preprocessing routine. -/
def pm1PreprocCode : Code .standard 28 :=
  .seq pm1BlockParamsCode <|
  .seq pm1PadCopyCode <|
  .seq pm1LogTableCode <|
  .seq pm1MicroTableCode <|
  .seq pm1BlockTypeCode pm1SparseTableCode

/-- Straight-line same-block lookup for `pm1QueryCode`. -/
private def pm1QuerySameCode : Code .standard 28 := ram[
  w7 ← typeBase + w3;
  w7 ← *w7;
  w7 ← w7 * blkSize;
  w7 ← w7 + w4;
  w7 ← w7 * blkSize;
  w7 ← w7 + w6;
  w7 ← microBase + w7;
  w7 ← *w7;
  w8 ← w3 * blkSize;
  w2 ← w8 + w7 ]

/-- Straight-line left/right partial-block lookups for `pm1QueryCode` when `bl < br`. -/
private def pm1QueryEndsCode : Code .standard 28 := ram[
  w7 ← typeBase + w3;
  w7 ← *w7;
  w7 ← w7 * blkSize;
  w7 ← w7 + w4;
  w7 ← w7 * blkSize;
  w8 ← blkSize - one;
  w7 ← w7 + w8;
  w7 ← microBase + w7;
  w7 ← *w7;
  w8 ← w3 * blkSize;
  w2 ← w8 + w7;
  w7 ← typeBase + w5;
  w7 ← *w7;
  w7 ← w7 * blkSq;
  w7 ← w7 + w6;
  w7 ← microBase + w7;
  w7 ← *w7;
  w8 ← w5 * blkSize;
  w4 ← w8 + w7;
  w7 ← padBase + w2;
  w7 ← *w7;
  w8 ← padBase + w4;
  w8 ← *w8;
  if w8 < w7 then [ w2 ← w4 ] else [ w2 ← w2 ] ]

/-- Straight-line macro sparse-table lookup for `pm1QueryCode` when `bl + 1 < br`. -/
private def pm1QueryMidCode : Code .standard 28 := ram[
  w4 ← w5 - w3;
  w6 ← logBase + w4;
  w6 ← *w6;
  w7 ← one <<< w6;
  w6 ← w6 * numBlk;
  w6 ← stBase + w6;
  w8 ← w6 + w3;
  w4 ← *w8;
  w8 ← padBase + w2;
  w8 ← *w8;
  w9 ← padBase + w4;
  w9 ← *w9;
  if w9 < w8 then [ w2 ← w4 ] else [ w2 ← w2 ];
  w8 ← w5 - w7;
  w8 ← w6 + w8;
  w4 ← *w8;
  w8 ← padBase + w2;
  w8 ← *w8;
  w9 ← padBase + w4;
  w9 ← *w9;
  if w9 < w8 then [ w2 ← w4 ] else [ w2 ← w2 ] ]

/-- Loop-free `O(1)` worst-case Farach-Colton–Bender `±1` RMQ query routine: reads `(l, r)` from
`(w0, w1)`, writes `pm1Query D m l r` to `w2`, leaves memory and registers `0..17` untouched. -/
def pm1QueryCode : Code .standard 28 := ram[
  w3 ← w0 / blkSize;
  w4 ← w0 % blkSize;
  w5 ← w1 / blkSize;
  w6 ← w1 % blkSize;
  if w3 = w5 then [
    ⟪pm1QuerySameCode⟫
  ] else [
    ⟪pm1QueryEndsCode⟫;
    w3 ← w3 + one;
    if w3 < w5 then [
      ⟪pm1QueryMidCode⟫
    ] else [
      w2 ← w2
    ]
  ] ]

/-- `pm1PreprocCode` never reads physical word width. -/
theorem pm1PreprocCode_not_readsWidth : ¬pm1PreprocCode.ReadsWidth := by decide

/-- `pm1PreprocCode` is deterministic (`rand`-free). -/
theorem pm1PreprocCode_isRandFree : pm1PreprocCode.IsRandFree := by decide

/-- `pm1QueryCode` never reads physical word width. -/
theorem pm1QueryCode_not_readsWidth : ¬pm1QueryCode.ReadsWidth := by decide

/-- `pm1QueryCode` is deterministic (`rand`-free). -/
theorem pm1QueryCode_isRandFree : pm1QueryCode.IsRandFree := by decide

/-! ### 5.2 Proofs for `pm1PreprocCode` and `O(1)` `pm1QueryCode` -/

/-- Any two registers separated by a threshold index are distinct. -/
private theorem reg_ne_of_lt {r s : Fin 28} {k : ℕ} (hr : r.val < k) (hs : k ≤ s.val) : r ≠ s :=
  fun h => by subst h; omega

private theorem reg_ne_of_ge {r s : Fin 28} {k : ℕ} (hr : k ≤ r.val) (hs : s.val < k) : r ≠ s :=
  fun h => by subst h; omega

/-- Helper: `r.val < 18` implies `r ≠ s` for any working register `s ∈ {w0..w9}`. -/
private theorem reg_ne_work {r s : Fin 28} (hr : r.val < 18) (hs : 18 ≤ s.val) : r ≠ s :=
  reg_ne_of_lt hr hs

private theorem pm1BlockParamsCode_spec {w m depthBase base : ℕ} (hm : 1 ≤ m)
    (hfit : Fits w (base + 10 * m + 2)) {x : Data 28}
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hm_reg : x.regs mLen = m) (hw0 : x.regs w0 = depthBase) (hw1 : x.regs w1 = base) :
    ∃ y, ExecWithin w pm1BlockParamsCode x y (4 * m + 16) ∧
      y.mem = x.mem ∧
      (∀ r : Fin 28, r.val < 4 ∨ (12 ≤ r.val ∧ r.val < 18) → y.regs r = x.regs r) ∧
      y.regs w0 = depthBase ∧
      y.regs blkSize = blockSize m ∧
      y.regs blkSq = blockSize m * blockSize m ∧
      y.regs numBlk = numBlocks m ∧
      y.regs w4 = paddedLen m ∧
      y.regs padBase = base ∧
      y.regs logBase = base + paddedLen m := by
  have hlog_lt : Nat.log 2 m < m := Nat.log_lt_self 2 (by omega)
  have hb_pos : 1 ≤ blockSize m := blockSize_pos m
  have hb_le : blockSize m ≤ m := blockSize_le hm
  have hbsq_le : blockSize m * blockSize m ≤ m := by
    have h1 := microTableSize_le hm
    have h2 : 1 ≤ numMasks m := Nat.two_pow_pos _
    nlinarith
  have hnb_le : numBlocks m ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  wram_exec [pm1BlockParamsCode, h0, h1, h2, hm_reg, hw0, hw1]
  let I (z : Data 28) : Prop :=
    z.mem = x.mem ∧
    (∀ r : Fin 28, r ≠ w3 → r ≠ w4 → z.regs r = x.regs r) ∧
    1 ≤ z.regs w3 ∧ z.regs w3 ≤ m ∧ z.regs w4 + Nat.log 2 (z.regs w3) = Nat.log 2 m
  refine WP.of_spec (ExecWithin.loop_invariant (T := 2) I (fun z => Nat.log 2 (z.regs w3))
    (by
      intro s ⟨hsm, hsf, hs3_ge, hs3_le, hs_sum⟩ hc
      have hs1 : s.regs one = 1 := (hsf one (by decide) (by decide)).trans h1
      have hgt1 : 1 < s.regs w3 := by simpa only [Cond.holds_lt, hs1] using hc
      have hshr : s.regs w3 >>> 1 = s.regs w3 / 2 := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
      have hlog_step : Nat.log 2 (s.regs w3) = Nat.log 2 (s.regs w3 / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by decide) (by omega)
      have hf_div : Fits w (s.regs w3 / 2) := hfit.of_le (by omega)
      have hf_w4 : Fits w (s.regs w4 + 1) := hfit.of_le (by omega)
      wram_exec [hs1, hshr, hf_div, hf_w4]
      refine ⟨⟨hsm, fun r hr3 hr4 => by wram_simp [hr3, hr4, hsf r hr3 hr4],
        by wram_simp; omega, by wram_simp; omega, by wram_simp; omega⟩, by wram_simp; omega⟩)
    ⟨rfl, fun r hr3 hr4 => by wram_simp [hr3, hr4], hm, le_rfl, by wram_simp⟩) ?_
  rintro z ⟨⟨hzm, hzf, _, _, hz_sum⟩, hnc⟩
  have hz0 : z.regs zero = 0 := (hzf zero (by decide) (by decide)).trans h0
  have hz1 : z.regs one = 1 := (hzf one (by decide) (by decide)).trans h1
  have hz2 : z.regs two = 2 := (hzf two (by decide) (by decide)).trans h2
  have hzmL : z.regs mLen = m := (hzf mLen (by decide) (by decide)).trans hm_reg
  have hzw0 : z.regs w0 = depthBase := (hzf w0 (by decide) (by decide)).trans hw0
  have hzw1 : z.regs w1 = base := (hzf w1 (by decide) (by decide)).trans hw1
  have hz3_eq : z.regs w3 = 1 := by simp only [Cond.holds_lt, hz1, not_lt] at hnc; omega
  have hzw4 : z.regs w4 = Nat.log 2 m := by
    rw [hz3_eq, Nat.log_one_right, add_zero] at hz_sum; exact hz_sum
  have hf_half : Fits w (Nat.log 2 m / 2) := hfit.of_le (by omega)
  have hf_b : Fits w (blockSize m) := hfit.of_le (by omega)
  have hf_bsq : Fits w (blockSize m * blockSize m) := hfit.of_le (by omega)
  have hf_m1 : Fits w (m + 1) := hfit.of_le (by omega)
  have hf_mb : Fits w (m + blockSize m) := hfit.of_le (by omega)
  have hf_mb1 : Fits w (m + blockSize m - 1) := hfit.of_le (by omega)
  have hf_nb : Fits w (numBlocks m) := hfit.of_le (by omega)
  have hf_mp : Fits w (paddedLen m) := hfit.of_le (by omega)
  have hf_logb : Fits w (base + paddedLen m) := hfit.of_le (by omega)
  have hf_bm : Fits w (base + m) := hfit.of_le (by omega)
  have hf_bmm : Fits w (base + m / 1 * 1) := hfit.of_le (by simp; omega)
  have hf_m1b : Fits w (m + Nat.log 2 m / 2) := hfit.of_le (by omega)
  have hf_m1b1 : Fits w (m + Nat.log 2 m / 2 - 1) := hfit.of_le (by omega)
  wram_exec [hzw4, hz0, hz1, hz2, hzmL, hzw0, hzw1, hf_half, hf_b, hf_bsq, hf_m1, hf_mb, hf_mb1,
    hf_nb, hf_mp, hf_logb, hf_bm, hf_bmm, hf_m1b, hf_m1b1]
  · have hb1 : blockSize m = 1 := by unfold blockSize; omega
    have hnb_eq : m / 1 = numBlocks m := by unfold numBlocks; rw [hb1]; simp
    have hmp_eq : m / 1 * 1 = paddedLen m := by unfold paddedLen numBlocks; rw [hb1]; simp
    refine ⟨hzm, fun r hr => ?_, by wram_simp [hzw0],
      by wram_simp [hb1], by wram_simp [hb1], by wram_simp; exact hnb_eq,
      by wram_simp; exact hmp_eq, by wram_simp, by wram_simp [hmp_eq]⟩
    have hr3 : r ≠ w3 := fun h => by subst h; dsimp [w3] at hr; omega
    have hr4 : r ≠ w4 := fun h => by subst h; dsimp [w4] at hr; omega
    have hr_bs : r ≠ blkSize := fun h => by subst h; dsimp [blkSize] at hr; omega
    have hr_bsq : r ≠ blkSq := fun h => by subst h; dsimp [blkSq] at hr; omega
    have hr_nb : r ≠ numBlk := fun h => by subst h; dsimp [numBlk] at hr; omega
    have hr_pb : r ≠ padBase := fun h => by subst h; dsimp [padBase] at hr; omega
    have hr_lb : r ≠ logBase := fun h => by subst h; dsimp [logBase] at hr; omega
    wram_simp [hr3, hr4, hr_bs, hr_bsq, hr_nb, hr_pb, hr_lb, hzf r hr3 hr4]
  · have hb_eq : Nat.log 2 m / 2 = blockSize m := by unfold blockSize; omega
    have hnb_eq : (m + Nat.log 2 m / 2 - 1) / (Nat.log 2 m / 2) = numBlocks m := by
      unfold numBlocks; rw [hb_eq]
    have hmp_eq : (m + Nat.log 2 m / 2 - 1) / (Nat.log 2 m / 2) * (Nat.log 2 m / 2) =
        paddedLen m := by
      unfold paddedLen numBlocks; rw [hb_eq]
    have hbsq_eq : (Nat.log 2 m / 2) * (Nat.log 2 m / 2) = blockSize m * blockSize m := by
      rw [hb_eq]
    refine ⟨hzm, fun r hr => ?_, by wram_simp [hzw0],
      by wram_simp [hb_eq], by wram_simp [hbsq_eq], by wram_simp [hnb_eq],
      by wram_simp [hmp_eq], by wram_simp, by wram_simp [hmp_eq]⟩
    have hr3 : r ≠ w3 := fun h => by subst h; dsimp [w3] at hr; omega
    have hr4 : r ≠ w4 := fun h => by subst h; dsimp [w4] at hr; omega
    have hr_bs : r ≠ blkSize := fun h => by subst h; dsimp [blkSize] at hr; omega
    have hr_bsq : r ≠ blkSq := fun h => by subst h; dsimp [blkSq] at hr; omega
    have hr_nb : r ≠ numBlk := fun h => by subst h; dsimp [numBlk] at hr; omega
    have hr_pb : r ≠ padBase := fun h => by subst h; dsimp [padBase] at hr; omega
    have hr_lb : r ≠ logBase := fun h => by subst h; dsimp [logBase] at hr; omega
    wram_simp [hr3, hr4, hr_bs, hr_bsq, hr_nb, hr_pb, hr_lb, hzf r hr3 hr4]
  · have hb_eq : Nat.log 2 m / 2 = blockSize m := by unfold blockSize; omega
    rw [hb_eq]; exact hf_bsq
  · have hb_eq : Nat.log 2 m / 2 = blockSize m := by unfold blockSize; omega
    have hmp_eq : (m + Nat.log 2 m / 2 - 1) / (Nat.log 2 m / 2) * (Nat.log 2 m / 2) =
        paddedLen m := by
      unfold paddedLen numBlocks; rw [hb_eq]
    rw [hmp_eq]; exact hf_mp
  · have hb_eq : Nat.log 2 m / 2 = blockSize m := by unfold blockSize; omega
    have hmp_eq : (m + Nat.log 2 m / 2 - 1) / (Nat.log 2 m / 2) * (Nat.log 2 m / 2) =
        paddedLen m := by
      unfold paddedLen numBlocks; rw [hb_eq]
    rw [hmp_eq]; exact hf_logb

private theorem pm1PadCopyCode_spec {w m depthBase base : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hdisj : depthBase + m ≤ base)
    (hfit : Fits w (base + 10 * m + 2))
    (hfitD : Fits w (D (m - 1) + blockSize m))
    {x : Data 28}
    (hD : ∀ i < m, x.mem (depthBase + i) = D i)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1)
    (hm_reg : x.regs mLen = m) (hw0 : x.regs w0 = depthBase)
    (hpad : x.regs padBase = base) (hw4 : x.regs w4 = paddedLen m) :
    ∃ y, ExecWithin w pm1PadCopyCode x y (14 * m + 8) ∧
      (∀ i < paddedLen m, y.mem (base + i) = padDepth D m i) ∧
      (∀ a, ¬(base ≤ a ∧ a < base + paddedLen m) → y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) := by
  have hmp_ge : m ≤ paddedLen m := le_paddedLen hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hmp_sub : paddedLen m - m < blockSize m := by
    unfold paddedLen numBlocks
    have hb := blockSize_pos m
    have hmul : (m + blockSize m - 1) / blockSize m * blockSize m ≤ m + blockSize m - 1 :=
      Nat.div_mul_le_self _ _
    omega
  wram_exec [pm1PadCopyCode, h0, h1, hm_reg, hw0, hpad, hw4]
  let P1 (j : ℕ) (z : Data 28) : Prop :=
    (∀ r : Fin 28, r ≠ w3 → r ≠ w5 → r ≠ w6 → z.regs r = x.regs r) ∧
    (∀ i < j, z.mem (base + i) = D i) ∧
    (∀ a, ¬(base ≤ a ∧ a < base + j) → z.mem a = x.mem a)
  refine WP.of_spec (ExecWithin.loop_count (T := 5) (N := m) (index := w3) (limit := mLen) P1
    (fun z hz => (hz.1 mLen (by decide) (by decide) (by decide)).trans hm_reg)
    (fun z ⟨hzf, hzm, hzout⟩ hlt => by
      have hz1 : z.regs one = 1 := (hzf one (by decide) (by decide) (by decide)).trans h1
      have hzw0 : z.regs w0 = depthBase := (hzf w0 (by decide) (by decide) (by decide)).trans hw0
      have hzpad : z.regs padBase = base :=
        (hzf padBase (by decide) (by decide) (by decide)).trans hpad
      have hmem_src : z.mem (depthBase + z.regs w3) = D (z.regs w3) := by
        rw [hzout (depthBase + z.regs w3) (by omega)]
        exact hD (z.regs w3) hlt
      have hf1 : Fits w (depthBase + z.regs w3) := hfit.of_le (by omega)
      have hf2 : Fits w (base + z.regs w3) := hfit.of_le (by omega)
      have hf3 : Fits w (z.regs w3 + 1) := hfit.of_le (by omega)
      wram_exec [hz1, hzw0, hzpad, hmem_src, hf1, hf2, hf3]
      obtain ⟨hm', hout'⟩ := prefix_write_step (m₀ := x.mem) (e := D) hzm hzout rfl
      refine ⟨⟨fun r hr3 hr5 hr6 => by wram_simp [hr3, hr5, hr6, hzf r hr3 hr5 hr6],
        hm', hout'⟩, by wram_simp⟩)
    (by wram_simp; omega)
    ⟨fun r hr3 _ _ => by wram_simp [hr3], fun _ hi => by wram_simp at hi, fun _ _ => rfl⟩) ?_
  rintro z₁ ⟨⟨hz1f, hz1m, hz1out⟩, hz1_w3⟩
  have hz1_one : z₁.regs one = 1 := (hz1f one (by decide) (by decide) (by decide)).trans h1
  have hz1_mL : z₁.regs mLen = m := (hz1f mLen (by decide) (by decide) (by decide)).trans hm_reg
  have hz1_pad : z₁.regs padBase = base :=
    (hz1f padBase (by decide) (by decide) (by decide)).trans hpad
  have hz1_w4 : z₁.regs w4 = paddedLen m :=
    (hz1f w4 (by decide) (by decide) (by decide)).trans hw4
  have hmem_last : z₁.mem (base + m - 1) = D (m - 1) := by
    have heq : base + m - 1 = base + (m - 1) := by omega
    rw [heq]; exact hz1m (m - 1) (by omega)
  have hf_bm : Fits w (base + m) := hfit.of_le (by omega)
  have hf_bm1 : Fits w (base + m - 1) := hfit.of_le (by omega)
  wram_exec [hz1_one, hz1_mL, hz1_pad, hz1_w4, hmem_last, hf_bm, hf_bm1]
  let P2 (j : ℕ) (z : Data 28) : Prop :=
    m ≤ j ∧
    (∀ r : Fin 28, r ≠ w3 → r ≠ w5 → r ≠ w6 → z.regs r = x.regs r) ∧
    z.regs w6 = D (m - 1) + (j - m) ∧
    (∀ i < j, z.mem (base + i) = padDepth D m i) ∧
    (∀ a, ¬(base ≤ a ∧ a < base + j) → z.mem a = x.mem a)
  refine WP.of_spec (ExecWithin.loop_count (T := 4) (N := paddedLen m) (index := w3)
    (limit := w4) P2
    (fun z hz => (hz.2.1 w4 (by decide) (by decide) (by decide)).trans hw4)
    (fun z ⟨hj_ge, hzf, hzw6, hzm, hzout⟩ hlt => by
      have hz1 : z.regs one = 1 := (hzf one (by decide) (by decide) (by decide)).trans h1
      have hzpad : z.regs padBase = base :=
        (hzf padBase (by decide) (by decide) (by decide)).trans hpad
      have hf_v : Fits w (z.regs w6 + 1) := hfitD.of_le (by omega)
      have hf_a : Fits w (base + z.regs w3) := hfit.of_le (by omega)
      have hf_i : Fits w (z.regs w3 + 1) := hfit.of_le (by omega)
      wram_exec [hz1, hzpad, hf_v, hf_a, hf_i]
      have hpad_val : z.regs w6 + 1 = padDepth D m (z.regs w3) := by
        unfold padDepth
        have hnotlt : ¬(z.regs w3 < m) := by omega
        simp only [hnotlt, ↓reduceIte]
        omega
      obtain ⟨hm', hout'⟩ := prefix_write_step (m₀ := x.mem) (e := padDepth D m)
        (z := Function.update z.mem (base + z.regs w3) (z.regs w6 + 1)) hzm hzout
        (by rw [hpad_val])
      refine ⟨⟨by omega, fun r hr3 hr5 hr6 => by wram_simp [hr3, hr5, hr6, hzf r hr3 hr5 hr6],
        by wram_simp; omega, hm', hout'⟩, by wram_simp⟩)
    (by wram_simp [hz1_w3, hmp_ge])
    ⟨by wram_simp [hz1_w3]; exact le_rfl,
     fun r hr3 hr5 hr6 => by wram_simp [hr3, hr5, hr6, hz1f r hr3 hr5 hr6],
     by wram_simp [hz1_w3],
     fun i hi => by
       have hi' : i < m := by wram_simp [hz1_w3] at hi; exact hi
       rw [padDepth_of_lt D hi']; exact hz1m i hi',
     fun a ha => by
       have ha' : ¬(base ≤ a ∧ a < base + m) := by wram_simp [hz1_w3] at ha; exact ha
       exact hz1out a ha'⟩) ?_
  rintro y ⟨⟨_, hyf, _, hym, hyout⟩, _⟩
  refine ⟨by wram_simp [hz1_w3]; omega, hym, hyout, fun r hr => ?_⟩
  exact hyf r (reg_ne_work hr (by decide)) (reg_ne_work hr (by decide))
    (reg_ne_work hr (by decide))

private theorem pm1LogTableCode_spec {w m base : ℕ} (hm : 1 ≤ m)
    (hfit : Fits w (base + 10 * m + 2)) {x : Data 28}
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hnb : x.regs numBlk = numBlocks m) (hlog : x.regs logBase = base + paddedLen m) :
    ∃ y, ExecWithin w pm1LogTableCode x y (9 * m + 7) ∧
      (∀ i ≤ numBlocks m, y.mem (base + paddedLen m + i) = Nat.log 2 i) ∧
      (∀ a, ¬(base + paddedLen m ≤ a ∧ a < base + paddedLen m + (numBlocks m + 1)) →
        y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) := by
  set lb := base + paddedLen m
  set nb := numBlocks m
  have hnb_pos : 1 ≤ nb := numBlocks_pos hm
  have hnb_le : nb ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hf_lb1 : Fits w (lb + 1) := hfit.of_le (by omega)
  have hf_nb1 : Fits w (nb + 1) := hfit.of_le (by omega)
  wram_exec [pm1LogTableCode, h0, h1, h2, hnb, hlog, hf_lb1, hf_nb1]
  let P (j : ℕ) (z : Data 28) : Prop :=
    2 ≤ j ∧
    (∀ r : Fin 28, r ≠ w3 → r ≠ w4 → r ≠ w5 → r ≠ w6 → z.regs r = x.regs r) ∧
    z.regs w4 = nb + 1 ∧
    (∀ i < j, z.mem (lb + i) = Nat.log 2 i) ∧
    (∀ a, ¬(lb ≤ a ∧ a < lb + j) → z.mem a = x.mem a)
  refine WP.of_spec (ExecWithin.loop_count (T := 7) (N := nb + 1) (index := w3) (limit := w4) P
    (fun z hz => hz.2.2.1)
    (fun z ⟨hj2, hzf, hzw4, hzm, hzout⟩ hlt => by
      have hz1 : z.regs one = 1 :=
        (hzf one (by decide) (by decide) (by decide) (by decide)).trans h1
      have hzlb : z.regs logBase = lb :=
        (hzf logBase (by decide) (by decide) (by decide) (by decide)).trans hlog
      have hshr : z.regs w3 >>> 1 = z.regs w3 / 2 := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
      have hhalf_lt : z.regs w3 / 2 < z.regs w3 := Nat.div_lt_self (by omega) (by decide)
      have hmem_half : z.mem (lb + z.regs w3 / 2) = Nat.log 2 (z.regs w3 / 2) :=
        hzm (z.regs w3 / 2) hhalf_lt
      have hlog_eq : Nat.log 2 (z.regs w3 / 2) + 1 = Nat.log 2 (z.regs w3) :=
        (Nat.log_of_one_lt_of_le (by decide) (by omega)).symm
      have hlog_le : Nat.log 2 (z.regs w3) ≤ z.regs w3 :=
        le_of_lt (Nat.log_lt_self 2 (by omega))
      have hf1 : Fits w (z.regs w3 / 2) := hfit.of_le (by omega)
      have hf2 : Fits w (lb + z.regs w3 / 2) := hfit.of_le (by omega)
      have hf3 : Fits w (Nat.log 2 (z.regs w3 / 2) + 1) := hfit.of_le (by omega)
      have hf4 : Fits w (lb + z.regs w3) := hfit.of_le (by omega)
      have hf5 : Fits w (z.regs w3 + 1) := hfit.of_le (by omega)
      wram_exec [hz1, hzlb, hshr, hmem_half, hf1, hf2, hf3, hf4, hf5]
      obtain ⟨hm', hout'⟩ := prefix_write_step (m₀ := x.mem) (e := Nat.log 2)
        (z := Function.update z.mem (lb + z.regs w3) (Nat.log 2 (z.regs w3 / 2) + 1))
        hzm hzout (by rw [hlog_eq])
      refine ⟨⟨by omega, fun r hr3 hr4 hr5 hr6 => by
          wram_simp [hr3, hr4, hr5, hr6, hzf r hr3 hr4 hr5 hr6],
        by wram_simp [hzw4], hm', hout'⟩, by wram_simp⟩)
    (by wram_simp; omega)
    ⟨by wram_simp,
     fun r hr3 hr4 _ _ => by wram_simp [hr3, hr4],
     by wram_simp,
     fun i hi => by
       have hi2 : i < 2 := by wram_simp at hi; exact hi
       rcases i with _ | _ | i
       · wram_simp [show lb + 0 ≠ lb + 1 by omega]; rfl
       · wram_simp; rfl
       · omega,
     fun a ha => by
       have ha2 : ¬(lb ≤ a ∧ a < lb + 2) := by wram_simp at ha; exact ha
       wram_simp [show a ≠ lb + 1 by omega, show a ≠ lb by omega]⟩) ?_
  rintro y ⟨⟨_, hyf, _, hym, hyout⟩, _⟩
  refine ⟨by wram_simp; omega, fun i hi => hym i (by omega), hyout, fun r hr => ?_⟩
  exact hyf r (reg_ne_work hr (by decide)) (reg_ne_work hr (by decide))
    (reg_ne_work hr (by decide)) (reg_ne_work hr (by decide))

private theorem pm1RelFillCode_spec {w b relBase mk : ℕ} (hb : 1 ≤ b)
    (hfit_rel : Fits w (relBase + b)) (hfit_b : Fits w (2 * b)) (hfit_mk : Fits w mk)
    {z : Data 28}
    (hz0 : z.regs zero = 0) (hz1 : z.regs one = 1) (hzb : z.regs blkSize = b)
    (hzw0 : z.regs w0 = relBase) (hzw2 : z.regs w2 = mk) :
    ∃ s, ExecWithin w pm1RelFillCode z s (11 * (b - 1) + 6) ∧
      (∀ r : Fin 28, r ≠ w3 → r ≠ w4 → r ≠ w5 → r ≠ w6 → s.regs r = z.regs r) ∧
      (∀ u < b, s.mem (relBase + u) = relDepth b mk u) ∧
      (∀ a, ¬(relBase ≤ a ∧ a < relBase + b) → s.mem a = z.mem a) := by
  have hf_b1 : Fits w (b - 1) := hfit_b.of_le (by omega)
  wram_exec [pm1RelFillCode, hz0, hz1, hzb, hzw0, hzw2, hf_b1]
  let Prel (t : ℕ) (s : Data 28) : Prop :=
    t ≤ b - 1 ∧
    (∀ r : Fin 28, r ≠ w3 → r ≠ w4 → r ≠ w5 → r ≠ w6 → s.regs r = z.regs r) ∧
    s.regs w4 = b - 1 ∧
    s.regs w6 = relDepth b mk t ∧
    (∀ u ≤ t, s.mem (relBase + u) = relDepth b mk u) ∧
    (∀ a, ¬(relBase ≤ a ∧ a < relBase + (t + 1)) → s.mem a = z.mem a)
  refine WP.of_spec (ExecWithin.loop_count (T := 9) (N := b - 1) (index := w3) (limit := w4)
    Prel (fun s hs => hs.2.2.1)
    (fun s ⟨ht_le, hsf, hsw4, hsw6, hsm, hsout⟩ hlt => by
      have hs1 : s.regs one = 1 :=
        (hsf one (by decide) (by decide) (by decide) (by decide)).trans hz1
      have hsw0 : s.regs w0 = relBase :=
        (hsf w0 (by decide) (by decide) (by decide) (by decide)).trans hzw0
      have hsw2 : s.regs w2 = mk :=
        (hsf w2 (by decide) (by decide) (by decide) (by decide)).trans hzw2
      have hshr_le : mk >>> s.regs w3 ≤ mk := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
      have hbit_eq : (mk >>> s.regs w3) &&& 1 = if mk.testBit (s.regs w3) then 1 else 0 := by
        rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
        by_cases h : mk / 2 ^ s.regs w3 % 2 = 1
        · simp [h]
        · have h0' : mk / 2 ^ s.regs w3 % 2 = 0 := by omega
          simp [h0']
      have hrel_bnd := relDepth_bounds b mk (s.regs w3) (by omega)
      have hf_shr : Fits w (mk >>> s.regs w3) := hfit_mk.of_le hshr_le
      have hf_and : Fits w ((mk >>> s.regs w3) &&& 1) :=
        hfit_b.of_le (by rw [hbit_eq]; split_ifs <;> omega)
      have hf_rp : Fits w (relDepth b mk (s.regs w3) + 1) := hfit_b.of_le (by omega)
      have hf_rm : Fits w (relDepth b mk (s.regs w3) - 1) := hfit_b.of_le (by omega)
      have hf_t1 : Fits w (s.regs w3 + 1) := hfit_b.of_le (by omega)
      have hf_ad : Fits w (relBase + (s.regs w3 + 1)) := hfit_rel.of_le (by omega)
      wram_exec [hs1, hsw0, hsw2, hsw6, hbit_eq, hf_shr, hf_and, hf_rp, hf_rm, hf_t1, hf_ad]
      · have htb : mk.testBit (s.regs w3) = true := by
          by_contra hf; simp only [Bool.not_eq_true] at hf; simp [hf] at hc
        have hnext : relDepth b mk (s.regs w3 + 1) = relDepth b mk (s.regs w3) + 1 := by
          simp [relDepth, htb]
        refine ⟨⟨by omega, fun r hr3 hr4 hr5 hr6 => by
            wram_simp [hr3, hr4, hr5, hr6, hsf r hr3 hr4 hr5 hr6],
          by wram_simp [hsw4], by wram_simp [hnext], fun u hu => ?_, fun a ha => ?_⟩,
          by wram_simp⟩
        · by_cases hue : u = s.regs w3 + 1
          · subst hue; wram_simp [hnext]
          · wram_simp [show relBase + u ≠ relBase + (s.regs w3 + 1) by omega]
            exact hsm u (by omega)
        · wram_simp [show a ≠ relBase + (s.regs w3 + 1) by omega]
          exact hsout a (by omega)
      · have htb : mk.testBit (s.regs w3) = false := by
          by_contra ht; simp only [Bool.not_eq_false] at ht; simp [ht] at hc
        have hnext : relDepth b mk (s.regs w3 + 1) = relDepth b mk (s.regs w3) - 1 := by
          simp [relDepth, htb]
        refine ⟨⟨by omega, fun r hr3 hr4 hr5 hr6 => by
            wram_simp [hr3, hr4, hr5, hr6, hsf r hr3 hr4 hr5 hr6],
          by wram_simp [hsw4], by wram_simp [hnext], fun u hu => ?_, fun a ha => ?_⟩,
          by wram_simp⟩
        · by_cases hue : u = s.regs w3 + 1
          · subst hue; wram_simp [hnext]
          · wram_simp [show relBase + u ≠ relBase + (s.regs w3 + 1) by omega]
            exact hsm u (by omega)
        · wram_simp [show a ≠ relBase + (s.regs w3 + 1) by omega]
          exact hsout a (by omega))
    (by wram_simp; omega)
    ⟨by wram_simp; omega,
     fun r hr3 hr4 _ hr6 => by wram_simp [hr3, hr4, hr6],
     by wram_simp,
     by wram_simp [relDepth],
     fun u hu => by
       have hu0 : u = 0 := by wram_simp at hu; omega
       subst hu0; wram_simp [relDepth],
     fun a ha => by
       have ha' : a ≠ relBase := by wram_simp at ha; omega
       wram_simp [ha']⟩) ?_
  rintro s ⟨⟨_, hsf, _, _, hsm, hsout⟩, _⟩
  refine ⟨by wram_simp; omega, hsf, fun u hu => hsm u (by omega), fun a ha => hsout a (by omega)⟩

private theorem pm1MicroJLoop_spec {w b relBase rowBase mk ii : ℕ}
    (hii : ii < b) (hdisj : relBase + b ≤ rowBase)
    (hfit_row : Fits w (rowBase + b))
    {s : Data 28}
    (hs1 : s.regs one = 1) (hsb : s.regs blkSize = b)
    (hsw0 : s.regs w0 = relBase) (hsw3 : s.regs w3 = ii) (hsw7 : s.regs w7 = rowBase)
    (hsrel : ∀ u < b, s.mem (relBase + u) = relDepth b mk u) :
    ∃ t, ExecWithin w pm1MicroJLoop s t (14 * b + 6) ∧
      (∀ r : Fin 28, r ≠ w4 → r ≠ w5 → r ≠ w6 → r ≠ w8 → r ≠ w9 → t.regs r = s.regs r) ∧
      (∀ j' < b, ii ≤ j' → t.mem (rowBase + j') = microEntry b mk ii j') ∧
      (∀ a, ¬(rowBase + ii ≤ a ∧ a < rowBase + b) → t.mem a = s.mem a) := by
  have hmem_ii : s.mem (relBase + ii) = relDepth b mk ii := hsrel ii hii
  have hf_ri : Fits w (relBase + ii) := hfit_row.of_le (by omega)
  wram_exec [pm1MicroJLoop, hs1, hsb, hsw0, hsw3, hsw7, hmem_ii, hf_ri]
  let Pj (jj : ℕ) (t : Data 28) : Prop :=
    ii ≤ jj ∧ jj ≤ b ∧
    (∀ r : Fin 28, r ≠ w4 → r ≠ w5 → r ≠ w6 → r ≠ w8 → r ≠ w9 → t.regs r = s.regs r) ∧
    (∀ hpos : ii < jj,
      t.regs w5 = microEntry b mk ii (jj - 1) ∧
      t.regs w6 = relDepth b mk (microEntry b mk ii (jj - 1))) ∧
    (jj = ii → t.regs w5 = ii ∧ t.regs w6 = relDepth b mk ii) ∧
    (∀ j' < jj, ii ≤ j' → t.mem (rowBase + j') = microEntry b mk ii j') ∧
    (∀ a, ¬(rowBase + ii ≤ a ∧ a < rowBase + jj) → t.mem a = s.mem a)
  refine WP.of_spec (ExecWithin.loop_count (T := 12) (N := b) (index := w4) (limit := blkSize) Pj
    (fun t ht => (ht.2.2.1 blkSize (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hsb)
    (fun t ⟨hjj_ge, hjj_le, htf, htpos, hteq, htmic, htout⟩ hjj_lt => by
      have ht1 : t.regs one = 1 :=
        (htf one (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1
      have htw0 : t.regs w0 = relBase :=
        (htf w0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsw0
      have htw7 : t.regs w7 = rowBase :=
        (htf w7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsw7
      have hmem_jj : t.mem (relBase + t.regs w4) = relDepth b mk (t.regs w4) := by
        rw [htout _ (by omega)]; exact hsrel (t.regs w4) hjj_lt
      have hf_rj : Fits w (relBase + t.regs w4) := hfit_row.of_le (by omega)
      have hf_addr : Fits w (rowBase + t.regs w4) := hfit_row.of_le (by omega)
      have hf_j1 : Fits w (t.regs w4 + 1) := hfit_row.of_le (by omega)
      have hstep_val :
          (if relDepth b mk (t.regs w4) < t.regs w6 then t.regs w4 else t.regs w5) =
            microEntry b mk ii (t.regs w4) := by
        by_cases hji : t.regs w4 = ii
        · obtain ⟨h5, h6⟩ := hteq hji
          rw [h5, h6, hji]
          simp [microEntry, rmqArgmin, rmqArgminAux]
        · obtain ⟨h5, h6⟩ := htpos (by omega)
          rw [h5, h6]
          have hd : t.regs w4 - ii = (t.regs w4 - 1 - ii) + 1 := by omega
          have hjj_eq : ii + (t.regs w4 - 1 - ii) + 1 = t.regs w4 := by omega
          unfold microEntry rmqArgmin
          rw [hd]; dsimp only [rmqArgminAux]; rw [hjj_eq]
      wram_exec [ht1, htw0, htw7, hmem_jj, hf_rj, hf_addr, hf_j1]
      · have hme : t.regs w4 = microEntry b mk ii (t.regs w4) := by
          simpa only [hc, ↓reduceIte] using hstep_val
        refine ⟨⟨by omega, by omega,
          fun r hr4 hr5 hr6 hr8 hr9 => by
            wram_simp [hr4, hr5, hr6, hr8, hr9, htf r hr4 hr5 hr6 hr8 hr9],
          fun _ => ⟨by wram_simp; exact hme, by wram_simp; rw [← hme]⟩,
          fun _ => by omega,
          fun j' hj'1 hj'2 => ?_, fun a ha => ?_⟩, by wram_simp⟩
        · by_cases hje : j' = t.regs w4
          · subst hje; wram_simp; exact hme
          · wram_simp [show rowBase + j' ≠ rowBase + t.regs w4 by omega]
            exact htmic j' (by omega) hj'2
        · wram_simp [show a ≠ rowBase + t.regs w4 by omega]
          exact htout a (by omega)
      · have hme : t.regs w5 = microEntry b mk ii (t.regs w4) := by
          simpa only [hc, ↓reduceIte] using hstep_val
        have hval_eq : t.regs w6 = relDepth b mk (microEntry b mk ii (t.regs w4)) := by
          by_cases hji : t.regs w4 = ii
          · obtain ⟨h5, h6⟩ := hteq hji; rw [← hme, h5, h6]
          · obtain ⟨h5, h6⟩ := htpos (by omega); rw [← hme, h5, h6]
        refine ⟨⟨by omega, by omega,
          fun r hr4 hr5 hr6 hr8 hr9 => by
            wram_simp [hr4, hr5, hr6, hr8, hr9, htf r hr4 hr5 hr6 hr8 hr9],
          fun _ => ⟨by wram_simp; exact hme, by wram_simp; exact hval_eq⟩,
          fun _ => by omega,
          fun j' hj'1 hj'2 => ?_, fun a ha => ?_⟩, by wram_simp⟩
        · by_cases hje : j' = t.regs w4
          · subst hje; wram_simp; exact hme
          · wram_simp [show rowBase + j' ≠ rowBase + t.regs w4 by omega]
            exact htmic j' (by omega) hj'2
        · wram_simp [show a ≠ rowBase + t.regs w4 by omega]
          exact htout a (by omega))
    (by wram_simp; omega)
    ⟨by wram_simp; exact le_rfl, by wram_simp; omega,
     fun r hr4 hr5 hr6 hr8 _ => by wram_simp [hr4, hr5, hr6, hr8],
     fun h => by wram_simp at h,
     fun _ => ⟨by wram_simp, by wram_simp⟩,
     fun j' hj1 hj2 => by wram_simp at hj1; omega,
     fun _ _ => rfl⟩) ?_
  rintro t ⟨⟨_, _, htf, _, _, htmic, htout⟩, _⟩
  refine ⟨by wram_simp; omega, htf, htmic, htout⟩

private theorem pm1MicroILoop_spec {w b relBase mb mk : ℕ} (hb : 1 ≤ b)
    (hdisj : relBase + b ≤ mb) (hfit_end : Fits w (mb + (mk + 1) * (b * b)))
    {s1 : Data 28}
    (hs0 : s1.regs zero = 0) (hs1 : s1.regs one = 1)
    (hsb : s1.regs blkSize = b) (hsbSq : s1.regs blkSq = b * b)
    (hsmb : s1.regs microBase = mb) (hsw0 : s1.regs w0 = relBase) (hsw2 : s1.regs w2 = mk)
    (hsrel : ∀ u < b, s1.mem (relBase + u) = relDepth b mk u) :
    ∃ s2, ExecWithin w pm1MicroILoop s1 s2 (14 * (b * b) + 10 * b + 5) ∧
      (∀ r : Fin 28, r.val < 21 → s2.regs r = s1.regs r) ∧
      (∀ i < b, ∀ j < b, i ≤ j →
        s2.mem (mb + (mk * b + i) * b + j) = microEntry b mk i j) ∧
      (∀ a, ¬(mb + mk * (b * b) ≤ a ∧ a < mb + (mk + 1) * (b * b)) → s2.mem a = s1.mem a) := by
  have hmk_le : mk * (b * b) + b * b = (mk + 1) * (b * b) := by ring
  have hf_mkb : Fits w (mk * (b * b)) := hfit_end.of_le (by omega)
  have hf_row0 : Fits w (mb + mk * (b * b)) := hfit_end.of_le (by omega)
  wram_exec [pm1MicroILoop, hs0, hs1, hsb, hsbSq, hsmb, hsw0, hsw2, hf_mkb, hf_row0]
  let Pi (ii : ℕ) (s : Data 28) : Prop :=
    ii ≤ b ∧
    (∀ r : Fin 28, r.val < 21 → s.regs r = s1.regs r) ∧
    s.regs w7 = mb + (mk * b + ii) * b ∧
    (∀ u < b, s.mem (relBase + u) = relDepth b mk u) ∧
    (∀ i' < ii, ∀ j' < b, i' ≤ j' →
      s.mem (mb + (mk * b + i') * b + j') = microEntry b mk i' j') ∧
    (∀ a, ¬(mb + mk * (b * b) ≤ a ∧ a < mb + (mk * b + ii) * b) → s.mem a = s1.mem a)
  refine WP.of_spec (ExecWithin.loop_count (T := 14 * b + 8) (N := b) (index := w3)
    (limit := blkSize) Pi (fun s hs => (hs.2.1 blkSize (by decide)).trans hsb)
    (fun s ⟨hii_le, hsf, hsw7, hsrel', hsmic, hsout⟩ hii_lt => by
      set ii := s.regs w3
      have hs1' : s.regs one = 1 := (hsf one (by decide)).trans hs1
      have hsb' : s.regs blkSize = b := (hsf blkSize (by decide)).trans hsb
      have hsw0' : s.regs w0 = relBase := (hsf w0 (by decide)).trans hsw0
      have hrow_next : mb + (mk * b + ii) * b + b = mb + (mk * b + (ii + 1)) * b := by ring
      have hrow_le : (mk * b + (ii + 1)) * b ≤ (mk + 1) * (b * b) := by
        have h1 : (mk * b + (ii + 1)) * b ≤ (mk * b + b) * b := Nat.mul_le_mul_right b (by omega)
        have h2 : (mk * b + b) * b = (mk + 1) * (b * b) := by ring
        omega
      have hf_rn : Fits w (mb + (mk * b + ii) * b + b) := hfit_end.of_le (by omega)
      have hf_i1 : Fits w (ii + 1) := hfit_end.of_le (by
        have : ii + 1 ≤ b * b := le_trans hii_lt (Nat.le_mul_self b)
        have : 1 * (b * b) ≤ (mk + 1) * (b * b) := Nat.mul_le_mul_right _ (by omega)
        omega)
      wram_exec
      refine WP.of_spec (pm1MicroJLoop_spec hii_lt (by omega) hf_rn hs1' hsb' hsw0' rfl hsw7
        hsrel') ?_
      rintro t ⟨htf, htmic, htout⟩
      have ht1 : t.regs one = 1 :=
        (htf one (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1'
      have htb : t.regs blkSize = b :=
        (htf blkSize (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsb'
      have htw3 : t.regs w3 = ii :=
        (htf w3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rfl
      have htw7 : t.regs w7 = mb + (mk * b + ii) * b :=
        (htf w7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsw7
      wram_exec [ht1, htb, htw3, htw7, hf_rn, hf_i1]
      refine ⟨⟨by omega,
        fun r hr => by
          rw [Data.set_regs_of_ne (reg_ne_of_lt hr (by decide : 21 ≤ w3.val)),
            Data.set_regs_of_ne (reg_ne_of_lt hr (by decide : 21 ≤ w7.val)),
            htf r (reg_ne_of_lt hr (by decide)) (reg_ne_of_lt hr (by decide))
              (reg_ne_of_lt hr (by decide)) (reg_ne_of_lt hr (by decide))
              (reg_ne_of_lt hr (by decide)),
            hsf r hr],
        by wram_simp; exact hrow_next,
        fun u hu => by wram_simp; rw [htout (relBase + u) (by omega)]; exact hsrel' u hu,
        fun i' hi' j' hj' hij' => ?_,
        fun a ha => ?_⟩, by wram_simp⟩
      · wram_simp
        by_cases hie : i' = ii
        · subst hie; exact htmic j' hj' hij'
        · have h1 : (mk * b + i') * b + b = (mk * b + (i' + 1)) * b := by ring
          have h2 : (mk * b + (i' + 1)) * b ≤ (mk * b + ii) * b :=
            Nat.mul_le_mul_right b (by omega)
          rw [htout _ (by omega)]
          exact hsmic i' (by omega) j' hj' hij'
      · wram_simp
        have hbase_le : mk * (b * b) ≤ (mk * b + ii) * b := by
          have : mk * b * b = mk * (b * b) := by ring
          have : mk * b * b ≤ (mk * b + ii) * b := Nat.mul_le_mul_right b (by omega)
          omega
        rw [htout a (by rw [← hrow_next] at ha; omega)]
        exact hsout a (by
          have hstep : (mk * b + ii) * b + b = (mk * b + (ii + 1)) * b := by ring
          omega))
    (by wram_simp; omega)
    ⟨by wram_simp; omega,
     fun r hr => by
       rw [Data.set_regs_of_ne (reg_ne_of_lt hr (by decide : 21 ≤ w7.val)),
         Data.set_regs_of_ne (reg_ne_of_lt hr (by decide : 21 ≤ w7.val)),
         Data.set_regs_of_ne (reg_ne_of_lt hr (by decide : 21 ≤ w3.val))],
     by wram_simp; ring,
     hsrel,
     fun i' hi' => by wram_simp at hi',
     fun _ _ => rfl⟩) ?_
  rintro s2 ⟨⟨_, hs2f, _, _, hs2mic, hs2out⟩, _⟩
  have hmul : (mk * b + b) * b = (mk + 1) * (b * b) := by ring
  refine ⟨by wram_simp; nlinarith, hs2f, hs2mic, fun a ha => hs2out a (by rw [hmul]; exact ha)⟩

private theorem pm1MicroTableCode_spec {w m base : ℕ} (hm : 1 ≤ m)
    (hfit : Fits w (base + 10 * m + 2)) {x : Data 28}
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1)
    (hb : x.regs blkSize = blockSize m) (hbSq : x.regs blkSq = blockSize m * blockSize m)
    (hnb : x.regs numBlk = numBlocks m) (hlog : x.regs logBase = base + paddedLen m) :
    ∃ y, ExecWithin w pm1MicroTableCode x y (56 * m + 12) ∧
      (∀ mask < numMasks m, ∀ i < blockSize m, ∀ j < blockSize m, i ≤ j →
        y.mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
          (mask * blockSize m + i) * blockSize m + j) = microEntry (blockSize m) mask i j) ∧
      (∀ a, ¬(base + paddedLen m + (numBlocks m + 1) ≤ a ∧
        a < base + paddedLen m + (numBlocks m + 1) + blockSize m +
          numMasks m * (blockSize m * blockSize m)) → y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r ≠ microBase → r ≠ typeBase → r.val < 18 → y.regs r = x.regs r) ∧
      y.regs microBase = base + paddedLen m + (numBlocks m + 1) + blockSize m ∧
      y.regs typeBase = base + paddedLen m + (numBlocks m + 1) + blockSize m +
        numMasks m * (blockSize m * blockSize m) := by
  set b := blockSize m
  set nb := numBlocks m
  set nm := numMasks m
  set relBase := base + paddedLen m + (nb + 1)
  set mb := relBase + b
  set tb := mb + nm * (b * b)
  have hb_pos : 1 ≤ b := blockSize_pos m
  have hb_le : b ≤ m := blockSize_le hm
  have hnb_le : nb ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hmicro_le : nm * (b * b) ≤ m := microTableSize_le hm
  have hnm_pos : 1 ≤ nm := Nat.two_pow_pos _
  have hnm_le : nm ≤ m := by
    have : 1 ≤ b * b := Nat.mul_pos hb_pos hb_pos
    nlinarith
  have hshl : 1 <<< (b - 1) = nm := by rw [Nat.shiftLeft_eq, one_mul]; rfl
  have hf_rb0 : Fits w (base + paddedLen m + nb) := hfit.of_le (by omega)
  have hf_rb : Fits w relBase := hfit.of_le (by omega)
  have hf_mb : Fits w mb := hfit.of_le (by omega)
  have hf_b1 : Fits w (b - 1) := hfit.of_le (by omega)
  have hf_nm : Fits w nm := hfit.of_le (by omega)
  have hf_msz : Fits w (nm * (b * b)) := hfit.of_le (by omega)
  have hf_tb : Fits w tb := hfit.of_le (by omega)
  wram_exec [pm1MicroTableCode, h0, h1, hb, hbSq, hnb, hlog, hshl,
    hf_rb0, hf_rb, hf_mb, hf_b1, hf_nm, hf_msz, hf_tb]
  let Pmask (msk : ℕ) (z : Data 28) : Prop :=
    (∀ r : Fin 28, r ≠ microBase → r ≠ typeBase → r.val < 18 → z.regs r = x.regs r) ∧
    z.regs microBase = mb ∧ z.regs typeBase = tb ∧
    z.regs w0 = relBase ∧ z.regs w1 = nm ∧
    (∀ mk < msk, ∀ i < b, ∀ j < b, i ≤ j →
      z.mem (mb + (mk * b + i) * b + j) = microEntry b mk i j) ∧
    (∀ a, ¬(relBase ≤ a ∧ a < mb + msk * (b * b)) → z.mem a = x.mem a)
  refine WP.of_spec (ExecWithin.loop_count (T := 54 * (b * b)) (N := nm) (index := w2) (limit := w1)
    Pmask (fun z hz => hz.2.2.2.2.1)
    (fun z ⟨hzf, hzmb, hztb, hzw0, hzw1, hzmicro, hzout⟩ hmsk_lt => by
      set mk := z.regs w2
      have hz0 : z.regs zero = 0 := (hzf zero (by decide) (by decide) (by decide)).trans h0
      have hz1 : z.regs one = 1 := (hzf one (by decide) (by decide) (by decide)).trans h1
      have hzb : z.regs blkSize = b := (hzf blkSize (by decide) (by decide) (by decide)).trans hb
      have hzbSq : z.regs blkSq = b * b :=
        (hzf blkSq (by decide) (by decide) (by decide)).trans hbSq
      have hmk_end : (mk + 1) * (b * b) ≤ nm * (b * b) := Nat.mul_le_mul_right _ (by omega)
      wram_exec
      refine WP.of_spec (pm1RelFillCode_spec hb_pos (hfit.of_le (by omega))
        (hfit.of_le (by omega)) (hfit.of_le (by omega)) hz0 hz1 hzb hzw0 rfl) ?_
      rintro s1 ⟨hs1f, hs1m, hs1out⟩
      have hs1_0 : s1.regs zero = 0 :=
        (hs1f zero (by decide) (by decide) (by decide) (by decide)).trans hz0
      have hs1_1 : s1.regs one = 1 :=
        (hs1f one (by decide) (by decide) (by decide) (by decide)).trans hz1
      have hs1_b : s1.regs blkSize = b :=
        (hs1f blkSize (by decide) (by decide) (by decide) (by decide)).trans hzb
      have hs1_bSq : s1.regs blkSq = b * b :=
        (hs1f blkSq (by decide) (by decide) (by decide) (by decide)).trans hzbSq
      have hs1_mb : s1.regs microBase = mb :=
        (hs1f microBase (by decide) (by decide) (by decide) (by decide)).trans hzmb
      have hs1_w0 : s1.regs w0 = relBase :=
        (hs1f w0 (by decide) (by decide) (by decide) (by decide)).trans hzw0
      have hs1_w2 : s1.regs w2 = mk :=
        (hs1f w2 (by decide) (by decide) (by decide) (by decide)).trans rfl
      wram_exec
      refine WP.of_spec (pm1MicroILoop_spec hb_pos (by omega) (hfit.of_le (by omega))
        hs1_0 hs1_1 hs1_b hs1_bSq hs1_mb hs1_w0 hs1_w2 hs1m) ?_
      rintro s2 ⟨hs2f, hs2mic, hs2out⟩
      have hs2_1 : s2.regs one = 1 := (hs2f one (by decide)).trans hs1_1
      have hs2_w2 : s2.regs w2 = mk := (hs2f w2 (by decide)).trans hs1_w2
      have hf_mk1 : Fits w (mk + 1) := hfit.of_le (by omega)
      wram_exec [hs2_1, hs2_w2, hf_mk1]
      have htime : 11 * (b - 1) + 6 + (14 * (b * b) + 10 * b + 5) + 1 ≤ 54 * (b * b) := by
        have h1 : b ≤ b * b := Nat.le_mul_self b
        have h2 : 1 ≤ b * b := Nat.mul_pos hb_pos hb_pos
        omega
      refine ⟨by omega,
        ⟨fun r hrm hrt hr18 => by
            rw [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w2.val)),
              hs2f r (by omega),
              hs1f r (reg_ne_work hr18 (by decide)) (reg_ne_work hr18 (by decide))
                (reg_ne_work hr18 (by decide)) (reg_ne_work hr18 (by decide)),
              hzf r hrm hrt hr18],
         by rw [Data.set_regs_of_ne (by decide), hs2f microBase (by decide), hs1_mb],
         by rw [Data.set_regs_of_ne (by decide), hs2f typeBase (by decide),
              hs1f typeBase (by decide) (by decide) (by decide) (by decide), hztb],
         by rw [Data.set_regs_of_ne (by decide), hs2f w0 (by decide), hs1_w0],
         by rw [Data.set_regs_of_ne (by decide), hs2f w1 (by decide),
              hs1f w1 (by decide) (by decide) (by decide) (by decide), hzw1],
         fun mk' hmk' i hi j hj hij => ?_,
         fun a ha => ?_⟩, by wram_simp⟩
      · wram_simp
        by_cases hmke : mk' = mk
        · subst hmke; exact hs2mic i hi j hj hij
        · have hbound : (mk' * b + i) * b + j < mk * (b * b) := by
            have h1 : (mk' * b + i) * b + b = (mk' * b + (i + 1)) * b := by ring
            have h2 : (mk' * b + (i + 1)) * b ≤ (mk' * b + b) * b :=
              Nat.mul_le_mul_right b (by omega)
            have h3 : (mk' * b + b) * b = (mk' + 1) * (b * b) := by ring
            have h4 : (mk' + 1) * (b * b) ≤ mk * (b * b) := Nat.mul_le_mul_right _ (by omega)
            omega
          rw [hs2out _ (by omega), hs1out _ (by omega)]
          exact hzmicro mk' (by omega) i hi j hj hij
      · wram_simp
        have hmul : (mk + 1) * (b * b) = mk * (b * b) + b * b := by ring
        rw [hs2out a (by omega), hs1out a (by omega)]
        exact hzout a (by omega))
    (by wram_simp; omega)
    ⟨fun r hrm hrt hr18 => by
        rw [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w2.val)),
          Data.set_regs_of_ne hrt,
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w8.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w1.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w8.val)),
          Data.set_regs_of_ne hrm,
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val))],
     by wram_simp [mb, relBase]; omega,
     by wram_simp [tb, mb, relBase]; omega,
     by wram_simp [relBase]; omega,
     by wram_simp,
     fun mk hmk => by wram_simp at hmk,
     fun _ _ => rfl⟩) ?_
  rintro y ⟨⟨hyf, hymb, hytb, _, _, hymic, hyout⟩, _⟩
  have htime : 8 + (nm * (54 * (b * b) + 2) + 2) ≤ 56 * m + 12 := by
    have h1 : nm ≤ nm * (b * b) := Nat.le_mul_of_pos_right nm (Nat.mul_pos hb_pos hb_pos)
    nlinarith
  refine ⟨by wram_simp; omega, hymic, hyout, hyf, hymb, hytb⟩

private theorem pm1MaskBitLoop_spec {w m base start : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hstart : start + blockSize m ≤ paddedLen m)
    (hfit : Fits w (base + 10 * m + 2)) {z : Data 28}
    (hz0 : z.regs zero = 0) (hz1 : z.regs one = 1) (hzpad : z.regs padBase = base)
    (hzw1 : z.regs w1 = start) (hzw9 : z.regs w9 = blockSize m - 1)
    (hpad : ∀ i < paddedLen m, z.mem (base + i) = padDepth D m i) :
    ∃ s, ExecWithin w pm1MaskBitLoop z s (14 * (blockSize m - 1) + 4) ∧
      s.mem = z.mem ∧
      (∀ r : Fin 28, r ≠ w2 → r ≠ w3 → r ≠ w4 → r ≠ w5 → r ≠ w6 → r ≠ w7 → r ≠ w8 →
        s.regs r = z.regs r) ∧
      s.regs w2 = blockMask (padDepth D m) (blockSize m) start := by
  set b := blockSize m
  set nm := numMasks m
  have hb_pos : 1 ≤ b := blockSize_pos m
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hnm_le : nm ≤ m := by
    have h1 := microTableSize_le hm
    have h2 : 1 ≤ b * b := Nat.mul_pos hb_pos hb_pos
    nlinarith
  wram_exec [pm1MaskBitLoop, hz0, hz1, hzpad, hzw1, hzw9]
  let Pbit (t : ℕ) (s : Data 28) : Prop :=
    t ≤ b - 1 ∧ s.mem = z.mem ∧
    (∀ r : Fin 28, r ≠ w2 → r ≠ w3 → r ≠ w4 → r ≠ w5 → r ≠ w6 → r ≠ w7 → r ≠ w8 →
      s.regs r = z.regs r) ∧
    s.regs w2 = blockMaskAux (padDepth D m) start t
  refine WP.of_spec (ExecWithin.loop_count (T := 12) (N := b - 1) (index := w3) (limit := w9) Pbit
    (fun s hs => (hs.2.2.1 w9 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hzw9)
    (fun s ⟨ht_le, hsm, hsf, hsw2⟩ ht_lt => by
      have hs1 : s.regs one = 1 :=
        (hsf one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hz1
      have hspad : s.regs padBase = base :=
        (hsf padBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hzpad
      have hsw1 : s.regs w1 = start :=
        (hsf w1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hzw1
      have hmem1 : s.mem (base + (start + s.regs w3)) = padDepth D m (start + s.regs w3) := by
        rw [hsm]; exact hpad _ (by omega)
      have hmem2 : s.mem (base + (start + s.regs w3) + 1) =
          padDepth D m (start + s.regs w3 + 1) := by
        rw [hsm, show base + (start + s.regs w3) + 1 = base + (start + s.regs w3 + 1) by omega]
        exact hpad _ (by omega)
      have hpow_lt : 2 ^ s.regs w3 < nm := Nat.pow_lt_pow_right (by decide) (by omega)
      have hshl_t : 1 <<< s.regs w3 = 2 ^ s.regs w3 := by rw [Nat.shiftLeft_eq, one_mul]
      have hor_lt : blockMaskAux (padDepth D m) start (s.regs w3) ||| 2 ^ s.regs w3 < nm :=
        Nat.or_lt_two_pow
          (lt_of_lt_of_le (blockMaskAux_lt _ _ (s.regs w3))
            (Nat.pow_le_pow_right (by decide) (by omega)))
          hpow_lt
      have hf1 : Fits w (start + s.regs w3) := hfit.of_le (by omega)
      have hf2 : Fits w (base + (start + s.regs w3)) := hfit.of_le (by omega)
      have hf3 : Fits w (base + (start + s.regs w3) + 1) := hfit.of_le (by omega)
      have hf4 : Fits w (1 <<< s.regs w3) := hfit.of_le (by rw [hshl_t]; omega)
      have hf5 : Fits w (blockMaskAux (padDepth D m) start (s.regs w3) ||| (1 <<< s.regs w3)) :=
        hfit.of_le (by rw [hshl_t]; omega)
      have hf6 : Fits w (s.regs w3 + 1) := hfit.of_le (by omega)
      wram_exec [hs1, hspad, hsw1, hsw2, hmem1, hmem2, hf1, hf2, hf3, hf4, hf5, hf6]
      · refine ⟨⟨by omega, hsm, fun r h2 h3 h4 h5 h6 h7 h8 => by
            wram_simp [h2, h3, h4, h5, h6, h7, h8, hsf r h2 h3 h4 h5 h6 h7 h8],
          by wram_simp; simp [blockMaskAux, hc]⟩, by wram_simp⟩
      · refine ⟨⟨by omega, hsm, fun r h2 h3 h4 h5 h6 h7 h8 => by
            wram_simp [h2, h3, h4, h5, h6, h7, h8, hsf r h2 h3 h4 h5 h6 h7 h8],
          by wram_simp; simp [blockMaskAux, hc]⟩, by wram_simp⟩)
    (by wram_simp; omega)
    ⟨by wram_simp; omega, rfl, fun r h2 h3 _ _ _ _ _ => by wram_simp [h2, h3],
      by wram_simp [blockMaskAux]⟩) ?_
  rintro s ⟨⟨_, hsm, hsf, hsw2⟩, _⟩
  exact ⟨by wram_simp; omega, hsm, hsf, hsw2⟩

private theorem pm1BlockTypeCode_spec {w m base : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hfit : Fits w (base + 10 * m + 2)) {x : Data 28}
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1)
    (hb : x.regs blkSize = blockSize m) (hbSq : x.regs blkSq = blockSize m * blockSize m)
    (hnb : x.regs numBlk = numBlocks m) (hpad : x.regs padBase = base)
    (hmicro : x.regs microBase = base + paddedLen m + (numBlocks m + 1) + blockSize m)
    (htype : x.regs typeBase = base + paddedLen m + (numBlocks m + 1) + blockSize m +
      numMasks m * (blockSize m * blockSize m))
    (hmem_pad : ∀ i < paddedLen m, x.mem (base + i) = padDepth D m i)
    (hmem_micro : ∀ mask < numMasks m, ∀ i < blockSize m, ∀ j < blockSize m, i ≤ j →
      x.mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
        (mask * blockSize m + i) * blockSize m + j) = microEntry (blockSize m) mask i j) :
    ∃ y, ExecWithin w pm1BlockTypeCode x y (48 * m + 8) ∧
      (∀ blk < numBlocks m,
        y.mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
          numMasks m * (blockSize m * blockSize m) + blk) =
          blockMask (padDepth D m) (blockSize m) (blk * blockSize m)) ∧
      (∀ blk < numBlocks m,
        y.mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
          numMasks m * (blockSize m * blockSize m) + numBlocks m + blk) =
          macroTable (padDepth D m) m 0 blk) ∧
      (∀ a, ¬(base + paddedLen m + (numBlocks m + 1) + blockSize m +
          numMasks m * (blockSize m * blockSize m) ≤ a ∧
        a < base + paddedLen m + (numBlocks m + 1) + blockSize m +
          numMasks m * (blockSize m * blockSize m) + 2 * numBlocks m) →
        y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r ≠ stBase → r.val < 18 → y.regs r = x.regs r) ∧
      y.regs stBase = base + paddedLen m + (numBlocks m + 1) + blockSize m +
        numMasks m * (blockSize m * blockSize m) + numBlocks m := by
  set b := blockSize m
  set nb := numBlocks m
  set nm := numMasks m
  set mb := base + paddedLen m + (nb + 1) + b
  set tb := mb + nm * (b * b)
  set sb := tb + nb
  have hb_pos : 1 ≤ b := blockSize_pos m
  have hb_le : b ≤ m := blockSize_le hm
  have hnb_le : nb ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hmicro_le : nm * (b * b) ≤ m := microTableSize_le hm
  have hf_sb : Fits w sb := hfit.of_le (by omega)
  have hf_b1 : Fits w (b - 1) := hfit.of_le (by omega)
  wram_exec [pm1BlockTypeCode, h0, h1, hb, hbSq, hnb, hpad, hmicro, htype, hf_sb, hf_b1]
  let Pblk (bk : ℕ) (z : Data 28) : Prop :=
    bk ≤ nb ∧
    (∀ r : Fin 28, r ≠ stBase → r.val < 18 → z.regs r = x.regs r) ∧
    z.regs stBase = sb ∧ z.regs w1 = bk * b ∧ z.regs w9 = b - 1 ∧
    (∀ i < bk, z.mem (tb + i) = blockMask (padDepth D m) b (i * b)) ∧
    (∀ i < bk, z.mem (sb + i) = macroTable (padDepth D m) m 0 i) ∧
    (∀ a, ¬(tb ≤ a ∧ a < tb + bk) → ¬(sb ≤ a ∧ a < sb + bk) → z.mem a = x.mem a)
  refine WP.of_spec (ExecWithin.loop_count (T := 14 * (b - 1) + 18) (N := nb) (index := w0)
    (limit := numBlk) Pblk
    (fun z hz => (hz.2.1 numBlk (by decide) (by decide)).trans hnb)
    (fun z ⟨hbk_le, hzf, hzsb, hzw1, hzw9, hzt, hzs, hzout⟩ hbk_lt => by
      set bk := z.regs w0
      have hz0 : z.regs zero = 0 := (hzf zero (by decide) (by decide)).trans h0
      have hz1 : z.regs one = 1 := (hzf one (by decide) (by decide)).trans h1
      have hzb : z.regs blkSize = b := (hzf blkSize (by decide) (by decide)).trans hb
      have hzbSq : z.regs blkSq = b * b := (hzf blkSq (by decide) (by decide)).trans hbSq
      have hzpad : z.regs padBase = base := (hzf padBase (by decide) (by decide)).trans hpad
      have hzmb : z.regs microBase = mb := (hzf microBase (by decide) (by decide)).trans hmicro
      have hztb : z.regs typeBase = tb := (hzf typeBase (by decide) (by decide)).trans htype
      have hbk1_mul : bk * b + b = (bk + 1) * b := by ring
      have hbk1_le : (bk + 1) * b ≤ paddedLen m := by
        unfold paddedLen; exact Nat.mul_le_mul_right b (by omega)
      have hz_pad : ∀ i < paddedLen m, z.mem (base + i) = padDepth D m i := fun i hi => by
        rw [hzout _ (by omega) (by omega)]; exact hmem_pad i hi
      wram_exec
      refine WP.of_spec (pm1MaskBitLoop_spec hm (by omega) hfit hz0 hz1 hzpad hzw1 hzw9 hz_pad) ?_
      rintro s1 ⟨hs1m, hs1f, hs1w2⟩
      set msk := blockMask (padDepth D m) b (bk * b)
      have hmsk_lt : msk < nm := blockMask_lt (padDepth D m) b (bk * b)
      have hs1_1 : s1.regs one = 1 :=
        (hs1f one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hz1
      have hs1_b : s1.regs blkSize = b :=
        (hs1f blkSize (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hzb
      have hs1_bSq : s1.regs blkSq = b * b :=
        (hs1f blkSq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hzbSq
      have hs1_mb : s1.regs microBase = mb :=
        (hs1f microBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hzmb
      have hs1_tb : s1.regs typeBase = tb :=
        (hs1f typeBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hztb
      have hs1_sb : s1.regs stBase = sb :=
        (hs1f stBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hzsb
      have hs1_w0 : s1.regs w0 = bk :=
        (hs1f w0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans rfl
      have hs1_w1 : s1.regs w1 = bk * b :=
        (hs1f w1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hzw1
      have hs1_w9 : s1.regs w9 = b - 1 :=
        (hs1f w9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hzw9
      have hmsq_lt : msk * (b * b) + (b - 1) < nm * (b * b) := by
        have h1 : (msk + 1) * (b * b) ≤ nm * (b * b) := Nat.mul_le_mul_right _ (by omega)
        have h2 : (msk + 1) * (b * b) = msk * (b * b) + b * b := by ring
        have h3 : b ≤ b * b := Nat.le_mul_self b
        omega
      have hmsq_lt' : blockMask (padDepth D m) (blockSize m) (bk * b) * (b * b) + (b - 1) <
          nm * (b * b) := hmsq_lt
      have hmicro_read_s1 : s1.mem
          (mb + (blockMask (padDepth D m) (blockSize m) (bk * b) * (b * b) + (b - 1))) =
          microEntry b msk 0 (b - 1) := by
        rw [hs1m, hzout _ (by omega) (by omega)]
        have hidx : mb + (msk * (b * b) + (b - 1)) = mb + (msk * b + 0) * b + (b - 1) := by ring
        change x.mem (mb + (msk * (b * b) + (b - 1))) = _
        rw [hidx]
        exact hmem_micro msk hmsk_lt 0 (by omega) (b - 1) (by omega) (Nat.zero_le _)
      have hmicro_read : Function.update s1.mem (tb + bk)
          (blockMask (padDepth D m) (blockSize m) (bk * b))
          (mb + (blockMask (padDepth D m) (blockSize m) (bk * b) * (b * b) + (b - 1))) =
          microEntry b msk 0 (b - 1) := by
        rw [Function.update_of_ne (by omega)]
        exact hmicro_read_s1
      have hoff_lt : microEntry b msk 0 (b - 1) < b := by
        have := (isRMQ_rmqArgmin (relDepth b msk) (Nat.zero_le (b - 1))).2.1
        unfold microEntry; omega
      have hf1 : Fits w (tb + bk) := hfit.of_le (by omega)
      have hf2 : Fits w (blockMask (padDepth D m) (blockSize m) (bk * b) * (b * b)) :=
        hfit.of_le (by omega)
      have hf3 : Fits w (blockMask (padDepth D m) (blockSize m) (bk * b) * (b * b) + (b - 1)) :=
        hfit.of_le (by omega)
      have hf4 : Fits w
          (mb + (blockMask (padDepth D m) (blockSize m) (bk * b) * (b * b) + (b - 1))) :=
        hfit.of_le (by omega)
      have hf5 : Fits w (bk * b + microEntry b msk 0 (b - 1)) := hfit.of_le (by omega)
      have hf6 : Fits w (sb + bk) := hfit.of_le (by omega)
      have hf7 : Fits w (bk * b + b) := hfit.of_le (by omega)
      have hf8 : Fits w (bk + 1) := hfit.of_le (by omega)
      wram_exec [hs1_1, hs1_b, hs1_bSq, hs1_mb, hs1_tb, hs1_sb, hs1_w0, hs1_w1, hs1_w9,
        hs1w2, hmicro_read, hmicro_read_s1, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8]
      refine ⟨⟨by omega,
         fun r hrs hr18 => by
           simp only [Data.write_regs,
             Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val)),
             Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w1.val)),
             Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w4.val)),
             Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w5.val))]
           exact (hs1f r (reg_ne_work hr18 (by decide)) (reg_ne_work hr18 (by decide))
               (reg_ne_work hr18 (by decide)) (reg_ne_work hr18 (by decide))
               (reg_ne_work hr18 (by decide)) (reg_ne_work hr18 (by decide))
               (reg_ne_work hr18 (by decide))).trans (hzf r hrs hr18),
         by wram_simp [hs1_sb], by wram_simp; exact hbk1_mul, by wram_simp [hs1_w9],
         fun i hi => ?_, fun i hi => ?_, fun a ha1 ha2 => ?_⟩, by wram_simp⟩
      · by_cases hie : i = bk
        · subst hie
          wram_simp [show tb + bk ≠ sb + bk by omega]; rfl
        · wram_simp [show tb + i ≠ sb + bk by omega, show tb + i ≠ tb + bk by omega, hs1m]
          exact hzt i (by omega)
      · by_cases hie : i = bk
        · subst hie
          wram_simp; unfold macroTable; dsimp only [b, msk] at hmicro_read_s1 ⊢
          rw [hmicro_read_s1]
        · wram_simp [show sb + i ≠ sb + bk by omega, show sb + i ≠ tb + bk by omega, hs1m]
          exact hzs i (by omega)
      · wram_simp [show a ≠ sb + bk by omega, show a ≠ tb + bk by omega, hs1m]
        exact hzout a (by omega) (by omega))
    (by wram_simp; omega)
    ⟨by wram_simp; omega,
     fun r hrs hr18 => by
       rw [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w9.val)),
         Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w1.val)),
         Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val)),
         Data.set_regs_of_ne hrs],
     by wram_simp; rfl, by wram_simp; simp, by wram_simp,
     fun _ hi => by wram_simp at hi,
     fun _ hi => by wram_simp at hi,
     fun _ _ _ => rfl⟩) ?_
  rintro y ⟨⟨_, hyf, hysb, _, _, hyt, hys, hyout⟩, _⟩
  have htime : 4 + (nb * (14 * (b - 1) + 18 + 2) + 2) ≤ 48 * m + 8 := by
    have hnb_b : nb * b < 2 * m := hmp_lt
    have heq : 14 * (b - 1) + 18 + 2 = 14 * (b - 1) + 20 := by omega
    rw [heq]
    have h1 : nb * (14 * (b - 1) + 20) ≤ 20 * (nb * b) := by
      have : 14 * (b - 1) + 20 ≤ 20 * b := by omega
      calc nb * (14 * (b - 1) + 20) ≤ nb * (20 * b) := Nat.mul_le_mul_left nb this
        _ = 20 * (nb * b) := by ring
    omega
  refine ⟨by wram_simp; omega, hyt, hys, fun a ha => hyout a (by omega) (by omega), hyf, hysb⟩

private theorem pm1StColLoop_spec {w m base k : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hpm1 : IsPM1 D m) (hk1 : 1 ≤ k) (hk_le : k ≤ maxLog m)
    (hfit : Fits w (base + 10 * m + 2)) {z : Data 28}
    (hz0 : z.regs zero = 0) (hz1 : z.regs one = 1) (hzpad : z.regs padBase = base)
    (hzw4 : z.regs w4 = 2 ^ (k - 1))
    (hzw5 : z.regs w5 = base + paddedLen m + (numBlocks m + 1) + blockSize m +
      numMasks m * (blockSize m * blockSize m) + numBlocks m + (k - 1) * numBlocks m)
    (hzw6 : z.regs w6 = base + paddedLen m + (numBlocks m + 1) + blockSize m +
      numMasks m * (blockSize m * blockSize m) + numBlocks m + k * numBlocks m)
    (hzw7 : z.regs w7 = numBlocks m - 2 ^ k + 1)
    (hmem_pad : ∀ i < paddedLen m, z.mem (base + i) = padDepth D m i)
    (hmem_prev : ∀ i, i + 2 ^ (k - 1) ≤ numBlocks m →
      z.mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
        numMasks m * (blockSize m * blockSize m) + numBlocks m + (k - 1) * numBlocks m + i) =
        macroTable (padDepth D m) m (k - 1) i) :
    ∃ s, ExecWithin w pm1StColLoop z s (20 * numBlocks m + 3) ∧
      (∀ r : Fin 28, r ≠ w0 → r ≠ w2 → r ≠ w8 → r ≠ w9 → s.regs r = z.regs r) ∧
      (∀ i < numBlocks m - 2 ^ k + 1,
        s.mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
          numMasks m * (blockSize m * blockSize m) + numBlocks m + k * numBlocks m + i) =
          macroTable (padDepth D m) m k i) ∧
      (∀ a, ¬(base + paddedLen m + (numBlocks m + 1) + blockSize m +
          numMasks m * (blockSize m * blockSize m) + numBlocks m + k * numBlocks m ≤ a ∧
        a < base + paddedLen m + (numBlocks m + 1) + blockSize m +
          numMasks m * (blockSize m * blockSize m) + numBlocks m + k * numBlocks m +
            (numBlocks m - 2 ^ k + 1)) → s.mem a = z.mem a) := by
  set nb := numBlocks m
  set ml := maxLog m
  set sb := base + paddedLen m + (nb + 1) + blockSize m +
    numMasks m * (blockSize m * blockSize m) + nb
  have hnb_pos : 1 ≤ nb := numBlocks_pos hm
  have hnb_le : nb ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hst_le : (ml + 1) * nb ≤ 4 * m := sparseTableSize_le hm
  have hsp_le : pm1IndexSpace m ≤ 10 * m + 1 := pm1IndexSpace_le hm
  have hsb_end : sb + (ml + 1) * nb = base + pm1IndexSpace m := by
    unfold pm1IndexSpace; dsimp only [sb, nb, ml]; omega
  have h2k_eq : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
    have : 2 ^ k = 2 ^ (k - 1) * 2 := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    omega
  have h2k_le_nb : 2 ^ k ≤ nb :=
    le_trans (Nat.pow_le_pow_right (by decide) hk_le) (Nat.pow_log_le_self 2 (by omega))
  have hknb_le : k * nb + nb ≤ (ml + 1) * nb := by
    have : (k + 1) * nb ≤ (ml + 1) * nb := Nat.mul_le_mul_right nb (by omega)
    linarith
  have hkprev_eq : (k - 1) * nb + nb = k * nb := by
    have : (k - 1 + 1) * nb = k * nb := by congr 1; omega
    linarith
  have hlim_le : nb - 2 ^ k + 1 ≤ nb := by have := Nat.two_pow_pos k; omega
  wram_exec [pm1StColLoop, hz0, hz1, hzpad, hzw4, hzw5, hzw6, hzw7]
  let Pcol (ii : ℕ) (s : Data 28) : Prop :=
    ii ≤ nb - 2 ^ k + 1 ∧
    (∀ r : Fin 28, r ≠ w0 → r ≠ w2 → r ≠ w8 → r ≠ w9 → s.regs r = z.regs r) ∧
    (∀ i' < ii, s.mem (sb + k * nb + i') = macroTable (padDepth D m) m k i') ∧
    (∀ a, ¬(sb + k * nb ≤ a ∧ a < sb + k * nb + ii) → s.mem a = z.mem a)
  refine WP.of_spec (ExecWithin.loop_count (T := 18) (N := nb - 2 ^ k + 1) (index := w8)
    (limit := w7) Pcol
    (fun s hs => (hs.2.1 w7 (by decide) (by decide) (by decide) (by decide)).trans hzw7)
    (fun s ⟨hii_le, hsf, hscol, hsout⟩ hii_lt => by
      have hs1 : s.regs one = 1 :=
        (hsf one (by decide) (by decide) (by decide) (by decide)).trans hz1
      have hspad : s.regs padBase = base :=
        (hsf padBase (by decide) (by decide) (by decide) (by decide)).trans hzpad
      have hsw4 : s.regs w4 = 2 ^ (k - 1) :=
        (hsf w4 (by decide) (by decide) (by decide) (by decide)).trans hzw4
      have hsw5 : s.regs w5 = sb + (k - 1) * nb :=
        (hsf w5 (by decide) (by decide) (by decide) (by decide)).trans hzw5
      have hsw6 : s.regs w6 = sb + k * nb :=
        (hsf w6 (by decide) (by decide) (by decide) (by decide)).trans hzw6
      have hp1_lt : macroTable (padDepth D m) m (k - 1) (s.regs w8) < paddedLen m := by
        have hrmq := isRMQ_macroTable (isPM1_padDepth hm hpm1 (paddedLen m)) (k - 1) (s.regs w8)
          (by omega)
        have h1 : (s.regs w8 + 2 ^ (k - 1)) * blockSize m ≤ nb * blockSize m :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : 1 ≤ (s.regs w8 + 2 ^ (k - 1)) * blockSize m :=
          Nat.mul_pos (by have := Nat.two_pow_pos (k - 1); omega) (blockSize_pos m)
        have := hrmq.2.1; unfold paddedLen; dsimp only [nb] at h1; omega
      have hp2_lt :
          macroTable (padDepth D m) m (k - 1) (s.regs w8 + 2 ^ (k - 1)) < paddedLen m := by
        have hrmq := isRMQ_macroTable (isPM1_padDepth hm hpm1 (paddedLen m)) (k - 1)
          (s.regs w8 + 2 ^ (k - 1)) (by omega)
        have h1 : (s.regs w8 + 2 ^ (k - 1) + 2 ^ (k - 1)) * blockSize m ≤ nb * blockSize m :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : 1 ≤ (s.regs w8 + 2 ^ (k - 1) + 2 ^ (k - 1)) * blockSize m :=
          Nat.mul_pos (by have := Nat.two_pow_pos (k - 1); omega) (blockSize_pos m)
        have := hrmq.2.1; unfold paddedLen; dsimp only [nb] at h1; omega
      have hread_p1 : s.mem (sb + (k - 1) * nb + s.regs w8) =
          macroTable (padDepth D m) m (k - 1) (s.regs w8) := by
        rw [hsout _ (by omega)]; exact hmem_prev (s.regs w8) (by omega)
      have hread_p2 : s.mem (sb + (k - 1) * nb + s.regs w8 + 2 ^ (k - 1)) =
          macroTable (padDepth D m) m (k - 1) (s.regs w8 + 2 ^ (k - 1)) := by
        rw [hsout _ (by omega), show sb + (k - 1) * nb + s.regs w8 + 2 ^ (k - 1) =
          sb + (k - 1) * nb + (s.regs w8 + 2 ^ (k - 1)) by omega]
        exact hmem_prev (s.regs w8 + 2 ^ (k - 1)) (by omega)
      have hread_v1 : s.mem (base + macroTable (padDepth D m) m (k - 1) (s.regs w8)) =
          padDepth D m (macroTable (padDepth D m) m (k - 1) (s.regs w8)) := by
        rw [hsout _ (by unfold sb; omega)]; exact hmem_pad _ hp1_lt
      have hread_v2 : s.mem (base + macroTable (padDepth D m) m (k - 1) (s.regs w8 + 2 ^ (k - 1))) =
          padDepth D m (macroTable (padDepth D m) m (k - 1) (s.regs w8 + 2 ^ (k - 1))) := by
        rw [hsout _ (by unfold sb; omega)]; exact hmem_pad _ hp2_lt
      have hmac_eq : macroTable (padDepth D m) m k (s.regs w8) =
          if padDepth D m (macroTable (padDepth D m) m (k - 1) (s.regs w8 + 2 ^ (k - 1))) <
            padDepth D m (macroTable (padDepth D m) m (k - 1) (s.regs w8))
          then macroTable (padDepth D m) m (k - 1) (s.regs w8 + 2 ^ (k - 1))
          else macroTable (padDepth D m) m (k - 1) (s.regs w8) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rfl
      have hf1 : Fits w (sb + (k - 1) * nb + s.regs w8) := hfit.of_le (by omega)
      have hf2 : Fits w (base + macroTable (padDepth D m) m (k - 1) (s.regs w8)) :=
        hfit.of_le (by omega)
      have hf3 : Fits w (sb + (k - 1) * nb + s.regs w8 + 2 ^ (k - 1)) := hfit.of_le (by omega)
      have hf4 : Fits w (base + macroTable (padDepth D m) m (k - 1) (s.regs w8 + 2 ^ (k - 1))) :=
        hfit.of_le (by omega)
      have hf5 : Fits w (sb + k * nb + s.regs w8) := hfit.of_le (by omega)
      have hf6 : Fits w (s.regs w8 + 1) := hfit.of_le (by omega)
      wram_exec [hs1, hspad, hsw4, hsw5, hsw6, hread_p1, hread_p2, hread_v1, hread_v2,
        hf1, hf2, hf3, hf4, hf5, hf6]
      · have hbest : macroTable (padDepth D m) m (k - 1) (s.regs w8 + 2 ^ (k - 1)) =
            macroTable (padDepth D m) m k (s.regs w8) := by
          rw [hmac_eq]; simp only [hc, ↓reduceIte]
        obtain ⟨hm', hout'⟩ := prefix_write_step (m₀ := z.mem)
          (e := macroTable (padDepth D m) m k)
          (z := Function.update s.mem (sb + k * nb + s.regs w8)
            (macroTable (padDepth D m) m (k - 1) (s.regs w8 + 2 ^ (k - 1))))
          hscol hsout (by rw [hbest])
        refine ⟨⟨by omega,
          fun r h0' h2' h8' h9' => by wram_simp [h0', h2', h8', h9', hsf r h0' h2' h8' h9'],
          by wram_simp; exact hm', by wram_simp; exact hout'⟩, by wram_simp⟩
      · have hbest : macroTable (padDepth D m) m (k - 1) (s.regs w8) =
            macroTable (padDepth D m) m k (s.regs w8) := by
          rw [hmac_eq]; simp only [hc, ↓reduceIte]
        obtain ⟨hm', hout'⟩ := prefix_write_step (m₀ := z.mem)
          (e := macroTable (padDepth D m) m k)
          (z := Function.update s.mem (sb + k * nb + s.regs w8)
            (macroTable (padDepth D m) m (k - 1) (s.regs w8)))
          hscol hsout (by rw [hbest])
        refine ⟨⟨by omega,
          fun r h0' h2' h8' h9' => by wram_simp [h0', h2', h8', h9', hsf r h0' h2' h8' h9'],
          by wram_simp; exact hm', by wram_simp; exact hout'⟩, by wram_simp⟩)
    (by wram_simp)
    ⟨by wram_simp, fun r _ _ h8' _ => by wram_simp [h8'],
     fun _ hi => by wram_simp at hi, fun _ _ => rfl⟩) ?_
  rintro s ⟨⟨_, hsf, hscol, hsout⟩, _⟩
  refine ⟨by wram_simp; omega, hsf, hscol, hsout⟩

private theorem pm1SparseTableCode_spec {w m base : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hpm1 : IsPM1 D m) (hfit : Fits w (base + 10 * m + 2)) {x : Data 28}
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1)
    (hnb : x.regs numBlk = numBlocks m)
    (hpad : x.regs padBase = base) (hlog : x.regs logBase = base + paddedLen m)
    (hst : x.regs stBase = base + paddedLen m + (numBlocks m + 1) + blockSize m +
      numMasks m * (blockSize m * blockSize m) + numBlocks m)
    (hmem_pad : ∀ i < paddedLen m, x.mem (base + i) = padDepth D m i)
    (hmem_log : ∀ i ≤ numBlocks m, x.mem (base + paddedLen m + i) = Nat.log 2 i)
    (hmem_st0 : ∀ i < numBlocks m,
      x.mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
        numMasks m * (blockSize m * blockSize m) + numBlocks m + i) =
        macroTable (padDepth D m) m 0 i) :
    ∃ y, ExecWithin w pm1SparseTableCode x y (116 * m + 14) ∧
      (∀ k ≤ maxLog m, ∀ i, i + 2 ^ k ≤ numBlocks m →
        y.mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
          numMasks m * (blockSize m * blockSize m) + numBlocks m + k * numBlocks m + i) =
          macroTable (padDepth D m) m k i) ∧
      (∀ a, ¬(base + paddedLen m + (numBlocks m + 1) + blockSize m +
          numMasks m * (blockSize m * blockSize m) + 2 * numBlocks m ≤ a ∧
        a < base + pm1IndexSpace m) → y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) ∧
      y.regs w2 = base + pm1IndexSpace m := by
  set nb := numBlocks m
  set ml := maxLog m
  set lb := base + paddedLen m
  set sb := base + paddedLen m + (nb + 1) + blockSize m +
    numMasks m * (blockSize m * blockSize m) + nb
  have hnb_pos : 1 ≤ nb := numBlocks_pos hm
  have hnb_le : nb ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hst_le : (ml + 1) * nb ≤ 4 * m := sparseTableSize_le hm
  have hsp_le : pm1IndexSpace m ≤ 10 * m + 1 := pm1IndexSpace_le hm
  have hsb_end : sb + (ml + 1) * nb = base + pm1IndexSpace m := by
    unfold pm1IndexSpace; dsimp only [sb, nb, ml]; omega
  have hml_le : ml ≤ nb := le_of_lt (Nat.log_lt_self 2 (by omega))
  have hlog_nb : x.mem (lb + nb) = ml := hmem_log nb le_rfl
  have hf_lbn : Fits w (lb + nb) := hfit.of_le (by omega)
  have hf_ml1 : Fits w (ml + 1) := hfit.of_le (by omega)
  have hnb_le_st : nb ≤ (ml + 1) * nb := by
    have : 1 * nb ≤ (ml + 1) * nb := Nat.mul_le_mul_right nb (by omega)
    omega
  have hf_sb1 : Fits w (sb + nb) := hfit.of_le (by omega)
  wram_exec [pm1SparseTableCode, h0, h1, hnb, hpad, hlog, hst, hlog_nb, hf_lbn, hf_ml1, hf_sb1]
  let Plvl (k : ℕ) (z : Data 28) : Prop :=
    1 ≤ k ∧ k ≤ ml + 1 ∧
    (∀ r : Fin 28, r.val < 18 → z.regs r = x.regs r) ∧
    z.regs w1 = ml + 1 ∧
    z.regs w4 = 2 ^ (k - 1) ∧
    z.regs w5 = sb + (k - 1) * nb ∧
    z.regs w6 = sb + k * nb ∧
    (∀ k' < k, ∀ i, i + 2 ^ k' ≤ nb → z.mem (sb + k' * nb + i) = macroTable (padDepth D m) m k' i) ∧
    (∀ a, ¬(sb + nb ≤ a ∧ a < sb + k * nb) → z.mem a = x.mem a)
  refine WP.of_spec (ExecWithin.loop_count (T := 20 * nb + 10) (N := ml + 1) (index := w3)
    (limit := w1) Plvl (fun z hz => hz.2.2.2.1)
    (fun z ⟨hk1, hk_le, hzf, hzw1, hzw4, hzw5, hzw6, hzst, hzout⟩ hk_lt => by
      set k := z.regs w3
      have hz0 : z.regs zero = 0 := (hzf zero (by decide)).trans h0
      have hz1 : z.regs one = 1 := (hzf one (by decide)).trans h1
      have hznb : z.regs numBlk = nb := (hzf numBlk (by decide)).trans hnb
      have hzpad : z.regs padBase = base := (hzf padBase (by decide)).trans hpad
      have h2k_eq : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
        have : 2 ^ k = 2 ^ (k - 1) * 2 := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        omega
      have h2k_le_nb : 2 ^ k ≤ nb :=
        le_trans (Nat.pow_le_pow_right (by decide) (by omega : k ≤ ml))
          (Nat.pow_log_le_self 2 (by omega))
      have hlim_le : nb - 2 ^ k + 1 ≤ nb := by have := Nat.two_pow_pos k; omega
      have hf_2k : Fits w (2 ^ (k - 1) + 2 ^ (k - 1)) := hfit.of_le (by omega)
      have hf_sub : Fits w (nb - (2 ^ (k - 1) + 2 ^ (k - 1))) := hfit.of_le (by omega)
      have hf_lim : Fits w (nb - (2 ^ (k - 1) + 2 ^ (k - 1)) + 1) := hfit.of_le (by omega)
      wram_exec [hz0, hz1, hznb, hzpad, hzw1, hzw4, hzw5, hzw6, hf_2k, hf_sub, hf_lim]
      have hz_pad : ∀ i < paddedLen m, z.mem (base + i) = padDepth D m i := fun i hi => by
        rw [hzout _ (by unfold sb; omega)]; exact hmem_pad i hi
      refine WP.of_spec (pm1StColLoop_spec hm hpm1 hk1 (by omega) hfit
        (by wram_simp [hz0]) (by wram_simp [hz1]) (by wram_simp [hzpad])
        (by wram_simp [hzw4]) (by wram_simp [hzw5]; rfl) (by wram_simp [hzw6]; rfl)
        (by wram_simp [h2k_eq]; rfl) hz_pad (hzst (k - 1) (by omega))) ?_
      rintro s1 ⟨hs1f, hs1col, hs1out⟩
      have hs1_1 : s1.regs one = 1 :=
        (hs1f one (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hz1])
      have hs1_nb : s1.regs numBlk = nb :=
        (hs1f numBlk (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hznb])
      have hs1_w1 : s1.regs w1 = ml + 1 :=
        (hs1f w1 (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hzw1])
      have hs1_w3 : s1.regs w3 = k :=
        (hs1f w3 (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp; rfl)
      have hs1_w4 : s1.regs w4 = 2 ^ (k - 1) :=
        (hs1f w4 (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hzw4])
      have hs1_w6 : s1.regs w6 = sb + k * nb :=
        (hs1f w6 (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hzw6])
      have hknb_next : sb + k * nb + nb = sb + (k + 1) * nb := by ring
      have hknb_le : (k + 1) * nb ≤ (ml + 1) * nb := Nat.mul_le_mul_right nb (by omega)
      have hf_rn : Fits w (sb + k * nb + nb) := hfit.of_le (by omega)
      have hf_k1 : Fits w (k + 1) := hfit.of_le (by omega)
      wram_exec [hs1_1, hs1_nb, hs1_w1, hs1_w3, hs1_w4, hs1_w6, hf_2k, hf_rn, hf_k1]
      refine ⟨⟨by omega, by omega,
         fun r hr18 => by
           rw [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w3.val)),
             Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w6.val)),
             Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w5.val)),
             Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w4.val)),
             hs1f r (reg_ne_work hr18 (by decide)) (reg_ne_work hr18 (by decide))
               (reg_ne_work hr18 (by decide)) (reg_ne_work hr18 (by decide)),
             Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w7.val)),
             Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w7.val)),
             Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w7.val)),
             hzf r hr18],
         by wram_simp [hs1_w1],
         by wram_simp; exact h2k_eq,
         by wram_simp [hs1_w6],
         by wram_simp; exact hknb_next,
         fun k' hk' i hi => ?_,
         fun a ha => ?_⟩, by wram_simp⟩
      · wram_simp
        by_cases hke : k' = k
        · subst hke; exact hs1col i (by omega)
        · have hk'lt : k' < k := by omega
          have h1 : k' * nb + nb ≤ k * nb := by
            have : (k' + 1) * nb ≤ k * nb := Nat.mul_le_mul_right nb (by omega)
            linarith
          have hi_lt : i < nb := by have := Nat.two_pow_pos k'; omega
          rw [hs1out _ (by dsimp only [sb, nb] at h1 ⊢; omega)]
          exact hzst k' hk'lt i hi
      · wram_simp
        rw [hs1out a (by
          have ha' : ¬(sb + nb ≤ a ∧ a < sb + k * nb + nb) := by rw [hknb_next]; exact ha
          have h1 : nb ≤ k * nb := Nat.le_mul_of_pos_left nb hk1
          have h2 : numBlocks m - 2 ^ k + 1 ≤ nb := hlim_le
          dsimp only [sb, nb] at ha' h1 h2 ⊢; omega)]
        exact hzout a (by rw [← hknb_next] at ha; omega))
    (by wram_simp)
    ⟨by wram_simp, by wram_simp,
     fun r hr18 => by
       rw [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w6.val)),
         Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w5.val)),
         Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w4.val)),
         Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w3.val)),
         Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w1.val)),
         Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val)),
         Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val))],
     by wram_simp, by wram_simp; decide, by wram_simp; omega, by wram_simp; omega,
     fun k' hk' i hi => by
       have hk'0 : k' = 0 := by wram_simp at hk'; omega
       subst hk'0
       have hi_lt : i < nb := by simpa using hi
       simpa using hmem_st0 i hi_lt,
     fun _ _ => rfl⟩) ?_
  rintro y ⟨⟨_, _, hyf, _, _, _, hyw6, hyst, hyout⟩, _⟩
  wram_exec [hyw6]
  have htime : 7 + (ml * (20 * nb + 10 + 2) + 2) + 1 ≤ 116 * m + 14 := by
    have h1 : ml * (20 * nb + 12) ≤ 28 * ((ml + 1) * nb) := by
      have : 12 * ml ≤ 8 * ((ml + 1) * nb) := by nlinarith
      nlinarith
    nlinarith
  refine ⟨by wram_simp; omega,
    fun k hk i hi => hyst k (by omega) i hi,
    fun a ha => hyout a (by omega),
    fun r hr18 => by
      rw [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w2.val)), hyf r hr18],
    by wram_simp; exact hsb_end⟩

/-- **Linear-time `±1` RMQ preprocessing theorem:** from `D[0..m-1]` at `depthBase` (`m ≥ 1`),
`pm1PreprocCode` builds the complete Farach-Colton–Bender index in `[base, base + pm1IndexSpace m)`
within `247 * m + 65` instructions, leaving `PM1IndexMem` in memory, `PM1Regs` in registers `0..11`,
`base + pm1IndexSpace m` in `w2`, and preserving registers `12..17` and memory outside
`[base, base + pm1IndexSpace m)`. -/
theorem pm1PreprocCode_spec {w m depthBase base : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hpm1 : IsPM1 D m) (hdisj : depthBase + m ≤ base)
    (hfit : Fits w (base + 10 * m + 2)) (hfitD : Fits w (D (m - 1) + blockSize m))
    {x : Data 28}
    (hD : ∀ i < m, x.mem (depthBase + i) = D i)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hm_reg : x.regs mLen = m) (hw0 : x.regs w0 = depthBase) (hw1 : x.regs w1 = base) :
    ∃ y, ExecWithin w pm1PreprocCode x y (247 * m + 65) ∧
      PM1IndexMem D m base y.mem ∧
      PM1Regs m base y.regs ∧
      y.regs w2 = base + pm1IndexSpace m ∧
      (∀ r : Fin 28, 12 ≤ r.val → r.val < 18 → y.regs r = x.regs r) ∧
      (∀ a, ¬(base ≤ a ∧ a < base + pm1IndexSpace m) → y.mem a = x.mem a) := by
  obtain ⟨y1, he1, hm1, hr1, hw01, hb1, hbsq1, hnb1, hw41, hpad1, hlog1⟩ :=
    pm1BlockParamsCode_spec hm hfit h0 h1 h2 hm_reg hw0 hw1
  have hr1_0 : y1.regs zero = 0 := (hr1 zero (by decide)).trans h0
  have hr1_1 : y1.regs one = 1 := (hr1 one (by decide)).trans h1
  have hr1_2 : y1.regs two = 2 := (hr1 two (by decide)).trans h2
  have hr1_m : y1.regs mLen = m := (hr1 mLen (by decide)).trans hm_reg
  obtain ⟨y2, he2, hpad2, hout2, hr2⟩ :=
    pm1PadCopyCode_spec hm hdisj hfit hfitD (hm1 ▸ hD) hr1_0 hr1_1 hr1_m hw01 hpad1 hw41
  obtain ⟨y3, he3, hlog3, hout3, hr3⟩ :=
    pm1LogTableCode_spec hm hfit ((hr2 zero (by decide)).trans hr1_0)
      ((hr2 one (by decide)).trans hr1_1) ((hr2 two (by decide)).trans hr1_2)
      ((hr2 numBlk (by decide)).trans hnb1) ((hr2 logBase (by decide)).trans hlog1)
  obtain ⟨y4, he4, hmic4, hout4, hr4, hmb4, htb4⟩ :=
    pm1MicroTableCode_spec hm hfit
      ((hr3 zero (by decide)).trans ((hr2 zero (by decide)).trans hr1_0))
      ((hr3 one (by decide)).trans ((hr2 one (by decide)).trans hr1_1))
      ((hr3 blkSize (by decide)).trans ((hr2 blkSize (by decide)).trans hb1))
      ((hr3 blkSq (by decide)).trans ((hr2 blkSq (by decide)).trans hbsq1))
      ((hr3 numBlk (by decide)).trans ((hr2 numBlk (by decide)).trans hnb1))
      ((hr3 logBase (by decide)).trans ((hr2 logBase (by decide)).trans hlog1))
  have hpad4 : ∀ i < paddedLen m, y4.mem (base + i) = padDepth D m i := fun i hi => by
    rw [hout4 _ (by omega), hout3 _ (by omega)]; exact hpad2 i hi
  have hlog4 : ∀ i ≤ numBlocks m, y4.mem (base + paddedLen m + i) = Nat.log 2 i := fun i hi => by
    rw [hout4 _ (by omega)]; exact hlog3 i hi
  have hnb_pos : 1 ≤ numBlocks m := numBlocks_pos hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hnb_le : numBlocks m ≤ m := numBlocks_le hm
  have hb_le : blockSize m ≤ m := blockSize_le hm
  have hmic_le : numMasks m * (blockSize m * blockSize m) ≤ m := microTableSize_le hm
  obtain ⟨y5, he5, htype5, hst05, hout5, hr5, hsb5⟩ :=
    pm1BlockTypeCode_spec hm hfit
      ((hr4 zero (by decide) (by decide) (by decide)).trans
        ((hr3 zero (by decide)).trans ((hr2 zero (by decide)).trans hr1_0)))
      ((hr4 one (by decide) (by decide) (by decide)).trans
        ((hr3 one (by decide)).trans ((hr2 one (by decide)).trans hr1_1)))
      ((hr4 blkSize (by decide) (by decide) (by decide)).trans
        ((hr3 blkSize (by decide)).trans ((hr2 blkSize (by decide)).trans hb1)))
      ((hr4 blkSq (by decide) (by decide) (by decide)).trans
        ((hr3 blkSq (by decide)).trans ((hr2 blkSq (by decide)).trans hbsq1)))
      ((hr4 numBlk (by decide) (by decide) (by decide)).trans
        ((hr3 numBlk (by decide)).trans ((hr2 numBlk (by decide)).trans hnb1)))
      ((hr4 padBase (by decide) (by decide) (by decide)).trans
        ((hr3 padBase (by decide)).trans ((hr2 padBase (by decide)).trans hpad1)))
      hmb4 htb4 hpad4 hmic4
  have hpad5 : ∀ i < paddedLen m, y5.mem (base + i) = padDepth D m i := fun i hi => by
    rw [hout5 _ (by omega)]; exact hpad4 i hi
  have hlog5 : ∀ i ≤ numBlocks m, y5.mem (base + paddedLen m + i) = Nat.log 2 i := fun i hi => by
    rw [hout5 _ (by omega)]; exact hlog4 i hi
  have hmic5 : ∀ mask < numMasks m, ∀ i < blockSize m, ∀ j < blockSize m, i ≤ j →
      y5.mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
        (mask * blockSize m + i) * blockSize m + j) = microEntry (blockSize m) mask i j := by
    intro mask hmk i hi j hj hij
    have hlt_msz : (mask * blockSize m + i) * blockSize m + j <
        numMasks m * (blockSize m * blockSize m) := by
      have h1 : (mask * blockSize m + i) * blockSize m + blockSize m =
          (mask * blockSize m + (i + 1)) * blockSize m := by ring
      have h2 : (mask * blockSize m + (i + 1)) * blockSize m ≤
          (mask * blockSize m + blockSize m) * blockSize m := Nat.mul_le_mul_right _ (by omega)
      have h3 : (mask * blockSize m + blockSize m) * blockSize m =
          (mask + 1) * (blockSize m * blockSize m) := by ring
      have h4 : (mask + 1) * (blockSize m * blockSize m) ≤
          numMasks m * (blockSize m * blockSize m) := Nat.mul_le_mul_right _ (by omega)
      omega
    rw [hout5 _ (by omega)]
    exact hmic4 mask hmk i hi j hj hij
  obtain ⟨y6, he6, hst6, hout6, hr6, hw26⟩ :=
    pm1SparseTableCode_spec hm hpm1 hfit
      ((hr5 zero (by decide) (by decide)).trans
        ((hr4 zero (by decide) (by decide) (by decide)).trans
          ((hr3 zero (by decide)).trans ((hr2 zero (by decide)).trans hr1_0))))
      ((hr5 one (by decide) (by decide)).trans
        ((hr4 one (by decide) (by decide) (by decide)).trans
          ((hr3 one (by decide)).trans ((hr2 one (by decide)).trans hr1_1))))
      ((hr5 numBlk (by decide) (by decide)).trans
        ((hr4 numBlk (by decide) (by decide) (by decide)).trans
          ((hr3 numBlk (by decide)).trans ((hr2 numBlk (by decide)).trans hnb1))))
      ((hr5 padBase (by decide) (by decide)).trans
        ((hr4 padBase (by decide) (by decide) (by decide)).trans
          ((hr3 padBase (by decide)).trans ((hr2 padBase (by decide)).trans hpad1))))
      ((hr5 logBase (by decide) (by decide)).trans
        ((hr4 logBase (by decide) (by decide) (by decide)).trans
          ((hr3 logBase (by decide)).trans ((hr2 logBase (by decide)).trans hlog1))))
      hsb5 hpad5 hlog5 hst05
  have hsp_ge : base + paddedLen m + (numBlocks m + 1) + blockSize m +
      numMasks m * (blockSize m * blockSize m) + 2 * numBlocks m ≤ base + pm1IndexSpace m := by
    unfold pm1IndexSpace
    have : 1 * numBlocks m ≤ (maxLog m + 1) * numBlocks m :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨y6, (he1.seq (he2.seq (he3.seq (he4.seq (he5.seq he6))))).mono (by omega),
    ⟨fun i hi => by rw [hout6 _ (by omega)]; exact hpad5 i hi,
     fun i hi => by rw [hout6 _ (by omega)]; exact hlog5 i hi,
     fun mask hmk i hi j hj hij => by
       have hlt_msz : (mask * blockSize m + i) * blockSize m + j <
           numMasks m * (blockSize m * blockSize m) := by
         have h1 : (mask * blockSize m + i) * blockSize m + blockSize m =
             (mask * blockSize m + (i + 1)) * blockSize m := by ring
         have h2 : (mask * blockSize m + (i + 1)) * blockSize m ≤
             (mask * blockSize m + blockSize m) * blockSize m := Nat.mul_le_mul_right _ (by omega)
         have h3 : (mask * blockSize m + blockSize m) * blockSize m =
             (mask + 1) * (blockSize m * blockSize m) := by ring
         have h4 : (mask + 1) * (blockSize m * blockSize m) ≤
             numMasks m * (blockSize m * blockSize m) := Nat.mul_le_mul_right _ (by omega)
         omega
       rw [hout6 _ (by omega)]; exact hmic5 mask hmk i hi j hj hij,
     fun blk hblk => by rw [hout6 _ (by omega)]; exact htype5 blk hblk,
     hst6⟩,
    ⟨(hr6 zero (by decide)).trans ((hr5 zero (by decide) (by decide)).trans
        ((hr4 zero (by decide) (by decide) (by decide)).trans
          ((hr3 zero (by decide)).trans ((hr2 zero (by decide)).trans hr1_0)))),
     (hr6 one (by decide)).trans ((hr5 one (by decide) (by decide)).trans
        ((hr4 one (by decide) (by decide) (by decide)).trans
          ((hr3 one (by decide)).trans ((hr2 one (by decide)).trans hr1_1)))),
     (hr6 two (by decide)).trans ((hr5 two (by decide) (by decide)).trans
        ((hr4 two (by decide) (by decide) (by decide)).trans
          ((hr3 two (by decide)).trans ((hr2 two (by decide)).trans hr1_2)))),
     (hr6 mLen (by decide)).trans ((hr5 mLen (by decide) (by decide)).trans
        ((hr4 mLen (by decide) (by decide) (by decide)).trans
          ((hr3 mLen (by decide)).trans ((hr2 mLen (by decide)).trans hr1_m)))),
     (hr6 blkSize (by decide)).trans ((hr5 blkSize (by decide) (by decide)).trans
        ((hr4 blkSize (by decide) (by decide) (by decide)).trans
          ((hr3 blkSize (by decide)).trans ((hr2 blkSize (by decide)).trans hb1)))),
     (hr6 blkSq (by decide)).trans ((hr5 blkSq (by decide) (by decide)).trans
        ((hr4 blkSq (by decide) (by decide) (by decide)).trans
          ((hr3 blkSq (by decide)).trans ((hr2 blkSq (by decide)).trans hbsq1)))),
     (hr6 numBlk (by decide)).trans ((hr5 numBlk (by decide) (by decide)).trans
        ((hr4 numBlk (by decide) (by decide) (by decide)).trans
          ((hr3 numBlk (by decide)).trans ((hr2 numBlk (by decide)).trans hnb1)))),
     (hr6 padBase (by decide)).trans ((hr5 padBase (by decide) (by decide)).trans
        ((hr4 padBase (by decide) (by decide) (by decide)).trans
          ((hr3 padBase (by decide)).trans ((hr2 padBase (by decide)).trans hpad1)))),
     (hr6 logBase (by decide)).trans ((hr5 logBase (by decide) (by decide)).trans
        ((hr4 logBase (by decide) (by decide) (by decide)).trans
          ((hr3 logBase (by decide)).trans ((hr2 logBase (by decide)).trans hlog1)))),
     (hr6 microBase (by decide)).trans ((hr5 microBase (by decide) (by decide)).trans hmb4),
     (hr6 typeBase (by decide)).trans ((hr5 typeBase (by decide) (by decide)).trans htb4),
     (hr6 stBase (by decide)).trans hsb5⟩,
    hw26,
    fun r hr12 hr18 =>
      (hr6 r hr18).trans ((hr5 r (fun h => by subst h; dsimp [stBase] at hr12; omega) hr18).trans
        ((hr4 r (fun h => by subst h; dsimp [microBase] at hr12; omega)
            (fun h => by subst h; dsimp [typeBase] at hr12; omega) hr18).trans
          ((hr3 r hr18).trans ((hr2 r hr18).trans (hr1 r (Or.inr ⟨hr12, hr18⟩)))))),
    fun a ha => by
      have hsp : base + paddedLen m + (numBlocks m + 1) + blockSize m +
          numMasks m * (blockSize m * blockSize m) + 2 * numBlocks m ≤ base + pm1IndexSpace m := by
        unfold pm1IndexSpace
        have : 1 * numBlocks m ≤ (maxLog m + 1) * numBlocks m :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      rw [hout6 a (by omega), hout5 a (by omega), hout4 a (by omega), hout3 a (by omega),
        hout2 a (by omega), hm1]⟩

private theorem pm1QuerySameCode_spec {w m base bl il ir : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hbl : bl < numBlocks m) (hil : il ≤ ir) (hir : ir < blockSize m)
    (hfit : Fits w (base + 10 * m + 2)) {x : Data 28}
    (hmem : PM1IndexMem D m base x.mem) (hreg : PM1Regs m base x.regs)
    (hw3 : x.regs w3 = bl) (hw4 : x.regs w4 = il) (hw6 : x.regs w6 = ir) :
    ∃ y, ExecWithin w pm1QuerySameCode x y 10 ∧
      y.mem = x.mem ∧
      y.regs w2 = bl * blockSize m +
        microEntry (blockSize m) (blockMask (padDepth D m) (blockSize m) (bl * blockSize m))
          il ir ∧
      (∀ reg : Fin 28, reg.val < 18 → y.regs reg = x.regs reg) := by
  set P := padDepth D m
  set b := blockSize m
  set nb := numBlocks m
  set nm := numMasks m
  set mb := base + paddedLen m + (nb + 1) + b
  set tb := mb + nm * (b * b)
  set mk := blockMask P b (bl * b)
  have hb_pos : 1 ≤ b := blockSize_pos m
  have hb_le : b ≤ m := blockSize_le hm
  have hnb_le : nb ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hmic_le : nm * (b * b) ≤ m := microTableSize_le hm
  have hmk_lt : mk < nm := blockMask_lt P b (bl * b)
  have hbl_mul : bl * b + b ≤ paddedLen m := by
    have : (bl + 1) * b ≤ nb * b := Nat.mul_le_mul_right b (by omega)
    unfold paddedLen; linarith
  have hrow_lt : mk * b + il < nm * b := by
    have h1 : mk * b + b = (mk + 1) * b := by ring
    have h2 : (mk + 1) * b ≤ nm * b := Nat.mul_le_mul_right b (by omega)
    omega
  have hnm_b_le : nm * b ≤ m :=
    le_trans (Nat.mul_le_mul_left nm (Nat.le_mul_self b)) hmic_le
  have hidx_lt : (mk * b + il) * b + ir < nm * (b * b) := by
    have h1 : (mk * b + il) * b + b = (mk * b + (il + 1)) * b := by ring
    have h2 : (mk * b + (il + 1)) * b ≤ (mk * b + b) * b := Nat.mul_le_mul_right b (by omega)
    have h3 : (mk * b + b) * b = (mk + 1) * (b * b) := by ring
    have h4 : (mk + 1) * (b * b) ≤ nm * (b * b) := Nat.mul_le_mul_right _ (by omega)
    omega
  have htype_bl : x.mem (tb + bl) = mk := hmem.type_eq bl hbl
  have hmic_read : x.mem (mb + ((mk * b + il) * b + ir)) = microEntry b mk il ir := by
    rw [show mb + ((mk * b + il) * b + ir) = mb + (mk * b + il) * b + ir by omega]
    exact hmem.micro_eq mk hmk_lt il (by omega) ir hir hil
  have hoff_lt : microEntry b mk il ir < b := by
    have := (isRMQ_rmqArgmin (relDepth b mk) hil).2.1; unfold microEntry; omega
  have hf1 : Fits w (tb + bl) := hfit.of_le (by omega)
  have hf2 : Fits w (mk * b) := hfit.of_le (by omega)
  have hf3 : Fits w (mk * b + il) := hfit.of_le (by omega)
  have hf4 : Fits w ((mk * b + il) * b) := hfit.of_le (by omega)
  have hf5 : Fits w ((mk * b + il) * b + ir) := hfit.of_le (by omega)
  have hf6 : Fits w (mb + ((mk * b + il) * b + ir)) := hfit.of_le (by omega)
  have hf7 : Fits w (bl * b) := hfit.of_le (by omega)
  have hf8 : Fits w (bl * b + microEntry b mk il ir) := hfit.of_le (by omega)
  have hrb : x.regs blkSize = b := hreg.hb
  have hrmb : x.regs microBase = mb := hreg.hmicro
  have hrtb : x.regs typeBase = tb := hreg.htype
  wram_exec [pm1QuerySameCode, hrb, hrmb, hrtb, hw3, hw4, hw6,
    htype_bl, hmic_read, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8]
  exact ⟨rfl, by wram_simp, fun reg hr18 => by
    rw [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w2.val)),
      Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w8.val)),
      Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w7.val)),
      Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w7.val)),
      Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w7.val)),
      Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w7.val)),
      Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w7.val)),
      Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w7.val)),
      Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w7.val)),
      Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w7.val))]⟩

private theorem pm1QueryEndsCode_spec {w m base bl il br ir : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hbl : bl < numBlocks m) (hbr : br < numBlocks m)
    (hil : il < blockSize m) (hir : ir < blockSize m)
    (hfit : Fits w (base + 10 * m + 2)) {x : Data 28}
    (hmem : PM1IndexMem D m base x.mem) (hreg : PM1Regs m base x.regs)
    (hw3 : x.regs w3 = bl) (hw4 : x.regs w4 = il)
    (hw5 : x.regs w5 = br) (hw6 : x.regs w6 = ir) :
    ∃ y, ExecWithin w pm1QueryEndsCode x y 26 ∧
      y.mem = x.mem ∧
      y.regs w3 = bl ∧ y.regs w5 = br ∧
      y.regs w2 =
        (let P := padDepth D m
         let b := blockSize m
         let pL := bl * b + microEntry b (blockMask P b (bl * b)) il (b - 1)
         let pR := br * b + microEntry b (blockMask P b (br * b)) 0 ir
         if P pR < P pL then pR else pL) ∧
      (∀ reg : Fin 28, reg.val < 18 → y.regs reg = x.regs reg) := by
  set P := padDepth D m
  set b := blockSize m
  set nb := numBlocks m
  set nm := numMasks m
  set mb := base + paddedLen m + (nb + 1) + b
  set tb := mb + nm * (b * b)
  set m1 := blockMask P b (bl * b)
  set m2 := blockMask P b (br * b)
  have hb_pos : 1 ≤ b := blockSize_pos m
  have hb_le : b ≤ m := blockSize_le hm
  have hnb_le : nb ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hmic_le : nm * (b * b) ≤ m := microTableSize_le hm
  have hm1_lt : m1 < nm := blockMask_lt P b (bl * b)
  have hm2_lt : m2 < nm := blockMask_lt P b (br * b)
  have hbl_mul : bl * b + b ≤ paddedLen m := by
    have : (bl + 1) * b ≤ nb * b := Nat.mul_le_mul_right b (by omega)
    unfold paddedLen; linarith
  have hbr_mul : br * b + b ≤ paddedLen m := by
    have : (br + 1) * b ≤ nb * b := Nat.mul_le_mul_right b (by omega)
    unfold paddedLen; linarith
  have hnm_b_le : nm * b ≤ m :=
    le_trans (Nat.mul_le_mul_left nm (Nat.le_mul_self b)) hmic_le
  have hrow1_lt : m1 * b + il < nm * b := by
    have h1 : m1 * b + b = (m1 + 1) * b := by ring
    have h2 : (m1 + 1) * b ≤ nm * b := Nat.mul_le_mul_right b (by omega)
    omega
  have hidx1_lt : (m1 * b + il) * b + (b - 1) < nm * (b * b) := by
    have h1 : (m1 * b + il) * b + b = (m1 * b + (il + 1)) * b := by ring
    have h2 : (m1 * b + (il + 1)) * b ≤ (m1 * b + b) * b := Nat.mul_le_mul_right b (by omega)
    have h3 : (m1 * b + b) * b = (m1 + 1) * (b * b) := by ring
    have h4 : (m1 + 1) * (b * b) ≤ nm * (b * b) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hidx2_lt : m2 * (b * b) + ir < nm * (b * b) := by
    have h1 : (m2 + 1) * (b * b) ≤ nm * (b * b) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (m2 + 1) * (b * b) = m2 * (b * b) + b * b := by ring
    have h3 : b ≤ b * b := Nat.le_mul_self b
    omega
  have htype1 : x.mem (tb + bl) = m1 := hmem.type_eq bl hbl
  have htype2 : x.mem (tb + br) = m2 := hmem.type_eq br hbr
  have hmic1 : x.mem (mb + ((m1 * b + il) * b + (b - 1))) = microEntry b m1 il (b - 1) := by
    rw [show mb + ((m1 * b + il) * b + (b - 1)) = mb + (m1 * b + il) * b + (b - 1) by omega]
    exact hmem.micro_eq m1 hm1_lt il hil (b - 1) (by omega) (by omega)
  have hmic2 : x.mem (mb + (m2 * (b * b) + ir)) = microEntry b m2 0 ir := by
    rw [show mb + (m2 * (b * b) + ir) = mb + (m2 * b + 0) * b + ir by ring]
    exact hmem.micro_eq m2 hm2_lt 0 hb_pos ir hir (Nat.zero_le ir)
  set pL := bl * b + microEntry b m1 il (b - 1)
  set pR := br * b + microEntry b m2 0 ir
  have hpL_lt : pL < paddedLen m := by
    have := (isRMQ_rmqArgmin (relDepth b m1) (by omega : il ≤ b - 1)).2.1
    unfold pL microEntry; omega
  have hpR_lt : pR < paddedLen m := by
    have := (isRMQ_rmqArgmin (relDepth b m2) (Nat.zero_le ir)).2.1
    unfold pR microEntry; omega
  have hpad1 : x.mem (base + pL) = P pL := hmem.pad_eq pL hpL_lt
  have hpad2 : x.mem (base + pR) = P pR := hmem.pad_eq pR hpR_lt
  have hf1 : Fits w (tb + bl) := hfit.of_le (by omega)
  have hf2 : Fits w (m1 * b) := hfit.of_le (by omega)
  have hf3 : Fits w (m1 * b + il) := hfit.of_le (by omega)
  have hf4 : Fits w ((m1 * b + il) * b) := hfit.of_le (by omega)
  have hf5 : Fits w (b - 1) := hfit.of_le (by omega)
  have hf6 : Fits w ((m1 * b + il) * b + (b - 1)) := hfit.of_le (by omega)
  have hf7 : Fits w (mb + ((m1 * b + il) * b + (b - 1))) := hfit.of_le (by omega)
  have hf8 : Fits w (bl * b) := hfit.of_le (by omega)
  have hf9 : Fits w pL := hfit.of_le (by omega)
  have hf10 : Fits w (tb + br) := hfit.of_le (by omega)
  have hf11 : Fits w (m2 * (b * b)) := hfit.of_le (by omega)
  have hf12 : Fits w (m2 * (b * b) + ir) := hfit.of_le (by omega)
  have hf13 : Fits w (mb + (m2 * (b * b) + ir)) := hfit.of_le (by omega)
  have hf14 : Fits w (br * b) := hfit.of_le (by omega)
  have hf15 : Fits w pR := hfit.of_le (by omega)
  have hf16 : Fits w (base + pL) := hfit.of_le (by omega)
  have hf17 : Fits w (base + pR) := hfit.of_le (by omega)
  have hrb : x.regs blkSize = b := hreg.hb
  have hrbsq : x.regs blkSq = b * b := hreg.hbSq
  have hrmb : x.regs microBase = mb := hreg.hmicro
  have hrtb : x.regs typeBase = tb := hreg.htype
  wram_exec [pm1QueryEndsCode, hreg.h1, hrb, hrbsq, hreg.hpad, hrmb, hrtb,
    hw3, hw4, hw5, hw6, htype1, htype2, hmic1, hmic2, hpad1, hpad2,
    hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12, hf13, hf14, hf15, hf16, hf17]
  all_goals
    refine ⟨rfl, by wram_simp [hw3], by wram_simp [hw5], ?_,
      fun reg hr18 => by
        simp only [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w2.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w4.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w7.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w8.val))]⟩
    dsimp only; wram_simp; dsimp only [pL, pR, m1, m2, P, b] at *; split_ifs <;> first | rfl | omega

private theorem pm1QueryMidCode_spec {w m base L br best0 : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hpm1 : IsPM1 D m) (hL : L < br) (hbr : br < numBlocks m)
    (hb0 : best0 < paddedLen m) (hfit : Fits w (base + 10 * m + 2)) {x : Data 28}
    (hmem : PM1IndexMem D m base x.mem) (hreg : PM1Regs m base x.regs)
    (hw2 : x.regs w2 = best0) (hw3 : x.regs w3 = L) (hw5 : x.regs w5 = br) :
    ∃ y, ExecWithin w pm1QueryMidCode x y 26 ∧
      y.mem = x.mem ∧
      y.regs w2 =
        (let P := padDepth D m
         let k := Nat.log 2 (br - L)
         let q1 := macroTable P m k L
         let q2 := macroTable P m k (br - 2 ^ k)
         let best1 := if P q1 < P best0 then q1 else best0
         if P q2 < P best1 then q2 else best1) ∧
      (∀ reg : Fin 28, reg.val < 18 → y.regs reg = x.regs reg) := by
  set P := padDepth D m
  set b := blockSize m
  set nb := numBlocks m
  set sb := base + paddedLen m + (nb + 1) + b + numMasks m * (b * b) + nb
  set len := br - L
  set k := Nat.log 2 len
  have hb_pos : 1 ≤ b := blockSize_pos m
  have hnb_le : nb ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hst_le : (maxLog m + 1) * nb ≤ 4 * m := sparseTableSize_le hm
  have hsp_le : pm1IndexSpace m ≤ 10 * m + 1 := pm1IndexSpace_le hm
  have hsb_end : sb + (maxLog m + 1) * nb = base + pm1IndexSpace m := by
    unfold pm1IndexSpace; dsimp only [sb, b, nb]; omega
  have hlen_add : L + len = br := Nat.add_sub_of_le (Nat.le_of_lt hL)
  have hlen_pos : 1 ≤ len := by omega
  have hlen_le_nb : len ≤ nb := by omega
  have hk_le_ml : k ≤ maxLog m := Nat.log_mono_right hlen_le_nb
  have hpow_le : 2 ^ k ≤ len := Nat.pow_log_le_self 2 (by omega)
  have h2k_le_br : 2 ^ k ≤ br := by linarith
  have hL_2k : L + 2 ^ k ≤ br := by linarith
  have hknb_le : k * nb + nb ≤ (maxLog m + 1) * nb := by
    have : (k + 1) * nb ≤ (maxLog m + 1) * nb := Nat.mul_le_mul_right nb (by omega)
    linarith
  have hP_pm1 : IsPM1 P (paddedLen m) := isPM1_padDepth hm hpm1 (paddedLen m)
  set q1 := macroTable P m k L
  set q2 := macroTable P m k (br - 2 ^ k)
  have hq1_lt : q1 < paddedLen m := by
    have hrmq : IsRMQ P (L * b) ((L + 2 ^ k) * b - 1) q1 := isRMQ_macroTable hP_pm1 k L (by omega)
    have h1 : (L + 2 ^ k) * b ≤ nb * b := Nat.mul_le_mul_right b (by omega)
    have h2 : 1 ≤ (L + 2 ^ k) * b := Nat.mul_pos (by have := Nat.two_pow_pos k; omega) hb_pos
    have hle : q1 ≤ (L + 2 ^ k) * b - 1 := hrmq.2.1
    have hpad_eq : paddedLen m = nb * b := rfl
    omega
  have hq2_lt : q2 < paddedLen m := by
    have hrmq : IsRMQ P ((br - 2 ^ k) * b) ((br - 2 ^ k + 2 ^ k) * b - 1) q2 :=
      isRMQ_macroTable hP_pm1 k (br - 2 ^ k) (by omega)
    have h1 : (br - 2 ^ k + 2 ^ k) * b ≤ nb * b := Nat.mul_le_mul_right b (by omega)
    have h2 : 1 ≤ (br - 2 ^ k + 2 ^ k) * b :=
      Nat.mul_pos (by have := Nat.two_pow_pos k; omega) hb_pos
    have hle : q2 ≤ (br - 2 ^ k + 2 ^ k) * b - 1 := hrmq.2.1
    have hpad_eq : paddedLen m = nb * b := rfl
    omega
  have hlog_read : x.mem (base + paddedLen m + (br - L)) = k := hmem.log_eq len hlen_le_nb
  have hshl_k : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
  have hst1 : x.mem (sb + k * nb + L) = q1 := hmem.st_eq k hk_le_ml L (by omega)
  have hst2 : x.mem (sb + k * nb + (br - 2 ^ k)) = q2 :=
    hmem.st_eq k hk_le_ml (br - 2 ^ k) (by omega)
  have hpad0 : x.mem (base + best0) = P best0 := hmem.pad_eq best0 hb0
  have hpad1 : x.mem (base + q1) = P q1 := hmem.pad_eq q1 hq1_lt
  have hpad2 : x.mem (base + q2) = P q2 := hmem.pad_eq q2 hq2_lt
  have hf1 : Fits w (br - L) := hfit.of_le (by dsimp only [len] at hlen_le_nb; omega)
  have hf2 : Fits w (base + paddedLen m + (br - L)) :=
    hfit.of_le (by dsimp only [len] at hlen_le_nb; omega)
  have hf3 : Fits w (2 ^ k) := hfit.of_le (by omega)
  have hf4 : Fits w (k * nb) := hfit.of_le (by omega)
  have hf5 : Fits w (sb + k * nb) := hfit.of_le (by omega)
  have hf6 : Fits w (sb + k * nb + L) := hfit.of_le (by omega)
  have hf7 : Fits w (base + best0) := hfit.of_le (by omega)
  have hf8 : Fits w (base + q1) := hfit.of_le (by omega)
  have hbr_sub_lt : br - 2 ^ k < nb := lt_of_le_of_lt (Nat.sub_le br (2 ^ k)) hbr
  have hf9 : Fits w (br - 2 ^ k) := hfit.of_le (by omega)
  have hf10 : Fits w (sb + k * nb + (br - 2 ^ k)) := hfit.of_le (by omega)
  have hf11 : Fits w (base + q2) := hfit.of_le (by omega)
  have hrnb : x.regs numBlk = nb := hreg.hnb
  have hrst : x.regs stBase = sb := hreg.hst
  wram_exec [pm1QueryMidCode, hreg.h1, hrnb, hreg.hpad, hreg.hlog, hrst,
    hw2, hw3, hw5, hlog_read, hshl_k, hst1, hst2, hpad0, hpad1, hpad2,
    hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11]
  all_goals
    refine ⟨rfl, ?_, fun reg hr18 => by
      simp only [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w2.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w4.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w6.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w7.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w8.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w9.val))]⟩
    dsimp only
    wram_simp
    dsimp only [q1, q2, k, len, P] at *
    split_ifs
    rfl

/-- **`O(1)` worst-case Word-RAM `±1` RMQ query theorem:** given a preprocessed `PM1IndexMem` and
`PM1Regs` for `D` of length `m ≥ 1`, `pm1QueryCode` answers any valid query `(l, r)` (`l ≤ r < m`)
in at most **64 instructions** (independent of `m`!), leaving `pm1Query D m l r` in `w2`, memory
unchanged, and all metadata registers `0..17` unchanged. -/
theorem pm1QueryCode_spec {w m base l r : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hpm1 : IsPM1 D m) (hlr : l ≤ r) (hr : r < m)
    (hfit : Fits w (base + 10 * m + 2))
    {x : Data 28} (hmem : PM1IndexMem D m base x.mem) (hreg : PM1Regs m base x.regs)
    (hl : x.regs w0 = l) (hr_reg : x.regs w1 = r) :
    ∃ y, ExecWithin w pm1QueryCode x y 64 ∧
      y.mem = x.mem ∧
      y.regs w2 = pm1Query D m l r ∧
      (∀ reg : Fin 28, reg.val < 18 → y.regs reg = x.regs reg) := by
  set P := padDepth D m
  set b := blockSize m
  set nb := numBlocks m
  set bl := l / b
  set il := l % b
  set br := r / b
  set ir := r % b
  have hb_pos : 1 ≤ b := blockSize_pos m
  have hmp_ge : m ≤ paddedLen m := le_paddedLen hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hil : il < b := Nat.mod_lt l hb_pos
  have hir : ir < b := Nat.mod_lt r hb_pos
  have hbl_le_br : bl ≤ br := Nat.div_le_div_right hlr
  have hbr_lt : br < nb := by
    have : r < nb * b := lt_of_lt_of_le hr hmp_ge
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hbl_lt : bl < nb := lt_of_le_of_lt hbl_le_br hbr_lt
  have hf_bl : Fits w bl := hfit.of_le (by have := Nat.div_le_self l b; omega)
  have hf_il : Fits w il := hfit.of_le (by have := blockSize_le hm; omega)
  have hf_br : Fits w br := hfit.of_le (by have := Nat.div_le_self r b; omega)
  have hf_ir : Fits w ir := hfit.of_le (by have := blockSize_le hm; omega)
  have hf_bl1 : Fits w (bl + 1) := hfit.of_le (by have := numBlocks_le hm; omega)
  have hrb : x.regs blkSize = b := hreg.hb
  wram_exec [pm1QueryCode, hrb, hl, hr_reg, hf_bl, hf_il, hf_br, hf_ir]
  · -- Same block (`bl = br`)
    have hsame : bl = br := hc
    have hil_le_ir : il ≤ ir := by
      have h1 : bl * b + il = l := by rw [Nat.mul_comm]; exact Nat.div_add_mod l b
      have h2 : br * b + ir = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r b
      rw [hsame] at h1; omega
    have hreg' : PM1Regs m base
        ((((x.set w3 bl).set w4 il).set w5 br).set w6 ir).regs :=
      ⟨by wram_simp [hreg.h0], by wram_simp [hreg.h1], by wram_simp [hreg.h2],
       by wram_simp [hreg.hm], by wram_simp [hreg.hb], by wram_simp [hreg.hbSq],
       by wram_simp [hreg.hnb], by wram_simp [hreg.hpad], by wram_simp [hreg.hlog],
       by wram_simp [hreg.hmicro], by wram_simp [hreg.htype], by wram_simp [hreg.hst]⟩
    refine WP.of_spec (pm1QuerySameCode_spec hm hbl_lt hil_le_ir hir hfit hmem hreg'
      (by wram_simp; rfl) (by wram_simp; rfl) (by wram_simp; rfl)) ?_
    rintro y ⟨hym, hyw2, hyf⟩
    refine ⟨by omega, hym, ?_, fun reg hr18 => (hyf reg hr18).trans (by
      simp only [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w3.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w4.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w5.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w6.val))])⟩
    rw [hyw2]; unfold pm1Query; dsimp only; dsimp only [bl, br, b] at hsame
    simp only [hsame, ↓reduceIte]; dsimp only [bl, il, ir, b]; rw [hsame]
  · -- Different blocks (`bl < br`)
    have hdiff : bl ≠ br := hc
    have hreg' : PM1Regs m base
        ((((x.set w3 bl).set w4 il).set w5 br).set w6 ir).regs :=
      ⟨by wram_simp [hreg.h0], by wram_simp [hreg.h1], by wram_simp [hreg.h2],
       by wram_simp [hreg.hm], by wram_simp [hreg.hb], by wram_simp [hreg.hbSq],
       by wram_simp [hreg.hnb], by wram_simp [hreg.hpad], by wram_simp [hreg.hlog],
       by wram_simp [hreg.hmicro], by wram_simp [hreg.htype], by wram_simp [hreg.hst]⟩
    refine WP.of_spec (pm1QueryEndsCode_spec hm hbl_lt hbr_lt hil hir hfit hmem hreg'
      (by wram_simp; rfl) (by wram_simp; rfl) (by wram_simp; rfl) (by wram_simp; rfl)) ?_
    rintro z ⟨hzm, hzw3, hzw5, hzw2, hzf⟩
    have hz1 : z.regs one = 1 := (hzf one (by decide)).trans (by wram_simp [hreg.h1])
    wram_exec [hz1, hzw3, hzw5, hf_bl1]
    · set pL := bl * b + microEntry b (blockMask P b (bl * b)) il (b - 1)
      set pR := br * b + microEntry b (blockMask P b (br * b)) 0 ir
      set best0 := if P pR < P pL then pR else pL
      have hb0_lt : best0 < paddedLen m := by
        have hbl_m : bl * b + b ≤ paddedLen m := by
          have : (bl + 1) * b ≤ nb * b := Nat.mul_le_mul_right b (by omega)
          unfold paddedLen; linarith
        have hbr_m : br * b + b ≤ paddedLen m := by
          have : (br + 1) * b ≤ nb * b := Nat.mul_le_mul_right b (by omega)
          unfold paddedLen; linarith
        have h1 : microEntry b (blockMask P b (bl * b)) il (b - 1) < b := by
          have := (isRMQ_rmqArgmin (relDepth b (blockMask P b (bl * b)))
            (by omega : il ≤ b - 1)).2.1
          unfold microEntry; omega
        have h2 : microEntry b (blockMask P b (br * b)) 0 ir < b := by
          have := (isRMQ_rmqArgmin (relDepth b (blockMask P b (br * b))) (Nat.zero_le ir)).2.1
          unfold microEntry; omega
        dsimp only [best0]; split_ifs <;> omega
      have hzreg : PM1Regs m base (z.set w3 (bl + 1)).regs :=
        ⟨by wram_simp [hzf zero (by decide), hreg.h0],
         by wram_simp [hzf one (by decide), hreg.h1],
         by wram_simp [hzf two (by decide), hreg.h2],
         by wram_simp [hzf mLen (by decide), hreg.hm],
         by wram_simp [hzf blkSize (by decide), hreg.hb],
         by wram_simp [hzf blkSq (by decide), hreg.hbSq],
         by wram_simp [hzf numBlk (by decide), hreg.hnb],
         by wram_simp [hzf padBase (by decide), hreg.hpad],
         by wram_simp [hzf logBase (by decide), hreg.hlog],
         by wram_simp [hzf microBase (by decide), hreg.hmicro],
         by wram_simp [hzf typeBase (by decide), hreg.htype],
         by wram_simp [hzf stBase (by decide), hreg.hst]⟩
      have hmid : bl + 1 < br := by assumption
      refine WP.of_spec (pm1QueryMidCode_spec hm hpm1 hmid hbr_lt hb0_lt hfit
        (by rw [Data.set_mem, hzm]; exact hmem) hzreg (by wram_simp [hzw2]) (by wram_simp)
        (by wram_simp [hzw5])) ?_
      rintro y ⟨hym, hyw2, hyf⟩
      refine ⟨by omega, hym.trans hzm, ?_, fun reg hr18 =>
        (hyf reg hr18).trans (by
          rw [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w3.val)), hzf reg hr18]
          simp only [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w3.val)),
            Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w4.val)),
            Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w5.val)),
            Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w6.val))])⟩
      rw [hyw2]; unfold pm1Query; dsimp only
      dsimp only [bl, br, b] at hdiff hmid; simp only [hdiff, hmid, ↓reduceIte]; rfl
    · have hnmid : ¬(bl + 1 < br) := by assumption
      refine ⟨hzm, ?_, fun reg hr18 => by
          rw [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w2.val)),
            Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w3.val)), hzf reg hr18]
          simp only [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w3.val)),
            Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w4.val)),
            Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w5.val)),
            Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w6.val))]⟩
      wram_simp [hzw2]; unfold pm1Query; dsimp only
      dsimp only [bl, br, b] at hdiff hnmid; simp only [hdiff, hnmid, ↓reduceIte]; rfl

/-! ### 5.3 Canonical Batch `±1` RMQ Program (`O(m + q)` time from `State.init`) -/

/-- Batch `±1` RMQ structured Word-RAM program: reads `encodePM1Input inp` from `Data.init`,
runs `pm1PreprocCode` in `O(m)` time, answers all `q` queries in `O(1)` time each via
`pm1QueryCode`, and writes the length-prefixed answer list at `out`. -/
def pm1RmqCode : Code .standard 28 :=
  .seq (ram[
    zero ← #0;
    one ← #1;
    two ← #2;
    mLen ← *one;
    qCount ← *two;
    w0 ← #3;
    qBase ← w0 + mLen;
    w1 ← two * qCount;
    w1 ← qBase + w1 ]) <|
  .seq pm1PreprocCode <|
  .seq (ram[
    out ← w2;
    *out ← qCount;
    nVerts ← zero ]) <|
  .loop (.lt nVerts qCount) (ram[
    w3 ← two * nVerts;
    w3 ← qBase + w3;
    w0 ← *w3;
    w3 ← w3 + one;
    w1 ← *w3;
    ⟪pm1QueryCode⟫;
    w3 ← out + one;
    w3 ← w3 + nVerts;
    *w3 ← w2;
    nVerts ← nVerts + one ])

/-- Canonical flat Word-RAM program for batch `±1` RMQ returning the answer list at `out`. -/
def pm1RmqProgram : Program .standard 28 := pm1RmqCode.program out

/-- `pm1RmqCode` never reads physical word width. -/
theorem pm1RmqCode_not_readsWidth : ¬pm1RmqCode.ReadsWidth := by decide

/-- `pm1RmqCode` is deterministic (`rand`-free). -/
theorem pm1RmqCode_isRandFree : pm1RmqCode.IsRandFree := by decide

/-- `pm1RmqProgram` never reads physical word width. -/
theorem pm1RmqProgram_not_readsWidth : ¬pm1RmqProgram.ReadsWidth :=
  Code.not_readsWidth_program pm1RmqCode_not_readsWidth out

/-- `pm1RmqProgram` is deterministic (`rand`-free). -/
theorem pm1RmqProgram_isRandFree : pm1RmqProgram.IsRandFree :=
  Code.isRandFree_program.mpr pm1RmqCode_isRandFree

/-- Helper: memory readback for `Data.init (encodePM1Input inp)`. -/
private theorem init_pm1_mem (inp : PM1RMQInput) :
    (Data.init (encodePM1Input inp) : Data 28).mem 1 = inp.len ∧
    (Data.init (encodePM1Input inp) : Data 28).mem 2 = inp.queries.length ∧
    (∀ i < inp.len, (Data.init (encodePM1Input inp) : Data 28).mem (3 + i) = inp.depthFn i) ∧
    (∀ j (hj : j < inp.queries.length),
      (Data.init (encodePM1Input inp) : Data 28).mem (3 + inp.len + 2 * j) = inp.queries[j].1 ∧
      (Data.init (encodePM1Input inp) : Data 28).mem (3 + inp.len + 2 * j + 1) =
        inp.queries[j].2) := by
  have hget_pair : ∀ (qs : List (ℕ × ℕ)) (j : ℕ) (hj : j < qs.length),
      (qs.flatMap fun p => [p.1, p.2]).getD (2 * j) 0 = qs[j].1 ∧
      (qs.flatMap fun p => [p.1, p.2]).getD (2 * j + 1) 0 = qs[j].2 := by
    intro qs
    induction qs with
    | nil => intro _ hj; simp at hj
    | cons p qs ih =>
      intro j hj
      cases j with
      | zero => simp
      | succ j =>
        have h := ih j (by simpa using hj)
        rw [show 2 * (j + 1) = 2 * j + 2 by ring, show 2 * j + 2 + 1 = 2 * j + 1 + 2 by ring]
        simpa only [List.flatMap_cons, List.cons_append, List.nil_append, List.getD_cons_succ,
          List.getElem_cons_succ] using h
  refine ⟨rfl, rfl, fun i hi => ?_, fun j hj => ?_⟩
  · have h1 : (Data.init (encodePM1Input inp) : Data 28).mem (3 + i) =
        (encodePM1Input inp).getD (2 + i) 0 := by
      rw [show 3 + i = (2 + i) + 1 by omega, Data.init_mem_succ]
    rw [h1, encodePM1Input, show 2 + i = i + 1 + 1 by omega, List.getD_cons_succ,
      List.getD_cons_succ, List.getD_append _ _ _ _ (by simp [hi]),
      List.getD_eq_getElem _ _ (by simp [hi])]
    simp [PM1RMQInput.depthFn, hi]
  · constructor
    · have h1 : (Data.init (encodePM1Input inp) : Data 28).mem (3 + inp.len + 2 * j) =
          (encodePM1Input inp).getD (2 + inp.len + 2 * j) 0 := by
        rw [show 3 + inp.len + 2 * j = (2 + inp.len + 2 * j) + 1 by omega, Data.init_mem_succ]
      rw [h1, encodePM1Input, show 2 + inp.len + 2 * j = (inp.len + 2 * j) + 1 + 1 by omega,
        List.getD_cons_succ, List.getD_cons_succ,
        List.getD_append_right _ _ _ _ (by simp)]
      simpa using (hget_pair inp.queries j hj).1
    · have h1 : (Data.init (encodePM1Input inp) : Data 28).mem (3 + inp.len + 2 * j + 1) =
          (encodePM1Input inp).getD (2 + inp.len + 2 * j + 1) 0 := by
        rw [show 3 + inp.len + 2 * j + 1 = (2 + inp.len + 2 * j + 1) + 1 by omega,
          Data.init_mem_succ]
      rw [h1, encodePM1Input,
        show 2 + inp.len + 2 * j + 1 = (inp.len + (2 * j + 1)) + 1 + 1 by omega,
        List.getD_cons_succ, List.getD_cons_succ,
        List.getD_append_right _ _ _ _ (by simp)]
      simpa using (hget_pair inp.queries j hj).2

/-- **Structured batch `±1` RMQ execution certificate:** runs in `247 * m + 75 * q + 80`
Word-RAM instructions (`O(m + q)`), writing `pm1BatchAnswers inp` at `y.regs out`. -/
theorem pm1RmqCode_exec {w : ℕ} (inp : PM1RMQInput)
    (hw : Fits w (11 * inp.len + 3 * inp.queries.length + 10))
    (hDfit : Fits w (inp.depthFn (inp.len - 1) + blockSize inp.len)) :
    ∃ y, ExecWithin w pm1RmqCode (Data.init (encodePM1Input inp)) y
        (247 * inp.len + 75 * inp.queries.length + 80) ∧
      outputList y.mem (y.regs out) = pm1BatchAnswers inp ∧
      Fits w (y.regs out + (pm1BatchAnswers inp).length) := by
  set m := inp.len
  set q := inp.queries.length
  set workBase := 3 + m + 2 * q
  have hm : 1 ≤ m := inp.len_pos
  have hsp_le : pm1IndexSpace m ≤ 10 * m + 1 := pm1IndexSpace_le hm
  have hfit_pre : Fits w (workBase + 10 * m + 2) := hw.of_le (by omega)
  obtain ⟨hm1, hq2, hmemD, hmemQ⟩ := init_pm1_mem inp
  have hf3 : Fits w 3 := hw.of_le (by omega)
  have hf_qb : Fits w (3 + m) := hw.of_le (by omega)
  have hf_2q : Fits w (2 * q) := hw.of_le (by omega)
  have hf_wb : Fits w workBase := hw.of_le (by omega)
  wram_exec [pm1RmqCode, hm1, hq2, hf3, hf_qb, hf_2q, hf_wb]
  refine WP.of_spec (pm1PreprocCode_spec (D := inp.depthFn) (depthBase := 3) (base := workBase)
    hm inp.isPM1_depthFn (by omega) hfit_pre hDfit hmemD
    (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp; rfl) (by wram_simp)
    (by wram_simp; rfl)) ?_
  rintro y1 ⟨hpm1_mem, hpm1_reg, hy1_w2, hy1_hi, hy1_out⟩
  have hy1_qb : y1.regs qBase = 3 + m :=
    (hy1_hi qBase (by decide) (by decide)).trans (by wram_simp; rfl)
  have hy1_qc : y1.regs qCount = q :=
    (hy1_hi qCount (by decide) (by decide)).trans (by wram_simp; rfl)
  set outBase := workBase + pm1IndexSpace m
  wram_exec [hpm1_reg.h0, hy1_w2, hy1_qc]
  let Pq (j : ℕ) (z : Data 28) : Prop :=
    j ≤ q ∧
    PM1IndexMem inp.depthFn m workBase z.mem ∧
    PM1Regs m workBase z.regs ∧
    z.regs qBase = 3 + m ∧ z.regs qCount = q ∧ z.regs out = outBase ∧
    z.mem outBase = q ∧
    (∀ i (hi : i < q), i < j → z.mem (outBase + 1 + i) =
      pm1Query inp.depthFn m inp.queries[i].1 inp.queries[i].2) ∧
    (∀ a, a < outBase → z.mem a = y1.mem a)
  refine WP.of_spec (ExecWithin.loop_count (T := 73) (N := q) (index := nVerts) (limit := qCount) Pq
    (fun z hz => hz.2.2.2.2.1)
    (fun z ⟨hj_le, hzmem, hzreg, hzqb, hzqc, hzout, hzlen, hzans, hzlow⟩ hj_lt => by
      have hqv := inp.queries_valid inp.queries[z.regs nVerts] (List.getElem_mem hj_lt)
      have hql : z.mem (3 + m + 2 * z.regs nVerts) = inp.queries[z.regs nVerts].1 := by
        rw [hzlow _ (by unfold outBase pm1IndexSpace; omega),
          hy1_out _ (by unfold workBase; omega)]
        exact (hmemQ (z.regs nVerts) hj_lt).1
      have hqr : z.mem (3 + m + 2 * z.regs nVerts + 1) = inp.queries[z.regs nVerts].2 := by
        rw [hzlow _ (by unfold outBase pm1IndexSpace; omega),
          hy1_out _ (by unfold workBase; omega)]
        exact (hmemQ (z.regs nVerts) hj_lt).2
      have hf1 : Fits w (2 * z.regs nVerts) := hw.of_le (by omega)
      have hf2 : Fits w (3 + m + 2 * z.regs nVerts) := hw.of_le (by omega)
      have hf3' : Fits w (3 + m + 2 * z.regs nVerts + 1) := hw.of_le (by omega)
      wram_exec [hzreg.h1, hzreg.h2, hzqb, hql, hqr, hf1, hf2, hf3']
      refine WP.of_spec (pm1QueryCode_spec hm inp.isPM1_depthFn hqv.1 hqv.2 hfit_pre hzmem
        ⟨by wram_simp [hzreg.h0], by wram_simp [hzreg.h1], by wram_simp [hzreg.h2],
         by wram_simp [hzreg.hm], by wram_simp [hzreg.hb], by wram_simp [hzreg.hbSq],
         by wram_simp [hzreg.hnb], by wram_simp [hzreg.hpad], by wram_simp [hzreg.hlog],
         by wram_simp [hzreg.hmicro], by wram_simp [hzreg.htype], by wram_simp [hzreg.hst]⟩
        (by wram_simp) (by wram_simp)) ?_
      rintro z' ⟨hz'm, hz'w2, hz'f⟩
      have hz'1 : z'.regs one = 1 := (hz'f one (by decide)).trans (by wram_simp [hzreg.h1])
      have hz'out : z'.regs out = outBase := (hz'f out (by decide)).trans (by wram_simp [hzout])
      have hz'nv : z'.regs nVerts = z.regs nVerts := (hz'f nVerts (by decide)).trans (by wram_simp)
      have hf_o1 : Fits w (outBase + 1) := hw.of_le (by omega)
      have hf_oj : Fits w (outBase + 1 + z.regs nVerts) := hw.of_le (by omega)
      have hf_j1 : Fits w (z.regs nVerts + 1) := hw.of_le (by omega)
      wram_exec [hz'1, hz'out, hz'nv, hz'w2, hf_o1, hf_oj, hf_j1]
      have hpm1_pres : PM1IndexMem inp.depthFn m workBase
          (Function.update z'.mem (outBase + 1 + z.regs nVerts)
            (pm1Query inp.depthFn m inp.queries[z.regs nVerts].1
              inp.queries[z.regs nVerts].2)) := by
        have hlt_out : ∀ a < outBase,
            Function.update z'.mem (outBase + 1 + z.regs nVerts)
              (pm1Query inp.depthFn m inp.queries[z.regs nVerts].1 inp.queries[z.regs nVerts].2) a =
              z.mem a :=
          fun a ha => by rw [Function.update_of_ne (by omega), hz'm]; rfl
        refine ⟨fun i hi => by
            rw [hlt_out _ (by unfold outBase pm1IndexSpace; omega)]; exact hzmem.pad_eq i hi,
          fun i hi => by
            rw [hlt_out _ (by unfold outBase pm1IndexSpace; omega)]; exact hzmem.log_eq i hi,
          fun mk hmk i hi j' hj' hij' => by
            have hlt_msz : (mk * blockSize m + i) * blockSize m + j' <
                numMasks m * (blockSize m * blockSize m) := by
              have h1 : (mk * blockSize m + i) * blockSize m + blockSize m =
                  (mk * blockSize m + (i + 1)) * blockSize m := by ring
              have h2 : (mk * blockSize m + (i + 1)) * blockSize m ≤
                  (mk * blockSize m + blockSize m) * blockSize m :=
                Nat.mul_le_mul_right _ (by omega)
              have h3 : (mk * blockSize m + blockSize m) * blockSize m =
                  (mk + 1) * (blockSize m * blockSize m) := by ring
              have h4 : (mk + 1) * (blockSize m * blockSize m) ≤
                  numMasks m * (blockSize m * blockSize m) := Nat.mul_le_mul_right _ (by omega)
              omega
            rw [hlt_out _ (by unfold outBase pm1IndexSpace; omega)]
            exact hzmem.micro_eq mk hmk i hi j' hj' hij',
          fun blk hblk => by
            rw [hlt_out _ (by unfold outBase pm1IndexSpace; omega)]; exact hzmem.type_eq blk hblk,
          fun k hk i hi => by
            have h1 : k * numBlocks m + i < (maxLog m + 1) * numBlocks m := by
              have ha : (k + 1) * numBlocks m ≤ (maxLog m + 1) * numBlocks m :=
                Nat.mul_le_mul_right _ (by omega)
              have hb : i < numBlocks m := by have := Nat.two_pow_pos k; omega
              nlinarith
            rw [hlt_out _ (by unfold outBase pm1IndexSpace; omega)]; exact hzmem.st_eq k hk i hi⟩
      refine ⟨⟨by omega, hpm1_pres,
         ⟨by wram_simp [hz'f zero (by decide), hzreg.h0],
          by wram_simp [hz'f one (by decide), hzreg.h1],
          by wram_simp [hz'f two (by decide), hzreg.h2],
          by wram_simp [hz'f mLen (by decide), hzreg.hm],
          by wram_simp [hz'f blkSize (by decide), hzreg.hb],
          by wram_simp [hz'f blkSq (by decide), hzreg.hbSq],
          by wram_simp [hz'f numBlk (by decide), hzreg.hnb],
          by wram_simp [hz'f padBase (by decide), hzreg.hpad],
          by wram_simp [hz'f logBase (by decide), hzreg.hlog],
          by wram_simp [hz'f microBase (by decide), hzreg.hmicro],
          by wram_simp [hz'f typeBase (by decide), hzreg.htype],
          by wram_simp [hz'f stBase (by decide), hzreg.hst]⟩,
         by wram_simp [hz'f qBase (by decide), hzqb],
         by wram_simp [hz'f qCount (by decide), hzqc],
         by wram_simp [hz'out],
         by wram_simp [show outBase ≠ outBase + 1 + z.regs nVerts by omega, hz'm, hzlen],
         fun i hi hi' => ?_,
         fun a ha => by
           wram_simp [show a ≠ outBase + 1 + z.regs nVerts by omega, hz'm, hzlow a ha]⟩,
        by wram_simp⟩
      · by_cases hie : i = z.regs nVerts
        · subst hie; wram_simp
        · wram_simp [show outBase + 1 + i ≠ outBase + 1 + z.regs nVerts by omega, hz'm]
          exact hzans i hi (by omega))
    (by wram_simp; exact Nat.zero_le _)
    ⟨by wram_simp; exact Nat.zero_le _,
     ⟨fun i hi => by
        have hne : workBase + i ≠ outBase := by unfold outBase pm1IndexSpace; omega
        wram_simp [hne, hpm1_mem.pad_eq i hi],
      fun i hi => by
        have hne : workBase + paddedLen m + i ≠ outBase := by unfold outBase pm1IndexSpace; omega
        wram_simp [hne, hpm1_mem.log_eq i hi],
      fun mk hmk i hi j' hj' hij' => by
        have hlt_msz : (mk * blockSize m + i) * blockSize m + j' <
            numMasks m * (blockSize m * blockSize m) := by
          have h1 : (mk * blockSize m + i) * blockSize m + blockSize m =
              (mk * blockSize m + (i + 1)) * blockSize m := by ring
          have h2 : (mk * blockSize m + (i + 1)) * blockSize m ≤
              (mk * blockSize m + blockSize m) * blockSize m := Nat.mul_le_mul_right _ (by omega)
          have h3 : (mk * blockSize m + blockSize m) * blockSize m =
              (mk + 1) * (blockSize m * blockSize m) := by ring
          have h4 : (mk + 1) * (blockSize m * blockSize m) ≤
              numMasks m * (blockSize m * blockSize m) := Nat.mul_le_mul_right _ (by omega)
          omega
        have hne : workBase + paddedLen m + (numBlocks m + 1) + blockSize m +
            (mk * blockSize m + i) * blockSize m + j' ≠ outBase := by
          unfold outBase pm1IndexSpace; omega
        wram_simp [hne, hpm1_mem.micro_eq mk hmk i hi j' hj' hij'],
      fun blk hblk => by
        have hne : workBase + paddedLen m + (numBlocks m + 1) + blockSize m +
            numMasks m * (blockSize m * blockSize m) + blk ≠ outBase := by
          unfold outBase pm1IndexSpace; omega
        wram_simp [hne, hpm1_mem.type_eq blk hblk],
      fun k hk i hi => by
        have h1 : k * numBlocks m + i < (maxLog m + 1) * numBlocks m := by
          have ha : (k + 1) * numBlocks m ≤ (maxLog m + 1) * numBlocks m :=
            Nat.mul_le_mul_right _ (by omega)
          have hb : i < numBlocks m := by have := Nat.two_pow_pos k; omega
          nlinarith
        have hne : workBase + paddedLen m + (numBlocks m + 1) + blockSize m +
            numMasks m * (blockSize m * blockSize m) + numBlocks m +
            k * numBlocks m + i ≠ outBase := by
          unfold outBase pm1IndexSpace; omega
        wram_simp [hne, hpm1_mem.st_eq k hk i hi]⟩,
     ⟨by wram_simp [hpm1_reg.h0], by wram_simp [hpm1_reg.h1], by wram_simp [hpm1_reg.h2],
      by wram_simp [hpm1_reg.hm], by wram_simp [hpm1_reg.hb], by wram_simp [hpm1_reg.hbSq],
      by wram_simp [hpm1_reg.hnb], by wram_simp [hpm1_reg.hpad], by wram_simp [hpm1_reg.hlog],
      by wram_simp [hpm1_reg.hmicro], by wram_simp [hpm1_reg.htype], by wram_simp [hpm1_reg.hst]⟩,
     by wram_simp [hy1_qb], by wram_simp [hy1_qc], by wram_simp, by wram_simp,
     fun i _ hi => by wram_simp at hi,
     fun a ha => by wram_simp [show a ≠ outBase by omega]⟩) ?_
  rintro y ⟨⟨_, _, _, _, _, hyout, hylen, hyans, _⟩, _⟩
  refine ⟨by wram_simp; omega, ?_, ?_⟩
  · rw [hyout, outputList_eq_iff]
    refine ⟨by rw [hylen, length_pm1BatchAnswers], fun i => ?_⟩
    have hi : i.val < q := by simpa [length_pm1BatchAnswers] using i.isLt
    change y.mem (outBase + 1 + i.val) = (pm1BatchAnswers inp)[i.val]
    rw [hyans i.val hi hi]
    simp [pm1BatchAnswers]; rfl
  · rw [hyout, length_pm1BatchAnswers]
    exact hw.of_le (by omega)

/-- **Canonical Word-RAM `ComputesListInTime` certificate for `±1` RMQ:** `pm1RmqProgram` computes
`pm1BatchAnswers inp` from `State.init (encodePM1Input inp)` in `247 * m + 75 * q + 81`
instructions (`O(m + q)` time, `O(m + q)` space, `¬ReadsWidth`, `IsRandFree`). -/
theorem pm1RmqProgram_computesListInTime :
    pm1RmqProgram.ComputesListInTime (fun _ inp => encodePM1Input inp)
      (fun inp _ => 247 * inp.len + 75 * inp.queries.length + 81)
      (fun inp w =>
        Fits w (11 * inp.len + 3 * inp.queries.length + 10) ∧
        Fits w (inp.depthFn (inp.len - 1) + blockSize inp.len))
      pm1BatchAnswers :=
  pm1RmqCode.computesListInTime_program out fun inp _ hw _ =>
    pm1RmqCode_exec inp hw.1 hw.2

/-! ## Section 6: Word-RAM Euler Tour, LCA (`O(n + q)`), Cartesian Tree, and General RMQ -/

/-! ### 6.1 Linear-Time Word-RAM Euler Tour on CSR Rooted Trees -/

/-- Descend branch of `eulerTourStepCode`: advance child cursor and push next child onto stack. -/
private def eulerTourDescendCode : Code .standard 28 := ram[
  w8 ← w6 + one;
  *w5 ← w8;
  w8 ← logBase + w6;
  w8 ← *w8;
  w9 ← blkSize + w0;
  *w9 ← w8;
  w9 ← padBase + w8;
  w9 ← *w9;
  w7 ← blkSq + w0;
  *w7 ← w9;
  w0 ← w0 + one;
  w2 ← w2 + one;
  w9 ← tourBase + w1;
  *w9 ← w8;
  w9 ← numBlk + w1;
  *w9 ← w2;
  w9 ← firstBase + w8;
  *w9 ← w1;
  w1 ← w1 + one ]

/-- Ascend branch of `eulerTourStepCode`: pop top vertex and emit parent revisit if stack nonempty.
-/
private def eulerTourAscendCode : Code .standard 28 := ram[
  w0 ← w3;
  if zero < w0 then [
    w2 ← w2 - one;
    w8 ← w0 - one;
    w8 ← blkSize + w8;
    w8 ← *w8;
    w9 ← tourBase + w1;
    *w9 ← w8;
    w9 ← numBlk + w1;
    *w9 ← w2;
    w1 ← w1 + one
  ] else [
    w2 ← w2
  ] ]

/-- One iteration of the iterative stack DFS in `eulerTourCode`: either descends to the next child
of the top stack vertex (pushing it and recording its first occurrence), or pops the finished
vertex and emits its parent if the stack remains nonempty. -/
private def eulerTourStepCode : Code .standard 28 := ram[
  w3 ← w0 - one;
  w4 ← blkSize + w3;
  w4 ← *w4;
  w5 ← blkSq + w3;
  w6 ← *w5;
  w7 ← padBase + w4;
  w7 ← w7 + one;
  w7 ← *w7;
  if w6 < w7 then [
    ⟪eulerTourDescendCode⟫
  ] else [
    ⟪eulerTourAscendCode⟫
  ] ]

/-- Linear-time iterative Word-RAM Euler tour builder on a CSR rooted tree:
takes `n` in `nVerts`, `root` in `w0`, `offBase` in `w1`, `childBase` in `w2`, and workspace
`etBase` in `w3`, writing `tour[0..2n-2]` at `tourBase = etBase + 2n`, `depth[0..2n-2]` at
`etBase + 4n - 1`, and `firstOcc[0..n-1]` at `firstBase = etBase + 6n - 2`, while leaving
`mLen = 2n - 1` and preserving registers `0..2` and `12, 15..17`. -/
def eulerTourCode : Code .standard 28 := ram[
  mLen ← two * nVerts;
  mLen ← mLen - one;
  padBase ← w1;
  logBase ← w2;
  blkSize ← w3;
  blkSq ← w3 + nVerts;
  tourBase ← blkSq + nVerts;
  numBlk ← tourBase + mLen;
  firstBase ← numBlk + mLen;
  *blkSize ← w0;
  w4 ← padBase + w0;
  w4 ← *w4;
  *blkSq ← w4;
  *tourBase ← w0;
  *numBlk ← zero;
  w4 ← firstBase + w0;
  *w4 ← zero;
  w0 ← one;
  w1 ← one;
  w2 ← zero;
  while zero < w0 do [
    ⟪eulerTourStepCode⟫
  ] ]

/-- `eulerTourCode` never reads physical word width. -/
theorem eulerTourCode_not_readsWidth : ¬eulerTourCode.ReadsWidth := by decide

/-- `eulerTourCode` is deterministic (`rand`-free). -/
theorem eulerTourCode_isRandFree : eulerTourCode.IsRandFree := by decide

/-- Pure lemma: if `c` occurs at index `t` of `l` and at no earlier index, then `l.idxOf c = t`. -/
private theorem idxOf_eq_of_first {α : Type*} [DecidableEq α] {l : List α} {t : ℕ} {c : α}
    (ht : t < l.length) (hget : l[t] = c) (hprev : ∀ i (hi : i < t), l[i]'(lt_trans hi ht) ≠ c) :
    l.idxOf c = t := by
  induction l generalizing t with
  | nil => simp at ht
  | cons a tl ih =>
    cases t with
    | zero =>
      simp only [List.getElem_cons_zero] at hget
      subst hget; simp
    | succ t =>
      simp only [List.getElem_cons_succ] at hget
      have hne : a ≠ c := hprev 0 (Nat.zero_lt_succ t)
      rw [List.idxOf_cons_ne tl hne]
      congr 1
      exact ih (by simpa using ht) hget fun i hi => hprev (i + 1) (Nat.succ_lt_succ hi)

/-- Logical invariant for the iterative Euler tour DFS on `T : RootedTree n` with stack `stk`
(head = top of stack). -/
private structure EulerDFSInv {n : ℕ} (T : RootedTree n) (offBase childBase etBase : ℕ)
    (m0 : ℕ → ℕ) (stk : List (Fin n × ℕ)) (z : Data 28) : Prop where
  /-- Fixed constants and base pointers. -/
  h0 : z.regs zero = 0
  h1 : z.regs one = 1
  h2 : z.regs two = 2
  hn : z.regs nVerts = n
  hm : z.regs mLen = 2 * n - 1
  hoff : z.regs padBase = offBase
  hch : z.regs logBase = childBase
  hsn : z.regs blkSize = etBase
  hse : z.regs blkSq = etBase + n
  htb : z.regs tourBase = etBase + 2 * n
  hdb : z.regs numBlk = etBase + 4 * n - 1
  hfb : z.regs firstBase = etBase + 6 * n - 2
  /-- Stack height matches `w0`. -/
  hsp : z.regs w0 = stk.length
  /-- Emitted prefix length `t` matches `w1` and satisfies `1 ≤ t ≤ 2 * n - 1`. -/
  ht_pos : 1 ≤ z.regs w1
  ht_le : z.regs w1 ≤ 2 * n - 1
  /-- When stack is nonempty, `w2` holds the depth of the top vertex (`stk.length - 1`). -/
  hcurD : ∀ hne : stk ≠ [], z.regs w2 = T.depth (stk.head hne).1 ∧ z.regs w2 = stk.length - 1
  /-- Every stack frame `(u, idx)` has `idx ≤ (T.children u).length` and depth `stk.length - 1 - j`.
  -/
  hstk_wf : ∀ j (hj : j < stk.length),
    stk[j].2 ≤ (T.children stk[j].1).length ∧
    T.depth stk[j].1 = stk.length - 1 - j ∧
    z.mem (etBase + (stk.length - 1 - j)) = stk[j].1.val ∧
    z.mem (etBase + n + (stk.length - 1 - j)) = T.childOffset stk[j].1.val + stk[j].2
  /-- Adjacent stack frames are parent-child links (`stk[j].1` is a child of `stk[j + 1].1`). -/
  hstk_link : ∀ j (hj : j + 1 < stk.length),
    stk[j].1 ∈ (T.children stk[j + 1].1).take stk[j + 1].2 ∧
    T.parent stk[j].1 = stk[j + 1].1 ∧ stk[j].1 ≠ T.root
  /-- The emitted prefix plus `eulerRem` of the logical stack equals `T.eulerTour`. -/
  htour_eq : T.eulerTour.take (z.regs w1) ++
      T.eulerRem (stk.map fun f => (f.1, (T.children f.1).drop f.2)) = T.eulerTour
  /-- Emitted `tour[0..t-1]` and `depth[0..t-1]` match `T.eulerTour` and `T.eulerDepth`. -/
  htour_mem : ∀ i (hi : i < z.regs w1),
    z.mem (etBase + 2 * n + i) = (T.eulerTour[i]'(by rw [T.length_eulerTour]; omega)).val ∧
    z.mem (etBase + 4 * n - 1 + i) = T.eulerDepth i
  /-- Every vertex already seen in `T.eulerTour.take t` has its `firstOcc` stored at `firstBase`. -/
  hfirst_mem : ∀ v : Fin n, v ∈ T.eulerTour.take (z.regs w1) →
    z.mem (etBase + 6 * n - 2 + v.val) = T.firstOcc v
  /-- No descendant of any unvisited child on the stack has appeared in the emitted prefix. -/
  hunvis : ∀ j (hj : j < stk.length), ∀ c ∈ (T.children stk[j].1).drop stk[j].2,
    ∀ i (hi : i < z.regs w1), ¬T.IsAncestor c (T.eulerTour[i]'(by rw [T.length_eulerTour]; omega))
  /-- Every vertex currently on the stack has already appeared in `T.eulerTour.take t`. -/
  hstk_seen : ∀ f ∈ stk, f.1 ∈ T.eulerTour.take (z.regs w1)
  /-- Memory outside `[etBase, etBase + 7 * n - 2)` is untouched. -/
  hframe : ∀ a, ¬(etBase ≤ a ∧ a < etBase + 7 * n - 2) → z.mem a = m0 a

/-- Helper: two distinct children of the same parent have disjoint descendant sets. -/
private theorem RootedTree.disjoint_descendants_of_ne_children {n : ℕ} (T : RootedTree n)
    {u c₁ c₂ x : Fin n} (h1 : c₁ ∈ T.children u) (h2 : c₂ ∈ T.children u) (hne : c₁ ≠ c₂)
    (hx1 : T.IsAncestor c₁ x) (hx2 : T.IsAncestor c₂ x) : False := by
  have hd1 : T.depth c₁ = T.depth u + 1 := by
    have h := (T.mem_children_iff u c₁).mp h1
    rw [T.depth_of_ne_root c₁ h.1, h.2]
  have hd2 : T.depth c₂ = T.depth u + 1 := by
    have h := (T.mem_children_iff u c₂).mp h2
    rw [T.depth_of_ne_root c₂ h.1, h.2]
  rcases T.isAncestor_total hx1 hx2 with h | h
  · have hup := h.2; rw [hd1, hd2, Nat.sub_self] at hup
    exact hne (by simpa [RootedTree.ancestorUp] using hup.symm)
  · have hup := h.2; rw [hd1, hd2, Nat.sub_self] at hup
    exact hne (by simpa [RootedTree.ancestorUp] using hup)

/-- Pure execution lemma for `eulerTourDescendCode`: executes the 19 straight-line instructions
and returns the exact updated registers and memory. -/
private theorem eulerTourDescendCode_exec {w offBase childBase etBase n sp t edgeVal cVal
    offCVal : ℕ}
    {z1 : Data 28}
    (hz1_1 : z1.regs one = 1) (hz1_off : z1.regs padBase = offBase)
    (hz1_ch : z1.regs logBase = childBase) (hz1_sn : z1.regs blkSize = etBase)
    (hz1_se : z1.regs blkSq = etBase + n) (hz1_tb : z1.regs tourBase = etBase + 2 * n)
    (hz1_db : z1.regs numBlk = etBase + 4 * n - 1)
    (hz1_fb : z1.regs firstBase = etBase + 6 * n - 2)
    (hw0 : z1.regs w0 = sp) (hw1 : z1.regs w1 = t) (hw2 : z1.regs w2 = sp - 1)
    (hw5 : z1.regs w5 = etBase + n + (sp - 1)) (hw6 : z1.regs w6 = edgeVal)
    (hmem_ch : z1.mem (childBase + edgeVal) = cVal)
    (hmem_offc : z1.mem (offBase + cVal) = offCVal)
    (hne_ch : childBase + edgeVal ≠ etBase + n + (sp - 1))
    (hne_oc1 : offBase + cVal ≠ etBase + sp)
    (hne_oc2 : offBase + cVal ≠ etBase + n + (sp - 1))
    (hf_e1 : Fits w (edgeVal + 1)) (hf_ch : Fits w (childBase + edgeVal))
    (hf_sn2 : Fits w (etBase + sp)) (hf_oc : Fits w (offBase + cVal))
    (hf_se2 : Fits w (etBase + n + sp)) (hf_sp1' : Fits w (sp + 1))
    (hf_d1 : Fits w (sp - 1 + 1)) (hf_tb : Fits w (etBase + 2 * n + t))
    (hf_db : Fits w (etBase + 4 * n - 1 + t)) (hf_fb : Fits w (etBase + 6 * n - 2 + cVal))
    (hf_t1 : Fits w (t + 1)) :
    ∃ z', ExecWithin w eulerTourDescendCode z1 z' 19 ∧
      (∀ r : Fin 28, r.val < 18 → z'.regs r = z1.regs r) ∧
      z'.regs w0 = sp + 1 ∧ z'.regs w1 = t + 1 ∧ z'.regs w2 = sp - 1 + 1 ∧
      z'.mem =
        Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update z1.mem (etBase + n + (sp - 1)) (edgeVal + 1))
                  (etBase + sp) cVal)
                (etBase + n + sp) offCVal)
              (etBase + 2 * n + t) cVal)
            (etBase + 4 * n - 1 + t) (sp - 1 + 1))
          (etBase + 6 * n - 2 + cVal) t := by
  have h1 : Function.update z1.mem (etBase + n + (sp - 1)) (edgeVal + 1)
      (childBase + edgeVal) = cVal := by rw [Function.update_of_ne hne_ch, hmem_ch]
  have h2 : Function.update (Function.update z1.mem (etBase + n + (sp - 1)) (edgeVal + 1))
      (etBase + sp) cVal (offBase + cVal) = offCVal := by
    rw [Function.update_of_ne hne_oc1, Function.update_of_ne hne_oc2, hmem_offc]
  refine (fun h : WP w eulerTourDescendCode z1 fun z' T_s =>
      T_s ≤ 19 ∧ (∀ r : Fin 28, r.val < 18 → z'.regs r = z1.regs r) ∧
      z'.regs w0 = sp + 1 ∧ z'.regs w1 = t + 1 ∧ z'.regs w2 = sp - 1 + 1 ∧
      z'.mem =
        Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update z1.mem (etBase + n + (sp - 1)) (edgeVal + 1))
                  (etBase + sp) cVal)
                (etBase + n + sp) offCVal)
              (etBase + 2 * n + t) cVal)
            (etBase + 4 * n - 1 + t) (sp - 1 + 1))
          (etBase + 6 * n - 2 + cVal) t =>
    let ⟨z', _, he, ht, hr, hw0', hw1', hw2', hm⟩ := h
    ⟨z', he.mono ht, hr, hw0', hw1', hw2', hm⟩) ?_
  wram_exec [eulerTourDescendCode, hz1_1, hz1_off, hz1_ch, hz1_sn, hz1_se, hz1_tb, hz1_db, hz1_fb,
    hw0, hw1, hw2, hw5, hw6, h1, h2, hf_e1, hf_ch, hf_sn2, hf_oc, hf_se2, hf_sp1',
    hf_d1, hf_tb, hf_db, hf_fb, hf_t1]
  refine ⟨fun r hr18 => by
      simp only [Data.write_regs,
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w1.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w2.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w7.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w8.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w9.val))],
    by wram_simp, by wram_simp, by wram_simp, by wram_simp [hmem_ch, hmem_offc]⟩

/-- Pure invariant preservation lemma for `hunvis` across one DFS descend step. -/
private theorem eulerDFS_hunvis_descend {n : ℕ} (T : RootedTree n)
    {u : Fin n} {idx t : ℕ} {rest : List (Fin n × ℕ)}
    (hidx_lt : idx < (T.children u).length)
    (ht_lt : t < 2 * n - 1)
    (htour_t : T.eulerTour[t]'(by rw [T.length_eulerTour]; exact ht_lt) =
      (T.children u)[idx]'hidx_lt)
    (hstk_link : ∀ j (hj : j + 1 < ((u, idx) :: rest).length),
      (((u, idx) :: rest)[j]'(by omega)).1 ∈
        (T.children (((u, idx) :: rest)[j + 1]'hj).1).take (((u, idx) :: rest)[j + 1]'hj).2 ∧
      T.parent (((u, idx) :: rest)[j]'(by omega)).1 = (((u, idx) :: rest)[j + 1]'hj).1 ∧
      (((u, idx) :: rest)[j]'(by omega)).1 ≠ T.root)
    (hunvis : ∀ j (hj : j < ((u, idx) :: rest).length),
      ∀ c ∈ (T.children (((u, idx) :: rest)[j]'hj).1).drop (((u, idx) :: rest)[j]'hj).2,
      ∀ i (hi : i < t),
        ¬T.IsAncestor c (T.eulerTour[i]'(by rw [T.length_eulerTour]; omega))) :
    let c := (T.children u)[idx]'hidx_lt
    let stk' : List (Fin n × ℕ) := (c, 0) :: (u, idx + 1) :: rest
    ∀ j (hj : j < stk'.length),
      ∀ c' ∈ (T.children (stk'[j]'hj).1).drop (stk'[j]'hj).2,
      ∀ i (hi : i < t + 1),
        ¬T.IsAncestor c' (T.eulerTour[i]'(by rw [T.length_eulerTour]; omega)) := by
  set stk : List (Fin n × ℕ) := (u, idx) :: rest
  set c := (T.children u)[idx]'hidx_lt
  set stk' : List (Fin n × ℕ) := (c, 0) :: (u, idx + 1) :: rest
  have hc_mem : c ∈ T.children u := List.getElem_mem hidx_lt
  have hc_ne := ((T.mem_children_iff u c).mp hc_mem).1
  have hc_par := ((T.mem_children_iff u c).mp hc_mem).2
  have hdrop_eq : (T.children u).drop idx = c :: (T.children u).drop (idx + 1) :=
    List.drop_eq_getElem_cons hidx_lt
  dsimp only
  intro j hj c' hc' i hi'
  have hc_anc_from : ∀ m (hm : m < stk'.length),
      m ≥ 1 → T.IsAncestor (stk'[m]'hm).1 c := by
    intro m hm hm1
    have huc : T.IsAncestor u c :=
      (T.isAncestor_iff_eq_or_parent u c).mpr (Or.inr ⟨hc_ne, hc_par ▸ T.isAncestor_refl u⟩)
    suffices ∀ d (m : ℕ) (hm : m < stk.length), m ≤ d → T.IsAncestor (stk[m]'hm).1 u by
      have hm_old : m - 1 < stk.length := by simp [stk'] at hm; simp [stk]; omega
      have h1 := this (m - 1) (m - 1) hm_old le_rfl
      have heq_f : (stk'[m]'hm).1 = (stk[m - 1]'hm_old).1 := by
        rcases m with _ | _ | m
        · omega
        · simp [stk', stk]
        · simp [stk', stk]
      rw [heq_f]
      exact T.isAncestor_trans h1 huc
    intro d
    induction d with
    | zero =>
      intro m hm h0
      have hm0 : m = 0 := by omega
      subst hm0
      simp only [stk, List.getElem_cons_zero]
      exact T.isAncestor_refl u
    | succ d ih =>
      intro m hm hle
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · simp only [stk, List.getElem_cons_zero]; exact T.isAncestor_refl u
      · have hprev := ih (m - 1) (by omega) (by omega)
        have hlink := hstk_link (m - 1) (by dsimp only [stk] at hm; omega)
        have hstep : T.IsAncestor (stk[m]'hm).1 (stk[m - 1]'(by omega)).1 := by
          have hm_eq : m - 1 + 1 = m := by omega
          have h1 := hlink.2.1; have h2 := hlink.2.2
          simp only [hm_eq] at h1
          exact (T.isAncestor_iff_eq_or_parent _ _).mpr
            (Or.inr ⟨h2, h1 ▸ T.isAncestor_refl _⟩)
        exact T.isAncestor_trans hstep hprev
  by_cases hit : i = t
  · subst hit
    rw [htour_t]
    rcases j with _ | _ | j
    · simp only [List.getElem_cons_zero, List.drop_zero] at hc'
      have h := (T.mem_children_iff c c').mp hc'
      have hdc' : T.depth c' = T.depth c + 1 := by rw [T.depth_of_ne_root c' h.1, h.2]
      intro hanc; have := hanc.1; omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hc'
      have hnod_drop : (c :: (T.children u).drop (idx + 1)).Nodup := by
        rw [← hdrop_eq]
        exact (List.drop_sublist idx (T.children u)).nodup (T.children_nodup u)
      have hne_cc' : c' ≠ c := fun he => (List.nodup_cons.mp hnod_drop).1 (he ▸ hc')
      intro hanc
      exact T.disjoint_descendants_of_ne_children (List.mem_of_mem_drop hc') hc_mem hne_cc'
        hanc (T.isAncestor_refl c)
    · have hj_old : j + 1 < stk.length := by
        simp only [List.length_cons] at hj; simp only [stk, List.length_cons]; omega
      have hlink := hstk_link j hj_old
      have hmem_prev : (stk[j]'(by omega)).1 ∈
          (T.children (stk[j + 1]'hj_old).1).take (stk[j + 1]'hj_old).2 := hlink.1
      have hmem_c' : c' ∈
          (T.children (stk[j + 1]'hj_old).1).drop (stk[j + 1]'hj_old).2 := by
        simpa [stk] using hc'
      have hnod := T.children_nodup (stk[j + 1]'hj_old).1
      rw [← List.take_append_drop (stk[j + 1]'hj_old).2 (T.children _),
        List.nodup_append] at hnod
      have hne_ch : c' ≠ (stk[j]'(by omega)).1 := fun he =>
        hnod.2.2 _ hmem_prev _ (he ▸ hmem_c') rfl
      have hanc_prev : T.IsAncestor (stk[j]'(by omega)).1 c := by
        have h1 := hc_anc_from (j + 1) (by
          simp only [List.length_cons] at hj; simp only [stk', List.length_cons]; omega) (by omega)
        have heq_j : (stk'[j + 1]'(by
            simp only [List.length_cons] at hj; simp only [stk', List.length_cons]; omega)).1 =
            (stk[j]'(by omega)).1 := by
          cases j <;> simp [stk', stk]
        rwa [heq_j] at h1
      intro hanc
      exact T.disjoint_descendants_of_ne_children (List.mem_of_mem_drop hmem_c')
        (List.mem_of_mem_take hmem_prev) hne_ch hanc hanc_prev
  · have hilt : i < t := by omega
    rcases j with _ | _ | j
    · simp only [List.getElem_cons_zero, List.drop_zero] at hc'
      have h := (T.mem_children_iff c c').mp hc'
      have hcc' : T.IsAncestor c c' :=
        (T.isAncestor_iff_eq_or_parent c c').mpr (Or.inr ⟨h.1, h.2 ▸ T.isAncestor_refl c⟩)
      intro hanc
      exact hunvis 0 (by simp [stk]) c (by
        simp only [stk, List.getElem_cons_zero, hdrop_eq]; exact List.mem_cons_self ..)
        i hilt (T.isAncestor_trans hcc' hanc)
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hc'
      exact hunvis 0 (by simp [stk]) c' (by
        simp only [stk, List.getElem_cons_zero, hdrop_eq]
        exact List.mem_cons_of_mem c hc') i hilt
    · have hj_old : j + 1 < stk.length := by
        simp only [List.length_cons] at hj; simp only [stk, List.length_cons]; omega
      exact hunvis (j + 1) hj_old c' (by simpa [stk] using hc') i hilt

/-- Helper: evaluating the 6-fold memory update of `eulerTourDescendCode` at any address
`a ≥ etBase + 6 * n - 2` distinct from `etBase + 6 * n - 2 + cVal` returns `m a`. -/
private theorem eulerDescend_mem_first_ne {etBase n sp t edgeVal cVal offCVal a : ℕ} {m : ℕ → ℕ}
    (hsp_lt : sp < n) (ht_lt : t < 2 * n - 1)
    (ha_ge : etBase + 6 * n - 2 ≤ a) (ha_ne : a ≠ etBase + 6 * n - 2 + cVal) :
    Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update m (etBase + n + (sp - 1)) (edgeVal + 1))
              (etBase + sp) cVal)
            (etBase + n + sp) offCVal)
          (etBase + 2 * n + t) cVal)
        (etBase + 4 * n - 1 + t) (sp - 1 + 1))
      (etBase + 6 * n - 2 + cVal) t a = m a := by
  rw [Function.update_of_ne ha_ne,
    Function.update_of_ne (by omega),
    Function.update_of_ne (by omega),
    Function.update_of_ne (by omega),
    Function.update_of_ne (by omega),
    Function.update_of_ne (by omega)]

private theorem eulerTourDescendCode_spec {w n offBase childBase etBase : ℕ}
    (T : RootedTree n) (hn : 1 ≤ n)
    (hoff_disj : offBase + (n + 1) ≤ etBase) (hch_disj : childBase + (n - 1) ≤ etBase)
    (hfit : Fits w (etBase + 7 * n))
    {m0 : ℕ → ℕ}
    (hoff_mem : ∀ u ≤ n, m0 (offBase + u) = T.childOffset u)
    (hch_mem : ∀ e (he : e < n - 1),
      m0 (childBase + e) = (T.flatChildren[e]'(by rw [T.length_flatChildren]; exact he)).val)
    {u : Fin n} {idx : ℕ} {rest : List (Fin n × ℕ)} {z z1 : Data 28}
    (hinv : EulerDFSInv T offBase childBase etBase m0 ((u, idx) :: rest) z)
    (hidx_lt : idx < (T.children u).length)
    (hmem_eq : z1.mem = z.mem)
    (hregs_lt : ∀ r : Fin 28, r.val < 18 → z1.regs r = z.regs r)
    (hw0 : z1.regs w0 = ((u, idx) :: rest).length)
    (hw1 : z1.regs w1 = z.regs w1)
    (hw2 : z1.regs w2 = ((u, idx) :: rest).length - 1)
    (hw5 : z1.regs w5 = etBase + n + (((u, idx) :: rest).length - 1))
    (hw6 : z1.regs w6 = T.childOffset u.val + idx) :
    ∃ z', ExecWithin w eulerTourDescendCode z1 z' 19 ∧
      EulerDFSInv T offBase childBase etBase m0
        (((T.children u)[idx]'hidx_lt, 0) :: (u, idx + 1) :: rest) z' ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
      (2 * n - 1 - z'.regs w1) + (if z'.regs w0 = 0 then 0 else 1) <
        (2 * n - 1 - z.regs w1) + (if z.regs w0 = 0 then 0 else 1) := by
  set stk : List (Fin n × ℕ) := (u, idx) :: rest
  set sp := stk.length
  set t := z.regs w1
  set c := (T.children u)[idx]'hidx_lt
  have hsp_eq : z.regs w0 = sp := hinv.hsp
  have hsp_pos : 1 ≤ sp := by simp [sp, stk]
  have htop_wf := hinv.hstk_wf 0 (by simp [stk])
  simp only [stk, List.getElem_cons_zero, Nat.sub_zero] at htop_wf
  obtain ⟨hidx_le, hdu_eq, hmem_sn, hmem_se⟩ := htop_wf
  have hdu_sp : T.depth u = sp - 1 := hdu_eq
  have hc_mem : c ∈ T.children u := List.getElem_mem hidx_lt
  have hc_ne := ((T.mem_children_iff u c).mp hc_mem).1
  have hc_par := ((T.mem_children_iff u c).mp hc_mem).2
  have hdc : T.depth c = T.depth u + 1 := by rw [T.depth_of_ne_root c hc_ne, hc_par]
  have hsp_lt_n : sp < n := by have := T.depth_lt c; omega
  have hdrop_eq : (T.children u).drop idx = c :: (T.children u).drop (idx + 1) :=
    List.drop_eq_getElem_cons hidx_lt
  have hrem_push : T.eulerRem (stk.map fun f => (f.1, (T.children f.1).drop f.2)) =
      c :: T.eulerRem (((c, 0) :: (u, idx + 1) :: rest).map fun f =>
        (f.1, (T.children f.1).drop f.2)) := by
    simp only [stk, List.map_cons, hdrop_eq, List.drop_zero]
    exact T.eulerRem_push u c ((T.children u).drop (idx + 1)) _
  have hrem_len : T.eulerTour.length = 2 * n - 1 := T.length_eulerTour
  have htake_len : (T.eulerTour.take t).length = t := by
    rw [List.length_take]; have := hinv.ht_le; omega
  have ht_lt : t < 2 * n - 1 := by
    have hlen_eq := congrArg List.length hinv.htour_eq
    rw [List.length_append, htake_len, hrem_push, List.length_cons, hrem_len] at hlen_eq
    omega
  have htour_t : T.eulerTour[t]'(by omega) = c := by
    have h1 := congrArg (fun l => l[t]?) hinv.htour_eq
    rw [List.getElem?_append_right (by rw [htake_len]), htake_len, Nat.sub_self, hrem_push,
      List.getElem?_cons_zero, List.getElem?_eq_getElem (by omega)] at h1
    exact (Option.some.inj h1).symm
  have hfirst_c : T.firstOcc c = t := by
    refine idxOf_eq_of_first (by omega) htour_t fun i hi => ?_
    have hnot := hinv.hunvis 0 (by simp [stk]) c (by
      simp only [stk, List.getElem_cons_zero, hdrop_eq]; exact List.mem_cons_self ..) i hi
    intro heq; exact hnot (heq ▸ T.isAncestor_refl c)
  have hflat_e := T.flatChildren_getElem u hidx_lt
  have he_lt : T.childOffset u.val + idx < n - 1 := by
    have := hflat_e.1; rwa [T.length_flatChildren] at this
  have hmem_ch : z1.mem (childBase + (T.childOffset u.val + idx)) = c.val := by
    rw [hmem_eq, hinv.hframe _ (by omega), hch_mem _ he_lt]
    exact congrArg Fin.val hflat_e.2
  have hmem_offc : z1.mem (offBase + c.val) = T.childOffset c.val := by
    rw [hmem_eq, hinv.hframe _ (by omega), hoff_mem c.val (le_of_lt c.isLt)]
  have hoff_c_le : T.childOffset c.val ≤ n - 1 := by
    rw [← T.childOffset_n]; exact T.childOffset_mono (le_of_lt c.isLt)
  obtain ⟨z', hexec, hregs', hw0', hw1', hw2', hmem'⟩ :=
    eulerTourDescendCode_exec
      ((hregs_lt one (by decide)).trans hinv.h1)
      ((hregs_lt padBase (by decide)).trans hinv.hoff)
      ((hregs_lt logBase (by decide)).trans hinv.hch)
      ((hregs_lt blkSize (by decide)).trans hinv.hsn)
      ((hregs_lt blkSq (by decide)).trans hinv.hse)
      ((hregs_lt tourBase (by decide)).trans hinv.htb)
      ((hregs_lt numBlk (by decide)).trans hinv.hdb)
      ((hregs_lt firstBase (by decide)).trans hinv.hfb)
      hw0 hw1 hw2 hw5 hw6 hmem_ch hmem_offc (by omega) (by omega) (by omega)
      (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega))
      (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega))
      (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega))
      (hfit.of_le (by omega)) (hfit.of_le (by omega))
  rw [hmem_eq] at hmem'
  set stk' : List (Fin n × ℕ) := (c, 0) :: (u, idx + 1) :: rest
  have hlen_stk' : stk'.length = sp + 1 := by simp [stk', sp, stk]
  have htake_succ : T.eulerTour.take (t + 1) = T.eulerTour.take t ++ [c] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), htour_t]; rfl
  have hr_eq : ∀ r : Fin 28, r.val < 18 → z'.regs r = z.regs r := fun r hr =>
    (hregs' r hr).trans (hregs_lt r hr)
  refine ⟨z', hexec, ?_, fun r _ hr18 => hr_eq r hr18, by
    rw [hw0', hw1', hsp_eq]
    have ht_lt' : z.regs w1 < 2 * n - 1 := ht_lt
    simp only [show sp + 1 ≠ 0 by omega, show sp ≠ 0 by omega, ↓reduceIte]
    dsimp only [t]; omega⟩
  refine
    { h0 := (hr_eq zero (by decide)).trans hinv.h0
      h1 := (hr_eq one (by decide)).trans hinv.h1
      h2 := (hr_eq two (by decide)).trans hinv.h2
      hn := (hr_eq nVerts (by decide)).trans hinv.hn
      hm := (hr_eq mLen (by decide)).trans hinv.hm
      hoff := (hr_eq padBase (by decide)).trans hinv.hoff
      hch := (hr_eq logBase (by decide)).trans hinv.hch
      hsn := (hr_eq blkSize (by decide)).trans hinv.hsn
      hse := (hr_eq blkSq (by decide)).trans hinv.hse
      htb := (hr_eq tourBase (by decide)).trans hinv.htb
      hdb := (hr_eq numBlk (by decide)).trans hinv.hdb
      hfb := (hr_eq firstBase (by decide)).trans hinv.hfb
      hsp := by rw [hw0', hlen_stk']
      ht_pos := by rw [hw1']; omega
      ht_le := by rw [hw1']; omega
      hcurD := fun _ => ⟨by rw [hw2']; simp only [stk', List.head_cons]; omega,
        by rw [hw2', hlen_stk']; omega⟩
      hstk_wf := fun j hj => ?_
      hstk_link := fun j hj => ?_
      htour_eq := by
        rw [hw1', htake_succ, List.append_assoc, List.singleton_append, ← hrem_push]
        exact hinv.htour_eq
      htour_mem := fun i hi => ?_
      hfirst_mem := fun v hv => ?_
      hunvis := fun j hj c' hc' i hi => ?_
      hstk_seen := fun f hf => by
        rw [hw1', htake_succ, List.mem_append, List.mem_singleton]
        rcases List.mem_cons.mp hf with rfl | hf1
        · exact Or.inr rfl
        · rcases List.mem_cons.mp hf1 with rfl | hf2
          · exact Or.inl (hinv.hstk_seen (u, idx) (by simp [stk]))
          · exact Or.inl (hinv.hstk_seen f (by simp [stk, hf2]))
      hframe := fun a ha => by
        rw [hmem']
        simp only [Function.update_of_ne (show a ≠ etBase + 6 * n - 2 + c.val by omega),
          Function.update_of_ne (show a ≠ etBase + 4 * n - 1 + t by omega),
          Function.update_of_ne (show a ≠ etBase + 2 * n + t by omega),
          Function.update_of_ne (show a ≠ etBase + n + sp by omega),
          Function.update_of_ne (show a ≠ etBase + sp by omega),
          Function.update_of_ne (show a ≠ etBase + n + (sp - 1) by omega)]
        exact hinv.hframe a ha }
  · -- hstk_wf
    rcases j with _ | _ | j
    · simp only [stk', List.getElem_cons_zero, hlen_stk']
      refine ⟨Nat.zero_le _, by omega, ?_, ?_⟩
      · rw [hmem']
        simp only [Nat.add_sub_cancel, Nat.sub_zero,
          Function.update_of_ne (show etBase + sp ≠ etBase + 6 * n - 2 + c.val by omega),
          Function.update_of_ne (show etBase + sp ≠ etBase + 4 * n - 1 + t by omega),
          Function.update_of_ne (show etBase + sp ≠ etBase + 2 * n + t by omega),
          Function.update_of_ne (show etBase + sp ≠ etBase + n + sp by omega),
          Function.update_self]
      · rw [hmem']
        simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.add_zero,
          Function.update_of_ne (show etBase + n + sp ≠ etBase + 6 * n - 2 + c.val by omega),
          Function.update_of_ne (show etBase + n + sp ≠ etBase + 4 * n - 1 + t by omega),
          Function.update_of_ne (show etBase + n + sp ≠ etBase + 2 * n + t by omega),
          Function.update_self]
    · simp only [stk', List.getElem_cons_succ, List.getElem_cons_zero, hlen_stk']
      have hidx1 : sp + 1 - 1 - 1 = sp - 1 := by omega
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [hmem', hidx1]
        simp only [
          Function.update_of_ne (show etBase + (sp - 1) ≠ etBase + 6 * n - 2 + c.val by omega),
          Function.update_of_ne (show etBase + (sp - 1) ≠ etBase + 4 * n - 1 + t by omega),
          Function.update_of_ne (show etBase + (sp - 1) ≠ etBase + 2 * n + t by omega),
          Function.update_of_ne (show etBase + (sp - 1) ≠ etBase + n + sp by omega),
          Function.update_of_ne (show etBase + (sp - 1) ≠ etBase + sp by omega),
          Function.update_of_ne (show etBase + (sp - 1) ≠ etBase + n + (sp - 1) by omega)]
        exact hmem_sn
      · rw [hmem', hidx1]
        simp only [
          Function.update_of_ne (show etBase + n + (sp - 1) ≠ etBase + 6 * n - 2 + c.val by omega),
          Function.update_of_ne (show etBase + n + (sp - 1) ≠ etBase + 4 * n - 1 + t by omega),
          Function.update_of_ne (show etBase + n + (sp - 1) ≠ etBase + 2 * n + t by omega),
          Function.update_of_ne (show etBase + n + (sp - 1) ≠ etBase + n + sp by omega),
          Function.update_of_ne (show etBase + n + (sp - 1) ≠ etBase + sp by omega),
          Function.update_self]
        omega
    · have hj_old : j + 1 < stk.length := by simp [stk'] at hj; simp [stk]; omega
      have hwf := hinv.hstk_wf (j + 1) hj_old
      have hidx_eq : sp + 1 - 1 - (j + 2) = sp - 1 - (j + 1) := by omega
      simp only [stk', List.getElem_cons_succ, hlen_stk', hidx_eq]
      simp only [stk, List.getElem_cons_succ] at hwf
      refine ⟨hwf.1, by omega, ?_, ?_⟩
      · rw [hmem']
        simp only [
          Function.update_of_ne (show etBase + (sp - 1 - (j + 1)) ≠ etBase + 6 * n - 2 + c.val by
            omega),
          Function.update_of_ne (show etBase + (sp - 1 - (j + 1)) ≠ etBase + 4 * n - 1 + t by
            omega),
          Function.update_of_ne (show etBase + (sp - 1 - (j + 1)) ≠ etBase + 2 * n + t by omega),
          Function.update_of_ne (show etBase + (sp - 1 - (j + 1)) ≠ etBase + n + sp by omega),
          Function.update_of_ne (show etBase + (sp - 1 - (j + 1)) ≠ etBase + sp by omega),
          Function.update_of_ne (show etBase + (sp - 1 - (j + 1)) ≠ etBase + n + (sp - 1) by
            omega)]
        exact hwf.2.2.1
      · rw [hmem']
        simp only [
          Function.update_of_ne (show etBase + n + (sp - 1 - (j + 1)) ≠
            etBase + 6 * n - 2 + c.val by omega),
          Function.update_of_ne (show etBase + n + (sp - 1 - (j + 1)) ≠
            etBase + 4 * n - 1 + t by omega),
          Function.update_of_ne (show etBase + n + (sp - 1 - (j + 1)) ≠
            etBase + 2 * n + t by omega),
          Function.update_of_ne (show etBase + n + (sp - 1 - (j + 1)) ≠ etBase + n + sp by omega),
          Function.update_of_ne (show etBase + n + (sp - 1 - (j + 1)) ≠ etBase + sp by omega),
          Function.update_of_ne (show etBase + n + (sp - 1 - (j + 1)) ≠
            etBase + n + (sp - 1) by omega)]
        exact hwf.2.2.2
  · -- hstk_link
    rcases j with _ | j
    · simp only [stk', List.getElem_cons_zero, List.getElem_cons_succ]
      refine ⟨?_, hc_par, hc_ne⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hidx_lt]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · have hj_old : j + 1 < stk.length := by simp [stk'] at hj; simp [stk]; omega
      have hl := hinv.hstk_link j hj_old
      cases j with
      | zero =>
        simp only [stk', List.getElem_cons_succ, List.getElem_cons_zero]
        simp only [stk, List.getElem_cons_zero, List.getElem_cons_succ] at hl
        exact hl
      | succ j =>
        simp only [stk', List.getElem_cons_succ]
        simp only [stk, List.getElem_cons_succ] at hl
        exact hl
  · -- htour_mem
    have hi' : i < t + 1 := by rw [hw1'] at hi; exact hi
    by_cases hit : i = t
    · subst hit
      constructor
      · rw [hmem']
        simp only [
          Function.update_of_ne (show etBase + 2 * n + t ≠ etBase + 6 * n - 2 + c.val by omega),
          Function.update_of_ne (show etBase + 2 * n + t ≠ etBase + 4 * n - 1 + t by omega),
          Function.update_self, htour_t]
      · rw [hmem']
        simp only [
          Function.update_of_ne (show etBase + 4 * n - 1 + t ≠ etBase + 6 * n - 2 + c.val by
            omega),
          Function.update_self]
        have hdt : T.eulerDepth t = sp := by
          unfold RootedTree.eulerDepth
          rw [List.getElem?_eq_getElem (by omega), htour_t]; dsimp only; omega
        omega
    · have hilt : i < t := by omega
      constructor
      · rw [hmem']
        simp only [
          Function.update_of_ne (show etBase + 2 * n + i ≠ etBase + 6 * n - 2 + c.val by omega),
          Function.update_of_ne (show etBase + 2 * n + i ≠ etBase + 4 * n - 1 + t by omega),
          Function.update_of_ne (show etBase + 2 * n + i ≠ etBase + 2 * n + t by omega),
          Function.update_of_ne (show etBase + 2 * n + i ≠ etBase + n + sp by omega),
          Function.update_of_ne (show etBase + 2 * n + i ≠ etBase + sp by omega),
          Function.update_of_ne (show etBase + 2 * n + i ≠ etBase + n + (sp - 1) by omega)]
        exact (hinv.htour_mem i hilt).1
      · rw [hmem']
        simp only [
          Function.update_of_ne (show etBase + 4 * n - 1 + i ≠ etBase + 6 * n - 2 + c.val by
            omega),
          Function.update_of_ne (show etBase + 4 * n - 1 + i ≠ etBase + 4 * n - 1 + t by omega),
          Function.update_of_ne (show etBase + 4 * n - 1 + i ≠ etBase + 2 * n + t by omega),
          Function.update_of_ne (show etBase + 4 * n - 1 + i ≠ etBase + n + sp by omega),
          Function.update_of_ne (show etBase + 4 * n - 1 + i ≠ etBase + sp by omega),
          Function.update_of_ne (show etBase + 4 * n - 1 + i ≠ etBase + n + (sp - 1) by omega)]
        exact (hinv.htour_mem i hilt).2
  · -- hfirst_mem
    have hv' : v ∈ T.eulerTour.take (t + 1) := by rw [hw1'] at hv; exact hv
    rw [htake_succ, List.mem_append, List.mem_singleton] at hv'
    rcases hv' with hv_old | rfl
    · have hne_vc : v ≠ c := fun he => by
        subst he
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hv_old
        rw [List.length_take] at hi
        have hilt : i < t := by omega
        have hget' : T.eulerTour[i]'(by omega) = c := by simpa [List.getElem_take] using hget
        exact hinv.hunvis 0 (by simp [stk]) c (by
          simp only [stk, List.getElem_cons_zero, hdrop_eq]; exact List.mem_cons_self ..)
          i hilt (hget' ▸ T.isAncestor_refl c)
      rw [hmem']
      rw [eulerDescend_mem_first_ne hsp_lt_n ht_lt (by omega)
        (fun he => hne_vc (Fin.ext (by omega)))]
      exact hinv.hfirst_mem v hv_old
    · rw [hmem', Function.update_self]; exact hfirst_c.symm
  · -- hunvis
    exact eulerDFS_hunvis_descend T hidx_lt ht_lt htour_t hinv.hstk_link hinv.hunvis j hj c' hc' i
      (by rw [hw1'] at hi; exact hi)

private theorem eulerTourAscendCode_spec {w n offBase childBase etBase : ℕ}
    (T : RootedTree n) (hn : 1 ≤ n)
    (hfit : Fits w (etBase + 7 * n)) {m0 : ℕ → ℕ}
    {u : Fin n} {idx : ℕ} {rest : List (Fin n × ℕ)} {z z1 : Data 28}
    (hinv : EulerDFSInv T offBase childBase etBase m0 ((u, idx) :: rest) z)
    (hidx_eq : idx = (T.children u).length)
    (hmem_eq : z1.mem = z.mem)
    (hregs_lt : ∀ r : Fin 28, r.val < 18 → z1.regs r = z.regs r)
    (hw1 : z1.regs w1 = z.regs w1)
    (hw2 : z1.regs w2 = ((u, idx) :: rest).length - 1)
    (hw3 : z1.regs w3 = ((u, idx) :: rest).length - 1) :
    ∃ z', ExecWithin w eulerTourAscendCode z1 z' 14 ∧
      EulerDFSInv T offBase childBase etBase m0 rest z' ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
      (2 * n - 1 - z'.regs w1) + (if z'.regs w0 = 0 then 0 else 1) <
        (2 * n - 1 - z.regs w1) + (if z.regs w0 = 0 then 0 else 1) := by
  set stk : List (Fin n × ℕ) := (u, idx) :: rest
  set sp := stk.length
  set t := z.regs w1
  have hsp_eq : z.regs w0 = sp := hinv.hsp
  have htop_wf := hinv.hstk_wf 0 (by simp [stk])
  simp only [stk, List.getElem_cons_zero, Nat.sub_zero] at htop_wf
  have hsp_le_n : sp ≤ n := by
    have := T.depth_lt u; have := htop_wf.2.1; simp [sp, stk] at this ⊢; omega
  have hrem_len : T.eulerTour.length = 2 * n - 1 := T.length_eulerTour
  have htake_len : (T.eulerTour.take t).length = t := by
    rw [List.length_take]; have := hinv.ht_le; omega
  have hdrop_nil : (T.children u).drop idx = [] := by rw [hidx_eq, List.drop_length]
  have hz1_0 : z1.regs zero = 0 := (hregs_lt zero (by decide)).trans hinv.h0
  have hz1_1 : z1.regs one = 1 := (hregs_lt one (by decide)).trans hinv.h1
  have hz1_2 : z1.regs two = 2 := (hregs_lt two (by decide)).trans hinv.h2
  have hz1_n : z1.regs nVerts = n := (hregs_lt nVerts (by decide)).trans hinv.hn
  have hz1_m : z1.regs mLen = 2 * n - 1 := (hregs_lt mLen (by decide)).trans hinv.hm
  have hz1_off : z1.regs padBase = offBase := (hregs_lt padBase (by decide)).trans hinv.hoff
  have hz1_ch : z1.regs logBase = childBase := (hregs_lt logBase (by decide)).trans hinv.hch
  have hz1_sn : z1.regs blkSize = etBase := (hregs_lt blkSize (by decide)).trans hinv.hsn
  have hz1_se : z1.regs blkSq = etBase + n := (hregs_lt blkSq (by decide)).trans hinv.hse
  have hz1_tb : z1.regs tourBase = etBase + 2 * n := (hregs_lt tourBase (by decide)).trans hinv.htb
  have hz1_db : z1.regs numBlk = etBase + 4 * n - 1 := (hregs_lt numBlk (by decide)).trans hinv.hdb
  have hz1_fb : z1.regs firstBase = etBase + 6 * n - 2 :=
    (hregs_lt firstBase (by decide)).trans hinv.hfb
  refine (fun h : WP w eulerTourAscendCode z1 fun z' T_s =>
      T_s ≤ 14 ∧ EulerDFSInv T offBase childBase etBase m0 rest z' ∧
        (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
        (2 * n - 1 - z'.regs w1) + (if z'.regs w0 = 0 then 0 else 1) <
          (2 * n - 1 - z.regs w1) + (if z.regs w0 = 0 then 0 else 1) =>
    let ⟨z', _, he, ht, hi, hfr, hd⟩ := h; ⟨z', he.mono ht, hi, hfr, hd⟩) ?_
  cases hrest : rest with
  | nil =>
    have hsp1 : sp = 1 := by simp [sp, stk, hrest]
    have hrem_nil : T.eulerRem (stk.map fun f => (f.1, (T.children f.1).drop f.2)) = [] := by
      simp only [stk, hrest, List.map_cons, List.map_nil, hdrop_nil]
      exact T.eulerRem_done u
    wram_exec [eulerTourAscendCode, hz1_0, hw2, hw3, hsp1]
    refine ⟨?_, fun r hr15 hr18 => by
        simp only [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w2.val))]
        exact hregs_lt r hr18,
      by wram_simp [hsp_eq, hsp1, hw1]; dsimp only [t]; omega⟩
    refine
      { h0 := by wram_simp [hz1_0]
        h1 := by wram_simp [hz1_1]
        h2 := by wram_simp [hz1_2]
        hn := by wram_simp [hz1_n]
        hm := by wram_simp [hz1_m]
        hoff := by wram_simp [hz1_off]
        hch := by wram_simp [hz1_ch]
        hsn := by wram_simp [hz1_sn]
        hse := by wram_simp [hz1_se]
        htb := by wram_simp [hz1_tb]
        hdb := by wram_simp [hz1_db]
        hfb := by wram_simp [hz1_fb]
        hsp := by wram_simp [hsp1]; rfl
        ht_pos := by wram_simp [hw1]; exact hinv.ht_pos
        ht_le := by wram_simp [hw1]; exact hinv.ht_le
        hcurD := fun hne => absurd rfl hne
        hstk_wf := fun _ hj => by simp at hj
        hstk_link := fun _ hj => by simp at hj
        htour_eq := by
          wram_simp [hw1]
          have := hinv.htour_eq; rw [hrem_nil, List.append_nil] at this
          simpa [RootedTree.eulerRem] using this
        htour_mem := by wram_simp [hw1, hmem_eq]; exact hinv.htour_mem
        hfirst_mem := by wram_simp [hw1, hmem_eq]; exact hinv.hfirst_mem
        hunvis := fun _ hj => by simp at hj
        hstk_seen := fun _ hf => by simp at hf
        hframe := by wram_simp [hmem_eq]; exact hinv.hframe }
  | cons pf rest' =>
    rcases pf with ⟨p, pidx⟩
    have hsp_ge2 : 2 ≤ sp := by simp [sp, stk, hrest]
    have hpar_wf := hinv.hstk_wf 1 (by simp [stk, hrest])
    simp only [stk, hrest, List.getElem_cons_succ, List.getElem_cons_zero] at hpar_wf
    have hdp : T.depth p = sp - 2 := by
      have := hpar_wf.2.1; simp [sp, stk, hrest] at this ⊢; omega
    have hmem_p : z1.mem (etBase + (sp - 1 - 1)) = p.val := by
      rw [hmem_eq]; have := hpar_wf.2.2.1
      simpa [sp, stk, hrest, show sp - 1 - 1 = sp - 2 by omega] using this
    have hrem_pop : T.eulerRem (stk.map fun f => (f.1, (T.children f.1).drop f.2)) =
        p :: T.eulerRem (((p, pidx) :: rest').map fun f => (f.1, (T.children f.1).drop f.2)) := by
      simp only [stk, hrest, List.map_cons, hdrop_nil]
      exact T.eulerRem_pop u p ((T.children p).drop pidx) _
    have ht_lt : t < 2 * n - 1 := by
      have hlen_eq := congrArg List.length hinv.htour_eq
      rw [List.length_append, htake_len, hrem_pop, List.length_cons, hrem_len] at hlen_eq
      omega
    have htour_t : T.eulerTour[t]'(by omega) = p := by
      have h1 := congrArg (fun l => l[t]?) hinv.htour_eq
      rw [List.getElem?_append_right (by rw [htake_len]), htake_len, Nat.sub_self, hrem_pop,
        List.getElem?_cons_zero, List.getElem?_eq_getElem (by omega)] at h1
      exact (Option.some.inj h1).symm
    have hp_seen : p ∈ T.eulerTour.take t :=
      hinv.hstk_seen (p, pidx) (by simp [stk, hrest])
    have hf_sp2 : Fits w (sp - 1 - 1) := hfit.of_le (by omega)
    have hf_snp : Fits w (etBase + (sp - 1 - 1)) := hfit.of_le (by omega)
    have hf_tb : Fits w (etBase + 2 * n + t) := hfit.of_le (by omega)
    have hf_db : Fits w (etBase + 4 * n - 1 + t) := hfit.of_le (by omega)
    have hf_t1 : Fits w (t + 1) := hfit.of_le (by omega)
    wram_exec [eulerTourAscendCode, hz1_0, hz1_1, hz1_sn, hz1_tb, hz1_db, hw1, hw2, hw3,
      show 0 < sp - 1 by omega, hmem_p, hf_sp2, hf_snp, hf_tb, hf_db, hf_t1]
    set stk' : List (Fin n × ℕ) := (p, pidx) :: rest'
    have hlen_stk' : stk'.length = sp - 1 := by simp [stk', sp, stk, hrest]
    have htake_succ : T.eulerTour.take (t + 1) = T.eulerTour.take t ++ [p] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), htour_t]; rfl
    refine ⟨?_, fun r hr15 hr18 => by
        simp only [Data.write_regs,
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w1.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w2.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w8.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w9.val))]
        exact hregs_lt r hr18,
      by
        have hsp_ne : sp ≠ 0 := by omega
        have hsp1_ne : sp - 1 ≠ 0 := by omega
        wram_simp [hsp_eq, hsp_ne, hsp1_ne]
        have ht_lt' : z.regs w1 < 2 * n - 1 := ht_lt
        dsimp only [t]; omega⟩
    refine
      { h0 := by wram_simp [hz1_0]
        h1 := by wram_simp [hz1_1]
        h2 := by wram_simp [hz1_2]
        hn := by wram_simp [hz1_n]
        hm := by wram_simp [hz1_m]
        hoff := by wram_simp [hz1_off]
        hch := by wram_simp [hz1_ch]
        hsn := by wram_simp [hz1_sn]
        hse := by wram_simp [hz1_se]
        htb := by wram_simp [hz1_tb]
        hdb := by wram_simp [hz1_db]
        hfb := by wram_simp [hz1_fb]
        hsp := by wram_simp [hlen_stk']
        ht_pos := by wram_simp
        ht_le := by wram_simp; omega
        hcurD := fun _ => ⟨by wram_simp [stk', List.head_cons]; omega,
          by wram_simp [hlen_stk']⟩
        hstk_wf := fun j hj => ?_
        hstk_link := fun j hj => ?_
        htour_eq := by
          wram_simp
          rw [htake_succ, List.append_assoc, List.singleton_append, ← hrem_pop]
          exact hinv.htour_eq
        htour_mem := fun i hi => ?_
        hfirst_mem := fun v hv => ?_
        hunvis := fun j hj c' hc' i hi => ?_
        hstk_seen := fun f hf => by
          wram_simp
          rw [htake_succ, List.mem_append]
          exact Or.inl (hinv.hstk_seen f (by
            dsimp only [stk]; rw [hrest]; exact List.mem_cons_of_mem (u, idx) hf))
        hframe := fun a ha => by
          wram_simp [show a ≠ etBase + 4 * n - 1 + t by omega,
            show a ≠ etBase + 2 * n + t by omega, hmem_eq]
          exact hinv.hframe a ha }
    · -- hstk_wf
      have hj_old : j + 1 < stk.length := by
        simp only [stk', stk, hrest, List.length_cons] at hj ⊢; omega
      have hwf := hinv.hstk_wf (j + 1) hj_old
      have hidx_eq : sp - 1 - 1 - j = sp - 1 - (j + 1) := by omega
      simp only [stk', hlen_stk', hidx_eq]
      simp only [stk, hrest, List.getElem_cons_succ] at hwf
      refine ⟨hwf.1, by have := hwf.2.1; simp [sp, stk, hrest] at this ⊢; omega, ?_, ?_⟩
      · wram_simp [show etBase + (sp - 1 - (j + 1)) ≠ etBase + 4 * n - 1 + t by omega,
          show etBase + (sp - 1 - (j + 1)) ≠ etBase + 2 * n + t by omega, hmem_eq]
        simpa [sp, stk, hrest] using hwf.2.2.1
      · wram_simp [show etBase + n + (sp - 1 - (j + 1)) ≠ etBase + 4 * n - 1 + t by omega,
          show etBase + n + (sp - 1 - (j + 1)) ≠ etBase + 2 * n + t by omega, hmem_eq]
        simpa [sp, stk, hrest] using hwf.2.2.2
    · -- hstk_link
      have hj_old : j + 1 + 1 < stk.length := by
        simp only [stk', stk, hrest, List.length_cons] at hj ⊢; omega
      have hl := hinv.hstk_link (j + 1) hj_old
      simpa [stk', stk, hrest] using hl
    · -- htour_mem
      have hi' : i < t + 1 := by wram_simp at hi; exact hi
      by_cases hit : i = t
      · subst hit
        constructor
        · wram_simp [show etBase + 2 * n + t ≠ etBase + 4 * n - 1 + t by omega, htour_t]
        · wram_simp
          have hdt : T.eulerDepth t = sp - 2 := by
            unfold RootedTree.eulerDepth
            rw [List.getElem?_eq_getElem (by omega), htour_t]; exact hdp
          omega
      · have hilt : i < t := by omega
        constructor
        · wram_simp [show etBase + 2 * n + i ≠ etBase + 4 * n - 1 + t by omega,
            show etBase + 2 * n + i ≠ etBase + 2 * n + t by omega, hmem_eq]
          exact (hinv.htour_mem i hilt).1
        · wram_simp [show etBase + 4 * n - 1 + i ≠ etBase + 4 * n - 1 + t by omega,
            show etBase + 4 * n - 1 + i ≠ etBase + 2 * n + t by omega, hmem_eq]
          exact (hinv.htour_mem i hilt).2
    · -- hfirst_mem
      have hv' : v ∈ T.eulerTour.take (t + 1) := by wram_simp at hv; exact hv
      rw [htake_succ, List.mem_append, List.mem_singleton] at hv'
      have hv_old : v ∈ T.eulerTour.take t := hv'.elim id (fun he => he ▸ hp_seen)
      wram_simp [show etBase + 6 * n - 2 + v.val ≠ etBase + 4 * n - 1 + t by omega,
        show etBase + 6 * n - 2 + v.val ≠ etBase + 2 * n + t by omega, hmem_eq]
      exact hinv.hfirst_mem v hv_old
    · -- hunvis
      have hi' : i < t + 1 := by wram_simp at hi; exact hi
      by_cases hit : i = t
      · subst hit
        rw [htour_t]
        have hj_old : j + 1 < stk.length := by
          simp only [stk', stk, hrest, List.length_cons] at hj ⊢; omega
        have hwf := hinv.hstk_wf (j + 1) hj_old
        have hc_ch : c' ∈ T.children (stk'[j]'hj).1 := List.mem_of_mem_drop hc'
        have h := (T.mem_children_iff _ c').mp hc_ch
        have hdc' : T.depth c' = T.depth (stk'[j]'hj).1 + 1 := by
          rw [T.depth_of_ne_root c' h.1, h.2]
        have hd_j : T.depth (stk'[j]'hj).1 = sp - 2 - j := by
          have := hwf.2.1; simp [stk', sp, stk, hrest] at this ⊢; omega
        intro hanc
        cases j with
        | zero => have := hanc.1; omega
        | succ j =>
          have hlink := hinv.hstk_link (j + 1) hj_old
          have hmem_vis : (stk[j + 1]'(by omega)).1 ∈
              (T.children (stk[j + 2]'hj_old).1).take (stk[j + 2]'hj_old).2 := hlink.1
          have hmem_c' : c' ∈
              (T.children (stk[j + 2]'hj_old).1).drop (stk[j + 2]'hj_old).2 := by
            simpa [stk', stk, hrest] using hc'
          have hnod := T.children_nodup (stk[j + 2]'hj_old).1
          rw [← List.take_append_drop (stk[j + 2]'hj_old).2 (T.children _),
            List.nodup_append] at hnod
          have hne_ch : c' ≠ (stk[j + 1]'(by omega)).1 := fun he =>
            hnod.2.2 _ hmem_vis _ (he ▸ hmem_c') rfl
          have hanc_p : T.IsAncestor (stk[j + 1]'(by omega)).1 p := by
            suffices ∀ d m (hm : m + 1 < stk.length), m ≤ d →
                T.IsAncestor (stk[m + 1]'hm).1 p from this j j (by omega) le_rfl
            intro d
            induction d with
            | zero =>
              intro m hm h0
              have hm0 : m = 0 := by omega
              subst hm0
              simp only [stk, hrest, List.getElem_cons_succ]
              exact T.isAncestor_refl p
            | succ d ih =>
              intro m hm hle
              rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
              · simp only [stk, hrest, List.getElem_cons_succ]
                exact T.isAncestor_refl p
              · have hprev := ih (m - 1) (by omega) (by omega)
                have hl := hinv.hstk_link m (by omega)
                have hstep : T.IsAncestor (stk[m + 1]'hm).1 (stk[m]'(by omega)).1 :=
                  (T.isAncestor_iff_eq_or_parent _ _).mpr
                    (Or.inr ⟨hl.2.2, hl.2.1 ▸ T.isAncestor_refl _⟩)
                have hm_eq : m - 1 + 1 = m := by omega
                simp only [hm_eq] at hprev
                exact T.isAncestor_trans hstep hprev
          exact T.disjoint_descendants_of_ne_children (List.mem_of_mem_drop hmem_c')
            (List.mem_of_mem_take hmem_vis) hne_ch hanc hanc_p
      · have hj_old : j + 1 < stk.length := by simp [stk'] at hj; simp [stk, hrest]; omega
        exact hinv.hunvis (j + 1) hj_old c' (by simpa [stk', stk, hrest] using hc') i (by omega)

private theorem eulerTourStepCode_spec {w n offBase childBase etBase : ℕ}
    (T : RootedTree n) (hn : 1 ≤ n)
    (hoff_disj : offBase + (n + 1) ≤ etBase) (hch_disj : childBase + (n - 1) ≤ etBase)
    (hfit : Fits w (etBase + 7 * n))
    {m0 : ℕ → ℕ}
    (hoff_mem : ∀ u ≤ n, m0 (offBase + u) = T.childOffset u)
    (hch_mem : ∀ e (he : e < n - 1),
      m0 (childBase + e) = (T.flatChildren[e]'(by rw [T.length_flatChildren]; exact he)).val)
    {stk : List (Fin n × ℕ)} {z : Data 28}
    (hinv : EulerDFSInv T offBase childBase etBase m0 stk z) (hpos : 0 < z.regs w0) :
    ∃ z' stk', ExecWithin w eulerTourStepCode z z' 30 ∧
      EulerDFSInv T offBase childBase etBase m0 stk' z' ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
      (2 * n - 1 - z'.regs w1) + (if z'.regs w0 = 0 then 0 else 1) <
        (2 * n - 1 - z.regs w1) + (if z.regs w0 = 0 then 0 else 1) := by
  rcases hstk : stk with _ | ⟨⟨u, idx⟩, rest⟩
  · have := hinv.hsp; rw [hstk] at this; simp at this; omega
  subst hstk
  set sp := ((u, idx) :: rest).length
  have hsp_eq : z.regs w0 = sp := hinv.hsp
  have hsp_pos : 1 ≤ sp := by simp [sp]
  have hne_stk : ((u, idx) :: rest) ≠ [] := List.cons_ne_nil _ _
  have htop_wf := hinv.hstk_wf 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.sub_zero] at htop_wf
  obtain ⟨hidx_le, hdu_eq, hmem_sn, hmem_se⟩ := htop_wf
  have hmem_sn' : z.mem (etBase + (sp - 1)) = u.val := hmem_sn
  have hmem_se' : z.mem (etBase + n + (sp - 1)) = T.childOffset u.val + idx := hmem_se
  have hsp_le_n : sp ≤ n := by have := T.depth_lt u; omega
  have hcurD_sp : z.regs w2 = sp - 1 := (hinv.hcurD hne_stk).2
  have hoff_u1 : z.mem (offBase + u.val + 1) = T.childOffset u.val + (T.children u).length := by
    rw [show offBase + u.val + 1 = offBase + (u.val + 1) by omega,
      hinv.hframe _ (by omega), hoff_mem (u.val + 1) (by omega), T.childOffset_succ u.isLt]
  have hf_sp1 : Fits w (sp - 1) := hfit.of_le (by omega)
  have hf_sn : Fits w (etBase + (sp - 1)) := hfit.of_le (by omega)
  have hf_se : Fits w (etBase + n + (sp - 1)) := hfit.of_le (by omega)
  have hf_ou : Fits w (offBase + u.val) := hfit.of_le (by omega)
  have hf_ou1 : Fits w (offBase + u.val + 1) := hfit.of_le (by omega)
  refine (fun h : WP w eulerTourStepCode z fun z' T_s =>
      T_s ≤ 30 ∧ ∃ stk', EulerDFSInv T offBase childBase etBase m0 stk' z' ∧
        (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
        (2 * n - 1 - z'.regs w1) + (if z'.regs w0 = 0 then 0 else 1) <
          (2 * n - 1 - z.regs w1) + (if z.regs w0 = 0 then 0 else 1) =>
    let ⟨z', _, he, ht, stk', hi, hfr, hd⟩ := h; ⟨z', stk', he.mono ht, hi, hfr, hd⟩) ?_
  wram_exec [eulerTourStepCode, hinv.h1, hinv.hoff, hinv.hsn, hinv.hse, hsp_eq, hmem_sn', hmem_se',
    hoff_u1, hf_sp1, hf_sn, hf_se, hf_ou, hf_ou1]
  · -- Branch 1: descend
    have hidx_lt : idx < (T.children u).length := by omega
    refine WP.of_spec (eulerTourDescendCode_spec T hn hoff_disj hch_disj hfit hoff_mem hch_mem
      hinv hidx_lt rfl
      (fun r hr18 => by
        simp only [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w7.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w6.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w5.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w4.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w3.val))])
      (by wram_simp [hsp_eq]; rfl) (by wram_simp) (by wram_simp [hcurD_sp]; rfl)
      (by wram_simp; rfl) (by wram_simp)) ?_
    rintro z' ⟨hi, hfr, hd⟩
    exact ⟨by omega, _, hi, hfr, hd⟩
  · -- Branch 2: ascend
    have hidx_eq : idx = (T.children u).length := by omega
    refine WP.of_spec (eulerTourAscendCode_spec T hn hfit hinv hidx_eq rfl
      (fun r hr18 => by
        simp only [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w7.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w6.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w5.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w4.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w3.val))])
      (by wram_simp) (by wram_simp [hcurD_sp]; rfl) (by wram_simp; rfl)) ?_
    rintro z' ⟨hi, hfr, hd⟩
    exact ⟨by omega, _, hi, hfr, hd⟩

/-- **Linear-time Word-RAM Euler tour theorem:** on any CSR-encoded rooted tree `T : RootedTree n`
(`n ≥ 1`), `eulerTourCode` executes in `64 * n + 24` instructions, writing `T.eulerTour`,
`T.eulerDepth`, and `T.firstOcc` into `[etBase, etBase + 7 * n - 2)` while leaving `mLen = 2n - 1`,
`tourBase = etBase + 2n`, `firstBase = etBase + 6n - 2`, and preserving `0..2`, `12`, `15..17` and
memory outside `[etBase, etBase + 7 * n - 2)`. -/
theorem eulerTourCode_spec {w n offBase childBase etBase : ℕ}
    (T : RootedTree n) (hn : 1 ≤ n)
    (hoff_disj : offBase + (n + 1) ≤ etBase) (hch_disj : childBase + (n - 1) ≤ etBase)
    (hfit : Fits w (etBase + 7 * n))
    {x : Data 28}
    (hoff_mem : ∀ u ≤ n, x.mem (offBase + u) = T.childOffset u)
    (hch_mem : ∀ e (he : e < n - 1),
      x.mem (childBase + e) = (T.flatChildren[e]'(by rw [T.length_flatChildren]; exact he)).val)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hn_reg : x.regs nVerts = n) (hw0 : x.regs w0 = T.root.val)
    (hw1 : x.regs w1 = offBase) (hw2 : x.regs w2 = childBase) (hw3 : x.regs w3 = etBase) :
    ∃ y, ExecWithin w eulerTourCode x y (64 * n + 24) ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
      y.regs nVerts = n ∧ y.regs mLen = 2 * n - 1 ∧
      y.regs tourBase = etBase + 2 * n ∧ y.regs firstBase = etBase + 6 * n - 2 ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → y.regs r = x.regs r) ∧
      (∀ i (hi : i < 2 * n - 1),
        y.mem (etBase + 2 * n + i) = (T.eulerTour[i]'(by rw [T.length_eulerTour]; exact hi)).val ∧
        y.mem (etBase + 4 * n - 1 + i) = T.eulerDepth i) ∧
      (∀ v : Fin n, y.mem (etBase + 6 * n - 2 + v.val) = T.firstOcc v) ∧
      (∀ a, ¬(etBase ≤ a ∧ a < etBase + 7 * n - 2) → y.mem a = x.mem a) := by
  have hmem_offr : x.mem (offBase + T.root.val) = T.childOffset T.root.val :=
    hoff_mem T.root.val (le_of_lt T.root.isLt)
  have hf_2n : Fits w (2 * n) := hfit.of_le (by omega)
  have hf_2n1 : Fits w (2 * n - 1) := hfit.of_le (by omega)
  have hf_se : Fits w (etBase + n) := hfit.of_le (by omega)
  have hf_tb : Fits w (etBase + n + n) := hfit.of_le (by omega)
  have hf_db : Fits w (etBase + n + n + (2 * n - 1)) := hfit.of_le (by omega)
  have hf_fb : Fits w (etBase + n + n + (2 * n - 1) + (2 * n - 1)) := hfit.of_le (by omega)
  have hf_or : Fits w (offBase + T.root.val) := hfit.of_le (by omega)
  have hf_fr : Fits w (etBase + n + n + (2 * n - 1) + (2 * n - 1) + T.root.val) :=
    hfit.of_le (by omega)
  have hrt_0 : T.eulerTour[0]'(by rw [T.length_eulerTour]; omega) = T.root := by
    have h1 := congrArg (fun l => l[0]?) T.eulerRem_init
    rw [List.getElem?_cons_zero, List.getElem?_eq_getElem (by rw [T.length_eulerTour]; omega)] at h1
    exact (Option.some.inj h1).symm
  have hfirst_rt : T.firstOcc T.root = 0 :=
    idxOf_eq_of_first (by rw [T.length_eulerTour]; omega) hrt_0 (fun _ hi => by omega)
  wram_exec [eulerTourCode, h0, h1, h2, hn_reg, hw0, hw1, hw2, hw3, hmem_offr,
    hf_2n, hf_2n1, hf_se, hf_tb, hf_db, hf_fb, hf_or, hf_fr]
  let I (z : Data 28) : Prop :=
    (∃ stk, EulerDFSInv T offBase childBase etBase x.mem stk z) ∧
    ∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z.regs r = x.regs r
  let meas (z : Data 28) : ℕ :=
    (2 * n - 1 - z.regs w1) + (if z.regs w0 = 0 then 0 else 1)
  let z0 : Data 28 :=
    ((((((((((((((((((((x.set mLen (2 * n)).set mLen (2 * n - 1)).set padBase offBase).set
      logBase childBase).set blkSize etBase).set blkSq (etBase + n)).set
      tourBase (etBase + n + n)).set numBlk (etBase + n + n + (2 * n - 1))).set
      firstBase (etBase + n + n + (2 * n - 1) + (2 * n - 1))).write etBase T.root.val).set
      w4 (offBase + T.root.val)).set w4 (T.childOffset T.root.val)).write
      (etBase + n) (T.childOffset T.root.val)).write (etBase + n + n) T.root.val).write
      (etBase + n + n + (2 * n - 1)) 0).set
      w4 (etBase + n + n + (2 * n - 1) + (2 * n - 1) + T.root.val)).write
      (etBase + n + n + (2 * n - 1) + (2 * n - 1) + T.root.val) 0).set w0 1).set w1 1).set w2 0)
  have hinit : I z0 := by
    refine ⟨⟨[(T.root, 0)], ?_⟩, fun r hr15 hr18 => by
      dsimp only [z0]
      simp only [Data.write_regs,
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w2.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w1.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w4.val)),
        Data.set_regs_of_ne (reg_ne_of_ge hr15 (by decide : firstBase.val < 15)),
        Data.set_regs_of_ne (reg_ne_of_ge hr15 (by decide : numBlk.val < 15)),
        Data.set_regs_of_ne (reg_ne_of_ge hr15 (by decide : tourBase.val < 15)),
        Data.set_regs_of_ne (reg_ne_of_ge hr15 (by decide : blkSq.val < 15)),
        Data.set_regs_of_ne (reg_ne_of_ge hr15 (by decide : blkSize.val < 15)),
        Data.set_regs_of_ne (reg_ne_of_ge hr15 (by decide : logBase.val < 15)),
        Data.set_regs_of_ne (reg_ne_of_ge hr15 (by decide : padBase.val < 15)),
        Data.set_regs_of_ne (reg_ne_of_ge hr15 (by decide : mLen.val < 15))]⟩
    dsimp only [z0]
    refine
      { h0 := by wram_simp [h0]
        h1 := by wram_simp [h1]
        h2 := by wram_simp [h2]
        hn := by wram_simp [hn_reg]
        hm := by wram_simp
        hoff := by wram_simp
        hch := by wram_simp
        hsn := by wram_simp
        hse := by wram_simp
        htb := by wram_simp; omega
        hdb := by wram_simp; omega
        hfb := by wram_simp; omega
        hsp := by wram_simp; rfl
        ht_pos := by wram_simp
        ht_le := by wram_simp; omega
        hcurD := fun _ => ⟨by wram_simp [List.head_cons, T.depth_root], by wram_simp; rfl⟩
        hstk_wf := fun j hj => by
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0
          simp only [List.length_singleton, List.getElem_cons_zero, Nat.sub_self, Nat.add_zero]
          refine ⟨Nat.zero_le _, T.depth_root, ?_, ?_⟩
          · wram_simp [show etBase ≠ etBase + n + n + (2 * n - 1) + (2 * n - 1) + T.root.val by
                omega,
              show etBase ≠ etBase + n + n + (2 * n - 1) by omega,
              show etBase ≠ etBase + n + n by omega,
              show etBase ≠ etBase + n by omega]
          · wram_simp [show etBase + n ≠ etBase + n + n + (2 * n - 1) + (2 * n - 1) + T.root.val by
                omega,
              show etBase + n ≠ etBase + n + n + (2 * n - 1) by omega,
              show etBase + n ≠ etBase + n + n by omega]
        hstk_link := fun _ hj => by simp at hj
        htour_eq := by
          wram_simp
          have htk1 : T.eulerTour.take 1 = [T.root] := by
            rw [show (1 : ℕ) = 0 + 1 from rfl, List.take_add_one, List.take_zero, List.nil_append,
              List.getElem?_eq_getElem (by rw [T.length_eulerTour]; omega), hrt_0]; rfl
          rw [htk1]; simpa [List.drop_zero] using T.eulerRem_init
        htour_mem := fun i hi => by
          have hi0 : i = 0 := by wram_simp at hi; omega
          subst hi0
          constructor
          · wram_simp [show etBase + 2 * n ≠ etBase + n + n + (2 * n - 1) + (2 * n - 1) +
                T.root.val by omega,
              show etBase + 2 * n ≠ etBase + n + n + (2 * n - 1) by omega,
              show etBase + 2 * n = etBase + n + n by omega, hrt_0]
          · wram_simp [show etBase + 4 * n - 1 ≠ etBase + n + n + (2 * n - 1) + (2 * n - 1) +
                T.root.val by omega,
              show etBase + 4 * n - 1 = etBase + n + n + (2 * n - 1) by omega]
            have hd0 : T.eulerDepth 0 = 0 := by
              unfold RootedTree.eulerDepth
              rw [List.getElem?_eq_getElem (by rw [T.length_eulerTour]; omega), hrt_0]
              exact T.depth_root
            exact hd0.symm
        hfirst_mem := fun v hv => by
          have htk1 : T.eulerTour.take 1 = [T.root] := by
            rw [show (1 : ℕ) = 0 + 1 from rfl, List.take_add_one, List.take_zero, List.nil_append,
              List.getElem?_eq_getElem (by rw [T.length_eulerTour]; omega), hrt_0]; rfl
          have hv1 : v = T.root := by wram_simp at hv; rw [htk1, List.mem_singleton] at hv; exact hv
          subst hv1
          wram_simp [show etBase + 6 * n - 2 + T.root.val =
              etBase + n + n + (2 * n - 1) + (2 * n - 1) + T.root.val by omega, hfirst_rt]
        hunvis := fun j hj c hc i hi => by
          have hj0 : j = 0 := by simp at hj; omega
          have hi0 : i = 0 := by wram_simp at hi; omega
          subst hj0; subst hi0
          simp only [List.getElem_cons_zero, List.drop_zero] at hc
          have h := (T.mem_children_iff T.root c).mp hc
          have hdc : T.depth c = 1 := by rw [T.depth_of_ne_root c h.1, h.2, T.depth_root]
          rw [hrt_0]; intro hanc; have := hanc.1; rw [T.depth_root] at this; omega
        hstk_seen := fun f hf => by
          have hfeq : f = (T.root, 0) := List.mem_singleton.mp hf
          subst hfeq
          wram_simp
          have htk1 : T.eulerTour.take 1 = [T.root] := by
            rw [show (1 : ℕ) = 0 + 1 from rfl, List.take_add_one, List.take_zero, List.nil_append,
              List.getElem?_eq_getElem (by rw [T.length_eulerTour]; omega), hrt_0]; rfl
          rw [htk1]; exact List.mem_singleton_self _
        hframe := fun a ha => by
          wram_simp [show a ≠ etBase + n + n + (2 * n - 1) + (2 * n - 1) + T.root.val by omega,
            show a ≠ etBase + n + n + (2 * n - 1) by omega,
            show a ≠ etBase + n + n by omega,
            show a ≠ etBase + n by omega,
            show a ≠ etBase by omega] }
  refine WP.of_spec (ExecWithin.loop_invariant (T := 30) I meas
    (fun s ⟨⟨stk, hinv⟩, hfr⟩ hc => by
      have hpos : 0 < s.regs w0 := by simpa only [Cond.holds_lt, hinv.h0] using hc
      obtain ⟨s', stk', he, hinv', hfr', hdec⟩ :=
        eulerTourStepCode_spec T hn hoff_disj hch_disj hfit hoff_mem hch_mem hinv hpos
      exact ⟨s', he, ⟨⟨stk', hinv'⟩, fun r hr15 hr18 => (hfr' r hr15 hr18).trans (hfr r hr15 hr18)⟩,
        hdec⟩)
    hinit) ?_
  rintro y ⟨⟨⟨stk, hinv⟩, hfr⟩, hstop⟩
  have hw0_zero : y.regs w0 = 0 := by
    simp only [Cond.holds_lt, hinv.h0, not_lt] at hstop; omega
  have hstk_nil : stk = [] := List.eq_nil_of_length_eq_zero (by rw [← hinv.hsp, hw0_zero])
  have hrem_nil : T.eulerRem (stk.map fun f => (f.1, (T.children f.1).drop f.2)) = [] := by
    rw [hstk_nil]; rfl
  have htake_full : T.eulerTour.take (y.regs w1) = T.eulerTour := by
    have := hinv.htour_eq; rwa [hrem_nil, List.append_nil] at this
  have hw1_full : y.regs w1 = 2 * n - 1 := by
    have hlen := congrArg List.length htake_full
    rw [List.length_take, T.length_eulerTour] at hlen
    have := hinv.ht_le; omega
  have hmeas_init : meas z0 = 2 * n - 1 := by
    dsimp only [meas, z0]; wram_simp; omega
  refine ⟨by change meas z0 * (30 + 2) + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
      1 + 1 + 1 + 1 + 1 + 1 + 1 ≤ 64 * n + 24; rw [hmeas_init]; omega,
    hinv.h0, hinv.h1, hinv.h2, hinv.hn, hinv.hm, hinv.htb,
    hinv.hfb, hfr, fun i hi => hinv.htour_mem i (by omega),
    fun v => hinv.hfirst_mem v (by rw [htake_full]; exact T.mem_eulerTour v), hinv.hframe⟩

/-! ### 6.2 `O(1)` Word-RAM LCA Query and `O(n + q)` Batch LCA Program -/

/-- Batch LCA input instance: a rooted tree `T : RootedTree n` (`n ≥ 1`) and a list of vertex-pair
queries `(u, v) : Fin n × Fin n`. -/
structure LCAInput where
  /-- Number of vertices (`n ≥ 1`). -/
  n : ℕ
  /-- Rooted ordered tree on `Fin n`. -/
  tree : RootedTree n
  /-- Batch of LCA queries `(u, v)`. -/
  queries : List (Fin n × Fin n)

/-- Canonical CSR + query word-list encoding of an `LCAInput`:
`[n, root, q, offset[0..n], flatChildren[0..n-2], queries...]`. -/
@[expose] def encodeLCAInput (inp : LCAInput) : List ℕ :=
  inp.n :: inp.tree.root.val :: inp.queries.length ::
    ((List.range (inp.n + 1)).map inp.tree.childOffset ++
      inp.tree.flatChildren.map Fin.val ++
      inp.queries.flatMap fun p => [p.1.val, p.2.val])

/-- Ground-truth batch LCA answers for `inp`. -/
@[expose] def lcaBatchAnswers (inp : LCAInput) : List ℕ :=
  inp.queries.map fun p => (inp.tree.lca p.1 p.2).val

/-- Length of `encodeLCAInput inp` equals `3 + 2 * inp.n + 2 * inp.queries.length`. -/
theorem length_encodeLCAInput (inp : LCAInput) :
    (encodeLCAInput inp).length = 3 + 2 * inp.n + 2 * inp.queries.length := by
  have hn : 1 ≤ inp.n := Nat.lt_of_le_of_lt (Nat.zero_le _) inp.tree.root.isLt
  have hflat : (inp.queries.flatMap fun p : Fin inp.n × Fin inp.n => [p.1.val, p.2.val]).length =
      2 * inp.queries.length := by
    induction inp.queries with
    | nil => simp
    | cons _ qs ih => simp [ih]; omega
  simp only [encodeLCAInput, List.length_cons, List.length_append, List.length_map,
    List.length_range, inp.tree.length_flatChildren, hflat]
  omega

/-- Length of `lcaBatchAnswers inp` equals `inp.queries.length`. -/
theorem length_lcaBatchAnswers (inp : LCAInput) :
    (lcaBatchAnswers inp).length = inp.queries.length := by
  simp [lcaBatchAnswers]

/-- Every decoded answer in `lcaBatchAnswers inp` equals `(inp.tree.lca u v).val`. -/
theorem decodeAnswer_lcaBatch (inp : LCAInput) {j : ℕ} (hj : j < inp.queries.length) :
    decodeAnswer (lcaBatchAnswers inp) j =
      some (inp.tree.lca inp.queries[j].1 inp.queries[j].2).val := by
  simp [decodeAnswer, lcaBatchAnswers, hj]

/-- Loop-free `O(1)` worst-case Word-RAM LCA query routine: given vertices `(u, v)` in `(w0, w1)`,
looks up `firstOcc[u]` and `firstOcc[v]`, orders them into `[l, r]`, calls `pm1QueryCode`, and
reads `tour[k]` into `w2`. Memory and registers `0..17` are completely untouched. -/
def lcaQueryCode : Code .standard 28 := ram[
  w3 ← firstBase + w0;
  w0 ← *w3;
  w3 ← firstBase + w1;
  w1 ← *w3;
  if w1 < w0 then [
    w3 ← w0;
    w0 ← w1;
    w1 ← w3
  ] else [
    w3 ← w0
  ];
  ⟪pm1QueryCode⟫;
  w3 ← tourBase + w2;
  w2 ← *w3 ]

/-- `lcaQueryCode` never reads physical word width. -/
theorem lcaQueryCode_not_readsWidth : ¬lcaQueryCode.ReadsWidth := by decide

/-- `lcaQueryCode` is deterministic (`rand`-free). -/
theorem lcaQueryCode_isRandFree : lcaQueryCode.IsRandFree := by decide

/-- **`O(1)` worst-case Word-RAM LCA query theorem:** given a preprocessed Euler tour and `±1` RMQ
index for `T : RootedTree n`, `lcaQueryCode` answers any query `(u, v)` in at most **76
instructions** (independent of `n`!), leaving `(T.lca u v).val` in `w2`, memory untouched, and
registers `0..17` untouched. -/
theorem lcaQueryCode_spec {w n etBase pm1Base : ℕ} (T : RootedTree n) (u v : Fin n)
    (hfit_et : Fits w (etBase + 7 * n))
    (hfit_pm1 : Fits w (pm1Base + 10 * (2 * n - 1) + 2))
    {x : Data 28}
    (hpm1_mem : PM1IndexMem T.eulerDepth (2 * n - 1) pm1Base x.mem)
    (hpm1_reg : PM1Regs (2 * n - 1) pm1Base x.regs)
    (htb : x.regs tourBase = etBase + 2 * n)
    (hfb : x.regs firstBase = etBase + 6 * n - 2)
    (htour : ∀ i (hi : i < 2 * n - 1),
      x.mem (etBase + 2 * n + i) = (T.eulerTour[i]'(by rw [T.length_eulerTour]; exact hi)).val)
    (hfirst : ∀ z : Fin n, x.mem (etBase + 6 * n - 2 + z.val) = T.firstOcc z)
    (hw0 : x.regs w0 = u.val) (hw1 : x.regs w1 = v.val) :
    ∃ y, ExecWithin w lcaQueryCode x y 76 ∧
      y.mem = x.mem ∧
      y.regs w2 = (T.lca u v).val ∧
      (∀ reg : Fin 28, reg.val < 18 → y.regs reg = x.regs reg) := by
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hm : 1 ≤ 2 * n - 1 := by omega
  have hfu_lt : T.firstOcc u < 2 * n - 1 := by
    rw [← T.length_eulerTour]; exact List.idxOf_lt_length_of_mem (T.mem_eulerTour u)
  have hfv_lt : T.firstOcc v < 2 * n - 1 := by
    rw [← T.length_eulerTour]; exact List.idxOf_lt_length_of_mem (T.mem_eulerTour v)
  have hmem_fu : x.mem (etBase + 6 * n - 2 + u.val) = T.firstOcc u := hfirst u
  have hmem_fv : x.mem (etBase + 6 * n - 2 + v.val) = T.firstOcc v := hfirst v
  have hf_fu : Fits w (etBase + 6 * n - 2 + u.val) := hfit_et.of_le (by omega)
  have hf_fv : Fits w (etBase + 6 * n - 2 + v.val) := hfit_et.of_le (by omega)
  wram_exec [lcaQueryCode, htb, hfb, hw0, hw1, hmem_fu, hmem_fv, hf_fu, hf_fv]
  · -- `firstOcc v < firstOcc u`
    have hmin_eq : min (T.firstOcc u) (T.firstOcc v) = T.firstOcc v := min_eq_right (le_of_lt hc)
    have hmax_eq : max (T.firstOcc u) (T.firstOcc v) = T.firstOcc u := max_eq_left (le_of_lt hc)
    have hreg' : PM1Regs (2 * n - 1) pm1Base
        ((((((((x.set w3 (etBase + 6 * n - 2 + u.val)).set w0 (T.firstOcc u)).set
          w3 (etBase + 6 * n - 2 + v.val)).set w1 (T.firstOcc v)).set w3 (T.firstOcc u)).set
          w0 (T.firstOcc v)).set w1 (T.firstOcc u))).regs :=
      ⟨by wram_simp [hpm1_reg.h0], by wram_simp [hpm1_reg.h1], by wram_simp [hpm1_reg.h2],
       by wram_simp [hpm1_reg.hm], by wram_simp [hpm1_reg.hb], by wram_simp [hpm1_reg.hbSq],
       by wram_simp [hpm1_reg.hnb], by wram_simp [hpm1_reg.hpad], by wram_simp [hpm1_reg.hlog],
       by wram_simp [hpm1_reg.hmicro], by wram_simp [hpm1_reg.htype], by wram_simp [hpm1_reg.hst]⟩
    refine WP.of_spec (pm1QueryCode_spec hm T.eulerDepth_pm1 (le_of_lt hc) hfu_lt hfit_pm1
      hpm1_mem hreg' (by wram_simp) (by wram_simp)) ?_
    rintro z ⟨hzm, hzw2, hzf⟩
    set k := pm1Query T.eulerDepth (2 * n - 1) (T.firstOcc v) (T.firstOcc u)
    have hrmq : IsRMQ T.eulerDepth (min (T.firstOcc u) (T.firstOcc v))
        (max (T.firstOcc u) (T.firstOcc v)) k := by
      rw [hmin_eq, hmax_eq]; exact isRMQ_pm1Query hm T.eulerDepth_pm1 (le_of_lt hc) hfu_lt
    obtain ⟨hkl, hlca_eq⟩ := T.eulerTour_eq_lca_of_isRMQ u v hrmq
    have hk_lt : k < 2 * n - 1 := by rw [← T.length_eulerTour]; exact hkl
    have hztb : z.regs tourBase = etBase + 2 * n :=
      (hzf tourBase (by decide)).trans (by wram_simp [htb])
    have hmem_k : z.mem (etBase + 2 * n + k) = (T.lca u v).val := by
      rw [hzm]; change x.mem (etBase + 2 * n + k) = _; rw [htour k hk_lt, hlca_eq]
    have hf_tk : Fits w (etBase + 2 * n + k) := hfit_et.of_le (by omega)
    wram_exec [hztb, hzw2, hmem_k, hf_tk]
    refine ⟨hzm, by wram_simp, fun reg hr18 => by
      rw [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w2.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w3.val)), hzf reg hr18]
      simp only [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w1.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w3.val))]⟩
  · -- `firstOcc u ≤ firstOcc v`
    have hle_uv : T.firstOcc u ≤ T.firstOcc v := Nat.le_of_not_lt hc
    have hmin_eq : min (T.firstOcc u) (T.firstOcc v) = T.firstOcc u := min_eq_left hle_uv
    have hmax_eq : max (T.firstOcc u) (T.firstOcc v) = T.firstOcc v := max_eq_right hle_uv
    have hreg' : PM1Regs (2 * n - 1) pm1Base
        ((((((x.set w3 (etBase + 6 * n - 2 + u.val)).set w0 (T.firstOcc u)).set
          w3 (etBase + 6 * n - 2 + v.val)).set w1 (T.firstOcc v)).set w3 (T.firstOcc u))).regs :=
      ⟨by wram_simp [hpm1_reg.h0], by wram_simp [hpm1_reg.h1], by wram_simp [hpm1_reg.h2],
       by wram_simp [hpm1_reg.hm], by wram_simp [hpm1_reg.hb], by wram_simp [hpm1_reg.hbSq],
       by wram_simp [hpm1_reg.hnb], by wram_simp [hpm1_reg.hpad], by wram_simp [hpm1_reg.hlog],
       by wram_simp [hpm1_reg.hmicro], by wram_simp [hpm1_reg.htype], by wram_simp [hpm1_reg.hst]⟩
    refine WP.of_spec (pm1QueryCode_spec hm T.eulerDepth_pm1 hle_uv hfv_lt hfit_pm1
      hpm1_mem hreg' (by wram_simp) (by wram_simp)) ?_
    rintro z ⟨hzm, hzw2, hzf⟩
    set k := pm1Query T.eulerDepth (2 * n - 1) (T.firstOcc u) (T.firstOcc v)
    have hrmq : IsRMQ T.eulerDepth (min (T.firstOcc u) (T.firstOcc v))
        (max (T.firstOcc u) (T.firstOcc v)) k := by
      rw [hmin_eq, hmax_eq]; exact isRMQ_pm1Query hm T.eulerDepth_pm1 hle_uv hfv_lt
    obtain ⟨hkl, hlca_eq⟩ := T.eulerTour_eq_lca_of_isRMQ u v hrmq
    have hk_lt : k < 2 * n - 1 := by rw [← T.length_eulerTour]; exact hkl
    have hztb : z.regs tourBase = etBase + 2 * n :=
      (hzf tourBase (by decide)).trans (by wram_simp [htb])
    have hmem_k : z.mem (etBase + 2 * n + k) = (T.lca u v).val := by
      rw [hzm]; change x.mem (etBase + 2 * n + k) = _; rw [htour k hk_lt, hlca_eq]
    have hf_tk : Fits w (etBase + 2 * n + k) := hfit_et.of_le (by omega)
    wram_exec [hztb, hzw2, hmem_k, hf_tk]
    refine ⟨hzm, by wram_simp, fun reg hr18 => by
      rw [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w2.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w3.val)), hzf reg hr18]
      simp only [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w1.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w3.val))]⟩

/-- Shared query loop for both `lcaCode` and `rmqCode`: executes `qCount` queries stored as pairs
at `qBase` via `O(1)` `lcaQueryCode`, writing answers to `[out + 1, out + qCount]`. -/
private def lcaBatchQueryLoop : Code .standard 28 := ram[
  *out ← qCount;
  nVerts ← zero;
  while nVerts < qCount do [
    w3 ← two * nVerts;
    w3 ← qBase + w3;
    w0 ← *w3;
    w3 ← w3 + one;
    w1 ← *w3;
    ⟪lcaQueryCode⟫;
    w3 ← out + one;
    w3 ← w3 + nVerts;
    *w3 ← w2;
    nVerts ← nVerts + one
  ] ]

/-- Shared execution certificate for `lcaBatchQueryLoop`: answers all `q` queries on a tree `T`
in `87 * q + 4` instructions (`O(q)` total, `O(1)` worst-case per query!). -/
private theorem lcaBatchQueryLoop_spec {w n etBase pm1Base qBaseVal outBase : ℕ}
    (T : RootedTree n) (qs : List (Fin n × Fin n))
    (het_le_pm1 : etBase + 7 * n - 2 ≤ pm1Base)
    (hq_disj : qBaseVal + 2 * qs.length ≤ outBase)
    (hout_eq : outBase = pm1Base + pm1IndexSpace (2 * n - 1))
    (hfit_out : Fits w (outBase + 1 + qs.length))
    (hfit_pm1 : Fits w (pm1Base + 10 * (2 * n - 1) + 2))
    {x : Data 28}
    (hpm1_mem : PM1IndexMem T.eulerDepth (2 * n - 1) pm1Base x.mem)
    (hpm1_reg : PM1Regs (2 * n - 1) pm1Base x.regs)
    (htb : x.regs tourBase = etBase + 2 * n)
    (hfb : x.regs firstBase = etBase + 6 * n - 2)
    (hqb : x.regs qBase = qBaseVal)
    (hqc : x.regs qCount = qs.length)
    (hout : x.regs out = outBase)
    (htour : ∀ i (hi : i < 2 * n - 1),
      x.mem (etBase + 2 * n + i) = (T.eulerTour[i]'(by rw [T.length_eulerTour]; exact hi)).val)
    (hfirst : ∀ z : Fin n, x.mem (etBase + 6 * n - 2 + z.val) = T.firstOcc z)
    (hqs : ∀ j (hj : j < qs.length),
      x.mem (qBaseVal + 2 * j) = qs[j].1.val ∧ x.mem (qBaseVal + 2 * j + 1) = qs[j].2.val) :
    ∃ y, ExecWithin w lcaBatchQueryLoop x y (87 * qs.length + 4) ∧
      y.regs out = outBase ∧
      outputList y.mem outBase = qs.map (fun p => (T.lca p.1 p.2).val) := by
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) T.root.isLt
  have hfit_et : Fits w (etBase + 7 * n) := hfit_pm1.of_le (by omega)
  wram_exec [lcaBatchQueryLoop, hpm1_reg.h0, hqc, hout]
  let Pq (j : ℕ) (z : Data 28) : Prop :=
    j ≤ qs.length ∧
    PM1IndexMem T.eulerDepth (2 * n - 1) pm1Base z.mem ∧
    PM1Regs (2 * n - 1) pm1Base z.regs ∧
    z.regs tourBase = etBase + 2 * n ∧ z.regs firstBase = etBase + 6 * n - 2 ∧
    z.regs qBase = qBaseVal ∧ z.regs qCount = qs.length ∧ z.regs out = outBase ∧
    z.mem outBase = qs.length ∧
    (∀ i (hi : i < qs.length), i < j → z.mem (outBase + 1 + i) = (T.lca qs[i].1 qs[i].2).val) ∧
    (∀ a, a < outBase → z.mem a = x.mem a)
  refine WP.of_spec (ExecWithin.loop_count (T := 85) (N := qs.length) (index := nVerts)
    (limit := qCount) Pq (fun z hz => hz.2.2.2.2.2.2.1)
    (fun z ⟨hj_le, hzmem, hzreg, hztb, hzfb, hzqb, hzqc, hzout, hzlen, hzans, hzlow⟩ hj_lt => by
      have hqu : z.mem (qBaseVal + 2 * z.regs nVerts) = qs[z.regs nVerts].1.val := by
        rw [hzlow _ (by omega)]; exact (hqs _ hj_lt).1
      have hqv : z.mem (qBaseVal + 2 * z.regs nVerts + 1) = qs[z.regs nVerts].2.val := by
        rw [hzlow _ (by omega)]; exact (hqs _ hj_lt).2
      have hf1 : Fits w (2 * z.regs nVerts) := hfit_out.of_le (by omega)
      have hf2 : Fits w (qBaseVal + 2 * z.regs nVerts) := hfit_out.of_le (by omega)
      have hf3 : Fits w (qBaseVal + 2 * z.regs nVerts + 1) := hfit_out.of_le (by omega)
      wram_exec [hzreg.h1, hzreg.h2, hzqb, hqu, hqv, hf1, hf2, hf3]
      have hztour : ∀ i (hi : i < 2 * n - 1),
          z.mem (etBase + 2 * n + i) =
            (T.eulerTour[i]'(by rw [T.length_eulerTour]; exact hi)).val := fun i hi => by
        rw [hzlow _ (by omega)]; exact htour i hi
      have hzfirst : ∀ v : Fin n, z.mem (etBase + 6 * n - 2 + v.val) = T.firstOcc v := fun v => by
        rw [hzlow _ (by omega)]; exact hfirst v
      refine WP.of_spec (lcaQueryCode_spec T qs[z.regs nVerts].1 qs[z.regs nVerts].2
        hfit_et hfit_pm1 hzmem
        ⟨by wram_simp [hzreg.h0], by wram_simp [hzreg.h1], by wram_simp [hzreg.h2],
         by wram_simp [hzreg.hm], by wram_simp [hzreg.hb], by wram_simp [hzreg.hbSq],
         by wram_simp [hzreg.hnb], by wram_simp [hzreg.hpad], by wram_simp [hzreg.hlog],
         by wram_simp [hzreg.hmicro], by wram_simp [hzreg.htype], by wram_simp [hzreg.hst]⟩
        (by wram_simp [hztb]) (by wram_simp [hzfb]) hztour hzfirst
        (by wram_simp) (by wram_simp)) ?_
      rintro z' ⟨hz'm, hz'w2, hz'f⟩
      have hz'1 : z'.regs one = 1 := (hz'f one (by decide)).trans (by wram_simp [hzreg.h1])
      have hz'out : z'.regs out = outBase := (hz'f out (by decide)).trans (by wram_simp [hzout])
      have hz'nv : z'.regs nVerts = z.regs nVerts := (hz'f nVerts (by decide)).trans (by wram_simp)
      have hf_o1 : Fits w (outBase + 1) := hfit_out.of_le (by omega)
      have hf_oj : Fits w (outBase + 1 + z.regs nVerts) := hfit_out.of_le (by omega)
      have hf_j1 : Fits w (z.regs nVerts + 1) := hfit_out.of_le (by omega)
      wram_exec [hz'1, hz'out, hz'nv, hz'w2, hf_o1, hf_oj, hf_j1]
      have hlt_out : ∀ a < outBase,
          Function.update z'.mem (outBase + 1 + z.regs nVerts)
            (T.lca qs[z.regs nVerts].1 qs[z.regs nVerts].2).val a = z.mem a :=
        fun a ha => by rw [Function.update_of_ne (by omega), hz'm]; rfl
      have hpm1_pres : PM1IndexMem T.eulerDepth (2 * n - 1) pm1Base
          (Function.update z'.mem (outBase + 1 + z.regs nVerts)
            (T.lca qs[z.regs nVerts].1 qs[z.regs nVerts].2).val) := by
        set m := 2 * n - 1
        refine ⟨fun i hi => by
            rw [hlt_out _ (by rw [hout_eq]; unfold pm1IndexSpace; omega)]; exact hzmem.pad_eq i hi,
          fun i hi => by
            rw [hlt_out _ (by rw [hout_eq]; unfold pm1IndexSpace; omega)]; exact hzmem.log_eq i hi,
          fun mk hmk i hi j' hj' hij' => by
            have hlt_msz : (mk * blockSize m + i) * blockSize m + j' <
                numMasks m * (blockSize m * blockSize m) := by
              have h1 : (mk * blockSize m + i) * blockSize m + blockSize m =
                  (mk * blockSize m + (i + 1)) * blockSize m := by ring
              have h2 : (mk * blockSize m + (i + 1)) * blockSize m ≤
                  (mk * blockSize m + blockSize m) * blockSize m :=
                Nat.mul_le_mul_right _ (by omega)
              have h3 : (mk * blockSize m + blockSize m) * blockSize m =
                  (mk + 1) * (blockSize m * blockSize m) := by ring
              have h4 : (mk + 1) * (blockSize m * blockSize m) ≤
                  numMasks m * (blockSize m * blockSize m) := Nat.mul_le_mul_right _ (by omega)
              omega
            rw [hlt_out _ (by rw [hout_eq]; unfold pm1IndexSpace; omega)]
            exact hzmem.micro_eq mk hmk i hi j' hj' hij',
          fun blk hblk => by
            rw [hlt_out _ (by rw [hout_eq]; unfold pm1IndexSpace; omega)]
            exact hzmem.type_eq blk hblk,
          fun k hk i hi => by
            have h1 : k * numBlocks m + i < (maxLog m + 1) * numBlocks m := by
              have ha : (k + 1) * numBlocks m ≤ (maxLog m + 1) * numBlocks m :=
                Nat.mul_le_mul_right _ (by omega)
              have hb : i < numBlocks m := by have := Nat.two_pow_pos k; omega
              nlinarith
            rw [hlt_out _ (by rw [hout_eq]; unfold pm1IndexSpace; omega)]
            exact hzmem.st_eq k hk i hi⟩
      refine ⟨⟨by omega, hpm1_pres,
        ⟨by wram_simp [hz'f zero (by decide), hzreg.h0],
         by wram_simp [hz'f one (by decide), hzreg.h1],
         by wram_simp [hz'f two (by decide), hzreg.h2],
         by wram_simp [hz'f mLen (by decide), hzreg.hm],
         by wram_simp [hz'f blkSize (by decide), hzreg.hb],
         by wram_simp [hz'f blkSq (by decide), hzreg.hbSq],
         by wram_simp [hz'f numBlk (by decide), hzreg.hnb],
         by wram_simp [hz'f padBase (by decide), hzreg.hpad],
         by wram_simp [hz'f logBase (by decide), hzreg.hlog],
         by wram_simp [hz'f microBase (by decide), hzreg.hmicro],
         by wram_simp [hz'f typeBase (by decide), hzreg.htype],
         by wram_simp [hz'f stBase (by decide), hzreg.hst]⟩,
        by wram_simp [hz'f tourBase (by decide), hztb],
        by wram_simp [hz'f firstBase (by decide), hzfb],
        by wram_simp [hz'f qBase (by decide), hzqb],
        by wram_simp [hz'f qCount (by decide), hzqc],
        by wram_simp [hz'out],
        by wram_simp [show outBase ≠ outBase + 1 + z.regs nVerts by omega, hz'm, hzlen],
        fun i hi hi' => ?_,
        fun a ha => by
          wram_simp [show a ≠ outBase + 1 + z.regs nVerts by omega, hz'm, hzlow a ha]⟩,
        by wram_simp⟩
      · by_cases hie : i = z.regs nVerts
        · subst hie; wram_simp
        · wram_simp [show outBase + 1 + i ≠ outBase + 1 + z.regs nVerts by omega, hz'm]
          exact hzans i hi (by omega))
    (by wram_simp; exact Nat.zero_le _)
    ⟨by wram_simp; exact Nat.zero_le _,
     ⟨fun i hi => by
        have hne : pm1Base + i ≠ outBase := by rw [hout_eq]; unfold pm1IndexSpace; omega
        wram_simp [hne, hpm1_mem.pad_eq i hi],
      fun i hi => by
        have hne : pm1Base + paddedLen (2 * n - 1) + i ≠ outBase := by
          rw [hout_eq]; unfold pm1IndexSpace; omega
        wram_simp [hne, hpm1_mem.log_eq i hi],
      fun mk hmk i hi j' hj' hij' => by
        set m := 2 * n - 1
        have hlt_msz : (mk * blockSize m + i) * blockSize m + j' <
            numMasks m * (blockSize m * blockSize m) := by
          have h1 : (mk * blockSize m + i) * blockSize m + blockSize m =
              (mk * blockSize m + (i + 1)) * blockSize m := by ring
          have h2 : (mk * blockSize m + (i + 1)) * blockSize m ≤
              (mk * blockSize m + blockSize m) * blockSize m := Nat.mul_le_mul_right _ (by omega)
          have h3 : (mk * blockSize m + blockSize m) * blockSize m =
              (mk + 1) * (blockSize m * blockSize m) := by ring
          have h4 : (mk + 1) * (blockSize m * blockSize m) ≤
              numMasks m * (blockSize m * blockSize m) := Nat.mul_le_mul_right _ (by omega)
          omega
        have hne : pm1Base + paddedLen m + (numBlocks m + 1) + blockSize m +
            (mk * blockSize m + i) * blockSize m + j' ≠ outBase := by
          rw [hout_eq]; unfold pm1IndexSpace; omega
        wram_simp [hne, hpm1_mem.micro_eq mk hmk i hi j' hj' hij'],
      fun blk hblk => by
        have hne : pm1Base + paddedLen (2 * n - 1) + (numBlocks (2 * n - 1) + 1) +
            blockSize (2 * n - 1) +
            numMasks (2 * n - 1) * (blockSize (2 * n - 1) * blockSize (2 * n - 1)) + blk ≠
            outBase := by
          rw [hout_eq]; unfold pm1IndexSpace; omega
        wram_simp [hne, hpm1_mem.type_eq blk hblk],
      fun k hk i hi => by
        set m := 2 * n - 1
        have h1 : k * numBlocks m + i < (maxLog m + 1) * numBlocks m := by
          have ha : (k + 1) * numBlocks m ≤ (maxLog m + 1) * numBlocks m :=
            Nat.mul_le_mul_right _ (by omega)
          have hb : i < numBlocks m := by have := Nat.two_pow_pos k; omega
          nlinarith
        have hne : pm1Base + paddedLen m + (numBlocks m + 1) + blockSize m +
            numMasks m * (blockSize m * blockSize m) + numBlocks m +
            k * numBlocks m + i ≠ outBase := by
          rw [hout_eq]; unfold pm1IndexSpace; omega
        wram_simp [hne, hpm1_mem.st_eq k hk i hi]⟩,
     ⟨by wram_simp [hpm1_reg.h0], by wram_simp [hpm1_reg.h1], by wram_simp [hpm1_reg.h2],
      by wram_simp [hpm1_reg.hm], by wram_simp [hpm1_reg.hb], by wram_simp [hpm1_reg.hbSq],
      by wram_simp [hpm1_reg.hnb], by wram_simp [hpm1_reg.hpad], by wram_simp [hpm1_reg.hlog],
      by wram_simp [hpm1_reg.hmicro], by wram_simp [hpm1_reg.htype], by wram_simp [hpm1_reg.hst]⟩,
     by wram_simp [htb], by wram_simp [hfb], by wram_simp [hqb], by wram_simp [hqc],
     by wram_simp [hout], by wram_simp,
     fun i _ hi => by wram_simp at hi,
     fun a ha => by wram_simp [show a ≠ outBase by omega]⟩) ?_
  rintro y ⟨⟨_, _, _, _, _, _, _, hyout, hylen, hyans, _⟩, _⟩
  refine ⟨by wram_simp; omega, hyout, ?_⟩
  rw [outputList_eq_iff]
  refine ⟨by rw [hylen, List.length_map], fun i => ?_⟩
  have hi : i.val < qs.length := by simpa using i.isLt
  change y.mem (outBase + 1 + i.val) = (qs.map fun p => (T.lca p.1 p.2).val)[i.val]
  rw [hyans i.val hi hi]
  simp

/-- Shared tail of `lcaCode` and `rmqCode`: builds the Four-Russians `±1` RMQ index on
`T.eulerDepth` (`pm1PreprocCode`) and answers all `q` queries (`lcaBatchQueryLoop`). -/
private def lcaIndexAndQueryCode : Code .standard 28 := ram[
  w0 ← tourBase + mLen;
  w1 ← firstBase + nVerts;
  ⟪pm1PreprocCode⟫;
  out ← w2;
  ⟪lcaBatchQueryLoop⟫ ]

/-- Shared execution certificate for `lcaIndexAndQueryCode`: preprocesses `T.eulerDepth` and
answers all `qs.length` LCA queries in `494 * n + 87 * qs.length + 72` instructions. -/
private theorem lcaIndexAndQueryCode_spec {w n etBase qBaseVal : ℕ}
    (T : RootedTree n) (qs : List (Fin n × Fin n)) (hn : 1 ≤ n)
    (hq_disj : qBaseVal + 2 * qs.length ≤ etBase)
    (hfit : Fits w (etBase + 27 * n + qs.length + 10))
    {x : Data 28}
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hn_r : x.regs nVerts = n) (hm_r : x.regs mLen = 2 * n - 1)
    (htb : x.regs tourBase = etBase + 2 * n) (hfb : x.regs firstBase = etBase + 6 * n - 2)
    (hqb : x.regs qBase = qBaseVal) (hqc : x.regs qCount = qs.length)
    (htour : ∀ i (hi : i < 2 * n - 1),
      x.mem (etBase + 2 * n + i) = (T.eulerTour[i]'(by rw [T.length_eulerTour]; exact hi)).val ∧
      x.mem (etBase + 4 * n - 1 + i) = T.eulerDepth i)
    (hfirst : ∀ v : Fin n, x.mem (etBase + 6 * n - 2 + v.val) = T.firstOcc v)
    (hqs : ∀ j (hj : j < qs.length),
      x.mem (qBaseVal + 2 * j) = qs[j].1.val ∧ x.mem (qBaseVal + 2 * j + 1) = qs[j].2.val) :
    ∃ y, ExecWithin w lcaIndexAndQueryCode x y (494 * n + 87 * qs.length + 72) ∧
      outputList y.mem (y.regs out) = qs.map (fun p => (T.lca p.1 p.2).val) ∧
      Fits w (y.regs out + qs.length) := by
  set m := 2 * n - 1
  set pm1Base := etBase + 7 * n - 2
  set outBase := pm1Base + pm1IndexSpace m
  have hm : 1 ≤ m := by omega
  have hsp_le : pm1IndexSpace m ≤ 10 * m + 1 := pm1IndexSpace_le hm
  have hf_db : Fits w (etBase + 2 * n + (2 * n - 1)) := hfit.of_le (by omega)
  have hf_pb : Fits w (etBase + 6 * n - 2 + n) := hfit.of_le (by omega)
  wram_exec [lcaIndexAndQueryCode, hn_r, hm_r, htb, hfb, hf_db, hf_pb]
  have hDfit : Fits w (T.eulerDepth (m - 1) + blockSize m) := by
    have hd_lt : T.eulerDepth (m - 1) < n := by
      unfold RootedTree.eulerDepth
      rw [List.getElem?_eq_getElem (by rw [T.length_eulerTour]; omega)]
      exact T.depth_lt _
    have hb_le : blockSize m ≤ m := blockSize_le hm
    exact hfit.of_le (by omega)
  refine WP.of_spec (pm1PreprocCode_spec (D := T.eulerDepth) (depthBase := etBase + 4 * n - 1)
    (base := pm1Base) hm T.eulerDepth_pm1 (by omega) (hfit.of_le (by omega)) hDfit
    (fun i hi => (htour i hi).2)
    (by wram_simp [h0]) (by wram_simp [h1]) (by wram_simp [h2])
    (by wram_simp [hm_r]) (by wram_simp; omega) (by wram_simp; omega)) ?_
  rintro y2 ⟨hpm1_mem, hpm1_reg, hy2_w2, hy2_hi, hy2_out⟩
  have hy2_tb : y2.regs tourBase = etBase + 2 * n :=
    (hy2_hi tourBase (by decide) (by decide)).trans (by wram_simp [htb])
  have hy2_fb : y2.regs firstBase = etBase + 6 * n - 2 :=
    (hy2_hi firstBase (by decide) (by decide)).trans (by wram_simp [hfb])
  have hy2_qb : y2.regs qBase = qBaseVal :=
    (hy2_hi qBase (by decide) (by decide)).trans (by wram_simp [hqb])
  have hy2_qc : y2.regs qCount = qs.length :=
    (hy2_hi qCount (by decide) (by decide)).trans (by wram_simp [hqc])
  wram_exec [hy2_w2]
  refine WP.of_spec (lcaBatchQueryLoop_spec T qs (etBase := etBase) (pm1Base := pm1Base)
    (qBaseVal := qBaseVal) (outBase := outBase) (by omega)
    (by dsimp only [outBase, pm1Base]; omega) rfl
    (hfit.of_le (by dsimp only [outBase, pm1Base, m] at hsp_le ⊢; omega))
    (hfit.of_le (by dsimp only [pm1Base, m]; omega))
    hpm1_mem
    ⟨by wram_simp [hpm1_reg.h0], by wram_simp [hpm1_reg.h1], by wram_simp [hpm1_reg.h2],
     by wram_simp [hpm1_reg.hm]; rfl, by wram_simp [hpm1_reg.hb]; rfl,
     by wram_simp [hpm1_reg.hbSq]; rfl, by wram_simp [hpm1_reg.hnb]; rfl,
     by wram_simp [hpm1_reg.hpad], by wram_simp [hpm1_reg.hlog]; rfl,
     by wram_simp [hpm1_reg.hmicro]; rfl, by wram_simp [hpm1_reg.htype]; rfl,
     by wram_simp [hpm1_reg.hst]; rfl⟩
    (by wram_simp [hy2_tb]) (by wram_simp [hy2_fb]) (by wram_simp [hy2_qb])
    (by wram_simp [hy2_qc]) (by wram_simp; rfl)
    (fun i hi => by
      change y2.mem (etBase + 2 * n + i) = _
      rw [hy2_out _ (by omega)]; exact (htour i hi).1)
    (fun v => by
      change y2.mem (etBase + 6 * n - 2 + v.val) = _
      rw [hy2_out _ (by omega)]; exact hfirst v)
    (fun j hj => by
      change y2.mem (qBaseVal + 2 * j) = _ ∧ y2.mem (qBaseVal + 2 * j + 1) = _
      rw [hy2_out _ (by omega), hy2_out _ (by omega)]
      simp only [Data.set_mem]; exact hqs j hj)) ?_
  rintro y ⟨hyout, hlist⟩
  exact ⟨by omega, by rw [hyout]; exact hlist,
    by rw [hyout]; exact hfit.of_le (by dsimp only [outBase, pm1Base, m] at hsp_le ⊢; omega)⟩

/-- Canonical structured Word-RAM program for batch rooted-tree LCA (`O(n + q)` time):
computes the Euler tour (`eulerTourCode`), preprocesses `eulerDepth` (`pm1PreprocCode`), and
answers all `q` queries in `O(1)` worst-case time each (`lcaBatchQueryLoop`). -/
def lcaCode : Code .standard 28 :=
  .seq (ram[
    zero ← #0;
    one ← #1;
    two ← #2;
    nVerts ← *one;
    w0 ← *two;
    w4 ← #3;
    qCount ← *w4;
    w1 ← #4;
    w2 ← #5;
    w2 ← w2 + nVerts;
    qBase ← two * nVerts;
    qBase ← w1 + qBase;
    w3 ← two * qCount;
    w3 ← qBase + w3 ]) <|
  .seq eulerTourCode lcaIndexAndQueryCode

/-- Canonical flat Word-RAM program for batch rooted-tree LCA returning answers at `out`. -/
def lcaProgram : Program .standard 28 := lcaCode.program out

/-- `lcaCode` never reads physical word width. -/
theorem lcaCode_not_readsWidth : ¬lcaCode.ReadsWidth := by decide

/-- `lcaCode` is deterministic (`rand`-free). -/
theorem lcaCode_isRandFree : lcaCode.IsRandFree := by decide

/-- `lcaProgram` never reads physical word width. -/
theorem lcaProgram_not_readsWidth : ¬lcaProgram.ReadsWidth :=
  Code.not_readsWidth_program lcaCode_not_readsWidth out

/-- `lcaProgram` is deterministic (`rand`-free). -/
theorem lcaProgram_isRandFree : lcaProgram.IsRandFree :=
  Code.isRandFree_program.mpr lcaCode_isRandFree

/-- Helper: memory readback for `Data.init (encodeLCAInput inp)`. -/
private theorem init_lca_mem (inp : LCAInput) :
    (Data.init (encodeLCAInput inp) : Data 28).mem 1 = inp.n ∧
    (Data.init (encodeLCAInput inp) : Data 28).mem 2 = inp.tree.root.val ∧
    (Data.init (encodeLCAInput inp) : Data 28).mem 3 = inp.queries.length ∧
    (∀ u ≤ inp.n, (Data.init (encodeLCAInput inp) : Data 28).mem (4 + u) =
      inp.tree.childOffset u) ∧
    (∀ e (he : e < inp.n - 1),
      (Data.init (encodeLCAInput inp) : Data 28).mem (5 + inp.n + e) =
        (inp.tree.flatChildren[e]'(by rw [inp.tree.length_flatChildren]; exact he)).val) ∧
    (∀ j (hj : j < inp.queries.length),
      (Data.init (encodeLCAInput inp) : Data 28).mem (4 + 2 * inp.n + 2 * j) =
        inp.queries[j].1.val ∧
      (Data.init (encodeLCAInput inp) : Data 28).mem (4 + 2 * inp.n + 2 * j + 1) =
        inp.queries[j].2.val) := by
  have hn : 1 ≤ inp.n := Nat.lt_of_le_of_lt (Nat.zero_le _) inp.tree.root.isLt
  have hget_pair : ∀ (qs : List (Fin inp.n × Fin inp.n)) (j : ℕ) (hj : j < qs.length),
      (qs.flatMap fun p => [p.1.val, p.2.val]).getD (2 * j) 0 = qs[j].1.val ∧
      (qs.flatMap fun p => [p.1.val, p.2.val]).getD (2 * j + 1) 0 = qs[j].2.val := by
    intro qs
    induction qs with
    | nil => intro _ hj; simp at hj
    | cons p qs ih =>
      intro j hj
      cases j with
      | zero => simp
      | succ j =>
        have h := ih j (by simpa using hj)
        rw [show 2 * (j + 1) = 2 * j + 2 by ring, show 2 * j + 2 + 1 = 2 * j + 1 + 2 by ring]
        simpa only [List.flatMap_cons, List.cons_append, List.nil_append, List.getD_cons_succ,
          List.getElem_cons_succ] using h
  refine ⟨rfl, rfl, rfl, fun u hu => ?_, fun e he => ?_, fun j hj => ?_⟩
  · have h1 : (Data.init (encodeLCAInput inp) : Data 28).mem (4 + u) =
        (encodeLCAInput inp).getD (3 + u) 0 := by
      rw [show 4 + u = (3 + u) + 1 by omega, Data.init_mem_succ]
    rw [h1, encodeLCAInput, show 3 + u = u + 1 + 1 + 1 by omega, List.getD_cons_succ,
      List.getD_cons_succ, List.getD_cons_succ, List.append_assoc,
      List.getD_append _ _ _ _ (by simp; omega),
      List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  · have h1 : (Data.init (encodeLCAInput inp) : Data 28).mem (5 + inp.n + e) =
        (encodeLCAInput inp).getD (4 + inp.n + e) 0 := by
      rw [show 5 + inp.n + e = (4 + inp.n + e) + 1 by omega, Data.init_mem_succ]
    rw [h1, encodeLCAInput, show 4 + inp.n + e = (inp.n + 1 + e) + 1 + 1 + 1 by omega,
      List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.append_assoc,
      List.getD_append_right _ _ _ _ (by simp),
      List.length_map, List.length_range, Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by simp [inp.tree.length_flatChildren, he]),
      List.getD_eq_getElem _ _ (by simp [inp.tree.length_flatChildren, he])]
    simp
  · constructor
    · have h1 : (Data.init (encodeLCAInput inp) : Data 28).mem (4 + 2 * inp.n + 2 * j) =
          (encodeLCAInput inp).getD (3 + 2 * inp.n + 2 * j) 0 := by
        rw [show 4 + 2 * inp.n + 2 * j = (3 + 2 * inp.n + 2 * j) + 1 by omega, Data.init_mem_succ]
      rw [h1, encodeLCAInput, show 3 + 2 * inp.n + 2 * j = (2 * inp.n + 2 * j) + 1 + 1 + 1 by omega,
        List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ,
        List.getD_append_right _ _ _ _ (by simp [inp.tree.length_flatChildren]; omega)]
      simp only [List.length_append, List.length_map, List.length_range,
        inp.tree.length_flatChildren]
      rw [show 2 * inp.n + 2 * j - (inp.n + 1 + (inp.n - 1)) = 2 * j by omega]
      exact (hget_pair inp.queries j hj).1
    · have h1 : (Data.init (encodeLCAInput inp) : Data 28).mem (4 + 2 * inp.n + 2 * j + 1) =
          (encodeLCAInput inp).getD (3 + 2 * inp.n + 2 * j + 1) 0 := by
        rw [show 4 + 2 * inp.n + 2 * j + 1 = (3 + 2 * inp.n + 2 * j + 1) + 1 by omega,
          Data.init_mem_succ]
      rw [h1, encodeLCAInput,
        show 3 + 2 * inp.n + 2 * j + 1 = (2 * inp.n + (2 * j + 1)) + 1 + 1 + 1 by omega,
        List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ,
        List.getD_append_right _ _ _ _ (by simp [inp.tree.length_flatChildren]; omega)]
      simp only [List.length_append, List.length_map, List.length_range,
        inp.tree.length_flatChildren]
      rw [show 2 * inp.n + (2 * j + 1) - (inp.n + 1 + (inp.n - 1)) = 2 * j + 1 by omega]
      exact (hget_pair inp.queries j hj).2

/-- **Structured batch LCA execution certificate:** runs in `558 * n + 87 * q + 110` Word-RAM
instructions (`O(n + q)` time, `O(n + q)` space), writing `lcaBatchAnswers inp` at `y.regs out`. -/
theorem lcaCode_exec {w : ℕ} (inp : LCAInput)
    (hw : Fits w (32 * inp.n + 3 * inp.queries.length + 16)) :
    ∃ y, ExecWithin w lcaCode (Data.init (encodeLCAInput inp)) y
        (558 * inp.n + 87 * inp.queries.length + 110) ∧
      outputList y.mem (y.regs out) = lcaBatchAnswers inp ∧
      Fits w (y.regs out + (lcaBatchAnswers inp).length) := by
  set n := inp.n
  set q := inp.queries.length
  set T := inp.tree
  set etBase := 4 + 2 * n + 2 * q
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) T.root.isLt
  obtain ⟨hn1, hrt2, hq3, hoff_m, hch_m, hq_m⟩ := init_lca_mem inp
  have hf3 : Fits w 3 := hw.of_le (by omega)
  have hf4 : Fits w 4 := hw.of_le (by omega)
  have hf5 : Fits w 5 := hw.of_le (by omega)
  have hf5n : Fits w (5 + n) := hw.of_le (by omega)
  have hf2n : Fits w (2 * n) := hw.of_le (by omega)
  have hf_qb : Fits w (4 + 2 * n) := hw.of_le (by omega)
  have hf_2q : Fits w (2 * q) := hw.of_le (by omega)
  have hf_et : Fits w etBase := hw.of_le (by omega)
  wram_exec [lcaCode, hn1, hrt2, hq3, hf3, hf4, hf5, hf5n, hf2n, hf_qb, hf_2q, hf_et]
  refine WP.of_spec (eulerTourCode_spec T (offBase := 4) (childBase := 5 + n) (etBase := etBase)
    hn (by omega) (by omega) (hw.of_le (by omega))
    hoff_m hch_m (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
    (by wram_simp; rfl) (by wram_simp) (by wram_simp; rfl) (by wram_simp; rfl)) ?_
  rintro y1 ⟨hy1_0, hy1_1, hy1_2, hy1_n, hy1_m, hy1_tb, hy1_fb, hy1_hi, hy1_tour, hy1_first,
    hy1_frame⟩
  refine WP.of_spec (lcaIndexAndQueryCode_spec T inp.queries (etBase := etBase)
    (qBaseVal := 4 + 2 * n) hn (by omega)
    (hw.of_le (by dsimp only [etBase, q, n]; omega))
    hy1_0 hy1_1 hy1_2 hy1_n hy1_m hy1_tb hy1_fb
    ((hy1_hi qBase (by decide) (by decide)).trans (by wram_simp; rfl))
    ((hy1_hi qCount (by decide) (by decide)).trans (by wram_simp))
    hy1_tour hy1_first (fun j hj => by
      rw [hy1_frame _ (by omega), hy1_frame _ (by omega)]; exact hq_m j hj)) ?_
  rintro y ⟨hlist, hfit_out⟩
  refine ⟨by omega, hlist, ?_⟩
  rwa [length_lcaBatchAnswers]

/-- **Canonical Word-RAM `ComputesListInTime` certificate for rooted-tree LCA:** `lcaProgram`
computes `lcaBatchAnswers inp` from `State.init (encodeLCAInput inp)` in `558 * n + 87 * q + 111`
instructions (`O(n + q)` time, `O(n + q)` space, `¬ReadsWidth`, `IsRandFree`). -/
theorem lcaProgram_computesListInTime :
    lcaProgram.ComputesListInTime (fun _ inp => encodeLCAInput inp)
      (fun inp _ => 558 * inp.n + 87 * inp.queries.length + 111)
      (fun inp w => Fits w (32 * inp.n + 3 * inp.queries.length + 16))
      lcaBatchAnswers :=
  lcaCode.computesListInTime_program out fun inp _ hw _ => lcaCode_exec inp hw

/-! ### 6.3 Linear-Time Word-RAM Cartesian Tree & End-to-End `O(n + q)` General Array RMQ -/

/-- Push/attach subroutine of `cartesianStepCode`: sets `left[i] := last`, `right[i] := n`,
attaches `i` as the right child of the stack top (if nonempty), pushes `i`, and advances `i`. -/
private def cartesianPushCode : Code .standard 28 := ram[
  w8 ← blkSize + w0;
  *w8 ← w2;
  w8 ← blkSq + w0;
  *w8 ← nVerts;
  if zero < w1 then [
    w8 ← w1 - one;
    w8 ← numBlk + w8;
    w8 ← *w8;
    w8 ← blkSq + w8;
    *w8 ← w0
  ] else [
    w8 ← zero
  ];
  w8 ← numBlk + w1;
  *w8 ← w0;
  w1 ← w1 + one;
  w2 ← nVerts;
  w0 ← w0 + one ]

/-- One step of the single-loop linear-time monotonic-stack Cartesian tree builder: either pops a
strictly larger stack top (setting `last := top`) or pushes the current index `i`. -/
private def cartesianStepCode : Code .standard 28 := ram[
  if zero < w1 then [
    w3 ← w1 - one;
    w4 ← numBlk + w3;
    w4 ← *w4;
    w5 ← padBase + w0;
    w5 ← *w5;
    w6 ← padBase + w4;
    w6 ← *w6;
    if w5 < w6 then [
      w2 ← w4;
      w1 ← w3
    ] else [
      ⟪cartesianPushCode⟫
    ]
  ] else [
    ⟪cartesianPushCode⟫
  ] ]

/-- Linear-time Word-RAM monotonic-stack Cartesian tree builder: takes `n` in `nVerts`, `arrBase`
in `w0`, and `ctBase` in `w1`, writing `left[0..n-1]` at `ctBase` (`none` = `n`), `right[0..n-1]`
at `ctBase + n`, and returning `root.val` in `w0` and `ctBase` in `w1`. -/
def cartesianBuildCode : Code .standard 28 := ram[
  padBase ← w0;
  blkSize ← w1;
  blkSq ← w1 + nVerts;
  numBlk ← blkSq + nVerts;
  w0 ← zero;
  w1 ← zero;
  w2 ← nVerts;
  while w0 < nVerts do [
    ⟪cartesianStepCode⟫
  ];
  w0 ← *numBlk;
  w1 ← blkSize ]

/-- `cartesianBuildCode` never reads physical word width. -/
theorem cartesianBuildCode_not_readsWidth : ¬cartesianBuildCode.ReadsWidth := by decide

/-- `cartesianBuildCode` is deterministic (`rand`-free). -/
theorem cartesianBuildCode_isRandFree : cartesianBuildCode.IsRandFree := by decide

/-- Encoding of `Option (Fin n)` into Word-RAM cells (`none ↦ n`, `some u ↦ u.val`). -/
@[expose] def optFinVal {n : ℕ} : Option (Fin n) → ℕ
  | none => n
  | some u => u.val

/-- Loop invariant for `cartesianBuildCode` at index `i ≤ n`, remaining stack `rem`, and
last-popped option `last`. -/
private structure CartBuildInv {n : ℕ} (A : Fin n → ℕ) (arrBase ctBase : ℕ) (m0 : ℕ → ℕ)
    (i : ℕ) (hi : i ≤ n) (rem : List (Fin n)) (last : Option (Fin n)) (z : Data 28) : Prop where
  h0 : z.regs zero = 0
  h1 : z.regs one = 1
  h2 : z.regs two = 2
  hn : z.regs nVerts = n
  harr : z.regs padBase = arrBase
  hL : z.regs blkSize = ctBase
  hR : z.regs blkSq = ctBase + n
  hS : z.regs numBlk = ctBase + 2 * n
  hi_reg : z.regs w0 = i
  hsp_reg : z.regs w1 = rem.length
  hlast_reg : z.regs w2 = optFinVal last
  hsp_le : rem.length ≤ i
  hrem_lt : ∀ u ∈ rem, u.val < i
  hstk_mem : ∀ j (hj : j < rem.length),
    z.mem (ctBase + 2 * n + (rem.length - 1 - j)) = (rem[j]'hj).val
  hL_mem : ∀ u (hu : u < i),
    z.mem (ctBase + u) = optFinVal ((cartesianRun A i hi).left ⟨u, lt_of_lt_of_le hu hi⟩)
  hR_mem : ∀ u (hu : u < i),
    z.mem (ctBase + n + u) = optFinVal ((cartesianRun A i hi).right ⟨u, lt_of_lt_of_le hu hi⟩)
  hpop : ∀ (hlt : i < n),
    popWhileGt A ⟨i, hlt⟩ rem last = popWhileGt A ⟨i, hlt⟩ (cartesianRun A i hi).stack none
  hdone : i = n → rem = (cartesianRun A i hi).stack
  hframe : ∀ a, ¬(ctBase ≤ a ∧ a < ctBase + 3 * n) → z.mem a = m0 a

private theorem cartesianPushCode_spec {w n arrBase ctBase : ℕ} {A : Fin n → ℕ} {m0 : ℕ → ℕ}
    (hfit : Fits w (ctBase + 3 * n)) {i : ℕ} {hi : i ≤ n} {rem : List (Fin n)}
    {last : Option (Fin n)} {z z1 : Data 28}
    (hinv : CartBuildInv A arrBase ctBase m0 i hi rem last z)
    (hi_lt : i < n)
    (hstop : popWhileGt A ⟨i, hi_lt⟩ rem last = (last, rem))
    (hmem_eq : z1.mem = z.mem)
    (hregs_lt : ∀ r : Fin 28, r.val < 18 → z1.regs r = z.regs r)
    (hw0 : z1.regs w0 = i) (hw1 : z1.regs w1 = rem.length) (hw2 : z1.regs w2 = optFinVal last) :
    ∃ z', ExecWithin w cartesianPushCode z1 z' 17 ∧
      CartBuildInv A arrBase ctBase m0 (i + 1) hi_lt (⟨i, hi_lt⟩ :: rem) none z' ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
      2 * (n - z'.regs w0) + z'.regs w1 < 2 * (n - z.regs w0) + z.regs w1 := by
  set st := cartesianRun A i hi
  have hpop_eq : popWhileGt A ⟨i, hi_lt⟩ st.stack none = (last, rem) :=
    (hinv.hpop hi_lt).symm.trans hstop
  have hrun_succ : cartesianRun A (i + 1) hi_lt = cartesianStep A st ⟨i, hi_lt⟩ := rfl
  have hst_inv : CartesianInv A i st := cartesianInv_run A i hi
  have hst_R_i : st.right ⟨i, hi_lt⟩ = none := (hst_inv.unproc ⟨i, hi_lt⟩ le_rfl).2.1
  have hz1_0 : z1.regs zero = 0 := (hregs_lt zero (by decide)).trans hinv.h0
  have hz1_1 : z1.regs one = 1 := (hregs_lt one (by decide)).trans hinv.h1
  have hz1_2 : z1.regs two = 2 := (hregs_lt two (by decide)).trans hinv.h2
  have hz1_n : z1.regs nVerts = n := (hregs_lt nVerts (by decide)).trans hinv.hn
  have hz1_arr : z1.regs padBase = arrBase := (hregs_lt padBase (by decide)).trans hinv.harr
  have hz1_L : z1.regs blkSize = ctBase := (hregs_lt blkSize (by decide)).trans hinv.hL
  have hz1_R : z1.regs blkSq = ctBase + n := (hregs_lt blkSq (by decide)).trans hinv.hR
  have hz1_S : z1.regs numBlk = ctBase + 2 * n := (hregs_lt numBlk (by decide)).trans hinv.hS
  have hf_Li : Fits w (ctBase + i) := hfit.of_le (by omega)
  have hf_Ri : Fits w (ctBase + n + i) := hfit.of_le (by omega)
  have hf_Ssp : Fits w (ctBase + 2 * n + rem.length) := hfit.of_le (by have := hinv.hsp_le; omega)
  have hf_sp1 : Fits w (rem.length + 1) := hfit.of_le (by have := hinv.hsp_le; omega)
  have hf_i1 : Fits w (i + 1) := hfit.of_le (by omega)
  refine (fun h : WP w cartesianPushCode z1 fun z' T_s =>
      T_s ≤ 17 ∧ CartBuildInv A arrBase ctBase m0 (i + 1) hi_lt (⟨i, hi_lt⟩ :: rem) none z' ∧
        (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
        2 * (n - z'.regs w0) + z'.regs w1 < 2 * (n - z.regs w0) + z.regs w1 =>
    let ⟨z', _, he, ht, hi', hfr, hd⟩ := h; ⟨z', he.mono ht, hi', hfr, hd⟩) ?_
  cases hrem : rem with
  | nil =>
    subst hrem
    have hw1_0 : z1.regs w1 = 0 := hw1
    wram_exec [cartesianPushCode, hz1_0, hz1_1, hz1_n, hz1_L, hz1_R, hz1_S, hw0, hw1_0, hw2,
      hf_Li, hf_Ri, hf_Ssp, hf_sp1, hf_i1]
    refine ⟨?_, fun r hr15 hr18 => by
        simp only [Data.write_regs,
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w1.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w2.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w8.val))]
        exact hregs_lt r hr18,
      by wram_simp [hinv.hi_reg, hinv.hsp_reg]; omega⟩
    refine
      { h0 := by wram_simp [hz1_0]
        h1 := by wram_simp [hz1_1]
        h2 := by wram_simp [hz1_2]
        hn := by wram_simp [hz1_n]
        harr := by wram_simp [hz1_arr]
        hL := by wram_simp [hz1_L]
        hR := by wram_simp [hz1_R]
        hS := by wram_simp [hz1_S]
        hi_reg := by wram_simp
        hsp_reg := by wram_simp; rfl
        hlast_reg := by wram_simp [optFinVal]
        hsp_le := by simp
        hrem_lt := fun u hu => by
          simp only [List.mem_singleton] at hu; subst hu; dsimp only; omega
        hstk_mem := fun j hj => by
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0
          simp only [List.length_singleton, Nat.sub_self, Nat.add_zero, List.getElem_cons_zero]
          wram_simp
        hL_mem := fun u hu => by
          rw [hrun_succ]; unfold cartesianStep; rw [hpop_eq]; dsimp only
          by_cases hui : u = i
          · subst hui
            rw [show (⟨u, lt_of_lt_of_le hu hi_lt⟩ : Fin n) = ⟨u, hi_lt⟩ from rfl,
              Function.update_self]
            wram_simp [show ctBase + u ≠ ctBase + 2 * n by omega,
              show ctBase + u ≠ ctBase + n + u by omega]
          · have hne : (⟨u, lt_of_lt_of_le hu hi_lt⟩ : Fin n) ≠ ⟨i, hi_lt⟩ := by
              intro h; exact hui (congrArg Fin.val h)
            rw [Function.update_of_ne hne]
            wram_simp [show ctBase + u ≠ ctBase + 2 * n by omega,
              show ctBase + u ≠ ctBase + n + i by omega,
              show ctBase + u ≠ ctBase + i by omega, hmem_eq]
            exact hinv.hL_mem u (by omega)
        hR_mem := fun u hu => by
          rw [hrun_succ]; unfold cartesianStep; rw [hpop_eq]; dsimp only
          by_cases hui : u = i
          · subst hui
            wram_simp [show ctBase + n + u ≠ ctBase + 2 * n by omega, hst_R_i, optFinVal]
          · wram_simp [show ctBase + n + u ≠ ctBase + 2 * n by omega,
              show ctBase + n + u ≠ ctBase + n + i by omega,
              show ctBase + n + u ≠ ctBase + i by omega, hmem_eq]
            exact hinv.hR_mem u (by omega)
        hpop := fun hlt => by
          rw [hrun_succ]; unfold cartesianStep; rw [hpop_eq]
        hdone := fun _ => by
          rw [hrun_succ]; unfold cartesianStep; rw [hpop_eq]
        hframe := fun a ha => by
          wram_simp [show a ≠ ctBase + 2 * n by omega,
            show a ≠ ctBase + n + i by omega,
            show a ≠ ctBase + i by omega, hmem_eq]
          exact hinv.hframe a ha }
  | cons p rest =>
    subst hrem
    have hp_lt : p.val < i := hinv.hrem_lt p (by simp)
    have hsp_pos : 0 < (p :: rest).length := Nat.succ_pos _
    have hsp_le_i : (p :: rest).length ≤ i := hinv.hsp_le
    have hmem_top : z1.mem (ctBase + 2 * n + ((p :: rest).length - 1)) = p.val := by
      rw [hmem_eq]; have h0 := hinv.hstk_mem 0 (by simp); simpa using h0
    have hf_sp1' : Fits w ((p :: rest).length - 1) := hfit.of_le (by omega)
    have hf_Stop : Fits w (ctBase + 2 * n + ((p :: rest).length - 1)) := hfit.of_le (by omega)
    have hf_Rp : Fits w (ctBase + n + p.val) := hfit.of_le (by omega)
    wram_exec [cartesianPushCode, hz1_0, hz1_1, hz1_n, hz1_L, hz1_R, hz1_S, hw0, hw1, hw2,
      hsp_pos, hmem_top, hf_Li, hf_Ri, hf_Ssp, hf_sp1, hf_i1, hf_sp1', hf_Stop, hf_Rp]
    refine ⟨?_, fun r hr15 hr18 => by
        simp only [Data.write_regs,
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w1.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w2.val)),
          Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w8.val))]
        exact hregs_lt r hr18,
      by wram_simp [hinv.hi_reg, hinv.hsp_reg]; omega⟩
    refine
      { h0 := by wram_simp [hz1_0]
        h1 := by wram_simp [hz1_1]
        h2 := by wram_simp [hz1_2]
        hn := by wram_simp [hz1_n]
        harr := by wram_simp [hz1_arr]
        hL := by wram_simp [hz1_L]
        hR := by wram_simp [hz1_R]
        hS := by wram_simp [hz1_S]
        hi_reg := by wram_simp
        hsp_reg := by wram_simp; rfl
        hlast_reg := by wram_simp [optFinVal]
        hsp_le := by have := hinv.hsp_le; simp at this ⊢; omega
        hrem_lt := fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu'
          · dsimp only; omega
          · exact lt_trans (hinv.hrem_lt u hu') (Nat.lt_succ_self i)
        hstk_mem := fun j hj => by
          cases j with
          | zero =>
            simp only [List.length_cons, List.getElem_cons_zero, Nat.add_sub_cancel, Nat.sub_zero]
            wram_simp
          | succ j =>
            have hj_old : j < (p :: rest).length := by
              simp only [List.length_cons] at hj ⊢; omega
            simp only [List.length_cons, List.getElem_cons_succ]
            rw [show rest.length + 1 + 1 - 1 - (j + 1) = rest.length - j by omega]
            wram_simp [show ctBase + 2 * n + (rest.length - j) ≠
                ctBase + 2 * n + (rest.length + 1) by omega,
              show ctBase + 2 * n + (rest.length - j) ≠ ctBase + n + p.val by omega,
              show ctBase + 2 * n + (rest.length - j) ≠ ctBase + n + i by omega,
              show ctBase + 2 * n + (rest.length - j) ≠ ctBase + i by omega, hmem_eq]
            have h0 := hinv.hstk_mem j hj_old
            simpa [List.length_cons] using h0
        hL_mem := fun u hu => by
          rw [hrun_succ]; unfold cartesianStep; rw [hpop_eq]; dsimp only
          by_cases hui : u = i
          · subst hui
            rw [show (⟨u, lt_of_lt_of_le hu hi_lt⟩ : Fin n) = ⟨u, hi_lt⟩ from rfl,
              Function.update_self]
            wram_simp [show ctBase + u ≠ ctBase + 2 * n + (p :: rest).length by omega,
              show ctBase + u ≠ ctBase + n + p.val by omega,
              show ctBase + u ≠ ctBase + n + u by omega]
          · have hne : (⟨u, lt_of_lt_of_le hu hi_lt⟩ : Fin n) ≠ ⟨i, hi_lt⟩ := by
              intro h; exact hui (congrArg Fin.val h)
            rw [Function.update_of_ne hne]
            wram_simp [show ctBase + u ≠ ctBase + 2 * n + (p :: rest).length by omega,
              show ctBase + u ≠ ctBase + n + p.val by omega,
              show ctBase + u ≠ ctBase + n + i by omega,
              show ctBase + u ≠ ctBase + i by omega, hmem_eq]
            exact hinv.hL_mem u (by omega)
        hR_mem := fun u hu => by
          rw [hrun_succ]; unfold cartesianStep; rw [hpop_eq]; dsimp only
          by_cases hup : u = p.val
          · have hfin : (⟨u, lt_of_lt_of_le hu hi_lt⟩ : Fin n) = p := Fin.ext hup
            rw [hfin, Function.update_self, optFinVal]
            wram_simp [hup, show ctBase + n + p.val ≠ ctBase + 2 * n + (p :: rest).length by omega]
          · have hne_p : (⟨u, lt_of_lt_of_le hu hi_lt⟩ : Fin n) ≠ p := by
              intro h; exact hup (congrArg Fin.val h)
            rw [Function.update_of_ne hne_p]
            by_cases hui : u = i
            · subst hui
              wram_simp [show ctBase + n + u ≠ ctBase + 2 * n + (p :: rest).length by omega,
                show ctBase + n + u ≠ ctBase + n + p.val by omega, hst_R_i, optFinVal]
            · wram_simp [show ctBase + n + u ≠ ctBase + 2 * n + (p :: rest).length by omega,
                show ctBase + n + u ≠ ctBase + n + p.val by omega,
                show ctBase + n + u ≠ ctBase + n + i by omega,
                show ctBase + n + u ≠ ctBase + i by omega, hmem_eq]
              exact hinv.hR_mem u (by omega)
        hpop := fun hlt => by
          rw [hrun_succ]; unfold cartesianStep; rw [hpop_eq]
        hdone := fun _ => by
          rw [hrun_succ]; unfold cartesianStep; rw [hpop_eq]
        hframe := fun a ha => by
          wram_simp [show a ≠ ctBase + 2 * n + (p :: rest).length by omega,
            show a ≠ ctBase + n + p.val by omega,
            show a ≠ ctBase + n + i by omega,
            show a ≠ ctBase + i by omega, hmem_eq]
          exact hinv.hframe a ha }

private theorem cartesianStepCode_spec {w n arrBase ctBase : ℕ} {A : Fin n → ℕ} {m0 : ℕ → ℕ}
    (harr_disj : arrBase + n ≤ ctBase) (hfit : Fits w (ctBase + 3 * n))
    (harr_mem : ∀ u (hu : u < n), m0 (arrBase + u) = A ⟨u, hu⟩)
    {i : ℕ} {hi : i ≤ n} {rem : List (Fin n)} {last : Option (Fin n)} {z : Data 28}
    (hinv : CartBuildInv A arrBase ctBase m0 i hi rem last z) (hi_lt : i < n) :
    ∃ z' i', ∃ (hi' : i' ≤ n), ∃ rem' last', ExecWithin w cartesianStepCode z z' 28 ∧
      CartBuildInv A arrBase ctBase m0 i' hi' rem' last' z' ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
      2 * (n - z'.regs w0) + z'.regs w1 < 2 * (n - z.regs w0) + z.regs w1 := by
  refine (fun h : WP w cartesianStepCode z fun z' T_s =>
      T_s ≤ 28 ∧ ∃ i', ∃ (hi' : i' ≤ n), ∃ rem' last',
        CartBuildInv A arrBase ctBase m0 i' hi' rem' last' z' ∧
        (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
        2 * (n - z'.regs w0) + z'.regs w1 < 2 * (n - z.regs w0) + z.regs w1 =>
    let ⟨z', _, he, ht, i', hi', rem', last', hci, hfr, hd⟩ := h
    ⟨z', i', hi', rem', last', he.mono ht, hci, hfr, hd⟩) ?_
  cases hrem : rem with
  | nil =>
    have hsp0 : z.regs w1 = 0 := by simpa [hrem] using hinv.hsp_reg
    wram_exec [cartesianStepCode, hinv.h0, hsp0]
    refine WP.of_spec (cartesianPushCode_spec hfit (z := z) (hrem ▸ hinv) hi_lt rfl rfl
      (fun _ _ => rfl) hinv.hi_reg (by simpa [hrem] using hinv.hsp_reg) hinv.hlast_reg) ?_
    rintro z' ⟨hci, hfr, hd⟩
    exact ⟨by omega, i + 1, hi_lt, [⟨i, hi_lt⟩], none, hci, hfr, hd⟩
  | cons top rest =>
    subst hrem
    have hsp_eq : z.regs w1 = (top :: rest).length := hinv.hsp_reg
    have hsp_pos : 0 < (top :: rest).length := Nat.succ_pos _
    have hsp_le_i : (top :: rest).length ≤ i := hinv.hsp_le
    have hmem_top : z.mem (ctBase + 2 * n + ((top :: rest).length - 1)) = top.val := by
      have h0 := hinv.hstk_mem 0 (by simp); simpa using h0
    have hmem_Ai : z.mem (arrBase + i) = A ⟨i, hi_lt⟩ := by
      rw [hinv.hframe _ (by omega)]; exact harr_mem i hi_lt
    have hmem_At : z.mem (arrBase + top.val) = A top := by
      rw [hinv.hframe _ (by omega)]; exact harr_mem top.val top.isLt
    have hf_sp1 : Fits w ((top :: rest).length - 1) := hfit.of_le (by omega)
    have hf_Stop : Fits w (ctBase + 2 * n + ((top :: rest).length - 1)) := hfit.of_le (by omega)
    have hf_Ai : Fits w (arrBase + i) := hfit.of_le (by omega)
    have hf_At : Fits w (arrBase + top.val) := hfit.of_le (by omega)
    wram_exec [cartesianStepCode, hinv.h0, hinv.h1, hinv.harr, hinv.hS, hinv.hi_reg, hsp_eq,
      hsp_pos, hmem_top, hmem_Ai, hmem_At, hf_sp1, hf_Stop, hf_Ai, hf_At]
    · -- Pop branch: `A ⟨i, hi_lt⟩ < A top`
      refine ⟨i, hi, rest, some top, ?_, fun r hr15 hr18 => by
          simp only [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w1.val)),
            Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w2.val)),
            Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w3.val)),
            Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w4.val)),
            Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w5.val)),
            Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w6.val))],
        by wram_simp [hinv.hi_reg, hsp_eq]; omega⟩
      refine
        { h0 := by wram_simp [hinv.h0]
          h1 := by wram_simp [hinv.h1]
          h2 := by wram_simp [hinv.h2]
          hn := by wram_simp [hinv.hn]
          harr := by wram_simp [hinv.harr]
          hL := by wram_simp [hinv.hL]
          hR := by wram_simp [hinv.hR]
          hS := by wram_simp [hinv.hS]
          hi_reg := by wram_simp [hinv.hi_reg]
          hsp_reg := by wram_simp; simp
          hlast_reg := by wram_simp [optFinVal]
          hsp_le := by simp at hsp_le_i; omega
          hrem_lt := fun u hu => hinv.hrem_lt u (List.mem_cons_of_mem top hu)
          hstk_mem := fun j hj => by
            wram_simp
            have h0 := hinv.hstk_mem (j + 1) (Nat.succ_lt_succ hj)
            rw [show rest.length - 1 - j = (top :: rest).length - 1 - (j + 1) by simp; omega]
            exact h0
          hL_mem := by wram_simp; exact hinv.hL_mem
          hR_mem := by wram_simp; exact hinv.hR_mem
          hpop := fun hlt => by
            have h1 := hinv.hpop hlt
            dsimp only [popWhileGt] at h1
            simpa [hc] using h1
          hdone := fun h => by omega
          hframe := by wram_simp; exact hinv.hframe }
    · -- Push branch: `¬(A ⟨i, hi_lt⟩ < A top)`
      have hstop : popWhileGt A ⟨i, hi_lt⟩ (top :: rest) last = (last, top :: rest) := by
        simp [popWhileGt, hc]
      refine WP.of_spec (cartesianPushCode_spec hfit (z := z) hinv hi_lt hstop rfl
        (fun r hr18 => by
          simp only [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w6.val)),
            Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w5.val)),
            Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w4.val)),
            Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w3.val))])
        (by wram_simp [hinv.hi_reg]) (by wram_simp [hsp_eq]) (by wram_simp [hinv.hlast_reg])) ?_
      rintro z' ⟨hci, hfr, hd⟩
      exact ⟨by omega, i + 1, hi_lt, ⟨i, hi_lt⟩ :: top :: rest, none, hci, hfr, hd⟩

/-- **Linear-time Word-RAM Cartesian tree theorem:** `cartesianBuildCode` constructs the exact
Cartesian tree of `A : Fin n → ℕ` (`1 ≤ n`) in `60 * n + 12` instructions, writing `left` and
`right` child arrays into `[ctBase, ctBase + 2 * n)` and returning `(cartesianTree A hn).root` in
`w0` and `ctBase` in `w1`. -/
theorem cartesianBuildCode_spec {w n arrBase ctBase : ℕ} (A : Fin n → ℕ) (hn : 1 ≤ n)
    (harr_disj : arrBase + n ≤ ctBase) (hfit : Fits w (ctBase + 3 * n))
    {x : Data 28}
    (harr_mem : ∀ u (hu : u < n), x.mem (arrBase + u) = A ⟨u, hu⟩)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hn_reg : x.regs nVerts = n) (hw0 : x.regs w0 = arrBase) (hw1 : x.regs w1 = ctBase) :
    ∃ y, ExecWithin w cartesianBuildCode x y (60 * n + 12) ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs nVerts = n ∧
      y.regs w0 = (cartesianTree A hn).root.val ∧ y.regs w1 = ctBase ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → y.regs r = x.regs r) ∧
      (∀ u : Fin n, y.mem (ctBase + u.val) = optFinVal ((cartesianRun A n le_rfl).left u) ∧
        y.mem (ctBase + n + u.val) = optFinVal ((cartesianRun A n le_rfl).right u)) ∧
      (∀ a, ¬(ctBase ≤ a ∧ a < ctBase + 3 * n) → y.mem a = x.mem a) := by
  have hf_R : Fits w (ctBase + n) := hfit.of_le (by omega)
  have hf_S : Fits w (ctBase + n + n) := hfit.of_le (by omega)
  wram_exec [cartesianBuildCode, h0, h1, h2, hn_reg, hw0, hw1, hf_R, hf_S]
  let I (z : Data 28) : Prop :=
    (∃ i, ∃ (hi : i ≤ n), ∃ rem last, CartBuildInv A arrBase ctBase x.mem i hi rem last z) ∧
    ∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z.regs r = x.regs r
  let meas (z : Data 28) : ℕ := 2 * (n - z.regs w0) + z.regs w1
  let z0 : Data 28 :=
    (((((((x.set padBase arrBase).set blkSize ctBase).set blkSq (ctBase + n)).set
      numBlk (ctBase + n + n)).set w0 0).set w1 0).set w2 n)
  have hinit : I z0 := by
    refine ⟨⟨0, Nat.zero_le n, [], none, ?_⟩, fun r hr15 hr18 => by
      dsimp only [z0]
      simp only [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w2.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w1.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val)),
        Data.set_regs_of_ne (reg_ne_of_ge hr15 (by decide : numBlk.val < 15)),
        Data.set_regs_of_ne (reg_ne_of_ge hr15 (by decide : blkSq.val < 15)),
        Data.set_regs_of_ne (reg_ne_of_ge hr15 (by decide : blkSize.val < 15)),
        Data.set_regs_of_ne (reg_ne_of_ge hr15 (by decide : padBase.val < 15))]⟩
    dsimp only [z0]
    exact
      { h0 := by wram_simp [h0]
        h1 := by wram_simp [h1]
        h2 := by wram_simp [h2]
        hn := by wram_simp [hn_reg]
        harr := by wram_simp
        hL := by wram_simp
        hR := by wram_simp
        hS := by wram_simp; omega
        hi_reg := by wram_simp
        hsp_reg := by wram_simp; rfl
        hlast_reg := by wram_simp [optFinVal]
        hsp_le := Nat.zero_le 0
        hrem_lt := fun _ h => by simp at h
        hstk_mem := fun _ hj => by simp at hj
        hL_mem := fun _ hu => by omega
        hR_mem := fun _ hu => by omega
        hpop := fun _ => rfl
        hdone := fun h => by omega
        hframe := fun _ _ => by wram_simp }
  refine WP.of_spec (ExecWithin.loop_invariant (T := 28) I meas
    (fun s ⟨⟨i, hi, rem, last, hinv⟩, hfr⟩ hc => by
      have hi_lt : i < n := by simpa only [Cond.holds_lt, hinv.hi_reg, hinv.hn] using hc
      obtain ⟨s', i', hi', rem', last', he, hinv', hfr', hdec⟩ :=
        cartesianStepCode_spec harr_disj hfit harr_mem hinv hi_lt
      exact ⟨s', he, ⟨⟨i', hi', rem', last', hinv'⟩,
        fun r hr15 hr18 => (hfr' r hr15 hr18).trans (hfr r hr15 hr18)⟩, hdec⟩)
    hinit) ?_
  rintro y1 ⟨⟨⟨i, hi, rem, last, hinv⟩, hfr⟩, hstop⟩
  have hi_eq : i = n := by
    simp only [Cond.holds_lt, hinv.hi_reg, hinv.hn, not_lt] at hstop; omega
  subst hi_eq
  have hrem_eq : rem = (cartesianRun A i le_rfl).stack := hinv.hdone rfl
  have hne : rem ≠ [] := by rw [hrem_eq]; exact (cartesianInv_run A i le_rfl).stack_ne hn
  have hrt_mem : y1.mem (ctBase + 2 * i) = (cartesianTree A hn).root.val := by
    have h0 := hinv.hstk_mem (rem.length - 1) (Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos)
    rw [Nat.sub_self, Nat.add_zero] at h0
    rw [h0]
    have hlast : rem[rem.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos) =
        rem.getLast hne := (List.getLast_eq_getElem hne).symm
    rw [hlast]
    unfold cartesianTree; dsimp only
    congr 1; simp [hrem_eq]
  wram_exec [hinv.hS, hinv.hL, hrt_mem]
  have hmeas_z0 : meas z0 = 2 * i := by dsimp only [meas, z0]; wram_simp
  refine ⟨by
      change 1 + 1 + (meas z0 * (28 + 2) + 2) + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≤ 60 * i + 12
      rw [hmeas_z0]; omega,
    by wram_simp [hinv.h0], by wram_simp [hinv.h1], by wram_simp [hinv.h2],
    by wram_simp [hinv.hn], by wram_simp, by wram_simp,
    fun r hr15 hr18 => by
      simp only [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val)),
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w1.val))]
      exact hfr r hr15 hr18,
    fun u => by wram_simp; exact ⟨hinv.hL_mem u.val u.isLt, hinv.hR_mem u.val u.isLt⟩,
    by wram_simp; exact hinv.hframe⟩

/-- One step of `cartesianToCSRCode`: emits `offset[u]` and appends `left[u]` / `right[u]`
(when `< n`) to `flatChildren`. -/
private def cartesianToCSRStepCode : Code .standard 28 := ram[
  w4 ← numBlk + w0;
  *w4 ← w1;
  w4 ← blkSize + w0;
  w4 ← *w4;
  if w4 < nVerts then [
    w5 ← padBase + w1;
    *w5 ← w4;
    w1 ← w1 + one
  ] else [
    w4 ← w4
  ];
  w4 ← blkSq + w0;
  w4 ← *w4;
  if w4 < nVerts then [
    w5 ← padBase + w1;
    *w5 ← w4;
    w1 ← w1 + one
  ] else [
    w4 ← w4
  ];
  w0 ← w0 + one ]

/-- Linear-time converter from `(left, right)` Cartesian tree arrays at `ctBase` to CSR `(offset,
flatChildren)` at `offBase = ctBase + 3 * n` and `childBase = ctBase + 4 * n + 1`. -/
def cartesianToCSRCode : Code .standard 28 := ram[
  blkSize ← w0;
  blkSq ← w0 + nVerts;
  numBlk ← blkSq + nVerts;
  numBlk ← numBlk + nVerts;
  padBase ← numBlk + nVerts;
  padBase ← padBase + one;
  w0 ← zero;
  w1 ← zero;
  while w0 < nVerts do [
    ⟪cartesianToCSRStepCode⟫
  ];
  w4 ← numBlk + nVerts;
  *w4 ← w1 ]

/-- `cartesianToCSRCode` never reads physical word width. -/
theorem cartesianToCSRCode_not_readsWidth : ¬cartesianToCSRCode.ReadsWidth := by decide

/-- `cartesianToCSRCode` is deterministic (`rand`-free). -/
theorem cartesianToCSRCode_isRandFree : cartesianToCSRCode.IsRandFree := by decide

/-- Helper: `cartesianTree` child list equals `(st.left u).toList ++ (st.right u).toList`. -/
private theorem cartesianTree_children_eq {n : ℕ} (A : Fin n → ℕ) (hn : 0 < n) (u : Fin n) :
    (cartesianTree A hn).children u =
      ((cartesianRun A n le_rfl).left u).toList ++ ((cartesianRun A n le_rfl).right u).toList :=
  rfl

/-- **Linear-time Word-RAM Cartesian-to-CSR theorem:** `cartesianToCSRCode` converts the `(left,
right)` arrays at `[ctBase, ctBase + 2 * n)` into the exact CSR arrays `(childOffset, flatChildren)`
of `cartesianTree A hn` at `[ctBase + 3 * n, ctBase + 5 * n)` in `22 * n + 12` instructions. -/
theorem cartesianToCSRCode_spec {w n ctBase : ℕ} (A : Fin n → ℕ) (hn : 1 ≤ n)
    (hfit : Fits w (ctBase + 5 * n)) {x : Data 28}
    (hLR : ∀ u : Fin n, x.mem (ctBase + u.val) = optFinVal ((cartesianRun A n le_rfl).left u) ∧
      x.mem (ctBase + n + u.val) = optFinVal ((cartesianRun A n le_rfl).right u))
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hn_reg : x.regs nVerts = n) (hw0 : x.regs w0 = ctBase) :
    ∃ y, ExecWithin w cartesianToCSRCode x y (22 * n + 12) ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs nVerts = n ∧
      (∀ r : Fin 28, 12 ≤ r.val → r.val < 18 → y.regs r = x.regs r) ∧
      (∀ u ≤ n, y.mem (ctBase + 3 * n + u) = (cartesianTree A hn).childOffset u) ∧
      (∀ e (he : e < n - 1), y.mem (ctBase + 4 * n + 1 + e) =
        ((cartesianTree A hn).flatChildren[e]'(by
          rw [RootedTree.length_flatChildren]; exact he)).val) ∧
      (∀ a, ¬(ctBase + 3 * n ≤ a ∧ a < ctBase + 5 * n) → y.mem a = x.mem a) := by
  set T := cartesianTree A hn
  set st := cartesianRun A n le_rfl
  set offB := ctBase + 3 * n
  set chB := ctBase + 4 * n + 1
  have hf1 : Fits w (ctBase + n) := hfit.of_le (by omega)
  have hf2 : Fits w (ctBase + n + n) := hfit.of_le (by omega)
  have hf3 : Fits w (ctBase + n + n + n) := hfit.of_le (by omega)
  have hf4 : Fits w (ctBase + n + n + n + n) := hfit.of_le (by omega)
  have hf5 : Fits w (ctBase + n + n + n + n + 1) := hfit.of_le (by omega)
  wram_exec [cartesianToCSRCode, h0, h1, hn_reg, hw0, hf1, hf2, hf3, hf4, hf5]
  let P (u : ℕ) (z : Data 28) : Prop :=
    u ≤ n ∧
    z.regs zero = 0 ∧ z.regs one = 1 ∧ z.regs two = 2 ∧ z.regs nVerts = n ∧
    z.regs blkSize = ctBase ∧ z.regs blkSq = ctBase + n ∧
    z.regs numBlk = offB ∧ z.regs padBase = chB ∧
    z.regs w1 = T.childOffset u ∧
    (∀ r : Fin 28, 12 ≤ r.val → r.val < 18 → z.regs r = x.regs r) ∧
    (∀ k < u, z.mem (offB + k) = T.childOffset k) ∧
    (∀ e (he : e < n - 1), e < T.childOffset u → z.mem (chB + e) =
      (T.flatChildren[e]'(by rw [T.length_flatChildren]; exact he)).val) ∧
    (∀ a, ¬(offB ≤ a ∧ a < ctBase + 5 * n) → z.mem a = x.mem a)
  refine WP.of_spec (ExecWithin.loop_count (T := 20) (N := n) (index := w0) (limit := nVerts) P
    (fun z hz => hz.2.2.2.2.1)
    (fun z ⟨hu_le, hz0, hz1, hz2, hzn, hzL, hzR, hzO, hzC, hze, hzfr, hzoff, hzch, hzout⟩
        hu_lt => by
      have hoff_succ : T.childOffset (z.regs w0 + 1) =
          T.childOffset (z.regs w0) + (T.children ⟨z.regs w0, hu_lt⟩).length :=
        T.childOffset_succ hu_lt
      have hoff_u1_le : T.childOffset (z.regs w0 + 1) ≤ n - 1 := by
        rw [← T.childOffset_n]; exact T.childOffset_mono hu_lt
      have hL_eq : z.mem (ctBase + z.regs w0) = optFinVal (st.left ⟨z.regs w0, hu_lt⟩) := by
        rw [hzout _ (by omega)]; exact (hLR ⟨z.regs w0, hu_lt⟩).1
      have hR_eq : z.mem (ctBase + n + z.regs w0) = optFinVal (st.right ⟨z.regs w0, hu_lt⟩) := by
        rw [hzout _ (by omega)]; exact (hLR ⟨z.regs w0, hu_lt⟩).2
      have hch_eq : T.children ⟨z.regs w0, hu_lt⟩ = (st.left ⟨z.regs w0, hu_lt⟩).toList ++
          (st.right ⟨z.regs w0, hu_lt⟩).toList := cartesianTree_children_eq A hn ⟨z.regs w0, hu_lt⟩
      have hf_ou : Fits w (offB + z.regs w0) := hfit.of_le (by omega)
      have hf_Lu : Fits w (ctBase + z.regs w0) := hfit.of_le (by omega)
      have hf_Ru : Fits w (ctBase + n + z.regs w0) := hfit.of_le (by omega)
      have hf_u1 : Fits w (z.regs w0 + 1) := hfit.of_le (by omega)
      cases hstL : st.left ⟨z.regs w0, hu_lt⟩ <;> cases hstR : st.right ⟨z.regs w0, hu_lt⟩
      · -- none, none
        have hch_nil : (T.children ⟨z.regs w0, hu_lt⟩).length = 0 := by simp [hch_eq, hstL, hstR]
        have hL_u : z.mem (ctBase + z.regs w0) = n := by rw [hL_eq, hstL, optFinVal]
        have hR_u : z.mem (ctBase + n + z.regs w0) = n := by rw [hR_eq, hstR, optFinVal]
        wram_exec [cartesianToCSRStepCode, hz1, hzn, hzL, hzR, hzO, hze, hL_u, hR_u,
          hf_ou, hf_Lu, hf_Ru, hf_u1]
        refine ⟨⟨by omega, by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz2],
          by wram_simp [hzn], by wram_simp [hzL], by wram_simp [hzR], by wram_simp [hzO],
          by wram_simp [hzC], by wram_simp [hze, hoff_succ, hch_nil],
          fun r hr12 hr18 => by
            simp only [Data.write_regs,
              Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val)),
              Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w4.val))]
            exact hzfr r hr12 hr18,
          fun k hk => by
            by_cases hku : k = z.regs w0
            · subst hku; wram_simp
            · wram_simp [show offB + k ≠ offB + z.regs w0 by omega]; exact hzoff k (by omega),
          fun e he he_lt => by
            have he' : e < T.childOffset (z.regs w0) := by omega
            wram_simp [show chB + e ≠ offB + z.regs w0 by omega]; exact hzch e he he',
          fun a ha => by
            wram_simp [show a ≠ offB + z.regs w0 by omega]; exact hzout a ha⟩, by wram_simp⟩
      · -- none, some r
        rename_i rc
        have hch_len : (T.children ⟨z.regs w0, hu_lt⟩).length = 1 := by simp [hch_eq, hstL, hstR]
        have hflat0 := T.flatChildren_getElem ⟨z.regs w0, hu_lt⟩ (by omega : 0 < _)
        have hflat0_val : (T.flatChildren[T.childOffset (z.regs w0)]'hflat0.1).val = rc.val := by
          have := hflat0.2
          simp only [hch_eq, hstL, hstR, Option.toList_none, Option.toList_some, List.nil_append,
            List.getElem_cons_zero] at this
          exact congrArg Fin.val this
        have hL_u : z.mem (ctBase + z.regs w0) = n := by rw [hL_eq, hstL, optFinVal]
        have hR_u : z.mem (ctBase + n + z.regs w0) = rc.val := by rw [hR_eq, hstR, optFinVal]
        have hf_ce : Fits w (chB + T.childOffset (z.regs w0)) := hfit.of_le (by omega)
        have hf_e1 : Fits w (T.childOffset (z.regs w0) + 1) := hfit.of_le (by omega)
        wram_exec [cartesianToCSRStepCode, hz1, hzn, hzL, hzR, hzO, hzC, hze, hL_u, hR_u,
          rc.isLt, hf_ou, hf_Lu, hf_Ru, hf_u1, hf_ce, hf_e1]
        refine ⟨⟨by omega, by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz2],
          by wram_simp [hzn], by wram_simp [hzL], by wram_simp [hzR], by wram_simp [hzO],
          by wram_simp [hzC], by wram_simp [hoff_succ, hch_len],
          fun r hr12 hr18 => by
            simp only [Data.write_regs,
              Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val)),
              Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w1.val)),
              Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w4.val)),
              Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w5.val))]
            exact hzfr r hr12 hr18,
          fun k hk => by
            by_cases hku : k = z.regs w0
            · subst hku
              wram_simp [show offB + z.regs w0 ≠ chB + T.childOffset (z.regs w0) by omega]
            · wram_simp [show offB + k ≠ chB + T.childOffset (z.regs w0) by omega,
                show offB + k ≠ offB + z.regs w0 by omega]
              exact hzoff k (by omega),
          fun e he he_lt => by
            by_cases heo : e = T.childOffset (z.regs w0)
            · subst heo; wram_simp [hflat0_val]
            · wram_simp [show chB + e ≠ chB + T.childOffset (z.regs w0) by omega,
                show chB + e ≠ offB + z.regs w0 by omega]
              exact hzch e he (by omega),
          fun a ha => by
            wram_simp [show a ≠ chB + T.childOffset (z.regs w0) by omega,
              show a ≠ offB + z.regs w0 by omega]
            exact hzout a ha⟩, by wram_simp⟩
      · -- some l, none
        rename_i lc
        have hch_len : (T.children ⟨z.regs w0, hu_lt⟩).length = 1 := by simp [hch_eq, hstL, hstR]
        have hflat0 := T.flatChildren_getElem ⟨z.regs w0, hu_lt⟩ (by omega : 0 < _)
        have hflat0_val : (T.flatChildren[T.childOffset (z.regs w0)]'hflat0.1).val = lc.val := by
          have := hflat0.2
          simp only [hch_eq, hstL, hstR, Option.toList_none, Option.toList_some, List.append_nil,
            List.getElem_cons_zero] at this
          exact congrArg Fin.val this
        have hL_u : z.mem (ctBase + z.regs w0) = lc.val := by rw [hL_eq, hstL, optFinVal]
        have hR_u : z.mem (ctBase + n + z.regs w0) = n := by rw [hR_eq, hstR, optFinVal]
        have hf_ce : Fits w (chB + T.childOffset (z.regs w0)) := hfit.of_le (by omega)
        have hf_e1 : Fits w (T.childOffset (z.regs w0) + 1) := hfit.of_le (by omega)
        wram_exec [cartesianToCSRStepCode, hz1, hzn, hzL, hzR, hzO, hzC, hze, hL_u, hR_u,
          lc.isLt, hf_ou, hf_Lu, hf_Ru, hf_u1, hf_ce, hf_e1]
        refine ⟨⟨by omega, by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz2],
          by wram_simp [hzn], by wram_simp [hzL], by wram_simp [hzR], by wram_simp [hzO],
          by wram_simp [hzC], by wram_simp [hoff_succ, hch_len],
          fun r hr12 hr18 => by
            simp only [Data.write_regs,
              Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val)),
              Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w1.val)),
              Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w4.val)),
              Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w5.val))]
            exact hzfr r hr12 hr18,
          fun k hk => by
            by_cases hku : k = z.regs w0
            · subst hku
              wram_simp [show offB + z.regs w0 ≠ chB + T.childOffset (z.regs w0) by omega]
            · wram_simp [show offB + k ≠ chB + T.childOffset (z.regs w0) by omega,
                show offB + k ≠ offB + z.regs w0 by omega]
              exact hzoff k (by omega),
          fun e he he_lt => by
            by_cases heo : e = T.childOffset (z.regs w0)
            · subst heo; wram_simp [hflat0_val]
            · wram_simp [show chB + e ≠ chB + T.childOffset (z.regs w0) by omega,
                show chB + e ≠ offB + z.regs w0 by omega]
              exact hzch e he (by omega),
          fun a ha => by
            wram_simp [show a ≠ chB + T.childOffset (z.regs w0) by omega,
              show a ≠ offB + z.regs w0 by omega]
            exact hzout a ha⟩, by wram_simp⟩
      · -- some l, some r
        rename_i lc rc
        have hch_len : (T.children ⟨z.regs w0, hu_lt⟩).length = 2 := by simp [hch_eq, hstL, hstR]
        have hflat0 := T.flatChildren_getElem ⟨z.regs w0, hu_lt⟩ (by omega : 0 < _)
        have hflat0_val : (T.flatChildren[T.childOffset (z.regs w0)]'hflat0.1).val = lc.val := by
          have := hflat0.2
          simp only [hch_eq, hstL, hstR, Option.toList_some, List.cons_append, List.nil_append,
            List.getElem_cons_zero] at this
          exact congrArg Fin.val this
        have hflat1 := T.flatChildren_getElem ⟨z.regs w0, hu_lt⟩ (by omega : 1 < _)
        have hflat1_val : (T.flatChildren[T.childOffset (z.regs w0) + 1]'hflat1.1).val =
            rc.val := by
          have := hflat1.2
          simp only [hch_eq, hstL, hstR, Option.toList_some, List.cons_append, List.nil_append,
            List.getElem_cons_succ, List.getElem_cons_zero] at this
          exact congrArg Fin.val this
        have hL_u : z.mem (ctBase + z.regs w0) = lc.val := by rw [hL_eq, hstL, optFinVal]
        have hR_u : z.mem (ctBase + n + z.regs w0) = rc.val := by rw [hR_eq, hstR, optFinVal]
        have hf_ce : Fits w (chB + T.childOffset (z.regs w0)) := hfit.of_le (by omega)
        have hf_e1 : Fits w (T.childOffset (z.regs w0) + 1) := hfit.of_le (by omega)
        have hf_ce1 : Fits w (chB + (T.childOffset (z.regs w0) + 1)) := hfit.of_le (by omega)
        have hf_e2 : Fits w (T.childOffset (z.regs w0) + 1 + 1) := hfit.of_le (by omega)
        wram_exec [cartesianToCSRStepCode, hz1, hzn, hzL, hzR, hzO, hzC, hze, hL_u, hR_u,
          lc.isLt, rc.isLt, hf_ou, hf_Lu, hf_Ru, hf_u1, hf_ce, hf_e1, hf_ce1, hf_e2]
        refine ⟨⟨by omega, by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz2],
          by wram_simp [hzn], by wram_simp [hzL], by wram_simp [hzR], by wram_simp [hzO],
          by wram_simp [hzC], by wram_simp [hoff_succ, hch_len],
          fun r hr12 hr18 => by
            simp only [Data.write_regs,
              Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val)),
              Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w1.val)),
              Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w4.val)),
              Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w5.val))]
            exact hzfr r hr12 hr18,
          fun k hk => by
            by_cases hku : k = z.regs w0
            · subst hku
              wram_simp [show offB + z.regs w0 ≠ chB + (T.childOffset (z.regs w0) + 1) by omega,
                show offB + z.regs w0 ≠ chB + T.childOffset (z.regs w0) by omega]
            · wram_simp [show offB + k ≠ chB + (T.childOffset (z.regs w0) + 1) by omega,
                show offB + k ≠ chB + T.childOffset (z.regs w0) by omega,
                show offB + k ≠ offB + z.regs w0 by omega]
              exact hzoff k (by omega),
          fun e he he_lt => by
            by_cases he1 : e = T.childOffset (z.regs w0) + 1
            · subst he1; wram_simp [hflat1_val]
            · by_cases he0 : e = T.childOffset (z.regs w0)
              · subst he0
                wram_simp [show chB + T.childOffset (z.regs w0) ≠
                    chB + (T.childOffset (z.regs w0) + 1) by omega, hflat0_val]
              · wram_simp [show chB + e ≠ chB + (T.childOffset (z.regs w0) + 1) by omega,
                  show chB + e ≠ chB + T.childOffset (z.regs w0) by omega,
                  show chB + e ≠ offB + z.regs w0 by omega]
                exact hzch e he (by omega),
          fun a ha => by
            wram_simp [show a ≠ chB + (T.childOffset (z.regs w0) + 1) by omega,
              show a ≠ chB + T.childOffset (z.regs w0) by omega,
              show a ≠ offB + z.regs w0 by omega]
            exact hzout a ha⟩, by wram_simp⟩)
    (by wram_simp; exact Nat.zero_le n)
    ⟨by wram_simp; exact Nat.zero_le n, by wram_simp [h0], by wram_simp [h1], by wram_simp [h2],
     by wram_simp [hn_reg], by wram_simp, by wram_simp, by wram_simp; omega, by wram_simp; omega,
     by wram_simp [RootedTree.childOffset]; simp,
     fun r hr12 hr18 => by
       simp only [Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w1.val)),
         Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w0.val)),
         Data.set_regs_of_ne (reg_ne_of_ge hr12 (by decide : padBase.val < 12)),
         Data.set_regs_of_ne (reg_ne_of_ge hr12 (by decide : numBlk.val < 12)),
         Data.set_regs_of_ne (reg_ne_of_ge hr12 (by decide : blkSq.val < 12)),
         Data.set_regs_of_ne (reg_ne_of_ge hr12 (by decide : blkSize.val < 12))],
     fun _ hk => by wram_simp at hk,
     fun _ _ he => by wram_simp at he; simp [RootedTree.childOffset] at he,
     fun _ _ => by wram_simp⟩) ?_
  rintro y1 ⟨⟨_, hy0, hy1, hy2, hyn, _, _, hyO, _, hye, hyfr, hyoff, hych, hyout⟩, _⟩
  have hf_on : Fits w (offB + n) := hfit.of_le (by omega)
  wram_exec [hyn, hyO, hye, hf_on]
  refine ⟨by wram_simp [hy0], by wram_simp [hy1], by wram_simp [hy2], by wram_simp [hyn],
    fun r hr12 hr18 => by
      simp only [Data.write_regs,
        Data.set_regs_of_ne (reg_ne_work hr18 (by decide : 18 ≤ w4.val))]
      exact hyfr r hr12 hr18,
    fun u hu => by
      by_cases hun : u = n
      · subst hun; wram_simp; rfl
      · wram_simp [show offB + u ≠ offB + n by omega]; exact hyoff u (by omega),
    fun e he => by
      wram_simp [show chB + e ≠ offB + n by omega]
      exact hych e he (by rw [T.childOffset_n]; exact he),
    fun a ha => by
      wram_simp [show a ≠ offB + n by omega]; exact hyout a ha⟩

/-- Batch general-array RMQ input instance: an arbitrary array `arr : Fin n → ℕ` (`0 < n`) and a
list of valid query ranges `(l, r)` with `l ≤ r`. -/
structure RMQInput where
  /-- Array length (`0 < n`). -/
  n : ℕ
  /-- Positivity proof (`0 < n`). -/
  n_pos : 0 < n
  /-- Arbitrary natural-number array `A : Fin n → ℕ`. -/
  arr : Fin n → ℕ
  /-- Query ranges `(l, r)` with `l ≤ r`. -/
  queries : List (Fin n × Fin n)
  /-- Every query satisfies `l ≤ r`. -/
  queries_le : ∀ p ∈ queries, p.1.val ≤ p.2.val

/-- Canonical Word-RAM input tape encoding for general array RMQ:
`[n, q, A[0], ..., A[n-1], l_0, r_0, ..., l_{q-1}, r_{q-1}]`. -/
@[expose] def encodeRMQInput (inp : RMQInput) : List ℕ :=
  [inp.n, inp.queries.length] ++ (List.finRange inp.n).map inp.arr ++
    inp.queries.flatMap (fun p => [p.1.val, p.2.val])

/-- Exact RMQ answer list computed via LCA on the Cartesian tree of `inp.arr`. -/
@[expose] def rmqBatchAnswers (inp : RMQInput) : List ℕ :=
  inp.queries.map (fun p => ((cartesianTree inp.arr inp.n_pos).lca p.1 p.2).val)

/-- Length of `rmqBatchAnswers inp` equals `inp.queries.length`. -/
theorem length_rmqBatchAnswers (inp : RMQInput) :
    (rmqBatchAnswers inp).length = inp.queries.length := by
  simp [rmqBatchAnswers]

/-- Every decoded answer of `rmqBatchAnswers inp` is `some k` where `k` is an exact RMQ minimum
index on `inp.arr`. -/
theorem decodeAnswer_rmqBatch (inp : RMQInput) {j : ℕ} (hj : j < inp.queries.length) :
    ∃ k, decodeAnswer (rmqBatchAnswers inp) j = some k ∧
      IsRMQ (fun m => if hm : m < inp.n then inp.arr ⟨m, hm⟩ else 0)
        inp.queries[j].1.val inp.queries[j].2.val k := by
  refine ⟨((cartesianTree inp.arr inp.n_pos).lca inp.queries[j].1 inp.queries[j].2).val,
    by simp [decodeAnswer, rmqBatchAnswers, hj], ?_⟩
  have hle : inp.queries[j].1.val ≤ inp.queries[j].2.val :=
    inp.queries_le _ (List.getElem_mem hj)
  have hrmq := isRMQ_lca_cartesianTree inp.arr inp.n_pos hle inp.queries[j].2.isLt
  refine ⟨hrmq.1, hrmq.2.1, fun k hlk hkr => ?_⟩
  have hkn : k < inp.n := lt_of_le_of_lt hkr inp.queries[j].2.isLt
  have hln : ((cartesianTree inp.arr inp.n_pos).lca inp.queries[j].1 inp.queries[j].2).val <
      inp.n := Fin.isLt _
  simpa [hln, hkn] using hrmq.2.2 k hlk hkr

/-- Initial tape layout lemma for `Data.init (encodeRMQInput inp)`. -/
private theorem init_rmq_mem (inp : RMQInput) :
    let d : Data 28 := Data.init (encodeRMQInput inp)
    d.mem 1 = inp.n ∧ d.mem 2 = inp.queries.length ∧
    (∀ u (hu : u < inp.n), d.mem (3 + u) = inp.arr ⟨u, hu⟩) ∧
    (∀ j (hj : j < inp.queries.length),
      d.mem (3 + inp.n + 2 * j) = inp.queries[j].1.val ∧
      d.mem (3 + inp.n + 2 * j + 1) = inp.queries[j].2.val) := by
  have hget_pair : ∀ (qs : List (Fin inp.n × Fin inp.n)) (j : ℕ) (hj : j < qs.length),
      (qs.flatMap fun p => [p.1.val, p.2.val]).getD (2 * j) 0 = qs[j].1.val ∧
      (qs.flatMap fun p => [p.1.val, p.2.val]).getD (2 * j + 1) 0 = qs[j].2.val := by
    intro qs
    induction qs with
    | nil => intro _ hj; simp at hj
    | cons a tl ih =>
      intro j hj
      cases j with
      | zero => simp
      | succ j =>
        simpa [Nat.mul_add, Nat.add_assoc] using ih j (by simpa using hj)
  refine ⟨by simp [encodeRMQInput], by simp [encodeRMQInput], fun u hu => ?_, fun j hj => ?_⟩
  · have h1 : (Data.init (encodeRMQInput inp) : Data 28).mem (3 + u) =
        (encodeRMQInput inp).getD (2 + u) 0 := by
      rw [show 3 + u = (2 + u) + 1 by omega, Data.init_mem_succ]
    rw [h1, encodeRMQInput, List.append_assoc, List.cons_append, List.cons_append, List.nil_append,
      show 2 + u = u + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
      List.getD_append _ _ _ _ (by simp [hu]),
      List.getD_eq_getElem _ _ (by simp [hu])]
    simp
  · constructor
    · have h1 : (Data.init (encodeRMQInput inp) : Data 28).mem (3 + inp.n + 2 * j) =
          (encodeRMQInput inp).getD (2 + inp.n + 2 * j) 0 := by
        rw [show 3 + inp.n + 2 * j = (2 + inp.n + 2 * j) + 1 by omega, Data.init_mem_succ]
      rw [h1, encodeRMQInput, List.append_assoc, List.cons_append, List.cons_append,
        List.nil_append, show 2 + inp.n + 2 * j = (inp.n + 2 * j) + 1 + 1 by omega,
        List.getD_cons_succ, List.getD_cons_succ,
        List.getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel_left]
      exact (hget_pair inp.queries j hj).1
    · have h1 : (Data.init (encodeRMQInput inp) : Data 28).mem (3 + inp.n + 2 * j + 1) =
          (encodeRMQInput inp).getD (2 + inp.n + 2 * j + 1) 0 := by
        rw [show 3 + inp.n + 2 * j + 1 = (2 + inp.n + 2 * j + 1) + 1 by omega, Data.init_mem_succ]
      rw [h1, encodeRMQInput, List.append_assoc, List.cons_append, List.cons_append,
        List.nil_append, show 2 + inp.n + 2 * j + 1 = (inp.n + (2 * j + 1)) + 1 + 1 by omega,
        List.getD_cons_succ, List.getD_cons_succ,
        List.getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel_left]
      exact (hget_pair inp.queries j hj).2

/-- First half of `rmqCode`: reads header, builds the Cartesian tree, converts to CSR, and
computes its Euler tour in `O(n)` time. -/
private def rmqBuildTourCode : Code .standard 28 := ram[
  zero ← #0;
  one ← #1;
  two ← #2;
  nVerts ← *one;
  qCount ← *two;
  w4 ← #3;
  qBase ← w4 + nVerts;
  w1 ← two * qCount;
  w1 ← qBase + w1;
  w0 ← w4;
  ⟪cartesianBuildCode⟫;
  tourBase ← w0;
  w0 ← w1;
  firstBase ← w1;
  ⟪cartesianToCSRCode⟫;
  w0 ← tourBase;
  w1 ← firstBase + nVerts;
  w1 ← w1 + nVerts;
  w1 ← w1 + nVerts;
  w2 ← w1 + nVerts;
  w2 ← w2 + one;
  w3 ← w2 + nVerts;
  w3 ← w3 - one;
  ⟪eulerTourCode⟫ ]

/-- **Complete Farach-Colton–Bender `⟨O(n), O(1)⟩` Word-RAM RMQ program code:** builds the
Cartesian tree in `O(n)`, converts to CSR in `O(n)`, computes its Euler tour in `O(n)`, builds the
Four-Russians `±1` RMQ index in `O(n)`, and answers every RMQ query in `O(1)` worst-case time. -/
def rmqCode : Code .standard 28 := .seq rmqBuildTourCode lcaIndexAndQueryCode

/-- Compiled canonical Word-RAM `Program` for general array RMQ (`O(n)` build + `O(1)`/query). -/
def rmqProgram : Program .standard 28 := rmqCode.program out

/-- `rmqCode` never reads physical word width. -/
theorem rmqCode_not_readsWidth : ¬rmqCode.ReadsWidth := by decide

/-- `rmqCode` is deterministic (`rand`-free). -/
theorem rmqCode_isRandFree : rmqCode.IsRandFree := by decide

/-- `rmqProgram` never reads physical word width. -/
theorem rmqProgram_not_readsWidth : ¬rmqProgram.ReadsWidth :=
  Code.not_readsWidth_program rmqCode_not_readsWidth out

/-- `rmqProgram` is deterministic (`rand`-free). -/
theorem rmqProgram_isRandFree : rmqProgram.IsRandFree :=
  Code.isRandFree_program.mpr rmqCode_isRandFree

/-- Execution certificate for `rmqBuildTourCode`: builds the Cartesian tree, CSR arrays, and Euler
tour of `inp.arr` in `146 * n + 69` instructions. -/
private theorem rmqBuildTourCode_spec {w : ℕ} (inp : RMQInput)
    (hw : Fits w (38 * inp.n + 3 * inp.queries.length + 16)) :
    let n := inp.n
    let q := inp.queries.length
    let T := cartesianTree inp.arr inp.n_pos
    let etBase := 3 + n + 2 * q + 5 * n
    ∃ y, ExecWithin w rmqBuildTourCode (Data.init (encodeRMQInput inp)) y (146 * n + 69) ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs nVerts = n ∧
      y.regs mLen = 2 * n - 1 ∧ y.regs tourBase = etBase + 2 * n ∧
      y.regs firstBase = etBase + 6 * n - 2 ∧ y.regs qBase = 3 + n ∧ y.regs qCount = q ∧
      (∀ i (hi : i < 2 * n - 1),
        y.mem (etBase + 2 * n + i) = (T.eulerTour[i]'(by rw [T.length_eulerTour]; exact hi)).val ∧
        y.mem (etBase + 4 * n - 1 + i) = T.eulerDepth i) ∧
      (∀ v : Fin n, y.mem (etBase + 6 * n - 2 + v.val) = T.firstOcc v) ∧
      (∀ j (hj : j < q),
        y.mem (3 + n + 2 * j) = inp.queries[j].1.val ∧
        y.mem (3 + n + 2 * j + 1) = inp.queries[j].2.val) := by
  set n := inp.n
  set q := inp.queries.length
  set T := cartesianTree inp.arr inp.n_pos
  set ctBase := 3 + n + 2 * q
  set etBase := ctBase + 5 * n
  have hn : 1 ≤ n := inp.n_pos
  obtain ⟨hn1, hq2, harr_m, hq_m⟩ := init_rmq_mem inp
  have hf3 : Fits w 3 := hw.of_le (by omega)
  have hf_qb : Fits w (3 + n) := hw.of_le (by omega)
  have hf_2q : Fits w (2 * q) := hw.of_le (by omega)
  have hf_ct : Fits w ctBase := hw.of_le (by omega)
  wram_exec [rmqBuildTourCode, hn1, hq2, hf3, hf_qb, hf_2q, hf_ct]
  refine WP.of_spec (cartesianBuildCode_spec inp.arr hn (arrBase := 3) (ctBase := ctBase)
    (by omega) (hw.of_le (by omega)) harr_m (by wram_simp) (by wram_simp) (by wram_simp)
    (by wram_simp) (by wram_simp) (by wram_simp; rfl)) ?_
  rintro y1 ⟨hy1_0, hy1_1, hy1_2, hy1_n, hy1_rt, hy1_ct, hy1_hi, hy1_LR, hy1_frame⟩
  have hy1_qb : y1.regs qBase = 3 + n :=
    (hy1_hi qBase (by decide) (by decide)).trans (by wram_simp; rfl)
  have hy1_qc : y1.regs qCount = q :=
    (hy1_hi qCount (by decide) (by decide)).trans (by wram_simp; rfl)
  wram_exec [hy1_rt, hy1_ct]
  refine WP.of_spec (cartesianToCSRCode_spec inp.arr hn (ctBase := ctBase) (hw.of_le (by omega))
    hy1_LR (by wram_simp [hy1_0]) (by wram_simp [hy1_1]) (by wram_simp [hy1_2])
    (by wram_simp [hy1_n]) (by wram_simp)) ?_
  rintro y2 ⟨hy2_0, hy2_1, hy2_2, hy2_n, hy2_hi, hy2_off, hy2_ch, hy2_frame⟩
  have hy2_rt : y2.regs tourBase = T.root.val :=
    (hy2_hi tourBase (by decide) (by decide)).trans (by wram_simp; rfl)
  have hy2_ct : y2.regs firstBase = ctBase :=
    (hy2_hi firstBase (by decide) (by decide)).trans (by wram_simp)
  have hy2_qb : y2.regs qBase = 3 + n :=
    (hy2_hi qBase (by decide) (by decide)).trans (by wram_simp [hy1_qb])
  have hy2_qc : y2.regs qCount = q :=
    (hy2_hi qCount (by decide) (by decide)).trans (by wram_simp [hy1_qc])
  have hf_c1 : Fits w (ctBase + n) := hw.of_le (by omega)
  have hf_c2 : Fits w (ctBase + n + n) := hw.of_le (by omega)
  have hf_c3 : Fits w (ctBase + n + n + n) := hw.of_le (by omega)
  have hf_c4 : Fits w (ctBase + n + n + n + n) := hw.of_le (by omega)
  have hf_c41 : Fits w (ctBase + n + n + n + n + 1) := hw.of_le (by omega)
  have hf_c51 : Fits w (ctBase + n + n + n + n + 1 + n) := hw.of_le (by omega)
  have hf_c5 : Fits w (ctBase + n + n + n + n + 1 + n - 1) := hw.of_le (by omega)
  wram_exec [hy2_1, hy2_n, hy2_rt, hy2_ct, hf_c1, hf_c2, hf_c3, hf_c4, hf_c41, hf_c51, hf_c5]
  refine WP.of_spec (eulerTourCode_spec T (offBase := ctBase + 3 * n)
    (childBase := ctBase + 4 * n + 1) (etBase := etBase) hn (by omega) (by omega)
    (hw.of_le (by omega)) hy2_off hy2_ch (by wram_simp [hy2_0]) (by wram_simp [hy2_1])
    (by wram_simp [hy2_2]) (by wram_simp [hy2_n]) (by wram_simp)
    (by wram_simp; omega) (by wram_simp; omega) (by wram_simp; omega)) ?_
  rintro y3 ⟨hy3_0, hy3_1, hy3_2, hy3_n, hy3_m, hy3_tb, hy3_fb, hy3_hi, hy3_tour, hy3_first,
    hy3_frame⟩
  refine ⟨by omega, hy3_0, hy3_1, hy3_2, hy3_n, hy3_m, hy3_tb, hy3_fb,
    (hy3_hi qBase (by decide) (by decide)).trans (by wram_simp [hy2_qb]; rfl),
    (hy3_hi qCount (by decide) (by decide)).trans (by wram_simp [hy2_qc]; rfl),
    hy3_tour, hy3_first, fun j hj => by
      rw [hy3_frame _ (by omega), hy3_frame _ (by omega)]
      simp only [Data.set_mem]
      rw [hy2_frame _ (by omega), hy2_frame _ (by omega)]
      simp only [Data.set_mem]
      rw [hy1_frame _ (by omega), hy1_frame _ (by omega)]
      exact hq_m j hj⟩

/-- End-to-end execution theorem for `rmqCode`: computes `rmqBatchAnswers inp` in
`640 * n + 87 * q + 141` instructions (`O(n + q)` time, `O(n + q)` space). -/
theorem rmqCode_exec {w : ℕ} (inp : RMQInput)
    (hw : Fits w (38 * inp.n + 3 * inp.queries.length + 16)) :
    ∃ y, ExecWithin w rmqCode (Data.init (encodeRMQInput inp)) y
        (640 * inp.n + 87 * inp.queries.length + 141) ∧
      outputList y.mem (y.regs out) = rmqBatchAnswers inp ∧
      Fits w (y.regs out + (rmqBatchAnswers inp).length) := by
  set n := inp.n
  set q := inp.queries.length
  set T := cartesianTree inp.arr inp.n_pos
  set etBase := 3 + n + 2 * q + 5 * n
  have hn : 1 ≤ n := inp.n_pos
  wram_exec [rmqCode]
  refine WP.of_spec (rmqBuildTourCode_spec inp hw) ?_
  rintro y3 ⟨hy3_0, hy3_1, hy3_2, hy3_n, hy3_m, hy3_tb, hy3_fb, hy3_qb, hy3_qc,
    hy3_tour, hy3_first, hy3_q⟩
  refine WP.of_spec (lcaIndexAndQueryCode_spec T inp.queries (etBase := etBase)
    (qBaseVal := 3 + n) hn (by omega)
    (hw.of_le (by dsimp only [etBase, q, n]; omega))
    hy3_0 hy3_1 hy3_2 hy3_n hy3_m hy3_tb hy3_fb hy3_qb hy3_qc hy3_tour hy3_first hy3_q) ?_
  rintro y ⟨hlist, hfit_out⟩
  refine ⟨by omega, hlist, ?_⟩
  rwa [length_rmqBatchAnswers]

/-- **Canonical Word-RAM `ComputesListInTime` certificate for general array RMQ:** `rmqProgram`
computes `rmqBatchAnswers inp` from `State.init (encodeRMQInput inp)` in `640 * n + 87 * q + 142`
instructions (`O(n + q)` time, `O(n + q)` space, `O(1)` worst-case query time via `lcaQueryCode`,
`¬ReadsWidth`, `IsRandFree`). -/
theorem rmqProgram_computesListInTime :
    rmqProgram.ComputesListInTime (fun _ inp => encodeRMQInput inp)
      (fun inp _ => 640 * inp.n + 87 * inp.queries.length + 142)
      (fun inp w => Fits w (38 * inp.n + 3 * inp.queries.length + 16))
      rmqBatchAnswers :=
  rmqCode.computesListInTime_program out fun inp _ hw _ => rmqCode_exec inp hw

end Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender
