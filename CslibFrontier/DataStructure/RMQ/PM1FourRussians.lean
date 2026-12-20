/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.RMQ.Spec
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure Four-Russians `±1` RMQ Engine

This module defines the Farach-Colton–Bender block-size and table-size parameters, proves their
linear space bounds (`2^(b - 1) * b^2 ≤ m` and `(⌊log₂ ⌈m / b⌉⌋ + 1) * ⌈m / b⌉ ≤ 4 * m`), and
constructs and verifies the pure Four-Russians plus sparse-table `±1` RMQ query function
`pm1Query` of Bender and Farach-Colton (LATIN 2000).

## Main definitions

* `Cslib.DataStructure.RMQ.blockSize`, `numBlocks`, `paddedLen`, `maxLog`, `numMasks`:
  Farach-Colton–Bender block and table parameters.
* `Cslib.DataStructure.RMQ.padDepth`, `relDepth`, `blockMask`, `microEntry`, `macroTable`,
  `pm1Query`: pure Four-Russians `±1` RMQ engine.

## Main results

* `Cslib.DataStructure.RMQ.microTableSize_le`: the micro lookup table has size
  `2^(b - 1) * b^2 ≤ m`.
* `Cslib.DataStructure.RMQ.sparseTableSize_le`: the macro sparse table has size
  `(⌊log₂ ⌈m / b⌉⌋ + 1) * ⌈m / b⌉ ≤ 4 * m`.
* `Cslib.DataStructure.RMQ.isRMQ_pm1Query`: exact correctness of the Four-Russians `±1` RMQ
  query on every valid range `[l, r] ⊆ [0, m)`.

## Implementation notes

* `padDepth` extends `D` past `m` by `+1` steps so every micro-block has full width `b`
  without introducing any smaller value outside `[0, m)`.
* `relDepth b mask` is shifted upward by `+ b` so normalized block profiles stay in `ℕ`
  without saturating subtraction.
-/

public section

namespace Cslib.DataStructure.RMQ

/-! ## Section 1: Linear Block-Size and Table-Size Bounds -/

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
        rw [pow_succ]
        ring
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
    have hmul : m ≤ m * blockSize m := Nat.le_mul_of_pos_right m hb
    have hadd : (m + 1) * blockSize m = m * blockSize m + blockSize m := by ring
    omega
  have hdiv := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hlt)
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

/-- Any block index `blk < numBlocks m` fits completely inside `[0, paddedLen m)`. -/
theorem block_end_le_paddedLen {m blk : ℕ} (hblk : blk < numBlocks m) :
    blk * blockSize m + blockSize m ≤ paddedLen m := by
  have hmul : (blk + 1) * blockSize m ≤ numBlocks m * blockSize m :=
    Nat.mul_le_mul_right (blockSize m) hblk
  unfold paddedLen
  linarith

/-- **Four-Russians micro-block table size bound:** for every `m ≥ 1`, the entire lookup table
`2^(b - 1) * b^2` has at most `m` entries. -/
theorem microTableSize_le {m : ℕ} (hm : 1 ≤ m) :
    numMasks m * (blockSize m * blockSize m) ≤ m := by
  unfold numMasks
  set b := blockSize m
  have hb_pos : 1 ≤ b := blockSize_pos m
  rcases eq_or_lt_of_le hb_pos with hb1 | hb2
  · rw [← hb1]
    simpa using hm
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
  set b := blockSize m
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
      have hsq := sq_le_two_pow_succ b
      have h1 : 4 * b ≤ 2 * (b * b) := by nlinarith
      have h2 : b * b ≤ 2 ^ (2 * b - 1) := by
        by_cases hb2' : b = 2
        · rw [hb2']
          decide
        · exact le_trans hsq (Nat.pow_le_pow_right (by decide) (by omega))
      have h3 : 2 * (b * b) ≤ 2 ^ (2 * b) := by
        calc 2 * (b * b) ≤ 2 * 2 ^ (2 * b - 1) := Nat.mul_le_mul_left 2 h2
          _ = 2 ^ (2 * b) := by
              rw [mul_comm, ← pow_succ]
              congr 1
              omega
      exact le_trans (le_trans h1 h3) hpow
    calc (maxLog m + 1) * nb
        ≤ (3 * b) * nb := Nat.mul_le_mul_right nb hml3b
      _ = 3 * (nb * b) := by ring
      _ ≤ 3 * (m + b - 1) := Nat.mul_le_mul_left 3 hnb_div
      _ ≤ 4 * m := by omega

/-! ## Section 2: Pure Four-Russians `±1` RMQ Engine -/

/-- Extend `D` past `m` by `+1` steps so every block in `[0, paddedLen m)` has full length `b`
and no padded entry can ever beat `D (m - 1)`. -/
@[expose] def padDepth (D : ℕ → ℕ) (m i : ℕ) : ℕ :=
  if i < m then D i else D (m - 1) + (i - (m - 1))

/-- `padDepth D m` agrees with `D` on `[0, m)`. -/
theorem padDepth_of_lt (D : ℕ → ℕ) {m i : ℕ} (hi : i < m) :
    padDepth D m i = D i := by
  simp [padDepth, hi]

/-- `padDepth D m` satisfies the `±1` property on every finite prefix `[0, N)`. -/
theorem isPM1_padDepth {D : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m) (hpm1 : IsPM1 D m) (N : ℕ) :
    IsPM1 (padDepth D m) N := by
  intro i _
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
  | zero =>
    intro _
    simp [relDepth]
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
  | zero =>
    intro _
    simp [relDepth]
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
  have hrmq := isRMQ_rmqArgmin (relDepth b (blockMask P b start)) hij
  have h1 := hrmq.left_le
  have h2 := hrmq.le_right
  refine ⟨by omega, by omega, fun k hk1 hk2 => ?_⟩
  have hrel1 := padDepth_add_eq_relDepth hpm1 hN (rmqArgmin (relDepth b (blockMask P b start)) i j)
    (by omega)
  have hrel2 := padDepth_add_eq_relDepth hpm1 hN (k - start) (by omega)
  have hk_eq : start + (k - start) = k := by omega
  rw [hk_eq] at hrel2
  have hle := hrmq.min_le (k - start) (by omega) (by omega)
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
    have hN : i * blockSize m + blockSize m ≤ paddedLen m :=
      block_end_le_paddedLen (by
        simp only [pow_zero] at hi
        omega)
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
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [pow_succ]
      ring
    have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have h1 := ih i (by omega)
    have h2 := ih (i + 2 ^ k) (by omega)
    have hspan : (i + 2 ^ k + 2 ^ k) * blockSize m - 1 = (i + 2 ^ (k + 1)) * blockSize m - 1 := by
      rw [hpow]
      ring_nf
    rw [hspan] at h2
    have hpos_span : 1 ≤ 2 ^ k * blockSize m := Nat.mul_pos hpow_pos hb
    have h_mul1 : (i + 2 ^ k) * blockSize m = i * blockSize m + 2 ^ k * blockSize m := by ring
    have h_mul2 : (i + 2 ^ (k + 1)) * blockSize m =
        (i + 2 ^ k) * blockSize m + 2 ^ k * blockSize m := by
      rw [hpow]
      ring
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
  set P := padDepth D m with hP_def
  set b := blockSize m with hb_def
  have hb : 1 ≤ b := blockSize_pos m
  have hP_pm1 : IsPM1 P (paddedLen m) := isPM1_padDepth hm hpm1 (paddedLen m)
  suffices hP_rmq : IsRMQ P l r (pm1Query D m l r) from
    hP_rmq.congr fun k _ hk2 => padDepth_of_lt D (by omega)
  set bl := l / b with hbl_def
  set il := l % b with hil_def
  set br := r / b with hbr_def
  set ir := r % b with hir_def
  have hl_eq : bl * b + il = l := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod l b
  have hr_eq : br * b + ir = r := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod r b
  have hil : il < b := Nat.mod_lt l hb
  have hir : ir < b := Nat.mod_lt r hb
  have hbl_le_br : bl ≤ br := Nat.div_le_div_right hlr
  have hbr_lt : br < numBlocks m := by
    have : r < numBlocks m * b := lt_of_lt_of_le hr (le_paddedLen hm)
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hbl_N : bl * b + b ≤ paddedLen m := block_end_le_paddedLen (by omega)
  have hbr_N : br * b + b ≤ paddedLen m := block_end_le_paddedLen hbr_lt
  unfold pm1Query
  dsimp only
  rw [← hP_def, ← hb_def, ← hbl_def, ← hil_def, ← hbr_def, ← hir_def]
  by_cases hsame : bl = br
  · simp only [hsame, ↓reduceIte]
    have hil_le_ir : il ≤ ir := by
      have : bl * b + il ≤ br * b + ir := by omega
      rw [hsame] at this
      omega
    have h := isRMQ_microEntry hP_pm1 hbl_N hil_le_ir hir
    have hr_bl : bl * b + ir = r := hsame ▸ hr_eq
    rw [hl_eq, hr_bl] at h
    simpa only [hsame] using h
  · simp only [hsame, ↓reduceIte]
    have hleft := isRMQ_microEntry hP_pm1 hbl_N (by omega : il ≤ b - 1) (by omega)
    rw [hl_eq] at hleft
    have hright := isRMQ_microEntry hP_pm1 hbr_N (Nat.zero_le ir) hir
    rw [Nat.add_zero, hr_eq] at hright
    have hbl_succ_b : (bl + 1) * b = bl * b + b := by ring
    have hbl_le_br_b : (bl + 1) * b ≤ br * b := Nat.mul_le_mul_right b (by omega)
    by_cases hmid : bl + 1 < br
    · simp only [hmid, ↓reduceIte]
      set L := bl + 1 with hL_def
      set len := br - L
      set k := Nat.log 2 len
      have hL_lt : L < br := by omega
      have hlen_add : L + len = br := Nat.add_sub_of_le (Nat.le_of_lt hL_lt)
      have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hpow_le : 2 ^ k ≤ len := Nat.pow_log_le_self 2 (by omega)
      have hlt_pow : len < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) len
      have h2k_eq : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        rw [pow_succ]
        ring
      have h2k_le_br : 2 ^ k ≤ br := le_trans hpow_le (Nat.sub_le br L)
      have hq1 := isRMQ_macroTable hP_pm1 k L (by omega)
      have hq2 := isRMQ_macroTable hP_pm1 k (br - 2 ^ k) (by omega)
      rw [← hb_def] at hq1 hq2
      have hbr_sub : (br - 2 ^ k + 2 ^ k) * b - 1 = br * b - 1 := by
        rw [Nat.sub_add_cancel h2k_le_br]
      rw [hbr_sub] at hq2
      have hLb : L * b = bl * b + b := by
        rw [hL_def]
        ring
      have h2kb_pos : 1 ≤ 2 ^ k * b := Nat.mul_pos hpow_pos hb
      have hq1_add : (L + 2 ^ k) * b = L * b + 2 ^ k * b := by ring
      have hq2_add : (br - 2 ^ k) * b + 2 ^ k * b = br * b := by
        rw [← Nat.add_mul, Nat.sub_add_cancel h2k_le_br]
      have hsub_q1 : (L + 2 ^ k) * b ≤ br * b := Nat.mul_le_mul_right b (by omega)
      have hsub_q2 : L * b ≤ (br - 2 ^ k) * b := Nat.mul_le_mul_right b (by omega)
      have hcov_mid : (br - 2 ^ k) * b ≤ (L + 2 ^ k) * b := Nat.mul_le_mul_right b (by omega)
      refine isRMQ_choose_four hleft hright hq1 hq2
        ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ fun x hxl hxr => ?_
      by_cases hxL : x ≤ bl * b + (b - 1)
      · exact Or.inl ⟨hxl, hxL⟩
      · by_cases hxR : br * b ≤ x
        · exact Or.inr (Or.inl ⟨hxR, hxr⟩)
        · by_cases hxQ1 : x ≤ (L + 2 ^ k) * b - 1
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, hxQ1⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · simp only [hmid, ↓reduceIte]
      have hbr_eq : br = bl + 1 := by omega
      have hhr : (bl + 1) * b + ir = r := hbr_eq ▸ hr_eq
      exact isRMQ_choose_two hleft hright (by omega) (by omega) (by omega)

end Cslib.DataStructure.RMQ
