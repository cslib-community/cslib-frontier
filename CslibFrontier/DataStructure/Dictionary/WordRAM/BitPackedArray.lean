/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.BoundedExec
public import CslibFrontier.Computability.WordRAM.ExactLog
public import CslibFrontier.DataStructure.WordRAM.Randomized.StateTransition
public import Mathlib.Data.Nat.Bitwise
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import Mathlib.Tactic.Ring

/-!
# Overflow-free bit-packed arrays on the `w`-bit Word RAM

This file defines a bit-packed array primitive storing `N` entries of `k` bits each (`0 ≤ k ≤ w`)
across `packedWords N k w = ⌈N * k / w⌉ + 2` contiguous `w`-bit machine words starting at address
`base`.

To avoid intermediate arithmetic overflow `(idx * k ≥ 2^w)` when `idx < N < 2^w` approaches `2^w`
and `k ≤ w` is `Θ(w)` (so that `idx * k` can reach `2^w`), the word and bit offsets of index `idx`
are computed via the Euclidean decomposition `idx = (idx / w) * w + (idx % w)`:
* `wordOffset k w idx = (idx / w) * k + ((idx % w) * k) / w = (idx * k) / w`,
* `bitOffset k w idx = ((idx % w) * k) % w = (idx * k) % w`.
Because `(idx % w) * k ≤ (w - 1) * w < 2^w` holds for every word width `w ≥ 1`
(`pred_mul_self_lt_two_pow`), every intermediate value fits strictly inside `[0, 2^w)`.

Each `k`-bit entry at `(wOff, bOff)` splits into `lowWidth = min k (w - bOff)` low bits at offset
`bOff` of word `base + wOff` and `highWidth = k - lowWidth` high bits at offset `0` of word
`base + wOff + 1`, updated in place via bitwise XOR. Unlike `QuotientFilter`'s single-word
`extractPacked`/`writePackedMem` (which packs `⌊w / k⌋` entries per word without crossing word
boundaries and wastes up to half of each word when `k > w / 2`), allowing entries to straddle
adjacent words achieves the tight `⌈N * k / w⌉ + 2` word bound needed for succinctness. Unlike
`Cslib.BitString.readPackedField`, which is a pure bit-level specification over a tuple of words
with no Word-RAM machine code or memory layout, this module provides `O(1)`-step Word-RAM read and
write programs over `ℕ → ℕ`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.packedWords`, `PackedBlock`,
  `wordOffset`, `bitOffset`, `lowWidth`, `highWidth`: space, block, and index-offset functions.
* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.readPacked`, `writePacked`: pure bit-packed
  read and write operations on word memory `ℕ → ℕ`.
* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.readPackedCode`, `writePackedCode`:
  `O(1)`-step structured Word-RAM programs over `Basis.exact` implementing `readPacked` and
  `writePacked`.

## Main results

* `div_add_packedWords_le`, `ceil_div_add_le`, `packedWords_add_le`,
  `div_add_mul_packedWords_le`, `sum_mul_packedWords_le`: ceiling-division subadditivity bounds for
  `packedWords`.
* `pred_mul_self_lt_two_pow`, `mod_mul_lt_two_pow`: `(w - 1) * w < 2 ^ w` and
  `(idx % w) * k < 2 ^ w` for all `w ≥ 1` and `k ≤ w`.
* `wordOffset_eq_mul_div`, `bitOffset_eq_mul_mod`: equivalence of the overflow-free formula with
  `(idx * k) / w` and `(idx * k) % w`.
* `readBitSlice_congr`, `writeBitSlice_outside`, `writeBitSlice_lt_two_pow`: two-word congruence,
  two-address frame, and word-boundedness laws for `readBitSlice` and `writeBitSlice`.
* `readPacked_writePacked_self`, `readPacked_writePacked_of_ne`,
  `readPacked_writePacked_bounded`, `writePacked_outside`, `readPacked_zero`: exact array laws
  for `readPacked` and `writePacked`.
* `readPackedCode_execBounded`, `writePackedCode_execBounded`, `writePackedCode_execWithin`:
  `O(1)`-step execution certificates for `readPackedCode` and `writePackedCode`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Overflow-free index arithmetic and word bounds -/

/-- Number of `w`-bit words `(N * k + w - 1) / w + 2` reserved for `N` packed `k`-bit entries.
The `+ 2` slack ensures that for every `idx < N`, both `wordOffset k w idx` and
`wordOffset k w idx + 1` lie strictly inside `[0, packedWords N k w)`. -/
@[expose]
def packedWords (N k w : ℕ) : ℕ :=
  (N * k + w - 1) / w + 2

/-- Adding an auxiliary bit-packed array `packedWords N_aux k_aux w` to an existing word bound
`((B + w - 1) / w) + C₀` increases the bit numerator to `B + N_aux * k_aux` and the additive word
constant by at most `3`. -/
theorem div_add_packedWords_le (B C₀ N_aux k_aux w : ℕ) :
    ((B + w - 1) / w + C₀) + packedWords N_aux k_aux w ≤
      (B + N_aux * k_aux + w - 1) / w + (C₀ + 3) := by
  unfold packedWords
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · have h1 := Nat.div_add_mod (B + w - 1) w
    have h2 := Nat.div_add_mod (N_aux * k_aux + w - 1) w
    have h3 := Nat.div_add_mod (B + N_aux * k_aux + w - 1) w
    have hm3 := Nat.mod_lt (B + N_aux * k_aux + w - 1) hw
    have hlt := (Nat.mul_lt_mul_left hw).mp (by
      rw [Nat.left_distrib, Nat.left_distrib, Nat.mul_two]; omega :
      w * ((B + w - 1) / w + (N_aux * k_aux + w - 1) / w) <
        w * ((B + N_aux * k_aux + w - 1) / w + 2))
    omega

/-- Ceiling-division subadditivity for two bit counts, derived from `div_add_packedWords_le`. -/
theorem ceil_div_add_le (A B w : ℕ) :
    (A + w - 1) / w + (B + w - 1) / w ≤ (A + B + w - 1) / w + 1 := by
  have h := div_add_packedWords_le A 0 B 1 w
  unfold packedWords at h
  rw [Nat.mul_one] at h
  omega

/-- Ceiling-division subadditivity for `packedWords`:
`packedWords N₁ k₁ w + packedWords N₂ k₂ w ≤ (N₁ * k₁ + N₂ * k₂ + w - 1) / w + 5`. -/
theorem packedWords_add_le (N₁ k₁ N₂ k₂ w : ℕ) :
    packedWords N₁ k₁ w + packedWords N₂ k₂ w ≤
      (N₁ * k₁ + N₂ * k₂ + w - 1) / w + 5 :=
  div_add_packedWords_le (N₁ * k₁) 2 N₂ k₂ w

/-- Adding `c` copies of `packedWords N_aux k_aux w` increases the bit numerator to
`B + (c * N_aux) * k_aux` and the additive word constant by at most `3 * c`. -/
theorem div_add_mul_packedWords_le (c B C₀ N_aux k_aux w : ℕ) :
    ((B + w - 1) / w + C₀) + c * packedWords N_aux k_aux w ≤
      (B + (c * N_aux) * k_aux + w - 1) / w + (C₀ + 3 * c) := by
  induction c generalizing B C₀ with
  | zero => simp
  | succ c ih =>
    have h1 := div_add_packedWords_le B C₀ N_aux k_aux w
    have h2 := ih (B + N_aux * k_aux) (C₀ + 3)
    rw [show B + N_aux * k_aux + c * N_aux * k_aux = B + (c + 1) * N_aux * k_aux by ring] at h2
    rw [Nat.add_one_mul]; omega

/-- Bit-packed array block specification `(copies, count, bits)` for weighted word-space sums. -/
structure PackedBlock where
  /-- Number of copies of the bit-packed array. -/
  copies : ℕ
  /-- Number of entries in each copy. -/
  count : ℕ
  /-- Bit-width per entry. -/
  bits : ℕ

/-- Weighted sum of `packedWords` over a list of `PackedBlock`s is bounded by the combined
ceiling-divided bit total plus `3` words per block copy. -/
theorem sum_mul_packedWords_le (w : ℕ) :
    ∀ l : List PackedBlock,
      (l.map fun b => b.copies * packedWords b.count b.bits w).sum ≤
        ((l.map fun b => b.copies * b.count * b.bits).sum + w - 1) / w +
          3 * (l.map PackedBlock.copies).sum
  | [] => by simp
  | b :: l => by
    have ih := sum_mul_packedWords_le w l
    have hstep := div_add_mul_packedWords_le b.copies
      (l.map fun x => x.copies * x.count * x.bits).sum (3 * (l.map PackedBlock.copies).sum)
      b.count b.bits w
    rw [Nat.add_comm ((l.map fun x => x.copies * x.count * x.bits).sum)
      (b.copies * b.count * b.bits)] at hstep
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Overflow-free word offset `(idx / w) * k + ((idx % w) * k) / w`, equal to `(idx * k) / w`. -/
@[expose]
def wordOffset (k w idx : ℕ) : ℕ :=
  (idx / w) * k + ((idx % w) * k) / w

/-- Overflow-free bit offset `((idx % w) * k) % w < w`, equal to `(idx * k) % w`. -/
@[expose]
def bitOffset (k w idx : ℕ) : ℕ :=
  ((idx % w) * k) % w

/-- Number of bits `min k (w - bitOffset k w idx)` of entry `idx` stored in word
`base + wordOffset k w idx`. -/
@[expose]
def lowWidth (k w idx : ℕ) : ℕ :=
  min k (w - bitOffset k w idx)

/-- Number of bits `k - lowWidth k w idx` of entry `idx` stored in word
`base + wordOffset k w idx + 1`. -/
@[expose]
def highWidth (k w idx : ℕ) : ℕ :=
  k - lowWidth k w idx

/-- For every `w ≥ 1`, `(w - 1) * w < 2 ^ w`. -/
theorem pred_mul_self_lt_two_pow : ∀ {w : ℕ}, 1 ≤ w → (w - 1) * w < 2 ^ w
  | 1, _ | 2, _ | 3, _ => by decide
  | w + 4, _ => by
    have ih := pred_mul_self_lt_two_pow (w := w + 3) (by omega)
    have h2 : 2 * (w + 3) ≤ 2 ^ (w + 3) := Nat.mul_le_pow (a := 2) (by decide) (w + 3)
    rw [show (w + 4 - 1) * (w + 4) = (w + 3 - 1) * (w + 3) + 2 * (w + 3) by
      change (w + 3) * (w + 4) = (w + 2) * (w + 3) + 2 * (w + 3); ring, Nat.pow_succ]
    omega

/-- Whenever `1 ≤ w` and `k ≤ w`, the product `(idx % w) * k` is strictly less than `2 ^ w`. -/
theorem mod_mul_lt_two_pow {w k : ℕ} (hw : 1 ≤ w) (hkw : k ≤ w) (idx : ℕ) :
    (idx % w) * k < 2 ^ w :=
  (Nat.mul_le_mul (Nat.le_sub_one_of_lt (Nat.mod_lt idx hw)) hkw).trans_lt
    (pred_mul_self_lt_two_pow hw)

/-- `wordOffset k w idx` equals `(idx * k) / w` for every `w > 0`. -/
theorem wordOffset_eq_mul_div {k w idx : ℕ} (hw : 0 < w) :
    wordOffset k w idx = (idx * k) / w := by
  have hdecomp : idx * k = (idx % w) * k + ((idx / w) * k) * w := by
    calc idx * k = (w * (idx / w) + idx % w) * k := by rw [Nat.div_add_mod]
      _ = (idx % w) * k + ((idx / w) * k) * w := by ring
  rw [wordOffset, hdecomp, Nat.add_mul_div_right _ _ hw, Nat.add_comm]

/-- `bitOffset k w idx` equals `(idx * k) % w`. -/
theorem bitOffset_eq_mul_mod (k w idx : ℕ) :
    bitOffset k w idx = (idx * k) % w :=
  Nat.mod_mul_mod idx k w

/-- `bitOffset k w idx < w` whenever `0 < w`. -/
theorem bitOffset_lt {k w idx : ℕ} (hw : 0 < w) :
    bitOffset k w idx < w :=
  Nat.mod_lt _ hw

/-- Fundamental global bit identity: `wordOffset k w idx * w + bitOffset k w idx = idx * k`. -/
theorem wordOffset_mul_add_bitOffset {k w idx : ℕ} :
    wordOffset k w idx * w + bitOffset k w idx = idx * k := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [bitOffset]
  rw [wordOffset_eq_mul_div hw, bitOffset_eq_mul_mod, Nat.mul_comm _ w, Nat.div_add_mod]

/-- For every `idx < N`, `wordOffset k w idx + 1 < packedWords N k w`. -/
theorem wordOffset_add_one_lt_packedWords {N k w idx : ℕ} (hw : 0 < w) (hidx : idx < N) :
    wordOffset k w idx + 1 < packedWords N k w := by
  rw [wordOffset_eq_mul_div hw, packedWords]
  have := Nat.div_le_div_right (c := w)
    (show idx * k ≤ N * k + w - 1 by have := Nat.mul_le_mul_right k hidx.le; omega)
  omega

/-- For every `idx < N`, `wordOffset k w idx < packedWords N k w`. -/
theorem wordOffset_lt_packedWords {N k w idx : ℕ} (hw : 0 < w) (hidx : idx < N) :
    wordOffset k w idx < packedWords N k w :=
  Nat.lt_of_succ_lt (wordOffset_add_one_lt_packedWords hw hidx)

/-- `lowWidth k w idx + highWidth k w idx = k`. -/
theorem lowWidth_add_highWidth (k w idx : ℕ) :
    lowWidth k w idx + highWidth k w idx = k :=
  Nat.add_sub_of_le (Nat.min_le_left _ _)

/-- `bitOffset k w idx + lowWidth k w idx ≤ w` whenever `0 < w`. -/
theorem bitOffset_add_lowWidth_le {k w idx : ℕ} (hw : 0 < w) :
    bitOffset k w idx + lowWidth k w idx ≤ w := by
  have := bitOffset_lt (k := k) (idx := idx) hw; dsimp only [lowWidth]; omega

/-- Whenever `highWidth k w idx > 0` and `0 < w`, `bitOffset k w idx + lowWidth k w idx = w`. -/
theorem bitOffset_add_lowWidth_eq_of_highWidth_pos {k w idx : ℕ} (hw : 0 < w)
    (hh : 0 < highWidth k w idx) :
    bitOffset k w idx + lowWidth k w idx = w := by
  have := bitOffset_lt (k := k) (idx := idx) hw; dsimp only [highWidth, lowWidth] at *; omega

/-- Whenever `k ≤ w`, `highWidth k w idx < w` for `w > 0`. -/
theorem highWidth_lt {k w idx : ℕ} (hw : 0 < w) (hkw : k ≤ w) :
    highWidth k w idx < w := by
  have := bitOffset_lt (k := k) (idx := idx) hw; dsimp only [highWidth, lowWidth]; omega

/-! ## Section 2: Bitwise shift/mask algebra and disjoint-interval non-interference -/

/-- Shifting `x < 2 ^ len` left by `a` and right by `a`, then masking to `len` bits, recovers
`x`. -/
theorem shiftLeft_shiftRight_and_self {x a len : ℕ} (hx : x < 2 ^ len) :
    ((x <<< a) >>> a) &&& (2 ^ len - 1) = x := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    Nat.mul_div_cancel _ (by positivity), Nat.mod_eq_of_lt hx]

/-- Shifting `x < 2 ^ len` left by `a`, right by `b`, and masking to `len'` bits gives `0` whenever
the intervals `[a, a + len)` and `[b, b + len')` are disjoint (`a + len ≤ b ∨ b + len' ≤ a`). -/
theorem shiftLeft_shiftRight_and_eq_zero {x a len b len' : ℕ} (hx : x < 2 ^ len)
    (hdisj : a + len ≤ b ∨ b + len' ≤ a) :
    ((x <<< a) >>> b) &&& (2 ^ len' - 1) = 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Nat.zero_testBit]
  by_cases hi : i < len'
  · by_cases ha : a ≤ b + i
    · have h0 := Nat.testBit_lt_two_pow
        (hx.trans_le (Nat.pow_le_pow_right two_pos (by omega : len ≤ b + i - a)))
      simp [hi, ha, h0]
    · simp [ha]
  · simp [hi]

/-- Extracting `len'` bits at offset `b` after XORing a word with `δ <<< a` (`δ < 2 ^ len`) leaves
the extracted bits unchanged whenever `[a, a + len)` and `[b, b + len')` are disjoint. -/
theorem extract_xor_shiftLeft_of_disjoint (word : ℕ) {δ a len b len' : ℕ} (hδ : δ < 2 ^ len)
    (hdisj : a + len ≤ b ∨ b + len' ≤ a) :
    (((word ^^^ (δ <<< a)) >>> b) &&& (2 ^ len' - 1)) =
      ((word >>> b) &&& (2 ^ len' - 1)) := by
  rw [Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right,
    shiftLeft_shiftRight_and_eq_zero hδ hdisj, Nat.xor_zero]

/-- Extracting `len` bits at offset `a` after replacing the field `old` with `val < 2 ^ len` via
`word ^^^ ((old ^^^ val) <<< a)` returns `val`. -/
theorem extract_xor_shiftLeft_self (word a len : ℕ) {val : ℕ} (hval : val < 2 ^ len) :
    let old := (word >>> a) &&& (2 ^ len - 1)
    (((word ^^^ ((old ^^^ val) <<< a)) >>> a) &&& (2 ^ len - 1)) = val := by
  intro old
  rw [Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right,
    shiftLeft_shiftRight_and_self (Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _) hval)]
  change old ^^^ (old ^^^ val) = val
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- Recombining the low `k₀` bits `val &&& (2 ^ k₀ - 1)` and high `k₁` bits
`(val >>> k₀) &&& (2 ^ k₁ - 1)` recovers `val` whenever `val < 2 ^ (k₀ + k₁)`. -/
theorem low_xor_high_shiftLeft {val k₀ k₁ : ℕ} (hval : val < 2 ^ (k₀ + k₁)) :
    (val &&& (2 ^ k₀ - 1)) ^^^ (((val >>> k₀) &&& (2 ^ k₁ - 1)) <<< k₀) = val := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases hi : i < k₀
  · simp [hi, not_le.mpr hi]
  · by_cases hi' : i - k₀ < k₁
    · simp [hi, show k₀ ≤ i by omega, hi', Nat.add_sub_of_le (by omega : k₀ ≤ i)]
    · have h0 := Nat.testBit_lt_two_pow
        (hval.trans_le (Nat.pow_le_pow_right two_pos (by omega : k₀ + k₁ ≤ i)))
      simp [hi, show k₀ ≤ i by omega, hi', h0]

/-! ## Section 3: Pure bit-slice and bit-packed array read/write and laws -/

/-- Read a `k`-bit field starting at `(base + wOff, bOff)` across at most 2 words. -/
@[expose] def readBitSlice (base wOff bOff k w : ℕ) (mem : ℕ → ℕ) : ℕ :=
  let k₀ := min k (w - bOff)
  let k₁ := k - k₀
  let low := (mem (base + wOff) >>> bOff) &&& (2 ^ k₀ - 1)
  let high := (mem (base + wOff + 1) >>> 0) &&& (2 ^ k₁ - 1)
  low ^^^ (high <<< k₀)

/-- Write `val < 2 ^ k` into the `k`-bit field starting at `(base + wOff, bOff)`. -/
@[expose] def writeBitSlice (base wOff bOff k w : ℕ) (mem : ℕ → ℕ) (val : ℕ) : ℕ → ℕ :=
  let k₀ := min k (w - bOff)
  let k₁ := k - k₀
  let old₀ := (mem (base + wOff) >>> bOff) &&& (2 ^ k₀ - 1)
  let val₀ := val &&& (2 ^ k₀ - 1)
  let mem₁ := Function.update mem (base + wOff)
    (mem (base + wOff) ^^^ ((old₀ ^^^ val₀) <<< bOff))
  let old₁ := (mem₁ (base + wOff + 1) >>> 0) &&& (2 ^ k₁ - 1)
  let val₁ := (val >>> k₀) &&& (2 ^ k₁ - 1)
  Function.update mem₁ (base + wOff + 1)
    (mem₁ (base + wOff + 1) ^^^ ((old₁ ^^^ val₁) <<< 0))

/-- Every value returned by `readBitSlice base wOff bOff k w mem` fits in `k` bits (`< 2 ^ k`). -/
theorem readBitSlice_lt (base wOff bOff k w : ℕ) (mem : ℕ → ℕ) :
    readBitSlice base wOff bOff k w mem < 2 ^ k := by
  dsimp only [readBitSlice]
  fits

/-- Reading a bit-slice from zeroed words returns `0`. -/
theorem readBitSlice_zero {base wOff bOff k w : ℕ} {mem : ℕ → ℕ}
    (h0 : mem (base + wOff) = 0) (h1 : mem (base + wOff + 1) = 0) :
    readBitSlice base wOff bOff k w mem = 0 := by
  simp [readBitSlice, h0, h1]

/-- Reading a bit slice immediately after writing `val < 2 ^ k` returns `val`. -/
theorem readBitSlice_writeBitSlice_self (base wOff bOff k w : ℕ) (mem : ℕ → ℕ) {val : ℕ}
    (hval : val < 2 ^ k) :
    readBitSlice base wOff bOff k w (writeBitSlice base wOff bOff k w mem val) = val := by
  dsimp only [readBitSlice, writeBitSlice]
  rw [Function.update_of_ne (by omega : base + wOff ≠ base + wOff + 1),
    Function.update_self, Function.update_self,
    extract_xor_shiftLeft_self _ _ _ (Nat.and_two_pow_sub_one_lt _ _),
    extract_xor_shiftLeft_self _ _ _ (Nat.and_two_pow_sub_one_lt _ _)]
  exact low_xor_high_shiftLeft (by rwa [Nat.add_sub_of_le (Nat.min_le_left _ _)])

/-- Updating word `addr_w` by XORing at `[a, a + len)` preserves extracting `[b, b + len')` from
`addr_r` whenever every overlap `addr_w = addr_r` has disjoint bit intervals
(`a + len ≤ b ∨ b + len' ≤ a`). -/
theorem extract_update_xor_of_disjoint (mem : ℕ → ℕ) (addr_w addr_r : ℕ)
    {δ a len b len' : ℕ} (hδ : δ < 2 ^ len)
    (hdisj : addr_w = addr_r → a + len ≤ b ∨ b + len' ≤ a) :
    (((Function.update mem addr_w (mem addr_w ^^^ (δ <<< a)) addr_r) >>> b) &&&
        (2 ^ len' - 1)) =
      ((mem addr_r >>> b) &&& (2 ^ len' - 1)) := by
  by_cases heq : addr_r = addr_w
  · subst heq
    rw [Function.update_self]
    exact extract_xor_shiftLeft_of_disjoint (mem addr_r) hδ (hdisj rfl)
  · rw [Function.update_of_ne heq]

/-- Non-interference of `writeBitSlice` and `readBitSlice` for disjoint global bit intervals. -/
theorem readBitSlice_writeBitSlice_of_disjoint {base wOff bOff k wOff' bOff' k' w : ℕ}
    (hb : bOff < w) (hb' : bOff' < w)
    (hdisj : (wOff * w + bOff) + k ≤ wOff' * w + bOff' ∨
      (wOff' * w + bOff') + k' ≤ wOff * w + bOff)
    (mem : ℕ → ℕ) (val : ℕ) :
    readBitSlice base wOff' bOff' k' w (writeBitSlice base wOff bOff k w mem val) =
      readBitSlice base wOff' bOff' k' w mem := by
  dsimp only [readBitSlice, writeBitSlice]
  set k₀ := min k (w - bOff); set k₁ := k - k₀
  set k₀' := min k' (w - bOff'); set k₁' := k' - k₀'
  set mem₁ := Function.update mem (base + wOff)
    (mem (base + wOff) ^^^ (((mem (base + wOff) >>> bOff &&& 2 ^ k₀ - 1) ^^^
      (val &&& 2 ^ k₀ - 1)) <<< bOff))
  set mem₂ := Function.update mem₁ (base + wOff + 1)
    (mem₁ (base + wOff + 1) ^^^ (((mem₁ (base + wOff + 1) >>> 0 &&& 2 ^ k₁ - 1) ^^^
      (val >>> k₀ &&& 2 ^ k₁ - 1)) <<< 0))
  have hsum : k₀ + k₁ = k := Nat.add_sub_of_le (Nat.min_le_left _ _)
  have hsum' : k₀' + k₁' = k' := Nat.add_sub_of_le (Nat.min_le_left _ _)
  have hdisj_sub (rOff rb rlen : ℕ) (hlo : wOff' * w + bOff' ≤ rOff * w + rb)
      (hhi : rOff * w + rb + rlen ≤ wOff' * w + bOff' + k') :
      ((mem₂ (base + rOff) >>> rb) &&& (2 ^ rlen - 1)) =
        ((mem (base + rOff) >>> rb) &&& (2 ^ rlen - 1)) := by
    have hloW : (wOff + 1) * w = wOff * w + w := Nat.succ_mul wOff w
    rw [extract_update_xor_of_disjoint mem₁ (base + wOff + 1) (base + rOff)
      (Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _) (Nat.and_two_pow_sub_one_lt _ _))
      fun he => by
        rcases Nat.eq_zero_or_pos k₁ with hk1 | hk1
        · left; omega
        · have : rOff * w = (wOff + 1) * w := congrArg (· * w) (by omega)
          omega]
    exact extract_update_xor_of_disjoint mem (base + wOff) (base + rOff)
      (Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _) (Nat.and_two_pow_sub_one_lt _ _))
      fun he => by
        have : rOff * w = wOff * w := congrArg (· * w) (by omega)
        omega
  have hlo' : (wOff' + 1) * w = wOff' * w + w := Nat.succ_mul wOff' w
  rw [hdisj_sub wOff' bOff' k₀' le_rfl (by omega)]
  rcases Nat.eq_zero_or_pos k₁' with hk1' | hk1'
  · simp [hk1']
  · rw [show base + wOff' + 1 = base + (wOff' + 1) by omega,
      hdisj_sub (wOff' + 1) 0 k₁' (by omega) (by omega)]

/-- `readBitSlice` depends only on the two backing words at `base + wOff` and `base + wOff + 1`
(allowing distinct bases and word offsets). -/
theorem readBitSlice_congr {base₁ wOff₁ base₂ wOff₂ bOff k w : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h0 : mem₁ (base₁ + wOff₁) = mem₂ (base₂ + wOff₂))
    (h1 : mem₁ (base₁ + wOff₁ + 1) = mem₂ (base₂ + wOff₂ + 1)) :
    readBitSlice base₁ wOff₁ bOff k w mem₁ = readBitSlice base₂ wOff₂ bOff k w mem₂ := by
  dsimp only [readBitSlice]
  rw [h0, h1]

/-- Writing a bit slice at `(base + wOff, bOff)` leaves every address other than `base + wOff`
and `base + wOff + 1` unchanged. -/
theorem writeBitSlice_outside {base wOff bOff k w : ℕ} {mem : ℕ → ℕ} {val addr : ℕ}
    (h0 : addr ≠ base + wOff) (h1 : addr ≠ base + wOff + 1) :
    writeBitSlice base wOff bOff k w mem val addr = mem addr := by
  dsimp only [writeBitSlice]
  rw [Function.update_of_ne h1, Function.update_of_ne h0]

/-- Read the `k`-bit entry at index `idx` from bit-packed array at `base` on a `w`-bit machine. -/
@[expose]
def readPacked (base k w : ℕ) (mem : ℕ → ℕ) (idx : ℕ) : ℕ :=
  readBitSlice base (wordOffset k w idx) (bitOffset k w idx) k w mem

/-- Write `val` (`< 2 ^ k`) into the `k`-bit entry at index `idx` of bit-packed array at `base`. -/
@[expose]
def writePacked (base k w : ℕ) (mem : ℕ → ℕ) (idx val : ℕ) : ℕ → ℕ :=
  writeBitSlice base (wordOffset k w idx) (bitOffset k w idx) k w mem val

/-- Every value returned by `readPacked base k w mem idx` fits in `k` bits (`< 2 ^ k`). -/
theorem readPacked_lt (base k w : ℕ) (mem : ℕ → ℕ) (idx : ℕ) :
    readPacked base k w mem idx < 2 ^ k :=
  readBitSlice_lt _ _ _ _ _ _

/-- Reading from zeroed words returns `0`. -/
theorem readPacked_zero {base k w : ℕ} {mem : ℕ → ℕ} {idx : ℕ}
    (h0 : mem (base + wordOffset k w idx) = 0)
    (h1 : mem (base + wordOffset k w idx + 1) = 0) :
    readPacked base k w mem idx = 0 :=
  readBitSlice_zero h0 h1

/-- Reading index `idx` immediately after writing `val < 2 ^ k` at `idx` returns `val`. -/
theorem readPacked_writePacked_self (base k w : ℕ) (mem : ℕ → ℕ) (idx : ℕ) {val : ℕ}
    (hval : val < 2 ^ k) :
    readPacked base k w (writePacked base k w mem idx val) idx = val :=
  readBitSlice_writeBitSlice_self _ _ _ _ _ _ hval

/-- Reading index `idx' ≠ idx` after writing at `idx` returns the original value at `idx'`. -/
theorem readPacked_writePacked_of_ne {base k w : ℕ} (hw : 0 < w) (mem : ℕ → ℕ)
    {idx idx' : ℕ} (hne : idx' ≠ idx) (val : ℕ) :
    readPacked base k w (writePacked base k w mem idx val) idx' =
      readPacked base k w mem idx' := by
  refine readBitSlice_writeBitSlice_of_disjoint (bitOffset_lt hw) (bitOffset_lt hw) ?_ mem val
  rw [wordOffset_mul_add_bitOffset, wordOffset_mul_add_bitOffset]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inr (Nat.add_one_mul idx' k ▸ Nat.mul_le_mul_right k hlt)
  · exact Or.inl (Nat.add_one_mul idx k ▸ Nat.mul_le_mul_right k hgt)

/-- A packed write updates the bounded logical array and preserves its zero padding. -/
theorem readPacked_writePacked_bounded {base N k w idx val : ℕ}
    (hw : 0 < w) (hidx : idx < N) (hval : val < 2 ^ k) (mem : ℕ → ℕ) :
    (fun j => if j < N then readPacked base k w (writePacked base k w mem idx val) j else 0) =
      Function.update (fun j => if j < N then readPacked base k w mem j else 0) idx val := by
  refine Function.eq_update_iff.mpr ⟨?_, fun j hj => ?_⟩
  · simpa only [hidx, ↓reduceIte] using readPacked_writePacked_self base k w mem idx hval
  · split_ifs
    · exact readPacked_writePacked_of_ne hw mem hj val
    · rfl

/-- Writing at `idx < N` leaves all memory addresses outside `[base, base + packedWords N k w)`
unchanged. -/
theorem writePacked_outside {base N k w : ℕ} (hw : 0 < w) (mem : ℕ → ℕ)
    {idx : ℕ} (hidx : idx < N) (val : ℕ) {addr : ℕ}
    (haddr : ¬(base ≤ addr ∧ addr < base + packedWords N k w)) :
    writePacked base k w mem idx val addr = mem addr := by
  have := wordOffset_add_one_lt_packedWords (N := N) (k := k) hw hidx
  exact writeBitSlice_outside (by omega) (by omega)

/-- `readPacked` depends only on memory addresses in `[base, base + packedWords N k w)`. -/
theorem readPacked_congr {base N k w : ℕ} (hw : 0 < w) {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ addr, base ≤ addr ∧ addr < base + packedWords N k w → mem₁ addr = mem₂ addr)
    {idx : ℕ} (hidx : idx < N) :
    readPacked base k w mem₁ idx = readPacked base k w mem₂ idx := by
  have := wordOffset_add_one_lt_packedWords (N := N) (k := k) hw hidx
  exact readBitSlice_congr (h _ ⟨by omega, by omega⟩) (h _ ⟨by omega, by omega⟩)

/-- `readPacked` on `[off_r, off_r + packedWords N_r k_r w)` is invariant under `writePacked` on a
disjoint segment `[off_w, off_w + packedWords N_w k_w w)`. -/
theorem readPacked_writePacked_disjoint {off_r N_r k_r off_w N_w k_w w idx_r idx_w val : ℕ}
    {mem : ℕ → ℕ} (hw : 0 < w) (hr : idx_r < N_r) (hw_idx : idx_w < N_w)
    (hdisj : off_r + packedWords N_r k_r w ≤ off_w ∨ off_w + packedWords N_w k_w w ≤ off_r) :
    readPacked off_r k_r w (writePacked off_w k_w w mem idx_w val) idx_r =
      readPacked off_r k_r w mem idx_r :=
  readPacked_congr hw
    (fun _ ⟨ha1, ha2⟩ => writePacked_outside hw mem hw_idx val (by omega)) hr

/-- Updating a single plain word at `addr < off_r` or `off_r + packedWords N_r k_r w ≤ addr`
leaves `readPacked off_r k_r w` unchanged on `0 .. N_r - 1`. -/
theorem readPacked_update_outside {off_r N_r k_r w addr val idx : ℕ} {mem : ℕ → ℕ}
    (hw : 0 < w) (hidx : idx < N_r)
    (ha : addr < off_r ∨ off_r + packedWords N_r k_r w ≤ addr) :
    readPacked off_r k_r w (Function.update mem addr val) idx =
      readPacked off_r k_r w mem idx :=
  readPacked_congr hw
    (fun _ ⟨ha1, ha2⟩ => Function.update_of_ne (by omega) val mem) hidx

/-- Reading `idx < N` from a packed segment whose backing words are all `0` returns `0`. -/
theorem readPacked_eq_zero_of_zero_range {arrBase N k w idx : ℕ} {mem : ℕ → ℕ}
    (hw : 0 < w) (hidx : idx < N)
    (hz : ∀ a, arrBase ≤ a → a < arrBase + packedWords N k w → mem a = 0) :
    readPacked arrBase k w mem idx = 0 := by
  have hlt := wordOffset_add_one_lt_packedWords (k := k) hw hidx
  exact readPacked_zero (hz _ (by omega) (by omega)) (hz _ (by omega) (by omega))

/-- Whenever `k ≤ w` and `0 < highWidth k w idx`, `lowWidth k w idx < w`. -/
theorem lowWidth_lt_of_highWidth_pos {k w idx : ℕ} (hkw : k ≤ w)
    (hh : 0 < highWidth k w idx) :
    lowWidth k w idx < w := by
  have hsum := lowWidth_add_highWidth k w idx
  omega

/-- If `x < 2 ^ a` and `a + b ≤ w`, then `x <<< b < 2 ^ w`. -/
theorem shiftLeft_lt_two_pow_of_lt {x a b w : ℕ} (hx : x < 2 ^ a) (hab : a + b ≤ w) :
    x <<< b < 2 ^ w :=
  (Nat.shiftLeft_lt hx).trans_le (Nat.pow_le_pow_right two_pos hab)

/-- `writeBitSlice base wOff bOff k w mem val` preserves word-boundedness (`< 2 ^ w`) at every
memory address whenever `k ≤ w`. -/
theorem writeBitSlice_lt_two_pow {base wOff bOff k w : ℕ} (hkw : k ≤ w)
    {mem : ℕ → ℕ} (hmem : ∀ addr, mem addr < 2 ^ w) (val addr : ℕ) :
    writeBitSlice base wOff bOff k w mem val addr < 2 ^ w := by
  have upd_lt {f : ℕ → ℕ} (hf : ∀ a, f a < 2 ^ w) {u d : ℕ} (hd : d < 2 ^ w) (a : ℕ) :
      Function.update f u (f u ^^^ d) a < 2 ^ w := by
    rcases eq_or_ne a u with rfl | hne
    · rw [Function.update_self]
      exact Nat.xor_lt_two_pow (hf _) hd
    · rw [Function.update_of_ne hne]
      exact hf a
  have h1 : k - min k (w - bOff) ≤ w := by omega
  by_cases hb : bOff < w
  · have h0 : bOff + min k (w - bOff) ≤ w := by omega
    exact upd_lt (upd_lt hmem (by fits)) (by fits) addr
  · have hk0 : min k (w - bOff) = 0 := by omega
    have hlow : ((((mem (base + wOff) >>> bOff) &&& (2 ^ min k (w - bOff) - 1)) ^^^
        (val &&& (2 ^ min k (w - bOff) - 1))) <<< bOff) < 2 ^ w := by
      simp [hk0]
    exact upd_lt (upd_lt hmem hlow) (by fits) addr

/-- `writePacked base k w mem idx val` preserves word-boundedness (`< 2 ^ w`) at every memory
address whenever `k ≤ w`. -/
theorem writePacked_lt_two_pow {base k w : ℕ} (hkw : k ≤ w) {mem : ℕ → ℕ}
    (hmem : ∀ addr, mem addr < 2 ^ w) (idx val : ℕ) (addr : ℕ) :
    writePacked base k w mem idx val addr < 2 ^ w :=
  writeBitSlice_lt_two_pow hkw hmem val addr

/-! ## Section 4: Structured Word-RAM programs (`readPackedCode` and `writePackedCode`) -/

open Cslib.WordRAM Cslib.WordRAM.ExactLog

/-- First half of `addrSetupCode`: given `reg 0 = base + offset`, `reg 1 = idx`, `reg 8 = w`, and
`reg 9 = k`, computes `addr₀` (`reg 3`), `addr₁` (`reg 4`), and `bOff` (`reg 5`) in `10`
deterministic instructions while preserving `reg 0, 1, 2, 8, 9`. -/
@[expose] def offsetSetupCode : Code .exact 10 :=
  .seq (.op (.exactBin .div 3 1 8))
  (.seq (.op (.exactBin .mul 3 3 9))
  (.seq (.op (.exactBin .mod 5 1 8))
  (.seq (.op (.exactBin .mul 5 5 9))
  (.seq (.op (.exactBin .div 4 5 8))
  (.seq (.op (.exactBin .add 3 3 4))
  (.seq (.op (.exactBin .mod 5 5 8))
  (.seq (.op (.exactBin .add 3 0 3))
  (.seq (.op (.const 4 1))
        (.op (.exactBin .add 4 3 4))))))))))

/-- Second half of `addrSetupCode`: given `reg 5 = bOff`, `reg 8 = w`, and `reg 9 = k`, computes
`k₀` (`reg 6`), `mask₀ = 2 ^ k₀ - 1` (`reg 7`), and `mask₁ = 2 ^ k₁ - 1` (`reg 8`) in at most
`15` deterministic instructions without overflowing `< 2 ^ w` even when `k₀ = w`. -/
@[expose] def maskSetupCode : Code .exact 10 :=
  .seq (.op (.exactBin .sub 6 8 5))
  (.seq (.branch (.lt 9 6) (.op (.copy 6 9)) (.op (.copy 6 6)))
  (.seq (.op (.exactBin .sub 8 9 6))
  (.seq (.op (.const 9 1))
  (.seq (.op (.exactBin .shiftLeft 8 9 8))
  (.seq (.op (.exactBin .sub 8 8 9))
  (.seq (.op (.const 7 0))
        (.branch (.eq 6 7)
          (.op (.copy 7 7))
          (.seq (.op (.exactBin .sub 7 6 9))
          (.seq (.op (.exactBin .shiftLeft 7 9 7))
          (.seq (.op (.exactBin .sub 9 7 9))
                (.op (.exactBin .add 7 7 9))))))))))))

/-- Parameter-free address and bit-mask setup subprogram on `Data 10`:
Given `reg 0 = base + offset`, `reg 1 = idx`, `reg 8 = w`, and `reg 9 = k` (preserving
`reg 0, 1, 2`), computes:
* `reg 3 = base + offset + wordOffset k w idx`,
* `reg 4 = base + offset + wordOffset k w idx + 1`,
* `reg 5 = bitOffset k w idx`,
* `reg 6 = lowWidth k w idx`,
* `reg 7 = 2 ^ lowWidth k w idx - 1`,
* `reg 8 = 2 ^ highWidth k w idx - 1`. -/
@[expose] def addrSetupCode : Code .exact 10 :=
  .seq offsetSetupCode maskSetupCode

/-- Read suffix on `Data 10` after `addrSetupCode`: loads the two words at `reg 3` and `reg 4`,
extracts and combines the low and high bit slices into `reg 2`. -/
@[expose] def readPackedFinishCode : Code .exact 10 :=
  .seq (.op (.load 9 3))
  (.seq (.op (.exactBin .shiftRight 9 9 5))
  (.seq (.op (.exactBin .and 9 9 7))
  (.seq (.op (.load 2 4))
  (.seq (.op (.const 7 0))
  (.seq (.op (.exactBin .shiftRight 2 2 7))
  (.seq (.op (.exactBin .and 2 2 8))
  (.seq (.op (.exactBin .shiftLeft 2 2 6))
        (.op (.exactBin .xor 2 9 2)))))))))

/-- Parameter-free structured Word-RAM program on `Data 10` that reads
`readPacked (base + offset) k w mem idx` into `reg 2`, given `reg 0 = base + offset`, `reg 1 = idx`,
`reg 8 = w`, and `reg 9 = k`, preserving `reg 0`, `reg 1`, and `mem`. -/
@[expose] def readPackedCode : Code .exact 10 :=
  .seq addrSetupCode readPackedFinishCode

/-- Write suffix on `Data 10` after `addrSetupCode`: updates the low bit slice at `reg 3` and the
high bit slice at `reg 4` from `reg 2 = val`, preserving `reg 0, 1, 2`. -/
@[expose] def writePackedFinishCode : Code .exact 10 :=
  .seq (.op (.load 9 3))
  (.seq (.op (.exactBin .shiftRight 9 9 5))
  (.seq (.op (.exactBin .and 9 9 7))
  (.seq (.op (.exactBin .and 7 2 7))
  (.seq (.op (.exactBin .xor 9 9 7))
  (.seq (.op (.exactBin .shiftLeft 9 9 5))
  (.seq (.op (.load 7 3))
  (.seq (.op (.exactBin .xor 9 7 9))
  (.seq (.op (.store 3 9))
  (.seq (.op (.const 5 0))
  (.seq (.op (.load 9 4))
  (.seq (.op (.exactBin .shiftRight 9 9 5))
  (.seq (.op (.exactBin .and 9 9 8))
  (.seq (.op (.exactBin .shiftRight 7 2 6))
  (.seq (.op (.exactBin .and 7 7 8))
  (.seq (.op (.exactBin .xor 9 9 7))
  (.seq (.op (.exactBin .shiftLeft 9 9 5))
  (.seq (.op (.load 7 4))
  (.seq (.op (.exactBin .xor 9 7 9))
        (.op (.store 4 9))))))))))))))))))))

/-- Parameter-free structured Word-RAM program on `Data 10` that writes `val` (`reg 2`) at `idx`
(`reg 1`) of the bit-packed array at `base + offset` (`reg 0 = base + offset`, `reg 8 = w`,
`reg 9 = k`), preserving `reg 0, 1, 2`. -/
@[expose] def writePackedCode : Code .exact 10 :=
  .seq addrSetupCode writePackedFinishCode

/-- `offsetSetupCode` executes deterministically in `10` instructions. -/
theorem offsetSetupCode_execWithin {base offset N k w idx : ℕ} {x : Data 10}
    (hw : 0 < w) (hkw : k ≤ w) (hidx : idx < N)
    (hbase : x.regs 0 = base + offset) (hr1 : x.regs 1 = idx)
    (hr8 : x.regs 8 = w) (hr9 : x.regs 9 = k)
    (hfit_idx : Fits w idx)
    (hfit_end : Fits w (base + offset + packedWords N k w)) :
    ∃ x₁ : Data 10,
      Exec w offsetSetupCode x x₁ 10 ∧
      x₁.mem = x.mem ∧
      x₁.regs 0 = base + offset ∧
      x₁.regs 1 = idx ∧
      x₁.regs 2 = x.regs 2 ∧
      x₁.regs 3 = base + offset + wordOffset k w idx ∧
      x₁.regs 4 = base + offset + wordOffset k w idx + 1 ∧
      x₁.regs 5 = bitOffset k w idx ∧
      x₁.regs 8 = w ∧
      x₁.regs 9 = k := by
  have hlt1 := wordOffset_add_one_lt_packedWords (N := N) (k := k) hw hidx
  have hfit_div_mul : Fits w ((idx / w) * k) :=
    (hfit_end.of_le (by omega : wordOffset k w idx ≤ base + offset + packedWords N k w)).of_le
      (Nat.le_add_right _ _)
  have hfit_mod_mul : Fits w ((idx % w) * k) := mod_mul_lt_two_pow hw hkw idx
  have hbOff_lt := bitOffset_lt (k := k) (idx := idx) hw
  have hwo : (idx / w) * k + ((idx % w) * k) / w = wordOffset k w idx := rfl
  have hbo : ((idx % w) * k) % w = bitOffset k w idx := rfl
  wram_exec [offsetSetupCode, hbase, hr1, hr8, hr9, hwo, hbo]
  wram_simp [hbase, hr1, hr8, hr9]

/-- `addrSetupCode` executes deterministically in at most `25` instructions. -/
theorem addrSetupCode_execWithin {base offset N k w idx : ℕ} {x : Data 10}
    (hw : 0 < w) (hkw : k ≤ w) (hidx : idx < N)
    (hbase : x.regs 0 = base + offset) (hr1 : x.regs 1 = idx)
    (hr8 : x.regs 8 = w) (hr9 : x.regs 9 = k)
    (hfit_idx : Fits w idx)
    (hfit_end : Fits w (base + offset + packedWords N k w)) :
    ∃ x₁ : Data 10,
      ExecWithin w addrSetupCode x x₁ 25 ∧
      x₁.mem = x.mem ∧
      x₁.regs 0 = base + offset ∧
      x₁.regs 1 = idx ∧
      x₁.regs 2 = x.regs 2 ∧
      x₁.regs 3 = base + offset + wordOffset k w idx ∧
      x₁.regs 4 = base + offset + wordOffset k w idx + 1 ∧
      x₁.regs 5 = bitOffset k w idx ∧
      x₁.regs 6 = lowWidth k w idx ∧
      x₁.regs 7 = 2 ^ lowWidth k w idx - 1 ∧
      x₁.regs 8 = 2 ^ highWidth k w idx - 1 := by
  obtain ⟨s14, he_off, hmem14, hs14_0, hs14_1, hs14_2, hs14_3, hs14_4, hs14_5, hs14_8, hs14_9⟩ :=
    offsetSetupCode_execWithin hw hkw hidx hbase hr1 hr8 hr9 hfit_idx hfit_end
  have hbOff_lt : bitOffset k w idx < w := bitOffset_lt hw
  have hk0_le_k : lowWidth k w idx ≤ k := Nat.min_le_left _ _
  have hk1_lt_w : highWidth k w idx < w := highWidth_lt hw hkw
  have hk1 : k - lowWidth k w idx = highWidth k w idx := rfl
  have hsum : ¬lowWidth k w idx = 0 →
      2 ^ (lowWidth k w idx - 1) + (2 ^ (lowWidth k w idx - 1) - 1) = 2 ^ lowWidth k w idx - 1 := by
    intro h
    have : 2 ^ lowWidth k w idx = 2 ^ (lowWidth k w idx - 1) * 2 := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]
    have := @Nat.one_le_two_pow (lowWidth k w idx - 1)
    omega
  refine WP.exists_execWithin ?_
  unfold addrSetupCode maskSetupCode
  refine WP.seq (WP.of_execWithin he_off.within ?_)
  wram_exec -split [hs14_5, hs14_8]
  refine WP.cut (fun y t => t ≤ 3 ∧
    y = (s14.set 6 (w - bitOffset k w idx)).set 6 (lowWidth k w idx)) ?_ ?_
  · wram_exec [hs14_9]
    · rw [lowWidth, Nat.min_eq_left hc.le]
    · rw [lowWidth, Nat.min_eq_right (by omega)]
  · rintro y t ⟨ht, rfl⟩
    wram_exec [hs14_9, hk1, hsum, Nat.one_shiftLeft, Nat.one_le_two_pow]
    all_goals wram_simp [hs14_0, hs14_1, hs14_2, hs14_3, hs14_4, hs14_5, hmem14, hc, pow_zero]

private theorem execBounded_seq_exists {w L T₁ T₂ : ℕ} {c₁ c₂ : Code .exact 10}
    {x x₁ : Data 10} {P : Data 10 → Prop}
    (h₁ : ExecBounded w L c₁ x x₁ T₁)
    (h₂ : ∃ x₂, ExecBounded w L c₂ x₁ x₂ T₂ ∧ P x₂) :
    ∃ x₂, ExecBounded w L (.seq c₁ c₂) x x₂ (T₁ + T₂) ∧ P x₂ :=
  let ⟨x₂, hx₂, hp⟩ := h₂
  ⟨x₂, h₁.seq hx₂, hp⟩

/-- `readPackedCode` executes deterministically in at most `34` instructions with every memory load
strictly below frontier `L`, placing `readPacked (base + offset) k w x.mem idx` into `reg 2` while
preserving `reg 0`, `reg 1`, and `x.mem`. -/
theorem readPackedCode_execBounded {base offset N k w idx L : ℕ} {x : Data 10}
    (hw : 0 < w) (hkw : k ≤ w) (hidx : idx < N) (hx : x.Bounded w)
    (hbase : x.regs 0 = base + offset) (hr1 : x.regs 1 = idx)
    (hr8 : x.regs 8 = w) (hr9 : x.regs 9 = k)
    (hfit_end : Fits w (base + offset + packedWords N k w))
    (hbound₁ : base + offset + wordOffset k w idx + 1 < L) :
    ∃ x₂ : Data 10,
      ExecBounded w L readPackedCode x x₂ 34 ∧
      x₂.mem = x.mem ∧
      x₂.regs 0 = base + offset ∧
      x₂.regs 1 = idx ∧
      x₂.regs 2 = readPacked (base + offset) k w x.mem idx := by
  obtain ⟨x₁, hex₁, hmem₁, hr0, hr1', _, hr3, hr4, hr5, hr6, hr7, hr8'⟩ :=
    addrSetupCode_execWithin hw hkw hidx hbase hr1 hr8 hr9 (hr1 ▸ hx.1 1) hfit_end
  have hx₁ : x₁.Bounded w := hex₁.bounded hx
  have hsum := lowWidth_add_highWidth k w idx
  have hreg_addr : IsRegOnlyCode addrSetupCode := by
    simp [addrSetupCode, offsetSetupCode, maskSetupCode, IsRegOnlyCode, IsRegOnlyOp, Op.exactBin]
  let s₁ := x₁.set 9 (x₁.mem (x₁.regs 3))
  have hl0 : ExecBounded w L (.op (B := .exact) (.load 9 3)) x₁ s₁ 1 :=
    ExecBounded.load (hr3.symm ▸ Nat.lt_of_succ_lt hbound₁)
  have hs₁ : s₁.Bounded w := hl0.bounded hx₁
  let s₂ := s₁.set 9 (s₁.regs 9 >>> s₁.regs 5)
  have hsr : ExecBounded w L (.op (.exactBin .shiftRight 9 9 5)) s₁ s₂ 1 :=
    ExecBounded.op trivial (by
      rw [Op.eval_exactBin, BinOp.evalExact]
      exact Data.put_of_fits ((Nat.shiftRight_le _ _).trans_lt (hs₁.1 9)))
  let s₃ := s₂.set 9 (s₂.regs 9 &&& s₂.regs 7)
  have hand : ExecBounded w L (.op (.exactBin .and 9 9 7)) s₂ s₃ 1 :=
    ExecBounded.op trivial (by
      rw [Op.eval_exactBin, BinOp.evalExact]
      exact Data.put_of_fits (Nat.and_lt_two_pow _ ((hsr.bounded hs₁).1 7)))
  let s₄ := s₃.set 2 (s₃.mem (s₃.regs 4))
  have hl1 : ExecBounded w L (.op (B := .exact) (.load 2 4)) s₃ s₄ 1 :=
    ExecBounded.load <| by
      wram_simp [s₃, s₂, s₁, hr4]
      exact hbound₁
  unfold readPackedCode readPackedFinishCode
  refine execBounded_seq_exists (T₁ := 25) (T₂ := 9)
    (ExecBounded.of_execWithin_regOnly hreg_addr hex₁) <|
    execBounded_seq_exists (T₁ := 1) (T₂ := 8) hl0 <|
    execBounded_seq_exists (T₁ := 1) (T₂ := 7) hsr <|
    execBounded_seq_exists (T₁ := 1) (T₂ := 6) hand <|
    execBounded_seq_exists (T₁ := 1) (T₂ := 5) hl1 ?_
  have h4_0 : s₄.regs 0 = base + offset := by wram_simp [s₄, s₃, s₂, s₁, hr0]
  have h4_1 : s₄.regs 1 = idx := by wram_simp [s₄, s₃, s₂, s₁, hr1']
  have h4_2 : s₄.regs 2 = x.mem (base + offset + wordOffset k w idx + 1) := by
    wram_simp [s₄, s₃, s₂, s₁, hr4, hmem₁]
  have h4_6 : s₄.regs 6 = lowWidth k w idx := by wram_simp [s₄, s₃, s₂, s₁, hr6]
  have h4_8 : s₄.regs 8 = 2 ^ highWidth k w idx - 1 := by wram_simp [s₄, s₃, s₂, s₁, hr8']
  have h4_9 : s₄.regs 9 = (x.mem (base + offset + wordOffset k w idx) >>> bitOffset k w idx) &&&
      (2 ^ lowWidth k w idx - 1) := by wram_simp [s₄, s₃, s₂, s₁, hr3, hr5, hr7, hmem₁]
  have h4_m : s₄.mem = x.mem := by wram_simp [s₄, s₃, s₂, s₁, hmem₁]
  refine (fun ⟨x₂, htail, hrest⟩ => ⟨x₂, ExecBounded.of_execWithin_regOnly (by
    simp [IsRegOnlyCode, IsRegOnlyOp, Op.exactBin]) htail, hrest⟩) (WP.exists_execWithin ?_)
  wram_exec [h4_0, h4_1, h4_2, h4_6, h4_8, h4_9, h4_m]
  wram_simp [h4_0, h4_1, h4_m, readPacked, readBitSlice]
  rfl

private theorem execBounded_exactBin {w L : ℕ} {op : BinOp} {d s₁ s₂ : Fin 10} {x : Data 10}
    (hev : op.evalExact (x.regs s₁) (x.regs s₂) = some (op.eval (x.regs s₁) (x.regs s₂)))
    (hfit : Fits w (op.eval (x.regs s₁) (x.regs s₂))) :
    ExecBounded w L (.op (.exactBin op d s₁ s₂)) x
      (x.set d (op.eval (x.regs s₁) (x.regs s₂))) 1 :=
  ExecBounded.op trivial (by
    rw [Op.eval_exactBin, hev]
    exact Data.put_of_fits hfit)

private theorem readMaskSlice_execBounded
    {w L addr bOff len : ℕ} {reg_addr reg_mask : Fin 10} {x₀ : Data 10}
    (hx₀ : x₀.Bounded w) (hbound : addr < L)
    (h_mask_ne : reg_mask ≠ 9)
    (haddr : x₀.regs reg_addr = addr) (hbOff : x₀.regs 5 = bOff)
    (hmask : x₀.regs reg_mask = 2 ^ len - 1) :
    ∃ s₃ : Data 10,
      (∀ {c_rest : Code .exact 10} {T_rest : ℕ} {x₂ : Data 10},
        ExecBounded w L c_rest s₃ x₂ T_rest →
        ExecBounded w L
          (.seq (.op (.load 9 reg_addr))
          (.seq (.op (.exactBin .shiftRight 9 9 5))
          (.seq (.op (.exactBin .and 9 9 reg_mask)) c_rest))) x₀ x₂ (3 + T_rest)) ∧
      s₃.Bounded w ∧ s₃.mem = x₀.mem ∧
      s₃.regs 9 = (x₀.mem addr >>> bOff) &&& (2 ^ len - 1) ∧
      ∀ i, i ≠ 9 → s₃.regs i = x₀.regs i := by
  let s₁ := x₀.set 9 (x₀.mem (x₀.regs reg_addr))
  have h₁ : ExecBounded w L (.op (B := .exact) (.load 9 reg_addr)) x₀ s₁ 1 :=
    ExecBounded.load (haddr.symm ▸ hbound)
  let s₂ := s₁.set 9 (BinOp.shiftRight.eval (s₁.regs 9) (s₁.regs 5))
  have h₂ := execBounded_exactBin (w := w) (L := L) (op := .shiftRight) (d := 9) (s₁ := 9)
    (s₂ := 5) rfl ((Nat.shiftRight_le _ _).trans_lt ((h₁.bounded hx₀).1 9))
  let s₃ := s₂.set 9 (BinOp.and.eval (s₂.regs 9) (s₂.regs reg_mask))
  have h₃ := execBounded_exactBin (w := w) (L := L) (op := .and) (d := 9) (s₁ := 9)
    (s₂ := reg_mask) rfl (Nat.and_lt_two_pow _ ((h₂.bounded (h₁.bounded hx₀)).1 reg_mask))
  refine ⟨s₃, fun hrest => (h₁.seq (h₂.seq (h₃.seq hrest))).mono (by omega),
    h₃.bounded (h₂.bounded (h₁.bounded hx₀)), rfl, ?_, fun i hi => ?_⟩
  · wram_simp [s₃, s₂, s₁, haddr, hbOff, hmask, h_mask_ne]
  · wram_simp [s₃, s₂, s₁, hi]

private theorem writeWordSlicePrefix_execBounded
    {w L T_val T_tail addr bOff len maskedVal : ℕ}
    {reg_addr reg_mask : Fin 10} (wrap_val : Code .exact 10 → Code .exact 10)
    {c_tail : Code .exact 10} {x₀ : Data 10} {P : Data 10 → Prop}
    (hx₀ : x₀.Bounded w) (hbound : addr < L) (hlen : bOff + len ≤ w)
    (hmv : maskedVal < 2 ^ len)
    (h_addr_ne : reg_addr ≠ 7 ∧ reg_addr ≠ 9) (h_mask_ne : reg_mask ≠ 9)
    (haddr : x₀.regs reg_addr = addr) (hbOff : x₀.regs 5 = bOff)
    (hmask : x₀.regs reg_mask = 2 ^ len - 1)
    (hc_val : ∀ {c_rest : Code .exact 10} {T_rest : ℕ} (u : Data 10),
      u.Bounded w → (∀ i, i ≠ 9 → u.regs i = x₀.regs i) →
      (∀ v : Data 10, v.Bounded w → v.mem = u.mem →
        v.regs 7 = maskedVal → v.regs 9 = u.regs 9 →
        (∀ i, i ≠ 7 → v.regs i = u.regs i) →
        ∃ x₂, ExecBounded w L c_rest v x₂ T_rest ∧ P x₂) →
      ∃ x₂, ExecBounded w L (wrap_val c_rest) u x₂ (T_val + T_rest) ∧ P x₂)
    (htail : ∀ s₈ : Data 10, s₈.Bounded w → s₈.mem = x₀.mem →
      s₈.regs reg_addr = addr →
      s₈.regs 9 = x₀.mem addr ^^^
        ((((x₀.mem addr >>> bOff) &&& (2 ^ len - 1)) ^^^ maskedVal) <<< bOff) →
      (∀ i, i ≠ 7 → i ≠ 9 → s₈.regs i = x₀.regs i) →
      ∃ x₂, ExecBounded w L c_tail s₈ x₂ T_tail ∧ P x₂) :
    ∃ x₂, ExecBounded w L
      (.seq (.op (.load 9 reg_addr))
      (.seq (.op (.exactBin .shiftRight 9 9 5))
      (.seq (.op (.exactBin .and 9 9 reg_mask))
      (wrap_val
      (.seq (.op (.exactBin .xor 9 9 7))
      (.seq (.op (.exactBin .shiftLeft 9 9 5))
      (.seq (.op (.load 7 reg_addr))
      (.seq (.op (.exactBin .xor 9 7 9)) c_tail)))))))) x₀ x₂ (7 + T_val + T_tail) ∧ P x₂ := by
  obtain ⟨s₃, h₃_wrap, hx₃, hmem₃, hr3_9, hs₃_other⟩ :=
    readMaskSlice_execBounded hx₀ hbound h_mask_ne haddr hbOff hmask
  obtain ⟨x₂, hval_rest, hp⟩ := hc_val (T_rest := 4 + T_tail) s₃ hx₃ hs₃_other
      fun s₄ hx₄ hmem₄ hr4_7 hr4_9 hr4_other => by
    let s₅ := s₄.set 9 (BinOp.xor.eval (s₄.regs 9) (s₄.regs 7))
    have h₅ := execBounded_exactBin (w := w) (L := L) (op := .xor) (d := 9) (s₁ := 9) (s₂ := 7)
      rfl (Nat.xor_lt_two_pow (hx₄.1 9) (hx₄.1 7))
    have hs₅_9 : s₅.regs 9 = ((x₀.mem addr >>> bOff) &&& (2 ^ len - 1)) ^^^ maskedVal := by
      wram_simp [s₅, hr4_9, hr3_9, hr4_7]
    have hs₅_5 : s₅.regs 5 = bOff := by
      wram_simp [s₅, hr4_other 5 (by decide), hs₃_other 5 (by decide), hbOff]
    have hs₅_addr : s₅.regs reg_addr = addr := by
      wram_simp [s₅, h_addr_ne.2, hr4_other reg_addr h_addr_ne.1,
        hs₃_other reg_addr h_addr_ne.2, haddr]
    have hs₅_mem : s₅.mem = x₀.mem := by wram_simp [s₅, hmem₄, hmem₃]
    let s₆ := s₅.set 9 (BinOp.shiftLeft.eval (s₅.regs 9) (s₅.regs 5))
    have h₆ := execBounded_exactBin (w := w) (L := L) (op := .shiftLeft) (d := 9) (s₁ := 9)
      (s₂ := 5) rfl (by
        rw [BinOp.eval, hs₅_9, hs₅_5]
        exact shiftLeft_lt_two_pow_of_lt
          (Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _) hmv) (by omega))
    let s₇ := s₆.set 7 (s₆.mem (s₆.regs reg_addr))
    have h₇ : ExecBounded w L (.op (B := .exact) (.load 7 reg_addr)) s₆ s₇ 1 :=
      ExecBounded.load (by
        wram_simp [s₆, h_addr_ne.2, hs₅_addr]
        exact hbound)
    let s₈ := s₇.set 9 (BinOp.xor.eval (s₇.regs 7) (s₇.regs 9))
    have h₈ := execBounded_exactBin (w := w) (L := L) (op := .xor) (d := 9) (s₁ := 7) (s₂ := 9)
      rfl (Nat.xor_lt_two_pow ((h₇.bounded (h₆.bounded (h₅.bounded hx₄))).1 7)
        ((h₇.bounded (h₆.bounded (h₅.bounded hx₄))).1 9))
    have hs₈_9 : s₈.regs 9 = x₀.mem addr ^^^
        ((((x₀.mem addr >>> bOff) &&& (2 ^ len - 1)) ^^^ maskedVal) <<< bOff) := by
      wram_simp [s₈, s₇, s₆, hs₅_mem, hs₅_addr, hs₅_9, hs₅_5]
    have hs₈_other : ∀ i, i ≠ 7 → i ≠ 9 → s₈.regs i = x₀.regs i := by
      intro i hi7 hi9
      wram_simp [s₈, s₇, s₆, s₅, hi7, hi9, hr4_other i hi7, hs₃_other i hi9]
    obtain ⟨x₂, htail', hp⟩ := htail s₈ (h₈.bounded (h₇.bounded (h₆.bounded (h₅.bounded hx₄))))
      (by wram_simp [s₈, s₇, s₆, hs₅_mem]) (by wram_simp [s₈, s₇, s₆, hs₅_addr, h_addr_ne.1,
        h_addr_ne.2]) hs₈_9 hs₈_other
    exact ⟨x₂, (h₅.seq (h₆.seq (h₇.seq (h₈.seq htail')))).mono (by omega), hp⟩
  exact ⟨x₂, (h₃_wrap hval_rest).mono (by omega), hp⟩

private theorem writePackedHigh_execBounded
    {w L addr₁ k₀ k₁ val : ℕ} {s₉ : Data 10}
    (hs₉ : s₉.Bounded w) (hbound₁ : addr₁ < L) (hk1 : k₁ ≤ w)
    (hr2 : s₉.regs 2 = val) (hr4 : s₉.regs 4 = addr₁)
    (hr6 : s₉.regs 6 = k₀) (hr8 : s₉.regs 8 = 2 ^ k₁ - 1) :
    ∃ x₂, ExecBounded w L
      (.seq (.op (.const 5 0))
      (.seq (.op (.load 9 4))
      (.seq (.op (.exactBin .shiftRight 9 9 5))
      (.seq (.op (.exactBin .and 9 9 8))
      (.seq (.op (.exactBin .shiftRight 7 2 6))
      (.seq (.op (.exactBin .and 7 7 8))
      (.seq (.op (.exactBin .xor 9 9 7))
      (.seq (.op (.exactBin .shiftLeft 9 9 5))
      (.seq (.op (.load 7 4))
      (.seq (.op (.exactBin .xor 9 7 9))
            (.op (.store 4 9)))))))))))) s₉ x₂ 11 ∧
      x₂.mem = Function.update s₉.mem addr₁ (s₉.mem addr₁ ^^^
        ((((s₉.mem addr₁ >>> 0) &&& (2 ^ k₁ - 1)) ^^^
          ((val >>> k₀) &&& (2 ^ k₁ - 1))) <<< 0)) ∧
      x₂.regs 0 = s₉.regs 0 ∧ x₂.regs 1 = s₉.regs 1 ∧ x₂.regs 2 = val := by
  let s₁₀ := s₉.set 5 0
  have h₁₀ : ExecBounded w L (.op (B := .exact) (.const 5 0)) s₉ s₁₀ 1 :=
    ExecBounded.const (fits_zero w)
  have hs₁₀_2 : s₁₀.regs 2 = val := by wram_simp [s₁₀, hr2]
  have hs₁₀_4 : s₁₀.regs 4 = addr₁ := by wram_simp [s₁₀, hr4]
  have hs₁₀_5 : s₁₀.regs 5 = 0 := by wram_simp [s₁₀]
  have hs₁₀_6 : s₁₀.regs 6 = k₀ := by wram_simp [s₁₀, hr6]
  have hs₁₀_8 : s₁₀.regs 8 = 2 ^ k₁ - 1 := by wram_simp [s₁₀, hr8]
  refine execBounded_seq_exists (T₁ := 1) (T₂ := 10) h₁₀ ?_
  refine writeWordSlicePrefix_execBounded
    (fun rest => .seq (.op (.exactBin .shiftRight 7 2 6)) (.seq (.op (.exactBin .and 7 7 8)) rest))
    (bOff := 0) (T_val := 2) (T_tail := 1) (reg_addr := 4)
    (reg_mask := 8) (maskedVal := (val >>> k₀) &&& (2 ^ k₁ - 1))
    (h₁₀.bounded hs₉) hbound₁ (by omega) (Nat.and_two_pow_sub_one_lt _ _)
    (by decide) (by decide) hs₁₀_4 hs₁₀_5 hs₁₀_8 ?_ ?_
  · intro c_rest T_rest u hu hu_other hcont
    let v₁ := u.set 7 (BinOp.shiftRight.eval (u.regs 2) (u.regs 6))
    have hv₁ := execBounded_exactBin (w := w) (L := L) (op := .shiftRight) (d := 7) (s₁ := 2)
      (s₂ := 6) rfl ((Nat.shiftRight_le _ _).trans_lt (hu.1 2))
    let v₂ := v₁.set 7 (BinOp.and.eval (v₁.regs 7) (v₁.regs 8))
    have hv₂ := execBounded_exactBin (w := w) (L := L) (op := .and) (d := 7) (s₁ := 7) (s₂ := 8)
      rfl (Nat.and_lt_two_pow _ ((hv₁.bounded hu).1 8))
    have hv₂_7 : v₂.regs 7 = (val >>> k₀) &&& (2 ^ k₁ - 1) := by
      wram_simp [v₂, v₁, BinOp.eval, (hu_other 2 (by decide)).trans hs₁₀_2,
        (hu_other 6 (by decide)).trans hs₁₀_6, (hu_other 8 (by decide)).trans hs₁₀_8]
    obtain ⟨x₂, hrest, hp⟩ := hcont v₂ (hv₂.bounded (hv₁.bounded hu)) rfl hv₂_7
      (by wram_simp [v₂, v₁]) (fun i hi => by wram_simp [v₂, v₁, hi])
    exact ⟨x₂, (hv₁.seq (hv₂.seq hrest)).mono (by omega), hp⟩
  · intro t₈ ht₈ htmem₈ ht₈_4 ht₈_9 ht₈_other
    let t₉ := t₈.write (t₈.regs 4) (t₈.regs 9)
    have ht₉ : ExecBounded w L (.op (B := .exact) (.store 4 9)) t₈ t₉ 1 :=
      ExecBounded.store (ht₈_4.symm ▸ hbound₁)
    refine ⟨t₉, ht₉, ?_, ?_, ?_, ?_⟩
    · rw [Data.write_mem, htmem₈, ht₈_4, ht₈_9]
      rfl
    · wram_simp [t₉, ht₈_other 0 (by decide) (by decide), s₁₀]
    · wram_simp [t₉, ht₈_other 1 (by decide) (by decide), s₁₀]
    · wram_simp [t₉, ht₈_other 2 (by decide) (by decide), hs₁₀_2]

/-- `writePackedCode` runs in `≤ 45` instructions with all loads/stores `< L`, updating `x.mem` to
`writePacked (base + offset) k w x.mem idx val` and preserving `reg 0, 1, 2`. -/
theorem writePackedCode_execBounded {base offset N k w idx val L : ℕ} {x : Data 10}
    (hw : 0 < w) (hkw : k ≤ w) (hidx : idx < N) (hx : x.Bounded w)
    (hbase : x.regs 0 = base + offset) (hr1 : x.regs 1 = idx) (hr2 : x.regs 2 = val)
    (hr8 : x.regs 8 = w) (hr9 : x.regs 9 = k)
    (hfit_end : Fits w (base + offset + packedWords N k w))
    (hbound₁ : base + offset + wordOffset k w idx + 1 < L) :
    ∃ x₂ : Data 10,
      ExecBounded w L writePackedCode x x₂ 45 ∧
      x₂.mem = writePacked (base + offset) k w x.mem idx val ∧
      x₂.regs 0 = base + offset ∧
      x₂.regs 1 = idx ∧
      x₂.regs 2 = val := by
  obtain ⟨x₁, hex₁, hmem₁, hr0, hr1', hr2', hr3, hr4, hr5, hr6, hr7, hr8'⟩ :=
    addrSetupCode_execWithin hw hkw hidx hbase hr1 hr8 hr9 (hr1 ▸ hx.1 1) hfit_end
  have hsum := lowWidth_add_highWidth k w idx
  have hbo := bitOffset_add_lowWidth_le (k := k) (idx := idx) hw
  have hreg_addr : IsRegOnlyCode addrSetupCode := by
    simp [addrSetupCode, offsetSetupCode, maskSetupCode, IsRegOnlyCode, IsRegOnlyOp, Op.exactBin]
  unfold writePackedCode writePackedFinishCode
  refine execBounded_seq_exists (T₁ := 25) (T₂ := 20)
    (ExecBounded.of_execWithin_regOnly hreg_addr hex₁) ?_
  refine writeWordSlicePrefix_execBounded
    (fun rest => .seq (.op (.exactBin .and 7 2 7)) rest)
    (T_val := 1) (T_tail := 12) (reg_addr := 3)
    (reg_mask := 7) (maskedVal := val &&& (2 ^ lowWidth k w idx - 1)) (hex₁.bounded hx)
    (Nat.lt_of_succ_lt hbound₁) hbo (Nat.and_two_pow_sub_one_lt _ _) (by decide) (by decide)
    hr3 hr5 hr7 ?_ ?_
  · intro c_rest T_rest u hu hu_other hcont
    let v := u.set 7 (BinOp.and.eval (u.regs 2) (u.regs 7))
    have hv := execBounded_exactBin (w := w) (L := L) (op := .and) (d := 7) (s₁ := 2) (s₂ := 7)
      rfl (Nat.and_lt_two_pow _ (hu.1 7))
    have hv7 : v.regs 7 = val &&& (2 ^ lowWidth k w idx - 1) := by
      wram_simp [v, BinOp.eval, (hu_other 2 (by decide)).trans (hr2'.trans hr2),
        (hu_other 7 (by decide)).trans hr7]
    obtain ⟨x₂, hrest, hp⟩ := hcont v (hv.bounded hu) rfl hv7 rfl (fun i hi => by wram_simp [v, hi])
    exact ⟨x₂, (hv.seq hrest).mono (by omega), hp⟩
  · intro s₈ hs₈ hmem₈ hs₈_3 hs₈_9 hs₈_other
    let s₉ := s₈.write (s₈.regs 3) (s₈.regs 9)
    have h₉ : ExecBounded w L (.op (B := .exact) (.store 3 9)) s₈ s₉ 1 :=
      ExecBounded.store (hs₈_3.symm ▸ Nat.lt_of_succ_lt hbound₁)
    obtain ⟨x₂, hhigh, hmem₂, hr2_0, hr2_1, hr2_2⟩ := writePackedHigh_execBounded
      (addr₁ := base + offset + wordOffset k w idx + 1) (k₀ := lowWidth k w idx)
      (k₁ := highWidth k w idx) (val := val) (h₉.bounded hs₈) hbound₁ (by omega)
      (by wram_simp [s₉, hs₈_other 2 (by decide) (by decide), hr2'.trans hr2])
      (by wram_simp [s₉, hs₈_other 4 (by decide) (by decide), hr4])
      (by wram_simp [s₉, hs₈_other 6 (by decide) (by decide), hr6])
      (by wram_simp [s₉, hs₈_other 8 (by decide) (by decide), hr8'])
    refine ⟨x₂, h₉.seq hhigh, ?_, ?_, ?_, hr2_2⟩
    · rw [hmem₂, Data.write_mem, hmem₈, hs₈_3, hs₈_9, hmem₁]
      rfl
    · exact hr2_0.trans (by wram_simp [s₉, hs₈_other 0 (by decide) (by decide), hr0])
    · exact hr2_1.trans (by wram_simp [s₉, hs₈_other 1 (by decide) (by decide), hr1'])

/-- `writePackedCode` executes deterministically in at most `45` instructions, updating
`x.mem` to `writePacked (base + offset) k w x.mem idx val` while preserving `reg 0 = base + offset`,
`reg 1 = idx`, and `reg 2 = val`. -/
theorem writePackedCode_execWithin {base offset N k w idx val : ℕ} {x : Data 10}
    (hw : 0 < w) (hkw : k ≤ w) (hidx : idx < N)
    (hx : x.Bounded w)
    (hbase : x.regs 0 = base + offset) (hr1 : x.regs 1 = idx) (hr2 : x.regs 2 = val)
    (hr8 : x.regs 8 = w) (hr9 : x.regs 9 = k)
    (hfit_end : Fits w (base + offset + packedWords N k w)) :
    ∃ x₂ : Data 10,
      ExecWithin w writePackedCode x x₂ 45 ∧
      x₂.mem = writePacked (base + offset) k w x.mem idx val ∧
      x₂.regs 0 = base + offset ∧
      x₂.regs 1 = idx ∧
      x₂.regs 2 = val := by
  obtain ⟨x₂, hex, hmem, hr0, hr1', hr2'⟩ :=
    writePackedCode_execBounded hw hkw hidx hx hbase hr1 hr2 hr8 hr9 hfit_end (Nat.lt_succ_self _)
  exact ⟨x₂, hex.toExecWithin, hmem, hr0, hr1', hr2'⟩

end Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
