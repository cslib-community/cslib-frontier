/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Order.Interval.Set.Basic
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Ring

/-!
# Pure bit-slice and bit-packed array primitives over word memory

This file defines pure `ℕ → ℕ` bit-slice and bit-packed array primitives storing `N` entries of
`k` bits each (`0 ≤ k ≤ w`) across `packedWords N k w = ⌈N * k / w⌉ + 2` contiguous `w`-bit
machine words starting at address `base`.

To avoid intermediate arithmetic overflow `(idx * k ≥ 2^w)` when `idx < N < 2^w` approaches `2^w`
and `k ≤ w` is `Θ(w)` (so that `idx * k` can reach `2^w`), the word and bit offsets of index `idx`
are computed via the Euclidean decomposition `idx = (idx / w) * w + (idx % w)`:
* `wordOffset k w idx = (idx / w) * k + ((idx % w) * k) / w = (idx * k) / w`,
* `bitOffset k w idx = ((idx % w) * k) % w = (idx * k) % w`.
Because `(idx % w) * k ≤ (w - 1) * w < 2^w` holds for every word width `w ≥ 1`
(`pred_mul_self_lt_two_pow`), every intermediate value fits strictly inside `[0, 2^w)`.

Each `k`-bit entry at `(wOff, bOff)` splits into `lowWidth = min k (w - bOff)` low bits at offset
`bOff` of word `base + wOff` and `highWidth = k - lowWidth` high bits at offset `0` of word
`base + wOff + 1`, updated in place via bitwise XOR.

The declarations temporarily remain in `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray` so
downstream clients are unaffected; hoisting the namespace out of `Dictionary.WordRAM.BitPackedArray`
is deferred to a dedicated follow-up.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.packedWords`, `PackedBlock`,
  `wordOffset`, `bitOffset`, `lowWidth`, `highWidth`: space, block, and index-offset functions.
* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.readBitSlice`, `writeBitSlice`,
  `readPacked`, `writePacked`: pure bit-slice and bit-packed read/write operations on word memory
  `ℕ → ℕ`.

## Main results

* `packedWords_mono`, `div_add_packedWords_le`, `ceil_div_add_le`, `packedWords_add_le`,
  `mul_le_w_mul_packedWords`, `div_add_mul_packedWords_le`, `sum_mul_packedWords_le`,
  `packedWords_sum_le_of_disj`: monotonicity, ceiling-division subadditivity, and disjoint-segment
  bounds for `packedWords`.
* `pred_mul_self_lt_two_pow`, `mod_mul_lt_two_pow`: `(w - 1) * w < 2 ^ w` and
  `(idx % w) * k < 2 ^ w` for all `w ≥ 1` and `k ≤ w`.
* `wordOffset_eq_mul_div`, `bitOffset_eq_mul_mod`: equivalence of the overflow-free formula with
  `(idx * k) / w` and `(idx * k) % w`.
* `readBitSlice_congr`, `testBit_readBitSlice`, `writeBitSlice_outside`, `writeBitSlice_lt_two_pow`:
  two-word congruence, bit-level characterization, two-address frame, and word-boundedness laws for
  `readBitSlice` and `writeBitSlice`.
* `readPacked_writePacked_self`, `readPacked_writePacked_of_ne`,
  `readPacked_writePacked_bounded`, `writePacked_outside`, `readPacked_zero`: exact array laws
  for `readPacked` and `writePacked`.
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

/-- `packedWords` is monotone in both entry count `N` and entry bit width `k`. -/
theorem packedWords_mono {N₁ N₂ k₁ k₂ w : ℕ} (hN : N₁ ≤ N₂) (hk : k₁ ≤ k₂) :
    packedWords N₁ k₁ w ≤ packedWords N₂ k₂ w := by
  unfold packedWords
  exact Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.sub_le_sub_right
      (Nat.add_le_add_right (Nat.mul_le_mul hN hk) w) 1)) 2

/-- Adding an auxiliary bit-packed array `packedWords N_aux k_aux w` to an existing word bound
`((B + w - 1) / w) + C₀` increases the bit numerator to `B + N_aux * k_aux` and the additive word
constant by at most `3`. -/
theorem div_add_packedWords_le (B C₀ N_aux k_aux w : ℕ) :
    ((B + w - 1) / w + C₀) + packedWords N_aux k_aux w ≤
      (B + N_aux * k_aux + w - 1) / w + (C₀ + 3) := by
  unfold packedWords
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · stride_omega [Nat.mul_add w ((B + w - 1) / w) ((N_aux * k_aux + w - 1) / w),
      Nat.mul_add w ((B + N_aux * k_aux + w - 1) / w) 2]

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

/-- Total packed bits `N * k` never exceed `w * packedWords N k w` when `0 < w`. -/
theorem mul_le_w_mul_packedWords (N k w : ℕ) (hw : 0 < w) :
    N * k ≤ w * packedWords N k w := by
  rw [packedWords, Nat.mul_add]
  stride_omega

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
  have := Nat.div_le_div_right (c := w) (show idx * k ≤ N * k + w - 1 by stride_omega)
  omega

/-- For every `idx < N`, `wordOffset k w idx < packedWords N k w`. -/
theorem wordOffset_lt_packedWords {N k w idx : ℕ} (hw : 0 < w) (hidx : idx < N) :
    wordOffset k w idx < packedWords N k w :=
  Nat.lt_of_succ_lt (wordOffset_add_one_lt_packedWords hw hidx)

/-- `lowWidth k w idx + highWidth k w idx = k`. -/
theorem lowWidth_add_highWidth (k w idx : ℕ) :
    lowWidth k w idx + highWidth k w idx = k :=
  Nat.add_sub_of_le (Nat.min_le_left _ _)

attribute [local wram_arith] lowWidth highWidth

/-- `bitOffset k w idx + lowWidth k w idx ≤ w` whenever `0 < w`. -/
theorem bitOffset_add_lowWidth_le {k w idx : ℕ} (hw : 0 < w) :
    bitOffset k w idx + lowWidth k w idx ≤ w := by
  stride_omega [bitOffset_lt (k := k) (idx := idx) hw]

/-- Whenever `highWidth k w idx > 0` and `0 < w`, `bitOffset k w idx + lowWidth k w idx = w`. -/
theorem bitOffset_add_lowWidth_eq_of_highWidth_pos {k w idx : ℕ} (hw : 0 < w)
    (hh : 0 < highWidth k w idx) :
    bitOffset k w idx + lowWidth k w idx = w := by
  stride_omega [bitOffset_lt (k := k) (idx := idx) hw]

/-- Whenever `k ≤ w`, `highWidth k w idx < w` for `w > 0`. -/
theorem highWidth_lt {k w idx : ℕ} (hw : 0 < w) (hkw : k ≤ w) :
    highWidth k w idx < w := by
  stride_omega [bitOffset_lt (k := k) (idx := idx) hw]

/-! ## Section 2: Bitwise shift/mask algebra and disjoint-interval non-interference -/

/-- Shifting `x < 2 ^ len` left by `a` and right by `a`, then masking to `len` bits, recovers
`x`. -/
theorem shiftLeft_shiftRight_and_self {x a len : ℕ} (hx : x < 2 ^ len) :
    ((x <<< a) >>> a) &&& (2 ^ len - 1) = x := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    Nat.mul_div_cancel _ (Nat.two_pow_pos a), Nat.mod_eq_of_lt hx]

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
  update_simp
  rw [extract_xor_shiftLeft_self _ _ _ (Nat.and_two_pow_sub_one_lt _ _),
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

/-- For `bOff < w`, `k ≤ w`, and `j < k`, bit `j` of `readBitSlice base wOff bOff k w mem` equals
bit `(wOff * w + bOff + j) % w` of word `mem (base + (wOff * w + bOff + j) / w)`. -/
theorem testBit_readBitSlice {base wOff bOff k w : ℕ} (hb : bOff < w) (hkw : k ≤ w)
    (mem : ℕ → ℕ) {j : ℕ} (hj : j < k) :
    (readBitSlice base wOff bOff k w mem).testBit j =
      (mem (base + (wOff * w + bOff + j) / w)).testBit ((wOff * w + bOff + j) % w) := by
  have hw : 0 < w := lt_of_le_of_lt (Nat.zero_le _) hb
  unfold readBitSlice
  set k₀ := min k (w - bOff)
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.shiftRight_zero]
  by_cases hjk₀ : j < k₀
  · have hdm : (wOff * w + bOff + j) / w = wOff ∧ (wOff * w + bOff + j) % w = bOff + j := by
      rw [Nat.add_assoc]; exact ⟨by stride_omega, by stride_omega⟩
    simp [hjk₀, not_le.mpr hjk₀, hdm.1, hdm.2]
  · have hdm : (wOff * w + bOff + j) / w = wOff + 1 ∧ (wOff * w + bOff + j) % w = j - k₀ := by
      rw [show wOff * w + bOff + j = (wOff + 1) * w + (j - k₀) by rw [Nat.add_one_mul]; omega]
      exact ⟨by stride_omega, by stride_omega⟩
    rw [hdm.1, hdm.2]
    simp [hjk₀, not_lt.mp hjk₀, show j - k₀ < k - k₀ by omega, Nat.add_assoc]

/-- Writing a bit slice at `(base + wOff, bOff)` leaves every address other than `base + wOff`
and `base + wOff + 1` unchanged. -/
theorem writeBitSlice_outside {base wOff bOff k w : ℕ} {mem : ℕ → ℕ} {val addr : ℕ}
    (h0 : addr ≠ base + wOff) (h1 : addr ≠ base + wOff + 1) :
    writeBitSlice base wOff bOff k w mem val addr = mem addr := by
  update_simp [writeBitSlice]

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
  rcases lt_or_gt_of_ne hne with hlt | hgt <;> [right; left] <;> stride_omega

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

/-- Reading from a `0`-bit packed array (`k = 0`) always returns `0`. -/
theorem readPacked_zero_bits (base w : ℕ) (mem : ℕ → ℕ) (idx : ℕ) :
    readPacked base 0 w mem idx = 0 :=
  Nat.lt_one_iff.mp (by simpa using readPacked_lt base 0 w mem idx)

/-- `readPacked` on `[br, br + packedWords Nr kr w)` is invariant under `writePacked` on a
`Set.Ico`-disjoint packed segment `[bw, bw + packedWords Nw kw w)`. -/
theorem readPacked_writePacked_ico_disjoint {br Nr kr bw Nw kw w ir iw val : ℕ}
    {mem : ℕ → ℕ} (hw : 0 < w) (hir : ir < Nr) (hiw : iw < Nw)
    (hd : Disjoint (Set.Ico br (br + packedWords Nr kr w))
      (Set.Ico bw (bw + packedWords Nw kw w))) :
    readPacked br kr w (writePacked bw kw w mem iw val) ir = readPacked br kr w mem ir :=
  readPacked_congr hw (fun _ ⟨ha1, ha2⟩ =>
    writePacked_outside hw mem hiw val fun hb =>
      Set.disjoint_left.mp hd ⟨ha1, ha2⟩ hb) hir

/-- If a nonempty interval `[b, b + len)` is contained in `R` and all elements of `R` lie below
`frontier`, then `b + len ≤ frontier`. -/
theorem ico_add_le_of_subset {b len frontier : ℕ} {R : Set ℕ} (hlen : 0 < len)
    (hsub : Set.Ico b (b + len) ⊆ R) (hlt : ∀ x ∈ R, x < frontier) :
    b + len ≤ frontier := by
  by_contra hgt
  have hm : b + len - 1 ∈ Set.Ico b (b + len) := by
    simp only [Set.mem_Ico]
    omega
  have := hlt _ (hsub hm)
  omega

/-- If a packed segment `[b, b + packedWords N k w)` is contained in `R` and all elements of `R`
lie below `frontier`, then `b + packedWords N k w ≤ frontier`. -/
theorem packedWords_add_le_of_subset {b N k w frontier : ℕ} {R : Set ℕ}
    (hsub : Set.Ico b (b + packedWords N k w) ⊆ R) (hlt : ∀ x ∈ R, x < frontier) :
    b + packedWords N k w ≤ frontier :=
  ico_add_le_of_subset (by simp [packedWords]) hsub hlt

/-- Two disjoint packed segments inside `R` (whose elements all lie below `frontier`) have total
word count at most `frontier`. -/
theorem packedWords_sum_le_of_disj {b₁ N₁ k₁ b₂ N₂ k₂ w frontier : ℕ} {R : Set ℕ}
    (hdisj : Disjoint (Set.Ico b₁ (b₁ + packedWords N₁ k₁ w))
      (Set.Ico b₂ (b₂ + packedWords N₂ k₂ w)))
    (hsub₁ : Set.Ico b₁ (b₁ + packedWords N₁ k₁ w) ⊆ R)
    (hsub₂ : Set.Ico b₂ (b₂ + packedWords N₂ k₂ w) ⊆ R)
    (hlt : ∀ x ∈ R, x < frontier) :
    packedWords N₁ k₁ w + packedWords N₂ k₂ w ≤ frontier := by
  have h₁ := packedWords_add_le_of_subset hsub₁ hlt
  have h₂ := packedWords_add_le_of_subset hsub₂ hlt
  have hp₁ : 0 < packedWords N₁ k₁ w := by simp [packedWords]
  have hp₂ : 0 < packedWords N₂ k₂ w := by simp [packedWords]
  by_contra hgt
  rcases le_total b₁ b₂ with hle | hle
  · exact Set.disjoint_left.mp hdisj ⟨hle, by omega⟩ ⟨le_rfl, by omega⟩
  · exact Set.disjoint_left.mp hdisj ⟨le_rfl, by omega⟩ ⟨hle, by omega⟩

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

end Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
