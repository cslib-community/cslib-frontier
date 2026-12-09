/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Memory.BitSlice
public import CslibFrontier.DataStructure.Memory.TripleFrame

/-!
# Bit-packed records of named cells over word memory

A `PackedRecord.Layout ok width w` places cells indexed by `ι` into `w`-bit word memory `ℕ → ℕ`,
with each existing cell `i` (`ok i`) occupying a `width i`-bit slice (`width i ≤ w`) at word
`wordAddr i` and bit offset `bitOff i < w` (possibly straddling `wordAddr i + 1`) pairwise
disjointly. `Layout.abs mem` reads each existing cell via `readBitSlice` (and `0` otherwise), so
bit-slice, packed-array, and full-word writes act as single-cell `Function.update`s.

## Main definitions

* `Cslib.DataStructure.PackedRecord.Layout`, `Layout.abs`, `Layout.cellWords`.

## Main results

* `disjoint_bits_of_word_disjoint`, `disjoint_bits_of_packed_ne`, `Layout.readBitSlice_eq_abs`,
  `Layout.readPacked_eq_abs`, `Layout.mem_eq_abs`, `Layout.abs_writeBitSlice`,
  `Layout.abs_writePacked`, `Layout.abs_writeWord`, `Layout.abs_apply_congr`,
  `Layout.abs_apply_eq_of_modifies`, `Layout.abs_eq_of_modifies`.
-/

public section

namespace Cslib.DataStructure.PackedRecord

open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

private theorem bits_le_of_word_lt {a₁ b₁ k₁ a₂ b₂ w : ℕ} {R₁ R₂ : Set ℕ}
    (hdisj : Disjoint R₁ R₂) (hb₁ : b₁ < w) (hk₁ : k₁ ≤ w)
    (ha₁' : w < b₁ + k₁ → a₁ + 1 ∈ R₁) (ha₂ : a₂ ∈ R₂) (hlt : a₁ < a₂) :
    (a₁ * w + b₁) + k₁ ≤ a₂ * w + b₂ := by
  by_cases hstr : w < b₁ + k₁
  · have hne' : a₁ + 1 ≠ a₂ := fun h => Set.disjoint_left.mp hdisj (ha₁' hstr) (h ▸ ha₂)
    have : a₁ * w + 2 * w ≤ a₂ * w := Nat.add_mul a₁ 2 w ▸ Nat.mul_le_mul_right w (by omega)
    omega
  · have : a₁ * w + w ≤ a₂ * w := Nat.succ_mul a₁ w ▸ Nat.mul_le_mul_right w hlt
    omega

/-- Two cells whose backing words lie in disjoint sets `R₁`, `R₂` occupy disjoint bit intervals. -/
theorem disjoint_bits_of_word_disjoint {a₁ b₁ k₁ a₂ b₂ k₂ w : ℕ} {R₁ R₂ : Set ℕ}
    (hdisj : Disjoint R₁ R₂) (hb₁ : b₁ < w) (hk₁ : k₁ ≤ w) (hb₂ : b₂ < w) (hk₂ : k₂ ≤ w)
    (ha₁ : a₁ ∈ R₁) (ha₁' : w < b₁ + k₁ → a₁ + 1 ∈ R₁)
    (ha₂ : a₂ ∈ R₂) (ha₂' : w < b₂ + k₂ → a₂ + 1 ∈ R₂) :
    (a₁ * w + b₁) + k₁ ≤ a₂ * w + b₂ ∨ (a₂ * w + b₂) + k₂ ≤ a₁ * w + b₁ :=
  (lt_or_gt_of_ne fun h : a₁ = a₂ => Set.disjoint_left.mp hdisj ha₁ (h ▸ ha₂)).imp
    (bits_le_of_word_lt hdisj hb₁ hk₁ ha₁' ha₂) (bits_le_of_word_lt hdisj.symm hb₂ hk₂ ha₂' ha₁)

/-- Distinct indices of a `k`-bit packed array at `base` occupy disjoint global bit intervals. -/
theorem disjoint_bits_of_packed_ne {base k w idx₁ idx₂ : ℕ} (hne : idx₁ ≠ idx₂) :
    ((base + wordOffset k w idx₁) * w + bitOffset k w idx₁) + k ≤
      (base + wordOffset k w idx₂) * w + bitOffset k w idx₂ ∨
    ((base + wordOffset k w idx₂) * w + bitOffset k w idx₂) + k ≤
      (base + wordOffset k w idx₁) * w + bitOffset k w idx₁ := by
  have hpos : ∀ i, (base + wordOffset k w i) * w + bitOffset k w i = base * w + i * k :=
    fun i => by rw [Nat.add_mul, Nat.add_assoc, wordOffset_mul_add_bitOffset]
  have hle : ∀ {i j}, i < j → (base * w + i * k) + k ≤ base * w + j * k := fun h => by
    have : _ * k + k ≤ _ * k := Nat.succ_mul _ k ▸ Nat.mul_le_mul_right k h
    omega
  rw [hpos idx₁, hpos idx₂]
  exact (lt_or_gt_of_ne hne).imp hle hle

/-- Placement of bit-packed cells in `w`-bit word memory with pairwise disjoint bit intervals. -/
structure Layout {ι : Type*} (ok : ι → Prop) (width : ι → ℕ) (w : ℕ) where
  /-- Starting word address of cell `i`. -/
  wordAddr : ι → ℕ
  /-- Starting bit offset within `wordAddr i` (in `[0, w)` when `ok i`). -/
  bitOff : ι → ℕ
  bitOff_lt : ∀ i, ok i → bitOff i < w
  width_le : ∀ i, ok i → width i ≤ w
  disjoint : ∀ i j, ok i → ok j → i ≠ j →
    (wordAddr i * w + bitOff i) + width i ≤ wordAddr j * w + bitOff j ∨
    (wordAddr j * w + bitOff j) + width j ≤ wordAddr i * w + bitOff i

namespace Layout

variable {ι : Type*} {ok : ι → Prop} {width : ι → ℕ} {w : ℕ} (L : Layout ok width w)

/-- Abstract cell map stored in word memory `mem`; non-existing cells read as `0`. -/
def abs [DecidablePred ok] (mem : ℕ → ℕ) (i : ι) : ℕ :=
  if ok i then readBitSlice 0 (L.wordAddr i) (L.bitOff i) (width i) w mem else 0

/-- Backing word addresses read by cell `i` (`wordAddr i + 1` included only when straddling). -/
@[expose] def cellWords (i : ι) : Set ℕ :=
  {a | a = L.wordAddr i ∨ (w < L.bitOff i + width i ∧ a = L.wordAddr i + 1)}

/-- Every cell reads as a value strictly below `2 ^ width i`. -/
theorem abs_lt [DecidablePred ok] (mem : ℕ → ℕ) (i : ι) : L.abs mem i < 2 ^ width i := by
  unfold abs
  split_ifs <;> first | exact readBitSlice_lt .. | exact Nat.two_pow_pos _

/-- Non-existing cells read as `0`. -/
theorem abs_of_not_ok [DecidablePred ok] (mem : ℕ → ℕ) {i : ι} (hi : ¬ ok i) :
    L.abs mem i = 0 := by simp only [abs, hi, ↓reduceIte]

/-- Reading the bit slice backing an existing cell equals `L.abs mem i`. -/
theorem readBitSlice_eq_abs [DecidablePred ok] {base wOff : ℕ} {mem : ℕ → ℕ} {i : ι}
    (hi : ok i) (haddr : base + wOff = L.wordAddr i) :
    readBitSlice base wOff (L.bitOff i) (width i) w mem = L.abs mem i := by
  simp only [abs, hi, ↓reduceIte]
  exact readBitSlice_congr (by simp [haddr]) (by simp [haddr])

/-- Reading a packed-array entry backing an existing cell equals `L.abs mem i`. -/
theorem readPacked_eq_abs [DecidablePred ok] {base idx : ℕ} {mem : ℕ → ℕ} {i : ι}
    (hi : ok i) (haddr : base + wordOffset (width i) w idx = L.wordAddr i)
    (hoff : bitOffset (width i) w idx = L.bitOff i) :
    readPacked base (width i) w mem idx = L.abs mem i := by
  rw [readPacked, hoff]
  exact L.readBitSlice_eq_abs hi haddr

/-- Reading a word-aligned full-width cell whose stored word fits in `w` bits equals `L.abs`. -/
theorem mem_eq_abs [DecidablePred ok] {mem : ℕ → ℕ} {i : ι}
    (hi : ok i) (hb : L.bitOff i = 0) (hw : width i = w) (hmem : mem (L.wordAddr i) < 2 ^ w) :
    mem (L.wordAddr i) = L.abs mem i := by
  simp only [abs, hi, ↓reduceIte, readBitSlice, hb, hw, Nat.zero_add, Nat.sub_zero, min_self,
    Nat.sub_self, Nat.shiftRight_zero, pow_zero, Nat.and_zero, Nat.zero_shiftLeft, Nat.xor_zero,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hmem]

/-- Writing `v < 2 ^ width i` via `writeBitSlice` into an existing cell updates `L.abs` at `i`. -/
theorem abs_writeBitSlice [DecidableEq ι] [DecidablePred ok] {base wOff bOff : ℕ}
    {mem : ℕ → ℕ} {i : ι} {v : ℕ} (hi : ok i) (haddr : base + wOff = L.wordAddr i)
    (hoff : bOff = L.bitOff i) (hv : v < 2 ^ width i) :
    L.abs (writeBitSlice base wOff bOff (width i) w mem v) = Function.update (L.abs mem) i v := by
  rw [show writeBitSlice base wOff bOff (width i) w mem v =
      writeBitSlice 0 (L.wordAddr i) (L.bitOff i) (width i) w mem v by
    simp only [writeBitSlice, haddr, hoff, Nat.zero_add]]
  funext j
  by_cases hj : ok j
  · by_cases hji : j = i
    · subst hji
      simp only [abs, hi, ↓reduceIte, Function.update_self]
      exact readBitSlice_writeBitSlice_self 0 (L.wordAddr j) (L.bitOff j) (width j) w mem hv
    · simp only [abs, hj, ↓reduceIte, Function.update_of_ne hji]
      exact readBitSlice_writeBitSlice_of_disjoint (L.bitOff_lt i hi) (L.bitOff_lt j hj)
        (L.disjoint i j hi hj (Ne.symm hji)) mem v
  · simp only [abs, hj, ↓reduceIte, Function.update_of_ne (show j ≠ i from fun h => hj (h ▸ hi))]

/-- Writing `v < 2 ^ width i` via `writePacked` into an existing cell updates `L.abs` at `i`. -/
theorem abs_writePacked [DecidableEq ι] [DecidablePred ok] {base idx : ℕ}
    {mem : ℕ → ℕ} {i : ι} {v : ℕ} (hi : ok i)
    (haddr : base + wordOffset (width i) w idx = L.wordAddr i)
    (hoff : bitOffset (width i) w idx = L.bitOff i) (hv : v < 2 ^ width i) :
    L.abs (writePacked base (width i) w mem idx v) = Function.update (L.abs mem) i v :=
  L.abs_writeBitSlice hi haddr hoff hv

/-- `L.abs mem i` depends only on the backing words in `L.cellWords i`. -/
theorem abs_apply_congr [DecidablePred ok] {mem₁ mem₂ : ℕ → ℕ} {i : ι}
    (h : ∀ a ∈ L.cellWords i, mem₁ a = mem₂ a) : L.abs mem₁ i = L.abs mem₂ i := by
  by_cases hi : ok i
  · simp only [abs, hi, ↓reduceIte, readBitSlice, Nat.zero_add]
    have h0 : mem₁ (L.wordAddr i) = mem₂ (L.wordAddr i) := h _ (Or.inl rfl)
    by_cases hstr : w < L.bitOff i + width i
    · rw [h0, h _ (Or.inr ⟨hstr, rfl⟩)]
    · simp only [h0, min_eq_left (by omega : width i ≤ w - L.bitOff i), Nat.sub_self, pow_zero,
        Nat.and_zero, Nat.zero_shiftLeft, Nat.xor_zero]
  · simp only [abs, hi, ↓reduceIte]

/-- Writing `v < 2 ^ w` to an aligned full-width cell's word updates `L.abs` at `i` alone. -/
theorem abs_writeWord [DecidableEq ι] [DecidablePred ok] {mem : ℕ → ℕ} {i : ι} {v : ℕ}
    (hi : ok i) (hb : L.bitOff i = 0) (hw : width i = w) (hv : v < 2 ^ w) :
    L.abs (Function.update mem (L.wordAddr i) v) = Function.update (L.abs mem) i v := by
  funext j
  by_cases hj : ok j
  · by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      exact (L.mem_eq_abs hi hb hw (by simp [hv])).symm.trans (Function.update_self ..)
    · rw [Function.update_of_ne hji]
      rcases Nat.eq_zero_or_pos (width j) with hw0 | hwpos
      · have h0 : ∀ m, L.abs m j = 0 := fun m =>
          Nat.lt_one_iff.mp ((L.abs_lt m j).trans_eq (by rw [hw0, pow_zero]))
        rw [h0, h0]
      · refine L.abs_apply_congr fun a ha => Function.update_of_ne ?_ v mem
        have hdj := L.disjoint i j hi hj (Ne.symm hji)
        rw [hb, hw] at hdj
        have hbj := L.bitOff_lt j hj
        rcases ha with rfl | ⟨hstr, rfl⟩
        · intro heq
          rw [heq] at hdj
          omega
        · intro heq
          rw [← heq, Nat.succ_mul] at hdj
          omega
  · simp only [abs, hj, ↓reduceIte, Function.update_of_ne (show j ≠ i from fun h => hj (h ▸ hi))]

/-- Cell `i`'s abstract value is preserved across `Memory.Modifies S s t` disjoint from
`L.cellWords i`. -/
theorem abs_apply_eq_of_modifies [DecidablePred ok] {S : Set ℕ} {s t : Memory.State} {i : ι}
    (hm : Memory.Modifies S s t) (hfr : ∀ a ∈ L.cellWords i, a < s.frontier)
    (hdisj : Disjoint S (L.cellWords i)) : L.abs t.mem i = L.abs s.mem i :=
  L.abs_apply_congr fun a ha => hm.mem_eq_of_disjoint hdisj (hfr a ha) ha

/-- The abstract record is preserved across `Memory.Modifies S s t` disjoint from all cells. -/
theorem abs_eq_of_modifies [DecidablePred ok] {S : Set ℕ} {s t : Memory.State}
    (hm : Memory.Modifies S s t) (hfr : ∀ i, ok i → ∀ a ∈ L.cellWords i, a < s.frontier)
    (hdisj : ∀ i, ok i → Disjoint S (L.cellWords i)) : L.abs t.mem = L.abs s.mem := by
  funext i
  by_cases hi : ok i
  · exact L.abs_apply_eq_of_modifies hm (hfr i hi) (hdisj i hi)
  · simp only [abs, hi, ↓reduceIte]

end Layout

end Cslib.DataStructure.PackedRecord
