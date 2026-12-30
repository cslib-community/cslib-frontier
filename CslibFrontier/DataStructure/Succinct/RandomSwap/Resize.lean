/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Succinct.RandomSwap.Encoding
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Split-tape and `RunsTo` helpers for random-swap resizing

This module provides shared `SplitTape.flatBit` step contracts, the `RandomSwap.RunsTo`
execution triple, arithmetic helpers, and `RandomSwap.resizeOk_of_runsTo` used by
`CslibFrontier/DataStructure/Succinct/RandomSwap.lean`.

## Main definitions

* `RandomSwap.RunsTo`: valid-history, peak-bit, and postcondition execution triple over
  `SplitTape.Prog`.

## Main results

* `RandomSwap.div_mod_add_one_of_lt`, `RandomSwap.div_mod_add_one_of_eq`: exact `(M + 1) / wCell`
  and `(M + 1) % wCell` formulas below and at `wCell - 1`.
* `RandomSwap.step_rmwWord_flatBit`, `RandomSwap.step_rmwBit_flatBit`,
  `RandomSwap.step_allocBit_flatBit`, `RandomSwap.step_releaseBit_flatBit`,
  `RandomSwap.step_allocWord_flatBit`, `RandomSwap.step_releaseWord_flatBit`,
  `RandomSwap.rmwBits_flatBit`: flattened-bit transition laws for `SplitTape`.
* `RandomSwap.RunsTo.pure`, `RandomSwap.RunsTo.weaken`, `RandomSwap.RunsTo.le`,
  `RandomSwap.RunsTo.bind_pk`, `RandomSwap.RunsTo.call_rmwWord`,
  `RandomSwap.RunsTo.call_rmwBit`, `RandomSwap.RunsTo.call_allocBit`,
  `RandomSwap.RunsTo.call_releaseBit`, `RandomSwap.RunsTo.call_allocWord`,
  `RandomSwap.RunsTo.call_releaseWord`, `RandomSwap.RunsTo.ite_bind`,
  `RandomSwap.RunsTo.ite_rmwWord`,
  `RandomSwap.step_rmwWord_flatBit_loMask`, `RandomSwap.step_rmwWord_flatBit_full`,
  `RandomSwap.step_rmwWord_flatBit_of_mul_le`, `RandomSwap.div_mod_add_wCell_tail`,
  `RandomSwap.ofBits_encode_extra`,
  `RandomSwap.testBit_word_of_flatBit`, `RandomSwap.runsTo_rmwWord`,
  `RandomSwap.runsTo_rmwBits_read`, `RandomSwap.runsTo_rmwBits`,
  `RandomSwap.runsTo_rmwBits_encode`, `RandomSwap.resizeOk_of_runsTo`: compositional `RunsTo`
  rules and `ext_flatBits` bridge.

## Implementation notes

* Thin `rfl` / projection lemmas (`bitLen_short`, `bitLen_not_short`, `encode_wordLen`,
  `encode_bitLen`, `totalBits_eq_of_lens`, `step_rmwWord_wordLen`, `clientHistory_call`) remain
  outside `## Main results`.
-/

public section

namespace Cslib.DataStructure.Succinct.RandomSwap

open Cslib.WordRAM (Fits fits_zero)

private theorem state_hw0 {wCell : ℕ} (s : SplitTape.State wCell) : 0 < wCell :=
  Nat.pos_of_ne_zero fun h0 =>
    Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq s.bitLen_lt (by rw [h0, Nat.mul_zero]))

/-- Exact arithmetic identity `wCell * (L - 1) + wCell = wCell * L` when `1 ≤ L`. -/
theorem mul_pred_add (wCell L : ℕ) (h : 1 ≤ L) : wCell * (L - 1) + wCell = wCell * L := by
  rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h]

/-- Exact quotient and remainder of `q` when `wCell * k ≤ q < wCell * k + wCell`. -/
theorem div_mod_of_mul_le_lt {wCell k q : ℕ} (hlo : wCell * k ≤ q) (hhi : q < wCell * k + wCell) :
    q / wCell = k ∧ q % wCell = q - wCell * k := by
  have hr : q - wCell * k < wCell := by omega
  have hq : k * wCell + (q - wCell * k) = q := by
    rw [Nat.mul_comm]
    omega
  have h : (k * wCell + (q - wCell * k)) / wCell = k ∧
      (k * wCell + (q - wCell * k)) % wCell = q - wCell * k :=
    ⟨Nat.mul_add_div_of_lt _ hr, Nat.mul_add_mod_of_lt hr⟩
  rwa [hq] at h

/-- Decompose `q < wCell * n` into quotient, remainder, and Euclidean product identity. -/
theorem div_mod_lt_of_lt_mul {wCell n q : ℕ} (hq : q < wCell * n) :
    q / wCell < n ∧ q % wCell < wCell ∧ q / wCell * wCell + q % wCell = q := by
  have hw0 : 0 < wCell := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.zero_mul] at hq
    exact Nat.not_lt_zero _ hq
  exact ⟨(Nat.div_lt_iff_lt_mul hw0).mpr (Nat.mul_comm wCell n ▸ hq), Nat.mod_lt q hw0,
    by rw [Nat.mul_comm, Nat.div_add_mod]⟩

/-- If `wCell * n ≤ q` and `i < n` (`0 < wCell`), then `q / wCell ≠ i`. -/
theorem div_ne_of_mul_le {wCell n i q : ℕ} (hw : 0 < wCell) (hi : i < n)
    (hq : wCell * n ≤ q) : q / wCell ≠ i := by
  intro heq
  have hm := Nat.mul_le_mul_right wCell hi
  rw [Nat.add_one_mul, Nat.mul_comm i wCell, ← heq] at hm
  rw [Nat.mul_comm wCell n] at hq
  have := Nat.div_add_mod q wCell
  have := Nat.mod_lt q hw
  omega

/-- Bit `k` of `2 ^ n - 1` is `true` iff `k < n`. -/
theorem testBit_loMask_iff (n k : ℕ) : (2 ^ n - 1).testBit k = true ↔ k < n := by
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

/-- Bound `a * wCell + b < wCell * n` from `a < n` and `b < wCell`. -/
theorem mul_add_lt_mul {wCell n a b : ℕ} (ha : a < n) (hb : b < wCell) :
    a * wCell + b < wCell * n := by
  have hm := Nat.mul_le_mul_right wCell ha
  rw [Nat.add_one_mul] at hm
  rw [Nat.mul_comm wCell n]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) hm

/-- Masking any integer with `2 ^ T - 1` fits in `wCell` bits when `T ≤ wCell`. -/
theorem fits_and_loMask {wCell : ℕ} (x T : ℕ) (hT : T ≤ wCell) : Fits wCell (x &&& (2 ^ T - 1)) :=
  (Nat.and_two_pow_sub_one_lt x T).trans_le (Nat.pow_le_pow_right Nat.two_pos hT)

/-- `1 <<< T` fits in `wCell` bits when `T < wCell`. -/
theorem fits_one_shiftLeft {wCell T : ℕ} (hT : T < wCell) : Fits wCell (1 <<< T) :=
  Nat.one_shiftLeft T ▸ Nat.pow_lt_pow_right Nat.one_lt_two hT

/-- Bit `r` of `x &&& (2 ^ T - 1)` when `r < T`. -/
theorem testBit_and_loMask_lt (x T r : ℕ) (hr : r < T) :
    (x &&& (2 ^ T - 1)).testBit r = x.testBit r := by
  rw [Nat.testBit_and, (testBit_loMask_iff T r).mpr hr, Bool.and_true]

/-- Bit `r` of `x &&& (2 ^ T - 1)` when `T ≤ r`. -/
theorem testBit_and_loMask_ge (x T r : ℕ) (hr : T ≤ r) :
    (x &&& (2 ^ T - 1)).testBit r = false := by
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false (Nat.not_lt_of_ge hr),
    Bool.and_false]

/-- Exact quotient and remainder of `M + 1` when `M % wCell < wCell - 1`. -/
theorem div_mod_add_one_of_lt {wCell M : ℕ} (ht : M % wCell < wCell - 1) :
    (M + 1) / wCell = M / wCell ∧ (M + 1) % wCell = M % wCell + 1 := by
  have hw0 : 0 < wCell := Nat.pos_of_ne_zero fun h => by
    rw [h] at ht
    exact Nat.not_lt_zero _ ht
  have hdm : M + 1 = wCell * (M / wCell) + (M % wCell + 1) :=
    ((Nat.add_assoc _ _ _).symm.trans (congrArg (· + 1) (Nat.div_add_mod M wCell))).symm
  refine ⟨?_, ?_⟩
  · rw [hdm, Nat.mul_add_div hw0, Nat.div_eq_of_lt (by omega : M % wCell + 1 < wCell),
      Nat.add_zero]
  · rw [hdm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- Exact quotient and remainder of `M + 1` when `M % wCell = wCell - 1`. -/
theorem div_mod_add_one_of_eq {wCell M : ℕ} (hw : 1 ≤ wCell) (ht : M % wCell = wCell - 1) :
    (M + 1) / wCell = M / wCell + 1 ∧ (M + 1) % wCell = 0 := by
  have hdm := Nat.div_add_mod M wCell
  have heq : M + 1 = (M / wCell + 1) * wCell := by
    rw [Nat.add_one_mul, Nat.mul_comm (M / wCell) wCell]
    omega
  rw [heq, Nat.mul_div_left _ hw, Nat.mul_mod_left]
  exact ⟨rfl, rfl⟩

/-- `wordLen` never exceeds `M / wCell`. -/
theorem wordLen_le_div {wCell K : ℕ} (sd : Seed wCell K) (M : ℕ) :
    wordLen wCell sd M ≤ M / wCell := by
  dsimp only [wordLen]
  split_ifs
  · exact Nat.sub_le _ 1
  · exact le_rfl

/-- `wordLen` is positive whenever `2 ≤ M / wCell`. -/
theorem wordLen_pos {wCell K M : ℕ} (sd : Seed wCell K) (h : 2 ≤ M / wCell) :
    1 ≤ wordLen wCell sd M := by
  dsimp only [wordLen]
  split_ifs <;> omega

/-- `bitLen` in the short-tail case. -/
theorem bitLen_short {wCell K M : ℕ} (sd : Seed wCell K) (h : isShort wCell sd M = true) :
    bitLen wCell sd M = wCell + M % wCell := by
  simp only [bitLen, h, ↓reduceIte]

/-- `bitLen` outside the short-tail case. -/
theorem bitLen_not_short {wCell K M : ℕ} (sd : Seed wCell K) (h : isShort wCell sd M = false) :
    bitLen wCell sd M = M % wCell := by
  simp only [bitLen, h, Bool.false_eq_true, ↓reduceIte]

/-- Any `SplitTape.State` matching `wordLen` and `bitLen` for `M` has `totalBits = M`. -/
theorem totalBits_eq_of_lens {wCell K M : ℕ} {sd : Seed wCell K} {e : SplitTape.State wCell}
    (hlw : e.wordLen = wordLen wCell sd M) (hlb : e.bitLen = bitLen wCell sd M) :
    e.totalBits = M := by
  dsimp only [SplitTape.State.totalBits]
  rw [hlw, hlb, mul_wordLen_add_bitLen]

/-- Any flattened index inside `wordTape` is strictly below `M`. -/
theorem lt_of_lt_mul_wordLen {wCell K M q : ℕ} (sd : Seed wCell K)
    (hq : q < wCell * wordLen wCell sd M) : q < M := by
  have h1 := wordLen_le_div sd M
  have h2 := Nat.div_add_mod M wCell
  have h3 := Nat.mul_le_mul_left wCell h1
  omega

/-- Word-tape length of `encode wCell hw sd s`. -/
theorem encode_wordLen (wCell : ℕ) (hw : 1 ≤ wCell) {K : ℕ} (sd : Seed wCell K)
    (s : TailedSpace.State) : (encode wCell hw sd s).wordLen = wordLen wCell sd s.bitLen :=
  rfl

/-- Bit-tape length of `encode wCell hw sd s`. -/
theorem encode_bitLen (wCell : ℕ) (hw : 1 ≤ wCell) {K : ℕ} (sd : Seed wCell K)
    (s : TailedSpace.State) : (encode wCell hw sd s).bitLen = bitLen wCell sd s.bitLen :=
  rfl

/-- `2 ^ T - 1 < 2 ^ w` whenever `T ≤ w`. -/
theorem mask_lo_lt {T w : ℕ} (h : T ≤ w) : 2 ^ T - 1 < 2 ^ w :=
  (Nat.sub_lt (Nat.two_pow_pos T) Nat.one_pos).trans_le (Nat.pow_le_pow_right Nat.two_pos h)

/-- Decoding a little-endian `Fin n` slice of `s.flatBit` at `i * wCell` as `s.readSlot`. -/
private theorem ofBits_eq_readSlot_and (s : TailedSpace.State) (wCell i n : ℕ)
    (hn : n ≤ slotWidth wCell s.bitLen i) :
    (Nat.ofBits fun k : Fin n => s.bit (i * wCell + k.val)) =
      s.readSlot wCell i &&& (2 ^ n - 1) := by
  refine Nat.eq_of_testBit_eq fun r => ?_
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, TailedSpace.State.testBit_readSlot]
  by_cases hr : r < n
  · rw [Nat.testBit_ofBits_lt _ _ hr, ite_eq_left (hr.trans_le hn), decide_eq_true hr,
      Bool.and_true]
  · rw [Nat.testBit_ofBits_ge _ _ (Nat.le_of_not_lt hr), decide_eq_false hr, Bool.and_false]

/-- Decoding a little-endian `Fin len` slice of `e.flatBit` in the extra tape into a masked
`s.readSlot`. -/
private theorem ofBits_extra_eq_readSlot {wCell len : ℕ} (e : SplitTape.State wCell)
    (s : TailedSpace.State) (off slot : ℕ) (hlen : len ≤ slotWidth wCell s.bitLen slot)
    (hbit : ∀ k : Fin len,
      e.flatBit (wCell * e.wordLen + off + k.val) = s.bit (slot * wCell + k.val)) :
    (Nat.ofBits fun k : Fin len => e.flatBit (wCell * e.wordLen + off + k.val)) =
      s.readSlot wCell slot &&& (2 ^ len - 1) := by
  rw [funext hbit]
  exact ofBits_eq_readSlot_and s wCell slot len hlen

/-- Bit `r` of `s.readSlot wCell i` when `i < s.bitLen / wCell` and `r < wCell`. -/
theorem testBit_readSlot_of_lt (s : TailedSpace.State) {wCell i r : ℕ}
    (hi : i < s.bitLen / wCell) (hr : r < wCell) :
    (s.readSlot wCell i).testBit r = s.bit (i * wCell + r) := by
  rw [TailedSpace.State.testBit_readSlot, slotWidth_of_lt hi, ite_eq_left hr]

/-- Bit `r` of `s.readSlot wCell (s.bitLen / wCell)` when `r < s.bitLen % wCell`. -/
theorem testBit_readSlot_tail (s : TailedSpace.State) {wCell r : ℕ} (hw : 1 ≤ wCell)
    (hr : r < s.bitLen % wCell) :
    (s.readSlot wCell (s.bitLen / wCell)).testBit r = s.bit (s.bitLen / wCell * wCell + r) := by
  rw [TailedSpace.State.testBit_readSlot, slotWidth_of_eq hw, ite_eq_left hr]

/-- Extracting `s.word j` from `e.flatBit` when `e.flatBit` agrees with `s.bit` on live words. -/
theorem word_eq_readSlot_of_flatBit {wCell : ℕ} (e : SplitTape.State wCell)
    (s : TailedSpace.State) {j : ℕ} (hj : j < e.wordLen) (hj' : j < s.bitLen / wCell)
    (h : ∀ q < wCell * e.wordLen, e.flatBit q = s.bit q) :
    e.word j = s.readSlot wCell j := by
  have hw0 := state_hw0 e
  refine Nat.eq_of_testBit_eq fun r => ?_
  by_cases hr : r < wCell
  · have hlt : j * wCell + r < wCell * e.wordLen := by
      have hm := Nat.mul_le_mul_right wCell hj
      rw [Nat.add_one_mul, Nat.mul_comm e.wordLen wCell] at hm
      omega
    rw [← e.flatBit_word hj hr, h _ hlt, TailedSpace.State.testBit_readSlot,
      slotWidth_of_lt hj', ite_eq_left hr]
  · have hpow : 2 ^ wCell ≤ 2 ^ r := Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt hr)
    rw [Nat.testBit_lt_two_pow ((e.word_fits j).trans_le hpow),
      Nat.testBit_lt_two_pow ((s.readSlot_fits wCell j).trans_le hpow)]

/-- Masking the tail slot by `2 ^ (s.bitLen % wCell) - 1` is the identity. -/
theorem readSlot_and_tail_eq (s : TailedSpace.State) {wCell : ℕ} (hw : 1 ≤ wCell) :
    s.readSlot wCell (s.bitLen / wCell) &&& (2 ^ (s.bitLen % wCell) - 1) =
      s.readSlot wCell (s.bitLen / wCell) :=
  Nat.and_two_pow_sub_one_of_lt_two_pow
    (by simpa only [slotWidth_of_eq hw] using s.readSlot_lt wCell (s.bitLen / wCell))

/-- Masking `maskUpdate old (2 ^ k - 1) val` down to `k` bits recovers `val &&& (2 ^ k - 1)`. -/
theorem maskUpdate_and_lo (old k val : ℕ) :
    maskUpdate old (2 ^ k - 1) val &&& (2 ^ k - 1) = val &&& (2 ^ k - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, testBit_maskUpdate, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < k <;>
    simp only [hj, decide_true, decide_false, ↓reduceIte, Bool.and_true, Bool.and_false]

/-- Stepping `rmwWord` preserves `wordLen`. -/
theorem step_rmwWord_wordLen {wCell : ℕ} (s : SplitTape.State wCell) (i m v : ℕ) :
    (SplitTape.step wCell s (.rmwWord i m v)).1.wordLen = s.wordLen := by
  dsimp only [SplitTape.step, SplitTape.State.ofTapes, SplitTape.State.wordLen,
    Cslib.WordRAM.AddressSpace.write?]
  split_ifs <;> rfl

/-- Stepping `rmwWord` preserves `bitLen`. -/
theorem step_rmwWord_bitLen {wCell : ℕ} (s : SplitTape.State wCell) (i m v : ℕ) :
    (SplitTape.step wCell s (.rmwWord i m v)).1.bitLen = s.bitLen :=
  rfl

/-- An in-bounds `rmwWord` at `i` leaves every word `j ≠ i` unchanged. -/
theorem step_rmwWord_word_of_ne {wCell : ℕ} (s : SplitTape.State wCell) {i j m v : ℕ}
    (hi : i < s.wordLen) (hne : j ≠ i) :
    (SplitTape.step wCell s (.rmwWord i m v)).1.word j = s.word j := by
  rw [SplitTape.State.word, SplitTape.step_rmwWord_words s m v hi]
  dsimp only
  rw [Function.update_of_ne hne]

/-- Stepping an admissible `allocBit` increments `bitLen` and preserves `wordLen`. -/
theorem step_allocBit_lens {wCell : ℕ} (s : SplitTape.State wCell)
    (h : s.bitLen + 1 < 2 * wCell) :
    (SplitTape.step wCell s .allocBit).1.wordLen = s.wordLen ∧
      (SplitTape.step wCell s .allocBit).1.bitLen = s.bitLen + 1 := by
  have h' := SplitTape.step_allocBit_tapes s h
  exact ⟨congrArg Cslib.WordRAM.AddressSpace.frontier h'.1,
    congrArg Cslib.WordRAM.AddressSpace.frontier h'.2⟩

/-- Stepping an admissible `releaseBit` decrements `bitLen` and preserves `wordLen`. -/
theorem step_releaseBit_lens {wCell : ℕ} (s : SplitTape.State wCell) (h : 1 ≤ s.bitLen) :
    (SplitTape.step wCell s .releaseBit).1.wordLen = s.wordLen ∧
      (SplitTape.step wCell s .releaseBit).1.bitLen = s.bitLen - 1 :=
  ⟨rfl, congrArg Cslib.WordRAM.AddressSpace.frontier (SplitTape.step_releaseBit_bits s h)⟩

/-- Stepping `allocWord` increments `wordLen` and preserves `bitLen`. -/
theorem step_allocWord_lens {wCell : ℕ} (s : SplitTape.State wCell) :
    (SplitTape.step wCell s .allocWord).1.wordLen = s.wordLen + 1 ∧
      (SplitTape.step wCell s .allocWord).1.bitLen = s.bitLen :=
  ⟨congrArg Cslib.WordRAM.AddressSpace.frontier (SplitTape.step_allocWord_words s), rfl⟩

/-- Stepping an admissible `releaseWord` decrements `wordLen` and preserves `bitLen`. -/
theorem step_releaseWord_lens {wCell : ℕ} (s : SplitTape.State wCell) (h : 1 ≤ s.wordLen) :
    (SplitTape.step wCell s .releaseWord).1.wordLen = s.wordLen - 1 ∧
      (SplitTape.step wCell s .releaseWord).1.bitLen = s.bitLen :=
  ⟨congrArg Cslib.WordRAM.AddressSpace.frontier (SplitTape.step_releaseWord_words s h), rfl⟩

/-- Stepping `allocWord` adds `wCell` to `totalBits`. -/
theorem step_allocWord_totalBits {wCell : ℕ} (s : SplitTape.State wCell) :
    (SplitTape.step wCell s .allocWord).1.totalBits = s.totalBits + wCell := by
  dsimp only [SplitTape.State.totalBits]
  rw [(step_allocWord_lens s).1, (step_allocWord_lens s).2, Nat.mul_add, Nat.mul_one]
  omega

/-- Stepping `rmwBit` preserves `totalBits`. -/
theorem step_rmwBit_totalBits {wCell : ℕ} (s : SplitTape.State wCell) (p m v : ℕ) :
    (SplitTape.step wCell s (.rmwBit p m v)).1.totalBits = s.totalBits := by
  dsimp only [SplitTape.State.totalBits]
  rw [SplitTape.step_rmwBit_bitLen]
  rfl

/-- Stepping an admissible `allocBit` increments `totalBits`. -/
theorem step_allocBit_totalBits {wCell : ℕ} (s : SplitTape.State wCell)
    (h : s.bitLen + 1 < 2 * wCell) :
    (SplitTape.step wCell s .allocBit).1.totalBits = s.totalBits + 1 := by
  dsimp only [SplitTape.State.totalBits]
  rw [(step_allocBit_lens s h).1, (step_allocBit_lens s h).2]
  omega

/-- Stepping an admissible `releaseBit` does not increase `totalBits`. -/
theorem step_releaseBit_totalBits_le {wCell : ℕ} (s : SplitTape.State wCell) (h : 1 ≤ s.bitLen) :
    (SplitTape.step wCell s .releaseBit).1.totalBits ≤ s.totalBits := by
  dsimp only [SplitTape.State.totalBits]
  rw [(step_releaseBit_lens s h).1, (step_releaseBit_lens s h).2]
  omega

/-- `SplitTape.rmwBits` preserves `totalBits`. -/
theorem rmwBits_totalBits {wCell : ℕ} (s : SplitTape.State wCell) (off n m v : ℕ) :
    ((SplitTape.spec wCell).clientState s (SplitTape.rmwBits off n m v)).totalBits =
      s.totalBits := by
  dsimp only [SplitTape.State.totalBits]
  rw [(SplitTape.rmwBits_lens s off n m v).1, (SplitTape.rmwBits_lens s off n m v).2]

/-- Flattened bit view after an in-bounds `rmwWord`. -/
theorem step_rmwWord_flatBit {wCell : ℕ} (s : SplitTape.State wCell) {i m v : ℕ}
    (hi : i < s.wordLen) (hm : Fits wCell m) (_hv : Fits wCell v) (q : ℕ) :
    (SplitTape.step wCell s (.rmwWord i m v)).1.flatBit q =
      if q / wCell = i ∧ m.testBit (q % wCell) = true then v.testBit (q % wCell)
      else s.flatBit q := by
  have hw0 := state_hw0 s
  have hwl : (SplitTape.step wCell s (.rmwWord i m v)).1.wordLen = s.wordLen :=
    step_rmwWord_wordLen s i m v
  have hws := SplitTape.step_rmwWord_words s m v hi
  by_cases hqw : q < wCell * s.wordLen
  · obtain ⟨hqdiv, hqr, hqeq⟩ := div_mod_lt_of_lt_mul hqw
    have h1 := (SplitTape.step wCell s (.rmwWord i m v)).1.flatBit_word (hwl ▸ hqdiv) hqr
    have h2 := s.flatBit_word hqdiv hqr
    rw [hqeq] at h1 h2
    rw [h1, h2]
    dsimp only [SplitTape.State.word]
    rw [hws]
    dsimp only
    rw [Function.update_apply]
    by_cases hqi : q / wCell = i
    · rw [ite_eq_left hqi, Nat.and_two_pow_sub_one_of_lt_two_pow hm, testBit_maskUpdate]
      simp only [hqi, true_and]
    · rw [ite_eq_right hqi, ite_eq_right (fun h => hqi h.1)]
  · have hge : s.wordLen ≤ q / wCell := by
      rw [Nat.le_div_iff_mul_le hw0, Nat.mul_comm]
      exact Nat.le_of_not_lt hqw
    have hne : ¬ (q / wCell = i ∧ m.testBit (q % wCell) = true) :=
      fun h => Nat.not_lt_of_ge hge (h.1 ▸ hi)
    rw [ite_eq_right hne]
    dsimp only [SplitTape.State.flatBit, SplitTape.State.extraBit]
    rw [hwl, ite_eq_right hqw, ite_eq_right hqw]
    rfl

/-- Flattened bit view after an in-bounds `rmwBit`. -/
theorem step_rmwBit_flatBit {wCell : ℕ} (s : SplitTape.State wCell) {p m v : ℕ}
    (hp : p < s.bitLen) (q : ℕ) :
    (SplitTape.step wCell s (.rmwBit p m v)).1.flatBit q =
      if q = wCell * s.wordLen + p ∧ m.testBit 0 = true then v.testBit 0 else s.flatBit q := by
  have hbs := SplitTape.step_rmwBit_bits s m v hp
  have hwl : (SplitTape.step wCell s (.rmwBit p m v)).1.wordLen = s.wordLen := rfl
  by_cases hqp : q = wCell * s.wordLen + p
  · subst hqp
    have hf := (SplitTape.step wCell s (.rmwBit p m v)).1.flatBit_extra p
    rw [hwl] at hf
    rw [hf, s.flatBit_extra]
    have htb : (maskUpdate ((s.store .bits).mem p) (m &&& 1) v).testBit 0 =
        if m.testBit 0 = true then v.testBit 0 else s.extraBit p := by
      rw [testBit_maskUpdate, Nat.testBit_and, show (1 : ℕ).testBit 0 = true from rfl,
        Bool.and_true]
      by_cases hm : m.testBit 0 = true
      · rw [ite_eq_left hm, ite_eq_left hm]
      · rw [ite_eq_right hm, ite_eq_right hm]
        dsimp only [SplitTape.State.extraBit]
        have hmem := s.bits_mem_lt_two p
        rcases (by omega : (s.store .bits).mem p = 0 ∨ (s.store .bits).mem p = 1) with h0 | h0 <;>
          rw [h0] <;> rfl
    have hlt : maskUpdate ((s.store .bits).mem p) (m &&& 1) v < 2 ^ 1 :=
      maskUpdate_lt_two_pow v (s.bits_mem_lt_two p) (Nat.and_two_pow_sub_one_lt m 1)
    simp only [true_and]
    dsimp only [SplitTape.State.extraBit] at htb ⊢
    rw [hbs]
    dsimp only
    simp only [Function.update_self]
    rw [← htb]
    rcases (by omega : maskUpdate ((s.store .bits).mem p) (m &&& 1) v = 0 ∨
        maskUpdate ((s.store .bits).mem p) (m &&& 1) v = 1) with h0 | h0 <;> rw [h0] <;> rfl
  · rw [ite_eq_right (fun h => hqp h.1)]
    by_cases hqw : q < wCell * s.wordLen
    · dsimp only [SplitTape.State.flatBit]
      rw [hwl, ite_eq_left hqw, ite_eq_left hqw]
      rfl
    · have hne : q - wCell * s.wordLen ≠ p := by omega
      dsimp only [SplitTape.State.flatBit, SplitTape.State.extraBit]
      rw [hwl, ite_eq_right hqw, ite_eq_right hqw, hbs]
      dsimp only
      simp only [Function.update_of_ne hne]

/-- Flattened bit view after an admissible `allocBit`. -/
theorem step_allocBit_flatBit {wCell : ℕ} (s : SplitTape.State wCell)
    (h : s.bitLen + 1 < 2 * wCell) (q : ℕ) :
    (SplitTape.step wCell s .allocBit).1.flatBit q = s.flatBit q := by
  obtain ⟨hw, hb⟩ := SplitTape.step_allocBit_tapes s h
  dsimp only [SplitTape.State.flatBit, SplitTape.State.word, SplitTape.State.extraBit,
    SplitTape.State.wordLen]
  simp only [hw, hb]

/-- Flattened bit view below `s.totalBits - 1` after an admissible `releaseBit`. -/
theorem step_releaseBit_flatBit {wCell : ℕ} (s : SplitTape.State wCell) (h : 1 ≤ s.bitLen)
    {q : ℕ} (hq : q < s.totalBits - 1) :
    (SplitTape.step wCell s .releaseBit).1.flatBit q = s.flatBit q := by
  have hb := SplitTape.step_releaseBit_bits s h
  have hwl : (SplitTape.step wCell s .releaseBit).1.wordLen = s.wordLen := rfl
  by_cases hqw : q < wCell * s.wordLen
  · dsimp only [SplitTape.State.flatBit]
    rw [hwl, ite_eq_left hqw, ite_eq_left hqw]
    rfl
  · dsimp only [SplitTape.State.flatBit, SplitTape.State.extraBit, SplitTape.State.totalBits,
      SplitTape.State.bitLen] at h hq hb ⊢
    have hne : q - wCell * s.wordLen ≠ (s.store .bits).frontier - 1 := by omega
    rw [hwl, ite_eq_right hqw, ite_eq_right hqw, hb]
    dsimp only [SplitTape.State.bitLen]
    simp only [Function.update_of_ne hne]

/-- Flattened bit view after `allocWord`. -/
theorem step_allocWord_flatBit {wCell : ℕ} (s : SplitTape.State wCell) (q : ℕ) :
    (SplitTape.step wCell s .allocWord).1.flatBit q =
      if q < wCell * s.wordLen then s.flatBit q
      else if q < wCell * (s.wordLen + 1) then false
      else s.flatBit (q - wCell) := by
  have hw0 := state_hw0 s
  have hws := SplitTape.step_allocWord_words s
  have hwl : (SplitTape.step wCell s .allocWord).1.wordLen = s.wordLen + 1 :=
    congrArg Cslib.WordRAM.AddressSpace.frontier hws
  have hqr : q % wCell < wCell := Nat.mod_lt q hw0
  have hqeq : q / wCell * wCell + q % wCell = q := by rw [Nat.mul_comm, Nat.div_add_mod]
  by_cases hqw : q < wCell * s.wordLen
  · have hqdiv : q / wCell < s.wordLen :=
      (Nat.div_lt_iff_lt_mul hw0).mpr (Nat.mul_comm wCell _ ▸ hqw)
    have h1 := (SplitTape.step wCell s .allocWord).1.flatBit_word
      (hwl ▸ hqdiv.trans (Nat.lt_add_one _)) hqr
    have h2 := s.flatBit_word hqdiv hqr
    rw [hqeq] at h1 h2
    rw [ite_eq_left hqw, h1, h2, SplitTape.State.word, hws]
  · rw [ite_eq_right hqw]
    by_cases hqw1 : q < wCell * (s.wordLen + 1)
    · have hqdiv : q / wCell < s.wordLen + 1 :=
        (Nat.div_lt_iff_lt_mul hw0).mpr (Nat.mul_comm wCell _ ▸ hqw1)
      have hge : s.wordLen ≤ q / wCell := by
        rw [Nat.le_div_iff_mul_le hw0, Nat.mul_comm]
        exact Nat.le_of_not_lt hqw
      have h1 := (SplitTape.step wCell s .allocWord).1.flatBit_word (hwl ▸ hqdiv) hqr
      rw [hqeq] at h1
      rw [ite_eq_left hqw1, h1, show ((SplitTape.step wCell s .allocWord).1.word (q / wCell)) =
        (s.store .words).mem (q / wCell) from congrArg (fun t => t.mem (q / wCell)) hws,
        (s.bounded .words).zero_above hge, Nat.zero_testBit]
    · rw [ite_eq_right hqw1]
      dsimp only [SplitTape.State.flatBit, SplitTape.State.extraBit]
      have hsub : ¬ q - wCell < wCell * s.wordLen := by
        rw [Nat.mul_add, Nat.mul_one] at hqw1
        omega
      rw [hwl, ite_eq_right hqw1, ite_eq_right hsub, Nat.mul_add, Nat.mul_one,
        show q - (wCell * s.wordLen + wCell) = q - wCell - wCell * s.wordLen by omega]
      rfl

/-- Flattened bit view after an admissible `releaseWord`. -/
theorem step_releaseWord_flatBit {wCell : ℕ} (s : SplitTape.State wCell) (h : 1 ≤ s.wordLen)
    (q : ℕ) :
    (SplitTape.step wCell s .releaseWord).1.flatBit q =
      if q < wCell * (s.wordLen - 1) then s.flatBit q else s.flatBit (q + wCell) := by
  have hw0 := state_hw0 s
  have hws := SplitTape.step_releaseWord_words s h
  have hwl : (SplitTape.step wCell s .releaseWord).1.wordLen = s.wordLen - 1 :=
    congrArg Cslib.WordRAM.AddressSpace.frontier hws
  have hqr : q % wCell < wCell := Nat.mod_lt q hw0
  have hqeq : q / wCell * wCell + q % wCell = q := by rw [Nat.mul_comm, Nat.div_add_mod]
  by_cases hqw : q < wCell * (s.wordLen - 1)
  · have hqdiv : q / wCell < s.wordLen - 1 :=
      (Nat.div_lt_iff_lt_mul hw0).mpr (Nat.mul_comm wCell _ ▸ hqw)
    have h1 := (SplitTape.step wCell s .releaseWord).1.flatBit_word (hwl ▸ hqdiv) hqr
    have h2 := s.flatBit_word (hqdiv.trans_le (Nat.sub_le _ 1)) hqr
    rw [hqeq] at h1 h2
    rw [ite_eq_left hqw, h1, h2]
    dsimp only [SplitTape.State.word]
    rw [hws]
    dsimp only
    rw [Function.update_of_ne (Nat.ne_of_lt hqdiv)]
  · rw [ite_eq_right hqw]
    dsimp only [SplitTape.State.flatBit, SplitTape.State.extraBit]
    have hmul : wCell * (s.wordLen - 1) + wCell = wCell * s.wordLen := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h]
    have hnot : ¬ q + wCell < wCell * s.wordLen := by omega
    rw [hwl, ite_eq_right hqw, ite_eq_right hnot,
      show q - wCell * (s.wordLen - 1) = q + wCell - wCell * s.wordLen by omega]
    rfl

/-- Total bit length after clearing a word and calling `releaseWord`. -/
theorem totalBits_rmw_releaseWord {wCell : ℕ} (e : SplitTape.State wCell) (i m v : ℕ)
    (h : 0 < e.wordLen) :
    (SplitTape.step wCell (SplitTape.step wCell e (.rmwWord i m v)).1 .releaseWord).1.totalBits =
      e.totalBits - wCell := by
  dsimp only [SplitTape.State.totalBits]
  have hl := step_releaseWord_lens (SplitTape.step wCell e (.rmwWord i m v)).1
    (step_rmwWord_wordLen e i m v ▸ h)
  rw [hl.1, hl.2, step_rmwWord_wordLen]
  have hm := mul_pred_add wCell e.wordLen h
  change wCell * (e.wordLen - 1) + e.bitLen = wCell * e.wordLen + e.bitLen - wCell
  omega

/-- Clearing a word with `rmwWord i 0 0` preserves `flatBit`. -/
theorem step_rmwWord_noop_flatBit {wCell : ℕ} (s : SplitTape.State wCell) {i : ℕ}
    (hi : i < s.wordLen) (q : ℕ) :
    (SplitTape.step wCell s (.rmwWord i 0 0)).1.flatBit q = s.flatBit q := by
  rw [step_rmwWord_flatBit s hi (fits_zero _) (fits_zero _) q]
  exact ite_eq_right fun ⟨_, h⟩ => by simp only [Nat.zero_testBit, Bool.false_eq_true] at h

/-- Flattened bit view after an admissible `SplitTape.rmwBits`. -/
theorem rmwBits_flatBit {wCell : ℕ} (s : SplitTape.State wCell) (off n m v : ℕ)
    (h : off + n ≤ s.bitLen) (q : ℕ) :
    ((SplitTape.spec wCell).clientState s (SplitTape.rmwBits off n m v)).flatBit q =
      if wCell * s.wordLen + off ≤ q ∧ q < wCell * s.wordLen + off + n ∧
          m.testBit (q - (wCell * s.wordLen + off)) = true then
        v.testBit (q - (wCell * s.wordLen + off))
      else s.flatBit q := by
  obtain ⟨hw, _, he⟩ := SplitTape.rmwBits_state s off n m v h
  have hwl : ((SplitTape.spec wCell).clientState s (SplitTape.rmwBits off n m v)).wordLen =
      s.wordLen := congrArg Cslib.WordRAM.AddressSpace.frontier hw
  by_cases hqw : q < wCell * s.wordLen
  · rw [ite_eq_right (by omega)]
    dsimp only [SplitTape.State.flatBit]
    rw [hwl, ite_eq_left hqw, ite_eq_left hqw]
    exact congrArg (fun t : Cslib.WordRAM.AddressSpace => (t.mem (q / wCell)).testBit (q % wCell))
      hw
  · have hle : wCell * s.wordLen ≤ q := Nat.le_of_not_lt hqw
    dsimp only [SplitTape.State.flatBit]
    rw [hwl, ite_eq_right hqw, ite_eq_right hqw, he, Nat.sub_sub]
    by_cases hc : wCell * s.wordLen + off ≤ q ∧ q < wCell * s.wordLen + off + n ∧
        m.testBit (q - (wCell * s.wordLen + off)) = true
    · rw [ite_eq_left hc, ite_eq_left ⟨by omega, by omega, hc.2.2⟩]
    · rw [ite_eq_right hc, ite_eq_right fun ⟨h1, h2, h3⟩ => hc ⟨by omega, by omega, h3⟩]

/-! ## Compositional `RunsTo` specification triple -/

/-- Valid-history, peak-bit, and postcondition contract for `SplitTape.Prog`. -/
@[expose] def RunsTo {wCell : ℕ} {α : Type} (e : SplitTape.State wCell) (p : SplitTape.Prog α)
    (pk : ℕ) (post : SplitTape.State wCell → α → Prop) : Prop :=
  (SplitTape.spec wCell).ValidHistory e ((SplitTape.spec wCell).clientHistory e p) ∧
    SplitTape.peakBits wCell p e ≤ pk ∧
    post ((SplitTape.spec wCell).clientState e p) ((SplitTape.spec wCell).clientResult e p)

/-- Pure `RunsTo` rule. -/
theorem RunsTo.pure {wCell : ℕ} {α : Type} (e : SplitTape.State wCell) (a : α) :
    RunsTo e (pure a) e.totalBits fun e' r => e' = e ∧ r = a :=
  ⟨trivial, le_rfl, rfl, rfl⟩

/-- Weakening `RunsTo` peak bound and postcondition. -/
theorem RunsTo.weaken {wCell : ℕ} {α : Type} {e : SplitTape.State wCell} {p : SplitTape.Prog α}
    {pk pk' : ℕ} {P Q : SplitTape.State wCell → α → Prop} (h : RunsTo e p pk P)
    (hpk : pk ≤ pk') (hq : ∀ e' r, P e' r → Q e' r) :
    RunsTo e p pk' Q :=
  ⟨h.1, h.2.1.trans hpk, hq _ _ h.2.2⟩

/-- Weakening `RunsTo` peak bound alone. -/
theorem RunsTo.le {wCell : ℕ} {α : Type} {e : SplitTape.State wCell} {p : SplitTape.Prog α}
    {pk pk' : ℕ} {P : SplitTape.State wCell → α → Prop} (h : RunsTo e p pk P) (hpk : pk ≤ pk') :
    RunsTo e p pk' P :=
  h.weaken hpk fun _ _ hp => hp

/-- Sequential composition for `RunsTo`. -/
private theorem RunsTo.bind {wCell : ℕ} {α β : Type} {e : SplitTape.State wCell}
    {p : SplitTape.Prog α} {q : α → SplitTape.Prog β} {pk₁ pk₂ : ℕ}
    {P : SplitTape.State wCell → α → Prop} {Q : SplitTape.State wCell → β → Prop}
    (hp : RunsTo e p pk₁ P) (hq : ∀ e₁ a, P e₁ a → RunsTo e₁ (q a) pk₂ Q) :
    RunsTo e (p >>= q) (max pk₁ pk₂) Q := by
  obtain ⟨hpv, hppk, hppost⟩ := hp
  obtain ⟨hqv, hqpk, hqpost⟩ := hq _ _ hppost
  simp only [RunsTo, client_simps, SplitTape.peakBits_bind]
  exact ⟨⟨hpv, hqv⟩, max_le (hppk.trans (le_max_left _ _)) (hqpk.trans (le_max_right _ _)), hqpost⟩

/-- Sequential composition for `RunsTo` threading a uniform peak bound `pk`. -/
theorem RunsTo.bind_pk {wCell : ℕ} {α β : Type} {e : SplitTape.State wCell}
    {p : SplitTape.Prog α} {q : α → SplitTape.Prog β} {pk₁ pk : ℕ}
    {P : SplitTape.State wCell → α → Prop} {Q : SplitTape.State wCell → β → Prop}
    (hp : RunsTo e p pk₁ P) (hpk : pk₁ ≤ pk)
    (hq : ∀ e₁ a, P e₁ a → RunsTo e₁ (q a) pk Q) :
    RunsTo e (p >>= q) pk Q :=
  (hp.bind hq).le (max_le hpk le_rfl)

/-- `RunsTo` rule for an admissible `rmwWord`. -/
theorem RunsTo.call_rmwWord {wCell : ℕ} (e : SplitTape.State wCell) (i m v : ℕ)
    (hi : i < e.wordLen) (hm : Fits wCell m) (hv : Fits wCell v) :
    RunsTo e (SplitTape.call (.rmwWord i m v)) e.totalBits fun e' r =>
      e' = (SplitTape.step wCell e (.rmwWord i m v)).1 ∧ r = e.word i :=
  ⟨⟨⟨hi, hm, hv⟩, trivial⟩, by
    rw [SplitTape.peakBits_call, step_rmwWord_totalBits, max_self], rfl, rfl⟩

/-- `RunsTo` rule for an admissible `rmwBit`. -/
theorem RunsTo.call_rmwBit {wCell : ℕ} (e : SplitTape.State wCell) (p m v : ℕ)
    (hp : p < e.bitLen) (hm : Fits 1 m) (hv : Fits 1 v) :
    RunsTo e (SplitTape.call (.rmwBit p m v)) e.totalBits fun e' r =>
      e' = (SplitTape.step wCell e (.rmwBit p m v)).1 ∧ r = (e.extraBit p).toNat := by
  have htot : (SplitTape.step wCell e (.rmwBit p m v)).1.totalBits = e.totalBits := by
    dsimp only [SplitTape.State.totalBits, SplitTape.State.wordLen, SplitTape.State.bitLen]
    rw [SplitTape.step_rmwBit_bits e m v hp]
    dsimp only
    rfl
  exact ⟨⟨⟨hp, hm, hv⟩, trivial⟩, by rw [SplitTape.peakBits_call, htot, max_self],
    rfl, (e.toNat_extraBit p).symm⟩

/-- `RunsTo` rule for an admissible `allocBit`. -/
theorem RunsTo.call_allocBit {wCell : ℕ} (e : SplitTape.State wCell)
    (h : e.bitLen + 1 < 2 * wCell) :
    RunsTo e (SplitTape.call .allocBit) (e.totalBits + 1) fun e' _ =>
      e' = (SplitTape.step wCell e .allocBit).1 := by
  obtain ⟨hw, hb⟩ := SplitTape.step_allocBit_tapes e h
  have htot : (SplitTape.step wCell e .allocBit).1.totalBits = e.totalBits + 1 := by
    dsimp only [SplitTape.State.totalBits, SplitTape.State.wordLen, SplitTape.State.bitLen]
    rw [hw, hb]
    dsimp only [SplitTape.State.bitLen]
    omega
  exact ⟨⟨h, trivial⟩,
    (SplitTape.peakBits_call wCell _ e).trans_le (htot ▸ Nat.max_le.mpr ⟨by omega, le_rfl⟩), rfl⟩

/-- `RunsTo` rule for an admissible `releaseBit`. -/
theorem RunsTo.call_releaseBit {wCell : ℕ} (e : SplitTape.State wCell) (h : 1 ≤ e.bitLen) :
    RunsTo e (SplitTape.call .releaseBit) e.totalBits fun e' _ =>
      e' = (SplitTape.step wCell e .releaseBit).1 := by
  have hb := SplitTape.step_releaseBit_bits e h
  have htot : (SplitTape.step wCell e .releaseBit).1.totalBits ≤ e.totalBits := by
    have hw' : (SplitTape.step wCell e .releaseBit).1.wordLen = e.wordLen := rfl
    dsimp only [SplitTape.State.totalBits, SplitTape.State.bitLen] at ⊢
    rw [hw', hb]
    dsimp only [SplitTape.State.bitLen]
    omega
  exact ⟨⟨h, trivial⟩,
    (SplitTape.peakBits_call wCell _ e).trans_le (Nat.max_le.mpr ⟨le_rfl, htot⟩), rfl⟩

/-- `RunsTo` rule for `allocWord`. -/
theorem RunsTo.call_allocWord {wCell : ℕ} (e : SplitTape.State wCell) :
    RunsTo e (SplitTape.call .allocWord) (e.totalBits + wCell) fun e' _ =>
      e' = (SplitTape.step wCell e .allocWord).1 := by
  have hws := SplitTape.step_allocWord_words e
  have htot : (SplitTape.step wCell e .allocWord).1.totalBits = e.totalBits + wCell := by
    have hb' : (SplitTape.step wCell e .allocWord).1.bitLen = e.bitLen := rfl
    dsimp only [SplitTape.State.totalBits, SplitTape.State.wordLen] at ⊢
    rw [hb', hws]
    dsimp only [SplitTape.State.wordLen]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact ⟨⟨trivial, trivial⟩,
    (SplitTape.peakBits_call wCell _ e).trans_le (htot ▸ max_le (by omega) le_rfl), rfl⟩

/-- `RunsTo` rule for an admissible `releaseWord`. -/
theorem RunsTo.call_releaseWord {wCell : ℕ} (e : SplitTape.State wCell) (h : 1 ≤ e.wordLen) :
    RunsTo e (SplitTape.call .releaseWord) e.totalBits fun e' _ =>
      e' = (SplitTape.step wCell e .releaseWord).1 := by
  have hws := SplitTape.step_releaseWord_words e h
  have htot : (SplitTape.step wCell e .releaseWord).1.totalBits ≤ e.totalBits := by
    dsimp only [SplitTape.State.totalBits, SplitTape.State.wordLen, SplitTape.State.bitLen]
    rw [hws]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left wCell (Nat.sub_le _ 1)) _
  exact ⟨⟨h, trivial⟩, (SplitTape.peakBits_call wCell _ e).trans_le (max_le le_rfl htot), rfl⟩

/-- `RunsTo` rule for `SplitTape.rmwBits`. -/
private theorem RunsTo.rmwBits {wCell : ℕ} (e : SplitTape.State wCell) (off n m v : ℕ)
    (h : off + n ≤ e.bitLen) :
    RunsTo e (SplitTape.rmwBits off n m v) e.totalBits fun e' r =>
      e' = (SplitTape.spec wCell).clientState e (SplitTape.rmwBits off n m v) ∧
      r = Nat.ofBits fun j : Fin n => e.extraBit (off + j.val) :=
  ⟨SplitTape.rmwBits_valid e off n m v h, (SplitTape.rmwBits_cost e off n m v).2.2.2.le, rfl,
    SplitTape.rmwBits_result e off n m v⟩

/-- Read-only `RunsTo` rule for `SplitTape.rmwBits off n 0 0` preserving `e` and decoding from
`e.flatBit`. -/
private theorem RunsTo.rmwBits_read {wCell : ℕ} (e : SplitTape.State wCell) (off n : ℕ)
    (h : off + n ≤ e.bitLen) :
    RunsTo e (SplitTape.rmwBits off n 0 0) e.totalBits fun e' r =>
      e' = e ∧ r = Nat.ofBits fun j : Fin n => e.flatBit (wCell * e.wordLen + off + j.val) := by
  refine (RunsTo.rmwBits e off n 0 0 h).weaken le_rfl fun e' r ⟨he', hr⟩ => ?_
  subst he'
  refine ⟨SplitTape.State.ext_flatBits (SplitTape.rmwBits_lens e off n 0 0).1
      (SplitTape.rmwBits_lens e off n 0 0).2 fun q _ => ?_, ?_⟩
  · rw [rmwBits_flatBit e off n 0 0 h q,
      ite_eq_right fun ⟨_, _, hm⟩ => by simp only [Nat.zero_testBit, Bool.false_eq_true] at hm]
  · rw [hr]
    exact congrArg Nat.ofBits (funext fun j => by rw [Nat.add_assoc, e.flatBit_extra])

/-- Pull an `if` out of `>>=` (used for `do`-notation join points). -/
theorem RunsTo.ite_bind {wCell : ℕ} {α β : Type} (c : Prop) [Decidable c]
    (e : SplitTape.State wCell) (a b : SplitTape.Prog α) (k : α → SplitTape.Prog β)
    (pk : ℕ) (Q : SplitTape.State wCell → β → Prop)
    (h : RunsTo e ((if c then a else b) >>= k) pk Q) :
    RunsTo e (if c then a >>= k else b >>= k) pk Q := by
  by_cases hc : c <;> simp only [hc, ite_true, ite_false] at h ⊢ <;> exact h

/-- Conditional `rmwWord` or `pure 0` under `RunsTo`. -/
theorem RunsTo.ite_rmwWord {wCell : ℕ} (c : Prop) [Decidable c] (e : SplitTape.State wCell)
    (i m v : ℕ) (hval : c → i < e.wordLen ∧ Fits wCell m ∧ Fits wCell v) :
    RunsTo e (if c then SplitTape.call (.rmwWord i m v) else PFunctor.FreeM.pure (0 : ℕ))
      e.totalBits fun e' r =>
      e'.wordLen = e.wordLen ∧ e'.bitLen = e.bitLen ∧
      (∀ q, e'.flatBit q =
        if c ∧ q / wCell = i ∧ m.testBit (q % wCell) = true then v.testBit (q % wCell)
        else e.flatBit q) ∧
      (c → r = e.word i) := by
  by_cases hc : c
  · obtain ⟨hi, hm, hv⟩ := hval hc
    rw [ite_eq_left hc]
    refine (RunsTo.call_rmwWord e i m v hi hm hv).weaken le_rfl fun e' r ⟨he', hr⟩ => ?_
    subst he'
    refine ⟨step_rmwWord_wordLen e i m v, rfl, fun q => ?_, fun _ => hr⟩
    rw [step_rmwWord_flatBit e hi hm hv q]
    simp only [hc, true_and]
  · rw [ite_eq_right hc]
    refine (RunsTo.pure e 0).weaken le_rfl fun e' _ ⟨he', _⟩ => ?_
    subst he'
    refine ⟨rfl, rfl, fun q => ?_, fun h => absurd h hc⟩
    simp only [hc, false_and, ↓reduceIte]

/-- Exact quotient, shifted quotient, remainder identity, and remainder bound in the upper
`+ wCell` tail band. -/
theorem div_mod_add_wCell_tail {wCell M q : ℕ} (hw : 0 < wCell)
    (hle : wCell * (M / wCell) + wCell ≤ q) (hq : q < M + wCell) :
    q / wCell = M / wCell + 1 ∧ (q - wCell) / wCell = M / wCell ∧
      q % wCell = (q - wCell) % wCell ∧ q % wCell < M % wCell := by
  have hdm := Nat.div_add_mod M wCell
  have hMT := Nat.mod_lt M hw
  have hm1 : wCell * (M / wCell + 1) = wCell * (M / wCell) + wCell := Nat.mul_succ _ _
  have hm2 : wCell * (M / wCell + 1 + 1) = wCell * (M / wCell + 1) + wCell := Nat.mul_succ _ _
  obtain ⟨hqdiv, _⟩ := div_mod_of_mul_le_lt (hm1 ▸ hle) (hm2 ▸ by omega)
  obtain ⟨hqdiv', _⟩ := div_mod_of_mul_le_lt (by omega : wCell * (M / wCell) ≤ q - wCell)
    (by omega : q - wCell < wCell * (M / wCell) + wCell)
  have hq_dm : wCell * (M / wCell + 1) + q % wCell = q := hqdiv ▸ Nat.div_add_mod q wCell
  exact ⟨hqdiv, hqdiv', Nat.mod_eq_sub_mod (by omega), by omega⟩

/-- Single-call history of `SplitTape.call o` is `[o]`. -/
theorem clientHistory_call {wCell : ℕ} (s : SplitTape.State wCell) (o : SplitOp) :
    (SplitTape.spec wCell).clientHistory s (SplitTape.call o) = [o] := rfl

/-- Decode `len` extra bits of `encode` into a masked slot value from `s.readSlot`. -/
theorem ofBits_encode_extra {wCell K : ℕ} (hw : 1 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) (off len slot : ℕ) (hslot : slot < s.bitLen / wCell)
    (hlen : len ≤ wCell)
    (hbit : ∀ k : Fin len, (encode wCell hw sd s).extraBit (off + k.val) =
      (s.readSlot wCell slot).testBit k.val) :
    (Nat.ofBits fun k : Fin len => (encode wCell hw sd s).flatBit
        (wCell * (encode wCell hw sd s).wordLen + off + k.val)) =
      s.readSlot wCell slot &&& (2 ^ len - 1) :=
  ofBits_extra_eq_readSlot (encode wCell hw sd s) s off slot
    (hlen.trans (slotWidth_of_lt hslot).ge) fun k => by
      rw [Nat.add_assoc, SplitTape.State.flatBit_extra, hbit k,
        testBit_readSlot_of_lt s hslot (k.isLt.trans_le hlen)]

/-- Read bit `k` of word `i` via flattened-bit agreement with `s'`. -/
theorem testBit_word_of_flatBit {wCell : ℕ} (e : SplitTape.State wCell)
    (s' : TailedSpace.State) {i k : ℕ} (h1 : i < e.wordLen) (h2 : i < s'.bitLen / wCell)
    (hk : k < wCell) (hflat : ∀ q < wCell * e.wordLen, e.flatBit q = s'.bit q) :
    (e.word i).testBit k = s'.bit (i * wCell + k) := by
  rw [word_eq_readSlot_of_flatBit e s' h1 h2 hflat, TailedSpace.State.testBit_readSlot,
    slotWidth_of_lt h2, ite_eq_left hk]

/-- Simplified `step_rmwWord_flatBit` when the mask is `2 ^ T - 1` for `T ≤ wCell`. -/
theorem step_rmwWord_flatBit_loMask {wCell : ℕ} (e : SplitTape.State wCell)
    {i T v : ℕ} (hi : i < e.wordLen) (hT : T ≤ wCell) (hv : Fits wCell v) (q : ℕ) :
    (SplitTape.step wCell e (.rmwWord i (2 ^ T - 1) v)).1.flatBit q =
      if q / wCell = i ∧ q % wCell < T then v.testBit (q % wCell) else e.flatBit q := by
  rw [step_rmwWord_flatBit e hi (mask_lo_lt hT) hv q]
  by_cases h : q / wCell = i ∧ q % wCell < T
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, (testBit_loMask_iff T _).mpr h.2⟩]
  · rw [ite_eq_right h, ite_eq_right fun ⟨h1, h2⟩ => h ⟨h1, (testBit_loMask_iff T _).mp h2⟩]

/-- Simplified `step_rmwWord_flatBit` for a full-word write with mask `2 ^ wCell - 1`. -/
theorem step_rmwWord_flatBit_full {wCell : ℕ} (hw : 0 < wCell) (e : SplitTape.State wCell)
    {i v : ℕ} (hi : i < e.wordLen) (hv : Fits wCell v) (q : ℕ) :
    (SplitTape.step wCell e (.rmwWord i (2 ^ wCell - 1) v)).1.flatBit q =
      if q / wCell = i then v.testBit (q % wCell) else e.flatBit q := by
  rw [step_rmwWord_flatBit_loMask e hi le_rfl hv q]
  simp only [Nat.mod_lt q hw, and_true]

/-- `step_rmwWord_flatBit` is unchanged at all flat-bit positions `wCell * j ≤ q` with `i < j`. -/
theorem step_rmwWord_flatBit_of_mul_le {wCell : ℕ} (hw : 0 < wCell)
    (e : SplitTape.State wCell) {i m v j q : ℕ} (hi : i < e.wordLen) (hm : Fits wCell m)
    (hv : Fits wCell v) (hij : i < j) (hle : wCell * j ≤ q) :
    (SplitTape.step wCell e (.rmwWord i m v)).1.flatBit q = e.flatBit q := by
  rw [step_rmwWord_flatBit e hi hm hv q, ite_eq_right fun h => div_ne_of_mul_le hw hij hle h.1]

/-- Bind-ready `RunsTo` rule for `SplitTape.call (.rmwWord i m v)`. -/
theorem runsTo_rmwWord {wCell : ℕ} {α : Type} {e : SplitTape.State wCell}
    {i m v pk : ℕ} {k : ℕ → SplitTape.Prog α} {Q : SplitTape.State wCell → α → Prop}
    (hi : i < e.wordLen) (hm : Fits wCell m) (hv : Fits wCell v) (hpk : e.totalBits ≤ pk)
    (hk : RunsTo (SplitTape.step wCell e (.rmwWord i m v)).1 (k (e.word i)) pk Q) :
    RunsTo e (SplitTape.call (.rmwWord i m v) >>= k) pk Q :=
  RunsTo.bind_pk (RunsTo.call_rmwWord e i m v hi hm hv) hpk fun _ _ ⟨he, hr⟩ => he ▸ hr ▸ hk

/-- Bind-ready read-only `RunsTo` rule for `SplitTape.rmwBits off n 0 0`. -/
theorem runsTo_rmwBits_read {wCell : ℕ} {α : Type} {e : SplitTape.State wCell}
    {off n pk : ℕ} {k : ℕ → SplitTape.Prog α} {Q : SplitTape.State wCell → α → Prop}
    (h : off + n ≤ e.bitLen) (hpk : e.totalBits ≤ pk)
    (hk : RunsTo e (k (Nat.ofBits fun j : Fin n =>
      e.flatBit (wCell * e.wordLen + off + j.val))) pk Q) :
    RunsTo e (SplitTape.rmwBits off n 0 0 >>= k) pk Q :=
  RunsTo.bind_pk (RunsTo.rmwBits_read e off n h) hpk fun _ _ ⟨he, hr⟩ => he ▸ hr ▸ hk

/-- Bind-ready `RunsTo` rule for `SplitTape.rmwBits`. -/
theorem runsTo_rmwBits {wCell : ℕ} {α : Type} {e : SplitTape.State wCell}
    {off n m v pk : ℕ} {k : ℕ → SplitTape.Prog α} {Q : SplitTape.State wCell → α → Prop}
    (h : off + n ≤ e.bitLen) (hpk : e.totalBits ≤ pk)
    (hk : RunsTo ((SplitTape.spec wCell).clientState e (SplitTape.rmwBits off n m v))
      (k (Nat.ofBits fun j : Fin n => e.extraBit (off + j.val))) pk Q) :
    RunsTo e (SplitTape.rmwBits off n m v >>= k) pk Q :=
  RunsTo.bind_pk (RunsTo.rmwBits e off n m v h) hpk fun _ _ ⟨he, hr⟩ => he ▸ hr ▸ hk

/-- Finish `reswap` by writing `(off, n)` on the bit tape and matching `encode wCell hw sd s'`. -/
theorem runsTo_rmwBits_encode {wCell K : ℕ} (hw : 1 ≤ wCell) (sd : Seed wCell K)
    (s' : TailedSpace.State) (e : SplitTape.State wCell) (off n m v : ℕ)
    (h : off + n ≤ e.bitLen) (hpk : e.totalBits ≤ s'.bitLen)
    (hwl : e.wordLen = wordLen wCell sd s'.bitLen) (hbl : e.bitLen = bitLen wCell sd s'.bitLen)
    (hflat : ∀ q < s'.bitLen,
      (if wCell * e.wordLen + off ≤ q ∧ q < wCell * e.wordLen + off + n ∧
          m.testBit (q - (wCell * e.wordLen + off)) = true then
        v.testBit (q - (wCell * e.wordLen + off))
      else e.flatBit q) = s'.bit (swapIdx wCell sd s'.bitLen q)) :
    RunsTo e (SplitTape.rmwBits off n m v >>= fun _ => pure ()) s'.bitLen fun e' _ =>
      e' = encode wCell hw sd s' := by
  refine runsTo_rmwBits h hpk ((RunsTo.pure _ _).weaken (rmwBits_totalBits e off n m v ▸ hpk)
    fun e' _ ⟨he', _⟩ => ?_)
  subst he'
  have hst := SplitTape.rmwBits_lens e off n m v
  refine SplitTape.State.ext_flatBits (hst.1.trans hwl) (hst.2.trans hbl) fun q hq => ?_
  have hq' : q < s'.bitLen := totalBits_eq_of_lens (hst.1.trans hwl) (hst.2.trans hbl) ▸ hq
  rw [flatBit_encode hw sd s' hq', rmwBits_flatBit e off n m v h q]
  exact hflat q hq'

/-- Bridge from `RunsTo` on `encode wCell hw sd s` with flattened bit agreement to the
three-part `resizeClient_spec` postcondition. -/
theorem resizeOk_of_runsTo {wCell K : ℕ} {hw : 1 ≤ wCell} {sd : Seed wCell K}
    {s : TailedSpace.State} {M' : ℕ} {p : SplitTape.Prog Unit} {pk : ℕ}
    (hrun : RunsTo (encode wCell hw sd s) p pk fun e' _ =>
      e'.wordLen = wordLen wCell sd M' ∧ e'.bitLen = bitLen wCell sd M' ∧
      ∀ q < M', e'.flatBit q = (s.resize M').bit (swapIdx wCell sd M' q))
    (hpk : pk ≤ max s.bitLen M') :
    let e := encode wCell hw sd s
    (SplitTape.spec wCell).ValidHistory e ((SplitTape.spec wCell).clientHistory e p) ∧
      (SplitTape.spec wCell).clientState e p = encode wCell hw sd (s.resize M') ∧
      SplitTape.peakBits wCell p e ≤ max s.bitLen M' := by
  obtain ⟨hv, hpk', hwl, hbl, hflat⟩ := hrun
  refine ⟨hv, SplitTape.State.ext_flatBits hwl hbl fun q hq => ?_, hpk'.trans hpk⟩
  have hq' : q < M' := by
    have htot := totalBits_eq_of_lens hwl hbl
    exact htot ▸ hq
  rw [hflat q hq', flatBit_encode hw sd (s.resize M') hq']
  rfl

end Cslib.DataStructure.Succinct.RandomSwap

end
