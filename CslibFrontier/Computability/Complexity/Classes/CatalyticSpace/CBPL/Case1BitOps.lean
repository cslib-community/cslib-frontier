/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.TransparentProgram
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Bit-Level `ZMod (2^m)` Matrix Storage, Ripple Arithmetic, and `MatPowFrame` Encoding

Pure functional primitives on a Boolean tape `ℕ → Bool` supporting Case 1 of `CBPLCollapse`:
1. `readBitsNat` / `readBitsZMod`: little-endian `m`-bit unsigned and `ZMod (2^m)` views.
2. `rippleAt` / `rippleShift`: carry-free in-place addition/subtraction of `± 2^startBit`.
3. `mulAddZModTape`: schoolbook bit-level multiply-accumulate into a disjoint `m`-bit window.
4. `matEntryAddr` / `readSlotMat` / `leafAddMatTape` / `mulAddMatTape` / `matPowTapeStep`:
   bit-level simulation of `Cslib.Catalytic.matPowIterStep` over `ZMod (2^m)` matrices, with
   bit-for-bit restoration when paired with `sign = true` then `sign = false`.
5. `encodeFrame` / `decodeFrame` / `encodeStack`: base-37 stack encoding bounded by `37 ^ L`.

## References

- M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, FOCS 2025,
  pp. 455–463 [KouckyMertzPyneSami2025].
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Complexity.Case1BitOps

open Cslib.Catalytic

/-! ## Section 1: Little-Endian `m`-Bit Windows and `ZMod (2^m)` View -/

/-- Little-endian natural number encoded by bits `[base, base + m)` of `tape`. -/
@[expose] def readBitsNat (tape : ℕ → Bool) (base m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, if tape (base + i) then 2 ^ i else 0

/-- `ZMod (2^m)` element encoded by bits `[base, base + m)` of `tape`. -/
@[expose] def readBitsZMod (tape : ℕ → Bool) (base m : ℕ) : ZMod (2 ^ m) :=
  (readBitsNat tape base m : ZMod (2 ^ m))

/-- Reading zero bits yields `0`. -/
@[simp]
theorem readBitsNat_zero (tape : ℕ → Bool) (base : ℕ) :
    readBitsNat tape base 0 = 0 := by
  simp only [readBitsNat, Finset.range_zero, Finset.sum_empty]

/-- Appending the `m`-th bit to a little-endian `m`-bit window adds its weighted value. -/
theorem readBitsNat_succ (tape : ℕ → Bool) (base m : ℕ) :
    readBitsNat tape base (m + 1) =
      readBitsNat tape base m + if tape (base + m) then 2 ^ m else 0 := by
  simp only [readBitsNat, Finset.sum_range_succ]

/-- Splitting off the least-significant bit of a little-endian `(m + 1)`-bit window. -/
theorem readBitsNat_succ' (tape : ℕ → Bool) (base m : ℕ) :
    readBitsNat tape base (m + 1) =
      (if tape base then 1 else 0) + 2 * readBitsNat tape (base + 1) m := by
  unfold readBitsNat
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_zero, pow_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have haddr : base + (i + 1) = base + 1 + i := by omega
  rw [haddr]
  split_ifs <;> ring

/-- An `m`-bit little-endian window represents a natural number strictly below `2 ^ m`. -/
theorem readBitsNat_lt (tape : ℕ → Bool) (base m : ℕ) :
    readBitsNat tape base m < 2 ^ m := by
  induction m generalizing base with
  | zero => simp only [readBitsNat_zero, pow_zero, zero_lt_one]
  | succ m ih =>
    rw [readBitsNat_succ']
    have h := ih (base + 1)
    split_ifs <;> omega

/-- `readBitsNat` depends only on the tape bits in `[base, base + m)`. -/
theorem readBitsNat_congr {t1 t2 : ℕ → Bool} {base m : ℕ}
    (h : ∀ i, i < m → t1 (base + i) = t2 (base + i)) :
    readBitsNat t1 base m = readBitsNat t2 base m := by
  unfold readBitsNat
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [h i hi]

/-- `readBitsZMod` depends only on the tape bits in `[base, base + m)`. -/
theorem readBitsZMod_congr {t1 t2 : ℕ → Bool} {base m : ℕ}
    (h : ∀ i, i < m → t1 (base + i) = t2 (base + i)) :
    readBitsZMod t1 base m = readBitsZMod t2 base m := by
  simp only [readBitsZMod, readBitsNat_congr h]

/-- Splitting an `m`-bit little-endian window at offset `k ≤ m`. -/
theorem readBitsNat_split (tape : ℕ → Bool) (base k m : ℕ) (hkm : k ≤ m) :
    readBitsNat tape base m =
      readBitsNat tape base k + 2 ^ k * readBitsNat tape (base + k) (m - k) := by
  induction k generalizing base m with
  | zero =>
    simp only [readBitsNat_zero, pow_zero, Nat.add_zero, Nat.sub_zero, one_mul, zero_add]
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [readBitsNat_succ', readBitsNat_succ']
      have hkm' : k ≤ m := by omega
      have hrec := ih (base + 1) m hkm'
      have hsub : m + 1 - (k + 1) = m - k := by omega
      have haddr : base + 1 + k = base + (k + 1) := by omega
      rw [hrec, hsub, haddr]
      ring

/-- The `i`-th bit of `readBitsNat tape base m` (for `i < m`) equals `tape (base + i)`. -/
theorem readBitsNat_testBit (tape : ℕ → Bool) (base m i : ℕ) (hi : i < m) :
    (readBitsNat tape base m).testBit i = tape (base + i) := by
  induction i generalizing base m with
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      rw [readBitsNat_succ']
      simp only [Nat.add_zero, Nat.testBit_zero]
      cases tape base
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Nat.mul_mod_right,
          decide_eq_false_iff_not]
        omega
      · simp only [↓reduceIte, Nat.add_mul_mod_self_left, decide_eq_true_eq]
  | succ i ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [readBitsNat_succ', Nat.testBit_succ]
      have hdiv :
          ((if tape base then 1 else 0) + 2 * readBitsNat tape (base + 1) m) / 2 =
            readBitsNat tape (base + 1) m := by
        cases tape base <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      rw [hdiv]
      have haddr : base + (i + 1) = base + 1 + i := by omega
      rw [haddr]
      exact ih (base + 1) m (by omega)

/-- The canonical `ZMod (2 ^ m)` representative of `readBitsZMod` is `readBitsNat`. -/
theorem readBitsZMod_val (tape : ℕ → Bool) (base m : ℕ) :
    (readBitsZMod tape base m).val = readBitsNat tape base m := by
  have : NeZero (2 ^ m) := ⟨by positivity⟩
  unfold readBitsZMod
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (readBitsNat_lt tape base m)]

/-- Equal `readBitsZMod` values over `[base, base + m)` imply bitwise equality on the window. -/
theorem tape_eq_of_readBitsZMod_eq {t1 t2 : ℕ → Bool} {base m : ℕ}
    (h : readBitsZMod t1 base m = readBitsZMod t2 base m) {i : ℕ} (hi : i < m) :
    t1 (base + i) = t2 (base + i) := by
  have hnat : readBitsNat t1 base m = readBitsNat t2 base m := by
    rw [← readBitsZMod_val t1 base m, ← readBitsZMod_val t2 base m, h]
  rw [← readBitsNat_testBit t1 base m i hi, ← readBitsNat_testBit t2 base m i hi, hnat]

/-! ## Section 2: Carry-Free In-Place Ripple Addition/Subtraction -/

/-- In-place ripple addition (`sign = true`, `+1`) or subtraction (`sign = false`, `-1`)
at bit window `[base, base + len)`. -/
@[expose] def rippleAt (tape : ℕ → Bool) (base : ℕ) : ℕ → Bool → (ℕ → Bool)
  | 0, _ => tape
  | len + 1, sign =>
    let b := tape base
    let tape1 := Function.update tape base (!b)
    if b == sign then rippleAt tape1 (base + 1) len sign else tape1

/-- `rippleAt` leaves all tape addresses outside `[base, base + len)` unchanged. -/
theorem rippleAt_outside (tape : ℕ → Bool) (base len : ℕ) (sign : Bool) {addr : ℕ}
    (h : addr < base ∨ base + len ≤ addr) :
    rippleAt tape base len sign addr = tape addr := by
  induction len generalizing tape base with
  | zero => rfl
  | succ len ih =>
    simp only [rippleAt]
    have hne : addr ≠ base := by omega
    split_ifs with hcond
    · rw [ih (Function.update tape base (!tape base)) (base + 1) (by omega)]
      exact Function.update_of_ne hne _ _
    · exact Function.update_of_ne hne _ _

/-- `rippleAt` shifts the `len`-bit little-endian integer by `±1` modulo `2 ^ len`. -/
theorem rippleAt_int_mod (tape : ℕ → Bool) (base len : ℕ) (sign : Bool) :
    ∃ q : ℤ,
      (readBitsNat (rippleAt tape base len sign) base len : ℤ) =
        (readBitsNat tape base len : ℤ) + (if sign then 1 else -1) + q * (2 ^ len : ℤ) := by
  induction len generalizing tape base with
  | zero =>
    refine ⟨-(if sign then 1 else -1), ?_⟩
    simp only [rippleAt, readBitsNat_zero, Nat.cast_zero, pow_zero]
    ring
  | succ len ih =>
    simp only [rippleAt]
    set tape1 := Function.update tape base (!(tape base))
    have hlow : ∀ i, i < len → tape1 (base + 1 + i) = tape (base + 1 + i) := by
      intro i _
      exact Function.update_of_ne (by omega) _ _
    have hread1 : readBitsNat tape1 (base + 1) len = readBitsNat tape (base + 1) len :=
      readBitsNat_congr hlow
    by_cases hcond : (tape base == sign) = true
    · simp only [hcond, ↓reduceIte]
      have hbase_eq : rippleAt tape1 (base + 1) len sign base = !(tape base) := by
        rw [rippleAt_outside tape1 (base + 1) len sign (by omega)]
        exact Function.update_self base (!(tape base)) tape
      obtain ⟨q, hq⟩ := ih tape1 (base + 1)
      refine ⟨q, ?_⟩
      rw [readBitsNat_succ', readBitsNat_succ', hbase_eq]
      push_cast
      rw [hq, hread1]
      cases hb : tape base <;> cases sign
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        ring
      · rw [hb] at hcond
        contradiction
      · rw [hb] at hcond
        contradiction
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        ring
    · have hcondF : (tape base == sign) = false := Bool.eq_false_iff.mpr hcond
      simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
      refine ⟨0, ?_⟩
      rw [readBitsNat_succ', readBitsNat_succ']
      have hbase_eq : tape1 base = !(tape base) := Function.update_self base (!(tape base)) tape
      rw [hbase_eq, hread1]
      push_cast
      cases hb : tape base <;> cases sign
      · rw [hb] at hcondF
        contradiction
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        ring
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        ring
      · rw [hb] at hcondF
        contradiction

/-- In-place addition/subtraction of `signedOne sign * 2^startBit (mod 2^m)`
inside `[base, base + m)`. Acts as a no-op if `m ≤ startBit`. -/
@[expose] def rippleShift (tape : ℕ → Bool) (base m startBit : ℕ) (sign : Bool) : ℕ → Bool :=
  if startBit < m then rippleAt tape (base + startBit) (m - startBit) sign else tape

/-- `rippleShift` leaves all tape addresses outside `[base, base + m)` unchanged. -/
theorem rippleShift_outside (tape : ℕ → Bool) (base m startBit : ℕ) (sign : Bool) {addr : ℕ}
    (h : addr < base ∨ base + m ≤ addr) :
    rippleShift tape base m startBit sign addr = tape addr := by
  unfold rippleShift
  split_ifs with hlt
  · exact rippleAt_outside tape (base + startBit) (m - startBit) sign (by omega)
  · rfl

/-- `rippleShift` adds `signedOne sign * 2 ^ startBit` modulo `2 ^ m` in `[base, base + m)`. -/
theorem rippleShift_spec (tape : ℕ → Bool) (base m startBit : ℕ) (sign : Bool) :
    readBitsZMod (rippleShift tape base m startBit sign) base m =
      readBitsZMod tape base m + signedOne sign * (2 ^ startBit : ZMod (2 ^ m)) := by
  unfold rippleShift
  split_ifs with hlt
  · set t' := rippleAt tape (base + startBit) (m - startBit) sign
    have hlow : ∀ i, i < startBit → t' (base + i) = tape (base + i) := by
      intro i hi
      exact rippleAt_outside tape (base + startBit) (m - startBit) sign (by omega)
    have hlow_eq : readBitsNat t' base startBit = readBitsNat tape base startBit :=
      readBitsNat_congr hlow
    obtain ⟨q, hq⟩ := rippleAt_int_mod tape (base + startBit) (m - startBit) sign
    have hsplit1 := readBitsNat_split t' base startBit m (by omega)
    have hsplit2 := readBitsNat_split tape base startBit m (by omega)
    have hint :
        (readBitsNat t' base m : ℤ) =
          (readBitsNat tape base m : ℤ) +
            (if sign then (1 : ℤ) else -1) * (2 ^ startBit : ℤ) +
            q * (2 ^ m : ℤ) := by
      have hpow : (2 ^ startBit : ℤ) * (2 ^ (m - startBit) : ℤ) = (2 ^ m : ℤ) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hsplit1, hsplit2, hlow_eq]
      push_cast
      rw [hq]
      linear_combination q * hpow
    -- Cast equality in ℤ to ZMod (2^m)
    have hcast := congrArg (Int.cast (R := ZMod (2 ^ m))) hint
    have hmod0 : ((2 : ZMod (2 ^ m)) ^ m) = 0 := by
      calc (2 : ZMod (2 ^ m)) ^ m = ((2 ^ m : ℕ) : ZMod (2 ^ m)) := by push_cast; rfl
        _ = 0 := ZMod.natCast_self (2 ^ m)
    have hsgn :
        (Int.cast (R := ZMod (2 ^ m)) (if sign then (1 : ℤ) else -1)) = signedOne sign := by
      cases sign <;>
        simp only [Bool.false_eq_true, ↓reduceIte, signedOne, Int.cast_neg, Int.cast_one]
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hcast
    rw [hsgn, hmod0, mul_zero, add_zero] at hcast
    exact hcast
  · have hpow0 : (2 ^ startBit : ZMod (2 ^ m)) = 0 := by
      have hdiv : 2 ^ m ∣ 2 ^ startBit := Nat.pow_dvd_pow 2 (by omega)
      have h0 : ((2 ^ startBit : ℕ) : ZMod (2 ^ m)) = 0 :=
        (ZMod.natCast_eq_zero_iff (2 ^ startBit) (2 ^ m)).2 hdiv
      simp only [Nat.cast_pow, Nat.cast_ofNat] at h0
      exact h0
    rw [hpow0, mul_zero, add_zero]

/-! ## Section 3: Leaf Entry (`0, 1, 2`) and Schoolbook Multiply-Add -/

/-- Add `signedOne sign * entry` (for `entry ∈ {0, 1, 2}`) into window `[base, base + m)`. -/
@[expose] def addSmallEntryTape (tape : ℕ → Bool) (base m entry : ℕ) (sign : Bool) : ℕ → Bool :=
  match entry with
  | 0 => tape
  | 1 => rippleShift tape base m 0 sign
  | _ => rippleShift tape base m 1 sign

/-- `addSmallEntryTape` leaves all tape addresses outside `[base, base + m)` unchanged. -/
theorem addSmallEntryTape_outside (tape : ℕ → Bool) (base m entry : ℕ) (sign : Bool) {addr : ℕ}
    (h : addr < base ∨ base + m ≤ addr) :
    addSmallEntryTape tape base m entry sign addr = tape addr := by
  cases entry with
  | zero => rfl
  | succ e =>
    cases e with
    | zero => exact rippleShift_outside tape base m 0 sign h
    | succ _ => exact rippleShift_outside tape base m 1 sign h

/-- For `entry ≤ 2`, `addSmallEntryTape` adds `signedOne sign * entry` modulo `2 ^ m`. -/
theorem addSmallEntryTape_spec (tape : ℕ → Bool) (base m entry : ℕ) (sign : Bool)
    (hle : entry ≤ 2) :
    readBitsZMod (addSmallEntryTape tape base m entry sign) base m =
      readBitsZMod tape base m + signedOne sign * (entry : ZMod (2 ^ m)) := by
  match entry, hle with
  | 0, _ => simp only [addSmallEntryTape, Nat.cast_zero, mul_zero, add_zero]
  | 1, _ =>
    have h := rippleShift_spec tape base m 0 sign
    simp only [pow_zero] at h
    simp only [addSmallEntryTape, Nat.cast_one]
    exact h
  | 2, _ =>
    have h := rippleShift_spec tape base m 1 sign
    simp only [pow_one] at h
    simp only [addSmallEntryTape, Nat.cast_ofNat]
    exact h

/-- Inner bit loop for schoolbook multiply-add: for fixed `b1`, accumulate
`a[b1] * b[b2] * 2^(b1 + b2)` over `b2 ∈ [0, k)`. -/
@[expose] def mulAddInnerTape (tape : ℕ → Bool) (dstBase aBase bBase m b1 : ℕ) (sign : Bool) :
    ℕ → (ℕ → Bool)
  | 0 => tape
  | k + 1 =>
    let t1 := mulAddInnerTape tape dstBase aBase bBase m b1 sign k
    if t1 (aBase + b1) && t1 (bBase + k) then
      rippleShift t1 dstBase m (b1 + k) sign
    else
      t1

/-- `mulAddInnerTape` leaves all tape addresses outside `[dstBase, dstBase + m)` unchanged. -/
theorem mulAddInnerTape_outside (tape : ℕ → Bool) (dstBase aBase bBase m b1 : ℕ) (sign : Bool)
    (k : ℕ) {addr : ℕ} (h : addr < dstBase ∨ dstBase + m ≤ addr) :
    mulAddInnerTape tape dstBase aBase bBase m b1 sign k addr = tape addr := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [mulAddInnerTape]
    split_ifs
    · rw [rippleShift_outside _ dstBase m (b1 + k) sign h, ih]
    · exact ih

/-- `mulAddInnerTape` accumulates the partial inner bit-product sum for fixed `b1`. -/
theorem mulAddInnerTape_spec (tape : ℕ → Bool) (dstBase aBase bBase m b1 : ℕ) (sign : Bool)
    (k : ℕ)
    (hdisjA : aBase + b1 < dstBase ∨ dstBase + m ≤ aBase + b1)
    (hdisjB : ∀ j, j < k → bBase + j < dstBase ∨ dstBase + m ≤ bBase + j) :
    readBitsZMod (mulAddInnerTape tape dstBase aBase bBase m b1 sign k) dstBase m =
      readBitsZMod tape dstBase m +
        ∑ j ∈ Finset.range k,
          if tape (aBase + b1) && tape (bBase + j) then
            signedOne sign * (2 ^ (b1 + j) : ZMod (2 ^ m))
          else 0 := by
  induction k with
  | zero => simp only [mulAddInnerTape, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ k ih =>
    simp only [mulAddInnerTape]
    have hdisjB' : ∀ j, j < k → bBase + j < dstBase ∨ dstBase + m ≤ bBase + j :=
      fun j hj => hdisjB j (Nat.lt_succ_of_lt hj)
    have ha :
        mulAddInnerTape tape dstBase aBase bBase m b1 sign k (aBase + b1) = tape (aBase + b1) :=
      mulAddInnerTape_outside tape dstBase aBase bBase m b1 sign k hdisjA
    have hb : mulAddInnerTape tape dstBase aBase bBase m b1 sign k (bBase + k) = tape (bBase + k) :=
      mulAddInnerTape_outside tape dstBase aBase bBase m b1 sign k (hdisjB k (Nat.lt_succ_self k))
    rw [ha, hb, Finset.sum_range_succ, ← add_assoc]
    split_ifs with hbit
    · rw [rippleShift_spec, ih hdisjB']
    · rw [ih hdisjB', add_zero]

/-- Outer bit loop for schoolbook multiply-add: accumulate `signedOne sign * a * b (mod 2^m)`
into `[dstBase, dstBase + m)` over `b1 ∈ [0, k)`. -/
@[expose] def mulAddOuterTape (tape : ℕ → Bool) (dstBase aBase bBase m : ℕ) (sign : Bool) :
    ℕ → (ℕ → Bool)
  | 0 => tape
  | k + 1 =>
    let t1 := mulAddOuterTape tape dstBase aBase bBase m sign k
    mulAddInnerTape t1 dstBase aBase bBase m k sign (m - k)

/-- Full schoolbook multiply-accumulate `dst += signedOne sign * a * b (mod 2^m)`. -/
@[expose]
def mulAddZModTape (tape : ℕ → Bool) (dstBase aBase bBase m : ℕ) (sign : Bool) : ℕ → Bool :=
  mulAddOuterTape tape dstBase aBase bBase m sign m

/-- `mulAddOuterTape` leaves all tape addresses outside `[dstBase, dstBase + m)` unchanged. -/
theorem mulAddOuterTape_outside (tape : ℕ → Bool) (dstBase aBase bBase m : ℕ) (sign : Bool)
    (k : ℕ) {addr : ℕ} (h : addr < dstBase ∨ dstBase + m ≤ addr) :
    mulAddOuterTape tape dstBase aBase bBase m sign k addr = tape addr := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [mulAddOuterTape]
    rw [mulAddInnerTape_outside _ dstBase aBase bBase m k sign (m - k) h, ih]

/-- `mulAddZModTape` leaves all tape addresses outside `[dstBase, dstBase + m)` unchanged. -/
theorem mulAddZModTape_outside (tape : ℕ → Bool) (dstBase aBase bBase m : ℕ) (sign : Bool)
    {addr : ℕ} (h : addr < dstBase ∨ dstBase + m ≤ addr) :
    mulAddZModTape tape dstBase aBase bBase m sign addr = tape addr :=
  mulAddOuterTape_outside tape dstBase aBase bBase m sign m h

private theorem mulAddOuterTape_spec (tape : ℕ → Bool) (dstBase aBase bBase m : ℕ) (sign : Bool)
    (k : ℕ) (hkm : k ≤ m)
    (hdisjA : ∀ i, i < m → aBase + i < dstBase ∨ dstBase + m ≤ aBase + i)
    (hdisjB : ∀ j, j < m → bBase + j < dstBase ∨ dstBase + m ≤ bBase + j) :
    readBitsZMod (mulAddOuterTape tape dstBase aBase bBase m sign k) dstBase m =
      readBitsZMod tape dstBase m +
        ∑ b1 ∈ Finset.range k, ∑ b2 ∈ Finset.range (m - b1),
          if tape (aBase + b1) && tape (bBase + b2) then
            signedOne sign * (2 ^ (b1 + b2) : ZMod (2 ^ m))
          else 0 := by
  induction k with
  | zero => simp only [mulAddOuterTape, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ k ih =>
    simp only [mulAddOuterTape]
    have hkm' : k ≤ m := by omega
    have hinner := mulAddInnerTape_spec
      (mulAddOuterTape tape dstBase aBase bBase m sign k)
      dstBase aBase bBase m k sign (m - k)
      (hdisjA k (by omega))
      (fun j hj => hdisjB j (by omega))
    rw [hinner, ih hkm', Finset.sum_range_succ, add_assoc]
    congr 2
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have ha := mulAddOuterTape_outside tape dstBase aBase bBase m sign k (hdisjA k (by omega))
    have hb := mulAddOuterTape_outside tape dstBase aBase bBase m sign k (hdisjB j (by omega))
    rw [ha, hb]

/-- On disjoint windows, `mulAddZModTape` adds `signedOne sign * (a * b)` into `dst`
modulo `2 ^ m`. -/
theorem mulAddZModTape_spec (tape : ℕ → Bool) (dstBase aBase bBase m : ℕ) (sign : Bool)
    (hdisjA : aBase + m ≤ dstBase ∨ dstBase + m ≤ aBase)
    (hdisjB : bBase + m ≤ dstBase ∨ dstBase + m ≤ bBase) :
    readBitsZMod (mulAddZModTape tape dstBase aBase bBase m sign) dstBase m =
      readBitsZMod tape dstBase m +
        signedOne sign * (readBitsZMod tape aBase m * readBitsZMod tape bBase m) := by
  have hA : ∀ i, i < m → aBase + i < dstBase ∨ dstBase + m ≤ aBase + i := by
    intro i hi; omega
  have hB : ∀ j, j < m → bBase + j < dstBase ∨ dstBase + m ≤ bBase + j := by
    intro j hj; omega
  unfold mulAddZModTape
  rw [mulAddOuterTape_spec tape dstBase aBase bBase m sign m le_rfl hA hB]
  congr 1
  -- Extend inner sum from `range (m - b1)` to `range m`, since
  -- `2 ^ (b1 + b2) = 0` in `ZMod (2 ^ m)` whenever `b1 + b2 ≥ m`.
  have hext :
      (∑ b1 ∈ Finset.range m, ∑ b2 ∈ Finset.range (m - b1),
        if tape (aBase + b1) && tape (bBase + b2) then
          signedOne sign * (2 ^ (b1 + b2) : ZMod (2 ^ m))
        else 0) =
      ∑ b1 ∈ Finset.range m, ∑ b2 ∈ Finset.range m,
        if tape (aBase + b1) && tape (bBase + b2) then
          signedOne sign * (2 ^ (b1 + b2) : ZMod (2 ^ m))
        else 0 := by
    apply Finset.sum_congr rfl
    intro b1 hb1
    rw [Finset.mem_range] at hb1
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro b2 hb2 hnot
    rw [Finset.mem_range] at hb2 hnot
    have hge : m ≤ b1 + b2 := by omega
    have hpow0 : (2 ^ (b1 + b2) : ZMod (2 ^ m)) = 0 := by
      have hdiv : 2 ^ m ∣ 2 ^ (b1 + b2) := Nat.pow_dvd_pow 2 hge
      have h0 : ((2 ^ (b1 + b2) : ℕ) : ZMod (2 ^ m)) = 0 :=
        (ZMod.natCast_eq_zero_iff (2 ^ (b1 + b2)) (2 ^ m)).2 hdiv
      simp only [Nat.cast_pow, Nat.cast_ofNat] at h0
      exact h0
    simp only [hpow0, mul_zero, ite_self]
  rw [hext]
  unfold readBitsZMod readBitsNat
  push_cast
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b1 _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b2 _
  cases tape (aBase + b1) <;> cases tape (bBase + b2) <;>
    simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      zero_mul, mul_zero, pow_add]

/-! ## Section 4: Matrix-Slot Layout and `matPowIterStep` Tape Simulation -/

/-- Starting tape address of entry `(u, v)` in matrix slot `slot`. -/
@[expose] def matEntryAddr (auxBase N m slot u v : ℕ) : ℕ :=
  auxBase + ((slot * N + u) * N + v) * m

/-- Total bit length of the `(2 * d + 1)` matrix-slot workspace. -/
@[expose] def matWorkspaceSize (d N m : ℕ) : ℕ :=
  (2 * d + 1) * N * N * m

/-- Matrix stored in slot `slot` of the tape workspace. -/
@[expose] def readSlotMat (tape : ℕ → Bool) (auxBase d N m : ℕ) (slot : Fin (2 * d + 1)) :
    Matrix (Fin N) (Fin N) (ZMod (2 ^ m)) :=
  fun u v => readBitsZMod tape (matEntryAddr auxBase N m slot.val u.val v.val) m

/-- Every in-bounds matrix entry window lies inside
`[auxBase, auxBase + matWorkspaceSize d N m)`. -/
theorem matEntryAddr_bounds {auxBase d N m slot u v : ℕ}
    (hslot : slot < 2 * d + 1) (hu : u < N) (hv : v < N) :
    auxBase ≤ matEntryAddr auxBase N m slot u v ∧
      matEntryAddr auxBase N m slot u v + m ≤ auxBase + matWorkspaceSize d N m := by
  unfold matEntryAddr matWorkspaceSize
  constructor
  · omega
  · have h1 : (slot * N + u) * N + v + 1 ≤ (2 * d + 1) * N * N := by
      have hsu : slot * N + u + 1 ≤ (2 * d + 1) * N := by
        calc slot * N + u + 1 ≤ slot * N + N := by omega
          _ = (slot + 1) * N := by ring
          _ ≤ (2 * d + 1) * N := Nat.mul_le_mul_right N (by omega)
      calc (slot * N + u) * N + v + 1 ≤ (slot * N + u) * N + N := by omega
        _ = (slot * N + u + 1) * N := by ring
        _ ≤ (2 * d + 1) * N * N := Nat.mul_le_mul_right N hsu
    have hmul : ((slot * N + u) * N + v + 1) * m ≤ (2 * d + 1) * N * N * m :=
      Nat.mul_le_mul_right m h1
    have hexp : ((slot * N + u) * N + v) * m + m = ((slot * N + u) * N + v + 1) * m := by ring
    omega

/-- Distinct matrix entries `(s1, u1, v1) ≠ (s2, u2, v2)` occupy disjoint `m`-bit windows. -/
theorem matEntryAddr_disjoint {auxBase N m s1 u1 v1 s2 u2 v2 : ℕ}
    (hu1 : u1 < N) (hv1 : v1 < N) (hu2 : u2 < N) (hv2 : v2 < N)
    (hne : s1 ≠ s2 ∨ u1 ≠ u2 ∨ v1 ≠ v2) :
    matEntryAddr auxBase N m s1 u1 v1 + m ≤ matEntryAddr auxBase N m s2 u2 v2 ∨
      matEntryAddr auxBase N m s2 u2 v2 + m ≤ matEntryAddr auxBase N m s1 u1 v1 := by
  unfold matEntryAddr
  have hidx_ne : (s1 * N + u1) * N + v1 ≠ (s2 * N + u2) * N + v2 := by
    intro heq
    have hv : v1 = v2 := by
      have h1 := congrArg (· % N) heq
      rw [mul_comm (s1 * N + u1) N, mul_comm (s2 * N + u2) N,
        Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt hv2] at h1
      exact h1
    have hsu : s1 * N + u1 = s2 * N + u2 := by
      have hN : 0 < N := by omega
      have h1 : (s1 * N + u1) * N = (s2 * N + u2) * N := by omega
      exact Nat.eq_of_mul_eq_mul_right hN h1
    have hu : u1 = u2 := by
      have h1 := congrArg (· % N) hsu
      rw [mul_comm s1 N, mul_comm s2 N,
        Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hu1, Nat.mod_eq_of_lt hu2] at h1
      exact h1
    have hs : s1 = s2 := by
      have hN : 0 < N := by omega
      have h1 : s1 * N = s2 * N := by omega
      exact Nat.eq_of_mul_eq_mul_right hN h1
    rcases hne with h | h | h <;> exact h (by assumption)
  rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
  · left
    have hle : ((s1 * N + u1) * N + v1 + 1) * m ≤ ((s2 * N + u2) * N + v2) * m :=
      Nat.mul_le_mul_right m (by omega)
    have hexp : ((s1 * N + u1) * N + v1) * m + m = ((s1 * N + u1) * N + v1 + 1) * m := by ring
    omega
  · right
    have hle : ((s2 * N + u2) * N + v2 + 1) * m ≤ ((s1 * N + u1) * N + v1) * m :=
      Nat.mul_le_mul_right m (by omega)
    have hexp : ((s2 * N + u2) * N + v2) * m + m = ((s2 * N + u2) * N + v2 + 1) * m := by ring
    omega

/-- Pointwise tape equality from agreement outside workspace + agreement on all matrix slots. -/
theorem tape_eq_of_readSlotMat_eq {t1 t2 : ℕ → Bool} {auxBase d N m : ℕ}
    (hout : ∀ addr, addr < auxBase ∨ auxBase + matWorkspaceSize d N m ≤ addr → t1 addr = t2 addr)
    (hslots : ∀ slot : Fin (2 * d + 1),
      readSlotMat t1 auxBase d N m slot = readSlotMat t2 auxBase d N m slot) :
    t1 = t2 := by
  funext addr
  by_cases hrange : auxBase ≤ addr ∧ addr < auxBase + matWorkspaceSize d N m
  · obtain ⟨hlo, hhi⟩ := hrange
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      simp only [matWorkspaceSize, hm0, mul_zero, add_zero] at hhi
      omega
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      simp only [matWorkspaceSize, hN0, mul_zero, zero_mul, add_zero] at hhi
      omega
    set off := addr - auxBase
    have hoff : off < (2 * d + 1) * N * N * m := by
      unfold matWorkspaceSize at hhi; omega
    set cell := off / m
    set bit := off % m
    have hbit : bit < m := Nat.mod_lt off hm_pos
    have hcell : cell < (2 * d + 1) * N * N := by
      rw [Nat.div_lt_iff_lt_mul hm_pos]
      exact hoff
    set v := cell % N
    set su := cell / N
    have hv : v < N := Nat.mod_lt cell hN_pos
    have hsu : su < (2 * d + 1) * N := by
      rw [Nat.div_lt_iff_lt_mul hN_pos]
      exact hcell
    set u := su % N
    set slot := su / N
    have hu : u < N := Nat.mod_lt su hN_pos
    have hslot : slot < 2 * d + 1 := by
      rw [Nat.div_lt_iff_lt_mul hN_pos]
      exact hsu
    have hdecomp : addr = matEntryAddr auxBase N m slot u v + bit := by
      unfold matEntryAddr
      have h1 : slot * N + u = su := by
        rw [mul_comm]; exact Nat.div_add_mod su N
      have h2 : su * N + v = cell := by
        rw [mul_comm]; exact Nat.div_add_mod cell N
      have h3 : cell * m + bit = off := by
        rw [mul_comm]; exact Nat.div_add_mod off m
      rw [h1, h2, Nat.add_assoc, h3]
      omega
    rw [hdecomp]
    have hmat := congrFun (congrFun (hslots ⟨slot, hslot⟩) ⟨u, hu⟩) ⟨v, hv⟩
    exact tape_eq_of_readBitsZMod_eq hmat hbit
  · apply hout
    omega

/-- Key disjointness of `matPowTarget` from child slots `2 * k' + 1` and `2 * k' + 2`
in `Cslib.Catalytic.matPowIterStep`. -/
theorem matPowTarget_ne_children {d restLen k' : ℕ} (whichTarget : Bool)
    (hk : d - restLen = k' + 1) :
    (matPowTarget d restLen whichTarget).val ≠ 2 * k' + 1 ∧
      (matPowTarget d restLen whichTarget).val ≠ 2 * k' + 2 := by
  unfold matPowTarget
  cases whichTarget <;> split_ifs <;> dsimp only <;> omega

/-! ### 4.1 Leaf Step: `S dst ← S dst + signedOne sign * A` -/

/-- Inner row loop for leaf matrix addition over columns `v ∈ [0, k)`. -/
@[expose]
def leafAddRowTape (A : ℕ → ℕ → ℕ) (tape : ℕ → Bool) (auxBase N m dst u : ℕ) (sign : Bool) :
    ℕ → (ℕ → Bool)
  | 0 => tape
  | v + 1 =>
    let t1 := leafAddRowTape A tape auxBase N m dst u sign v
    addSmallEntryTape t1 (matEntryAddr auxBase N m dst u v) m (A u v) sign

/-- Full leaf matrix addition `slot[dst] += signedOne sign * A` over rows `u ∈ [0, r)`. -/
@[expose]
def leafAddRowsTape (A : ℕ → ℕ → ℕ) (tape : ℕ → Bool) (auxBase N m dst : ℕ) (sign : Bool) :
    ℕ → (ℕ → Bool)
  | 0 => tape
  | u + 1 =>
    let t1 := leafAddRowsTape A tape auxBase N m dst sign u
    leafAddRowTape A t1 auxBase N m dst u sign N

/-- Leaf step adding `signedOne sign * A` into matrix slot `dst`. -/
@[expose] def leafAddMatTape (A : ℕ → ℕ → ℕ) (tape : ℕ → Bool) (auxBase N m dst : ℕ) (sign : Bool) :
    ℕ → Bool :=
  leafAddRowsTape A tape auxBase N m dst sign N

private theorem leafAddRowTape_outside (A : ℕ → ℕ → ℕ) (tape : ℕ → Bool)
    (auxBase d N m dst u : ℕ) (sign : Bool) (k : ℕ)
    (hdst : dst < 2 * d + 1) (hu : u < N) (hk : k ≤ N) {addr : ℕ}
    (h : addr < auxBase ∨ auxBase + matWorkspaceSize d N m ≤ addr) :
    leafAddRowTape A tape auxBase N m dst u sign k addr = tape addr := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [leafAddRowTape]
    have hbounds := matEntryAddr_bounds (auxBase := auxBase) (d := d) (N := N) (m := m)
      hdst hu (by omega : k < N)
    rw [addSmallEntryTape_outside _ _ m (A u k) sign (by omega), ih (by omega)]

/-- `leafAddMatTape` leaves all bits outside the matrix workspace unchanged. -/
theorem leafAddMatTape_outside (A : ℕ → ℕ → ℕ) (tape : ℕ → Bool)
    (auxBase d N m dst : ℕ) (sign : Bool) (hdst : dst < 2 * d + 1) {addr : ℕ}
    (h : addr < auxBase ∨ auxBase + matWorkspaceSize d N m ≤ addr) :
    leafAddMatTape A tape auxBase N m dst sign addr = tape addr := by
  unfold leafAddMatTape
  suffices ∀ r, r ≤ N → leafAddRowsTape A tape auxBase N m dst sign r addr = tape addr from
    this N le_rfl
  intro r hr
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [leafAddRowsTape]
    rw [leafAddRowTape_outside A _ auxBase d N m dst r sign N hdst (by omega) le_rfl h,
      ih (by omega)]

private theorem leafAddRowTape_read (A : ℕ → ℕ → ℕ)
    (tape : ℕ → Bool) (auxBase N m dst u : ℕ) (hA : ∀ u v, u < N → v < N → A u v ≤ 2)
    (sign : Bool) (k : ℕ)
    (hu : u < N) (hk : k ≤ N) {slot u' v' : ℕ} (hu' : u' < N) (hv' : v' < N) :
    readBitsZMod (leafAddRowTape A tape auxBase N m dst u sign k)
        (matEntryAddr auxBase N m slot u' v') m =
      if slot = dst ∧ u' = u ∧ v' < k then
        readBitsZMod tape (matEntryAddr auxBase N m slot u' v') m +
          signedOne sign * (A u' v' : ZMod (2 ^ m))
      else
        readBitsZMod tape (matEntryAddr auxBase N m slot u' v') m := by
  induction k with
  | zero => simp only [leafAddRowTape, Nat.not_lt_zero, and_false, ↓reduceIte]
  | succ k ih =>
    simp only [leafAddRowTape]
    by_cases hmatch : slot = dst ∧ u' = u ∧ v' = k
    · rcases hmatch with ⟨rfl, rfl, rfl⟩
      rw [addSmallEntryTape_spec _ _ m (A u' v') sign (hA u' v' hu' hv')]
      rw [ih (by omega)]
      simp only [lt_self_iff_false, and_false, ↓reduceIte, Nat.lt_succ_self, and_self]
    · have hdisj : matEntryAddr auxBase N m slot u' v' + m ≤ matEntryAddr auxBase N m dst u k ∨
          matEntryAddr auxBase N m dst u k + m ≤ matEntryAddr auxBase N m slot u' v' := by
        apply matEntryAddr_disjoint hu' hv' hu (by omega)
        by_contra hall
        push Not at hall
        exact hmatch hall
      have hcongr :
          readBitsZMod
            (addSmallEntryTape (leafAddRowTape A tape auxBase N m dst u sign k)
              (matEntryAddr auxBase N m dst u k) m (A u k) sign)
            (matEntryAddr auxBase N m slot u' v') m =
          readBitsZMod (leafAddRowTape A tape auxBase N m dst u sign k)
            (matEntryAddr auxBase N m slot u' v') m := by
        apply readBitsZMod_congr
        intro i hi
        exact addSmallEntryTape_outside _ _ m (A u k) sign (by omega)
      rw [hcongr, ih (by omega)]
      have hiff : (slot = dst ∧ u' = u ∧ v' < k) ↔ (slot = dst ∧ u' = u ∧ v' < k + 1) := by
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, h2, ?_⟩
          have hvne : v' ≠ k := fun hv => hmatch ⟨h1, h2, hv⟩
          omega
      simp only [hiff]

/-- `leafAddMatTape` adds `signedOne sign • A` to matrix slot `dst`, preserving other slots. -/
theorem leafAddMatTape_readSlotMat (A : ℕ → ℕ → ℕ) (tape : ℕ → Bool) (auxBase d N m : ℕ)
    (hA : ∀ u v, u < N → v < N → A u v ≤ 2) (dst : Fin (2 * d + 1)) (sign : Bool) :
    readSlotMat (leafAddMatTape A tape auxBase N m dst.val sign) auxBase d N m =
      Function.update (readSlotMat tape auxBase d N m) dst
        (readSlotMat tape auxBase d N m dst +
          (signedOne sign : ZMod (2 ^ m)) •
            Matrix.of (fun (u v : Fin N) => (A u.val v.val : ZMod (2 ^ m)))) := by
  have hrows : ∀ r, r ≤ N → ∀ (slot : Fin (2 * d + 1)) (u v : Fin N),
      readBitsZMod (leafAddRowsTape A tape auxBase N m dst.val sign r)
          (matEntryAddr auxBase N m slot.val u.val v.val) m =
        if slot = dst ∧ u.val < r then
          readBitsZMod tape (matEntryAddr auxBase N m slot.val u.val v.val) m +
            signedOne sign * (A u.val v.val : ZMod (2 ^ m))
        else
          readBitsZMod tape (matEntryAddr auxBase N m slot.val u.val v.val) m := by
    intro r hr
    induction r with
    | zero =>
      intro slot u v
      simp only [leafAddRowsTape, Nat.not_lt_zero, and_false, ↓reduceIte]
    | succ r ih =>
      intro slot u v
      simp only [leafAddRowsTape]
      rw [leafAddRowTape_read A _ auxBase N m dst.val r hA sign N (by omega) le_rfl u.isLt v.isLt]
      rw [ih (by omega) slot u v]
      by_cases hs : slot = dst
      · subst hs
        by_cases hu : u.val = r
        · simp only [hu, lt_self_iff_false, and_false, ↓reduceIte, v.isLt, and_self,
            Nat.lt_succ_self]
        · have hlt_iff : u.val < r ↔ u.val < r + 1 := by omega
          simp only [hu, false_and, and_false, ↓reduceIte, hlt_iff]
      · have hs' : slot.val ≠ dst.val := fun h => hs (Fin.ext h)
        simp only [hs, hs', false_and, ↓reduceIte]
  funext slot
  by_cases hs : slot = dst
  · subst hs
    rw [Function.update_self]
    ext u v
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    unfold leafAddMatTape readSlotMat
    rw [hrows N le_rfl slot u v]
    simp only [u.isLt, and_self, ↓reduceIte]
  · rw [Function.update_of_ne hs]
    ext u v
    unfold leafAddMatTape readSlotMat
    rw [hrows N le_rfl slot u v]
    simp only [hs, false_and, ↓reduceIte]

/-! ### 4.2 Matrix Multiplication Step: `S dst ← S dst + signedOne sign * (S a * S b)` -/

/-- Accumulate `∑_{k < K} a[u, k] * b[k, v]` into `dst[u, v]`. -/
@[expose] def mulAddDotTape (tape : ℕ → Bool) (auxBase N m dst a b u v : ℕ) (sign : Bool) :
    ℕ → (ℕ → Bool)
  | 0 => tape
  | k + 1 =>
    let t1 := mulAddDotTape tape auxBase N m dst a b u v sign k
    mulAddZModTape t1
      (matEntryAddr auxBase N m dst u v)
      (matEntryAddr auxBase N m a u k)
      (matEntryAddr auxBase N m b k v) m sign

/-- Row loop over `v ∈ [0, V)`. -/
@[expose] def mulAddRowTape (tape : ℕ → Bool) (auxBase N m dst a b u : ℕ) (sign : Bool) :
    ℕ → (ℕ → Bool)
  | 0 => tape
  | v + 1 =>
    let t1 := mulAddRowTape tape auxBase N m dst a b u sign v
    mulAddDotTape t1 auxBase N m dst a b u v sign N

/-- Outer row loop over `u ∈ [0, U)`. -/
@[expose] def mulAddRowsTape (tape : ℕ → Bool) (auxBase N m dst a b : ℕ) (sign : Bool) :
    ℕ → (ℕ → Bool)
  | 0 => tape
  | u + 1 =>
    let t1 := mulAddRowsTape tape auxBase N m dst a b sign u
    mulAddRowTape t1 auxBase N m dst a b u sign N

/-- Full matrix multiply-accumulate `slot[dst] += signedOne sign * (slot[a] * slot[b])`. -/
@[expose] def mulAddMatTape (tape : ℕ → Bool) (auxBase N m dst a b : ℕ) (sign : Bool) : ℕ → Bool :=
  mulAddRowsTape tape auxBase N m dst a b sign N

private theorem mulAddDotTape_outside (tape : ℕ → Bool) (auxBase N m dst a b u v : ℕ) (sign : Bool)
    (K : ℕ) {addr : ℕ}
    (h : addr < matEntryAddr auxBase N m dst u v ∨ matEntryAddr auxBase N m dst u v + m ≤ addr) :
    mulAddDotTape tape auxBase N m dst a b u v sign K addr = tape addr := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [mulAddDotTape]
    rw [mulAddZModTape_outside _ _ _ _ m sign h, ih]

private theorem mulAddRowTape_outside (tape : ℕ → Bool) (auxBase d N m dst a b u : ℕ) (sign : Bool)
    (V : ℕ) (hdst : dst < 2 * d + 1) (hu : u < N) (hV : V ≤ N) {addr : ℕ}
    (h : addr < auxBase ∨ auxBase + matWorkspaceSize d N m ≤ addr) :
    mulAddRowTape tape auxBase N m dst a b u sign V addr = tape addr := by
  induction V with
  | zero => rfl
  | succ V ih =>
    simp only [mulAddRowTape]
    have hbounds := matEntryAddr_bounds (auxBase := auxBase) (d := d) (N := N) (m := m)
      hdst hu (by omega : V < N)
    rw [mulAddDotTape_outside _ auxBase N m dst a b u V sign N (by omega), ih (by omega)]

/-- `mulAddMatTape` leaves all bits outside the matrix workspace unchanged. -/
theorem mulAddMatTape_outside (tape : ℕ → Bool) (auxBase d N m dst a b : ℕ) (sign : Bool)
    (hdst : dst < 2 * d + 1) {addr : ℕ}
    (h : addr < auxBase ∨ auxBase + matWorkspaceSize d N m ≤ addr) :
    mulAddMatTape tape auxBase N m dst a b sign addr = tape addr := by
  unfold mulAddMatTape
  suffices ∀ U, U ≤ N → mulAddRowsTape tape auxBase N m dst a b sign U addr = tape addr from
    this N le_rfl
  intro U hU
  induction U with
  | zero => rfl
  | succ U ih =>
    simp only [mulAddRowsTape]
    rw [mulAddRowTape_outside _ auxBase d N m dst a b U sign N hdst (by omega) le_rfl h,
      ih (by omega)]

private theorem mulAddDotTape_read_entry (tape : ℕ → Bool) (auxBase N m dst a b u v : ℕ)
    (sign : Bool) (K : ℕ) (hu : u < N) (hv : v < N) (hK : K ≤ N)
    (hda : dst ≠ a) (hdb : dst ≠ b) :
    readBitsZMod (mulAddDotTape tape auxBase N m dst a b u v sign K)
        (matEntryAddr auxBase N m dst u v) m =
      readBitsZMod tape (matEntryAddr auxBase N m dst u v) m +
        ∑ k ∈ Finset.range K,
          signedOne sign *
            (readBitsZMod tape (matEntryAddr auxBase N m a u k) m *
              readBitsZMod tape (matEntryAddr auxBase N m b k v) m) := by
  induction K with
  | zero => simp only [mulAddDotTape, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ K ih =>
    simp only [mulAddDotTape]
    have hdisjA : matEntryAddr auxBase N m a u K + m ≤ matEntryAddr auxBase N m dst u v ∨
        matEntryAddr auxBase N m dst u v + m ≤ matEntryAddr auxBase N m a u K :=
      matEntryAddr_disjoint hu (by omega) hu hv (Or.inl hda.symm)
    have hdisjB : matEntryAddr auxBase N m b K v + m ≤ matEntryAddr auxBase N m dst u v ∨
        matEntryAddr auxBase N m dst u v + m ≤ matEntryAddr auxBase N m b K v :=
      matEntryAddr_disjoint (by omega) hv hu hv (Or.inl hdb.symm)
    rw [mulAddZModTape_spec _ _ _ _ m sign hdisjA hdisjB]
    have ha : readBitsZMod (mulAddDotTape tape auxBase N m dst a b u v sign K)
        (matEntryAddr auxBase N m a u K) m =
        readBitsZMod tape (matEntryAddr auxBase N m a u K) m := by
      apply readBitsZMod_congr
      intro i hi
      exact mulAddDotTape_outside tape auxBase N m dst a b u v sign K (by omega)
    have hb : readBitsZMod (mulAddDotTape tape auxBase N m dst a b u v sign K)
        (matEntryAddr auxBase N m b K v) m =
        readBitsZMod tape (matEntryAddr auxBase N m b K v) m := by
      apply readBitsZMod_congr
      intro i hi
      exact mulAddDotTape_outside tape auxBase N m dst a b u v sign K (by omega)
    rw [ha, hb, ih (by omega), Finset.sum_range_succ, add_assoc]

private theorem mulAddRowTape_read (tape : ℕ → Bool) (auxBase N m dst a b u : ℕ) (sign : Bool)
    (V : ℕ) (hu : u < N) (hV : V ≤ N) (hda : dst ≠ a) (hdb : dst ≠ b)
    {slot u' v' : ℕ} (hu' : u' < N) (hv' : v' < N) :
    readBitsZMod (mulAddRowTape tape auxBase N m dst a b u sign V)
        (matEntryAddr auxBase N m slot u' v') m =
      if slot = dst ∧ u' = u ∧ v' < V then
        readBitsZMod tape (matEntryAddr auxBase N m slot u' v') m +
          ∑ k ∈ Finset.range N,
            signedOne sign *
              (readBitsZMod tape (matEntryAddr auxBase N m a u' k) m *
                readBitsZMod tape (matEntryAddr auxBase N m b k v') m)
      else
        readBitsZMod tape (matEntryAddr auxBase N m slot u' v') m := by
  induction V generalizing slot u' v' with
  | zero => simp only [mulAddRowTape, Nat.not_lt_zero, and_false, ↓reduceIte]
  | succ V ih =>
    simp only [mulAddRowTape]
    by_cases hmatch : slot = dst ∧ u' = u ∧ v' = V
    · rcases hmatch with ⟨hslot, hu'eq, hv'eq⟩
      subst slot; subst u'; subst v'
      rw [mulAddDotTape_read_entry _ auxBase N m dst a b u V sign N hu hv' le_rfl hda hdb]
      have ha : ∀ k, k < N →
          readBitsZMod (mulAddRowTape tape auxBase N m dst a b u sign V)
            (matEntryAddr auxBase N m a u k) m =
          readBitsZMod tape (matEntryAddr auxBase N m a u k) m := by
        intro k hk
        rw [ih (by omega) (slot := a) (u' := u) (v' := k) hu hk]
        simp only [hda.symm, false_and, ↓reduceIte]
      have hb : ∀ k, k < N →
          readBitsZMod (mulAddRowTape tape auxBase N m dst a b u sign V)
            (matEntryAddr auxBase N m b k V) m =
          readBitsZMod tape (matEntryAddr auxBase N m b k V) m := by
        intro k hk
        rw [ih (by omega) (slot := b) (u' := k) (v' := V) hk hv']
        simp only [hdb.symm, false_and, ↓reduceIte]
      rw [ih (by omega) (slot := dst) (u' := u) (v' := V) hu hv']
      simp only [lt_self_iff_false, and_false, ↓reduceIte, Nat.lt_succ_self, and_self]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [ha k hk, hb k hk]
    · have hdisj : matEntryAddr auxBase N m slot u' v' + m ≤ matEntryAddr auxBase N m dst u V ∨
          matEntryAddr auxBase N m dst u V + m ≤ matEntryAddr auxBase N m slot u' v' := by
        apply matEntryAddr_disjoint hu' hv' hu (by omega)
        by_contra hall
        push Not at hall
        exact hmatch hall
      have hcongr :
          readBitsZMod
            (mulAddDotTape (mulAddRowTape tape auxBase N m dst a b u sign V)
              auxBase N m dst a b u V sign N)
            (matEntryAddr auxBase N m slot u' v') m =
          readBitsZMod (mulAddRowTape tape auxBase N m dst a b u sign V)
            (matEntryAddr auxBase N m slot u' v') m := by
        apply readBitsZMod_congr
        intro i hi
        exact mulAddDotTape_outside _ auxBase N m dst a b u V sign N (by omega)
      rw [hcongr, ih (by omega) hu' hv']
      have hiff : (slot = dst ∧ u' = u ∧ v' < V) ↔ (slot = dst ∧ u' = u ∧ v' < V + 1) := by
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, h2, ?_⟩
          have hvne : v' ≠ V := fun hv => hmatch ⟨h1, h2, hv⟩
          omega
      simp only [hiff]

/-- `mulAddMatTape` adds `signedOne sign • (slot a * slot b)` into disjoint `dst`. -/
theorem mulAddMatTape_readSlotMat (tape : ℕ → Bool) (auxBase d N m : ℕ)
    (dst a b : Fin (2 * d + 1)) (sign : Bool) (hda : dst ≠ a) (hdb : dst ≠ b) :
    readSlotMat (mulAddMatTape tape auxBase N m dst.val a.val b.val sign) auxBase d N m =
      Function.update (readSlotMat tape auxBase d N m) dst
        (readSlotMat tape auxBase d N m dst +
          (signedOne sign : ZMod (2 ^ m)) •
            (readSlotMat tape auxBase d N m a * readSlotMat tape auxBase d N m b)) := by
  have hda' : dst.val ≠ a.val := fun h => hda (Fin.ext h)
  have hdb' : dst.val ≠ b.val := fun h => hdb (Fin.ext h)
  have hrows : ∀ U, U ≤ N → ∀ (slot : Fin (2 * d + 1)) (u v : Fin N),
      readBitsZMod (mulAddRowsTape tape auxBase N m dst.val a.val b.val sign U)
          (matEntryAddr auxBase N m slot.val u.val v.val) m =
        if slot = dst ∧ u.val < U then
          readBitsZMod tape (matEntryAddr auxBase N m slot.val u.val v.val) m +
            ∑ k ∈ Finset.range N,
              signedOne sign *
                (readBitsZMod tape (matEntryAddr auxBase N m a.val u.val k) m *
                  readBitsZMod tape (matEntryAddr auxBase N m b.val k v.val) m)
        else
          readBitsZMod tape (matEntryAddr auxBase N m slot.val u.val v.val) m := by
    intro U hU
    induction U with
    | zero =>
      intro slot u v
      simp only [mulAddRowsTape, Nat.not_lt_zero, and_false, ↓reduceIte]
    | succ U ih =>
      intro slot u v
      simp only [mulAddRowsTape]
      rw [mulAddRowTape_read _ auxBase N m dst.val a.val b.val U sign N (by omega) le_rfl
        hda' hdb' u.isLt v.isLt]
      have ha : ∀ k, k < N →
          readBitsZMod (mulAddRowsTape tape auxBase N m dst.val a.val b.val sign U)
            (matEntryAddr auxBase N m a.val u.val k) m =
          readBitsZMod tape (matEntryAddr auxBase N m a.val u.val k) m := by
        intro k hk
        rw [ih (by omega) a u ⟨k, hk⟩]
        simp only [hda.symm, false_and, ↓reduceIte]
      have hb : ∀ k, k < N →
          readBitsZMod (mulAddRowsTape tape auxBase N m dst.val a.val b.val sign U)
            (matEntryAddr auxBase N m b.val k v.val) m =
          readBitsZMod tape (matEntryAddr auxBase N m b.val k v.val) m := by
        intro k hk
        rw [ih (by omega) b ⟨k, hk⟩ v]
        simp only [hdb.symm, false_and, ↓reduceIte]
      rw [ih (by omega) slot u v]
      by_cases hs : slot = dst
      · subst hs
        by_cases hu : u.val = U
        · simp only [hu, lt_self_iff_false, and_false, ↓reduceIte, v.isLt, and_self,
            Nat.lt_succ_self]
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_range] at hk
          have ha' := ha k hk
          have hb' := hb k hk
          rw [hu] at ha'
          rw [ha', hb']
        · have hlt_iff : u.val < U ↔ u.val < U + 1 := by omega
          simp only [hu, false_and, and_false, ↓reduceIte, hlt_iff]
      · have hs' : slot.val ≠ dst.val := fun h => hs (Fin.ext h)
        simp only [hs, hs', false_and, ↓reduceIte]
  funext slot
  by_cases hs : slot = dst
  · subst hs
    rw [Function.update_self]
    ext u v
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    unfold mulAddMatTape readSlotMat
    rw [hrows N le_rfl slot u v]
    simp only [u.isLt, and_self, ↓reduceIte]
    congr 1
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  · rw [Function.update_of_ne hs]
    ext u v
    unfold mulAddMatTape readSlotMat
    rw [hrows N le_rfl slot u v]
    simp only [hs, false_and, ↓reduceIte]

/-! ### 4.3 Exact Tape-Level `matPowIterStep` Correspondence & Bit-for-Bit Restoration -/

/-- One iterative matrix-powering step operating directly on `(stack, tape)`. -/
@[expose] def matPowTapeStep (A : ℕ → ℕ → ℕ) (auxBase d N m : ℕ) :
    List MatPowFrame × (ℕ → Bool) → List MatPowFrame × (ℕ → Bool)
  | ([], tape) => ([], tape)
  | (f :: rest, tape) =>
    let dst := matPowTarget d rest.length f.whichTarget
    match d - rest.length with
    | 0 => (rest, leafAddMatTape A tape auxBase N m dst.val f.sign)
    | k' + 1 =>
      let a := 2 * k' + 1
      let b := 2 * k' + 2
      match f.phase with
      | ⟨0, _⟩ =>
        ({ whichTarget := f.whichTarget, sign := f.sign, phase := ⟨1, by omega⟩ } :: rest,
          mulAddMatTape tape auxBase N m dst.val a b f.sign)
      | ⟨1, _⟩ =>
        ({ whichTarget := false, sign := true, phase := ⟨0, by omega⟩ } ::
          { whichTarget := f.whichTarget, sign := f.sign, phase := ⟨2, by omega⟩ } :: rest,
          tape)
      | ⟨2, _⟩ =>
        ({ whichTarget := f.whichTarget, sign := f.sign, phase := ⟨3, by omega⟩ } :: rest,
          mulAddMatTape tape auxBase N m dst.val a b (!f.sign))
      | ⟨3, _⟩ =>
        ({ whichTarget := true, sign := true, phase := ⟨0, by omega⟩ } ::
          { whichTarget := f.whichTarget, sign := f.sign, phase := ⟨4, by omega⟩ } :: rest,
          tape)
      | ⟨4, _⟩ =>
        ({ whichTarget := f.whichTarget, sign := f.sign, phase := ⟨5, by omega⟩ } :: rest,
          mulAddMatTape tape auxBase N m dst.val a b f.sign)
      | ⟨5, _⟩ =>
        ({ whichTarget := false, sign := false, phase := ⟨0, by omega⟩ } ::
          { whichTarget := f.whichTarget, sign := f.sign, phase := ⟨6, by omega⟩ } :: rest,
          tape)
      | ⟨6, _⟩ =>
        ({ whichTarget := f.whichTarget, sign := f.sign, phase := ⟨7, by omega⟩ } :: rest,
          mulAddMatTape tape auxBase N m dst.val a b (!f.sign))
      | ⟨7, _⟩ =>
        ({ whichTarget := true, sign := false, phase := ⟨0, by omega⟩ } ::
          { whichTarget := f.whichTarget, sign := f.sign, phase := ⟨8, by omega⟩ } :: rest,
          tape)
      | ⟨8, _⟩ => (rest, tape)

/-- One step of `matPowTapeStep` leaves all bits outside the matrix workspace unchanged. -/
theorem matPowTapeStep_outside (A : ℕ → ℕ → ℕ) (auxBase d N m : ℕ)
    (st : List MatPowFrame) (tape : ℕ → Bool) {addr : ℕ}
    (h : addr < auxBase ∨ auxBase + matWorkspaceSize d N m ≤ addr) :
    (matPowTapeStep A auxBase d N m (st, tape)).2 addr = tape addr := by
  cases st with
  | nil => rfl
  | cons f rest =>
    simp only [matPowTapeStep]
    cases hd : d - rest.length with
    | zero =>
      exact leafAddMatTape_outside A tape auxBase d N m _ f.sign
        (matPowTarget d rest.length f.whichTarget).isLt h
    | succ k' =>
      rcases f with ⟨wt, sg, ⟨ph, hph⟩⟩
      match ph, hph with
      | 0, _ =>
        exact mulAddMatTape_outside tape auxBase d N m _ _ _ sg
          (matPowTarget d rest.length wt).isLt h
      | 1, _ => rfl
      | 2, _ =>
        exact mulAddMatTape_outside tape auxBase d N m _ _ _ (!sg)
          (matPowTarget d rest.length wt).isLt h
      | 3, _ => rfl
      | 4, _ =>
        exact mulAddMatTape_outside tape auxBase d N m _ _ _ sg
          (matPowTarget d rest.length wt).isLt h
      | 5, _ => rfl
      | 6, _ =>
        exact mulAddMatTape_outside tape auxBase d N m _ _ _ (!sg)
          (matPowTarget d rest.length wt).isLt h
      | 7, _ => rfl
      | 8, _ => rfl

/-- Iterating `matPowTapeStep` leaves all bits outside the matrix workspace unchanged. -/
theorem matPowTapeStep_iterate_outside (A : ℕ → ℕ → ℕ) (auxBase d N m t : ℕ)
    (st : List MatPowFrame) (tape : ℕ → Bool) {addr : ℕ}
    (h : addr < auxBase ∨ auxBase + matWorkspaceSize d N m ≤ addr) :
    ((matPowTapeStep A auxBase d N m)^[t] (st, tape)).2 addr = tape addr := by
  induction t generalizing st tape with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have hstep := matPowTapeStep_outside A auxBase d N m st tape h
    rw [ih (matPowTapeStep A auxBase d N m (st, tape)).1
      (matPowTapeStep A auxBase d N m (st, tape)).2, hstep]

/-- `matPowTapeStep` commutes with `readSlotMat` to match `Cslib.Catalytic.matPowIterStep`. -/
theorem matPowTapeStep_commutes (A : ℕ → ℕ → ℕ) (auxBase d N m : ℕ)
    (hA : ∀ u v, u < N → v < N → A u v ≤ 2) (st : List MatPowFrame) (tape : ℕ → Bool) :
    let res := matPowTapeStep A auxBase d N m (st, tape)
    let Az : Matrix (Fin N) (Fin N) (ZMod (2 ^ m)) :=
      Matrix.of (fun u v => (A u.val v.val : ZMod (2 ^ m)))
    (res.1, readSlotMat res.2 auxBase d N m) =
      matPowIterStep Az d (st, readSlotMat tape auxBase d N m) := by
  cases st with
  | nil => rfl
  | cons f rest =>
    dsimp only [matPowTapeStep, matPowIterStep]
    split
    · rename_i hd
      split
      · refine Prod.ext rfl ?_
        dsimp only
        rw [leafAddMatTape_readSlotMat A tape auxBase d N m hA
          (matPowTarget d rest.length f.whichTarget) f.sign]
        congr 1
        cases f.sign <;>
          simp only [signedOne, Bool.false_eq_true, ↓reduceIte, one_smul, one_mul,
            neg_smul, neg_mul]
      · rename_i k' hk
        omega
    · rename_i k' hd
      have hne :=
        matPowTarget_ne_children (d := d) (restLen := rest.length) (k' := k') f.whichTarget hd
      have ha_lt : 2 * k' + 1 < 2 * d + 1 := by omega
      have hb_lt : 2 * k' + 2 < 2 * d + 1 := by omega
      have hda : matPowTarget d rest.length f.whichTarget ≠ ⟨2 * k' + 1, ha_lt⟩ := by
        intro heq; exact hne.1 (congrArg Fin.val heq)
      have hdb : matPowTarget d rest.length f.whichTarget ≠ ⟨2 * k' + 2, hb_lt⟩ := by
        intro heq; exact hne.2 (congrArg Fin.val heq)
      rcases f with ⟨wt, sg, ph⟩
      fin_cases ph
      · dsimp only
        split
        · rename_i hk; omega
        · rename_i k'' hk
          have hk_eq : k'' = k' := by omega
          subst k''
          refine Prod.ext rfl ?_
          dsimp only
          rw [mulAddMatTape_readSlotMat tape auxBase d N m
            (matPowTarget d rest.length wt) ⟨2 * k' + 1, ha_lt⟩ ⟨2 * k' + 2, hb_lt⟩ sg hda hdb]
          congr 1
          cases sg <;>
            simp only [signedOne, Bool.false_eq_true, ↓reduceIte, one_smul, one_mul,
              neg_smul, neg_mul]
      · dsimp only
        split
        · rename_i hk; omega
        · rename_i k'' hk
          have hk_eq : k'' = k' := by omega
          subst k''
          rfl
      · dsimp only
        split
        · rename_i hk; omega
        · rename_i k'' hk
          have hk_eq : k'' = k' := by omega
          subst k''
          refine Prod.ext rfl ?_
          dsimp only
          rw [mulAddMatTape_readSlotMat tape auxBase d N m
            (matPowTarget d rest.length wt) ⟨2 * k' + 1, ha_lt⟩ ⟨2 * k' + 2, hb_lt⟩ (!sg) hda hdb]
          congr 1
          cases sg <;>
            simp only [signedOne, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              one_smul, one_mul, neg_smul, neg_mul]
      · dsimp only
        split
        · rename_i hk; omega
        · rename_i k'' hk
          have hk_eq : k'' = k' := by omega
          subst k''
          rfl
      · dsimp only
        split
        · rename_i hk; omega
        · rename_i k'' hk
          have hk_eq : k'' = k' := by omega
          subst k''
          refine Prod.ext rfl ?_
          dsimp only
          rw [mulAddMatTape_readSlotMat tape auxBase d N m
            (matPowTarget d rest.length wt) ⟨2 * k' + 1, ha_lt⟩ ⟨2 * k' + 2, hb_lt⟩ sg hda hdb]
          congr 1
          cases sg <;>
            simp only [signedOne, Bool.false_eq_true, ↓reduceIte, one_smul, one_mul,
              neg_smul, neg_mul]
      · dsimp only
        split
        · rename_i hk; omega
        · rename_i k'' hk
          have hk_eq : k'' = k' := by omega
          subst k''
          rfl
      · dsimp only
        split
        · rename_i hk; omega
        · rename_i k'' hk
          have hk_eq : k'' = k' := by omega
          subst k''
          refine Prod.ext rfl ?_
          dsimp only
          rw [mulAddMatTape_readSlotMat tape auxBase d N m
            (matPowTarget d rest.length wt) ⟨2 * k' + 1, ha_lt⟩ ⟨2 * k' + 2, hb_lt⟩ (!sg) hda hdb]
          congr 1
          cases sg <;>
            simp only [signedOne, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              one_smul, one_mul, neg_smul, neg_mul]
      · dsimp only
        split
        · rename_i hk; omega
        · rename_i k'' hk
          have hk_eq : k'' = k' := by omega
          subst k''
          rfl
      · dsimp only
        split
        · rename_i hk; omega
        · rename_i k'' hk
          have hk_eq : k'' = k' := by omega
          subst k''
          rfl

/-- Iterated `matPowTapeStep` commutes with `readSlotMat` to match iterated `matPowIterStep`. -/
theorem matPowTapeStep_iterate_commutes (A : ℕ → ℕ → ℕ) (auxBase d N m t : ℕ)
    (hA : ∀ u v, u < N → v < N → A u v ≤ 2) (st : List MatPowFrame) (tape : ℕ → Bool) :
    let res := (matPowTapeStep A auxBase d N m)^[t] (st, tape)
    let Az : Matrix (Fin N) (Fin N) (ZMod (2 ^ m)) :=
      Matrix.of (fun u v => (A u.val v.val : ZMod (2 ^ m)))
    (res.1, readSlotMat res.2 auxBase d N m) =
      (matPowIterStep Az d)^[t] (st, readSlotMat tape auxBase d N m) := by
  induction t generalizing st tape with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply]
    have h1 := matPowTapeStep_commutes A auxBase d N m hA st tape
    set step := matPowTapeStep A auxBase d N m (st, tape)
    have h2 := ih step.1 step.2
    rw [h2, h1]

/-- Main tape-level matrix powering theorem: running `matPowTapeStep` for `matPowIterSteps d`
steps adds `signedOne sign * A^(2^d)` to slot `0`, preserves all other slots, and leaves
all bits outside `[auxBase, auxBase + matWorkspaceSize d N m)` untouched. -/
theorem matPowTapeStep_spec (A : ℕ → ℕ → ℕ) (auxBase d N m : ℕ)
    (hA : ∀ u v, u < N → v < N → A u v ≤ 2) (sign : Bool) (tape : ℕ → Bool) :
    let initFrame : MatPowFrame := { whichTarget := false, sign := sign, phase := ⟨0, by omega⟩ }
    let res := (matPowTapeStep A auxBase d N m)^[matPowIterSteps d] ([initFrame], tape)
    let Az : Matrix (Fin N) (Fin N) (ZMod (2 ^ m)) :=
      Matrix.of (fun u v => (A u.val v.val : ZMod (2 ^ m)))
    res.1 = [] ∧
      readSlotMat res.2 auxBase d N m =
        Function.update (readSlotMat tape auxBase d N m) 0
          (readSlotMat tape auxBase d N m 0 + signedOne sign * Az ^ (2 ^ d)) ∧
      (∀ addr,
        addr < auxBase ∨ auxBase + matWorkspaceSize d N m ≤ addr → res.2 addr = tape addr) := by
  intro initFrame res Az
  have hcomm :=
    matPowTapeStep_iterate_commutes A auxBase d N m (matPowIterSteps d) hA [initFrame] tape
  have hspec := matPowIterStep_spec Az d sign (readSlotMat tape auxBase d N m)
  have hcomb : (res.1, readSlotMat res.2 auxBase d N m) =
      ([], Function.update (readSlotMat tape auxBase d N m) 0
        (readSlotMat tape auxBase d N m 0 + signedOne sign * Az ^ (2 ^ d))) := by
    rw [hcomm, hspec]
  exact ⟨congrArg Prod.fst hcomb, congrArg Prod.snd hcomb, fun addr h =>
    matPowTapeStep_iterate_outside A auxBase d N m (matPowIterSteps d) [initFrame] tape h⟩

/-- Running `matPowTapeStep` with `sign = true` followed by `sign = false` restores the
entire Boolean tape **bit-for-bit** on all of `ℕ`. -/
theorem matPowTapeStep_restore (A : ℕ → ℕ → ℕ) (auxBase d N m : ℕ)
    (hA : ∀ u v, u < N → v < N → A u v ≤ 2) (tape : ℕ → Bool) :
    let fPos : MatPowFrame := { whichTarget := false, sign := true, phase := ⟨0, by omega⟩ }
    let fNeg : MatPowFrame := { whichTarget := false, sign := false, phase := ⟨0, by omega⟩ }
    let tape1 := ((matPowTapeStep A auxBase d N m)^[matPowIterSteps d] ([fPos], tape)).2
    let tape2 := ((matPowTapeStep A auxBase d N m)^[matPowIterSteps d] ([fNeg], tape1)).2
    tape2 = tape := by
  intro fPos fNeg tape1 tape2
  obtain ⟨_, hmat1, hout1⟩ := matPowTapeStep_spec A auxBase d N m hA true tape
  obtain ⟨_, hmat2, hout2⟩ := matPowTapeStep_spec A auxBase d N m hA false tape1
  apply tape_eq_of_readSlotMat_eq (auxBase := auxBase) (d := d) (N := N) (m := m)
  · intro addr h
    change ((matPowTapeStep A auxBase d N m)^[matPowIterSteps d] ([fNeg], tape1)).2 addr = tape addr
    rw [hout2 addr h]
    exact hout1 addr h
  · intro slot
    change readSlotMat ((matPowTapeStep A auxBase d N m)^[matPowIterSteps d] ([fNeg], tape1)).2
      auxBase d N m slot = readSlotMat tape auxBase d N m slot
    rw [hmat2, hmat1]
    by_cases hs : slot = 0
    · subst hs
      simp only [Function.update_self, signedOne, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
      abel
    · simp only [Function.update_of_ne hs]

/-! ## Section 5: Base-37 Natural-Number Stack Encoding for `List MatPowFrame` -/

/-- Encode a single `MatPowFrame` as a natural number in `[0, 35]`. -/
@[expose] def encodeFrame (f : MatPowFrame) : ℕ :=
  (if f.whichTarget then 18 else 0) + (if f.sign then 9 else 0) + f.phase.val

/-- Decode a natural number `< 36` back into a `MatPowFrame`. -/
@[expose] def decodeFrame (c : ℕ) : MatPowFrame :=
  { whichTarget := decide (18 ≤ c)
    sign := decide (9 ≤ c % 18)
    phase := ⟨c % 9, Nat.mod_lt c (by omega)⟩ }

/-- Every encoded `MatPowFrame` lies strictly below `36`. -/
theorem encodeFrame_lt (f : MatPowFrame) : encodeFrame f < 36 := by
  rcases f with ⟨wt, sg, ⟨ph, hph⟩⟩
  cases wt <;> cases sg <;>
    simp only [encodeFrame, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- `decodeFrame` is a left inverse to `encodeFrame`. -/
theorem decodeFrame_encodeFrame (f : MatPowFrame) : decodeFrame (encodeFrame f) = f := by
  rcases f with ⟨wt, sg, ⟨ph, hph⟩⟩
  cases wt <;> cases sg <;>
    simp only [encodeFrame, decodeFrame, Bool.false_eq_true, ↓reduceIte,
      MatPowFrame.mk.injEq, Fin.mk.injEq, decide_eq_false_iff_not, decide_eq_true_eq] <;>
    omega

/-- Bijective base-37 encoding of `List MatPowFrame` (using nonzero digits
`1 + encodeFrame f ∈ [1, 36]`), delegating to `Cslib.Catalytic.encodeStackBase`. -/
@[expose] def encodeStack (st : List MatPowFrame) : ℕ :=
  encodeStackBase 37 encodeFrame st

/-- `encodeStack` of the empty stack is `0`. -/
theorem encodeStack_nil : encodeStack [] = 0 :=
  encodeStackBase_nil 37 encodeFrame

/-- Unfolding `encodeStack` on a nonempty stack `f :: rest`. -/
theorem encodeStack_cons (f : MatPowFrame) (rest : List MatPowFrame) :
    encodeStack (f :: rest) = (encodeFrame f + 1) + 37 * encodeStack rest := by
  unfold encodeStack
  rw [encodeStackBase_cons]
  ring

/-- `encodeStack st` is `0` if and only if the stack `st` is empty. -/
theorem encodeStack_eq_zero_iff (st : List MatPowFrame) :
    encodeStack st = 0 ↔ st = [] := by
  cases st with
  | nil => simp only [encodeStack_nil]
  | cons f rest =>
    have hpos : 0 < encodeStack (f :: rest) := encodeStackBase_cons_pos 37 encodeFrame f rest
    simp only [List.cons_ne_nil, iff_false]
    omega

/-- The least-significant base-37 digit of `encodeStack (f :: rest)` is `encodeFrame f + 1`. -/
theorem encodeStack_head_mod (f : MatPowFrame) (rest : List MatPowFrame) :
    encodeStack (f :: rest) % 37 = encodeFrame f + 1 := by
  have hlt : encodeFrame f + 1 < 37 := by have := encodeFrame_lt f; omega
  have hmod := encodeStackBase_cons_mod (B := 37) (enc := encodeFrame) (f := f) hlt rest
  have hne : encodeStack (f :: rest) % 37 ≠ 0 := by
    rw [encodeStack_cons, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    omega
  change encodeStackBase 37 encodeFrame (f :: rest) % 37 = encodeFrame f + 1
  change encodeStackBase 37 encodeFrame (f :: rest) % 37 ≠ 0 at hne
  omega

/-- Dividing `encodeStack (f :: rest)` by `37` recovers `encodeStack rest`. -/
theorem encodeStack_tail_div (f : MatPowFrame) (rest : List MatPowFrame) :
    encodeStack (f :: rest) / 37 = encodeStack rest :=
  encodeStackBase_cons_div (B := 37) (enc := encodeFrame) (f := f)
    (by have := encodeFrame_lt f; omega) rest

/-- `encodeStack st` is strictly less than `37 ^ st.length`. -/
theorem encodeStack_lt (st : List MatPowFrame) :
    encodeStack st < 37 ^ st.length :=
  encodeStackBase_lt_pow (B := 37) (enc := encodeFrame)
    (fun f => by have := encodeFrame_lt f; omega) st

/-- If `st.length ≤ L`, then `encodeStack st < 37 ^ L`. -/
theorem encodeStack_lt_of_length_le {st : List MatPowFrame} {L : ℕ} (hlen : st.length ≤ L) :
    encodeStack st < 37 ^ L :=
  lt_of_lt_of_le (encodeStack_lt st) (Nat.pow_le_pow_right (by omega) hlen)

end Cslib.Complexity.Case1BitOps
