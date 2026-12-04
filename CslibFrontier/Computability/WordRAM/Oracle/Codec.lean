/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Defs

/-!
# Memory slice and word-array codecs for oracle Word-RAM

Provides contiguous RAM slice reads/writes (`readSlice`, `writeSlice`) preserving word bounds
(`Data.Bounded`), together with pure word-slice ↔ bitstring codecs (`wordToBits`, `bitsToWord`,
`packBits`, `WordOracleCodec.packed`, `WordOracleCodec.wordBits`) used by `WordRAM.Oracle` to
mediate between RAM word slices and `List Bool`-valued oracle channels (`WordOracleComp`).

## Main definitions

* `Cslib.WordRAM.readSlice`, `Cslib.WordRAM.writeSlice`: contiguous memory slice access in `Data r`.
* `Cslib.WordRAM.wordToBits`, `Cslib.WordRAM.bitsToWord`: LSB-first `w`-bit word ↔ bitlist codecs.
* `Cslib.WordRAM.packBits`, `Cslib.WordRAM.unpackBitsRaw`: packing bitstrings into `w`-bit words.
* `Cslib.WordRAM.WordOracleCodec`: configurable codec translating RAM word slices to/from
  bitstring oracle payloads, with canonical `WordOracleCodec.packed` and `WordOracleCodec.wordBits`.
-/

@[expose] public section

namespace Cslib.WordRAM

/-! ## Memory slices -/

/-- Read `len` contiguous memory words starting at `base`. -/
def readSlice {r : ℕ} (data : Data r) (base len : ℕ) : List ℕ :=
  (List.range len).map fun i => data.mem (base + i)

@[simp]
theorem length_readSlice {r : ℕ} (data : Data r) (base len : ℕ) :
    (readSlice data base len).length = len := by
  simp [readSlice]

theorem mem_readSlice_fits {w r : ℕ} {data : Data r} (h : data.Bounded w) (base len : ℕ) :
    ∀ v ∈ readSlice data base len, Fits w v := by
  intro v hv
  simp only [readSlice, List.mem_map, List.mem_range] at hv
  obtain ⟨_, _, rfl⟩ := hv
  exact h.2 _

/-- Write a list of words sequentially starting at address `base`. -/
def writeSlice {r : ℕ} (data : Data r) (base : ℕ) : List ℕ → Data r
  | [] => data
  | v :: vs => writeSlice (data.write base v) (base + 1) vs

@[simp]
theorem writeSlice_nil {r : ℕ} (data : Data r) (base : ℕ) :
    writeSlice data base [] = data := rfl

@[simp]
theorem writeSlice_cons {r : ℕ} (data : Data r) (base v : ℕ) (vs : List ℕ) :
    writeSlice data base (v :: vs) = writeSlice (data.write base v) (base + 1) vs := rfl

@[simp]
theorem writeSlice_regs {r : ℕ} (data : Data r) (base : ℕ) (vals : List ℕ) :
    (writeSlice data base vals).regs = data.regs := by
  induction vals generalizing data base with
  | nil => rfl
  | cons v vs ih => simp [writeSlice_cons, ih]

theorem writeSlice_mem_of_lt {r : ℕ} {data : Data r} {base a : ℕ} (vals : List ℕ) (ha : a < base) :
    (writeSlice data base vals).mem a = data.mem a := by
  induction vals generalizing data base with
  | nil => rfl
  | cons v vs ih =>
    rw [writeSlice_cons, ih (by omega), Data.write_mem, Function.update_of_ne (by omega)]

theorem writeSlice_mem_of_ge {r : ℕ} {data : Data r} {base a : ℕ} (vals : List ℕ)
    (ha : base + vals.length ≤ a) : (writeSlice data base vals).mem a = data.mem a := by
  induction vals generalizing data base with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.length_cons] at ha
    rw [writeSlice_cons, ih (by omega), Data.write_mem, Function.update_of_ne (by omega)]

theorem writeSlice_mem_add {r : ℕ} (data : Data r) (base : ℕ) (vals : List ℕ) {i : ℕ}
    (hi : i < vals.length) : (writeSlice data base vals).mem (base + i) = vals[i] := by
  induction vals generalizing data base i with
  | nil => simp at hi
  | cons v vs ih =>
    cases i with
    | zero =>
      rw [Nat.add_zero, writeSlice_cons, writeSlice_mem_of_lt vs (by omega), Data.write_mem]
      simp
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      rw [writeSlice_cons, show base + (i + 1) = (base + 1) + i by omega, ih _ _ hi]
      rfl

theorem readSlice_writeSlice {r : ℕ} (data : Data r) (base : ℕ) (vals : List ℕ) :
    readSlice (writeSlice data base vals) base vals.length = vals := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [readSlice, List.getElem_map, List.getElem_range]
  exact writeSlice_mem_add data base vals (by simpa using hi)

theorem Data.Bounded.writeSlice {w r : ℕ} {data : Data r} (h : data.Bounded w) (base : ℕ)
    {vals : List ℕ} (hv : ∀ v ∈ vals, Fits w v) :
    (WordRAM.writeSlice data base vals).Bounded w := by
  induction vals generalizing data base with
  | nil => exact h
  | cons v vs ih =>
    exact ih (h.write (hv v (List.mem_cons_self ..))) (base + 1)
      fun u hu => hv u (List.mem_cons_of_mem v hu)

/-! ## Word-to-bits and bit-packing codecs -/

/-- Least-significant-first `w`-bit expansion of a natural number. -/
def wordToBits (w v : ℕ) : List Bool :=
  List.ofFn fun i : Fin w => v.testBit i.val

@[simp]
theorem length_wordToBits (w v : ℕ) : (wordToBits w v).length = w := by
  simp [wordToBits]

/-- Decode a least-significant-first bitstring into a natural number. -/
def bitsToWord (bs : List Bool) : ℕ :=
  bs.foldr (fun b acc => 2 * acc + b.toNat) 0

@[simp]
theorem bitsToWord_nil : bitsToWord [] = 0 := rfl

@[simp]
theorem bitsToWord_cons (b : Bool) (bs : List Bool) :
    bitsToWord (b :: bs) = 2 * bitsToWord bs + b.toNat := rfl

theorem bitsToWord_lt (bs : List Bool) : bitsToWord bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [bitsToWord_cons, List.length_cons, pow_succ']
    omega

theorem bitsToWord_fits (bs : List Bool) : Fits bs.length (bitsToWord bs) :=
  bitsToWord_lt bs

theorem testBit_bitsToWord (bs : List Bool) (i : ℕ) :
    (bitsToWord bs).testBit i = if h : i < bs.length then bs[i] else false := by
  induction bs generalizing i with
  | nil => simp
  | cons b bs ih =>
    cases i with
    | zero => cases b <;> simp [Nat.testBit_zero]
    | succ i =>
      rw [bitsToWord_cons, Nat.add_comm, Nat.mul_comm]
      have hsucc : (b.toNat + bitsToWord bs * 2).testBit (i + 1) = (bitsToWord bs).testBit i := by
        cases b
        · simp [Nat.testBit_succ]
        · simp [Nat.testBit_succ, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
      rw [hsucc, ih i]
      simp

theorem wordToBits_bitsToWord (bs : List Bool) : wordToBits bs.length (bitsToWord bs) = bs := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [wordToBits, testBit_bitsToWord]

theorem bitsToWord_wordToBits_of_lt {w v : ℕ} (hv : v < 2 ^ w) :
    bitsToWord (wordToBits w v) = v := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_bitsToWord]
  simp only [length_wordToBits]
  split_ifs with hi
  · simp [wordToBits]
  · exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_lt hi)))).symm

theorem take_wordToBits_bitsToWord {w : ℕ} (bs : List Bool) (hle : bs.length ≤ w) :
    (wordToBits w (bitsToWord bs)).take bs.length = bs := by
  refine List.ext_getElem (by simp [hle]) fun i hi _ => ?_
  have hi' : i < bs.length := by simpa [hle] using hi
  simp [wordToBits, testBit_bitsToWord, hi']

/-- Auxiliary fuel-bounded packer splitting a bitstring into `w`-bit words. -/
def packBitsAux : ℕ → ℕ → List Bool → List ℕ
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | fuel + 1, w, bs => bitsToWord (bs.take w) :: packBitsAux fuel w (bs.drop w)

/-- Pack a bitstring into a list of `w`-bit words (returning `[]` when `w = 0`). -/
def packBits (w : ℕ) (bs : List Bool) : List ℕ :=
  if w = 0 then [] else packBitsAux bs.length w bs

/-- Unpack a list of `w`-bit words by concatenating their `w`-bit expansions. -/
def unpackBitsRaw (w : ℕ) (ws : List ℕ) : List Bool :=
  ws.flatMap (wordToBits w)

private theorem packBitsAux_fits {fuel w : ℕ} {bs : List Bool} :
    ∀ v ∈ packBitsAux fuel w bs, Fits w v := by
  induction fuel generalizing bs with
  | zero => simp [packBitsAux]
  | succ fuel ih =>
    cases bs with
    | nil => simp [packBitsAux]
    | cons b bs =>
      intro v hv
      simp only [packBitsAux, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact (bitsToWord_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by simp))
      · exact ih v hv

theorem packBits_fits (w : ℕ) (bs : List Bool) : ∀ v ∈ packBits w bs, Fits w v := by
  intro v hv
  unfold packBits at hv
  split_ifs at hv with hw
  · cases hv
  · exact packBitsAux_fits v hv

private theorem length_packBitsAux_le {fuel w : ℕ} (hw : 0 < w) {bs : List Bool} :
    (packBitsAux fuel w bs).length ≤ bs.length := by
  induction fuel generalizing bs with
  | zero => simp [packBitsAux]
  | succ fuel ih =>
    cases bs with
    | nil => simp [packBitsAux]
    | cons b bs =>
      simp only [packBitsAux, List.length_cons]
      have hdrop : (List.drop w (b :: bs)).length ≤ bs.length := by simp; omega
      exact Nat.succ_le_succ ((ih (bs := List.drop w (b :: bs))).trans hdrop)

theorem length_packBits_le (w : ℕ) (bs : List Bool) : (packBits w bs).length ≤ bs.length := by
  unfold packBits
  split_ifs with hw
  · simp
  · exact length_packBitsAux_le (Nat.pos_of_ne_zero hw)

private theorem packBitsAux_eq_nil_iff {fuel w : ℕ} {bs : List Bool}
    (hfuel : bs.length ≤ fuel) : packBitsAux fuel w bs = [] ↔ bs = [] := by
  cases fuel with
  | zero => cases h : bs <;> simp_all [packBitsAux]
  | succ fuel =>
    cases bs with
    | nil => simp [packBitsAux]
    | cons b bs => simp [packBitsAux]

private theorem unpackBitsRaw_packBitsAux {fuel w : ℕ} (hw : 0 < w) {bs : List Bool}
    (hfuel : bs.length ≤ fuel) :
    (unpackBitsRaw w (packBitsAux fuel w bs)).take bs.length = bs := by
  induction fuel generalizing bs with
  | zero =>
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hfuel)
    subst hnil; rfl
  | succ fuel ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have hdrop : ((b :: bs).drop w).length ≤ fuel := by simp at hfuel ⊢; omega
      have hih := ih hdrop
      change (wordToBits w (bitsToWord ((b :: bs).take w)) ++
        unpackBitsRaw w (packBitsAux fuel w ((b :: bs).drop w))).take (b :: bs).length = b :: bs
      by_cases hxw : (b :: bs).length ≤ w
      · have hnil : (b :: bs).drop w = [] := List.drop_eq_nil_of_le hxw
        have hpack : packBitsAux fuel w ((b :: bs).drop w) = [] :=
          (packBitsAux_eq_nil_iff hdrop).mpr hnil
        rw [hpack, unpackBitsRaw, List.flatMap_nil, List.append_nil, List.take_of_length_le hxw]
        exact take_wordToBits_bitsToWord (b :: bs) hxw
      · have hwle : w ≤ (b :: bs).length := by omega
        have hhead : wordToBits w (bitsToWord ((b :: bs).take w)) = (b :: bs).take w := by
          have htake := take_wordToBits_bitsToWord ((b :: bs).take w) (List.length_take_le _ _)
          rwa [List.length_take_of_le hwle, List.take_of_length_le (by simp)] at htake
        rw [hhead, List.take_append, List.take_of_length_le (by simp),
          List.length_take_of_le hwle,
          show (b :: bs).length - w = ((b :: bs).drop w).length by simp,
          hih, List.take_append_drop]

theorem unpackBitsRaw_packBits {w : ℕ} (hw : 0 < w) (bs : List Bool) :
    (unpackBitsRaw w (packBits w bs)).take bs.length = bs := by
  simp only [packBits, hw.ne', ↓reduceIte]
  exact unpackBitsRaw_packBitsAux hw le_rfl

/-- Translation codec between Word-RAM word slices and bitstring oracle channels. -/
structure WordOracleCodec where
  /-- Encode a RAM request slice of `w`-bit words into a bitstring query payload. -/
  encodeReq : List ℕ → List Bool
  /-- Decode an external bitstring reply into a RAM reply slice (`none` if malformed). -/
  decodeRep : List Bool → Option (List ℕ)

namespace WordOracleCodec

/-- Length-prefixed packed `w`-bit word codec: stores `[bs.length] ++ packBits w bs`, using
`1 + ⌈L / w⌉` words for an `L`-bit payload when `w > 0`. -/
def packed (w : ℕ) : WordOracleCodec where
  encodeReq
    | [] => []
    | bitLen :: words => (unpackBitsRaw w words).take bitLen
  decodeRep bs := if w = 0 then none else some (bs.length :: packBits w bs)

theorem packed_decodeRep_eq {w : ℕ} (hw : 0 < w) (bs : List Bool) :
    (packed w).decodeRep bs = some (bs.length :: packBits w bs) := by
  simp [packed, hw.ne']

theorem packed_roundTrip {w : ℕ} (hw : 0 < w) (bs : List Bool) :
    (packed w).encodeReq (bs.length :: packBits w bs) = bs :=
  unpackBitsRaw_packBits hw bs

theorem packed_fits {w : ℕ} {bs : List Bool} (hbs : Fits w bs.length) :
    ∀ v ∈ bs.length :: packBits w bs, Fits w v := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact hbs
  · exact packBits_fits w bs v hv

/-- Bit-per-word codec encoding `List Bool` as `0`/`1` words (`1` word per bit). -/
def wordBits : WordOracleCodec where
  encodeReq ws := ws.map (· != 0)
  decodeRep bs := some (bs.map Bool.toNat)

@[simp]
theorem wordBits_roundTrip (bs : List Bool) :
    wordBits.encodeReq (bs.map Bool.toNat) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simpa [wordBits] using ih

theorem wordBits_fits {w : ℕ} (hw : 0 < w) (bs : List Bool) :
    ∀ v ∈ bs.map Bool.toNat, Fits w v := by
  intro v hv
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
  have hb : b.toNat < 2 := by cases b <;> decide
  exact lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw)

end WordOracleCodec

end Cslib.WordRAM
