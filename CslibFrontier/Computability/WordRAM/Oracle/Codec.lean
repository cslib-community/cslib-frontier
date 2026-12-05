/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Defs
public import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# Memory slice and word-array codecs for oracle Word-RAM

Provides contiguous RAM slice reads/writes (`readSlice`, `writeSlice`) and address-space guards
(`SliceInBounds`) preserving word bounds (`Data.Bounded`), together with bitstring codecs built on
`Cslib.BitString.lowBits` and `Cslib.BitString.lsbValue` (`packBits`, `unpackBitsRaw`,
`PackedRepFits`, `WordOracleCodec.packed`, `WordOracleCodec.wordBits`) used by `WordRAM.Oracle`
to mediate between RAM word slices and `List Bool`-valued oracle channels (`WordOracleComp`).

## Request and reply boundary conventions

* `WordOracleCodec.packed w` encodes/decodes bitstrings as `[bitLen] ++ packBits w bs` (`0 < w`).
* Request decoding (`encodeReq`) is total and truncating on malformed or short headers: an empty
  word slice `[]` yields `[]`, and `bitLen :: words` returns `(unpackBitsRaw w words).take bitLen`
  (length `min bitLen (w * words.length)`). For example, at `w = 2`, request `[3, 1]` yields
  `2` bits `[true, false]` and `[1]` yields `[]`. Excess trailing bits/words are ignored.
* A `bs`-bit reply fits `WordOracleCodec.packed w` iff `PackedRepFits w bs.length`, i.e., `0 < w`,
  the length header fits (`Fits w bs.length`), and the encoded slice `[bs.length] ++ packBits w bs`
  has word length fitting `w` (`Fits w (1 + (bs.length + w - 1) / w)`). Thus `w = 2` admits a
  `3`-bit reply (`1 + 2 = 3 < 4`), while `w = 1` admits only the empty `0`-bit reply.

## Main definitions

* `Cslib.WordRAM.readSlice`, `Cslib.WordRAM.writeSlice`, `Cslib.WordRAM.SliceInBounds`:
  contiguous memory slice access in `Data r` and `w`-bit address-space bounds.
* `Cslib.WordRAM.packBits`, `Cslib.WordRAM.unpackBitsRaw`, `Cslib.WordRAM.PackedRepFits`: packing
  bitstrings into `w`-bit words and exact encoded reply bounds.
* `Cslib.WordRAM.WordOracleCodec`: configurable codec translating RAM word slices to/from
  bitstring oracle payloads, with canonical `WordOracleCodec.packed` and `WordOracleCodec.wordBits`.

## Main results

* `Cslib.WordRAM.sliceInBounds_fits_add`: every cell in an in-bounds slice fits width `w`.
* `Cslib.WordRAM.length_packBits`, `Cslib.WordRAM.packBits_fits`,
  `Cslib.WordRAM.unpackBitsRaw_packBits`: exact length, `w`-bit fit, and round-trip unpacking.
* `Cslib.WordRAM.WordOracleCodec.packed_fits_iff`: characterization of replies accepted under
  `WordOracleCodec.packed`.
-/

public section

namespace Cslib.WordRAM

/-! ## Memory slices -/

/-- Read `len` contiguous memory words starting at `base`. -/
@[expose] def readSlice {r : ℕ} (data : Data r) (base len : ℕ) : List ℕ :=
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
@[expose] def writeSlice {r : ℕ} (data : Data r) (base : ℕ) : List ℕ → Data r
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

/-- A contiguous slice `[base, base + len)` fits inside the `w`-bit address space
`{0, ..., 2 ^ w - 1}`. This excludes extended or wrap-around addresses such as base `3`, length
`2` (touching address `4`) at width `2`. -/
@[expose] def SliceInBounds (w base len : ℕ) : Prop :=
  base + len ≤ 2 ^ w

instance (w base len : ℕ) : Decidable (SliceInBounds w base len) :=
  inferInstanceAs (Decidable (base + len ≤ 2 ^ w))

/-- Every address accessed inside an in-bounds slice fits in a `w`-bit word. -/
theorem sliceInBounds_fits_add {w base len i : ℕ} (h : SliceInBounds w base len)
    (hi : i < len) : Fits w (base + i) := by
  dsimp [SliceInBounds] at h
  unfold Fits
  omega

/-- An empty slice at a fitting base address is always in bounds. -/
theorem sliceInBounds_zero {w base : ℕ} (hb : Fits w base) : SliceInBounds w base 0 :=
  Nat.le_of_lt hb

/-! ## Word-to-bits and bit-packing codecs -/

private theorem take_lowBits_lsbValue {w : ℕ} (bs : List Bool) (hle : bs.length ≤ w) :
    (BitString.lowBits w (BitString.lsbValue bs)).take bs.length = bs := by
  refine List.ext_getElem (by simp [BitString.length_lowBits, hle]) fun i hi _ => ?_
  have hi' : i < bs.length := by simpa [BitString.length_lowBits, hle] using hi
  simp [BitString.lowBits, BitString.testBit_lsbValue, hi']

private def packBitsAux : ℕ → ℕ → List Bool → List ℕ
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | fuel + 1, w, bs => BitString.lsbValue (bs.take w) :: packBitsAux fuel w (bs.drop w)

/-- Pack a bitstring into a list of `w`-bit words (returning `[]` when `w = 0`). -/
def packBits (w : ℕ) (bs : List Bool) : List ℕ :=
  if w = 0 then [] else packBitsAux bs.length w bs

/-- Unpack a list of `w`-bit words by concatenating their `w`-bit `BitString.lowBits`
expansions. -/
@[expose] def unpackBitsRaw (w : ℕ) (ws : List ℕ) : List Bool :=
  ws.flatMap (BitString.lowBits w)

@[simp]
theorem unpackBitsRaw_nil (w : ℕ) : unpackBitsRaw w [] = [] := rfl

@[simp]
theorem packBits_zero (bs : List Bool) : packBits 0 bs = [] := by
  simp [packBits]

@[simp]
theorem packBits_nil (w : ℕ) : packBits w [] = [] := by
  unfold packBits
  split_ifs with hw
  · rfl
  · rfl

@[simp]
theorem packBits_singleton {w : ℕ} (hw : 0 < w) (b : Bool) :
    packBits w [b] = [b.toNat] := by
  simp only [packBits, hw.ne', ↓reduceIte, List.length_singleton, packBitsAux,
    List.take_cons hw, List.take_nil, BitString.lsbValue_singleton]

theorem packBits_three_two : packBits 2 [true, false, true] = [1, 1] := by
  simp [packBits, packBitsAux, BitString.lsbValue]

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
      · exact (BitString.lsbValue_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by simp))
      · exact ih v hv

/-- Every word emitted by `packBits w bs` fits in `w` bits. -/
theorem packBits_fits (w : ℕ) (bs : List Bool) : ∀ v ∈ packBits w bs, Fits w v := by
  intro v hv
  unfold packBits at hv
  split_ifs at hv with hw
  · cases hv
  · exact packBitsAux_fits v hv

private theorem length_packBitsAux {fuel w : ℕ} (hw : 0 < w) {bs : List Bool}
    (hfuel : bs.length ≤ fuel) :
    (packBitsAux fuel w bs).length = (bs.length + w - 1) / w := by
  induction fuel generalizing bs with
  | zero =>
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hfuel)
    subst hnil
    simp [packBitsAux, Nat.div_eq_of_lt (by omega : w - 1 < w)]
  | succ fuel ih =>
    cases bs with
    | nil => simp [packBitsAux, Nat.div_eq_of_lt (by omega : w - 1 < w)]
    | cons b bs =>
      have hdrop : ((b :: bs).drop w).length ≤ fuel := by simp at hfuel ⊢; omega
      change (BitString.lsbValue ((b :: bs).take w) ::
        packBitsAux fuel w ((b :: bs).drop w)).length = ((b :: bs).length + w - 1) / w
      rw [List.length_cons, ih hdrop, List.length_drop, List.length_cons]
      by_cases hlen : bs.length + 1 ≤ w
      · have hz : bs.length + 1 - w = 0 := Nat.sub_eq_zero_of_le hlen
        rw [hz, Nat.zero_add, Nat.div_eq_of_lt (by omega : w - 1 < w)]
        symm
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      · have hgt : w ≤ bs.length := by omega
        have hsub : bs.length + 1 - w + w - 1 = bs.length := by omega
        rw [hsub]
        have hnum : bs.length + 1 + w - 1 = bs.length + w := by omega
        rw [hnum, Nat.add_div_right _ hw]

/-- Exact packed word count `⌈bs.length / w⌉` when `0 < w`. -/
theorem length_packBits {w : ℕ} (hw : 0 < w) (bs : List Bool) :
    (packBits w bs).length = (bs.length + w - 1) / w := by
  simp only [packBits, hw.ne', ↓reduceIte]
  exact length_packBitsAux hw le_rfl

/-- Packed word count never exceeds the bit length. -/
theorem length_packBits_le (w : ℕ) (bs : List Bool) : (packBits w bs).length ≤ bs.length := by
  by_cases hw : w = 0
  · subst hw; simp
  · cases bs with
    | nil => simp
    | cons b bs =>
      rw [length_packBits (Nat.pos_of_ne_zero hw), List.length_cons]
      have hpos := Nat.pos_of_ne_zero hw
      have hmul : bs.length ≤ w * bs.length := Nat.le_mul_of_pos_left bs.length hpos
      have hsucc : w * (bs.length + 1) = w * bs.length + w := Nat.mul_succ w bs.length
      exact Nat.div_le_of_le_mul (by omega)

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
      change (BitString.lowBits w (BitString.lsbValue ((b :: bs).take w)) ++
        unpackBitsRaw w (packBitsAux fuel w ((b :: bs).drop w))).take (b :: bs).length = b :: bs
      by_cases hxw : (b :: bs).length ≤ w
      · have hnil : (b :: bs).drop w = [] := List.drop_eq_nil_of_le hxw
        have hpack : packBitsAux fuel w ((b :: bs).drop w) = [] :=
          (packBitsAux_eq_nil_iff hdrop).mpr hnil
        rw [hpack, unpackBitsRaw, List.flatMap_nil, List.append_nil, List.take_of_length_le hxw]
        exact take_lowBits_lsbValue (b :: bs) hxw
      · have hwle : w ≤ (b :: bs).length := by omega
        have hhead :
            BitString.lowBits w (BitString.lsbValue ((b :: bs).take w)) = (b :: bs).take w := by
          have htake := take_lowBits_lsbValue ((b :: bs).take w) (List.length_take_le _ _)
          rwa [List.length_take_of_le hwle, List.take_of_length_le (by simp)] at htake
        rw [hhead, List.take_append, List.take_of_length_le (by simp),
          List.length_take_of_le hwle,
          show (b :: bs).length - w = ((b :: bs).drop w).length by simp,
          hih, List.take_append_drop]

/-- Unpacking `packBits w bs` and taking `bs.length` bits recovers `bs` whenever `0 < w`. -/
theorem unpackBitsRaw_packBits {w : ℕ} (hw : 0 < w) (bs : List Bool) :
    (unpackBitsRaw w (packBits w bs)).take bs.length = bs := by
  simp only [packBits, hw.ne', ↓reduceIte]
  exact unpackBitsRaw_packBitsAux hw le_rfl

/-- Exact reply-length envelope accepted by `WordOracleCodec.packed w`: positive width `w`,
fitting length header `len < 2 ^ w`, and fitting encoded slice length
`1 + (len + w - 1) / w < 2 ^ w`. -/
@[expose] def PackedRepFits (w len : ℕ) : Prop :=
  0 < w ∧ Fits w len ∧ Fits w (1 + (len + w - 1) / w)

/-- At width `2`, a `3`-bit reply satisfies `PackedRepFits 2 3` (`3 < 4` and `1 + 2 = 3 < 4`). -/
theorem packedRepFits_two_three : PackedRepFits 2 3 := by
  refine ⟨by decide, by unfold Fits; decide, by unfold Fits; decide⟩

/-- At width `1`, a `1`-bit reply fails `PackedRepFits 1 1` because `[1, b]` has length
`2 ≥ 2^1`. -/
theorem not_packedRepFits_one_one : ¬ PackedRepFits 1 1 := by
  intro ⟨_, _, hlen⟩
  unfold Fits at hlen
  omega

/-- Translation codec between Word-RAM word slices and bitstring oracle channels. -/
structure WordOracleCodec where
  /-- Encode a RAM request slice of `w`-bit words into a bitstring query payload. -/
  encodeReq : List ℕ → List Bool
  /-- Decode an external bitstring reply into a RAM reply slice (`none` if malformed). -/
  decodeRep : List Bool → Option (List ℕ)

namespace WordOracleCodec

/-- Canonical length-prefixed `w`-bit packed codec (`[bitLen] ++ packBits w bs`), returning
`none` from `decodeRep` when `w = 0`. Request decoding `encodeReq` is total and truncating on
malformed or short headers: `[] ↦ []` and `bitLen :: words ↦ (unpackBitsRaw w words).take bitLen`,
yielding `min bitLen (w * words.length)` bits (e.g. `[3, 1]` at `w = 2` yields `[true, false]`,
and `[1]` yields `[]`). -/
def packed (w : ℕ) : WordOracleCodec where
  encodeReq
    | [] => []
    | bitLen :: words => (unpackBitsRaw w words).take bitLen
  decodeRep bs := if w = 0 then none else some (bs.length :: packBits w bs)

@[simp]
theorem packed_encodeReq_nil (w : ℕ) : (packed w).encodeReq [] = [] := by
  simp [packed]

@[simp]
theorem packed_encodeReq_cons (w bitLen : ℕ) (words : List ℕ) :
    (packed w).encodeReq (bitLen :: words) = (unpackBitsRaw w words).take bitLen := by
  simp [packed]

theorem packed_encodeReq_singleton (w bitLen : ℕ) : (packed w).encodeReq [bitLen] = [] := by
  simp [packed, unpackBitsRaw]

/-- Boundary example at width `2`: malformed header `[3, 1]` truncates to two bits
`[true, false]`. -/
theorem packed_encodeReq_truncated_two : (packed 2).encodeReq [3, 1] = [true, false] := by
  simp only [packed, unpackBitsRaw]
  decide

@[simp]
theorem packed_decodeRep_zero (bs : List Bool) : (packed 0).decodeRep bs = none := by
  simp [packed]

@[simp]
theorem packed_decodeRep_eq {w : ℕ} (hw : 0 < w) (bs : List Bool) :
    (packed w).decodeRep bs = some (bs.length :: packBits w bs) := by
  simp [packed, hw.ne']

theorem packed_roundTrip {w : ℕ} (hw : 0 < w) (bs : List Bool) :
    (packed w).encodeReq (bs.length :: packBits w bs) = bs :=
  unpackBitsRaw_packBits hw bs

/-- Exact characterization of when `WordOracleCodec.packed w` produces a word-fitting reply
slice whose total length also fits in `w` bits. -/
theorem packed_fits_iff {w : ℕ} (bs : List Bool) :
    (∃ rep, (packed w).decodeRep bs = some rep ∧ Fits w rep.length ∧ ∀ v ∈ rep, Fits w v) ↔
      PackedRepFits w bs.length := by
  by_cases hw : w = 0
  · subst hw; simp [PackedRepFits]
  · have hwpos : 0 < w := Nat.pos_of_ne_zero hw
    simp only [packed_decodeRep_eq hwpos, Option.some.injEq, exists_eq_left',
      List.length_cons, length_packBits hwpos, List.mem_cons, forall_eq_or_imp,
      PackedRepFits, hwpos, true_and]
    refine ⟨fun ⟨hl, hdr, _⟩ => ⟨hdr, by simpa [Nat.add_comm] using hl⟩,
      fun ⟨hdr, hl⟩ => ⟨by simpa [Nat.add_comm] using hl, hdr, packBits_fits w bs⟩⟩

theorem packed_fits {w : ℕ} {bs : List Bool} (hbs : PackedRepFits w bs.length) :
    ∃ rep, (packed w).decodeRep bs = some rep ∧ Fits w rep.length ∧ ∀ v ∈ rep, Fits w v :=
  (packed_fits_iff bs).mpr hbs

/-- Bit-per-word codec encoding `List Bool` as `0`/`1` words (`1` word per bit). -/
@[expose] def wordBits : WordOracleCodec where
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
