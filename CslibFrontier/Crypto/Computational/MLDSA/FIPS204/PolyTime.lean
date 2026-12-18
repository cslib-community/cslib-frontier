/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.CompressedKeyOnlyPolyTime
public import CslibFrontier.Crypto.Computational.MLDSA.PublicPairSigning
public import CslibFrontier.Crypto.Primitives.Hash.Keccak.Efficient
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.ToChunks
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-time encodings and deterministic routines for FIPS 204 ML-DSA

Provides canonical bitstring encodings, strict partial decoders, and honest deterministic
polynomial-time implementations (over residue and byte lists, with zero lookup tables over key,
mask, polynomial, or signature spaces) for the FIPS 204 byte-level public-pair signing simulator
and self-target witness extractor ([NISTFIPS204], [BaiEtAl2021Dilithium]).

All operations run on canonical byte/residue lists rather than finite lookup tables:
* `encodePublic` packs `Power2Round` high bits via `power2RoundResidue`;
* `sampleInBallBytes` executes Algorithm 29's Fisher–Yates shuffle via `List.foldl`;
* `finishSimulatedAttempt` and `encodeSignature` compute verifier commitments, `MakeHint`,
  signed-coefficient packing, and Algorithm 20 hint packing;
* `sigDecode` and `extractFull` unpack canonical signatures and reuse `ofCompressedForgeryWord`.

## Main definitions

* `Cslib.Crypto.MLDSA.FIPS204.encFixedBytes`, `encZModQ`, `encPoly`, `encPolyVec`, `encIntVec`,
  `encFullPublicKey`, `encSelfTargetCandidate`, `encSelfTargetCandidateOption`, `encSigningReply`,
  `encSigningQuery`, `decSigningQuery`, `encForgery`, `PublicPairInput`, `encPublicPairInput`,
  `encTerminalSigningWrite`: canonical encodings and strict partial decoders.
* `Cslib.Crypto.MLDSA.FIPS204.bitsToBytesLE`, `readWithRevWrites`, `extractFullFromReads`:
  fixed-width LE byte decoding, prefix-override lookup over chronological signing writes, and
  pure extraction from SHAKE256 read bytes.

## Main results

* `Cslib.Crypto.MLDSA.FIPS204.computableInPolyTime_bitsLsbValue`,
  `computableInPolyTime_encodePublic`, `computableInPolyTime_formatMessage`,
  `computableInPolyTime_representativeInput`, `computableInPolyTime_commitmentInput`,
  `computableInPolyTime_sampleInBallBytes`, `computableInPolyTime_highBitsModuleSIS`,
  `computableInPolyTime_simulateAttempt`, `computableInPolyTime_extractFullFromReads`,
  `computableInPolyTime_readWithRevWrites`: honest polynomial-time certificates for the FIPS 204
  byte-level subroutines.

## References

* [National Institute of Standards and Technology, *Module-Lattice-Based Digital Signature
  Standard*][NISTFIPS204], Algorithms 3, 6–8, 17, 19–22, 26–27, 29, 39–40.
* [S. Bai et al., *CRYSTALS-Dilithium: Algorithm Specifications and Supporting
  Documentation*, Version 3.1][BaiEtAl2021Dilithium], §6.2.1, Appendix B.
-/

public section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-! ### Canonical encodings and strict partial decoders -/

/-- Canonical fixed-length byte-array encoding as a framed list of 8-bit LE bytes, definitionally
identical to `Keccak.encByteStringLE ∘ FixedBytes.toList`. -/
abbrev encFixedBytes (n : ℕ) : FixedBytes n ↪ List Bool :=
  encFinFn n Keccak.encByteLE

/-- Canonical binary-residue encoding of `ZMod 8380417` via `encNat ∘ ZMod.val`. -/
@[expose] def encZModQ : ZMod 8380417 ↪ List Bool where
  toFun z := encNat z.val
  inj' _ _ h := ZMod.val_injective 8380417 (encNat.injective h)

/-- Canonical polynomial encoding as a framed list of 256 binary residues, definitionally identical
to `encList encNat ∘ polyResidues`. -/
abbrev encPoly : Poly ↪ List Bool :=
  encFinFn 256 encZModQ

/-- Canonical polynomial-vector encoding, definitionally identical to
`encPolyVecResidues ∘ polyVecResidues`. -/
abbrev encPolyVec (rows : ℕ) : (Fin rows → Poly) ↪ List Bool :=
  encFinFn rows encPoly

/-- Canonical signed integer-vector encoding, definitionally identical to
`encIntVecLists ∘ intVecLists`. -/
abbrev encIntVec (rows : ℕ) : (Fin rows → Fin 256 → ℤ) ↪ List Bool :=
  encFinFn rows (encFinFn 256 encIntBin)

/-- Encoding of an uncompressed ML-DSA public key `(A, t)` at level `s`, reusing
`MLDSA.encodePublicKey` (`ModuleLWE.encodeSample`). -/
@[expose] def encFullPublicKey (s : Level) : MLDSA.PublicKey s.params ↪ List Bool where
  toFun := encodePublicKey
  inj' := by
    have : NeZero s.params.q := ⟨by cases s <;> decide⟩
    exact encodePublicKey_injective

/-- Encoding of a `SelfTargetCandidate` at level `s`, reusing `MLDSA.encodeSelfTargetCandidate`. -/
@[expose] def encSelfTargetCandidate (s : Level) : SelfTargetCandidate s.params ↪ List Bool where
  toFun := encodeSelfTargetCandidate s.params
  inj' := by
    have : NeZero s.params.q := ⟨by cases s <;> decide⟩
    exact encodeSelfTargetCandidate_injective

/-- Optional self-target candidate encoding using `encSilentOption`. -/
abbrev encSelfTargetCandidateOption (s : Level) :
    Option (SelfTargetCandidate s.params) ↪ List Bool :=
  encSilentOption (encSelfTargetCandidate s)

/-- Optional encoded signing reply (`Option (List Byte)`) using `encSilentOption`. -/
abbrev encSigningReply : Option (List Byte) ↪ List Bool :=
  encSilentOption Keccak.encByteStringLE

/-- Encoding of a classical signing query `(context, message)`: framed LE byte string `context`
followed by raw bit string `message`. -/
enc_structure encSigningQuery : SigningQuery where
  context : Keccak.encByteStringLE, message : encBits

/-- Encoding of a FIPS 204 forgery `(context, message, signature)`: framed LE byte string
`context`, framed raw bit string `message`, and LE byte string `signature`. -/
enc_structure encForgery : Forgery where
  context : Keccak.encByteStringLE, message : encBits, signature : Keccak.encByteStringLE

/-- Public input to the FIPS 204 public-pair signing simulator and witness extractor at level `s`:
the 32-byte public matrix seed `rho` paired with the full unrounded public key `(A, t)`. -/
@[ext] structure PublicPairInput (s : Level) where
  /-- The 32-byte public matrix seed `ρ`. -/
  rho : FixedBytes 32
  /-- The full unrounded ML-DSA public key pair `(A, t)`. -/
  pair : MLDSA.PublicKey s.params

/-- Encoding of `PublicPairInput s`: framed 32-byte seed `rho` followed by `encFullPublicKey s`. -/
enc_structure encPublicPairInput (s : Level) : PublicPairInput s where
  rho : (encFixedBytes 32), pair : (encFullPublicKey s)

/-- Encoding of a `TerminalSigningWrite s` in declaration order: framed `request`, `point`,
`address`, `digest`, and trailing `reply`. -/
enc_structure encTerminalSigningWrite (s : Level) : TerminalSigningWrite s where
  request : encSigningQuery, point : (encIntVec s.params.k), address : encBits,
  digest : (encFixedBytes (digestBytes s)), reply : encSigningReply

private theorem encList_eq_map {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (f : α → β) (hf : ∀ a, encA a = encB (f a)) (l : List α) :
    encList encA l = encList encB (l.map f) := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons, encList_cons, hf, ih]

private theorem encPoly_eq_polyResidues (c : Poly) :
    encPoly c = encList encNat (polyResidues c) := by
  rw [encPoly, encFinFn_apply, encList_eq_map encZModQ encNat ZMod.val (fun _ => rfl),
    List.map_ofFn]
  congr 1

/-- `encPolyVec` agrees identically with `encPolyVecResidues ∘ polyVecResidues`. -/
theorem encPolyVec_eq_polyVecResidues {rows : ℕ} (v : Fin rows → Poly) :
    encPolyVec rows v = encPolyVecResidues (polyVecResidues v) := by
  rw [encPolyVec, encPolyVecResidues, encFinFn_apply,
    encList_eq_map encPoly (encList encNat) polyResidues encPoly_eq_polyResidues, List.map_ofFn]
  exact congrArg encPolyVecResidues (by simp only [polyVecResidues, Function.comp_def])

private theorem encIntVec_eq_intVecLists {rows : ℕ} (w : Fin rows → Fin 256 → ℤ) :
    encIntVec rows w = encIntVecLists (intVecLists w) := by
  rw [encIntVec, encIntVecLists, encFinFn_apply,
    encList_eq_map (encFinFn 256 encIntBin) (encList encIntBin) (fun f => List.ofFn f)
      (fun _ => rfl),
    List.map_ofFn]
  exact congrArg encIntVecLists (by simp only [intVecLists, Function.comp_def])

private theorem encFixedBytes_eq_toList {n : ℕ} (v : FixedBytes n) :
    encFixedBytes n v = Keccak.encByteStringLE v.toList :=
  rfl

/-- Reading a bit string as a little-endian binary natural (`BitString.lsbValue`) is
polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bitsLsbValue {α : Type} {input : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime (fun x => BitString.lsbValue (w x)) input encNat :=
  (ComputableInPolyTime.bitsBinaryValue.comp (ComputableInPolyTime.bitsReverse.comp hw)).of_enc_eq
    fun x => congrArg encNat (BitString.lsbValue_eq_binaryValue_reverse (w x))

@[local fun_prop]
private theorem cpt_bitsToByteLE {α : Type} {input : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime (fun x => Keccak.bitsToByteLE (w x)) input Keccak.encByteLE := by
  have hval : ComputableInPolyTime (fun x => BitString.lsbValue ((w x).take 8)) input encNat :=
    computableInPolyTime_bitsLsbValue (by realize_ppt)
  exact (ComputableInPolyTime.bitsLow (ComputableInPolyTime.const 8) hval).of_enc_eq fun x => by
    simp only [Keccak.encByteLE, Function.Embedding.coeFn_mk, Keccak.byteBitsLE,
      Keccak.bitsToByteLE, encBits_apply]

private theorem cpt_byteValNat {α : Type} {input : α ↪ List Bool}
    {b : α → Byte} (hb : ComputableInPolyTime b input Keccak.encByteLE) :
    ComputableInPolyTime (fun x => (b x).val) input encNat := by
  have hbits : ComputableInPolyTime (fun x => Keccak.byteBitsLE (b x)) input encBits :=
    hb.of_enc_eq fun _ => rfl
  exact (computableInPolyTime_bitsLsbValue hbits).of_enc_eq fun x => by
    simp only [Keccak.byteBitsLE, BitString.lsbValue_lowBits (b x).isLt]

@[local fun_prop]
private theorem cpt_byteValUnary {α : Type} {input : α ↪ List Bool}
    {b : α → Byte} (hb : ComputableInPolyTime b input Keccak.encByteLE) :
    ComputableInPolyTime (fun x => (b x).val) input encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded (cpt_byteValNat hb) (ComputableInPolyTime.const 256)
    fun x => (b x).isLt.le

@[local fun_prop]
private theorem cpt_byteOfNatUnary {α : Type} {input : α ↪ List Bool}
    {n : α → ℕ} (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun x => Fin.ofNat 256 (n x)) input Keccak.encByteLE := by
  have hmod : ComputableInPolyTime (fun x => n x % 256) input encNat := by
    realize_ppt
  exact (ComputableInPolyTime.bitsLow (ComputableInPolyTime.const 8) hmod).of_enc_eq fun x => by
    simp only [Keccak.encByteLE, Function.Embedding.coeFn_mk, Keccak.byteBitsLE, Fin.val_ofNat,
      encBits_apply]

/-- Strict partial decoder for `Keccak.encByteLE`: accepts exactly 8-bit words. -/
private def decByteLE : PartialDecoder Keccak.encByteLE :=
  PartialDecoder.checked
    (fun bits => if bits.length == 8 then some (Keccak.bitsToByteLE bits) else none)
    (fun b => by
      simp only [Keccak.encByteLE, Function.Embedding.coeFn_mk, Keccak.byteBitsLE,
        BitString.length_lowBits, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
      exact Keccak.bitsToByteLE_byteBitsLE b)
    (by realize_ppt)

/-- Strict partial decoder for `Keccak.encByteStringLE`. -/
def decByteStringLE : PartialDecoder Keccak.encByteStringLE :=
  PartialDecoder.list decByteLE

/-- Strict partial decoder for `encSigningQuery`, accepting exactly canonical `SigningQuery`
encodings and returning `none` on malformed words. -/
def decSigningQuery : PartialDecoder encSigningQuery :=
  let raw := PartialDecoder.pair decByteStringLE (PartialDecoder.ofDecoder Decoder.bits)
  { decode := fun w => (raw.decode w).map fun p => ⟨p.1, p.2⟩
    decode_eq_some_iff := fun w q => by
      simp only [Option.map_eq_some_iff, raw.decode_eq_some_iff, encSigningQuery_apply]
      constructor
      · rintro ⟨⟨c, m⟩, h, rfl⟩
        exact h
      · intro h
        exact ⟨⟨q.context, q.message⟩, h, rfl⟩
    computable := by
      have hraw := raw.computable
      realize_ppt }

/-! ### Byte/bit and write-list lookup routines -/

/-- Expand a framed LE byte string into raw little-endian bits (`Keccak.bytesToBitsLE`) in
polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bytesToBitsLE {α : Type} {input : α ↪ List Bool}
    {bs : α → List Byte} (hbs : ComputableInPolyTime bs input Keccak.encByteStringLE) :
    ComputableInPolyTime (fun x => Keccak.bytesToBitsLE (bs x)) input encBits :=
  ComputableInPolyTime.flatMapToBitsWithInput hbs
    ((ComputableInPolyTime.snd input Keccak.encByteLE).of_enc_eq fun _ => rfl)

/-- Decode `n` consecutive little-endian bytes from a raw bit string (zero-padding short tails). -/
@[expose] def bitsToBytesLE (n : ℕ) (bits : List Bool) : List Byte :=
  (List.range n).map fun i => Keccak.bitsToByteLE ((bits.drop (8 * i)).take 8)

/-- `bitsToBytesLE` always returns exactly `n` bytes. -/
@[simp] theorem length_bitsToBytesLE (n : ℕ) (bits : List Bool) :
    (bitsToBytesLE n bits).length = n := by
  simp [bitsToBytesLE]

/-- `bitsToBytesLE` recovers any byte list of length `n` from `Keccak.bytesToBitsLE`. -/
theorem bitsToBytesLE_bytesToBitsLE {n : ℕ} {bs : List Byte} (hlen : bs.length = n) :
    bitsToBytesLE n (Keccak.bytesToBitsLE bs) = bs := by
  refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
  have hi' : i < bs.length := hlen.symm ▸ (by simpa using hi)
  have hslice : ((Keccak.bytesToBitsLE bs).drop (8 * i)).take 8 = Keccak.byteBitsLE bs[i] := by
    have hsplit : bs = bs.take i ++ bs[i] :: bs.drop (i + 1) := by
      rw [← List.drop_eq_getElem_cons hi', List.take_append_drop]
    conv_lhs => rw [hsplit]
    simp only [Keccak.bytesToBitsLE, List.flatMap_append, List.flatMap_cons]
    have hpre : ((bs.take i).flatMap Keccak.byteBitsLE).length = 8 * i := by
      change (Keccak.bytesToBitsLE (bs.take i)).length = 8 * i
      rw [Keccak.length_bytesToBitsLE, List.length_take, Nat.min_eq_left hi'.le]
    rw [List.drop_left' hpre, List.take_left' (by simp [Keccak.byteBitsLE])]
  simp only [bitsToBytesLE, List.getElem_map, List.getElem_range, hslice,
    Keccak.bitsToByteLE_byteBitsLE]

/-- Decoding `n` little-endian bytes from raw bits is polynomial-time when `n` is given in unary. -/
@[fun_prop]
theorem computableInPolyTime_bitsToBytesLE {α : Type} {input : α ↪ List Bool}
    {n : α → ℕ} {bits : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hbits : ComputableInPolyTime bits input encBits) :
    ComputableInPolyTime (fun x => bitsToBytesLE (n x) (bits x)) input Keccak.encByteStringLE := by
  realize_ppt [bitsToBytesLE]

/-- Applying the most recent matching write in `revWrites` (reverse chronological order) to a
fixed-length `n`-byte read `baseBytes` from the base SHAKE256 stream. -/
@[expose] def readWithRevWrites {s : Level} (revWrites : List (TerminalSigningWrite s))
    (addr : List Bool) (n : ℕ) (baseBytes : List Byte) : List Byte :=
  (revWrites.find? (fun w => w.address == addr)).elim baseBytes fun w =>
    w.digest.toList.take n ++ baseBytes.drop (digestBytes s)

private theorem readWithPrefix_writeCommitment_eq {s : Level} (H : Xofs)
    (addr x : List Bool) (d : FixedBytes (digestBytes s)) (n : ℕ) :
    (H.writeCommitment addr d.toList).h256.read x n =
      if addr == x then d.toList.take n ++ (H.h256.read x n).drop (digestBytes s)
      else H.h256.read x n := by
  by_cases h : x = addr
  · subst h
    simp [Xofs.writeCommitment, ExtendableOutput.withPrefixes, ExtendableOutput.readWithPrefix]
  · have hne : addr ≠ x := Ne.symm h
    simp [Xofs.writeCommitment, ExtendableOutput.withPrefixes, h, hne]

/-- For any valid `TerminalSigningWrite.History s base tr writes G`, reading `n` bytes at `addr`
from `G.h256` equals `readWithRevWrites writes.reverse addr n (base.h256.read addr n)`. -/
theorem readWithRevWrites_eq_of_history {s : Level} {base G : Xofs} {tr : List Byte}
    {writes : List (TerminalSigningWrite s)}
    (h : TerminalSigningWrite.History s base tr writes G) (addr : List Bool) (n : ℕ) :
    readWithRevWrites writes.reverse addr n (base.h256.read addr n) = G.h256.read addr n := by
  induction h with
  | initial => rfl
  | @append past G' _ q w d r x _ ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      readWithPrefix_writeCommitment_eq]
    by_cases heq : (x == addr) = true
    · simp only [readWithRevWrites, List.find?_cons, heq, Option.elim_some, ↓reduceIte]
      by_cases hn : n ≤ digestBytes s
      · have hdrop1 : (G'.h256.read addr n).drop (digestBytes s) = [] :=
          List.drop_eq_nil_of_le ((G'.h256.length_read addr n).le.trans hn)
        have hdrop2 : (base.h256.read addr n).drop (digestBytes s) = [] :=
          List.drop_eq_nil_of_le ((base.h256.length_read addr n).le.trans hn)
        rw [hdrop1, hdrop2]
      · rw [← ih]
        cases hfind : past.reverse.find? (fun v => v.address == addr) with
        | none => simp [readWithRevWrites, hfind]
        | some v =>
          simp only [readWithRevWrites, hfind, Option.elim_some]
          have htake : (v.digest.toList.take n).length = digestBytes s := by
            rw [List.length_take, FixedBytes.length_toList, Nat.min_eq_right (by omega)]
          rw [List.drop_left' htake]
    · simp only [readWithRevWrites, List.find?_cons, heq, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- Computing `readWithRevWrites` on `revWrites`, `addr`, unary `n`, and `baseBytes` is
polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_readWithRevWrites {s : Level} {α : Type} {input : α ↪ List Bool}
    {revWrites : α → List (TerminalSigningWrite s)} {addr : α → List Bool} {n : α → ℕ}
    {baseBytes : α → List Byte}
    (hw : ComputableInPolyTime revWrites input (encList (encTerminalSigningWrite s)))
    (ha : ComputableInPolyTime addr input encBits)
    (hn : ComputableInPolyTime n input encUnary)
    (hb : ComputableInPolyTime baseBytes input Keccak.encByteStringLE) :
    ComputableInPolyTime
      (fun x => readWithRevWrites (revWrites x) (addr x) (n x) (baseBytes x))
      input Keccak.encByteStringLE := by
  have hfind : ComputableInPolyTime
      (fun x => (revWrites x).find? (fun w => w.address == addr x))
      input (encSilentOption (encTerminalSigningWrite s)) :=
    ComputableInPolyTime.findWithInput hw (by realize_ppt)
  have hdig : ComputableInPolyTime
      (fun w : TerminalSigningWrite s => w.digest.toList)
      (encTerminalSigningWrite s) Keccak.encByteStringLE :=
    (by realize_ppt : ComputableInPolyTime (fun w : TerminalSigningWrite s => w.digest)
      (encTerminalSigningWrite s) (encFixedBytes (digestBytes s))).of_enc_eq fun _ => rfl
  have _ := hdig
  unfold readWithRevWrites
  exact hfind.optionElimWithInput hb (by realize_ppt)

/-! ### Bit-packing, message formatting, and public-key encoding -/

/-- Native fixed-width coefficient packing over nested `ℕ` lists, matching `packCoeffs`. -/
private def packCoeffsLists (width : ℕ) (rows : List (List ℕ)) : List Byte :=
  let bits := rows.flatMap fun poly => poly.flatMap fun c => BitString.lowBits width c
  bitsToBytesLE (bits.length / 8) bits

private theorem bitsToBytesLE_eq_toChunks_map {bits : List Bool} (hdiv : 8 ∣ bits.length) :
    bitsToBytesLE (bits.length / 8) bits = (bits.toChunks 8).map Keccak.bitsToByteLE := by
  let bytes := (bits.toChunks 8).map Keccak.bitsToByteLE
  have hlen : bytes.length = bits.length / 8 := by
    simp only [bytes, List.length_map, List.length_toChunks (by decide : 0 < 8)]
    obtain ⟨m, hm⟩ := hdiv
    omega
  have hbits : Keccak.bytesToBitsLE bytes = bits := Keccak.bytesToBitsLE_toChunks hdiv
  calc
    bitsToBytesLE (bits.length / 8) bits
        = bitsToBytesLE bytes.length (Keccak.bytesToBitsLE bytes) := by rw [hlen, hbits]
    _ = bytes := bitsToBytesLE_bytesToBitsLE rfl

private theorem packCoeffsLists_eq {rows width : ℕ} (coeff : Fin rows → Fin 256 → ℕ) :
    packCoeffsLists width (List.ofFn fun i => List.ofFn fun j => coeff i j) =
      packCoeffs width coeff := by
  have hbits : ((List.ofFn fun i : Fin rows => List.ofFn fun j : Fin 256 => coeff i j).flatMap
      fun poly => poly.flatMap fun c => BitString.lowBits width c) =
      ((List.finRange rows).flatMap fun i =>
        (List.finRange 256).flatMap fun j => BitString.lowBits width (coeff i j)) := by
    simp only [List.ofFn_eq_map, List.flatMap_map]
  have hlen : ((List.finRange rows).flatMap fun i =>
      (List.finRange 256).flatMap fun j => BitString.lowBits width (coeff i j)).length =
      rows * (256 * width) := by
    simp only [List.length_flatMap, BitString.length_lowBits, List.map_const',
      List.length_finRange, List.sum_replicate_nat]
  have hdiv : 8 ∣ rows * (256 * width) := ⟨rows * (32 * width), by ring⟩
  unfold packCoeffsLists packCoeffs
  rw [hbits, bitsToBytesLE_eq_toChunks_map (hlen ▸ hdiv)]

@[local fun_prop]
private theorem computable_packCoeffsLists {α : Type} {input : α ↪ List Bool}
    {width : α → ℕ} {rows : α → List (List ℕ)}
    (hw : ComputableInPolyTime width input encUnary)
    (hr : ComputableInPolyTime rows input encPolyVecResidues) :
    ComputableInPolyTime (fun x => packCoeffsLists (width x) (rows x))
      input Keccak.encByteStringLE := by
  have hpolyBits : ComputableInPolyTime
      (fun p : ℕ × List ℕ => p.2.flatMap fun c => BitString.lowBits p.1 c)
      (encProd encUnary (encList encNat)) encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput (by realize_ppt)
      (ComputableInPolyTime.bitsLow (by realize_ppt) (by realize_ppt))
  have hallBits : ComputableInPolyTime
      (fun x => (rows x).flatMap fun poly => poly.flatMap fun c => BitString.lowBits (width x) c)
      input encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput hr
      (hpolyBits.comp ((hw.comp (ComputableInPolyTime.fst' .id')).prod
        (ComputableInPolyTime.snd' .id')))
  have hcount : ComputableInPolyTime
      (fun x => ((rows x).flatMap fun poly =>
        poly.flatMap fun c => BitString.lowBits (width x) c).length / 8)
      input encUnary := by
    realize_ppt
  exact computableInPolyTime_bitsToBytesLE hcount hallBits

/-- Computing `encodePublic s inp.rho.toList inp.pair.t` from `encPublicPairInput s` is
polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_encodePublic (s : Level) {α : Type} {input : α ↪ List Bool}
    {inp : α → PublicPairInput s} (hinp : ComputableInPolyTime inp input (encPublicPairInput s)) :
    ComputableInPolyTime (fun x => encodePublic s (inp x).rho.toList (inp x).pair.t)
      input Keccak.encByteStringLE := by
  have hrho : ComputableInPolyTime (fun x => (inp x).rho.toList) input Keccak.encByteStringLE :=
    (by realize_ppt : ComputableInPolyTime (fun x => (inp x).rho) input
      (encFixedBytes 32)).of_enc_eq fun _ => rfl
  have hpkBits : ComputableInPolyTime (fun x => encodePublicKey (inp x).pair) input encBits :=
    (by realize_ppt : ComputableInPolyTime (fun x => (inp x).pair) input
      (encFullPublicKey s)).of_enc_eq fun _ => rfl
  have hhigh : ComputableInPolyTime
      (fun x => (sampleKeyResidues s.params (encodePublicKey (inp x).pair)).2.map
        (List.map fun r => (power2RoundResidue 13 r).1.toNat))
      input encPolyVecResidues := by
    realize_ppt
  have hpack := computable_packCoeffsLists (ComputableInPolyTime.const 10) hhigh
  refine ((ComputableInPolyTime.listAppend Keccak.encByteLE).comp (hrho.prod hpack)).of_enc_eq
    fun x => congrArg Keccak.encByteStringLE ?_
  have : NeZero s.params.q := ⟨by cases s <;> decide⟩
  simp only [encodePublic, sampleKeyResidues_encodePublicKey, polyVecResidues, polyResidues,
    List.map_ofFn, Function.comp_def, power2RoundResidue_val]
  congr 1
  exact (packCoeffsLists_eq fun i j => (power2Round 8380417 13 ((inp x).pair.t i j)).1.toNat).symm

/-- Computing `formatMessage q.message q.context` from `encSigningQuery` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_formatMessage {α : Type} {input : α ↪ List Bool}
    {ctx : α → List Byte} {msg : α → List Bool}
    (hctx : ComputableInPolyTime ctx input Keccak.encByteStringLE)
    (hmsg : ComputableInPolyTime msg input encBits) :
    ComputableInPolyTime (fun x => formatMessage (msg x) (ctx x)) input encBits := by
  have hhdr : ComputableInPolyTime
      (fun x => (0 : Byte) :: Fin.ofNat 256 (ctx x).length :: ctx x)
      input Keccak.encByteStringLE := by
    realize_ppt
  unfold formatMessage
  exact ComputableInPolyTime.bitsAppend (computableInPolyTime_bytesToBitsLE hhdr) hmsg

/-- Computing `representativeInput tr formatted` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_representativeInput {α : Type} {input : α ↪ List Bool}
    {tr : α → List Byte} {formatted : α → List Bool}
    (htr : ComputableInPolyTime tr input Keccak.encByteStringLE)
    (hf : ComputableInPolyTime formatted input encBits) :
    ComputableInPolyTime (fun x => representativeInput (tr x) (formatted x)) input encBits := by
  unfold representativeInput
  exact ComputableInPolyTime.bitsAppend (computableInPolyTime_bytesToBitsLE htr) hf

/-- Computing `commitmentInput s w μ` from `encIntVec s.params.k` and `encBits` is
polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_commitmentInput (s : Level) {α : Type} {input : α ↪ List Bool}
    {w : α → Fin s.params.k → Fin 256 → ℤ} {μ : α → List Bool}
    (hw : ComputableInPolyTime w input (encIntVec s.params.k))
    (hμ : ComputableInPolyTime μ input encBits) :
    ComputableInPolyTime (fun x => commitmentInput s (w x) (μ x)) input encBits := by
  let width := ((s.params.q - 1) / (2 * s.params.γ₂) - 1).log2 + 1
  have hwList : ComputableInPolyTime (fun x => intVecLists (w x)) input encIntVecLists :=
    hw.of_enc_eq fun x => (encIntVec_eq_intVecLists (w x)).symm
  have hnat : ComputableInPolyTime (fun x => (intVecLists (w x)).map (List.map Int.toNat))
      input encPolyVecResidues := by
    realize_ppt
  have hpack := computable_packCoeffsLists (ComputableInPolyTime.const width) hnat
  refine (ComputableInPolyTime.bitsAppend hμ (computableInPolyTime_bytesToBitsLE hpack)).of_enc_eq
    fun x => congrArg encBits ?_
  simp only [commitmentInput, intVecLists, List.map_ofFn, Function.comp_def]
  congr 2
  exact (packCoeffsLists_eq fun i j => (w x i j).toNat).symm

/-! ### Algorithm 29 (`sampleInBallBytes`) in polynomial time -/

/-- One Fisher–Yates swap step of Algorithm 29 over a 256-entry residue list: swaps indices `i`
and `j` (`j ≤ i < 256`) and writes the sign residue at `j`. -/
private def sampleInBallStep (base : ℕ) (signs : List Bool)
    (st : ℕ × ℕ × List ℕ) (b : Byte) : ℕ × ℕ × List ℕ :=
  let (i, rem, c) := st
  match rem with
  | 0 => (i, 0, c)
  | k + 1 =>
    if i < b.val then (i, k + 1, c)
    else
      let val : ℕ := if signs.getD (i - base) false then 8380416 else 1
      ((i + 1), k, (c.set i (c.getD b.val 0)).set b.val val)

/-- Honest Algorithm 29 (`SampleInBall`) on raw byte lists, returning canonical residue lists mod
`8380417` via a single `List.foldl` over `bytes.drop 8`. -/
private def sampleInBallResidues (s : Level) (bytes : List Byte) : Option (List ℕ) :=
  let base := 256 - s.params.τ
  let signs := Keccak.bytesToBitsLE (bytes.take 8)
  let init : ℕ × ℕ × List ℕ := (base, s.params.τ, List.replicate 256 0)
  let final := (bytes.drop 8).foldl (sampleInBallStep base signs) init
  if final.2.1 == 0 then some final.2.2 else none

private theorem sampleInBallStep_length (base : ℕ) (signs : List Bool)
    (st : ℕ × ℕ × List ℕ) (b : Byte) (hl : st.2.2.length = 256) :
    (sampleInBallStep base signs st b).2.2.length = 256 := by
  rcases st with ⟨i, rem, c⟩
  cases rem with
  | zero => exact hl
  | succ k =>
    simp only [sampleInBallStep]
    by_cases h1 : i < b.val
    · simp only [h1, ↓reduceIte, hl]
    · simp only [h1, ↓reduceIte, List.length_set, hl]

private theorem getD_set_self_of_lt {α : Type} (l : List α) {i : ℕ} (hi : i < l.length)
    (a d : α) : (l.set i a).getD i d = a := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem getD_set_ne {α : Type} (l : List α) {i j : ℕ} (hne : i ≠ j) (a d : α) :
    (l.set i a).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem sampleInBallStep_entries_lt (base : ℕ) (signs : List Bool)
    (st : ℕ × ℕ × List ℕ) (b : Byte) (hlt : ∀ x ∈ st.2.2, x < 8380417) :
    ∀ x ∈ (sampleInBallStep base signs st b).2.2, x < 8380417 := by
  rcases st with ⟨i, rem, c⟩
  cases rem with
  | zero => exact hlt
  | succ k =>
    simp only [sampleInBallStep]
    by_cases h1 : i < b.val
    · simp only [h1, ↓reduceIte]
      exact hlt
    · simp only [h1, ↓reduceIte]
      intro x hx
      let val : ℕ := if signs.getD (i - base) false then 8380416 else 1
      have hval : val < 8380417 := by dsimp only [val]; split_ifs <;> decide
      have hget : c.getD b.val 0 < 8380417 := by
        by_cases hb : b.val < c.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
          exact hlt _ (List.getElem_mem hb)
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hb),
            Option.getD_none]
          decide
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
      by_cases hidx_b : b.val = idx
      · subst hidx_b
        rw [List.getElem_set_self (by simpa using hidx)]
        exact hval
      · rw [List.getElem_set_ne hidx_b]
        by_cases hidx_i : i = idx
        · subst hidx_i
          rw [List.getElem_set_self (by simpa using hidx)]
          exact hget
        · rw [List.getElem_set_ne hidx_i]
          exact hlt _ (List.getElem_mem (by simpa using hidx))

private theorem foldl_sampleInBallStep_done (base : ℕ) (signs : List Bool)
    (i : ℕ) (c : List ℕ) (bs : List Byte) :
    bs.foldl (sampleInBallStep base signs) (i, 0, c) = (i, 0, c) := by
  induction bs with
  | nil => rfl
  | cons _ rest ih => exact ih

private theorem foldl_sampleInBallStep_eq_parse (s : Level) (signs : List Bool)
    (i rem : ℕ) (hi : 256 - s.params.τ ≤ i) (hir : i + rem = 256)
    (bs : List Byte) (c : List ℕ) (hlen : c.length = 256)
    (hzero : ∀ j : Fin 256, i ≤ j.val → c.getD j.val 0 = 0) :
    let fin := bs.foldl (sampleInBallStep (256 - s.params.τ) signs) (i, rem, c)
    match ChallengeRow.parse i rem bs with
    | none => fin.2.1 ≠ 0
    | some t =>
      fin.2.1 = 0 ∧ fin.2.2.length = 256 ∧
        ∀ j : Fin 256,
          let f : Fin 256 → ZMod 8380417 := fun k =>
            if k.val < i then (c.getD k.val 0 : ZMod 8380417)
            else if signs[k.val - (256 - s.params.τ)]! then -1 else 1
          (fin.2.2.getD j.val 0 : ZMod 8380417) = f (t.perm.symm j) := by
  induction bs generalizing i rem c with
  | nil =>
    cases rem with
    | zero =>
      simp only [List.foldl_nil, ChallengeRow.parse_zero, ChallengeRow.Trace.perm, Equiv.refl_symm,
        Equiv.refl_apply, true_and]
      refine ⟨hlen, fun j => ?_⟩
      have hj : j.val < i := by omega
      simp [hj]
    | succ k =>
      simp [ChallengeRow.parse_nil]
  | cons b rest ih =>
    cases rem with
    | zero =>
      simp only [foldl_sampleInBallStep_done, ChallengeRow.parse_zero, ChallengeRow.Trace.perm,
        Equiv.refl_symm, Equiv.refl_apply, true_and]
      refine ⟨hlen, fun j => ?_⟩
      have hj : j.val < i := by omega
      simp [hj]
    | succ k =>
      rw [ChallengeRow.parse_cons]
      simp only [List.foldl_cons, sampleInBallStep]
      by_cases hlt : i < b.val
      · simp only [hlt, ↓reduceIte, ↓reduceDIte]
        have hstep := ih i (k + 1) hi hir c hlen hzero
        cases hp : ChallengeRow.parse i (k + 1) rest with
        | none =>
          simp only [hp, Option.map_none] at hstep ⊢
          exact hstep
        | some t =>
          simp only [hp, Option.map_some, ChallengeRow.Trace.perm] at hstep ⊢
          exact hstep
      · simp only [hlt, ↓reduceIte, ↓reduceDIte]
        have hbi : b.val ≤ i := Nat.le_of_not_lt hlt
        have hilt : i < 256 := by omega
        set val : ℕ := if signs.getD (i - (256 - s.params.τ)) false then 8380416 else 1
        set c' := (c.set i (c.getD b.val 0)).set b.val val
        have hlen' : c'.length = 256 := by simp [c', hlen]
        have hzero' : ∀ j : Fin 256, i + 1 ≤ j.val → c'.getD j.val 0 = 0 := by
          intro j hj
          have hne1 : b.val ≠ j.val := by omega
          have hne2 : i ≠ j.val := by omega
          simp only [c', getD_set_ne _ hne1, getD_set_ne _ hne2]
          exact hzero j (by omega)
        have hstep := ih (i + 1) k (by omega) (by omega) c' hlen' hzero'
        cases hp : ChallengeRow.parse (i + 1) k rest with
        | none =>
          simp only [hp, Option.map_none] at hstep ⊢
          exact hstep
        | some t =>
          simp only [hp, Option.map_some] at hstep ⊢
          refine ⟨hstep.1, hstep.2.1, fun j => ?_⟩
          have hv : (ChallengeRow.Trace.accept b hbi t).perm.symm j =
              Equiv.swap (Fin.ofNat 256 i) b (t.perm.symm j) := by
            rw [ChallengeRow.Trace.perm, Equiv.symm_trans_apply, Equiv.symm_swap]
          rw [hstep.2.2 j]
          generalize hperm : (ChallengeRow.Trace.accept b hbi t).perm.symm j = v at hv ⊢
          generalize hu : t.perm.symm j = u at hv ⊢
          subst hv
          have hfi : (Fin.ofNat 256 i : Fin 256) = ⟨i, hilt⟩ := by
            ext; simp [Nat.mod_eq_of_lt hilt]
          have hvalCast : (val : ZMod 8380417) =
              if signs[i - (256 - s.params.τ)]! then -1 else 1 := by
            have hgetD : signs.getD (i - (256 - s.params.τ)) false =
                signs[i - (256 - s.params.τ)]! := by
              simp only [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
              rfl
            simp only [val, hgetD]
            split_ifs <;> decide
          by_cases hub : u = b
          · subst hub
            have hlt1 : u.val < i + 1 := by omega
            have hswap : Equiv.swap (Fin.ofNat 256 i) u u = ⟨i, hilt⟩ := by
              rw [hfi, Equiv.swap_apply_right]
            have hblen : u.val < (c.set i (c.getD u.val 0)).length := by
              simp [hlen, u.isLt]
            simp only [hlt1, ↓reduceIte, hswap, lt_irrefl, c', getD_set_self_of_lt _ hblen,
              hvalCast]
          · by_cases hui : u = ⟨i, hilt⟩
            · subst hui
              have hlt1 : i < i + 1 := by omega
              have hne : b.val ≠ i := fun h => hub (Fin.ext h.symm)
              have hswap : Equiv.swap (Fin.ofNat 256 i) b ⟨i, hilt⟩ = b := by
                rw [hfi, Equiv.swap_apply_left]
              have hblt : b.val < i := by omega
              simp only [hlt1, ↓reduceIte, hswap, hblt, c', getD_set_ne _ hne,
                getD_set_self_of_lt _ (hlen.symm ▸ hilt)]
            · have hne1 : b.val ≠ u.val := fun h => hub (Fin.ext h.symm)
              have hne2 : i ≠ u.val := fun h => hui (Fin.ext h.symm)
              have hswap : Equiv.swap (Fin.ofNat 256 i) b u = u := by
                rw [hfi, Equiv.swap_apply_of_ne_of_ne hui hub]
              rw [hswap]
              by_cases hlt' : u.val < i
              · have hlt1 : u.val < i + 1 := by omega
                simp only [hlt1, hlt', ↓reduceIte, c', getD_set_ne _ hne1, getD_set_ne _ hne2]
              · have hge1 : ¬ u.val < i + 1 := by omega
                simp only [hge1, hlt', ↓reduceIte]

private theorem sampleInBallResidues_eq (s : Level) (bytes : List Byte) :
    sampleInBallResidues s bytes = (sampleInBallBytes s bytes).map polyResidues := by
  have hbase : 256 - s.params.τ + s.params.τ = 256 := by cases s <;> decide
  have h0len : (List.replicate 256 (0 : ℕ)).length = 256 := List.length_replicate
  have hfold := foldl_sampleInBallStep_eq_parse s (Keccak.bytesToBitsLE (bytes.take 8))
    (256 - s.params.τ) s.params.τ le_rfl hbase (bytes.drop 8) (List.replicate 256 0) h0len
    (fun j _ => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, j.isLt, ↓reduceIte,
        Option.getD_some])
  have hlt_all : ∀ x ∈ ((bytes.drop 8).foldl
      (sampleInBallStep (256 - s.params.τ) (Keccak.bytesToBitsLE (bytes.take 8)))
      (256 - s.params.τ, s.params.τ, List.replicate 256 0)).2.2, x < 8380417 := by
    have hinit : ∀ x ∈ (256 - s.params.τ, s.params.τ, List.replicate 256 (0 : ℕ)).2.2,
        x < 8380417 := by
      intro x hx; obtain rfl := List.eq_of_mem_replicate hx; decide
    have hstep := fun (st : ℕ × ℕ × List ℕ) (h : ∀ x ∈ st.2.2, x < 8380417) (b : Byte) =>
      sampleInBallStep_entries_lt (256 - s.params.τ) (Keccak.bytesToBitsLE (bytes.take 8)) st b h
    generalize (bytes.drop 8) = xs
    generalize (256 - s.params.τ, s.params.τ, List.replicate 256 (0 : ℕ)) = init at hinit ⊢
    induction xs generalizing init with
    | nil => exact hinit
    | cons b rest ih => exact ih _ (hstep init hinit b)
  unfold sampleInBallResidues sampleInBallBytes
  cases hp : ChallengeRow.parse (256 - s.params.τ) s.params.τ (bytes.drop 8) with
  | none =>
    simp only [hp] at hfold
    have hbeq : (((bytes.drop 8).foldl
        (sampleInBallStep (256 - s.params.τ) (Keccak.bytesToBitsLE (bytes.take 8)))
        (256 - s.params.τ, s.params.τ, List.replicate 256 0)).2.1 == 0) = false :=
      beq_false_of_ne hfold
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_none,
      Option.map_none]
  | some t =>
    simp only [hp] at hfold
    obtain ⟨hrem, hlen, hval⟩ := hfold
    simp only [hrem, beq_self_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.map_some, Option.some.injEq]
    refine List.ext_getElem (by simp only [hlen, polyResidues, List.length_ofFn]) fun j hj _ => ?_
    have hj256 : j < 256 := hlen ▸ hj
    set fin := (bytes.drop 8).foldl
      (sampleInBallStep (256 - s.params.τ) (Keccak.bytesToBitsLE (bytes.take 8)))
      (256 - s.params.τ, s.params.τ, List.replicate 256 0)
    have hltj : fin.2.2[j] < 8380417 := hlt_all _ (List.getElem_mem hj)
    have hgetD : fin.2.2.getD j 0 = fin.2.2[j] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have hcast := hval ⟨j, hj256⟩
    rw [hgetD] at hcast
    have heq : (fin.2.2[j] : ZMod 8380417).val = fin.2.2[j] := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hltj]
    simp only [polyResidues, List.getElem_ofFn, Function.comp_apply]
    rw [← heq, hcast]
    congr 1
    simp only [signedTail]
    by_cases h1 : (t.perm.symm ⟨j, hj256⟩).val < 256 - s.params.τ
    · simp only [h1, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_replicate,
        (t.perm.symm ⟨j, hj256⟩).isLt, Option.getD_some, Nat.cast_zero]
    · simp only [h1, ↓reduceIte]

/-- Computing `sampleInBallBytes s bytes` via Algorithm 29 is polynomial-time under
`(Keccak.encByteStringLE, encSilentOption encPoly)`. -/
@[fun_prop]
theorem computableInPolyTime_sampleInBallBytes (s : Level) {α : Type} {input : α ↪ List Bool}
    {bytes : α → List Byte} (hbs : ComputableInPolyTime bytes input Keccak.encByteStringLE) :
    ComputableInPolyTime (fun x => sampleInBallBytes s (bytes x)) input
      (encSilentOption encPoly) := by
  let encSt := encProd encUnary (encProd encUnary (encList encNat))
  have hstep : ComputableInPolyTime
      (fun p : (List Bool × (ℕ × ℕ × List ℕ)) × Byte =>
        sampleInBallStep (256 - s.params.τ) p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encSt) Keccak.encByteLE) encSt := by
    have hbody : ComputableInPolyTime
        (fun p : (List Bool × (ℕ × ℕ × List ℕ)) × Byte =>
          if p.1.2.2.1 == 0 then (p.1.2.1, 0, p.1.2.2.2)
          else if p.1.2.1 < p.2.val then (p.1.2.1, p.1.2.2.1, p.1.2.2.2)
          else
            let val : ℕ := if p.1.1.getD (p.1.2.1 - (256 - s.params.τ)) false then 8380416 else 1
            (p.1.2.1 + 1, p.1.2.2.1 - 1,
              (p.1.2.2.2.set p.1.2.1 (p.1.2.2.2.getD p.2.val 0)).set p.2.val val))
        (encProd (encProd encBits encSt) Keccak.encByteLE) encSt := by
      realize_ppt
    exact hbody.of_enc_eq fun ⟨⟨signs, ⟨i, rem, c⟩⟩, b⟩ => by
      cases rem <;> rfl
  have hfold : ComputableInPolyTime
      (fun x => (bytes x |>.drop 8).foldl
        (sampleInBallStep (256 - s.params.τ) (Keccak.bytesToBitsLE ((bytes x).take 8)))
        (256 - s.params.τ, s.params.τ, List.replicate 256 0))
      input encSt := by
    let inv (st : ℕ × ℕ × List ℕ) : Prop :=
      st.1 + st.2.1 = 256 ∧ st.2.2.length = 256 ∧ ∀ v ∈ st.2.2, v < 8380417
    have hinit : inv (256 - s.params.τ, s.params.τ, List.replicate 256 0) :=
      ⟨by cases s <;> decide, List.length_replicate,
        fun v hv => by obtain rfl := List.eq_of_mem_replicate hv; decide⟩
    have hbound : ∀ st, inv st → (encSt st).length ≤ 256 * 80 + 2000 := by
      rintro ⟨i, rem, c⟩ ⟨hsum, hlen, hlt⟩
      dsimp only at hsum hlen hlt
      have hclen : (encList encNat c).length ≤ 256 * (2 * 24 + 1) :=
        length_encList_le_mul encNat hlen.le fun v hv =>
          length_encNat_le_of_lt_two_pow (lt_trans (hlt v hv) (by decide))
      dsimp only [encSt]
      rw [length_encProd, length_encProd]
      simp only [encUnary_apply, List.length_replicate]
      omega
    have hpres : ∀ x st b, inv st →
        inv (sampleInBallStep (256 - s.params.τ)
          (Keccak.bytesToBitsLE ((bytes x).take 8)) st b) := by
      intro x ⟨i, rem, c⟩ b ⟨hsum, hlen, hlt⟩
      dsimp only at hsum hlen hlt
      refine ⟨?_, sampleInBallStep_length _ _ _ _ hlen,
        sampleInBallStep_entries_lt _ _ _ _ hlt⟩
      cases rem with
      | zero => exact hsum
      | succ k =>
        simp only [sampleInBallStep]
        by_cases hlt' : i < b.val
        · simp only [hlt', ↓reduceIte]; exact hsum
        · simp only [hlt', ↓reduceIte]; omega
    exact ComputableInPolyTime.foldlWith_inv
      (par := fun x => Keccak.bytesToBitsLE ((bytes x).take 8))
      (list := fun x => (bytes x).drop 8)
      (init := fun _ => (256 - s.params.τ, s.params.τ, List.replicate 256 0))
      (step := sampleInBallStep (256 - s.params.τ))
      (by realize_ppt) (by realize_ppt) (ComputableInPolyTime.const _)
      hstep (fun _ st => inv st) (fun _ => hinit)
      (fun x st b _ hst => hpres x st b hst)
      (.const (256 * 80 + 2000)) (fun _ st hst => hbound st hst)
  have hres : ComputableInPolyTime (fun x => sampleInBallResidues s (bytes x)) input
      (encSilentOption (encList encNat)) := by
    unfold sampleInBallResidues
    realize_ppt
  exact hres.of_enc_eq fun x => by
    rw [sampleInBallResidues_eq]
    cases h : sampleInBallBytes s (bytes x) with
    | none => rfl
    | some c =>
      simp only [Option.map_some, encSilentOption_some, encPoly_eq_polyResidues]

/-! ### Module-SIS high bits, simulated attempt finishing, and signature encoding -/

/-- Native `HighBits(A y)` on residue lists, returning `intVecLists`. -/
private def highBitsModuleSISResidues (P : Params) (A : List (List (List ℕ)))
    (y : List (List ℕ)) : List (List ℤ) :=
  highBitsVecResidues P ((List.range P.k).map fun i =>
    negacyclicInnerResidues P.n P.q (A.getD i []) y)

private theorem highBitsModuleSISResidues_eq {P : Params} [NeZero P.q] (pk : PublicKey P)
    (y : Fin P.ℓ → Fin P.n → ZMod P.q) :
    highBitsModuleSISResidues P (List.ofFn fun i => polyVecResidues (pk.A i)) (polyVecResidues y) =
      intVecLists (highBitsVec P (moduleSISMap pk.A y)) := by
  have hmul : ((List.range P.k).map fun i =>
      negacyclicInnerResidues P.n P.q
        ((List.ofFn fun r => polyVecResidues (pk.A r)).getD i []) (polyVecResidues y)) =
      polyVecResidues (moduleSISMap pk.A y) := by
    refine List.ext_getElem (by simp only [polyVecResidues, List.length_map, List.length_range,
      List.length_ofFn]) fun i hi _ => ?_
    have hik : i < P.k := by simpa only [List.length_map, List.length_range] using hi
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hik, ↓reduceDIte, Option.getD_some]
    rw [negacyclicInnerResidues_polyVecResidues]
    simp only [polyVecResidues, List.getElem_ofFn, moduleSISMap]
    rfl
  rw [highBitsModuleSISResidues, hmul, highBitsVecResidues_eq]

/-- Computing `highBitsVec s.params (moduleSISMap inp.pair.A y)` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_highBitsModuleSIS (s : Level) {α : Type} {input : α ↪ List Bool}
    {inp : α → PublicPairInput s} {y : α → Fin s.params.ℓ → Poly}
    (hinp : ComputableInPolyTime inp input (encPublicPairInput s))
    (hy : ComputableInPolyTime y input (encPolyVec s.params.ℓ)) :
    ComputableInPolyTime (fun x => highBitsVec s.params (moduleSISMap (inp x).pair.A (y x)))
      input (encIntVec s.params.k) := by
  have hpkBits : ComputableInPolyTime (fun x => encodePublicKey (inp x).pair) input encBits :=
    (by realize_ppt : ComputableInPolyTime (fun x => (inp x).pair) input
      (encFullPublicKey s)).of_enc_eq fun _ => rfl
  have hA : ComputableInPolyTime
      (fun x => (sampleKeyResidues s.params (encodePublicKey (inp x).pair)).1)
      input encMatrixResidues := by
    realize_ppt
  have hyRes : ComputableInPolyTime (fun x => polyVecResidues (y x)) input encPolyVecResidues :=
    hy.of_enc_eq fun x => (encPolyVec_eq_polyVecResidues (y x)).symm
  have hcalc : ComputableInPolyTime
      (fun x => highBitsModuleSISResidues s.params
        (sampleKeyResidues s.params (encodePublicKey (inp x).pair)).1 (polyVecResidues (y x)))
      input encIntVecLists := by
    have _ := Cslib.computableInPolyTime_negacyclicMulResidues
    realize_ppt [highBitsModuleSISResidues]
  exact hcalc.of_enc_eq fun x => by
    have : NeZero s.params.q := ⟨by cases s <;> decide⟩
    rw [encIntVec_eq_intVecLists, sampleKeyResidues_encodePublicKey, highBitsModuleSISResidues_eq]

/-- Native `MakeHint` on canonical residues `(z, r)`. -/
private def makeHintResidue (q γ₂ z r : ℕ) : Bool :=
  decide ((decomposeResidue q γ₂ r).1 ≠ (decomposeResidue q γ₂ ((r + z) % q)).1)

private theorem makeHintResidue_val {q γ₂ : ℕ} [NeZero q] (z r : ZMod q) :
    makeHintResidue q γ₂ z.val r.val = makeHint q γ₂ z r := by
  have hadd : ((r + z : ZMod q).val) = (r.val + z.val) % q := ZMod.val_add r z
  by_cases h : (decompose q γ₂ r).1 = (decompose q γ₂ (r + z)).1 <;>
    simp [makeHintResidue, makeHint, highBits, ← hadd, decomposeResidue_eq, h]

/-- Native Algorithm 20 hint packing over Boolean hint lists. -/
private def encodeHintBits (s : Level) (h : List (List Bool)) : List Byte :=
  let rows : List (List Byte) := (List.range s.params.k).map fun i =>
    ((List.range s.params.n).filter fun j => (h.getD i []).getD j false).map (Fin.ofNat 256)
  let flat := rows.flatten
  let ends : List Byte := (List.range s.params.k).map fun i =>
    Fin.ofNat 256 (rows.take (i + 1)).flatten.length
  flat ++ List.replicate (hintLimit s - flat.length) 0 ++ ends

private theorem encodeHintBits_eq (s : Level) (h : Fin s.params.k → Fin 256 → Bool) :
    encodeHintBits s (hintVecBits h) = encodeHint h := by
  have hn : s.params.n = 256 := by cases s <;> rfl
  have hrows : ((List.range s.params.k).map fun i =>
      ((List.range s.params.n).filter fun j => ((hintVecBits h).getD i []).getD j false).map
        (Fin.ofNat 256)) = hintRows h := by
    refine List.ext_getElem (by simp only [hintRows, List.length_map, List.length_range,
      List.length_ofFn]) fun i hi _ => ?_
    have hik : i < s.params.k := by simpa only [List.length_map, List.length_range] using hi
    simp only [List.getElem_map, List.getElem_range, hintRows, List.getElem_ofFn]
    have hfilt : ((List.range s.params.n).filter fun j =>
        ((hintVecBits h).getD i []).getD j false).map (Fin.ofNat 256) =
        (List.finRange 256).filter (h ⟨i, hik⟩) := by
      have hr : List.range s.params.n = (List.finRange 256).map Fin.val := by
        refine List.ext_getElem (by simp only [List.length_range, List.length_map,
          List.length_finRange]) fun j hj _ => by
            simp only [List.getElem_range, List.getElem_map, List.getElem_finRange]
            rfl
      rw [hr, List.filter_map, List.map_map]
      have hpred : ((fun j => ((hintVecBits h).getD i []).getD j false) ∘ Fin.val) =
          h ⟨i, hik⟩ := funext fun a => by
        simp only [Function.comp_apply, hintVecBits, List.getD_eq_getElem?_getD,
          List.getElem?_ofFn, hik, a.isLt, ↓reduceDIte, Option.getD_some]
      rw [hpred]
      have hfn : (Fin.ofNat 256 ∘ Fin.val : Fin 256 → Byte) = id := funext fun a => by
        ext; simp only [Function.comp_apply, id_eq, Fin.val_ofNat, Nat.mod_eq_of_lt a.isLt]
      rw [hfn, List.map_id]
    exact hfilt
  unfold encodeHintBits encodeHint
  dsimp only
  rw [hrows]
  congr 1
  refine List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_ofFn])
    fun i hi _ => by
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]

/-- Native signed-coefficient packing (`packSigned`) over residue lists. -/
private def packSignedResidues (q width upper : ℕ) (z : List (List ℕ)) : List Byte :=
  packCoeffsLists width (z.map fun poly => poly.map fun r =>
    ((upper : ℤ) - valMinAbsResidue q r).toNat)

private theorem packSignedResidues_eq {rows : ℕ} (width upper : ℕ) (v : Fin rows → Poly) :
    packSignedResidues 8380417 width upper (polyVecResidues v) = packSigned width upper v := by
  unfold packSignedResidues packSigned
  have hmap : (polyVecResidues v).map (fun poly => poly.map fun r =>
      ((upper : ℤ) - valMinAbsResidue 8380417 r).toNat) =
      List.ofFn fun i => List.ofFn fun j => ((upper : ℤ) - (v i j).valMinAbs).toNat := by
    simp only [polyVecResidues, polyResidues, List.map_ofFn, Function.comp_def,
      valMinAbsResidue_val]
  rw [hmap, packCoeffsLists_eq]

/-- Native public-pair attempt finish: checks `ResponseShort`, `LowBitsShort`, `LowProductShort`,
and `hintWeight ≤ ω`, returning `(HighBits(r), encodeSignature σ)` on success. -/
private def simulateAttemptResidues (s : Level) (A : List (List (List ℕ)))
    (t z : List (List ℕ)) (c : List ℕ) (d : List Byte) :
    Option (List (List ℤ) × List Byte) :=
  if responseShortResidues s.params z then
    let r := verifierCommitmentResidues s.params A t z c
    let lowOk := r.all fun poly => poly.all fun v =>
      decide (|(decomposeResidue s.params.q s.params.γ₂ v).2| <
        (s.params.γ₂ : ℤ) - s.params.β)
    if lowOk then
      let tLow := publicKeyLowPartResidues s.params.q 13 t
      let ct0 := (List.range s.params.k).map fun i =>
        negacyclicMulResidues s.params.n s.params.q c (tLow.getD i [])
      let prodOk := ct0.all fun poly => poly.all fun v =>
        decide (|valMinAbsResidue s.params.q v| < s.params.γ₂)
      let hints := (List.range s.params.k).map fun i =>
        (List.range s.params.n).map fun j =>
          let ct := (ct0.getD i []).getD j 0
          let negCt := (s.params.q - ct % s.params.q) % s.params.q
          let rPlusCt := (((r.getD i []).getD j 0) + ct) % s.params.q
          makeHintResidue s.params.q s.params.γ₂ negCt rPlusCt
      let weight := (hints.map fun poly => (poly.filter id).length).sum
      if prodOk && decide (weight ≤ hintLimit s) then
        let w1 := highBitsVecResidues s.params r
        let sig := d ++ packSignedResidues s.params.q (s.params.γ₁.log2 + 1) s.params.γ₁ z ++
          encodeHintBits s hints
        some (w1, sig)
      else none
    else none
  else none

private theorem simulateAttemptResidues_eq (s : Level) (pk : MLDSA.PublicKey s.params)
    (c : Poly) (d : FixedBytes (digestBytes s)) (z : Fin s.params.ℓ → Poly) :
    simulateAttemptResidues s (List.ofFn fun i => polyVecResidues (pk.A i))
        (polyVecResidues pk.t) (polyVecResidues z) (polyResidues c) d.toList =
      (if ResponseShort s.params z then
        (finishSimulatedAttempt s.params 13 (hintLimit s) pk c z).map fun tr =>
          (intVecLists tr.commitment,
            encodeSignature s ⟨d.toList, tr.signature.z, tr.signature.h⟩)
      else none) := by
  have : NeZero s.params.q := ⟨by cases s <;> decide⟩
  have hq : s.params.q = 8380417 := by cases s <;> rfl
  have hn : s.params.n = 256 := by cases s <;> rfl
  unfold simulateAttemptResidues
  rw [responseShortResidues_eq]
  by_cases hz : ResponseShort s.params z
  · simp only [hz, decide_true, ↓reduceIte]
    rw [verifierCommitmentResidues_eq pk z c]
    set r := verifierCommitment s.params pk z c
    have hlow : ((polyVecResidues r).all fun poly => poly.all fun v =>
        decide (|(decomposeResidue s.params.q s.params.γ₂ v).2| <
          (s.params.γ₂ : ℤ) - s.params.β)) = decide (LowBitsShort s.params r) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      simp only [polyVecResidues, polyResidues, LowBitsShort, lowBits,
        List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
        decide_eq_true_eq, decomposeResidue_eq]
    rw [hlow]
    by_cases hlb : LowBitsShort s.params r
    · simp only [hlb, decide_true, ↓reduceIte]
      rw [publicKeyLowPartResidues_eq s.params 13 pk]
      let ct0_typed : Fin s.params.k → Poly := fun i =>
        negacyclicMul c (publicKeyLowPart s.params 13 pk i)
      have hct0 : ((List.range s.params.k).map fun i =>
          negacyclicMulResidues s.params.n s.params.q (polyResidues c)
            ((polyVecResidues (publicKeyLowPart s.params 13 pk)).getD i [])) =
          polyVecResidues ct0_typed := by
        refine List.ext_getElem (by simp only [polyVecResidues, List.length_map, List.length_range,
          List.length_ofFn]) fun i hi _ => ?_
        have hik : i < s.params.k := by simpa only [List.length_map, List.length_range] using hi
        simp only [List.getElem_map, List.getElem_range]
        have hget : (polyVecResidues (publicKeyLowPart s.params 13 pk)).getD i [] =
            polyResidues (publicKeyLowPart s.params 13 pk ⟨i, hik⟩) := by
          simp only [polyVecResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hik,
            ↓reduceDIte, Option.getD_some]
        rw [hget]
        have hmul := negacyclicMulResidues_ofFn (NeZero.pos s.params.q) c
          (publicKeyLowPart s.params 13 pk ⟨i, hik⟩)
        simpa only [polyVecResidues, polyResidues, List.getElem_ofFn, ct0_typed] using hmul
      rw [hct0]
      have hprod : ((polyVecResidues ct0_typed).all fun poly => poly.all fun v =>
          decide (|valMinAbsResidue s.params.q v| < s.params.γ₂)) =
          decide (LowProductShort s.params ct0_typed) := by
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq]
        simp only [polyVecResidues, polyResidues, LowProductShort,
          List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
          decide_eq_true_eq, valMinAbsResidue_val]
      let h_typed : Fin s.params.k → Fin 256 → Bool := fun i =>
        makeHintVec s.params.q s.params.γ₂ (-ct0_typed i) (r i + ct0_typed i)
      have hhints : ((List.range s.params.k).map fun i =>
          (List.range s.params.n).map fun j =>
            let ct := ((polyVecResidues ct0_typed).getD i []).getD j 0
            let negCt := (s.params.q - ct % s.params.q) % s.params.q
            let rPlusCt := (((polyVecResidues r).getD i []).getD j 0 + ct) % s.params.q
            makeHintResidue s.params.q s.params.γ₂ negCt rPlusCt) =
          hintVecBits h_typed := by
        refine List.ext_getElem (by simp only [hintVecBits, List.length_map, List.length_range,
          List.length_ofFn]) fun i hi _ => ?_
        have hik : i < s.params.k := by simpa only [List.length_map, List.length_range] using hi
        simp only [List.getElem_map, List.getElem_range, hintVecBits, List.getElem_ofFn]
        refine List.ext_getElem (by simp only [List.length_map, List.length_range,
          List.length_ofFn]) fun j hj _ => ?_
        have hjn : j < 256 := by simpa only [List.length_map, List.length_range, hn] using hj
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
          polyVecResidues, polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          hik, hjn, ↓reduceDIte, Option.getD_some, h_typed, makeHintVec, Pi.neg_apply, Pi.add_apply]
        set x : ZMod 8380417 := ct0_typed ⟨i, hik⟩ ⟨j, hjn⟩
        set y : ZMod 8380417 := r ⟨i, hik⟩ ⟨j, hjn⟩
        have hneg : (8380417 - x.val % 8380417) % 8380417 = (-x).val := by
          rw [Nat.mod_eq_of_lt x.val_lt, ZMod.neg_val]
          split_ifs with h0
          · rw [h0]; rfl
          · exact Nat.mod_eq_of_lt (Nat.sub_lt (by decide) (ZMod.val_pos.mpr h0))
        have hadd : (y.val + x.val) % 8380417 = (y + x).val := (ZMod.val_add y x).symm
        simp only [hneg, hadd]
        exact makeHintResidue_val (q := 8380417) (-x) (y + x)
      rw [hprod, hhints]
      have hwt : (((hintVecBits h_typed).map fun poly => (poly.filter id).length).sum) =
          hintWeight s.params h_typed := by
        simp only [hintVecBits, hintWeight, List.map_ofFn, Function.comp_def, List.sum_ofFn,
          ← List.countP_eq_length_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [List.ofFn_eq_map, List.countP_map, ← Fin.countP_eq_countP_map_finRange]
        rfl
      rw [hwt]
      by_cases hok : LowProductShort s.params ct0_typed ∧ hintWeight s.params h_typed ≤ hintLimit s
      · have hfin : finishSimulatedAttempt s.params 13 (hintLimit s) pk c z =
            some ⟨highBitsVec s.params r, ⟨z, h_typed, c⟩⟩ := by
          rw [finishSimulatedAttempt]
          simp only [r, hlb, guard, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
            ↓reduceIte]
          change (if LowProductShort s.params ct0_typed ∧
              hintWeight s.params h_typed ≤ hintLimit s then some () else none).bind _ = _
          rw [ite_eq_left hok, Option.bind_some]
        rw [hfin]
        simp only [hok.1, hok.2, decide_true, Bool.and_self, ↓reduceIte, Option.map_some,
          highBitsVecResidues_eq, packSignedResidues_eq, encodeHintBits_eq, encodeSignature]
      · have hfalse : (decide (LowProductShort s.params ct0_typed) &&
            decide (hintWeight s.params h_typed ≤ hintLimit s)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          exact not_and_or.mp hok
        have hfin : finishSimulatedAttempt s.params 13 (hintLimit s) pk c z = none := by
          rw [finishSimulatedAttempt]
          simp only [r, hlb, guard, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
            ↓reduceIte]
          change (if LowProductShort s.params ct0_typed ∧
              hintWeight s.params h_typed ≤ hintLimit s then some () else none).bind _ = _
          rw [ite_eq_right hok, Option.bind_none]
        rw [hfalse, hfin]
        rfl
    · have hfin : finishSimulatedAttempt s.params 13 (hintLimit s) pk c z = none := by
        rw [finishSimulatedAttempt]
        simp only [r, hlb, guard, ↓reduceIte, Option.bind_eq_bind]
        rfl
      rw [decide_eq_false hlb, hfin]
      rfl
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Computing the public-pair simulated attempt result `(point, signature)` (or `none` on abort)
from `(inp, d, c, z)` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_simulateAttempt (s : Level) {α : Type} {input : α ↪ List Bool}
    {inp : α → PublicPairInput s} {d : α → FixedBytes (digestBytes s)}
    {c : α → Poly} {z : α → Fin s.params.ℓ → Poly}
    (hinp : ComputableInPolyTime inp input (encPublicPairInput s))
    (hd : ComputableInPolyTime d input (encFixedBytes (digestBytes s)))
    (hc : ComputableInPolyTime c input encPoly)
    (hz : ComputableInPolyTime z input (encPolyVec s.params.ℓ)) :
    ComputableInPolyTime
      (fun x => if ResponseShort s.params (z x) then
        (finishSimulatedAttempt s.params 13 (hintLimit s) (inp x).pair (c x) (z x)).map fun tr =>
          (tr.commitment, encodeSignature s ⟨(d x).toList, tr.signature.z, tr.signature.h⟩)
        else none)
      input (encSilentOption (encProd (encIntVec s.params.k) Keccak.encByteStringLE)) := by
  have hpkBits : ComputableInPolyTime (fun x => encodePublicKey (inp x).pair) input encBits :=
    (by realize_ppt : ComputableInPolyTime (fun x => (inp x).pair) input
      (encFullPublicKey s)).of_enc_eq fun _ => rfl
  have hzRes : ComputableInPolyTime (fun x => polyVecResidues (z x)) input encPolyVecResidues :=
    hz.of_enc_eq fun x => (encPolyVec_eq_polyVecResidues (z x)).symm
  have hcRes : ComputableInPolyTime (fun x => polyResidues (c x)) input (encList encNat) :=
    hc.of_enc_eq fun x => (encPoly_eq_polyResidues (c x)).symm
  have hdList : ComputableInPolyTime (fun x => (d x).toList) input Keccak.encByteStringLE :=
    hd.of_enc_eq fun _ => rfl
  have hencHint : ComputableInPolyTime (encodeHintBits s) encCompressedHintVec
      Keccak.encByteStringLE := by
    have hrows : ComputableInPolyTime
        (fun h : List (List Bool) => (List.range s.params.k).map fun i =>
          ((List.range s.params.n).filter fun j => (h.getD i []).getD j false).map (Fin.ofNat 256))
        encCompressedHintVec (encList Keccak.encByteStringLE) := by
      have hrow : ComputableInPolyTime
          (fun p : List (List Bool) × ℕ =>
            ((List.range s.params.n).filter fun j => (p.1.getD p.2 []).getD j false).map
              (Fin.ofNat 256))
          (encProd encCompressedHintVec encUnary) Keccak.encByteStringLE := by
        have hfilt : ComputableInPolyTime
            (fun p : List (List Bool) × ℕ =>
              (List.range s.params.n).filter fun j => (p.1.getD p.2 []).getD j false)
            (encProd encCompressedHintVec encUnary) (encList encUnary) :=
          ComputableInPolyTime.filterWithInput (by realize_ppt) (by realize_ppt)
        exact (ComputableInPolyTime.map (cpt_byteOfNatUnary .id')).comp hfilt
      exact ComputableInPolyTime.mapWithInput (by realize_ppt) hrow
    have hflat : ComputableInPolyTime
        (fun rows : List (List Byte) => rows.flatten)
        (encList Keccak.encByteStringLE) Keccak.encByteStringLE :=
      ComputableInPolyTime.flatten Keccak.encByteLE
    have hends : ComputableInPolyTime
        (fun rows : List (List Byte) => (List.range s.params.k).map fun i =>
          Fin.ofNat 256 (rows.take (i + 1)).flatten.length)
        (encList Keccak.encByteStringLE) Keccak.encByteStringLE := by
      have hlen : ComputableInPolyTime
          (fun p : List (List Byte) × ℕ => Fin.ofNat 256 (p.1.take (p.2 + 1)).flatten.length)
          (encProd (encList Keccak.encByteStringLE) encUnary) Keccak.encByteLE := by
        have htake : ComputableInPolyTime
            (fun p : List (List Byte) × ℕ => (p.1.take (p.2 + 1)).flatten)
            (encProd (encList Keccak.encByteStringLE) encUnary) Keccak.encByteStringLE :=
          hflat.comp (by realize_ppt)
        exact cpt_byteOfNatUnary (by realize_ppt)
      exact ComputableInPolyTime.mapWithInput (by realize_ppt) hlen
    have hpad : ComputableInPolyTime
        (fun flat : List Byte => flat ++ List.replicate (hintLimit s - flat.length) 0)
        Keccak.encByteStringLE Keccak.encByteStringLE := by
      realize_ppt
    unfold encodeHintBits
    exact (ComputableInPolyTime.listAppend Keccak.encByteLE).comp
      ((hpad.comp (hflat.comp hrows)).prod (hends.comp hrows))
  have hpackSig : ComputableInPolyTime
      (packSignedResidues s.params.q (s.params.γ₁.log2 + 1) s.params.γ₁)
      encPolyVecResidues Keccak.encByteStringLE := by
    unfold packSignedResidues
    exact computable_packCoeffsLists (ComputableInPolyTime.const _) (by realize_ppt)
  have hmake : ComputableInPolyTime
      (fun p : ℕ × ℕ => makeHintResidue s.params.q s.params.γ₂ p.1 p.2)
      (encProd encNat encNat) encBool := by
    realize_ppt [makeHintResidue]
  have hlowOk : ComputableInPolyTime
      (fun r : List (List ℕ) => r.all fun poly => poly.all fun v =>
        decide (|(decomposeResidue s.params.q s.params.γ₂ v).2| <
          (s.params.γ₂ : ℤ) - s.params.β))
      encPolyVecResidues encBool := by
    simp only [Int.abs_eq_natAbs]
    polytime
  have hct0Fn : ComputableInPolyTime
      (fun p : List ℕ × List (List ℕ) =>
        (List.range s.params.k).map fun i =>
          negacyclicMulResidues s.params.n s.params.q p.1
            ((publicKeyLowPartResidues s.params.q 13 p.2).getD i []))
      (encProd (encList encNat) encPolyVecResidues) encPolyVecResidues := by
    have _ := Cslib.computableInPolyTime_negacyclicMulResidues
    polytime
  have hprodOk : ComputableInPolyTime
      (fun ct0 : List (List ℕ) => ct0.all fun poly => poly.all fun v =>
        decide (|valMinAbsResidue s.params.q v| < s.params.γ₂))
      encPolyVecResidues encBool := by
    simp only [Int.abs_eq_natAbs]
    polytime
  have hhintsFn : ComputableInPolyTime
      (fun p : List (List ℕ) × List (List ℕ) =>
        (List.range s.params.k).map fun i =>
          (List.range s.params.n).map fun j =>
            let ct := (p.2.getD i []).getD j 0
            let negCt := (s.params.q - ct % s.params.q) % s.params.q
            let rPlusCt := (((p.1.getD i []).getD j 0) + ct) % s.params.q
            makeHintResidue s.params.q s.params.γ₂ negCt rPlusCt)
      (encProd encPolyVecResidues encPolyVecResidues) encCompressedHintVec := by
    let encT := encProd (encProd (encProd encPolyVecResidues encPolyVecResidues) encUnary) encUnary
    have hneg : ComputableInPolyTime
        (fun t : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ =>
          let ct := (t.1.1.2.getD t.1.2 []).getD t.2 0
          (s.params.q - ct % s.params.q) % s.params.q)
        encT encNat := by realize_ppt
    have hrp : ComputableInPolyTime
        (fun t : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ =>
          let ct := (t.1.1.2.getD t.1.2 []).getD t.2 0
          (((t.1.1.1.getD t.1.2 []).getD t.2 0) + ct) % s.params.q)
        encT encNat := by realize_ppt
    have hentry : ComputableInPolyTime
        (fun t : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ =>
          let ct := (t.1.1.2.getD t.1.2 []).getD t.2 0
          let negCt := (s.params.q - ct % s.params.q) % s.params.q
          let rPlusCt := (((t.1.1.1.getD t.1.2 []).getD t.2 0) + ct) % s.params.q
          makeHintResidue s.params.q s.params.γ₂ negCt rPlusCt)
        encT encBool := hmake.comp (hneg.prod hrp)
    have hrow : ComputableInPolyTime
        (fun q : (List (List ℕ) × List (List ℕ)) × ℕ =>
          (List.range s.params.n).map fun j =>
            let ct := (q.1.2.getD q.2 []).getD j 0
            let negCt := (s.params.q - ct % s.params.q) % s.params.q
            let rPlusCt := (((q.1.1.getD q.2 []).getD j 0) + ct) % s.params.q
            makeHintResidue s.params.q s.params.γ₂ negCt rPlusCt)
        (encProd (encProd encPolyVecResidues encPolyVecResidues) encUnary) (encList encBool) :=
      ComputableInPolyTime.mapWithInput (by realize_ppt) hentry
    exact ComputableInPolyTime.mapWithInput (by realize_ppt) hrow
  have hwtFn : ComputableInPolyTime
      (fun hints : List (List Bool) => (hints.map fun poly => (poly.filter id).length).sum)
      encCompressedHintVec encUnary := by
    have hflat : ComputableInPolyTime
        (fun hints : List (List Bool) => (hints.flatten.filter id).length)
        encCompressedHintVec encUnary := by realize_ppt
    exact hflat.of_enc_eq fun hints => congrArg encUnary (by
      simp [List.filter_flatten, List.length_flatten, Function.comp_def])
  let encArgs := encProd encMatrixResidues (encProd encPolyVecResidues
    (encProd encPolyVecResidues (encProd (encList encNat) Keccak.encByteStringLE)))
  have hsimRaw : ComputableInPolyTime
      (fun q : List (List (List ℕ)) × List (List ℕ) × List (List ℕ) × List ℕ × List Byte =>
        simulateAttemptResidues s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      encArgs (encSilentOption (encProd encIntVecLists Keccak.encByteStringLE)) := by
    have hr : ComputableInPolyTime
        (fun q : List (List (List ℕ)) × List (List ℕ) × List (List ℕ) × List ℕ × List Byte =>
          verifierCommitmentResidues s.params q.1 q.2.1 q.2.2.1 q.2.2.2.1)
        encArgs encPolyVecResidues := by realize_ppt
    have hct0 := hct0Fn.comp
      ((by realize_ppt : ComputableInPolyTime
          (fun q : List (List (List ℕ)) × List (List ℕ) × List (List ℕ) × List ℕ × List Byte =>
            q.2.2.2.1) encArgs (encList encNat)).prod
        (by realize_ppt : ComputableInPolyTime
          (fun q : List (List (List ℕ)) × List (List ℕ) × List (List ℕ) × List ℕ × List Byte =>
            q.2.1) encArgs encPolyVecResidues))
    have hhints := hhintsFn.comp (hr.prod hct0)
    have hlow := hlowOk.comp hr
    have hprod := hprodOk.comp hct0
    have hwt := hwtFn.comp hhints
    have hcond : ComputableInPolyTime
        (fun q : List (List (List ℕ)) × List (List ℕ) × List (List ℕ) × List ℕ × List Byte =>
          responseShortResidues s.params q.2.2.1)
        encArgs encBool := by realize_ppt
    have hwtLe := (by realize_ppt : ComputableInPolyTime
      (fun n : ℕ => decide (n ≤ hintLimit s)) encUnary encBool).comp hwt
    have hcond2 := ComputableInPolyTime.bool_and.comp (hprod.prod hwtLe)
    have hw1 := computableInPolyTime_highBitsVecResidues
      (ComputableInPolyTime.const s.params) hr
    have hd : ComputableInPolyTime
        (fun q : List (List (List ℕ)) × List (List ℕ) × List (List ℕ) × List ℕ × List Byte =>
          q.2.2.2.2)
        encArgs Keccak.encByteStringLE := by realize_ppt
    have hzArg : ComputableInPolyTime
        (fun q : List (List (List ℕ)) × List (List ℕ) × List (List ℕ) × List ℕ × List Byte =>
          q.2.2.1)
        encArgs encPolyVecResidues := by realize_ppt
    have hsigBytes := (ComputableInPolyTime.listAppend Keccak.encByteLE).comp
      (((ComputableInPolyTime.listAppend Keccak.encByteLE).comp
        (hd.prod (hpackSig.comp hzArg))).prod (hencHint.comp hhints))
    have hpair := (ComputableInPolyTime.optionSome _).comp (hw1.prod hsigBytes)
    unfold simulateAttemptResidues
    exact ComputableInPolyTime.ite hcond
      (ComputableInPolyTime.ite hlow
        (ComputableInPolyTime.ite hcond2 hpair (ComputableInPolyTime.const none))
        (ComputableInPolyTime.const none))
      (ComputableInPolyTime.const none)
  have hA : ComputableInPolyTime
      (fun x => (sampleKeyResidues s.params (encodePublicKey (inp x).pair)).1)
      input encMatrixResidues := by realize_ppt
  have ht : ComputableInPolyTime
      (fun x => (sampleKeyResidues s.params (encodePublicKey (inp x).pair)).2)
      input encPolyVecResidues := by realize_ppt
  have hsim := hsimRaw.comp (hA.prod (ht.prod (hzRes.prod (hcRes.prod hdList))))
  exact hsim.of_enc_eq fun x => by
    have : NeZero s.params.q := ⟨by cases s <;> decide⟩
    dsimp only [Function.comp_apply]
    rw [sampleKeyResidues_encodePublicKey, simulateAttemptResidues_eq]
    by_cases hshort : ResponseShort s.params (z x)
    · simp only [hshort, ↓reduceIte]
      cases h : finishSimulatedAttempt s.params 13 (hintLimit s) (inp x).pair (c x) (z x) with
      | none => rfl
      | some tr =>
        simp only [Option.map_some, encSilentOption_some, encProd_apply, encIntVec_eq_intVecLists]
    · simp only [hshort, ↓reduceIte, encSilentOption_none]

/-! ### Algorithm 27 (`sigDecode`) and self-target witness extraction (`extractFull`) -/

/-- Native validity check for one packed Algorithm 21 hint row `[prev, cur)`. -/
private def unpackHintRowOk (ω : ℕ) (bytes : List Byte) (prev cur : ℕ) : Bool :=
  let row := (bytes.drop prev).take (cur - prev)
  decide (prev ≤ cur ∧ cur ≤ ω) &&
    ((List.range row.length).all fun a =>
      (List.range row.length).all fun b =>
        if a < b then decide ((row.getD a 0).val < (row.getD b 0).val) else true)

/-- Native Algorithm 21 hint unpacking returning `Option (List (List Bool))` on raw byte lists. -/
private def unpackHintBits (s : Level) (bytes : List Byte) : Option (List (List Bool)) :=
  if bytes.length != hintLimit s + s.params.k then none
  else
    let ends : List ℕ := 0 :: (List.range s.params.k).map fun i =>
      (bytes.getD (hintLimit s + i) 0).val
    let rowsOk := (List.range s.params.k).all fun i =>
      unpackHintRowOk (hintLimit s) bytes (ends.getD i 0) (ends.getD (i + 1) 0)
    let lastEnd := ends.getD s.params.k 0
    let padOk := ((bytes.take (hintLimit s)).drop lastEnd).all fun b => b == 0
    if rowsOk && padOk then
      some <| (List.range s.params.k).map fun i =>
        let prev := ends.getD i 0
        let cur := ends.getD (i + 1) 0
        let row := (bytes.drop prev).take (cur - prev)
        (List.range s.params.n).map fun j => row.any fun b => b.val == j
    else none

private theorem unpackHintRowOk_eq (ω : ℕ) (bytes : List Byte) (prev cur : ℕ) :
    unpackHintRowOk ω bytes prev cur =
      decide (prev ≤ cur ∧ cur ≤ ω ∧ ((bytes.drop prev).take (cur - prev)).Pairwise (· < ·)) := by
  apply Bool.eq_iff_iff.mpr
  rw [unpackHintRowOk, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  set row := (bytes.drop prev).take (cur - prev)
  rw [List.all_eq_true, List.pairwise_iff_getElem]
  constructor
  · intro h a b ha hb hab
    have h1 := h a (List.mem_range.mpr ha)
    rw [List.all_eq_true] at h1
    have h2 := h1 b (List.mem_range.mpr hb)
    simp only [hab, ↓reduceIte, decide_eq_true_eq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some] at h2
    exact h2
  · intro h a ha
    rw [List.all_eq_true]
    intro b hb
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    split_ifs with hab
    · simp only [decide_eq_true_eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem ha', List.getElem?_eq_getElem hb', Option.getD_some]
      exact h a b ha' hb' hab
    · rfl

private theorem unpackHintBits_eq (s : Level) (bytes : List Byte) :
    unpackHintBits s bytes = (unpackHint s bytes).map hintVecBits := by
  have hn : s.params.n = 256 := by cases s <;> rfl
  let ends : List ℕ := 0 :: (List.range s.params.k).map fun i =>
    (bytes.getD (hintLimit s + i) 0).val
  have hend (i : ℕ) (hi : i ≤ s.params.k) : ends.getD i 0 = hintEnd (hintLimit s) bytes i := by
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < s.params.k := Nat.lt_of_succ_le hi
      simp only [ends, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
        List.getElem?_range hj, Option.map_some, Option.getD_some, hintEnd, List.getElem?_drop]
  have hrow (i : ℕ) (hi : i < s.params.k) :
      (bytes.drop (ends.getD i 0)).take (ends.getD (i + 1) 0 - ends.getD i 0) =
        hintRow (hintLimit s) bytes i := by
    rw [hend i hi.le, hend (i + 1) hi, hintRow]
  have hrowsEq :
      ((List.range s.params.k).all fun i =>
        unpackHintRowOk (hintLimit s) bytes (ends.getD i 0) (ends.getD (i + 1) 0)) =
      ((List.range s.params.k).all fun i =>
        decide (hintEnd (hintLimit s) bytes i ≤ hintEnd (hintLimit s) bytes (i + 1) ∧
          hintEnd (hintLimit s) bytes (i + 1) ≤ hintLimit s ∧
          (hintRow (hintLimit s) bytes i).Pairwise (· < ·))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range]
    refine forall_congr' fun i => imp_congr_right fun hi => ?_
    rw [unpackHintRowOk_eq, hend i hi.le, hend (i + 1) hi, hintRow]
  rw [unpackHintBits, unpackHint]
  change (if (bytes.length != hintLimit s + s.params.k) = true then none
      else if ((List.range s.params.k).all fun i =>
            unpackHintRowOk (hintLimit s) bytes (ends.getD i 0) (ends.getD (i + 1) 0)) &&
          ((bytes.take (hintLimit s)).drop (ends.getD s.params.k 0)).all (fun b => b == 0) then
        some ((List.range s.params.k).map fun i =>
          (List.range s.params.n).map fun j =>
            ((bytes.drop (ends.getD i 0)).take (ends.getD (i + 1) 0 - ends.getD i 0)).any
              fun b => b.val == j)
      else none) = _
  by_cases hlen : bytes.length = hintLimit s + s.params.k
  · rw [hlen, bne_self_eq_false, beq_self_eq_true]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, hrowsEq, hend s.params.k le_rfl]
    split_ifs with hok
    · simp only [Option.map_some, Option.some.injEq]
      refine List.ext_getElem (by simp only [hintVecBits, List.length_map, List.length_range,
        List.length_ofFn]) fun i hi _ => ?_
      have hik : i < s.params.k := by simpa only [List.length_map, List.length_range] using hi
      simp only [List.getElem_map, List.getElem_range, hintVecBits, List.getElem_ofFn, hrow i hik]
      refine List.ext_getElem (by simp only [List.length_map, List.length_range,
        List.length_ofFn]) fun j hj _ => ?_
      have hjn : j < 256 := by simpa only [List.length_map, List.length_range, hn] using hj
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, List.contains_eq_mem]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨b, hb, hbj⟩
        have : b = ⟨j, hjn⟩ := Fin.ext hbj
        exact this ▸ hb
      · intro hm
        exact ⟨⟨j, hjn⟩, hm, rfl⟩
    · simp only [Option.map_none]
  · have hbeq : (bytes.length == hintLimit s + s.params.k) = false := beq_false_of_ne hlen
    have hbne : (bytes.length != hintLimit s + s.params.k) = true := by
      simp only [bne, hbeq, Bool.not_false]
    rw [hbeq, hbne]
    rfl

/-- Native Algorithm 27 signature decoding returning `(digestBytes, zResidues, hintBits)`. -/
private def sigDecodeResidues (s : Level) (bytes : List Byte) :
    Option (List Byte × List (List ℕ) × List (List Bool)) :=
  let width := s.params.γ₁.log2 + 1
  let hintOffset := digestBytes s + 32 * width * s.params.ℓ
  if bytes.length != hintOffset + hintLimit s + s.params.k then none
  else
    match unpackHintBits s (bytes.drop hintOffset) with
    | none => none
    | some hints =>
      let bits := Keccak.bytesToBitsLE (bytes.drop (digestBytes s))
      let z := (List.range s.params.ℓ).map fun i =>
        (List.range s.params.n).map fun j =>
          let u := BitString.lsbValue ((bits.drop (width * (256 * i + j))).take width)
          ((s.params.γ₁ : ℤ) - (u : ℤ)) % (8380417 : ℤ) |>.toNat
      some (bytes.take (digestBytes s), z, hints)

private theorem sigDecodeResidues_eq (s : Level) (bytes : List Byte) :
    sigDecodeResidues s bytes = (sigDecode s bytes).map fun σ =>
      (σ.digest, polyVecResidues σ.z, hintVecBits σ.h) := by
  have hn : s.params.n = 256 := by cases s <;> rfl
  rw [sigDecodeResidues, sigDecode]
  dsimp only
  by_cases hlen : bytes.length =
      digestBytes s + 32 * (s.params.γ₁.log2 + 1) * s.params.ℓ + hintLimit s + s.params.k
  · rw [hlen, bne_self_eq_false, beq_self_eq_true]
    simp only [Bool.false_eq_true, ↓reduceIte, guard, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, unpackHintBits_eq]
    cases hu : unpackHint s (bytes.drop
        (digestBytes s + 32 * (s.params.γ₁.log2 + 1) * s.params.ℓ)) with
    | none => simp only [Option.map_none, Option.bind_none]
    | some hints =>
      simp only [Option.map_some, Option.bind_some, Option.some.injEq,
        Prod.mk.injEq, true_and, and_true]
      refine List.ext_getElem (by simp only [polyVecResidues, List.length_map, List.length_range,
        List.length_ofFn]) fun i hi _ => ?_
      have hil : i < s.params.ℓ := by simpa only [List.length_map, List.length_range] using hi
      simp only [List.getElem_map, List.getElem_range, polyVecResidues, List.getElem_ofFn]
      refine List.ext_getElem (by simp only [polyResidues, List.length_map, List.length_range,
        List.length_ofFn]) fun j hj _ => ?_
      have hjn : j < 256 := by simpa only [List.length_map, List.length_range, hn] using hj
      simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn,
        Vector.getElem_ofFn, unpackCoeff]
      simpa only [Int.cast_sub, Int.cast_natCast, Nat.cast_ofNat] using
        (ZMod.toNat_emod_eq_val (m := 8380417) ((s.params.γ₁ : ℤ) -
          (BitString.lsbValue (((Keccak.bytesToBitsLE (bytes.drop (digestBytes s))).drop
            ((s.params.γ₁.log2 + 1) * (256 * i + j))).take (s.params.γ₁.log2 + 1)) : ℤ)))
  · have hbeq : (bytes.length ==
        digestBytes s + 32 * (s.params.γ₁.log2 + 1) * s.params.ℓ + hintLimit s + s.params.k) =
        false := beq_false_of_ne hlen
    have hbne : (bytes.length !=
        digestBytes s + 32 * (s.params.γ₁.log2 + 1) * s.params.ℓ + hintLimit s + s.params.k) =
        true := by simp only [bne, hbeq, Bool.not_false]
    rw [hbeq, hbne]
    simp only [↓reduceIte, guard, Bool.false_eq_true, Option.bind_eq_bind]
    rfl

/-- Pure classical extraction `extractFull` given the two base-SHAKE256 oracle replies:
`repBytes = H.h256.read (representativeInput tr (formattedMessage f)) 64` and
`ballBytes = H.h256.readBytes (f.signature.take (digestBytes s)) 221`. -/
@[expose] def extractFullFromReads (s : Level) (inp : PublicPairInput s) (f : Forgery)
    (repBytes ballBytes : List Byte) : Option (SelfTargetCandidate s.params) := do
  let σ ← sigDecode s f.signature
  let c ← sampleInBallBytes s ballBytes
  return candidate s inp.pair (Keccak.bytesToBitsLE repBytes) σ c

/-- When supplied the genuine `H.h256` reads for `f`, `extractFullFromReads` equals
`H.extractFull s inp.rho inp.pair.A inp.pair.t f`. -/
theorem extractFullFromReads_eq (s : Level) (H : Xofs) (inp : PublicPairInput s) (f : Forgery) :
    let pk := encodePublic s inp.rho.toList inp.pair.t
    let tr := H.h256.readBytes pk 64
    extractFullFromReads s inp f
      (H.h256.read (representativeInput tr (formattedMessage f)) 64)
      (H.h256.readBytes (f.signature.take (digestBytes s)) 221) =
      H.extractFull s inp.rho inp.pair.A inp.pair.t f := by
  unfold extractFullFromReads Xofs.extractFull Xofs.sampleInBall Xofs.messageRepresentative
    Xofs.representativeFromTr
  cases hs : sigDecode s f.signature with
  | none => rfl
  | some σ =>
    have hdig : f.signature.take (digestBytes s) = σ.digest := digest_of_sigDecode hs
    simp [hdig]

/-- Computing `extractFullFromReads` from `(inp, f, repBytes, ballBytes)` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_extractFullFromReads (s : Level) {α : Type} {input : α ↪ List Bool}
    {inp : α → PublicPairInput s} {f : α → Forgery} {repBytes ballBytes : α → List Byte}
    (hinp : ComputableInPolyTime inp input (encPublicPairInput s))
    (hf : ComputableInPolyTime f input encForgery)
    (hrep : ComputableInPolyTime repBytes input Keccak.encByteStringLE)
    (hball : ComputableInPolyTime ballBytes input Keccak.encByteStringLE) :
    ComputableInPolyTime (fun x => extractFullFromReads s (inp x) (f x) (repBytes x) (ballBytes x))
      input (encSelfTargetCandidateOption s) := by
  have hunpack : ComputableInPolyTime (unpackHintBits s) Keccak.encByteStringLE
      (encSilentOption encCompressedHintVec) := by
    let endsFn (bytes : List Byte) : List ℕ :=
      0 :: (List.range s.params.k).map fun i => (bytes.getD (hintLimit s + i) 0).val
    have hends : ComputableInPolyTime endsFn Keccak.encByteStringLE (encList encUnary) := by
      realize_ppt
    have hrowOkFn : ComputableInPolyTime
        (fun p : (List Byte × ℕ) × ℕ => unpackHintRowOk (hintLimit s) p.1.1 p.1.2 p.2)
        (encProd (encProd Keccak.encByteStringLE encUnary) encUnary) encBool := by
      have hpairOk : ComputableInPolyTime
          (fun row : List Byte =>
            (List.range row.length).all fun a =>
              (List.range row.length).all fun b =>
                if a < b then decide ((row.getD a 0).val < (row.getD b 0).val) else true)
          Keccak.encByteStringLE encBool := by
        polytime
      have hslice : ComputableInPolyTime
          (fun p : (List Byte × ℕ) × ℕ => (p.1.1.drop p.1.2).take (p.2 - p.1.2))
          (encProd (encProd Keccak.encByteStringLE encUnary) encUnary) Keccak.encByteStringLE := by
        realize_ppt
      have hle : ComputableInPolyTime
          (fun p : (List Byte × ℕ) × ℕ => decide (p.1.2 ≤ p.2 ∧ p.2 ≤ hintLimit s))
          (encProd (encProd Keccak.encByteStringLE encUnary) encUnary) encBool := by
        realize_ppt
      unfold unpackHintRowOk
      exact ComputableInPolyTime.bool_and.comp (hle.prod (hpairOk.comp hslice))
    have hrowsOk : ComputableInPolyTime
        (fun bytes : List Byte => (List.range s.params.k).all fun i =>
          unpackHintRowOk (hintLimit s) bytes ((endsFn bytes).getD i 0)
            ((endsFn bytes).getD (i + 1) 0))
        Keccak.encByteStringLE encBool := by
      have hstep : ComputableInPolyTime
          (fun p : List Byte × ℕ =>
            unpackHintRowOk (hintLimit s) p.1 ((endsFn p.1).getD p.2 0)
              ((endsFn p.1).getD (p.2 + 1) 0))
          (encProd Keccak.encByteStringLE encUnary) encBool :=
        hrowOkFn.comp (((ComputableInPolyTime.fst _ _).prod (by realize_ppt)).prod (by realize_ppt))
      exact ComputableInPolyTime.allWithInput (by realize_ppt) hstep
    have hpadOk : ComputableInPolyTime
        (fun bytes : List Byte =>
          ((bytes.take (hintLimit s)).drop ((endsFn bytes).getD s.params.k 0)).all fun b =>
            b == 0)
        Keccak.encByteStringLE encBool := by
      realize_ppt
    have hout : ComputableInPolyTime
        (fun bytes : List Byte => some <| (List.range s.params.k).map fun i =>
          let prev := (endsFn bytes).getD i 0
          let cur := (endsFn bytes).getD (i + 1) 0
          let row := (bytes.drop prev).take (cur - prev)
          (List.range s.params.n).map fun j => row.any fun b => b.val == j)
        Keccak.encByteStringLE (encSilentOption encCompressedHintVec) := by
      have hrowBits : ComputableInPolyTime
          (fun row : List Byte => (List.range s.params.n).map fun j => row.any fun b => b.val == j)
          Keccak.encByteStringLE (encList encBool) := by
        polytime
      have hslice : ComputableInPolyTime
          (fun p : List Byte × ℕ =>
            (p.1.drop ((endsFn p.1).getD p.2 0)).take
              ((endsFn p.1).getD (p.2 + 1) 0 - (endsFn p.1).getD p.2 0))
          (encProd Keccak.encByteStringLE encUnary) Keccak.encByteStringLE := by
        realize_ppt
      exact (ComputableInPolyTime.optionSome _).comp
        (ComputableInPolyTime.mapWithInput (by realize_ppt) (hrowBits.comp hslice))
    have hlenCond : ComputableInPolyTime
        (fun bytes : List Byte => bytes.length != hintLimit s + s.params.k)
        Keccak.encByteStringLE encBool := by realize_ppt
    unfold unpackHintBits
    exact ComputableInPolyTime.ite hlenCond (ComputableInPolyTime.const none)
      (ComputableInPolyTime.ite (ComputableInPolyTime.bool_and.comp (hrowsOk.prod hpadOk))
        hout (ComputableInPolyTime.const none))
  let encSigRes := encProd Keccak.encByteStringLE (encProd encPolyVecResidues encCompressedHintVec)
  have hsigDec : ComputableInPolyTime (sigDecodeResidues s) Keccak.encByteStringLE
      (encSilentOption encSigRes) := by
    let width := s.params.γ₁.log2 + 1
    let hintOffset := digestBytes s + 32 * width * s.params.ℓ
    have hzDec : ComputableInPolyTime
        (fun bytes : List Byte =>
          let bits := Keccak.bytesToBitsLE (bytes.drop (digestBytes s))
          (List.range s.params.ℓ).map fun i =>
            (List.range s.params.n).map fun j =>
              let u := BitString.lsbValue ((bits.drop (width * (256 * i + j))).take width)
              ((s.params.γ₁ : ℤ) - (u : ℤ)) % (8380417 : ℤ) |>.toNat)
        Keccak.encByteStringLE encPolyVecResidues := by
      have hbits : ComputableInPolyTime
          (fun bytes : List Byte => Keccak.bytesToBitsLE (bytes.drop (digestBytes s)))
          Keccak.encByteStringLE encBits := by realize_ppt
      have hfromBits : ComputableInPolyTime
          (fun bits : List Bool =>
            (List.range s.params.ℓ).map fun i =>
              (List.range s.params.n).map fun j =>
                let u := BitString.lsbValue ((bits.drop (width * (256 * i + j))).take width)
                ((s.params.γ₁ : ℤ) - (u : ℤ)) % (8380417 : ℤ) |>.toNat)
          encBits encPolyVecResidues := by polytime
      exact hfromBits.comp hbits
    have hdropHints : ComputableInPolyTime
        (fun bytes : List Byte => unpackHintBits s (bytes.drop hintOffset))
        Keccak.encByteStringLE (encSilentOption encCompressedHintVec) :=
      hunpack.comp (by realize_ppt)
    have hbody : ComputableInPolyTime
        (fun bytes : List Byte =>
          (unpackHintBits s (bytes.drop hintOffset)).elim none fun hints =>
            some (bytes.take (digestBytes s),
              ((List.range s.params.ℓ).map fun i =>
                (List.range s.params.n).map fun j =>
                  let bits := Keccak.bytesToBitsLE (bytes.drop (digestBytes s))
                  let u := BitString.lsbValue ((bits.drop (width * (256 * i + j))).take width)
                  ((s.params.γ₁ : ℤ) - (u : ℤ)) % (8380417 : ℤ) |>.toNat),
              hints))
        Keccak.encByteStringLE (encSilentOption encSigRes) := by
      refine hdropHints.optionElimWithInput (ComputableInPolyTime.const none) ?_
      exact (ComputableInPolyTime.optionSome encSigRes).comp
        ((by realize_ppt : ComputableInPolyTime
            (fun p : List Byte × List (List Bool) => p.1.take (digestBytes s))
            (encProd Keccak.encByteStringLE encCompressedHintVec) Keccak.encByteStringLE).prod
          ((hzDec.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
    have hcond : ComputableInPolyTime
        (fun bytes : List Byte => bytes.length != hintOffset + hintLimit s + s.params.k)
        Keccak.encByteStringLE encBool := by realize_ppt
    refine (ComputableInPolyTime.ite hcond (ComputableInPolyTime.const none) hbody).of_enc_eq
      fun bytes => ?_
    unfold sigDecodeResidues
    dsimp only [width, hintOffset]
    split_ifs
    · rfl
    · cases unpackHintBits s
          (bytes.drop (digestBytes s + 32 * (s.params.γ₁.log2 + 1) * s.params.ℓ)) <;>
        rfl
  have hsig : ComputableInPolyTime (fun x => sigDecodeResidues s (f x).signature) input
      (encSilentOption encSigRes) :=
    hsigDec.comp (by realize_ppt)
  have hc : ComputableInPolyTime (fun x => sampleInBallBytes s (ballBytes x)) input
      (encSilentOption encPoly) := computableInPolyTime_sampleInBallBytes s hball
  have hcRes : ComputableInPolyTime
      (fun x => (sampleInBallBytes s (ballBytes x)).map polyResidues) input
      (encSilentOption (encList encNat)) :=
    hc.of_enc_eq fun x => by
      cases h : sampleInBallBytes s (ballBytes x) with
      | none => rfl
      | some c => simp only [Option.map_some, encSilentOption_some, encPoly_eq_polyResidues]
  have hμ : ComputableInPolyTime (fun x => Keccak.bytesToBitsLE (repBytes x)) input encBits :=
    computableInPolyTime_bytesToBitsLE hrep
  have hpkBits : ComputableInPolyTime (fun x => encodePublicKey (inp x).pair) input encBits :=
    (by realize_ppt : ComputableInPolyTime (fun x => (inp x).pair) input
      (encFullPublicKey s)).of_enc_eq fun _ => rfl
  have hword : ComputableInPolyTime
      (fun x =>
        (sigDecodeResidues s (f x).signature).elim none fun sr =>
          ((sampleInBallBytes s (ballBytes x)).map polyResidues).elim none fun c =>
            let (A, t) := sampleKeyResidues s.params (encodePublicKey (inp x).pair)
            some (ofCompressedForgeryWord s.params 13 A t
              ⟨Keccak.bytesToBitsLE (repBytes x), sr.2.1, sr.2.2, c⟩))
      input (encSilentOption encBits) := by
    refine hsig.optionElimWithInput (ComputableInPolyTime.const none) ?_
    refine (hcRes.comp (ComputableInPolyTime.fst' .id')).optionElimWithInput
      (ComputableInPolyTime.const none) ?_
    have _ := hμ
    have _ := hpkBits
    realize_ppt
  exact hword.of_enc_eq fun x => by
    have : NeZero s.params.q := ⟨by cases s <;> decide⟩
    rw [sigDecodeResidues_eq]
    unfold extractFullFromReads
    cases hs : sigDecode s (f x).signature with
    | none => rfl
    | some σ =>
      cases hcb : sampleInBallBytes s (ballBytes x) with
      | none => rfl
      | some c =>
        simp only [Option.map_some, Option.elim_some, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, encSilentOption_some, encSelfTargetCandidate,
          Function.Embedding.coeFn_mk, candidate, sampleKeyResidues_encodePublicKey, encBits_apply]
        congr 1
        exact (ofCompressedForgeryWord_eq s.params 13 (inp x).pair
          (Keccak.bytesToBitsLE (repBytes x)) ⟨σ.z, σ.h, c⟩).symm

end Cslib.Crypto.MLDSA.FIPS204
