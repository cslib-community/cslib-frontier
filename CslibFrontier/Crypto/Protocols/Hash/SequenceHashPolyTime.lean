/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Fin
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Crypto.Protocols.Hash.HashThenPRFWord
public import CslibFrontier.Crypto.Protocols.Hash.SequenceHash
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime

/-!
# Canonical Encodings and Polynomial-Time Certificates for `SequenceHash` and `SequenceMAC`

Canonical `dec_structure` encodings, total polynomial-time `Decoder`s, strict `PartialDecoder`s,
and uniform `ComputableInPolyTime` certificates for `SequenceHash`/`SequenceMAC` framing, outer
hash body computation (`outerBody`), and deterministic collision extraction
(`extractSequenceCollision`) from `SequenceHash`.

## References

* [O. Wright, S. Arciszewski, *SequenceHash and SequenceMAC*, v1.0.0][C2SPSequenceHash].
-/

public section

namespace Cslib.Crypto.Protocols.Hash.SequenceHash

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Hash Turing.MultiTapeTM

/-! ### Domain query records and strict canonical encodings -/

/-- A full structured input `(key, custom, indicator, items)` to `SequenceFunction`. -/
structure SequenceInput where
  /-- Key byte string (empty for `SequenceHash`, at least 32 bytes for `SequenceMAC`). -/
  key : List Byte
  /-- Customization string `S`. -/
  custom : List Byte
  /-- Function indicator (`seqMAC` or `seqHash`). -/
  indicator : FunctionIndicator
  /-- Sequence of message items `M_1, ..., M_n`. -/
  items : List (List Byte)
  deriving DecidableEq

/-- A structured `(custom, items)` pair for fixed-key `SequenceHash` or `SequenceMAC` queries. -/
structure CustomItems where
  /-- Customization string `S`. -/
  custom : List Byte
  /-- Sequence of message items `M_1, ..., M_n`. -/
  items : List (List Byte)
  deriving DecidableEq

/-- Constructive unary-rank encoding of a single byte (`Fin 256`). -/
abbrev encByte : Byte ↪ List Bool := encFinEnum Byte
/-- Framed list encoding of a byte string `List Byte`. -/
abbrev encBytes : List Byte ↪ List Bool := encList encByte
/-- Framed list encoding of an item sequence `List (List Byte)`. -/
abbrev encByteList : List (List Byte) ↪ List Bool := encList encBytes

/-- One-bit equivalence for `FunctionIndicator` (`seqMAC ↦ false`, `seqHash ↦ true`). -/
@[expose] def indicatorEquivBool : FunctionIndicator ≃ Bool where
  toFun | .seqMAC => false | .seqHash => true
  invFun | false => .seqMAC | true => .seqHash
  left_inv x := by cases x <;> rfl
  right_inv b := by cases b <;> rfl

/-- Canonical one-bit encoding of `FunctionIndicator`. -/
abbrev encIndicator : FunctionIndicator ↪ List Bool :=
  indicatorEquivBool.toEmbedding.trans encBool

/-- Total polynomial-time decoder for a single byte. -/
@[expose] def decByte : Decoder encByte where
  decode w := ⟨w.length % 256, Nat.mod_lt _ (by decide)⟩
  decode_enc b := by
    simp only [encByte, encFinEnum_fin_apply, encUnary_apply, List.length_replicate,
      Nat.mod_eq_of_lt b.isLt, Fin.eta]
  computable :=
    ((ComputableInPolyTime.unary_finMod (by decide : 0 < 256) encByte).comp
      ComputableInPolyTime.length_bits).exists_degree

/-- Total polynomial-time decoder for `List Byte`. -/
@[expose] def decBytes : Decoder encBytes := decByte.list
/-- Total polynomial-time decoder for `List (List Byte)`. -/
@[expose] def decByteList : Decoder encByteList := decBytes.list
/-- Total polynomial-time decoder for `FunctionIndicator`. -/
@[expose] def decIndicator : Decoder encIndicator := Decoder.bool.mapEquiv indicatorEquivBool
/-- Strict canonical partial decoder for `List Byte`. -/
@[expose] def partialDecBytes : PartialDecoder encBytes := PartialDecoder.ofDecoder decBytes

/-- Structure encoding and total decoder for `SequenceInput`. -/
dec_structure encSequenceInput decSequenceInput : SequenceInput where
  key : decBytes, custom : decBytes, indicator : decIndicator, items : decByteList

/-- Strict canonical partial decoder for `SequenceInput`. -/
@[expose] def partialDecSequenceInput : PartialDecoder encSequenceInput :=
  PartialDecoder.ofDecoder decSequenceInput

/-- Structure encoding and total decoder for `CustomItems`. -/
dec_structure encCustomItems decCustomItems : CustomItems where
  custom : decBytes, items : decByteList

/-- Strict canonical partial decoder for `CustomItems`. -/
@[expose] def partialDecCustomItems : PartialDecoder encCustomItems :=
  PartialDecoder.ofDecoder decCustomItems

/-- Encoding of `(n, param)` with unary `n`. -/
abbrev encParamWith {Param : Type} (encParam : Param ↪ List Bool) : ℕ × Param ↪ List Bool :=
  encProd encUnary encParam
/-- Encoding of `(param, bytes)`. -/
abbrev encParamBytes {Param : Type} (encParam : Param ↪ List Bool) :
    Param × List Byte ↪ List Bool := encProd encParam encBytes
/-- Encoding of `(param, input)`. -/
abbrev encParamSeqInput {Param : Type} (encParam : Param ↪ List Bool) :
    Param × SequenceInput ↪ List Bool := encProd encParam encSequenceInput
/-- Encoding of `(param, input₁, input₂)`. -/
abbrev encParamSeqPair {Param : Type} (encParam : Param ↪ List Bool) :
    Param × SequenceInput × SequenceInput ↪ List Bool :=
  encProd encParam (encProd encSequenceInput encSequenceInput)

/-- Outer hash suffix shared by `outerInput` (prepended with `K_O`) and `sequenceMACOuterBody`. -/
@[expose] def outerBody (H : HashSpec) (q : SequenceInput) : Option (List Byte) := do
  let hdrO ← headerO H.blockSize q.indicator q.custom q.key
  let nBytes ← i2osp 16 q.items.length
  let lBytes ← i2osp 16 H.digestLen
  let inner ← innerInput H q.key q.indicator q.items
  return hdrO ++ deriveBlock H.hash H.blockSize 0x00 q.custom ++ nBytes ++ lBytes ++ H.hash inner

/-- `outerInput` prepends `deriveBlock H.hash H.blockSize 0xaa q.key` to `outerBody H q`. -/
theorem outerInput_eq_map_outerBody (H : HashSpec) (q : SequenceInput) :
    outerInput H q.key q.custom q.indicator q.items =
      (outerBody H q).map (deriveBlock H.hash H.blockSize 0xaa q.key ++ ·) := by
  simp only [outerInput, outerBody, Bind.bind, Option.bind, Pure.pure]
  cases headerO H.blockSize q.indicator q.custom q.key <;> [rfl;
    cases i2osp 16 q.items.length <;> [rfl;
      cases i2osp 16 H.digestLen <;> [rfl;
        cases innerInput H q.key q.indicator q.items <;> simp [List.append_assoc]]]]

/-! ### Polynomial-time certificates for `SequenceHash` primitives -/

private theorem computableInPolyTime_i2osp :
    ∀ k : ℕ, ComputableInPolyTime (i2osp k) encUnary (encSilentOption encBytes)
  | 0 =>
    (ComputableInPolyTime.ite_decide (encB := encSilentOption encBytes)
      (by polytime : ComputableInPolyTime (fun n : ℕ => decide (n = 0)) encUnary encBool)
      (.const (some ([] : List Byte))) (.const none)).of_enc_eq fun _ => rfl
  | k + 1 => by
    have hhead : ComputableInPolyTime
        (fun n : ℕ => (⟨n / 256 ^ k % 256, Nat.mod_lt _ (by decide)⟩ : Byte)) encUnary encByte :=
      (ComputableInPolyTime.unary_finMod (by decide : 0 < 256) encByte).comp
        (ComputableInPolyTime.unary_div' .id' (.const _))
    have hrec : ComputableInPolyTime (fun n : ℕ => i2osp k (n % 256 ^ k))
        encUnary (encSilentOption encBytes) :=
      (computableInPolyTime_i2osp k).comp (ComputableInPolyTime.unary_mod' .id' (.const (256 ^ k)))
    have hcons := (ComputableInPolyTime.optionSome encBytes).comp
      ((ComputableInPolyTime.cons encByte).comp ((hhead.comp (.fst _ _)).prod (.snd _ _)))
    have hmap : ComputableInPolyTime (fun n : ℕ =>
        (i2osp k (n % 256 ^ k)).map (⟨n / 256 ^ k % 256, Nat.mod_lt _ (by decide)⟩ :: ·))
        encUnary (encSilentOption encBytes) :=
      (hrec.optionElimWithInput (.const none) hcons).of_enc_eq fun n => by
        cases i2osp k (n % 256 ^ k) <;> rfl
    exact (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.binary_lt' ComputableInPolyTime.unary_to_binary (.const _))
      hmap (.const none)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computableInPolyTime_encodeLSBF :
    ComputableInPolyTime encodeLSBF encUnary (encSilentOption encBytes) := by
  have _ := computableInPolyTime_i2osp 16
  unfold encodeLSBF Option.map
  option_match_to_elim
  polytime

@[local fun_prop]
private theorem computableInPolyTime_pad :
    ComputableInPolyTime (fun p : ℕ × List Byte => pad p.1 p.2)
      (encProd encUnary encBytes) encBytes := by
  have _ : ComputableInPolyTime (fun p : ℕ × List Byte => p.2.length % p.1)
      (encProd encUnary encBytes) encUnary :=
    ComputableInPolyTime.unary_mod' (by polytime) (.fst _ _)
  have _ : ComputableInPolyTime (fun p : ℕ × List Byte => List.replicate p.1 (0 : Byte))
      (encProd encUnary encBytes) encBytes :=
    ComputableInPolyTime.replicate (.fst _ _) (.const (0 : Byte))
  have _ : ComputableInPolyTime
      (fun p : ℕ × List Byte => List.replicate (p.1 - p.2.length % p.1) (0 : Byte))
      (encProd encUnary encBytes) encBytes :=
    ComputableInPolyTime.replicate (by polytime) (.const (0 : Byte))
  unfold pad
  polytime

@[local fun_prop]
private theorem computableInPolyTime_encodeItem :
    ComputableInPolyTime encodeItem encBytes (encSilentOption encBytes) := by
  unfold encodeItem Option.map
  option_match_to_elim
  polytime

private theorem encodeItems_eq_foldl (items : List (List Byte)) :
    encodeItems items = items.foldl (fun acc m =>
      acc.elim none fun p => (encodeItem m).elim none fun em => some (p ++ em)) (some []) := by
  suffices ∀ pref : Option (List Byte),
      items.foldl (fun acc m =>
        acc.elim none fun p => (encodeItem m).elim none fun em => some (p ++ em)) pref =
      pref.elim none fun p => (encodeItems items).map (p ++ ·) by
    simpa only [Option.elim_some, List.nil_append, Option.map_id'] using (this (some [])).symm
  induction items with
  | nil => intro pref; cases pref <;> simp [encodeItems]
  | cons m ms ih =>
    intro pref
    simp only [List.foldl_cons, ih, encodeItems]
    cases pref with
    | none => rfl
    | some p => cases encodeItem m with
      | none => rfl
      | some em => cases encodeItems ms <;> simp [List.append_assoc]

@[local fun_prop]
private theorem computableInPolyTime_encodeItems :
    ComputableInPolyTime encodeItems encByteList (encSilentOption encBytes) := by
  let step : Unit → Option (List Byte) → List Byte → Option (List Byte) :=
    fun _ acc m => acc.elim none fun p => (encodeItem m).elim none fun em => some (p ++ em)
  have hstep : ComputableInPolyTime (fun p : (Unit × Option (List Byte)) × List Byte =>
      step p.1.1 p.1.2 p.2)
      (encProd (encProd encUnit (encSilentOption encBytes)) encBytes)
      (encSilentOption encBytes) := by
    dsimp only [step]
    polytime
  have hfold : ComputableInPolyTime (fun xs : List (List Byte) => xs.foldl (step ()) (some []))
      encByteList (encSilentOption encBytes) := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encBytes) (encL := encByteList) (encP := encUnit) (encB := encSilentOption encBytes)
      (.const ()) .id' (.const (some [])) hstep
      (growth := fun xs => 513 * ((encByteList xs).length + 16) + 2) (by growth_poly) ?_
    intro xs acc m hm
    cases acc with
    | none => simp [step]
    | some p =>
      cases hem : encodeItem m with
      | none => simp [step, hem]
      | some em =>
        simp only [step, hem, Option.elim_some, encSilentOption_some, List.length_cons]
        obtain ⟨lm, hlm, rfl⟩ := Option.map_eq_some_iff.mp hem
        have hlen_b (b : Byte) : (encByte b).length ≤ 256 := by
          have h := length_encFinEnum_lt b
          simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h
          exact Nat.le_of_lt h
        have hlen_bs (bs : List Byte) : (encBytes bs).length ≤ 513 * bs.length := by
          simpa only [mul_comm] using length_encList_le_mul encByte le_rfl (fun b _ => hlen_b b)
        have hmle : m.length ≤ (encByteList xs).length :=
          (length_le_length_encList encByte m).trans (length_mem_le_length_encList encBytes hm)
        have hmlm : (encBytes (m ++ lm)).length ≤ 513 * (m.length + 16) := by
          simpa only [List.length_append, encodeLSBF_length hlm] using hlen_bs (m ++ lm)
        have happ : (encBytes (p ++ (m ++ lm))).length =
            (encBytes p).length + (encBytes (m ++ lm)).length := by
          simp only [encBytes, encList_append, List.length_append]
        have := Nat.mul_le_mul_left 513 (Nat.add_le_add_right hmle 16)
        omega
  exact hfold.of_enc_eq fun xs => congrArg (encSilentOption encBytes) (encodeItems_eq_foldl xs)

private theorem computableInPolyTime_code :
    ComputableInPolyTime FunctionIndicator.code encIndicator encUnary := by
  have : Finite FunctionIndicator := Finite.of_equiv Bool indicatorEquivBool.symm
  exact ComputableInPolyTime.of_finite _

section PolyTimeHelpers

variable {Param : Type} {encParam : Param ↪ List Bool} {H : Param → HashSpec}
  (hBlock : ComputableInPolyTime (fun d => (H d).blockSize) encParam encUnary)
  (hHash : ComputableInPolyTime (fun p : Param × List Byte => (H p.1).hash p.2)
    (encParamBytes encParam) encBytes)
include hBlock hHash

private theorem computableInPolyTime_deriveBlock (tweak : Byte) :
    ComputableInPolyTime (fun p : Param × List Byte =>
      deriveBlock (H p.1).hash (H p.1).blockSize tweak p.2)
      (encParamBytes encParam) encBytes := by
  have hb : ComputableInPolyTime (fun p : Param × List Byte => (H p.1).blockSize)
      (encParamBytes encParam) encUnary := hBlock.comp (.fst _ _)
  have hbase : ComputableInPolyTime
      (fun p : Param × List Byte =>
        if p.2.length ≤ (H p.1).blockSize then pad (H p.1).blockSize p.2
        else pad (H p.1).blockSize ((H p.1).hash p.2))
      (encParamBytes encParam) encBytes :=
    ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.unary_le'
        (by polytime : ComputableInPolyTime (fun p : Param × List Byte => p.2.length)
          (encParamBytes encParam) encUnary) hb)
      (computableInPolyTime_pad.comp (hb.prod (.snd _ _)))
      (computableInPolyTime_pad.comp (hb.prod hHash))
  have hxor : ComputableInPolyTime
      (fun b : Byte => (⟨b.val ^^^ tweak.val, Nat.xor_lt_two_pow b.isLt tweak.isLt⟩ : Byte))
      encByte encByte := ComputableInPolyTime.of_finite _
  have hhead : ComputableInPolyTime (fun bs : List Byte => bs.headD (0 : Byte)) encBytes encByte :=
    ((ComputableInPolyTime.listGetD (encA := encByte) (0 : Byte)).comp
      ((ComputableInPolyTime.id' (encIn := encBytes)).prod (.const 0))).of_enc_eq fun bs => by
      cases bs <;> rfl
  have htail : ComputableInPolyTime (List.tail : List Byte → List Byte) encBytes encBytes := by
    polytime
  have hxf : ComputableInPolyTime (xorFirstByte tweak) encBytes encBytes :=
    (ComputableInPolyTime.ite (by polytime : ComputableInPolyTime List.isEmpty encBytes encBool)
      (.const []) ((ComputableInPolyTime.cons encByte).comp
        ((hxor.comp hhead).prod htail))).of_enc_eq fun bs => by cases bs <;> rfl
  exact hxf.comp hbase

private theorem computableInPolyTime_innerInput :
    ComputableInPolyTime
      (fun p : Param × SequenceInput => innerInput (H p.1) p.2.key p.2.indicator p.2.items)
      (encParamSeqInput encParam) (encSilentOption encBytes) := by
  let b : Param → ℕ := fun d => (H d).blockSize
  let kI : Param × List Byte → List Byte :=
    fun p => deriveBlock (H p.1).hash (H p.1).blockSize 0x55 p.2
  have _ : ComputableInPolyTime b encParam encUnary := hBlock
  have _ : ComputableInPolyTime kI (encParamBytes encParam) encBytes :=
    computableInPolyTime_deriveBlock hBlock hHash 0x55
  have _ := computableInPolyTime_i2osp 16
  have _ := computableInPolyTime_code
  have hhdr : ComputableInPolyTime
      (fun p : Param × SequenceInput => headerI (b p.1) p.2.indicator p.2.key)
      (encParamSeqInput encParam) (encSilentOption encBytes) := by
    unfold headerI
    option_match_to_elim
    polytime
  change ComputableInPolyTime (fun p : Param × SequenceInput =>
    (headerI (b p.1) p.2.indicator p.2.key).bind fun h =>
      (encodeItems p.2.items).bind fun e => some (kI (p.1, p.2.key) ++ h ++ e)) _ _
  option_match_to_elim
  polytime

/-- Polynomial-time certificate for `outerBody`. -/
theorem computableInPolyTime_outerBody
    (hDigest : ComputableInPolyTime (fun d => (H d).digestLen) encParam encUnary) :
    ComputableInPolyTime (fun p : Param × SequenceInput => outerBody (H p.1) p.2)
      (encParamSeqInput encParam) (encSilentOption encBytes) := by
  let b : Param → ℕ := fun d => (H d).blockSize
  let inn : Param × SequenceInput → Option (List Byte) :=
    fun p => innerInput (H p.1) p.2.key p.2.indicator p.2.items
  let dLen : Param → ℕ := fun d => (H d).digestLen
  let sD : Param × List Byte → List Byte :=
    fun p => deriveBlock (H p.1).hash (H p.1).blockSize 0x00 p.2
  let hf : Param × List Byte → List Byte := fun p => (H p.1).hash p.2
  have _ : ComputableInPolyTime b encParam encUnary := hBlock
  have _ : ComputableInPolyTime inn (encParamSeqInput encParam) (encSilentOption encBytes) :=
    computableInPolyTime_innerInput hBlock hHash
  have _ : ComputableInPolyTime dLen encParam encUnary := hDigest
  have _ : ComputableInPolyTime sD (encParamBytes encParam) encBytes :=
    computableInPolyTime_deriveBlock hBlock hHash 0x00
  have _ : ComputableInPolyTime hf (encParamBytes encParam) encBytes := hHash
  have _ := computableInPolyTime_i2osp 16
  have _ := computableInPolyTime_code
  have hhdr : ComputableInPolyTime
      (fun p : Param × SequenceInput => headerO (b p.1) p.2.indicator p.2.custom p.2.key)
      (encParamSeqInput encParam) (encSilentOption encBytes) := by
    unfold headerO
    option_match_to_elim
    polytime
  change ComputableInPolyTime (fun p : Param × SequenceInput =>
    (headerO (b p.1) p.2.indicator p.2.custom p.2.key).bind fun h =>
      (i2osp 16 p.2.items.length).bind fun nB =>
        (i2osp 16 (dLen p.1)).bind fun lB => (inn p).bind fun i =>
          some (h ++ sD (p.1, p.2.custom) ++ nB ++ lB ++ hf (p.1, i))) _ _
  option_match_to_elim
  polytime

/-- Polynomial-time certificate for deterministic `SequenceFunction` collision extraction
`extractSequenceCollision`, returning the two `encBytes`-encoded `H`-inputs. -/
theorem computableInPolyTime_extractSequenceCollision
    (hDigest : ComputableInPolyTime (fun d => (H d).digestLen) encParam encUnary) :
    ComputableInPolyTime
      (fun p : Param × SequenceInput × SequenceInput =>
        let r := extractSequenceCollision (H p.1)
          p.2.1.key p.2.1.custom p.2.1.indicator p.2.1.items
          p.2.2.key p.2.2.custom p.2.2.indicator p.2.2.items
        (encBytes r.1, encBytes r.2))
      (encParamSeqPair encParam) encWordPair := by
  have henc1 : ComputableInPolyTime (fun p : List Byte × List Byte => encBytes p.1)
      (encProd encBytes encBytes) encBits :=
    (ComputableInPolyTime.fst encBytes encBytes).of_enc_eq fun _ => rfl
  have henc2 : ComputableInPolyTime (fun p : List Byte × List Byte => encBytes p.2)
      (encProd encBytes encBytes) encBits :=
    (ComputableInPolyTime.snd encBytes encBytes).of_enc_eq fun _ => rfl
  refine (henc1.prod henc2).comp ?_
  let body : Param × SequenceInput → Option (List Byte) := fun p => outerBody (H p.1) p.2
  let kO : Param × List Byte → List Byte :=
    fun p => deriveBlock (H p.1).hash (H p.1).blockSize 0xaa p.2
  let out : Param × SequenceInput → Option (List Byte) :=
    fun p => outerInput (H p.1) p.2.key p.2.custom p.2.indicator p.2.items
  let inn : Param × SequenceInput → Option (List Byte) :=
    fun p => innerInput (H p.1) p.2.key p.2.indicator p.2.items
  have _ : ComputableInPolyTime body (encParamSeqInput encParam) (encSilentOption encBytes) :=
    computableInPolyTime_outerBody hBlock hHash hDigest
  have _ : ComputableInPolyTime kO (encParamBytes encParam) encBytes :=
    computableInPolyTime_deriveBlock hBlock hHash 0xaa
  have _ : ComputableInPolyTime out (encParamSeqInput encParam) (encSilentOption encBytes) := by
    have hmap : ComputableInPolyTime (fun p : Param × SequenceInput =>
        (body p).map (kO (p.1, p.2.key) ++ ·))
        (encParamSeqInput encParam) (encSilentOption encBytes) := by
      unfold Option.map
      option_match_to_elim
      polytime
    exact hmap.of_enc_eq fun ⟨d, q⟩ =>
      congrArg (encSilentOption encBytes) (outerInput_eq_map_outerBody (H d) q)
  have _ : ComputableInPolyTime inn (encParamSeqInput encParam) (encSilentOption encBytes) :=
    computableInPolyTime_innerInput hBlock hHash
  change ComputableInPolyTime (fun p : Param × SequenceInput × SequenceInput =>
    match out (p.1, p.2.1), out (p.1, p.2.2) with
    | some o₁, some o₂ =>
      if o₁ ≠ o₂ then (o₁, o₂) else if p.2.1.key ≠ p.2.2.key then (p.2.1.key, p.2.2.key)
      else if p.2.1.custom ≠ p.2.2.custom then (p.2.1.custom, p.2.2.custom)
      else match inn (p.1, p.2.1), inn (p.1, p.2.2) with
        | some i₁, some i₂ => (i₁, i₂) | _, _ => ([], [])
    | _, _ => ([], [])) _ _
  option_match_to_elim
  polytime

end PolyTimeHelpers

end Cslib.Crypto.Protocols.Hash.SequenceHash
