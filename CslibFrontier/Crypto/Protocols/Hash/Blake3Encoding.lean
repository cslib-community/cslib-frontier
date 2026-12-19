/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Crypto.Protocols.Hash.Blake3Tree
public import CslibFrontier.Foundations.Data.BitString.BitVec

/-!
# Canonical Domain Encodings and Strict Decoders for BLAKE3 Tree Mode

Canonical `enc_structure` encodings, total polynomial-time `Decoder`s, and strict
`PartialDecoder`s for BLAKE3 tree-mode compression inputs, outputs, chunks, multi-mode tree
queries, and keyed-mode queries ([C2SPBLAKE3], Sections 2.4, 3.1, and 4.1–4.4).

## References

* [J. O'Connor, J.-P. Aumasson, S. Neves, Z. Wilcox-O'Hearn, *The BLAKE3 Hashing
  Framework*][C2SPBLAKE3], Sections 2.4, 3.1, and 4.1–4.4.
-/

public section

namespace Cslib.Crypto.Protocols.Hash.Blake3

open Cslib Cslib.Crypto.Protocols.Hash.Blake3Tree Turing.MultiTapeTM

/-- The three keyed BLAKE3 domain-separated modes (`keyedHash`, `deriveKeyContext`,
`deriveKeyMaterial`, [C2SPBLAKE3], Section 2.4). -/
inductive KeyedMode where
  /-- Keyed hashing (`KEYED_HASH`, `0x10`). -/
  | keyedHash
  /-- Key-derivation context phase (`DERIVE_KEY_CONTEXT`, `0x20`). -/
  | deriveKeyContext
  /-- Key-derivation material phase (`DERIVE_KEY_MATERIAL`, `0x40`). -/
  | deriveKeyMaterial
  deriving @[expose] DecidableEq, Repr

/-- Embed `KeyedMode` into `Blake3Tree.Mode`. -/
@[expose] def KeyedMode.toMode : KeyedMode → Mode
  | .keyedHash => .keyedHash
  | .deriveKeyContext => .deriveKeyContext
  | .deriveKeyMaterial => .deriveKeyMaterial

/-- Distinct `KeyedMode`s map to distinct `Blake3Tree.Mode`s. -/
theorem KeyedMode.toMode_injective : Function.Injective KeyedMode.toMode := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- A full structured multi-mode input `(key, mode, chunks)` to BLAKE3 `treeRoot`. -/
structure TreeQuery (CV Block : Type) where
  /-- Initial 8-word chaining value (IV or secret key). -/
  key : CV
  /-- BLAKE3 mode flag (`hash`, `keyedHash`, `deriveKeyContext`, `deriveKeyMaterial`). -/
  mode : Mode
  /-- Sequence of chunks (valid inputs are non-empty). -/
  chunks : List (Chunk Block)
  deriving DecidableEq

/-- A structured multi-mode keyed query `(mode, chunks)` across keyed BLAKE3 modes. -/
structure KeyedModeQuery (Block : Type) where
  /-- One of the three keyed modes (`keyedHash`, `deriveKeyContext`, `deriveKeyMaterial`). -/
  mode : KeyedMode
  /-- Sequence of chunks (valid queries are non-empty). -/
  chunks : List (Chunk Block)
  deriving DecidableEq

/-- Fixed 32-bit canonical encoding of `BitVec 32` via `BitString.equivBitVec`. -/
abbrev encBitVec32 : BitVec 32 ↪ List Bool :=
  (BitString.equivBitVec (w := 32)).symm.toEmbedding.trans (encBitString 32)

/-- Total polynomial-time decoder for `BitVec 32`. -/
@[expose] def decBitVec32 : Decoder encBitVec32 :=
  (Decoder.bitString 32).mapEquiv (BitString.equivBitVec (w := 32)).symm

/-- Two-bit equivalence for `Blake3Tree.Mode`. -/
@[expose] def modeEquivBoolProd : Mode ≃ Bool × Bool where
  toFun
    | .hash => (false, false)
    | .keyedHash => (false, true)
    | .deriveKeyContext => (true, false)
    | .deriveKeyMaterial => (true, true)
  invFun
    | (false, false) => .hash
    | (false, true) => .keyedHash
    | (true, false) => .deriveKeyContext
    | (true, true) => .deriveKeyMaterial
  left_inv m := by cases m <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

/-- Canonical 2-bit encoding of `Mode`. -/
abbrev encMode : Mode ↪ List Bool :=
  modeEquivBoolProd.toEmbedding.trans (encProd encBool encBool)

/-- Total polynomial-time decoder for `Mode`. -/
@[expose] def decMode : Decoder encMode :=
  (Decoder.bool.pair Decoder.bool).mapEquiv modeEquivBoolProd

/-- Three-element equivalence for `KeyedMode`. -/
@[expose] def keyedModeEquivOptionBool : KeyedMode ≃ Option Bool where
  toFun | .keyedHash => none | .deriveKeyContext => some false | .deriveKeyMaterial => some true
  invFun | none => .keyedHash | some false => .deriveKeyContext | some true => .deriveKeyMaterial
  left_inv m := by cases m <;> rfl
  right_inv o := by rcases o with _ | b <;> [rfl; cases b <;> rfl]

/-- Canonical encoding of `KeyedMode`. -/
abbrev encKeyedMode : KeyedMode ↪ List Bool :=
  keyedModeEquivOptionBool.toEmbedding.trans (encSilentOption encBool)

/-- Total polynomial-time decoder for `KeyedMode`. -/
@[expose] def decKeyedMode : Decoder encKeyedMode :=
  Decoder.bool.option.mapEquiv keyedModeEquivOptionBool

/-- Structure encoding of `BlockInput Block` (block with unary `blockLen`). -/
enc_structure encBlockInput (Block : Type) (encBlock : Block ↪ List Bool) :
    BlockInput Block where
  block : encBlock, blockLen : encUnary

/-- Structure encoding of `Chunk Block`. -/
enc_structure encChunk (Block : Type) (encBlock : Block ↪ List Bool) : Chunk Block where
  first : (encBlockInput Block encBlock), rest : (encList (encBlockInput Block encBlock))

/-- Structure encoding of `CompressInput CV Block` (unary `counter` and `blockLen`). -/
enc_structure encCompressInput (CV : Type) (Block : Type) (encCV : CV ↪ List Bool)
    (encBlock : Block ↪ List Bool) : CompressInput CV Block where
  cv : encCV, block : encBlock, counter : encUnary, blockLen : encUnary, flags : encBitVec32

/-- Structure encoding of `Output CV Block`. -/
enc_structure encOutput (CV : Type) (Block : Type) (encCV : CV ↪ List Bool)
    (encBlock : Block ↪ List Bool) : Output CV Block where
  inputCV : encCV, block : encBlock, counter : encUnary, blockLen : encUnary, flags : encBitVec32

/-- Structure encoding of `TreeQuery CV Block`. -/
enc_structure encTreeQuery (CV : Type) (Block : Type) (encCV : CV ↪ List Bool)
    (encBlock : Block ↪ List Bool) : TreeQuery CV Block where
  key : encCV, mode : encMode, chunks : (encList (encChunk Block encBlock))

/-- Structure encoding of `KeyedModeQuery Block`. -/
enc_structure encKeyedModeQuery (Block : Type) (encBlock : Block ↪ List Bool) :
    KeyedModeQuery Block where
  mode : encKeyedMode, chunks : (encList (encChunk Block encBlock))

section Decoders

variable {CV Block : Type} {encCV : CV ↪ List Bool} {encBlock : Block ↪ List Bool}

/-- Framed list encoding of `List (Chunk Block)`. -/
abbrev encChunks (encBlock : Block ↪ List Bool) : List (Chunk Block) ↪ List Bool :=
  encList (encChunk Block encBlock)

/-- Total polynomial-time decoder for `BlockInput Block`. -/
@[expose] def decBlockInput (decBlock : Decoder encBlock) :
    Decoder (encBlockInput Block encBlock) :=
  (decBlock.pair Decoder.unary).map (fun p => ⟨p.1, p.2⟩) (fun b => (b.block, b.blockLen))
    (fun _ => rfl) (fun _ => rfl)

/-- Total polynomial-time decoder for `Chunk Block`. -/
@[expose] def decChunk (decBlock : Decoder encBlock) : Decoder (encChunk Block encBlock) :=
  ((decBlockInput decBlock).pair (decBlockInput decBlock).list).map (fun p => ⟨p.1, p.2⟩)
    (fun c => (c.first, c.rest)) (fun _ => rfl) (fun _ => rfl)

/-- Strict canonical partial decoder for `List (Chunk Block)`. -/
@[expose] def partialDecChunks (decBlock : Decoder encBlock) :
    PartialDecoder (encChunks encBlock) :=
  PartialDecoder.ofDecoder (decChunk decBlock).list

/-- Total polynomial-time decoder for `CompressInput CV Block`. -/
@[expose] def decCompressInput (decCV : Decoder encCV) (decBlock : Decoder encBlock) :
    Decoder (encCompressInput CV Block encCV encBlock) :=
  (decCV.pair (decBlock.pair (Decoder.unary.pair (Decoder.unary.pair decBitVec32)))).map
    (fun ⟨cv, block, counter, blockLen, flags⟩ => ⟨cv, block, counter, blockLen, flags⟩)
    (fun i => (i.cv, i.block, i.counter, i.blockLen, i.flags)) (fun _ => rfl) (fun _ => rfl)

/-- Strict canonical partial decoder for `CompressInput CV Block`. -/
@[expose] def partialDecCompressInput (decCV : Decoder encCV) (decBlock : Decoder encBlock) :
    PartialDecoder (encCompressInput CV Block encCV encBlock) :=
  PartialDecoder.ofDecoder (decCompressInput decCV decBlock)

/-- Strict canonical partial decoder for `TreeQuery CV Block`. -/
@[expose] def partialDecTreeQuery (decCV : Decoder encCV) (decBlock : Decoder encBlock) :
    PartialDecoder (encTreeQuery CV Block encCV encBlock) :=
  PartialDecoder.ofDecoder <|
    (decCV.pair (decMode.pair (decChunk decBlock).list)).map
      (fun ⟨key, mode, chunks⟩ => ⟨key, mode, chunks⟩) (fun q => (q.key, q.mode, q.chunks))
      (fun _ => rfl) (fun _ => rfl)

/-- Strict canonical partial decoder for `KeyedModeQuery Block`. -/
@[expose] def partialDecKeyedModeQuery (decBlock : Decoder encBlock) :
    PartialDecoder (encKeyedModeQuery Block encBlock) :=
  PartialDecoder.ofDecoder <|
    (decKeyedMode.pair (decChunk decBlock).list).map
      (fun p => ⟨p.1, p.2⟩) (fun q => (q.mode, q.chunks)) (fun _ => rfl) (fun _ => rfl)

/-- Encoding of `(n, param)` with unary `n`. -/
abbrev encParamWith {Param : Type} (encParam : Param ↪ List Bool) : ℕ × Param ↪ List Bool :=
  encProd encUnary encParam

/-- Encoding of `(param, compressInput)`. -/
abbrev encParamCompress {Param : Type} (encParam : Param ↪ List Bool)
    (encCV : CV ↪ List Bool) (encBlock : Block ↪ List Bool) :
    Param × CompressInput CV Block ↪ List Bool :=
  encProd encParam (encCompressInput CV Block encCV encBlock)

/-- Encoding of `(param, leftCV, rightCV)`. -/
abbrev encParamPairCV {Param : Type} (encParam : Param ↪ List Bool) (encCV : CV ↪ List Bool) :
    Param × CV × CV ↪ List Bool :=
  encProd encParam (encProd encCV encCV)

end Decoders

end Cslib.Crypto.Protocols.Hash.Blake3
