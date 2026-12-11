/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Decoding
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial

/-!
# Strict partial decoders for circuit codes

Signature-polymorphic strict partial polynomial-time decoder
(`Cslib.Circuits.Circuit.partialDecoderCode`) for `Circuit.encCode`, together with canonical
strict partial decoders for the De Morgan basis (`Cslib.Circuits.Boolean.partialDecoderOp` and
`Cslib.Circuits.Boolean.partialDecoderCode`), building on `Cslib.Circuits.Boolean.decOp`.

## Main definitions

* `Cslib.Circuits.Circuit.partialDecoderCode`: strict polynomial-time `PartialDecoder` for
  `Circuit.encCode encOp`.
* `Cslib.Circuits.Boolean.partialDecoderOp`, `Cslib.Circuits.Boolean.partialDecoderCode`: strict
  polynomial-time `PartialDecoder`s for `Boolean.encOp` and `Boolean.encCode`.
-/

public section

open Turing.MultiTapeTM

namespace Cslib.Circuits.Circuit

/-- Strict polynomial-time `PartialDecoder` for `Circuit.encCode encOp` from a strict operation
partial decoder. -/
def partialDecoderCode {Op : Type} {encOp : Op ↪ List Bool} (decOp : PartialDecoder encOp) :
    PartialDecoder (Circuit.encCode encOp) :=
  let decNat : PartialDecoder encNat := PartialDecoder.ofDecoder Decoder.nat
  PartialDecoder.pair
    (PartialDecoder.list (PartialDecoder.pair decOp (PartialDecoder.list decNat)))
    (PartialDecoder.list decNat)

end Cslib.Circuits.Circuit

namespace Cslib.Circuits.Boolean

/-- Strict polynomial-time `PartialDecoder` for `Boolean.encOp`. -/
def partialDecoderOp : PartialDecoder encOp :=
  PartialDecoder.ofDecoder decOp

/-- Strict polynomial-time `PartialDecoder` for `Boolean.encCode`. -/
def partialDecoderCode : PartialDecoder encCode :=
  Circuit.partialDecoderCode partialDecoderOp

end Cslib.Circuits.Boolean
