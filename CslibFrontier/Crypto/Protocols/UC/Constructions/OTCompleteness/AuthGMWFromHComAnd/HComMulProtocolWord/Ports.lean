/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulLayout
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulPorts
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer.Ports
public import CslibFrontier.Crypto.Protocols.UC.SubSessionPorts

/-!
# Certified Binary Word Ports for Multi-Session String OT

Defines total, polynomial-time-decodable binary `WordPort` presentations for the dynamic
`MulOTSID`-indexed multi-session fixed-length string-OT subroutine `fMulOTWord` in
`AuthGMWFromHComAnd.HComMulProtocolWord.MultiOT` (#1212).

Existing codecs are reused without duplication: `mulSpecDecoder` from
`AuthGMWFromHComAnd.HComMulPorts`, `otInputEquiv`, `otOutputEquiv`, and `fotBoolBackPort` (for the
message-independent `OTBackdoor` / `OTBackdoorReply` wire interface) from
`UC.ObliviousTransfer.Ports`, and `subSessionInputPort` / `subSessionBackdoorPort` from
`UC.SubSessionPorts`. Slot, session, and repetition indices use binary `encNat` (`Decoder.nat`),
party indices in `Fin 2` use unary `encFinEnum (Fin 2)` (`WordPort.finDecoder 2`), and bit-string
messages use raw `encBits` (`Decoder.bits`).

## Model boundary

These codecs live in this library's static-corruption, two-party, pull-based word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). Strict-PPT certificates are proved for the
association-list word-state counterpart `fMulOTWord` in
`AuthGMWFromHComAnd.HComMulProtocolWord.MultiOT`. No equivalence with interactive Turing machine
UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encMulOTSID`, `mulOTSIDDecoder`: framed tuple encoding and total
  decoder for `MulOTSID`.
* `Cslib.Crypto.Protocols.UC.encOTBitsMsgs`, `otBitsMsgsDecoder`, `encOTBitsInput`,
  `otBitsInputDecoder`, `encOTBitsOutput`, `otBitsOutputDecoder`, `fotBitsIn`: binary encodings,
  total decoders, and single-session party word port for `OTInput (List Bool)` /
  `OTOutput (List Bool)`, reusing `otInputEquiv` and `otOutputEquiv`.
* `Cslib.Crypto.Protocols.UC.mulOTPartyPort`, `mulOTBackPort`: two-party and backdoor word ports for
  `MulOTSID`-indexed multi-session string OT.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.7
  (p. 1056): ideal 1-out-of-2 oblivious transfer interface.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], §3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Codecs for `MulOTSID` and `List Bool` string-OT ports -/

/-- Framed tuple encoding `(spec, mId, rep)` and total decoder for `MulOTSID`, reusing
`mulSpecDecoder` with binary `encNat` session and repetition indices. -/
dec_structure encMulOTSID mulOTSIDDecoder : MulOTSID where
  spec : mulSpecDecoder, mId : Decoder.nat, rep : Decoder.nat

/-- Framed pair encoding `(m₀, m₁)` and total decoder for `OTMessages (List Bool)` over raw
`encBits` words. -/
dec_structure encOTBitsMsgs otBitsMsgsDecoder : OTMessages (List Bool) where
  m₀ : Decoder.bits, m₁ : Decoder.bits

/-- Binary encoding of `OTInput (List Bool)` via `otInputEquiv (List Bool)`:
`send msgs ↦ false :: encOTBitsMsgs msgs`, `choose b ↦ [true, true, b]`, `query ↦ [true]`. -/
abbrev encOTBitsInput : OTInput (List Bool) ↪ List Bool :=
  (otInputEquiv (List Bool)).toEmbedding.trans (encSum encOTBitsMsgs (encSilentOption encBool))

/-- Total polynomial-time decoder for `encOTBitsInput`. -/
@[expose] def otBitsInputDecoder : Decoder encOTBitsInput :=
  (Decoder.sum otBitsMsgsDecoder (Decoder.option Decoder.bool)).mapEquiv (otInputEquiv (List Bool))

/-- Binary encoding of `OTOutput (List Bool)` via `otOutputEquiv (List Bool)`:
`aborted ↦ []`, `delivered bs ↦ true :: bs`. -/
abbrev encOTBitsOutput : OTOutput (List Bool) ↪ List Bool :=
  (otOutputEquiv (List Bool)).toEmbedding.trans (encSilentOption encBits)

/-- Total polynomial-time decoder for `encOTBitsOutput`. -/
@[expose] def otBitsOutputDecoder : Decoder encOTBitsOutput :=
  (Decoder.option Decoder.bits).mapEquiv (otOutputEquiv (List Bool))

/-- Single-session per-party word port for `OTInput (List Bool) → OTOutput (List Bool)`. -/
@[expose] def fotBitsIn : WordPort (OTInput (List Bool)) (OTOutput (List Bool)) :=
  .ofDecoder otBitsInputDecoder otBitsOutputDecoder

/-- Two-party word port for `MulOTSID`-indexed multi-session string OT. -/
abbrev mulOTPartyPort :
    WordPort (Fin 2 × SubSessionInput MulOTSID (OTInput (List Bool)))
      (Option (OTOutput (List Bool))) :=
  WordPort.party (subSessionInputPort mulOTSIDDecoder fotBitsIn)

/-- Backdoor word port for `MulOTSID`-indexed multi-session string OT, reusing `fotBoolBackPort`
for the message-independent `OTBackdoor` / `OTBackdoorReply` interface. -/
@[expose] def mulOTBackPort :
    WordPort (SubSessionBackdoor MulOTSID OTBackdoor) OTBackdoorReply :=
  subSessionBackdoorPort mulOTSIDDecoder fotBoolBackPort

/-! ### Checked encoded-word witnesses -/

/- Encoded-word pins for `fotBitsIn`, `mulOTPartyPort`, and `mulOTBackPort` (including round-trip
decoding of `OTInput.send` and query/choose/output/backdoor layouts). -/
private example :
    fotBitsIn.queryDecoder.decode (fotBitsIn.query (.send ⟨[true], [false]⟩)) =
        .send ⟨[true], [false]⟩ ∧
      fotBitsIn.query .query = [true] ∧
      fotBitsIn.query (.choose true) = [true, true, true] ∧
      mulOTPartyPort.reply none = [] ∧
      mulOTPartyPort.reply (some .aborted) = [true] ∧
      mulOTPartyPort.reply (some (.delivered [true, false])) = [true, true, true, false] ∧
      mulOTBackPort.reply .ack = [] :=
  ⟨rfl, by decide⟩

end Cslib.Crypto.Protocols.UC

end
