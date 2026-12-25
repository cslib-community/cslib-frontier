/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.MulOTWord

/-!
# Certified Binary Word Ports for Multi-Session String OT

Re-exports the shared total, polynomial-time-decodable binary `WordPort` presentations and
`MulOTWordState` session codecs from
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/AuthGMWFromHComAnd/MulOTWord.lean`
(`AuthGMWFromHComAnd.MulOTWord`, #1212) for `AuthGMWFromHComAnd.HComMulProtocolWord.MultiOT`.

## Model boundary

These codecs live in this library's static-corruption, two-party, pull-based word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). Strict-PPT certificates are proved for the
association-list word-state counterpart `fMulOTWord` in
`AuthGMWFromHComAnd.HComMulProtocolWord.MultiOT`. No equivalence with interactive Turing machine
UC [Canetti2020] is claimed.

## Re-exports

* `Cslib.Crypto.Protocols.UC.encMulOTSID`, `mulOTSIDDecoder`: framed tuple encoding and total
  decoder for `MulOTSID`.
* `Cslib.Crypto.Protocols.UC.encOTBitsMsgs`, `otBitsMsgsDecoder`, `encOTBitsInput`,
  `otBitsInputDecoder`, `encOTBitsOutput`, `otBitsOutputDecoder`, `fotBitsIn`: binary encodings,
  total decoders, and single-session party word port for `OTInput (List Bool)` /
  `OTOutput (List Bool)`.
* `Cslib.Crypto.Protocols.UC.mulOTPartyPort`, `mulOTBackPort`: two-party and backdoor word ports for
  `MulOTSID`-indexed multi-session string OT.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.7
  (p. 1056): ideal 1-out-of-2 oblivious transfer interface.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], §3.
-/
