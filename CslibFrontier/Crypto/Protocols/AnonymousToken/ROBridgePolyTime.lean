/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Core
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Token
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Conservation

/-!
# Polynomial-time reduction witnesses for straight-line VOLEitH ROM bridges

This module re-exports the word-level strict-PPT realizations, exact `PMF` correspondences,
single-repetition soundness barrier (`accept_le_of_soundnessError`), and conditional
single-repetition transfer steps for the straight-line `leaf_hash::shake` VOLEitH random-oracle
bridges in `CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridge` (not the cited end-to-end
VOLE-ACT security theorems; multi-repetition soundness remains open under #7068):

* `Cslib.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Core`: shared channels, word encodings,
  decoders, `VOLE.ROExtractor` word memoization, verifier/extractor certificates,
  `romVOLEHandlerWord` bounded-growth runner lemmas, and `accept_le_of_soundnessError`
  (showing that at constant `d` with `Negligible ε_rel`, the single-repetition
  `VOLEITHSoundnessError` premise admits only witness-independent checks).
* `Cslib.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Token`: strict oracle-PPT extraction
  for `AnonymousToken.Basic` (`extractedForgerWordOfROM`, `isOraclePPT_extractedForgerWordOfROM`,
  `negligible_romUnextractedTokenWordGame_of_soundnessError`).
* `Cslib.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Conservation`: strict oracle-PPT
  extraction for `AnonymousToken.Conservation` (`extractedAdversaryWordOfROM`,
  `isOraclePPT_extractedAdversaryWordOfROM`,
  `negligible_romUnextractedConservationWordGame_of_soundnessError`).
-/
