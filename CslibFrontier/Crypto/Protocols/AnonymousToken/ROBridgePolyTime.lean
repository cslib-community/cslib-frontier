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
and asymptotic security theorems for the straight-line `leaf_hash::shake` VOLEitH random-oracle
bridges in `CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridge` (tracked under #7068):

* `Cslib.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Core`: shared channels, word encodings,
  decoders, `VOLE.ROExtractor` word memoization, verifier/extractor certificates, and
  `romVOLEHandlerWord` bounded-growth runner lemmas.
* `Cslib.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Token`: strict oracle-PPT extraction
  for `AnonymousToken.Basic` (`extractedForgerWordOfROM`, `isOraclePPT_extractedForgerWordOfROM`,
  `negligible_romUnextractedTokenWordGame`).
* `Cslib.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Conservation`: strict oracle-PPT
  extraction for `AnonymousToken.Conservation` (`extractedAdversaryWordOfROM`,
  `isOraclePPT_extractedAdversaryWordOfROM`, `negligible_romUnextractedConservationWordGame`).
-/
