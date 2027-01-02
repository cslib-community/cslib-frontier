/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig.Unforge
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig.Opacity
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig.Separation

/-!
# Salted Random-Oracle Verifiably Encrypted Signatures in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting definitions, exact verification/rerandomization/adjudication
correctness, `BF-ROM` unforgeability and opacity reductions, `AI-ROM` presampling lifts, pure-ROM
corollaries, sharp `Filter.Eventually` `Negligible` lifts, unsalted vs. salted separation, and
closed `T = 1` / negative witnesses for pairing-based BGLS salted verifiably encrypted signatures.
-/
