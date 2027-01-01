/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedDaviesMeyer.Preimage
import CslibFrontier.Crypto.Models.AIROM.SaltedDaviesMeyer.Collision
import CslibFrontier.Crypto.Models.AIROM.SaltedDaviesMeyer.Separation

/-!
# Collected results: Salted Davies-Meyer preimage and collision resistance in `BF-ROM` and `AI-ROM`
-/

register_result "airom-salted-davies-meyer-preimage" where
  title := "Salted Davies-Meyer random-target preimage resistance in the BF-ROM and AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.bfrom_saltedDMPreimage_le,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMPreimage_le,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMPreimage_le_two,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.bfrom_saltedDMFixedIVPreimage_le,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMFixedIVPreimage_le,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMFixedIVPreimage_le_two,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.bfrom_saltedDMMDPreimage_le,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMMDPreimage_le,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMMDPreimage_le_two,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.negligible_airom_saltedDMPreimage
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.isQueryBounded_saltedDMPreimageExp,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.isQueryBounded_saltedDMFixedIVPreimageExp,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.isQueryBounded_saltedDMMDPreimageExp
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) of random-target preimage \
    resistance for the salted Davies-Meyer compression function dmCompress H a (h, m) = \
    H (a, m, h) + h over BitString n (feed-forward XOR via BitString.Basic +) in the library's \
    BF-ROM and AI-ROM presampling framework. Note on model scope: H is a forward-only random \
    function (BF-ROM/AI-ROM, no inverse block-cipher oracle E^-1, distinct from ideal-cipher / \
    AI-ICM Davies-Meyer such as IdealCipher/Compression.lean), so + h acts as an involutive \
    relabeling (dmShift) of a salted random oracle rather than an inverse-query defense. Reduces \
    with zero query or bit-fixing loss via evalAgainstOracle_dmShift and ProbOracleComp.simulate \
    to a plain salted random-oracle preimage game, proving the unconditional (P, T)-BF-ROM bound \
    P / (|Salt| * 2^n) + (T + 1) / 2^n (including P = 0 and T = 0), concrete (S, T)-AI-ROM \
    lifts (general slack with 1 <= P and factor-2 regime (S + slack) * (T + 1) <= P), fixed-IV \
    specializations, bounded-length iterated Merkle-Damgard preimage bounds \
    P / (|Salt| * 2^n) + (T + L) / 2^n, and an asymptotic Negligible corollary under \
    Filter.Eventually hypotheses S n * 2^n <= |Salt n| * 2^(m n) and n <= m n."

register_result "airom-salted-davies-meyer-collision" where
  title := "Salted Davies-Meyer collision resistance in the BF-ROM and AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.bfrom_saltedDMCollision_le,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMCollision_le,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMCollision_le_two,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.bfrom_saltedDMFixedIVCollision_le,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMFixedIVCollision_le,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMFixedIVCollision_le_two,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.bfrom_saltedDMMDCollision_le,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMMDCollision_le,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMMDCollision_le_two,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.negligible_airom_saltedDMCollision
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.isQueryBounded_saltedDMCollisionExp,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.isQueryBounded_saltedDMFixedIVCollisionExp,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.isQueryBounded_saltedDMMDCollisionExp
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) of collision resistance for \
    the salted Davies-Meyer compression function dmCompress H a (h, m) = H (a, m, h) + h over \
    BitString n in the library's BF-ROM and AI-ROM presampling framework. Note on model scope: H \
    is a forward-only random function (BF-ROM/AI-ROM, no inverse block-cipher oracle E^-1, \
    distinct from ideal-cipher / AI-ICM Davies-Meyer such as IdealCipher/Compression.lean), so \
    + h acts as an involutive relabeling (dmShift) of a salted random oracle rather than an \
    inverse-query defense. Reduces with zero query or bit-fixing loss via \
    evalAgainstOracle_dmShift and ProbOracleComp.simulate to \
    SaltedCollision.bfrom_saltedRoCollision_le, proving the unconditional (P, T)-BF-ROM bound \
    P / |Salt| + (T + 1)^2 / 2^n (including P = 0 and T = 0), concrete (S, T)-AI-ROM lifts \
    (general slack with 1 <= P and factor-2 regime (S + slack) * (T + 2) <= P), fixed-IV \
    specializations, length-strengthened iterated Merkle-Damgard collision bounds \
    P / |Salt| + (T + 2 * (L + 1) + 1)^2 / 2^n for a length encoding pad injective on lengths \
    <= L, and an asymptotic Negligible corollary for polynomially bounded T, \
    Negligible (S / |Salt|), and eventually 2^n <= |Salt n| and n <= m n."

register_result "airom-salted-davies-meyer-separation" where
  title := "Salted vs. unsalted Davies-Meyer preprocessing separation in the AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.succProbability_unsaltedDMPreimage_ge,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.succProbability_unsaltedDMCollision_eq_one,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.salted_vs_unsalted_daviesMeyer_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.isQueryBounded_unsaltedDMPreimageAdversary,
    Cslib.Crypto.AIROM.SaltedDaviesMeyer.isQueryBounded_unsaltedDMCollisionAdversary
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) of zero-online-query \
    preprocessing attacks against the unsalted (Salt = Unit) Davies-Meyer compression function \
    and a concrete salted-vs-unsalted separation witness at n = 3, Msg = BitString 3, S = 24, \
    T = 0, and Salt = BitString 12. Note on model scope: H is a forward-only random function \
    (BF-ROM/AI-ROM, no inverse block-cipher oracle E^-1, distinct from ideal-cipher / AI-ICM \
    Davies-Meyer such as IdealCipher/Compression.lean), so + h acts as an involutive relabeling \
    (dmShift) of a salted random oracle rather than an inverse-query defense. Proves the fixed-IV \
    preimage table lower bound 1 - (1 - 1 / 2^n)^|Msg| (>= 1 / 2 at n = 3, |Msg| = 8), the \
    pigeonhole collision attack succeeding with probability 1 whenever 1 < |Msg|, and upper \
    bounds strictly below 1 / 2 for every (24, 0)-AI-ROM adversary against both preimage and \
    collision resistance with 12-bit salts."
