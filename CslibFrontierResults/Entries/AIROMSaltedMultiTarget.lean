/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedMultiTarget

/-!
# Collected results: salted multi-target preimage and OWF inversion in the AI-ROM
-/

section
open Cslib.Crypto.AIROM.SaltedMultiTarget

register_result "airom-salted-multi-target-inversion" where
  title := "AI-ROM and BF-ROM salted multi-target preimage and OWF inversion bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    bfrom_saltedMultiPreimage_le,
    bfrom_saltedMultiInvert_le,
    airom_saltedMultiPreimage_le,
    airom_saltedMultiPreimage_le_two,
    airom_saltedMultiInvert_le,
    airom_saltedMultiInvert_le_two,
    negligible_airom_saltedMultiPreimage,
    negligible_airom_saltedMultiInvert,
    succProbability_saltedMultiInvertGame_unsaltedMultiTarget
  ]
  corollaries := [
    unsaltedMultiTargetAdversary_isQueryBounded
  ]
  scope := "Self-contained information-theoretic query-bounded formalization of salted \
    multi-target random-target preimage search (`saltedMultiPreimageGame`) and salted \
    multi-target OWF inversion (`saltedMultiInvertGame`) on random oracles `K x X -> R` in the \
    BF-ROM and AI-ROM, built on the Coretti-Dodis-Guo-Steinberger (2018) presampling engine in \
    `AIROM/Core.lean`. Proves the sharp BF-ROM bounds `P / |K| + m * (T + 1) / |R|` (preimage) \
    and `P / |K| + m * (T + 1) / |X| + m * (T + 1) / |R|` (OWF inversion, without birthday \
    `m^2 / |X|` loss via oracle splicing and cyclic slice-shift symmetry), lifting both to \
    general `(P, slack)` and standard-regime `2 * (...) + 2^(-slack)` AI-ROM bounds and \
    asymptotic `Negligible` security for polynomially bounded `(S, T, m)` whenever `|K n|`, \
    `|R n|` (and `|X n|` for OWF inversion) are at least `2 ^ n`. Establishes the matching \
    unsalted (`K = Unit`) zero-query separation achieving success probability `1` whenever \
    `0 < m` and `|R -> X| <= 2 ^ S`. Finite non-vacuity and separation checks proving both \
    `0 < succProbability` and `RHS < 1` are embedded in `SaltedMultiTarget.lean`."

end
