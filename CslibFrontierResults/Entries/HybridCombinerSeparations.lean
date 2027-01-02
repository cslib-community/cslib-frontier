/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Separations

/-!
# Collected results: Standard-model `SAMEKEY` (`LEAK-BIND-K-CT`) separation for seeded `CG`/`CK`
-/

register_result "hybrid-kem-standard-model-samekey-separation" where
  title := "Standard-model SAMEKEY (LEAK-BIND-K-CT) impossibility separation for seeded CG/CK \
    hybrid KEM combiners"
  topic := "cryptography"
  original := true
  sources := [
    { paper := ConnollyBarnesGrubbs2026,
      theorem := "Shared-seed CG/CK LEAK-BIND-K-CT model boundary (background specification)",
      locator := "Sections 5.1–5.6, 6.1.4, and 6.4.2 (7f5e2c605c22, PR #130 f66e61012992)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.KEM.HybridCombiner.computationallyIndistinguishable_prgStarBytes,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.computationallyIndistinguishable_bytePRGOfWord,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.kemPQStarByte_leakBindKCT,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.kemPQStarByte_leakBindKPK,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.cgByteKEM_sameKey_trapdoor_collision,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.ckByteKEM_sameKey_trapdoor_collision,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.not_cgSharedSeed_standardModel_leakBindKCT,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.not_ckSharedSeed_standardModel_leakBindKCT,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.cgSharedSeed_standardModel_sameKey_separation,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.ckSharedSeed_standardModel_sameKey_separation
  ]
  review := .recorded
  scope := "Library-original formalization of the standard-model SAMEKEY (LEAK-BIND-K-CT) \
    impossibility separation for seeded compact hybrid KEM combiners (CG and CK) directly over \
    Binding.ByteKEMFamily, Binding.keyedLeakBindKCTGame, Frameworks.{cgByteKEM,ckByteKEM}, \
    ComputationallyIndistinguishable, and Cslib.Crypto.PseudorandomGenerator. Shows that ignoring \
    trailing seed bytes (prgStarBytes) preserves polynomial-time computability, exact output \
    length, and computational indistinguishability from uniform output bytes (with a direct \
    adapter bytePRGOfWord from Cslib.Crypto.PseudorandomGenerator), that the single-PRG-call PPT \
    witness-checking trapdoor PQ KEM (kemPQStarByte) preserves Correct, WellFormed, IsSeedKeyed, \
    Efficient, LeakBindKCT, and LeakBindKPK whenever 8 * m n + n ≤ 8 * (pq.sizes n).nSeed, and \
    that explicit uniform strict-PPT attackers (sameKeyTrapdoorCGAdv, sameKeyTrapdoorCKAdv) win \
    keyedLeakBindKCTGame with probability 1 for every keyed KDF H (including every \
    CollisionResistant H) when key derivation and traditional encapsulation are infallible on \
    valid lengths and 1 ≤ (pq.sizes n).nCT. Also completes exact wire-format bridges for \
    Frameworks.{ugByteKEM,ckByteKEM}.decaps in Binding.lean and provides an inline scaling \
    non-vacuity witness."
