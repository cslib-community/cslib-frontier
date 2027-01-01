/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.KEM.MLKEM

/-!
# Collected results: FIPS 203 ML-KEM single-key three-branch hash-collision reduction
-/

register_result "mlkem-samekey-three-branch-binding" where
  title := "Arbitrary-key single-key three-branch hash-collision reduction for FIPS 203 ML-KEM \
    decapsulation"
  topic := "cryptography"
  original := true
  sources := [
    { paper := NISTFIPS203,
      theorem := "Algorithm 18 (ML-KEM.Decaps_internal, background specification)",
      locator := "Section 6, Algorithm 18" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.MLKEMTransform.decapsWith_sameKey_collision_threeBranches
  ]
  review := .recorded
  scope := "Library-original deterministic single-key ciphertext-collision reduction directly \
    over Cslib.Crypto.Protocols.MLKEMTransform.decapsWith for an arbitrary ExplicitCoinPKE, \
    arbitrary functions G : M x Hk -> K x R and J : Z x CT -> K, and any (possibly unvalidated) \
    decapsulation key dk : DecapsKey PK SK Hk Z without requiring key generation or \
    dk.pkHash = H(dk.pk). Letting d := decT pke (fun m => (G (m, dk.pkHash)).2) dk.pk dk.sk, any \
    distinct ciphertext pair c0 != c1 with equal decapsWith outputs yields one of three concrete \
    d-provenanced collisions: both accept (d c0 = some m0, d c1 = some m1) with m0 != m1 and a \
    G-key collision under dk.pkHash; both reject (d c0 = none, d c1 = none) with a J collision on \
    (dk.seed, c0) and (dk.seed, c1); or one accepts (some m) and the other rejects (none) with a \
    cross-domain (G, J) collision matching J(dk.seed, c) on the rejecting ciphertext. Accompanied \
    by an inline witness in CslibFrontier.Crypto.Protocols.KEM.MLKEM verifying strict mutual \
    exclusivity of the three branches and necessity of c0 != c1. Does not model random-oracle \
    queries, computational adversaries, two-key binding, or the FIPS 203 Section 7 \
    input-validation checks."
