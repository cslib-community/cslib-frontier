/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity

/-!
# Collected results: ROM EUF-CMA and SUF-CMA security of native BLS signatures
(Boneh–Shoup Theorem 15.1)
-/

register_result "boneh-shoup-bls-rom-euf-suf-cma" where
  title := "Under co-CDH, native BLS signatures are EUF-CMA and SUF-CMA secure in the \
    random-oracle model"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Theorem 15.1",
      locator := "Section 15.5.1, pp. 627–629" }
  ]
  theorems := [
    Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme,
    Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.sufCma_blsNativeROMScheme
  ]
  scope := "Over any DecodablePairingGroupFamily P and deterministic group-description schedule \
    description : ℕ → P.G₀.Desc with polynomially bounded encoding lengths and finite group \
    carriers, if P.G₀.CoCDH P.G₁ (fun n => PMF.pure (description n)) holds, then \
    P.blsNativeROMScheme n (description n) (with schnorrSigKeyGen / sampleExp key generation) is \
    both ROMSignature.EUFCMA (CoCDH.eufCma_blsNativeROMScheme) and ROMSignature.SUFCMA \
    (CoCDH.sufCma_blsNativeROMScheme, via canonical signature uniqueness) against every uniform \
    strict oracle-PPT word forger in the random-oracle model. Covers single-user BLS on \
    deterministic per-parameter group schedules; randomized group-generation setups, \
    draft-irtf-cfrg-bls-signature ciphersuite DSTs, and aggregate/PoP defenses are separate."
