/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.SIS.MLKEM.Asymptotic
import CslibFrontier.Crypto.Computational.SIS.MLKEM.PRFSecurity
import CslibFrontier.Crypto.Protocols.KEM.MLKEM.Security

/-!
# Collected results: ML-KEM (FIPS 203) K-PKE IND-CPA and `MLKEMTransform` ROM IND-CCA2
-/

register_result "mlkem-kpke-ideal-coins-ind-cpa" where
  title := "Uncompressed ideal-coin K-PKE is IND-CPA secure under two Module-LWE assumptions"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.MLKEM.indCPA_kpkeIdealCoins_of_decisionModuleLWEWith
  ]
  scope := "Intermediate uniform strict-PPT asymptotic step toward Kyber v3.02 Theorem 1 \
    (AvanziEtAl2021 §4.4, eq. (6), pp. 21–22; NISTFIPS203 K-PKE). For any polynomial-time \
    parameter schedule P : ℕ → Params with DecisionModuleLWEWith at both the k × k key shape \
    (η₁ secrets and errors) and the (k + 1) × k ciphertext shape (η₁ secrets, η₂ errors) under \
    cbdLaw, the uncompressed word-level family kpke P is WordPKE.INDCPA. Deviations from full \
    FIPS 203 / Kyber Theorem 1: noise is drawn directly from fair coins rather than a PRF, public \
    keys carry the sampled matrix (within total variation distance k * k * n / 2 ^ κ of uniform) \
    rather than a seed ρ expanded by XOF, ciphertexts are uncompressed, and adversaries have no \
    XOF or G random oracle."

register_result "mlkem-kpke-prf-expansion-ind-cpa" where
  title := "PRF-expanded uncompressed K-PKE is IND-CPA secure under Module-LWE and PRF security"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.MLKEM.indCPA_kpkePRF_of_decisionModuleLWEWith
  ]
  scope := "Intermediate uniform strict-PPT asymptotic step adding PRF seed expansion \
    (PseudorandomFunctionOver on κ-bit keys, nonceLen-bit counter words, and prfLen-bit outputs) \
    to K-PKE under the same two DecisionModuleLWEWith assumptions (k × k and (k + 1) × k with \
    cbdLaw). Proves WordPKE.INDCPA for kpkePRF P F without ciphertext compression, XOF matrix \
    seed expansion, or XOF/G random oracles."

register_result "mlkem-transform-rom-ind-cca2" where
  title := "Word-level ML-KEM Fujisaki–Okamoto transform is classical-ROM IND-CCA2 secure"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.MLKEM.mlkem_rom_indcca2_of_indCPA,
    Cslib.Crypto.MLKEM.mlkemTransform_kpkeIdealCoins_romINDCCA_of_decisionModuleLWEWith
  ]
  scope := "Library-original uniform strict oracle-PPT classical-ROM IND-CCA2 security \
    (MLKEMROMINDCCA) for MLKEMTransform (after HofheinzHoevelmannsKiltz2017 §3 and NISTFIPS203 \
    §6–§7). mlkem_rom_indcca2_of_indCPA upgrades any efficient, WordPKE.INDCPA, negligibly \
    δ-correct WordPKE using a fixed polytime public-key hash H and independent random oracles \
    (G, J) on framed pairs encMLKEMPair; \
    mlkemTransform_kpkeIdealCoins_romINDCCA_of_decisionModuleLWEWith \
    instantiates this on the uncompressed fair-coin family kpke P under the two \
    DecisionModuleLWEWith assumptions and linear-exponent Hoeffding noise budgets. Seeded \
    PRF/XOF expansion, ByteEncode/input validation, and QROM security remain open."
