/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Scheme
import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Security

/-! # Collected results for Boneh–Boyen selective-ID IBE (`BB1`) -/

register_result "boneh-boyen-bb1-selective-id" where
  title := "Boneh–Boyen selective-ID IBE (depth 1) under Decision BDH"
  topic := "cryptography"
  sources := [
    { paper := BonehBoyen2011,
      theorem := "Theorem 4.1",
      locator := "Section 4.2 (construction in Section 4.1; assumption in Section 3.1)" }
  ]
  theorems := [
    Cslib.Crypto.FullDecodablePairingGroupFamily.bb1WordIBE_ibeSelectiveOn
  ]
  corollaries := [
    Cslib.Crypto.FullDecodablePairingGroupFamily.bb1WordScheme_correct,
    Cslib.Crypto.FullDecodablePairingGroupFamily.isPPT_bb1ToDBDH,
    Cslib.Crypto.FullDecodablePairingGroupFamily.advantage_bb1WordIBE_le_dbdh
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet AI agent review (agent review, not human review) on PR #10937 \
    (https://github.com/cslib-community/cslib-frontier/pull/10937#issuecomment-7454572082) \
    checked BonehBoyen2011 (authors' full version dated March 21, 2011, bbibe.pdf, Sections 2.1, \
    2.2, 3.1, 3.4, 4.1, and 4.2, Theorem 4.1) against bb1WordIBE and \
    bb1WordIBE_ibeSelectiveOn at 5595d779eb."
  scope := "Proves standard-model selective-ID semantic security (Encryption.IBESelectiveOn) of \
    the depth-1 word-level Boneh–Boyen scheme bb1WordIBE under PairingGroupFamily.DecisionBDH over \
    any FullDecodablePairingGroupFamily (G₀, G₁, and GT equipped with canonical polynomial-time \
    binary decoders, taking G₀ for the paper's Ĝ and G₁ for G and keeping (g₁₀, h₀) in msk). \
    Deviations from BonehBoyen2011 Theorem 4.1: (1) depth 1 only (the general-ℓ HIBE is tracked \
    under #5739 and not planned for registration here); (2) identities are all canonical binary \
    residues < q including 0; (3) group parameters are fixed deterministically by \
    PMF.pure (description n) with polynomially bounded encDesc length; (4) exponents use \
    sampleExp, adding Q n / 2 ^ n to the factor-2 two-world bound (where 2 reflects the \
    two-world advantage vs |Pr[b = b'] - 1/2|); (5) A receives n, saved state, mpk, and \
    ciphertext words without description n (the same convention as BLSSecurity; since description \
    is not assumed computable, A learns description n only if it can compute it); and (6) GT \
    plaintexts are masked directly by m + s • e₁₂ rather than wrapped with a KDF and cipher \
    (BonehShoup2023 E_BB, Theorem 15.7 remains open in #5739)."
