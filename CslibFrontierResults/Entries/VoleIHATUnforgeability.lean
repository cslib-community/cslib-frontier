/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Unforgeability

/-!
# Collected results: VOLE-IHAT strong multi-show unforgeability
-/

register_result "vole-ihat-strong-unforgeability" where
  title := "Concrete and uniform oracle-PPT strong multi-show unforgeability reductions for \
    VOLE-IHAT"
  topic := "cryptography"
  original := true
  sources := [
    { paper := Katz2026MOLE,
      theorem := "Definition 2 and Theorem 1 (multi-show unforgeability)",
      locator := "Working draft (Dec 2026), Sections 2-4" },
    { paper := FlaminiEtAl2026,
      theorem := "Issuer-hiding anonymous credentials background",
      locator := "ePrint 2026/870" }
  ]
  theorems := [
    Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhat_strongUnforgeability_le,
    Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhat_strongUnforgeability_sharp_le,
    Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhat_strongUnforgeability_retryTrapdoorSystem_le
  ]
  corollaries := [
    Cslib.Crypto.AnonymousToken.VoleIHAT.satisfiesSimExt_toExtractor_of_candidates,
    Cslib.Crypto.AnonymousToken.VoleIHAT.def2SaltedForger_callBounded,
    Cslib.Crypto.AnonymousToken.VoleIHAT.def2SaltedForgerSharp_callBounded,
    Cslib.Crypto.AnonymousToken.VoleIHAT.isOraclePPTOn_def2SaltedForgerWord,
    Cslib.Crypto.AnonymousToken.VoleIHAT.isOraclePPTOn_def2SaltedForgerSharpWord
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent source check (0 human reviews, posted via \
    @orbitingflea) on 2027-01-02 at f2749d4f8869e28d70f27c0955eb51cd0b91c97e \
    (https://github.com/cslib-community/cslib-frontier/pull/26102#issuecomment-8305497962) \
    checking transitive definitions, adversary class, oracle budgets, and scope qualifications."
  scope := "Concrete and uniform strict oracle-PPT reductions for strong multi-show \
    unforgeability of VOLE-IHAT in the classical random-oracle model for (Com, Tag, Derive) and \
    internal Pi_VitH oracle H. Covers the strengthened Definition 2 game romDef2StrongGame \
    (allowing honest-nullifier reuse across arbitrary contexts) against any B-bounded adversary, \
    reducing to prefix-unpredictable zero knowledge (SatisfiesPrefixUnpredictableZK), \
    oracle-aware simulation extractability (SatisfiesSimExt), UOV trapdoor inversion failure, and \
    salted-UOV INV / PS / salt-collision EUF-CMA bounds for both general straight-line extractors \
    (voleIhat_strongUnforgeability_le, Theorem 1A), Tag-free candidate extractors \
    (voleIhat_strongUnforgeability_sharp_le, Theorem 1B), and retry-cap transfer under \
    UOV.HashAndSign.retryTrapdoorSystem (voleIhat_strongUnforgeability_retryTrapdoorSystem_le, \
    Corollary 1C). Corollaries certify candidate-to-extractor simulation-extractability transfer, \
    exact (q_S, q_H) query budgets, and uniform strict oracle-PPT word realizations \
    (def2SaltedForgerWord and def2SaltedForgerSharpWord). The Derive oracle in \
    VoleOracleTables.toVoleOracles is truncated to ctr < maxCtr (returning default for \
    ctr >= maxCtr, matching p.maxShowsCap = some maxCtr). Marked original := true because \
    Katz2026MOLE is an unpublished working draft with no public URL and the strengthened \
    honest-nullifier-reuse and Tag-free candidate-extractor formulations extend the draft \
    independently, with FlaminiEtAl2026 cited as public background; end-to-end asymptotic \
    composition with concrete FAEST v3 VitH and UOV hardness assumptions remains open under \
    #24661."
