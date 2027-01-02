/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Anonymity

/-!
# Collected results: VOLE-IHAT malicious-anchor anonymity
-/

register_result "vole-ihat-malicious-anchor-anonymity" where
  title := "Concrete ROM malicious-anchor anonymity bounds for VOLE-IHAT"
  topic := "cryptography"
  original := true
  sources := [
    { paper := Katz2026MOLE,
      theorem := "Definition 3 and Theorem 2 (malicious-anchor anonymity)",
      locator := "Working draft (Dec 2026), Sections 2.2 and 3.2" },
    { paper := FlaminiEtAl2026,
      theorem := "Issuer-hiding anonymous credentials background",
      locator := "ePrint 2026/870" }
  ]
  theorems := [
    Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhat_anonymity_le,
    Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhat_anonymity_twoWorld_le,
    Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhat_anonymity_pow_two_le
  ]
  corollaries := [
    Cslib.Crypto.AnonymousToken.VoleIHAT.eval_romDef3WorldGame_eq_bind_realPVGame,
    Cslib.Crypto.AnonymousToken.VoleIHAT.isCostBounded_romDef3ToPV_prove,
    Cslib.Crypto.AnonymousToken.VoleIHAT.isCostBounded_romDef3ToPV_ro
  ]
  review := .recorded
  scope := "Concrete query-bounded Definition 3 malicious-anchor anonymity reduction for \
    voleIhatScheme in the classical random-oracle model for external oracles (Com, Tag, Derive) \
    and internal Pi_VitH oracle H (modeled lazily via Cslib.memoize). Assuming \
    VoleVitH.SatisfiesPrefixUnpredictableZK (Definition 6) for any Boolean relation R matching \
    (p.vith O).rel x w.2 ∧ w.1 = prefixOfKey w.2.key at query budgets (qRedeem + 2, qH') and \
    balanced key-to-prefix fibers Nat.card {k | prefixOfKey k = wHat} * |Prefix| ≤ |Key|, proves \
    the bit-guessing anonymity bound ε_zk + qH' / |Prefix| + 2 * (1 + 2 * (qCom + qDerive)) / \
    |Key| (voleIhat_anonymity_le), the two-world distinguishing form with factor 2 \
    (voleIhat_anonymity_twoWorld_le), and the |Key| = 2^κ, |Prefix| = 2^128 specialization \
    (voleIhat_anonymity_pow_two_le). Corollaries establish the exact distributional bridge from \
    romDef3WorldGame to VoleVitH.realPVGame (eval_romDef3WorldGame_eq_bind_realPVGame) and the \
    exact (qRedeem + 2, qH') query-budget translations. Model boundaries: external (Com, Tag, \
    Derive) are sampled eagerly up to show-counter cap maxCtr (returning default for ctr ≥ \
    maxCtr, matching p.maxShowsCap = some maxCtr); client keys (key₀, key₁) are pre-sampled \
    uniformly at setup; and the result is query-bounded without an adversary runtime class. \
    Marked original := true because Katz2026MOLE is an unpublished working draft with no public \
    URL, with FlaminiEtAl2026 cited as public background; concrete Keccak-p[800, 12] \
    indifferentiability and end-to-end composition with FAEST v3 VitH Theorem 3 remain open \
    under #24661."
