/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.KeyPrivacy
import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.KeyPrivacyAIROM
import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.DelegatorUnforge
import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.ProxyUnforge
import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.Separation

/-!
# Collected results: Salted random-oracle unidirectional proxy re-signatures in AI-ROM and BF-ROM
-/

register_result "airom-salted-proxy-resig-defs" where
  title := "Exact verification and re-signing correctness for salted proxy re-signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedProxyReSig.verifyDirect_sign,
    Cslib.Crypto.AIROM.SaltedProxyReSig.verifyReSigned_reSign_of_verifyDirect,
    Cslib.Crypto.AIROM.SaltedProxyReSig.verifyReSigned_reSign_sign,
    Cslib.Crypto.AIROM.SaltedProxyReSig.verifyReSigned_iff_honest,
    Cslib.Crypto.AIROM.SaltedProxyReSig.extractDirect_of_verifyReSigned,
    Cslib.Crypto.AIROM.SaltedProxyReSig.reKey_eq_of_verifyReSigned_sub
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedProxyReSig.verifyDirect_iff,
    Cslib.Crypto.AIROM.SaltedProxyReSig.verifyDirect_unique,
    Cslib.Crypto.AIROM.SaltedProxyReSig.verifyReSigned_unique
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle unidirectional proxy \
    re-signatures over an abstract bilinear pairing group PrsPairing SK PK X GT with \
    domain-separated random oracle H : Salt x ReSigTag PK M -> X (tagSign (pk, m) and \
    tagDeleg (pkA, pkB)). Proves exact direct verification correctness and uniqueness, exact \
    re-signing correctness for any valid delegatee signature under pkA using non-interactive \
    rk_{A->B} = sgn skB (H (a, tagDeleg (pkA, pkB))), exact characterization of honest re-signed \
    signatures, and algebraic extraction lemmas for limited-proxy unforgeability and \
    non-transferability."

register_result "airom-salted-proxy-resig-key-privacy-bfrom" where
  title := "Unconditional BF-ROM unknown-PK re-signing key privacy for salted proxy re-signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedProxyReSig.bfrom_keyPriv_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedProxyReSig.isQueryBounded_keyPrivRealExp,
    Cslib.Crypto.AIROM.SaltedProxyReSig.isQueryBounded_keyPrivIdealExp
  ]
  review := .recorded
  scope := "Unconditional (information-theoretic) (P, T)-BF-ROM unknown-PK re-signing key \
    pseudorandomness (key-anonymity) bound proving that re-signing keys rk_{A->B} are \
    indistinguishable from uniform elements of X with advantage at most \
    P / (|Salt| * |Hidden|) + T / |Hidden| for all P, T : Nat across delegatee (view (a, skB, rk) \
    with (skA, pkA) hidden), delegator (view (a, skA, rk) with (skB, pkB) hidden), and \
    two-party eavesdropping proxy (view (a, (), rk) with both keypairs hidden) specs whenever \
    G.pkOf is injective."

register_result "airom-salted-proxy-resig-key-privacy-airom" where
  title := "Unconditional AI-ROM and pure-ROM unknown-PK re-signing key privacy for salted PRS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedProxyReSig.airom_keyPriv_exp_le,
    Cslib.Crypto.AIROM.SaltedProxyReSig.airom_keyPriv_le,
    Cslib.Crypto.AIROM.SaltedProxyReSig.airom_keyPriv_sqrt_le,
    Cslib.Crypto.AIROM.SaltedProxyReSig.rom_keyPriv_le,
    Cslib.Crypto.AIROM.SaltedProxyReSig.negligible_airom_keyPriv
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedProxyReSig.bfrom_delegateeKeyPriv_le,
    Cslib.Crypto.AIROM.SaltedProxyReSig.bfrom_delegatorKeyPriv_le,
    Cslib.Crypto.AIROM.SaltedProxyReSig.bfrom_proxyKeyPriv_le
  ]
  review := .recorded
  scope := "Unconditional (S, T)-AI-ROM exponential, linear, and balanced square-root unknown-PK \
    re-signing key-privacy bounds (for all 1 <= P and 0 < slack), junk-free S = 0 pure-ROM bound \
    T / |Hidden|, named unknown-PK delegatee/delegator/two-party proxy BF-ROM corollaries, sharp \
    Filter.Eventually asymptotic Negligible lift, and a closed T = 1 non-vacuity witness."

register_result "airom-salted-proxy-resig-delegator-unforge" where
  title := "Exact SaltedFDH bridge for delegator unforgeability and non-transferability"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedProxyReSig.delegatorLoop_eq_saltedFdhLoop,
    Cslib.Crypto.AIROM.SaltedProxyReSig.delegatorExp_eq_saltedFdhExp,
    Cslib.Crypto.AIROM.SaltedProxyReSig.delegatorGame_eq_saltedFdhGame
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedProxyReSig.isQueryBounded_delegatorExp,
    Cslib.Crypto.AIROM.SaltedProxyReSig.succProbability_delegatorCoCdhGame_const
  ]
  review := .recorded
  scope := "Exact bridge identifying adaptive delegator unforgeability and non-transferability \
    (forging direct signatures under pkB or unauthorized re-signing keys rk_{C->B} after adaptive \
    direct-signing and re-key queries) with SaltedFDH over prsPerm G, plus exact query bounds \
    and a closed 1 / |X| non-vacuity witness for delegatorCoCdhGame."

register_result "airom-salted-proxy-resig-proxy-unforge" where
  title := "Pointwise SaltedFDH bridge for limited-proxy / delegatee unforgeability"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedProxyReSig.prob_run_proxyExp_le_saltedFdhExp,
    Cslib.Crypto.AIROM.SaltedProxyReSig.bfrom_proxyExp_le_saltedFdhExp
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedProxyReSig.isQueryBounded_proxyExp,
    Cslib.Crypto.AIROM.SaltedProxyReSig.succProbability_proxyCoCdhGame_const
  ]
  review := .recorded
  scope := "Exact pointwise and BF-ROM bridge embedding adaptive limited-proxy unforgeability (a \
    semi-trusted proxy even colluding with delegator B forging a re-signed signature attributed \
    to honest delegatee A on a fresh message) into SaltedFDH over prsPerm G, plus query bounds \
    and a closed 1 / |X| non-vacuity witness for proxyCoCdhGame via constProxyForger."

register_result "airom-salted-proxy-resig-bounds" where
  title := "BF-ROM and AI-ROM unforgeability and non-transferability bounds for salted PRS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedProxyReSig.bfrom_delegatorUnforge_le,
    Cslib.Crypto.AIROM.SaltedProxyReSig.airom_delegatorUnforge_le_of_coCdh_le,
    Cslib.Crypto.AIROM.SaltedProxyReSig.airom_delegatorUnforge_le_two_of_coCdh_le,
    Cslib.Crypto.AIROM.SaltedProxyReSig.rom_delegatorUnforge_le_of_coCdh_le,
    Cslib.Crypto.AIROM.SaltedProxyReSig.negligible_airom_delegatorUnforge_of_coCdh_le,
    Cslib.Crypto.AIROM.SaltedProxyReSig.bfrom_proxyUnforge_le,
    Cslib.Crypto.AIROM.SaltedProxyReSig.airom_proxyUnforge_le_of_coCdh_le,
    Cslib.Crypto.AIROM.SaltedProxyReSig.airom_proxyUnforge_le_two_of_coCdh_le,
    Cslib.Crypto.AIROM.SaltedProxyReSig.rom_proxyUnforge_le_of_coCdh_le,
    Cslib.Crypto.AIROM.SaltedProxyReSig.negligible_airom_proxyUnforge_of_coCdh_le
  ]
  review := .recorded
  scope := "Reduction steps (not standalone computational security theorems) for adaptive \
    delegator unforgeability & non-transferability and limited-proxy / delegatee unforgeability. \
    Each theorem assumes a bound directly on the proof-built Bellare-Rogaway co-CDH target game \
    (delegatorCoCdhGame / proxyCoCdhGame) without an adversary efficiency class or inverter \
    efficiency witness; computational co-CDH security remains open. Covers concrete BF-ROM, \
    AI-ROM (1 <= P, 0 < slack), junk-free S = 0 pure-ROM, sharp Filter.Eventually Negligible \
    lifts, and closed T = 1 concrete and asymptotic non-vacuity witnesses."

register_result "airom-salted-proxy-resig-separation" where
  title := "Unsalted preprocessing attacks and salted separations for proxy re-signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedProxyReSig.succProbability_unsaltedDelegatorForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedProxyReSig.succProbability_unsaltedTransferForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedProxyReSig.advantage_unsaltedKeyPrivAdversary_ge,
    Cslib.Crypto.AIROM.SaltedProxyReSig.salted_vs_unsalted_delegator_separation,
    Cslib.Crypto.AIROM.SaltedProxyReSig.salted_vs_unsalted_keyPriv_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedProxyReSig.isQueryBounded_unsaltedDelegatorForgeAdversary,
    Cslib.Crypto.AIROM.SaltedProxyReSig.isQueryBounded_unsaltedTransferForgeAdversary,
    Cslib.Crypto.AIROM.SaltedProxyReSig.isQueryBounded_unsaltedKeyPrivAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing adversaries breaking unsalted (Salt = Unit) direct \
    unforgeability (prob 1), non-transferability (prob 1), and re-signing key-privacy \
    (advantage >= 1 - |Hidden| / |X|), paired with concrete salted-vs-unsalted separation \
    witnesses (= 1 vs < 1 / 8 for unforgeability at S = 8, T = 0, Salt = BitString 16; \
    >= 7 / 8 vs < 1 / 4 for delegatee key-privacy at S = 16, T = 0, Salt = BitString 24)."
