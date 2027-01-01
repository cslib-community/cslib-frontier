/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig

/-!
# Collected results: Salted random-oracle linkable ring signatures in AI-ROM and BF-ROM
-/

register_result "airom-salted-lrs-correctness" where
  title := "Verification, linkability correctness, and double-sign linkability soundness for \
    salted random-oracle linkable ring signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.saltedLrsVerify_sign,
    Cslib.Crypto.AIROM.saltedLrsLink_sign_sign,
    Cslib.Crypto.AIROM.saltedLrsLink_of_binds
  ]
  corollaries := [
    Cslib.Crypto.AIROM.keyImage_saltedLrsSign,
    Cslib.Crypto.AIROM.saltedLrsBinds_sign,
    Cslib.Crypto.AIROM.keyImage_eq_of_binds,
    Cslib.Crypto.AIROM.ne_of_binds_of_link_false,
    Cslib.Crypto.AIROM.run_saltedLrsVerifyComp,
    Cslib.Crypto.AIROM.run_saltedLrsSignComp
  ]
  review := .recorded
  scope := "Library-original formalization in \
    CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.{Defs,Comp} of a CryptoNote / \
    LSAG-style linkable ring signature over a salted random oracle H : Salt x (Tg + ChalIn) -> R \
    with deterministic key image I = sk * toPt (H (a, inl (tagImg pk))) and cyclic salted ring \
    challenges c (j + 1) = toSc (H (a, inr (ring, I, m, s j * g + c j * ring j, \
    s j * h (ring j) + c j * I))). saltedLrsVerify_sign proves exact verification correctness at \
    every signer position for every oracle, salt, message, nonce, and filler responses; \
    saltedLrsLink_sign_sign proves that two honest signatures by the same secret key link across \
    arbitrary rings (of arbitrary sizes), messages, and positions; saltedLrsLink_of_binds proves \
    that for a nonzero generator in a torsion-free module any two signatures bound to the same \
    public key (pk = x * g and key image x * h(pk)) link, so unlinked bound signatures name \
    distinct public keys. The binding relation is the statement of the ring proof; its \
    extraction from a valid signature (forking) is not formalized."

register_result "airom-salted-lrs-bounds" where
  title := "Concrete BF-ROM and AI-ROM unforgeability and anonymity bounds for salted \
    random-oracle linkable ring signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedLrsForge_le,
    Cslib.Crypto.AIROM.bfrom_saltedLrsAnon_le,
    Cslib.Crypto.AIROM.airom_saltedLrsForge_le,
    Cslib.Crypto.AIROM.airom_saltedLrsForge_le_two,
    Cslib.Crypto.AIROM.airom_saltedLrsAnon_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.bfrom_salted_search_le,
    Cslib.Crypto.AIROM.bfrom_salted_dist_le,
    Cslib.Crypto.AIROM.airom_saltedLrsForge_le_of_advice_eq_zero,
    Cslib.Crypto.AIROM.airom_saltedLrsAnon_le_of_advice_eq_zero,
    Cslib.Crypto.AIROM.isQueryBounded_saltedLrsForgeExperiment,
    Cslib.Crypto.AIROM.isQueryBounded_saltedLrsAnonExperiment
  ]
  review := .recorded
  scope := "Library-original bounds in \
    CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.{SaltFresh,Games,Bounds}. A generic \
    salt-freshness reduction shows that for every experiment over an oracle Salt x E -> R that \
    samples a uniform salt a and runs a salt-indexed body, every P-bit-fixing oracle yields \
    success probability (resp. distinguishing advantage) at most P / |Salt| + eps whenever \
    every salt-fresh P-bit-fixing oracle (no fixed coordinate at the experiment salt) yields at \
    most eps, since at most P salts carry a fixed coordinate. It is instantiated for the \
    adaptive q-signing-query fixed-ring unforgeability experiment and the one-shot \
    signer-anonymity experiment, with experiment query counts (q + 1) * T + (4 * q + 2) * n and \
    2 * T + 4 * n. Unforgeability lifts to the AI-ROM through the multiplicative CDGS search \
    presampling theorem for every 1 <= P and 0 < slack, with factor-2 form \
    2 * (P / |Salt| + eps) + 2 ^ (-slack) when (S + slack) * T_exp <= P; anonymity lifts \
    through the additive distinguishing presampling theorem. S = 0 corollaries reduce to the \
    plain random-oracle premise with no salt or presampling terms. Every bound is conditional \
    on an adversary-indexed salt-fresh BF-ROM premise, which is assumed, not derived from a \
    computational assumption on the group."

register_result "airom-salted-lrs-asymptotic" where
  title := "Asymptotic AI-ROM unforgeability and anonymity for salted random-oracle linkable \
    ring signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.negligible_airom_saltedLrsForge,
    Cslib.Crypto.AIROM.negligible_airom_saltedLrsAnon
  ]
  corollaries := [
    Cslib.Crypto.AIROM.toyLrsForge_lt_of_queryBounded_one,
    Cslib.Crypto.AIROM.toyLrsAnon_lt_of_queryBounded_one
  ]
  review := .recorded
  scope := "Library-original Negligible lifts in \
    CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Asymptotic with every adversary \
    hypothesis required only eventually. Unforgeability uses the factor-2 search form with the \
    single linear budget (S k + k + 1) * T_exp k and needs only Negligible (S k / |Salt k|) and \
    a negligible salt-fresh forging bound, with no polynomial-factor family; anonymity uses the \
    polynomial-factor family of PolyLift. The T = 1 examples in \
    CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Examples instantiate the concrete \
    bounds over ZMod 5 with ring size 2 and Salt = BitString 20 under salt-fresh premises."

register_result "airom-salted-lrs-separation" where
  title := "Salted vs. unsalted AI-ROM separation for random-oracle linkable ring signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.saltFreshSearchBound_saltedLrsForge_zero,
    Cslib.Crypto.AIROM.succProbability_unsaltedLrsTableAdversary_eq_one,
    Cslib.Crypto.AIROM.salted_vs_unsalted_lrs_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.isQueryBounded_unsaltedLrsTableAdversary,
    Cslib.Crypto.AIROM.card_toyLrsDomain
  ]
  review := .recorded
  scope := "Library-original separation in \
    CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Separation. For ring size 1 and an \
    injective challenge decoder, saltFreshSearchBound_saltedLrsForge_zero proves unconditionally \
    that every zero-query online adversary forges against every salt-fresh bit-fixing oracle \
    with probability at most 1 / |R|. Without salt, the zero-query whole-table adversary stores \
    the oracle in its advice, recovers the signer key through a discrete-logarithm map, and \
    signs honestly, forging with probability exactly 1 for every key generator. Over \
    K = G = R = Tg = ZMod 5 with generator 1, S = 1500, and no signing queries, \
    salted_vs_unsalted_lrs_separation shows unsalted forging probability 1 versus salted \
    forging probability below 1 / 2 with Salt = BitString 20 for every zero-query adversary."
