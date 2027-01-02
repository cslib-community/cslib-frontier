/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Correctness
import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.RogueKey
import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Separation

/-!
# Collected results: Salted random-oracle multi-message aggregate signatures in AI-ROM and BF-ROM
-/

register_result "airom-salted-aggregate-sig-correctness" where
  title := "Salted BGLS multi-message aggregate signature correctness and uniqueness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggVerify_sign,
    Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggVerify_perm,
    Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggVerify_combineTwo,
    Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggVerify_combine_of_verify,
    Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggVerify_combine_sign,
    Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggVerifyMultiset_combineMultiset_of_verify,
    Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggSig_unique
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedAggregateSig.isQueryBounded_saltedAggExp,
    Cslib.Crypto.AIROM.SaltedAggregateSig.isQueryBounded_saltedAggKoaExp
  ]
  review := .recorded
  scope := "Library-original formalization of Boneh-Gentry-Lynn-Shacham (BGLS) salted \
    random-oracle multi-message aggregate signatures over a finite field F and abstract bilinear \
    pairing pair : G0 -> G1 -> Gt with salted RO hash H (a, (pk, m)) in G0 and distinct-entry \
    verification (items.Nodup). Covers individual signing (sk * H (a, (sk * g1, m))), \
    list/incremental/multiset aggregation, order-invariant verification (saltedAggVerify_perm), \
    incremental re-aggregation of disjoint verified individual or aggregate signatures \
    (saltedAggVerify_combineTwo), hierarchical list and multiset aggregation \
    (saltedAggVerify_combine_of_verify, saltedAggVerifyMultiset_combineMultiset_of_verify), \
    multi-signer honest correctness (saltedAggVerify_combine_sign), aggregate signature uniqueness \
    when sigma |-> pair sigma g1 is injective (saltedAggSig_unique), and experiment query bounds \
    ((q + 1) * T + q + maxAgg and T + maxAgg)."

register_result "airom-salted-aggregate-sig-rogue-key" where
  title := "Rogue-key and duplicate-entry necessity counterexamples for aggregate signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedAggregateSig.rawAggVerify_rogueKey,
    Cslib.Crypto.AIROM.SaltedAggregateSig.succProbability_rogueKeyAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedAggregateSig.uncheckedAggVerify_dup_charTwo,
    Cslib.Crypto.AIROM.SaltedAggregateSig.uncheckedAggVerify_dup_malleability
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedAggregateSig.isQueryBounded_rogueKeyAdversary
  ]
  review := .recorded
  scope := "Necessity witnesses for both rogue-key safeguards: (1) omitting pk from the \
    random-oracle input (H (a, m) instead of H (a, (pk, m))) lets the zero-advice (S = 0), \
    zero-RO-query (T = 0) rogue-key adversary choose pk2 = -pk1 and output \
    ([(pk1, m0), (-pk1, m0)], (a, 0)), breaking rawAggKoaGame with exact probability 1 for any \
    salt space Salt and any maxAgg >= 2 even with items.Nodup enforced whenever g1 != -g1; \
    (2) omitting items.Nodup even with (pk, m) domain separation lets (a, 0) verify on \
    [(pk1, m0), (pk1, m0)] in characteristic 2 and lets any single verified signature double into \
    a repeated-entry aggregate in any characteristic."

register_result "airom-salted-aggregate-sig-bfrom-reduction" where
  title := "BF-ROM aggregate EUF-CMA and EUF-KOA reductions for salted BGLS aggregate signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedAggregateSig.bfrom_saltedAgg_le,
    Cslib.Crypto.AIROM.SaltedAggregateSig.bfrom_saltedAggKoa_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM adaptive q-signing-query EUF-CMA and key-only EUF-KOA \
    reductions for salted BGLS multi-message aggregate signatures (max aggregate size maxAgg) over \
    a bilinear pairing with homomorphism psi : G1 -> G0 satisfying forall pk, \
    pair (psi pk) g1 = pair g0 pk (covering Type-1 symmetric and Type-2 bilinear pairings). On \
    every good salt outside O.fixed.image Prod.fst, decomposes the salt-a slice into an \
    independent uniform scalar table rOther on non-challenge public keys and a fresh uniform \
    challenge-key oracle, then applies SaltedFDH.bfrom_saltedFdh_le (at P = 0, Salt = Unit, \
    signing budget q + (maxAgg - 1)) through a query-preserving adapter (including T = 0) and \
    reparameterizes to the trapdoor-free co-CDH target games saltedAggCDHGame / \
    saltedAggKoaCDHGame (receiving only (sk * g0, sk * g1, y)). Proves \
    P / |Salt| + (1 + (maxAgg - 1) * T) / |G0| + ((q + 1) * T) * Pr[saltedAggCDHGame] (EUF-CMA) \
    and P / |Salt| + (1 + (maxAgg - 1) * T) / |G0| + T * Pr[saltedAggKoaCDHGame] (EUF-KOA), \
    valid across all boundaries P = 0, T = 0, q = 0, maxAgg = 0, and |Salt| = 1."

register_result "airom-salted-aggregate-sig-airom-bounds" where
  title := "AI-ROM presampling reduction steps and pure-ROM bounds for salted aggregate signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedAggregateSig.airom_saltedAgg_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedAggregateSig.airom_saltedAgg_le_two_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedAggregateSig.airom_saltedAgg_zero_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedAggregateSig.airom_saltedAggKoa_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedAggregateSig.airom_saltedAggKoa_le_two_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedAggregateSig.airom_saltedAggKoa_zero_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedAggregateSig.negligible_airom_saltedAgg_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedAggregateSig.negligible_airom_saltedAggKoa_of_cdh_le
  ]
  review := .recorded
  scope := "Intermediate reduction steps (not standalone computational co-CDH security theorems; \
    tracked in #25914) lifting the BF-ROM reductions via airom_to_bfrom_search_of_le for 1 <= P \
    and 0 < slack, plus junk-free S = 0 pure-ROM corollaries (no P or slack, via \
    airomGame_zero_advice_eq_bfromGame) and sharp Filter.Eventually Negligible lifts at the single \
    balanced budget P* = (S n + n + 1) * ((q n + 1) * T n + q n + maxAgg n) (EUF-CMA) and \
    (S n + n + 1) * (T n + maxAgg n) (EUF-KOA). Exact positive sufficient asymptotic hypotheses: \
    PolynomiallyBounded q (EUF-CMA only), PolynomiallyBounded maxAgg, PolynomiallyBounded T, \
    Negligible ((S n + 1) / |Salt n|), Negligible (1 / |G0 n|), Negligible eps_cdh, eventually \
    (A n).IsQueryBounded (T n), and eventually hCdhBound (no exponential lower bounds on |Salt n| \
    or |G0 n|, and no size bounds needed on G1 n, Gt n, or M n). \
    Each theorem bounds the proof-built co-CDH target game directly without an adversary \
    efficiency class or reduction efficiency certificate; standalone computational co-CDH \
    aggregate security remains open (#25914), and for T >= 1 and maxAgg >= 1 hCdhBound requires \
    P n < |G0 n|. Closed T = 1 concrete (ZMod 257), asymptotic (prime-order ZMod (p n)), and \
    ZMod 5 multi-signer cheating/forgery witnesses appear in Bounds.lean."

register_result "airom-salted-aggregate-sig-unsalted-separation" where
  title := "Unsalted preprocessing forgery attack and salted separation for aggregate signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedAggregateSig.succProbability_unsaltedAggForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedAggregateSig.succProbability_unsaltedAggKoaForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedAggregateSig.salted_vs_unsalted_aggregate_sig_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedAggregateSig.isQueryBounded_unsaltedAggForgeAdversary,
    Cslib.Crypto.AIROM.SaltedAggregateSig.isQueryBounded_unsaltedAggKoaForgeAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing forgers (unsaltedAggForgeAdversary and \
    unsaltedAggKoaForgeAdversary) break unsalted (Salt = Unit) aggregate signatures with exact \
    probability 1 whenever |F* -> G0| <= 2 ^ S and 1 <= maxAgg (encoding u |-> H ((), (u * g1, \
    m0)) in S advice bits, with no injectivity assumption on g1 or pair). Yields the concrete \
    ZMod 11 separation witness salted_vs_unsalted_aggregate_sig_separation (= 1 unsalted vs \
    < 1 / 4 with Salt = BitString 16, M = BitString 4, S = 35, q = 1, maxAgg = 2, T = 0)."
