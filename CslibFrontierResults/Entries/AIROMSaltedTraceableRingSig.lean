/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig
import CslibFrontierResults.Registry

/-!
# Collected results: Salted random-oracle traceable ring signatures in AI-ROM and BF-ROM
-/

open Cslib.Crypto.AIROM.SaltedTraceableRingSig in
register_result "airom-salted-traceable-ring-sig-correctness" where
  title := "Salted traceable ring signature verification and tracing correctness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    saltedTrsVerify_sign,
    saltedTrsTrace_sign_sign_same_msg,
    saltedTrsTrace_sign_sign_diff_msg,
    saltedTrsTrace_sign_sign_diff_signer,
    saltedTrsTrace_sign_sign_diff_signer_same_msg
  ]
  review := .recorded
  scope := "Library-original formalization of a salted random-oracle variant of Fujisaki and \
    Suzuki (PKC 2007) traceable ring signatures over an additive ZMod q-module (G, g) with ring \
    size n < q and issue tag L = (issue, ring). Covers domain-separated salted RO H : Salt x \
    (BaseQuery + ChalQuery) -> G x ZMod q, pure and oracle-aided signing/verification/tracing \
    (returning independent, linked, or accused pk), exact verification correctness, exact tracing \
    correctness under non-collision of H_2/tag-curve evaluations, uniform-RO tracing failure \
    bounds (<= 1 / |G|), and exact query-count bounds for all four security experiments."

open Cslib.Crypto.AIROM.SaltedTraceableRingSig in
register_result "airom-salted-traceable-ring-sig-tag-linkability" where
  title := "Unconditional BF-ROM and AI-ROM tag-linkability of salted traceable ring signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    bfrom_saltedTrsTagLink_le,
    airom_saltedTrsTagLink_le,
    airom_saltedTrsTagLink_le_two,
    airom_saltedTrsTagLink_zero_le,
    negligible_airom_saltedTrsTagLink
  ]
  corollaries := [
    prob_saltedTrsTrace_sign_diff_msg_ne_accused_le,
    prob_saltedTrsTrace_sign_diff_signer_same_msg_ne_indep_le
  ]
  review := .recorded
  scope := "Unconditional (zero computational assumption) tag-linkability for salted TRS over an \
    additive ZMod q-module (G, g) with g != 0 (no cyclicity needed) and arbitrary adversarially \
    chosen rings. Proves via pigeonhole over n ring indices and lazy fresh-miss latching on H_3 \
    that outputting n + 1 verifying, pairwise-independent signatures under one issue tag succeeds \
    with probability at most P / |Salt| + (T + 2 * n + 3) / q in (P, T)-BF-ROM, lifted to \
    (S, T)-AI-ROM (1 <= P, 0 < slack), a junk-free S = 0 pure-ROM corollary, and a sharp \
    Filter.Eventually Negligible theorem."

register_result "airom-salted-traceable-ring-sig-unforgeability" where
  title := "BF-ROM and AI-ROM adaptive unforgeability reduction steps for salted TRS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedTraceableRingSig.bfrom_saltedTrsForge_zero_le,
    Cslib.Crypto.AIROM.SaltedTraceableRingSig.bfrom_saltedTrsForge_le,
    Cslib.Crypto.AIROM.SaltedTraceableRingSig.airom_saltedTrsForge_le_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedTraceableRingSig.airom_saltedTrsForge_le_two_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedTraceableRingSig.airom_saltedTrsForge_zero_le_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedTraceableRingSig.negligible_airom_saltedTrsForge_of_dlog_le
  ]
  review := .recorded
  scope := "Unconditional zero-query key-only bound (bfrom_saltedTrsForge_zero_le: P / |Salt| + \
    1 / q) plus concrete (P, T)-BF-ROM and (S, T)-AI-ROM adaptive qSign-signing-query EUF-CMA \
    reduction steps to the trapdoor-free single-key forking DLog game saltedTrsForgeDLogGame, \
    using special-HVZK signing simulation and 2-special soundness extraction on a re-randomized \
    ring (ring j = pkStar + r j * g). Intermediate reduction steps, not standalone computational \
    DLog security theorems: AIROMAdversary is query-bounded only without an adversary efficiency \
    class or reduction efficiency certificate, and conditional theorems bound the proof-built \
    saltedTrsForgeDLogGame directly (tracked in #25914). For T >= 1, a non-trivial hDLog bound \
    requires P < q."

register_result "airom-salted-traceable-ring-sig-exculpability" where
  title := "BF-ROM and AI-ROM adaptive exculpability reduction steps for salted TRS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedTraceableRingSig.bfrom_saltedTrsExculp_le,
    Cslib.Crypto.AIROM.SaltedTraceableRingSig.airom_saltedTrsExculp_le_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedTraceableRingSig.airom_saltedTrsExculp_le_two_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedTraceableRingSig.airom_saltedTrsExculp_zero_le_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedTraceableRingSig.negligible_airom_saltedTrsExculp_of_dlog_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM and (S, T)-AI-ROM adaptive qSign-signing-query exculpability \
    (framing resistance) reduction steps for salted TRS against arbitrary adversary-chosen rings \
    containing the honest key pkStar = skStar * g (injective ring on the framing output). Splits \
    winning runs into unbound-signature hits (<= Q / q), H_2 line collisions (<= Q * (n^2 + \
    Q * n^3) / q), and a good-event branch reduced via special-HVZK simulation and forking to the \
    trapdoor-free game saltedTrsExculpDLogGame. Intermediate reduction steps, not standalone \
    computational DLog security theorems (tracked in #25914); for T >= 1, hDLog requires P < q."

register_result "airom-salted-traceable-ring-sig-anonymity" where
  title := "BF-ROM and AI-ROM adaptive signer-anonymity reduction steps for salted TRS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedTraceableRingSig.bfrom_saltedTrsAnon_le,
    Cslib.Crypto.AIROM.SaltedTraceableRingSig.airom_saltedTrsAnon_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedTraceableRingSig.airom_saltedTrsAnon_zero_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedTraceableRingSig.negligible_airom_saltedTrsAnon_of_ddh_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM and (S, T)-AI-ROM adaptive qSign-signing-query distinct-issue \
    signer-anonymity reduction steps for salted TRS, with a single balanced presampling budget \
    trsDistBudget (S k) T_exp k |Salt k| k in the asymptotic lift. Reduces via special-HVZK \
    signing simulation and lazy single-point planting on H_1 (n * (qSign + 1) * (T + 1) slots, \
    or 0 when n = 0) to the trapdoor-free DDH game saltedTrsAnonDDHGame. Intermediate reduction \
    steps, not standalone computational DDH security theorems (tracked in #25914); for T >= 1, \
    hDDH requires P < q."

register_result "airom-salted-traceable-ring-sig-unsalted-separation" where
  title := "Unsalted preprocessing forgery attack and salted separation for TRS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedTraceableRingSig.succProbability_unsaltedTrsForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedTraceableRingSig.salted_vs_unsalted_trs_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedTraceableRingSig.isQueryBounded_unsaltedTrsForgeAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing forger unsaltedTrsForgeAdversary breaks unsalted \
    (Salt = Unit) TRS with exact probability 1 whenever 0 < n < q and |(Fin n -> G) -> \
    SaltedTRSSig G q n| <= 2 ^ S. Concrete 2-member ring witness salted_vs_unsalted_trs_separation \
    at n = 2, q = 11, G = ZMod 11, g = 1, Issue = Unit, M = Unit, S = 2100, qSign = 0, T = 0: \
    = 1 unsalted (Salt = Unit) vs unconditionally < 1 / 4 salted (Salt = BitString 20). \
    Separation.lean also provides closed private example non-vacuity and winning/distinguishing \
    witnesses for every public security game and experiment."
