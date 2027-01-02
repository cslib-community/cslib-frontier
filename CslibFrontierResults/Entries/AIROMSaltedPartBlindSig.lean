/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.OmInv
import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.PartialBlindness
import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.Separation

/-!
# Collected results: Salted Partially Blind Signatures in BF-ROM and AI-ROM
-/

register_result "airom-salted-part-blind-sig-correctness" where
  title := "Verification correctness and signature uniqueness for salted partially blind signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsUnblind_blindSign_blind,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsVerify_sign,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsVerify_unblind_blindSign_blind,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsVerify_unique
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle partially blind signatures \
    over an abstract tag-indexed additive group automorphism family f : PK -> Info -> (G ~+ G). \
    Blinding adds f pk info r to H <a, info, m>, blind signing applies (f pk info).symm, and \
    unblinding subtracts r. Proves exact unblinding cancellation \
    (saltedPbsUnblind_blindSign_blind), direct and blind-issued verification correctness \
    (saltedPbsVerify_sign, saltedPbsVerify_unblind_blindSign_blind), and deterministic signature \
    uniqueness for fixed (pk, a, info, m) (saltedPbsVerify_unique)."

register_result "airom-salted-part-blind-sig-partial-blindness" where
  title := "Unconditional partial blindness and distinct-info refutation in AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsBlindDist_eq_uniform,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsTwoSessionView_eq_of_eq_info,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.advantage_saltedPbsTwoSessionGame_eq_zero,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.advantage_saltedPbsPartialBlindnessGame_eq_zero,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.advantage_saltedPbsTwoSessionGame_diffInfo_eq_one,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.advantage_saltedPbsPartialBlindnessGame_diffInfo_eq_one
  ]
  review := .recorded
  scope := "Exact information-theoretic two-session partial blindness for salted partially blind \
    signatures in both fixed-oracle and (S, T)-AI-ROM settings. For any adversarial signer S* \
    (concurrent joint formulation subsuming adaptive sequential malicious signers for this 2-move \
    protocol, since user blinded elements do not depend on signer replies) and \
    distinguisher D*, when both challenge messages share common info0 = info1, the blinded \
    queries are independent uniform elements of G and the two-session views are identical as PMFs \
    (saltedPbsTwoSessionView_eq_of_eq_info), yielding exact advantage 0 \
    (advantage_saltedPbsTwoSessionGame_eq_zero, advantage_saltedPbsPartialBlindnessGame_eq_zero). \
    Conversely, whenever info0 != info1, the honest signer and diffInfoDistinguisher achieve \
    exact advantage 1 (advantage_saltedPbsTwoSessionGame_diffInfo_eq_one, \
    advantage_saltedPbsPartialBlindnessGame_diffInfo_eq_one)."

register_result "airom-salted-part-blind-sig-ominv" where
  title := "Lazy challenge-vector one-more-inversion soundness for salted partially blind \
    signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsOmInvCheck_sound,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.succProbability_saltedPbsOmInvGame_oneQueryConst
  ]
  review := .recorded
  scope := "Lazy challenge-vector one-more-inversion games (saltedPbsOmInvGame, \
    saltedPbsPureRomOmInvGame, saltedPbsZeroSignInvGame, saltedPbsPureRomZeroSignInvGame) for \
    tag-isolated salted partially blind signatures. saltedPbsOmInvCheck_sound proves that \
    acceptance yields signedTags.count info + 1 pairwise distinct challenge-vector indices \
    inverted under f pk info; succProbability_saltedPbsOmInvGame_oneQueryConst proves that the \
    genuine 1-RO-query constant-guess adversary oneQueryConstOnline succeeds with exact \
    probability 1 / |G| for every T >= 1."

register_result "airom-salted-part-blind-sig-bfrom-omuf" where
  title := "Tight BF-ROM tag-isolated one-more unforgeability reduction for salted partially blind \
    signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPartBlindSig.bfrom_saltedPbsOmuf_le,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.bfrom_saltedPbsKoa_le
  ]
  review := .recorded
  scope := "Tight (P, T)-BF-ROM reductions for adaptive q-blind-signing-query tag-isolated \
    one-more unforgeability (bfrom_saltedPbsOmuf_le) and key-only unforgeability \
    (bfrom_saltedPbsKoa_le). On every salt a not touching O.fixed (all but at most P / |Salt| \
    salts), decoupling the salt-a slice into an independent uniform oracle h : Info x M -> G and \
    splitting winning forgeries into unqueried (<= 1 / |G|) and all-queried (exact equality to \
    saltedPbsOmInvLoop over a uniform challenge vector y : Fin ((q + 1) * T) -> G via normalized \
    conditional cylinder coupling) yields P / |Salt| + 1 / |G| + Pr[saltedPbsOmInvGame] with \
    factor 1 and zero guessing loss."

register_result "airom-salted-part-blind-sig-airom-bounds" where
  title := "AI-ROM, pure-ROM, and asymptotic tag-isolated OMUF reduction steps for salted \
    partially blind signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPartBlindSig.airom_saltedPbsOmuf_le_of_omInv_le,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.airom_saltedPbsOmuf_le_two_of_omInv_le,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.airom_saltedPbsOmuf_zero_queries_sqrt_le,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.airom_saltedPbsKoa_le_of_inv_le,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.airom_saltedPbsKoa_le_two_of_inv_le,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.airom_saltedPbsOmuf_zero_advice_le,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.airom_saltedPbsKoa_zero_advice_le,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.negligible_airom_saltedPbsOmuf_of_omInv_le,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.negligible_airom_saltedPbsKoa_of_inv_le
  ]
  review := .recorded
  scope := "Concrete (S, T)-AI-ROM reduction steps (airom_saltedPbsOmuf_le_of_omInv_le, \
    airom_saltedPbsOmuf_le_two_of_omInv_le, airom_saltedPbsKoa_le_of_inv_le, \
    airom_saltedPbsKoa_le_two_of_inv_le), unconditional T = 0 square-root AI-ROM OMUF bound \
    (airom_saltedPbsOmuf_zero_queries_sqrt_le), junk-free S = 0 pure-ROM corollaries against \
    saltedPbsPureRomOmInvGame / saltedPbsPureRomZeroSignInvGame \
    (airom_saltedPbsOmuf_zero_advice_le, airom_saltedPbsKoa_zero_advice_le), and sharp \
    Filter.Eventually Negligible lifts with single linear presampling budget \
    P n = (S n + n + 1) * ((q n + 1) * (T n + 1)) (negligible_airom_saltedPbsOmuf_of_omInv_le, \
    negligible_airom_saltedPbsKoa_of_inv_le). For T >= 1, these theorems are reduction steps \
    assuming a bound directly on the proof-built lazy inversion game without an adversary \
    efficiency class or inverter efficiency witness; standalone computational OM-INV security \
    remains open, and hInvBound requires P n < |G n|. Closed non-vacuity witnesses cover T = 0, \
    T = 1 (via the genuine 1-RO-query adversary oneQueryConstOnline), S = 0, and BF-ROM."

register_result "airom-salted-part-blind-sig-separation" where
  title := "Unsalted separation, tag-isolation necessity, and ZMod 7 tag family"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPartBlindSig.succProbability_unsaltedPbsForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.succProbability_unsaltedPbsKoaForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.salted_vs_unsalted_pbs_separation,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.succProbability_crossTagForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.zmod7TagFamily_distinct
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedPartBlindSig.isQueryBounded_unsaltedPbsForgeAdversary,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.isQueryBounded_unsaltedPbsKoaForgeAdversary,
    Cslib.Crypto.AIROM.SaltedPartBlindSig.isQueryBounded_crossTagForgeAdversary
  ]
  review := .recorded
  scope := "Two necessity witnesses and one finite-group instantiation. First, without salt \
    (Salt = Unit), zero-RO-query preprocessing forgers break OMUF and KOA with exact probability \
    1 whenever |PK -> G| <= 2 ^ S, giving the concrete separation \
    salted_vs_unsalted_pbs_separation (= 1 unsalted vs < 1 / 8 with Salt = BitString 16 at \
    S = 8, q = 1, T = 0). Second, whenever two distinct tags info0 != info1 share \
    f pk info0 = f pk info1 across keys, the zero-advice \
    1-RO-query, 1-signing-query adversary crossTagForgeAdversary breaks tag-isolated OMUF with \
    exact probability 1 for every Salt and q >= 1 (succProbability_crossTagForgeAdversary_eq_one). \
    Third, zmod7TagFamily gives a concrete tag-isolated additive automorphism family on ZMod 7."
