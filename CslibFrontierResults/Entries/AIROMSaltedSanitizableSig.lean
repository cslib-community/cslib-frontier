/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.Immutability
import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.SanitizerAccountability
import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.SignerAccountability
import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.Transparency
import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.Separation

/-!
# Collected results: Salted random-oracle Sanitizable Signatures in AI-ROM and BF-ROM
-/

register_result "airom-salted-sanitizable-sig-correctness" where
  title := "Verification and accountability correctness of salted RO sanitizable signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSanitizableSig.saltedSanitVerify_signDet,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.saltedSanitVerify_sanitDet,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.saltedSanitVerify_sanitDet_signDet,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.saltedSanitVerify_sanit_admissibleBlockMod,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.saltedSanitJudge_signDet_eq_signer,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.saltedSanitJudge_sanitDet_eq_sanitizer
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedSanitizableSig.eval_sanit_sign_eq_signFreshTag
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle sanitizable signatures \
    inspired by Ateniese-Chou-de Medeiros-Tsudik (ESORICS 2005) and Brzuska et al. (PKC 2009), \
    proving its chameleon-hash algebra and trapdoor elimination via a private \
    Cslib.Crypto.ChameleonHash instantiation over an abstract keyed \
    trapdoor permutation family fSig : SigPK -> Equiv R R and additive homomorphic sanitizer \
    permutation family fSan : SanPK -> AddEquiv R R. Proves exact verification correctness for \
    freshly signed and validly sanitized messages (including block-indexed admissible \
    modifications AdmissibleBlockMod), accountability correctness of Proof/Judge (blaming the \
    sanitizer on modified signatures and the signer on unmodified signatures), and the exact \
    fresh-tag distribution identity eval_sanit_sign_eq_signFreshTag."

register_result "airom-salted-sanitizable-sig-immutability" where
  title := "BF-ROM and AI-ROM Immutability reduction steps for salted RO sanitizable signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSanitizableSig.bfrom_immut_le,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_immut_le_of_targetInvert_le,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_immut_le_two_of_targetInvert_le,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_immut_zero_le_of_targetInvert_le,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.negligible_airom_immut_of_targetInvert_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM reduction (bfrom_immut_le) and intermediate AI-ROM, pure-ROM \
    (S = 0), and asymptotic Filter.Eventually Negligible reduction steps against an adaptive \
    q-signing-query malicious sanitizer holding the sanitizer's trapdoor, reducing with zero loss \
    to SaltedFDH on sanitSignToFdh (and unconditionally at T = 0 via a blind-MAC bound). Scope \
    disclosure: the AI-ROM, pure-ROM, and asymptotic theorems are intermediate reduction steps \
    (not standalone computational TDP security theorems): each assumes a bound directly on the \
    proof-built Bellare-Rogaway target-inversion game sanitSignTargetInvertGame for a \
    computationally unbounded AIROMAdversary without an efficiency class or inverter efficiency \
    witness (tracked in #25914; requiring P n < |R n| when T >= 1). Closed T = 1 concrete, \
    pure-ROM, and asymptotic non-vacuity witnesses are verified in Immutability.lean."

register_result "airom-salted-sanitizable-sig-sanacc" where
  title := "BF-ROM and AI-ROM Sanitizer-Accountability reduction steps"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSanitizableSig.bfrom_sanAcc_le,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_sanAcc_le_of_targetInvert_le,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_sanAcc_le_two_of_targetInvert_le,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_sanAcc_zero_le_of_targetInvert_le,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.negligible_airom_sanAcc_of_targetInvert_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM reduction (bfrom_sanAcc_le) and intermediate AI-ROM, pure-ROM \
    (S = 0), and asymptotic Filter.Eventually Negligible reduction steps against an adaptive \
    q-signing-query malicious sanitizer. Splits winning forgeries into no-proof forgery (reduced \
    to SaltedFDH on sanitSignToFdh) plus per-round nonce-tag collision bounded across k < q via \
    SaltedSlice.bfrom_weighted_resample_le. Scope disclosure: the AI-ROM, pure-ROM, and \
    asymptotic theorems are intermediate reduction steps (not standalone computational TDP \
    security theorems): each assumes a bound directly on sanitSignTargetInvertGame for a \
    computationally unbounded AIROMAdversary without an efficiency class or inverter efficiency \
    witness (tracked in #25914; requiring P n < |R n| when T >= 1). Closed T = 1 concrete, \
    pure-ROM, and asymptotic non-vacuity witnesses are verified in SanitizerAccountability.lean."

register_result "airom-salted-sanitizable-sig-sigacc" where
  title := "BF-ROM and AI-ROM Signer-Accountability reduction steps"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSanitizableSig.bfrom_sigAcc_le,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_sigAcc_le_of_targetInvert_le,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_sigAcc_le_two_of_targetInvert_le,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_sigAcc_zero_le_of_targetInvert_le,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.negligible_airom_sigAcc_of_targetInvert_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM reduction (bfrom_sigAcc_le) and intermediate AI-ROM, pure-ROM \
    (S = 0), and asymptotic Filter.Eventually Negligible reduction steps against an adaptive \
    q-sanitizing-query malicious signer holding the signer's trapdoor. Combines chameleon-slice \
    cylinder coupling (exact at q = 0, loss q * (q * (T + 3)) / |R| on good salts), a tag-slice \
    bilinear-potential bound q * ((q + 1) * T + 1) / |R| ruling out programmed-entry framing, and \
    a pointwise reduction of fresh chameleon collisions to 1-query SaltedFDH against fSan. Scope \
    disclosure: the AI-ROM, pure-ROM, and asymptotic theorems are intermediate reduction steps \
    (not standalone computational TDP security theorems): each assumes a bound directly on \
    sigAccTargetInvertGame for a computationally unbounded AIROMAdversary without an efficiency \
    class or inverter efficiency witness (tracked in #25914; requiring P n < |R n| when \
    q + T >= 1); moreover, sigAccLoop targets the pkSig-oblivious message-only freshness predicate \
    m* not in sanLog (not (pkSig*, m*) not in sanLog) because SanitRoQuery and saltedSanitJudge \
    do not bind pkSig into .cham or .tag. Closed T = 1 concrete, pure-ROM, and asymptotic \
    witnesses are verified."

register_result "airom-salted-sanitizable-sig-transparency" where
  title := "Unconditional BF-ROM and AI-ROM Transparency of salted RO sanitizable signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSanitizableSig.bfrom_transp_le,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_transp_le,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_transp_zero_le,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.negligible_airom_transp
  ]
  review := .recorded
  scope := "Unconditional information-theoretic Transparency in the (P, T)-BF-ROM \
    (bfrom_transp_le), (S, T)-AI-ROM (airom_transp_le), pure-ROM (airom_transp_zero_le, S = 0), \
    and asymptotic Filter.Eventually Negligible setting (negligible_airom_transp, lifted via \
    PolyLift). Uses a q-step hybrid argument over challenge .lor queries (supporting adaptive \
    .sanit oracle queries throughout), combining eval_sanit_sign_eq_signFreshTag with \
    SaltedSlice.bfrom_weighted_resample_le on per-nonce (.com, .tag) slices for bound \
    2 * q * (P / (|Salt| * |Nonce|) + ((q + 1) * T + 5 * (q - 1)) / |Nonce|)."

register_result "airom-salted-sanitizable-sig-separation" where
  title := "Unsalted preprocessing attacks and salted separations for sanitizable signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSanitizableSig.succProbability_unsaltedImmutForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.succProbability_unsaltedSanAccForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.succProbability_unsaltedSigAccFrameAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.advantage_unsaltedTranspAdversary_ge,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.salted_vs_unsalted_immut_separation,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.salted_vs_unsalted_sanAcc_separation,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.salted_vs_unsalted_sigAcc_separation,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.salted_vs_unsalted_transp_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedSanitizableSig.isQueryBounded_unsaltedImmutForgeAdversary,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.isQueryBounded_unsaltedSigAccFrameAdversary,
    Cslib.Crypto.AIROM.SaltedSanitizableSig.isQueryBounded_unsaltedTranspAdversary
  ]
  review := .recorded
  scope := "Concrete salted-vs.-unsalted (Salt = Unit vs. Salt = BitString 16, identical \
    parameters otherwise) zero-RO-query preprocessing separations for all four security \
    properties: probability 1 vs. < 1 / 8 for Immutability and Sanitizer-Accountability \
    (S = 8, q = 1, T = 0), probability 1 vs. < 1 / 8 for Signer-Accountability \
    (S = 40, q = 0, T = 0), and distinguishing advantage >= 1 / 10 vs. < 1 / 12 for Transparency \
    (S = 16, q = 1, T = 0, R = Fin 4 -> ZMod 2, Nonce = BitString 4)."
