/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.DDH
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.RelatedKey
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.MultiKey
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Hashed
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedBound
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Asymptotic
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Separation

/-!
# Collected results: Salted random-oracle key-homomorphic PRFs in AI-ROM and BF-ROM
-/

register_result "airom-salted-key-hom-prf-defs" where
  title := "Salted key-homomorphic PRF algebra, proxy re-encryption, and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_add,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_zero,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_mul,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_sum,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_linearCombo,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_neg,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_sub,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_rekey,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_reencrypt
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfRealExperiment,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfIdealExperiment,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfRkRealExperiment,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfRkIdealExperiment,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfMkRealExperiment,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfMkIdealExperiment
  ]
  review := .recorded
  scope := "Library-original formalization of the salted random-oracle key-homomorphic PRF \
    saltedKhPrf H a k x = k * H (a, x) over an additive ZMod q-module G (weakening algebraic \
    typeclasses to AddCommMonoid / Module where negation is unused). Proves exact additive, \
    multiplicative, sum, threshold linear-combination, negation, subtraction, \
    key-rotation, and BLMR13 proxy re-encryption homomorphisms, plus adaptive single-key, \
    related-key (ideal oracle returns f x + delta * H (a, x), not independent random functions \
    per offset), and shared-salt multi-key experiments and tight query bounds."

register_result "airom-salted-key-hom-prf-ddh-bfrom" where
  title := "BF-ROM DDH reduction and T = 0 bound for single-key salted KH-PRFs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.advantage_saltedKhPrfDDH_eq_mul_nonTuple,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrf_le_of_nonTuple,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrf_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrf_zero_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM reduction for single-key saltedKhPrf over a prime-order \
    additive ZMod q-module G to an explicit trapdoor-free DDH game (with exact (q - 1) / q \
    non-tuple scaling), plus unconditional T = 0 bound P / |Salt| + 1 / q (requiring only \
    MulAction (ZMod q) G). The reduction theorems impose no P < |G| restriction and are \
    intermediate reduction steps without an adversary efficiency class (issue #25914)."

register_result "airom-salted-key-hom-prf-rk-bfrom" where
  title := "BF-ROM related-key reduction for salted KH-PRFs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfRk_of_ddh_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_rkToSingle
  ]
  review := .recorded
  scope := "Related-key adapter rkToSingle with zero advantage loss (adding 1 RO query per \
    round) lifting bfrom_saltedKhPrf_le to adaptive additive key offsets k + delta in the \
    (P, T)-BF-ROM. The ideal related-key oracle returns the homomorphically shifted value \
    f x + delta * H (a, x) rather than independent random functions per offset (Bellare-Kohno \
    RKA-PRF). Intermediate reduction step without an adversary efficiency class (issue #25914)."

register_result "airom-salted-key-hom-prf-mk-bfrom" where
  title := "BF-ROM shared-salt multi-key hybrid reduction for salted KH-PRFs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfMk_of_ddh_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_mkToSingleLazy
  ]
  review := .recorded
  scope := "Concrete factor-nKeys shared-salt multi-key hybrid reduction to DDH in the \
    (P, T)-BF-ROM via the lazy probabilistic adapter mkToSingleLazy \
    (sampling non-challenge keys inside the adapter and lazily sampling at most m entries for \
    keys i < j, with no worst-case quantification over k or f). Intermediate reduction step \
    without an adversary efficiency class (issue #25914)."

register_result "airom-salted-key-hom-prf-hashed-defs" where
  title := "Hashed-output salted KH-PRF model, query bounds, and T = 0 bound"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfHashed_zero_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfHashedRealExperiment,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfHashedIdealExperiment
  ]
  review := .recorded
  scope := "Hashed-output salted key-homomorphic PRF H2(a, x, k * H1(a, x)), query bounds, \
    slice-decomposition and patchH2 involution helpers, and unconditional T = 0 BF-ROM bound \
    P / |Salt|."

register_result "airom-salted-key-hom-prf-hashed-bfrom" where
  title := "Unconditional BF-ROM security bound for hashed-output salted KH-PRFs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfHashed_le
  ]
  review := .recorded
  scope := "Unconditional (information-theoretic) (P, T)-BF-ROM bound for H2(a, x, k * H1(a, x)) \
    over any finite additive ZMod q-module G with prime q: \
    P / |Salt| + ((m + 1) * T) / |G| + ((m + 1) * T) / q. Valid for all P, m, T and all \
    (even computationally unbounded) adversaries, with no computational assumption or P < |G| \
    restriction (since k is never exposed unhashed)."

register_result "airom-salted-key-hom-prf-airom-bounds" where
  title := "Concrete AI-ROM presampling and pure-ROM bounds for salted KH-PRFs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrf_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrf_zero_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrf_zero_ro_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrf_zero_ro_zero_advice_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfRk_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfRk_zero_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfMk_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfMk_zero_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfHashed_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfHashed_zero_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfHashed_zero_ro_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfHashed_zero_ro_zero_advice_eq_zero
  ]
  review := .recorded
  scope := "Lifts the BF-ROM bounds via airom_to_bfrom_distinguish_of_le for 1 <= P and 0 < slack, \
    plus junk-free S = 0 pure-ROM corollaries (no P or slack) and unconditional T = 0 bounds \
    (including exact 0 for hashed-output at S = 0, T = 0). The hashed-output bounds \
    (airom_saltedKhPrfHashed_*) are unconditional with no P < |G| or computational caveat. The \
    DDH-conditioned unhashed theorems are intermediate reduction steps without an adversary \
    efficiency class (issue #25914); related-key ideal oracle returns f x + delta * H (a, x) and \
    multi-key uses the lazy probabilistic adapter mkToSingleLazy."

register_result "airom-salted-key-hom-prf-asymptotic" where
  title := "Asymptotic AI-ROM Negligible lifts for salted KH-PRFs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.negligible_airom_saltedKhPrf_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.negligible_airom_saltedKhPrfRk_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.negligible_airom_saltedKhPrfMk_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.negligible_airom_saltedKhPrfHashed
  ]
  review := .recorded
  scope := "Sharp Filter.Eventually Negligible lifts at a single balanced budget family P_d(n) \
    for single-key, related-key, shared-salt multi-key (via lazy mkToSingleLazy), and \
    hashed-output salted KH-PRFs. negligible_airom_saltedKhPrfHashed is unconditional assuming \
    only Negligible (1 / q n) (a nontrivial ZMod (q n)-module G n has |G n| >= q n, and trivial \
    G n makes the real and ideal games coincide). The three DDH-conditioned unhashed lifts \
    are intermediate reduction steps without an adversary efficiency class (issue #25914). Closed \
    T = 1 concrete (ZMod 17, constant-output adversary with P = 512) and asymptotic (prime-order \
    ZMod (p n)) non-vacuity witnesses appear in Asymptotic.lean."

register_result "airom-salted-key-hom-prf-unsalted-separation" where
  title := "Unsalted preprocessing distinguishing attack and salted separation for KH-PRFs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.advantage_unsaltedKhPrfTableAdversary_ge,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.salted_vs_unsalted_khprf_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_unsaltedKhPrfTableAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing distinguisher unsaltedKhPrfTableAdversary breaks unsalted \
    (Salt = Unit) saltedKhPrf with real acceptance 1 and ideal acceptance <= 1 / q (advantage >= \
    1 - 1 / q) whenever |G|^2 <= 2 ^ S, storing only (H((), x0), H((), x1)) in S advice bits \
    (requiring only NeZero q). Yields the concrete ZMod 17 separation witness \
    salted_vs_unsalted_khprf_separation (advantage >= 16 / 17 unsalted vs < 1 / 4 with \
    Salt = BitString 16, X = BitString 8, S = 9, m = 2, T = 0)."
