/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Scheme
import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Games
import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.TargetBDH
import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Adaptive
import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.AdaptiveReduction
import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Asymptotics
import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Separation

/-!
# Collected results: Salted random-oracle HIBE in AI-ROM and BF-ROM
-/

register_result "airom-salted-hibe-scheme-correctness" where
  title := "Salted Gentry-Silverberg depth-L HIBE key delegation and decryption correctness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedHIBE.hibeDelegate_extract,
    Cslib.Crypto.AIROM.SaltedHIBE.hibeDelegateChain_extract,
    Cslib.Crypto.AIROM.SaltedHIBE.hibeDecrypt_encrypt,
    Cslib.Crypto.AIROM.SaltedHIBE.hibeDecrypt_delegate_encrypt,
    Cslib.Crypto.AIROM.SaltedHIBE.hibeDecrypt_delegateChain_encrypt,
    Cslib.Crypto.AIROM.SaltedHIBE.eval_hibeDelegateComp_extract_eq,
    Cslib.Crypto.AIROM.SaltedHIBE.eval_hibeDelegateChainComp_extract_eq
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedHIBE.isQueryBounded_saltedHibeRealExp,
    Cslib.Crypto.AIROM.SaltedHIBE.isQueryBounded_saltedHibeRandExp,
    Cslib.Crypto.AIROM.SaltedHIBE.isQueryBounded_saltedHibeLRExp,
    Cslib.Crypto.AIROM.SaltedHIBE.isQueryBounded_saltedHibeAdaptRealExp,
    Cslib.Crypto.AIROM.SaltedHIBE.isQueryBounded_saltedHibeAdaptRandExp,
    Cslib.Crypto.AIROM.SaltedHIBE.isQueryBounded_saltedHibeAdaptLRExp
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle Gentry-Silverberg depth-L \
    Hierarchical Identity-Based Encryption (SaltedHIBE) over a finite field F and bilinear pairing \
    pair : G1 -> G2 -> Gt with unified domain-separated salted RO (H1(a, (lvl, id)) in G2 and \
    H2(a, gt) in BitString mLen). Covers depth-0..L identities HibeId, root key extraction, \
    single-step and multi-hop key delegation, encryption, decryption, exact algebraic and PMF \
    distributional equivalence between delegated and root-extracted keys across depths 0..L, \
    selective-ID and adaptive-ID IND$-CPA and left-vs-right IND-CPA experiments/games, and \
    experiment query bounds hibeExpQueryBound L q T."

register_result "airom-salted-hibe-bfrom-selective" where
  title := "BF-ROM selective-ID conditional BDH reduction steps for salted HIBE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedHIBE.bfrom_saltedHibeRealRand_le_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedHIBE.bfrom_saltedHibeLR_le_of_bdh_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedHIBE.succProbability_saltedHibeBDHGame_singleQuery
  ]
  review := .recorded
  scope := "Intermediate conditional (P, T)-BF-ROM selective-ID reduction steps (not standalone \
    computational BDH security theorems; #25914) for salted Gentry-Silverberg depth-L HIBE in \
    IND$-CPA and left-vs-right IND-CPA games with adaptive q-key-extraction oracles. Uses H1 \
    programming, trapdoor-free G2-key simulation, latch-handler identical-until-bad closeness, \
    and runLog-to-traceHandler trace equivalence to prove P / |Salt| + ((q + 2) * T) * eps_bdh \
    (IND$-CPA) and P / |Salt| + 2 * ((q + 2) * T) * eps_bdh (IND-CPA) conditioned directly on \
    saltedHibeBDHGame without an adversary efficiency class or reduction efficiency certificate; \
    standalone computational BDH security of salted HIBE remains open."

register_result "airom-salted-hibe-bfrom-adaptive" where
  title := "BF-ROM adaptive-ID conditional BDH reduction steps for salted HIBE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedHIBE.bfrom_saltedHibeAdaptRealRand_le_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedHIBE.bfrom_saltedHibeAdaptLR_le_of_bdh_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedHIBE.succProbability_saltedHibeAdaptBDHGame_singleQuery
  ]
  review := .recorded
  scope := "Intermediate conditional (P, T)-BF-ROM adaptive-ID reduction steps (not standalone \
    computational BDH security theorems; #25914) for salted Gentry-Silverberg depth-L HIBE. Uses \
    an exact adaptive-to-selective identity-guessing decomposition applied after splitting fixed \
    salts so P / |Salt| is charged only once, proving P / |Salt| + |HibeId L Id| * ((q + 2) * T) \
    * eps_bdh (IND$-CPA) and P / |Salt| + 2 * |HibeId L Id| * ((q + 2) * T) * eps_bdh (IND-CPA) \
    conditioned directly on saltedHibeAdaptBDHGame without an adversary efficiency class or \
    reduction efficiency certificate; standalone computational BDH security remains open."

register_result "airom-salted-hibe-concrete-bounds" where
  title := "Concrete AI-ROM presampling and pure-ROM reduction steps for salted HIBE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedHIBE.airom_saltedHibeRealRand_le_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedHIBE.airom_saltedHibeLR_le_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedHIBE.airom_saltedHibeRealRand_sqrt_le_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedHIBE.airom_saltedHibeRealRand_zero_le_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedHIBE.airom_saltedHibeLR_zero_le_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedHIBE.airom_saltedHibeAdaptRealRand_le_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedHIBE.airom_saltedHibeAdaptLR_le_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedHIBE.airom_saltedHibeAdaptRealRand_sqrt_le_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedHIBE.airom_saltedHibeAdaptRealRand_zero_le_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedHIBE.airom_saltedHibeAdaptLR_zero_le_of_bdh_le
  ]
  review := .recorded
  scope := "Intermediate concrete (S, T)-AI-ROM presampling reduction steps (not standalone \
    computational BDH security theorems; #25914) lifting the selective-ID and adaptive-ID BF-ROM \
    bounds via airom_to_bfrom_distinguish_of_le, airom_to_bfrom_distinguish_exp_of_le, and \
    airom_sqrt_of_exp_le, plus junk-free S = 0 pure-ROM specializations (no P or slack). Each \
    theorem bounds saltedHibeBDHGame / saltedHibeAdaptBDHGame directly without an adversary \
    efficiency class or reduction efficiency certificate."

register_result "airom-salted-hibe-asymptotics" where
  title := "Sharp asymptotic Filter.Eventually Negligible AI-ROM lifts for salted HIBE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedHIBE.negligible_airom_saltedHibeRealRand_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedHIBE.negligible_airom_saltedHibeLR_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedHIBE.negligible_airom_saltedHibeRealRand_zero_query,
    Cslib.Crypto.AIROM.SaltedHIBE.negligible_airom_saltedHibeAdaptRealRand_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedHIBE.negligible_airom_saltedHibeAdaptLR_of_bdh_le
  ]
  review := .recorded
  scope := "Sharp Filter.Eventually Negligible AI-ROM lifts (not standalone computational BDH \
    security theorems; #25914) via PolyLift.negligible_of_airom_poly without redundant \
    2 ^ n <= |Salt n| hypotheses, plus an unconditional T = 0 Negligible lift requiring only \
    Negligible (S n / |Salt n|). Computational lifts condition directly on saltedHibeBDHGame / \
    saltedHibeAdaptBDHGame without an adversary efficiency class or reduction efficiency \
    certificate. Closed T = 1 concrete (depth-2 ZMod 2053 in AI-ROM with P = 1024 < 2053 and \
    depth-2 ZMod 257 in S = 0 pure-ROM) and asymptotic (prime-order ZMod (p n)) selective and \
    adaptive non-vacuity witnesses appear in Asymptotics.lean."

register_result "airom-salted-hibe-unsalted-separation" where
  title := "Unsalted preprocessing distinguishing breaks and concrete salted separation for HIBE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedHIBE.advantage_unsaltedHibeTableAdversary_realRand_eq,
    Cslib.Crypto.AIROM.SaltedHIBE.advantage_unsaltedHibeTableAdversary_lr_eq,
    Cslib.Crypto.AIROM.SaltedHIBE.advantage_unsaltedHibeAdaptTableAdversary_realRand_eq,
    Cslib.Crypto.AIROM.SaltedHIBE.advantage_unsaltedHibeAdaptTableAdversary_lr_eq,
    Cslib.Crypto.AIROM.SaltedHIBE.salted_vs_unsalted_hibe_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedHIBE.isQueryBounded_unsaltedHibeTableAdversary,
    Cslib.Crypto.AIROM.SaltedHIBE.isQueryBounded_unsaltedHibeAdaptTableAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing distinguishers (unsaltedHibeTableAdversary and \
    unsaltedHibeAdaptTableAdversary) break unsalted (Salt = Unit) depth-L Gentry-Silverberg HIBE \
    with exact advantage 1 / 2 (IND$-CPA) and 1 (left-vs-right IND-CPA) whenever |F| <= S (with \
    no injectivity assumption on g1 or pair). Yields the concrete depth-2 ZMod 3 separation \
    witness salted_vs_unsalted_hibe_separation (exact 1 / 2 and 1 unsalted vs < 1 / 4 salted \
    across all four selective and adaptive games at mLen = 1, S = 3, q = 1, T = 0, and \
    Salt = BitString 14), alongside closed positive-success negative witnesses for all four \
    BDH target games."
