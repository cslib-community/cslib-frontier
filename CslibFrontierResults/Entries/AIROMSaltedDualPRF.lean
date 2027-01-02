/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.PRF
import CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.Combiner
import CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.DomSepCombiner
import CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.Separation

/-!
# Collected results: Salted random-oracle dual-PRF and key combiner in BF-ROM and AI-ROM
-/

register_result "airom-salted-dual-prf" where
  title := "BF-ROM and AI-ROM adaptive left-key and right-key PRF bounds for salted dual-PRF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDualPRF.bfrom_saltedDualPrfLeft_le,
    Cslib.Crypto.AIROM.SaltedDualPRF.airom_saltedDualPrfLeft_exp_le,
    Cslib.Crypto.AIROM.SaltedDualPRF.airom_saltedDualPrfLeft_le,
    Cslib.Crypto.AIROM.SaltedDualPRF.airom_saltedDualPrfLeft_zero_le,
    Cslib.Crypto.AIROM.SaltedDualPRF.airom_saltedDualPrfLeft_le_sqrt,
    Cslib.Crypto.AIROM.SaltedDualPRF.negligible_airom_saltedDualPrfLeft,
    Cslib.Crypto.AIROM.SaltedDualPRF.bfrom_saltedDualPrfRight_le,
    Cslib.Crypto.AIROM.SaltedDualPRF.airom_saltedDualPrfRight_exp_le,
    Cslib.Crypto.AIROM.SaltedDualPRF.airom_saltedDualPrfRight_le,
    Cslib.Crypto.AIROM.SaltedDualPRF.airom_saltedDualPrfRight_zero_le,
    Cslib.Crypto.AIROM.SaltedDualPRF.airom_saltedDualPrfRight_le_sqrt,
    Cslib.Crypto.AIROM.SaltedDualPRF.negligible_airom_saltedDualPrfRight
  ]
  review := .recorded
  scope := "Library-original unconditional information-theoretic formalization of adaptive q-query \
    left-key and right-key PRF security for the salted random-oracle dual-PRF \
    saltedDualPrf H a k1 k2 = H (a, k1, k2) over H : Salt x K1 x K2 -> Out in the BF-ROM and \
    AI-ROM. Built on AIROM.Core, AIROM.AdaptivePRF, AIROM.SaltedSlice, Oracle.Latch, and \
    Substitution.QueryCount.IsQueryBounded.simulate, bfrom_saltedDualPrfLeft_le proves the \
    birthday-free bound P / (|Salt| * |K1|) + ((q + 1) * T) / |K1| for all P, q, T : Nat. Lifting \
    yields exponential, linear, junk-free S = 0 pure-ROM, balanced square-root, and sharp \
    Filter.Eventually Negligible bounds (requiring only polynomially bounded q and T, negligible \
    S n / (|Salt n| * |K1 n|), and eventually 2 ^ n <= |K1 n|). All right-key theorems delegate \
    to the left-key theorems via the key-swap equivalence dualPrfSwapEquiv with zero proof \
    duplication."

register_result "airom-salted-dual-prf-combiner" where
  title := "Robust key-combiner IND$ security for salted dual-PRF in BF-ROM and AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDualPRF.bfrom_dualPrfCombineLeft_le,
    Cslib.Crypto.AIROM.SaltedDualPRF.airom_dualPrfCombineLeft_zero_le,
    Cslib.Crypto.AIROM.SaltedDualPRF.airom_dualPrfCombineLeft_le_sqrt,
    Cslib.Crypto.AIROM.SaltedDualPRF.negligible_airom_dualPrfCombineLeft,
    Cslib.Crypto.AIROM.SaltedDualPRF.bfrom_dualPrfCombineRight_le,
    Cslib.Crypto.AIROM.SaltedDualPRF.airom_dualPrfCombineRight_zero_le,
    Cslib.Crypto.AIROM.SaltedDualPRF.airom_dualPrfCombineRight_le_sqrt,
    Cslib.Crypto.AIROM.SaltedDualPRF.negligible_airom_dualPrfCombineRight
  ]
  review := .recorded
  scope := "Unconditional information-theoretic IND$ security for the direct salted dual-PRF key \
    combiner saltedDualPrf in (P, T)-BF-ROM and (S, T)-AI-ROM, where the adversary adaptively \
    chooses the corrupt key after seeing the salt, advice, and up to T oracle queries, receives \
    the derived key versus a fresh uniform key, and runs up to T further oracle queries. Derived \
    as q = 1 corollaries of the dual-PRF bounds, giving P / (|Salt| * |K_honest|) + (2 * T) / \
    |K_honest| in BF-ROM, plus pure-ROM S = 0 corollaries, balanced square-root bounds, and sharp \
    asymptotic Negligible lifts, with right-honest bounds delegated via key-swap symmetry."

register_result "airom-salted-dual-prf-domsep-combiner" where
  title := "Domain-separated two-stage dual-PRF key combiner in BF-ROM and AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDualPRF.bfrom_domSepCombineLeft_le,
    Cslib.Crypto.AIROM.SaltedDualPRF.airom_domSepCombineLeft_zero_le,
    Cslib.Crypto.AIROM.SaltedDualPRF.airom_domSepCombineLeft_le_sqrt,
    Cslib.Crypto.AIROM.SaltedDualPRF.negligible_airom_domSepCombineLeft,
    Cslib.Crypto.AIROM.SaltedDualPRF.bfrom_domSepCombineRight_le,
    Cslib.Crypto.AIROM.SaltedDualPRF.airom_domSepCombineRight_zero_le,
    Cslib.Crypto.AIROM.SaltedDualPRF.airom_domSepCombineRight_le_sqrt,
    Cslib.Crypto.AIROM.SaltedDualPRF.negligible_airom_domSepCombineRight
  ]
  review := .recorded
  scope := "Unconditional information-theoretic IND$ security for the domain-separated two-stage \
    key combiner saltedDomSepCombine H a ctx k1 k2 = H (a, Sum.inr (H (a, Sum.inl (k1, k2)), \
    ctx)) in (P, T)-BF-ROM and (S, T)-AI-ROM. A two-hop resampling proof gives \
    P / (|Salt| * |K_honest|) + (2 * T + 1) / |K_honest| + P / (|Salt| * |Out|) + (2 * T) / |Out| \
    in BF-ROM, plus pure-ROM S = 0 corollaries, balanced square-root bounds, and sharp asymptotic \
    Negligible lifts, with right-honest bounds delegated via key-swap symmetry."

register_result "airom-salted-dual-prf-separation" where
  title := "AI-ROM preprocessing separation between salted and unsalted dual-PRF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDualPRF.advantage_unsaltedDualPrfLeftAdversary_ge,
    Cslib.Crypto.AIROM.SaltedDualPRF.advantage_unsaltedDualPrfRightAdversary_ge,
    Cslib.Crypto.AIROM.SaltedDualPRF.salted_vs_unsalted_dualPrf_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedDualPRF.isQueryBounded_unsaltedDualPrfLeftAdversary,
    Cslib.Crypto.AIROM.SaltedDualPRF.isQueryBounded_unsaltedDualPrfRightAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query, two-query table-lookup preprocessing distinguishers break unsalted \
    (Salt = Unit) dual-PRF in both left-key and right-key adaptive PRF games whenever x0 != x1 and \
    |Out -> Out| <= 2 ^ S, with advantage at least (|Out| / |K_honest|) * (1 - (1 - 1 / |Out|) ^ \
    |K_honest|) - 1 / |Out|. Instantiating K1 = K2 = Out = BitString 5, S = 160, q = 2, and T = 0 \
    yields salted_vs_unsalted_dualPrf_separation: >= 1 / 2 unsalted versus < 1 / 4 with \
    Salt = BitString 32 in both games. Right-key attacks delegate to left-key attacks via \
    dualPrfSwapEquiv.symm. Closed T = 1 distinguishing witnesses verify all six game pairs."
