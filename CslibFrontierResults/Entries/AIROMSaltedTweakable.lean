/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedTweakable.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedTweakable.XexBound
import CslibFrontier.Crypto.Models.AIROM.SaltedTweakable.Security
import CslibFrontier.Crypto.Models.AIROM.SaltedTweakable.Separation

/-!
# Collected results: Salted random-oracle XEX tweakable PRF in `BF-ROM` and `AI-ROM`
-/

register_result "airom-salted-tweakable-defs" where
  title := "Salted random-oracle XEX tweakable PRF oracle evaluation and adaptive games"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedTweakable.isQueryBounded_tweakableEvalM,
    Cslib.Crypto.AIROM.SaltedTweakable.run_tweakableEvalM,
    Cslib.Crypto.AIROM.SaltedTweakable.isQueryBounded_saltedXexRealExp,
    Cslib.Crypto.AIROM.SaltedTweakable.isQueryBounded_saltedXexIdealExp,
    Cslib.Crypto.AIROM.SaltedTweakable.saltedXexAdvantage_zero_queries
  ]
  review := .recorded
  scope := "Library-original definitions and agreement lemmas for the domain-separated salted \
    XEX-style tweakable PRF E_{a,k}(t, x) = H(a, k, inr (x + H(a, k, inl t))) + H(a, k, inl t) \
    over BitString m, where + is coordinatewise XOR and H is a uniform random function (so this \
    models a tweakable PRF with forward queries rather than a strong tweakable PRP with inverse \
    queries). Establishes two-query oracle agreement (isQueryBounded_tweakableEvalM, \
    run_tweakableEvalM), experiment query budgets (q + 1) * T + 2 * q \
    (isQueryBounded_saltedXexRealExp, isQueryBounded_saltedXexIdealExp), and exact zero advantage \
    at q = 0 evaluation queries (saltedXexAdvantage_zero_queries)."

register_result "airom-salted-tweakable-xex-bound" where
  title := "Information-theoretic adaptive birthday bound for the XEX tweakable PRF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedTweakable.xex_prf_advantage_le
  ]
  review := .recorded
  scope := "Library-original information-theoretic proof that for independent uniform mask : \
    Tweak -> BitString m and block : BitString m -> BitString m, every adaptive q-query \
    distinguisher distinguishes (t, x) |-> block (x + mask t) + mask t from a uniform random \
    function Tweak x BitString m -> BitString m with advantage at most q.choose 2 / 2 ^ m. \
    Repeated queries are cached consistently and distinct queries trigger a bad event only when \
    two queries with distinct tweaks collide on x + mask t."

register_result "airom-salted-tweakable-security" where
  title := "BF-ROM, AI-ROM, and asymptotic security bounds for the salted XEX tweakable PRF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedTweakable.bfrom_saltedTweakable_le,
    Cslib.Crypto.AIROM.SaltedTweakable.airom_saltedTweakable_le,
    Cslib.Crypto.AIROM.SaltedTweakable.airom_saltedTweakable_sqrt_le,
    Cslib.Crypto.AIROM.SaltedTweakable.negligible_airom_saltedTweakable
  ]
  review := .recorded
  scope := "Library-original concrete and asymptotic forward-query distinguishing advantage bounds \
    for the salted XEX-style tweakable PRF built from a uniform random oracle H : Salt x K x \
    (Tweak + BitString m) -> BitString m in BF-ROM and AI-ROM, reusing the presampling engine in \
    CslibFrontier.Crypto.Models.AIROM.Core. Proves the (P, T)-BF-ROM bound \
    P / (|Salt| * |K|) + (q + 1) * T / |K| + q.choose 2 / 2 ^ m for all P, q, T : Nat \
    (bfrom_saltedTweakable_le), the linear (S, T)-AI-ROM bound for 1 <= P and 0 < slack \
    (airom_saltedTweakable_le), the balanced square-root (S, T)-AI-ROM bound valid for all \
    S, q, T : Nat and arbitrary slack : Real via Real.log_two_lt_one and Game.advantage_le_one \
    (airom_saltedTweakable_sqrt_le), and the asymptotic Negligible corollary under \
    Filter.Eventually hypotheses covering canonical n-bit parameters Salt n = K n = BitString n, \
    m n = n (negligible_airom_saltedTweakable)."

register_result "airom-salted-tweakable-separation" where
  title := "Zero-RO-query unsalted attack and salted-vs-unsalted tweakable PRF separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedTweakable.unsaltedTweakableTableAdversary_isQueryBounded,
    Cslib.Crypto.AIROM.SaltedTweakable.advantage_unsaltedTweakableTableAdversary_ge,
    Cslib.Crypto.AIROM.SaltedTweakable.salted_vs_unsalted_tweakable_separation
  ]
  review := .recorded
  scope := "Library-original preprocessing attack against the unsalted (Salt = Unit) XEX \
    tweakable PRF and concrete separation witness. Whenever t0 != t1 and \
    |BitString m -> BitString m| <= 2 ^ S, unsaltedTweakableTableAdversary makes zero online RO \
    queries and two evaluation queries, achieving distinguishing advantage at least \
    (2 ^ m / |K|) * (1 - (1 - 1 / 2 ^ m) ^ |K|) - 1 / 2 ^ m. At m = 3, K = BitString 3, \
    Tweak = Bool, S = 24, q = 2, T = 0, the unsalted advantage is at least 1 / 2 whereas every \
    (24, 0)-AI-ROM adversary against the salted construction with Salt = BitString 20 has \
    advantage strictly below 1 / 4."
