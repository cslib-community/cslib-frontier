/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.ACC0.PrimePower
import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Majority
import CslibFrontier.Computability.Circuit.Boolean.Smolensky.MajorityCorrelation
import CslibFrontier.Computability.Circuit.Boolean.Smolensky.AllPrimeRankProperty

/-! # Prime-power collapse, Majority correlation, and all-prime rank natural property -/

register_result "ac0mod-prime-power-collapse" where
  title := "Prime-power collapse ACⁱ[p^k] = ACⁱ[p] and depth-3 MOD_p circuit simulation"
  topic := "circuit complexity"
  sources := [
    { paper := BeigelTarui1994, theorem := unverified, locator := unverified },
    { paper := Smolensky1987, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.exists_modGate_prime_simulation_primePow,
    Cslib.Circuits.Boolean.ACMod_primePow_eq
  ]
  review := .recorded
  reviewNote := "Statement/definitions checked by up-srccheck-batch-a; BeigelTarui1994 and \
    Smolensky1987 primary PDFs paywalled/inaccessible (unverified); not human review."
  scope := "Nonuniform unbounded-fan-in modular-gate circuit classes ACMod / AC0Mod for every \
    prime p and positive exponent k. Simulates MOD_{p^k} gates in depth 3 over MOD_p via \
    Lucas's theorem, giving ACMod (p^k) i = ACMod p i."

register_result "ac0mod-prime-power-separations" where
  title := "Razborov–Smolensky MOD_r and Majority separations for prime-power AC⁰[p^k]"
  topic := "circuit complexity"
  sources := [
    { paper := Smolensky1987, theorem := unverified, locator := unverified },
    { paper := BeigelTarui1994, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Smolensky.modGate_notMem_AC0Mod_primePow,
    Cslib.Circuits.Boolean.Smolensky.majority_notMem_AC0Mod_primePow,
    Cslib.Circuits.Boolean.Smolensky.AC0Mod_primePow_ssubset_mul
  ]
  review := .recorded
  reviewNote := "Statement/definitions checked by up-srccheck-batch-a; Smolensky1987 and \
    BeigelTarui1994 primary PDFs paywalled/inaccessible (unverified); not human review."
  scope := "Transfers Smolensky's MOD_q (q ∣ r, p ≠ q) and Majority lower bounds to prime-power \
    moduli p^k and proves strict inclusion AC0Mod (p^k) ⊂ AC0Mod (p * q) for distinct primes."

register_result "smolensky-all-prime-majority-correlation" where
  title := "Razborov–Smolensky correlation and exponential size bounds for Majority (all primes)"
  topic := "circuit complexity"
  sources := [
    { paper := Razborov1987,
      theorem := "Theorem 3, Theorem 4",
      locator := "Mat. Zametki 41(4):598–607 (1987), §3 Eq. (11), Lemmas 2–3, Theorems 3–4 & \
        Remark 1 (pp. 603–606); English Math. Notes pagination unverified" },
    { paper := Smolensky1987, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Smolensky.card_agree_majority_le_of_mem_lowDegree,
    Cslib.Circuits.Boolean.Smolensky.abs_agree_majority_sub_half_le_of_ac0Mod,
    Cslib.Circuits.Boolean.Smolensky.abs_expect_signVal_mul_majority_le_of_ac0Mod,
    Cslib.Circuits.Boolean.Smolensky.abs_agree_majority_sub_half_le_log_of_ac0Mod,
    Cslib.Circuits.Boolean.Smolensky.margin_mul_two_pow_le_size_of_approx_majority_ac0Mod,
    Cslib.Circuits.Boolean.Smolensky.exp_size_lb_approx_majority_ac0Mod,
    Cslib.Circuits.Boolean.Smolensky.abs_agree_majority_sub_half_le_of_ac0Mod_primePow
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a against \
    Razborov1987 Mat. Zametki 41(4) (SHA-256 e92bf4b4); Smolensky1987 paywalled/unverified; \
    not human review."
  scope := "Unified characteristic-free proof valid for every prime p (including p = 2) and \
    prime powers p^k, bounding uniform agreement and ±1 correlation of nonuniform AC⁰[p] / \
    AC⁰[p^k] circuits with Majority and giving concrete exponential size lower bounds for \
    (6 + δ) / 10-approximators (nontrivial for δ ≥ 1, exact at δ = 4)."

register_result "smolensky-all-prime-rank-natural-property" where
  title := "All-prime Smolensky rank property is P/poly-natural and useful against AC⁰[p]"
  topic := "circuit complexity"
  sources := [
    { paper := RazborovRudich1997,
      theorem := "Section 3.2",
      locator := "ECCC TR94-010, Section 2 (p. 4) & Section 3.2 (pp. 5–6); JCSS 55(1) pagination \
        unverified" },
    { paper := CarmosinoImpagliazzoKabanetsKolokolova2016,
      theorem := "Theorem 5.3",
      locator := "LIPIcs CCC 2016 Vol. 50, Theorem 5.3 (p. 10:19; sketch p. 10:20)" },
    { paper := Razborov1987,
      theorem := "Theorem 3, Theorem 4",
      locator := "Mat. Zametki 41(4):598–607 (1987), §3 (pp. 603–606); Math. Notes pagination \
        unverified" },
    { paper := Smolensky1987, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Smolensky.isNatural_PPoly_and_isUseful_AC0Mod_rankPropertyMod
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a against LIPIcs CCC \
    2016 Vol. 50 (SHA-256 e28851e0), ECCC TR94-010 (SHA-256 f1eec214), and Mat. Zametki 41(4) \
    (SHA-256 e92bf4b4); Smolensky1987 unverified; not human review."
  scope := "Combines existing largeness and usefulness of rankPropertyMod over ZMod p (single \
    square matrix zeroSumMatrixMod, rank threshold C(n, a) / 2, for every prime p) with \
    O_p(8^n)-size De Morgan circuit constructivity via staged Gauss–Jordan elimination on \
    one-hot ZMod p indicators; certifies PPoly gate count rather than NC² depth."
