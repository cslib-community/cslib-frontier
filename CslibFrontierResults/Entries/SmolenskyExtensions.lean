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
    { paper := BeigelTarui1994,
      theorem := "Section 2.1.1 Lemma 2.1 (MOD_{p^e} modulo-p representation, adapted to \
        depth-3 MOD_p circuit simulation)",
      locator := "author manuscript bt-acc-cc.PS.gz (cis.temple.edu/~beigel), §2.1.1 pp. 5–6" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.exists_modGate_prime_simulation_primePow,
    Cslib.Circuits.Boolean.ACMod_primePow_eq
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author audit by reviewer-t1-1c-shard6 on 2026-12-11. Checked \
    exists_modGate_prime_simulation_primePow and ACMod_primePow_eq in ACC0/PrimePower.lean \
    against open-access BeigelTarui1994 author manuscript \
    (https://cis.temple.edu/~beigel/papers/bt-acc-cc.PS.gz, SHA-256 efcba5b05bf70540, §2.1.1 \
    Lem. 2.1 & helper Fact 2.2 pp. 5–6; CC 4(4) journal pagination and paywalled Smolensky1987 \
    STOC 1987 were not inspected); agent review is not human review."
  scope := "Nonuniform unbounded-fan-in modular-gate circuit classes ACMod / AC0Mod for every \
    prime p and positive exponent k. Beigel–Tarui §2.1.1 Lem. 2.1 (using Fact 2.2, crediting \
    Beigel–Tarui 1991 for Lucas's theorem) proves the polynomial / binomial-coefficient reduction \
    of MOD_{p^e} modulo p, from which Lean derives the explicit depth-3 MOD_p circuit simulation \
    and ACMod (p^k) i = ACMod p i. Historical context Smolensky1987 (STOC 1987) is paywalled and \
    not inspected locally."

register_result "ac0mod-prime-power-separations" where
  title := "Razborov–Smolensky MOD_r and Majority separations for prime-power AC⁰[p^k]"
  topic := "circuit complexity"
  sources := [
    { paper := AroraBarak07,
      theorem := "Section 13.2 Theorem 13.5 (Razborov–Smolensky: MOD_p ∉ ACC⁰(q) for distinct \
        primes, transferred to prime powers p^k)",
      locator := "Web draft 2007-01-08 (SHA-256 da0881782a35bde6), §13.2 printed p. 239 \
        (PDF p. 255)" },
    { paper := Jukna2012,
      theorem := "Section 12.6, p. 352 (unnumbered Razborov–Smolensky MOD_m ∉ AC⁰[p] and \
        Majority ∉ AC⁰[p] separations, transferred to prime powers p^k)",
      locator := "author draft bool-V7.pdf (SHA-256 c8eef12631c393e1), §12.6 printed p. 352 \
        (PDF p. 359)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Smolensky.modGate_notMem_AC0Mod_primePow,
    Cslib.Circuits.Boolean.Smolensky.majority_notMem_AC0Mod_primePow,
    Cslib.Circuits.Boolean.Smolensky.AC0Mod_primePow_ssubset_mul
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author audit by reviewer-t1-1c-shard6 on 2026-12-11. Checked all \
    3 registered theorems in Smolensky/Majority.lean against open-access AroraBarak07 \
    (https://theory.cs.princeton.edu/complexity/book.pdf, SHA-256 da0881782a35bde6, §13.2 \
    Thm. 13.5 p. 239) and Jukna2012 (https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf, SHA-256 \
    c8eef12631c393e1, §12.6 p. 352; prime-power reduction BeigelTarui1994 \
    https://cis.temple.edu/~beigel/papers/bt-acc-cc.PS.gz SHA-256 efcba5b05bf70540 pp. 5–6 is \
    registered in ac0mod-prime-power-collapse). Paywalled historical original Smolensky1987 \
    (STOC 1987) was not inspected and is omitted from sources; agent review is not human review."
  scope := "Transfers Smolensky's MOD_q (q ∣ r, p ≠ q) and Majority lower bounds to prime-power \
    moduli p^k (via the Beigel–Tarui reduction in ac0mod-prime-power-collapse) and proves strict \
    inclusion AC0Mod (p^k) ⊂ AC0Mod (p * q) for distinct primes. Historical original \
    Smolensky1987 (STOC 1987) is paywalled and not inspected locally; AroraBarak07 §13.2 and \
    Jukna2012 §12.6 p. 352 state the general prime separations while illustrating the proof on \
    MOD_2 ∉ AC⁰[3] (Jukna Thm. 12.27's quantitative size bound is not registered here)."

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
