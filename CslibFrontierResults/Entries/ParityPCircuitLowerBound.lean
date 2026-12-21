/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.ParityP.CircuitLowerBound

/-!
# Collected results: hardness-vs-randomness `⊕P` circuit lower bounds and Adleman for `BP·(P/poly)`
-/

register_result "klivans-van-melkebeek-parityp-circuit-lower-bound" where
  title := "Exponential circuit lower bounds in E imply PH ⊆ ⊕P (under ⊕P ⊆ P/poly) and \
    fixed-polynomial circuit lower bounds for ⊕P"
  topic := "circuit complexity"
  sources := [
    { paper := KlivansVanMelkebeek2002,
      theorem := "Section 5.1 Theorem 5.8 (non-uniformly simulated instance: E-hardness and \
        ⊕P ⊆ P/poly imply PH ⊆ ⊕P)",
      locator := "SICOMP 2002 author manuscript r-gni-sicomp.ps (2002-02-26), §5.1 printed \
        p. 16 (PDF p. 17)" },
    { paper := Vadhan2012,
      theorem := "Section 7.4.2 Corollary 7.20(1) (derandomization from exponential \
        average-case hardness in E, generalized to bounded-error P/poly relations)",
      locator := "Foundations and Trends in TCS 7(1–3), 2012, §7.4.2 printed p. 233 \
        (PDF p. 236)" },
    { paper := AroraBarak07,
      theorem := "Section 7.6 Theorem 7.17 (Adleman, generalized to BP·(P/poly) ⊆ P/poly)",
      locator := "Web draft 2007-01-08 (SHA-256 da0881782a35bde6), §7.6 printed pp. 126–127 \
        (PDF pp. 142–143)" }
  ]
  theorems := [
    Cslib.Complexity.BPOp_PPolyOn_subset_PPolyOn,
    Cslib.Complexity.PH_subset_PPolyOn_of_ParityP_subset_PPolyOn,
    Cslib.Complexity.mem_PWithOracle_of_boundedError_of_mem_PPolyOn_of_isAverageCaseHard,
    Cslib.Complexity.PH_subset_ParityP_of_isAverageCaseHard_of_ParityP_subset_PPolyOn,
    Cslib.Complexity.exists_mem_ParityP_notMem_SIZE_of_isAverageCaseHard,
    Cslib.Complexity.exists_mem_ParityP_notMem_SIZE_of_eventually_two_pow_le_complexity
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author audit by reviewer-t1-1c-shard6 on 2026-12-11. Checked \
    opened definitions (IsAverageCaseHard, DecidesWithBoundedError, ParityP, PH, SIZE) and all 6 \
    registered theorems in ParityP/CircuitLowerBound.lean against open-access \
    KlivansVanMelkebeek2002 SICOMP 2002 author manuscript \
    (https://pages.cs.wisc.edu/~dieter/Papers/r-gni-sicomp.ps, 2002-02-26, SHA-256 \
    9629a724169c29be, §5.1 Thm. 5.8 printed p. 16 / PDF p. 17; also §3–§4 Thms. 3.2–3.3, 3.13, \
    4.4 & Lem. 4.2 printed pp. 7, 10, 13–14), Vadhan2012 author PDF (\
    https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf, \
    SHA-256 bf2ce542208824eb, §7.4.2 Cor. 7.20(1) p. 233; upstream Thms. 7.19 & 7.62–7.63 \
    pp. 232–233, 259), and AroraBarak07 web draft \
    (https://theory.cs.princeton.edu/complexity/book.pdf, SHA-256 da0881782a35bde6, §7.6 \
    Thm. 7.17 pp. 126–127; imported Toda §9.3 Thm. 9.11 / §9.3.2 Lem. 9.18 pp. 179, 181 & \
    Kannan Ch. 6 Ex. 1 p. 113); agent review is not human review."
  scope := "Native multi-tape E encBits, ParityP, PH, PWithOracle, and De Morgan gate-count \
    complexity interpretation / SIZE (fun n => c' * (n + 1) ^ k). Proves Adleman's theorem for \
    BP·(P/poly) ⊆ P/poly and ⊕P ⊆ P/poly → PH ⊆ P/poly; proves Nisan–Wigderson oracle \
    derandomization of bounded-error P/poly relations into PWithOracle under average-case \
    hardness 2 ^ (n / c) in E; combines Toda (PH ⊆ BP·⊕P) and Papadimitriou–Zachos (P^{⊕P} ⊆ ⊕P) \
    to deduce PH ⊆ ⊕P under average-case E-hardness plus ⊕P ⊆ P/poly (the non-uniformly \
    simulated instance of Klivans–van Melkebeek Theorem 5.8); and combines with Kannan's Σ₃ \
    lower bound and worst-case-to-average-case hardness amplification in E to show that \
    worst-case 2 ^ (γ * n) circuit hardness in E (γ > 0) implies ∀ k, ∃ L ∈ ⊕P, ∀ c', L ∉ SIZE \
    (c' * (n + 1) ^ k). Historical credits (paywalled/unverified journal editions): Adleman1978, \
    Kannan1982, PapadimitriouZachos1983, Toda1991, NisanWigderson1994, ImpagliazzoWigderson1997, \
    SudanTrevisanVadhan2001."
