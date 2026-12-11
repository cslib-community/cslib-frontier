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
      theorem := "Theorems 3.10–3.12, Theorem 4.2, and Theorem 5.8 (relativized NW \
        derandomization and E-hardness implies PH ⊆ ⊕P)",
      locator := "ECCC TR98-075 (1998), Section 3.2, printed p. 6 / PDF p. 7; Section 4, printed \
        p. 7 / PDF p. 8; Section 5.1, printed p. 9 / PDF p. 10" },
    { paper := Vadhan2012,
      theorem := "Theorem 7.19, Theorem 7.62, and Theorem 7.63 (worst-case to average-case \
        hardness amplification in E and Nisan–Wigderson PRG)",
      locator := "Foundations and Trends in TCS 7(1–3), 2012, Chapter 7, printed pp. 232 & 259 / \
        PDF pp. 235 & 262" },
    { paper := AroraBarak07,
      theorem := "Theorem 7.17 (Adleman), Theorem 9.11 (Toda), and Chapter 6 Exercise 1 (Kannan)",
      locator := "Web draft 2007-01-08, printed pp. 113, 126 & 179 / PDF pp. 129, 142 & 195" }
  ]
  theorems := [
    Cslib.Complexity.BPOp_PPolyOn_subset_PPolyOn,
    Cslib.Complexity.PH_subset_PPolyOn_of_ParityP_subset_PPolyOn,
    Cslib.Complexity.mem_PWithOracle_of_boundedError_of_mem_PPolyOn_of_isAverageCaseHard,
    Cslib.Complexity.PH_subset_ParityP_of_isAverageCaseHard_of_ParityP_subset_PPolyOn,
    Cslib.Complexity.exists_mem_ParityP_notMem_SIZE_of_isAverageCaseHard,
    Cslib.Complexity.exists_mem_ParityP_notMem_SIZE_of_eventually_two_pow_le_complexity
  ]
  review := .recorded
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
