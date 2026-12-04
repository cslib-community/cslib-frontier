/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.MarkovChain.MixingLowerBound

/-!
# Collected results: bottleneck-ratio and distinguishing-statistic mixing lower bounds
-/

register_result "markov-bottleneck-ratio-mixing-lower-bound" where
  title := "Bottleneck-ratio (conductance) lower bound on Markov-chain mixing time"
  topic := "probability"
  sources := [
    { paper := LevinPeres2017, theorem := "Theorem 7.4",
      locator := "2nd ed., Section 7.2, printed p. 90 / PDF p. 106" }
  ]
  theorems := [
    Cslib.Probability.MarkovChain.IsStationary.one_div_four_mul_conductance_le_mixingTime,
    Cslib.Probability.MarkovChain.IsStationary.div_conductance_le_mixingTime
  ]
  corollaries := [
    Cslib.Probability.MarkovChain.IsStationary.half_sub_mul_conductance_le_distToStationary,
    Cslib.Probability.MarkovChain.IsStationary.edgeFlow_pow_compl_le,
    Cslib.Probability.MarkovChain.IsStationary.mixingTime_eq_top_of_conductance_eq_zero
  ]
  review := .recorded
  scope := "Any finite discrete-time Markov chain P : MarkovChain S with stationary distribution \
    π : PMF S (P.IsStationary π), without requiring reversibility or strict positivity of π. Uses \
    Cslib.Probability.MarkovChain.conductance Φ_* (infimum of Q(A, Aᶜ) / π(A) over cuts with \
    0 < π(A) ≤ 1 / 2) and mixingTime P π ε : ℕ∞. Matches Levin–Peres Theorem 7.4: when 0 < Φ_*, \
    any t : ℕ with P.mixingTime π (1 / 4) ≤ t satisfies 1 / (4 Φ_*) ≤ t (and \
    (1 / 2 - ε) / Φ_* ≤ t for arbitrary ε : ℝ); additionally certifies t_mix(ε) = ⊤ for ε < 1 / 2 \
    when π.support.Nontrivial and Φ_* = 0. Non-algorithmic mathematical inequality (standard Lean \
    axioms only; no running-time claim)."

register_result "distinguishing-statistic-sharpened-tv-bound" where
  title := "Sharpened distinguishing-statistic lower bound on total-variation distance"
  topic := "probability"
  sources := [
    { paper := LevinPeres2017, theorem := "Proposition 7.12",
      locator := "2nd ed., Section 7.3.1, Proposition 7.12 (printed p. 94 / PDF p. 110); \
        Lemma 7.10 and Remark 7.11 (printed p. 93 / PDF p. 109)" }
  ]
  theorems := [
    Cslib.Probability.PMF.one_sub_four_div_four_add_sq_le_dist
  ]
  corollaries := [
    Cslib.Probability.PMF.one_sub_dist_mul_sq_sub_expect_le,
    Cslib.Probability.MarkovChain.one_sub_four_div_four_add_sq_le_distToStationary_of_map
  ]
  review := .recorded
  scope := "Any two distributions μ ν : PMF α on a finite type α, any real statistic f : α → ℝ, \
    and parameters σ > 0, r ≥ 0 satisfying (Var_μ(f) + Var_ν(f)) / 2 ≤ σ² and \
    |E_μ[f] - E_ν[f]| ≥ r σ (replacing equality on σ² by an upper bound strictly generalizes the \
    textbook statement; the explicit σ > 0 side condition avoids the degenerate σ = 0, E_μ = E_ν \
    case while the unconditional division-free corollary one_sub_dist_mul_sq_sub_expect_le holds \
    for all μ, ν, f). Concludes 1 - 4 / (4 + r²) ≤ dist μ ν in cslib's total-variation metric \
    (max_A |μ(A) - ν(A)|). Reuses Cslib.Probability.PMF.dist_map_le (Lemma 7.10) to lower-bound \
    MarkovChain.distToStationary under arbitrary projections g : S → β. Non-algorithmic (standard \
    Lean axioms only)."

register_result "distinguishing-statistic-tv-bound" where
  title := "Distinguishing-statistic total-variation lower bound via variance max"
  topic := "probability"
  sources := [
    { paper := LevinPeres2017, theorem := "Proposition 7.9",
      locator := "2nd ed., Section 7.3.1, printed p. 93 / PDF p. 109" }
  ]
  theorems := [
    Cslib.Probability.PMF.one_sub_eight_div_sq_le_dist
  ]
  review := .recorded
  scope := "Any two distributions μ ν : PMF α on a finite type α, real statistic f : α → ℝ, and \
    parameters σ > 0, r > 0 satisfying Var_μ(f) ≤ σ², Var_ν(f) ≤ σ² (capturing max {Var_μ, Var_ν} \
    and common upper bounds), and |E_μ[f] - E_ν[f]| ≥ r σ. Concludes 1 - 8 / r² ≤ dist μ ν, \
    derived from Proposition 7.12 since 1 - 8 / r² ≤ 1 - 4 / (4 + r²) for r > 0. The explicit \
    r > 0 and σ > 0 hypotheses prevent degenerate zero-division and σ = 0, E_μ = E_ν cases. \
    Non-algorithmic (standard Lean axioms only)."
