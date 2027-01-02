/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.GapHammingCompletions

/-!
# Collected results: complex-analytic and real-analytic lower bounds for Gap Hamming completions
-/

register_result "hosseini-gap-hamming-completion-lower-bounds" where
  title := "Complex-analytic exponential trace-norm, γ₂, and rank lower bounds, and \
    real-analytic Ω(√n) γ₂^α lower bounds, for Gap Hamming completions"
  topic := "communication complexity"
  sources := [
    { paper := Hosseini2026GapHamming, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Communication.traceNorm_div_two_pow_ge_of_isGapHammingCompletion,
    Cslib.Communication.gamma2Norm_ge_of_isGapHammingCompletion
  ]
  corollaries := [
    Cslib.Communication.exp_le_l1Coeff_of_X_add_one_pow_dvd,
    Cslib.Communication.two_rpow_le_traceNorm_div_signMatrix_of_gapHammingRel,
    Cslib.Communication.two_rpow_le_gamma2Norm_signMatrix_of_gapHammingRel,
    Cslib.Communication.two_rpow_le_rank_signMatrix_of_gapHammingRel,
    Cslib.Communication.Protocol.depth_ge_of_solves_gapHammingRel,
    Cslib.Communication.gamma2Approx_ge_of_gapHammingRel,
    Cslib.Communication.sqrt_div_ten_le_gamma2Approx_three_of_gapHammingRel
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): all \
    definitions (IsGapHammingCompletion, GapHammingRel, gamma2Norm, gamma2Approx) and nine \
    registered theorems/corollaries have no visible internal Lean defects, but ECCC TR26-344 \
    (Hosseini2026GapHamming) could not be retrieved during the Weizmann outage. Not human review."
  scope := "Unconditional clean-room formalization with two distinct analytic branches. (1) The \
    exponential trace-norm, `γ₂`, rank, and deterministic-depth bounds use a complex-analytic \
    proof via Jensen's formula (Mahler measure) and Taylor remainder at `w = -1` \
    (`exp_le_l1Coeff_of_X_add_one_pow_dvd`, `1 ≤ n`), hypercube symmetrization, \
    Bernstein-Fourier identities, and Walsh-Hadamard trace-norm duality: \
    `traceNorm_div_two_pow_ge_of_isGapHammingCompletion` and \
    `gamma2Norm_ge_of_isGapHammingCompletion` cover arbitrary real completions of \
    `IsGapHammingCompletion t₁ t₂ a b` (`a ≠ b`) for `1 ≤ n` and `t₂ ≤ n` (non-vacuous for \
    `t₁ < t₂`, governed by `m = min (t₁ + 1) (n - t₂ + 1)`); the `GapHammingRel n g` total \
    Boolean completion corollaries (`traceNorm`, `gamma2Norm`, `rank`, and \
    `Protocol.depth_ge_of_solves_gapHammingRel`, giving linear `n ≤ 200 * p.depth`) require \
    `1000 ≤ n` and `0 ≤ g ≤ n / 4`. (2) The approximate factorization-norm `γ₂^α` bounds use a \
    real-analytic proof via hypercube symmetrization, the real Bernstein-Fourier identity, \
    Hoeffding's binomial tail inequality, and the mean value theorem (not complex analysis): \
    `gamma2Approx_ge_of_gapHammingRel` requires `1 ≤ n`, `0 ≤ g`, `1 ≤ α`, and \
    `2 * g / n + √(2 * log (4 * α) / n) ≤ 1 / 2`, and \
    `sqrt_div_ten_le_gamma2Approx_three_of_gapHammingRel` gives `√n / 10 ≤ γ₂^3` for `100 ≤ n` \
    at gap `√n`."
