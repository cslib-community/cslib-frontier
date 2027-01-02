/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.GapHammingCompletions.JensenTaylor
public import CslibFrontier.Computability.Communication.GapHammingCompletions.BernsteinFourier
public import CslibFrontier.Computability.Communication.GapHammingCompletions.Symmetrization
public import CslibFrontier.Computability.Communication.GapHammingCompletions.TraceNormBounds
public import CslibFrontier.Computability.Communication.GapHammingCompletions.Corollaries
public import CslibFrontier.Computability.Communication.GapHammingCompletions.ApproxNorm

/-!
# Complex-Analytic and Real-Analytic Lower Bounds for Completions of Gap Hamming

Umbrella module re-exporting the clean-room formalization of complex-analytic exponential
trace-norm, `γ₂` factorization-norm, matrix-rank, and deterministic communication complexity lower
bounds, together with real-analytic `Ω(√n)` approximate factorization-norm `γ₂^α` lower bounds,
for completions of Gap Hamming inspired by the public ECCC abstract of Kaave Hosseini
[Hosseini2026GapHamming] (ECCC TR26-344; internal paper theorem/lemma numbers were not verified
against the PDF), decoupled from `CslibFrontier.Computability.Streaming.*` by importing
`CslibFrontier.Computability.Communication.GapHamming.LowerBound`:

* `CslibFrontier.Computability.Communication.GapHammingCompletions.JensenTaylor`: complex-analytic
  Jensen–Taylor coefficient-`ℓ₁` lower bound for degree-`≤ n` polynomials vanishing to order `m` at
  `-1` (`exp_le_l1Coeff_of_X_add_one_pow_dvd_of_natDegree_le`,
  `exp_le_l1Coeff_of_X_add_one_pow_dvd`).
* `CslibFrontier.Computability.Communication.GapHammingCompletions.BernsteinFourier`: radial
  Fourier-to-Bernstein polynomial identities (`prefixBitString`, `radialFourierCoeff`,
  `eval_radialFourierPoly`, `sum_radialFourierCoeff_mul_pow_eq_bernstein`,
  `dvd_bernstein_add_one`).
* `CslibFrontier.Computability.Communication.GapHammingCompletions.Symmetrization`: hypercube group
  symmetrization (`symmetrizeMatrix`), shell bounds, trace-norm contraction, and Walsh–Hadamard
  Fourier `ℓ₁` trace-norm duality (`two_pow_mul_sum_abs_fourierCoeff_le_traceNorm`).
* `CslibFrontier.Computability.Communication.GapHammingCompletions.TraceNormBounds`:
  `IsGapHammingCompletion`, parametric and explicit `2 ^ (n / 400)` / `2 ^ (n / 500)` trace-norm
  and `γ₂` lower bounds for arbitrary real completions.
* `CslibFrontier.Computability.Communication.GapHammingCompletions.Corollaries`: total Boolean
  completion bridges, deterministic communication complexity lower bound
  `Protocol.depth_ge_of_solves_gapHammingRel`, and `2 ^ (n / 200)` matrix-rank lower bounds
  (`traceNorm_sq_le_rank_mul_sum_sq`, `two_rpow_le_mul_rank_of_gapHamming_pmOne_bounded`,
  `two_rpow_le_rank_signMatrix_of_gapHammingRel`).
* `CslibFrontier.Computability.Communication.GapHammingCompletions.ApproxNorm`: real-analytic
  approximate factorization-norm `γ₂^α` lower bounds via Bernstein-Fourier, Hoeffding's binomial
  tail, and the mean value theorem (independent of the complex-analytic `JensenTaylor` branch;
  `gamma2Approx_ge_of_gapHammingRel`, `sqrt_div_ten_le_gamma2Approx_three_of_gapHammingRel`).

## References

* [K. Hosseini, *Complex-Analytic Lower Bounds for Completions of Gap
  Hamming*][Hosseini2026GapHamming], ECCC TR26-344 (Nov. 2026)
* [N. Linial and A. Shraibman, *Lower Bounds in Communication Complexity Based on Factorization
  Norms*][LinialShraibman2009]
-/
