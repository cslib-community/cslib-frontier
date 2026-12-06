/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.OperatorScaling

/-!
# Operator scaling: capacity lower bounds, Gurvits' criterion, and quantitative progress
-/

open Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling in
register_result "ggow-operator-scaling-capacity-and-convergence" where
  title := "Operator scaling capacity lower bounds, Gurvits' criterion, and exact Algorithm G \
    convergence"
  topic := "algebraic complexity"
  sources := [
    { paper := GargGurvitsOliveiraWigderson2020,
      theorem := "Proposition 2.7, Proposition 2.8, Theorem 2.12, Theorem 2.14, Lemma 2.17, \
        Theorem 2.18, Theorem 2.20, Lemma 5.1, Lemma 5.2, and Theorem 5.3",
      locator := "arXiv:1511.03730v4, Sec. 2.1–2.3, pp. 20–28; Sec. 5, pp. 45–48" },
    { paper := Gurvits2004,
      theorem := "Proposition 2.4, Definition 4.2, Definition 4.4, and Theorem 4.6",
      locator := "arXiv:quant-ph/0303055, Sec. 2, p. 5; Sec. 4, pp. 12–15" }
  ]
  theorems := [
    inv_pow_le_capacity_of_blowup_witness,
    inv_pow_le_capacity_rightNorm_of_blowup,
    not_isRankDecreasing_of_dsDist_lt,
    exists_exactIter_dsDist_lt
  ]
  corollaries := [
    capacity_scale,
    trace_sum_kronecker_mul_transpose_le,
    isRankDecreasing_one_iff_transpose,
    not_isRankDecreasing_of_dsDist_le_inv_succ,
    prod_le_exp_neg_min_div_six,
    exp_mul_capacity_le_leftNorm,
    exp_mul_capacity_le_rightNorm
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-c against \
    arXiv:1511.03730v4 (SHA-256 f840d941), arXiv:quant-ph/0303055 (SHA-256 bb294d64), and \
    Combinatorica 20(4) Linial–Samorodnitsky–Wigderson Lemma 3.10 (SHA-256 75a3ba30; \
    STOC 1998 unverified); not human review."
  scope := "Real-analytic core of operator scaling over real n × n Kraus tuples \
    A : Fin m → Matrix (Fin n) (Fin n) ℝ (n ≥ 1). Proves the GGOW capacity lower bounds \
    ((n : ℝ) ^ (2 * n))⁻¹ ≤ capacity A and \
    ((M * m * n : ℝ) ^ (3 * n))⁻¹ ≤ capacity (rightNorm A) parameterized over any explicit \
    nonnegative-integer blow-up witness D : Fin m → Matrix (Fin d) (Fin d) ℕ with \
    det (∑ i, D i ⊗ₖ A i) ≠ 0 and squared Frobenius norm ≤ n ^ 2 * d (with d cancelling); \
    Gurvits' doubly-stochastic rank non-decrease criterion under dsDist A < 1 / n for left- or \
    right-normalized operators; robust AM-GM ∏ i, x i ≤ exp (-min η 1 / 6) (following \
    Linial–Samorodnitsky–Wigderson, Combinatorica 20(4) Lemma 3.10, and GGOW Lemma 5.1); \
    per-step exponential capacity progress; and exact alternating Algorithm G convergence to \
    dsDist < γ within t steps when exp (-t * γ / 6) < capacity (rightNorm A). Blow-up existence \
    from ncRANK (shrunk-subspace duality), finite-precision bit-complexity rounding, and the \
    end-to-end polynomial-time decision algorithm are outside this module."
