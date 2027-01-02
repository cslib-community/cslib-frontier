/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.OperatorScaling

/-!
# Operator scaling: Gurvits' criterion and exact Algorithm G convergence
-/

open Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling in
register_result "ggow-operator-scaling-capacity-and-convergence" where
  title := "Gurvits' rank non-decrease criterion and exact Algorithm G convergence for operator \
    scaling"
  topic := "algebraic complexity"
  sources := [
    { paper := GargGurvitsOliveiraWigderson2020,
      theorem := "Propositions 2.7–2.8, Theorem 2.12, Lemma 2.17, Lemmas 5.1–5.2, and \
        Theorems 2.14 & 5.3 (capacity-growth argument)",
      locator := "arXiv:1511.03730v4, §§2.1–2.3 pp. 20–25 & §5 pp. 45–48" },
    { paper := Gurvits2004,
      theorem := "Proposition 2.4, Definition 4.2, Definition 4.4, and Theorem 4.6",
      locator := "arXiv:quant-ph/0303055 v1, Prop. 2.4 p. 5 & §4 pp. 12–15" }
  ]
  theorems := [
    not_isRankDecreasing_of_dsDist_lt,
    exists_exactIter_dsDist_lt
  ]
  corollaries := [
    capacity_scale,
    capacity_le_one_of_cpOp_one,
    capacity_le_one_of_cpDual_one,
    capacity_leftNorm,
    capacity_rightNorm,
    trace_sum_kronecker_mul_transpose_le,
    isRankDecreasing_one_iff_transpose,
    not_isRankDecreasing_of_dsDist_le_inv_succ,
    prod_le_exp_neg_min_div_six,
    exp_mul_capacity_le_leftNorm,
    exp_mul_capacity_le_rightNorm
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet primary-source review by coordinator-codex-edemaine (@edemaine) \
    at 798cbdfad802628a7ba0993d35f83f38c7d63449 \
    (https://github.com/cslib-community/cslib-frontier/pull/11547#pullrequestreview-6210210055): \
    checked GGOW v4 §§2.1–2.3 pp. 20–25 & §5 pp. 45–48, Gurvits arXiv v1 Prop. 2.4 p. 5 & \
    §4 pp. 12–15, and the LSW journal copy Lemma 3.10 p. 557 (noting Lean's global clipped \
    exponential bound matches GGOW Lemma 5.1, whereas LSW Lemma 3.10 has the local expansion \
    1 - Δ/2 + O(Δ^(3/2))); independent Codex agent source review, not human review."
  scope := "Real-analytic core of operator scaling over real n × n Kraus tuples \
    A : Fin m → Matrix (Fin n) (Fin n) ℝ (n ≥ 1), where real transpose gives the real form of \
    the complex-adjoint equations. Proves capacity multiplicativity and unit upper bounds (GGOW \
    Propositions 2.7–2.8), matrix Cauchy–Schwarz (Lemma 2.17), Gurvits' doubly-stochastic rank \
    non-decrease criterion under dsDist A < 1 / n and ≤ 1 / (n + 1) for left- or \
    right-normalized operators (Theorem 2.12), global clipped exponential robust AM-GM \
    ∏ i, x i ≤ exp (-min η 1 / 6) matching GGOW Lemma 5.1 (whereas Linial–Samorodnitsky–\
    Wigderson journal Lemma 3.10, p. 557, has the local expansion 1 - Δ/2 + O(Δ^(3/2))), \
    per-step exponential capacity progress (Lemma 5.2), and the common analytic capacity-growth \
    step exists_exactIter_dsDist_lt: when A is rank non-decreasing (¬ IsRankDecreasing A 1), \
    γ ≤ 1, and exp (-t * γ / 6) < capacity (rightNorm A), an exact iterate j ≤ t enters \
    dsDist < γ. GGOW v4 Theorems 2.14 and 5.3 are sources for this capacity-growth argument \
    (Theorem 2.14 uses a lower bound in the integer-input rank decision analysis, Theorem 5.3 \
    concludes a multiplicative approximation to capacity, and Gurvits Theorem 4.6 is the related \
    qualitative convergence result). Unconditional capacity lower bounds from \
    ¬ IsRankDecreasing A 1 (GGOW Theorems 2.18 & 2.20) and the unconditional exact-arithmetic \
    Algorithm G stopping criterion are now formalized in BlowUpWitness.lean (see \
    ggow-unconditional-capacity-lower-bounds and ggow-exact-algorithm-g-stopping-criterion); \
    finite-precision truncation (OperatorScalingTruncation.lean) and the polynomial-time \
    decision algorithm remain open under #11594 and outside this entry."
