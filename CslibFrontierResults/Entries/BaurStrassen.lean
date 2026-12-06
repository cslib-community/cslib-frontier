/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.BaurStrassenDegreeBound

/-! # Baur–Strassen lower bounds for arithmetic circuits -/

register_result "baur-strassen-single-polynomial-lower-bounds" where
  title := "Baur–Strassen Ω(n log d) power-sum and Ω(m log m) elementary symmetric lower bounds"
  topic := "algebraic complexity"
  sources := [
    { paper := BaurStrassen1983,
      theorem := "Theorem 1, Theorem 2, Corollary 1, and Corollary 2",
      locator := "TCS 22(3), 1983, Sec. 2, p. 318; Sec. 3, p. 322 (Cor. 1) and \
        pp. 323–325 (Cor. 2); Sec. 4, p. 329" }
  ]
  theorems := [
    Cslib.Circuits.Circuit.exists_gradient_nonscalarMulCost,
    Cslib.Circuits.Circuit.pow_le_two_pow_three_mul_nonscalarMulCost_of_psum,
    Cslib.Circuits.Circuit.mul_log_le_three_mul_nonscalarMulCost_of_psum,
    Cslib.Circuits.Circuit.factorial_min_le_two_pow_three_mul_nonscalarMulCost_of_esymm,
    Cslib.Circuits.Circuit.half_min_mul_log_le_three_mul_nonscalarMulCost_of_esymm
  ]
  corollaries := [
    Cslib.Circuits.Circuit.pow_le_two_pow_three_mul_mulCost_of_psum,
    Cslib.Circuits.Circuit.mul_log_le_three_mul_mulCost_of_psum,
    Cslib.Circuits.Circuit.factorial_min_le_two_pow_three_mul_mulCost_of_esymm,
    Cslib.Circuits.Circuit.half_min_mul_log_le_three_mul_mulCost_of_esymm
  ]
  scope := "Division-free arithmetic circuits over arithSignature K computing formal \
    polynomials. Over any commutative semiring K, exists_gradient_nonscalarMulCost constructs \
    a circuit computing output j and all n formal partial derivatives with size ≤ 5 * c.size \
    + 2, nonscalarMulCost ≤ 3 * c.nonscalarMulCost, and mulCost ≤ 3 * c.program.cost \
    ArithOp.mulCost. Combined with Strassen's degree bound proved as an intermediate step in \
    the same module (standalone Strassen1973 and BurgisserClausenShokrollahi1997 locators \
    remain unverified because those sources are paywalled), any circuit over an integral \
    domain K computing the power sum ∑ i, X i ^ (d + 1) when d + 1 is invertible in K \
    satisfies d ^ n ≤ 2 ^ (3 * nonscalarMulCost) and n * Nat.log 2 d ≤ 3 * nonscalarMulCost; \
    and over any integral domain K of arbitrary characteristic, any circuit computing a \
    single elementary symmetric polynomial esymm (Fin n) K k (1 ≤ k < n) satisfies \
    (min k (n - k))! ≤ 2 ^ (3 * nonscalarMulCost) and (min k (n - k) / 2) * Nat.log 2 \
    (min k (n - k) / 2) ≤ 3 * nonscalarMulCost (with corollaries for total multiplication \
    count ArithOp.mulCost). Division gates, upper-bound constructions, and discriminant or \
    resultant corollaries of BaurStrassen1983 are not covered, and the elementary symmetric \
    bound proves Ω(m log m) (m = min k (n - k)) rather than Corollary 2's Ω(n log m)."
  review := .agentReviewed
  reviewNote := "Independent agent source check by up-srccheck-batch-c against \
    BaurStrassen1983 (TCS 22(3), SHA-256 828e8c9e); not human review."
