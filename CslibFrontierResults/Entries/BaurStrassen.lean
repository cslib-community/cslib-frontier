/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.BaurStrassenDegreeBound.DegreeBound
import CslibFrontier.Computability.Circuit.Arithmetic.BaurStrassenDegreeBound.NonscalarGradient
import CslibFrontier.Computability.Circuit.Arithmetic.BaurStrassenDegreeBound.Symmetric

/-! # Baur–Strassen lower bounds for arithmetic circuits -/

register_result "baur-strassen-single-polynomial-lower-bounds" where
  title := "Baur–Strassen partial-derivative bound and Ω(n log d) power-sum lower bound"
  topic := "algebraic complexity"
  sources := [
    { paper := BaurStrassen1983,
      theorem := "Theorem 1, Theorem 2 (L₂ multiplication bound), and Corollary 1",
      locator := "TCS 22(3), 1983, Sec. 2, p. 318 (Thm. 1); Sec. 3, p. 322 (Cor. 1); \
        Sec. 4, p. 329 (Thm. 2, L₂ bound)" }
  ]
  theorems := [
    Cslib.Circuits.Circuit.exists_gradient_nonscalarMulCost,
    Cslib.Circuits.Circuit.pow_le_two_pow_three_mul_nonscalarMulCost_of_psum,
    Cslib.Circuits.Circuit.mul_log_le_three_mul_nonscalarMulCost_of_psum
  ]
  corollaries := [
    Cslib.Circuits.Circuit.pow_le_two_pow_three_mul_mulCost_of_psum,
    Cslib.Circuits.Circuit.mul_log_le_three_mul_mulCost_of_psum
  ]
  scope := "Division-free arithmetic circuits over arithSignature K computing formal \
    polynomials. Over any commutative semiring K, exists_gradient_nonscalarMulCost constructs \
    a circuit computing output j and all n formal partial derivatives with \
    nonscalarMulCost ≤ 3 * c.nonscalarMulCost (Thm. 1), mulCost ≤ 3 * c.program.cost \
    ArithOp.mulCost (Thm. 2, L₂ multiplication bound), and size ≤ 5 * c.size + 2 (weaker than \
    Thm. 2's L₁ ≤ 4 L₁(f) / (2A + M, 2S, 3M) total-operation bound). Combined with Strassen's \
    degree bound proved as an intermediate step in the same module (standalone Strassen1973 and \
    BurgisserClausenShokrollahi1997 locators remain unverified because those sources are \
    paywalled), any circuit over an integral domain K computing the power sum \
    ∑ i, X i ^ (d + 1) when d + 1 is invertible in K satisfies d ^ n ≤ 2 ^ (3 * \
    nonscalarMulCost) and n * Nat.log 2 d ≤ 3 * nonscalarMulCost (Cor. 1; with corollaries \
    for total multiplication count ArithOp.mulCost). Division gates, upper-bound \
    constructions, discriminant or resultant corollaries, and Corollary 2's \
    Ω(n log min(k, n - k)) elementary symmetric lower bound are out of scope (the same module \
    also includes unregistered standalone division-free Ω(m log m) bounds for m = \
    min k (n - k), which yield only a constant bound for fixed k—trivial 1 ≤ 2 ^ (3 * cost) \
    at k = 1, and 0 for m ≤ 3 in the log form, e.g. at k = 3 where BaurStrassen1983 eq. (16) \
    gives (n - 2) / 3)."
  review := .agentReviewed
  reviewNote := "Independent agent source check by up-srccheck-batch-c against \
    BaurStrassen1983 (TCS 22(3), SHA-256 828e8c9e) covers Theorem 1, Theorem 2 (L₂ \
    multiplication bound), and Corollary 1; Corollary 2 and the standalone Ω(m log m) \
    elementary symmetric bounds were removed from this entry because they do not prove \
    Corollary 2's Ω(n log m) bound; not human review."
