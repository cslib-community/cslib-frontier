/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.BaurStrassenDegreeBound

/-! # Strassen and Baur–Strassen degree bounds for arithmetic circuits -/

register_result "strassen-degree-bound" where
  title := "Strassen's degree bound for arithmetic circuits"
  topic := "algebraic complexity"
  sources := [
    { paper := Strassen1973, theorem := unverified, locator := unverified },
    { paper := BurgisserClausenShokrollahi1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Program.graphPiece_finrank_le,
    Cslib.Circuits.Circuit.two_pow_nonscalarMulCost_ge_of_linearIndependent,
    Cslib.Circuits.Circuit.two_pow_nonscalarMulCost_ge_of_linearIndependent_domain,
    Cslib.Circuits.Circuit.smoothFiber_card_le_two_pow_nonscalarMulCost,
    Cslib.Circuits.Circuit.smoothFiber_card_le_two_pow_nonscalarMulCost_algebraicClosure
  ]
  corollaries := [
    Cslib.Circuits.Circuit.factorial_le_two_pow_nonscalarMulCost_of_esymmTuple,
    Cslib.Circuits.Circuit.factorial_le_two_pow_nonscalarMulCost_of_prodSubEval
  ]
  scope := "Division-free arithmetic circuits over arithSignature K computing formal \
    multivariate polynomials in MvPolynomial (Fin n) K, measuring complexity by \
    nonscalarMulCost (the number of multiplication gates whose two input wires both compute \
    non-constant formal polynomials; additions and scalar multiplications are free). Over any \
    field K, the degree-t slice of Strassen's graded subalgebra has dimension at most \
    2 ^ nonscalarMulCost * choose (t + n) n, any D-point linear-independence witness yields \
    D ≤ 2 ^ nonscalarMulCost (extended to any integral domain K via base change to \
    FractionRing K), and any D distinct points in a common fibre of n degree-1 graph-piece \
    polynomials with nonsingular Jacobian satisfy D ≤ 2 ^ nonscalarMulCost (extended over \
    AlgebraicClosure K). Corollaries give n! ≤ 2 ^ nonscalarMulCost over any integral domain \
    K for the tuple of elementary symmetric polynomials (e_1, …, e_n) and for multipoint \
    evaluation of ∏ i, (a j - X i) at n distinct points. Rational-function circuits with \
    division gates and the full projective-variety degree formulation are not covered; exact \
    theorem numbers and page locators in Strassen1973 and BurgisserClausenShokrollahi1997 \
    remain unverified."

register_result "baur-strassen-single-polynomial-lower-bounds" where
  title := "Baur–Strassen Ω(n log d) power-sum and Ω(m log m) elementary symmetric lower bounds"
  topic := "algebraic complexity"
  sources := [
    { paper := BaurStrassen1983,
      theorem := "Theorem 1, Theorem 2, Corollary 1, and Corollary 2",
      locator := "TCS 22(3), 1983, Sec. 2, p. 318; Sec. 3, p. 322 (Cor. 1) and \
        pp. 323–325 (Cor. 2); Sec. 4, p. 329" },
    { paper := Strassen1973, theorem := unverified, locator := unverified },
    { paper := BurgisserClausenShokrollahi1997, theorem := unverified, locator := unverified }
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
    ArithOp.mulCost. Combined with Strassen's degree bound, any circuit over an integral \
    domain K computing the power sum ∑ i, X i ^ (d + 1) when d + 1 is invertible in K \
    satisfies d ^ n ≤ 2 ^ (3 * nonscalarMulCost) and n * Nat.log 2 d ≤ 3 * nonscalarMulCost; \
    and over any integral domain K of arbitrary characteristic, any circuit computing a \
    single elementary symmetric polynomial esymm (Fin n) K k (1 ≤ k < n) satisfies \
    (min k (n - k))! ≤ 2 ^ (3 * nonscalarMulCost) and (min k (n - k) / 2) * Nat.log 2 \
    (min k (n - k) / 2) ≤ 3 * nonscalarMulCost (with corollaries for total multiplication \
    count ArithOp.mulCost). Division gates, upper-bound constructions, and discriminant or \
    resultant corollaries of BaurStrassen1983 are not covered; Strassen1973 and \
    BurgisserClausenShokrollahi1997 theorem numbers and locators remain unverified."
  review := .agentReviewed
  reviewNote := "Independent agent source check by up-srccheck-batch-c against \
    BaurStrassen1983 (TCS 22(3), SHA-256 828e8c9e); Strassen1973/BCS1997 unverified; \
    not human review."
