/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.GoldenThompson

/-! # Golden–Thompson inequality, Lie–Trotter formula, and square-root Cordes inequality -/

register_result "golden-thompson-inequality" where
  title := "Golden–Thompson trace and operator-norm inequalities for Hermitian matrices"
  topic := "linear algebra"
  sources := [
    { paper := ForresterThompson2014,
      theorem := "Equation (1.1) and equation (3.17) (p = ∞)",
      locator := "arXiv:1408.2008v1, Section 1, p. 1 (trace) and Section 3, p. 8 (norm)" }
  ]
  theorems := [
    Matrix.trace_exp_add_le_trace_exp_mul_exp,
    Matrix.l2_opNorm_exp_add_le_l2_opNorm_exp_mul_exp
  ]
  scope := "Applies to all complex Hermitian matrices A, B : Matrix ι ι ℂ over any finite \
    decidable index type ι (including empty ι). Because Matrix.trace on Matrix ι ι ℂ is \
    ℂ-valued, the trace inequality compares Complex.re on both sides; both traces are real and \
    nonnegative by Matrix.IsHermitian.posSemidef_exp and Matrix.PosSemidef.trace_mul_nonneg. \
    The norm inequality is the L2Operator (p → ∞ spectral-norm) case of equation (3.17); \
    general Schatten p-norms, general unitarily invariant norms, and equality characterization \
    are not included."

register_result "lie-trotter-matrix-product-formula" where
  title := "Lie–Trotter product formula for complex matrices"
  topic := "linear algebra"
  sources := [
    { paper := ForresterThompson2014, theorem := "Equation (2.8)",
      locator := "arXiv:1408.2008v1, Section 2.2, p. 5" }
  ]
  theorems := [Matrix.tendsto_lieTrotter]
  scope := "Applies to all square complex matrices A, B : Matrix ι ι ℂ over any finite \
    decidable index type ι, with convergence (exp ((m : ℝ)⁻¹ • A) * exp ((m : ℝ)⁻¹ • B)) ^ m → \
    exp (A + B) along Filter.atTop in the L2Operator (equivalently product) topology on \
    Matrix ι ι ℂ. Infinite-dimensional operator semigroups are not covered."

register_result "cordes-inequality-sqrt" where
  title := "Square-root Cordes operator-norm inequality for positive semidefinite matrices"
  topic := "linear algebra"
  sources := [
    { paper := FujiiMicicHotPecaricSeo2012, theorem := "Theorem 5.10 (p = 1/2 case)",
      locator := "Chapter 5, Section 5.2, printed p. 122 (PDF p. 142)" }
  ]
  theorems := [Matrix.PosSemidef.l2_opNorm_sqrt_mul_sqrt_sq_le]
  scope := "Square-root specialization (p = 1/2, squared to ‖√A * √B‖ ^ 2 ≤ ‖A * B‖) for \
    positive semidefinite complex matrices A, B : Matrix ι ι ℂ over any finite decidable index \
    type ι under Matrix.Norms.L2Operator and CFC.sqrt. General exponents 0 < p ≤ 1, the reverse \
    inequality for p > 1, and infinite-dimensional bounded Hilbert-space operators are not \
    included."
