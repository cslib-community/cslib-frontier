/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.RealStable
import Mathlib.Tactic.Linarith

/-! # Tests for Real-Stable Multivariate Polynomials -/

public section

namespace CslibFrontierTests.Foundations.Algebra.Polynomial.RealStable

open Cslib.RealStable MvPolynomial

example : (X (0 : Fin 1) + 1 : MvPolynomial (Fin 1) ℝ).IsRealStable := by
  refine Or.inr fun z hz hev => ?_
  simp only [map_add, MvPolynomial.aeval_X, map_one] at hev
  have := congrArg Complex.im hev
  simp only [Complex.add_im, Complex.one_im, add_zero, Complex.zero_im] at this
  linarith [hz 0]

example :
    ((X (0 : Fin 1) + 1 : MvPolynomial (Fin 1) ℝ) +
      C (-2 : ℝ) * pderiv 0 (X (0 : Fin 1) + 1 : MvPolynomial (Fin 1) ℝ)).IsRealStable :=
  isRealStable_add_mul_pderiv (by
    refine Or.inr fun z hz hev => ?_
    simp only [map_add, MvPolynomial.aeval_X, map_one] at hev
    have := congrArg Complex.im hev
    simp only [Complex.add_im, Complex.one_im, add_zero, Complex.zero_im] at this
    linarith [hz 0]) 0 (-2)

end CslibFrontierTests.Foundations.Algebra.Polynomial.RealStable
