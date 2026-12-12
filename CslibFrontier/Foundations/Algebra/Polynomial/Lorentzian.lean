/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.Basic
public import CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.Bivariate
public import CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.Equivalence
public import CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.LogConcavity
public import CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.Operators
public import CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.StrictClosure
public import CslibFrontier.Init

/-!
# Brändén–Huh Lorentzian Homogeneous Polynomials and Gurvits Strong Log-Concavity

Umbrella re-export module for the real multivariate formalization of Lorentzian polynomials
(Brändén and Huh, 2020; Anari, Liu, Oveis Gharan, and Vinzant, 2024; Gurvits, 2009).

## Module organization

* `CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.Basic`: Cauchy–Sylvester Lorentzian
  matrix signature (`HasAtMostOnePosEig`), discrete M-convexity (`IsMConvexSupport`), core
  definitions (`IsStrictlyLorentzian`, `IsLorentzian`, `IsStronglyLogConcave`,
  `InStrictLorentzianClosure`, `iterPDeriv`, `dirDeriv`, `bivHomog`), and partial-derivative
  closure.
* `CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.LogConcavity`: ALOV local-to-global
  positive-orthant Hessian bound and log-concavity (`IsLorentzian.concaveOn_log_and_hessian`).
* `CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.Equivalence`: Brändén–Huh Theorem 2.30
  (`isLorentzian_iff_isStronglyLogConcave`) and coefficientwise limit closure
  (`isLorentzian_of_tendsto`).
* `CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.Operators`: closure under nonnegative
  directional derivatives (`IsLorentzian.dirDeriv`), nonnegative linear substitutions
  (`IsLorentzian.linearSubst`), variable renamings (`IsLorentzian.rename`), and products
  (`IsLorentzian.mul`).
* `CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.StrictClosure`: zero-Puiseux
  perturbation and closure of strictly Lorentzian polynomials
  (`isLorentzian_iff_inStrictLorentzianClosure`).
* `CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.Bivariate`: exact bivariate Lorentzian
  characterization (`isLorentzian_bivHomog_iff`) and Newton's ultra-log-concavity
  (`newton_ultraLogConcave_of_splits`).

## Scope

This subsystem develops the real multivariate Lorentzian theory and its core operator closures over
`ℝ`. Tangent-hyperplane strictness, polarization, and matroid applications (Mason III) are
developed in downstream modules.

## References

* P. Brändén and J. Huh, *Lorentzian polynomials*, Annals of Mathematics 192(3), pp. 821–891,
  2020.
* N. Anari, K. Liu, S. Oveis Gharan, and C. Vinzant, *Log-concave polynomials II: High-dimensional
  walks and an FPRAS for counting bases of a matroid*, Annals of Mathematics 199(1), pp. 259–299,
  2024.
* L. Gurvits, *On multivariate Newton-like inequalities*, in *Advances in Combinatorial
  Mathematics*, pp. 61–78, Springer, 2009 (arXiv:0812.3687).
-/
