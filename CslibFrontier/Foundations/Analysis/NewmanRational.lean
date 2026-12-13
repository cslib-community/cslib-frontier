/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.NewmanRational.AbsApprox
public import CslibFrontier.Foundations.Analysis.NewmanRational.PolyLowerBound
public import CslibFrontier.Foundations.Analysis.NewmanRational.RationalLowerBounds
public import CslibFrontier.Foundations.Analysis.NewmanRational.SignApprox

/-!
# Newman Rational Approximation, Cleared-Integer Sign Polynomials, and Lower Bounds

Umbrella module re-exporting rational and polynomial approximation upper and lower bounds for `|x|`
and `sgn(x)` on real intervals, complementing the dyadic construction in
`CslibFrontier/Foundations/Algebra/Polynomial/DyadicSignProduct.lean`:

* `CslibFrontier/Foundations/Analysis/NewmanRational/AbsApprox.lean`: shared polynomial-parity and
  geometric contraction helpers together with real and cleared-`ℤ[X]` Newman rational
  approximations of `|x|` (`newmanNodePoly`, `newmanAbsNum`, `newmanAbsDen`, `newmanAbsRat`,
  `NewmanAbsSpec`, `newmanAbs_props`, `abs_sub_newmanAbsRat_le`, `newmanIntNodePoly`,
  `newmanIntAbsNum`, `newmanIntAbsDen`, `NewmanIntAbsSpec`, `abs_sub_newmanIntAbsRat_le`),
  achieving uniform `3 * exp (-√n)` error on `[-1, 1]` for all `n ≥ 4`.
* `CslibFrontier/Foundations/Analysis/NewmanRational/SignApprox.lean`: cleared-`ℤ[X]` Newman–BRS
  rational approximation of `sgn(x)` (`newmanIntSignNodePoly`, `newmanIntSignNum`,
  `newmanIntSignDen`, `NewmanIntSignSpec`, `abs_sign_sub_intSignRat_le`), achieving uniform
  `(7 / 2) * exp (-d / (2 * m))` error on `[-1, -2 ^ (-m)] ∪ [2 ^ (-m), 1]` with global denominator
  positivity, coefficient bounds, and range envelopes on `[-1, 1]`.
* `CslibFrontier/Foundations/Analysis/NewmanRational/RationalLowerBounds.lean`: matching Newman
  (`exp_neg_seven_sqrt_le_sup_abs_sub_rat`, `(1 / 2) * exp (-7 * √n)`) and Zolotarev–Gonchar
  (`exp_neg_eleven_le_sup_sign_sub_rat`, `exp (-11 * d / m)`) rational lower bounds proved via
  discrete geometric root-exclusion over `ℂ`.
* `CslibFrontier/Foundations/Analysis/NewmanRational/PolyLowerBound.lean`: Bernstein–de la Vallée
  Poussin polynomial lower bound `1 / (2 * π * (2 * n + 3))` on `|x|`
  (`inv_linear_le_sup_abs_sub_poly`) via discrete Fejér–de la Vallée Poussin midpoint quadrature.

## Implementation notes

Each submodule carries only the Mathlib and `CslibFrontier` imports needed by its analytic method
(for example, complex root factorization is isolated in `RationalLowerBounds` and
Fejér/trigonometric quadrature is isolated in `PolyLowerBound`), while this umbrella preserves
the single `CslibFrontier.Foundations.Analysis.NewmanRational` entry point.

## References

* [D. J. Newman, *Rational approximation to `|x|`*][Newman1964] (locator not verified against
  primary text)
* [R. Beigel, N. Reingold, D. Spielman, *`PP` is closed under
  intersection*][BeigelReingoldSpielman1995] (locator not verified against primary text)
* S. Bernstein, *Sur la meilleure approximation de `|x|` par des polynômes de degrés donnés*,
  *Acta Math.* 37 (1913), 1–57 (locator not verified against primary text)
* Ch. de la Vallée Poussin, *Leçons sur l'approximation des fonctions d'une variable réelle*, 1919
  (locator not verified against primary text)
* A. A. Gonchar, *Zolotarev problems connected with rational functions*, *Mat. Sb.* 78 (1969)
  (locator not verified against primary text)
-/
