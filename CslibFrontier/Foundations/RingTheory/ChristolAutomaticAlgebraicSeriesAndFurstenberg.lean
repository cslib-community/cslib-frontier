/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.AutomaticExamples
public import CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.Christol
public import CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.FormalSeries
public import CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.Furstenberg
public import CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.Transcendence

/-!
# Christol's Automatic Algebraicity Theorem, Cartier Operators, and Furstenberg Closure

Umbrella re-export module for the pure-algebra (`assert_not_exists Real`,
`assert_not_exists Complex`) formalization of formal power series over commutative rings and finite
fields, P. Cartier's (1958) section operators, the four-way equivalence of G. Christol (1979) and
G. Christol, T. Kamae, M. Mendès France, and G. Rauzy (1980), H. Furstenberg's (1967)
Hadamard-product closure, arbitrary-field algebraic ring closure, rationality via eventual
periodicity, and classical automatic versus transcendental series.

The development is organized into six cohesive submodules under
`CslibFrontier/Foundations/RingTheory/ChristolFurstenberg/` (five publicly re-exported here plus
the privately imported localization bridge `FractionBridge`):

1. `CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.FormalSeries`:
   Computable `FormalSeries R`, Cauchy-convolution `CommRing` and `IsDomain` instances, `seriesX`,
   `polyToSeries`, exponent dilation `seriesDilate`, iterated Frobenius
   `formalSeries_pow_card_pow_eq_dilate`, Cartier operators `cartierOp`/`cartierIter`, and
   `cartierOp_section_semilinear_and_iter`.
2. `CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.FractionBridge` (imported privately by
   `Christol`, `Furstenberg`, and `AutomaticExamples`):
   Localization bridge `polyFracToSeriesFrac` embedding `FractionRing (Polynomial F)` into
   `FractionRing (FormalSeries F)` and finite-dimensional `F(X)`-span linear-dependence lemmas.
3. `CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.Christol`:
   Base-`q` LSD digits (`natDigitsLSD`), trailing-zero-invariant finite automata
   (`FiniteLSDAutomaton`, `IsQAutomatic`), Ore leading-coefficient normalization via Cartier
   descent (`isOreAlgebraicSeries_exists_coeff_zero_ne_zero`), and the four-way equivalence
   `christol_four_way_algebraic_iff`.
4. `CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.Furstenberg`:
   Hadamard-product and binary pointwise-combiner closure
   (`furstenberg_hadamard_and_pointwise_algebraic`), unary Cartier closure
   (`isAlgebraicSeries_cartierOp`), arbitrary-field ring closure
   (`isAlgebraicSeries_ring_closure`), integral-domain rationality implies algebraicity
   (`isAlgebraicSeries_of_isRationalSeries`), and finite-field rationality iff eventual
   periodicity (`isRationalSeries_iff_eventuallyPeriodic`).
5. `CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.AutomaticExamples`:
   Thue–Morse (`tmSeries_algebraic_and_not_rational`), Rudin–Shapiro
   (`rudinShapiroSeries_algebraic_and_not_rational`), and cubic degree-3 Baum–Sweet
   (`baumSweetSeries_cubic_and_automatic`,
   `baumSweetSeries_not_quadratic`,
   `not_isRationalSeries_baumSweetSeries`).
6. `CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.Transcendence`:
   Indicator specifications (`isPowTwo_eq_true_iff`, `isDoubleExpTwo_eq_true_iff`,
   `isNatSquare_eq_true_iff`), the Fredholm characteristic chasm (`fredholmSeries_zmod2_eq`,
   `isAlgebraicSeries_fredholmSeries_zmod2`, `not_isRationalSeries_fredholmSeries_zmod2`,
   `not_isAlgebraicSeries_fredholmSeries_zmod3`, `not_isAlgebraicSeries_fredholmSeries_rat`),
   and transcendence of `doubleExpSeries` and `squaresSeries` over `(ZMod 2)[X]`.

## Main results

* `Cslib.RingTheory.ChristolAutomaticSeries.formalSeries_pow_card_pow_eq_dilate`
* `Cslib.RingTheory.ChristolAutomaticSeries.cartierOp_section_semilinear_and_iter`
* `Cslib.RingTheory.ChristolAutomaticSeries.isOreAlgebraicSeries_exists_coeff_zero_ne_zero`
* `Cslib.RingTheory.ChristolAutomaticSeries.christol_four_way_algebraic_iff`
* `Cslib.RingTheory.ChristolAutomaticSeries.furstenberg_hadamard_and_pointwise_algebraic`
* `Cslib.RingTheory.ChristolAutomaticSeries.isAlgebraicSeries_cartierOp`
* `Cslib.RingTheory.ChristolAutomaticSeries.isAlgebraicSeries_ring_closure`
* `Cslib.RingTheory.ChristolAutomaticSeries.isAlgebraicSeries_of_isRationalSeries`
* `Cslib.RingTheory.ChristolAutomaticSeries.isRationalSeries_iff_eventuallyPeriodic`
* `Cslib.RingTheory.ChristolAutomaticSeries.tmSeries_algebraic_and_not_rational`
* `Cslib.RingTheory.ChristolAutomaticSeries.rudinShapiroSeries_algebraic_and_not_rational`
* `Cslib.RingTheory.ChristolAutomaticSeries.baumSweetSeries_cubic_and_automatic`
* `Cslib.RingTheory.ChristolAutomaticSeries.baumSweetSeries_not_quadratic`
* `Cslib.RingTheory.ChristolAutomaticSeries.not_isRationalSeries_baumSweetSeries`
* `Cslib.RingTheory.ChristolAutomaticSeries.isAlgebraicSeries_fredholmSeries_zmod2`
* `Cslib.RingTheory.ChristolAutomaticSeries.not_isAlgebraicSeries_fredholmSeries_zmod3`
* `Cslib.RingTheory.ChristolAutomaticSeries.not_isAlgebraicSeries_fredholmSeries_rat`
* `Cslib.RingTheory.ChristolAutomaticSeries.not_isAlgebraicSeries_doubleExpSeries`
* `Cslib.RingTheory.ChristolAutomaticSeries.not_isAlgebraicSeries_squaresSeries`

## Implementation notes

Downstream callers may import this umbrella module to obtain the entire
`Cslib.RingTheory.ChristolAutomaticSeries` API, or import individual submodules under
`CslibFrontier/Foundations/RingTheory/ChristolFurstenberg/` for narrower dependencies (for
example, `FormalSeries` needs neither `ZMod` nor `FractionRing`; localization lemmas live in the
privately imported `FractionBridge` module).
-/

public section

assert_not_exists Real
assert_not_exists Complex
