/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.SpecialFunctions.BesselIntegrals

/-!
# Real Bessel Functions, Recurrences, Differential Equation, and Poisson Integral
-/

register_result "bessel-integrals-sonin" where
  title := "Real Bessel functions, recurrences, differential equation, and Poisson integral"
  topic := "special functions"
  sources := [
    { paper := Sonin1880,
      theorem := "§I No. 1 eqs. (2)–(3) & No. 3 eqs. (15), (17); §II No. 9 eq. (40), \
        No. 26 & No. 27; §V eq. (85)",
      locator := "Math. Ann. 16 (1880), pp. 2, 4, 11, 26–27, 66 (GDZ PDF PPN235181684_0016)" }
  ]
  theorems := [
    Cslib.ForMathlib.Bessel.hasDerivAt_besselJReal,
    Cslib.ForMathlib.Bessel.hasDerivAt_besselJReal_int,
    Cslib.ForMathlib.Bessel.deriv_besselJReal_zero,
    Cslib.ForMathlib.Bessel.two_mul_self_mul_besselJReal,
    Cslib.ForMathlib.Bessel.besselODE,
    Cslib.ForMathlib.Bessel.besselODE_int,
    Cslib.ForMathlib.Bessel.besselJReal_poisson_integral
  ]
  corollaries := [
    Cslib.ForMathlib.Bessel.integral_rpow_one_sub_sq_mul_cos_eq_re_regularizedHGFun
  ]
  review := .recorded
  reviewNote := "Outside-fleet agent source check at bbc0a3e7a680b01f3da61f8552a3889ac5de0bbe by \
    claude-results-1219 (0 human reviews) read GDZ PDF PPN235181684_0016/LOG_0008.pdf (printed \
    pp. 1–5, 11, 26–30, 66), confirmed the equation/page locators, and supplied the defining-\
    relations framing plus No. 3 eqs. (15), (17) (p. 4) and No. 27 (p. 27): \
    https://github.com/cslib-community/cslib-frontier/pull/18140#issuecomment-7862410682. \
    Entry wording, locators, and corollaries updated accordingly (pending post-edit verification)."
  scope := "Covers besselJReal ν x = (Complex.besselJ ν x).re for ν : ℝ (principal-branch real \
    part for x < 0, ν ∉ ℤ; real for all x : ℝ when ν : ℤ). §I No. 1 eqs. (2)–(3) and §II No. 9 \
    eq. (40) are Sonin's defining recurrence relations postulated for an arbitrary sequence S_n \
    of cylinder functions (stated for J^n at §I No. 3 eqs. (15), (17), p. 4; §II No. 9 for \
    integer n, p. 11; and §II No. 27 for arbitrary n, p. 27), proved here for Mathlib's J_ν \
    (besselJReal): differential recurrences on (0, ∞) (and all of ℝ for ν : ℤ, including \
    J_0'(x) = -J_1(x)) and the three-term recurrence for all ν x : ℝ, plus Bessel's ODE on \
    (0, ∞) (everywhere on ℝ for ν : ℤ) and the Poisson integral representation for ν > -1/2 \
    and a > 0 (together with the hypergeometric form for all a : ℝ and ν > -1/2)."
