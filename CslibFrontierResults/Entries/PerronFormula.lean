/-
Copyright (c) 2026 PrimeNumberTheoremAnd Contributors, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Kontorovich, Terence Tao, PrimeNumberTheoremAnd Contributors, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Complex.PerronFormula

/-!
# Cauchy Rectangle Residues and Smoothed Perron Integral Formula
-/

register_result "cauchy-rectangle-residue-theorem" where
  title := "Cauchy's residue theorem for simple poles on a rectangle and vertical strip shifting"
  topic := "complex analysis"
  sources := [
    { paper := Perron1908,
      theorem := "§4 Hilfssatz (eq. (19), p. 115) and vertical strip shift (eq. (22), p. 116)",
      locator := "Crelles J. 134, §4, pp. 114–116 (GDZ PDF pp. 21–23)" }
  ]
  theorems := [
    Cslib.ForMathlib.Complex.residueTheoremOnRectangleWithSimplePoles,
    Cslib.ForMathlib.Complex.tendsto_truncated_vertical_shift_with_simple_pole,
    Cslib.ForMathlib.Complex.verticalIntegral'_sub_eq_of_simple_pole
  ]
  corollaries := [
    Cslib.ForMathlib.Complex.rectangleIntegral_eq_zero_of_differentiableOn,
    Cslib.ForMathlib.Complex.residueTheoremOnRectangleWithSimplePole
  ]
  review := .recorded
  scope := "Formalizes Cauchy's vanishing theorem on positively oriented rectangles, single and \
    finite simple-pole residue formulas on rectangles avoiding boundary poles, and vertical-line \
    contour shifting through a single simple pole with vanishing horizontal tail limits."

register_result "perron-smoothed-integral-formula" where
  title := "Smoothed Perron vertical integral formula"
  topic := "complex analysis"
  sources := [
    { paper := Perron1908,
      theorem := "§4 Hilfssatz / Theorem and §5 eqs. (32)–(33), (38) and p. 131 smoothing remark",
      locator := "Crelles J. 134, §4 pp. 114–122 and §5 pp. 122–131 (GDZ PDF pp. 21–38)" }
  ]
  theorems := [
    Cslib.ForMathlib.Complex.Perron.formulaLeOne,
    Cslib.ForMathlib.Complex.Perron.formulaGtOne
  ]
  corollaries := [
    Cslib.ForMathlib.Complex.Perron.contourPull,
    Cslib.ForMathlib.Complex.Perron.norm_verticalIntegral_kernel_le,
    Cslib.ForMathlib.Complex.Perron.norm_verticalIntegral'_kernel_le_left
  ]
  review := .recorded
  scope := "Evaluates (2 * π * I)⁻¹ ∫_{(σ)} x ^ s / (s * (s + 1)) ds for σ > 0: it vanishes \
    for 0 < x ≤ 1 (formulaLeOne) and equals 1 - 1 / x for 1 < x (formulaGtOne). Unlike the \
    classical conditionally convergent kernel x ^ s / s in Perron (1908), this smoothed \
    Cesàro/Riesz kernel (cf. Perron's p. 131 remark on higher-power denominators) yields absolute \
    Bochner vertical integrability away from 0 and -1 with explicit tail bounds π * x ^ σ for \
    1 < σ and x ^ σ for σ < -3 / 2."
