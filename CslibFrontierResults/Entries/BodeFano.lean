/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Languages.Electrical.BodeFano

/-!
# The Bode–Fano limit on broadband matching
-/

register_result "bode-fano-integral" where
  title := "Bode–Fano integral: ∫₀^∞ ln(1/|ρ(iω)|) dω ≤ π/(RC) for a parallel R–C load"
  topic := "circuit theory"
  sources := [
    { paper := Bode1945,
      theorem := "Limit on the integral of the return loss at a terminal with shunt capacity",
      locator := "Ch. 16, §16.3, pp. 363–367, Eqs. (16-12)–(16-13)" },
    { paper := Pozar2012, theorem := "Bode–Fano criterion",
      locator := "§5.9, pp. 267–269, Eq. (5.79), Fig. 5.22" }
  ]
  theorems := [
    Cslib.Electrical.BodeFano.integral_returnLoss_le,
    Cslib.Electrical.Immittance.PositiveReal.integral_returnLoss_parallelRC_le,
    Cslib.Electrical.Immittance.PositiveReal.integral_returnLoss_seriesRL_le,
    Cslib.Electrical.BodeFano.mul_log_le_of_norm_le,
    Cslib.Electrical.Immittance.PositiveReal.parallelRC_band_le,
    Cslib.Electrical.Immittance.PositiveReal.seriesRL_band_le
  ]
  review := .recorded
  reviewNote := "The locators are those recorded in #11354, where they were checked against a \
    public scan of Bode (1945) and the text of Pozar (2012); they were not rechecked for this \
    entry. Not yet reviewed by a non-author."
  scope := "For a > 0 and a rational function G = n/d with real coefficients that is positive real \
    in this representation (d(s) ≠ 0 and Re G(s) ≥ 0 for Re s > 0), ρ = (W - 1)/(W + 1) with W(s) \
    = a s + G(s) satisfies ∫₀^∞ log(1/|ρ(iω)|) dω ≤ π/a, with the integrand integrable on (0, ∞). \
    For a parallel R–C load seen through a positive-real admittance Y' (W = R(sC + Y')) this is \
    π/(RC); for a series R–L load with a positive-real impedance Z' (W = (sL + Z')/R) it is πR/L. \
    Band forms: |ρ| ≤ Γ₀ on [ω₁, ω₂] gives (ω₂ - ω₁) log(1/Γ₀) ≤ π/a, in hertz 2(f₂ - f₁)RC \
    log(1/Γ₀) ≤ 1 and 2(f₂ - f₁)L log(1/Γ₀) ≤ R. Bode states the limit with an equality, π/(RC) \
    minus a term in the zeros of ρ in Re s > 0, and Pozar states it for the reflection coefficient \
    of a lossless matching network; the equality form and the link from ρ to that reflection \
    coefficient are not proved here."
