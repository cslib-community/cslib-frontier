/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.Kaltofen.FactorBound

/-!
# Kaltofen's single-factor Hensel-lifting arithmetic circuit complexity bound
-/

register_result "kaltofen-single-factor-hensel-bound" where
  title := "Kaltofen's single-factor Hensel-lifting arithmetic circuit complexity bound"
  topic := "algebraic complexity"
  sources := [
    { paper := Burgisser2004,
      theorem := "Theorem 1.2 (attributing single-factor Hensel lifting to Kaltofen 1987 and \
        Bürgisser 2000 Theorem 8.14)",
      locator := "arXiv:1812.06828, Section 1 p. 4 and Appendix pp. 27–29" },
    { paper := Kaltofen1987, theorem := unverified, locator := unverified },
    { paper := Burgisser2000, theorem := unverified, locator := unverified }
  ]
  theorems := [Cslib.Circuits.Arithmetic.kaltofen_factor_bound]
  review := .recorded
  scope := "Over any infinite field F and any n-variate factorization f = g ^ e * h with \
    (e : F) ≠ 0 and IsRelPrime g h, proves arithCircuitSize g ≤ C * polyMulComplexity F d ^ 2 * \
    polyMulComplexity F (d * e) * (arithCircuitSize f + n + d * Nat.log 2 e) where \
    d = g.totalDegree (with absolute constant C = 2000000). Strictly generalizes characteristic \
    zero (Burgisser2004 Theorem 1.2) to arbitrary characteristic p ∤ e over infinite fields, \
    avoids assuming superadditivity of polyMulComplexity F by keeping the explicit factor \
    M(d)^2 * M(d * e), and includes the ambient variable count + n alongside arithCircuitSize f. \
    Primary texts of Kaltofen1987 and Burgisser2000 were not directly accessible; source \
    statement checked via open-access Burgisser2004 (arXiv:1812.06828)."
