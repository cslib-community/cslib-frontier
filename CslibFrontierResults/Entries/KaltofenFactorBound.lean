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
      locator := "arXiv:1812.06828v1, Section 1.2 pp. 4–5 and Appendix (Section 6) pp. 27–29" }
  ]
  theorems := [Cslib.Circuits.Arithmetic.kaltofen_factor_bound]
  review := .agentReviewed
  reviewNote := "Automated independent agent source and faithfulness audit on 2026-12-11 \
    (not human review; PR #14468 review comment 7619656250) against open-access Burgisser2004 \
    (arXiv:1812.06828v1, Section 1.2 Theorem 1.2 pp. 4–5 and Appendix / Section 6 pp. 27–29). \
    Checked kaltofen_factor_bound, arithCircuitSize, ComputedWithin, polyMulComplexity, and \
    IsRelPrime; paywalled primary texts of Kaltofen1987 and Burgisser2000 were not directly \
    inspected."
  scope := "Over any infinite field F and any n-variate factorization f = g ^ e * h with \
    (e : F) ≠ 0 and IsRelPrime g h, proves arithCircuitSize g ≤ C * polyMulComplexity F d ^ 2 * \
    polyMulComplexity F (d * e) * (arithCircuitSize f + n + d * Nat.log 2 e) where \
    d = g.totalDegree (with absolute constant C = 2000000). Scope differences relative to \
    Burgisser2004 Theorem 1.2 (which attributes the bound to Kaltofen1987 and Burgisser2000 \
    Theorem 8.14; those paywalled primary texts were not directly inspected): (a) strictly \
    generalizes characteristic zero to any infinite field with (e : F) ≠ 0; (b) arithCircuitSize \
    counts input, constant, addition and multiplication nodes. Bürgisser's L counts arithmetic \
    operations in a division-free straight-line program (§1.1, p. 2). Nonscalar multiplication \
    count is a different measure. A sum of n distinct variables needs no multiplications but \
    has arithCircuitSize at least n by card_vars_le_arithCircuitSize. (c) The bound includes \
    + n for the ambient variable count. (d) It assumes no superadditivity of \
    polyMulComplexity F, with nested bivariate multiplication and the K ≤ M(d) doubling tally \
    yielding M(d)^2 * M(d * e) (larger than Burgisser2004's M(d^3 * e) by Θ((log d)^2) when \
    M(m) = Θ(m log m), and matching it for schoolbook M(m) = Θ(m^2))."
