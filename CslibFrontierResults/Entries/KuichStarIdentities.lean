/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Weighted.StarIdentities

/-!
# Collected results: star identities in ω-continuous semirings (Kuich)
-/

register_result "omega-continuous-semiring-quasi-inverse-expansions" where
  title := "In ω-continuous semirings, a⁺ = aa* = a*a, a* = 1 + a⁺, and \
    a* = ∑_{j ≤ n} aʲ + aⁿ⁺¹a*"
  topic := "automata theory"
  sources := [
    { paper := Kuich1997,
      theorem := "Theorem 2.2",
      locator := "Section 2, p. 612" }
  ]
  theorems := [
    Cslib.Automata.Weighted.scalarPlus_eq_mul_scalarStar,
    Cslib.Automata.Weighted.scalarPlus_eq_scalarStar_mul,
    Cslib.Automata.Weighted.scalarStar_eq_one_add_scalarPlus,
    Cslib.Automata.Weighted.scalarStar_eq_sum_add_pow_mul,
    Cslib.Automata.Weighted.scalarStar_eq_sum_add_mul_pow
  ]
  review := .recorded
  scope := "Stated for the repository's OmegaContinuousSemiring, with a* = ∑ aʲ (scalarStar) \
    and a⁺ = ∑_{j ≥ 1} aʲ (scalarPlus) as countable sums ωSum. The Handbook states the theorem \
    for complete semirings, a more general setting that is not formalized."

register_result "omega-continuous-semiring-star-identities" where
  title := "Star identities in ω-continuous semirings: (ab)*a = a(ba)*, (a + b)* = a*(ba*)* = \
    (a*b)*a* and (a + b)* = (a + ba*b)*(1 + ba*)"
  topic := "automata theory"
  sources := [
    { paper := Kuich1997,
      theorem := "Theorem 2.4 (ii)–(iv)",
      locator := "Section 2, pp. 613–614" }
  ]
  theorems := [
    Cslib.Automata.Weighted.scalarStar_mul_mul,
    Cslib.Automata.Weighted.scalarStar_add,
    Cslib.Automata.Weighted.scalarStar_add',
    Cslib.Automata.Weighted.scalarStar_add_eq_mul
  ]
  corollaries := [
    Cslib.Automata.Weighted.scalarStar_eq_scalarStar_mul_self_mul
  ]
  review := .recorded
  scope := "For the full star a* = ∑ aʲ (scalarStar) of the repository's \
    OmegaContinuousSemiring. Item (i) of Theorem 2.4 is the existing \
    scalarStar_mul_le_of_mul_add_le and mul_scalarStar_le_of_add_mul_le of the OmegaContinuous \
    module, and (iii) follows from it as in the Handbook. For (iv) the Handbook splits the sum \
    into even and odd powers; we derive c* = (cc)*(1 + c) from (i) and (ii) instead."
