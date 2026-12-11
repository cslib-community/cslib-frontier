/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Alexey Cherepanov
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Formula.PatersonZwick

/-!
# Weighted-twig formula shrinkage (`Γ = 25/16`) and Andreev `ω(N^(5/2))` lower bound

Result registry entry accompanying `PatersonZwick.lean`. Warwick CS-RR-171 locators were checked
by an independent non-author agent; RSA 1993 pagination, `Andreev1987`, and `Jukna2012` remain
`unverified`.
-/

register_result "paterson-zwick-weighted-twig-shrinkage" where
  title := "Weighted-twig De Morgan formula shrinkage (Γ = 25/16) and Andreev ω(N^(5/2)) \
    lower bound"
  topic := "circuit complexity"
  sources := [
    { paper := PatersonZwick1993, theorem := "Theorem 2.1, Corollaries 2.2–2.4",
      locator := "Warwick CS-RR-171 (1991), Sec. 2, p. 3 (RSA 1993 pagination unverified)" },
    { paper := Andreev1987, theorem := unverified, locator := unverified },
    { paper := Jukna2012, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.sum_extensions_formulaSize_sub_pow_sixteen_le,
    Cslib.Circuits.Boolean.exists_withFree_formulaSize_sub_pow_sixteen_le,
    Cslib.Circuits.Boolean.two_pow_mul_pow_twentyFive_le_formulaSize_andreev_pow_sixteen,
    Cslib.Circuits.Boolean.two_pow_fortyOne_mul_le_formulaSize_andreev_pow_sixteen,
    Cslib.Circuits.Boolean.exists_const_mul_pow_five_lt_formulaSize_andreev_sq
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check by up-srccheck-batch-c against Warwick CS-RR-171 \
    (SHA-256 2ed469ad); RSA93/Andreev1987/Jukna2012 unverified; not human review."
  scope := "Combinatorial fixed-k restriction shrinkage (PartialAssignment.extensions k and \
    PartialAssignment.withFree (Fin n) k) for De Morgan formula input-leaf size formulaSize \
    (Cslib.Circuits.Formula over {const, not, and, or}), using the rational two-weight twig \
    potential μ(F) = 7 L(F) + 2 tw(F) after the weighted-twig method of Paterson and Zwick (1993). \
    Yields pure-Nat explicit-constant inequalities with rational shrinkage exponent Γ = 25/16 \
    (strictly exceeding Subbotovskaya's 3/2 and Impagliazzo-Nisan's (21 - √73)/8 with zero o(1) \
    exponent loss) and the resulting Andreev lower bounds: Ω(N^(41/16) / polylog N) at m = 2^b \
    and uniform ω(N^(5/2)) across 2^b / b ≤ m ≤ 2^b on N = 2^b + b * m bits. Formula leaf size \
    only; no general-circuit lower bound. Does not claim Paterson and Zwick's irrational \
    twig-weight exponent (5 - √3)/2 ≈ 1.634 (α = √3 - 1, Sec. 2) or their Sec. 5 multi-weight \
    extensions. Warwick CS-RR-171 (1991) Sec. 2 locators checked by up-srccheck-batch-c; RSA 1993 \
    pagination, Andreev1987, and Jukna2012 are unverified."
