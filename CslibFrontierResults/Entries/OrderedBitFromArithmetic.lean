/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.FirstOrder.Ordered.BitFromArithmetic

/-!
# Collected results: `BIT` definability from finite arithmetic and `FO(≤, +, ×) = FO(≤, BIT)`
-/

register_result "ordered-fo-bit-arithmetic-equiv" where
  title := "First-order definability of BIT in finite arithmetic and FO(≤, +, ×) = FO(≤, BIT)"
  topic := "descriptive complexity"
  sources := [
    { paper := Immerman1999,
      theorem := "Theorem 1.17",
      locator := "Section 1.2.1, printed p. 17 / PDF p. 29 of ch0_1_2.pdf" },
    { paper := Libkin2004,
      theorem := "Theorem 6.12 and Corollary 6.15",
      locator := "Chapter 6, printed pp. 96 and 98 / PDF pp. 108 and 110" }
  ]
  theorems := [
    Cslib.Logic.FO.Ordered.realize_bitFormula,
    Cslib.Logic.FO.Ordered.realize_arithToOrdered_formula,
    Cslib.Logic.FO.Ordered.realize_orderedToArith
  ]
  review := .agentReviewed
  reviewNote := "reviewer-neon-6a8b-pr9347 checked Immerman (1999) Theorem 1.17 (ch0_1_2.pdf, \
    printed p. 17 / PDF p. 29, Provisos 1.14–1.15) and Libkin (2004) Theorem 6.12 / Corollary \
    6.15 (fmt.pdf, printed pp. 95–98 / PDF pp. 107–110) against ArithRel, arithLanguage, \
    arithExpansion, arithStructure, bitFormula, arithToOrdered, orderedToArith, and the three \
    registered theorems in PR #9347 (agent check, not human review)."
  scope := "Finite ordered domains Fin n with purely relational non-modular arithmetic \
    arithLanguage (weak order ≤, ternary addition x + y = z, ternary multiplication x * y = z, \
    no primitive constants) and Cslib.Logic.FO.Ordered.language L (expanding any vocabulary L by \
    ≤, zero-indexed BIT, and nullary constants 0, 1, max). realize_bitFormula holds for every \
    n : ℕ; the bidirectional formula translations arithToOrdered (connecting to \
    Ordered.Addition.realize_addition and Ordered.Multiplication.realize_multiplication) and \
    orderedToArith (via realize_bitFormula and unique definitions of 0, 1, max) preserve truth \
    for every vocabulary L, every L-structure on Fin n, and every n ≥ 2 (Immerman Proviso 1.15). \
    Libkin states FO(<, BIT) = FO(+, ×) without primitive ≤ (definable from + via ∃ z, x + z = y) \
    and without primitive constants 0, 1, max."
