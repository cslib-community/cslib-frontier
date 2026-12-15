/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ControlledGrammar.RegularControl
import CslibFrontier.Computability.Languages.ControlledGrammar.RandomContext

/-!
# Grammars with controlled derivations (Handbook of Formal Languages, Vol. 2, Ch. 3)
-/

register_result "controlled-grammars-matrix-programmed-regular-equivalence" where
  title := "Equivalence of regularly controlled, matrix, and programmed context-free grammars"
  topic := "automata theory"
  sources := [
    { paper := DassowPaunSalomaa1997,
      theorem := "Theorems 2.2 and 2.4 (erasing λ-families), collected in Theorem 2.15 i)",
      locator := "Vol. 2, Ch. 3, §2.1, pp. 110, 115 and §2.5, p. 136" },
    { paper := DassowPaun1989, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Language.isRegularControlledCF_iff_isMatrixCF,
    Cslib.Language.isProgrammedCF_iff_isRegularControlledCF,
    Cslib.Language.isRegularControlledCFAC_iff_isMatrixCFAC,
    Cslib.Language.isProgrammedCFAC_iff_isRegularControlledCFAC
  ]
  reviewNote := "The DassowPaunSalomaa1997 locators were checked against the printed Handbook \
    (Vol. 2, Ch. 3); Dassow and Păun 1989 was not inspected, so its locators remain unverified."
  scope := "Establishes the three-way equivalence L(rC, CF) = L(M, CF) = L(P, CF) without \
    appearance checking and L(rC, CF, ac) = L(M, CF, ac) = L(P, CF, ac) with appearance checking \
    for context-free core grammars (allowing erasing productions) over an arbitrary terminal type \
    `T`. The underlying translations (`toMatrixGrammar`, `toProgrammedGrammar`, \
    `toRegularControlledGrammar`, `toRegularControlledGrammarWithoutAC`) also apply to general \
    phrase-structure (`Domino`) rules. λ-free equivalence and Chomsky-hierarchy characterizations \
    with appearance checking (RE) remain open."

register_result "controlled-grammars-random-context-in-matrix" where
  title := "Random context grammars are simulated by context-free matrix grammars"
  topic := "automata theory"
  sources := [
    { paper := DassowPaunSalomaa1997,
      theorem := "Theorem 2.7 ii)–iii), by the matrix simulation in its proof sketch",
      locator := "Vol. 2, Ch. 3, §2.2, p. 121" },
    { paper := DassowPaun1989, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Language.IsRandomContext.isMatrixCFAC,
    Cslib.Language.IsPermittingRandomContext.isMatrixCF
  ]
  reviewNote := "The DassowPaunSalomaa1997 locators were checked against the printed Handbook \
    (Vol. 2, Ch. 3); Dassow and Păun 1989 was not inspected, so its locators remain unverified."
  scope := "Proves L(RC, CF) ⊆ L(M, CF, ac) for random context grammars with permitting and \
    forbidding nonterminal sets checked in the surrounding sentential form `p ++ q`, and \
    L(pRC, CF) ⊆ L(M, CF) when forbidding sets are empty, over an arbitrary terminal type `T` \
    with erasing productions permitted. The reverse inclusion L(M, CF, ac) ⊆ L(RC, CF) remains \
    open."
