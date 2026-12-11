/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.EilenbergVariety

/-! # Collected results: Eilenberg's variety correspondence for finite semigroups -/

register_result "eilenberg-variety-finite-semigroups" where
  title := "Eilenberg's variety correspondence for finite semigroups and Pin's ordered variant"
  topic := "automata theory"
  sources := [
    { paper := Pin1997,
      theorem := "Propositions 4.4–4.5, Theorems 4.6–4.7, and Corollary 4.8 (Eilenberg's variety \
        theorem for finite ordered semigroups and finite semigroups)",
      locator := "Author PDF (https://www.irif.fr/~jep/PDF/HandBook.pdf, SHA-256 f56fdcdf), \
        §4.2, pp. 18–19; published chapter Springer Handbook Vol. 1 Ch. 10 (pp. 679–746)" }
  ]
  theorems := [
    Cslib.Language.OrderedPseudovariety.toPosPlusVariety_le_iff,
    Cslib.Language.PosPlusVariety.toOrderedPseudovariety_toPosPlusVariety,
    Cslib.Language.eilenbergOrderedVariety_bijective,
    Cslib.Language.Pseudovariety.toPlusVariety_le_iff,
    Cslib.Language.PlusVariety.toPseudovariety_toPlusVariety,
    Cslib.Language.eilenbergVariety_bijective
  ]
  corollaries := [
    Cslib.Language.PlusLanguage.exists_orderedFactor_syntacticHom,
    Cslib.Language.PlusLanguage.exists_factor_syntacticHom,
    Cslib.Language.PlusLanguage.isRecognizable_iff_finite_syntacticSemigroup,
    Cslib.Language.PlusLanguage.isRecognizable_iff_isRegular_toLanguage,
    Cslib.Language.PlusLanguage.syntacticSemigroupToSyntacticMonoid_injective
  ]
  review := .recorded
  scope := "Universe-polymorphic formalization over finite alphabets A and nonempty-word \
    languages A+ (FreeSemigroup A). Proves both Pin's ordered variety correspondence \
    (Theorem 4.7: order isomorphism eilenbergOrderedVarietyEquiv and bijection \
    eilenbergOrderedVariety_bijective between pseudovarieties of finite ordered semigroups and \
    positive +-varieties of recognizable languages) and Eilenberg's ordinary finite-semigroup \
    correspondence (Corollary 4.8: order isomorphism eilenbergVarietyEquiv and bijection \
    eilenbergVariety_bijective between pseudovarieties of finite semigroups and +-varieties of \
    recognizable languages), together with the explicit bridge and separation between A+ \
    syntactic semigroups and CSLib's A* syntactic monoid API. Author verified statements against \
    the author PDF (SHA-256 f56fdcdf, §3–§4.2, pp. 9–19); published Springer volume pagination \
    was not directly inspected."
