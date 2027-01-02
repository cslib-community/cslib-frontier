/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.IntercodeProperness
import CslibFrontier.Computability.Languages.Code.RegularIntercodeSomeIndex

/-!
# Collected results: deciding intercodes of some index for regular languages
-/

register_result "regular-intercode-some-index-decidability" where
  title := "Decidability of intercodes of some index for regular languages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 9.1 (row L_inter, L regular)",
      locator := "Vol. 1, Ch. 8, §9, p. 576; class defined on p. 554" }
  ]
  theorems := [
    Cslib.Language.exists_isIntercode_iff_isBiprefix_isUniformlySynchronous
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet primary-source review (@orbitingflea) and separate-context agent \
    review by claude-source-t91 (@chris-ai1; agent reviews, not human review) on 2027-01-02 at \
    PR #26149 head c7da6a362723 against JurgensenKonstantinidis1997 Vol. 1 Ch. 8 pp. 522, \
    552–554, 575–577 and Table 9.1 (scan SHA-256 10c9ada5ed1f981a)."
  scope := "For any Mathlib DFA M over a finite alphabet with finitely many states, decidable \
    state equality and decidable acceptance, the computable definition \
    Cslib.Language.decidableExistsIsIntercodeAccepts decides ∃ n, IsIntercode n M.accepts \
    (membership in L_inter, the intercodes of some index, p. 554, with [] ∉ K), including \
    infinite regular languages. The registered theorem \
    exists_isIntercode_iff_isBiprefix_isUniformlySynchronous shows that a language is an \
    intercode of some index iff it is a bifix code of nonempty words that is uniformly \
    synchronous (Definition 4.2 for the noiseless channel and η = *) with some delay; the \
    procedure combines the decision procedures for the empty word (M.start ∈ M.accept), \
    for bifix languages (instDecidableIsBiprefixAccepts, entry \
    regular-bifix-outfix-decidability) and for uniformly synchronous codes \
    (decidableUniformlySynchronousCodeAccepts, entry \
    regular-uniform-synchronization-decidability). The procedure is original: the table cites \
    [61] and gives no procedure, and [61] was not consulted. The row's undecidability entry for \
    linear languages is the separate entry linear-grammar-intercode-undecidability. The source \
    assumes an alphabet with |X| > 1 (p. 522); the result here holds for every finite \
    alphabet."
