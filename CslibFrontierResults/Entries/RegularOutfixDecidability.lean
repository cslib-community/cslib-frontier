/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RegularOutfix

/-!
# Collected results: deciding bifix and outfix codes for regular languages
-/

register_result "regular-bifix-outfix-decidability" where
  title := "Decidability of bifix and outfix codes for regular languages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 9.1 (bifix and outfix rows, regular languages)",
      locator := "Section 9, p. 576" }
  ]
  theorems := [
    Cslib.Language.isOutfixFree_accepts_iff
  ]
  review := .recorded
  scope := "For a DFA `M` with finitely many states over a finite alphabet, with decidable \
    equality of states and decidable acceptance, gives the computable `Decidable` instances \
    `Cslib.Language.instDecidableIsBiprefixAccepts` and \
    `Cslib.Language.instDecidableIsOutfixFreeAccepts` for `IsBiprefix M.accepts` and \
    `IsOutfixFree M.accepts`, the latter through the automaton characterization \
    `isOutfixFree_accepts_iff` by reachability in `M` and in `M.inter M`. Regular languages are \
    represented by DFAs; translating other descriptions is not covered."
