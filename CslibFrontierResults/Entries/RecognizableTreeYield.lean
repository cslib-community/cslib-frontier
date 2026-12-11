/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Tree.Yield

/-!
# Context-Free Languages as Yields of Recognizable Tree Languages
-/

register_result "context-free-eq-yield-recognizable-trees" where
  title := "Context-free languages are the yields of recognizable tree languages"
  topic := "automata theory"
  sources := [
    { paper := GecsegSteinby1997,
      theorem := "Propositions 14.2–14.3",
      locator := "Vol. III, Ch. 1, §14, p. 33" }
  ]
  theorems := [
    Cslib.Automata.Tree.isContextFree_iff_exists_isRegular_yield,
    Cslib.Automata.Tree.IsRegular.isContextFree_yieldLanguage,
    Cslib.Automata.Tree.exists_isRegular_yieldLanguage_of_isContextFree
  ]
  corollaries := [
    Cslib.Automata.Tree.NFTA.language_toCFG,
    Cslib.Automata.Tree.derives_iff_exists_isDerivationTree,
    Cslib.Automata.Tree.isRegular_derivationTrees
  ]
  review := .recorded
  scope := "Over any finite frontier alphabet T (universe-polymorphic), a language L : Language T \
    is context-free (Mathlib ContextFreeGrammar) iff L is the yieldLanguage of a regular \
    (recognizable) ΣX-tree language over A.withLeaves T for some finite ranked alphabet A. \
    Following Gécseg and Steinby §14, frontier leaves in T yield singleton words while nullary \
    operator symbols in A yield [] (ε), covering ε-rules and empty-word languages without \
    ε-free restrictions and without requiring finite grammar nonterminal types. Recognizes the \
    derivation-tree language by a bottom-up deterministic tree automaton; the deterministic \
    top-down automaton refinement of Proposition 14.2 is recorded separately."
