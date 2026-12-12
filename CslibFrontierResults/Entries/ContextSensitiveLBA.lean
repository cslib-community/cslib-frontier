/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextSensitive
import CslibFrontier.Computability.Languages.ContextSensitive.GrammarToLBA
import CslibFrontier.Computability.Languages.ContextSensitive.LBAToGrammar
import CslibFrontier.Computability.Languages.ContextSensitive.NormalForm

/-! # Equivalence of context-sensitive grammars and linear-bounded automata -/

register_result "handbook-1-4-csg-lba-equivalence" where
  title := "Context-sensitive grammars and linear-bounded automata"
  topic := "computability"
  sources := [
    { paper := MateescuSalomaa1997, theorem := unverified,
      locator := "Vol. 1, Ch. 4, §§2.1–2.4" }
  ]
  theorems := [
    Cslib.Language.isContextSensitive_iff_isLinearBounded,
    Cslib.Language.isNoncontracting_iff_isLinearBounded
  ]
  corollaries := [
    Cslib.Language.isNoncontracting_iff_isContextSensitive,
    Cslib.PhraseStructureGrammar.IsNoncontracting.exists_linearBoundedAutomaton,
    Cslib.LinearBoundedAutomaton.exists_contextSensitiveGrammar,
    Cslib.GrowingGrammar.isContextSensitive
  ]
  scope := "Proves both translations over finite alphabets between context-sensitive (equivalently \
    noncontracting / length-increasing) grammars under the S → ε convention (using \
    Cslib.PostCorrespondence.Rewrites) and linear-bounded automata specialized from \
    Turing.MultiTapeNTM 1 with explicit left/right input endmarkers and an explicit linear \
    work-tape bound (RunsInSpace with bound 1 * |w| + 2 in the grammar-to-LBA direction). \
    Exact theorem numbering and print pagination inside Springer Handbook Vol. 1 Ch. 4 §§2.1–2.4 \
    (paywalled print edition) are unverified; historical credits (Myhill 1960, Landweber 1963, \
    Kuroda 1964) are standard background."
