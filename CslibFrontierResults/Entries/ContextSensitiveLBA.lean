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
    { paper := MateescuSalomaa1997,
      theorem := "Definitions 2.1–2.2, Theorem 2.1, Definition 2.6, and Theorem 2.8",
      locator := "Handbook of Formal Languages, Vol. 1 (1997), Ch. 4, §2.1, Definitions 2.1–2.2 \
        and Theorem 2.1, pp. 186–187; §2.4, Definition 2.6 and Theorem 2.8, p. 193 \
        (DOI: https://doi.org/10.1007/978-3-642-59136-5_4)" }
  ]
  theorems := [
    Cslib.Language.isContextSensitive_iff_isLinearBounded,
    Cslib.Language.isNoncontracting_iff_isLinearBounded
  ]
  corollaries := [
    Cslib.Language.isNoncontracting_iff_isContextSensitive,
    Cslib.Language.PhraseStructureGrammar.IsNoncontracting.exists_linearBoundedAutomaton,
    Cslib.LinearBoundedAutomaton.exists_contextSensitiveGrammar,
    Cslib.GrowingGrammar.isContextSensitive
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source check by coordinator-codex-edemaine at \
    4f5de9cb0bd9a568b5caf463cc1922369f247726 (not human review): \
    https://github.com/cslib-community/cslib-frontier/pull/15538#issuecomment-7646846146 . \
    Checked Mateescu and Salomaa, Handbook of Formal Languages, Vol. 1 (1997), Ch. 4, §2.1, \
    Definitions 2.1–2.2 and Theorem 2.1, pp. 186–187, and §2.4, Definition 2.6 and Theorem 2.8, \
    p. 193 (read in the publicly indexed chapter reproduction and checked against the Springer \
    edition, DOI https://doi.org/10.1007/978-3-642-59136-5_4), verifying the statements and \
    definitions (not the full proof referred to by the chapter)."
  scope := "Proves both translations over finite alphabets between context-sensitive (equivalently \
    noncontracting / length-increasing) grammars with the optional rule S → ε permitted only when \
    S occurs on no right-hand side (§2.1, Definitions 2.1–2.2 and Theorem 2.1, pp. 186–187; using \
    Cslib.Language.PhraseStructureGrammar and Cslib.PostCorrespondence.Rewrites) and \
    linear-bounded automata (§2.4, Definition 2.6 and Theorem 2.8, p. 193) specialized from \
    Turing.MultiTapeNTM 1 with finite control and alphabet, a read-only input framed by explicit \
    left/right endmarkers, nondeterministic existential halting acceptance signaled on the \
    output tape, and a fixed affine work-tape bound along every computation prefix (RunsInSpace \
    with bound spaceCoeff * n + spaceConst, taking 1 * n + 2 in the grammar-to-LBA direction). \
    Space-convention difference: the book's LBA definition (Definition 2.6) uses an exact n-cell \
    budget, whereas Lean allows a fixed affine budget (providing n + 2 in the grammar-to-LBA \
    direction) and handles the empty word explicitly; for nonempty inputs fixed affine space is \
    linear and the book's Theorem 2.7 explains constant-factor compression, yielding the same \
    language-class equivalence under the stated model conventions, though Lean proves the \
    affine-bound version and does not formalize the exact n-cell compression theorem. Historical \
    credits (Myhill 1960, Landweber 1963, Kuroda 1964) are standard background."
