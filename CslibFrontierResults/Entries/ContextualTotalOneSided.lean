/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.TotalOneSided

/-!
# Collected results: total contextual grammars with one-sided contexts
-/

register_result "one-sided-total-contextual-equals-right-sided" where
  title := "Total contextual grammars with one-sided contexts reduce to right contexts"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 4.3, item 7 (rlTC = rTC)",
      locator := "Section 4.2, p. 277" }
  ]
  theorems := [
    Cslib.TotalContextualGrammar.exists_isRightSided_language_eq
  ]
  corollaries := [
    Cslib.TotalContextualGrammar.language_toRightSided,
    Cslib.TotalContextualGrammar.step_toRightSided_iff
  ]
  review := .recorded
  scope := "The Handbook states the theorem without proof. Each one-sided context u$v becomes the \
    right context $uv. A left context u$ chosen for x₁x₂x₃ inserts u where $u inserts it around \
    the empty middle of x₁ · λ · x₂x₃, so the new choice mapping offers $u there. The two grammars \
    have the same derivation steps. The inclusion rTC ⊆ rlTC holds by definition."

register_result "one-sided-total-contextual-bounded-step-separation" where
  title := "EC and IC languages outside the total contextual family with one-sided contexts"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 4.3, item 1 (EC - rlTC ≠ ∅, IC - rlTC ≠ ∅) and the one-sided IBS \
        property",
      locator := "Section 4.2, p. 277" }
  ]
  theorems := [
    Cslib.Language.wrapCenter_mem_withoutChoice_not_oneSidedTotal,
    Cslib.TotalContextualGrammar.IsOneSided.hasOneSidedBoundedStep
  ]
  corollaries := [
    Cslib.Language.not_hasOneSidedBoundedStep_of_wrapCenter,
    Cslib.Language.replicate_mem_wrapCenterGrammar,
    Cslib.Language.count_of_mem_wrapCenterGrammar
  ]
  review := .recorded
  scope := "The Handbook states the theorem without proof and gives no witness. Every rlTC \
    language has the one-sided bounded step property stated in Section 4.2 (a long word arises by \
    inserting a single factor of bounded positive length). For pairwise distinct a, b, c, the \
    grammar without choice with axiom c and context a$b generates, in the external and in the \
    internal mode, a language containing every aⁿcbⁿ whose words have equally many a and b and \
    one c. Deleting a single factor from aⁿcbⁿ cannot keep both properties, so neither language \
    is in rlTC."
