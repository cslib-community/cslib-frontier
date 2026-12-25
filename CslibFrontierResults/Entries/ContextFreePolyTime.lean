/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.P.ContextFree
import CslibFrontier.Computability.Languages.ChomskyNormalForm.Size

/-! # Collected results: context-free languages in polynomial time -/

register_result "context-free-languages-in-p" where
  title := "Context-free languages are in P"
  topic := "structural complexity"
  sources := [
    { paper := Sipser2013, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.mem_P_of_isContextFree,
    Cslib.Language.IsContextFree.computablePred
  ]
  corollaries := [
    Cslib.Complexity.mem_P_encBits_of_isContextFree
  ]
  review := .recorded
  scope := "Every context-free language (Mathlib Language.IsContextFree) over any type of letters \
    with a binary encoding is in P, for words encoded letter by letter, and for bit strings also \
    with the string itself as input. The grammar is fixed; a deterministic multi-tape Turing \
    machine runs CYK on its Chomsky normal form \
    (Cslib.Algorithms.Lean.CYK.computableInPolyTime_cyk). The bound is polynomial, without an \
    explicit exponent. Decidability is stated as Mathlib's ComputablePred over any Primcodable \
    type of letters. Source theorem numbers and locators await an independent primary-source \
    check."

register_result "chomsky-normal-form-size" where
  title := "Size of the Chomsky normal form of a context-free grammar"
  topic := "formal languages"
  sources := [
    { paper := AutebertBerstelBoasson1997, theorem := unverified, locator := unverified },
    { paper := Sipser2013, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.ForMathlib.ContextFreeGrammar.exists_chomskyNormalFormGrammar_size_le,
    Cslib.ForMathlib.ContextFreeGrammar.length_rules_toChomskyNormalForm_le
  ]
  review := .recorded
  scope := "For a context-free grammar with p rules and right-hand sides of length at most m, the \
    conversion ContextFreeGrammar.toChomskyNormalForm gives an equivalent grammar in Chomsky \
    normal form with at most B = 2 * (p ^ 2 * 2 ^ m * (2 * m - 1)) rules and 3 * B + 1 \
    nonterminals: polynomial in p and exponential in m, because ε-rules are removed before long \
    right-hand sides are split. The sources are cited for the conversion theorem; the size bounds \
    are for the conversion of this library and are not attributed to them. Source theorem numbers \
    and locators await an independent primary-source check."
