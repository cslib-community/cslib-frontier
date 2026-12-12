/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Trace.Basic
import CslibFrontier.Computability.Languages.Trace.LexNormalForm
import CslibFrontier.Computability.Languages.Trace.Recognizable
import CslibFrontier.Computability.Languages.Trace.LTS

/-! # Collected results: Partial commutation, lexicographic normal forms, and recognizable traces -/

register_result "trace-levi-lemma-and-clique-cover-embedding" where
  title := "Levi's equidivisibility lemma and dependence-clique cover embedding for trace monoids"
  topic := "automata theory"
  sources := [
    { paper := DiekertMetivier1997, theorem := unverified, locator := unverified },
    { paper := CoriPerrin1985, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Language.Trace.mul_eq_mul_iff,
    Cslib.Language.Trace.injective_cliqueCoverFilter
  ]
  corollaries := [
    Cslib.Language.Trace.eq_iff_filterPair,
    Cslib.Language.Trace.ofList_injective_bot,
    Cslib.Language.Trace.ofList_eq_iff_perm_top
  ]
  review := .recorded
  reviewNote := "Primary full texts of DiekertMetivier1997 and CoriPerrin1985 were not inspected \
    locally; paper-level citations only, awaiting primary-source verification."
  scope := "Builds on `Trace I` (`CslibFrontier.Computability.Languages.Trace.Basic`) over an \
    arbitrary alphabet `α` with independence graph `I : SimpleGraph α`. Proves Levi's \
    equidivisibility lemma (`mul_eq_mul_iff`), the general dependence-clique cover embedding into \
    a product of free monoids (`injective_cliqueCoverFilter`), computable decidability of trace \
    equality (`instDecidableEq`), and the extreme boundary cases `I = ⊥` (free monoid) and \
    `I = ⊤` (free commutative monoid)."

register_result "trace-lexicographic-normal-form-and-ochmanski-lemma" where
  title := "Lexicographic normal form and Ochmański's cycle-connectivity lemma for traces"
  topic := "automata theory"
  sources := [
    { paper := DiekertMetivier1997, theorem := unverified, locator := unverified },
    { paper := Ochmanski1985, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Language.Trace.isLexNormalForm_iff_isLeast_lex,
    Cslib.Language.Trace.existsUnique_lexNormalForm,
    Cslib.Language.Trace.connected_of_isLexNormalForm_append_self
  ]
  review := .recorded
  reviewNote := "Primary full texts of DiekertMetivier1997 and Ochmanski1985 were not inspected \
    locally; paper-level citations only, awaiting primary-source verification."
  scope := "Over an arbitrary linearly ordered alphabet `[LinearOrder α]` with independence graph \
    `I : SimpleGraph α`, proves equivalence of the local forbidden-pattern predicate \
    `IsLexNormalForm` with lexicographic minimality in the trace equivalence class \
    (`isLexNormalForm_iff_isLeast_lex`), existence and uniqueness of the lexicographic normal form \
    (`existsUnique_lexNormalForm`), and Ochmański's lemma that `IsLexNormalForm I (u ++ u)` for \
    nonempty `u` forces connectedness of the dependence graph `Iᶜ` induced on the letters of `u`."

register_result "recognizable-trace-languages-product-and-cyclic-star" where
  title := "Recognizable trace languages: syntactic regularity, Levi product closure, normal-form \
    regularity, and Métivier's cyclic-star characterization"
  topic := "automata theory"
  sources := [
    { paper := DiekertMetivier1997, theorem := unverified, locator := unverified },
    { paper := CoriPerrin1985, theorem := unverified, locator := unverified },
    { paper := Metivier1988, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Language.Trace.isRecognizable_iff_isRegular_wordLanguage,
    Cslib.Language.Trace.IsRecognizable.mul,
    Cslib.Language.Trace.isStarFree_lexNFLanguage,
    Cslib.Language.Trace.isStarFree_foataNFLanguage,
    Cslib.Language.Trace.isRegular_foataNFLanguage,
    Cslib.Language.Trace.isRecognizable_powers_iff
  ]
  corollaries := [
    Cslib.Language.Trace.IsRecognizable.isRegular_lexLanguage,
    Cslib.Language.Trace.IsRecognizable.isRegular_foataLanguage,
    Cslib.Language.Trace.not_isRecognizable_powers_of_adj,
    Cslib.Language.Trace.isRecognizable_iff_exists_commuting_da
  ]
  review := .recorded
  reviewNote := "Primary full texts of DiekertMetivier1997, CoriPerrin1985, and Metivier1988 were \
    not inspected locally; paper-level citations only, awaiting primary-source verification."
  scope := "Characterizes recognizable trace languages via regularity of word linearizations \
    (`isRecognizable_iff_isRegular_wordLanguage`) and diamond-commuting finite deterministic \
    automata (`isRecognizable_iff_exists_commuting_da`), proves concatenation closure over finite \
    alphabets via Levi's lemma (`IsRecognizable.mul`, with infinite-alphabet counterexample \
    `exists_not_isRecognizable_mul_infinite`), proves star-freeness (hence regularity) of \
    `lexNFLanguage` and `foataNFLanguage` (over `Trace.Step I`) and regularity of normal-form \
    languages of recognizable trace sets over finite alphabets, and proves Métivier's exact \
    characterization that `Set.range (t ^ ·)` is recognizable iff `t = 1` or `t` is connected in \
    `Iᶜ` over arbitrary alphabets."
