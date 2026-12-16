/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.OneSided
import CslibFrontier.Computability.Languages.ContextualGrammar.OneSidedLinear
import CslibFrontier.Computability.Languages.ContextualGrammar.RightSidedChoice
import CslibFrontier.Computability.Languages.ContextualGrammar.RightSidedInternal

/-!
# Collected results: contextual grammars with one-sided contexts
-/

register_result "right-sided-external-regular-choice-languages-are-regular" where
  title := "External contextual languages with right contexts and regular choice are regular"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 4.3, item 4 (rECC(REG) ⊂ REG)",
      locator := "Section 4.2, p. 277" }
  ]
  theorems := [
    Cslib.ContextualGrammar.isRegular_language_external_of_isRightSided
  ]
  corollaries := [
    Cslib.Language.isRegular_abPlusA,
    Cslib.Language.not_isContextualLanguage_external_abPlusA
  ]
  review := .recorded
  scope := "The Handbook states the theorem without proof. Over any alphabet: a finite automaton \
    reads the axiom and then the adjoined right contexts, its states pairing the left quotients \
    of all selectors by the prefix read so far (finitely many, by Myhill–Nerode) with the \
    pending part of the current axiom or context. Strictness uses ab⁺a, which is regular but \
    in no external contextual class (Corollary 2.2). The entry for Lemma 3.6 gives the \
    other inclusion of item 4, rlECC(REG) ⊂ LIN."

register_result "one-sided-external-contextual-languages-without-choice-are-regular" where
  title := "External contextual languages without choice and with one-sided contexts are regular"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 4.3, item 2 (rEC ⊂ rlEC ⊆ REG ∩ EC)",
      locator := "Section 4.2, p. 277" }
  ]
  theorems := [
    Cslib.ContextualGrammar.isRegular_language_external_of_isOneSided,
    Cslib.Language.starThen_mem_oneSided_not_mem_rightSided
  ]
  corollaries := [
    Cslib.ContextualGrammar.language_external_eq_of_isOneSided,
    Cslib.ContextualGrammar.exists_axiom_prefix_of_isRightSided
  ]
  review := .recorded
  scope := "The Handbook states the theorem without proof. A grammar without choice whose \
    contexts are each a left context u$ or a right context $v generates U*BV* (B the axioms, U \
    and V the left and right contexts), which is regular; the inclusion in EC is by definition. \
    For a ≠ b, a*b is generated with the left context a$ but not by any external grammar with \
    right contexts only, with any choice, since those words keep an axiom as a prefix. The \
    Handbook does not claim the inclusion rlEC ⊆ REG ∩ EC to be strict."

register_result "one-sided-external-regular-choice-non-regular-language" where
  title := "A non-regular external contextual language with one-sided contexts and regular choice"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 4.3, item 5 (rlECC(REG) - REG ≠ ∅)",
      locator := "Section 4.2, p. 277" }
  ]
  theorems := [
    Cslib.Language.parityStaircase_mem_oneSided_not_isRegular
  ]
  corollaries := [
    Cslib.Language.language_parityStaircaseGrammar,
    Cslib.Language.not_isRegular_parityStaircase,
    Cslib.Language.isRegular_evenLength
  ]
  review := .recorded
  scope := "The Handbook states the theorem without proof and gives no witness. For a ≠ b, the \
    grammar with axiom λ, context a$ on words of even length and context $b on words of odd \
    length generates {aⁿbⁿ, aⁿ⁺¹bⁿ | n ≥ 0}, which is not regular (Myhill–Nerode fooling set \
    a²ᵏ / b²ᵏ). The first half of item 5, rECC - CF ≠ ∅, is a separate group."

register_result "right-sided-external-contextual-non-context-free-language" where
  title := "A non-context-free external contextual language with right contexts"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 4.3, item 5 (rECC - CF ≠ ∅)",
      locator := "Section 4.2, p. 277" }
  ]
  theorems := [
    Cslib.Language.prefixesMarkedTriples_mem_rightSided_not_isContextFree
  ]
  corollaries := [
    Cslib.Language.language_prefixesMarkedTriplesGrammar,
    Cslib.Language.isRightSided_prefixesMarkedTriplesGrammar
  ]
  review := .recorded
  scope := "The Handbook states the theorem without proof and gives no witness. For pairwise \
    distinct a, b, c and a fresh letter # (`none` in `Option T`), the nonempty prefixes of the \
    words aⁿbⁿcⁿ# (n ≥ 1) are generated from the axiom a by right contexts $x of one letter, \
    each with the selector of words w of the language such that wx is also in it. The language \
    is not context-free: its intersection with the regular Σ*#, with # erased, is \
    {aⁿbⁿcⁿ | n ≥ 1}."

register_result "one-sided-internal-without-choice-equals-right-sided" where
  title := "Internal contextual grammars without choice with one-sided contexts reduce to right \
    contexts"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 4.3, item 3 (rIC = rlIC)",
      locator := "Section 4.2, p. 277" }
  ]
  theorems := [
    Cslib.ContextualGrammar.language_internal_withoutChoice_rightSided
  ]
  corollaries := [
    Cslib.ContextualGrammar.internalStep_withoutChoice_rightSided_iff,
    Cslib.ContextualGrammar.isRightSided_withoutChoice_rightSided
  ]
  review := .recorded
  scope := "The Handbook states the theorem without proof. Without choice, a left context u$ \
    around a factor x inserts u where the right context $u inserts it around the empty factor \
    just before x, so replacing every one-sided context u$v by $uv gives the same internal \
    derivation steps. The inclusion rlIC ⊆ CF is a separate group."

register_result "one-sided-internal-without-choice-languages-are-context-free" where
  title := "Internal contextual languages without choice and with one-sided contexts are \
    context-free"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 4.3, item 3 (rIC = rlIC ⊂ CF ∩ IC), the inclusion in CF",
      locator := "Section 4.2, p. 277" }
  ]
  theorems := [
    Cslib.ContextualGrammar.isContextFree_language_internal_withoutChoice_of_oneSided
  ]
  corollaries := [
    Cslib.ContextualGrammar.isContextFree_language_internal_withoutChoice_of_isRightSided,
    Cslib.ContextualGrammar.Derives.internal_append,
    Cslib.ContextualGrammar.derives_internal_withoutChoice_insert
  ]
  review := .recorded
  scope := "The Handbook states the theorem without proof. With right contexts $v and no choice, \
    the internal mode inserts a context word anywhere. The context-free grammar has a start \
    rule S → X a₁ X ⋯ aₙ X for every axiom a₁ ⋯ aₙ and rules X → λ and X → X v₁ X ⋯ vₖ X for \
    every context word v₁ ⋯ vₖ. One-sided contexts reduce to right contexts by rlIC = rIC. The \
    strictness of rlIC ⊂ CF ∩ IC is not covered; rlIC - LIN ≠ ∅ is a separate group."

register_result "one-sided-internal-without-choice-non-linear-language" where
  title := "An internal contextual language without choice and with right contexts that is not \
    linear"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 4.3, item 3 (rlIC - LIN ≠ ∅)",
      locator := "Section 4.2, p. 277" }
  ]
  theorems := [
    Cslib.Language.insertAB_mem_rightSided_not_isLinear
  ]
  corollaries := [
    ContextFreeGrammar.IsLinear.pumping,
    Cslib.Language.prefix_count_of_mem_insertABGrammar
  ]
  review := .recorded
  scope := "The Handbook states the theorem without proof; the witness is our own. For a ≠ b, \
    inserting ab anywhere starting from λ (axiom λ, right context $ab, no choice) generates the \
    Dyck language over a, b. No linear context-free grammar (every right-hand side has at most \
    one nonterminal) generates it: by the pumping lemma for linear grammars, proved here from \
    a shortest chain of linear rules, pumping aᴺbᴺaᴺbᴺ down removes a's from the first block \
    and b's from the last, leaving a prefix with more b than a."

register_result "regular-languages-are-right-sided-internal-contextual" where
  title := "Regular languages are internal contextual languages with right contexts, strictly"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 4.3, item 6 (REG ⊂ rICC), first inclusion",
      locator := "Section 4.2, p. 277; remark after Lemma 2.10, p. 247" }
  ]
  theorems := [
    Cslib.Language.insertAB_mem_rightSided_not_isRegular
  ]
  corollaries := [
    Cslib.exists_rightSided_internal_of_isRegular,
    Cslib.Language.replicate_mem_insertABGrammar,
    Cslib.Language.count_of_mem_insertABGrammar
  ]
  review := .recorded
  scope := "Over a finite alphabet. The inclusion is the construction of Lemma 2.10, which the \
    Handbook notes uses right contexts $v only. Strictness, with a witness of our own and \
    already without choice: for a ≠ b, inserting ab anywhere starting from λ generates a \
    language containing every aᵏbᵏ whose words have as many a as b, which is not regular \
    (Myhill–Nerode fooling set aᵏ / bᵏ). The rest of item 6 is not covered."
