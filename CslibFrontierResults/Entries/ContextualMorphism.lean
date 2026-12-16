/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.Morphism

/-!
# Collected results: contextual languages under morphisms
-/

register_result "external-contextual-languages-with-choice-closed-under-morphisms" where
  title := "External contextual languages with choice are closed under morphisms"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.3 (Figure 2, λ-free morphisms, column ECC)",
      locator := "Section 2.6, p. 250" }
  ]
  theorems := [
    Cslib.IsContextualLanguage.external_flatMap
  ]
  corollaries := [
    Cslib.HasExternalBoundedStep.flatMap
  ]
  review := .recorded
  scope := "Over finite source and target alphabets, with arbitrary selectors and arbitrary \
    (also erasing) morphisms, which covers the λ-free entry of the table. Proved through the EBS \
    characterization (Lemma 2.1) rather than the Handbook's grammar construction (Lemma 2.13): a \
    morphism with longest letter image M maps the EBS constant p to M·p; reduction steps that \
    only remove erased letters are repeated on the shorter preimage."

register_result "internal-contextual-languages-without-choice-not-closed-under-morphisms" where
  title := "Internal contextual languages without choice are not closed under nonerasing \
    morphisms (erratum)"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.3 (Figure 2, λ-free morphisms, column IC) and Lemma 2.13",
      locator := "Section 2.6, pp. 250–252" }
  ]
  theorems := [
    Cslib.Language.not_isContextualLanguage_internal_withoutChoice_flatMap
  ]
  corollaries := [
    Cslib.Language.not_isContextualLanguage_internal_withoutChoice_positivePowerPair,
    Cslib.Language.image_positivePower_pair
  ]
  review := .recorded
  scope := "Refutes the table entry, which marks IC as closed under λ-free morphisms (Lemma \
    2.13 claims closure under finite substitution). The counterexample: a⁺ is in IC, but its \
    image (bc)⁺ under a ↦ bc, for b ≠ c, is not, because a nonempty context inserted both \
    before bc and between b and c would have to start with both b and c. The Handbook's \
    construction maps contexts letterwise, which in internal mode lets the image contexts be \
    inserted inside the image of a single letter."

register_result "external-contextual-languages-without-choice-closed-under-morphisms" where
  title := "External contextual languages without choice are closed under morphisms"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.3 (Figure 2, morphisms, column EC) and Lemma 2.13",
      locator := "Section 2.6, pp. 250–252" }
  ]
  theorems := [
    Cslib.IsContextualLanguage.external_withoutChoice_flatMap
  ]
  corollaries := [
    Cslib.ContextualGrammar.language_external_flatMap
  ]
  review := .recorded
  scope := "Covers arbitrary, possibly erasing, morphisms between arbitrary alphabets, using \
    the construction of Lemma 2.13: map the axioms and both sides of every context. Finite \
    substitutions are covered by separate groups; the IC case fails (see the erratum entry)."

register_result "external-contextual-languages-not-closed-under-inverse-morphisms" where
  title := "External contextual languages are not closed under inverse morphisms"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.3 (Figure 2, inverse morphisms, columns EC and ECC)",
      locator := "Section 2.6, p. 250" }
  ]
  theorems := [
    Cslib.Language.not_isContextualLanguage_external_preimage
  ]
  review := .recorded
  scope := "Uses the Handbook's witness for distinct letters a, b, c: c{bc, ba}* is in EC, but \
    its inverse image under a ↦ abc, b ↦ ab, c ↦ cb is in no external contextual class. Instead \
    of computing that inverse image (c{b, c}*a) and its infinite Min₀ set, the proof shows that \
    the words cbᴺa in it violate the EBS property. The IC, ICC and TC columns are not covered."
