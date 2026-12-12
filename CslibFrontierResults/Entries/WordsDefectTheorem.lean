/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Words.DefectTheorem

/-!
# Combinatorics on words: the Defect Theorem, rank hierarchy, and elementary morphisms
-/

register_result "defect-theorem-word-ranks" where
  title := "Defect Theorem and rank hierarchy for finite sets of words"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.Words.combinatorialRank_le_prefixRank,
    Cslib.Combinatorics.Words.prefixRank_le_freeRank,
    Cslib.Combinatorics.Words.freeRank_le_card,
    Cslib.Combinatorics.Words.freeRank_lt_card_iff_not_isUniquelyDecodable
  ]
  corollaries := [
    Cslib.Combinatorics.Words.isFreeSubmonoid_iff_isStable,
    Cslib.Combinatorics.Words.isRightUnitary_iff_isPrefixFree_submonoidBase,
    Cslib.Combinatorics.Words.append_eq_append_comm_iff_exists_common_root
  ]
  scope := "Over any alphabet `α : Type u`, proves Schützenberger's stability criterion for free \
    submonoids, right-unitary characterization via prefix-free codes, existence and finiteness of \
    the minimal generating sets of the free hull and prefix hull of any `X : Finset (List α)`, \
    the rank chain `combinatorialRank X ≤ prefixRank X ≤ freeRank X ≤ X.card`, and strictness \
    `freeRank X < X.card ↔ ¬ InformationTheory.IsUniquelyDecodable (X : Set (List α))`. Holds for \
    all finite `X : Finset (List α)` without requiring `[] ∉ X` (specializing to `X ⊆ A⁺`). \
    The primary full text of ChoffrutKarhumaki1997 was not locally inspected, so its internal \
    theorem number and page range remain unverified."

register_result "elementary-word-morphisms-injective" where
  title := "Elementary word morphisms are injective (morphic Defect Theorem)"
  topic := "combinatorics on words"
  sources := [
    { paper := EhrenfeuchtRozenberg1978, theorem := unverified, locator := unverified },
    { paper := HarjuKarhumaki1997, theorem := unverified, locator := "Volume 1, Chapter 7" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.isElementary_iff_combinatorialRank_eq_card,
    Cslib.Combinatorics.Words.IsElementary.injective
  ]
  corollaries := [
    Cslib.Combinatorics.Words.IsElementary.nonErasing,
    Cslib.Combinatorics.Words.injective_hom_iff_isUniquelyDecodable
  ]
  scope := "Over any finite domain alphabet `α` and arbitrary codomain alphabet `β`, defines \
    elementary morphisms `Cslib.Combinatorics.Words.IsElementary` on `Language.Hom α β` as \
    non-factorability through `Fin n` for `n < Fintype.card α`, characterizes elementarity by \
    `combinatorialRank (Finset.univ.image fun a => h [a]) = Fintype.card α`, and deduces \
    injectivity and non-erasingness via the Defect Theorem. Internal theorem numbers in \
    EhrenfeuchtRozenberg1978 and HarjuKarhumaki1997 were not locally inspected, so those locators \
    remain unverified."
