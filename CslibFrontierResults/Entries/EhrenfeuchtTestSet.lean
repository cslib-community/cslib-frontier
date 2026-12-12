/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.TestSet

/-!
# Ehrenfeucht's Conjecture: finite test sets for morphism equality
-/

register_result "ehrenfeucht-finite-test-set" where
  title := "Ehrenfeucht's Conjecture: finite test sets for morphism equality"
  topic := "combinatorics on words"
  sources := [
    { paper := HarjuKarhumaki1997, theorem := "Theorem 6.1",
      locator := "Chapter 7, Section 6.2" },
    { paper := AlbertLawrence1985, theorem := unverified, locator := unverified },
    { paper := Guba1986, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Language.exists_finite_testSet,
    Cslib.Language.exists_finite_equivalent_subsystem
  ]
  corollaries := [
    Cslib.Language.exists_finite_testSet_language,
    Cslib.Language.not_exists_finite_testSet_of_infinite
  ]
  scope := "Proves that every language `L ⊆ FreeMonoid α` over a finite alphabet `α` admits a \
    finite subset `F ⊆ L` on which agreement of any two free-monoid morphisms `g, h : FreeMonoid α \
    →* FreeMonoid β` (into an arbitrary target alphabet `β`, independent of `F`) is equivalent to \
    agreement on `L`, via compactness of systems of word equations proved from Hilbert's Basis \
    Theorem and an embedding of binary free monoids into `M₂(ℤ)`. Also bridges to CSLib's \
    `Language` / `Language.Hom` API and proves finiteness of `α` is sharp. Non-constructive; no \
    effective test-set construction is claimed. Primary full texts were not locally inspected, so \
    internal theorem/page locators of AlbertLawrence1985 and Guba1986 remain unverified."
