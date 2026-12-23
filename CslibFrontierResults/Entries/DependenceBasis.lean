/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.DependenceBasis

/-!
# Collected results: bases of dependence systems, and the n-codes as a class 𝓛_{n+1,{𝓛_code}}
-/

register_result "dependence-system-bases" where
  title := "Bases of dependence systems (Definition 6.3) and the n-codes as the class \
    𝓛_{n+1,{𝓛_code}} (Example 7.1)"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definition 6.3 (bases), with Theorem 10.4 for their existence; the example \
        after Lemma 6.1; and the n-code sentence of Example 7.1",
      locator := "Vol. 1, Ch. 8, §6, pp. 547–548; §7, p. 565; §10, p. 584" }
  ]
  theorems := [
    Cslib.Language.isDepBasis_iff_maximal,
    Cslib.Language.exists_isDepBasis_superset,
    Cslib.Language.isNCode_iff_isMIndependent
  ]
  corollaries := [
    Cslib.Language.Maximal.isDepBasis,
    Cslib.Language.isMaximalCode_iff_isDepBasis,
    Cslib.Language.isDepBasis_example
  ]
  review := .recorded
  scope := "A dependence system on S is its family D of dependent sets. IsDepBasis D X says \
    that X is independent and its span depSpan D X is all of S (Definition 6.3). For every D \
    closed under supersets the bases are the maximal independent sets; one direction needs no \
    hypothesis. Existence of a basis containing a given independent set is Theorem 10.4 \
    (exists_maximal_independent). The maximal codes (IsMaximalCode) are the bases of the \
    non-code dependence system of Example 6.1. For the dependence system of the example after \
    Lemma 6.1 (p. 548) both {0, 2} and {1} are bases; the chapter makes no claim about it, and \
    it only illustrates why the chapter restricts dimension to transitive dependences \
    (p. 548). Example 7.1's sentence that the n-codes are obtained from 𝕃 = {𝓛_code} is \
    proved with bound n + 1, matching the n-ps-code identity of the same example. Not \
    covered: dimension of transitive dependence systems."
