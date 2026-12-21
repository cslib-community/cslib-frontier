/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.DependenceClasses

/-!
# Collected results: dependence systems of the classes of codes of §6
-/

register_result "code-class-dependence-systems" where
  title := "3-dependence systems of the §6 code classes, the collapse at 5 of the infix/outfix \
    hierarchy, and p-infix codes as the dependence closure of right semaphore codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "The dependence systems D_s, D_b, D_i, D_o, D_h, D_pi, D_si, D_ol-free, \
        D_solid and the shuffle-code systems of §6 as 3-dependence systems; the claim of \
        p. 558 that L_pi (L_si) is the smallest dependence-definable class containing L_rsema \
        (L_lsema); Example 7.1 for the n-ps-codes; and Example 7.2",
      locator := "Vol. 1, Ch. 8, §6, pp. 550–558, and §7, pp. 564–566" }
  ]
  theorems := [
    Cslib.Language.isNDependenceSystem_setOf_not_isSuffixFree,
    Cslib.Language.isNDependenceSystem_setOf_not_isInfixFree,
    Cslib.Language.isNDependenceSystem_setOf_not_isOutfixFree,
    Cslib.Language.isNDependenceSystem_setOf_not_isHypercode,
    Cslib.Language.isNDependenceSystem_setOf_not_isPInfix,
    Cslib.Language.isNDependenceSystem_setOf_not_isAntichain,
    Cslib.Language.isNPSCode_iff_isMIndependent,
    Cslib.Language.isMIndependent_infix_outfix_iff,
    Cslib.Language.isLeast_setOf_isPInfix,
    Cslib.Language.isLeast_setOf_isSInfix
  ]
  corollaries := [
    Cslib.Language.isNDependenceSystem_setOf_exists_rel,
    Cslib.Language.isNDependenceSystem_setOf_not_isPrefixFree,
    Cslib.Language.isNDependenceSystem_setOf_not_isBiprefix,
    Cslib.Language.isNDependenceSystem_setOf_not_isSInfix,
    Cslib.Language.isNDependenceSystem_setOf_not_isOverlapFree,
    Cslib.Language.isNDependenceSystem_setOf_not_isSolid,
    Cslib.Language.isMIndependent_prefix_suffix_iff,
    Cslib.Language.setOf_isPInfix_notMem_lowerBounds
  ]
  review := .recorded
  scope := "Languages are sets of words in List α, and a dependence system is its family of \
    dependent sets, so the class 𝓛_D is its complement. Each §6 class is taken as defined in \
    this library (IsSuffixFree, IsInfixFree, IsOutfixFree, IsHypercode, IsPInfix, …), and the \
    dependence system is the family of languages outside the class, so 𝓛_D equals the class \
    by construction; the content is the arity 3. These predicates allow the empty word, so \
    {[]} is independent, while on the chapter's X⁺ it does not occur. The arity 3 is stated in \
    the chapter for D_p and D_s and for D_i and D_o (Example 7.2, p. 566), for D_h = ⋃ₙ D_iₙ \
    (p. 553), and implicitly for the shuffle-code systems D_xₙ (p. 564); for D_b, D_pi, D_si, \
    D_ol-free and D_solid it is not stated and follows from the definitions. The shuffle-code \
    systems are covered by the general lemma for antichains of a relation. Example 7.2 for \
    {𝓛_i, 𝓛_o} and for {𝓛_p, 𝓛_s} is proved for every bound m ≥ 5 from Theorem 7.5(b) \
    (isMIndependent_iff_exists_notMem); the n-ps-code version is isNPSCode_iff_of_four_le. \
    For p. 558 the class is {L | [] ∉ L ∧ IsPInfix L}, the least element, under inclusion, \
    of the classes 𝓛_D of dependence systems D (any arity) that contain every right \
    semaphore code; the proof uses Theorem 6.4 (isPInfix_iff_exists_isRightSemaphore). \
    Without excluding the empty word the claim fails on List α \
    (setOf_isPInfix_notMem_lowerBounds). The s-infix/left-semaphore dual is proved in the \
    same form. Not covered: the n-infix-outfix codes of [91] as a named class, and dependence \
    systems for uniform codes, Q, the anti-commutative and D_d conditions, and g-3-ps-codes."
