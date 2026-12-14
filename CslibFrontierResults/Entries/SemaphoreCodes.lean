/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.Semaphore

/-!
# Collected results: semaphore codes, p-infix codes and infix codes
-/

register_result "semaphore-codes-infix-characterization" where
  title := "p-infix codes are subsets of right semaphore codes, and infix codes are \
    intersections of right and left semaphore codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorems 6.4 and 6.5, with the definitions of p-infix and semaphore codes",
      locator := "Vol. 1, Ch. 8, §6, pp. 556–558" }
  ]
  theorems := [
    Cslib.Language.isPInfix_iff_exists_isRightSemaphore,
    Cslib.Language.isSInfix_iff_exists_isLeftSemaphore,
    Cslib.Language.isInfixFree_iff_exists_inter
  ]
  corollaries := [
    Cslib.Language.isRightSemaphore_iff_exists,
    Cslib.Language.isLeftSemaphore_iff_exists,
    Cslib.Language.isInfixFree_iff_isPInfix_and_isSInfix,
    Cslib.Language.IsRightSemaphore.isPInfix,
    Cslib.Language.IsLeftSemaphore.isSInfix
  ]
  review := .recorded
  scope := "Over an arbitrary alphabet, for languages L : Set (List α) without the empty \
    word: L is p-infix iff it is contained in a right semaphore code (a prefix code K of \
    nonempty words with X*K ⊆ KX*), dually for s-infix and left semaphore codes, and L is an \
    infix code (Cslib.Language.IsInfixFree) iff it is the intersection of a right and a left \
    semaphore code. Right semaphore codes are exactly the languages X*S \\ X*SX⁺ with [] ∉ S. \
    Unlike the chapter, S = ∅ is allowed, giving the right semaphore code ∅."
