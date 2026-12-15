/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.BifixSemaphore

/-!
# Collected results: maximal bifix infix codes are semaphore codes
-/

register_result "maximal-bifix-infix-codes-semaphore" where
  title := "Maximal bifix infix codes are right or left semaphore codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 10.3(k)",
      locator := "Section 10, p. 584" }
  ]
  theorems := [
    Cslib.Language.IsMaximalBifixCode.isRightSemaphore_or_isLeftSemaphore
  ]
  corollaries := [
    Cslib.Language.IsPInfix.isRightSemaphore_of_isMaximalPrefixCode,
    Cslib.Language.IsSInfix.isLeftSemaphore_of_isMaximalSuffixCode
  ]
  review := .recorded
  scope := "Over an arbitrary alphabet, proves that a maximal bifix code (`IsMaximalBifixCode`) \
    that is infix-free is a right semaphore code and s-infix, or a left semaphore code and \
    p-infix, using Theorem 10.3(j) and that a p-infix (s-infix) maximal prefix (suffix) code \
    equals the right (left) semaphore code it generates."
