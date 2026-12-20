/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RegularSemaphore

/-!
# Collected results: deciding p-infix, s-infix and semaphore codes for regular languages
-/

register_result "regular-semaphore-pinfix-decidability" where
  title := "Decidability of p-infix, s-infix and semaphore codes for regular languages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 9.1 (row L_rsema, L_pi, L_lsema, L_si, L regular)",
      locator := "Vol. 1, Ch. 8, §9, p. 576; classes defined on pp. 556–557" }
  ]
  theorems := [
    Cslib.Language.isPInfix_accepts_iff,
    Cslib.Language.isSInfix_accepts_iff,
    Cslib.Language.isRightSemaphore_accepts_iff,
    Cslib.Language.isLeftSemaphore_accepts_iff
  ]
  review := .recorded
  scope := "For any Mathlib DFA M over a finite alphabet with finitely many states, decidable \
    state equality and decidable acceptance, the computable instances \
    Cslib.Language.instDecidableIsPInfixAccepts, instDecidableIsSInfixAccepts, \
    instDecidableIsRightSemaphoreAccepts and instDecidableIsLeftSemaphoreAccepts decide IsPInfix, \
    IsSInfix, IsRightSemaphore and IsLeftSemaphore of M.accepts. Each goes through a \
    state-reachability characterization on M, the product M.inter M, or the auxiliary automata \
    rightIdealDFA M (accepting states made absorbing) and leftIdealDFA M (a subset construction \
    on Finset σ running M from every input position). The table cites [50] for this row and \
    gives no procedure; these procedures are not taken from the source. The p-infix and s-infix \
    predicates admit the empty word, which the table excludes by assuming L ⊆ X⁺ (equivalently \
    M.start ∉ M.accept); the semaphore predicates exclude it. The source assumes an alphabet \
    with |X| > 1 (p. 522); the results here hold for every finite alphabet."
