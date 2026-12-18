/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.AFALoopFree

/-! # Collected results: loop-free AFA -/

register_result "loop-free-afa-star-free" where
  title := "Loop-free AFA accept star-free languages, but not every star-free language"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 3.5 (if part only; the only-if part is refuted)",
      locator := "Vol. 1, Ch. 2, §3.4, p. 79" }
  ]
  theorems := [
    AFA.IsLoopFree.isStarFree_accepts,
    AFA.not_isLoopFree_accepts_eq_setOf_mem
  ]
  corollaries := [
    AFA.IsLoopFree.mem_accepts_iff_of_take_eq,
    Cslib.Language.IsStarFree.setOf_mem
  ]
  scope := "Yu's Theorem 3.5, citing [110], says a regular language is star-free iff it is \
    accepted by a loop-free AFA, an AFA with a total order on its states such that no state \
    depends on itself or on a smaller state. AFA.IsLoopFree asks for an injective rank r : σ → \
    ℕ such that each g j a depends only on the results of the states i with r j < r i \
    (AFA.DependsOnly), for the AFA of §2.3.1 (the afa-reversal-dfa entry). The 'if' part \
    holds: over a finite alphabet, a loop-free AFA with finitely many states accepts a \
    star-free language (by induction from the largest state down, the words on which a state \
    computes true are, apart from the empty word, a v with v in a Boolean combination of the \
    languages of larger states). The 'only if' part is false: a state reads the first letter \
    and combines the results of the states on the rest of the word, so acceptance by a \
    loop-free AFA with n states depends only on the first n letters \
    (mem_accepts_iff_of_take_eq). Over an alphabet with letters a ≠ b, the words containing a \
    form a star-free language (IsStarFree.setOf_mem), but b^n a \
    contains a and b^(n+1) does not, so no loop-free AFA with finitely many states accepts it. \
    The definition of loop-free AFA in [110] may differ from the one Yu states; the refutation \
    is for Yu's statement."
