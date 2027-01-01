/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Words.Unavoidable

/-!
# Collected results: unavoidable sets of words and their simplification
-/

register_result "unavoidable-sets-simplification" where
  title := "A finite set of words is unavoidable iff it simplifies (left-simplifies, \
    right-simplifies) to {1}"
  topic := "combinatorics on words"
  original := true
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Proposition 7.2 (corrected variant)",
      locator := "Section 7.4, p. 397; simplification defined on p. 396, unavoidable sets on \
        p. 395" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.isUnavoidableSet_tfae
  ]
  review := .recorded
  scope := "Source corrected. Proposition 7.2 is printed for an arbitrary subset X. It needs X \
    finite: every simplification step removes or shortens one word, so an infinite set never \
    reaches {1}, while Set.univ is unavoidable; it also needs a nonempty alphabet (over the \
    empty alphabet ∅ is unavoidable and admits no step). The text before the proposition \
    (p. 396) reduces the study to finite sets, and private examples in the module check both \
    boundaries. The registered statement assumes X finite and the alphabet nonempty, but not \
    the alphabet finite. Unavoidability is the finite-word definition of p. 395 (some k such \
    that every word of length k has a factor in X); the equivalences with avoiding all one-way \
    or two-way infinite words stated on p. 396 are not formalized. The proof that an \
    unavoidable set other than {1} admits a left-simplification (via a longest word avoiding \
    X) is original; the source cites Rosaz and Duval for the proof and gives none."

register_result "unavoidable-sets-simple-set-unavoidable-case" where
  title := "For an unavoidable set X every maximal simplification chain ends in {1}: \
    the unavoidable case of X̄ = X̄^{rl} = X̄^{lr}"
  topic := "combinatorics on words"
  original := true
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Proposition 7.3 (unavoidable case only)",
      locator := "Section 7.4, p. 397" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.IsUnavoidableSet.eq_singleton_nil_of_reflTransGen
  ]
  review := .recorded
  scope := "Partial. Proposition 7.3 asserts for every X a unique simple set equivalent to X \
    (avoiding the same infinite words), reached by every maximal chain of simplifications, of \
    right- then left-simplifications, and of left- then right-simplifications. Only the case \
    of an unavoidable X (over a nonempty alphabet) is proved: every simplification chain from \
    X ending in a left-simple or right-simple set ends in {1}. Each simplification step changes \
    the set, so left-simple means that no left-simplification step applies. The avoidable \
    case (confluence up to equivalence on infinite words, due to Rosaz) is not covered."

register_result "insertion-order-wqo-unavoidable-direction" where
  title := "If the insertion order ≺_X is a well-quasi-order, then X − {1} is unavoidable \
    (one direction of Proposition 7.1, corrected)"
  topic := "combinatorics on words"
  original := true
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Proposition 7.1 (one direction, corrected variant)",
      locator := "Section 7.4, p. 396" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.isUnavoidableSet_diff_nil_of_wellQuasiOrdered
  ]
  review := .recorded
  scope := "Source corrected; partial. Proposition 7.1 (Ehrenfeucht–Haussler–Rozenberg) states \
    that ≺_X, the reflexive-transitive closure of u₁u₂ ↦ u₁xu₂ with x ∈ X, is a \
    well-ordering iff X is unavoidable. As printed it can fail when the empty word 1 is in X: \
    for X = {1} the order ≺_X is equality, not a well-quasi-order on Σ*, while {1} is \
    unavoidable (private example in the module). The registered direction concludes that \
    X − {1} is unavoidable, with well-ordering read as well-quasi-order (Mathlib \
    WellQuasiOrdered). The converse (X ⊆ Σ⁺ unavoidable implies ≺_X is a well-quasi-order, \
    the generalization of Higman's lemma proved in [EHR]) is not covered. The proof (an \
    infinite antichain of words avoiding X − {1}) is original; the source gives none."
