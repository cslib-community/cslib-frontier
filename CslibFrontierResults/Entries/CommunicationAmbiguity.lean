/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.Nondeterministic.Ambiguity

/-! # Bounded-ambiguity rectangle-cover rank bound -/

register_result "grolmusz-tardos-bounded-ambiguity-rank" where
  title := "Bounded-ambiguity rectangle-cover rank bound"
  topic := "communication complexity"
  sources := [
    { paper := GrolmuszTardos2003, theorem := "Lemma 7",
      locator := "Author-hosted manuscript, p. 3; complex-rank convention on p. 1 and \
        minimum k-cover cardinality on p. 2" }
  ]
  theorems := [
    Cslib.Communication.Nondeterministic.IsCover.rank_le_sum_choose_of_ambiguity
  ]
  review := .agentReviewed
  reviewNote := "Non-author agent /root/independent_review checked the author-hosted \
    manuscript at https://www.renyi.hu/~tardos/fewwitness.pdf, pp. 1-3, against IsCover, \
    isCover_fun_iff, communicationMatrix, and Matrix.rank on 2026-12-06; accepted scope \
    differences are recorded at \
    https://github.com/cslib-community/cslib-frontier/pull/11482#issuecomment-7454079994."
  scope := "Supplied-cover form: a finite indexed rectangle cover of the true entries of a \
    Boolean function, with arbitrary row type, finite column type, and at most a accepting \
    witnesses per input. Its communication-matrix rank is at most the sum of binomial \
    coefficients choose(r,j) for 1 ≤ j ≤ a, where r is the index type's cardinality. \
    The source minimizes r and uses complex rank and positive a; the integral factorization \
    extends the bound to every nontrivial commutative ring and a = 0. Empty and repeated \
    indexed rectangles are permitted. No protocol minimization, circuit compilation, or \
    algorithmic running-time claim is included."
