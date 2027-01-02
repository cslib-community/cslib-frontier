/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial.AffineHash

/-! # Vadhan's exact-seed pairwise independent hash family -/

register_result "vadhan-exact-pairwise-hash" where
  title := "Explicit pairwise independent hashing with an exact seed length"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := Vadhan2012,
      theorem := "Theorem 3.26 (explicit pairwise independent hashing)",
      locator := "author-hosted published Dec 12 PDF, SHA-256 prefix bf2ce542, §3.5.2, \
        printed p. 66 / PDF p. 69; Definitions 3.21–3.22, printed p. 64 / PDF p. 67" }
  ]
  theorems := [
    Cslib.Probability.evalPairwiseRequest_isPairwise,
    Cslib.Probability.computableInPolyTime_evalPairwiseRequest
  ]
  corollaries := [
    Cslib.Probability.length_encPairwiseRequest_le,
    Cslib.Probability.evalPairwiseRequest_ofFn
  ]
  scope := "For all input and output widths n and m, a uniform seed of max n m + m bits \
    selects an exact-width field multiplier and a short independent offset. The predicate \
    requires singleton output uniformity as well as joint uniformity at distinct inputs. \
    Uniform seeds index the source's multiset of functions; distinct seeds need not give \
    distinct functions. The same evaluator is certified on one deterministic multitape \
    machine with unary widths and exact-length input and seed words. The encoded length \
    is linear in n + m, and the time bound includes construction of the modulus on every \
    evaluation. A zero output width gives the unique empty label."
