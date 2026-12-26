/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.Entropy.Rate

/-!
# Collected results: the entropy rate of a stationary source
-/

register_result "stationary-entropy-rate" where
  title := "The two entropy rates of a stationary process exist and are equal"
  topic := "probability"
  sources := [
    { paper := CoverThomas2006, theorem := "Theorems 4.2.1 and 4.2.2",
      locator := "2nd edition, §4.2, pp. 74–76: theorems on p. 75, equations (4.15)–(4.17); \
        (4.10) and (4.11) on p. 74; (4.22) on p. 76" }
  ]
  theorems := [
    Cslib.Probability.StationarySource.tendsto_entropy_block_div,
    Cslib.Probability.StationarySource.tendsto_nextLetterEntropy,
    Cslib.Probability.StationarySource.nextLetterEntropy_antitone
  ]
  corollaries := [
    Cslib.Probability.StationarySource.nextLetterEntropy_eq,
    Cslib.Probability.StationarySource.entropyRate_le_nextLetterEntropy,
    Cslib.Probability.StationarySource.entropyRate_iid
  ]
  review := .recorded
  scope := "Finite alphabets only; Cover and Thomas allow any discrete alphabet. A stationary \
    source is given by consistent, shift-invariant laws of its finite blocks, which yields \
    stationarity in the sense of (4.1), p. 71. Theorem 4.2.1 is split into the existence of \
    the limit (4.10) (tendsto_entropy_block_div, proved by Fekete's lemma rather than the \
    source's Cesàro argument) and the convergence of the conditional entropies (4.14) to it \
    (tendsto_nextLetterEntropy). Theorem 4.2.2's monotonicity is nextLetterEntropy_antitone, \
    with nextLetterEntropy n = H(X_{n+1} | X_1, …, X_n). The chain rule step is (4.22), p. 76, \
    and the i.i.d. rate is (4.11), p. 74. Theorem 4.2.4 (stationary Markov chains) is not \
    covered."
