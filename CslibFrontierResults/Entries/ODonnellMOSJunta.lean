/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.XORSAT.DenseSolve
import CslibFrontier.MachineLearning.UniformLearning.JuntaReduction
import CslibFrontier.MachineLearning.UniformLearning.JuntaReductionTime
import CslibFrontier.MachineLearning.UniformLearning.MOSJunta
import CslibFrontier.MachineLearning.UniformLearning.MOSJuntaFinderTime
import CslibFrontier.MachineLearning.UniformLearning.MOSJuntaTime

/-!
# Collected results: Mossel–O'Donnell–Servedio exact `k`-junta learning (Theorem 6.36 & Lemma 6.37)
-/

register_result "odonnell-junta-relevant-reduction" where
  title := "Reduction of exact k-junta learning from random examples to finding one relevant \
    coordinate"
  topic := "statistical learning"
  sources := [
    { paper := ODonnell2014, theorem := "Lemma 6.37 and Exercise 6.31",
      locator := "arXiv:2105.10386v1, §6.4 and §6.6, printed pp. 156, 167–168" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.juntaTreeLearner_learns,
    Cslib.MachineLearning.UniformLearning.constTest_nonconst_failure_le_delta,
    Cslib.MachineLearning.UniformLearning.uniform_card_hits_lt_le,
    Cslib.MachineLearning.UniformLearning.decodeHeapTree_juntaTreeNodes_eq,
    Cslib.MachineLearning.UniformLearning.depth_decodeHeapTree_le
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.computableInO_juntaTreeNodes,
    Cslib.MachineLearning.UniformLearning.computableInO_constTest,
    Cslib.MachineLearning.UniformLearning.computableInO_filterRestriction,
    Cslib.MachineLearning.UniformLearning.subcubeRestrict_isJunta
  ]
  scope := "Proves O'Donnell Lemma 6.37 (and its proof breakdown in Exercise 6.31(a)–(c)) in full \
    for all n, k : ℕ and 0 < δ. Given any relevant-coordinate finder `find` that, on `M_find` \
    uniform random examples of any nonconstant `k'`-junta (`1 ≤ k' ≤ k`, `n' ≤ n`), outputs a \
    relevant coordinate with failure probability at most `δ / (3 * 2^(k + 1))`, `juntaTreeLearner` \
    constructs a depth-at-most-`k` decision tree over `2^(k + 1) - 1` disjoint sample blocks of \
    size `N_node` (filtering to each subcube restriction, testing constancy on `m₀` restricted \
    samples, and invoking `find` on `M_find` restricted samples) and learns `juntaClass n k` \
    exactly (uniform error `0`) with confidence `1 - δ`. `computableInO_juntaTreeNodes` certifies \
    the deterministic multi-tape Turing machine time and space complexity of `juntaTreeNodes` as \
    `O(2^k * (poly(n, 2^k, N_node) + T_find))`, parameterized by any multi-tape TM implementation \
    of `find`."

register_result "odonnell-mos-junta-learning" where
  title := "Mossel–O'Donnell–Servedio exact k-junta learning in \
    O(n^((3/4)k) · poly(n, log(1/δ))) time"
  topic := "statistical learning"
  sources := [
    { paper := ODonnell2014, theorem := "Theorem 6.36",
      locator := "arXiv:2105.10386v1, §6.4, printed p. 156" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.mosJuntaLearner_canonical_learns,
    Cslib.MachineLearning.UniformLearning.mosJuntaLearner_eq_decodeHeapTree_mosJuntaTreeNodes,
    Cslib.MachineLearning.UniformLearning.computableInO_mosJuntaTreeNodes,
    Cslib.MachineLearning.UniformLearning.mosJuntaTime_le_of_log_bound
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.mosJuntaLearner_learns,
    Cslib.MachineLearning.UniformLearning.mosRelevantFinder_failure_le,
    Cslib.MachineLearning.UniformLearning.computableInO_mosRelevantFinder,
    Cslib.MachineLearning.UniformLearning.mem_lowDegree_bitVal_of_isJunta_correlationImmune,
    Cslib.MachineLearning.UniformLearning.abs_fourierCoeff_ge_of_isJunta,
    Cslib.Complexity.XORSAT.Dense.solve_eq_some_iff,
    Cslib.Complexity.XORSAT.Dense.computableInO_solve
  ]
  scope := "Proves O'Donnell Theorem 6.36 in full for all n, k : ℕ and 0 < δ. Combines the \
    correlation-immunity dichotomy (if a nonconstant k-junta has no nonzero Fourier coefficient of \
    degree 1 ≤ |S| ≤ ⌈3k/4⌉, then by Siegenthaler's Theorem (§6.2, p. 150) its 𝔽₂-degree is at \
    most ⌊k/4⌋) with a two-phase relevant-coordinate finder (`mosRelevantFinder`): Phase 1 scans \
    nonempty subsets S of size ≤ ⌈3k/4⌉ using empirical Fourier estimates on m₁ samples; Phase 2 \
    interpolates the degree-≤ ⌊k/4⌋ 𝔽₂-polynomial on m₂ samples via dense 𝔽₂ Gaussian elimination \
    (`Dense.solve`) and returns a variable in a nonzero monomial. \
    `mosJuntaLearner_canonical_learns` certifies exact (0-error) learning of `juntaClass n k` with \
    confidence `1 - δ` for all n, k and 0 < δ. `computableInO_mosJuntaTreeNodes` and \
    `mosJuntaTime_le_of_log_bound` certify one uniform deterministic multi-tape Turing machine \
    computing the full decision tree `mosJuntaTreeNodes` in worst-case time and space \
    `O(n^((3/4)k) · (n + log(1/δ) + 1)^E)` for every fixed c ≥ 1, all n ≥ 1, k with 2^k ≤ n^c \
    (i.e., k ≤ c log₂ n), and 0 < δ ≤ 1. Theorem 6.36 on p. 156 proves the exponent `n^{(3/4)k}` \
    using standard Gaussian elimination over 𝔽₂ (`ω = 3`, with `3/(3+1) = 3/4`); the parenthetical \
    remark replacing `3/4` by `ω/(ω + 1)` for faster matrix-multiplication exponents `ω < 3` is \
    not formalized here."
