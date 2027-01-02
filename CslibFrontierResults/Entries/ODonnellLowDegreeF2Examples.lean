/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.LowDegreeF2Examples

/-!
# Collected results: exact learning of degree-`ℓ` `𝔽₂`-polynomials from random examples
-/

register_result "odonnell-low-degree-f2-examples" where
  title := "Exact learning of degree-ℓ 𝔽₂-polynomials from random examples"
  topic := "statistical learning"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 6.30",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 167, parts (a)–(c)" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.uniform_agree_le_of_mem_lowDegree,
    Cslib.MachineLearning.UniformLearning.uniform_exists_ne_forall_eq_le_lowDegree,
    Cslib.MachineLearning.UniformLearning.uniform_exists_ne_forall_eq_le_of_sample_bound,
    Cslib.MachineLearning.UniformLearning.wordRAM_exactLearn_lowDegree_exec,
    Cslib.MachineLearning.UniformLearning.uniform_sampleCountConst_failure_le,
    Cslib.MachineLearning.UniformLearning.cost_lowDegree_const_le,
    Cslib.MachineLearning.UniformLearning.wordRAM_boosted_exactLearn_lowDegree_exec,
    Cslib.MachineLearning.UniformLearning.uniform_boosted_lowDegree_failure_le,
    Cslib.MachineLearning.UniformLearning.boosted_lowDegree_cost_le
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.evalLowDegreePoly_mem_lowDegree,
    Cslib.MachineLearning.UniformLearning.evalLowDegreePoly_injective,
    Cslib.MachineLearning.UniformLearning.mem_lowDegree_iff_exists_evalLowDegreePoly,
    Cslib.MachineLearning.UniformLearning.monomialCount_le_two_mul_pow,
    Cslib.MachineLearning.UniformLearning.mulVec_monomialMatrix,
    Cslib.MachineLearning.UniformLearning.existsUnique_mulVec_monomialMatrix_iff,
    Cslib.MachineLearning.UniformLearning.monomialCount_le_sampleCountHalf,
    Cslib.MachineLearning.UniformLearning.monomialCount_le_sampleCountConst
  ]
  scope := "Proves O'Donnell Exercise 6.30(a) in full and certifies the standard Word RAM \
    linear-solver core of Exercise 6.30(b)–(c) on the monomial-evaluated sample system over 𝔽₂ \
    (ZMod 2). Part (a) proves pairwise agreement ≤ 1 - 2⁻ℓ via Exercise 6.11, ambiguity \
    probability ≤ 2^(monomialCount n ℓ) * (1 - 2⁻ℓ)^m, and uniqueness with probability ≥ 1 - δ \
    for all n, ℓ : ℕ and 0 < δ whenever m ≥ 2 * 2^ℓ * (n^ℓ + log(1/δ)) (universal constant C = 2). \
    Part (b) runs standard Word RAM FieldElimination.program via FieldElimination.solve_tall on \
    system (monomialMatrix n ℓ x) (fun i => p (x i)) 1: at m = sampleCountConst n ℓ, full rank \
    (rankReg = monomialCount n ℓ) certifies exact zero-error recovery of every monomial \
    coefficient in memory (Outputs) with failure probability ≤ 1/10 (for all n, ℓ : ℕ) and \
    instruction count ≤ 11600 * 4^ℓ * n^(3ℓ) (for 1 ≤ n). Part (c) boosts confidence to 1 - δ \
    (failure ≤ δ for all n, ℓ : ℕ and 0 < δ) across trialCount δ = max 1 ⌈log(1/δ) / log 2⌉ \
    independent batches of size sampleCountHalf n ℓ in total instruction count \
    ≤ 11100 * 4^ℓ * n^(3ℓ) * log(1/δ) (for 1 ≤ n and 0 < δ ≤ 1/2). Matches the batch-input model \
    of LinearExamples; on-machine monomial-evaluation preprocessing, a single combined randomized \
    multi-trial Word RAM loop, circuit-output decoding, and the optional O(n)^{ωℓ} \
    matrix-multiplication remark are outside this result."
