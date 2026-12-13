/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.KEM.MLKEM.Failure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for ML-KEM K-PKE `δ`-Correctness and Failure Bounds

1. Concrete typed and word-level `δ`-correctness bounds (`mlkem_kpke_deltaCorrect_le`,
   `mlkem_word_kpke_deltaCorrect_le`) instantiated on `mlkem768` at `(B = 831, B₁ = 310, B₂ = 415)`,
   together with a non-triviality check `mlkemDeltaBound mlkem768 310 415 < 1`.
2. Non-vacuous zero-failure regime (`mlkem_perfect_deltaCorrect_zero`,
   `mlkem_word_perfect_deltaCorrect_zero`) on a small toy instance `n = 2, q = 61, k = 1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MLKEMFailure

open Cslib.Crypto.MLKEM Cslib.Crypto.Protocols

private def toyParams : Params :=
  { n := 2, q := 61, k := 1, η₁ := 1, η₂ := 1, du := 5, dv := 5 }

private instance : NeZero toyParams.q := ⟨by decide⟩

private instance : NeZero mlkem768.q := ⟨by decide⟩

example : 4 * mlkemDetNoiseBound toyParams + 2 < toyParams.q := by decide

example : (toExplicitCoinPKE toyParams).DeltaCorrect 0 :=
  mlkem_perfect_deltaCorrect_zero toyParams (by decide)

example (κ : ℕ) : ((kpke (fun _ => toyParams)).finitePKE κ).DeltaCorrect 0 :=
  mlkem_word_perfect_deltaCorrect_zero (fun _ => toyParams) κ (by decide)

example : (toExplicitCoinPKE mlkem768).DeltaCorrect (mlkemDeltaBound mlkem768 310 415) :=
  mlkem_kpke_deltaCorrect_le mlkem768 (B := 831) (by decide) (by norm_num [mlkem768, roundDiv])
    (by norm_num) (by norm_num)

example (κ : ℕ) :
    ((kpke (fun _ => mlkem768)).finitePKE κ).DeltaCorrect (mlkemDeltaBound mlkem768 310 415) :=
  mlkem_word_kpke_deltaCorrect_le (fun _ => mlkem768) κ (B := 831) (by decide)
    (by norm_num [mlkem768, roundDiv]) (by norm_num) (by norm_num)

example : mlkemDeltaBound mlkem768 310 415 < 1 := by
  have he : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp (m : ℕ) : Real.exp (-(m : ℝ)) ≤ ((5 / 2 : ℝ) ^ m)⁻¹ := by
    rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
    simpa [Real.exp_natCast_mul] using pow_le_pow_left₀ (by norm_num) he.le m
  have h1 : Real.exp (-(24025 / 1536 : ℝ)) ≤ ((5 / 2 : ℝ) ^ 15)⁻¹ :=
    (Real.exp_le_exp.mpr (by norm_num)).trans (hexp 15)
  have h2 : Real.exp (-(172225 / 24576 : ℝ)) ≤ ((5 / 2 : ℝ) ^ 7)⁻¹ :=
    (Real.exp_le_exp.mpr (by norm_num)).trans (hexp 7)
  have hround : roundDiv 3329 (2 ^ (10 + 1)) = 2 := by decide
  simp only [mlkemDeltaBound, cbdInnerTail, mlkem768, hround]
  norm_num at h1 h2 ⊢
  linarith

end CslibFrontierTests.Crypto.MLKEMFailure
