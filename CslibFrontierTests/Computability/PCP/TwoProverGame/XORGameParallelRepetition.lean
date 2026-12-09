/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.TwoProverGame.XORGameParallelRepetition

/-!
# Concrete tests for `XORGameParallelRepetition` (CSUU Theorems 1 and 2)

Exercises the bipartite correlation SDP and Kronecker multiplicativity on the `2 × 2` identity
matrix, CSUU Theorem 1 on `CHSH ⊕ CHSH` and `CHSH^{⊕3}` (including the multi-bit answer parity game
`xorParityPow`), and CSUU Theorem 2 on `CHSH²` (`chsh.pow 2`).
-/

namespace CslibFrontierTests.XORGameParallelRepetition

open Cslib.PCP
open Cslib.PCP.TwoProverGame
open Matrix Real
open scoped Kronecker

example :
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    bilinearOpt I₂ = 2 ∧ bilinearOpt (I₂ ⊗ₖ I₂) = 4 := by
  intro I₂
  have hdual : sdpDualFeasible I₂ (fun _ => 1) (fun _ => 1) := by
    rw [sdpDualFeasible_iff_eval_nonneg]
    intro f g
    simp only [I₂, Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte,
      Fin.isValue, Fin.reduceEq, one_mul, zero_mul, add_zero, zero_add]
    nlinarith [sq_nonneg (f 0 - g 0), sq_nonneg (f 1 - g 1)]
  have hle : bilinearOpt I₂ ≤ 2 := by
    obtain ⟨u, v, hu, hv, hopt⟩ := exists_bilinearOpt_attained I₂
    have hbd := sdpPrimalObj_le_sdpDual hdual u v (fun i => (hu i).le) (fun j => (hv j).le)
    rw [hopt] at hbd
    simpa [Fin.sum_univ_two] using hbd
  have hge : 2 ≤ bilinearOpt I₂ := by
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he : ‖e‖ ≤ 1 := by simp [e]
    have hbd := sdpPrimalObj_le_bilinearOpt I₂ (fun _ => e) (fun _ => e)
      (fun _ => he) (fun _ => he)
    have hobj : sdpPrimalObj I₂ (fun _ => e) (fun _ => e) = 2 := by
      simp [sdpPrimalObj_eq, I₂, e, Fin.sum_univ_two]
      norm_num
    linarith
  have hI₂ : bilinearOpt I₂ = 2 := le_antisymm hle hge
  refine ⟨hI₂, ?_⟩
  rw [bilinearOpt_kronecker, hI₂]
  norm_num

example :
    (chsh.xorProd chsh).xorBias = 1 / 2 ∧
      (chsh.xorProd chsh).quantumValue = (chsh.xorProd chsh).value := by
  have hbias : (chsh.xorProd chsh).xorBias = 1 / 2 := by
    rw [xorBias_xorProd isStrictXORGame_chsh isStrictXORGame_chsh, xorBias_chsh]
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hq : (chsh.xorProd chsh).quantumValue = 3 / 4 := by
    rw [(isStrictXORGame_xorProd chsh chsh).quantumValue_eq_half_add_half_bias, hbias]
    norm_num
  exact ⟨hbias, hq.trans value_chsh_xorProd.symm⟩

example :
    (chsh.xorPow 3).xorBias = √2 / 4 ∧
      (chsh.xorParityPow 3).quantumValue = (4 + √2) / 8 := by
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hbias : (chsh.xorPow 3).xorBias = √2 / 4 := by
    rw [xorBias_xorPow isStrictXORGame_chsh 3, xorBias_chsh]
    calc (√2 / 2) ^ 3 = (√2 * √2) * √2 / 8 := by ring
      _ = √2 / 4 := by rw [hsq]; ring
  have hq : (chsh.xorParityPow 3).quantumValue = (4 + √2) / 8 := by
    rw [quantumValue_xorParityPow chsh 3,
      (isStrictXORGame_xorPow chsh 3).quantumValue_eq_half_add_half_bias, hbias]
    ring
  exact ⟨hbias, hq⟩

example :
    (chsh.pow 2).quantumValue = (3 + 2 * √2) / 8 ∧
      chsh.value ^ 2 < (chsh.pow 2).value ∧
      (chsh.pow 2).value < (chsh.pow 2).quantumValue := by
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hq_chsh : chsh.quantumValue = (2 + √2) / 4 := by
    rw [isStrictXORGame_chsh.quantumValue_eq_half_add_half_bias, xorBias_chsh]
    ring
  have hq2 : (chsh.pow 2).quantumValue = (3 + 2 * √2) / 8 := by
    rw [quantumValue_pow_of_isStrictXORGame isStrictXORGame_chsh 2, hq_chsh]
    calc ((2 + √2) / 4) ^ 2 = (4 + 4 * √2 + √2 * √2) / 16 := by ring
      _ = (3 + 2 * √2) / 8 := by rw [hsq]; ring
  exact ⟨hq2, value_chsh_sq_lt_value_pow_two, value_chsh_pow_two_lt_quantumValue⟩

end CslibFrontierTests.XORGameParallelRepetition
