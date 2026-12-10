/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.CompositeResiduosity
import CslibFrontier.Crypto.Computational.MillerRabin
import CslibFrontier.Crypto.Computational.ModulusGeneration
import CslibFrontier.Crypto.Computational.QuadraticResiduosity
import CslibFrontier.Crypto.Computational.RabinFactoring
import Mathlib.Tactic.NormNum.Prime

set_option linter.privateModule false

/-!
# Concrete and Boundary Tests for Rabin Factoring, Residuosity, and Miller–Rabin

Consolidates concrete evaluation and sharpness witnesses for `RabinFactoring`,
`CompositeResiduosity`, `QuadraticResiduosity`, `MillerRabin`, and `ModulusGeneration`:
1. Rabin squaring, CRT square roots, `qrEulerTest`, `dcrTotientTest`, and Jacobi symbols mod `15`.
2. Miller–Rabin deterministic `0` / `1` rejection, `t = 0` acceptance, exact `n = 9` (`4⁻¹` and
   `(4 ^ 2)⁻¹`), and `n = 15` strong-liar lower/upper bounds (`(2 / 15) ^ 2` vs `100⁻¹`), plus
   `randomPrime 0` and `genModulus 16` failure-bound check.
-/

namespace CslibFrontierTests.Crypto.RabinFactoring

open Cslib Cslib.Crypto
open scoped ENNReal

/-! ### 1. Rabin squaring, residuosity tests, and Jacobi symbols -/

example :
    rabinEval 21 2 = 4 ∧
    rabinEval 21 5 = 4 ∧
    rabinFactorPair (2 + 5) 21 = (7, 3) ∧
    crtSqrt (rabinEval 21 5) 3 7 ^ 2 % 21 = rabinEval 21 5 ∧
    qrEulerTest 21 4 3 7 = true ∧
    qrEulerTest 21 20 3 7 = false ∧
    dcrTotientTest 15 (2 ^ 15 % 225) 3 5 = true ∧
    dcrTotientTest 15 16 3 5 = false := by
  decide

example :
    letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    (ZMod.unitOfCoprime 4 (by decide) : (ZMod 15)ˣ) ∈ Subgroup.square (ZMod 15)ˣ ∧
    jacobiSymbol 3 5 (ZMod.unitOfCoprime 4 (by decide)) = 1 ∧
    jacobiSymbol 3 5 (ZMod.unitOfCoprime 2 (by decide)) = 1 ∧
    jacobiSym 2 15 = 1 := by
  let : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact ⟨Subgroup.mem_square.mpr ⟨ZMod.unitOfCoprime 2 (by decide), by decide⟩,
    by decide, by decide,
    (jacobiSymbol_eq_jacobiSym 3 5 (ZMod.unitOfCoprime 2 (by decide))).symm.trans (by decide)⟩

/-! ### 2. Miller–Rabin sharpness boundaries and random modulus generation -/

example :
    ProbComp.eval (randomPrime 0) = PMF.pure none ∧
    ProbComp.eval (millerRabinRound 0) true = 0 ∧
    ProbComp.eval (millerRabinTest 1 2) true = 0 ∧
    ProbComp.eval (millerRabinTest 9 0) true = 1 ∧
    ProbComp.eval (millerRabinRound 9) true = 4⁻¹ ∧
    ProbComp.eval (millerRabinTest 9 2) true = (4 ^ 2)⁻¹ ∧
    ¬ ProbComp.eval (millerRabinTest 9 2) true ≤ (32 : ℝ≥0∞)⁻¹ := by
  have h0 : ProbComp.eval (millerRabinRound 0) true = 0 := by
    rw [eval_millerRabinRound]
    simp [Complexity.MillerRabin.verifier]
  have h1 : ProbComp.eval (millerRabinRound 1) true = 0 := by
    rw [eval_millerRabinRound]
    simp [Complexity.MillerRabin.verifier]
  refine ⟨by simp [randomPrime], h0, ?_, ?_, eval_millerRabinRound_nine,
    eval_millerRabinTest_nine 2, fun hle => ?_⟩
  · rw [eval_millerRabinTest_true, h1]
    norm_num
  · simpa only [pow_zero, inv_one] using eval_millerRabinTest_nine 0
  · rw [eval_millerRabinTest_nine 2] at hle
    norm_num at hle

example :
    ((2 : ℝ≥0∞) / 15) ^ 2 ≤ ProbComp.eval (millerRabinTest 15 2) true ∧
    ProbComp.eval (millerRabinTest 15 2) true ≤ (4 ^ 2)⁻¹ ∧
    ¬ ProbComp.eval (millerRabinTest 15 2) true ≤ (100 : ℝ≥0∞)⁻¹ ∧
    (ProbComp.eval (genModulus 16)).toOuterMeasure {out | ¬ ∃ p q,
      out = some (p * q, p, q) ∧ p.Prime ∧ q.Prime ∧ 2 ^ (16 - 1) ≤ p ∧ p < 2 ^ 16 ∧
        2 ^ (16 - 1) ≤ q ∧ q < 2 ^ 16} ≤ 1538 * (2 ^ 16)⁻¹ := by
  have hlo : ((2 : ℝ≥0∞) / 15) ^ 2 ≤ ProbComp.eval (millerRabinTest 15 2) true :=
    eval_millerRabinTest_ge_two_div_pow (by decide) (by norm_num) 2
  have hhi : ProbComp.eval (millerRabinTest 15 2) true ≤ (4 ^ 2)⁻¹ :=
    eval_millerRabinTest_le_quarter_pow_of_not_prime (by norm_num) 2
  refine ⟨hlo, hhi, fun hle => ?_, (toOuterMeasure_genModulus_invalid_le_inv_two_pow
    (by norm_num)).trans_eq (by norm_num)⟩
  have h15 : (15⁻¹ : ℝ≥0∞) * 15 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have h100 : (100⁻¹ : ℝ≥0∞) * 100 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hbad : (2 : ℝ≥0∞) ^ 2 * 100 ≤ 15 ^ 2 := by
    calc (2 : ℝ≥0∞) ^ 2 * 100
        = ((2 : ℝ≥0∞) * 15⁻¹ * 15) ^ 2 * 100 := by rw [mul_assoc, h15, mul_one]
      _ = ((2 : ℝ≥0∞) / 15) ^ 2 * 15 ^ 2 * 100 := by rw [← div_eq_mul_inv, mul_pow]
      _ ≤ 100⁻¹ * 15 ^ 2 * 100 := by gcongr; exact hlo.trans hle
      _ = 15 ^ 2 := by rw [mul_right_comm, h100, one_mul]
  norm_num at hbad

end CslibFrontierTests.Crypto.RabinFactoring
