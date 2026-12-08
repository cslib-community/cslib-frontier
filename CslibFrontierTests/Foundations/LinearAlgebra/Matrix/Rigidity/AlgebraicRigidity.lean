/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.AlgebraicRigidity
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.NormNum

/-!
# Tests for Algebraic and Transcendental Matrix Rigidity

Concrete witnesses exercising `Cslib.linearIndependent_prod_sqrt_primes`, `Matrix.sqrtPrimeMatrix`,
`Matrix.le_rigidity_sqrtPrimeMatrix` over `ℝ` and `ℂ`, and
`Cslib.Circuits.mul_log_log_lt_size_sqrtPrimeMatrix`.
-/

open Matrix

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.Rigidity.AlgebraicRigidity

/-- Concrete entry check on `Matrix.sqrtPrimeMatrix ℝ 2`: row-major square roots of the first
primes `2, 3, 5`. -/
example :
    sqrtPrimeMatrix ℝ 2 0 0 = Real.sqrt 2 ∧
    sqrtPrimeMatrix ℝ 2 0 1 = Real.sqrt 3 ∧
    sqrtPrimeMatrix ℝ 2 1 0 = Real.sqrt 5 := by
  simp only [sqrtPrimeMatrix_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Fin.val_zero, Fin.val_one, zero_mul, one_mul, zero_add, add_zero]
  exact ⟨by rw [Nat.nth_prime_zero_eq_two]; norm_num,
    by rw [Nat.nth_prime_one_eq_three]; norm_num,
    by rw [Nat.nth_prime_two_eq_five]; norm_num⟩

/-- Non-trivial positive Lokam rigidity lower bound at rank `r = 1` over both `ℝ` and `ℂ`:
`17 ^ 2 - 16 * 17 * 1 = 17 ≤ (sqrtPrimeMatrix K 17).rigidity 1`. -/
example :
    (17 : ℕ) ≤ (sqrtPrimeMatrix ℝ 17).rigidity 1 ∧
    (17 : ℕ) ≤ (sqrtPrimeMatrix ℂ 17).rigidity 1 :=
  ⟨le_rigidity_sqrtPrimeMatrix ℝ 17 1, le_rigidity_sqrtPrimeMatrix ℂ 17 1⟩

/-- Concrete non-trivial consequence of Besicovitch's theorem
(`linearIndependent_prod_sqrt_primes`): `√2 + √3 ≠ √6` in `ℝ`. -/
example : Real.sqrt 2 + Real.sqrt 3 ≠ Real.sqrt 6 := by
  intro heq
  let p : Fin 2 → ℕ := ![2, 3]
  have hp : ∀ i, Nat.Prime (p i) := by
    intro i
    fin_cases i
    · exact Nat.prime_two
    · exact Nat.prime_three
  have hinj : Function.Injective p := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [p] at h ⊢
  have hli := Cslib.linearIndependent_prod_sqrt_primes hp hinj
  let c : Finset (Fin 2) → ℚ := fun T =>
    if T = {0} then 1 else if T = {1} then 1 else if T = Finset.univ then -1 else 0
  have hsum : ∑ T : Finset (Fin 2), c T • ∏ i ∈ T, Real.sqrt (p i) = 0 := by
    have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    have hparts : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by
      decide
    rw [hparts, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hc0 : c ∅ = 0 := by decide
    have hc1 : c {0} = 1 := by decide
    have hc2 : c {1} = 1 := by decide
    have hc3 : c Finset.univ = -1 := by decide
    rw [hc0, hc1, hc2, hc3]
    simp only [Rat.smul_def, Rat.cast_zero, Rat.cast_one, Rat.cast_neg, zero_mul, one_mul,
      neg_one_mul, zero_add, Fin.prod_univ_two, Finset.prod_singleton, p, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.cast_ofNat, h6]
    rw [← add_assoc, heq, add_neg_cancel]
  have h0 := linearIndependent_iff'.mp hli Finset.univ c hsum {0} (Finset.mem_univ _)
  simp [c] at h0

/-- Concrete instantiation of Valiant–Lokam's `Ω(n log log n)` affine-circuit lower bound
(`Cslib.Circuits.mul_log_log_lt_size_sqrtPrimeMatrix`) at `n = 65536, C = 1`: every fan-in-`2`
affine circuit of depth `≤ 16` computing `sqrtPrimeMatrix ℝ 65536` has size at least `1707`. -/
example (c : Cslib.Circuits.Circuit (Cslib.Circuits.affineSignature ℝ) 65536 65536)
    (hc : c.Computes (Cslib.Circuits.affineInterpretation ℝ) ((sqrtPrimeMatrix ℝ 65536) *ᵥ ·))
    (hfan : c.FanInAtMost 2) (hdepth : c.depth ≤ 16) : 1707 ≤ c.size := by
  have hlog16 : Nat.log 2 65536 = 16 := by decide
  have hlog4 : Nat.log 2 16 = 4 := by decide
  have hlog2 : Nat.log 2 4 = 2 := by decide
  have h := Cslib.Circuits.mul_log_log_lt_size_sqrtPrimeMatrix ℝ
    (n := 65536) (C := 1) (by omega) le_rfl hc hfan (by simpa [hlog16] using hdepth)
  rw [hlog16, hlog4, mul_one, hlog2] at h
  omega

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.Rigidity.AlgebraicRigidity
