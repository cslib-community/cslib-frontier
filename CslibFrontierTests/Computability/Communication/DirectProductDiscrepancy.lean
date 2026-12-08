/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.DirectProductDiscrepancy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Computability.Communication.DirectProductDiscrepancy`

Concrete witnesses exercising `gamma2Dual`, Kronecker and `k`-fold tensor multiplicativity,
`discrepancy_xorPow_le_gamma2Dual_pow`, and the Strong Direct Product lower bound for `IP_n^k`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.Computability.Communication.DirectProductDiscrepancy

open Cslib Cslib.Communication BitString Probability
open scoped Kronecker

/-- Exact evaluation `gamma2Dual (I₂ ⊗ₖ I₂) = 4` and `gamma2Dual (tensorPow I₂ 3) = 8`. -/
example :
    gamma2Dual ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 4 ∧
    gamma2Dual (tensorPow (1 : Matrix (Fin 2) (Fin 2) ℝ) 3) = 8 := by
  have hI : gamma2Dual (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
    apply le_antisymm
    · refine (gamma2Dual_le_sum_abs _).trans_eq ?_
      simp [Fin.sum_univ_two]
      norm_num
    · have hF : HasFactorNorm 1 (Matrix.of fun (_ _ : Fin 2) => (1 : ℝ)) := by
        simpa using HasFactorNorm.const (X := Fin 2) (Y := Fin 2) (1 : ℝ)
      have h := abs_sum_mul_le_gamma2Dual (1 : Matrix (Fin 2) (Fin 2) ℝ) hF
      simp only [Matrix.of_apply, mul_one, Fin.sum_univ_two, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h
      linarith [show |(1 + 0 : ℝ) + (0 + 1)| = 2 by norm_num]
  refine ⟨?_, ?_⟩
  · rw [gamma2Dual_kronecker, hI]; norm_num
  · rw [gamma2Dual_tensorPow, hI]; norm_num

/-- Exact evaluation `gamma2Norm (tensorPow I₁ 3) = 1`. -/
example : gamma2Norm (tensorPow (1 : Matrix (Fin 1) (Fin 1) ℝ) 3) = 1 := by
  have hI : gamma2Norm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    apply le_antisymm
    · refine gamma2Norm_le ?_
      have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of fun _ _ => (1 : ℝ) := by
        ext i j; fin_cases i; fin_cases j; rfl
      rw [h1]
      simpa using HasFactorNorm.const (X := Fin 1) (Y := Fin 1) (1 : ℝ)
    · have h := abs_apply_le_gamma2Norm
        (exists_hasFactorNorm (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
      simpa using h
  rw [gamma2Norm_tensorPow, hI, one_pow]

/-- Concrete uniform `γ₂*` and 3-fold XOR discrepancy bounds for `IP_2`: `≤ 1 / 2` and `≤ 1 / 8`. -/
example :
    gamma2Dual (weightedSign (PMF.uniformOfFintype (BitString 2 × BitString 2))
        (fun x y => x ⬝ᵥ y)) ≤ 1 / 2 ∧
    discrepancy (pmfPow (PMF.uniformOfFintype (BitString 2 × BitString 2)) 3)
        (xorPow (fun x y : BitString 2 => x ⬝ᵥ y) 3) ≤ 1 / 8 := by
  have h2 : gamma2Dual (weightedSign (PMF.uniformOfFintype (BitString 2 × BitString 2))
      (fun x y => x ⬝ᵥ y)) ≤ 1 / 2 := by
    have h := gamma2Dual_weightedSign_uniform_dotProduct_le 2
    have hsqrt : Real.sqrt ((2 : ℝ) ^ 2) = 2 := Real.sqrt_sq (by norm_num)
    rwa [hsqrt] at h
  refine ⟨h2, ?_⟩
  have h3 := discrepancy_xorPow_le_gamma2Dual_pow
    (PMF.uniformOfFintype (BitString 2 × BitString 2)) (fun x y : BitString 2 => x ⬝ᵥ y) 3
  have hpow : gamma2Dual (weightedSign (PMF.uniformOfFintype (BitString 2 × BitString 2))
      (fun x y => x ⬝ᵥ y)) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (gamma2Dual_nonneg _) h2 3
  linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]

/-- Boundary checks for `xorSubsetPow`: empty, singleton, and two-element subset parities. -/
example :
    let f : Bool → Bool → Bool := fun a b => a && b
    xorSubsetPow f (∅ : Finset (Fin 2)) ![true, true] ![true, true] = false ∧
    xorSubsetPow f ({0} : Finset (Fin 2)) ![true, true] ![true, true] = true ∧
    xorSubsetPow f ({0, 1} : Finset (Fin 2)) ![true, true] ![true, true] = false := by
  decide

/-- Concrete Strong Direct Product lower bound for `IP_4^8`: communication depth `c ≥ 4`, together
with a concrete zero-cost public-coin upper bound witnessing `successProb_tuplePow_le_gamma2Dual`
on an explicit protocol. -/
example {c : ℕ}
    (hc : PublicCoin.ecomplexityFun (1 - 2 * (81 / 128 : ℝ) ^ (8 / 4))
      (tuplePow (fun a b : BitString 4 => a ⬝ᵥ b) 8) ≤ c) :
    4 ≤ c := by
  have h := PublicCoin.ecomplexityFun_tuplePow_dotProduct_lower_bound (n := 4) (k := 8) hc
  omega

/-- Concrete non-vacuous `PublicCoin.Solves.successProb_tuplePow_le_gamma2Dual` witness on a
zero-communication protocol for `IP_2^8`. -/
example :
    let μ : PublicCoin (Fin 8 → BitString 2) (Fin 8 → BitString 2) (BitString 8) :=
      PMF.pure (.output (fun _ => false))
    ∀ s : ℝ, μ.Solves (1 - s)
      (fun x y out => tuplePow (fun a b : BitString 2 => a ⬝ᵥ b) 8 x y = out) Set.univ Set.univ →
      s ≤ (81 / 128 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 3 := by
  intro μ s hsol
  have hdepth : μ.depth ≤ 0 := by
    simp [μ, PublicCoin.depth, PMF.maxCost_pure, Protocol.depth]
  have h := hsol.successProb_tuplePow_le_gamma2Dual hdepth
    (PMF.uniformOfFintype (BitString 2 × BitString 2))
  have h2 : gamma2Dual (weightedSign (PMF.uniformOfFintype (BitString 2 × BitString 2))
      (fun x y => x ⬝ᵥ y)) ≤ 1 / 2 := by
    have hg := gamma2Dual_weightedSign_uniform_dotProduct_le 2
    have hsqrt : Real.sqrt ((2 : ℝ) ^ 2) = 2 := Real.sqrt_sq (by norm_num)
    rwa [hsqrt] at hg
  have hpow : gamma2Dual (weightedSign (PMF.uniformOfFintype (BitString 2 × BitString 2))
      (fun x y => x ⬝ᵥ y)) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (gamma2Dual_nonneg _) h2 3
  change s ≤ (81 / 128 : ℝ) ^ 2 + (2 : ℝ) ^ 0 *
    gamma2Dual (weightedSign (PMF.uniformOfFintype (BitString 2 × BitString 2))
      (fun x y => x ⬝ᵥ y)) ^ 3 at h
  have h1 : (2 : ℝ) ^ 0 = 1 := by norm_num
  linarith

end CslibFrontierTests.Computability.Communication.DirectProductDiscrepancy
