/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.FactorizationNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Computability.Communication.FactorizationNorm`

Concrete witnesses exercising `IsGamma2Approx`, `gamma2Approx`, trace-norm duality,
`not_isApproxByDegree_nor`, and the explicit `IP_n`, Minsky–Papert `tribes`, and `DISJ_N`
`γ₂^α` lower bounds.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.Computability.Communication.FactorizationNorm

open Cslib Cslib.Communication BitString

/-- `γ₂^1` agrees with `γ₂` on `signMatrix ℝ (IP_1)`. -/
example :
    gamma2Approx 1 (signMatrix ℝ (fun x y : BitString 1 => x ⬝ᵥ y)) =
      gamma2Norm (signMatrix ℝ (fun x y : BitString 1 => x ⬝ᵥ y)) :=
  gamma2Approx_one_eq_gamma2Norm fun x y => by
    rw [signMatrix_apply_eq_signVal]; cases x ⬝ᵥ y <;> norm_num [signVal]

/-- Unweighted trace-norm upper bound by `γ₂` on `2 × 2` identity matrix. -/
example :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).traceNorm ≤
      gamma2Norm (1 : Matrix (Fin 2) (Fin 2) ℝ) * 2 := by
  have h := traceNorm_le_gamma2Norm_mul_sqrt_card (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hsqrt : Real.sqrt ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ)) = 2 := by
    rw [Real.sqrt_mul_self (Nat.cast_nonneg _), Fintype.card_fin, Nat.cast_ofNat]
  rwa [hsqrt] at h

/-- Concrete `γ₂^3` lower bound for `IP_2`: `2 ≤ γ₂^3(IP_2)`. -/
example :
    (2 : ℝ) ≤ gamma2Approx 3 (signMatrix ℝ (fun x y : BitString 2 => x ⬝ᵥ y)) := by
  have h := sqrt_two_pow_le_gamma2Approx_dotProduct 2 (by norm_num : (1 : ℝ) ≤ 3)
  have hsqrt : Real.sqrt ((2 : ℝ) ^ 2) = 2 := Real.sqrt_sq (by norm_num)
  rwa [hsqrt] at h

/-- Concrete Minsky–Papert `AC⁰` tribes lifting bound (`m = 2`, `α = 3`, strictly `> 1`):
`2 ≤ γ₂^3(patternFun ... tribes)`. -/
example :
    (2 : ℝ) ≤
      gamma2Approx 3
        (signMatrix ℝ (patternFun (2 * (4 * 2 ^ 2)) 4 (BitString.tribes (4 * 2 ^ 2) 2))) := by
  have h := gamma2Approx_patternFun_tribes_ge (m := 2) (by decide) (by norm_num : (1 : ℝ) ≤ 3)
  linarith

/-- Concrete Nisan–Szegedy `NOR_4` approximate-degree witness (`d = 1`, `ε = 1 / 3`). -/
example :
    ¬ IsApproxByDegree 1 (1 / 3 : ℝ)
        (fun z : BitString 4 => decide (∀ i : Fin 4, z i = false)) :=
  not_isApproxByDegree_nor (by norm_num) (by norm_num)

/-- Concrete non-trivial `γ₂^3` lower bound for Set Disjointness at `N = 320` (strictly `> 1`):
`2 ≤ γ₂^3(DISJ_320)`. -/
example :
    (2 : ℝ) ≤
      gamma2Approx 3 (signMatrix ℝ (disjointness : BitString 320 → BitString 320 → Bool)) := by
  have h := gamma2Approx_three_disjointness_ge 320
  have hsqrt : Nat.sqrt (320 / 80) = 2 := by
    rw [show 320 / 80 = 2 * 2 by norm_num, Nat.sqrt_eq]
  rw [hsqrt] at h
  norm_num at h
  exact h

end CslibFrontierTests.Computability.Communication.FactorizationNorm
