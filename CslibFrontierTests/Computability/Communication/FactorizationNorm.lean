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

Concrete witnesses exercising the strictly `> 1` quantitative `γ₂^3` lower bounds for `IP_2`,
Minsky–Papert `tribes`, and `DISJ_320`, plus the negative Nisan–Szegedy approximate-degree witness
`¬ IsApproxByDegree 1 (1 / 3) nor`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Communication.FactorizationNorm

open Cslib Cslib.Communication BitString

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
  have h := gamma2Approx_patternFun_tribes_ge 2 (by norm_num : (1 : ℝ) ≤ 3)
  linarith

/-- Concrete Nisan–Szegedy `NOR_4` approximate-degree witness (`d = 1`, `ε = 1 / 3`). -/
example :
    ¬ IsApproxByDegree 1 (1 / 3 : ℝ)
        (fun z : BitString 4 => decide (∀ i : Fin 4, z i = false)) :=
  not_isApproxByDegree_nor (by norm_num)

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
