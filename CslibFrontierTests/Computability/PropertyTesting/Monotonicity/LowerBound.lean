/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PropertyTesting.Monotonicity.LowerBound

/-!
# Client tests for FLNRS monotonicity testing lower bounds

Concrete instantiations of `truncatedAntiDictator` distance from monotone, the `Ω(√n)` non-adaptive
`PCP.LocalTest` lower bound, and the `Ω(log n)` adaptive `RandomizedDecisionTree` lower bound.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.PropertyTesting.Monotonicity.LowerBound

open Cslib Cslib.BitString

-- Concrete distance witnesses at `n = 16` (`≥ 1 / 6`) and `n = 64` (`≥ 1 / 4`).
example (i : Fin 16) : (1 / 6 : ℝ) ≤ relDistMonotone (truncatedAntiDictator 16 i) :=
  one_div_six_le_relDistMonotone_truncatedAntiDictator le_rfl i

example (i : Fin 64) : (1 / 4 : ℝ) ≤ relDistMonotone (truncatedAntiDictator 64 i) :=
  one_div_four_le_relDistMonotone_truncatedAntiDictator le_rfl i

-- Boundary evaluation of `truncatedAntiDictator`: all-false is `false`, all-true is `true`.
example (i : Fin 16) :
    truncatedAntiDictator 16 i (fun _ => false) = false ∧
    truncatedAntiDictator 16 i (fun _ => true) = true := by
  have hsqrt : Nat.sqrt 16 = 4 := by
    have hge : 4 ≤ Nat.sqrt 16 := Nat.le_sqrt.2 (by decide)
    have hlt : Nat.sqrt 16 < 5 := Nat.sqrt_lt.2 (by decide)
    omega
  constructor <;> simp [truncatedAntiDictator, weight, hsqrt]

-- Concrete non-adaptive `Ω(√n)` lower bound at `n = 900` (`√900 = 30`, forcing `10 ≤ |Q|`).
example {R Q : Type*} [Fintype R] [Nonempty R] [Fintype Q]
    (T : PCP.LocalTest (BitString 900) R Q Bool)
    (hc : ∀ g, Monotone g → T.acceptProb g = 1)
    (hs : ∀ f, (1 / 6 : ℝ) ≤ relDistMonotone f → T.acceptProb f ≤ 1 / 3) :
    10 ≤ Fintype.card Q := by
  have h := flnrs_nonadaptive_localTest_one_third (by decide) T hc hs
  have hsqrt : Nat.sqrt 900 = 30 := by
    have hge : 30 ≤ Nat.sqrt 900 := Nat.le_sqrt.2 (by decide)
    have hlt : Nat.sqrt 900 < 31 := Nat.sqrt_lt.2 (by decide)
    omega
  rw [hsqrt] at h
  omega

-- Concrete adaptive `Ω(log n)` lower bound at `n = 576` (`√576 = 24`, forcing `3 ≤ μ.depth`).
example (μ : RandomizedDecisionTree (BitString 576) Bool)
    (hc : ∀ g, Monotone g → μ.errorProb (fun _ => true) g = 0)
    (hs : ∀ f, (1 / 6 : ℝ) ≤ relDistMonotone f → (2 / 3 : ℝ) ≤ μ.errorProb (fun _ => true) f) :
    3 ≤ μ.depth := by
  have h := (flnrs_adaptive_one_third (by decide) μ hc hs).1
  have hsqrt : Nat.sqrt 576 = 24 := by
    have hge : 24 ≤ Nat.sqrt 576 := Nat.le_sqrt.2 (by decide)
    have hlt : Nat.sqrt 576 < 25 := Nat.sqrt_lt.2 (by decide)
    omega
  rw [hsqrt] at h
  by_contra hlt
  have hpow : 2 ^ μ.depth ≤ 4 := Nat.pow_le_pow_right (by decide) (by omega : μ.depth ≤ 2)
  omega

end CslibFrontierTests.Computability.PropertyTesting.Monotonicity.LowerBound
