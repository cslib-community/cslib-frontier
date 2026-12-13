/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Foundations.NumberTheory.AKS.Correctness
import CslibFrontier.Foundations.NumberTheory.AKS.Criterion

/-! Correctness of the AKS tests: a satisfiable instance of the order hypothesis and prime vs.
composite criterion boundary cases. -/

namespace CslibFrontierTests.AKSCorrectness

open Polynomial Cslib.AKS

/-- `31 ≡ 2 (mod 29)` has multiplicative order `28` modulo `29`. -/
theorem orderOf_thirtyOne : orderOf (31 : ZMod 29) = 28 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm hm0 => ?_⟩
  interval_cases m <;> decide

/-- `log₂² 31 < 25 < 28`, so `r = 29` satisfies the order hypothesis for `n = 31`. -/
theorem logb_sq_lt : Real.logb 2 (31 : ℕ) ^ 2 < orderOf ((31 : ℕ) : ZMod 29) := by
  have h31 : Real.logb 2 (31 : ℕ) < 5 := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)]
    norm_num
  have h0 : 0 ≤ Real.logb 2 (31 : ℕ) := Real.logb_nonneg one_lt_two (by norm_num)
  rw [show ((31 : ℕ) : ZMod 29) = 31 from rfl, orderOf_thirtyOne]
  push_cast at h31 h0 ⊢
  nlinarith

-- The hypotheses of `prime_of_passes` hold together: `31` passes for `r = 29`.
example : Passes 31 29 ∧ (Nat.Prime 31 ↔ Passes 31 29) :=
  ⟨passes_of_prime (by decide) 29, prime_iff_passes (by norm_num) logb_sq_lt⟩

-- The identity holds for the prime `7`, fails for the composite `4` with unit `1`, `4 ∤ C(4, 2)`,
-- the prime `7` passes the AKS tests for every `r`, and `8 = 2³` fails step 1.
example (r : ℕ) :
    (X + C (1 : ZMod 7)) ^ 7 = X ^ 7 + C 1 ∧
      (X + C (1 : ZMod 4)) ^ 4 ≠ X ^ 4 + C 1 ∧
      ¬ 4 ∣ Nat.choose 4 2 ∧
      Passes 7 r ∧
      ¬ Passes 8 3 :=
  ⟨add_pow_eq_of_prime (by decide) 1,
    fun h => absurd ((prime_iff_add_pow_eq (by norm_num) isUnit_one).mpr h) (by decide),
    not_dvd_choose_of_prime_dvd Nat.prime_two (by norm_num) (by norm_num),
    passes_of_prime (by decide) r,
    fun h => h.1 ⟨2, 3, by norm_num, by norm_num⟩⟩

end CslibFrontierTests.AKSCorrectness
