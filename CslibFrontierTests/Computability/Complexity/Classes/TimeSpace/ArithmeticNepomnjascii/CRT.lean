/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.ArithmeticNepomnjascii.CRT

/-!
# Tests and non-vacuity witnesses for `ArithmeticNepomnjascii.CRT`

Verifies concrete witnesses for `RandFairCoins`, `FairPrTISP_RAM` embeddings on `palindromeLang`,
`oddPrimesUpTo`, `oddPrimorial`, `crtCofactor`, `crtInv`, `crt_circle_identity`, `crtPrecBits`,
`inMidBand`, `inPosBand`, `crt_doubling_sign_recovery_iff`, and `crt_doubling_first_unique`.
-/

namespace CslibFrontierTests.ArithmeticNepomnjascii.CRT

open Cslib.WordRAM Cslib.Complexity Turing.MultiTapeTM

example :
    RandFairCoins 4 ([.halt ⟨0, by decide⟩] : Program .additive 1) 2
      (.halted 1 (Data.init [])) :=
  RandFairCoins.halted 4 2 _ 1 _

example : RandFairCoins 4 ([.halt ⟨0, by decide⟩] : Program .additive 1) 2 .faulted :=
  RandFairCoins.faulted 4 2 _

example : palindromeLang ∈ FairPrTISP_RAM .additive encBits id (fun _ => 1) :=
  RAMTISP_subset_FairPrTISP_RAM palindrome_mem_RAMTISP_additive_linear_const

example : palindromeLang ∈ PrTISP_RAM .additive encBits id (fun _ => 1) :=
  FairPrTISP_RAM_subset_PrTISP_RAM
    (RAMTISP_subset_FairPrTISP_RAM palindrome_mem_RAMTISP_additive_linear_const)

example : palindromeLang ∈ FairPrTISP_RAM .additive encBits (fun n => n + 1) (fun n => n + 1) :=
  FairPrTISP_RAM_mono (t₁ := id) (s₁ := fun _ => 1) (fun _ => Nat.le_succ _)
    (fun n => Nat.le_add_left 1 n)
    (RAMTISP_subset_FairPrTISP_RAM palindrome_mem_RAMTISP_additive_linear_const)

example : oddPrimesUpTo 7 = {3, 5, 7} := by decide
example : oddPrimorial 7 = 105 := by decide
example : 0 < oddPrimorial 0 := oddPrimorial_pos 0
example : 8 * 2 ^ 0 < oddPrimorial 8194 := eight_mul_two_pow_lt_oddPrimorial 0

example : crtCofactor {3, 5, 7} 3 = 35 := by decide
example : crtInv {3, 5, 7} 3 = 2 := by
  rw [crtInv_eq_pow_sub_two (by decide) (by decide)]
  decide
example : isPrimRoot 7 3 := by decide
example :
    ∃ K : ℤ,
      ∑ p ∈ ({3, 5} : Finset ℕ), (crtResidue {3, 5} 1 p : ℚ) / (p : ℚ) =
        (1 : ℚ) / ((∏ p ∈ ({3, 5} : Finset ℕ), p : ℕ) : ℚ) + (K : ℚ) :=
  crt_circle_identity (by decide) 1

example : crtPrecBits 1 = 6 := by decide
example : inPosBand 6 6 := by decide
example : inMidBand 6 6 := by decide
example : ¬inPosBand 6 4 := by decide

example :
    ∃ k ≤ 2 * 5,
      (∀ j < k,
        ¬inMidBand (crtPrecBits 5) (crtDoublingSum 5 (crtPrecBits 5) 1 j % 2 ^ crtPrecBits 5)) ∧
      inPosBand (crtPrecBits 5) (crtDoublingSum 5 (crtPrecBits 5) 1 k % 2 ^ crtPrecBits 5) :=
  (crt_doubling_sign_recovery_iff (by decide : 1 ≤ 5) (X := 1) (by decide)).mp (by decide)

example :
    ¬∃ k ≤ 2 * 5,
      (∀ j < k,
        ¬inMidBand (crtPrecBits 5)
          (crtDoublingSum 5 (crtPrecBits 5) (-1) j % 2 ^ crtPrecBits 5)) ∧
      inPosBand (crtPrecBits 5)
        (crtDoublingSum 5 (crtPrecBits 5) (-1) k % 2 ^ crtPrecBits 5) := by
  intro h
  have : (0 : ℤ) < -1 :=
    (crt_doubling_sign_recovery_iff (by decide : 1 ≤ 5) (X := -1) (by decide)).mpr h
  omega

example :
    ∀ {k₁ k₂},
      ((∀ j < k₁, ¬inMidBand 6 (crtDoublingSum 1 6 1 j % 2 ^ 6)) ∧
        inPosBand 6 (crtDoublingSum 1 6 1 k₁ % 2 ^ 6)) →
      ((∀ j < k₂, ¬inMidBand 6 (crtDoublingSum 1 6 1 j % 2 ^ 6)) ∧
        inPosBand 6 (crtDoublingSum 1 6 1 k₂ % 2 ^ 6)) →
      k₁ = k₂ :=
  fun h₁ h₂ => crt_doubling_first_unique h₁ h₂

end CslibFrontierTests.ArithmeticNepomnjascii.CRT
