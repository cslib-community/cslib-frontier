/-
Copyright (c) 2026 Dan Borkhus, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.MCSP.SharpMagnification.AsymptoticMagnification
import Mathlib.Tactic.NormNum

/-!
# Executable and Non-Vacuity Tests for CLY22 Asymptotic Magnification (Theorems 4.1 & 4.5)

Tests the asymptotic hardness magnification constructions closing #14011:

1. Kernel (`decide`) executable checks for `clyPaddedLen`, `clyDecodeTuple`, and
   `clyObstructionDecider`.
2. Concrete parameter checks for `nthRoot_five_clyPaddedLen`,
   `two_pow_mul_nthRoot_clyPaddedLen_le`, `lt_two_pow_of_clyPaddedLen_eq`,
   `three_mul_exp_neg_three_le`, and `three_mul_exp_neg_four_le`.
3. Non-vacuity witness showing that the sparsity schedule
   `s n := (Nat.log 2 n) ^ 2 / (81920 * 1280 * Nat.log 2 (Nat.log 2 n))` eventually inhabits
   both the Theorem 4.1 (`61440 * s n ≤ clyPolylogMaxOutputLength n`) and Theorem 4.5
   (`81920 * s n ≤ clyPolylogMaxOutputLength n`) parameter regimes.
-/

namespace Cslib.MCSP.SharpMagnification.Tests

open Cslib.BitString Cslib.MCSP.SharpMagnification Turing.MultiTapeTM

section ExecutableChecks

/-- `clyPaddedLen 1 (2 ^ 16)` equals `8 ^ 5 = 32768`. -/
example : clyPaddedLen 1 (2 ^ 16) = 32768 := by decide

/-- `clyDecodeTuple` recovers a concrete `(n, ℓ, v, h)` tuple from its framed bit string. -/
example :
    clyDecodeTuple
        (delimit (clyHeader 42 7 [true, false, true] ++ [false, true]) ++ [false, false]) =
      ((42, 7), ([true, false, true], [false, true])) := by decide

/-- `clyObstructionDecider` accepts a concrete framed hash image of a `true`-labeled pair, rejects
a mismatched hash image, and rejects out-of-bounds `n > N_ub`. -/
example :
    let pairs : ℕ → List (List Bool × Bool) := fun _ =>
      [([true, false, true, false], true), ([false, false, false, false], false)]
    let v : List Bool := [false, true]
    let hHit := clyFinalHashEval 4 2 v [true, false, true, false]
    let hMiss := true :: hHit
    let wHit := delimit (clyHeader 4 2 v ++ hHit) ++ [false]
    let wMiss := delimit (clyHeader 4 2 v ++ hMiss) ++ [false]
    clyObstructionDecider pairs (fun _ => 4) wHit = true ∧
      clyObstructionDecider pairs (fun _ => 4) wMiss = false ∧
      clyObstructionDecider pairs (fun _ => 3) wHit = false := by
  intro pairs v hHit hMiss wHit wMiss
  have hne : hHit ≠ hMiss := fun h => by
    have := congrArg List.length h
    simp [hMiss] at this
  refine ⟨?_, ?_, ?_⟩
  · simp [clyObstructionDecider, wHit, clyDecodeTuple_delimit, pairs, hHit]
  · simp [clyObstructionDecider, wMiss, clyDecodeTuple_delimit, pairs, hHit, hne]
  · simp [clyObstructionDecider, wHit, clyDecodeTuple_delimit]

end ExecutableChecks

section ParameterAndNonVacuityChecks

/-- Concrete check of `nthRoot_five_clyPaddedLen`, `two_pow_mul_nthRoot_clyPaddedLen_le`, and
`lt_two_pow_of_clyPaddedLen_eq` at `c = 2`, `n = 2 ^ 32`. -/
example :
    Nat.nthRoot 5 (clyPaddedLen 2 (2 ^ 32)) = 8 ∧
    2 ^ (2 * Nat.nthRoot 5 (clyPaddedLen 2 (2 ^ 32))) ≤ Nat.sqrt (2 ^ 32) ∧
    2 ^ 32 < 2 ^ (2 * 2 * (Nat.nthRoot 5 (clyPaddedLen 2 (2 ^ 32)) + 1)) := by
  refine ⟨?_, two_pow_mul_nthRoot_clyPaddedLen_le (by decide),
    lt_two_pow_of_clyPaddedLen_eq (by decide) rfl⟩
  rw [nthRoot_five_clyPaddedLen]
  decide

/-- Concrete check of the exponential error bounds at `s = 1`. -/
example :
    3 * Real.exp (-((61440 * 1 : ℕ) : ℝ) / 20480) ≤ (1 : ℝ) / 4 ∧
    3 * Real.exp (-((81920 * 1 : ℕ) : ℝ) / 20480) ≤ (1 : ℝ) / 8 := by
  have h1 := three_mul_exp_neg_three_le (s := 1) le_rfl
  have h2 := three_mul_exp_neg_four_le (s := 1) le_rfl
  norm_num at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-- Non-vacuity of the asymptotic sparsity schedule for Theorems 4.1 and 4.5:
`s n := clyPolylogMaxOutputLength n / 81920` eventually satisfies `1 ≤ s n`,
`61440 * s n ≤ clyPolylogMaxOutputLength n`, and `81920 * s n ≤ clyPolylogMaxOutputLength n`. -/
example :
    let s : ℕ → ℕ := fun n => clyPolylogMaxOutputLength n / 81920
    ∀ᶠ n in Filter.atTop,
      1 ≤ s n ∧
      61440 * s n ≤ clyPolylogMaxOutputLength n ∧
      81920 * s n ≤ clyPolylogMaxOutputLength n := by
  intro s
  have hpow : ∀ᶠ L in Filter.atTop, 81920 * 1280 * L ≤ L ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop (81920 * 1280)] with L hL
    have : (81920 * 1280) * L ≤ L * L := Nat.mul_le_mul_right L hL
    simpa [sq, mul_assoc] using this
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hpow
  filter_upwards [Filter.eventually_ge_atTop (2 ^ max L₀ 16)] with n hn
  have hL : max L₀ 16 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have hL16 : 16 ≤ Nat.log 2 n := (le_max_right _ _).trans hL
  have hLL_pos : 0 < Nat.log 2 (Nat.log 2 n) := Nat.log_pos (by decide) (by omega)
  have hLL_le : Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n := Nat.log_le_self 2 _
  have hmax_ge : 81920 ≤ clyPolylogMaxOutputLength n := by
    unfold clyPolylogMaxOutputLength
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    have h1 := hL₀ (Nat.log 2 n) ((le_max_left _ _).trans hL)
    have h2 : 81920 * (1280 * Nat.log 2 (Nat.log 2 n)) ≤ 81920 * 1280 * Nat.log 2 n := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_left _ hLL_le
    exact h2.trans h1
  have hs1 : 1 ≤ s n := Nat.div_pos hmax_ge (by decide)
  have h81920 : 81920 * s n ≤ clyPolylogMaxOutputLength n := Nat.mul_div_le _ _
  exact ⟨hs1, by omega, h81920⟩

end ParameterAndNonVacuityChecks

end Cslib.MCSP.SharpMagnification.Tests
