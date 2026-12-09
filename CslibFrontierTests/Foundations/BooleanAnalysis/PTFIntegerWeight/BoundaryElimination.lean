/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.BoundaryElimination
import Mathlib.Tactic.NormNum

/-!
# Concrete Boundary Elimination Client Tests

Exercises `Cslib.BitString.exists_ptf_unitMargin_ge` and
`Cslib.BitString.exists_ptf_all_n_unitMargin_ge` at `d = 2, t = 3` (`k = 8, n = 48`), verifying that
the witness monomial `S` (`#S = 2`) attains real coefficient bound `2 ^ 126` under any unit-margin
Fourier PTF and integer coefficient bound `2 ^ 127` under any integer-weight bit-basis PTF.
-/

namespace CslibFrontierTests.Foundations.BooleanAnalysis.PTFIntegerWeight.BoundaryElimination

open Cslib.BitString Finset

/-- At `d = 2, t = 3` (`k = 8, n = 48`), `exists_ptf_unitMargin_ge` witnesses a degree-`2` PTF `f`
and size-`2` monomial `S` whose Fourier coefficient is at least `2 ^ 126` (`2 ^ 127` in bits). -/
example :
    ∃ (f : (Fin 48 → Bool) → Bool) (S : Finset (Fin 48)),
      IsPTF 2 f ∧
      #S = 2 ∧
      (∀ q : (Fin 48 → Bool) → ℝ,
        IsUnitMarginPTF 2 f q →
        (2 : ℝ) ^ 126 ≤ |fourierCoeff q S|) ∧
      (∀ (a : Finset (Fin 48) → ℤ) (θ : ℤ),
        IsBitPTFRep 2 f a θ →
        (2 : ℝ) ^ 127 ≤ |(a S : ℝ)|) := by
  obtain ⟨f, S, hptf, hS, hum, hbit⟩ :=
    exists_ptf_unitMargin_ge (d := 2) (t := 3) (by decide) (by decide)
  have hnum1 :
      (((2 ^ 3 / 4 : ℕ) : ℝ) ^ (2 * (2 ^ 3) ^ 2) / (2 : ℝ) ^ 2) = (2 : ℝ) ^ 126 := by
    norm_num
  have hnum2 :
      (((2 ^ 3 / 4 : ℕ) : ℝ) ^ (2 * (2 ^ 3) ^ 2) / 2) = (2 : ℝ) ^ 127 := by
    norm_num
  refine ⟨f, S, hptf, hS, ?_, ?_⟩
  · intro q hq
    simpa only [hnum1] using hum q hq
  · intro a θ hrep
    simpa only [hnum2] using hbit a θ hrep

/-- Padding boundary at `d = 2, n = 48` (`24 * 2 ≤ 48`): `t = Nat.log 2 ((48 - 16) / 4) = 3`,
`k = 8`, matching `exists_ptf_unitMargin_ge`. -/
example :
    ∃ (f : (Fin 48 → Bool) → Bool) (S : Finset (Fin 48)),
      IsPTF 2 f ∧
      #S = 2 ∧
      (∀ q : (Fin 48 → Bool) → ℝ,
        IsUnitMarginPTF 2 f q →
        (2 : ℝ) ^ 126 ≤ |fourierCoeff q S|) ∧
      (∀ (a : Finset (Fin 48) → ℤ) (θ : ℤ),
        IsBitPTFRep 2 f a θ →
        (2 : ℝ) ^ 127 ≤ |(a S : ℝ)|) := by
  obtain ⟨f, S, hptf, hS, -, -, -, hum, hbit⟩ :=
    exists_ptf_all_n_unitMargin_ge (d := 2) (n := 48) (by decide) (by decide)
  have ht : Nat.log 2 ((48 - 8 * 2) / (2 * 2)) = 3 := by decide
  have hnum1 :
      (((2 ^ Nat.log 2 ((48 - 8 * 2) / (2 * 2)) / 4 : ℕ) : ℝ) ^
          (2 * (2 ^ Nat.log 2 ((48 - 8 * 2) / (2 * 2))) ^ 2) / (2 : ℝ) ^ 2) = (2 : ℝ) ^ 126 := by
    rw [ht]; norm_num
  have hnum2 :
      (((2 ^ Nat.log 2 ((48 - 8 * 2) / (2 * 2)) / 4 : ℕ) : ℝ) ^
          (2 * (2 ^ Nat.log 2 ((48 - 8 * 2) / (2 * 2))) ^ 2) / 2) = (2 : ℝ) ^ 127 := by
    rw [ht]; norm_num
  refine ⟨f, S, hptf, hS, ?_, ?_⟩
  · intro q hq
    simpa only [hnum1] using hum q hq
  · intro a θ hrep
    simpa only [hnum2] using hbit a θ hrep

end CslibFrontierTests.Foundations.BooleanAnalysis.PTFIntegerWeight.BoundaryElimination
