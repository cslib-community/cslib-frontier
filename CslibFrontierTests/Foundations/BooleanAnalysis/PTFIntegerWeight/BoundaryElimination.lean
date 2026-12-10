/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.BoundaryElimination
import Mathlib.Tactic.NormNum

/-!
# Concrete Boundary Elimination Client Tests

Exercises `Cslib.BitString.exists_ptf_unitMargin_ge` at the tight lower boundary `d = 1, t = 2`
(`k = 4, n = 16`, `#S = 1`, bounds `1 / 2` real and `1 / 2` bit-basis) and at `d = 2, t = 3`
(`k = 8, n = 48`, `#S = 2`, bounds `2 ^ 126` real and `2 ^ 127` bit-basis), together with the
dummy-padded endpoint `Cslib.BitString.exists_ptf_all_n_unitMargin_ge` at the logarithmic rounding
boundary `d = 2, n = 79` (`31` dummy coordinates, `(79 - 16) / 4 = 15`, `t = Nat.log 2 15 = 3`,
`k = 8`, `48 ≤ 79`, `63 < 64`).
-/

namespace CslibFrontierTests.Foundations.BooleanAnalysis.PTFIntegerWeight.BoundaryElimination

open Cslib.BitString Finset

/-- Tight hypothesis boundary at `d = 1, t = 2` (`k = 4, n = 16`): `exists_ptf_unitMargin_ge`
witnesses a degree-`1` LTF `f` and singleton monomial `S` whose Fourier and bit-basis coefficients
satisfy `1 / 2 ≤ |fourierCoeff q S|` and `1 / 2 ≤ |(a S : ℝ)|` (forcing `a S ≠ 0`). -/
example :
    ∃ (f : (Fin 16 → Bool) → Bool) (S : Finset (Fin 16)),
      IsPTF 1 f ∧
      #S = 1 ∧
      (∀ q : (Fin 16 → Bool) → ℝ,
        IsUnitMarginPTF 1 f q →
        (1 / 2 : ℝ) ≤ |fourierCoeff q S|) ∧
      (∀ (a : Finset (Fin 16) → ℤ) (θ : ℤ),
        IsBitPTFRep 1 f a θ →
        (1 / 2 : ℝ) ≤ |(a S : ℝ)|) := by
  obtain ⟨f, S, hptf, hS, hum, hbit⟩ :=
    exists_ptf_unitMargin_ge (d := 1) (t := 2) le_rfl le_rfl
  have hnum : (((2 ^ 2 / 4 : ℕ) : ℝ) ^ (1 * (2 ^ 2) ^ 1) / (2 : ℝ) ^ 1) = (1 / 2 : ℝ) := by
    norm_num
  have hnum2 : (((2 ^ 2 / 4 : ℕ) : ℝ) ^ (1 * (2 ^ 2) ^ 1) / 2) = (1 / 2 : ℝ) := by
    norm_num
  refine ⟨f, S, hptf, hS, ?_, ?_⟩
  · intro q hq
    simpa only [hnum] using hum q hq
  · intro a θ hrep
    simpa only [hnum2] using hbit a θ hrep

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

/-- Padding boundary at `d = 2, n = 79` (`31` dummy coordinates): `(79 - 16) / 4 = 15` rounds down
to `t = Nat.log 2 15 = 3`, `k = 8`, exercising `48 ≤ 79` and the tight upper bound
`79 - 16 = 63 < 64 = 4 * 2 * 8` alongside the transferred real and bit-basis coefficient bounds. -/
example :
    ∃ (f : (Fin 79 → Bool) → Bool) (S : Finset (Fin 79)),
      IsPTF 2 f ∧
      #S = 2 ∧
      2 * 2 * 8 + 8 * 2 ≤ 79 ∧
      79 - 8 * 2 < 4 * 2 * 8 ∧
      (∀ q : (Fin 79 → Bool) → ℝ,
        IsUnitMarginPTF 2 f q →
        (2 : ℝ) ^ 126 ≤ |fourierCoeff q S|) ∧
      (∀ (a : Finset (Fin 79) → ℤ) (θ : ℤ),
        IsBitPTFRep 2 f a θ →
        (2 : ℝ) ^ 127 ≤ |(a S : ℝ)|) := by
  obtain ⟨f, S, hptf, hS, hle, hlt, -, hum, hbit⟩ :=
    exists_ptf_all_n_unitMargin_ge (d := 2) (n := 79) (by decide) (by decide)
  have ht : Nat.log 2 ((79 - 8 * 2) / (2 * 2)) = 3 := by decide
  have hk : 2 ^ Nat.log 2 ((79 - 8 * 2) / (2 * 2)) = 8 := by
    rw [ht]
    norm_num
  have hnum1 :
      (((2 ^ Nat.log 2 ((79 - 8 * 2) / (2 * 2)) / 4 : ℕ) : ℝ) ^
          (2 * (2 ^ Nat.log 2 ((79 - 8 * 2) / (2 * 2))) ^ 2) / (2 : ℝ) ^ 2) = (2 : ℝ) ^ 126 := by
    rw [ht]
    norm_num
  have hnum2 :
      (((2 ^ Nat.log 2 ((79 - 8 * 2) / (2 * 2)) / 4 : ℕ) : ℝ) ^
          (2 * (2 ^ Nat.log 2 ((79 - 8 * 2) / (2 * 2))) ^ 2) / 2) = (2 : ℝ) ^ 127 := by
    rw [ht]
    norm_num
  refine ⟨f, S, hptf, hS, hk ▸ hle, hk ▸ hlt, ?_, ?_⟩
  · intro q hq
    simpa only [hnum1] using hum q hq
  · intro a θ hrep
    simpa only [hnum2] using hbit a θ hrep

end CslibFrontierTests.Foundations.BooleanAnalysis.PTFIntegerWeight.BoundaryElimination
