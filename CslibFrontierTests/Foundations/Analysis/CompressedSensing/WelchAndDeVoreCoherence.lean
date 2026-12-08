/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

-- upstream: local-only (tests)

import CslibFrontier.Foundations.Analysis.CompressedSensing.WelchAndDeVoreCoherence
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Foundations.Analysis.CompressedSensing.WelchAndDeVoreCoherence`

Concrete non-vacuous client witnesses exercising all 7 public theorems of
`CslibFrontier.Foundations.Analysis.CompressedSensing.WelchAndDeVoreCoherence`:
* Welch lower bound and ETF equality on the `3 × 4` regular-tetrahedron simplex frame
  (`simplexSensingMatrix 2`, `μ = 1/3 = √((4 - 3) / (3 * 3))`).
* Small-prime DeVore matrices at `(p = 2, r = 1)` (`4 × 4`, `μ = 1/2`), `(p = 3, r = 2)`
  (`9 × 27`, `μ = 2/3`), `(p = 5, r = 1)` (`25 × 25`, `μ = 1/5`, `s = 2` RIP `1/5` and exact
  NSP/OMP recovery since `2 * 2 * 1 = 4 < 6 = 5 + 1`), and underdetermined `(p = 7, r = 2, s = 2)`
  (`49 × 343`, `μ = 2/7`, RIP `2/7`, exact NSP and OMP recovery).
* Non-prime `p = 4` boundary witness for `devoreMatrix_hasUnitCols` showing primality is not
  required for unit column norms.
-/

namespace CslibFrontierTests.Foundations.Analysis.CompressedSensing.WelchAndDeVoreCoherence

open Cslib.CompressedSensing

/-! ### 1. Welch coherence lower bound and ETF equality on `simplexSensingMatrix 2` -/

/-- Concrete `3 × 4` regular-tetrahedron ETF (`simplexSensingMatrix 2`) attaining equality in
`welch_le_mutualCoherence` and satisfying `mutualCoherence_eq_welch_iff_etf`. -/
example :
    let A := simplexSensingMatrix 2
    Real.sqrt (((4 : ℝ) - 3) / ((3 : ℝ) * ((4 : ℝ) - 1))) ≤ mutualCoherence A ∧
      A * A.transpose = ((4 : ℝ) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      ∀ j k : Fin 4, j ≠ k →
        |colInner A j k| = Real.sqrt (((4 : ℝ) - 3) / ((3 : ℝ) * ((4 : ℝ) - 1))) := by
  dsimp only
  let A := simplexSensingMatrix 2
  obtain ⟨hunit, hμ, _, _, _⟩ := simplexSensingMatrix_sharp_failure (s := 2) (by decide)
  have hμ_val : mutualCoherence A = Real.sqrt (((4 : ℝ) - 3) / ((3 : ℝ) * ((4 : ℝ) - 1))) := by
    have h1 : (1 : ℝ) / (2 * ((2 : ℕ) : ℝ) - 1) = 1 / 3 := by norm_num
    have h2 : Real.sqrt (((4 : ℝ) - 3) / ((3 : ℝ) * ((4 : ℝ) - 1))) = 1 / 3 := by
      have : ((4 : ℝ) - 3) / ((3 : ℝ) * ((4 : ℝ) - 1)) = (1 / 3) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    exact (hμ.trans h1).trans h2.symm
  have h4 : ((2 * 2 : ℕ) : ℝ) = 4 := by norm_num
  have h3 : ((2 * 2 - 1 : ℕ) : ℝ) = 3 := by norm_num
  have hwelch : Real.sqrt (((4 : ℝ) - 3) / ((3 : ℝ) * ((4 : ℝ) - 1))) ≤ mutualCoherence A := by
    have h := welch_le_mutualCoherence hunit (by decide : 2 * 2 - 1 < 2 * 2)
    simpa only [h4, h3] using h
  have hetf := (mutualCoherence_eq_welch_iff_etf hunit (by decide : 2 * 2 - 1 < 2 * 2)).mp (by
    simpa only [h4, h3] using hμ_val)
  simpa only [h4, h3] using ⟨hwelch, hetf⟩

/-! ### 2. DeVore prime-field Reed–Solomon sensing matrix witnesses -/

/-- Small-prime witnesses at `p = 2` (`r = 1`), `p = 3` (`r = 2`), `p = 5` (`r = 1`, `s = 2` RIP
and exact NSP/OMP recovery), and composite `p = 4` unit-column check. -/
example :
    (devoreBinaryMatrix 5 1 0 0 = 0 ∨ devoreBinaryMatrix 5 1 0 0 = 1) ∧
      HasUnitCols (devoreMatrix 4 1) ∧
      HasUnitCols (devoreMatrix 5 1) ∧
      mutualCoherence (devoreMatrix 2 1) = (1 : ℝ) / 2 ∧
      mutualCoherence (devoreMatrix 3 2) = (2 : ℝ) / 3 ∧
      mutualCoherence (devoreMatrix 5 1) ≤ (1 : ℝ) / 5 ∧
      mutualCoherence (devoreMatrix 5 1) = (1 : ℝ) / 5 ∧
      HasRIP (devoreMatrix 5 1) 2 (((2 : ℝ) - 1) * 1 / 5) ∧
      HasNullSpaceProperty (devoreMatrix 5 1) 2 ∧
      ∀ x : Fin (5 ^ (1 + 1)) → ℝ, IsSparse 2 x →
        ompRun (devoreMatrix 5 1) ((devoreMatrix 5 1).mulVec x) 2 = x := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨hrip, hrec⟩ := devoreMatrix_rip_and_recovery 5 1 2
  obtain ⟨hnsp, homp⟩ := hrec (by decide)
  exact ⟨devoreBinaryMatrix_entry_zero_or_one 5 1 0 0,
    devoreMatrix_hasUnitCols 4 1 (by decide),
    devoreMatrix_hasUnitCols 5 1 (by decide),
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using
      devoreMatrix_mutualCoherence_eq 2 1 (by decide),
    by simpa only [Nat.cast_ofNat] using devoreMatrix_mutualCoherence_eq 3 2 (by decide),
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using devoreMatrix_mutualCoherence_le 5 1,
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using
      devoreMatrix_mutualCoherence_eq 5 1 (by decide),
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using hrip (by decide),
    hnsp, homp⟩

/-- Genuinely underdetermined (`49 × 343`, `m < N`) DeVore matrix witness at `(p = 7, r = 2, s = 2)`
with `μ = 2 / 7`, RIP `2 / 7`, `HasNullSpaceProperty`, and exact `ompRun` recovery
(`2 * 2 * 2 = 8 < 9 = 7 + 2`). -/
example :
    mutualCoherence (devoreMatrix 7 2) = (2 : ℝ) / 7 ∧
      HasRIP (devoreMatrix 7 2) 2 (((2 : ℝ) - 1) * 2 / 7) ∧
      HasNullSpaceProperty (devoreMatrix 7 2) 2 ∧
      ∀ x : Fin (7 ^ (2 + 1)) → ℝ, IsSparse 2 x →
        ompRun (devoreMatrix 7 2) ((devoreMatrix 7 2).mulVec x) 2 = x := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨hrip, hrec⟩ := devoreMatrix_rip_and_recovery 7 2 2
  obtain ⟨hnsp, homp⟩ := hrec (by decide)
  exact ⟨by simpa only [Nat.cast_ofNat] using devoreMatrix_mutualCoherence_eq 7 2 (by decide),
    by simpa only [Nat.cast_ofNat] using hrip (by decide),
    hnsp, homp⟩

end CslibFrontierTests.Foundations.Analysis.CompressedSensing.WelchAndDeVoreCoherence
