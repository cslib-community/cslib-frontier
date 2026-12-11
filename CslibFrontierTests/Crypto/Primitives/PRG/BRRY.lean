/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.PRG.BRRY

/-!
# Tests for the BRRY pseudorandom generator for regular ROBPs

Non-vacuity witnesses for `IsRegularReadOnceTest` (including a non-permutation regular ROBP) and
for `brryGenerator` in the expanding regime (`seedLen < 2 ^ k`, error `1 / 4 < 1`).
-/

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Crypto.PRG Cslib.Crypto.PRG.BRRY
open scoped NNReal

/-! ### Non-vacuity of `IsRegularReadOnceTest` on a non-permutation regular ROBP -/

private example :
    ∃ P : ReadOnceProgram 1 (Fin 2) Bool,
      P.IsRegular ∧ ¬ P.IsPermutation ∧
        IsRegularReadOnceTest 2 (fun x : BitString 1 => PMF.pure (P.eval x)) := by
  let P : ReadOnceProgram 1 (Fin 2) Bool :=
    ⟨0, fun _ _ b => if b then 1 else 0, fun s => s == 1⟩
  have hreg : P.IsRegular := fun t v => by fin_cases t; fin_cases v <;> decide
  refine ⟨P, hreg, fun h => ?_, P, hreg, rfl⟩
  have : (0 : Fin 2) = 1 := (h 0 false).1 rfl
  exact absurd this (by decide)

/-! ### Expanding-regime non-vacuity witness for `brryGenerator` -/

private example :
    (brryGenerator 11 (brryParam 11 5 2)).IsExpanding ∧
      (brryGenerator 11 (brryParam 11 5 2)).Secure (IsRegularReadOnceTest 5) ((2 ^ 2)⁻¹) := by
  refine ⟨?_, secure_brryGenerator_regular_of_brryParam 11 5 2⟩
  rw [Generator.IsExpanding, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fin]
  refine Nat.pow_lt_pow_right one_lt_two ?_
  have hle := seedLen_brryParam_le 11 5 2
  have hlt : 1 + 11 * (8 * 2 + 24 * Nat.clog 2 6 + 14 * Nat.clog 2 13 + 10) < 2 ^ 11 := by
    have h6 : Nat.clog 2 6 = 3 := by decide
    have h13 : Nat.clog 2 13 = 4 := by decide
    omega
  exact hle.trans_lt hlt
