/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.SearchBarrier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Tests for `Oracle.BQP.SearchBarrier`

Concrete witnesses exercising `sum_sq_languageAcceptProb_plant_sub_le` on a 0-query uniform oracle
circuit family, positive/negative witnesses for `unaryLengthLanguage`, and a concrete non-vacuous
parameter check in the BBBV regime `144 * T ^ 2 < 2 ^ n`.
-/

namespace CslibFrontierTests.OracleBQPSearchBarrier

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

-- On a 0-query family, `sum_sq_languageAcceptProb_plant_sub_le` forces every single-word
-- perturbation `(p_y - p_∅)²` to vanish identically.
example (A₀ : Set (List Bool)) (x : List Bool) (y : Fin 2 → Bool) :
    let zeroQueryFamily : UniformOracleCircuitFamily :=
      { description := fun n ℓ =>
          { width := 2 * n + 1 + ℓ
            queryWidth := 0
            responseWidth := 0
            quantumInputWidth := 0
            outputWidth := 0
            instructions := [] }
        computableInPolyTime_description := by
          open scoped OracleInputSize OracleCircuitDescription in
          have _ : ComputableInPolyTime (fun _ : OracleInputSize => ([] : OracleCircuit))
              encOracleInputSize (encList encOracleGateCode) := .const []
          fun_prop
        wellFormed := fun _ _ => ⟨le_rfl, Nat.zero_le _, Nat.zero_le _, fun _ h => by simp at h⟩ }
    zeroQueryFamily.languageAcceptProb (insert (List.ofFn y) A₀) x =
      zeroQueryFamily.languageAcceptProb A₀ x := by
  intro zeroQueryFamily
  have hsum := sum_sq_languageAcceptProb_plant_sub_le zeroQueryFamily A₀ 2 x
  have hq0 : (zeroQueryFamily.description 0 x.length).instructions.queryCount = 0 := rfl
  rw [hq0, Nat.cast_zero, zero_pow two_ne_zero, mul_zero] at hsum
  have hle : (zeroQueryFamily.languageAcceptProb (insert (List.ofFn y) A₀) x -
      zeroQueryFamily.languageAcceptProb A₀ x) ^ 2 ≤ 0 :=
    (Finset.single_le_sum
      (f := fun y : Fin 2 → Bool =>
        (zeroQueryFamily.languageAcceptProb (insert (List.ofFn y) A₀) x -
          zeroQueryFamily.languageAcceptProb A₀ x) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ y)).trans hsum
  have h0 : (zeroQueryFamily.languageAcceptProb (insert (List.ofFn y) A₀) x -
      zeroQueryFamily.languageAcceptProb A₀ x) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)

-- Concrete positive/negative witnesses for `unaryLengthLanguage` and non-vacuous BBBV threshold
-- at `T = 1, n = 8` (`144 * 1^2 < 2^8`).
example :
    [true, true] ∈ unaryLengthLanguage {[false, true]} ∧
    [true, true] ∉ unaryLengthLanguage {[true]} ∧
    144 * 1 ^ 2 < 2 ^ 8 := by
  refine ⟨⟨fun b hb => by simpa using hb, [false, true], rfl, rfl⟩, ?_, by decide⟩
  rintro ⟨-, w, hw, hlen⟩
  rw [Set.mem_singleton_iff.mp hw] at hlen
  exact absurd hlen (by decide)

end CslibFrontierTests.OracleBQPSearchBarrier
