/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

import CslibFrontier.Computability.Circuit.Boolean.Formula.AndreevCubic

/-! Clients, non-vacuity checks, and axiom audits for Håstad's `p²` De Morgan formula shrinkage
theorem and the upgraded `n ^ (3 - o(1))` Andreev formula lower bound. -/

namespace CslibFrontierTests.FormulaHastadShrinkage

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Formula
open Cslib.Circuits.Formula.Hastad

-- Random restriction hitting probability for an `m`-bit parity block at `p = 1 / 4`.
example :
    rpProb (1 / 4 : ℝ)
        (Finset.univ.filter fun ρ : PartialAssignment (Fin 4) => ∀ i : Fin 4, ρ i ≠ none) =
      (3 / 4 : ℝ) ^ 4 := by
  have h := rpProb_block_empty_eq (1 / 4 : ℝ) (Finset.univ : Finset (Fin 4))
  simp only [Finset.mem_univ, true_implies, Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  norm_num

-- Håstad's shrinkage instantiated for a single input variable at `p = 1 / 5`.
example :
    rpExpect (1 / 5 : ℝ)
        (fun ρ => (formulaSize ((Formula.input (0 : Fin 2) :
          Formula signature 2).eval interpretation ∘ ρ.fill) : ℝ)) ≤
      3750 * (1 / 5 : ℝ) ^ 2 * 1 * Real.logb 2 5 * Real.sqrt (Real.logb 2 5) +
        2 * (1 / 5 : ℝ) * Real.sqrt 1 := by
  have h := expected_formulaSize_restrict_le_of_le_one_fifth (by norm_num : (0 : ℝ) < 1 / 5)
    (le_rfl) (Formula.input (0 : Fin 2) : Formula signature 2)
  simpa [Formula.leafSize] using h

-- Andreev's explicit cubic lower bound up to polylogarithmic factors at `m = 2 ^ b / b`.
example :
    ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ b ≥ B,
      let N : ℝ := ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ)
      c * N ^ 3 / ((Real.logb 2 N) ^ (9 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 2) ≤
        (formulaSize (andreev b (2 ^ b / b)) : ℝ) :=
  pow_three_le_formulaSize_andreev_cubic

-- Andreev's `n ^ (3 - ε)` formula lower bound instantiated for `ε = 1 / 2`.
example :
    ∃ B : ℕ, ∀ b ≥ B,
      ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ (3 - (1 / 2 : ℝ)) ≤
        (formulaSize (andreev b (2 ^ b / b)) : ℝ) :=
  pow_three_sub_le_formulaSize_andreev (1 / 2) (by norm_num)

/-- info: 'Cslib.Circuits.Formula.Hastad.expected_formulaSize_restrict_le_of_le_one_fifth'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Formula.Hastad.expected_formulaSize_restrict_le_of_le_one_fifth

/-- info: 'Cslib.Circuits.Formula.Hastad.expected_formulaSize_restrict_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Formula.Hastad.expected_formulaSize_restrict_le

/-- info: 'Cslib.Circuits.Boolean.pow_three_le_formulaSize_andreev_cubic'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Boolean.pow_three_le_formulaSize_andreev_cubic

/-- info: 'Cslib.Circuits.Boolean.pow_three_sub_le_formulaSize_andreev'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Boolean.pow_three_sub_le_formulaSize_andreev

end CslibFrontierTests.FormulaHastadShrinkage
