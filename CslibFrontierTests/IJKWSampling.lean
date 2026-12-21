/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Foundations.Combinatorics.Hypergeometric.Miss
import CslibFrontier.Probability.IID.FirstAccepted

/-! Concrete subset-miss and `firstAccepted` checks for direct-product sampling. -/

namespace CslibFrontierTests.IJKWSampling

open Cslib Cslib.Probability Finset

example : #{J ∈ (range 5).powersetCard 2 | Disjoint ({0, 1} : Finset ℕ) J} = 3 := by decide

-- Minimal positive-denominator boundary `n = 1` for `choose_sub_le_choose_mul_exp`.
example : ((1 - 1).choose 1 : ℝ) ≤ (1).choose 1 * Real.exp (-(1 * 1 / 1)) := by
  exact_mod_cast choose_sub_le_choose_mul_exp (by decide) (by decide : 1 ≤ 1) 1

-- Minimal nonempty-set boundary `s = {0}` for `card_filter_disjoint_powersetCard_le`.
example : (#{J ∈ ({0} : Finset ℕ).powersetCard 1 | Disjoint ({0} : Finset ℕ) J} : ℝ) ≤
    #(({0} : Finset ℕ).powersetCard 1) *
      Real.exp (-(#({0} : Finset ℕ) * 1 / #({0} : Finset ℕ))) :=
  card_filter_disjoint_powersetCard_le (by decide) (by decide) 1

example : firstAccepted (fun n : ℕ => decide (2 ≤ n)) ![0, 3, 5] = some 3 := by
  change firstAccepted _ (Fin.cons 0 (Fin.cons 3 (Fin.cons 5 ![]))) = _
  rw [firstAccepted_cons, firstAccepted_cons]; rfl

example : firstAccepted (fun n : ℕ => decide (2 ≤ n)) ![0, 1] = none := by
  change firstAccepted _ (Fin.cons 0 (Fin.cons 1 ![])) = _
  rw [firstAccepted_cons, firstAccepted_cons, firstAccepted_zero]; decide

end CslibFrontierTests.IJKWSampling
