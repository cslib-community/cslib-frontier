/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.Advice

/-!
# Tests for `Oracle.QMA.Advice`

Concrete witnesses exercising `concatBits`, `combineAdviceWitness`, `norm_combineAdviceWitness`,
`combineAdviceWitness_ket`, and a non-vacuous parameter check for the Aaronson–Kuperberg
query–advice–witness tradeoff.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.QMA.Advice

open Cslib.Quantum Cslib.Complexity

-- Concrete bit-concatenation and tensor-product basis witness at `a = 1, w = 3`.
example :
    let s : Fin 1 → Bool := ![true]
    let y : Fin (3 - 1) → Bool := ![false, true]
    concatBits (by decide : 1 ≤ 3) s y = ![true, false, true] ∧
    combineAdviceWitness (by decide : 1 ≤ 3) (ket s) (ket y) = ket ![true, false, true] ∧
    ‖combineAdviceWitness (by decide : 1 ≤ 3) (ket s) (ket y)‖ = 1 := by
  intro s y
  have hcb : concatBits (by decide : 1 ≤ 3) s y = ![true, false, true] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨hcb, ?_, ?_⟩
  · rw [combineAdviceWitness_ket, hcb]
  · rw [norm_combineAdviceWitness, norm_ket, norm_ket, mul_one]

-- Non-vacuous regime check for the Aaronson–Kuperberg query–advice–witness tradeoff at concrete
-- parameters (`ε = 1/6`, `T = 1`, `a = 1`, `m = 1`, `n = 12`): `32*T^2*(a+m+1) < ε^2 * 2^n`.
example : (32 * (1 : ℝ) ^ 2 * (1 + 1 + 1 : ℝ)) < (1 / 6 : ℝ) ^ 2 * (2 : ℝ) ^ 12 := by
  norm_num

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.QMA.Advice
