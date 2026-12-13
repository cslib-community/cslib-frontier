/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.QueryComplexity.DeutschJozsa

/-! The deterministic query complexity of Deutsch–Jozsa on small instances: `N = 2` (Deutsch's
problem, two queries), `N = 4` (three queries), the tightness of the bound, and the degenerate case
`N = 0`. -/

namespace CslibFrontierTests.DeutschJozsa

open Cslib Cslib.QueryComplexity Cslib.BitString

/-! ### Balanced inputs -/

example : IsBalanced (![false, true] : Fin 2 → Bool) := by decide
example : IsBalanced (![true, false, false, true] : Fin 4 → Bool) := by decide
example : ¬ IsBalanced (![true, false, false, false] : Fin 4 → Bool) := by decide
example : ¬ IsBalanced (fun _ => true : Fin 4 → Bool) := by decide
-- A balanced input needs an even number of positions.
example : ¬ IsBalanced (![true, false, false] : Fin 3 → Bool) := by decide

-- Tightness: two queries are not enough. Comparing positions `0` and `1` answers "constant" on the
-- balanced input `0011`.
example : ¬ SolvesDeutschJozsa (deutschJozsaTree [(0 : Fin 4), 1]).eval := by
  intro h
  have hbal : IsBalanced (![false, false, true, true] : Fin 4 → Bool) := by decide
  have := h.balanced _ hbal
  rw [eval_deutschJozsaTree] at this
  revert this
  decide

/-! ### `N = 0`: the promise is contradictory -/

-- With no positions, the only input is both constant and balanced, so no function solves the
-- problem; this is why `isLeast_complexity_solvesDeutschJozsa` assumes `m ≥ 1`.
example (F : (Fin 0 → Bool) → Bool) : ¬ SolvesDeutschJozsa F := by
  intro h
  have h₁ := h.const false
  have h₂ := h.balanced (fun _ => false) (by decide)
  rw [h₁] at h₂
  exact Bool.true_eq_false.mp h₂ |>.elim

end CslibFrontierTests.DeutschJozsa
