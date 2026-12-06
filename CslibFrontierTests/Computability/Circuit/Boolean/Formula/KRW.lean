/-
Copyright (c) 2026 Nissan Hajaj, Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Formula.KRW

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.Formula.KRW`

Concrete boundary and non-vacuity witnesses exercising:

* Surjectivity boundary: constant functions fail `Function.Surjective` and collapse depth under
  block composition, explaining the surjectivity hypothesis in `KRWConjecture` and
  `WeakKRWConjecture`.
* Exact additive KRW composition (`c = 0`) for two-power parities.
* Concrete iterated `majority 3` lower bounds on `3 ^ 2 = 9` bits (leaf size `≥ 16`, depth `≥ 4`).
* Concrete `krwBlockSize`, `krwDepthParam`, `tableFn`/`tableOfFn`, and `krwSlice` evaluations
  including the `n < 2` boundary and `n = 4` negation truth-table evaluation.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.Formula.KRW

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BooleanFunction

/-- Constant functions are excluded from `KRWConjecture` / `WeakKRWConjecture` by `Surjective`. -/
example (m : ℕ) : ¬ Function.Surjective (fun _ : BitString m => false) := by
  intro h
  obtain ⟨x, hx⟩ := h true
  exact Bool.noConfusion hx

/-- Two-power parities satisfy exact additive KRW composition (`c = 0`). -/
example (r s : ℕ) :
    formulaDepth (parity (2 ^ r)) + formulaDepth (parity (2 ^ s)) =
      formulaDepth (parity (2 ^ r) ⋄ parity (2 ^ s)) := by
  rw [blockCompose_parity, ← pow_add, formulaDepth_parity_two_pow, formulaDepth_parity_two_pow,
    formulaDepth_parity_two_pow]
  ring

/-- Concrete iterated `majority 3` bounds on `3 ^ 2 = 9` bits: leaf size ≥ 16, depth ≥ 4. -/
example :
    16 ≤ formulaSize (iterBlockCompose (majority 3) 2) ∧
      4 ≤ formulaDepth (iterBlockCompose (majority 3) 2) := by
  refine ⟨by simpa using pow_sq_le_formulaSize_iterBlockCompose_majority 1 2, ?_⟩
  have h := clog_pow_sq_le_formulaDepth_iterBlockCompose_majority 1 2
  have hc : Nat.clog 2 (((1 + 1) ^ 2) ^ 2) = 4 := by decide
  rwa [hc] at h

/-- Concrete parameter schedule values at `n = 2`, `n = 4`, and `n = 64`. -/
example :
    (krwBlockSize 2, krwDepthParam 2) = (0, 0) ∧
      (krwBlockSize 4, krwDepthParam 4) = (1, 1) ∧
      (krwBlockSize 64, krwDepthParam 64) = (5, 1) := by
  decide

/-- Concrete `krwSlice` evaluations: `n < 2` returns `false`, and at `n = 4` (`m = 1, k = 1`) the
negation truth table `![true, false]` negates bit `2`. -/
example :
    krwSlice 1 ![true] = false ∧
      krwSlice 4 ![true, false, true, false] = false ∧
      krwSlice 4 ![true, false, false, false] = true := by
  decide

/-- Concrete truth-table evaluation of `majority 3` on `![true, false, true]`. -/
example : tableFn 3 (tableOfFn (majority 3)) ![true, false, true] = true := by
  decide

end CslibFrontierTests.Computability.Circuit.Boolean.Formula.KRW
