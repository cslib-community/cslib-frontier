/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Data.Nat.PairIdx

/-! Tests for upper-triangular pair indexing in `CslibFrontier.Foundations.Data.Nat.PairIdx`. -/

public section

namespace CslibFrontierTests.PairIdx

open Nat

-- Concrete index values for small ordered pairs `a < b`.
example :
    Nat.pairIdx 0 1 = 0 ∧
      Nat.pairIdx 0 2 = 1 ∧
      Nat.pairIdx 1 2 = 2 ∧
      Nat.pairIdx 0 3 = 3 ∧
      Nat.pairIdx 2 3 = 5 := by
  decide

-- Range bounds at boundary pairs `0 < 1 < 2` and `2 < 3 < 4`.
example :
    Nat.pairIdx 0 1 < (2 : ℕ).choose 2 ∧
      Nat.pairIdx 2 3 < (4 : ℕ).choose 2 :=
  ⟨Nat.pairIdx_lt_choose_two (by decide) (by decide),
    Nat.pairIdx_lt_choose_two (by decide) (by decide)⟩

example :
    Nat.pairIdx 0 1 < 2 * (2 - 1) / 2 ∧
      Nat.pairIdx 2 3 < 4 * (4 - 1) / 2 :=
  ⟨Nat.pairIdx_lt (by decide) (by decide),
    Nat.pairIdx_lt (by decide) (by decide)⟩

-- Injectivity on concrete distinct ordered pairs and on symbolic equal-index inputs.
example : Nat.pairIdx 0 2 ≠ Nat.pairIdx 1 2 := by
  intro heq
  have ⟨h, _⟩ := Nat.pairIdx_inj (by decide : 0 < 2) (by decide : 1 < 2) heq
  contradiction

example {a b : ℕ} (h : a < b) (heq : Nat.pairIdx a b = Nat.pairIdx 1 3) :
    a = 1 ∧ b = 3 :=
  Nat.pairIdx_inj h (by decide) heq

end CslibFrontierTests.PairIdx
