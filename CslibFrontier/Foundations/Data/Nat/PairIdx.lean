/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Upper-triangular indexing of ordered pairs (`Nat.pairIdx`)

Canonical index `b * (b - 1) / 2 + a` for ordered pairs `a < b`, together with its range bound
(`Nat.pairIdx_lt_choose_two`, `Nat.pairIdx_lt`) and injectivity (`Nat.pairIdx_inj`).
-/

public section

namespace Nat

/-- Upper-triangular index `b * (b - 1) / 2 + a` of an ordered pair `a < b`. -/
abbrev pairIdx (a b : ℕ) : ℕ :=
  b * (b - 1) / 2 + a

/-- For `a < b < n`, `Nat.pairIdx a b < n.choose 2`. -/
theorem pairIdx_lt_choose_two {a b n : ℕ} (hab : a < b) (hb : b < n) :
    pairIdx a b < n.choose 2 := by
  have hmon : (b + 1).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hb
  have hsucc : (b + 1).choose 2 = b.choose 2 + b := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
  rw [hsucc, Nat.choose_two_right] at hmon
  dsimp only [pairIdx]
  omega

/-- For `a < b < n`, `Nat.pairIdx a b < n * (n - 1) / 2`. -/
theorem pairIdx_lt {a b n : ℕ} (hab : a < b) (hb : b < n) :
    pairIdx a b < n * (n - 1) / 2 := by
  simpa only [Nat.choose_two_right] using pairIdx_lt_choose_two hab hb

/-- `Nat.pairIdx` is injective on strictly ordered pairs `a < b`. -/
theorem pairIdx_inj {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (heq : pairIdx a₁ b₁ = pairIdx a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases Nat.lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · exact absurd heq (Nat.ne_of_lt ((pairIdx_lt h₁ hlt).trans_le (Nat.le_add_right _ _)))
  · dsimp only [pairIdx] at heq
    exact ⟨by omega, rfl⟩
  · exact absurd heq.symm (Nat.ne_of_lt ((pairIdx_lt h₂ hgt).trans_le (Nat.le_add_right _ _)))

end Nat
