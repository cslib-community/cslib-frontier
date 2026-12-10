/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.NumberTheory.PrimesLEBounds

/-!
# Concrete and boundary tests for `CslibFrontier.Foundations.NumberTheory.PrimesLEBounds`

Ordinary-`import` `module`-client checks exercising `Nat.primesLE_card_le`,
`Nat.le_log_mul_primesLE_card`, and `Nat.le_primesLE_card_mul_log` on concrete boundary and
nontrivial inputs (`m = 0, 1, 2, 10` and `w = 0, 1, 5`), exact small-cutoff prime counts, and
window-cardinality consequences combining upper and lower bounds.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.NumberTheory.PrimesLEBounds

open Finset

/-! ### Exact small-cutoff prime counts -/

example : #(Nat.primesLE 0) = 0 := by decide

example : #(Nat.primesLE 1) = 0 := by decide

example : #(Nat.primesLE 2) = 1 := by decide

example : Nat.primesLE 10 = {2, 3, 5, 7} ∧ #(Nat.primesLE 10) = 4 := by decide

/-! ### Concrete checks of `Nat.primesLE_card_le` -/

example : #(Nat.primesLE 0) ≤ 0 ∧ #(Nat.primesLE 1) ≤ 1 ∧
    #(Nat.primesLE 2) ≤ 2 ∧ #(Nat.primesLE 10) ≤ 10 :=
  ⟨Nat.primesLE_card_le 0, Nat.primesLE_card_le 1,
    Nat.primesLE_card_le 2, Nat.primesLE_card_le 10⟩

/-! ### Concrete checks of `Nat.le_log_mul_primesLE_card` -/

example : 0 ≤ (Nat.log 2 0 + 1) * (#(Nat.primesLE 0) + 1) :=
  Nat.le_log_mul_primesLE_card 0

example : 1 ≤ (Nat.log 2 1 + 1) * (#(Nat.primesLE 1) + 1) :=
  Nat.le_log_mul_primesLE_card 1

example : 2 ≤ (Nat.log 2 2 + 1) * (#(Nat.primesLE 2) + 1) :=
  Nat.le_log_mul_primesLE_card 2

example : 10 ≤ 4 * (#(Nat.primesLE 10) + 1) := by
  have h := Nat.le_log_mul_primesLE_card 10
  have hlog : Nat.log 2 10 = 3 := by decide
  rw [hlog] at h
  exact h

/-! ### Concrete checks of `Nat.le_primesLE_card_mul_log` -/

example : 0 ≤ #(Nat.primesLE 4) := by
  have h := Nat.le_primesLE_card_mul_log 0
  have hcut : (0 + 1) * (2 * Nat.log 2 (0 + 1) + 4) = 4 := by decide
  rw [hcut] at h
  exact h

example : 1 ≤ #(Nat.primesLE 12) := by
  have h := Nat.le_primesLE_card_mul_log 1
  have hcut : (1 + 1) * (2 * Nat.log 2 (1 + 1) + 4) = 12 := by decide
  rw [hcut] at h
  exact h

example : 5 ≤ #(Nat.primesLE 48) := by
  have h := Nat.le_primesLE_card_mul_log 5
  have hcut : (5 + 1) * (2 * Nat.log 2 (5 + 1) + 4) = 48 := by decide
  rw [hcut] at h
  exact h

example : #(Nat.primesLE 48) = 15 := by decide

/-! ### Combining upper and lower bounds on a prime window -/

example (w L : ℕ) :
    w - L ≤ #(Nat.primesLE ((w + 1) * (2 * Nat.log 2 (w + 1) + 4)) \ Nat.primesLE L) := by
  have hhi := Nat.le_primesLE_card_mul_log w
  have hlo := Nat.primesLE_card_le L
  have hsdiff := Finset.card_le_card_sdiff_add_card
    (s := Nat.primesLE ((w + 1) * (2 * Nat.log 2 (w + 1) + 4))) (t := Nat.primesLE L)
  omega

end CslibFrontierTests.Foundations.NumberTheory.PrimesLEBounds
