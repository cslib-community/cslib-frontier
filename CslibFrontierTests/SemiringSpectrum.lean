/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

import CslibFrontier.Foundations.Algebra.Order.SemiringSpectrum.Margin

/-! Checks for the ordered-semiring spectrum on `ℕ` with its usual order, which satisfies every
hypothesis of the extension theorem: the cast `ℕ →+* ℝ≥0` extends along the identity, `1` is
strictly below `2` at every point, so `1 ≤ C * 2 ^ r` for one constant `C`, and no state detects
`1` with multiplicity `2`, so the catalyst theorem applies. -/

namespace CslibFrontierTests.SemiringSpectrum

open Cslib.SemiringSpectrum
open scoped NNReal

theorem nat_zero_le (a : ℕ) : 0 ≤ a := Nat.zero_le a

theorem nat_one_le (a : ℕ) (ha : a ≠ 0) : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha

theorem nat_bound (a : ℕ) : ∃ n : ℕ, a ≤ n := ⟨a, le_rfl⟩

/-- The extension theorem on `ℕ`: the cast extends along the identity. -/
example : ∃ g : ℕ →+* ℝ≥0, Monotone g ∧ ∀ a, g (RingHom.id ℕ a) = Nat.castRingHom ℝ≥0 a :=
  exists_extension nat_zero_le nat_one_le nat_bound (RingHom.id ℕ) (Nat.castRingHom ℝ≥0)
    fun _ _ h => by simpa using h

/-- The spectrum of `ℕ` is nonempty and compact. -/
example : (points ℕ).Nonempty ∧ IsCompact (points ℕ) :=
  ⟨⟨_, Nat.castRingHom ℝ≥0, fun _ _ h => by simpa using h, rfl⟩, isCompact_points nat_bound⟩

/-- Strict comparison on `ℕ`: every point is the cast, so `1 < 2` at every point. -/
example : ∃ C : ℕ, ∀ r : ℕ, (1 : ℕ) ^ r ≤ C * 2 ^ r :=
  exists_pow_le_mul_pow_of_lt nat_zero_le nat_one_le nat_bound two_ne_zero fun f _ => by
    simp only [map_one, map_ofNat]
    norm_num

/-- No state of `ℕ` detects `1` with multiplicity `2`, since `2 * f 1 ≤ f 1 = 1` fails. -/
theorem stateSet_one_two : stateSet (1 : ℕ) 2 = ∅ :=
  Set.eq_empty_of_forall_notMem fun f hf => by
    have := hf.detect 1
    rw [one_mul, hf.map_one] at this
    norm_num at this

/-- The catalyst theorem on `ℕ` for `T = 1` and `k = 2`. -/
example : ∃ m : ℕ, 0 < m ∧ ∃ D s : ℕ, D + m + 1 * s ≤ D + 2 * s := by
  simpa using exists_catalyst_of_stateSet_eq_empty (1 : ℕ) 2 nat_zero_le nat_bound
    stateSet_one_two

end CslibFrontierTests.SemiringSpectrum
