/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.QueryComplexity.FractionalBlockSensitivity

/-!
# Tests for fractional block sensitivity and marginal stability

The edge cases first: no coordinates (`n = 0`), the constant `ρ = 0`, and the tolerance `ε = ⊤`.
Then two functions with known values: the first coordinate of one bit has `fbs = 1` and is not
`ρ`-stable for any `ρ < 1`; the conjunction of two bits at `(true, true)` has `fbs = 2`, so it is
`2`-stable there and not `ρ`-stable for any `ρ < 2`.
-/

public section

namespace CslibFrontierTests.FractionalBlockSensitivity

open Cslib Cslib.BitString Cslib.QueryComplexity
open scoped ENNReal NNReal

/-- With no coordinates the only block is empty, so every function has `fbs = 0`. -/
example (f : BooleanFunction 0) (x : BitString 0) : fractionalBlockSensitivityAt f x = 0 :=
  (fractionalBlockSensitivityAt_eq_zero_iff f x).2 fun B => by
    rw [Subsingleton.elim B ∅]
    simp [IsSensitiveBlock, flipBlock_empty]

/-- With `ρ = 0`, stability says exactly that there is no sensitive block. -/
example (f : BooleanFunction 3) (z : BitString 3) :
    IsMarginallyStableAt 0 f z ↔ ∀ B : Block 3, ¬ IsSensitiveBlock f z B := by
  rw [isMarginallyStableAt_iff_fractionalBlockSensitivityAt_le, NNReal.coe_zero,
    ← fractionalBlockSensitivityAt_eq_zero_iff]
  exact ⟨fun h => le_antisymm h (fractionalBlockSensitivityAt_nonneg f z), le_of_eq⟩

/-- A constant function is `0`-stable everywhere. -/
example (b : Bool) (z : BitString 3) : IsMarginallyStableAt 0 (fun _ => b) z :=
  isMarginallyStableAt_iff_fractionalBlockSensitivityAt_le.2 <| by
    rw [NNReal.coe_zero, (fractionalBlockSensitivityAt_eq_zero_iff _ z).2 fun B => by
      simp [IsSensitiveBlock]]

/-- At `ε = ⊤` every distribution is admissible, so `0`-stability says that no distribution
changes the value. -/
example {n : ℕ} {f : BooleanFunction n} {z : BitString n} (h : IsMarginallyStableAt 0 f z)
    (p : PMF (BitString n)) : p.toOuterMeasure {z' | f z' ≠ f z} = 0 := by
  have := h ⊤ p fun _ => le_top
  simpa using this

/-- The first coordinate of one bit has `fbs = 1` at every point. -/
example (z : BitString 1) : fractionalBlockSensitivityAt (fun x : BitString 1 => x 0) z = 1 := by
  refine le_antisymm (by simpa using fractionalBlockSensitivityAt_le_card _ z)
    (one_le_fractionalBlockSensitivityAt (B := {0}) ?_)
  simp [IsSensitiveBlock]

/-- So it is not `ρ`-stable for any `ρ < 1`. -/
example (z : BitString 1) {ρ : ℝ≥0} (hρ : ρ < 1) :
    ¬ IsMarginallyStableAt ρ (fun x : BitString 1 => x 0) z := fun h =>
  h.not_isSensitiveBlock hρ {0} (by simp [IsSensitiveBlock])

/-- The conjunction of two bits. -/
def and2 : BooleanFunction 2 := fun x => x 0 && x 1

/-- At `(true, true)` the two singletons are disjoint sensitive blocks, so `fbs = 2`. -/
theorem fractionalBlockSensitivityAt_and2 :
    fractionalBlockSensitivityAt and2 (fun _ => true) = 2 := by
  refine le_antisymm (by simpa using fractionalBlockSensitivityAt_le_card and2 fun _ => true) ?_
  have hF : IsSensitiveFamily and2 (fun _ => true) {{0}, {1}} := by decide
  have := (Nat.cast_le (α := ℝ)).2 (card_le_blockSensitivityAt hF)
  have h2 : ({{0}, {1}} : Finset (Block 2)).card = 2 := by decide
  rw [h2] at this
  push_cast at this
  linarith [blockSensitivityAt_le_fractionalBlockSensitivityAt and2 fun _ => true]

/-- So the conjunction is `2`-stable at `(true, true)`, and not `ρ`-stable there for `ρ < 2`. -/
example : IsMarginallyStableAt 2 and2 (fun _ => true) :=
  isMarginallyStableAt_iff_fractionalBlockSensitivityAt_le.2 (by
    rw [fractionalBlockSensitivityAt_and2]; norm_num)

example {ρ : ℝ≥0} (hρ : ρ < 2) : ¬ IsMarginallyStableAt ρ and2 (fun _ => true) := fun h => by
  have := isMarginallyStableAt_iff_fractionalBlockSensitivityAt_le.1 h
  rw [fractionalBlockSensitivityAt_and2] at this
  have : (ρ : ℝ) < 2 := by exact_mod_cast hρ
  linarith

end CslibFrontierTests.FractionalBlockSensitivity
