/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Tensor.HurwitzRadonCrossingRank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Init
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `HurwitzRadonCrossingRank`

Concrete multi-characteristic field instantiations (`ZMod 2`, `ZMod 3`, `ℚ`, `ℝ`) and commutative
ring sharpness checks (`ℤ`, `ZMod 4`) verifying:
* exact values `twoCutCrossingRank K 1 1 = 1`, `twoCutCrossingRank K 2 2 = 1`,
  `twoCutCrossingRank K 3 3 = 3`, `twoCutCrossingRank K 2 (2 * k) = k` (`∀ k : ℕ`), and
  `twoCutCrossingRank K 8 8 = 8`;
* odd diagonal lower bounds `5 ≤ twoCutCrossingRank K 5 5`, `7 ≤ twoCutCrossingRank K 7 7`,
  `9 ≤ twoCutCrossingRank K 9 9`, off-diagonal `5 ≤ twoCutCrossingRank K 7 4`, and diagonal
  `15 ≤ twoCutCrossingRank K 16 16`;
* both sides of the asymmetric rank-sum sharpness boundary `dX + dY ≤ rA + rB + 2` at `(2, 6; 3, 3)`
  vs. `¬ IsAsymTwoCutSplit K 2 6 2 3`, and `(3, 3; 1, 3)` vs. `¬ IsAsymTwoCutSplit K 3 3 0 3`
  (plus `¬ IsAsymTwoCutSplit K 8 8 8 0`);
* `#guard_msgs` standard-axiom audits on every public declaration.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.HurwitzRadonCrossingRank

open Cslib.Tensor

/-! ### 1. Exact values and lower bounds across `ZMod 2`, `ZMod 3`, `ℚ`, and `ℝ` -/

private theorem field_bundle (K : Type*) [Field K] :
    twoCutCrossingRank K 1 1 = 1 ∧
    twoCutCrossingRank K 2 2 = 1 ∧
    twoCutCrossingRank K 3 3 = 3 ∧
    twoCutCrossingRank K 8 8 = 8 ∧
    twoCutCrossingRank K 2 0 = 0 ∧
    twoCutCrossingRank K 2 6 = 3 ∧
    twoCutCrossingRank K 2 8 = 4 ∧
    5 ≤ twoCutCrossingRank K 7 4 ∧
    5 ≤ twoCutCrossingRank K 5 5 ∧
    7 ≤ twoCutCrossingRank K 7 7 ∧
    9 ≤ twoCutCrossingRank K 9 9 ∧
    15 ≤ twoCutCrossingRank K 16 16 := by
  have h74 : 5 ≤ twoCutCrossingRank K 7 4 := by
    have h := add_le_rank_sum_of_isAsymTwoCutSplit (by decide : 1 ≤ 7) (by decide : 1 ≤ 4)
      (isAsymTwoCutSplit_twoCutCrossingRank K 7 4)
    omega
  exact ⟨twoCutCrossingRank_one_one K,
    twoCutCrossingRank_two_two_mul K 1,
    twoCutCrossingRank_three_three K,
    twoCutCrossingRank_eight_eight K,
    twoCutCrossingRank_two_two_mul K 0,
    twoCutCrossingRank_two_two_mul K 3,
    twoCutCrossingRank_two_two_mul K 4,
    h74,
    odd_le_twoCutCrossingRank K 2,
    odd_le_twoCutCrossingRank K 3,
    odd_le_twoCutCrossingRank K 4,
    sub_one_le_twoCutCrossingRank K 16⟩

private theorem concrete_four_field_checks :
    (twoCutCrossingRank (ZMod 2) 8 8 = 8 ∧ twoCutCrossingRank (ZMod 2) 2 0 = 0 ∧
      5 ≤ twoCutCrossingRank (ZMod 2) 7 4 ∧ 15 ≤ twoCutCrossingRank (ZMod 2) 16 16) ∧
    (twoCutCrossingRank (ZMod 3) 8 8 = 8 ∧ 5 ≤ twoCutCrossingRank (ZMod 3) 5 5 ∧
      7 ≤ twoCutCrossingRank (ZMod 3) 7 7 ∧ 15 ≤ twoCutCrossingRank (ZMod 3) 16 16) ∧
    (twoCutCrossingRank ℚ 8 8 = 8 ∧ twoCutCrossingRank ℚ 3 3 = 3 ∧
      twoCutCrossingRank ℚ 2 6 = 3 ∧ 9 ≤ twoCutCrossingRank ℚ 9 9) ∧
    (twoCutCrossingRank ℝ 8 8 = 8 ∧ twoCutCrossingRank ℝ 2 2 = 1 ∧
      twoCutCrossingRank ℝ 2 8 = 4 ∧ 15 ≤ twoCutCrossingRank ℝ 16 16) := by
  obtain ⟨_, _, _, h2_88, h2_20, _, _, h2_74, _, _, _, h2_16⟩ := field_bundle (ZMod 2)
  obtain ⟨_, _, _, h3_88, _, _, _, _, h3_55, h3_77, _, h3_16⟩ := field_bundle (ZMod 3)
  obtain ⟨_, _, hq_33, hq_88, _, hq_26, _, _, _, _, hq_99, _⟩ := field_bundle ℚ
  obtain ⟨_, hr_22, _, hr_88, _, _, hr_28, _, _, _, _, hr_16⟩ := field_bundle ℝ
  exact ⟨⟨h2_88, h2_20, h2_74, h2_16⟩,
    ⟨h3_88, h3_55, h3_77, h3_16⟩,
    ⟨hq_88, hq_33, hq_26, hq_99⟩,
    ⟨hr_88, hr_22, hr_28, hr_16⟩⟩

/-! ### 2. Sharpness boundaries and ring properties (`ℤ`, `ZMod 4`, `ZMod 2`, `ℚ`, `ℝ`) -/

private theorem sharpness_both_sides_and_ring_checks :
    IsAsymTwoCutSplit ℤ 2 6 3 3 ∧
    IsAsymTwoCutSplit (ZMod 4) 3 3 1 3 ∧
    IsAsymTwoCutSplit (ZMod 2) 3 3 1 3 ∧
    ¬ IsAsymTwoCutSplit (ZMod 2) 3 3 0 3 ∧
    ¬ IsAsymTwoCutSplit ℚ 2 6 2 3 ∧
    ¬ IsAsymTwoCutSplit ℝ 8 8 8 0 ∧
    ¬ IsAsymTwoCutSplit ℤ 8 8 8 0 ∧
    twoCutCrossingRank ℚ 5 5 ≤ 25 ∧
    twoCutCrossingRank (ZMod 2) 6 4 = twoCutCrossingRank (ZMod 2) 4 6 ∧
    twoCutCrossingRank (ZMod 3) 4 4 ≤ twoCutCrossingRank ℤ 4 4 := by
  refine ⟨isAsymTwoCutSplit_two_two_mul ℤ 3,
    isAsymTwoCutSplit_three_three_one_three (ZMod 4),
    isAsymTwoCutSplit_three_three_one_three (ZMod 2),
    fun h => by
      have := add_le_rank_sum_of_isAsymTwoCutSplit (by decide) (by decide) h
      omega,
    fun h => by
      have := add_le_rank_sum_of_isAsymTwoCutSplit (by decide) (by decide) h
      omega,
    fun h => by
      have := add_le_rank_sum_of_isAsymTwoCutSplit (by decide) (by decide) h
      omega,
    fun h => by
      have hQ := h.map (Int.castRingHom ℚ)
      have := add_le_rank_sum_of_isAsymTwoCutSplit (by decide) (by decide) hQ
      omega,
    twoCutCrossingRank_le_mul ℚ 5 5,
    twoCutCrossingRank_comm (ZMod 2) 6 4,
    twoCutCrossingRank_le_of_ringHom (Int.castRingHom (ZMod 3)) 4 4⟩

/-! ### 3. Axiom audits on all public declarations -/

/--
info: 'Cslib.Tensor.IsAsymTwoCutSplit.mono_rank' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsAsymTwoCutSplit.mono_rank

/--
info: 'Cslib.Tensor.IsAsymTwoCutSplit.anti_dim' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsAsymTwoCutSplit.anti_dim

/--
info: 'Cslib.Tensor.IsAsymTwoCutSplit.map' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsAsymTwoCutSplit.map

/--
info: 'Cslib.Tensor.IsAsymTwoCutSplit.cutSwap' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsAsymTwoCutSplit.cutSwap

/--
info: 'Cslib.Tensor.IsAsymTwoCutSplit.transpose' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsAsymTwoCutSplit.transpose

/--
info: 'Cslib.Tensor.isAsymTwoCutSplit_mul_zero' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isAsymTwoCutSplit_mul_zero

/--
info: 'Cslib.Tensor.isAsymTwoCutSplit_twoCutCrossingRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isAsymTwoCutSplit_twoCutCrossingRank

/--
info: 'Cslib.Tensor.twoCutCrossingRank_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoCutCrossingRank_le_iff

/--
info: 'Cslib.Tensor.twoCutCrossingRank_le_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoCutCrossingRank_le_mul

/--
info: 'Cslib.Tensor.twoCutCrossingRank_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoCutCrossingRank_comm

/--
info: 'Cslib.Tensor.twoCutCrossingRank_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoCutCrossingRank_mono

/--
info: 'Cslib.Tensor.twoCutCrossingRank_le_of_ringHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoCutCrossingRank_le_of_ringHom

/--
info: 'Cslib.Tensor.isAsymTwoCutSplit_two_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isAsymTwoCutSplit_two_two_mul

/--
info: 'Cslib.Tensor.isAsymTwoCutSplit_three_three_one_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isAsymTwoCutSplit_three_three_one_three

/--
info: 'Cslib.Tensor.add_le_rank_sum_of_isAsymTwoCutSplit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms add_le_rank_sum_of_isAsymTwoCutSplit

/--
info: 'Cslib.Tensor.min_le_twoCutCrossingRank_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms min_le_twoCutCrossingRank_of_ne

/--
info: 'Cslib.Tensor.sub_one_le_twoCutCrossingRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sub_one_le_twoCutCrossingRank

/--
info: 'Cslib.Tensor.twoCutCrossingRank_two_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoCutCrossingRank_two_two_mul

/--
info: 'Cslib.Tensor.twoCutCrossingRank_one_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoCutCrossingRank_one_one

/--
info: 'Cslib.Tensor.twoCutCrossingRank_two_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoCutCrossingRank_two_two

/--
info: 'Cslib.Tensor.odd_le_twoCutCrossingRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms odd_le_twoCutCrossingRank

/--
info: 'Cslib.Tensor.twoCutCrossingRank_three_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoCutCrossingRank_three_three

/--
info: 'Cslib.Tensor.twoCutCrossingRank_eight_eight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoCutCrossingRank_eight_eight

end CslibFrontierTests.HurwitzRadonCrossingRank
