/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Threshold.ToeplitzScheduleLP
import Mathlib.Tactic.NormNum

/-!
# Tests for `ToeplitzScheduleLP`

Concrete numerical checks and `#print axioms` guards covering the primal-dual Toeplitz schedule LP,
characteristic root bounds, Abel-summation Tauberian dichotomy, and IPS97 Fibonacci specialization
in `CslibFrontier.Computability.Circuit.Boolean.Threshold.ToeplitzScheduleLP`.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.Threshold.ToeplitzScheduleLP

open Cslib.Circuits.Boolean.Threshold.ToeplitzLP

/-! ### 1. Concrete IPS97 Fibonacci schedule values at small depths -/

example : optVal 1 ipsAlpha 2 = 1 / 2 := by
  have h := optVal_ipsAlpha (d := 3) (by decide)
  have h4 : Nat.fib 4 = 3 := by decide
  rw [h4] at h
  norm_num at h
  exact h

example : optVal 1 ipsAlpha 3 = 1 / 4 := by
  have h := optVal_ipsAlpha (d := 4) (by decide)
  have h5 : Nat.fib 5 = 5 := by decide
  rw [h5] at h
  norm_num at h
  exact h

example : optVal 1 ipsAlpha 4 = 1 / 7 := by
  have h := optVal_ipsAlpha (d := 5) (by decide)
  have h6 : Nat.fib 6 = 8 := by decide
  rw [h6] at h
  norm_num at h
  exact h

example : optSchedule ipsAlpha 3 ⟨0, by decide⟩ = 1 / 4 ∧
    optSchedule ipsAlpha 3 ⟨1, by decide⟩ = 1 / 2 ∧
    optSchedule ipsAlpha 3 ⟨2, by decide⟩ = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := optSchedule_ipsAlpha (d := 4) (by decide) ⟨0, by decide⟩
    have h3 : Nat.fib 3 = 2 := by decide
    have h5 : Nat.fib 5 = 5 := by decide
    simp only [h3, h5] at h
    norm_num at h
    exact h
  · have h := optSchedule_ipsAlpha (d := 4) (by decide) ⟨1, by decide⟩
    have h4 : Nat.fib 4 = 3 := by decide
    have h5 : Nat.fib 5 = 5 := by decide
    simp only [h4, h5] at h
    norm_num at h
    exact h
  · exact optSchedule_last ipsAlpha_nonneg (by decide)

example : dualMultiplier ipsAlpha 3 ⟨0, by decide⟩ = 1 / 2 ∧
    dualMultiplier ipsAlpha 3 ⟨1, by decide⟩ = 1 / 4 ∧
    dualMultiplier ipsAlpha 3 ⟨2, by decide⟩ = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := dualMultiplier_ipsAlpha (d := 4) (by decide) ⟨0, by decide⟩
    have h3 : Nat.fib 3 = 2 := by decide
    have h5 : Nat.fib 5 = 5 := by decide
    simp only [h3, h5] at h
    norm_num at h
    exact h
  · have h := dualMultiplier_ipsAlpha (d := 4) (by decide) ⟨1, by decide⟩
    have h2 : Nat.fib 2 = 1 := by decide
    have h5 : Nat.fib 5 = 5 := by decide
    simp only [h2, h5] at h
    norm_num at h
    exact h
  · have h := dualMultiplier_ipsAlpha (d := 4) (by decide) ⟨2, by decide⟩
    have h1 : Nat.fib 1 = 1 := by decide
    have h5 : Nat.fib 5 = 5 := by decide
    simp only [h1, h5] at h
    norm_num at h
    exact h

example : ∀ ℓ : Fin 3, toeplitzOp 1 ipsAlpha (optSchedule ipsAlpha 3) ℓ = 1 / 4 := by
  intro ℓ
  rw [toeplitzOp_optSchedule]
  have h := optVal_ipsAlpha (d := 4) (by decide)
  have h5 : Nat.fib 5 = 5 := by decide
  rw [h5] at h
  norm_num at h
  exact h

/-! ### 2. Concrete geometric weight profile bounds at `k = 1, 2` -/

example : abelCharRoot geomWeight geomWeight_antitone geomWeight_nonneg
    one_lt_geomWeight_zero 1 Nat.one_pos = 3 :=
  abelCharRoot_geom_one

example : (17 / 8 : ℝ) <
    abelCharRoot geomWeight geomWeight_antitone geomWeight_nonneg
      one_lt_geomWeight_zero 2 (by decide) ∧
    abelCharRoot geomWeight geomWeight_antitone geomWeight_nonneg
      one_lt_geomWeight_zero 2 (by decide) < 35 / 16 := by
  have h := abelCharRoot_geom_bounds (k := 2) (by decide)
  constructor <;> linarith [h.1, h.2]

/-! ### 3. Axiom guards -/

/--
info: 'Cslib.Circuits.Boolean.Threshold.ToeplitzLP.dual_telescoping'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dual_telescoping

/--
info: 'Cslib.Circuits.Boolean.Threshold.ToeplitzLP.isLeast_minFeasible'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isLeast_minFeasible

/--
info: 'Cslib.Circuits.Boolean.Threshold.ToeplitzLP.isGreatest_maxFeasible'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isGreatest_maxFeasible

/--
info: 'Cslib.Circuits.Boolean.Threshold.ToeplitzLP.existsUnique_charRoot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_charRoot

/--
info: 'Cslib.Circuits.Boolean.Threshold.ToeplitzLP.pow_div_le_renewalPartialSum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pow_div_le_renewalPartialSum

/--
info: 'Cslib.Circuits.Boolean.Threshold.ToeplitzLP.renewalPartialSum_lt_pow_div'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms renewalPartialSum_lt_pow_div

/--
info: 'Cslib.Circuits.Boolean.Threshold.ToeplitzLP.tendsto_inv_optVal_rpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_inv_optVal_rpow

/--
info: 'Cslib.Circuits.Boolean.Threshold.ToeplitzLP.toeplitzOp_abelAlpha'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toeplitzOp_abelAlpha

/--
info: 'Cslib.Circuits.Boolean.Threshold.ToeplitzLP.abelCharRoot_gt_of_eventually_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abelCharRoot_gt_of_eventually_le

/--
info: 'Cslib.Circuits.Boolean.Threshold.ToeplitzLP.tendsto_abelCharRoot_one_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_abelCharRoot_one_iff

/--
info: 'Cslib.Circuits.Boolean.Threshold.ToeplitzLP.abelCharRoot_geom_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abelCharRoot_geom_one

/--
info: 'Cslib.Circuits.Boolean.Threshold.ToeplitzLP.abelCharRoot_geom_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abelCharRoot_geom_bounds

/--
info: 'Cslib.Circuits.Boolean.Threshold.ToeplitzLP.ips97_isLeast_minFeasible'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ips97_isLeast_minFeasible

/--
info: 'Cslib.Circuits.Boolean.Threshold.ToeplitzLP.ips97_isGreatest_maxFeasible'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ips97_isGreatest_maxFeasible

/--
info: 'Cslib.Circuits.Boolean.Threshold.ToeplitzLP.ips97_tendsto_goldenRatio'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ips97_tendsto_goldenRatio

end CslibFrontierTests.Computability.Circuit.Boolean.Threshold.ToeplitzScheduleLP
