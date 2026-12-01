/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Computability.PCP.ParallelRepetition.Projection
import CslibFrontier.Computability.PCP.TwoProverGame.CHSH

/-! # Parallel repetition for projection games

Checked boundary and non-vacuity witnesses for `Cslib.PCP.ParallelRepetition.IsProjectionGame`,
`IsProjectionGame.pow`, and `proj_value_pow_le_of_value_le`:

* `chsh` is a projection game of value `3 / 4`, giving both `(3 / 4)^n ≤ (chsh.pow n).value` and
  `(chsh.pow n).value ≤ exp (-(1 / 4)² n / 3200)`, with `IsProjectionGame (chsh.pow n)`.
* An asymmetric, partial projection game (`A = Fin 3`, `B = Bool`) where two distinct first-prover
  answers share an accepted second-prover answer and one first-prover answer has no accepted
  second-prover answer satisfies `IsProjectionGame`.
* A reverse-direction constraint (where `a` is uniquely determined while `b` is unconstrained)
  fails `IsProjectionGame`, witnessing the `a ↦ b` projection direction.
* A singleton-alphabet game (`|A| = |B| = 1`, outside the `2 ≤ |A| |B|` hypothesis of the general
  parallel repetition theorem) satisfies `proj_value_pow_le_of_value_le`.
-/

namespace CslibFrontierTests.RepetitionProjection

open Cslib.PCP Cslib.PCP.ParallelRepetition
open Cslib.PCP.TwoProverGame (chsh value_chsh)

-- CHSH is a projection game: `a ^^ b = x && y` uniquely determines `b` from `(x, y, a)`.
private theorem isProjectionGame_chsh : IsProjectionGame chsh := by
  intro x y a b₁ b₂ h₁ h₂
  cases a <;> cases b₁ <;> cases b₂ <;> cases x <;> cases y <;> simp_all [chsh]

-- CHSH repetition preserves the projection property and satisfies both the product-strategy lower
-- bound and the answer-size-independent projection upper bound.
example (n : ℕ) :
    IsProjectionGame (chsh.pow n) ∧
      (3 / 4 : ℝ) ^ n ≤ (chsh.pow n).value ∧
      (chsh.pow n).value ≤ Real.exp (-((1 / 4 : ℝ) ^ 2 * n / 3200)) :=
  ⟨isProjectionGame_chsh.pow n,
    value_chsh ▸ chsh.pow_value_le_value_pow n,
    proj_value_pow_le_of_value_le isProjectionGame_chsh (by norm_num)
      (by rw [value_chsh]; norm_num) n⟩

-- An asymmetric, partial projection game: `A = Fin 3`, `B = Bool`, two distinct `a` values map to
-- `b = false`, and `a = 2` has no accepted `b`.
private noncomputable def partialManyToOne : TwoProverGame Unit Unit (Fin 3) Bool where
  questions := PMF.pure ((), ())
  accepts _ _ a b := (a = 0 ∨ a = 1) ∧ b = false

example : IsProjectionGame partialManyToOne := by
  intro _ _ _ _ _ h₁ h₂
  exact h₁.2.trans h₂.2.symm

-- Negative witness: a reverse-direction constraint (`a` uniquely determined, `b` unconstrained)
-- fails `IsProjectionGame`, witnessing that projection is specifically in the `a ↦ b` direction.
private noncomputable def reverseConstraint : TwoProverGame Unit Unit Bool Bool where
  questions := PMF.pure ((), ())
  accepts _ _ a _ := a = false

example : ¬ IsProjectionGame reverseConstraint := by
  intro h
  have := h () () false false true rfl rfl
  exact Bool.false_ne_true this

-- Singleton answer alphabet (`|A| = |B| = 1`): outside `2 ≤ |A| |B|`, yet admitted by
-- `proj_value_pow_le_of_value_le`.
private noncomputable def rejectSingleton : TwoProverGame Unit Unit Unit Unit where
  questions := PMF.pure ((), ())
  accepts _ _ _ _ := False

example (n : ℕ) : (rejectSingleton.pow n).value ≤ Real.exp (-((1 : ℝ) ^ 2 * n / 3200)) := by
  have hproj : IsProjectionGame rejectSingleton := fun _ _ _ _ _ h => False.elim h
  have hval : rejectSingleton.value ≤ 1 - 1 := by
    refine ciSup_le fun ha => ciSup_le fun hb => ?_
    simp [TwoProverGame.winProb, rejectSingleton]
  exact proj_value_pow_le_of_value_le hproj zero_le_one hval n

end CslibFrontierTests.RepetitionProjection
