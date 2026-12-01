/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Computability.PCP.ParallelRepetition.Projection
import CslibFrontier.Computability.PCP.TwoProverGame.CHSH

/-! # Parallel repetition for projection games

Checked witnesses for `Cslib.PCP.ParallelRepetition.IsProjectionGame`, `IsProjectionGame.pow`,
`proj_exists_winProbOn_insert_le`, and `proj_value_pow_le_of_value_le`:

* `chsh` is a projection game of value `3 / 4`, giving both `(3 / 4)^n ≤ (chsh.pow n).value` and
  `(chsh.pow n).value ≤ exp (-(1 / 4)² n / 3200)`.
* An asymmetric, partial projection game (`A = Fin 3`, `B = Bool`) where two distinct first-prover
  answers share an accepted second-prover answer and one first-prover answer has no accepted
  second-prover answer satisfies `IsProjectionGame`.
* Both an always-accepting game and a reverse-direction game (where `b` does not depend on `a`,
  while `a` is fixed) fail `IsProjectionGame`, witnessing the `a ↦ b` projection direction.
* A singleton-alphabet game (`|A| = |B| = 1`, outside the `2 ≤ |A| |B|` hypothesis of the general
  parallel repetition theorem) satisfies `proj_value_pow_le_of_value_le`.
* For every finite projection game with nonempty answer types and value `< 1`, the repeated value
  tends to `0` independently of answer alphabet sizes.
-/

namespace CslibFrontierTests.RepetitionProjection

open Filter Topology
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

-- Negative witness 1: accepting all answers fails `IsProjectionGame` on `Bool`.
private noncomputable def acceptAll : TwoProverGame Unit Unit Bool Bool where
  questions := PMF.pure ((), ())
  accepts _ _ _ _ := True

example : ¬ IsProjectionGame acceptAll := by
  intro h
  have := h () () false false true trivial trivial
  exact Bool.false_ne_true this

-- Negative witness 2: a reverse-direction constraint (`a` uniquely determined, `b` unconstrained)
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

-- For every finite projection game with nonempty answer types and `G.value < 1`, `(G.pow n).value`
-- tends to `0` independently of answer alphabet sizes.
example {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (G : TwoProverGame X Y A B) (hproj : IsProjectionGame G) (hv : G.value < 1) :
    Tendsto (fun n => (G.pow n).value) atTop (𝓝 0) := by
  set ε : ℝ := 1 - G.value
  have hε : 0 < ε := sub_pos.mpr hv
  have hlim : Tendsto (fun n : ℕ => Real.exp (-(ε ^ 2 * (n : ℝ) / 3200))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ => -(ε ^ 2 / 3200) * (n : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity)) tendsto_natCast_atTop_atTop
    exact (Real.tendsto_exp_atBot.comp hmul).congr fun n => by
      dsimp only [Function.comp_apply]
      congr 1
      ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => (G.pow n).value_nonneg) fun n => ?_
  exact proj_value_pow_le_of_value_le hproj hε.le (by simp [ε]) n

-- With nothing conditioned (`C = ∅`), `proj_exists_winProbOn_insert_le` yields a coordinate won
-- with probability at most `G.value`.
example {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (G : TwoProverGame X Y A B) (hproj : IsProjectionGame G) {n : ℕ} (hn : 0 < n)
    (ha : (Fin n → X) → Fin n → A) (hb : (Fin n → Y) → Fin n → B) :
    ∃ j : Fin n, G.winProbOn ha hb {j} ≤ G.value := by
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := by
    rw [ne_comm, Finset.ne_empty_iff_nonempty, Finset.univ_nonempty_iff]
    exact ⟨⟨0, hn⟩⟩
  obtain ⟨j, -, hj⟩ := proj_exists_winProbOn_insert_le hproj ha hb hne
  exact ⟨j, by simpa using hj⟩

end CslibFrontierTests.RepetitionProjection
