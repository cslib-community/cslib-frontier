/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.RepeatUntilBlank
public import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas

/-!
# Confining excursions of work-tape heads

A short run can only visit cells within its duration of the starting head positions.
Consecutive runs confined to a common interval remain confined to that interval.
-/

public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}
    (tm : MultiTapeTM k Symbol State)

/-- The final configuration is included: in `duration` steps a head is within `duration`
cells of its starting position. This holds for negative tape positions and halted prefixes. -/
theorem workTapePos_runFrom_abs_sub_le (cfg : Cfg k Symbol State input)
    (duration : ℕ) (tape : Fin k) :
    |(tm.runFrom cfg duration).workTapePos tape - cfg.workTapePos tape| ≤ (duration : ℤ) := by
  induction duration with
  | zero => simp [runFrom]
  | succ duration ih =>
    rw [runFrom_succ]
    have hs := abs_le.mp (MultiTapeNTM.Step.workTapePos_le
      (step_iff.mpr rfl : tm.Step (tm.runFrom cfg duration) _) tape)
    have hi := abs_le.mp ih
    apply abs_le.mpr
    constructor <;> push_cast <;> omega

variable {tm} {start mid finish : Cfg k Symbol State input} {a b r : ℕ}

/-- A run fits in a common interval if its duration fits in the margin from every initial head. -/
theorem ConfinedRun.of_time (h : tm.runFrom start a = finish)
    (hmargin : ∀ i, |start.workTapePos i| + a ≤ (r : ℤ)) :
    ConfinedRun tm start finish a r := by
  refine ⟨h, fun i => tm.visitedByTapeHead_subset start fun m hm => ?_⟩
  have hd := abs_le.mp (tm.workTapePos_runFrom_abs_sub_le start m i)
  have hstart := hmargin i
  have := abs_le.mp (le_refl |start.workTapePos i|)
  rw [Finset.mem_Icc]
  omega

/-- Concatenating runs in the same interval takes the union of their visited cells. -/
theorem ConfinedRun.trans (h₁ : ConfinedRun tm start mid a r)
    (h₂ : ConfinedRun tm mid finish b r) : ConfinedRun tm start finish (a + b) r := by
  refine ⟨by rw [runFrom_add, h₁.reaches, h₂.reaches], fun i => ?_⟩
  rw [visitedByTapeHead_add, h₁.reaches]
  exact Finset.union_subset (h₁.confined i) (h₂.confined i)

end Turing.MultiTapeTM
