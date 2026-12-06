/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)
-- vendored: `ConfinedRun.confined` is stated with the cells visited by a run path since cslib #1122

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RepeatUntilBlank
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-!
# Confined runs

The addition of Christian Reitwiessner's branch `crei/tidy-universal` to
`Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RepeatUntilBlank`: a run between two
configurations that keeps every head within a window, which loops built like
`Turing.MultiTapeTM.repeatUntilBlank` accumulate round by round. The branch also reproves
`Turing.MultiTapeTM.transformsTapes_repeatUntilBlank` through confined runs; that proof is not
copied.

A short excursion stays within the distance its heads can travel. Successive excursions
within one interval compose without increasing the radius.

## Main definitions

* `Turing.MultiTapeTM.ConfinedRun`: a run of a given length, with every head within `[-r, r]`.
-/

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

/-- `M` runs from `start` to `finish` in `steps` steps, with every head within `[-r, r]`. -/
public structure ConfinedRun (M : MultiTapeTM k Symbol State)
    (start finish : Cfg k Symbol State input) (steps r : ℕ) : Prop where
  reaches : M.runFrom start steps = finish
  confined : ∀ l,
    (MultiTapeNTM.RunPath.ofDeterministic M start steps).visitedByTapeHead l ⊆
      Finset.Icc (-(r : ℤ)) (r : ℤ)

-- upstream: candidate
variable {tm : MultiTapeTM k Symbol State} {start mid finish : Cfg k Symbol State input} {a b r : ℕ}

/-- A run fits in a common interval if its duration fits in the margin from every initial head. -/
public theorem ConfinedRun.of_time (h : tm.runFrom start a = finish)
    (hmargin : ∀ i, |start.workTapePos i| + a ≤ (r : ℤ)) :
    ConfinedRun tm start finish a r := by
  refine ⟨h, fun i => tm.visitedByTapeHead_subset start fun m hm => ?_⟩
  have hd := abs_le.mp (tm.workTapePos_runFrom_abs_sub_le start m i)
  have hstart := hmargin i
  have := abs_le.mp (le_refl |start.workTapePos i|)
  rw [Finset.mem_Icc]
  omega

/-- Concatenating runs in the same interval takes the union of their visited cells. -/
public theorem ConfinedRun.trans (h₁ : ConfinedRun tm start mid a r)
    (h₂ : ConfinedRun tm mid finish b r) : ConfinedRun tm start finish (a + b) r := by
  refine ⟨by rw [runFrom_add, h₁.reaches, h₂.reaches], fun i => ?_⟩
  rw [visitedByTapeHead_add, h₁.reaches]
  exact Finset.union_subset (h₁.confined i) (h₂.confined i)

end Turing.MultiTapeTM
