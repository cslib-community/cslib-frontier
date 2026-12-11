/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.GameTheory.Strategic.PotentialApproximation
import Mathlib.Tactic.NormNum

/-! Tests of rectangle-error orientation and a game without an exact potential. -/

open Cslib.GameTheory Cslib.GameTheory.CostGame Function

private def matchingPennies : CostGame Bool (fun _ => Bool) where
  cost i s :=
    if s false = s true then (if i then -1 else 1) else (if i then 1 else -1)

private theorem rectangleBound :
    matchingPennies.HasFourCycleBound (fun _ _ => 8) := by
  intro s i j hij a b
  cases i <;> cases j <;> try exact (hij rfl).elim
  all_goals
    cases h0 : s false <;> cases h1 : s true <;> cases a <;> cases b <;>
      norm_num [matchingPennies, Function.update_apply, h0, h1]

-- The final player is exact; the earlier player pays the rectangle budget.
example :
    matchingPennies.IsApproxPotential (fun i => if i then 0 else 8)
      (sweepCost matchingPennies [false, true] (fun _ => false)) := by
  have herr :
      (fun i : Bool =>
        (([false, true].drop ([false, true].idxOf i + 1)).map (fun _ => (8 : ℝ))).sum) =
        (fun i => if i then 0 else 8) := by
    funext i
    cases i <;> simp
  rw [← herr]
  exact rectangleBound.isApproxPotential_sweepCost [false, true] (by decide)
    (by intro i; cases i <;> simp) (fun _ => false)

-- The nonzero rectangle budget is essential: matching pennies has no exact potential.
example : ¬ ∃ Φ, matchingPennies.IsApproxPotential (fun _ => 0) Φ := by
  rintro ⟨Φ, hΦ⟩
  obtain ⟨s, hs⟩ := hΦ.exists_approxPureNash
  have h0 := hs false (!(s false))
  have h1 := hs true (!(s true))
  cases hs0 : s false <;> cases hs1 : s true <;>
    norm_num [matchingPennies, Function.update_apply, hs0, hs1] at h0 <;>
    norm_num [matchingPennies, Function.update_apply, hs0, hs1] at h1
