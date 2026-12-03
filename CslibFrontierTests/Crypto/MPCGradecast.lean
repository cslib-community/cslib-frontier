/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.Gradecast

/-!
# Tests for `CslibFrontier.Crypto.Protocols.MPC.Gradecast`

Concrete `n = 4, t = 1`, `n = 7, t = 2`, and `n = 3, t = 1` execution tests for Feldman–Micali
Gradecast: quorum thresholds, honest-dealer validity, mixed-grade `(2, 1)` and `(1, 0)` schedules,
unique round-3 votes, consistency, grade gap `≤ 1`, and `n = 3, t = 1` negative witnesses.
-/

public section

namespace CslibFrontierTests.Crypto.MPCGradecast

open Cslib.Crypto.Protocols.MPC.Gradecast

/-! ### 1. Threshold & Honest Validity Witnesses (`n = 4, t = 1` and `n = 7, t = 2`) -/

theorem threshold_witnesses :
    gradeTwoThreshold 4 1 = 3 ∧
      gradeOneThreshold 1 = 2 ∧
      gradeTwoThreshold 7 2 = 5 ∧
      gradeOneThreshold 2 = 3 ∧
      gradeTwoThreshold 3 1 = 2 ∧
      gradeOneThreshold 1 = gradeTwoThreshold 3 1 := by
  decide

theorem honest_validity_four_one (i : Fin 4) :
    let F : Finset (Fin 4) := {3}
    let sched : GradecastSchedule 4 Bool := {
      dealerInput := some true
      byzR1 := fun _ => none
      byzR2 := fun _ _ => none
      byzR3 := fun _ _ => none
    }
    gradecastOutput F 0 1 sched i = ⟨true, 2⟩ :=
  validity (by decide : 3 * 1 < 4) (by decide : ({3} : Finset (Fin 4)).card ≤ 1)
    (by decide : (0 : Fin 4) ∉ ({3} : Finset (Fin 4))) _ rfl i

theorem honest_validity_seven_two (i : Fin 7) :
    let F : Finset (Fin 7) := {5, 6}
    let sched : GradecastSchedule 7 (Fin 5) := {
      dealerInput := some 3
      byzR1 := fun _ => none
      byzR2 := fun _ _ => some 4
      byzR3 := fun _ _ => some 1
    }
    gradecastOutput F 0 2 sched i = ⟨3, 2⟩ :=
  validity (by decide : 3 * 2 < 7) (by decide : ({5, 6} : Finset (Fin 7)).card ≤ 2)
    (by decide : (0 : Fin 7) ∉ ({5, 6} : Finset (Fin 7))) _ rfl i

/-! ### 2. Mixed-Grade Schedules (`(2, 1)` and `(1, 0)`) at `n = 4, t = 1` -/

/-- Mixed `(2, 1)` schedule at `n = 4, t = 1` with Byzantine party `3`. -/
def mixedTwoOneSchedFourOne : GradecastSchedule 4 Bool where
  dealerInput := none
  byzR1 := fun i => if i = 0 ∨ i = 1 then some true else none
  byzR2 := fun _ i => if i = 0 ∨ i = 1 then some true else none
  byzR3 := fun _ i => if i = 0 then some true else none

theorem mixed_two_one_four_one :
    gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne 0 = ⟨true, 2⟩ ∧
      gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne 1 = ⟨true, 1⟩ ∧
      gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne 2 = ⟨true, 1⟩ ∧
      round3HonestVote ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne 0 = some true ∧
      round3HonestVote ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne 1 = some true ∧
      round3HonestVote ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne 2 = none := by
  decide

theorem mixed_two_one_theorems_four_one (i j : Fin 4) :
    ((gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne j).val = true ∧
      1 ≤ (gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne j).grade.val) ∧
    (((gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne i).grade.val : ℤ) -
      (gradecastOutput ({3} : Finset (Fin 4)) 3 1
        mixedTwoOneSchedFourOne j).grade.val).natAbs ≤ 1 := by
  have h0 : gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne 0 = ⟨true, 2⟩ :=
    mixed_two_one_four_one.left
  exact ⟨consistency (by decide : 3 * 1 < 4) (by decide : ({3} : Finset (Fin 4)).card ≤ 1)
    3 mixedTwoOneSchedFourOne h0 j,
    grade_gap_le_one (by decide : 3 * 1 < 4) (by decide : ({3} : Finset (Fin 4)).card ≤ 1)
      3 mixedTwoOneSchedFourOne i j⟩

/-- Mixed `(1, 0)` schedule at `n = 4, t = 1` with Byzantine party `3`. -/
def mixedOneZeroSchedFourOne : GradecastSchedule 4 Bool where
  dealerInput := none
  byzR1 := fun i => if i = 0 ∨ i = 1 then some true else none
  byzR2 := fun _ i => if i = 0 then some true else none
  byzR3 := fun _ i => if i = 1 then some true else none

theorem mixed_one_zero_four_one :
    gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedOneZeroSchedFourOne 0 = ⟨false, 0⟩ ∧
      gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedOneZeroSchedFourOne 1 = ⟨true, 1⟩ ∧
      gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedOneZeroSchedFourOne 2 = ⟨false, 0⟩ := by
  decide

/-! ### 3. Mixed-Grade Schedule at `n = 7, t = 2` -/

/-- Mixed `(2, 1)` schedule at `n = 7, t = 2` with Byzantine parties `{5, 6}`. -/
def mixedTwoOneSchedSevenTwo : GradecastSchedule 7 Bool where
  dealerInput := none
  byzR1 := fun i => if i.val < 3 then some true else none
  byzR2 := fun _ i => if i.val < 3 then some true else none
  byzR3 := fun _ i => if i = 0 then some true else none

theorem mixed_two_one_seven_two :
    gradecastOutput ({5, 6} : Finset (Fin 7)) 6 2 mixedTwoOneSchedSevenTwo 0 = ⟨true, 2⟩ ∧
      gradecastOutput ({5, 6} : Finset (Fin 7)) 6 2 mixedTwoOneSchedSevenTwo 1 = ⟨true, 1⟩ ∧
      gradecastOutput ({5, 6} : Finset (Fin 7)) 6 2 mixedTwoOneSchedSevenTwo 4 = ⟨true, 1⟩ := by
  decide

/-! ### 4. Tightness Counterexamples at `n = 3, t = 1` -/

theorem negative_equivocation_three_one :
    ∃ sched : GradecastSchedule 3 Bool,
      gradecastOutput ({2} : Finset (Fin 3)) 2 1 sched 0 ≠
        gradecastOutput ({2} : Finset (Fin 3)) 2 1 sched 1 ∧
      (gradecastOutput ({2} : Finset (Fin 3)) 2 1 sched 0).grade = 2 ∧
      (gradecastOutput ({2} : Finset (Fin 3)) 2 1 sched 1).grade = 2 := by
  obtain ⟨sched, _, _, h0, h1⟩ := equivocation_three_one
  refine ⟨sched, ?_, ?_, ?_⟩ <;> simp [h0, h1]

theorem negative_grade_gap_three_one :
    ∃ sched : GradecastSchedule 3 Bool,
      1 < (((gradecastOutput ({2} : Finset (Fin 3)) 2 1 sched 0).grade.val : ℤ) -
        (gradecastOutput ({2} : Finset (Fin 3)) 2 1 sched 1).grade.val).natAbs := by
  obtain ⟨sched, h0, h1⟩ := grade_gap_two_three_one
  refine ⟨sched, ?_⟩
  simp [h0, h1]

end CslibFrontierTests.Crypto.MPCGradecast
