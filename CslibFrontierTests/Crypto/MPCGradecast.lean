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

Concrete `n = 1, t = 0`, `n = 4, t = 1`, `n = 7, t = 2`, and `n = 3, t = 1` execution witnesses for
Feldman–Micali Gradecast: non-vacuity checks, mixed-grade `(2, 1)`, `(1, 1)`, and `(1, 0)`
schedules, and `n = 3, t = 1` equivocation / grade-gap-2 counterexamples.
-/

public section

namespace CslibFrontierTests.Crypto.MPCGradecast

open Cslib.Crypto.Protocols.MPC.Gradecast

/-! ### 1. Non-Vacuity Witnesses (`n = 1, t = 0` and `n = 4, t = 1`) -/

example :
    let F : Finset (Fin 1) := ∅
    let sched : GradecastSchedule 1 Bool := {
      dealerInput := some true
      byzR1 := fun _ => none
      byzR2 := fun _ _ => none
      byzR3 := fun _ _ => none
    }
    3 * 0 < 1 ∧ F.card ≤ 0 ∧ (0 : Fin 1) ∉ F ∧
      gradecastOutput F 0 0 sched 0 = ⟨true, 2⟩ := by
  decide

example :
    let F : Finset (Fin 4) := {3}
    let sched : GradecastSchedule 4 Bool := {
      dealerInput := none
      byzR1 := fun _ => none
      byzR2 := fun _ _ => some true
      byzR3 := fun _ _ => some true
    }
    3 * 1 < 4 ∧ F.card ≤ 1 ∧ (0 : Fin 4) ∉ F ∧
      (∀ i : Fin 4, gradecastOutput F 0 1 sched i = ⟨false, 0⟩) := by
  decide

/-! ### 2. Mixed-Grade Schedules at `n = 4, t = 1` and `n = 7, t = 2` -/

/-- Four-party schedule (`F = {3}`, dishonest dealer) yielding grades `(2, 1, 1, _)`. -/
def mixedTwoOneSchedFourOne : GradecastSchedule 4 Bool where
  dealerInput := none
  byzR1 := fun i => if i = 0 ∨ i = 1 then some true else none
  byzR2 := fun _ i => if i = 0 ∨ i = 1 then some true else none
  byzR3 := fun _ i => if i = 0 then some true else none

example :
    gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne 0 = ⟨true, 2⟩ ∧
      gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne 1 = ⟨true, 1⟩ ∧
      gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne 2 = ⟨true, 1⟩ ∧
      round3HonestVote ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne 0 = some true ∧
      round3HonestVote ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne 1 = some true ∧
      round3HonestVote ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne 2 = none := by
  decide

/-- Four-party schedule (`F = {3}`, dishonest dealer) yielding grades `(0, 1, 0, _)`. -/
def mixedOneZeroSchedFourOne : GradecastSchedule 4 Bool where
  dealerInput := none
  byzR1 := fun i => if i = 0 ∨ i = 1 then some true else none
  byzR2 := fun _ i => if i = 0 then some true else none
  byzR3 := fun _ i => if i = 1 then some true else none

example :
    gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedOneZeroSchedFourOne 0 = ⟨false, 0⟩ ∧
      gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedOneZeroSchedFourOne 1 = ⟨true, 1⟩ ∧
      gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedOneZeroSchedFourOne 2 = ⟨false, 0⟩ := by
  decide

/-- Four-party schedule (`F = {3}`, dishonest dealer) yielding all honest grades `1`. -/
def mixedOneOneSchedFourOne : GradecastSchedule 4 Bool where
  dealerInput := none
  byzR1 := fun i => if i = 0 ∨ i = 1 then some true else none
  byzR2 := fun _ i => if i = 0 ∨ i = 1 then some true else none
  byzR3 := fun _ _ => none

example :
    gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedOneOneSchedFourOne 0 = ⟨true, 1⟩ ∧
      gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedOneOneSchedFourOne 1 = ⟨true, 1⟩ ∧
      gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedOneOneSchedFourOne 2 = ⟨true, 1⟩ := by
  decide

/-- Seven-party schedule (`F = {5, 6}`, dishonest dealer) yielding mixed grades `2` and `1`. -/
def mixedTwoOneSchedSevenTwo : GradecastSchedule 7 Bool where
  dealerInput := none
  byzR1 := fun i => if i.val < 3 then some true else none
  byzR2 := fun _ i => if i.val < 3 then some true else none
  byzR3 := fun _ i => if i = 0 then some true else none

example :
    gradecastOutput ({5, 6} : Finset (Fin 7)) 6 2 mixedTwoOneSchedSevenTwo 0 = ⟨true, 2⟩ ∧
      gradecastOutput ({5, 6} : Finset (Fin 7)) 6 2 mixedTwoOneSchedSevenTwo 1 = ⟨true, 1⟩ ∧
      gradecastOutput ({5, 6} : Finset (Fin 7)) 6 2 mixedTwoOneSchedSevenTwo 4 = ⟨true, 1⟩ := by
  decide

/-! ### 3. Tightness Counterexamples at `n = 3, t = 1` -/

example :
    ∃ sched : GradecastSchedule 3 Bool,
      round3HonestVote ({2} : Finset (Fin 3)) 2 1 sched 0 = some false ∧
        round3HonestVote ({2} : Finset (Fin 3)) 2 1 sched 1 = some true ∧
        gradecastOutput ({2} : Finset (Fin 3)) 2 1 sched 0 = ⟨false, 2⟩ ∧
        gradecastOutput ({2} : Finset (Fin 3)) 2 1 sched 1 = ⟨true, 2⟩ := by
  refine ⟨{
    dealerInput := some false
    byzR1 := fun i => if i = 0 then some false else some true
    byzR2 := fun _ i => if i = 0 then some false else some true
    byzR3 := fun _ i => if i = 0 then some false else some true
  }, ?_, ?_, ?_, ?_⟩ <;> decide

example :
    ∃ sched : GradecastSchedule 3 Bool,
      gradecastOutput ({2} : Finset (Fin 3)) 2 1 sched 0 = ⟨false, 2⟩ ∧
        gradecastOutput ({2} : Finset (Fin 3)) 2 1 sched 1 = ⟨false, 0⟩ := by
  refine ⟨{
    dealerInput := some false
    byzR1 := fun i => if i = 0 then some false else some true
    byzR2 := fun _ i => if i = 0 then some false else some true
    byzR3 := fun _ i => if i = 0 then some false else none
  }, ?_, ?_⟩ <;> decide

end CslibFrontierTests.Crypto.MPCGradecast
