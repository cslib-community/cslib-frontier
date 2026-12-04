/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Distributed.Byzantine.Gradecast

/-!
# Tests for `CslibFrontier.Computability.Distributed.Byzantine.Gradecast`

Concrete execution witnesses (`n = 4, t = 1` honest-dealer `none`, mixed `(2, 1, 1)` and `(0, 1, 0)`
schedules), `n = 6, t = 1` tie-handling witness for `decideOutput`, `n = 7, t = 1` threshold
difference witness (`t + 1 = 2 < ⌈7 / 3⌉ = 3`), and `n = 3, t = 1` agreement and grade-gap-2
counterexamples.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.Gradecast

open Cslib.Distributed.Byzantine.Gradecast

/-! ### 1. Honest-Dealer `none` Witness (`n = 4, t = 1`) -/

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

/-! ### 2. Mixed-Grade Schedules (`n = 4, t = 1`) and Deviation Boundaries (`n = 6, 7`) -/

private def mixedTwoOneSchedFourOne : GradecastSchedule 4 Bool where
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

private def mixedOneZeroSchedFourOne : GradecastSchedule 4 Bool where
  dealerInput := none
  byzR1 := fun i => if i = 0 ∨ i = 1 then some true else none
  byzR2 := fun _ i => if i = 0 then some true else none
  byzR3 := fun _ i => if i = 1 then some true else none

example :
    gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedOneZeroSchedFourOne 0 = ⟨false, 0⟩ ∧
      gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedOneZeroSchedFourOne 1 = ⟨true, 1⟩ ∧
      gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedOneZeroSchedFourOne 2 = ⟨false, 0⟩ := by
  decide

-- Uniqueness tie-breaking boundary: two values both reach `t + 1 = 2`, yielding grade `0`.
example :
    decideOutput 1
        (fun i : Fin 6 => if i.val < 2 then some true else if i.val < 4 then some false else none) =
      ⟨false, 0⟩ := by
  decide

-- Deviation 1 boundary (`n = 7, t = 1`): `t + 1 = 2 < ⌈7 / 3⌉ = 3` yields grade `1` from `2` votes.
example :
    decideOutput 1 (fun i : Fin 7 => if i.val < 2 then some true else none) = ⟨true, 1⟩ := by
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

end CslibFrontierTests.Distributed.Gradecast
