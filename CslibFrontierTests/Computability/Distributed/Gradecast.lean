/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Distributed.Byzantine.GradecastPolyTime
import CslibFrontier.Computability.Distributed.Byzantine.GradedVSS
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for `Gradecast`, `GradecastPolyTime`, and `GradedVSS`

Concrete execution witnesses (`n = 4, t = 1` honest-dealer `none`, mixed `(2, 1, 1)` and `(0, 1, 0)`
schedules), `n = 6, t = 1` tie-handling witness for `decideOutput`, `n = 7, t = 1` threshold
difference witness (`t + 1 = 2 < ⌈7 / 3⌉ = 3`), `n = 3, t = 1` agreement and grade-gap-2
counterexamples, message-bound `k` truncation boundary witnesses (`v.length ≤ k` vs.
`v.length > k`), executable list-step witnesses (`truncateInboxList`, `round3VoteStep`,
`decideOutputStep`), and `GradedVSS` positive and negative verification witnesses over `ZMod 5`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.Gradecast

open Cslib.Distributed.Byzantine.Gradecast
open Cslib.Distributed.Byzantine.GradedVSS

/-! ### 1. Honest-Dealer `none` Witness (`n = 4, t = 1`) -/

example :
    let F : Finset (Fin 4) := {3}
    let sched : GradecastSchedule (Fin 4) Bool := {
      dealerInput := none
      byzR1 := fun _ => none
      byzR2 := fun _ _ => some true
      byzR3 := fun _ _ => some true
    }
    ∀ i : Fin 4, gradecastOutput F 0 1 sched i = ⟨false, 0⟩ := by
  decide

/-! ### 2. Mixed-Grade Schedules (`n = 4, t = 1`) and Deviation Boundaries (`n = 6, 7`) -/

private def mixedTwoOneSchedFourOne : GradecastSchedule (Fin 4) Bool where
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

private def mixedOneZeroSchedFourOne : GradecastSchedule (Fin 4) Bool where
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
    ∃ sched : GradecastSchedule (Fin 3) Bool,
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
    ∃ sched : GradecastSchedule (Fin 3) Bool,
      gradecastOutput ({2} : Finset (Fin 3)) 2 1 sched 0 = ⟨false, 2⟩ ∧
        gradecastOutput ({2} : Finset (Fin 3)) 2 1 sched 1 = ⟨false, 0⟩ := by
  refine ⟨{
    dealerInput := some false
    byzR1 := fun i => if i = 0 then some false else some true
    byzR2 := fun _ i => if i = 0 then some false else some true
    byzR3 := fun _ i => if i = 0 then some false else none
  }, ?_, ?_⟩ <;> decide

/-! ### 4. Message-Bound `k` Truncation and Executable List-Step Witnesses -/

-- Honest dealer within `k = 2` succeeds despite oversized Byzantine messages (5 bits).
example :
    let F : Finset (Fin 4) := {3}
    let sched : GradecastSchedule (Fin 4) (List Bool) := {
      dealerInput := some [true, false]
      byzR1 := fun _ => some [false, false, false, false, false]
      byzR2 := fun _ _ => some [false, false, false, false, false]
      byzR3 := fun _ _ => some [false, false, false, false, false]
    }
    (∀ i : Fin 4, boundedGradecastOutput 2 F 0 1 sched i = ⟨[true, false], 2⟩) ∧
      boundedGradecastHonestBitsSent 2 F 0 1 sched = 56 := by
  decide

-- Sharpness of `v.length ≤ k` in `boundedGradecast_validity`: a 3-bit dealer message under `k = 2`
-- is truncated to its 2-bit prefix `[true, false] ≠ [true, false, true]`.
example :
    let F : Finset (Fin 4) := {3}
    let sched : GradecastSchedule (Fin 4) (List Bool) := {
      dealerInput := some [true, false, true]
      byzR1 := fun _ => none
      byzR2 := fun _ _ => none
      byzR3 := fun _ _ => none
    }
    boundedGradecastOutput 2 F 0 1 sched 0 = ⟨[true, false], 2⟩ ∧
      boundedGradecastOutput 2 F 0 1 sched 0 ≠ ⟨[true, false, true], 2⟩ := by
  decide

-- Executable multi-tape TM target functions (`truncateInboxList`, `round3VoteStep`,
-- `decideOutputStep`) on multi-bit inputs and tie-breaking boundaries.
example :
    truncateInboxList 2 [some [true, false, true], none, some [false]] =
        [some [true, false], none, some [false]] ∧
      round3VoteStep ⟨4, 1, [some [true, false], some [true, false], some [true, false], none]⟩ =
        some [true, false] ∧
      decideOutputStep ⟨4, 1, [some [true, false], some [true, false], none, none]⟩ =
        ⟨[true, false], 1⟩ ∧
      decideOutputStep
          ⟨6, 1, [some [true], some [true], some [false], some [false], none, none]⟩ =
        ⟨[], 0⟩ := by
  decide

/-! ### 5. `GradedVSS` Non-Vacuity Witnesses (`n = 4, t = 1` over `ZMod 5`) -/

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def evalPtsFour : Fin 4 ↪ ZMod 5 :=
  ⟨fun i => (i.val + 1 : ZMod 5), by decide⟩

private def emptyByzGradecast {Val : Type*} : ByzGradecastTable (Fin 4) Val where
  byzR1 _ := none
  byzR2 _ _ := none
  byzR3 _ _ := none

-- Positive witness: an honest dealer sharing secret `3 : ZMod 5` achieves verification grade `2`
-- and every honest party recovers `3` across arbitrary `GradedR` schedules.
example (byz : GradedSVByz (Fin 4) (ZMod 5) 1) (rsched : GradedRSchedule (Fin 4) (ZMod 5) 1) :
    let F : Finset (Fin 4) := {3}
    let f : BivarPoly (ZMod 5) 1 := ⟨fun i j => if i = 0 ∧ j = 0 then 3 else 1⟩
    let sched : GradedSVSchedule (Fin 4) (ZMod 5) 1 := ⟨f, byz⟩
    (∀ i : Fin 4, gradedSVOutput evalPtsFour F 0 sched i = 2) ∧
      (∀ i ∉ F, gradedROutput evalPtsFour F 0 sched rsched i = 3) := by
  intro F f sched
  have h3t : 3 * 1 < Fintype.card (Fin 4) := by decide
  have hF : F.card ≤ 1 := by decide
  have hd : (0 : Fin 4) ∉ F := by decide
  have hacc : ∀ i : Fin 4, gradedSVOutput evalPtsFour F 0 sched i = 2 :=
    fun i => gradedSV_acceptance h3t evalPtsFour hF hd sched i
  obtain ⟨a, hrec, hsec⟩ := gradedVSS_verifiability h3t evalPtsFour hF 0 sched
    (show 1 ≤ (gradedSVOutput evalPtsFour F 0 sched 0).val by rw [hacc 0]; decide)
  have ha : a = 3 := (hsec hd).trans (by simp [sched, f, BivarPoly.secret])
  exact ⟨hacc, fun i hi => (hrec rsched i hi).trans ha⟩

-- Negative boundary witness: a faulty dealer sending no Step-2 shares yields verification grade `0`
-- at every party (`gradedSVOutput` is not vacuously `2`).
example :
    let F : Finset (Fin 4) := {3}
    let byz : GradedSVByz (Fin 4) (ZMod 5) 1 := {
      byzStep2 := fun _ => none
      byzStep3 := fun _ _ => none
      byzStep4 := fun _ _ => emptyByzGradecast
      byzStep5 := fun _ _ => emptyByzGradecast
      byzStep6 := fun _ => emptyByzGradecast
      byzStep7 := fun _ => emptyByzGradecast
      byzStep8 := fun _ _ => true
      byzStep9 := fun _ _ => false
    }
    let sched : GradedSVSchedule (Fin 4) (ZMod 5) 1 := ⟨⟨fun _ _ => 0⟩, byz⟩
    ∀ i : Fin 4, gradedSVOutput evalPtsFour F 3 sched i = 0 := by
  intro F byz sched i
  have h3t : 3 * 1 < Fintype.card (Fin 4) := by decide
  have hF : F.card ≤ 1 := by decide
  have h8hon : ∀ g ∉ F, step8BadshareHonest evalPtsFour F 3 sched g = true := by
    intro g hg
    have h2 : step2Share evalPtsFour F 3 sched g = none := by simp [step2Share, F, sched, byz]
    have h4inp : step4DisagreeInput evalPtsFour F 3 sched g g = some () := by
      simp [step4DisagreeInput, h2]
    have h4acc : (step4Out evalPtsFour F 3 sched g g g).grade = 2 :=
      congrArg GradecastOutput.grade (validity h3t hF hg _ h4inp g)
    have h6some : step6BadshareInput evalPtsFour F 3 sched g = some () := by
      dsimp only [step6BadshareInput]
      split_ifs with h
      · rfl
      · exact absurd ⟨g, g, h4acc, Or.inr (Or.inl ⟨rfl, by simp [h2]⟩)⟩ h
    simp [step8BadshareHonest, h6some]
  have h9hon : ∀ s ∉ F, step9RecoverableHonest evalPtsFour F 3 sched s = false := by
    intro s _
    simp only [step9RecoverableHonest, decide_eq_false_iff_not, not_le]
    have hsub : Finset.univ \ F ⊆
        Finset.univ.filter fun u : Fin 4 => step8Inbox evalPtsFour F 3 sched s u = true := by
      intro u hu
      have huF := (Finset.mem_sdiff.mp hu).2
      simp [step8Inbox, huF, h8hon u huF]
    have hcard : (Finset.univ \ F).card = 3 := by decide
    have := Finset.card_le_card hsub
    omega
  have hcnt0 : (Finset.univ.filter fun s : Fin 4 =>
      step9Inbox evalPtsFour F 3 sched i s = true).card = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun s _ => ?_)
    by_cases hs : s ∈ F
    · simp [step9Inbox, hs, sched, byz]
    · simp [step9Inbox, hs, h9hon s hs]
  simp [gradedSVOutput, hcnt0]

end CslibFrontierTests.Distributed.Gradecast
