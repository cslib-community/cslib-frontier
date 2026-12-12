/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorCallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow

/-!
# Numbered walk calls of a vector prefix

A vector walk keeps the source vertex as the shared cursor. Its terminal is
the fixed vertex zero at exponent zero. A numbered walk term checks the source,
spectators and terminal before forming the earlier vector context. Its group slack
bounds the decoded word and leaves room for the suspended caller.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib Cslib.Probability Cslib.LogSpaceEstimation NormalizedMoments
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open Matrix.FourthRootHierarchyParams

/-- The stored frame of a vector has the empty terminal suffix and exponent zero. -/
def VecTaskData.frame (v : VecTaskData) : RowFrameData :=
  ⟨v.role, v.role + 1, v.u, 0, 0, v.ss, []⟩

/-- The stored frame is the frame of the one-column table used in the vector prefix. -/
theorem VecTaskData.frame_ofTask {P : ℕ} (v : VecTask P) :
    (ofTask v).frame = RowFrameData.ofFrame v.frame := by
  simp only [frame, ofTask, RowFrameData.ofFrame, VecTask.frame, List.map_nil]

/-- Reconstruct the one-column frame within the vector's register budget. -/
theorem VecTaskData.budget_frame {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {v : α → VecTaskData} (hv : ComputableInSpace v enc encVecTaskData S) :
    ComputableInSpace (fun x => (v x).frame) enc encRowFrameData S :=
  let hr := encVecTaskData_role_budget hv
  encRowFrameData_mk_budget hr (budget_finite (fun j : Fin 3 => j + 1) hr)
    (encVecTaskData_u_budget hv) (budget_const 0) (budget_const 0)
    (encVecTaskData_ss_budget hv) (budget_const [])

/-- Test the walk at the shared source cursor and the fixed terminal zero. -/
def VecCallData.walkFits (a : VecCallData) (P m : ℕ) (w : List (Letter 3)) (x : ℕ) : Bool :=
  let F := a.task.frame
  let σ := a.environment
  F.sourceFits P m w σ x && F.terminalFits P m 0 w σ 0

/-- The earlier task and its moved environment depend on the word and clock. -/
def VecCallData.walkTarget (a : VecCallData) (P clock : ℕ) (w : List (Letter 3)) : VecCallData :=
  ⟨a.task, clock, a.task.frame.move P 0 w a.environment⟩

/-- The target uses the earlier clock chosen by the walk schedule. -/
@[simp] theorem VecCallData.walkTarget_clock (a : VecCallData) (P clock : ℕ)
    (w : List (Letter 3)) : (a.walkTarget P clock w).clock = clock := by simp [walkTarget]

/-- Test the current cursor before requesting the earlier vector task. -/
@[expose] def VecCallData.walkCall (a : VecCallData) (P m clock : ℕ) (w : List (Letter 3))
    (x : ℕ) : Option VecCallData :=
  if a.walkFits P m w x then some (a.walkTarget P clock w) else none

open Classical in
/-- The stored walk agrees with the tests and the environment move of the numbered word. -/
theorem VecCallData.walkCall_ofTask {P : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8} (v : VecTask P)
    (M clock : ℕ) (w : List (Letter 3)) (σ : Environment P 3) (x : ZMod P) :
    (⟨.ofTask v, M, ofEnv σ⟩ : VecCallData).walkCall P HP.m clock w x.val =
      if v.frame.SourceFits (copyBase P HP) (w.map Letter.wrapped) σ x ∧
          v.frame.TerminalFits (copyBase P HP) 0 (w.map Letter.wrapped) σ 0 then
        some ⟨.ofTask v, clock, ofEnv (v.frame.move 0 (w.map Letter.wrapped) σ)⟩
      else none := by
  unfold walkCall walkFits walkTarget
  simp only [VecTaskData.frame_ofTask, RowFrameData.move_ofFrame, Bool.and_eq_true]
  have h0 := RowFrameData.terminalFits_ofFrame (HP := HP) v.frame 0 w σ (0 : ZMod P)
  rw [ZMod.val_zero] at h0
  simp only [RowFrameData.sourceFits_ofFrame (HP := HP), h0]

/-- Compute the walk guard using the context and the shared cursor. -/
theorem VecCallData.budget_walkFits {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {a : α → VecCallData} {π cursor : α → ℕ} {w : α → List (Letter 3)} (m : ℕ)
    (ha : ComputableInSpace a enc encVecCallData S) (hP : ComputableInSpace π enc encNat S)
    (hw : ComputableInSpace w enc (encWord 3) S)
    (hx : ComputableInSpace cursor enc encNat S) :
    ComputableInSpace (fun x => (a x).walkFits (π x) m (w x) (cursor x)) enc encBool S :=
  let hF := VecTaskData.budget_frame (encVecCallData_task_budget ha)
  let hσ := encVecCallData_environment_budget ha
  budget_boolAnd (RowFrameData.budget_sourceFits m hF hP hw hσ hx)
    (RowFrameData.budget_terminalFits m hF hP (budget_const 0) hw hσ (budget_const 0))

/-- Reconstruct the earlier vector context within the register budget. -/
theorem VecCallData.budget_walkTarget {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {a : α → VecCallData} {π clock : α → ℕ} {w : α → List (Letter 3)}
    (ha : ComputableInSpace a enc encVecCallData S) (hP : ComputableInSpace π enc encNat S)
    (hc : ComputableInSpace clock enc encNat S) (hw : ComputableInSpace w enc (encWord 3) S) :
    ComputableInSpace (fun x => (a x).walkTarget (π x) (clock x) (w x)) enc encVecCallData S :=
  let ht := encVecCallData_task_budget ha
  let hF := VecTaskData.budget_frame ht
  let hσ := encVecCallData_environment_budget ha
  encVecCallData_mk_budget ht hc (RowFrameData.budget_move hF hP (budget_const 0) hw hσ)

/-- Both tests and the moved vector context use the shared register budget. -/
theorem VecCallData.budget_walkCall {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {a : α → VecCallData} {π clock cursor : α → ℕ} {w : α → List (Letter 3)} (m : ℕ)
    (ha : ComputableInSpace a enc encVecCallData S) (hP : ComputableInSpace π enc encNat S)
    (hc : ComputableInSpace clock enc encNat S) (hw : ComputableInSpace w enc (encWord 3) S)
    (hx : ComputableInSpace cursor enc encNat S) :
    ComputableInSpace (fun x => (a x).walkCall (π x) m (clock x) (w x) (cursor x))
      enc (encOption encVecCallData) S :=
  budget_ite (budget_walkFits m ha hP hw hx) (budget_optionSome (budget_walkTarget ha hP hc hw))
    (budget_const none)

/-- The difference, numbered word and sign of a vector line in a slack group. All vector
lines have scale zero, so the same walk index serves each line. -/
structure VecWalkTerm where
  /-- Index of the difference from the most recent budget. -/
  difference : ℕ
  /-- Number of the wrapped word. -/
  word : ℕ
  /-- Select the newer budget for a positive term, and the older budget otherwise. -/
  positive : Bool

/-- Frame the two binary indices before the sign bit. -/
enc_structure encVecWalkTerm : VecWalkTerm where
  difference : encNat, word : encNat, positive : encBool

/-- The selected word and earlier clock, reconstructed before testing the cursor. -/
structure VecWalkPlan where
  /-- Budget of the earlier vector task. -/
  clock : ℕ
  /-- Wrapped letters in the scheduled walk. -/
  word : List (Letter 3)

noncomputable section

/-- Frame the binary clock before the encoded word. -/
enc_structure encVecWalkPlan : VecWalkPlan where
  clock : encNat, word : (encWord 3)

end

namespace VecWalkTerm

/-- Select the table budget of the signed walk term. -/
@[expose] def clock (q : VecWalkTerm) (M d : ℕ) : ℕ :=
  slackBudget M (fun _ : Unit => 0) d () q.difference + if q.positive then 1 else 0

/-- The scheduled number of steps, capped to fit the group even at invalid indices. -/
def steps (q : VecWalkTerm) (walk M d : ℕ) : ℕ :=
  min (slackSteps walk M (fun _ : Unit => 0) d () q.difference) (4 * walk * d)

/-- The cap leaves the scheduled length unchanged for an included difference. -/
theorem steps_of_diff_lt (q : VecWalkTerm) {walk M d : ℕ}
    (h : q.difference < slackCount M (fun _ : Unit => 0) d ()) :
    q.steps walk M d = slackSteps walk M (fun _ : Unit => 0) d () q.difference :=
  min_eq_left (slackSteps_le h)

/-- An admitted difference leaves the group's slack at either sign. -/
theorem clock_add_slack_le (q : VecWalkTerm) {M d : ℕ}
    (h : q.difference < slackCount M (fun _ : Unit => 0) d ()) :
    q.clock M d + d ≤ M := by
  have hb := slackBudget_succ_add_slack_le h
  unfold clock
  split_ifs <;> omega

/-- Decode only terms inside the group and inside the word range. The cap bounds
workspace even on invalid difference indices. -/
noncomputable def plan (q : VecWalkTerm) (M walk d : ℕ) : Option VecWalkPlan :=
  let n := q.steps walk M d
  if decide (q.difference < slackCount M (fun _ : Unit => 0) d ()) &&
      decide (q.word < letterCount 3 ^ n) then
    some ⟨q.clock M d, wordOfNat 3 n q.word⟩
  else none

/-- An admitted walk leaves the group slack available and has bounded word length. -/
theorem plan_bounds (q : VecWalkTerm) (M walk d : ℕ) {p : VecWalkPlan}
    (h : q.plan M walk d = some p) : p.clock + d ≤ M ∧ p.word.length ≤ 4 * walk * d := by
  unfold plan at h
  dsimp only at h
  split at h
  · rename_i htest
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at htest
    obtain rfl := Option.some.inj h
    refine ⟨q.clock_add_slack_le htest.1, ?_⟩
    rw [length_wordOfNat]
    exact Nat.min_le_right ..
  · cases h

/-- Interpret the planned walk at the current cursor. -/
@[expose] noncomputable def visit (q : VecWalkTerm) (a : VecCallData) (P m walk d x : ℕ) :
    Option VecCallData :=
  (q.plan a.clock walk d).bind fun p => a.walkCall P m p.clock p.word x

/-- For an admitted difference, the numbered word has exactly the walk schedule's length. -/
theorem visit_of_diff_lt (q : VecWalkTerm) (a : VecCallData) (P m walk d x : ℕ)
    (h : q.difference < slackCount a.clock (fun _ : Unit => 0) d ()) :
    let n := slackSteps walk a.clock (fun _ : Unit => 0) d () q.difference
    q.visit a P m walk d x =
      if q.word < letterCount 3 ^ n then
        a.walkCall P m (q.clock a.clock d) (wordOfNat 3 n q.word) x
      else none := by
  by_cases hw : q.word < letterCount 3 ^ slackSteps walk a.clock (fun _ : Unit => 0) d ()
      q.difference <;>
    simp [visit, plan, q.steps_of_diff_lt (walk := walk) h, h, hw]

/-- An index outside the range of differences does not visit a child table. -/
theorem visit_of_not_diff_lt (q : VecWalkTerm) (a : VecCallData) (P m walk d x : ℕ)
    (h : ¬q.difference < slackCount a.clock (fun _ : Unit => 0) d ()) :
    q.visit a P m walk d x = none := by
  simp [visit, plan, h]

/-- The clock of every returned vector call leaves the group's slack available. -/
theorem visit_clock_add_slack_le (q : VecWalkTerm) (a b : VecCallData) (P m walk d x : ℕ)
    (h : q.visit a P m walk d x = some b) : b.clock + d ≤ a.clock := by
  obtain ⟨p, hp, hb⟩ := Option.bind_eq_some_iff.mp h
  unfold VecCallData.walkCall at hb
  split at hb
  · obtain rfl := Option.some.inj hb
    exact (q.plan_bounds a.clock walk d hp).1
  · cases hb

section Space

variable {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
  {q : α → VecWalkTerm} {M d : α → ℕ}

private theorem budget_last (hM : ComputableInSpace M enc encNat S)
    (hd : ComputableInSpace d enc encNat S) :
    ComputableInSpace (fun x => lastBudget (M x) (d x) 2 0) enc encNat S :=
  (budget_natMin (budget_natSub hM hd) (budget_natSub hM (budget_const 2))).of_enc_eq
    fun x => by
      apply congrArg encNat
      unfold lastBudget scaleCutoff
      omega

private theorem budget_baseClock (hq : ComputableInSpace q enc encVecWalkTerm S)
    (hM : ComputableInSpace M enc encNat S) (hd : ComputableInSpace d enc encNat S) :
    ComputableInSpace (fun x => slackBudget (M x) (fun _ : Unit => 0) (d x) () (q x).difference)
      enc encNat S :=
  budget_natSub (budget_natSub (budget_last hM hd) (budget_const 1))
    (encVecWalkTerm_difference_budget hq)

/-- The capped length fits the budget for decoding the word and shifting its line digits. -/
theorem budget_steps (walk : ℕ) (hq : ComputableInSpace q enc encVecWalkTerm S)
    (hM : ComputableInSpace M enc encNat S) (hd : ComputableInSpace d enc encNat S) :
    ComputableInSpace (fun x => (q x).steps walk (M x) (d x)) enc encNat S :=
  budget_natMin (budget_natMul (budget_const 2) (budget_natMul (budget_const walk)
    (budget_natSub hM (budget_natAdd (budget_baseClock hq hM hd) (budget_const 1)))))
    (budget_natMul (budget_const (4 * walk)) hd)

end Space

/-- Reconstruct the earlier clock and scheduled word without reading the cursor. -/
theorem budget_plan {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {q : α → VecWalkTerm} {M d : α → ℕ} (walk : ℕ)
    (hq : ComputableInSpace q enc encVecWalkTerm S) (hM : ComputableInSpace M enc encNat S)
    (hd : ComputableInSpace d enc encNat S) (hslack : d ≼ S) :
    ComputableInSpace (fun x => (q x).plan (M x) walk (d x)) enc (encOption encVecWalkPlan) S := by
  let hlast := budget_last hM hd
  let hprev := budget_last hM (budget_natMul (budget_const 2) hd)
  let hdiff := encVecWalkTerm_difference_budget hq
  let hword := encVecWalkTerm_word_budget hq
  have hcount := budget_natLt hdiff (budget_natSub hlast hprev)
  have hc := budget_natAdd (budget_baseClock hq hM hd)
    (budget_ite (encVecWalkTerm_positive_budget hq) (budget_const 1) (budget_const 0))
  have hn := budget_steps walk hq hM hd
  have hNb : (fun y => (q y).steps walk (M y) (d y)) ≼ S :=
    (BigOLe.of_le fun _ => min_le_right _ _).trans (.const_mul (4 * walk) hslack)
  have hpow := budget_natPow_constBase (letterCount 3) hn hNb
  have hw := budget_wordOfNat (J := 3) hn hNb hword
  exact budget_ite (budget_boolAnd hcount (budget_natLt hword hpow))
    (budget_optionSome (encVecWalkPlan_mk_budget hc hw)) (budget_const none)

end VecWalkTerm

end Matrix.HierarchyParams.H4RankEnvironment
