/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ColumnGateDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ColumnMultiplierDigits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcGuard
public import CslibFrontier.Computability.StreamArithmetic.NumSchedule
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind

/-!
# Guarded row estimates

The output request checks the table budget and, for masked tasks, tests the
terminal usage mask. A rejected request returns zero without reading any row
or column digits. A narrow task multiplies its row output by the incoming
gate and the terminal multiplier, with the original row output unit.
The procedure run threads the shared state through the selected digit readers.
The workspace theorem composes those readers with the certified numeric stack.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Probability Cslib.SignedDigitStream Cslib.StreamArithmetic
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open Matrix.FourthRootHierarchyParams

/-- Test the precision guard with the caller's budget, rank and exponents. -/
theorem budget_taskOpen {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {M r a u : α → ℕ}
    (A : ℕ) (hM : ComputableInSpace M enc encNat S) (hr : ComputableInSpace r enc encNat S)
    (ha : ComputableInSpace a enc encNat S) (hu : ComputableInSpace u enc encNat S) :
    ComputableInSpace (fun x => decide (Open A (M x) (r x) (a x) (u x))) enc encBool S :=
  budget_natLt (budget_natMul (budget_const 16)
    (budget_natAdd (budget_natAdd (budget_natMul (budget_const 2) ha)
      (budget_natMul (budget_const 2) hu)) (budget_natMul (budget_const A) hr))) hM

namespace RowTaskData

private def rank {m : ℕ} (τ : RowTaskData m) (rounds : ℕ) : ℕ :=
  1 + stageLag rounds * τ.stage + τ.kind.depth rounds + if τ.prep then 0 else 1

/-- Test whether the stored task fits the estimator's budget at its rank and frame. -/
def isOpen {m : ℕ} (τ : RowTaskData m) (rounds A M : ℕ) : Bool :=
  decide (Open A M (τ.rank rounds) τ.frame.a τ.frame.u)

private def scoreKind {m : ℕ} : RowKind (Fin (m + 1)) → Bool
  | .score _ => true
  | _ => false

private def narrowKind {m : ℕ} : RowKind (Fin (m + 1)) → Bool
  | .pilotCorr _ | .corr _ => true
  | _ => false

/-- Select the output at the requested place. The branches of a present request are the row
alone (false) and the narrow product (true). The empty request returns a zero digit. -/
def estimateRequest {m : ℕ} (τ : RowTaskData m) (P rounds A M : ℕ) (σ : EnvData 3)
    (y place : ℕ) : Option (Bool × ℕ) :=
  if τ.isOpen rounds A M &&
      (τ.prep || scoreKind τ.kind || τ.frame.terminalFits P m τ.frame.t [] σ y) then
    some (narrowKind τ.kind, place)
  else none

private theorem budget_rank {m : ℕ} {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {τ : α → RowTaskData m} (rounds : ℕ)
    (ht : ComputableInSpace τ enc encRowTaskData S) :
    ComputableInSpace (fun x => (τ x).rank rounds) enc encNat S := by
  let indexed (p : Fin 3 × ℕ) := if p.1 = 0 then 13 + 6 * p.2
    else if p.1 = 1 then 16 + 6 * rounds + 2 * p.2 else 10 + 6 * p.2
  have indexedSpace : ComputableInSpace indexed
      (encPair (encFinite (Fin 3)) encNat) encNat
      fun p => (encPair (encFinite (Fin 3)) encNat p).length := by
    have htag := fst (encFinite (Fin 3)) encNat
    have hi := snd (encFinite (Fin 3)) encNat
    exact budget_iteProp (budget_finite (fun i : Fin 3 => decide (i = 0)) htag)
      (budget_natAdd (budget_const 13) (budget_natMul (budget_const 6) hi))
      (budget_iteProp (budget_finite (fun i : Fin 3 => decide (i = 1)) htag)
        (budget_natAdd (budget_const (16 + 6 * rounds)) (budget_natMul (budget_const 2) hi))
        (budget_natAdd (budget_const 10) (budget_natMul (budget_const 6) hi)))
  have hkind := budget_comp_linear
    (RowKind.cases_inSpace m 3 (budget_const (20 + 8 * rounds)) indexedSpace)
    (encRowTaskData_kind_budget ht)
  refine (budget_natAdd (budget_natAdd (budget_natAdd (budget_const 1)
    (budget_natMul (budget_const (stageLag rounds)) (encRowTaskData_stage_budget ht))) hkind)
    (budget_ite (encRowTaskData_prep_budget ht) (budget_const 0) (budget_const 1))).of_enc_eq ?_
  intro x
  cases h : (τ x).kind <;> simp [rank, RowKind.depth, h, indexed]

/-- Evaluate the stored precision guard within the caller's register budget. -/
theorem budget_isOpen {m : ℕ} {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {τ : α → RowTaskData m} {M : α → ℕ} (rounds A : ℕ)
    (ht : ComputableInSpace τ enc encRowTaskData S) (hM : ComputableInSpace M enc encNat S) :
    ComputableInSpace (fun x => (τ x).isOpen rounds A (M x)) enc encBool S :=
  let frame := encRowTaskData_frame_budget ht
  budget_taskOpen A hM (budget_rank rounds ht)
    (encRowFrameData_a_budget frame) (encRowFrameData_u_budget frame)

/-- The encoded guard tests the mathematical task at the same clock. -/
theorem isOpen_ofTask {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] (τ : RowTask P HP) (A M : ℕ) :
    (ofTask τ).isOpen HP.k A M = decide (Open A M τ.rank τ.frame.a τ.frame.u) := by
  unfold isOpen
  rfl

/-- The budget and mask checks, and the guarded request, fit within the register budget. -/
theorem budget_estimateRequest {m : ℕ} {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {τ : α → RowTaskData m} {π M y place : α → ℕ} {σ : α → EnvData 3} (rounds A : ℕ)
    (ht : ComputableInSpace τ enc encRowTaskData S) (hP : ComputableInSpace π enc encNat S)
    (hM : ComputableInSpace M enc encNat S) (hσ : ComputableInSpace σ enc (encEnvData 3) S)
    (hy : ComputableInSpace y enc encNat S) (hp : ComputableInSpace place enc encNat S) :
    ComputableInSpace (fun x => (τ x).estimateRequest (π x) rounds A (M x) (σ x) (y x) (place x))
      enc encNumReq S := by
  have hk := encRowTaskData_kind_budget ht
  have tagSpace := fst (encFinite (Fin 3)) encNat
  have hs := budget_comp_linear
    (RowKind.cases_inSpace (encB := encBool) m false (budget_const false)
      (budget_finite (fun i : Fin 3 => decide (i = 2)) tagSpace)) hk
  have hn := budget_comp_linear
    (RowKind.cases_inSpace (encB := encBool) m false (budget_const false)
      (budget_finite (fun i : Fin 3 => decide (i ≠ 2)) tagSpace)) hk
  have hF := encRowTaskData_frame_budget ht
  have hopen := budget_taskOpen A hM (budget_rank rounds ht)
    (encRowFrameData_a_budget hF) (encRowFrameData_u_budget hF)
  have hfit := RowFrameData.budget_terminalFits m hF hP
    (encRowFrameData_t_budget hF) (budget_const []) hσ hy
  refine (budget_ite (budget_boolAnd hopen
    (budget_boolOr (budget_boolOr (encRowTaskData_prep_budget ht) hs) hfit))
    (budget_optionSome (budget_prod hn hp)) (budget_const none)).of_enc_eq ?_
  intro x
  cases h : (τ x).kind <;> simp [estimateRequest, isOpen, scoreKind, narrowKind, h]

open Classical in
/-- The stored budget and usage checks select the semantic row branch, including the gate of a
narrow preparation. -/
theorem estimateRequest_ofTask {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] (τ : RowTask P HP) (A M : ℕ) (σ : Environment P 3) (y : ZMod P)
    (t : ℕ) :
    (ofTask τ).estimateRequest P HP.k A M (ofEnv σ) y.val t =
      if Open A M τ.rank τ.frame.a τ.frame.u ∧
          ¬(τ.masked = true ∧ ¬τ.frame.Y (copyBase P HP) τ.frame.t σ y) then
        some (τ.detectors.isSome, t)
      else none := by
  have hfit : (RowFrameData.ofFrame τ.frame).terminalFits P HP.m τ.frame.t [] (ofEnv σ) y.val =
      true ↔ τ.frame.Y (copyBase P HP) τ.frame.t σ y := by
    rw [RowFrameData.terminalFits_ofFrame (HP := HP)]
    simp [RowFrame.TerminalFits, ChannelFits]
  have hguard : (τ.prep || scoreKind τ.kind ||
      (RowFrameData.ofFrame τ.frame).terminalFits P HP.m τ.frame.t [] (ofEnv σ) y.val) = true ↔
      ¬(τ.masked = true ∧ ¬τ.frame.Y (copyBase P HP) τ.frame.t σ y) := by
    rw [Bool.or_eq_true, hfit]
    cases hk : τ.kind <;> cases hp : τ.prep <;> simp [RowTask.masked, scoreKind, hk, hp]
  unfold estimateRequest
  change (if decide (Open A M τ.rank τ.frame.a τ.frame.u) &&
    (τ.prep || scoreKind τ.kind ||
      (RowFrameData.ofFrame τ.frame).terminalFits P HP.m τ.frame.t [] (ofEnv σ) y.val) then
        some (narrowKind τ.kind, t) else none) = _
  simp only [Bool.and_eq_true, decide_eq_true_eq, hguard]
  cases hk : τ.kind <;> simp [narrowKind, RowTask.detectors, hk]

end RowTaskData

/-- The guarded estimate dispatcher. Only a selected branch issues a request. -/
noncomputable def estimateBranchProc : Proc encNumReq encNumReq encDig encDig :=
  (Proc.ask id Prod.snd (budget_id (BigOLe.refl _)) (snd encNumReq encDig)).guard zeroDig
    (budget_optionIsSome (budget_id (BigOLe.refl _)))

/-- The dispatcher requests the selected digit, or returns zero and preserves the cursor
without any request when the caller rejects the task. -/
theorem run_estimateBranchProc {S : Type} (q : Option (Bool × ℕ))
    (oracle : Option (Bool × ℕ) → S → Dig × S) (s : S) :
    (estimateBranchProc.script q).run oracle s =
      if q.isSome then oracle q s else (zeroDig, s) := by
  unfold estimateBranchProc
  rw [Proc.run_guard, Proc.run_ask]
  rfl

/-- At a save point the dispatched request is present and equal to the input request. -/
theorem estimateBranchProc_saves {q r : Option (Bool × ℕ)} {z : estimateBranchProc.Z}
    (h : estimateBranchProc.Saves q z r) : q.isSome ∧ r = q := by
  cases q with
  | none => exact False.elim h
  | some q => exact ⟨rfl, h⟩

/-- The operands of a narrow row's output. -/
inductive NarrowOutputInput
  | row
  | gate
  | multiplier
  deriving Fintype

/-- Multiply the row stream by the two column factors at the terminal. -/
def narrowOutputExpr : NumExpr NarrowOutputInput :=
  .mul (.leaf .row) (.mul (.leaf .gate) (.leaf .multiplier))

private def narrowOutputRoot : narrowOutputExpr.ScheduledNode :=
  ⟨.main narrowOutputExpr, narrowOutputExpr.main_mem_nodes⟩

/-- The row estimate stream in the row output unit. -/
noncomputable def rowEstimateDigit (request : Option (Bool × ℕ))
    (read : NarrowOutputInput → ℕ → Dig) : Dig :=
  match request with
  | none => zeroDig
  | some (false, t) => read .row t
  | some (true, t) => NumCtx.dig read ⟨.main narrowOutputExpr, t, 0⟩

/-- A rejected request returns the zero digit without reading any operand. -/
theorem rowEstimateDigit_none (read : NarrowOutputInput → ℕ → Dig) :
    rowEstimateDigit none read = zeroDig := by
  rfl

/-- Run the guarded row output. A narrow request runs the two numeric multiplication nodes
with the supplied readers for the row, column gate, and column multiplier. -/
noncomputable def runRowEstimate {S : Type} (request : Option (Bool × ℕ))
    (read : NarrowOutputInput → ℕ → S → Dig × S) (s : S) : Dig × S :=
  (estimateBranchProc.script request).run (fun q state =>
    match q with
    | none => (zeroDig, state)
    | some (false, t) => read .row t state
    | some (true, t) =>
      let context : narrowOutputExpr.ScheduleContext := ⟨t, some narrowOutputRoot, t, 0⟩
      ((NumExpr.ScheduleContext.proc narrowOutputRoot).script context).run
        (NumExpr.ScheduledNode.answer narrowOutputRoot t 0 read) state) s

/-- The native dispatcher and multiplication nodes compute the specified digit when the readers
for the selected branch supply the operand digits and restore the shared state. -/
theorem run_rowEstimate {S : Type} (request : Option (Bool × ℕ))
    (read : NarrowOutputInput → ℕ → Dig) (readState : NarrowOutputInput → ℕ → S → Dig × S)
    (s : S) (hrow : ∀ t, request = some (false, t) → readState .row t s = (read .row t, s))
    (hnarrow : ∀ t, request = some (true, t) → ∀ i j, readState i j s = (read i j, s)) :
    runRowEstimate request readState s = (rowEstimateDigit request read, s) := by
  rw [runRowEstimate, run_estimateBranchProc]
  obtain _ | ⟨narrow, t⟩ := request
  · rfl
  cases narrow
  · exact hrow t rfl
  · let context : narrowOutputExpr.ScheduleContext := ⟨t, some narrowOutputRoot, t, 0⟩
    exact (NumExpr.ScheduleContext.run_proc narrowOutputRoot context rfl le_rfl
      (Nat.zero_le t) readState s).trans (NumCtx.run_eq_dig read (hnarrow t rfl) _)

/-- Run the selected row output within the budgets of the initial state, shared state and
logarithmic input space. The caller supplies certified row and column readers, and the request's
digit place in unary (zero if there is no request). -/
theorem computableInSpace_runRowEstimate {α σ : Type} (encA : α ↪ List Bool)
    (encS : σ ↪ List Bool) (request : α → Option (Bool × ℕ))
    (hrequest : ComputableInSpace request encA encNumReq fun a => Nat.log2 (encA a).length)
    (hplace : ComputableInSpace (fun a => ((request a).getD (false, 0)).2)
      encA encUnary fun a => Nat.log2 (encA a).length)
    (read : α → NarrowOutputInput → ℕ → σ → Dig × σ)
    (hread : ComputableInSpace (fun (((i, t), s), a) => read a i t s)
      (encPair (NumExpr.encLeafInput (encFinite NarrowOutputInput) encS) encA) (encPair encDig encS)
      fun x => (NumExpr.encLeafInput (encFinite NarrowOutputInput) encS x.1).length +
        Nat.log2 (encA x.2).length)
    (start : α → σ) {S W : α → ℕ} (hstart : ComputableInSpace start encA encS S)
    (Inv : α → σ → Prop) (hstartInv : ∀ a, Inv a (start a))
    (hW : ∀ a s, Inv a s → (encS s).length ≤ W a)
    (hInv : ∀ a i t s, Inv a s → Inv a (read a i t s).2) :
    ComputableInSpace (fun a => runRowEstimate (request a) (read a) (start a))
      encA (encPair encDig encS) fun a => S a + W a + Nat.log2 (encA a).length := by
  let t (a : α) := ((request a).getD (false, 0)).2
  let B (a : α) := S a + W a + Nat.log2 (encA a).length
  have hS : S ≼ B := .of_le fun a => by dsimp [B]; omega
  have hlog : (fun a => Nat.log2 (encA a).length) ≼ B := .of_le fun a => by dsimp [B]; omega
  have hn := NumExpr.computableInSpace_run encA (encFinite NarrowOutputInput) encS narrowOutputExpr
    t hplace read hread start hstart Inv hstartInv hW hInv
  have hargs := budget_prod (budget_prod (budget_const (encB := encFinite NarrowOutputInput)
    NarrowOutputInput.row) ((budget_unaryToNat hplace).weaken hlog)) (hstart.weaken hS)
  have hw := (hargs.bindWith hread).weaken (((BigOLe.refl B).add hlog).add hlog)
  have hz := budget_prod (budget_const (encB := encDig) zeroDig) (hstart.weaken hS)
  have hr := hrequest.weaken hlog
  have htag := (budget_optionGetD (false, 0) hr).fst'
  refine (budget_ite (budget_optionIsSome hr) (budget_ite htag hn hw) hz).of_enc_eq ?_
  intro a
  cases he : request a with
  | none => simp [runRowEstimate, run_estimateBranchProc]
  | some req =>
    rcases req with ⟨narrow, j⟩
    cases narrow
    · simp [runRowEstimate, run_estimateBranchProc]
    · have h := NumExpr.ScheduleContext.run_proc narrowOutputRoot
        ⟨j, some narrowOutputRoot, j, 0⟩ rfl le_rfl (Nat.zero_le j) (read a) (start a)
      have ht : t a = j := by simp [t, he]
      simp only [runRowEstimate, run_estimateBranchProc, Option.isSome_some, ↓reduceIte]
      rw [h, ht]
      rfl

open Classical in
/-- Given the selected branch's operand streams, the dispatched digits represent the row estimate.
Disabled rows require no correctness hypotheses on the operands. -/
theorem rowEstimateDigit_value {P : ℕ} [Fact P.Prime] {B : HierarchyBase concreteParams}
    {E : ℕ → Estimates P concreteParams} (p : EstimatorParams) (τ : RowTask P concreteParams)
    (M c : ℕ) (σ : Environment P 3) (x y : ZMod P) (read : NarrowOutputInput → ℕ → Dig) :
    let enabled := Open p.A M τ.rank τ.frame.a τ.frame.u ∧
      ¬(τ.masked = true ∧ ¬τ.frame.Y (copyBase P concreteParams) τ.frame.t σ y)
    (enabled → (2 : ℝ) ^ c * streamVal (fun t => (read .row t).val) =
      taskTable p B E M τ (taskFn p τ) σ x y) →
    (enabled → τ.detectors.isSome → |streamVal (fun t => (read .row t).val)| ≤ 1) →
    (enabled → τ.detectors.isSome →
      (streamVal fun t => (read .gate t).val) = taskGate p B E M τ σ y) →
    (enabled → τ.detectors.isSome →
      (streamVal fun t => (read .multiplier t).val) = taskMult E M τ σ y) →
    (2 : ℝ) ^ c * streamVal (fun t =>
      (rowEstimateDigit ((RowTaskData.ofTask τ).estimateRequest P concreteParams.k p.A M
        (ofEnv σ) y.val t) read).val) = rowEst p B E M τ σ x y := by
  intro enabled hrow hnorm hgate hmult
  simp only [RowTaskData.estimateRequest_ofTask]
  unfold rowEst
  by_cases hopen : Open p.A M τ.rank τ.frame.a τ.frame.u
  · rw [ite_eq_left hopen]
    by_cases hmask : τ.masked = true ∧ ¬τ.frame.Y (copyBase P concreteParams) τ.frame.t σ y
    · simp [hopen, hmask, preTable, rowEstimateDigit, streamVal, zeroDig]
    have he : enabled := ⟨hopen, hmask⟩
    simp only [hopen, hmask, not_false_eq_true, and_self, ↓reduceIte, preTable]
    by_cases hn : τ.detectors.isSome
    · simp only [hn, ↓reduceIte, rowEstimateDigit]
      have hg : taskGate p B E M τ σ y ∈ Set.Icc (0 : ℝ) 1 := incoming_mem _
      have hm := taskMult_mem E M τ σ y
      have hv : narrowOutputExpr.Valid (fun i => streamVal fun t => (read i t).val) := by
        change |streamVal (fun t => (read .row t).val)| ≤ 1 ∧
          |streamVal (fun t => (read .gate t).val)| ≤ 1 ∧
          |streamVal (fun t => (read .multiplier t).val)| ≤ 1
        rw [hgate he hn, hmult he hn, abs_of_nonneg hg.1, abs_of_nonneg hm.1]
        exact ⟨hnorm he hn, hg.2, hm.2⟩
      change (2 : ℝ) ^ c * (streamVal fun t =>
        (NumCtx.dig read ⟨.main narrowOutputExpr, t, 0⟩).val) = _
      rw [NumExpr.streamVal_dig _ hv]
      change (2 : ℝ) ^ c * ((streamVal fun t => (read .row t).val) *
        ((streamVal fun t => (read .gate t).val) *
          (streamVal fun t => (read .multiplier t).val))) = _
      rw [← mul_assoc, hrow he, hgate he hn, hmult he hn]
    · have hfalse := Bool.eq_false_iff.mpr hn
      simpa only [hfalse, Bool.false_eq_true, ↓reduceIte, rowEstimateDigit, mul_one] using hrow he
  · simp [hopen, rowEstimateDigit, streamVal, zeroDig]

end Matrix.HierarchyParams.H4RankEnvironment
