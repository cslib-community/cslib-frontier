/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Stored vector calls of the estimator

Vector calls store the role, mask exponent, suffix, stage and vector kind separately from
their clock and environment. The source detector of a reconstructed copy row uses its
source role and suffix at the child stage. Detector and reward lines reconstruct their
score, correction and preceding reward calls in the same clock and environment.

## Main results

* `RowCallData.sourceDetectorCall_ofTask`: agreement with the semantic source detector.
* `RowCallData.budget_sourceDetectorCall`: reconstruction in the common register budget.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Probability Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

private def vecKindEquiv : VecKind ≃ Option ℕ where
  toFun
    | .reward => none
    | .detector i => some i
  invFun
    | none => .reward
    | some i => .detector i
  left_inv k := by cases k <;> rfl
  right_inv k := by cases k <;> rfl

/-- The absent tag for a reward vector, or a present tag followed by a binary detector index. -/
def encVecKind : VecKind ↪ List Bool := vecKindEquiv.toEmbedding.trans (encOption encNat)

/-- Read the detector index through the optional binary tag used by the task encoding. -/
theorem budget_vecKindIndex {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {k : α → VecKind}
    (hk : ComputableInSpace k enc encVecKind S) :
    ComputableInSpace (fun x => match k x with | .reward => none | .detector i => some i)
      enc (encOption encNat) S :=
  hk.of_enc_eq fun x => by
    cases k x <;> rfl

/-- The fields of a vector task, with natural representatives for the suffix. -/
structure VecTaskData where
  /-- The role of the source cursor. -/
  role : Fin 3
  /-- The exponent of the source mask. -/
  u : ℕ
  /-- The stored suffix of the vertex. -/
  ss : List ℕ
  /-- The hierarchy stage. -/
  stage : ℕ
  /-- The detector index or reward tag. -/
  kind : VecKind

noncomputable section

/-- Frame the role, binary mask exponent, framed binary suffix, binary stage and vector kind. -/
enc_structure encVecTaskData : VecTaskData where
  role : (encRole 3), u : encNat, ss : (encList encNat), stage : encNat, kind : encVecKind

/-- Store a semantic task using the natural representatives of its suffix symbols. -/
@[expose] def VecTaskData.ofTask {P : ℕ} (v : VecTask P) : VecTaskData :=
  ⟨v.role, v.u, v.ss.map ZMod.val, v.stage, v.kind⟩

/-- The reconstructed arguments of a vector digit request. The cursor and place are inherited. -/
structure VecCallData where
  /-- The vector task. -/
  task : VecTaskData
  /-- The table budget of the request. -/
  clock : ℕ
  /-- The environment for the vector. -/
  environment : EnvData 3

/-- Frame the task and binary clock before the environment. -/
enc_structure encVecCallData : VecCallData where
  task : encVecTaskData, clock : encNat, environment : (encEnvData 3)

/-- Use the source of the row at its own stage and retain the clock and environment. -/
def RowCallData.sourceDetectorCall {m : ℕ} (r : RowCallData m) (i : ℕ) : VecCallData where
  task := ⟨r.task.frame.source, r.task.stage, r.task.frame.ss, r.task.stage, .detector i⟩
  clock := r.clock
  environment := r.environment

/-- The reconstructed call stores precisely the source detector of the row's frame and stage. -/
theorem RowCallData.sourceDetectorCall_ofTask
    {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]
    (τ : RowTask P HP) (clock port i : ℕ) (σ : Environment P 3) :
    (⟨.ofTask τ, clock, ofEnv σ, port⟩ : RowCallData HP.m).sourceDetectorCall i =
      ⟨.ofTask (sourceDetector τ.frame τ.stage i), clock, ofEnv σ⟩ := by
  simp only [sourceDetectorCall, VecTaskData.ofTask, sourceDetector, RowTaskData.ofTask,
    RowFrameData.ofFrame]

/-- Use the terminal of the row and its preceding table budget. -/
@[expose] def RowCallData.terminalDetectorCall {m : ℕ} (r : RowCallData m) (i : ℕ) :
    VecCallData where
  task := ⟨r.task.frame.terminal, r.task.stage, r.task.frame.st, r.task.stage, .detector i⟩
  clock := r.clock - 1
  environment := r.environment

/-- The stored terminal request represents the detector at the row's terminal. -/
theorem RowCallData.terminalDetectorCall_ofTask
    {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]
    (τ : RowTask P HP) (clock port i : ℕ) (σ : Environment P 3) :
    (⟨.ofTask τ, clock, ofEnv σ, port⟩ : RowCallData HP.m).terminalDetectorCall i =
      ⟨.ofTask (terminalDetector τ.frame τ.stage i), clock - 1, ofEnv σ⟩ := by
  simp only [terminalDetectorCall, VecTaskData.ofTask, terminalDetector, RowTaskData.ofTask,
    RowFrameData.ofFrame]

private theorem budget_vecDetectorCall {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {role : α → Fin 3} {suffix : α → List ℕ} {stage clock i : α → ℕ} {env : α → EnvData 3}
    (hrole : ComputableInSpace role enc (encRole 3) S)
    (hs : ComputableInSpace suffix enc (encList encNat) S)
    (hl : ComputableInSpace stage enc encNat S) (hc : ComputableInSpace clock enc encNat S)
    (hi : ComputableInSpace i enc encNat S) (he : ComputableInSpace env enc (encEnvData 3) S) :
    ComputableInSpace (fun x => (⟨⟨role x, stage x, suffix x, stage x, .detector (i x)⟩,
      clock x, env x⟩ : VecCallData)) enc encVecCallData S := by
  have hk : ComputableInSpace (fun x => VecKind.detector (i x)) enc encVecKind S :=
    (budget_optionSome hi).of_enc_eq fun _ => rfl
  exact encVecCallData_mk_budget (encVecTaskData_mk_budget hrole hl hs hl hk) hc he

/-- Reconstruct the detector within the current register budget. -/
theorem RowCallData.budget_sourceDetectorCall {m : ℕ} {α : Type} {enc : α ↪ List Bool}
    {S i : α → ℕ} {r : α → RowCallData m}
    (hr : ComputableInSpace r enc encRowCallData S) (hi : ComputableInSpace i enc encNat S) :
    ComputableInSpace (fun x => (r x).sourceDetectorCall (i x)) enc encVecCallData S := by
  have ht := encRowCallData_task_budget hr
  have hf := encRowTaskData_frame_budget ht
  exact budget_vecDetectorCall (encRowFrameData_source_budget hf) (encRowFrameData_ss_budget hf)
    (encRowTaskData_stage_budget ht) (encRowCallData_clock_budget hr) hi
    (encRowCallData_environment_budget hr)

/-- Reconstruct the terminal detector within the caller's register budget. -/
theorem RowCallData.budget_terminalDetectorCall {m : ℕ} {α : Type} {enc : α ↪ List Bool}
    {S i : α → ℕ} {r : α → RowCallData m}
    (hr : ComputableInSpace r enc encRowCallData S) (hi : ComputableInSpace i enc encNat S) :
    ComputableInSpace (fun x => (r x).terminalDetectorCall (i x)) enc encVecCallData S := by
  have ht := encRowCallData_task_budget hr
  have hf := encRowTaskData_frame_budget ht
  exact budget_vecDetectorCall (encRowFrameData_terminal_budget hf) (encRowFrameData_st_budget hf)
    (encRowTaskData_stage_budget ht)
    (budget_natSub (encRowCallData_clock_budget hr) (budget_const 1)) hi
    (encRowCallData_environment_budget hr)

/-- The selected detector of an enclosing row. Its task, environment and clock
are recovered from that row. -/
structure DetectorSite where
  /-- Select the terminal detector when true and the source detector otherwise. -/
  terminal : Bool
  /-- The detector's index in the hierarchy. -/
  index : ℕ

/-- Frame the endpoint bit before the binary detector index. -/
enc_structure encDetectorSite : DetectorSite where
  terminal : encBool, index : encNat

/-- Recover the vector at the selected endpoint. -/
@[expose] def DetectorSite.vector {m : ℕ} (site : DetectorSite)
    (call : RowCallData m) : VecCallData :=
  if site.terminal then call.terminalDetectorCall site.index else call.sourceDetectorCall site.index

/-- Select the endpoint's detector within the caller's register budget. -/
theorem DetectorSite.budget_vector {m : ℕ} {α : Type} {e : α ↪ List Bool} {B : α → ℕ}
    {site : α → DetectorSite} {call : α → RowCallData m}
    (hs : ComputableInSpace site e encDetectorSite B)
    (hc : ComputableInSpace call e encRowCallData B) :
    ComputableInSpace (fun x => (site x).vector (call x)) e encVecCallData B :=
  let index := encDetectorSite_index_budget hs
  budget_ite (encDetectorSite_terminal_budget hs)
    (RowCallData.budget_terminalDetectorCall hc index)
    (RowCallData.budget_sourceDetectorCall hc index)

namespace VecCallData

/-- A detector line reads a score on the predecessor cursor, with the original vertex at
the terminal of the score frame. The outgoing port comes from the predecessor move. -/
def scoreCall {m : ℕ} (r : VecCallData) (i port : ℕ) : RowCallData m :=
  let v := r.task
  ⟨⟨⟨v.role + 1, v.role, v.stage, v.stage, v.stage, [], v.ss⟩,
    v.stage, .score i, false⟩, r.clock, r.environment, port⟩

/-- A reward's correction starts at its parent cursor and ends at a preceding-stage midpoint. -/
def correctionCall {m : ℕ} (r : VecCallData) (P rounds : ℕ) (i : Fin (m + 1))
    (port : ℕ) : RowCallData m :=
  let v := r.task
  let stage := v.stage - 1
  ⟨⟨⟨v.role, v.role + 1, v.u, stage, stage, i.val % P :: v.ss, []⟩,
    stage, .corr (rounds - 1), false⟩, r.clock, r.environment, port⟩

/-- Read the preceding reward at the parent cursor, with the copy symbol on its suffix. -/
def parentRewardCall {m : ℕ} (r : VecCallData) (P : ℕ) (i : Fin (m + 1)) : VecCallData :=
  let v := r.task
  ⟨⟨v.role, v.u, i.val % P :: v.ss, v.stage - 1, .reward⟩, r.clock, r.environment⟩

/-- Read the preceding reward at the midpoint, with the midpoint's role and empty suffix. -/
def midpointRewardCall (r : VecCallData) : VecCallData :=
  let v := r.task
  let stage := v.stage - 1
  ⟨⟨v.role + 1, stage, [], stage, .reward⟩, r.clock, r.environment⟩

variable {HP : Matrix.FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]

omit [Fact P.Prime] in
/-- The stored score call agrees with the detector line's row task. -/
theorem scoreCall_ofTask (v : VecTask P) (M i port : ℕ) (σ : Environment P 3) :
    (⟨.ofTask v, M, ofEnv σ⟩ : VecCallData).scoreCall i port =
      (⟨.ofTask (v.score (HP := HP) i), M, ofEnv σ, port⟩ : RowCallData HP.m) := by
  simp only [scoreCall, VecTaskData.ofTask, RowTaskData.ofTask, RowFrameData.ofFrame,
    VecTask.score, VecTask.scoreFrame, List.map_nil]

/-- The stored correction call agrees with the reward line's row task. -/
theorem correctionCall_ofTask (v : VecTask P) (M port : ℕ) (i : Fin (HP.m + 1))
    (σ : Environment P 3) :
    (⟨.ofTask v, M, ofEnv σ⟩ : VecCallData).correctionCall P HP.k i port =
      ⟨.ofTask (v.corr i), M, ofEnv σ, port⟩ := by
  simp [correctionCall, VecTaskData.ofTask, RowTaskData.ofTask, RowFrameData.ofFrame,
    VecTask.corr, VecTask.corrFrame, ZMod.val_natCast]

/-- The stored parent call is the reward at the copy parent. -/
theorem parentRewardCall_ofTask (v : VecTask P) (M : ℕ) (i : Fin (HP.m + 1))
    (σ : Environment P 3) :
    (⟨.ofTask v, M, ofEnv σ⟩ : VecCallData).parentRewardCall P i =
      ⟨.ofTask (v.same i), M, ofEnv σ⟩ := by
  simp [parentRewardCall, VecTaskData.ofTask, VecTask.same, ZMod.val_natCast]

omit [Fact P.Prime] in
/-- The stored midpoint call agrees with the reward line's next vector task. -/
theorem midpointRewardCall_ofTask (v : VecTask P) (M : ℕ) (σ : Environment P 3) :
    (⟨.ofTask v, M, ofEnv σ⟩ : VecCallData).midpointRewardCall =
      ⟨.ofTask v.next, M, ofEnv σ⟩ := by
  simp only [midpointRewardCall, VecTaskData.ofTask, VecTask.next, List.map_nil]

variable {m : ℕ} {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {r : α → VecCallData}
  {i : α → Fin (m + 1)} {π port : α → ℕ}

private theorem budget_copySuffix (hr : ComputableInSpace r enc encVecCallData S)
    (hP : ComputableInSpace π enc encNat S)
    (hi : ComputableInSpace i enc (encFinite (Fin (m + 1))) S) :
    ComputableInSpace (fun x => (i x).val % π x :: (r x).task.ss) enc (encList encNat) S :=
  budget_cons (budget_natMod (budget_finite Fin.val hi) hP)
    (encVecTaskData_ss_budget (encVecCallData_task_budget hr))

/-- Reconstruct the score call using the stored vector and the chosen outgoing port. -/
theorem budget_scoreCall {index : α → ℕ} (hr : ComputableInSpace r enc encVecCallData S)
    (hi : ComputableInSpace index enc encNat S) (hp : ComputableInSpace port enc encNat S) :
    ComputableInSpace (fun x => (r x).scoreCall (m := m) (index x) (port x))
      enc encRowCallData S :=
  let hv := encVecCallData_task_budget hr
  let hl := encVecTaskData_stage_budget hv
  let hj := encVecTaskData_role_budget hv
  encRowCallData_mk_budget (encRowTaskData_mk_budget
    (encRowFrameData_mk_budget (budget_finite (fun j : Fin 3 => j + 1) hj) hj hl hl hl
      (budget_const []) (encVecTaskData_ss_budget hv))
    hl (RowKind.budget_score hi) (budget_const false))
    (encVecCallData_clock_budget hr) (encVecCallData_environment_budget hr) hp

/-- Reconstruct the reward correction in the common register budget. -/
theorem budget_correctionCall (rounds : ℕ) (hr : ComputableInSpace r enc encVecCallData S)
    (hP : ComputableInSpace π enc encNat S)
    (hi : ComputableInSpace i enc (encFinite (Fin (m + 1))) S)
    (hp : ComputableInSpace port enc encNat S) :
    ComputableInSpace (fun x => (r x).correctionCall (π x) rounds (i x) (port x))
      enc encRowCallData S :=
  let hv := encVecCallData_task_budget hr
  let hl := budget_natSub (encVecTaskData_stage_budget hv) (budget_const 1)
  let hj := encVecTaskData_role_budget hv
  encRowCallData_mk_budget (encRowTaskData_mk_budget
    (encRowFrameData_mk_budget hj (budget_finite (fun j : Fin 3 => j + 1) hj)
      (encVecTaskData_u_budget hv) hl hl (budget_copySuffix hr hP hi) (budget_const []))
    hl (budget_const (RowKind.corr (rounds - 1))) (budget_const false))
    (encVecCallData_clock_budget hr) (encVecCallData_environment_budget hr) hp

/-- Reconstruct the reward call for the parent cursor. -/
theorem budget_parentRewardCall (hr : ComputableInSpace r enc encVecCallData S)
    (hP : ComputableInSpace π enc encNat S)
    (hi : ComputableInSpace i enc (encFinite (Fin (m + 1))) S) :
    ComputableInSpace (fun x => (r x).parentRewardCall (π x) (i x))
      enc encVecCallData S :=
  let hv := encVecCallData_task_budget hr
  encVecCallData_mk_budget (encVecTaskData_mk_budget (encVecTaskData_role_budget hv)
    (encVecTaskData_u_budget hv) (budget_copySuffix hr hP hi)
    (budget_natSub (encVecTaskData_stage_budget hv) (budget_const 1)) (budget_const VecKind.reward))
    (encVecCallData_clock_budget hr) (encVecCallData_environment_budget hr)

/-- Reconstruct the reward call for the midpoint cursor. -/
theorem budget_midpointRewardCall (hr : ComputableInSpace r enc encVecCallData S) :
    ComputableInSpace (fun x => (r x).midpointRewardCall) enc encVecCallData S :=
  let hv := encVecCallData_task_budget hr
  let hl := budget_natSub (encVecTaskData_stage_budget hv) (budget_const 1)
  encVecCallData_mk_budget (encVecTaskData_mk_budget
    (budget_finite (fun j : Fin 3 => j + 1) (encVecTaskData_role_budget hv))
    hl (budget_const []) hl (budget_const VecKind.reward))
    (encVecCallData_clock_budget hr) (encVecCallData_environment_budget hr)

end VecCallData

/-- A detector's score uses the row stage for all exponents and keeps only the
chosen endpoint suffix. A walk that preserves the vector task reuses those bounds. -/
theorem DetectorSite.score_frameBounds {m : ℕ} (site : DetectorSite) (call : RowCallData m)
    {v : VecCallData} (htask : v.task = (site.vector call).task) :
    (v.scoreCall (m := m) site.index 0).task.maxExponent ≤ call.task.maxExponent ∧
      (v.scoreCall (m := m) site.index 0).task.frameCost ≤ call.task.frameCost := by
  have stage : v.task.stage = call.task.stage := by
    rw [htask]
    unfold DetectorSite.vector
    split <;> rfl
  have exponent : (v.scoreCall (m := m) site.index 0).task.maxExponent ≤
      call.task.maxExponent := by
    change max v.task.stage (max v.task.stage (max v.task.stage v.task.stage)) ≤ _
    simp only [stage, max_self, RowTaskData.maxExponent]
    exact le_max_left ..
  refine ⟨exponent, RowTaskData.frameCost_mono exponent ?_⟩
  change (encList encNat []).length + (encList encNat v.task.ss).length ≤ _
  rw [encList_nil, List.length_nil, Nat.zero_add, htask]
  unfold DetectorSite.vector
  split
  · exact Nat.le_add_left _ _
  · exact Nat.le_add_right _ _


end

end Matrix.HierarchyParams.H4RankEnvironment
