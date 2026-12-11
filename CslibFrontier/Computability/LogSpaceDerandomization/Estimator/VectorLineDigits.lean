/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DetectorLineDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.MidpointRewardDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ParentRewardDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorEstimateDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorPrefixSum
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorCallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite

/-!
# Vector line digits in a common unit

The detector order statistic and the parent reward use unit scale. Delay
their output digits so they share the midpoint reward's row and port scale.
The numbered line selects the parent or midpoint branch and its copy symbol.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib Cslib.Probability Cslib.SignedDigitStream Cslib.StreamArithmetic
open Matrix.FourthRootHierarchyParams Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- Select the numbered line and return a digit in unit `2 ^ (c + r)`.
The detector uses the supplied predecessor list and its score streams.
The midpoint is already in this unit, and the other branches enter it by a delay. -/
noncomputable def VecCallData.lineDigit {m : ℕ} (a : VecCallData)
    (P rounds rank count c r x i : ℕ)
    (predecessor : ℕ → ℕ → Option ℕ) (score : ℕ → ℕ → ℕ → Dig)
    (position : RowCallData m → ℕ → Option ℕ) (readRow : RowCallData m → ℕ → ℕ → Dig)
    (readVec : VecCallData → ℕ → ℕ → Dig) (t : ℕ) : Dig :=
  match a.task.kind with
  | .detector d =>
    delayDigit (c + r) (detectorLineDigits (predecessor d) (score d) c rank count) t
  | .reward =>
    let q := VecKind.reward.lineAt m i
    if q.1 then a.midpointRewardDigit P rounds count r q.2 position readRow readVec x t
    else delayDigit (c + r) (a.parentRewardDigit P rounds q.2 readVec x) t

/-- The selected line digit has the same value as its supplied branch, converted to
the common scale. This preserves the value for the parent and detector branches. -/
theorem VecCallData.lineDigit_value {m : ℕ} (a : VecCallData)
    (P rounds rank count c r x i : ℕ)
    (predecessor : ℕ → ℕ → Option ℕ) (score : ℕ → ℕ → ℕ → Dig)
    (position : RowCallData m → ℕ → Option ℕ) (readRow : RowCallData m → ℕ → ℕ → Dig)
    (readVec : VecCallData → ℕ → ℕ → Dig) :
    (2 : ℝ) ^ (c + r) * streamVal (fun t =>
      (a.lineDigit P rounds rank count c r x i predecessor score position readRow readVec t).val) =
      match a.task.kind with
      | .detector d =>
        streamVal (fun t => (detectorLineDigits (predecessor d) (score d) c rank count t).val)
      | .reward =>
        let q := VecKind.reward.lineAt m i
        if q.1 then (2 : ℝ) ^ (c + r) * streamVal (fun t =>
          (a.midpointRewardDigit P rounds count r q.2 position readRow readVec x t).val)
        else streamVal (fun t => (a.parentRewardDigit P rounds q.2 readVec x t).val) := by
  have hdelay (s : ℕ → Dig) :
      (2 : ℝ) ^ (c + r) * streamVal (fun t => (delayDigit (c + r) s t).val) =
        streamVal (fun t => (s t).val) := by
    rw [streamVal_delayDigit, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  cases h : a.task.kind with
  | detector j => simp only [lineDigit, h, hdelay]
  | reward =>
    by_cases hmid : (VecKind.reward.lineAt m i).1 = true
    · simp only [lineDigit, h, ite_eq_left hmid]
    · simp only [lineDigit, h, ite_eq_right hmid, hdelay]

/-- The scored row and precision of a vector detector's order-statistic call.
The row port is zero at entry. The traversal supplies each actual score port. -/
structure DetectorRankCall (m : ℕ) where
  /-- Score task in the environment and clock of the selected walk term. -/
  score : RowCallData m
  /-- Digit place in the detector's unit interval. -/
  place : ℕ

variable {m : ℕ}

noncomputable section

/-- Frame the score row before the binary precision. -/
enc_structure encDetectorRankCall : DetectorRankCall m where
  score : (encRowCallData (m := m)), place : encNat

namespace DetectorRankCall

/-- The detector has one line. Before the common-unit delay expires, that
line supplies zero locally. Its rank otherwise runs in the selected score row. -/
def ofLine (scale : ℕ) (call : VecGroupDigitCall) : Option (DetectorRankCall m) :=
  let v := call.request.context
  match v.task.kind with
  | .reward => none
  | .detector i =>
    if call.line = 0 ∧ scale ≤ call.request.place then
      some ⟨v.scoreCall i 0, call.request.place - scale⟩
    else none

/-- Reconstruct the detector rank address in its caller's register budget. -/
theorem budget_ofLine {X : Type} {e : X ↪ List Bool} {V : X → ℕ}
    {call : X → VecGroupDigitCall} {scale : X → ℕ}
    (hc : ComputableInSpace call e encVecGroupDigitCall V)
    (hs : ComputableInSpace scale e encNat V) :
    ComputableInSpace (fun x => ofLine (m := m) (scale x) (call x))
      e (encOption encDetectorRankCall) V := by
  let req := encVecGroupDigitCall_request_budget hc
  let vec := encVecLineDigitCall_context_budget req
  let tag := budget_vecKindIndex (encVecTaskData_kind_budget (encVecCallData_task_budget vec))
  let t := encVecLineDigitCall_place_budget req
  let index := encVecGroupDigitCall_line_budget hc
  let active := budget_boolAnd (budget_natEq index (budget_const 0)) (budget_natLe hs t)
  let score := VecCallData.budget_scoreCall (m := m) vec (budget_optionGetD 0 tag) (budget_const 0)
  refine (budget_ite (budget_boolAnd (budget_optionIsSome tag) active)
    (budget_optionSome (encDetectorRankCall_mk_budget score (budget_natSub t hs)))
    (budget_const none)).of_enc_eq ?_
  intro x
  cases h : (call x).request.context.task.kind <;> simp [ofLine, h]

/-- A rank call selects the detector's score task in the line's environment and clock,
starting at port zero. Its requested place subtracts the common-unit delay. -/
theorem ofLine_eq_some_iff {scale : ℕ} {line : VecGroupDigitCall} {q : DetectorRankCall m} :
    ofLine scale line = some q ↔
      ∃ i, line.request.context.task.kind = .detector i ∧ line.line = 0 ∧
        scale ≤ line.request.place ∧
        q = ⟨line.request.context.scoreCall i 0, line.request.place - scale⟩ := by
  cases h : line.request.context.task.kind <;>
    simp [ofLine, h, and_assoc, eq_comm (a := q)]

/-- The rank call preserves the earlier vector's clock. In particular a
detector entered from a vector group spends at least that group's slack. -/
theorem clock_ofLine {scale : ℕ} {line : VecGroupDigitCall} {q : DetectorRankCall m}
    (h : ofLine scale line = some q) : q.score.clock = line.request.context.clock := by
  obtain ⟨_, _, _, _, rfl⟩ := ofLine_eq_some_iff.mp h
  rfl

/-- Reading the guarded rank address at line zero implements exactly the
common-unit delay on a detector rank stream. -/
theorem read_ofLine (scale : ℕ) (line : VecGroupDigitCall) {i : ℕ}
    (hkind : line.request.context.task.kind = .detector i) (hline : line.line = 0)
    (read : DetectorRankCall m → Dig) :
    (ofLine scale line).elim zeroDig read =
      delayDigit scale (fun j => read ⟨line.request.context.scoreCall i 0, j⟩)
        line.request.place := by
  by_cases h : scale ≤ line.request.place
  · simp [ofLine, hkind, hline, h, delayDigit, not_lt.mpr h]
  · simp [ofLine, hkind, hline, h, delayDigit, Nat.lt_of_not_ge h]

end DetectorRankCall

end

end Matrix.HierarchyParams.H4RankEnvironment
