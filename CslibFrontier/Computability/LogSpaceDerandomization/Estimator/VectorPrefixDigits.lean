/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorPrefix
public import CslibFrontier.Computability.StreamArithmetic.NumProc
import CslibFrontier.Computability.StreamArithmetic.ShiftClipProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite

/-!
# Digit requests of a vector walk term

The dyadic walk coefficient delays the digit stream by eight places per
step. A term before that place or outside the admitted walk range returns
zero without reading an earlier digit. Otherwise the earlier context and
shifted place fit the register budget.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.StreamArithmetic Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace
open Finset
open scoped BigOperators

/-- An earlier context and the requested place of its line digit. -/
structure VecLineDigitCall where
  /-- Storage for the earlier vector task, budget and environment. -/
  context : VecCallData
  /-- Place in the earlier line's digit stream. -/
  place : ℕ

noncomputable section

/-- Frame the earlier call before the binary digit place. -/
enc_structure encVecLineDigitCall : VecLineDigitCall where
  context : encVecCallData, place : encNat

end

/-- The selected word, earlier clock and digit place, before testing the cursor. -/
structure VecWalkDigitPlan where
  /-- The scheduled earlier clock and word. -/
  walk : VecWalkPlan
  /-- Digit place after removing the delay of the walk. -/
  place : ℕ

noncomputable section

/-- Frame the walk plan before the binary digit place. -/
enc_structure encVecWalkDigitPlan : VecWalkDigitPlan where
  walk : encVecWalkPlan, place : encNat

end

/-- Prepare the digit lookup using the walk schedule and the caller's place. -/
noncomputable def VecWalkTerm.digitPlan (q : VecWalkTerm) (M walk d t : ℕ) :
    Option VecWalkDigitPlan :=
  let delay := 8 * q.steps walk M d
  if t < delay then none
  else (q.plan M walk d).map fun p => ⟨p, t - delay⟩

/-- Build the digit plan within the caller's register budget. -/
theorem VecWalkTerm.budget_digitPlan {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {q : α → VecWalkTerm} {M d t : α → ℕ} (walk : ℕ)
    (hq : ComputableInSpace q enc encVecWalkTerm S) (hM : ComputableInSpace M enc encNat S)
    (hd : ComputableInSpace d enc encNat S) (ht : ComputableInSpace t enc encNat S)
    (hslack : d ≼ S) :
    ComputableInSpace (fun x => (q x).digitPlan (M x) walk (d x) (t x))
      enc (encOption encVecWalkDigitPlan) S := by
  let hdelay := budget_natMul (budget_const 8) (VecWalkTerm.budget_steps walk hq hM hd)
  let hplan := VecWalkTerm.budget_plan walk hq hM hd hslack
  let hwalk := budget_optionGetD (⟨0, []⟩ : VecWalkPlan) hplan
  refine (budget_ite (budget_natLt ht hdelay) (budget_const none)
    (budget_ite (budget_optionIsSome hplan)
      (budget_optionSome (encVecWalkDigitPlan_mk_budget hwalk (budget_natSub ht hdelay)))
      (budget_const none))).of_enc_eq ?_
  intro x
  cases h : (q x).plan (M x) walk (d x) <;> simp [digitPlan, h]

/-- Before the cursor test, the digit plan spends the group slack. The walk length
is bounded and the digit place can only decrease. -/
theorem VecWalkTerm.digitPlan_bounds (q : VecWalkTerm) (M walk d t : ℕ)
    {p : VecWalkDigitPlan} (h : q.digitPlan M walk d t = some p) :
    p.walk.clock + d ≤ M ∧ p.walk.word.length ≤ 4 * walk * d ∧ p.place ≤ t := by
  unfold digitPlan at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨clock, word⟩ := q.plan_bounds M walk d hw
    exact ⟨clock, word, Nat.sub_le ..⟩

/-- Test the walk at the shared cursor and return its earlier digit request. -/
@[expose] def VecWalkDigitPlan.resolve (p : VecWalkDigitPlan) (a : VecCallData) (P m x : ℕ) :
    Option VecLineDigitCall :=
  (a.walkCall P m p.walk.clock p.walk.word x).map fun b => ⟨b, p.place⟩

/-- Test the walk and construct its request within the existing register budget. -/
theorem VecWalkDigitPlan.budget_resolve {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {p : α → VecWalkDigitPlan} {a : α → VecCallData} {π x : α → ℕ} (m : ℕ)
    (hp : ComputableInSpace p enc encVecWalkDigitPlan S)
    (ha : ComputableInSpace a enc encVecCallData S) (hP : ComputableInSpace π enc encNat S)
    (hx : ComputableInSpace x enc encNat S) :
    ComputableInSpace (fun y => (p y).resolve (a y) (π y) m (x y))
      enc (encOption encVecLineDigitCall) S := by
  let w := encVecWalkDigitPlan_walk_budget hp
  let hvisit := VecCallData.budget_walkCall m ha hP (encVecWalkPlan_clock_budget w)
    (encVecWalkPlan_word_budget w) hx
  let hcontext := budget_optionGetD (⟨⟨0, 0, [], 0, .reward⟩, 0, default⟩ : VecCallData) hvisit
  let hresult := encVecLineDigitCall_mk_budget hcontext (encVecWalkDigitPlan_place_budget hp)
  refine (budget_ite (budget_optionIsSome hvisit) (budget_optionSome hresult)
    (budget_const none)).of_enc_eq ?_
  intro y
  cases h : (a y).walkCall (π y) m (p y).walk.clock (p y).walk.word (x y) <;>
    simp [resolve, h]

/-- The earlier digit needed at a given place. The outer line index and cursor are inherited. -/
@[expose] noncomputable def VecWalkTerm.digitRequest (q : VecWalkTerm) (a : VecCallData)
    (P m walk d x t : ℕ) : Option VecLineDigitCall :=
  (q.digitPlan a.clock walk d t).bind fun p => p.resolve a P m x

private theorem VecWalkTerm.digitRequest_eq_visit (q : VecWalkTerm) (a : VecCallData)
    (P m walk d x t : ℕ) :
    q.digitRequest a P m walk d x t =
      if t < 8 * q.steps walk a.clock d then none
      else (q.visit a P m walk d x).map fun b => ⟨b, t - 8 * q.steps walk a.clock d⟩ := by
  by_cases ht : t < 8 * q.steps walk a.clock d
  · simp [digitRequest, digitPlan, ht]
  · cases h : q.plan a.clock walk d <;>
      simp [digitRequest, digitPlan, visit, ht, h, VecWalkDigitPlan.resolve]

/-- Construct the earlier digit request in the same register budget as the walk term. -/
theorem VecWalkTerm.budget_digitRequest {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {q : α → VecWalkTerm} {a : α → VecCallData} {π d x t : α → ℕ} (m walk : ℕ)
    (hq : ComputableInSpace q enc encVecWalkTerm S) (ha : ComputableInSpace a enc encVecCallData S)
    (hP : ComputableInSpace π enc encNat S) (hd : ComputableInSpace d enc encNat S)
    (hx : ComputableInSpace x enc encNat S) (ht : ComputableInSpace t enc encNat S)
    (hslack : d ≼ S) :
    ComputableInSpace (fun y => (q y).digitRequest (a y) (π y) m walk (d y) (x y) (t y))
      enc (encOption encVecLineDigitCall) S := by
  let hplan := VecWalkTerm.budget_digitPlan walk hq (encVecCallData_clock_budget ha) hd ht hslack
  let p := budget_optionGetD (⟨⟨0, []⟩, 0⟩ : VecWalkDigitPlan) hplan
  refine (budget_ite (budget_optionIsSome hplan) (VecWalkDigitPlan.budget_resolve m p ha hP hx)
    (budget_const none)).of_enc_eq ?_
  intro y
  cases h : (q y).digitPlan (a y).clock walk (d y) (t y) <;> simp [digitRequest, h]

/-- Every digit request inherits the group's budget separation. -/
theorem VecWalkTerm.digitRequest_clock_add_slack_le (q : VecWalkTerm) (a : VecCallData)
    (P m walk d x t : ℕ) {b : VecLineDigitCall}
    (h : q.digitRequest a P m walk d x t = some b) : b.context.clock + d ≤ a.clock := by
  obtain ⟨p, hp, hb⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hb
  unfold VecCallData.walkCall at hc
  split at hc
  · obtain rfl := Option.some.inj hc
    simpa only [VecCallData.walkTarget_clock] using
      (q.digitPlan_bounds a.clock walk d t hp).1
  · cases hc

/-- The vector walk digit is the earlier digit with its walk sign, or zero without a request. -/
@[expose] noncomputable def VecWalkTerm.digit (q : VecWalkTerm) (a : VecCallData) (P m walk d x : ℕ)
    (read : VecCallData → ℕ → Dig) (t : ℕ) : Dig :=
  (q.digitRequest a P m walk d x t).elim zeroDig fun b =>
    if q.positive then read b.context b.place else negDig (read b.context b.place)

/-- The output digits represent the signed, walk-weighted value of the earlier line. -/
theorem VecWalkTerm.digit_value (q : VecWalkTerm) (a : VecCallData) (P m walk d x : ℕ)
    (read : VecCallData → ℕ → Dig) :
    (streamVal fun t => (q.digit a P m walk d x read t).val) =
      q.value a P m walk d x (fun b => streamVal fun t => (read b t).val) := by
  cases h : q.visit a P m walk d x with
  | none => simp [digit, digitRequest_eq_visit, value, h, streamVal, zeroDig]
  | some b =>
    let s := 8 * q.steps walk a.clock d
    let y t := if q.positive then read b t else negDig (read b t)
    have hform : (fun t => (q.digit a P m walk d x read t).val) =
        fun t => (delayDigit s y t).val := by
      funext t
      by_cases ht : t < 8 * q.steps walk a.clock d <;>
        simp [digit, digitRequest_eq_visit, delayDigit, h, ht, s, y]
    rw [hform, streamVal_delayDigit s y]
    cases hp : q.positive <;>
      simp [value, h, s, y, hp, streamVal_negDig]

end Matrix.HierarchyParams.H4RankEnvironment
