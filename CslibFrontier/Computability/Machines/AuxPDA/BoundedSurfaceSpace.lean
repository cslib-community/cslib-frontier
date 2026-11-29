/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.AuxPDA.BoundedSurface
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Routines

/-!
# Native numeric queries on bounded AuxPDA surfaces

The finite surface encoding has one ternary digit per work-tape cell. The binary surface count
can therefore be computed within a budget covering the window radius and the binary input
length for a fixed machine. The same arithmetic supports field extraction and empty-stack
acceptance from a binary surface ID.
-/

public section

namespace Turing.AuxPDA

open MultiTapeTM MultiTapeTM.ComputableInSpace
open MultiTapeNTM.ConfigurationGraph (inputMove_budget outputStep_budget symbolCode)

private theorem workTapeRadix_inSpace {α : Type} {enc : α ↪ List Bool} {s budget : α → ℕ}
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => 3 ^ (2 * s x + 1)) enc encNat budget :=
  budget_natPow_constBase 3 (budget_natSucc (budget_natMul (budget_const 2) hs))
    (BigOLe.trans (.of_le_linear 2 1 fun _ => le_rfl) hRadius)

private theorem boundedWorkTapeWord_inSpace {α : Type} {enc : α ↪ List Bool}
    {s contents budget : α → ℕ} {k : ℕ} (i : Fin k)
    (hc : ComputableInSpace contents enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => boundedWorkTapeWord k (s x) i.val (contents x))
      enc encNat budget := by
  have hwords := workTapeRadix_inSpace hs hRadius
  simp only [boundedWorkTapeWord, surfaceRadixDigit]
  fun_prop

/-- Compute the exact surface count with a budget covering the radius and the binary input
length. The tape count, state count and stack alphabet size are fixed. -/
theorem boundedSurfaceCard_inSpace {α : Type} {enc : α ↪ List Bool}
    {n s budget : α → ℕ} (stackSize stateCount tapes : ℕ)
    (hn : ComputableInSpace n enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => boundedSurfaceCard stackSize stateCount tapes (n x) (s x))
      enc encNat budget := by
  have hwords := workTapeRadix_inSpace hs hRadius
  unfold boundedSurfaceCard
  fun_prop

/-- Framed binary encodings of the six surface digits. -/
enc_structure encBoundedSurfaceDigits : BoundedSurfaceDigits where
  inputPos : encNat, state : encNat, workPositions : encNat, workContents : encNat,
  top : encNat, output : encNat

/-- Decode a binary surface ID within a budget covering the ID and the window radius. -/
theorem boundedSurfaceDigits_inSpace {α : Type} {enc : α ↪ List Bool}
    {s index budget : α → ℕ} (stackSize stateCount tapes : ℕ)
    (hi : ComputableInSpace index enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => boundedSurfaceDigits stackSize stateCount tapes (s x) (index x))
      enc encBoundedSurfaceDigits budget := by
  have hwords := workTapeRadix_inSpace hs hRadius
  simp only [boundedSurfaceDigits]
  apply encBoundedSurfaceDigits_mk_budget <;> fun_prop

/-- Recognize an accepting empty-stack surface from its binary ID within the decoder's budget. -/
theorem boundedSurfaceDigits_acceptsEmpty_inSpace {α : Type} {enc : α ↪ List Bool}
    {s index budget : α → ℕ} (stackSize stateCount tapes : ℕ)
    (hi : ComputableInSpace index enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace
      (fun x => (boundedSurfaceDigits stackSize stateCount tapes (s x) (index x)).acceptsEmpty)
      enc encBool budget := by
  have hd := boundedSurfaceDigits_inSpace stackSize stateCount tapes hi hs hRadius
  have hstate := budget_natIsZero (encBoundedSurfaceDigits_state_budget hd)
  have hstack := budget_natIsZero (encBoundedSurfaceDigits_top_budget hd)
  have hout := budget_natEq (encBoundedSurfaceDigits_output_budget hd) (budget_const 1)
  exact budget_boolAnd (budget_boolAnd hstate hstack) hout

/-- Read a selected work-head offset within the supplied workspace budget. -/
theorem BoundedSurfaceDigits.workHead_inSpace {α : Type} {enc : α ↪ List Bool}
    {d : α → BoundedSurfaceDigits} {s budget : α → ℕ} {k : ℕ} (i : Fin k)
    (hd : ComputableInSpace d enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpace s enc encNat budget) :
    ComputableInSpace (fun x => (d x).workHead k (s x) i.val) enc encNat budget := by
  have hpos := encBoundedSurfaceDigits_workPositions_budget hd
  simp only [BoundedSurfaceDigits.workHead, surfaceRadixDigit]
  fun_prop

private theorem workCellWeight_inSpace {α : Type} {enc : α ↪ List Bool}
    {d : α → BoundedSurfaceDigits} {s budget : α → ℕ} {k : ℕ} (i : Fin k)
    (hd : ComputableInSpace d enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => 3 ^ (2 * s x - (d x).workHead k (s x) i.val))
      enc encNat budget := by
  have hhead := BoundedSurfaceDigits.workHead_inSpace i hd hs
  exact budget_natPow_constBase 3 (budget_natSub (budget_natMul (budget_const 2) hs) hhead)
    (BigOLe.trans (.of_le_linear 2 0 fun x => by
      simpa only [Nat.add_zero] using Nat.sub_le (2 * s x) ((d x).workHead k (s x) i.val)) hRadius)

/-- Read a selected work symbol within the supplied workspace budget. Only powers whose exponent
is bounded by the window width are used to extract the ternary digit. -/
theorem BoundedSurfaceDigits.workSymbol_inSpace {α : Type} {enc : α ↪ List Bool}
    {d : α → BoundedSurfaceDigits} {s budget : α → ℕ} {k : ℕ} (i : Fin k)
    (hd : ComputableInSpace d enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => (d x).workSymbol k (s x) i.val) enc encNat budget := by
  have htape := boundedWorkTapeWord_inSpace i
    (encBoundedSurfaceDigits_workContents_budget hd) hs hRadius
  have hpow := workCellWeight_inSpace i hd hs hRadius
  simp only [BoundedSurfaceDigits.workSymbol, surfaceRadixDigit]
  exact budget_natDiv (budget_natMod htape (budget_natMul hpow (budget_const 3))) hpow

/-- Update the packed work contents at a selected head within the supplied workspace budget. -/
theorem BoundedSurfaceDigits.writtenWorkContents_inSpace {α : Type} {enc : α ↪ List Bool}
    {d : α → BoundedSurfaceDigits} {s value budget : α → ℕ} {k : ℕ} (i : Fin k)
    (hd : ComputableInSpace d enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget)
    (hv : ComputableInSpace value enc encNat budget) :
    ComputableInSpace (fun x => (d x).writtenWorkContents k (s x) i.val (value x))
      enc encNat budget := by
  have hradix := workTapeRadix_inSpace hs hRadius
  have hcontents := encBoundedSurfaceDigits_workContents_budget hd
  have hcell := workCellWeight_inSpace i hd hs hRadius
  simp only [BoundedSurfaceDigits.writtenWorkContents, surfaceRadixReplace, surfaceRadixDigit]
  fun_prop

/-- Update a selected packed work-head offset within the supplied workspace budget. -/
theorem BoundedSurfaceDigits.writtenWorkPositions_inSpace {α : Type} {enc : α ↪ List Bool}
    {d : α → BoundedSurfaceDigits} {s offset budget : α → ℕ} {k : ℕ} (i : Fin k)
    (hd : ComputableInSpace d enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpace s enc encNat budget)
    (ho : ComputableInSpace offset enc encNat budget) :
    ComputableInSpace (fun x => (d x).writtenWorkPositions k (s x) i.val (offset x))
      enc encNat budget := by
  have hpositions := encBoundedSurfaceDigits_workPositions_budget hd
  simp only [BoundedSurfaceDigits.writtenWorkPositions, surfaceRadixReplace, surfaceRadixDigit]
  fun_prop

private theorem boundedWorkHeadMove_inSpace {α : Type} {enc : α ↪ List Bool}
    {s head budget : α → ℕ} (step : SignType)
    (hh : ComputableInSpace head enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) :
    ComputableInSpace (fun x => boundedWorkHeadMove (s x) (head x) step)
      enc (encOption encNat) budget := by
  cases step with
  | zero => exact budget_optionSome hh
  | neg =>
    exact budget_iteProp (budget_natIsZero hh) (budget_const none)
      (budget_optionSome (budget_natPred hh))
  | pos =>
    exact budget_iteProp (budget_natLt hh (budget_natMul (budget_const 2) hs))
      (budget_optionSome (budget_natSucc hh)) (budget_const none)

/-- Test a fixed work-tape action against two decoded surface IDs within the same workspace. -/
theorem BoundedSurfaceDigits.matchesWorkTape_inSpace {α : Type} {enc : α ↪ List Bool}
    {before after : α → BoundedSurfaceDigits} {s budget : α → ℕ} {k : ℕ}
    (i : Fin k) (write : Option (Option Bool)) (step : SignType)
    (hb : ComputableInSpace before enc encBoundedSurfaceDigits budget)
    (ha : ComputableInSpace after enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace
      (fun x => (before x).matchesWorkTape (after x) k (s x) i.val write step)
      enc encBool budget := by
  have hmove := budget_decideEq
    (boundedWorkHeadMove_inSpace step (BoundedSurfaceDigits.workHead_inSpace i hb hs) hs)
    (budget_optionSome (BoundedSurfaceDigits.workHead_inSpace i ha hs))
  have hafter := boundedWorkTapeWord_inSpace i
    (encBoundedSurfaceDigits_workContents_budget ha) hs hRadius
  cases write with
  | none =>
    have hbefore := boundedWorkTapeWord_inSpace i
      (encBoundedSurfaceDigits_workContents_budget hb) hs hRadius
    exact budget_boolAnd hmove (budget_natEq hbefore hafter)
  | some value =>
    have hwrite := BoundedSurfaceDigits.writtenWorkContents_inSpace i hb hs hRadius
      (budget_const (symbolCode value))
    have hbefore := boundedWorkTapeWord_inSpace i hwrite hs hRadius
    exact budget_boolAnd hmove (budget_natEq hbefore hafter)

/-- Test all work-tape components of a fixed action within the same workspace. -/
private theorem BoundedSurfaceDigits.matchesWorkTapes_inSpace {α : Type} {enc : α ↪ List Bool}
    {before after : α → BoundedSurfaceDigits} {s budget : α → ℕ} {k : ℕ}
    (action : Fin k → Option (Option Bool) × SignType)
    (hb : ComputableInSpace before enc encBoundedSurfaceDigits budget)
    (ha : ComputableInSpace after enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => (before x).matchesWorkTapes (after x) (s x) action)
      enc encBool budget := by
  have h := budget_listAll (List.ofFn fun i : Fin k => i) fun i =>
    BoundedSurfaceDigits.matchesWorkTape_inSpace i (action i).1 (action i).2 hb ha hs hRadius
  exact h.of_enc_eq fun x => by
    simp only [BoundedSurfaceDigits.matchesWorkTapes, List.map_ofFn, Function.comp_def]

/-- Check a fixed transition's required observation within the supplied workspace. -/
theorem BoundedSurfaceDigits.matchesObservation_inSpace {α : Type} {enc : α ↪ List Bool}
    {d : α → BoundedSurfaceDigits} {s budget : α → ℕ} {k mStack mState : ℕ}
    {StackSym State : Type*} (state : State) (top : Option StackSym)
    (work : Fin k → Option Bool) (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (hd : ComputableInSpace d enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => (d x).matchesObservation (s x) state top work eStack eState)
      enc encBool budget := by
  have hstate := budget_natEq (encBoundedSurfaceDigits_state_budget hd)
    (budget_const (optionEquivFin eState (some state)).val)
  have htop := budget_natEq (encBoundedSurfaceDigits_top_budget hd)
    (budget_const (optionEquivFin eStack top).val)
  have hwork := budget_listAll (List.ofFn fun i : Fin k => i) fun i =>
    budget_natEq (BoundedSurfaceDigits.workSymbol_inSpace i hd hs hRadius)
      (budget_const (symbolCode (work i)))
  refine (budget_boolAnd (budget_boolAnd hstate htop) hwork).of_enc_eq fun x => ?_
  simp only [BoundedSurfaceDigits.matchesObservation, List.map_ofFn, Function.comp_def]

/-- Test a fixed tape action and destination stack top within the same workspace budget. -/
theorem BoundedSurfaceDigits.matchesTapeAction_inSpace {α : Type} {enc : α ↪ List Bool}
    {before after : α → BoundedSurfaceDigits} {n s budget : α → ℕ}
    {k mStack mState : ℕ} {StackSym State : Type*}
    (act : Turing.Action k Bool State) (newTop : Option StackSym)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (hb : ComputableInSpace before enc encBoundedSurfaceDigits budget)
    (ha : ComputableInSpace after enc encBoundedSurfaceDigits budget)
    (hn : ComputableInSpace n enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace
      (fun x => (before x).matchesTapeAction (after x) (n x) (s x) act newTop eStack eState)
      enc encBool budget := by
  have hpos := budget_natEq (encBoundedSurfaceDigits_inputPos_budget ha)
    (inputMove_budget act.inputTape hn
      (encBoundedSurfaceDigits_inputPos_budget hb))
  have hout := budget_natEq (encBoundedSurfaceDigits_output_budget ha)
    (outputStep_budget act.output
      (encBoundedSurfaceDigits_output_budget hb))
  have hstate := budget_natEq (encBoundedSurfaceDigits_state_budget ha)
    (budget_const (optionEquivFin eState act.state).val)
  have htop := budget_natEq (encBoundedSurfaceDigits_top_budget ha)
    (budget_const (optionEquivFin eStack newTop).val)
  exact budget_boolAnd
    (budget_boolAnd (budget_boolAnd (budget_boolAnd hpos hstate) htop) hout)
    (BoundedSurfaceDigits.matchesWorkTapes_inSpace act.workTapes hb ha hs hRadius)

end Turing.AuxPDA
