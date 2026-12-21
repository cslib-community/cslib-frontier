/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.CSP.Edge.Solver.Program
import CslibFrontier.Computability.PolyTime.CSP.Edge.Solver.Driver
import CslibFrontier.Computability.PolyTime.CSP.Edge.Solver.Native
import CslibFrontier.Computability.PolyTime.CSP.Edge.Solver.Agreement
import CslibFrontier.Computability.PolyTime.CSP.Edge.Solver.GuardPolyTime
import CslibFrontier.Algorithms.Lean.EdgeCSP.Solver.Rows
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Bool

/-!
# Native polynomial-time complete optimization

One checked improvement is followed by an outer list-funded optimization loop. The first
optimal status freezes that loop. Native certificates cover every raw complete framed CSP;
model and row checks are all internal, including malformed arities and sparse binary names.
The finite representation and resource bookkeeping are original.
-/

public section

namespace Cslib.Complexity.CSP.EdgeSolver.Program

open Cslib.Logic.PL Cslib.Logic.PL.CSP Turing.MultiTapeTM
open scoped Cslib.Complexity.CSP.EdgeAugmenting Cslib.Complexity.CSP.EdgeForest

private theorem initial_buffer (F : CSP Table ℕ) (h : checkModel F = true) :
    (incidenceList F).map (initial F) = (initialRows F).flatten :=
  Solver.materialize_labels F (initialRows F) (by simp [initialRows])
    (fun i => (initialRows_spec F h i).2)

private theorem computableInPolyTime_initialBuffer : ComputableInPolyTime
    (fun F : CSP Table ℕ => (initialRows F).flatten) (encCSP encTable encNat)
    (encList encBool) := by
  have hr := encTable_rows_deg.computableInPolyTime
  have hm : ComputableInPolyTime initialRows (encCSP encTable encNat)
      (encList (encList encBool)) := by
    unfold initialRows
    fun_prop
  simpa only [List.flatten_eq_flatMap] using
    ComputableInPolyTime.flatMapWithInput hm (ComputableInPolyTime.snd _ _)

private def checkedStep (F : CSP Table ℕ) (state : OptimizeState) : OptimizeState :=
  if state.stopped then state else
    (safeImprove ⟨F, state.labels⟩).elim ⟨state.labels, true⟩ fun bits => ⟨bits, false⟩

private theorem poly_checkedStep : ComputableInPolyTime
    (fun p : CSP Table ℕ × OptimizeState => checkedStep p.1 p.2)
    (encProd (encCSP encTable encNat) encOptimizeState) encOptimizeState := by
  fun_prop [checkedStep]

private theorem checkedStep_growth (F : CSP Table ℕ) (state : OptimizeState) :
    (encOptimizeState (checkedStep F state)).length ≤ (encOptimizeState state).length +
      (6 * (CSP.occurrences F).length + 2) := by
  rcases state with ⟨bits, stopped⟩
  cases stopped with
  | true => simp [checkedStep]
  | false =>
    cases hi : safeImprove ⟨F, bits⟩ with
    | none =>
      simp [checkedStep, hi, encOptimizeState_apply, encOptimizeStateFields, encBool_apply]
    | some out =>
      have hw := safeImprove_width ⟨F, bits⟩ hi
      enc_len [checkedStep, Bool.false_eq_true, ↓reduceIte, hi, Option.elim_some,
        encOptimizeState_apply, encOptimizeStateFields, length_encList_encBool,
        occurrences_eq_map_incidenceList, List.length_map] at hw ⊢

private def ValidState (F : CSP Table ℕ) (state : OptimizeState) : Prop :=
  ∃ f : OccurrenceLabeling F Bool, ValidLabeling Table.sem f ∧ state.labels = buffer f

private theorem checkedStep_eq (F : CSP Table ℕ) (state : OptimizeState)
    (hF : EdgeInstance F) (hM : EdgeInstance.EvenConstraints Table.sem F)
    (hvalid : ValidState F state) : checkedStep F state = optimizeStep F state := by
  obtain ⟨f, hf, hbits⟩ := hvalid
  rcases state with ⟨bits, stopped⟩
  dsimp only at hbits
  subst bits
  cases stopped with
  | true => rfl
  | false =>
    simp only [checkedStep, optimizeStep, Bool.false_eq_true, ↓reduceIte,
      safeImprove_buffer F f hF hf hM]
    cases improve ⟨F, buffer f⟩ <;> rfl

private theorem optimizeStep_valid (F : CSP Table ℕ) (state : OptimizeState)
    (hF : EdgeInstance F) (hM : EdgeInstance.EvenConstraints Table.sem F)
    (hvalid : ValidState F state) : ValidState F (optimizeStep F state) := by
  obtain ⟨f, hf, hbits⟩ := hvalid
  rcases state with ⟨bits, stopped⟩
  dsimp only at hbits
  subst bits
  cases stopped with
  | true => exact ⟨f, hf, rfl⟩
  | false =>
    have hs := Solver.improve_spec (F.contractionMeasure + 1) F f (by omega) hF hf hM
    simp only [optimizeStep, Bool.false_eq_true, ↓reduceIte, improve_eq_source F f hF hf hM]
    cases he : Solver.improve (F.contractionMeasure + 1) F f with
    | none => exact ⟨f, hf, rfl⟩
    | some g => exact ⟨g, (he ▸ hs).1, rfl⟩

private theorem checked_iterate_eq (F : CSP Table ℕ) (state : OptimizeState)
    (hF : EdgeInstance F) (hM : EdgeInstance.EvenConstraints Table.sem F)
    (hvalid : ValidState F state) (n : ℕ) :
    (checkedStep F)^[n] state = (optimizeStep F)^[n] state := by
  have hv (n : ℕ) : ValidState F ((optimizeStep F)^[n] state) := by
    induction n with
    | zero => exact hvalid
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact optimizeStep_valid F _ hF hM ih
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact checkedStep_eq F _ hF hM (hv n)
/-- The complete optimizer is ordinary native polynomial-time in the full framed original
input, including every raw malformed explicit table and every binary label bit. -/
theorem computableInPolyTime_optimize : ComputableInPolyTime optimize
    (encCSP encTable encNat) (encSilentOption (encList encBool)) := by
  have hv := computableInPolyTime_vars encTable encNat
  have huniq : ComputableInPolyTime (fun F : CSP Table ℕ => F.vars.eraseDups)
      (encCSP encTable encNat) (encList encNat) := by
    change ComputableInPolyTime (fun F : CSP Table ℕ => F.vars.eraseDupsBy (fun a b => a == b))
      (encCSP encTable encNat) (encList encNat)
    exact ComputableInPolyTime.eraseDupsByWithInput hv (by fun_prop)
  have hcount : ComputableInPolyTime
      (fun F : CSP Table ℕ => F.vars.eraseDups.length + 1) (encCSP encTable encNat) encUnary := by
    fun_prop
  have hinit : ComputableInPolyTime
      (fun F : CSP Table ℕ => (⟨(initialRows F).flatten, false⟩ : OptimizeState))
      (encCSP encTable encNat) encOptimizeState := by
    have hi := computableInPolyTime_initialBuffer
    fun_prop
  have hg : ComputableInPolyTime
      (fun F : CSP Table ℕ => 6 * (CSP.occurrences F).length + 2)
      (encCSP encTable encNat) encUnary := by
    have hr := EdgeAugmenting.poly_records
    fun_prop
  have hloop : ComputableInPolyTime
      (fun F : CSP Table ℕ => (checkedStep F)^[F.vars.eraseDups.length + 1]
        ⟨(initialRows F).flatten, false⟩) (encCSP encTable encNat) encOptimizeState := by
    apply ComputableInPolyTime.iterateWithInput_of_bounded_growth hcount hinit
      poly_checkedStep
    refine ⟨?_, checkedStep_growth⟩
    simpa only [encUnary_apply, List.length_replicate] using hg.polyBounded_length
  have hguard := computableInPolyTime_checkModel
  have hresult := hguard.ite'
    ((ComputableInPolyTime.optionSome (encList encBool)).comp
      (encOptimizeState_labels_polyTime hloop))
    (ComputableInPolyTime.const none)
  apply hresult.of_enc_eq
  intro F
  by_cases hm : checkModel F = true
  · obtain ⟨hF, hM⟩ := checkModel_sound F hm
    simp only [optimize, hm, ↓reduceIte, Function.comp_def, ← initial_buffer F hm,
      checked_iterate_eq F ⟨buffer (initial F), false⟩ hF hM ⟨initial F, initial_valid F hm, rfl⟩]
  · simp [optimize, hm]

/-- The native decision routine supplies every model check internally and charges the full
complete framed CSP, with no input-validity premise in the runtime certificate. -/
theorem computableInPolyTime_decideSAT : ComputableInPolyTime decideSAT
    (encCSP encTable encNat) encBool := by
  have ho := computableInPolyTime_optimize
  have hv := computableInPolyTime_vars encTable encNat
  unfold decideSAT
  option_match_to_elim
  fun_prop

end Cslib.Complexity.CSP.EdgeSolver.Program
