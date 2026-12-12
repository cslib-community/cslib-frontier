/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DetectorMaxExpr
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorCallSpace
public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyNumExpr
public import CslibFrontier.Computability.StreamArithmetic.NumProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite

/-!
# Digits of the terminal column multiplier

A correction's multiplier reads its terminal detectors at the previous budget.
A preparation, or a task without terminal detectors, has multiplier one.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Probability Cslib.SignedDigitStream Cslib.StreamArithmetic
open Matrix.FourthRootHierarchyParams

/-- The active detector prefix of the column multiplier. -/
def RowTaskData.multiplierCount {m : ℕ} (τ : RowTaskData m) (rounds : ℕ) : Option ℕ :=
  if τ.prep then none else
    match τ.kind with
    | .pilotCorr i => some (i + 1)
    | .corr _ => some rounds
    | _ => none

/-- The stored task chooses the same detector prefix as its semantic task. -/
theorem RowTaskData.multiplierCount_ofTask {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] (τ : RowTask P HP) :
    (ofTask τ).multiplierCount HP.k = if τ.prep then none else τ.detectors := by
  cases hk : τ.kind <;> cases hp : τ.prep <;>
    simp [multiplierCount, ofTask, hk, hp, RowTask.detectors]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace in
/-- The count is read using the stored kind tag and index, suppressing the preparation case. -/
theorem RowTaskData.budget_multiplierCount {m : ℕ} {α : Type} {enc : α ↪ List Bool}
    {S : α → ℕ} {τ : α → RowTaskData m} (rounds : ℕ)
    (ht : ComputableInSpace τ enc encRowTaskData S) :
    ComputableInSpace (fun x => (τ x).multiplierCount rounds) enc (encOption encNat) S := by
  let indexed (p : Fin 3 × ℕ) := if p.1 = 0 then some (p.2 + 1)
    else if p.1 = 1 then some rounds else none
  have indexedSpace : ComputableInSpace indexed
      (encPair (encFinite (Fin 3)) encNat) (encOption encNat)
      fun p => (encPair (encFinite (Fin 3)) encNat p).length :=
    budget_iteProp (budget_finite (fun i : Fin 3 => decide (i = 0)) (fst _ _))
      (budget_optionSome (budget_natAdd (snd _ _) (budget_const 1)))
      (budget_iteProp (budget_finite (fun i : Fin 3 => decide (i = 1)) (fst _ _))
        (budget_const (some rounds)) (budget_const none))
  have hk := budget_comp_linear (RowKind.cases_inSpace m none (budget_const none) indexedSpace)
    (encRowTaskData_kind_budget ht)
  refine (budget_ite (encRowTaskData_prep_budget ht) (budget_const none) hk).of_enc_eq ?_
  intro x
  cases h : (τ x).kind <;> simp [multiplierCount, h, indexed]

/-- The arithmetic expression for the multiplier at the terminal cursor. -/
def columnMultiplierExpr : Option ℕ → NumExpr ℕ
  | none => .const 1 1
  | some n => exprγ 0 (detectorMaxExpr id n)

/-- Read the detector digits at the terminal, or return the stream of one when no detector
calls are needed. -/
noncomputable def RowCallData.columnMultiplierDigits {m : ℕ} (r : RowCallData m) (rounds : ℕ)
    (read : VecCallData → ℕ → Dig) (t : ℕ) : Dig :=
  let expr := columnMultiplierExpr (r.task.multiplierCount rounds)
  NumCtx.dig (fun i => read (r.terminalDetectorCall i)) ⟨.main expr, t, 0⟩

/-- The multiplier reads only the terminal detector calls of the row. -/
theorem RowCallData.columnMultiplierDigits_congr {m : ℕ} (r : RowCallData m) (rounds : ℕ)
    {read read' : VecCallData → ℕ → Dig}
    (h : ∀ i, read (r.terminalDetectorCall i) = read' (r.terminalDetectorCall i)) :
    r.columnMultiplierDigits rounds read = r.columnMultiplierDigits rounds read' := by
  funext t
  simp only [columnMultiplierDigits, h]

/-- The terminal detector streams yield the task multiplier. Detector values are requested
only for the chosen active prefix, at the preceding budget. -/
theorem RowCallData.columnMultiplierDigits_value {P : ℕ} [Fact P.Prime]
    {E : ℕ → Estimates P concreteParams} (τ : RowTask P concreteParams)
    (M port : ℕ) (σ : Environment P 3) (y : ZMod P) (read : VecCallData → ℕ → Dig)
    (hE : (E (M - 1)).Shaped) :
    let r : RowCallData concreteParams.m := ⟨.ofTask τ, M, ofEnv σ, port⟩
    (∀ n, r.task.multiplierCount concreteParams.k = some n → ∀ i < n,
      (streamVal fun t => (read (r.terminalDetectorCall i) t).val) =
        (E (M - 1)).vec (terminalDetector τ.frame τ.stage i) σ y) →
    (streamVal fun t => (r.columnMultiplierDigits concreteParams.k read t).val) =
      taskMult E M τ σ y := by
  intro r hread
  let f i := read (r.terminalDetectorCall i)
  let a i := streamVal fun t => (f i t).val
  let n := r.task.multiplierCount concreteParams.k
  have hn : n = if τ.prep then none else τ.detectors := RowTaskData.multiplierCount_ofTask τ
  have ht : taskMult E M τ σ y =
      n.elim 1 (fun k => concreteParams.γ
        (maxVec (fun i => (E (M - 1)).vec (terminalDetector τ.frame τ.stage i)) k σ y)) := by
    rw [hn, taskMult]
    cases τ.prep <;> cases τ.detectors <;> rfl
  change (streamVal fun t => (NumCtx.dig f ⟨.main (columnMultiplierExpr n), t, 0⟩).val) = _
  rw [ht]
  cases h : n with
  | none =>
    have hv : (columnMultiplierExpr none).Valid a := ⟨le_rfl, by decide⟩
    rw [NumExpr.streamVal_dig _ hv]
    norm_num [columnMultiplierExpr, NumExpr.eval]
  | some k =>
    have hdet (i : ℕ) (hi : i < k) : a i =
        (E (M - 1)).vec (terminalDetector τ.frame τ.stage i) σ y ∧ |a i| ≤ 1 := by
      have he := hread k h i hi
      have hv := hE.vec (terminalDetector τ.frame τ.stage i) σ y
      change a i = _ at he
      refine ⟨he, ?_⟩
      rw [he, abs_of_nonneg hv.1]
      exact hv.2
    obtain ⟨hm, hmVal⟩ := detectorMaxExpr_spec id
      (fun i => (E (M - 1)).vec (terminalDetector τ.frame τ.stage i)) σ y k hdet
    obtain ⟨hv, hvVal⟩ := exprγ_spec 0 hm
    change (streamVal fun t =>
      (NumCtx.dig f ⟨.main (exprγ 0 (detectorMaxExpr id k)), t, 0⟩).val) = _
    rw [NumExpr.streamVal_dig _ hv]
    change (exprγ 0 (detectorMaxExpr id k)).eval a = _
    rw [hvVal, hmVal, pow_zero, one_mul, Option.elim_some]

end Matrix.HierarchyParams.H4RankEnvironment
