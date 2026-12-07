/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for `CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow`

Exercises `CostFlowInstance.encode`, `CostFlowInstance.solve_eq_none_iff`,
`CostFlowInstance.solve_some_isMinCost`, `sharpCycle_boundary_witness`, `program_spec`,
`not_readsWidth_program`, `isRandFree_program`, and `maxFlow_of_costScaling` on concrete
feasible, infeasible, sharp-cycle, and maximum-flow instances.
-/

public section

namespace CslibFrontierTests.Algorithms.WordRAM.CostScalingMinCostFlow

open Cslib.Algorithms.WordRAM
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow
open Cslib.WordRAM

/-- Three-vertex feasible instance: supply `3` at `0`, demand `-3` at `2`, cheap 2-hop path
`0 → 1 → 2` (cap `2`, cost `2 + 3 = 5`) and direct arc `0 → 2` (cap `3`, cost `10`). -/
abbrev feasibleInst : CostFlowInstance where
  n := 3
  cap u v :=
    if u.val = 0 ∧ v.val = 1 then 2
    else if u.val = 1 ∧ v.val = 2 then 2
    else if u.val = 0 ∧ v.val = 2 then 3
    else 0
  cost u v :=
    if u.val = 0 ∧ v.val = 1 then 2
    else if u.val = 1 ∧ v.val = 2 then 3
    else if u.val = 0 ∧ v.val = 2 then 10
    else 0
  balance v := if v.val = 0 then 3 else if v.val = 2 then -3 else 0

/-- Two-vertex infeasible instance: supply `3` at `0`, demand `-3` at `1`, capacity `1`. -/
abbrev infeasibleInst : CostFlowInstance where
  n := 2
  cap u v := if u.val = 0 ∧ v.val = 1 then 1 else 0
  cost _ _ := 1
  balance v := if v.val = 0 then 3 else -3

/-- Three-vertex max-flow instance: `0 → 1` (cap `2`), `1 → 2` (cap `3`), `0 → 2` (cap `1`). -/
abbrev maxFlowInst : PushRelabel.Instance where
  n := 3
  s := 0
  t := 2
  cap u v :=
    if u.val = 0 ∧ v.val = 1 then 2
    else if u.val = 1 ∧ v.val = 2 then 3
    else if u.val = 0 ∧ v.val = 2 then 1
    else 0

theorem feasibleInst_encode_length : feasibleInst.encode.length = 22 := by
  simpa using feasibleInst.length_encode

theorem feasibleInst_solve_and_wordRAM :
    (∃ res, feasibleInst.solve = some res ∧
      ∃ f : feasibleInst.toCostNetwork.Flow, f.toFun = res.fst ∧ f.IsMinCost ∧ f.totalCost = 20) ∧
    (∃ steps ≤ mcfTime 3 feasibleInst.maxAbsCost,
      ExecutesList 24 program (.init feasibleInst.encode) feasibleInst.answerWords steps) := by
  let f₀ : feasibleInst.toCostNetwork.Flow :=
    { toFun := fun u v =>
        if u.val = 0 ∧ v.val = 1 then 2
        else if u.val = 1 ∧ v.val = 2 then 2
        else if u.val = 0 ∧ v.val = 2 then 1
        else 0
      le_cap := by decide
      balance_eq := by decide }
  have hcost₀ : f₀.totalCost = 20 := by decide
  have hne : feasibleInst.solve ≠ none :=
    mt (CostFlowInstance.solve_eq_none_iff _).mp (not_not.mpr ⟨f₀⟩)
  cases hsol : feasibleInst.solve with
  | none => exact absurd hsol hne
  | some res =>
    obtain ⟨f, hfeq, hfmin, _, _⟩ := CostFlowInstance.solve_some_isMinCost hsol
    have hle : f.totalCost ≤ 20 := hcost₀ ▸ hfmin f₀
    have hge : 20 ≤ f.totalCost := by
      have hb0 := f.balance_eq 0
      have hb1 := f.balance_eq 1
      have hc01 : f.toFun 0 1 ≤ 2 := f.le_cap 0 1
      have hc10 : f.toFun 1 0 ≤ 0 := f.le_cap 1 0
      have hc20 : f.toFun 2 0 ≤ 0 := f.le_cap 2 0
      have hc21 : f.toFun 2 1 ≤ 0 := f.le_cap 2 1
      have htot : f.totalCost =
          (f.toFun 0 1 : ℤ) * 2 + (f.toFun 1 2 : ℤ) * 3 + (f.toFun 0 2 : ℤ) * 10 := by
        simp [Cslib.Algorithms.Lean.MaxFlow.CostNetwork.Flow.totalCost,
          CostFlowInstance.toCostNetwork, Fin.sum_univ_three]
        ring
      have h0 : ((f.toFun 0 0 : ℤ) + f.toFun 0 1 + f.toFun 0 2) -
          ((f.toFun 0 0 : ℤ) + f.toFun 1 0 + f.toFun 2 0) = 3 := by
        simpa [CostFlowInstance.toCostNetwork, Fin.sum_univ_three] using hb0
      have h1 : ((f.toFun 1 0 : ℤ) + f.toFun 1 1 + f.toFun 1 2) -
          ((f.toFun 0 1 : ℤ) + f.toFun 1 1 + f.toFun 2 1) = 0 := by
        simpa [CostFlowInstance.toCostNetwork, Fin.sum_univ_three] using hb1
      omega
    have hw : Fits 24 feasibleInst.wordBound := by decide
    have hin : InputFits 24 feasibleInst.encode := by decide
    exact ⟨⟨res, rfl, f, hfeq, hfmin, by omega⟩, program_spec feasibleInst hw hin⟩

theorem infeasibleInst_solve_none :
    infeasibleInst.solve = none ∧ infeasibleInst.answerWords = [] := by
  have hnone : infeasibleInst.solve = none := by
    rw [CostFlowInstance.solve_eq_none_iff]
    rintro ⟨f⟩
    have hb : ((f.toFun 0 0 : ℤ) + f.toFun 0 1) - ((f.toFun 0 0 : ℤ) + f.toFun 1 0) = 3 := by
      simpa [CostFlowInstance.toCostNetwork, Fin.sum_univ_two] using f.balance_eq 0
    have hc1 : f.toFun 0 1 ≤ 1 := f.le_cap 0 1
    omega
  exact ⟨hnone, by simp [CostFlowInstance.answerWords, hnone]⟩

theorem sharpCycle_witness_3 :
    let M := sharpCycleNetwork 3 2
    IsEpsOptimal M (sharpCycleZeroFlow 3 2) (fun _ => 0) 2 ∧
      |reducedCost M (fun _ => 0) 0 1| = 4 ∧
      (sharpCycleZeroFlow 3 2).IsMinCost ∧
      (sharpCycleUnitFlow 3 (by decide) 2).IsMinCost ∧
      sharpCycleUnitFlow 3 (by decide) 2 0 1 ≠ sharpCycleZeroFlow 3 2 0 1 :=
  sharpCycle_boundary_witness 3 (by decide) 2 (by decide)

theorem maxFlowInst_wordRAM :
    (∃ steps ≤ mcfTime 4 1,
      ExecutesList 24 program (.init (ofMaxFlowInstance maxFlowInst).encode)
        (ofMaxFlowInstance maxFlowInst).answerWords steps) ∧
    (∃ res, (ofMaxFlowInstance maxFlowInst).solve = some res ∧
      ∃ f : maxFlowInst.toNetwork.Flow, f.IsMaxFlow ∧ f.value = 3) := by
  have hw : Fits 24 (ofMaxFlowInstance maxFlowInst).wordBound := by decide
  obtain ⟨hex, res, hsol, f, _, hmax⟩ := maxFlow_of_costScaling maxFlowInst hw
  let f₀ : maxFlowInst.toNetwork.Flow :=
    { toFun := fun u v =>
        if u.val = 0 ∧ v.val = 1 then 2
        else if u.val = 1 ∧ v.val = 2 then 2
        else if u.val = 0 ∧ v.val = 2 then 1
        else 0
      le_cap := by decide
      conserve := by decide }
  have hge : 3 ≤ f.value := by
    have hv₀ : f₀.value = 3 := by decide
    exact hv₀ ▸ hmax f₀
  have hle : f.value ≤ 3 := by
    have hc1 : f.toFun 0 1 ≤ 2 := f.le_cap 0 1
    have hc2 : f.toFun 0 2 ≤ 1 := f.le_cap 0 2
    have hval : f.value = ((f.toFun 0 0 : ℤ) + f.toFun 0 1 + f.toFun 0 2) -
        ((f.toFun 0 0 : ℤ) + f.toFun 1 0 + f.toFun 2 0) := by
      simp [Cslib.Algorithms.Lean.MaxFlow.Network.Flow.value,
        Cslib.Algorithms.Lean.MaxFlow.Network.Flow.netOut, PushRelabel.Instance.toNetwork,
        Fin.sum_univ_three]
    omega
  exact ⟨hex, res, hsol, f, hmax, by omega⟩

theorem program_width_independent_and_deterministic :
    ¬ program.ReadsWidth ∧ program.IsRandFree :=
  ⟨not_readsWidth_program, isRandFree_program⟩

end CslibFrontierTests.Algorithms.WordRAM.CostScalingMinCostFlow
