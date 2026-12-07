/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.ArthurMerlin
import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.HierarchyCollapse
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import Mathlib.Tactic.NormNum

/-!
# Checked witnesses for `StatisticalDifference.HierarchyCollapse`

Non-vacuity witnesses for `StatisticalDifference (2 / 3) (1 / 3)` (1-bit constant circuits with
`Δ = 1` vs `Δ = 0`), and concrete `BPP ⊆ ReducibleToSD ⊆ AM ⊆ Π₂ ∩ PSPACE` and
`PromiseReducibleToSD ⊆ PromiseAM` membership witnesses.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.StatisticalDifferenceHierarchyCollapse

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Probability.PMF
open Turing.MultiTapeTM

/-! ### Concrete 1-bit `SDInstance` witnesses (`Δ = 1` vs `Δ = 0`) -/

/-- Constant 1-bit circuit on 1 input bit. -/
private def constBit1 (b : Bool) : Circuit signature 1 1 :=
  Circuit.oneGate (Op.const b) Fin.elim0

private theorem outputDist_constBit1 (b : Bool) :
    (constBit1 b).outputDist interpretation = PMF.pure (fun _ => b) := by
  rw [Circuit.outputDist, show (constBit1 b).eval interpretation =
    Function.const _ (fun _ => b) from funext fun _ => funext fun _ => rfl, PMF.map_const]

/-- Far 1-bit `SDInstance` (`Δ = 1`): constant `false` vs constant `true`. -/
private def farBit1 : SDInstance := ⟨1, 1, constBit1 false, constBit1 true⟩

/-- Near 1-bit `SDInstance` (`Δ = 0`): constant `false` vs constant `false`. -/
private def nearBit1 : SDInstance := ⟨1, 1, constBit1 false, constBit1 false⟩

private theorem farBit1_distance : farBit1.distance = 1 := by
  rw [SDInstance.distance, farBit1, outputDist_constBit1, outputDist_constBit1, dist_pure_left,
    PMF.pure_apply_of_ne]
  · simp
  · intro h
    simpa using congrFun h 0

private theorem nearBit1_distance : nearBit1.distance = 0 :=
  dist_self _

/-- `farBit1` is a yes-instance and `nearBit1` is a no-instance of
`StatisticalDifference (2 / 3) (1 / 3)`. -/
example :
    farBit1 ∈ (StatisticalDifference (2 / 3) (1 / 3)).yes ∧
    farBit1 ∉ (StatisticalDifference (2 / 3) (1 / 3)).no ∧
    nearBit1 ∈ (StatisticalDifference (2 / 3) (1 / 3)).no ∧
    nearBit1 ∉ (StatisticalDifference (2 / 3) (1 / 3)).yes := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_yes_statisticalDifference, farBit1_distance]
    norm_num
  · rw [mem_no_statisticalDifference (by norm_num), farBit1_distance]
    norm_num
  · rw [mem_no_statisticalDifference (by norm_num), nearBit1_distance]
    norm_num
  · rw [mem_yes_statisticalDifference, nearBit1_distance]
    norm_num

/-! ### Concrete class-chain and promise-class witnesses -/

private theorem head_mem_BPP : {w : List Bool | w.headD false = true} ∈ BPP encBits :=
  P_subset_BPP ⟨fun w => w.headD false, by fun_prop, fun _ => Iff.rfl⟩

example :
    {w : List Bool | w.headD false = true} ∈ ReducibleToSD encBits ∧
    {w : List Bool | w.headD false = true} ∈ AM encBits ∧
    {w : List Bool | w.headD false = true} ∈ PiP 2 encBits ∧
    {w : List Bool | w.headD false = true} ∈ PSPACE encBits ∧
    PromiseProblem.ofSet {w : List Bool | w.headD false = true} ∈ PromiseAM encBits ∧
    StatisticalDifference (2 / 3) (1 / 3) ∈ PromiseAM encSDInstance :=
  let hPSZK := PromiseBPP_subset_PromiseReducibleToSD encBits head_mem_BPP
  let hSZK := BPP_subset_ReducibleToSD encBits head_mem_BPP
  ⟨hSZK, reducibleToSD_subset_AM hSZK, reducibleToSD_subset_PiP_two encBits hSZK,
    reducibleToSD_subset_PSPACE encBits hSZK, PromiseReducibleToSD_subset_PromiseAM encBits hPSZK,
    statisticalDifference_mem_PromiseAM⟩

end CslibFrontierTests.StatisticalDifferenceHierarchyCollapse
