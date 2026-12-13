/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Circuit.Boolean.Polarization.PolyTime
import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.Overlap
import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.PolyTime
import CslibFrontier.Probability.StatisticalDistance.ClosedForm

/-!
# Statistical Difference and circuit polarization tests

Concrete `decide`, `fun_prop`, and boundary checks for `parityComplete`, `xorMixCircuit`,
`SDInstance` (`far` vs `near`, `affineOverlapCount`, `encSDInstance`), `replicateCode` (incl. zero
copies), and `muxCircuit`.
-/

namespace CslibFrontierTests.StatisticalDifference

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.Probability.PMF Turing.MultiTapeTM

-- Completion to a parity (incl. empty input), replicated codes (2 & 0 copies), and `muxCircuit`.
example :
    parityComplete true (![true, true] : BitString 2) = ![true, true, true] ∧
    parityComplete false (![true, false] : BitString 2) = ![true, false, true] ∧
    parityComplete false (fun i : Fin 0 => i.elim0) = ![false] ∧
    replicateCode 1 2 ([(.not, [0])], [1]) = ([(.not, [0]), (.not, [1])], [2, 3]) ∧
    replicateCode 1 0 ([(.not, [0])], [1]) = ([], []) ∧
    (muxCircuit 2).code.1.length = 7 := by
  decide

example : ComputableInPolyTime (fun w => (muxCircuit w).code) encUnary encCode := by
  fun_prop

private def constCircuit (b : Bool) : Circuit signature 0 1 :=
  ⟨Program.empty.gate ⟨.const b, Fin.elim0⟩, fun _ => .gate (Fin.last 0)⟩

private theorem eval_constCircuit (b : Bool) :
    (constCircuit b).eval interpretation = Function.const _ (fun _ => b) := by
  funext x i
  exact (Program.eval_gate_last _ _ interpretation x).trans rfl

private theorem outputDist_constCircuit (b : Bool) :
    (constCircuit b).outputDist interpretation = PMF.pure (fun _ => b) := by
  rw [Circuit.outputDist, eval_constCircuit, PMF.map_const]

private theorem dist_pure_const : dist (PMF.pure (fun _ : Fin 1 => false))
    (PMF.pure (fun _ : Fin 1 => true)) = 1 := by
  rw [dist_pure_left, PMF.pure_apply_of_ne]
  · simp
  · intro h; simpa using congrFun h 0

-- Concrete `xorMixCircuit` evaluation for both parities (`true` → `[false, true]`,
-- `false` → `[false, false]`).
example (d : Fin 2 → BitString 0) :
    BitString.block ((xorMixCircuit (constCircuit false) (constCircuit true) 1 true).eval
      interpretation (Fin.append ![false] (BitString.blocksEquiv.symm d))) =
      (![fun _ => false, fun _ => true] : Fin 2 → BitString 1) ∧
    BitString.block ((xorMixCircuit (constCircuit false) (constCircuit true) 1 false).eval
      interpretation (Fin.append ![false] (BitString.blocksEquiv.symm d))) =
      (![fun _ => false, fun _ => false] : Fin 2 → BitString 1) := by
  have ht : parityComplete true (![false] : BitString 1) = ![false, true] := by decide
  have hf : parityComplete false (![false] : BitString 1) = ![false, false] := by decide
  constructor
  · rw [eval_xorMixCircuit, eval_constCircuit, eval_constCircuit, ht]
    funext i; fin_cases i <;> rfl
  · rw [eval_xorMixCircuit, eval_constCircuit, eval_constCircuit, hf]
    funext i; fin_cases i <;> rfl

-- `far` (`Δ = 1`, overlap `0`) vs `near` (`Δ = 0`, overlap `1`) and encoding separation.
private def far : SDInstance := ⟨0, 1, constCircuit false, constCircuit true⟩
private def near : SDInstance := ⟨0, 1, constCircuit false, constCircuit false⟩

example : near.affineOverlapCount = 1 ∧ far.affineOverlapCount = 0 := by decide

private theorem far_distance : far.distance = 1 := by
  rw [SDInstance.distance, far, outputDist_constCircuit, outputDist_constCircuit]
  exact dist_pure_const

example :
    far ∈ (StatisticalDifference (2 / 3) (1 / 3)).yes ∧
    far ∉ (StatisticalDifference (2 / 3) (1 / 3)).no ∧
    near ∈ (StatisticalDifference (2 / 3) (1 / 3)).no ∧
    near ∉ (StatisticalDifference (2 / 3) (1 / 3)).yes ∧
    encSDInstance far ≠ encSDInstance near := by
  have hnear : near.distance = 0 := dist_self _
  refine ⟨?_, ?_, ?_, ?_, fun h => ?_⟩
  · rw [mem_yes_statisticalDifference, far_distance]; norm_num
  · rw [mem_no_statisticalDifference (by norm_num), far_distance]; norm_num
  · rw [mem_no_statisticalDifference (by norm_num), hnear]; norm_num
  · rw [mem_yes_statisticalDifference, hnear]; norm_num
  · have := congrArg SDInstance.distance (encSDInstance.injective h)
    rw [far_distance, hnear] at this; exact one_ne_zero this

end CslibFrontierTests.StatisticalDifference
