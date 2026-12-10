/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.ModMajority
import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Majority
import CslibFrontier.Computability.Circuit.Boolean.ThresholdNC1
import CslibFrontier.Computability.Circuit.Boolean.ThresholdReconstruction
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log

/-!
# Threshold simulation and threshold reconstruction regression tests

Boundary evaluations for `majorityDeMorganCircuit`, `thresholdDeMorganCircuit`, majority-to-`NC 1`
transport, and zero-crossing modular threshold reconstruction.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ThresholdNC1

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Majority / threshold `NC 1` circuit boundaries -/

example :
    (majorityDeMorganCircuit 3).eval interpretation ![true, false, true] 0 = true ∧
    (majorityDeMorganCircuit 3).eval interpretation ![false, false, true] 0 = false ∧
    (majorityDeMorganCircuit 0).eval interpretation Fin.elim0 0 = true ∧
    (thresholdDeMorganCircuit 0 1).eval interpretation Fin.elim0 0 = false ∧
    (thresholdDeMorganCircuit 3 4).eval interpretation ![true, true, true] 0 = false := by
  simp only [eval_majorityDeMorganCircuit, eval_thresholdDeMorganCircuit]
  decide

example : PolynomiallyBounded (fun n => Nat.clog 2 (n ^ 3 + 1)) := by fun_prop

private theorem majority_family (n : ℕ) :
    ∃ C : Circuit Unbounded.extSignature n 1,
      C.Computes (Unbounded.extInterpretation majority)
        (single ((Language.ofSlices majority).slice n)) ∧
      C.depth ≤ 1 * (Nat.log 2 n + 1) ^ 0 ∧ C.size ≤ 1 ∧ C.FanInAtMost n := by
  refine ⟨Circuit.oneGate (.gate n) id, ?_, ?_, le_rfl, ?_⟩
  · intro x
    funext j
    rw [Language.slice_ofSlices]
    rfl
  · simp
  · exact ⟨trivial, le_rfl⟩

example : Language.ofSlices majority ∈ NC 1 := by
  apply mem_NC_succ_of_threshold_fanInAtMost (i := 0) (c := 1) (s := fun _ => 1)
    (F := id) (by fun_prop) (by fun_prop)
  intro n
  obtain ⟨C, hc, hd, hs, hf⟩ := majority_family n
  exact ⟨C.mapOp Threshold.ofMajority, hc.mapOp,
    by simpa using hd, by simpa using hs, by simpa using hf⟩

/-! ### Threshold reconstruction boundary checks -/

section Reconstruction

open ThresholdReconstruction

example :
    residueTest 3 1 4 4 = true ∧
    residueTest 3 1 4 5 = true ∧
    residueTest 3 1 4 2 = false ∧
    maj3 false false (residueTest 7 1 4 3) = false ∧
    maj3 true true (residueTest 7 1 4 10) = true ∧
    maj3 false false (residueTest 7 1 4 5) = false ∧
    (∀ lower : Bool, maj3 lower false (residueTest 7 1 4 6) = false) ∧
    maj3 true false (residueTest 7 1 4 7) = true ∧
    (∀ upper : Bool, maj3 true upper (residueTest 7 1 4 8) = true) ∧
    maj3 true true (residueTest 7 1 4 9) = true ∧
    (∀ lower : Bool, maj3 lower false (residueTest 1 1 4 0) = false) := by decide

private def lower : Formula signature 3 :=
  ((Formula.input 0).and (.input 1)).and (.input 2)

private def upper : Circuit signature 3 1 :=
  Circuit.oneGate (.const false) Fin.elim0

private def residue : Formula signature 3 :=
  (((Formula.input 0).xor (.input 1)).xor (.input 2)).or
    (((Formula.input 0).or ((Formula.input 1).or (.input 2))).not)

/-- A full-domain native circuit witness whose modular window `[3, 5]` mod `4` crosses zero. -/
example : (circuit lower.toCircuit upper residue.toCircuit).Computes interpretation
    (single (threshold 3 3)) := by
  refine computes_threshold_of_approx _ _ _ (t := 1) (R := 4) (by decide) ?_ ?_ ?_ ?_ ?_
  all_goals
    intro x
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      simp only [lower, upper, residue, Formula.eval_toCircuit, Formula.eval_and, Formula.eval_or,
        Formula.eval_not, Formula.eval_xor, Formula.eval_input, Circuit.eval_oneGate,
        BitString.weight_eq_sum_toNat, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, h0, h1, h2, interpretation] <;> decide

end Reconstruction

end CslibFrontierTests.ThresholdNC1
