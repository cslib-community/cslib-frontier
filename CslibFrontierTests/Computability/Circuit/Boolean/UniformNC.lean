/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.UniformNC
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.BPL
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.LogCFL
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.VenkateswaranSAC1
import CslibFrontier.Computability.Circuit.Boolean.UniformTC.Defs
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Client checks for uniform `NC`, `BPL`, `NL`, `LogCFL`/`SAC¹`, and `UniformTC`

Consolidates non-vacuous input-dependent witnesses (`startsWithTrue`) across `LogspaceUniformNC`,
`LUniformAC*`, `LUniformAC*Mod`, `LUniformTC*`, `BPL`, `NL`, `LogCFL`, and `LogspaceUniformSAC 1`,
plus positive and negative boundary witnesses for `Circuit.IsSemiUnboundedNNF`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.UniformNC

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Shared input-dependent witness across uniform circuit families -/

private def startsWithTrue : Language Bool := {w | w.headD false = true}

private def startsWithTrueCircuit {σ : Signature} (op : σ.Op) (h0 : σ.Arity op = 0) :
    ∀ n, Circuit σ n 1
  | 0 => Circuit.oneGate op (fun i => (h0 ▸ i).elim0)
  | _ + 1 =>
    { size := 0
      program := Program.empty
      outputs := fun _ => .input 0 }

private theorem startsWithTrue_mem_LUniformPolylogDepth {σ : Signature} {I : Interpretation σ Bool}
    (encOp : σ.Op ↪ List Bool) (op : σ.Op) (h0 : σ.Arity op = 0)
    (hfalse : I op (fun i => (h0 ▸ i).elim0) = false) :
    startsWithTrue ∈ LUniformPolylogDepth I encOp 0 := by
  refine LUniformPolylogDepth.of_logSpace (startsWithTrueCircuit op h0) 1 ?_ fun n => ?_
  · have hzero : ComputableInLogSpace (fun n : ℕ => decide (n = 0)) encUnary encBool :=
      ComputableInLogSpace.of_isEmpty fun n => by cases n <;> simp [encUnary_apply]
    have hcode : ComputableInLogSpace (fun n => (startsWithTrueCircuit op h0 n).code)
        encUnary (Circuit.encCode encOp) :=
      (ComputableInLogSpace.ite hzero
        (ComputableInLogSpace.const ((startsWithTrueCircuit op h0 0).code))
        (ComputableInLogSpace.const (([], [0]) : List (σ.Op × List ℕ) × List ℕ))).congr_fun
        fun n => by
          cases n with
          | zero => simp
          | succ k => simp [startsWithTrueCircuit, Circuit.code]
    exact (ComputableInLogSpace.pair ComputableInLogSpace.id hcode).congr fun _ => rfl
  · cases n with
    | zero =>
      refine ⟨fun x => funext fun i => ?_, by
        simpa only [pow_zero, mul_one, startsWithTrueCircuit] using
          (Circuit.depth_oneGate op (fun i => (h0 ▸ i).elim0)).le⟩
      fin_cases i
      change I op (fun j => x ((h0 ▸ j).elim0)) = startsWithTrue.slice 0 x
      have heq : (fun j : Fin (σ.Arity op) => x ((h0 ▸ j).elim0)) =
          fun j => (h0 ▸ j).elim0 := funext fun j => (h0 ▸ j).elim0
      rw [heq, hfalse]
      symm
      rw [Bool.eq_false_iff, ne_eq, Language.slice_eq_true_iff]
      change ([].headD false = true) → False
      decide
    | succ k =>
      refine ⟨fun x => funext fun i => ?_, ?_⟩
      · fin_cases i
        change x 0 = startsWithTrue.slice (k + 1) x
        rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
        change x 0 = true ↔ (List.ofFn x).headD false = true
        simp [List.ofFn_succ]
      · simp only [pow_zero, mul_one, Circuit.depth_le_iff]
        intro i; fin_cases i
        simp [startsWithTrueCircuit, Circuit.outputDepths, Program.wireDepths]

/-- Non-vacuous witness traversing `LogspaceUniformNC 0`, `LUniformAC0`, `LUniformAC0Mod 3`,
`LUniformTC0`, `L`, `BPL`, `LogCFL = LogspaceUniformSAC 1`, and balanced contraction evaluation. -/
example :
    [true, false] ∈ startsWithTrue ∧ [false, true] ∉ startsWithTrue ∧ [] ∉ startsWithTrue ∧
    startsWithTrue ∈ LogspaceUniformNC 0 ∧
    startsWithTrue ∈ LUniformAC0 ∧
    startsWithTrue ∈ LUniformAC0Mod 3 ∧
    startsWithTrue ∈ LUniformTC0 ∧
    (startsWithTrue : Set (List Bool)) ∈ BPL encBits ∧
    startsWithTrue ∈ LogspaceUniformSAC 1 ∧
    (∃ (C : Circuit Unbounded.signature 2 1),
      C.eval Unbounded.interpretation ![true, false] 0 = true ∧
      C.eval Unbounded.interpretation ![false, true] 0 = false) := by
  have hnc : startsWithTrue ∈ LogspaceUniformNC 0 :=
    LUniformPolylogDepth_deMorgan 0 ▸
      startsWithTrue_mem_LUniformPolylogDepth (I := interpretation) encOp (.const false) rfl rfl
  have hac : startsWithTrue ∈ LUniformAC0 :=
    startsWithTrue_mem_LUniformPolylogDepth (I := Unbounded.interpretation) Unbounded.encOp (.or 0)
      rfl (by simp [Unbounded.interpretation])
  have hmod : startsWithTrue ∈ LUniformAC0Mod 3 :=
    startsWithTrue_mem_LUniformPolylogDepth (I := Unbounded.extInterpretation (modGate 3))
      Unbounded.encExtOp (.ac (.or 0)) rfl
      (by simp [Unbounded.extInterpretation, Unbounded.interpretation])
  have htc : startsWithTrue ∈ LUniformTC0 :=
    startsWithTrue_mem_LUniformPolylogDepth (I := Unbounded.extInterpretation majority)
      Unbounded.encExtOp (.ac (.or 0)) rfl
      (by simp [Unbounded.extInterpretation, Unbounded.interpretation])
  have hL : (startsWithTrue : Set (List Bool)) ∈ L encBits :=
    LogspaceUniformNC_zero_subset_L hnc
  have hLogCFL := NL_subset_LogCFL (L_subset_NL hL)
  refine ⟨rfl, by change ([false, true].headD false = true) → False; decide,
    by change ([].headD false = true) → False; decide,
    hnc, hac, hmod, htc, RL_subset_BPL (L_subset_RL hL),
    LogCFL_eq_LogspaceUniformSAC_one ▸ hLogCFL, ?_⟩
  obtain ⟨C, _, _, hspec⟩ :=
    BalancedContraction.exists_logSpace_semiUnbounded_of_mem_LogCFL hLogCFL
  have hcomp := (hspec 2).2.1
  refine ⟨C 2, ?_, ?_⟩
  · have h := congrFun (hcomp ![true, false]) 0
    change (C 2).eval Unbounded.interpretation ![true, false] 0 =
      startsWithTrue.slice 2 ![true, false] at h
    rw [h, Language.slice_eq_true_iff]
    change (List.ofFn ![true, false]).headD false = true
    decide
  · have h := congrFun (hcomp ![false, true]) 0
    change (C 2).eval Unbounded.interpretation ![false, true] 0 =
      startsWithTrue.slice 2 ![false, true] at h
    rw [h, Bool.eq_false_iff, Ne, Language.slice_eq_true_iff]
    change ¬ (List.ofFn ![false, true]).headD false = true
    decide

/-! ### Positive and negative boundary witnesses for `Circuit.IsSemiUnboundedNNF` -/

example :
    let semiUnboundedSample : Circuit Unbounded.signature 3 1 :=
      { size := 3
        program :=
          (((Program.empty : Program Unbounded.signature 3 0).gate ⟨.not, fun _ => .input 0⟩).gate
            ⟨.or 3, ![.gate 0, .input 1, .input 2]⟩).gate
            ⟨.and 2, ![.gate 1, .input 2]⟩
        outputs := fun _ => .gate 2 }
    let and3Circuit : Circuit Unbounded.signature 3 1 :=
      { size := 1
        program := Program.empty.gate ⟨.and 3, fun a => .input a⟩
        outputs := fun _ => .gate 0 }
    let nonLeafNotCircuit : Circuit Unbounded.signature 2 1 :=
      { size := 2
        program := ((Program.empty : Program Unbounded.signature 2 0).gate
          ⟨.or 2, ![.input 0, .input 1]⟩).gate ⟨.not, fun _ => .gate 0⟩
        outputs := fun _ => .gate 1 }
    semiUnboundedSample.IsSemiUnboundedNNF ∧
    semiUnboundedSample.eval Unbounded.interpretation ![false, false, true] 0 = true ∧
    semiUnboundedSample.eval Unbounded.interpretation ![true, false, false] 0 = false ∧
    ¬ and3Circuit.IsSemiUnboundedNNF ∧
    ¬ nonLeafNotCircuit.IsSemiUnboundedNNF := by
  intro semiUnboundedSample and3Circuit nonLeafNotCircuit
  refine ⟨fun k => ?_, by decide, by decide,
    fun h => by have h0 : 3 ≤ 2 := h ⟨0, Nat.zero_lt_one⟩; omega,
    fun h => by obtain ⟨_, hi⟩ := h ⟨1, Nat.lt_succ_self 1⟩ ⟨0, Nat.zero_lt_one⟩; cases hi⟩
  fin_cases k
  · intro _; exact ⟨0, rfl⟩
  · trivial
  · exact le_rfl

end CslibFrontierTests.Computability.Circuit.Boolean.UniformNC
