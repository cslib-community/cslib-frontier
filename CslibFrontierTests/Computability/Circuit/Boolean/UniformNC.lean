/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.UniformNC
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Circuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Client checks for uniform `NC`, Borodin's simulation, and `PolyL`

Non-vacuity, interoperability, and boundary checks for `Cslib.Complexity.PolyL`,
`Cslib.Circuits.Boolean.LogspaceUniformNC`, `Cslib.Circuits.Boolean.PolyLUniformNC`, Borodin's
depth-to-space simulation, composition with `NL_subset_logspaceUniformNC_two`, and the strict
separations `LogspaceUniformNCAll ⊂ DSPACE id ⊆ PSPACE` and
`PolyLUniformNCAll ⊂ DSPACE id ⊆ PSPACE`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.UniformNC

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Non-vacuous input-dependent witness in `LogspaceUniformNC 0` -/

/-- The nontrivial input-dependent language of bit strings beginning with `true`. -/
private def startsWithTrue : Language Bool :=
  {w | w.headD false = true}

/-- A uniform depth-`≤ 1` circuit family deciding `startsWithTrue`: one constant-`false` gate at
length `0`, and direct wire `0` at positive lengths. -/
private def startsWithTrueCircuit : ∀ n, Circuit signature n 1
  | 0 =>
    { size := 1
      program := Program.empty.gate ⟨.const false, Fin.elim0⟩
      outputs := fun _ => .gate 0 }
  | _ + 1 =>
    { size := 0
      program := Program.empty
      outputs := fun _ => .input 0 }

private theorem startsWithTrueCircuit_logSpace :
    Circuit.IsLogspaceUniform encOp startsWithTrueCircuit := by
  have hcode : ComputableInLogSpace (fun n => (startsWithTrueCircuit n).code) encUnary encCode := by
    have hzero : ComputableInLogSpace (fun n : ℕ => decide (n = 0)) encUnary encBool :=
      ComputableInLogSpace.of_isEmpty fun n => by
        cases n <;> simp [encUnary_apply]
    refine (ComputableInLogSpace.ite hzero
      (ComputableInLogSpace.const ((startsWithTrueCircuit 0).code))
      (ComputableInLogSpace.const (([], [0]) : List (Op × List ℕ) × List ℕ))).congr_fun fun n => ?_
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      simp [startsWithTrueCircuit, Circuit.code]
  exact (ComputableInLogSpace.pair ComputableInLogSpace.id hcode).congr fun _ => rfl

/-- `startsWithTrue` is a nontrivial member of `LogspaceUniformNC 0`. -/
private theorem startsWithTrue_mem_LogspaceUniformNC_zero :
    startsWithTrue ∈ LogspaceUniformNC 0 := by
  refine ⟨startsWithTrueCircuit, startsWithTrueCircuit_logSpace, 1, fun n => ?_⟩
  cases n with
  | zero =>
    refine ⟨fun x => funext fun i => ?_, ?_⟩
    · fin_cases i
      change false = startsWithTrue.slice 0 x
      symm
      rw [Bool.eq_false_iff, ne_eq, Language.slice_eq_true_iff]
      change (([].headD false) = true) → False
      decide
    · decide
  | succ k =>
    refine ⟨fun x => funext fun i => ?_, ?_⟩
    · fin_cases i
      change x 0 = startsWithTrue.slice (k + 1) x
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
      change x 0 = true ↔ (List.ofFn x).headD false = true
      simp [List.ofFn_succ]
    · simp only [pow_zero, mul_one]
      rw [Circuit.depth_le_iff]
      intro i
      fin_cases i
      simp [startsWithTrueCircuit, Circuit.outputDepths, Program.wireDepths]

/-- Constant languages `0` and `⊤` also belong to `LogspaceUniformNC 0`. -/
private def constCircuit (b : Bool) (n : ℕ) : Circuit signature n 1 where
  size := 1
  program := Program.empty.gate ⟨.const b, Fin.elim0⟩
  outputs := fun _ => .gate 0

private theorem constCircuit_logSpace (b : Bool) :
    Circuit.IsLogspaceUniform encOp (constCircuit b) := by
  have hcode : ComputableInLogSpace (fun n => (constCircuit b n).code) encUnary encCode := by
    have hbin : ComputableInLogSpace (fun n : ℕ => n) encUnary encNat :=
      ComputableInLogSpace.unaryToBinary ComputableInLogSpace.id
    have houts : ComputableInLogSpace (fun n : ℕ => [n]) encUnary (encList encNat) :=
      ComputableInLogSpace.listSingleton.comp hbin
    refine (ComputableInLogSpace.pair
      (ComputableInLogSpace.const ([(.const b, [])] : List (Op × List ℕ))) houts).congr_fun
      fun _ => rfl
  exact (ComputableInLogSpace.pair ComputableInLogSpace.id hcode).congr fun _ => rfl

private theorem zero_mem_LogspaceUniformNC_zero : (0 : Language Bool) ∈ LogspaceUniformNC 0 := by
  refine ⟨constCircuit false, constCircuit_logSpace false, 1, fun n => ?_⟩
  refine ⟨fun x => funext fun i => ?_, ?_⟩
  · fin_cases i
    change false = (0 : Language Bool).slice n x
    exact Language.slice_zero.symm
  · simp only [pow_zero, mul_one]
    rw [Circuit.depth_le_iff]
    intro i
    fin_cases i
    exact le_rfl

private theorem top_mem_LogspaceUniformNC_zero : (⊤ : Language Bool) ∈ LogspaceUniformNC 0 := by
  refine ⟨constCircuit true, constCircuit_logSpace true, 1, fun n => ?_⟩
  refine ⟨fun x => funext fun i => ?_, ?_⟩
  · fin_cases i
    change true = (⊤ : Language Bool).slice n x
    exact Language.slice_top.symm
  · simp only [pow_zero, mul_one]
    rw [Circuit.depth_le_iff]
    intro i
    fin_cases i
    exact le_rfl

/-! ### Exercising Borodin's simulation, `NL` composition, and strict separations -/

/-- `startsWithTrue`, `0`, and `⊤` are placed in `L`, `PolyL`, and `PolyLUniformNCAll`. -/
example : startsWithTrue ∈ L encBits ∧ startsWithTrue ∈ PolyL encBits ∧
    startsWithTrue ∈ PolyLUniformNCAll ∧
    (0 : Language Bool) ∈ L encBits ∧ (⊤ : Language Bool) ∈ L encBits :=
  ⟨LogspaceUniformNC_zero_subset_L startsWithTrue_mem_LogspaceUniformNC_zero,
    LogspaceUniformNCAll_subset_PolyL
      (mem_LogspaceUniformNCAll.mpr ⟨0, startsWithTrue_mem_LogspaceUniformNC_zero⟩),
    LogspaceUniformNCAll_subset_PolyLUniformNCAll
      (mem_LogspaceUniformNCAll.mpr ⟨0, startsWithTrue_mem_LogspaceUniformNC_zero⟩),
    LogspaceUniformNC_zero_subset_L zero_mem_LogspaceUniformNC_zero,
    LogspaceUniformNC_zero_subset_L top_mem_LogspaceUniformNC_zero⟩

/-- Interoperability with `LogSpace/Circuit.lean`: composing `NL_subset_logspaceUniformNC_two` with
Borodin's simulation yields `NL ⊆ DSPACE(log₂² n) ⊆ PolyL`. -/
example : NL encBits ⊆ DSPACE encBits (fun n => Nat.log2 n ^ 2) ∧ NL encBits ⊆ PolyL encBits :=
  ⟨NL_subset_logspaceUniformNC_two.trans (LogspaceUniformNC_subset_DSPACE_log2_pow (by decide)),
    NL_subset_logspaceUniformNC_two.trans
      ((LogspaceUniformNC_subset_DSPACE_log2_pow (by decide)).trans
        (DSPACE_log2_pow_subset_PolyL 2))⟩

/-- Strict separations produce concrete witnesses in linear space (hence `PSPACE`) outside
`PolyL`, logspace-uniform `NC`, and `PolyL`-uniform `NC`. -/
example :
    (∃ A ∈ DSPACE encBits id, A ∉ PolyL encBits) ∧
    (∃ A ∈ DSPACE encBits id, A ∉ LogspaceUniformNCAll) ∧
    (∃ A ∈ PSPACE encBits, A ∉ LogspaceUniformNCAll) ∧
    (∃ A ∈ DSPACE encBits id, A ∉ PolyLUniformNCAll) ∧
    (∃ A ∈ PSPACE encBits, A ∉ PolyLUniformNCAll) :=
  ⟨Set.exists_of_ssubset PolyL_ssubset_DSPACE_id,
    Set.exists_of_ssubset LogspaceUniformNCAll_ssubset_DSPACE_id,
    Set.exists_of_ssubset LogspaceUniformNCAll_ssubset_PSPACE,
    Set.exists_of_ssubset PolyLUniformNCAll_ssubset_DSPACE_id,
    Set.exists_of_ssubset PolyLUniformNCAll_ssubset_PSPACE⟩

end CslibFrontierTests.Computability.Circuit.Boolean.UniformNC
