/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.UniformLowerBound
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WilliamsSeparation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation

/-!
# Tests for `UnboundedCircuitSpace.UniformLowerBound`

Concrete witnesses exercising `LUniformUnboundedXorSize` and `SpaceUniformUnboundedXorSize`
(including an input-reading `n`-bit parity family across all input lengths `n`), the uniform space
simulation, the unconditional `DSPACE(n)` strict separations, and the explicit diagonal separating
language.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.Complexity.UnboundedCircuitSpace Turing Turing.MultiTapeTM Filter

/-- Input-reading membership witness across all `n : ℕ`: `n`-bit parity
`L_parity = {x | x.count true % 2 = 1}` is decided by an `L`-uniform family of single-gate
arity-`n` `XOR` (`Unbounded.ExtOp.gate n`) circuits reading every input wire `0, …, n - 1`, and
hence lies in `LUniformUnboundedXorSize (fun _ => 1)`,
`SpaceUniformUnboundedXorSize (fun n => Nat.log2 n + 1) (fun _ => 1)`, and `DSPACE`. -/
example :
    let L_parity : Language Bool := {x | x.count true % 2 = 1}
    ([] : List Bool) ∉ L_parity ∧ [true] ∈ L_parity ∧
    [false, true] ∈ L_parity ∧ [true, true] ∉ L_parity ∧
    L_parity ∈ LUniformUnboundedXorSize (fun _ => 1) ∧
    L_parity ∈ SpaceUniformUnboundedXorSize (fun n => Nat.log2 n + 1) (fun _ => 1) ∧
    L_parity ∈ DSPACE encBits (fun n => Nat.sqrt (1 * (Nat.log2 1 + 1)) + Nat.log2 n + 1) := by
  intro L_parity
  let C : ∀ n, Circuit Unbounded.extSignature n 1 := fun n =>
    ⟨Program.empty.gate ⟨.gate n, fun i => .input i⟩, fun _ => .gate 0⟩
  have hOp : ComputableInLogSpace (fun n : ℕ => (Unbounded.ExtOp.gate n : Unbounded.ExtOp))
      encUnary Unbounded.encExtOp :=
    (ComputableInLogSpace.unaryAdd
      (ComputableInLogSpace.unaryMul (ComputableInLogSpace.const 3) ComputableInLogSpace.id)
      (ComputableInLogSpace.const 3)).congr fun _ => rfl
  have hWires : ComputableInLogSpace (fun n : ℕ => List.range n) encUnary (encList encNat) :=
    (ComputableInLogSpace.map_range .unary ComputableInLogSpace.id
      (ComputableInLogSpace.unaryToBinary (ComputableInLogSpace.snd encUnary encUnary))).congr
      fun n => by simp only [List.map_id']
  have hgen : ComputableInLogSpace
      (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1) :=
    (ComputableInLogSpace.id.pair
      ((ComputableInLogSpace.listSingleton.comp (hOp.pair hWires)).pair
        (ComputableInLogSpace.listSingleton.comp
          (ComputableInLogSpace.unaryToBinary ComputableInLogSpace.id)))).congr fun n => by
      have hwires_eq : List.ofFn (fun i : Fin n => (Wire.input i : Wire n 0).toNat) =
          List.range n :=
        List.ext_getElem (by simp) fun _ _ _ => by simp [Wire.toNat_input]
      simp only [Unbounded.encExtCircuit, Circuit.encCircuit_apply, Circuit.encCode, C,
        Circuit.code, Program.code, Line.code, List.nil_append, List.ofFn_succ, List.ofFn_zero,
        Wire.toNat_gate, Fin.val_zero, Nat.add_zero, Function.comp_apply, hwires_eq]
  have hC : ∀ n, (C n).Computes
      (Unbounded.extInterpretation (modGate 2)) (single (L_parity.slice n)) := fun n x => by
    funext i
    fin_cases i
    have hL : (C n).eval (Unbounded.extInterpretation (modGate 2)) x 0 =
        decide ((Finset.univ.filter fun j : Fin n => x j = true).card % 2 ≠ 0) :=
      (Program.eval_gate_last ..).trans rfl
    have hR : single (L_parity.slice n) x 0 =
        decide ((Finset.univ.filter fun j : Fin n => x j = true).card % 2 ≠ 0) := by
      rw [Bool.eq_iff_iff]
      simp only [single, Language.slice_eq_true_iff, decide_eq_true_eq]
      change (List.ofFn x).count true % 2 = 1 ↔ _
      rw [List.count_eq_countP, List.countP_ofFn, Nat.mod_two_ne_zero]
      exact Iff.rfl
    exact hL.trans hR.symm
  have hmem : L_parity ∈ LUniformUnboundedXorSize (fun _ => 1) :=
    ⟨C, hgen, hC, Eventually.of_forall fun _ => le_rfl⟩
  have h0 : ([] : List Bool) ∉ L_parity := by
    change ([] : List Bool).count true % 2 ≠ 1
    decide
  have h1 : [true] ∈ L_parity := by
    change ([true] : List Bool).count true % 2 = 1
    decide
  have h2 : [false, true] ∈ L_parity := by
    change ([false, true] : List Bool).count true % 2 = 1
    decide
  have h3 : [true, true] ∉ L_parity := by
    change ([true, true] : List Bool).count true % 2 ≠ 1
    decide
  exact ⟨h0, h1, h2, h3, hmem,
    LUniformUnboundedXorSize_subset_SpaceUniformUnboundedXorSize _ hmem,
    LUniformUnboundedXorSize_subset_DSPACE _ hmem⟩

/-- Unconditional `L`-uniform `DSPACE(n)` strict separations at both `n² / (⌊log₂ n⌋ + 1)²` and
`⌊n ^ (2 - 1 / 2)⌋₊` gates. -/
example :
    LUniformUnboundedXorSize (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2) ⊂
      DSPACE encBits (fun n => n) ∧
    LUniformUnboundedXorSize (fun n => ⌊(n : ℝ) ^ (2 - (1 / 2 : ℝ))⌋₊) ⊂
      DSPACE encBits (fun n => n) :=
  ⟨LUniformUnboundedXorSize_sq_div_log2_sq_ssubset_DSPACE_id,
    LUniformUnboundedXorSize_rpow_sub_ssubset_DSPACE_id (by norm_num)⟩

/-- Explicit diagonal witness separating `DSPACE(n)` from both `L`-uniform circuits of size
`n² / (⌊log₂ n⌋ + 1)²` and `O(1)`-space-uniform circuits of size `⌊n ^ (2 - 1 / 2)⌋₊`. -/
example :
    {x | spaceDiagonal (fun n => 4 * n) x = true} ∈ DSPACE encBits (fun n => n) ∧
    {x | spaceDiagonal (fun n => 4 * n) x = true} ∉
      LUniformUnboundedXorSize (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2) ∧
    {x | spaceDiagonal (fun n => 4 * n) x = true} ∉
      SpaceUniformUnboundedXorSize (fun _ => 1) (fun n => ⌊(n : ℝ) ^ (2 - (1 / 2 : ℝ))⌋₊) :=
  ⟨setOf_spaceDiagonal_id_mem_DSPACE,
    setOf_spaceDiagonal_id_notMem_LUniformUnboundedXorSize_sq_div_log2_sq,
    setOf_spaceDiagonal_id_notMem_SpaceUniformUnboundedXorSize_rpow_sub
      (fun c => (eventually_ge_atTop (2 * c)).mono fun _ h => by omega) (by norm_num)⟩

end CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace
