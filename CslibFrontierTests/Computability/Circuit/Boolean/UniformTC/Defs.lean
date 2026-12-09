/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.UniformTC.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Client checks for `UniformTC.Defs`

Non-vacuous input-dependent witnesses and API checks for `LUniformPolylogDepth`, `LUniformAC`,
`LUniformAC0`, `LUniformACAll`, `LUniformACMod`, `LUniformAC0Mod`, `LUniformACModAll`,
`LUniformTC`, `LUniformTC0`, `LUniformTCAll`, and their equivalences with
`LogspaceUniformDepthClass`, `LogspaceUniformNC`, and `LogspaceUniformAC`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.UniformTC.Defs

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-- Input-dependent language of bit strings beginning with `true`. -/
def startsWithTrue : Language Bool :=
  {w | w.headD false = true}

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
        intro i
        fin_cases i
        simp [startsWithTrueCircuit, Circuit.outputDepths, Program.wireDepths]

/-- Concrete witness exercising `LUniformPolylogDepth`, `LUniformAC*`, `LUniformAC*Mod`,
`LUniformTC*`, monotonicity, nonuniform inclusions, and equivalence with `LogspaceUniform*`. -/
theorem startsWithTrue_witnesses :
    startsWithTrue ∈ LogspaceUniformNC 0 ∧
    startsWithTrue ∈ LogspaceUniformAC 0 ∧
    startsWithTrue ∈ LUniformACAll ∧ startsWithTrue ∈ AC0 ∧ startsWithTrue ∈ AC 2 ∧
    startsWithTrue ∈ LUniformACModAll 3 ∧ startsWithTrue ∈ AC0Mod 3 ∧ startsWithTrue ∈ ACMod 3 1 ∧
    startsWithTrue ∈ LUniformTCAll ∧ startsWithTrue ∈ TC0 ∧ startsWithTrue ∈ TC 1 := by
  have hnc : startsWithTrue ∈ LUniformPolylogDepth interpretation encOp 0 :=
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
  exact ⟨LUniformPolylogDepth_deMorgan 0 ▸ hnc, LUniformAC_eq_LogspaceUniformAC 0 ▸ hac,
    mem_LUniformACAll.mpr ⟨2, LUniformAC_mono (by decide) hac⟩, LUniformAC0_subset_AC0 hac,
    LUniformAC_subset_AC 2 (LUniformAC_mono (by decide) hac),
    mem_LUniformACModAll.mpr ⟨1, LUniformACMod_mono 3 (by decide) hmod⟩,
    LUniformAC0Mod_subset_AC0Mod 3 hmod,
    LUniformACMod_subset_ACMod 3 1 (LUniformACMod_mono 3 (by decide) hmod),
    mem_LUniformTCAll.mpr ⟨1, LUniformTC_mono (by decide) htc⟩, LUniformTC0_subset_TC0 htc,
    LUniformTC_subset_TC 1 (LUniformTC_mono (by decide) htc)⟩

end CslibFrontierTests.Computability.Circuit.Boolean.UniformTC.Defs
