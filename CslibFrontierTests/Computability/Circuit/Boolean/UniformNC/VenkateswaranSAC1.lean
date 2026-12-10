/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.VenkateswaranSAC1
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Client checks for `UniformNC.VenkateswaranSAC1`

Concrete positive and negative witnesses for `Circuit.IsSemiUnboundedNNF` (fan-in `> 2` conjunction
and non-leaf negation) and non-vacuous class-membership witnesses exercising
`NL_subset_LogspaceUniformSAC_one`, `LogCFL_eq_LogspaceUniformSAC_one`, and
`LogspaceUniformSAC_subset_LogspaceUniformAC`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.UniformNC.VenkateswaranSAC1

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-- Concrete 3-input semi-unbounded NNF circuit computing `(¬x₀ ∨ x₁ ∨ x₂) ∧ x₂`. -/
def semiUnboundedSample : Circuit Unbounded.signature 3 1 where
  size := 3
  program :=
    let p0 : Program Unbounded.signature 3 0 := .empty
    let p1 := p0.gate ⟨.not, fun _ => .input 0⟩
    let p2 := p1.gate ⟨.or 3, ![.gate 0, .input 1, .input 2]⟩
    p2.gate ⟨.and 2, ![.gate 1, .input 2]⟩
  outputs := fun _ => .gate 2

/-- `semiUnboundedSample` satisfies `IsSemiUnboundedNNF` and computes `(¬x₀ ∨ x₁ ∨ x₂) ∧ x₂`. -/
theorem semiUnboundedSample_valid_and_eval :
    semiUnboundedSample.IsSemiUnboundedNNF ∧
    semiUnboundedSample.eval Unbounded.interpretation ![false, false, true] 0 = true ∧
    semiUnboundedSample.eval Unbounded.interpretation ![true, false, false] 0 = false := by
  refine ⟨fun k => ?_, by decide, by decide⟩
  fin_cases k
  · intro a
    exact ⟨0, rfl⟩
  · trivial
  · exact le_rfl

/-- Concrete 3-input fan-in-3 conjunction circuit violating semi-unboundedness. -/
def and3Circuit : Circuit Unbounded.signature 3 1 where
  size := 1
  program := Program.empty.gate ⟨.and 3, fun a => .input a⟩
  outputs := fun _ => .gate 0

/-- A fan-in-3 conjunction violates `Circuit.IsSemiUnboundedNNF`. -/
theorem not_isSemiUnboundedNNF_and3 : ¬ and3Circuit.IsSemiUnboundedNNF := by
  intro h
  have h0 : 3 ≤ 2 := h ⟨0, Nat.zero_lt_one⟩
  omega

/-- Concrete 2-input circuit with a negation above an internal `.or 2` gate, violating NNF. -/
def nonLeafNotCircuit : Circuit Unbounded.signature 2 1 where
  size := 2
  program :=
    let p0 : Program Unbounded.signature 2 0 := .empty
    let p1 := p0.gate ⟨.or 2, ![.input 0, .input 1]⟩
    p1.gate ⟨.not, fun _ => .gate 0⟩
  outputs := fun _ => .gate 1

/-- A negation reading an internal `.or 2` gate violates `Circuit.IsSemiUnboundedNNF`. -/
theorem not_isSemiUnboundedNNF_nonLeafNot : ¬ nonLeafNotCircuit.IsSemiUnboundedNNF := by
  intro h
  obtain ⟨i, hi⟩ := h ⟨1, Nat.lt_succ_self 1⟩ ⟨0, Nat.zero_lt_one⟩
  cases hi

/-- Concrete nontrivial language of bit strings beginning with `true`. -/
def startsWithTrue : Language Bool :=
  {w | w.headD false = true}

private theorem startsWithTrue_mem_L : (startsWithTrue : Set (List Bool)) ∈ L encBits :=
  ⟨fun w => w.headD false,
    ComputableInLogSpace.of_isEmpty_ite false
      (fun w hw => by cases w <;> simp at hw ⊢)
      (ComputableInLogSpace.of_take_one fun ⟨w, hw⟩ => by cases w; exacts [by simp at hw, rfl]),
    fun _ => Iff.rfl⟩

/-- Concrete nontrivial witness traversing
`NL ⊆ LogspaceUniformSAC 1 = LogCFL ⊆ LogspaceUniformAC 1`. -/
theorem startsWithTrue_sac1_witness :
    startsWithTrue ∈ LogspaceUniformSAC 1 ∧
    (startsWithTrue : Set (List Bool)) ∈ LogCFL encBits ∧
    startsWithTrue ∈ LogspaceUniformAC 1 :=
  let hSAC : startsWithTrue ∈ LogspaceUniformSAC 1 :=
    NL_subset_LogspaceUniformSAC_one (L_subset_NL startsWithTrue_mem_L)
  ⟨hSAC, LogCFL_eq_LogspaceUniformSAC_one.symm ▸ hSAC,
    LogspaceUniformSAC_subset_LogspaceUniformAC 1 hSAC⟩

end CslibFrontierTests.Computability.Circuit.Boolean.UniformNC.VenkateswaranSAC1
