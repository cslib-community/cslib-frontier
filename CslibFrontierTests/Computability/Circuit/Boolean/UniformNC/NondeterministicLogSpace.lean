/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.NondeterministicLogSpace
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Circuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Client checks for `UniformNC.NondeterministicLogSpace`

Non-vacuous class-membership witnesses exercising all five public theorems of
`CslibFrontier.Computability.Circuit.Boolean.UniformNC.NondeterministicLogSpace`
(`mem_LogspaceUniformNC_two_of_recognizesInSpace`, `NL_subset_NC_two`, `mem_P_of_isLogspaceUniform`,
`LogspaceUniformNC_subset_P`, and `LogspaceUniformNCAll_subset_P`) and the full canonical Borodin
containment chain.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.UniformNC.NondeterministicLogSpace

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-- Concrete nontrivial language of bit strings beginning with `true`. -/
def startsWithTrue : Language Bool :=
  {w | w.headD false = true}

theorem startsWithTrue_examples :
    [true, false] ∈ startsWithTrue ∧ [false, true] ∉ startsWithTrue ∧ [] ∉ startsWithTrue :=
  ⟨rfl, by change ([false, true].headD false = true) → False; decide,
    by change (([].headD false) = true) → False; decide⟩

private theorem startsWithTrue_mem_L : (startsWithTrue : Set (List Bool)) ∈ L encBits :=
  ⟨fun w => w.headD false,
    ComputableInLogSpace.of_isEmpty_ite false
      (fun w hw => by cases w <;> simp at hw ⊢)
      (ComputableInLogSpace.of_take_one fun ⟨w, hw⟩ => by cases w; exacts [by simp at hw, rfl]),
    fun _ => Iff.rfl⟩

/-- Direct witness of `mem_LogspaceUniformNC_two_of_recognizesInSpace` on `startsWithTrue`. -/
theorem startsWithTrue_mem_LogspaceUniformNC_two : startsWithTrue ∈ LogspaceUniformNC 2 := by
  obtain ⟨k, State, _, ntm, c, h⟩ := L_subset_NL startsWithTrue_mem_L
  exact mem_LogspaceUniformNC_two_of_recognizesInSpace h.recognizesInSpace

/-- `startsWithTrue` traverses `NL ⊆ NC²`, `mem_P_of_isLogspaceUniform`, `LogspaceUniformNC 2 ⊆ P`,
and `LogspaceUniformNCAll ⊆ P ∩ PolyL`. -/
theorem startsWithTrue_borodin_witness :
    startsWithTrue ∈ NC 2 ∧
    (startsWithTrue : Set (List Bool)) ∈ P encBits ∧
    (startsWithTrue : Set (List Bool)) ∈ P encBits ∩ PolyL encBits := by
  obtain ⟨C, hgen, _, hC⟩ := startsWithTrue_mem_LogspaceUniformNC_two
  refine ⟨NL_subset_NC_two (L_subset_NL startsWithTrue_mem_L),
    mem_P_of_isLogspaceUniform hgen fun n => (hC n).1,
    LogspaceUniformNCAll_subset_P (mem_LogspaceUniformNCAll.mpr
      ⟨2, startsWithTrue_mem_LogspaceUniformNC_two⟩),
    LogspaceUniformNCAll_subset_PolyL (mem_LogspaceUniformNCAll.mpr
      ⟨2, startsWithTrue_mem_LogspaceUniformNC_two⟩)⟩

/-- Full Borodin containment chain `LogspaceUniformNC 1 ⊆ L ⊆ NL ⊆ LogspaceUniformNC 2 ⊆
LogspaceUniformNCAll ⊆ P ∩ PolyL ⊊ DSPACE id ⊆ PSPACE`, together with `RL ⊆ LogspaceUniformNC 2`,
`NL ⊆ NC 2`, and `LogspaceUniformNC 2 ⊆ P`. -/
theorem full_borodin_chain :
    LogspaceUniformNC 1 ⊆ L encBits ∧
    L encBits ⊆ NL encBits ∧
    RL encBits ⊆ LogspaceUniformNC 2 ∧
    NL encBits ⊆ LogspaceUniformNC 2 ∧
    NL encBits ⊆ NC 2 ∧
    LogspaceUniformNC 2 ⊆ P encBits ∧
    LogspaceUniformNC 2 ⊆ LogspaceUniformNCAll ∧
    LogspaceUniformNCAll ⊆ P encBits ∩ PolyL encBits ∧
    LogspaceUniformNCAll ⊂ DSPACE encBits id ∧
    LogspaceUniformNCAll ⊂ PSPACE encBits :=
  ⟨LogspaceUniformNC_one_subset_L, L_subset_NL,
    RL_subset_NL.trans NL_subset_logspaceUniformNC_two,
    NL_subset_logspaceUniformNC_two, NL_subset_NC_two,
    LogspaceUniformNC_subset_P 2,
    fun _ h => mem_LogspaceUniformNCAll.mpr ⟨2, h⟩,
    Set.subset_inter LogspaceUniformNCAll_subset_P LogspaceUniformNCAll_subset_PolyL,
    LogspaceUniformNCAll_ssubset_DSPACE_id, LogspaceUniformNCAll_ssubset_PSPACE⟩

end CslibFrontierTests.Computability.Circuit.Boolean.UniformNC.NondeterministicLogSpace
