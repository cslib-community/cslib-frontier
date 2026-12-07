/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.BPL
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.NondeterministicLogSpace
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Client checks for `UniformNC.BPL`

Non-vacuous class-membership witnesses exercising `BPL_subset_LogspaceUniformNC_two` and
`BPL_subset_NC_two` on a concrete nontrivial language, together with the full unconditional
Borodin–Cook–Pippenger containment chain
`LogspaceUniformNC 1 ⊆ L ⊆ RL ⊆ BPL ⊆ LogspaceUniformNC 2 ⊆ LogspaceUniformNCAll ⊆ P ∩ PolyL ⊂
DSPACE id ⊆ PSPACE`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.UniformNC.BPL

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-- Concrete nontrivial language of bit strings beginning with `true`. -/
def startsWithTrue : Language Bool :=
  {w | w.headD false = true}

theorem startsWithTrue_examples :
    [true, false] ∈ startsWithTrue ∧ [false, true] ∉ startsWithTrue ∧ [] ∉ startsWithTrue :=
  ⟨rfl, by
    change ([false, true].headD false = true) → False
    decide,
    by
    change (([].headD false) = true) → False
    decide⟩

private theorem startsWithTrue_mem_L : (startsWithTrue : Set (List Bool)) ∈ L encBits :=
  ⟨fun w => w.headD false,
    ComputableInLogSpace.of_isEmpty_ite false
      (fun w hw => by cases w <;> simp at hw ⊢)
      (ComputableInLogSpace.of_take_one fun ⟨w, hw⟩ => by
        cases w
        · simp at hw
        · rfl),
    fun _ => Iff.rfl⟩

/-- Concrete nontrivial witness traversing `L ⊆ RL ⊆ BPL ⊆ LogspaceUniformNC 2 ⊆ NC 2` and
`P ∩ PolyL`. -/
theorem startsWithTrue_bpl_witness :
    (startsWithTrue : Set (List Bool)) ∈ BPL encBits ∧
    startsWithTrue ∈ LogspaceUniformNC 2 ∧
    startsWithTrue ∈ NC 2 ∧
    (startsWithTrue : Set (List Bool)) ∈ P encBits ∩ PolyL encBits :=
  let hBPL := L_subset_BPL startsWithTrue_mem_L
  ⟨hBPL,
    BPL_subset_LogspaceUniformNC_two hBPL,
    BPL_subset_NC_two hBPL,
    ⟨LogspaceUniformNCAll_subset_P
        (mem_LogspaceUniformNCAll.mpr ⟨2, BPL_subset_LogspaceUniformNC_two hBPL⟩),
      LogspaceUniformNCAll_subset_PolyL
        (mem_LogspaceUniformNCAll.mpr ⟨2, BPL_subset_LogspaceUniformNC_two hBPL⟩)⟩⟩

/-- Complete unconditional Borodin–Cook–Pippenger containment chain:
`LogspaceUniformNC 1 ⊆ L ⊆ RL ⊆ BPL ⊆ LogspaceUniformNC 2 ⊆ LogspaceUniformNCAll ⊆ P ∩ PolyL ⊂
DSPACE id ⊆ PSPACE`. -/
theorem full_bcp_chain :
    LogspaceUniformNC 1 ⊆ L encBits ∧
    L encBits ⊆ RL encBits ∧
    RL encBits ⊆ BPL encBits ∧
    BPL encBits ⊆ LogspaceUniformNC 2 ∧
    BPL encBits ⊆ NC 2 ∧
    LogspaceUniformNC 2 ⊆ LogspaceUniformNCAll ∧
    LogspaceUniformNCAll ⊆ P encBits ∩ PolyL encBits ∧
    LogspaceUniformNCAll ⊂ DSPACE encBits id ∧
    LogspaceUniformNCAll ⊂ PSPACE encBits :=
  ⟨LogspaceUniformNC_one_subset_L, L_subset_RL, RL_subset_BPL, BPL_subset_LogspaceUniformNC_two,
    BPL_subset_NC_two, fun _ h => mem_LogspaceUniformNCAll.mpr ⟨2, h⟩,
    Set.subset_inter LogspaceUniformNCAll_subset_P LogspaceUniformNCAll_subset_PolyL,
    LogspaceUniformNCAll_ssubset_DSPACE_id, LogspaceUniformNCAll_ssubset_PSPACE⟩

end CslibFrontierTests.Computability.Circuit.Boolean.UniformNC.BPL
