/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.LogCFL
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Client checks for `UniformNC.LogCFL`

Non-vacuous class-membership witnesses exercising
`BalancedContraction.exists_logSpace_semiUnbounded_of_mem_LogCFL`,
`LogCFL_subset_LogspaceUniformAC_one`, `LogCFL_subset_AC_one`, `LogCFL_subset_LUniformNC_two`,
`LogCFL_subset_P_inter_PolyL`, `LogCFL_ssubset_PolyL`, `LogCFL_ssubset_DSPACE_id`, and
`LogCFL_ssubset_PSPACE`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.UniformNC.LogCFL

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-- Concrete nontrivial language of bit strings beginning with `true`. -/
def startsWithTrue : Language Bool :=
  {w | w.headD false = true}

private theorem startsWithTrue_mem_L : (startsWithTrue : Set (List Bool)) ∈ L encBits :=
  ⟨fun w => w.headD false,
    ComputableInLogSpace.of_isEmpty_ite false
      (fun w hw => by cases w <;> simp at hw ⊢)
      (ComputableInLogSpace.of_take_one fun ⟨w, hw⟩ => by cases w; exacts [by simp at hw, rfl]),
    fun _ => Iff.rfl⟩

/-- Concrete nontrivial witness traversing `L ⊆ NL ⊆ LogCFL ⊆ LogspaceUniformAC 1`, `AC 1`,
`LogspaceUniformNC 2`, `NC 2`, `P ∩ PolyL`, and the semi-unbounded balanced-contraction family. -/
theorem startsWithTrue_logCFL_witness :
    (startsWithTrue : Set (List Bool)) ∈ LogCFL encBits ∧
    startsWithTrue ∈ LogspaceUniformAC 1 ∧
    startsWithTrue ∈ AC 1 ∧
    startsWithTrue ∈ LogspaceUniformNC 2 ∧
    startsWithTrue ∈ NC 2 ∧
    (startsWithTrue : Set (List Bool)) ∈ P encBits ∩ PolyL encBits ∧
    (∃ (C : Circuit Unbounded.signature 2 1),
      C.eval Unbounded.interpretation ![true, false] 0 = true ∧
      C.eval Unbounded.interpretation ![false, true] 0 = false) := by
  have hLogCFL := NL_subset_LogCFL (L_subset_NL startsWithTrue_mem_L)
  refine ⟨hLogCFL,
    LogCFL_subset_LogspaceUniformAC_one hLogCFL,
    LogCFL_subset_AC_one hLogCFL,
    LogCFL_subset_LUniformNC_two hLogCFL,
    LogspaceUniformDepthClass.subset_depthClass (LogCFL_subset_LUniformNC_two hLogCFL),
    LogCFL_subset_P_inter_PolyL hLogCFL, ?_⟩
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

/-- Non-vacuous strict-separation witnesses: languages in `PolyL`, `DSPACE id`, and `PSPACE`
lying outside `LogCFL`. -/
theorem logCFL_strict_separation_witnesses :
    (∃ L ∈ PolyL encBits, L ∉ LogCFL encBits) ∧
    (∃ L ∈ DSPACE encBits id, L ∉ LogCFL encBits) ∧
    (∃ L ∈ PSPACE encBits, L ∉ LogCFL encBits) :=
  ⟨Set.exists_of_ssubset LogCFL_ssubset_PolyL,
    Set.exists_of_ssubset LogCFL_ssubset_DSPACE_id,
    Set.exists_of_ssubset LogCFL_ssubset_PSPACE⟩

end CslibFrontierTests.Computability.Circuit.Boolean.UniformNC.LogCFL
