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

Non-vacuous class-membership witnesses and concrete circuit checks exercising
`BalancedContraction.circuit`, `LogCFL_subset_AC_one`, `LogCFL_subset_LUniformNC_two`,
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

/-- Concrete nontrivial witness traversing `L ⊆ NL ⊆ LogCFL ⊆ AC 1`, `LogspaceUniformNC 2`,
`NC 2`, and `P ∩ PolyL`. -/
theorem startsWithTrue_logCFL_witness :
    (startsWithTrue : Set (List Bool)) ∈ LogCFL encBits ∧
    startsWithTrue ∈ AC 1 ∧
    startsWithTrue ∈ LogspaceUniformNC 2 ∧
    startsWithTrue ∈ NC 2 ∧
    (startsWithTrue : Set (List Bool)) ∈ P encBits ∩ PolyL encBits :=
  let hLogCFL := NL_subset_LogCFL (L_subset_NL startsWithTrue_mem_L)
  ⟨hLogCFL,
    LogCFL_subset_AC_one hLogCFL,
    LogCFL_subset_LUniformNC_two hLogCFL,
    LogspaceUniformDepthClass.subset_depthClass (LogCFL_subset_LUniformNC_two hLogCFL),
    LogCFL_subset_P_inter_PolyL hLogCFL⟩

/-- Concrete 1-input, 2-vertex balanced contraction spec accepting iff input bit `0` is `true`. -/
def bitZeroSpec : BalancedContraction.Spec where
  pQuery _ _ := 0
  pTruth u v b := (u == v) || (u == 0 && v == 1 && b)
  qQuery1 _ _ _ _ := 0
  qQuery2 _ _ _ _ := 0
  qTruth u v a b _ _ := (u == a) && (v == b)
  start := 0
  accept v := v == 1

private theorem realTree_empty_eq {V : Type*} {u v : V}
    (T : RealTree (fun _ _ => False) (fun _ _ _ _ => False) u v) : u = v := by
  induction T with
  | refl _ => rfl
  | stay h => exact False.elim h
  | pushPop h _ => exact False.elim h
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Size, depth, and semantic check of `BalancedContraction.circuit` on `bitZeroSpec` for both
input bits `true` and `false`. -/
theorem bitZeroSpec_circuit_checks :
    let R := roundsForSize 1
    (BalancedContraction.circuit 1 2 R bitZeroSpec (by decide) (by decide)).size =
      BalancedContraction.numGates 2 R ∧
    (BalancedContraction.circuit 1 2 R bitZeroSpec (by decide) (by decide)).depth ≤
      BalancedContraction.depthBound 2 R ∧
    (BalancedContraction.circuit 1 2 R bitZeroSpec (by decide) (by decide)).eval
        interpretation (fun _ => true) 0 = true ∧
    (BalancedContraction.circuit 1 2 R bitZeroSpec (by decide) (by decide)).eval
        interpretation (fun _ => false) 0 = false := by
  let R := roundsForSize 1
  refine ⟨BalancedContraction.size_circuit 1 2 R bitZeroSpec (by decide) (by decide),
    BalancedContraction.depth_circuit_le 1 2 R bitZeroSpec (by decide) (by decide), ?_, ?_⟩
  · rw [BalancedContraction.eval_circuit_eq_true_iff 1 2 R bitZeroSpec (by decide) (by decide)
      (fun _ => true) (fun u v => u = 0 ∧ v = 1) (fun _ _ _ _ => False)
      (fun u v => by fin_cases u <;> fin_cases v <;> decide)
      (fun u v a b => by fin_cases u <;> fin_cases v <;> fin_cases a <;> fin_cases b <;> decide)]
    exact balancedCircuit_eval_output_complete (sz := 1) le_rfl (v := 1) (by decide)
      (.stay ⟨rfl, rfl⟩) le_rfl
  · by_contra h
    have ht : (BalancedContraction.circuit 1 2 R bitZeroSpec (by decide) (by decide)).eval
        interpretation (fun _ => false) 0 = true := by
      cases hc : (BalancedContraction.circuit 1 2 R bitZeroSpec (by decide) (by decide)).eval
          interpretation (fun _ => false) 0
      · exact False.elim (h hc)
      · rfl
    rw [BalancedContraction.eval_circuit_eq_true_iff 1 2 R bitZeroSpec (by decide) (by decide)
      (fun _ => false) (fun _ _ => False) (fun _ _ _ _ => False)
      (fun u v => by fin_cases u <;> fin_cases v <;> decide)
      (fun u v a b => by fin_cases u <;> fin_cases v <;> fin_cases a <;> fin_cases b <;> decide)]
      at ht
    obtain ⟨v, hacc, ⟨T⟩⟩ := balancedCircuit_eval_output_sound ht
    have hv := realTree_empty_eq T
    subst hv
    simp only [bitZeroSpec, beq_iff_eq, Nat.zero_ne_one] at hacc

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
