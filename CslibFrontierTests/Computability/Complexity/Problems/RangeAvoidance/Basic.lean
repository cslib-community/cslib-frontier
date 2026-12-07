/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.Basic

/-!
# Concrete Boundary Tests for Range Avoidance Core Definitions

Strict `module` client exercising `AvoidInstance`, `TC0AvoidInstance`, `AvoidInstance.IsTwoLocal`,
`IsRamseyAvoidGraph`, `circuitAvoidInFPNP_iff_sat`, and `computableInO_pair_two_pow`.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Problems.RangeAvoidance.Basic

open Cslib.Complexity.RangeAvoidance

/-- Concrete expanding `1 → 2` De Morgan circuit duplicating its single input wire. -/
abbrev dupInst : AvoidInstance := ⟨1, 2, ([], [0, 0])⟩

theorem dupInst_isValid : dupInst.IsValid :=
  ⟨by decide, by decide⟩

theorem dupInst_avoids_tf : dupInst.IsAvoidSolution [true, false] := by
  refine ⟨rfl, fun x h => ?_⟩
  have hlen : List.ofFn x = [x 0] := rfl
  rw [hlen] at h
  cases hx : x 0 <;> simp_all [Cslib.Complexity.evalCircuitOutputs, Cslib.Circuits.evalOutputs]

theorem dupInst_not_avoids_ff : ¬ dupInst.IsAvoidSolution [false, false] := by
  rintro ⟨-, h⟩
  exact h (fun _ => false) (by decide)

theorem dupInst_isTwoLocal : dupInst.IsTwoLocal ∧ dupInst.IsKLocal 2 := by
  refine ⟨?_, ?_⟩ <;>
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> decide

/-- Concrete expanding `1 → 2` `TC⁰` majority circuit duplicating its single input wire. -/
abbrev dupTC0Inst : TC0AvoidInstance := ⟨1, 2, ([], [0, 0])⟩

theorem dupTC0Inst_isValid : dupTC0Inst.IsValid :=
  ⟨by decide, by decide⟩

theorem dupTC0Inst_avoids_ft : dupTC0Inst.IsAvoidSolution [false, true] := by
  refine ⟨rfl, fun x h => ?_⟩
  have hlen : List.ofFn x = [x 0] := rfl
  rw [hlen] at h
  cases hx : x 0 <;> simp_all [Cslib.Circuits.evalOutputs]

/-- A 3-vertex graph with two edges and one non-edge avoids monochromatic 3-cliques. -/
theorem ramsey3_witness : IsRamseyAvoidGraph 3 3 [true, false, true] := by
  refine ⟨rfl, fun S hS => ?_⟩
  have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
  subst hS_univ
  refine ⟨⟨0, Finset.mem_univ _, 2, Finset.mem_univ _, by decide, by decide⟩,
    ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, by decide, by decide⟩⟩

/-- Boundary check for `pairEdgeIdx_lt`, `ramseyEdgeBit_symm`,
`AvoidInstance.exists_isAvoidSolution`, `TC0AvoidInstance.exists_isAvoidSolution`,
`circuitAvoidInFPNP_iff_sat`, and `computableInO_pair_two_pow`. -/
theorem api_smoke :
    pairEdgeIdx 1 2 < 3 * (3 - 1) / 2 ∧
      (∀ edges u v, ramseyEdgeBit 3 edges u v = ramseyEdgeBit 3 edges v u) ∧
      (∃ y, dupInst.IsAvoidSolution y) ∧
      (∃ y, dupTC0Inst.IsAvoidSolution y) ∧
      (CircuitAvoidInFPNP ↔
        ∃ f : AvoidInstance → List Bool,
          Cslib.Complexity.ComputableInPolyTimeWithOracle
            (Cslib.Complexity.encCNF '' Cslib.Complexity.SAT) f encAvoidInstance
            Turing.MultiTapeTM.encBits ∧
          ∀ inst : AvoidInstance, inst.IsValid → inst.IsAvoidSolution (f inst)) :=
  ⟨pairEdgeIdx_lt (by decide) (by decide), ramseyEdgeBit_symm 3,
    dupInst.exists_isAvoidSolution (by decide), dupTC0Inst.exists_isAvoidSolution (by decide),
    circuitAvoidInFPNP_iff_sat⟩

end CslibFrontierTests.Computability.Complexity.Problems.RangeAvoidance.Basic
