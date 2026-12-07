/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Problems.ThreePartition

/-!
# Tests for 3-Partition strong and binary NP-completeness

Concrete yes, no, and invalid boundary instances for `ThreePartition`, fiber cardinality witness
(`fiber_card_eq_three`), concrete `ThreePartition.toThreePartition` reduction checks on yes, empty,
and no `ThreeDM` instances, and end-to-end strong/binary `NPComplete` checks.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Problems.ThreePartition

open Cslib.Complexity

/-- Concrete positive instance: `[4, 5, 6, 4, 5, 6]` partitions into two triples summing to `15`. -/
def yesInst : ThreePartitionInstance := ⟨[4, 5, 6, 4, 5, 6], 2, 15⟩

/-- Concrete valid negative instance: `[5, 5, 5, 5, 6, 8]` satisfies `Valid` (`17 < 4 * s` and
`2 * s < 17`, total `34 = 2 * 17`), yet no triple sums to `17`. -/
def noInst : ThreePartitionInstance := ⟨[5, 5, 5, 5, 6, 8], 2, 17⟩

/-- Concrete boundary invalid instance: `[1, 2, 3]` sums to `6` with `3` items, but violates the
strict size bounds `6 < 4 * s` and `2 * s < 6`. -/
def invalidInst : ThreePartitionInstance := ⟨[1, 2, 3], 1, 6⟩

/-- `yesInst` belongs to `ThreePartition`. -/
theorem yesInst_mem : yesInst ∈ ThreePartition :=
  ⟨⟨by decide, by decide, by decide, by decide⟩,
    fun i => if i.val < 3 then ⟨0, by decide⟩ else ⟨1, by decide⟩, by
      dsimp only [IsThreePartition]
      decide⟩

/-- Every group of a valid 3-partition of `yesInst` has size `3`. -/
example (assign : Fin yesInst.numbers.length → Fin yesInst.numGroups)
    (h : IsThreePartition yesInst assign) (j : Fin yesInst.numGroups) :
    (Finset.univ.filter fun i => assign i = j).card = 3 :=
  fiber_card_eq_three ⟨by decide, by decide, by decide, by decide⟩ h j

/-- `noInst` is a valid instance not in `ThreePartition`. -/
theorem noInst_valid_and_notMem : noInst.Valid ∧ noInst ∉ ThreePartition := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨hvalid, assign, hpart⟩
  have hno : ∀ F : Finset (Fin 6), F.card = 3 →
      F.sum (fun i => noInst.numbers[i]) ≠ 17 := by decide
  exact hno _ (fiber_card_eq_three hvalid hpart ⟨0, by decide⟩) (hpart ⟨0, by decide⟩)

/-- `invalidInst` fails validity and is not in `ThreePartition`. -/
example : ¬ invalidInst.Valid ∧ invalidInst ∉ ThreePartition := by
  have hnv : ¬ invalidInst.Valid := fun hv => by
    have hlt := (hv.bounds 1 (by decide)).1
    dsimp only [invalidInst] at hlt
    omega
  exact ⟨hnv, fun h => hnv h.1⟩

/-- End-to-end reduction and completeness witnesses exercising `ThreePartition.toThreePartition`,
`ThreePartition_npComplete_unary`, and `ThreePartition_npComplete`. -/
example :
    NPComplete encThreePartitionUnary ThreePartition ∧
      NPComplete encThreePartition ThreePartition ∧
      ThreePartition.toThreePartition ⟨2, [⟨0, 1, 0⟩, ⟨1, 0, 1⟩]⟩ ∈ ThreePartition ∧
      ThreePartition.toThreePartition ⟨0, []⟩ ∈ ThreePartition ∧
      ThreePartition.toThreePartition ⟨2, [⟨0, 0, 0⟩, ⟨0, 1, 1⟩]⟩ ∉ ThreePartition := by
  have hyes3dm : (⟨2, [⟨0, 1, 0⟩, ⟨1, 0, 1⟩]⟩ : ThreeDMInstance) ∈ ThreeDM :=
    ⟨by decide, [⟨0, 1, 0⟩, ⟨1, 0, 1⟩],
      isThreeDM_iff_nodup.mpr ⟨by decide, fun _ h => h, rfl, by decide, by decide, by decide,
        by decide⟩⟩
  have hempty3dm : (⟨0, []⟩ : ThreeDMInstance) ∈ ThreeDM :=
    ⟨by decide, [], fun _ h => h, .refl _, .refl _, .refl _⟩
  have hno3dm : (⟨2, [⟨0, 0, 0⟩, ⟨0, 1, 1⟩]⟩ : ThreeDMInstance) ∉ ThreeDM := by
    rintro ⟨_, M, hM⟩
    have hmem : 1 ∈ M.map ThreeDMTriple.w := hM.perm_w.symm.subset (by decide)
    obtain ⟨t, ht, htw⟩ := List.mem_map.mp hmem
    rcases List.mem_cons.mp (hM.subset_triples t ht) with rfl | h
    · simp at htw
    · rcases List.mem_singleton.mp h with rfl
      simp at htw
  exact ⟨ThreePartition_npComplete_unary, ThreePartition_npComplete,
    (ThreePartition.toThreePartition_mem_iff _).mpr hyes3dm,
    (ThreePartition.toThreePartition_mem_iff _).mpr hempty3dm,
    fun h => hno3dm ((ThreePartition.toThreePartition_mem_iff _).mp h)⟩

end CslibFrontierTests.Computability.Complexity.Problems.ThreePartition
