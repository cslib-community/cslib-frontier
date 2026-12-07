/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.ThreeDimensionalMatching

set_option linter.privateModule false

/-!
# Tests for NP-Completeness of 3-Dimensional Matching

Concrete yes/no witnesses (including `size = 0` and out-of-range triple boundaries),
duplicate-free characterization check, reduction check, and end-to-end `NPComplete` witness.
-/

open Cslib.Complexity

namespace CslibFrontierTests.Computability.Complexity.Problems.ThreeDimensionalMatching

/-- End-to-end check verifying `NP`-completeness of `ThreeDM` under unary encoding `encThreeDM`,
membership of a satisfiable size-`2` instance and the empty `size = 0` instance, non-membership of
an unsatisfiable size-`2` instance and an out-of-range instance, and `isThreeDM_iff_nodup`. -/
example :
    NPComplete encThreeDM ThreeDM ∧
      (⟨2, [⟨0, 1, 0⟩, ⟨1, 0, 1⟩]⟩ : ThreeDMInstance) ∈ ThreeDM ∧
      (⟨0, []⟩ : ThreeDMInstance) ∈ ThreeDM ∧
      (⟨2, [⟨0, 0, 0⟩, ⟨0, 1, 1⟩]⟩ : ThreeDMInstance) ∉ ThreeDM ∧
      (⟨1, [⟨0, 0, 0⟩, ⟨1, 0, 0⟩]⟩ : ThreeDMInstance) ∉ ThreeDM ∧
      IsThreeDM ⟨2, [⟨0, 1, 0⟩, ⟨1, 0, 1⟩]⟩ [⟨0, 1, 0⟩, ⟨1, 0, 1⟩] := by
  have hyes : IsThreeDM ⟨2, [⟨0, 1, 0⟩, ⟨1, 0, 1⟩]⟩ [⟨0, 1, 0⟩, ⟨1, 0, 1⟩] :=
    isThreeDM_iff_nodup.mpr ⟨by decide, fun _ h => h, rfl, by decide, by decide, by decide,
      by decide⟩
  refine ⟨ThreeDM_npComplete, ⟨by decide, _, hyes⟩,
    ⟨by decide, [], fun _ h => h, .refl _, .refl _, .refl _⟩, ?_, ?_, hyes⟩
  · rintro ⟨_, M, hM⟩
    have hmem : 1 ∈ M.map ThreeDMTriple.w := hM.perm_w.symm.subset (by decide)
    obtain ⟨t, ht, htw⟩ := List.mem_map.mp hmem
    rcases List.mem_cons.mp (hM.subset_triples t ht) with rfl | h
    · simp at htw
    · rcases List.mem_singleton.mp h with rfl
      simp at htw
  · rintro ⟨hbounds, -⟩
    have hlt := (hbounds ⟨1, 0, 0⟩ (by decide)).1
    exact Nat.lt_irrefl 1 hlt

/-- Client witness for `ThreeDM.reduce_mem_iff` on a concrete positive 1-in-3 SAT formula. -/
example :
    ThreeDM.reduce [[(0, true), (1, true), (2, true)]] ∈ ThreeDM := by
  rw [ThreeDM.reduce_mem_iff, PositiveOneInExactThreeSATThree.mem_iff_syntaxCheck]
  exact ⟨by decide, fun v => decide (v = 0), by decide⟩

end CslibFrontierTests.Computability.Complexity.Problems.ThreeDimensionalMatching
