/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.SearchProblem

/-! Witnesses for the search problems of Egidy, Glaßer and Pleyer: an oracle meeting every search
space, so that the hypothesis of the `TFNP` theorems is satisfiable, the oracle `∅` that meets none
and leaves `S^O` partial, and the boundary values of the stage arithmetic. -/

public section

namespace CslibFrontierTests.EgidyGlasserPleyerSearchProblem

open Cslib.Complexity Cslib.Complexity.EgidyGlasserPleyer Turing.MultiTapeTM

/-! ### Stages and search spaces at the smallest lengths -/

/-- The smallest length of `D` is `d_0 = 3`, and `s_0 = 2` is not in `D`. -/
example : 3 ∈ searchLengths ∧ 2 ∉ searchLengths :=
  ⟨⟨0, rfl⟩, disjoint_stages_searchLengths.notMem_of_mem_left ⟨0, rfl⟩⟩

/-- At the smallest length `d_0 = 3`, `⌈log₂ 3⌉² = 4` exceeds `3`, so the search space is all
eight words of length `3`. -/
example : solutionLength 3 = 3 := by
  decide

/-- At `d_3 = 257`, `⌈log₂ 257⌉² = 81 < 257`: the search space has `2 ^ 81` words, with their
last `176` bits zero. -/
example : 257 ∈ searchLengths ∧ solutionLength 257 = 81 :=
  ⟨⟨3, rfl⟩, by decide⟩

/-! ### An oracle meeting every search space -/

/-- The words consisting only of zeros. -/
def zeroWords : Set (List Bool) := {w | w = List.replicate w.length false}

/-- `zeroWords` meets every search space, in the word `0^d`. -/
theorem zeroWords_meets (d : ℕ) : ∃ u ∈ searchSpace d, u ∈ zeroWords := by
  refine ⟨List.replicate d false, ⟨List.replicate (solutionLength d) false, by simp, ?_⟩,
    by simp [zeroWords]⟩
  rw [← List.replicate_add, Nat.add_sub_cancel' (solutionLength_le d)]

example : searchProblem zeroWords ∈ TFNPWithOracle zeroWords encBits :=
  searchProblem_mem_TFNPWithOracle fun d _ =>
    let ⟨u, hu, huO⟩ := zeroWords_meets d
    ⟨u, length_eq_of_mem_searchSpace hu, huO⟩

example : prefixSearchProblem zeroWords ∈ TFNPWithOracle zeroWords encBits :=
  prefixSearchProblem_mem_TFNPWithOracle fun d _ => zeroWords_meets d

/-! ### An oracle with a word of every length in `D` but none in `S_257` -/

/-- The words consisting only of ones. -/
def oneWords : Set (List Bool) := {w | w = List.replicate w.length true}

/-- `S^O` needs only a word of every length in `D`, which `oneWords` has, so its theorem holds
relative to `oneWords`. -/
example : searchProblem oneWords ∈ TFNPWithOracle oneWords encBits :=
  searchProblem_mem_TFNPWithOracle fun d _ => ⟨List.replicate d true, by simp, by simp [oneWords]⟩

/-- `oneWords` misses the search space `S_257`, whose words end in zeros, so the hypothesis of
the theorem on `S′^O` is strictly stronger than that of the theorem on `S^O`. -/
example : ¬∃ u ∈ searchSpace 257, u ∈ oneWords := by
  rintro ⟨_, ⟨v, -, rfl⟩, hu⟩
  have h81 : solutionLength 257 = 81 := by decide
  have hu : _ = List.replicate _ true := hu
  exact Bool.false_ne_true <| (List.eq_replicate_iff.1 hu).2 false <|
    List.mem_append_right _ (List.mem_replicate.2 ⟨by rw [h81]; decide, rfl⟩)

/-! ### An oracle meeting no search space -/

/-- Relative to `∅`, the instance `000` of length `d_0 = 3` has no solution of `S^O`, so the
hypothesis on the oracle cannot be dropped. -/
example : ¬IsTotalSearch (searchProblem ∅) := fun h => by
  obtain ⟨w, ⟨-, -, hw⟩ | ⟨hx, -⟩⟩ := h (List.replicate 3 false)
  · exact hw
  · exact hx ⟨0, rfl⟩

end CslibFrontierTests.EgidyGlasserPleyerSearchProblem
