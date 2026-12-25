/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.ShortTMAcceptance

/-! Executable `decide` evaluations and external `module`-boundary tests for
`ShortTMAcceptance` and its reductions to and from `Clique`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.WHierarchy.ShortTMAcceptance

open Cslib.Complexity

/-- Machine that accepts immediately in state `0`, with an outgoing rule leaving `0`. -/
private def immediateWithExit : SingleTapeNTMDesc :=
  ⟨0, [0], [⟨0, none, 1, some 5, .pos⟩]⟩

/-- Machine that writes `9` at cell `0`, moves left to cell `-1` (blank), stays once while writing
`4`, moves right back to cell `0`, erases `9` to blank, stays, and accepts only upon reading that
blank (5 steps total). -/
private def twoWayOverwrite : SingleTapeNTMDesc :=
  ⟨0, [5],
    [⟨0, some 1, 1, some 9, .neg⟩,
     ⟨1, none, 2, some 4, .zero⟩,
     ⟨2, some 4, 3, some 4, .pos⟩,
     ⟨3, some 9, 4, none, .zero⟩,
     ⟨4, none, 5, none, .pos⟩]⟩

/-- Nondeterministic machine that branches at state `0`: one branch dies in state `2`, the other
reads `2` at cell `1` and accepts in state `3` (with a duplicate rule in the table). -/
private def branching : SingleTapeNTMDesc :=
  ⟨0, [3],
    [⟨0, some 1, 2, some 1, .pos⟩,
     ⟨0, some 1, 1, some 1, .pos⟩,
     ⟨0, some 1, 1, some 1, .pos⟩,
     ⟨1, some 2, 3, none, .neg⟩]⟩

/-- Executable `decide` checks across the `module` boundary: `k = 0`, empty machine, outgoing rule
from an accepting state, left-of-origin movement, stay moves, blank overwrite, nondeterministic
branching, duplicate rules, and tight step bounds. -/
example :
    (⟨immediateWithExit, [], 0⟩ : ShortTMAcceptanceInstance) ∈ ShortTMAcceptance ∧
    (⟨immediateWithExit, [], 3⟩ : ShortTMAcceptanceInstance) ∈ ShortTMAcceptance ∧
    (⟨⟨0, [], []⟩, [], 0⟩ : ShortTMAcceptanceInstance) ∉ ShortTMAcceptance ∧
    (⟨⟨0, [], []⟩, [1, 2], 4⟩ : ShortTMAcceptanceInstance) ∉ ShortTMAcceptance ∧
    (⟨twoWayOverwrite, [1], 5⟩ : ShortTMAcceptanceInstance) ∈ ShortTMAcceptance ∧
    (⟨twoWayOverwrite, [1], 4⟩ : ShortTMAcceptanceInstance) ∉ ShortTMAcceptance ∧
    (⟨twoWayOverwrite, [], 5⟩ : ShortTMAcceptanceInstance) ∉ ShortTMAcceptance ∧
    (⟨branching, [1, 2, 99], 2⟩ : ShortTMAcceptanceInstance) ∈ ShortTMAcceptance ∧
    (⟨branching, [1, 2], 1⟩ : ShortTMAcceptanceInstance) ∉ ShortTMAcceptance ∧
    (⟨branching, [1, 3], 2⟩ : ShortTMAcceptanceInstance) ∉ ShortTMAcceptance := by
  decide

/-- The `toClique` reduction preserves acceptance and rejection on concrete boundary instances,
including `k = 0`, two-way overwrite, and nondeterministic branching, and respects `max k 1`. -/
example :
    Cslib.Complexity.ShortTMAcceptance.toClique ⟨twoWayOverwrite, [1], 5⟩ ∈ Clique ∧
    Cslib.Complexity.ShortTMAcceptance.toClique ⟨twoWayOverwrite, [1], 4⟩ ∉ Clique ∧
    Cslib.Complexity.ShortTMAcceptance.toClique ⟨branching, [1, 2], 2⟩ ∈ Clique ∧
    Cslib.Complexity.ShortTMAcceptance.toClique ⟨immediateWithExit, [], 0⟩ ∈ Clique ∧
    Cslib.Complexity.ShortTMAcceptance.toClique ⟨⟨0, [], []⟩, [], 0⟩ ∉ Clique ∧
    (Cslib.Complexity.ShortTMAcceptance.toClique ⟨twoWayOverwrite, [1], 5⟩).m ≤ 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Cslib.Complexity.ShortTMAcceptance.toClique_mem_Clique_iff _).mpr (by decide)
  · rw [Cslib.Complexity.ShortTMAcceptance.toClique_mem_Clique_iff]; decide
  · exact (Cslib.Complexity.ShortTMAcceptance.toClique_mem_Clique_iff _).mpr (by decide)
  · exact (Cslib.Complexity.ShortTMAcceptance.toClique_mem_Clique_iff _).mpr (by decide)
  · rw [Cslib.Complexity.ShortTMAcceptance.toClique_mem_Clique_iff]; decide
  · simpa using Cslib.Complexity.ShortTMAcceptance.toClique_m_le ⟨twoWayOverwrite, [1], 5⟩

/-- The `toShortTMAcceptance` reduction handles triangles, duplicate declared vertices, self-loops,
edges to undeclared vertices, and targets exceeding the distinct vertex count. -/
example :
    Clique.toShortTMAcceptance ⟨⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩, 3⟩ ∈ ShortTMAcceptance ∧
    Clique.toShortTMAcceptance ⟨⟨[0, 0], [(0, 0), (0, 5)]⟩, 2⟩ ∉ ShortTMAcceptance ∧
    Clique.toShortTMAcceptance ⟨⟨[0, 1], [(0, 5), (1, 5)]⟩, 2⟩ ∉ ShortTMAcceptance ∧
    (Clique.toShortTMAcceptance ⟨⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩, 3⟩).steps ≤ 20 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Clique.toShortTMAcceptance_mem_iff, mem_Clique_iff_mk]
    refine ⟨{0, 1, 2}, by decide, ?_, by decide⟩
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rw [Graph.toSimpleGraph_adj]
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all
  · rw [Clique.toShortTMAcceptance_mem_iff]
    intro hcl
    have := Graph.le_card_of_mem_Clique hcl
    simp at this
  · rw [Clique.toShortTMAcceptance_mem_iff, mem_Clique_iff_mk]
    rintro ⟨S, hS, hcl, hcard⟩
    have hsub : S ⊆ {0, 1} := fun v hv => by simpa using hS v hv
    have heq : S = {0, 1} := Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
    have hadj := hcl (heq ▸ by simp : (0 : ℕ) ∈ S) (heq ▸ by simp : (1 : ℕ) ∈ S) (by decide)
    rw [Graph.toSimpleGraph_adj] at hadj
    simp at hadj
  · simpa using Clique.toShortTMAcceptance_steps_le ⟨⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩, 3⟩

/-- Distinct step bounds yield distinct encoded words, and `ShortTMAcceptance ∈ FPT` would put
`WCS 1 4` in `FPT` via `W_one_eq_FPT_iff_ShortTMAcceptance`. -/
example :
    encShortTMAcceptance ⟨branching, [1, 2], 1⟩ ≠ encShortTMAcceptance ⟨branching, [1, 2], 2⟩ ∧
    (ShortTMAcceptance ∈ FPT encShortTMAcceptance ShortTMAcceptanceInstance.steps →
      WCS 1 4 ∈ FPT (encWCS 1 4) WCSInstance.weight) :=
  ⟨(fun h => by
      have heq := encShortTMAcceptance.injective h
      cases heq),
    fun h => (W_one_eq_FPT_iff_ShortTMAcceptance.mpr h (encWCS 1 4) WCSInstance.weight) ▸
      WCS_mem_W 1 4⟩

end CslibFrontierTests.WHierarchy.ShortTMAcceptance
