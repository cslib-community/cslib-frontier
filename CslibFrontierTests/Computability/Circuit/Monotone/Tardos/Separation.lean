/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Monotone.Tardos.Separation
import Mathlib.Tactic.FinCases

/-!
# Concrete Boundary and Witness Tests for `Tardos/Separation`

This strict `module` client test exercises only the public API of
`CslibFrontier.Computability.Circuit.Monotone.Tardos.Separation` and verifies:

1. Concrete triangular edge indexing (`triEdgeIdx`) on small pairs and diagonals.
2. Non-vacuity of `tardosLang` on `n = 2` (`[true] ∈ tardosLang`, `[false] ∉ tardosLang`) and
   `n = 3` (`[true, false, false] ∈ tardosLang`, `[false, false, false] ∉ tardosLang`),
   confirming non-trivial slice monotonicity and clique–coloring separation.
3. Non-vacuous separation witnesses extracted from `tardos_monotone_clique_coloring_in_P`
   (`(K_2, 2) ∈ T` and `(E_2, 2) ∉ T`), plus type-level verification of the exponential
   monotone-vs-`P` headline `exists_monotone_in_P_exponential_size`.
-/

public section

namespace CslibFrontierTests.TardosSeparation

open Cslib.Circuits Cslib.Circuits.Monotone Cslib.Circuits.Monotone.Tardos Cslib.Complexity
open Turing.MultiTapeTM

/-- Concrete evaluations and symmetry of `triEdgeIdx` on small pairs and diagonal entries. -/
theorem witness_triEdgeIdx :
    triEdgeIdx 0 1 = 0 ∧ triEdgeIdx 1 0 = 0 ∧
      triEdgeIdx 0 2 = 1 ∧ triEdgeIdx 2 0 = 1 ∧
      triEdgeIdx 1 2 = 2 ∧ triEdgeIdx 2 1 = 2 ∧
      triEdgeIdx 2 2 = 0 := by
  decide

/-- Concrete `n = 2` non-vacuity of `tardosLang`: the complete graph `[true]` is accepted
(`2`-clique, `2.sqrt + 1 = 2`) and the edgeless graph `[false]` is rejected (`1`-colorable). -/
theorem witness_tardosLang_n2 :
    [true] ∈ tardosLang ∧ [false] ∉ tardosLang := by
  have hsq2 : Nat.sqrt 2 = 1 := (Nat.eq_sqrt.mpr (by decide : 1 * 1 ≤ 2 ∧ 2 < 2 * 2)).symm
  refine ⟨?_, ?_⟩
  · refine tardosLang_of_isNClique (n := 2) (by decide) (by decide) (S := Finset.univ)
      ⟨fun u _ v _ huv => ?_, by rw [hsq2]; decide⟩
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · simp [wordGraph, triEdgeIdx]
    · simp [wordGraph, triEdgeIdx]
    · exact absurd rfl huv
  · refine tardosLang_notMem_of_colorable (n := 2) (by decide) (by decide)
      ⟨SimpleGraph.Coloring.mk (fun _ => ⟨0, by omega⟩) fun {u v} huv => ?_⟩
    fin_cases u <;> fin_cases v <;> simp [wordGraph, triEdgeIdx] at huv

/-- Concrete `n = 3` witnesses (`3.choose 2 = 3`, `3.sqrt + 1 = 2`): a single edge `{0, 1}` is
accepted while the edgeless graph on `3` vertices is rejected. -/
theorem witness_tardosLang_n3 :
    [true, false, false] ∈ tardosLang ∧ [false, false, false] ∉ tardosLang := by
  have hsq3 : Nat.sqrt 3 = 1 := (Nat.eq_sqrt.mpr (by decide : 1 * 1 ≤ 3 ∧ 3 < 2 * 2)).symm
  refine ⟨?_, ?_⟩
  · refine tardosLang_of_isNClique (n := 3) (by decide) (by decide) (S := {0, 1})
      ⟨fun u hu v hv huv => ?_, by rw [hsq3]; decide⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · simp [wordGraph, triEdgeIdx]
    · simp [wordGraph, triEdgeIdx]
    · exact absurd rfl huv
  · refine tardosLang_notMem_of_colorable (n := 3) (by decide) (by decide)
      ⟨SimpleGraph.Coloring.mk (fun _ => ⟨0, by omega⟩) fun {u v} huv => ?_⟩
    fin_cases u <;> fin_cases v <;> simp [wordGraph, triEdgeIdx] at huv

/-- The `CliqueInstance` separator from `tardos_monotone_clique_coloring_in_P` is non-vacuous:
it accepts `(K_2, 2)` and rejects `(E_2, 2)`. -/
theorem witness_cliqueInstance_separator_nonvacuous :
    ∃ T : Set CliqueInstance,
      T ∈ P encCliqueInstance ∧
      (⟨⟨[0, 1], [(0, 1)]⟩, 2⟩ : CliqueInstance) ∈ T ∧
      (⟨⟨[0, 1], []⟩, 2⟩ : CliqueInstance) ∉ T := by
  obtain ⟨T, hP, _, hcl, hcol⟩ := tardos_monotone_clique_coloring_in_P
  refine ⟨T, hP, ?_, ?_⟩
  · apply hcl
    let G : Graph := ⟨[0, 1], [(0, 1)]⟩
    let v0 : {v // v ∈ G.vertices} := ⟨0, by decide⟩
    let v1 : {v // v ∈ G.vertices} := ⟨1, by decide⟩
    refine ⟨{v0, v1}, fun u hu v hv huv => ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · exact ⟨by decide, Or.inl (by decide)⟩
      · exact ⟨by decide, Or.inr (by decide)⟩
      · exact absurd rfl huv
    · rw [Finset.card_pair]
      intro h
      exact absurd (congrArg Subtype.val h) (by decide)
  · apply hcol _ _ (by decide)
    exact ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) fun {u v} huv => by
      simp [Graph.induced, Graph.toSimpleGraph] at huv⟩

/-- Headline check: É. Tardos's exponential monotone-vs-`P` separation is publicly exposed. -/
theorem witness_headline_tardos :
    ∃ L : Language Bool,
      (∀ m : ℕ, Monotone (L.slice m)) ∧
      (L : Set (List Bool)) ∈ P encBits ∧
      (∀ n : ℕ, 2 ^ 40 ≤ n → ∀ C : Circuit signature (n.choose 2) 1,
        C.Computes interpretation (single (L.slice (n.choose 2))) →
        2 ^ (n.sqrt.sqrt / 2) < C.size) ∧
      L ∉ MonotonePPoly :=
  exists_monotone_in_P_exponential_size

end CslibFrontierTests.TardosSeparation
