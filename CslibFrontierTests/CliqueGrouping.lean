/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Computability.Complexity.FineGrained.CliqueGrouping
import CslibFrontier.Computability.Complexity.Problems.CliqueCover
import CslibFrontier.Computability.Complexity.Problems.Graph.VertexColors
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CliqueCover

/-! # Graph NP tests: clause grouping, chromatic number, and clique cover

Kernel-checked tests exercising `SAT.groupClique` (yes/no/boundary inputs), `ChromaticNumber`
(including `k = 0` and large `k`), `colorOf`, `CliqueCover`, and `fun_prop` synthesis.
-/

public section

namespace Cslib.Complexity.Tests.CliqueGrouping

open Cslib.Logic.PL Cslib.Complexity

/-- Satisfiable 2-clause formula with shared variable `0`. -/
@[expose] def sat2 : CNF ℕ :=
  [[(0, true), (1, false)], [(0, false), (2, true)]]

/-- Unsatisfiable 2-clause formula forcing contradicting values for variable `0`. -/
@[expose] def unsat2 : CNF ℕ :=
  [[(0, true)], [(0, false)]]

/-- Width-4 formula outside `ThreeSAT`. -/
@[expose] def non3CNF : CNF ℕ :=
  [[(0, true), (1, true), (2, true), (3, true)]]

example : (SAT.groupClique 2 sat2).m = 2 := by decide
example : (SAT.groupClique 2 sat2).graph.vertices.length ≤ 16 :=
  SAT.length_groupClique_vertices_le 2 sat2
example : (SAT.groupClique 2 sat2).graph.vertices.toFinset.card ≤ 16 :=
  SAT.card_groupClique_vertices_le 2 sat2

/-- Witness `τ = (fun _ => true)` satisfies `sat2`, so `SAT.groupClique 2 sat2 ∈ Clique`. -/
example : SAT.groupClique 2 sat2 ∈ Clique :=
  (SAT.groupClique_mem_Clique_iff (by decide : 1 ≤ 2) sat2).mpr
    ⟨by decide, fun _ => true, by decide⟩

/-- Conflicting unit clauses produce no edges between block `0` and block `1`. -/
example : (SAT.groupClique 2 unsat2).graph.edges = [] := by decide

example : SAT.groupClique 2 unsat2 ∉ Clique := by
  rw [SAT.groupClique_mem_Clique_iff (by decide : 1 ≤ 2) unsat2]
  rintro ⟨_, τ, hτ⟩
  simp [unsat2, CNF.eval, Clause.eval, Literal.eval] at hτ

/-- Boundary cases: empty CNF `[]`, empty clause `[[]]`, non-3-CNF, and `r = 0`. -/
example : SAT.groupClique 2 ([] : CNF ℕ) ∈ Clique :=
  (SAT.groupClique_mem_Clique_iff (by decide : 1 ≤ 2) []).mpr
    ⟨by decide, fun _ => false, by decide⟩

example : SAT.groupClique 2 ([[]] : CNF ℕ) ∉ Clique := by
  rw [SAT.groupClique_mem_Clique_iff (by decide : 1 ≤ 2) [[]]]
  rintro ⟨_, τ, hτ⟩
  simp [CNF.eval, Clause.eval] at hτ

example : SAT.groupClique 2 non3CNF = ⟨⟨[], []⟩, 2⟩ := by decide
example : SAT.groupClique 2 non3CNF ∉ Clique := by
  rw [SAT.groupClique_mem_Clique_iff (by decide : 1 ≤ 2) non3CNF]
  rintro ⟨h3, _⟩
  exact absurd (h3 [(0, true), (1, true), (2, true), (3, true)] (by simp [non3CNF])) (by decide)

example : SAT.groupClique 0 sat2 = ⟨⟨[], []⟩, 1⟩ := by decide

end Cslib.Complexity.Tests.CliqueGrouping

end

namespace CslibFrontierTests.ChromaticNumber

open Cslib.Complexity Turing.MultiTapeTM

private def triangle : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩

-- The triangle is 3-colorable but not 2-colorable.
example : (⟨triangle, 3⟩ : ChromaticNumberInstance) ∈ ChromaticNumber := by
  rw [mem_ChromaticNumber_iff, mem_KColoring_iff]
  exact ⟨id, by decide, fun u _ v _ huv => huv.ne⟩

example : (⟨triangle, 2⟩ : ChromaticNumberInstance) ∉ ChromaticNumber := by
  rw [mem_ChromaticNumber_iff, mem_KColoring_iff]
  rintro ⟨c, hc, hadj⟩
  have h₀ := hc 0 (by decide)
  have h₁ := hc 1 (by decide)
  have h₂ := hc 2 (by decide)
  have h₀₁ := hadj 0 (by decide) 1 (by decide) ((Graph.adjBool_eq_true_iff _ _ _).1 rfl)
  have h₁₂ := hadj 1 (by decide) 2 (by decide) ((Graph.adjBool_eq_true_iff _ _ _).1 rfl)
  have h₂₀ := hadj 2 (by decide) 0 (by decide) ((Graph.adjBool_eq_true_iff _ _ _).1 rfl)
  omega

-- A number of colors far beyond the number of vertices.
example : (⟨triangle, 2 ^ 64⟩ : ChromaticNumberInstance) ∈ ChromaticNumber := by
  rw [mem_ChromaticNumber_iff, mem_KColoring_iff]
  exact ⟨id, by decide, fun u _ v _ huv => huv.ne⟩

-- Without colors, exactly the graphs without declared vertices are colorable.
example : (⟨⟨([] : List ℕ), [(0, 1)]⟩, 0⟩ : ChromaticNumberInstance) ∈ ChromaticNumber := by
  rw [mem_ChromaticNumber_iff, mem_KColoring_iff]
  exact ⟨id, by simp, by simp⟩

example : (⟨⟨([5] : List ℕ), []⟩, 0⟩ : ChromaticNumberInstance) ∉ ChromaticNumber := by
  rw [mem_ChromaticNumber_iff, mem_KColoring_iff]
  rintro ⟨c, hc, -⟩
  exact Nat.not_lt_zero _ (hc 5 (by simp))

-- The chromatic number of the graph of the declared vertices, in Mathlib's sense.
example : triangle.induced.chromaticNumber ≤ 3 :=
  mem_ChromaticNumber_iff_chromaticNumber_le.1 (by
    rw [mem_ChromaticNumber_iff, mem_KColoring_iff]
    exact ⟨id, by decide, fun u _ v _ huv => huv.ne⟩)

-- A color is read at the first occurrence of a vertex, with `0` past the end of the list.
example : colorOf ⟨[5, 7, 5], []⟩ [2, 0, 1] 5 = 2 ∧ colorOf ⟨[5, 7, 5], []⟩ [2, 0, 1] 7 = 0 ∧
    colorOf ⟨[5, 7], []⟩ [2] 7 = 0 ∧ colorOf ⟨[5, 7], []⟩ [2, 3] 9 = 0 := by
  decide

-- Compositional `fun_prop` synthesis for colors and `encChromaticNumber`.
example : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => colorOf p.1.1 p.1.2 0)
    (encProd (encProd encGraph (encList encNat)) encNat) encNat := by
  fun_prop

example : ComputableInPolyTime (fun x : ChromaticNumberInstance => x.graph)
    encChromaticNumber encGraph := by
  fun_prop

example : ComputableInPolyTime (fun x : ChromaticNumberInstance => x.colors)
    encChromaticNumber encNat := by
  fun_prop

example : ComputableInPolyTime (fun p : Graph × ℕ => (⟨p.1, p.2⟩ : ChromaticNumberInstance))
    (encProd encGraph encNat) encChromaticNumber := by
  fun_prop

end CslibFrontierTests.ChromaticNumber

namespace CslibFrontierTests.CliqueCover

open Cslib.Complexity Turing.MultiTapeTM

private def triangle : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩

private def path3 : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩

-- The path `0 - 1 - 2` is covered by the cliques `{0, 1}` and `{2}`, but by no single clique.
example : (⟨path3, 2⟩ : CliqueCoverInstance) ∈ CliqueCover := by
  rw [Graph.mem_CliqueCover_iff_compl, mem_ChromaticNumber_iff, mem_KColoring_iff]
  refine ⟨fun v => if v = 2 then 1 else 0, by decide, fun u hu v hv huv => ?_⟩
  rw [← Graph.adjBool_eq_true_iff] at huv
  have hu' : u ∈ path3.vertices := hu
  have hv' : v ∈ path3.vertices := hv
  simp only [path3, List.mem_cons, List.not_mem_nil, or_false] at hu' hv'
  rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;> revert huv <;> decide

example : (⟨path3, 1⟩ : CliqueCoverInstance) ∉ CliqueCover := by
  rw [Graph.mem_CliqueCover_iff_compl, mem_ChromaticNumber_iff, mem_KColoring_iff]
  rintro ⟨c, hc, hadj⟩
  have h₀ := hc 0 (by decide)
  have h₂ := hc 2 (by decide)
  have h₀₂ := hadj 0 (by decide) 2 (by decide) ((Graph.adjBool_eq_true_iff _ _ _).1 (by decide))
  omega

-- Karp's reduction: the triangle is 3-colorable, so its complement is covered by 3 cliques.
example : (⟨triangle.compl, 3⟩ : CliqueCoverInstance) ∈ CliqueCover :=
  Graph.compl_mem_CliqueCover_iff.2 (by
    rw [mem_ChromaticNumber_iff, mem_KColoring_iff]
    exact ⟨id, by decide, fun u _ v _ huv => huv.ne⟩)

-- A graph without declared vertices is covered by no clique at all.
example : (⟨⟨([] : List ℕ), [(0, 1)]⟩, 0⟩ : CliqueCoverInstance) ∈ CliqueCover :=
  ⟨∅, by simp, by simp, fun v => absurd v.property (by simp)⟩

-- The complete graph on `Fin 3` is one clique, and its complement is the empty graph.
example : (⊤ : SimpleGraph (Fin 3))ᶜ.Colorable 1 :=
  SimpleGraph.exists_cliqueCover_iff_colorable_compl.1
    ⟨{Finset.univ}, by simp, by simp [SimpleGraph.isClique_iff], by simp⟩

-- Global `fun_prop` synthesis for `encCliqueCover` projections and constructor.
example : ComputableInPolyTime (fun x : CliqueCoverInstance => x.graph)
    encCliqueCover encGraph := by
  fun_prop

example : ComputableInPolyTime (fun x : CliqueCoverInstance => x.cliques)
    encCliqueCover encNat := by
  fun_prop

example : ComputableInPolyTime (fun p : Graph × ℕ => (⟨p.1, p.2⟩ : CliqueCoverInstance))
    (encProd encGraph encNat) encCliqueCover := by
  fun_prop

end CslibFrontierTests.CliqueCover
