/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/
module

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.BoundedDepth
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.LinearMatchingWidth
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for path decompositions, bounded-depth treewidth, and linear cut-matching width

* Concrete `PathDecomposition` of `pathGraph 4` (width `1`) and a negative witness violating the
  interval property.
* The infeasible boundaries (`Δ = 0` on `⊤ : SimpleGraph (Fin 3)` and infinite vertex types
  `⊤ : SimpleGraph ℕ`, `⊥ : SimpleGraph ℕ`): all four `ℕ∞`-valued bounded-width parameters equal
  `⊤`, contrasted with finite positive values at `Δ = 1`, `Δ = 3`, and the empty-graph boundary.
* Concrete full `d`-ary tree boundary at `Δ = 1` showing why Theorem 17 of
  [BhargavChenCurticapeanDwivedi2025] requires `2 ≤ Δ` (`tw_1(T_1) = 0 ≠ 1`, while
  `tw_0(T_1) = ⊤ ≥ d - 1`).
* Positive and negative `IsCutMatching` witnesses on `pathGraph 4` / `K₃` and a cross-module client
  feeding `exists_pathDecomposition_and_cutMatching` into `HasBoundedPathBagWidth`.
-/

public section

namespace Cslib.Tests.TreeDecompositionBoundedDepth

open _root_.SimpleGraph Cslib.SimpleGraph Cslib.SimpleGraph.TreeDecomposition

/-! ### Path decompositions -/

/-- A width-`1`, length-`3` path decomposition of `pathGraph 4` with bags
`{0, 1}`, `{1, 2}`, `{2, 3}`. -/
def path4Decomp : PathDecomposition (pathGraph 4) 2 where
  bag := ![{0, 1}, {1, 2}, {2, 3}]
  exists_mem_bag := by decide
  exists_adj_mem_bag := by decide
  mem_bag_of_le := by decide

example : path4Decomp.width = 1 :=
  le_antisymm (path4Decomp.width_le_iff.2 (by decide)) (by
    have h := path4Decomp.card_bag_le 0
    have h2 : (path4Decomp.bag 0).card = 2 := by decide
    omega)

example : HasBoundedPathBagWidth (pathGraph 4) 3 2 :=
  hasBoundedPathBagWidth_iff.2
    ⟨2, path4Decomp, le_rfl, path4Decomp.maxBagSize_le_iff.2 (by decide)⟩

/-- Negative witness: vertex `0` lies in bags `0` and `2` but not in bag `1`, violating the
interval property. -/
example : ¬ ∃ P : PathDecomposition (⊥ : SimpleGraph (Fin 2)) 2,
    P.bag = ![{0}, {1}, {0}] := by
  rintro ⟨P, hbag⟩
  have h := P.mem_bag_of_le (v := (0 : Fin 2)) (a := (0 : Fin 3)) (b := 1) (c := 2)
    (by decide) (by decide)
  rw [hbag] at h
  exact absurd (h (by decide) (by decide)) (by decide)

/-! ### Boundaries at `Δ = 0`, infinite vertex types, and empty graphs -/

/-- At `Δ = 0`, no rooted tree decomposition exists, so `boundedBagWidth` and `boundedTreewidth`
on `K₃` equal `⊤` (and `⊤ + 1 = ⊤`). -/
example : boundedBagWidth (⊤ : SimpleGraph (Fin 3)) 0 = ⊤ ∧
    boundedTreewidth (⊤ : SimpleGraph (Fin 3)) 0 = ⊤ ∧
    boundedTreewidth (⊤ : SimpleGraph (Fin 3)) 0 + 1 =
      boundedBagWidth (⊤ : SimpleGraph (Fin 3)) 0 := by
  simp

/-- Likewise, at `Δ = 0`, `boundedPathBagWidth` and `boundedPathwidth` on `K₃` equal `⊤`. -/
example : boundedPathBagWidth (⊤ : SimpleGraph (Fin 3)) 0 = ⊤ ∧
    boundedPathwidth (⊤ : SimpleGraph (Fin 3)) 0 = ⊤ ∧
    boundedPathwidth (⊤ : SimpleGraph (Fin 3)) 0 + 1 =
      boundedPathBagWidth (⊤ : SimpleGraph (Fin 3)) 0 := by
  simp

/-- On an infinite vertex type `ℕ`, no finite-node finite-bag decomposition exists, so all four
bounded-width parameters equal `⊤` even at positive `Δ = 2` (both for the complete graph and for
the edgeless graph). -/
example : boundedBagWidth (⊤ : SimpleGraph ℕ) 2 = ⊤ ∧
    boundedTreewidth (⊤ : SimpleGraph ℕ) 2 = ⊤ ∧
    boundedPathBagWidth (⊥ : SimpleGraph ℕ) 2 = ⊤ ∧
    boundedPathwidth (⊥ : SimpleGraph ℕ) 2 = ⊤ := by
  refine ⟨boundedBagWidth_eq_top_iff.2 (Or.inr inferInstance),
    boundedTreewidth_eq_top_iff.2 (Or.inr inferInstance),
    boundedPathBagWidth_eq_top_iff.2 (Or.inr inferInstance),
    boundedPathwidth_eq_top_iff.2 (Or.inr inferInstance)⟩

/-- On an empty vertex type, `Δ = 1` yields `0` whereas `Δ = 0` yields `⊤`. -/
example : boundedBagWidth (⊥ : SimpleGraph Empty) 1 = 0 ∧
    boundedTreewidth (⊥ : SimpleGraph Empty) 1 = 0 ∧
    boundedBagWidth (⊥ : SimpleGraph Empty) 0 = ⊤ := by
  refine ⟨boundedBagWidth_of_isEmpty _ le_rfl, ?_, boundedBagWidth_zero _⟩
  rw [boundedTreewidth_one, Fintype.card_empty]
  rfl

/-- By contrast, at positive bound `Δ = 1`, `boundedBagWidth K₃ 1 = 3` and
`boundedTreewidth K₃ 1 = 2`, satisfying `tw_1(K₃) ≤ tw_0(K₃)` by height anti-monotonicity. -/
example : boundedBagWidth (⊤ : SimpleGraph (Fin 3)) 1 = 3 ∧
    boundedTreewidth (⊤ : SimpleGraph (Fin 3)) 1 = 2 ∧
    boundedTreewidth (⊤ : SimpleGraph (Fin 3)) 1 ≤
      boundedTreewidth (⊤ : SimpleGraph (Fin 3)) 0 := by
  refine ⟨?_, ?_, boundedTreewidth_anti (Nat.zero_le 1)⟩
  · rw [boundedBagWidth_one, Fintype.card_fin]
    rfl
  · rw [boundedTreewidth_one, Fintype.card_fin]
    rfl

/-- Concrete finite witness at `Δ = 3`: `pathGraph 4` has `boundedTreewidth (pathGraph 4) 3 = 1`. -/
example : boundedTreewidth (pathGraph 4) 3 = 1 := by
  refine le_antisymm ?_ ?_
  · exact boundedTreewidth_le_iff.2
      (HasBoundedPathBagWidth.hasBoundedBagWidth <|
        hasBoundedPathBagWidth_iff.2
          ⟨2, path4Decomp, le_rfl, path4Decomp.maxBagSize_le_iff.2 (by decide)⟩)
  · exact one_le_boundedTreewidth_of_adj (u := (0 : Fin 4)) (v := 1) (by decide) 3

/-- Concrete finite witness for `boundedTreewidth_fullDaryTree` at `d = 3`, `Δ = 2`. -/
example : boundedTreewidth (fullDaryTree 3 2) 2 = 1 ∧
    (2 : ℕ∞) ≤ boundedTreewidth (fullDaryTree 3 2) 1 :=
  boundedTreewidth_fullDaryTree (by decide) (by decide)

/-! ### Full `d`-ary tree boundary at `Δ = 1` -/

/-- At `Δ = 1`, `fullDaryTree 3 1` is a single isolated vertex: `tw_1(T_1) = 0 ≠ 1` (witnessing
why `boundedTreewidth_fullDaryTree` requires `2 ≤ Δ`), while `tw_0(T_1) = ⊤ ≥ 3 - 1`. -/
example : boundedTreewidth (fullDaryTree 3 1) 1 = 0 ∧
    boundedTreewidth (fullDaryTree 3 1) 0 = ⊤ := by
  refine ⟨?_, boundedTreewidth_zero _⟩
  rw [boundedTreewidth_one, card_daryVert]
  decide

/-! ### Cut matchings and linear matching width -/

/-- Across prefix cut `t = 2` of `pathGraph 4` in identity order, `{(1, 2)}` is a valid cut
matching. -/
example : IsCutMatching (pathGraph 4) (Equiv.refl (Fin 4)) 2 {(1, 2)} where
  mem_edge_crossing := by decide
  fst_inj := by decide
  snd_inj := by decide

/-- Negative witness: two edges sharing right endpoint `2` fail `IsCutMatching` injectivity. -/
example : ¬ IsCutMatching (⊤ : SimpleGraph (Fin 3)) (Equiv.refl (Fin 3)) 2 {(0, 2), (1, 2)} := by
  intro hM
  have heq := hM.snd_inj (0, 2) (by decide) (1, 2) (by decide) rfl
  exact absurd heq (by decide)

example : ∃ (t : ℕ) (_ : t ≤ 4) (M : Finset (Fin 4 × Fin 4)),
    IsCutMatching (pathGraph 4) (Equiv.refl (Fin 4)) t M ∧
    ∃ (m : ℕ) (P : PathDecomposition (pathGraph 4) m),
      P.width ≤ 2 * M.card ∧ HasBoundedPathBagWidth (pathGraph 4) (m + 1) (2 * M.card + 1) := by
  obtain ⟨t, ht, M, hM, m, P, hP⟩ :=
    exists_pathDecomposition_and_cutMatching (pathGraph 4) (Equiv.refl (Fin 4))
  refine ⟨t, ht, M, hM, m, P, hP, hasBoundedPathBagWidth_iff.2 ⟨m, P, le_rfl, ?_⟩⟩
  rw [← P.width_add_one_eq_maxBagSize]
  omega

end Cslib.Tests.TreeDecompositionBoundedDepth
