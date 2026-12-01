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

* Concrete `PathDecomposition` of `pathGraph 4` (width `1`, height `3`) and a negative witness
  violating the interval property.
* The `Δ = 0` empty-set boundary on a nonempty graph (`⊤ : SimpleGraph (Fin 3)`): no height-`0` or
  length-`0` decomposition exists, `sInf ∅ = 0` yields `0` for all four bounded-width parameters,
  and the width-plus-one equality fails at `Δ = 0`.
* Concrete full `d`-ary tree examples at `Δ = 2` (matching Theorem 17 of
  [BhargavChenCurticapeanDwivedi2025]) and at `Δ = 1` (showing why `2 ≤ Δ` is necessary).
* Positive and negative `IsCutMatching` witnesses on `pathGraph 4` and an application of
  `exists_pathDecomposition_and_cutMatching`.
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

example : treeHeight path4Decomp.toRootedTreeDecomposition = 3 :=
  treeHeight_toRootedTreeDecomposition path4Decomp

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

/-! ### Boundary at `Δ = 0` -/

/-- At `Δ = 0`, no height-`0` tree decomposition or length-`0` path decomposition exists for `K₃`,
so all four `sInf`-defined parameters take the junk value `0`, and `width + 1 ≠ bagWidth`. -/
example (w : ℕ) : ¬ HasBoundedBagWidth (⊤ : SimpleGraph (Fin 3)) 0 w :=
  not_hasBoundedBagWidth_zero _ w

example (w : ℕ) : ¬ HasBoundedPathBagWidth (⊤ : SimpleGraph (Fin 3)) 0 w :=
  not_hasBoundedPathBagWidth_zero _ w

example : boundedBagWidth (⊤ : SimpleGraph (Fin 3)) 0 = 0 ∧
    boundedTreewidth (⊤ : SimpleGraph (Fin 3)) 0 = 0 ∧
    boundedTreewidth (⊤ : SimpleGraph (Fin 3)) 0 + 1 ≠
      boundedBagWidth (⊤ : SimpleGraph (Fin 3)) 0 := by
  simp

example : boundedPathBagWidth (⊤ : SimpleGraph (Fin 3)) 0 = 0 ∧
    boundedPathwidth (⊤ : SimpleGraph (Fin 3)) 0 = 0 ∧
    boundedPathwidth (⊤ : SimpleGraph (Fin 3)) 0 + 1 ≠
      boundedPathBagWidth (⊤ : SimpleGraph (Fin 3)) 0 := by
  simp

/-- By contrast, at positive bound `Δ = 1`, `boundedBagWidth K₃ 1 = 3` and
`boundedTreewidth K₃ 1 = 2`, satisfying `width + 1 = bagWidth`. -/
example : boundedBagWidth (⊤ : SimpleGraph (Fin 3)) 1 = 3 ∧
    boundedTreewidth (⊤ : SimpleGraph (Fin 3)) 1 = 2 := by
  rw [boundedBagWidth_one, boundedTreewidth_one, Fintype.card_fin]
  exact ⟨rfl, rfl⟩

/-! ### Full `d`-ary trees and why `Δ ≥ 2` is required -/

example : boundedTreewidth (fullDaryTree 3 2) 2 = 1 ∧
    2 ≤ boundedTreewidth (fullDaryTree 3 2) 1 :=
  boundedTreewidth_fullDaryTree (by decide) (by decide)

/-- At `Δ = 1`, `fullDaryTree 3 1` is a single isolated vertex: `tw_1(T_1) = 0 ≠ 1` and
`tw_0(T_1) = 0 < 3 - 1`, witnessing why `boundedTreewidth_fullDaryTree` requires `2 ≤ Δ`. -/
example : boundedTreewidth (fullDaryTree 3 1) 1 = 0 ∧
    boundedTreewidth (fullDaryTree 3 1) 0 = 0 := by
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
