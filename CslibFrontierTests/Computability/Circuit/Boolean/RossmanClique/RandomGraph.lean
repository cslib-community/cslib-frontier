/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.RandomGraph
import Mathlib.Tactic.NormNum

/-!
# Tests for Rossman (2008) Erdős–Rényi random graphs and planted-clique bounds

Concrete instances on `Fin 4` exercising `toBitString`, `ofBitString`, `plantClique`,
`clique_toBitString_plantClique`, `clique_toBitString_iff`, `fullBernProb_clique_le`,
`bernExpect_sliceProb_subset_plant_le`, and `prob_subset_plant_le_of_potential`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.RandomGraph

open Finset Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset
open Cslib.Circuits Cslib.Circuits.Boolean.RossmanClique

/-- An edge `(0, 1)` on `4` vertices. -/
@[expose] def e01 : Edge 4 := edge (by decide : (0 : Fin 4) ≠ 1)

theorem bitstring_roundtrip :
    ofBitString (toBitString ({e01} : Finset (Edge 4))) = ({e01} : Finset (Edge 4)) :=
  ofBitString_toBitString {e01}

theorem plant_triangle_has_clique :
    clique 4 3 (toBitString (plantClique (∅ : Finset (Edge 4)) ({0, 1, 2} : Finset (Fin 4)))) =
      true :=
  clique_toBitString_plantClique ∅ (by decide : ({0, 1, 2} : Finset (Fin 4)).card = 3)

theorem empty_no_three_clique :
    clique 4 3 (toBitString (∅ : Finset (Edge 4))) ≠ true := by
  intro h
  obtain ⟨X, hX, hsub⟩ := (clique_toBitString_iff (∅ : Finset (Edge 4))).mp h
  have hcard : X.card = 3 := (mem_powersetCard.mp hX).2
  have hce : (cliqueEdges X).card = 3 := by rw [card_cliqueEdges, hcard]; decide
  have hle := card_le_card hsub
  simp only [card_empty, hce] at hle
  omega

theorem fullBernProb_triangle_le :
    bernProb (univ : Finset (Edge 4)) ((4 : ℝ) ^ (-cliqueAlpha 3))
      (fun G => clique 4 3 (toBitString G) = true) ≤ 1 / ((3 : ℕ).factorial : ℝ) :=
  fullBernProb_clique_le (by decide) (by decide)

theorem expect_slice_plant_singleton_le :
    bernExpect (cliqueEdges (univ : Finset (Fin 4))) (1 / 4 : ℝ) (fun G =>
      sliceProb (univ : Finset (Fin 4)) 3 fun X =>
        ({e01} : Finset (Edge 4)) ⊆ G ∪ cliqueEdges X ∧ True) ≤
      ∑ B ∈ ({e01} : Finset (Edge 4)).powerset.filter (fun B => (verts B).card ≤ 3 ∧ True),
        ((3 : ℝ) / ((univ : Finset (Fin 4)).card : ℝ)) ^ (verts B).card *
          (1 / 4 : ℝ) ^ (({e01} : Finset (Edge 4)) \ B).card :=
  bernExpect_sliceProb_subset_plant_le (by norm_num) (by norm_num) (by simp)
    (subset_cliqueEdges_iff.mpr (subset_univ _)) (fun _ => True)

theorem potential_plant_singleton_le :
    bernExpect (cliqueEdges (univ : Finset (Fin 4))) ((4 : ℝ) ^ (-cliqueAlpha 3)) (fun G =>
      sliceProb (univ : Finset (Fin 4)) 3 fun X =>
        ({e01} : Finset (Edge 4)) ⊆ G ∪ cliqueEdges X ∧ True) ≤
      (2 : ℝ) ^ ({e01} : Finset (Edge 4)).card * (2 * (3 : ℝ)) ^ 3 *
        (4 : ℝ) ^ ((0 : ℝ) * (3 : ℝ) - 0) *
        ((4 : ℝ) ^ (-cliqueAlpha 3)) ^ ({e01} : Finset (Edge 4)).card :=
  prob_subset_plant_le_of_potential (n := 4) (k := 3) (β := 0) (Φ₀ := 0)
    (by decide) (by decide) (le_refl 0) (by simp) (by simp; norm_num)
    (subset_cliqueEdges_iff.mpr (subset_univ _)) (fun _ => True)
    (fun B _ hBk _ => potential_nonneg_of_card_verts_le (by decide) hBk)

end CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.RandomGraph
