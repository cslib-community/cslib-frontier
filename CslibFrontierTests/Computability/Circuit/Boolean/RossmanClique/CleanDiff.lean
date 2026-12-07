/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.CleanDiff
import Mathlib.Tactic.NormNum

/-!
# Tests for Rossman (2008) residual branching tree (`cleanDiff`)

Concrete instances on `Fin 4` exercising `ItemsValid`, `cleanAt_inv`, `cleanDiff`,
`cleanDiffToPairDNF`, `cleanDiffAux_sound`, `cleanDiffAux_complete`, `cleanDiffAux_trunc_weight_le`,
and `cleanDiffAux_sum_sdiff_le`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.CleanDiff

open Finset Cslib.BitString.Graph Cslib.Circuits.Boolean.RossmanClique

/-- An edge `(0, 1)` on `4` vertices. -/
@[expose] def e01 : Edge 4 := edge (by decide : (0 : Fin 4) ≠ 1)

/-- An edge `(1, 2)` on `4` vertices. -/
@[expose] def e12 : Edge 4 := edge (by decide : (1 : Fin 4) ≠ 2)

theorem singleItem_valid :
    ItemsValid (univ : Finset (Edge 4)) (1 / 4 : ℝ) (1 / 4 : ℝ) 1 0 [⟨{e12}, ∅⟩] := by
  intro item hitem
  simp only [List.mem_singleton] at hitem
  subst hitem
  exact ⟨singleton_nonempty _, by simp, subset_univ _, fun B hB => by simp at hB,
    isSpread_empty (by norm_num), fun B hB => by simp at hB⟩

theorem singleItem_cleanAt_inv :
    CleanInv ((univ : Finset (Edge 4)) \ {e01}) (1 / 4 : ℝ)
      ((2 : ℝ) ^ ({e01} : Finset (Edge 4)).card * (1 / 4 : ℝ))
      (1 / 2 : ℝ) 1 0 (fun _ => 1) (posItems {e01} [⟨{e12}, ∅⟩]) 0
      (cleanAt univ (1 / 4 : ℝ) (1 / 2 : ℝ) 1 (fun _ => 1) [⟨{e12}, ∅⟩] {e01}) :=
  cleanAt_inv (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (le_refl 1)
    (fun _ _ _ => le_refl 1) (fun _ _ => le_refl 1) (fun _ => by norm_num) singleItem_valid {e01}

theorem cleanDiff_single_sound {G x : Finset (Edge 4)}
    (hx : x ∈ (cleanDiff univ (1 / 4 : ℝ) (1 / 2 : ℝ) 1 (fun _ => 1)
      [⟨{e12}, ∅⟩] 1 {{e01}}).accept)
    (hxG : x ⊆ G)
    (hno : ¬(cleanDiffNeg univ (1 / 4 : ℝ) (1 / 2 : ℝ) 1 (fun _ => 1)
      [⟨{e12}, ∅⟩] x).eval G) :
    ¬listPairEval [⟨{e12}, ∅⟩] G := by
  obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
  simp only [mem_singleton] at hB
  subst hB
  exact cleanDiffAux_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_refl 1) (fun _ _ _ => le_refl 1) (fun _ _ => le_refl 1) (fun _ => by norm_num)
    singleItem_valid hxB hxG hno

theorem cleanDiff_single_complete {G E_X : Finset (Edge 4)}
    (hEG : ({e01} : Finset (Edge 4)) ⊆ G ∪ E_X) (hnot : ¬listPairEval [⟨{e12}, ∅⟩] (G ∪ E_X))
    (hgood : ∀ x ∈ (cleanDiffAux univ (1 / 4 : ℝ) (1 / 2 : ℝ) 1 (fun _ => 1)
        [⟨{e12}, ∅⟩] 1 {e01}).nodes,
      ∀ b ∈ (cleanAt univ (1 / 4 : ℝ) (1 / 2 : ℝ) 1 (fun _ => 1) [⟨{e12}, ∅⟩] x).batches,
        b.GoodOn G E_X) :
    (cleanDiffToPairDNF univ (1 / 4 : ℝ) (1 / 2 : ℝ) 1 (fun _ => 1)
      [⟨{e12}, ∅⟩] 1 {{e01}}).eval (G ∪ E_X) ∨
      (cleanDiff univ (1 / 4 : ℝ) (1 / 2 : ℝ) 1 (fun _ => 1)
        [⟨{e12}, ∅⟩] 1 {{e01}}).trunc.eval (G ∪ E_X) := by
  rcases cleanDiffAux_complete (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_refl 1) (fun _ _ _ => le_refl 1) (fun _ _ => le_refl 1) (fun _ => by norm_num)
    singleItem_valid hEG hnot hgood with ⟨x, hx, hxG, hno⟩ | htr
  · left; exact ⟨x, mem_biUnion.mpr ⟨{e01}, by simp, hx⟩, hxG, hno⟩
  · right; obtain ⟨x, hx, hxG⟩ := htr; exact ⟨x, mem_biUnion.mpr ⟨{e01}, by simp, hx⟩, hxG⟩

theorem cleanDiffAux_single_trunc_weight_le :
    ∑ x ∈ (cleanDiffAux univ (1 / 4 : ℝ) (1 / 2 : ℝ) 1 (fun _ => 1)
        [⟨{e12}, ∅⟩] 1 {e01}).trunc,
      (1 / 4 : ℝ) ^ (x \ {e01}).card ≤
      ((1 + cleanSpreadBound 1 ((1 : ℝ) + 1)) * (2 : ℝ) ^ (1 + 1 * (1 + 0)) * (1 / 4 : ℝ) *
        (1 / 2 : ℝ)⁻¹ ^ 1) ^ 1 := by
  simpa using cleanDiffAux_trunc_weight_le (V := univ) (p := 1 / 4) (γ := 1 / 4) (τ := 1 / 2)
    (rPos := 1) (rNeg := 0) (thresh := fun _ => 1) (items := [⟨{e12}, ∅⟩]) (s := 1)
    (E := {e01}) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (le_refl 1)
    (fun _ _ _ => le_refl 1) (fun _ _ => le_refl 1) (fun _ => by norm_num) singleItem_valid
    (subset_univ _)

end CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.CleanDiff
