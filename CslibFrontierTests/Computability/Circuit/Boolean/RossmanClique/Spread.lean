/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Spread
import Mathlib.Tactic.NormNum

/-!
# Tests for Rossman (2008) spread DNFs, pair DNFs, and branching expansions

Concrete instances on `Fin 4` exercising `PosDNF`, `extSum`, `IsSpread`, `reduceDNF`, `PairDNF`,
`posBranch`, and `diffExpandToPairDNF`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.Spread

open Finset Cslib.BitString.Graph Cslib.Circuits.Boolean.RossmanClique

/-- An edge `(0, 1)` on `4` vertices. -/
@[expose] def e01 : Edge 4 := edge (by decide : (0 : Fin 4) ≠ 1)

/-- An edge `(1, 2)` on `4` vertices. -/
@[expose] def e12 : Edge 4 := edge (by decide : (1 : Fin 4) ≠ 2)

theorem singleton_isSpread :
    IsSpread (1 / 4 : ℝ) (1 / 4 : ℝ) ({{e01}} : PosDNF 4) :=
  isSpread_singleton (by norm_num) (by norm_num) (le_refl _) {e01}

theorem singleton_weightSum :
    weightSum (1 / 4 : ℝ) ({{e01}} : PosDNF 4) = 1 / 4 := by
  simp [weightSum]

theorem reduceDNF_singleton_eval :
    (reduceDNF ({e01} : Finset (Edge 4)) ({{e01, e12}} : PosDNF 4)).eval {e01, e12} := by
  rw [reduceDNF_eval_iff (E := {e01}) (G := {e01, e12}) (by simp)]
  · exact ⟨{e01, e12}, by simp, Subset.rfl⟩
  · intro A hA hsub
    simp only [mem_singleton] at hA
    subst hA
    have he : e12 ∈ ({e01} : Finset (Edge 4)) := hsub (by simp)
    simp only [mem_singleton] at he
    have : (2 : Fin 4) ∈ verts ({e12} : Finset (Edge 4)) := by
      simp [e12, verts_singleton]
    rw [he] at this
    simp [e01, verts_singleton] at this

theorem posBranch_singletons_sound {G F : Finset (Edge 4)}
    (hF : F ∈ (posBranch 2 [({{e01}} : PosDNF 4), {{e12}}]).accept) (hFG : F ⊆ G) :
    ({{e01}} : PosDNF 4).eval G ∧ ({{e12}} : PosDNF 4).eval G := by
  have h := posBranch_sound_of_accept hF hFG
  exact ⟨h _ (by simp), h _ (by simp)⟩

theorem posBranch_singletons_isSpread :
    IsSpread (1 / 4 : ℝ) ((1 / 4 : ℝ) * ((2 : ℝ) ^ (2 * 2 * 1 + 1)) ^ 2)
      (posBranch 2 [({{e01}} : PosDNF 4), {{e12}}]).accept := by
  refine posBranch_isSpread (s := 2) (r := 1) (p := 1 / 4) (γ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) ?_
  intro D hD
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact ⟨singleton_isSpread, fun A hA => by simp only [mem_singleton] at hA; subst hA; simp⟩
  · exact ⟨isSpread_singleton (by norm_num) (by norm_num) (le_refl _) {e12},
      fun A hA => by simp only [mem_singleton] at hA; subst hA; simp⟩

theorem diffExpand_empty_sound {G : Finset (Edge 4)}
    (he : (diffExpandToPairDNF 1 ({{e01}} : PosDNF 4) PairDNF.empty ∅).eval G) :
    ({{e01}} : PosDNF 4).eval G ∧ ¬(PairDNF.empty : PairDNF 4).eval G :=
  diffExpandToPairDNF_eval_sound he

theorem diffExpand_empty_wellFormed :
    (diffExpandToPairDNF 1 ({{e01}} : PosDNF 4) PairDNF.empty ∅).WellFormed
      (univ : Finset (Edge 4)) (1 / 4 : ℝ)
      ((1 / 4 : ℝ) * ((2 : ℝ) ^ (2 * (1 + 1 * 1) + 2)) ^ (1 + 1)) (max (1 + 1 * 1) 1) := by
  refine PairDNF.wellFormed_diffExpandToPairDNF (by norm_num) (by norm_num) (by norm_num) ?_
    singleton_isSpread (PairDNF.wellFormed_empty univ (by norm_num) 1)
  intro A hA
  simp only [mem_singleton] at hA
  subst hA
  exact ⟨singleton_nonempty _, by simp, subset_univ _⟩

end CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.Spread
