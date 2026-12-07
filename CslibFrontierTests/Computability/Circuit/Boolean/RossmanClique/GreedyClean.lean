/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.GreedyClean
import Mathlib.Tactic.NormNum

/-!
# Tests for Rossman (2008) greedy one-by-one paired-DNF cleanup

Concrete instances on `Fin 4` exercising `greedyClean`, `greedyClean_inv`, `cleanSpreadBound`,
`greedyClean_isSpread`, `greedyClean_eval_sound`, and `greedyClean_smallOn`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.GreedyClean

open Finset Cslib.BitString.Graph Cslib.Circuits.Boolean.RossmanClique

/-- An edge `(0, 1)` on `4` vertices. -/
@[expose] def e01 : Edge 4 := edge (by decide : (0 : Fin 4) ≠ 1)

/-- Concrete `greedyClean` state on a single singleton `PairTerm`. -/
@[expose] noncomputable def cleanSingle : CleanState 4 :=
  greedyClean univ (1 / 4 : ℝ) (1 / 2 : ℝ) 1 (fun _ => 1) [⟨{e01}, ∅⟩]

theorem cleanSingle_inv :
    CleanInv (univ : Finset (Edge 4)) (1 / 4 : ℝ) (1 / 4 : ℝ) (1 / 2 : ℝ) 1 1
      (fun _ => 1) [⟨{e01}, ∅⟩] 0 cleanSingle := by
  refine greedyClean_inv (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_refl 1) (fun _ _ _ => le_refl 1) (fun _ _ => le_refl 1) (fun _ => by norm_num) ?_
  intro item hitem
  simp only [List.mem_singleton] at hitem
  subst hitem
  exact ⟨singleton_nonempty _, by simp, subset_univ _, fun B hB => by simp at hB,
    isSpread_empty (by norm_num), fun B hB => by simp at hB⟩

theorem cleanSingle_isSpread :
    IsSpread (1 / 4 : ℝ) (cleanSpreadBound 1 (1 + 1)) (cleanSingle.blocked.erase ∅) :=
  greedyClean_isSpread (by norm_num) (le_refl 1) (fun _ _ _ => le_refl 1) (fun _ _ => le_refl 1)
    cleanSingle_inv

theorem cleanSpreadBound_one_pos : 0 ≤ cleanSpreadBound 1 (1 + 1 : ℝ) :=
  cleanSpreadBound_nonneg 1 (by norm_num)

theorem cleanSingle_eval_sound {G E_X : Finset (Edge 4)}
    (hgood : ∀ b ∈ cleanSingle.batches, b.GoodOn G E_X)
    (heval : cleanSingle.toPairDNF.eval (G ∪ E_X)) :
    e01 ∈ G ∪ E_X := by
  obtain ⟨t, ht, he⟩ := greedyClean_eval_sound cleanSingle_inv hgood heval
  simp only [List.mem_singleton] at ht
  subst ht
  exact ((PairDNF.eval_singleton _ _ _).mp he).1 (mem_singleton_self e01)

theorem cleanSingle_smallOn {k : ℕ} {G E_X : Finset (Edge 4)}
    (hgood : ∀ b ∈ cleanSingle.batches, b.GoodOn G E_X)
    (hsmall : (⟨{e01}, ∅⟩ : PairTerm 4).toPairDNF.SmallOn k G E_X) :
    cleanSingle.toPairDNF.SmallOn k G E_X := by
  refine greedyClean_smallOn cleanSingle_inv hgood fun t ht => ?_
  simp only [List.mem_singleton] at ht
  subst ht
  exact hsmall

end CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.GreedyClean
