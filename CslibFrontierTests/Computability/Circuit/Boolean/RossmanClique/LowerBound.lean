/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.LowerBound
import Mathlib.Tactic.NormNum

/-!
# Tests for Rossman (2008) `k`-clique `AC⁰` lower bound (`RossmanClique.LowerBound`)

Concrete witnesses exercising `cliqueTwoCircuit`, `clique_two_depth_one_size_one`,
`rossman_avg_distinguish_le`, and `clique_size_lower_bound`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.LowerBound

open Finset Filter Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset Cslib.Circuits
  Cslib.Circuits.Boolean Cslib.Circuits.Boolean.RossmanClique

theorem cliqueTwoCircuit_three_spec :
    (cliqueTwoCircuit 3).size = 1 ∧
      (cliqueTwoCircuit 3).depthWith Unbounded.andOrCost = 1 ∧
      (cliqueTwoCircuit 3).Computes Unbounded.interpretation (single (clique 3 2)) :=
  clique_two_depth_one_size_one 3

theorem cliqueTwoCircuit_eval_planted_edge :
    (cliqueTwoCircuit 3).eval Unbounded.interpretation
      (toBitString (plantClique (∅ : Finset (Edge 3)) ({0, 1} : Finset (Fin 3)))) 0 = true := by
  have h := congrFun ((clique_two_depth_one_size_one 3).2.2
    (toBitString (plantClique (∅ : Finset (Edge 3)) ({0, 1} : Finset (Fin 3))))) 0
  rw [h, single_apply]
  exact clique_toBitString_plantClique ∅ (by decide : ({0, 1} : Finset (Fin 3)).card = 2)

theorem cliqueTwoCircuit_eval_empty :
    (cliqueTwoCircuit 3).eval Unbounded.interpretation
      (toBitString (∅ : Finset (Edge 3))) 0 = false := by
  have h := congrFun ((clique_two_depth_one_size_one 3).2.2
    (toBitString (∅ : Finset (Edge 3)))) 0
  rw [h, single_apply, Bool.eq_false_iff]
  intro ht
  obtain ⟨X, hX, hsub⟩ := (clique_toBitString_iff (∅ : Finset (Edge 3))).mp ht
  have hce : (cliqueEdges X).card = 1 := by
    rw [card_cliqueEdges, (mem_powersetCard.mp hX).2]; decide
  have hle := card_le_card hsub
  simp only [card_empty, hce] at hle
  omega

theorem triangle_avg_indistinguish_depth2 :
    ∀ᶠ n in Filter.atTop,
      ∀ C : Circuit Unbounded.signature (edgeCount n) 1,
        C.depthWith Unbounded.andOrCost ≤ 2 →
        (C.size : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) →
        |bernProb (univ : Finset (Edge n)) ((n : ℝ) ^ (-cliqueAlpha 3))
            (fun G => C.eval Unbounded.interpretation (toBitString G) 0 = true) -
          bernExpect (univ : Finset (Edge n)) ((n : ℝ) ^ (-cliqueAlpha 3))
            (fun G => sliceProb (univ : Finset (Fin n)) 3
              (fun X => C.eval Unbounded.interpretation
                (toBitString (plantClique G X)) 0 = true))| ≤ 1 / 4 := by
  have h := rossman_avg_distinguish_le (k := 3) (d := 2) (η := 1 / 4) (ε := 1 / 4)
    (by decide) (by norm_num) (by norm_num)
  have hexp : (((3 : ℕ) : ℝ) + 1) / 4 - 1 / 4 = (3 / 4 : ℝ) := by norm_num
  simpa only [hexp] using h

theorem eight_clique_superquadratic_depth3 :
    ∀ᶠ n in Filter.atTop,
      ∀ C : Circuit Unbounded.signature (edgeCount n) 1,
        C.Computes Unbounded.interpretation (single (clique n 8)) →
        C.depth ≤ 3 →
        (n : ℝ) ^ (17 / 8 : ℝ) < (C.size : ℝ) := by
  have h := clique_size_lower_bound (k := 8) (d := 3) (η := 1 / 8) (by decide) (by norm_num)
  filter_upwards [h] with n hn C hC hd
  have hexp : (((8 : ℕ) : ℝ) + 1) / 4 - 1 / 8 = (17 / 8 : ℝ) := by norm_num
  simpa only [hexp] using hn C hC ((C.depthWith_le_depth Unbounded.andOrCost_le_one).trans hd)

end CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.LowerBound
