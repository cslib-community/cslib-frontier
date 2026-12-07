/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.LogRankSeparation
import CslibFrontier.Computability.QueryComplexity.DegreeSeparation

/-!
# Client tests for Kushilevitz–Nisan–Wigderson degree and log-rank separations

Concrete instantiations of the Kushilevitz hemi-icosahedron query-vs-degree separation, the lifted
rank/communication bounds, the `8 / 5` and `α < log₃ 6` log-rank separations, and the refutation
of a linear log-rank bound.
-/

open Cslib Cslib.Communication Cslib.QueryComplexity Cslib.BitString

-- Concrete query-vs-degree witnesses at `t = 1` and `t = 2`.
example : DecisionTree.complexity (kushilevitzIter 1) = 6 := complexity_kushilevitzIter 1
example : DecisionTree.complexity (kushilevitzIter 2) = 36 := complexity_kushilevitzIter 2
example : QueryComplexity.degree kushilevitz6 = 3 := degree_kushilevitz6
example : QueryComplexity.degree (kushilevitzIter 1) = 3 := degree_kushilevitzIter 1
example : QueryComplexity.degree (kushilevitzIter 2) = 9 := degree_kushilevitzIter 2

-- Concrete `t = 1` lifted communication vs. rank witnesses and zero / nonzero evaluations.
example : liftedKushilevitz 1 (fun _ _ => false) (fun _ _ => false) = false := by
  rw [liftedKushilevitz]
  convert kushilevitzIter_false 1 using 2
  funext _
  exact Finset.sum_eq_zero fun _ _ => rfl
example :
    let x : Fin (6 ^ 1) → BitString (6144 * 1) := fun i j => decide (i = 0 ∧ j = 0)
    liftedKushilevitz 1 x x = true := by
  intro x
  have hdot : (fun i => x i ⬝ᵥ x i) = Function.update (fun _ => false) 0 true := by
    funext i
    by_cases hi : i = 0
    · subst hi
      simp only [Function.update_self, dotProduct]
      rw [Finset.sum_eq_single (0 : Fin (6144 * 1))]
      · simp only [x, and_self, decide_true]
        decide
      · intro j _ hj
        simp only [x, hj, and_false, decide_false]
        decide
      · intro h
        exact absurd (Finset.mem_univ _) h
    · simp only [Function.update_of_ne hi, dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [x, hi, false_and, decide_false]
      decide
  rw [liftedKushilevitz, hdot, kushilevitzIter_update_true]
example : ((48 : ℕ) : ℕ∞) ≤ Protocol.ecomplexityFun (liftedKushilevitz 1) :=
  ecomplexityFun_liftedKushilevitz_ge le_rfl
example : (communicationMatrix ℝ (liftedKushilevitz 1)).rank ≤ 2 ^ (6148 * 1 * 3 ^ 1) :=
  rank_liftedKushilevitz_le le_rfl

-- Concrete instantiation of the `8 / 5` separation at `C = 100`.
example : ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (F : X → Y → Bool),
    ∀ p : Protocol X Y Bool, p.run = F →
      100 * (Nat.log 2 (communicationMatrix ℝ F).rank + 1) ^ 8 < p.depth ^ 5 :=
  exists_logRank_separation_eight_fifths 100

-- Concrete refutation of a linear log-rank bound at constant `c = 10`.
example : ¬ ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    Protocol.ecomplexity (fun x y b => f x y = b) Set.univ Set.univ ≤
      ((10 * (Nat.log 2 (communicationMatrix ℝ f).rank + 1) : ℕ) : ℕ∞) :=
  fun h => not_linear_logRank_bound ⟨10, h⟩
