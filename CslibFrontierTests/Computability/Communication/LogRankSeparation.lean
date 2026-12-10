/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.LogRankSeparation

/-!
# Client tests for Kushilevitz–Nisan–Wigderson log-rank separations

Concrete zero and nonzero evaluations of `liftedKushilevitz 1`.
-/

open Cslib Cslib.Communication Cslib.QueryComplexity Cslib.BitString

-- Concrete `t = 1` zero and nonzero evaluations of `liftedKushilevitz 1`.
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
