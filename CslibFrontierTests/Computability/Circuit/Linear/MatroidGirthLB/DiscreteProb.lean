/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.DiscreteProb
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Tests for Finite Discrete Probability Micro-Library and Decidable Bridges

Concrete witness checks for `CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.DiscreteProb`
under a strict `module` import.
-/

namespace CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB.DiscreteProb

open Cslib.Circuits.Linear.MatroidGirthLB

/-- `hammingWeight_eq_card_filter`, `hammingWeight_pos_of_ne_zero`, and `matrixNNZ_eq_card_filter`
evaluate on concrete `ZMod 2` instances. -/
example :
    hammingWeight (![1, 0, 1] : Fin 3 → ZMod 2) = 2 ∧
      1 ≤ hammingWeight (![1, 0, 1] : Fin 3 → ZMod 2) ∧
      matrixNNZ (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 2 := by
  have hne : (![1, 0, 1] : Fin 3 → ZMod 2) ≠ 0 := by decide
  refine ⟨?_, hammingWeight_pos_of_ne_zero hne, ?_⟩
  · rw [hammingWeight_eq_card_filter]; decide
  · rw [matrixNNZ_eq_card_filter]; decide

/-- `FinDist.dirac`, `FinDist.uniform`, `FinDist.prob_exists_finset_le`, `FinDist.markov_le`, and
`FinDist.markov_strict_lt_quarter` hold on concrete finite distributions. -/
example :
    (FinDist.dirac (0 : Fin 2)).expect (fun i => (i : ℝ)) = 0 ∧
      (FinDist.uniform (Fin 2)).prob (fun i => i = 0) = 1 / 2 ∧
      (FinDist.uniform (Fin 2)).prob (fun i => ∃ j ∈ ({0} : Finset (Fin 2)), i = j) ≤
        ∑ j ∈ ({0} : Finset (Fin 2)), (FinDist.uniform (Fin 2)).prob (fun i => i = j) ∧
      (FinDist.uniform (Fin 2)).prob (fun i => (1 : ℝ) ≤ (i : ℝ)) ≤
        (FinDist.uniform (Fin 2)).expect (fun i => (i : ℝ)) / 1 ∧
      (FinDist.uniform (Fin 2)).prob (fun i =>
        4 * (FinDist.uniform (Fin 2)).expect (fun j => (j : ℝ)) < (i : ℝ)) < 1 / 4 := by
  refine ⟨?_, ?_,
    (FinDist.uniform (Fin 2)).prob_exists_finset_le {0} (fun j i => i = j), ?_, ?_⟩
  · rw [FinDist.dirac_expect (0 : Fin 2) (fun i : Fin 2 => (i : ℝ))]
    norm_num
  · have hcard2 : (Finset.univ.filter (fun i : Fin 2 => i = 0)).card = 1 := by decide
    rw [FinDist.uniform_prob, hcard2]
    norm_num
  · exact (FinDist.uniform (Fin 2)).markov_le (fun i => Nat.cast_nonneg _) one_pos
  · apply (FinDist.uniform (Fin 2)).markov_strict_lt_quarter (fun i => Nat.cast_nonneg _)
    unfold FinDist.expect FinDist.uniform
    norm_num [Fin.sum_univ_two]

/-- `FinDist.prod_prob_le_of_good`, `FinDist.pi_prob_le_of_update`, and `sym_half_exists_good`
apply to concrete product spaces. -/
example :
    ((FinDist.uniform Bool).prod (FinDist.uniform Bool)).prob (fun p => p.1 = true ∧ p.2 = true) ≤
        (FinDist.uniform Bool).prob (fun a => a ≠ true) + 1 / 2 ∧
      (FinDist.pi (fun _ : Fin 2 => FinDist.uniform Bool)).prob (fun f => f 0 = true) ≤ 1 / 2 ∧
      ∃ _ : Unit × Unit, 1 ≤ matroidGirth (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) ∧
        1 ≤ matroidCogirth (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) ∧
        (1 : ℝ) ≤ 4 * ((FinDist.dirac ()).prod (FinDist.dirac ())).expect (fun _ => (1 : ℝ)) := by
  have hcard : (Finset.univ.filter (fun b : Bool => b = true)).card = 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · refine (FinDist.uniform Bool).prod_prob_le_of_good (FinDist.uniform Bool)
      (fun a => a = true) (fun p => p.1 = true ∧ p.2 = true) (by norm_num) fun a _ => ?_
    have hle : (FinDist.uniform Bool).prob (fun b => a = true ∧ b = true) ≤
        (FinDist.uniform Bool).prob (fun b => b = true) :=
      (FinDist.uniform Bool).prob_mono fun _ hb => hb.2
    refine le_trans hle ?_
    rw [FinDist.uniform_prob, hcard]
    norm_num
  · refine FinDist.pi_prob_le_of_update (fun _ : Fin 2 => FinDist.uniform Bool) 0 _ fun f => ?_
    have hcongr : (FinDist.uniform Bool).prob (fun x => Function.update f 0 x 0 = true) =
        (FinDist.uniform Bool).prob (fun x => x = true) :=
      (FinDist.uniform Bool).prob_congr fun x => by simp only [Function.update_self]
    rw [hcongr, FinDist.uniform_prob, hcard]
    norm_num
  · have hg : 1 ≤ matroidGirth (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) := by
      obtain ⟨x, hx, hgx⟩ := matroidGirth_mem_of_pos (m := 1) (n := 1) (F := ZMod 2) le_rfl 1
      have hwx := hammingWeight_pos_of_ne_zero hx
      omega
    have hres := sym_half_exists_good (d_eff := 1) (FinDist.dirac ())
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))) (fun _ => 1)
      (fun _ => by simp only [Matrix.transpose_one]) ?_ ?_
    · obtain ⟨ω, h1, h2, h3⟩ := hres
      norm_num at h3
      exact ⟨ω, h1, h2, h3⟩
    · have hfalse : (fun _ : Unit × Unit =>
          matroidGirth (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) < 1) = (fun _ => False) := by
        funext _
        exact propext ⟨fun h => by omega, False.elim⟩
      rw [hfalse, FinDist.prob_false]
      norm_num
    · rw [FinDist.expect_const]
      norm_num

end CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB.DiscreteProb
