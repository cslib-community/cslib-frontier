/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Bernoulli
import Mathlib.Tactic.NormNum

/-!
# Tests for `RealWPluck.Bernoulli`

Concrete checks for `prodWeight`, `sum_prodWeight`, `sum_prodWeight_biUnion`,
`bernoulliProb_eq_productProb`, `bernoulliProb_subset`, `bernoulliProb_compl`,
`bernoulliProb_factor_disjoint`, and `bernoulliProb_mono_param`.
-/

public section

namespace CslibFrontierTests.RealWPluckBernoulli

open Cslib.Circuits.Monotone.RealWPluck

/-- `prodWeight` and `sum_prodWeight` on `Fin 1` and `Fin 2`. -/
example :
    prodWeight (1 / 2 : ℝ) (fun _ : Fin 2 => ({0} : Finset (Fin 1))) = 1 / 4 ∧
      (∑ W : Fin 2 → Finset (Fin 1), prodWeight (1 / 3 : ℝ) W) = 1 := by
  refine ⟨?_, sum_prodWeight (1 / 3 : ℝ) 2⟩
  unfold prodWeight bernoulliWeight
  norm_num [Fin.prod_univ_two]

/-- Cylinder and complement probabilities on `Fin 2` at `p = 1 / 2`. -/
example :
    bernoulliProb (1 / 2 : ℝ) (fun Y : Finset (Fin 2) => ({0} : Finset (Fin 2)) ⊆ Y) = 1 / 2 ∧
      bernoulliProb (1 / 2 : ℝ)
        (fun Y : Finset (Fin 2) => ¬ ({0} : Finset (Fin 2)) ⊆ Y) = 1 / 2 := by
  have hsub :
      bernoulliProb (1 / 2 : ℝ) (fun Y : Finset (Fin 2) => ({0} : Finset (Fin 2)) ⊆ Y) = 1 / 2 := by
    rw [bernoulliProb_subset]
    norm_num
  refine ⟨hsub, ?_⟩
  rw [bernoulliProb_compl, hsub]
  norm_num

/-- Bridge to `Cslib.Probability.Spread.productProb` and disjoint-support factorization on
`Fin 2`. -/
example :
    bernoulliProb (1 / 3 : ℝ) (fun Y : Finset (Fin 2) => ({0} : Finset (Fin 2)) ⊆ Y) =
      Cslib.Probability.Spread.productProb (1 / 3 : ℝ)
        {Y : Finset (Fin 2) | ({0} : Finset (Fin 2)) ⊆ Y} ∧
      bernoulliProb (1 / 3 : ℝ)
        (fun Y : Finset (Fin 2) =>
          ({0} : Finset (Fin 2)) ⊆ Y ∧
            ∀ A ∈ ({({1} : Finset (Fin 2))} : Finset (Finset (Fin 2))), ¬ A ⊆ Y) =
        (1 / 3 : ℝ) *
          bernoulliProb (1 / 3 : ℝ)
            (fun Y : Finset (Fin 2) =>
              ∀ A ∈ ({({1} : Finset (Fin 2))} : Finset (Finset (Fin 2))), ¬ A ⊆ Y) := by
  refine ⟨bernoulliProb_eq_productProb _ _, ?_⟩
  have h := bernoulliProb_factor_disjoint (1 / 3 : ℝ) ({0} : Finset (Fin 2))
    {({1} : Finset (Fin 2))} (by simp)
  simpa using h

/-- `sum_prodWeight_biUnion` and `bernoulliProb_mono_param` on a concrete upward-closed event. -/
example :
    (∑ W : Fin 2 → Finset (Fin 1), prodWeight (1 / 2 : ℝ) W *
        (if (0 : Fin 1) ∈ Finset.univ.biUnion W then (1 : ℝ) else 0)) =
      (∑ Y : Finset (Fin 1), bernoulliWeight (3 / 4 : ℝ) Y *
        (if (0 : Fin 1) ∈ Y then (1 : ℝ) else 0)) ∧
      bernoulliProb (1 / 4 : ℝ) (fun Y : Finset (Fin 1) => ({0} : Finset (Fin 1)) ⊆ Y) ≤
        bernoulliProb (1 / 2 : ℝ) (fun Y : Finset (Fin 1) => ({0} : Finset (Fin 1)) ⊆ Y) := by
  refine ⟨?_, bernoulliProb_mono_param (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ hAB hA => hA.trans hAB)⟩
  have h := sum_prodWeight_biUnion (1 / 2 : ℝ) 2
    (fun Y : Finset (Fin 1) => if (0 : Fin 1) ∈ Y then (1 : ℝ) else 0)
  have hrate : (1 : ℝ) - (1 - 1 / 2) ^ 2 = 3 / 4 := by norm_num
  rwa [hrate] at h

/-- Bridge to `Cslib.BitString.bernoulliAverage` and constant-event probabilities on `Fin 2`. -/
example :
    bernoulliExpect (1 / 3 : ℝ) (fun Y : Finset (Fin 2) => (Y.card : ℝ)) =
        Cslib.BitString.bernoulliAverage (1 / 3 : ℝ)
          (fun x : Fin 2 → Bool => ((Finset.univ.filter fun u => x u = true).card : ℝ)) ∧
      bernoulliProb (1 / 3 : ℝ) (fun _ : Finset (Fin 2) => True) = 1 ∧
      bernoulliProb (1 / 3 : ℝ) (fun _ : Finset (Fin 2) => False) = 0 :=
  ⟨bernoulliExpect_eq_bernoulliAverage _ _, bernoulliProb_true _, bernoulliProb_false _⟩

end CslibFrontierTests.RealWPluckBernoulli
