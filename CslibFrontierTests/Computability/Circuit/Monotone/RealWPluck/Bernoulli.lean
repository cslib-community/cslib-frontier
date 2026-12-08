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

Concrete numerical and boundary checks for `bernoulliProb_subset`, `bernoulliProb_compl`,
`bernoulliProb_eq_productProb`, `bernoulliProb_factor_disjoint`, and `bernoulliProb_mono_param`.
-/

public section

namespace CslibFrontierTests.RealWPluckBernoulli

open Cslib.Circuits.Monotone.RealWPluck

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

/-- Concrete numerical value `2 / 9` for `{0} ⊆ Y ∧ ¬ ({1} ⊆ Y)` on `Fin 2` at `p = 1 / 3` via
`bernoulliProb_factor_disjoint`, plus `bernoulliProb_eq_productProb` evaluating to `1 / 3`. -/
example :
    Cslib.Probability.Spread.productProb (1 / 3 : ℝ)
        {Y : Finset (Fin 2) | ({0} : Finset (Fin 2)) ⊆ Y} = 1 / 3 ∧
      bernoulliProb (1 / 3 : ℝ)
        (fun Y : Finset (Fin 2) =>
          ({0} : Finset (Fin 2)) ⊆ Y ∧
            ∀ A ∈ ({({1} : Finset (Fin 2))} : Finset (Finset (Fin 2))), ¬ A ⊆ Y) = 2 / 9 := by
  constructor
  · rw [← bernoulliProb_eq_productProb, bernoulliProb_subset]
    norm_num
  · rw [bernoulliProb_factor_disjoint (1 / 3 : ℝ) ({0} : Finset (Fin 2))
      {({1} : Finset (Fin 2))} (by simp)]
    have hev : (fun Y : Finset (Fin 2) =>
        ∀ A ∈ ({({1} : Finset (Fin 2))} : Finset (Finset (Fin 2))), ¬ A ⊆ Y) =
        (fun Y : Finset (Fin 2) => ¬ ({1} : Finset (Fin 2)) ⊆ Y) := by
      funext Y
      simp
    rw [hev, bernoulliProb_compl, bernoulliProb_subset]
    norm_num

/-- Concrete boundary witness for `bernoulliProb_mono_param` on the upward-closed nonempty-set
event on `Fin 2` (`7 / 16 ≤ 3 / 4` between `p = 1 / 4` and `p = 1 / 2`). -/
example :
    bernoulliProb (1 / 4 : ℝ) (fun Y : Finset (Fin 2) => Y.Nonempty) ≤
      bernoulliProb (1 / 2 : ℝ) (fun Y : Finset (Fin 2) => Y.Nonempty) ∧
    bernoulliProb (1 / 2 : ℝ) (fun Y : Finset (Fin 2) => Y.Nonempty) = 3 / 4 := by
  refine ⟨bernoulliProb_mono_param (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ hAB hA => hA.mono hAB), ?_⟩
  have hne : (fun Y : Finset (Fin 2) => Y.Nonempty) = fun Y => ¬ Y = ∅ := by
    funext Y
    exact propext Finset.ne_empty_iff_nonempty.symm
  rw [hne, bernoulliProb_compl]
  have h0 : bernoulliProb (1 / 2 : ℝ) (fun Y : Finset (Fin 2) => Y = ∅) = 1 / 4 := by
    unfold bernoulliProb bernoulliWeight
    rw [Finset.sum_eq_single (∅ : Finset (Fin 2))]
    · norm_num
    · intro Y _ hY
      simp [hY]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h0]
  norm_num

end CslibFrontierTests.RealWPluckBernoulli
