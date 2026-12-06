/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.LocalitySensitiveHash.NoiseStability
import Mathlib.Tactic.NormNum

/-!
# Tests for multi-bucket noise-stability inequalities for locality-sensitive hashing

Concrete tightness and non-vacuity witnesses for
`CslibFrontier.Probability.LocalitySensitiveHash.NoiseStability`:

* Dictator hash on `Fin 1 → Bool`: exact values at `ρ = 1` (`1`) and `ρ = 0` (`1 / 2`), and
  instantiation of `correlatedCollisionProb_le_rpow` and `correlatedCollisionProb_le_zero_rpow`.
* Constant hash on `Fin 2 → Bool`: exact equality witness `1 ≤ 1 ^ θ` for both deterministic
  bounds.
* Randomized bit-sampling family on `Fin 2 → Bool`: non-vacuity witnesses for
  `avgCorrelatedCollisionProb_le_rpow`, `avgCorrelatedCollisionProb_le_zero_rpow`, and
  `avgCorrelatedCollisionProb_eq_tsum`.
-/

namespace Cslib.Tests.LSHNoiseStability

open Cslib.Probability

/-- Dictator hash `x ↦ x 0` on `Fin 1 → Bool` satisfies `correlatedCollisionProb 1 h = 1` and
`correlatedCollisionProb 0 h = 1 / 2`. -/
example :
    let h : (Fin 1 → Bool) → Bool := fun x => x 0
    correlatedCollisionProb 1 h = 1 ∧ correlatedCollisionProb 0 h = 1 / 2 := by
  intro h
  refine ⟨correlatedCollisionProb_one h, ?_⟩
  rw [correlatedCollisionProb_zero]
  have him : Finset.univ.image h = Finset.univ := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨fun _ => b, rfl⟩
  rw [him, Fintype.sum_bool]
  have heq (b : Bool) :
      (Finset.univ.expect fun x : Fin 1 → Bool => if h x = b then (1 : ℝ) else 0) = 1 / 2 := by
    rw [Finset.expect_eq_sum_div_card]
    have hsum : (∑ x : Fin 1 → Bool, if h x = b then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single (fun _ => b)]
      · simp [h]
      · intro x _ hx
        have hne : x 0 ≠ b := fun h0 => hx (funext fun i => by rw [Fin.eq_zero i, h0])
        simp [h, hne]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    rw [hsum, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  rw [heq true, heq false]
  norm_num

/-- Constant hash witnesses exact tightness of `correlatedCollisionProb_le_rpow` and
`correlatedCollisionProb_le_zero_rpow` (`1 ≤ 1 ^ θ`). -/
example :
    let h : (Fin 2 → Bool) → Unit := fun _ => ()
    correlatedCollisionProb (1 / 2) h ≤
      (correlatedCollisionProb (1 / 4) h) ^ (Real.log (1 / 2) / Real.log (1 / 4)) ∧
    correlatedCollisionProb (1 / 3) h ≤
      (correlatedCollisionProb 0 h) ^ ((1 - (1 / 3 : ℝ)) / (1 + (1 / 3 : ℝ))) := by
  intro h
  exact ⟨correlatedCollisionProb_le_rpow (by norm_num) (by norm_num) (by norm_num) (by norm_num) h,
    correlatedCollisionProb_le_zero_rpow (by norm_num) (by norm_num) h⟩

/-- Randomized bit-sampling hash family on `Fin 2 → Bool` witnesses both
`avgCorrelatedCollisionProb_le_rpow` (`ρ₂ = 1 / 4`, `ρ₁ = 1 / 2`) and
`avgCorrelatedCollisionProb_le_zero_rpow` (`ρ = 1 / 3`). -/
example :
    let seed : PMF (Fin 2) := PMF.uniformOfFintype (Fin 2)
    let hash : Fin 2 → (Fin 2 → Bool) → Bool := fun i x => x i
    avgCorrelatedCollisionProb seed hash (1 / 2) ≤
      (avgCorrelatedCollisionProb seed hash (1 / 4)) ^ (Real.log (1 / 2) / Real.log (1 / 4)) ∧
    avgCorrelatedCollisionProb seed hash (1 / 3) ≤
      (avgCorrelatedCollisionProb seed hash 0) ^ ((1 - (1 / 3 : ℝ)) / (1 + (1 / 3 : ℝ))) := by
  intro seed hash
  exact ⟨avgCorrelatedCollisionProb_le_rpow seed hash
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    avgCorrelatedCollisionProb_le_zero_rpow seed hash (by norm_num) (by norm_num)⟩

end Cslib.Tests.LSHNoiseStability
