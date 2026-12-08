/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.PACLearning.AgnosticLowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
# Tests for Agnostic and Realizable PAC Sample Complexity Lower Bounds

Exercises concrete numerical instantiations of the binary realizable and agnostic lower bounds in
`CslibFrontier.MachineLearning.PACLearning.AgnosticLowerBound`.
-/

namespace CslibFrontierTests.MachineLearning.PACLearning.AgnosticLowerBound

open Cslib.MachineLearning.PACLearning
open scoped NNReal

/-- Concrete arithmetic check on `agnostic_combine_dim_log_bound`: at `d = 64`, `ε = 1/4`,
`δ = 1/8`, combining the dimension and confidence bounds yields `m ≥ 2`. -/
example {m : ℕ}
    (hdim : (1 - 4 * (1 / 8 : ℝ)) ^ 2 * (64 : ℝ) / (128 * (1 / 4 : ℝ) ^ 2) ≤ m)
    (hlog : Real.log (1 / (4 * (1 / 8 : ℝ))) / (8 * (1 / 4 : ℝ) ^ 2) ≤ m) :
    2 ≤ m := by
  have h := agnostic_combine_dim_log_bound (d := 64) (m := m) (ε := 1 / 4) (δ := 1 / 8)
    (by norm_num) (by norm_num) hdim hlog
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hsimp : (1 / (4 * (1 / 8 : ℝ))) = 2 := by norm_num
  rw [hsimp] at h
  have hm : (1 : ℝ) < m := by linarith
  have hm' : 1 < m := by exact_mod_cast hm
  omega

/-- Concrete binary realizable combined lower bound on `Fin 16 → Bool`: at `ε = 1/8`, `δ = 1/16`,
`((16 - 1) + 8 log 8) / (64 * (1/8)) = (15 + 24 log 2) / 8 > 3.95`, forcing `4 ≤ m`. -/
example {m : ℕ}
    (hlearn : IsPACLearnerFor m ⟨1 / 8, by norm_num, by norm_num⟩
      ⟨1 / 16, by norm_num, by norm_num⟩ (Set.univ : ConceptClass (Fin 16) Bool)
      (realizableDistributions Set.univ)) :
    4 ≤ m := by
  have hshat : SetShatters (Set.univ : ConceptClass (Fin 16) Bool)
      ↑(Finset.univ : Finset (Fin 16)) := by
    classical
    intro f _
    exact ⟨fun x => decide (x ∈ f), Set.mem_univ _, by ext x; simp⟩
  have h := realizable_sample_complexity_lower_bound hshat (by decide)
    (by norm_num) (by norm_num) subset_rfl hlearn
  have hlog8 : Real.log (1 / (2 * (1 / 16 : ℝ))) = 3 * Real.log 2 := by
    rw [show (1 / (2 * (1 / 16 : ℝ))) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  simp only [Finset.card_univ, Fintype.card_fin, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat] at h
  rw [hlog8] at h
  have hm : (3 : ℝ) < m := by linarith
  have hm' : 3 < m := by exact_mod_cast hm
  omega

/-- Concrete binary agnostic combined lower bound on `Fin 32 → Bool`: at `ε = 1/4`, `δ = 1/16`,
`(32 + 64 log 4) / (1024 * (1/16)) = (32 + 128 log 2) / 64 > 1.88`, forcing `2 ≤ m`. -/
example {m : ℕ}
    (hlearn : IsRPACLearnerFor.{_, _, 0} m ⟨1 / 4, by norm_num, by norm_num⟩
      ⟨1 / 16, by norm_num, by norm_num⟩ (Set.univ : ConceptClass (Fin 32) Bool) Set.univ) :
    2 ≤ m := by
  have hshat : SetShatters (Set.univ : ConceptClass (Fin 32) Bool)
      ↑(Finset.univ : Finset (Fin 32)) := by
    classical
    intro f _
    exact ⟨fun x => decide (x ∈ f), Set.mem_univ _, by ext x; simp⟩
  have h := agnostic_sample_complexity_lower_bound_randomized hshat Finset.univ_nonempty
    (by norm_num) (by norm_num) hlearn
  have hlog4 : Real.log (1 / (4 * (1 / 16 : ℝ))) = 2 * Real.log 2 := by
    rw [show (1 / (4 * (1 / 16 : ℝ))) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  simp only [Finset.card_univ, Fintype.card_fin, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat] at h
  rw [hlog4] at h
  have hm : (1 : ℝ) < m := by linarith
  have hm' : 1 < m := by exact_mod_cast hm
  omega

/-- Concrete binary agnostic confidence lower bound on `Fin 2 → Bool`: at `ε = 1/4`, `δ = 1/16`,
`log 4 / (8 * (1/16)) = 4 log 2 > 2.77`, forcing `3 ≤ m`. -/
example {m : ℕ}
    (hlearn : IsPACLearnerFor m ⟨1 / 4, by norm_num, by norm_num⟩
      ⟨1 / 16, by norm_num, by norm_num⟩ (Set.univ : ConceptClass (Fin 2) Bool) Set.univ) :
    3 ≤ m := by
  have h := agnostic_log_lower_bound (x₀ := (0 : Fin 2))
    (c₀ := fun _ => false) (c₁ := fun _ => true)
    (Set.mem_univ _) (Set.mem_univ _) (by decide) (by norm_num) hlearn
  have hlog4 : Real.log (1 / (4 * (1 / 16 : ℝ))) = 2 * Real.log 2 := by
    rw [show (1 / (4 * (1 / 16 : ℝ))) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
  rw [hlog4] at h
  norm_num at h
  have hm : (2 : ℝ) < m := by linarith
  have hm' : 2 < m := by exact_mod_cast hm
  omega

end CslibFrontierTests.MachineLearning.PACLearning.AgnosticLowerBound
