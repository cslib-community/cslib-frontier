/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.GaussianMatchingCover
import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Foundations.Combinatorics.GaussianMatchingCover`

Concrete non-vacuous client witnesses exercising `IsVertexDisjointMatching` (both a valid matching
and a non-disjoint counterexample), `matchedVertices`, `gaussian_matching_cover_sq_dist_ge`, and
`card_ge_exp_of_gaussian_matching_cover` on a 4-point `ℓ₂²` configuration in `ℝ¹`.
-/

-- This test module intentionally exports no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Combinatorics.GaussianMatchingCover

open MeasureTheory ProbabilityTheory Cslib.GaussianMatchingCover
open scoped RealInnerProductSpace

/-- Valid vertex-disjoint matching on `Fin 4` alongside a counterexample sharing a vertex. -/
example :
    IsVertexDisjointMatching ({((0 : Fin 4), (1 : Fin 4)), (2, 3)} : Finset (Fin 4 × Fin 4)) ∧
    ¬ IsVertexDisjointMatching ({((0 : Fin 4), (1 : Fin 4)), (1, 2)} : Finset (Fin 4 × Fin 4)) ∧
    (matchedVertices ({((0 : Fin 4), (1 : Fin 4)), (2, 3)} : Finset (Fin 4 × Fin 4))).card = 4 := by
  refine ⟨?_, ?_, by decide⟩
  · unfold IsVertexDisjointMatching
    decide
  · unfold IsVertexDisjointMatching
    decide

private theorem stdGaussian_fin1_Iic_neg_one_pos :
    0 < (stdGaussian (EuclideanSpace ℝ (Fin 1))).real {z | z 0 ≤ -1} := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have he : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀]
  have hmap := stdGaussian_map_inner_unit he
  have hpre : (fun z : EuclideanSpace ℝ (Fin 1) => ⟪e₀, z⟫) ⁻¹' Set.Iic (-1 : ℝ) =
      {z | z 0 ≤ -1} := by
    ext z
    simp [e₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hmeq : (stdGaussian (EuclideanSpace ℝ (Fin 1))).real {z | z 0 ≤ -1} =
      cdf (gaussianReal 0 1) (-1) := by
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 1) => ⟪e₀, x⟫) :=
      (continuous_const.inner continuous_id).measurable
    rw [cdf_eq_real, ← hmap, map_measureReal_apply hm measurableSet_Iic, hpre]
  rw [hmeq, cdf_gaussianReal_neg one_ne_zero 1]
  have hlt : cdf (gaussianReal 0 1) 1 < cdf (gaussianReal 0 1) 2 :=
    strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
  have hle : cdf (gaussianReal 0 1) 2 ≤ 1 := cdf_le_one (gaussianReal 0 1) 2
  linarith

/-- Concrete non-vacuous instantiation of `gaussian_matching_cover_sq_dist_ge` and
`card_ge_exp_of_gaussian_matching_cover` on `Fin 4` in `ℝ¹`, with `y ∈ {0, 1}` (discrete `ℓ₂²`
metric), `σ = 1`, `Δ = 1`, and `M z = {(0, 1), (2, 3)}` on `{z | z 0 ≤ -1}`. -/
example :
    let M : EuclideanSpace ℝ (Fin 1) → Finset (Fin 4 × Fin 4) :=
      fun z => if z 0 ≤ -1 then {(0, 1), (2, 3)} else ∅
    let η : ℝ := (∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) / 4
    0 < η ∧
    η * Real.sqrt η * (1 : ℝ) ^ 2 / (8 * Real.sqrt (2 * Real.log (Fintype.card (Fin 4)))) ≤ 1 ∧
    Real.exp (η ^ 3 * (1 : ℝ) ^ 4 / (128 * (1 : ℝ) ^ 2)) ≤ (Fintype.card (Fin 4) : ℝ) := by
  intro M η
  let y : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
    fun i => WithLp.toLp 2 (fun _ => if i.val % 2 = 0 then (0 : ℝ) else 1)
  have htri : ∀ i j k : Fin 4, ‖y i - y k‖ ^ 2 ≤ ‖y i - y j‖ ^ 2 + ‖y j - y k‖ ^ 2 := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [y, EuclideanSpace.norm_sq_eq]
  have hdisj : ∀ z, IsVertexDisjointMatching (M z) := fun z => by
    dsimp only [M]
    split_ifs <;>
    · unfold IsVertexDisjointMatching
      decide
  have hS_meas : MeasurableSet {z : EuclideanSpace ℝ (Fin 1) | z 0 ≤ -1} :=
    (isClosed_le (EuclideanSpace.proj 0).continuous continuous_const).measurableSet
  have hmeas : ∀ p : Fin 4 × Fin 4, MeasurableSet {z | p ∈ M z} := fun p => by
    by_cases hp : p ∈ ({(0, 1), (2, 3)} : Finset (Fin 4 × Fin 4))
    · convert hS_meas using 1
      ext z
      simp only [M, Set.mem_ofPred_eq]
      split_ifs with hz <;> simp [hp, hz]
    · convert MeasurableSet.empty using 1
      ext z
      simp only [M, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      split_ifs <;> simp [hp]
  have hproj : ∀ z, ∀ p ∈ M z, (1 : ℝ) ≤ ⟪y p.1 - y p.2, z⟫ := fun z p hp => by
    dsimp only [M] at hp
    split_ifs at hp with hz
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;>
        simp [y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] <;> linarith
    · exact absurd hp (Finset.notMem_empty p)
  have hdist : ∀ z, ∀ p ∈ M z, ‖y p.1 - y p.2‖ ^ 2 ≤ (1 : ℝ) := fun z p hp => by
    dsimp only [M] at hp
    split_ifs at hp with hz
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [y, EuclideanSpace.norm_sq_eq]
    · exact absurd hp (Finset.notMem_empty p)
  have hcard_eq : (fun z => ((M z).card : ℝ)) =
      Set.indicator {z : EuclideanSpace ℝ (Fin 1) | z 0 ≤ -1} (fun _ => (2 : ℝ)) := by
    funext z
    by_cases hz : z 0 ≤ -1 <;> simp [M, hz]
  have hint_val : ∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) =
      2 * (stdGaussian (EuclideanSpace ℝ (Fin 1))).real {z | z 0 ≤ -1} := by
    rw [hcard_eq, integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm]
  have hη0 : 0 < η := by
    dsimp only [η]
    rw [hint_val]
    linarith [stdGaussian_fin1_Iic_neg_one_pos]
  have hcard : η * (Fintype.card (Fin 4) : ℝ) ≤
      ∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) := by
    simp [η]
  exact ⟨hη0,
    gaussian_matching_cover_sq_dist_ge (by decide) y htri zero_lt_one hη0 M hdisj hmeas hproj
      hdist hcard,
    card_ge_exp_of_gaussian_matching_cover (by decide) y htri zero_lt_one hη0 M hdisj hmeas hproj
      hdist hcard⟩

end CslibFrontierTests.Foundations.Combinatorics.GaussianMatchingCover
