/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.QueryComplexity.Quantum.AveragePermutationInversion

/-!
# Ordinary-Import Tests for Average-Case Quantum Permutation Inversion

Exercises the overlapping-subset and zero-query tightness of `sq_sub_avgMeasureProb_permInv_le`,
`avgCorrect_permInv_bound`, and `avgSucc_permInversion_bound`, and concrete query lower bounds on
even and odd domain sizes (including `avgPermInversion_lower_bound` and
`avgPermInversion_measureOut_lower_bound`).
-/

open Cslib.Quantum Finset

namespace CslibFrontierTests.QuantumAveragePermutationInversion

/-- On overlapping equal-size subsets `{0, 1}` and `{1, 2}` of `Fin 3`, a `0`-query quantum
algorithm has identical average acceptance probabilities on both subsets. -/
example (step : Fin 3 → (EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3)))
    (U : ℕ → ValueState (Fin 3) (Fin 3) Unit →ₗᵢ[ℂ] ValueState (Fin 3) (Fin 3) Unit)
    {ψ₀ : ValueState (Fin 3) (Fin 3) Unit} (hψ₀ : ‖ψ₀‖ = 1)
    (S : Finset (Fin 3 × Fin 3 × Unit)) :
    (∑ π ∈ permInvLeft ({0, 1} : Finset (Fin 3)) 0, measureProb (runValue step U ψ₀ ⇑π 0) S) /
        (#(permInvLeft ({0, 1} : Finset (Fin 3)) 0) : ℝ) =
      (∑ σ ∈ permInvRight ({1, 2} : Finset (Fin 3)) 0, measureProb (runValue step U ψ₀ ⇑σ 0) S) /
        (#(permInvRight ({1, 2} : Finset (Fin 3)) 0) : ℝ) := by
  have h := sq_sub_avgMeasureProb_permInv_le step U hψ₀ 0 S
    (I₀ := {0, 1}) (I₁ := {1, 2}) (by decide) (by decide) 0
  simp only [CharP.cast_eq_zero, mul_zero, zero_div] at h
  nlinarith [sq_nonneg
    ((∑ π ∈ permInvLeft ({0, 1} : Finset (Fin 3)) 0, measureProb (runValue step U ψ₀ ⇑π 0) S) /
        (#(permInvLeft ({0, 1} : Finset (Fin 3)) 0) : ℝ) -
      (∑ σ ∈ permInvRight ({1, 2} : Finset (Fin 3)) 0, measureProb (runValue step U ψ₀ ⇑σ 0) S) /
        (#(permInvRight ({1, 2} : Finset (Fin 3)) 0) : ℝ))]

/-- At `T = 0` queries on any balanced partition of `Fin 4`, the uniform average prediction accuracy
is forced to equal `1 / 2` exactly. -/
example (step : Fin 4 → (EuclideanSpace ℂ (Fin 4) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 4)))
    (U : ℕ → ValueState (Fin 4) (Fin 4) Unit →ₗᵢ[ℂ] ValueState (Fin 4) (Fin 4) Unit)
    {ψ₀ : ValueState (Fin 4) (Fin 4) Unit} (hψ₀ : ‖ψ₀‖ = 1)
    (S : Finset (Fin 4 × Fin 4 × Unit)) :
    (∑ π : Equiv.Perm (Fin 4),
        if π.symm 0 ∈ ({0, 1} : Finset (Fin 4)) then measureProb (runValue step U ψ₀ ⇑π 0) S
        else 1 - measureProb (runValue step U ψ₀ ⇑π 0) S) /
      (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) = 1 / 2 := by
  have h := avgCorrect_permInv_bound step U hψ₀ 0 S
    (I₀ := {0, 1}) (I₁ := {2, 3}) (by decide) (by decide) (by decide) 0
  simp only [CharP.cast_eq_zero, mul_zero, zero_div] at h
  nlinarith [sq_nonneg (2 * ((∑ π : Equiv.Perm (Fin 4),
    if π.symm 0 ∈ ({0, 1} : Finset (Fin 4)) then measureProb (runValue step U ψ₀ ⇑π 0) S
    else 1 - measureProb (runValue step U ψ₀ ⇑π 0) S) /
    (Fintype.card (Equiv.Perm (Fin 4)) : ℝ)) - 1)]

/-- At `T = 0` queries on an odd-sized domain `Fin 3`, no quantum algorithm achieves uniform average
inversion probability strictly exceeding `1 / 2`. -/
example (step : Fin 3 → (EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3)))
    (U : ℕ → ValueState (Fin 3) (Fin 3) Unit →ₗᵢ[ℂ] ValueState (Fin 3) (Fin 3) Unit)
    {ψ₀ : ValueState (Fin 3) (Fin 3) Unit} (hψ₀ : ‖ψ₀‖ = 1)
    (out : (Fin 3 × Fin 3 × Unit) → Fin 3) :
    (∑ π : Equiv.Perm (Fin 3),
        measureProb (runValue step U ψ₀ ⇑π 0) (univ.filter fun x => out x = π.symm 0)) /
      (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) ≤ 1 / 2 := by
  by_contra hgt
  push Not at hgt
  have h := avgSucc_permInversion_bound step U hψ₀ 0 out 0 hgt.le
  have hcard : Fintype.card (Fin 3) / 2 = 1 := by decide
  simp only [hcard, Nat.cast_one, Real.sqrt_one, mul_one, CharP.cast_eq_zero, mul_zero] at h
  nlinarith [sq_pos_of_pos (by linarith : 0 < 2 * ((∑ π : Equiv.Perm (Fin 3),
    measureProb (runValue step U ψ₀ ⇑π 0) (univ.filter fun x => out x = π.symm 0)) /
    (Fintype.card (Equiv.Perm (Fin 3)) : ℝ)) - 1)]

/-- Explicit average-case query lower bound on an odd-sized domain (`n = 38889`): achieving average
inversion probability at least `2 / 3` over a uniformly random permutation of `Fin 38889` requires
at least `4` quantum value queries (`3888 * 3 ^ 2 = 34992 < 38889`). -/
example (step : Fin 38889 → (EuclideanSpace ℂ (Fin 38889) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 38889)))
    (U : ℕ → ValueState (Fin 38889) (Fin 38889) Unit →ₗᵢ[ℂ]
      ValueState (Fin 38889) (Fin 38889) Unit)
    {ψ₀ : ValueState (Fin 38889) (Fin 38889) Unit} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : (Fin 38889 × Fin 38889 × Unit) → Fin 38889)
    (havg : (2 / 3 : ℝ) ≤
      (∑ π : Equiv.Perm (Fin 38889),
        measureProb (runValue step U ψ₀ ⇑π T) (univ.filter fun x => out x = π.symm 0)) /
        (Fintype.card (Equiv.Perm (Fin 38889)) : ℝ)) :
    4 ≤ T := by
  have h := avgPermInversion_lower_bound (by simp) step U hψ₀ T out 0 havg
  rw [Fintype.card_fin] at h
  nlinarith

/-- `measureOut` form gives `1 ≤ T` for any finite type `ι` with `2 ≤ |ι|`. -/
example {ι V W : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (hcard : 2 ≤ Fintype.card ι)
    (step : ι → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : (ι × V × W) → ι) (target : ι)
    (havg : (2 / 3 : ℝ) ≤
      (∑ π : Equiv.Perm ι,
        (measureOut (runValue step U ψ₀ ⇑π T) (by rw [norm_runValue, hψ₀]) out
          (π.symm target)).toReal) / (Fintype.card (Equiv.Perm ι) : ℝ)) :
    1 ≤ T := by
  have h := avgPermInversion_measureOut_lower_bound hcard step U hψ₀ T out target havg
  nlinarith

end CslibFrontierTests.QuantumAveragePermutationInversion
