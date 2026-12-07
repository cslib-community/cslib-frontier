/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Quantum.JordanProjectors
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Client Witnesses for `JordanProjectors`

Concrete tests for `transitionBits` and a non-commuting rank-1 `ProjectorPair` on `ℂ²`
(`P0 = |0⟩⟨0|`, `P1 = |+⟩⟨+|`, eigenvalue `1 / 2`) confirming non-vacuity of `ProjectorPair`,
`acceptOp`, `altChain`, `norm_sq_altChain_eigenvec`, and `exists_spectral_altChain_mixture`.
-/

namespace CslibFrontierTests.Foundations.Quantum.JordanProjectors

open Cslib.Quantum
open scoped InnerProductSpace

/-- Concrete check of `transitionBits` evaluation and bijectivity at `T = 2`. -/
example :
    transitionBits ![true, false] = ![true, false] ∧
      transitionBits ![false, false] = ![false, true] ∧
      Function.Bijective (transitionBits (T := 2)) :=
  ⟨by decide, by decide, transitionBits_bijective 2⟩

/-- Non-vacuous `ProjectorPair` witness on `ℂ²`: `P0 = |0⟩⟨0|` and `P1 = |+⟩⟨+|` do not commute,
`|0⟩` is a unit eigenstate of `acceptOp` with eigenvalue `1 / 2`, the `T = 2` alternating chain
outcome `![true, false]` has squared norm `1 / 4`, and `exists_spectral_altChain_mixture` yields
a spectral Bernoulli mixture on `|0⟩`. -/
example :
    ∃ (π : ProjectorPair (EuclideanSpace ℂ (Fin 2))) (ket0 : EuclideanSpace ℂ (Fin 2)),
      π.P0 * π.P1 ≠ π.P1 * π.P0 ∧
      ‖π.altChain ![true, false] ket0‖ ^ 2 = (1 / 4 : ℝ) ∧
      ∃ (d : ℕ) (ψ : Fin d → EuclideanSpace ℂ (Fin 2)) (p : Fin d → ℝ),
        (∀ k, 0 ≤ p k ∧ p k ≤ 1) ∧
        (∑ k, ‖⟪ψ k, ket0⟫_ℂ‖ ^ 2 = ‖ket0‖ ^ 2) ∧
        (∑ k, ‖⟪ψ k, ket0⟫_ℂ‖ ^ 2 * p k = ‖π.P1 ket0‖ ^ 2) ∧
        ∀ {T : ℕ} (a : Fin T → Bool),
          ‖π.altChain a ket0‖ ^ 2 =
            ∑ k, ‖⟪ψ k, ket0⟫_ℂ‖ ^ 2 *
              (p k ^ (Finset.univ.filter fun t => transitionBits a t = true).card *
                (1 - p k) ^ (Finset.univ.filter fun t => transitionBits a t = false).card) := by
  let proj0CLM : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => WithLp.toLp 2 ![v 0, 0]
        map_add' := fun u v => by
          ext i
          fin_cases i <;> simp
        map_smul' := fun c v => by
          ext i
          fin_cases i <;> simp }
  let projPlusCLM : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => WithLp.toLp 2 ![(v 0 + v 1) / 2, (v 0 + v 1) / 2]
        map_add' := fun u v => by
          ext i
          fin_cases i <;> simp <;> ring
        map_smul' := fun c v => by
          ext i
          fin_cases i <;> simp <;> ring }
  let π : ProjectorPair (EuclideanSpace ℂ (Fin 2)) :=
    { P0 := proj0CLM, P1 := projPlusCLM
      isIdemp_P0 := by
        ext v i
        fin_cases i <;> simp [proj0CLM]
      isSelfAdjoint_P0 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v => by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, proj0CLM]
      isIdemp_P1 := by
        ext v i
        fin_cases i <;> simp [projPlusCLM]
      isSelfAdjoint_P1 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v => by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, projPlusCLM,
          map_ofNat]
        ring }
  let ket0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hP0 : π.P0 ket0 = ket0 := by
    ext i
    fin_cases i <;> simp [π, proj0CLM, ket0]
  have hQ : π.acceptOp ket0 = ((1 / 2 : ℝ) : ℂ) • ket0 := by
    ext i
    fin_cases i <;> simp [ProjectorPair.acceptOp, π, proj0CLM, projPlusCLM, ket0]
  have hnorm : ‖ket0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [ket0, Fin.sum_univ_two]
  have hnoncomm : π.P0 * π.P1 ≠ π.P1 * π.P0 := fun h => by
    have h1 := congrArg (fun f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) =>
      (f ket0) 1) h
    simp [π, proj0CLM, projPlusCLM, ket0] at h1
  have halt : ‖π.altChain ![true, false] ket0‖ ^ 2 = (1 / 4 : ℝ) := by
    have h := π.norm_sq_altChain_eigenvec hnorm hP0 hQ ![true, false]
    rw [show (Finset.univ.filter fun t : Fin 2 => transitionBits ![true, false] t = true).card = 1
        by decide,
      show (Finset.univ.filter fun t : Fin 2 => transitionBits ![true, false] t = false).card = 1
        by decide] at h
    norm_num at h
    exact h
  obtain ⟨d, ψ, p, -, -, -, hpIcc, hmix⟩ := π.exists_spectral_altChain_mixture
  obtain ⟨hsum1, hsumP1, haltMix⟩ := hmix ket0 hP0
  exact ⟨π, ket0, hnoncomm, halt, d, ψ, p, hpIcc, hsum1, hsumP1, haltMix⟩

end CslibFrontierTests.Foundations.Quantum.JordanProjectors
