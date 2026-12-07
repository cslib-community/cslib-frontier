/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.Separability.TilesUPB
import Mathlib.Tactic.NormNum

/-!
# Client Witnesses for `TilesUPB`

Concrete witnesses exercising `IsSeparable`, `IsPPT`, `tilesUPBVec`, `tilesUPBProj`,
`tilesUPB_unextendible`, and the bound-entangled PPT state `tilesUPBState`.
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.Separability.TilesUPB

open Cslib.Quantum Matrix

/-- Concrete product state `|0 ⊗ 0⟩⟨0 ⊗ 0|` is separable and has overlap `< 6560 / 6561`. -/
example :
    let u : EuclideanSpace ℂ (Fin 3) := ket 0
    let ρ := pureState (prodState u u)
    IsSeparable ρ ∧ IsDensityMatrix ρ ∧ (tilesUPBProj * ρ).trace.re < 6560 / 6561 := by
  intro u ρ
  have hu : ‖u‖ = 1 := norm_ket (0 : Fin 3)
  exact ⟨isSeparable_pureState_prodState hu hu,
    isDensityMatrix_pureState (by rw [norm_prodState, hu, mul_one]),
    tilesUPBProj_prodState_lt u u hu hu⟩

/-- Equal mixture of `|0 ⊗ 0⟩⟨0 ⊗ 0|` and `|2 ⊗ 2⟩⟨2 ⊗ 2|` is separable with bound `≤ 6560/6561`. -/
example :
    let ρ := (1 / 2 : ℂ) • pureState (prodState (ket (0 : Fin 3)) (ket (0 : Fin 3))) +
      (1 / 2 : ℂ) • pureState (prodState (ket (2 : Fin 3)) (ket (2 : Fin 3)))
    IsSeparable ρ ∧ (tilesUPBProj * ρ).trace.re ≤ 6560 / 6561 := by
  intro ρ
  have hsep : IsSeparable ρ := by
    refine ⟨2, fun _ => 1 / 2, fun i => if i = 0 then ket 0 else ket 2,
      fun i => if i = 0 then ket 0 else ket 2, fun _ => by norm_num, ?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_two]; norm_num
    · intro i; fin_cases i <;> exact norm_ket _
    · intro i; fin_cases i <;> exact norm_ket _
    · rw [Fin.sum_univ_two]; simp [ρ]
  exact ⟨hsep, tilesUPBProj_separable_le hsep⟩

/-- Orthonormality, unextendibility on `|0 ⊗ 0⟩`, and PPT bound entanglement of `tilesUPBState`. -/
example :
    inner ℂ (tilesUPBVec 0) (tilesUPBVec 0) = 1 ∧
    inner ℂ (tilesUPBVec 0) (tilesUPBVec 4) = 0 ∧
    ¬ (∀ j : Fin 5, inner ℂ (tilesUPBVec j) (prodState (ket (0 : Fin 3)) (ket 0)) = 0) ∧
    IsDensityMatrix tilesUPBState ∧ IsPPT tilesUPBState ∧ ¬ IsSeparable tilesUPBState := by
  have hk : (ket (0 : Fin 3) : EuclideanSpace ℂ (Fin 3)) ≠ 0 := by
    intro h; have h1 := norm_ket (0 : Fin 3); rw [h, norm_zero] at h1; norm_num at h1
  exact ⟨by simpa only [↓reduceIte] using inner_tilesUPBVec 0 0,
    by simpa only [Fin.reduceEq, ↓reduceIte] using inner_tilesUPBVec 0 4,
    tilesUPB_unextendible _ _ hk hk,
    isDensityMatrix_tilesUPBState, isPPT_tilesUPBState, not_isSeparable_tilesUPBState⟩

/-- Strict-`module` witness that each `tilesUPBVec j` is a separable unit product state of
`tilesLeft j` and `tilesRight j`, and that exact factor coordinates are inspectable externally. -/
example :
    (∀ j : Fin 5, tilesUPBVec j = prodState (tilesLeft j) (tilesRight j)) ∧
    (∀ j : Fin 5, IsSeparable (pureState (tilesUPBVec j))) ∧
    (tilesLeft 0).ofLp 0 = 1 ∧ (tilesLeft 0).ofLp 1 = 0 ∧ (tilesRight 1).ofLp 2 = 1 := by
  refine ⟨tilesUPBVec_eq_prodState, fun j => ?_, ?_, ?_, ?_⟩
  · rw [tilesUPBVec_eq_prodState]
    exact isSeparable_pureState_prodState (norm_tilesLeft j) (norm_tilesRight j)
  · simp [tilesLeft]
  · simp [tilesLeft]
  · simp [tilesRight]

end CslibFrontierTests.Foundations.Quantum.Separability.TilesUPB
