/-
Copyright (c) 2026 Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Cherepanov
-/

module
-- upstream: local-only (client and boundary tests for SDIT)

import CslibFrontier.Computability.Circuit.Arithmetic.SDIT
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Client and boundary tests for `SDIT`

Checks concrete positive, negative, and boundary witnesses for
`Cslib.Circuits.Arithmetic.SymbolicLinearMatrix`, `SDIT`, `SDITSingular`, and `ofTutte`:
* `dim = 0` empty matrix (`det = 1 ≠ 0`, hence `∈ SDIT`) and `ofTutte (⊥ : SimpleGraph (Fin 0))`.
* `2 × 2` nonsingular matrix with duplicate terms at cell `(0, 0)`, an asymmetric off-diagonal term,
  and an out-of-range term (`row = 5, col = 0`) that is ignored by `evalMatrix`/`toMatrix`.
* `2 × 2` rank-1 singular matrix with four nonzero entries whose determinant vanishes identically.
* `ofTutte` on `K₂` (`∈ SDIT`), edgeless `E₂` (`∉ SDIT`), and triangle `K₃` (`∉ SDIT`).
* Client checks of `hasDeterminantalRepresentation_det_toMatrix` and
  `SDITInP_iff_SDITSingular_mem_P`.
-/

set_option linter.privateModule false

open Cslib.Circuits.Arithmetic Cslib.Complexity

namespace CslibFrontierTests.ArithmeticSDIT

/-- Asymmetric `2 × 2` symbolic matrix `[[2 X₅, 3 X₂], [0, X₅]]`, with `2 X₅` split across two
additive terms at `(0, 0)` and an out-of-range term at `(5, 0)` ignored by `evalMatrix`. -/
private def nonsingularMat2 : SymbolicLinearMatrix where
  dim := 2
  terms := [⟨0, 0, 5, 1⟩, ⟨0, 0, 5, 1⟩, ⟨0, 1, 2, 3⟩, ⟨1, 1, 5, 1⟩, ⟨5, 0, 7, 99⟩]

/-- Rank-1 `2 × 2` symbolic matrix `[[X₄, 2 X₄], [3 X₉, 6 X₉]]`: all four cells are nonzero, yet
`det = X₄ (6 X₉) - (2 X₄) (3 X₉) = 0`. -/
private def singularMat2 : SymbolicLinearMatrix where
  dim := 2
  terms := [⟨0, 0, 4, 1⟩, ⟨0, 1, 4, 2⟩, ⟨1, 0, 9, 3⟩, ⟨1, 1, 9, 6⟩]

theorem empty_mem_SDIT : (⟨0, []⟩ : SymbolicLinearMatrix) ∈ SDIT := by
  rw [mem_SDIT_iff_exists_det_evalMatrix_ne_zero]
  exact ⟨fun _ => 0, by simp⟩

theorem nonsingularMat2_mem_SDIT :
    nonsingularMat2 ∈ SDIT ∧
    HasDeterminantalRepresentation nonsingularMat2.toMatrix.det 2 := by
  refine ⟨?_, nonsingularMat2.hasDeterminantalRepresentation_det_toMatrix⟩
  rw [mem_SDIT_iff_exists_det_evalMatrix_ne_zero]
  refine ⟨fun k => if k = 5 then 3 else 7, ?_⟩
  let M : Matrix (Fin 2) (Fin 2) ℤ := nonsingularMat2.evalMatrix fun k => if k = 5 then 3 else 7
  change M.det ≠ 0
  have hdet : M.det = 18 := by
    rw [Matrix.det_fin_two]
    decide
  rw [hdet]
  decide

theorem nonsingularMat2_ignores_outOfRange (α : ℕ → ℤ) :
    nonsingularMat2.evalMatrix α =
      ({ dim := 2, terms := [⟨0, 0, 5, 1⟩, ⟨0, 0, 5, 1⟩, ⟨0, 1, 2, 3⟩, ⟨1, 1, 5, 1⟩] } :
        SymbolicLinearMatrix).evalMatrix α := by
  refine Matrix.ext fun i j => ?_
  dsimp only [nonsingularMat2] at i j ⊢
  fin_cases i <;> fin_cases j <;>
    simp [SymbolicLinearMatrix.evalMatrix]

theorem singularMat2_mem_SDITSingular :
    singularMat2 ∈ SDITSingular ∧ singularMat2 ∉ SDIT := by
  have hnot : singularMat2 ∉ SDIT := by
    rw [mem_SDIT_iff_exists_det_evalMatrix_ne_zero]
    rintro ⟨α, hne⟩
    apply hne
    let M : Matrix (Fin 2) (Fin 2) ℤ := singularMat2.evalMatrix α
    change M.det = 0
    rw [Matrix.det_fin_two]
    dsimp only [M, singularMat2, SymbolicLinearMatrix.evalMatrix]
    simp only [Matrix.of_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
    ring
  exact ⟨by simpa [← compl_SDIT] using hnot, hnot⟩

theorem ofTutte_fin0_mem_SDIT :
    SymbolicLinearMatrix.ofTutte (⊥ : SimpleGraph (Fin 0)) ∈ SDIT := by
  rw [SymbolicLinearMatrix.ofTutte_mem_SDIT_iff]
  exact ⟨⊥, SimpleGraph.Subgraph.isPerfectMatching_iff.2 fun v => v.elim0⟩

theorem ofTutte_K2_mem_SDIT :
    SymbolicLinearMatrix.ofTutte (⊤ : SimpleGraph (Fin 2)) ∈ SDIT := by
  rw [SymbolicLinearMatrix.ofTutte_mem_SDIT_iff]
  refine ⟨⊤, SimpleGraph.Subgraph.isPerfectMatching_iff.2 fun v => ?_⟩
  fin_cases v
  · exact ⟨1, by simp, fun w hw => by fin_cases w <;> simp_all⟩
  · exact ⟨0, by simp, fun w hw => by fin_cases w <;> simp_all⟩

theorem ofTutte_E2_notMem_SDIT :
    SymbolicLinearMatrix.ofTutte (⊥ : SimpleGraph (Fin 2)) ∉ SDIT := by
  rw [SymbolicLinearMatrix.ofTutte_mem_SDIT_iff]
  rintro ⟨M, hM⟩
  obtain ⟨w, hw, _⟩ := (SimpleGraph.Subgraph.isPerfectMatching_iff.1 hM) 0
  exact M.adj_sub hw

theorem ofTutte_K3_notMem_SDIT :
    SymbolicLinearMatrix.ofTutte (⊤ : SimpleGraph (Fin 3)) ∉ SDIT := by
  rw [SymbolicLinearMatrix.ofTutte_mem_SDIT_iff]
  rintro ⟨M, hM⟩
  have heven := hM.even_card
  simp only [Fintype.card_fin] at heven
  exact absurd heven (by decide)

theorem sditInP_iff_singular_client :
    SDITInP ↔ SDITSingular ∈ Cslib.Complexity.P encSymbolicLinearMatrix :=
  SDITInP_iff_SDITSingular_mem_P

end CslibFrontierTests.ArithmeticSDIT
