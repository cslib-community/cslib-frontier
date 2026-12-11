/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Monotone.Tardos.Invariant
public import Mathlib.LinearAlgebra.Matrix.Notation
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Boundary and Witness Tests for `Tardos/Invariant`

This strict `module` client test exercises only the public API of
`CslibFrontier.Computability.Circuit.Monotone.Tardos.Invariant` and verifies:

1. Parameter schedule evaluations (`triWeight`, `roundDenom`, `powerSteps`).
2. Boundary witnesses (`n = 0` empty vertex set, `k = 0` clique, `r > n` coloring, and negative
   `IsSpectraplex` checks).
3. Sandwich and monotonicity witnesses on `⊥`, `K_3`, bipartite `K_{2,2}`, and odd cycle `C_5`.
4. Concrete `roundIntMatrix` / `roundIntMatrix_spec` witness on `!![10, 4; 4, 10]` and
   `lmo_power_spec` witness at `r = 0`.
-/

public section

namespace CslibFrontierTests.TardosInvariant

open Cslib.Circuits.Monotone.Tardos Matrix

/-- Complete bipartite graph `K_{2,2}` (`C_4`) on `Fin 4`. -/
abbrev graphK22 : SimpleGraph (Fin 4) where
  Adj u v := u.val % 2 ≠ v.val % 2
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- The `5`-cycle `C_5` on `Fin 5`. -/
abbrev graphC5 : SimpleGraph (Fin 5) where
  Adj u v := (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

/-- Concrete parameter evaluations (`triWeight` and `roundIntMatrix` trace on `!![10,4;4,10]`). -/
theorem witness_params_and_roundTrace :
    triWeight 0 = 1 ∧ triWeight 1 = 3 ∧ triWeight 2 = 6 ∧ triWeight 3 = 10 ∧
      (roundIntMatrix (by decide : 1 ≤ 2) (!![(10 : ℤ), 4; 4, 10])).trace = roundDenom 2 := by
  decide

/-- Negative `IsSpectraplex` witnesses: neither `0` nor `-1` lies in the spectraplex. -/
theorem witness_not_isSpectraplex :
    ¬ IsSpectraplex (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ¬ IsSpectraplex (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have htr := h.2
    simp [Matrix.trace] at htr
  · have htr := h.2
    simp [Matrix.trace] at htr
    norm_num at htr

/-- Empty-vertex-set (`n = 0`) and `k = 0` boundary witness (no `1 ≤ n` or `1 ≤ k` side guard). -/
theorem witness_empty_vertex_set :
    (0 : ℝ) ≤ penalizedTheta (⊥ : SimpleGraph (Fin 0)) ∧
      penalizedTheta (⊥ : SimpleGraph (Fin 0)) ≤ (0 : ℝ) + 1 / 16 := by
  refine ⟨?_, ?_⟩
  · simpa using clique_le_penalizedTheta (G := (⊥ : SimpleGraph (Fin 0))) (k := 0) ⟨∅, by simp⟩
  · simpa using penalizedTheta_le_colorable (G := (⊥ : SimpleGraph (Fin 0))) (r := 0)
      ⟨SimpleGraph.Coloring.mk id fun h => False.elim h⟩

/-- Edgeless graph on `Fin 3` satisfies `1 ≤ penalizedTheta ⊥ ≤ 1 + 1 / 16`, and `r > n` holds. -/
theorem witness_edgeless_fin3 :
    (1 : ℝ) ≤ penalizedTheta (⊥ : SimpleGraph (Fin 3)) ∧
      penalizedTheta (⊥ : SimpleGraph (Fin 3)) ≤ (1 : ℝ) + 1 / 16 ∧
      penalizedTheta (⊥ : SimpleGraph (Fin 3)) ≤ (5 : ℝ) + 1 / 16 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using clique_le_penalizedTheta (G := (⊥ : SimpleGraph (Fin 3))) (k := 1) ⟨{0}, by simp⟩
  · simpa using penalizedTheta_le_colorable (G := (⊥ : SimpleGraph (Fin 3))) (r := 1)
      ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) fun h => False.elim h⟩
  · simpa using penalizedTheta_le_colorable (G := (⊥ : SimpleGraph (Fin 3))) (r := 5)
      ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 5)) fun h => False.elim h⟩

/-- Complete graph `K_3` satisfies `3 ≤ penalizedTheta (⊤ : SimpleGraph (Fin 3)) ≤ 3 + 1 / 16`. -/
theorem witness_complete_K3 :
    (3 : ℝ) ≤ penalizedTheta (⊤ : SimpleGraph (Fin 3)) ∧
      penalizedTheta (⊤ : SimpleGraph (Fin 3)) ≤ (3 : ℝ) + 1 / 16 := by
  refine ⟨?_, ?_⟩
  · simpa using clique_le_penalizedTheta (G := (⊤ : SimpleGraph (Fin 3))) (k := 3)
      ⟨Finset.univ, fun u _ v _ huv => huv, by decide⟩
  · simpa using penalizedTheta_le_colorable (G := (⊤ : SimpleGraph (Fin 3))) (r := 3)
      ⟨SimpleGraph.Coloring.mk id fun h => h⟩

/-- Bipartite `K_{2,2}` sandwich (`2 ≤ Φ(K_{2,2}) ≤ 2 + 1/16`) and monotonicity `⊥ ≤ K_{2,2} ≤ ⊤`.
-/
theorem witness_bipartite_K22_and_mono :
    (2 : ℝ) ≤ penalizedTheta graphK22 ∧
      penalizedTheta graphK22 ≤ (2 : ℝ) + 1 / 16 ∧
      penalizedTheta (⊥ : SimpleGraph (Fin 4)) ≤ penalizedTheta graphK22 ∧
      penalizedTheta graphK22 ≤ penalizedTheta (⊤ : SimpleGraph (Fin 4)) := by
  refine ⟨?_, ?_, penalizedTheta_mono bot_le, penalizedTheta_mono le_top⟩
  · have hcliq : graphK22.IsNClique 2 ({0, 1} : Finset (Fin 4)) := by
      refine ⟨fun u hu v hv huv => ?_, by decide⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | exact absurd rfl huv | decide
    simpa using clique_le_penalizedTheta ⟨{0, 1}, hcliq⟩
  · simpa using penalizedTheta_le_colorable (G := graphK22) (r := 2)
      ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩)
        fun h heq => h (congrArg Fin.val heq)⟩

/-- Odd cycle `C_5` sandwich (`2 ≤ Φ(C_5) ≤ 3 + 1/16`). -/
theorem witness_odd_cycle_C5 :
    (2 : ℝ) ≤ penalizedTheta graphC5 ∧
      penalizedTheta graphC5 ≤ (3 : ℝ) + 1 / 16 := by
  refine ⟨?_, ?_⟩
  · have hcliq : graphC5.IsNClique 2 ({0, 1} : Finset (Fin 5)) := by
      refine ⟨fun u hu v hv huv => ?_, by decide⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | exact absurd rfl huv | decide
    simpa using clique_le_penalizedTheta ⟨{0, 1}, hcliq⟩
  · have hcol : graphC5.Colorable 3 :=
      ⟨SimpleGraph.Coloring.mk (fun v : Fin 5 =>
        match v.val with
        | 0 => (0 : Fin 3)
        | 1 => 1
        | 2 => 0
        | 3 => 1
        | _ => 2)
        fun {u v} h => by fin_cases u <;> fin_cases v <;> simp_all⟩
    simpa using penalizedTheta_le_colorable hcol

/-- Concrete `roundIntMatrix_spec` witness on `P = !![10, 4; 4, 10]`. -/
theorem witness_roundIntMatrix_spec :
    let P : Matrix (Fin 2) (Fin 2) ℤ := !![10, 4; 4, 10]
    let Q := roundIntMatrix (by decide : 1 ≤ 2) P
    IsSpectraplex ((1 / (roundDenom 2 : ℝ)) • Q.map Int.cast) ∧
      (∀ i j : Fin 2, |Q i j| ≤ (roundDenom 2 : ℤ)) := by
  intro P Q
  have hP_psd : (P.map (Int.cast : ℤ → ℝ)).PosSemidef := by
    refine Matrix.posSemidef_of_diagDominant ?_ fun i => ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [P]
    · fin_cases i <;> norm_num [P, Fin.sum_univ_two]
  have hspec := roundIntMatrix_spec (by decide : 1 ≤ 2) hP_psd (by decide : 0 < P.trace)
  exact ⟨hspec.1, hspec.2.2⟩

/-- Concrete `lmo_power_spec` witness at `n = 2, r = 0, A = 1, M = 2`. -/
theorem witness_lmo_power_spec_r0 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P := (A + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ (2 ^ 0)
    0 < P.trace ∧ IsSpectraplex ((1 / P.trace) • P) := by
  intro A P
  have hfrob : frobSq A ≤ (2 : ℝ) ^ 2 := by
    simp only [frobSq, matInner, A, Fin.sum_univ_two, Matrix.one_apply]
    norm_num
  have hspec := lmo_power_spec (n := 2) (r := 0) (by decide) Matrix.isHermitian_one
    (by norm_num : (0 : ℝ) < 2) hfrob (by simp [Matrix.trace])
  exact ⟨hspec.1, hspec.2.1⟩

end CslibFrontierTests.TardosInvariant
