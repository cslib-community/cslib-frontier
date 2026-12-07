/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.GoldreichTal.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for Goldreich–Tal Matrix Rigidity Primitives

Concrete positive and negative witnesses exercising `outerProd_rank`, `diffCount_zero_eq_sum_col`,
`rigidity_add_le`, `isProbDist_xorConv`, `vecFourier_xorConv`, and
`isSmallBias_toBitMatrixPMF_iff`.
-/

namespace CslibFrontierTests.GoldreichTalBasic

open Cslib.GoldreichTalRigidity

/-- Rank-1 outer product over `ZMod 2` and its Hamming weight (`diffCount` from `0`). -/
example :
    let u : Fin 2 → ZMod 2 := ![1, 0]
    let v : Fin 2 → ZMod 2 := ![1, 1]
    (Matrix.of fun i j => u i * v j).rank = 1 ∧
    (Matrix.of fun i j => u i * v j).diffCount 0 = 2 := by
  intro u v
  have hu : u ≠ 0 := fun h => by
    have h0 := congrFun h 0
    simp [u] at h0
  have hv : v ≠ 0 := fun h => by
    have h0 := congrFun h 0
    simp [v] at h0
  refine ⟨outerProd_rank hu hv, ?_⟩
  rw [diffCount_zero_eq_sum_col]
  decide

/-- Concrete XOR-convolution probability distribution and Fourier multiplicativity on
`Fin 2 → ZMod 2`. -/
example :
    let μ : (Fin 2 → ZMod 2) → ℝ :=
      fun x => if x = 0 ∨ x = ![1, 1] then 1 / 2 else 0
    IsProbDist (xorConv μ μ) ∧
    vecFourier μ ![1, 0] = 0 ∧
    vecFourier μ ![1, 1] = 1 ∧
    vecFourier (xorConv μ μ) ![1, 1] = 1 := by
  intro μ
  have huniv :
      (Finset.univ : Finset (Fin 2 → ZMod 2)) = {0, ![1, 1], ![1, 0], ![0, 1]} := by
    decide
  have hμ : IsProbDist μ := by
    refine ⟨fun x => by dsimp only [μ]; split_ifs <;> norm_num, ?_⟩
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h0 : μ 0 = 1 / 2 := by simp [μ]
    have h11 : μ ![1, 1] = 1 / 2 := by simp [μ]
    have h10 : μ ![1, 0] = 0 := by simp [μ, show (![1, 0] : Fin 2 → ZMod 2) ≠ 0 by decide,
      show (![1, 0] : Fin 2 → ZMod 2) ≠ ![1, 1] by decide]
    have h01 : μ ![0, 1] = 0 := by simp [μ, show (![0, 1] : Fin 2 → ZMod 2) ≠ 0 by decide,
      show (![0, 1] : Fin 2 → ZMod 2) ≠ ![1, 1] by decide]
    rw [h0, h11, h10, h01]
    norm_num
  have h10_0 : μ ![1, 0] = 0 := by simp [μ, show (![1, 0] : Fin 2 → ZMod 2) ≠ 0 by decide,
    show (![1, 0] : Fin 2 → ZMod 2) ≠ ![1, 1] by decide]
  have h01_0 : μ ![0, 1] = 0 := by simp [μ, show (![0, 1] : Fin 2 → ZMod 2) ≠ 0 by decide,
    show (![0, 1] : Fin 2 → ZMod 2) ≠ ![1, 1] by decide]
  have hf10 : vecFourier μ ![1, 0] = 0 := by
    rw [vecFourier, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [h10_0, h01_0]
    simp [μ, vecInner, signBit, Fin.sum_univ_two]
  have hf11 : vecFourier μ ![1, 1] = 1 := by
    rw [vecFourier, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [h10_0, h01_0]
    simp only [μ, or_true, true_or, ↓reduceIte, zero_mul, add_zero]
    rw [show vecInner (![1, 1] : Fin 2 → ZMod 2) 0 = 0 by decide,
      show vecInner (![1, 1] : Fin 2 → ZMod 2) ![1, 1] = 0 by decide]
    simp [signBit]
    norm_num
  refine ⟨isProbDist_xorConv hμ hμ, hf10, hf11, ?_⟩
  rw [vecFourier_xorConv, hf11]
  norm_num

/-- Positive and negative witnesses for `isSmallBias_toBitMatrixPMF_iff` on `1 × 1` binary matrices:
the uniform distribution is `0`-biased, whereas the point mass at `0` is not `(1 / 2)`-biased. -/
example :
    let unif : Matrix (Fin 1) (Fin 1) (ZMod 2) → ℝ := fun _ => 1 / 2
    let delta : Matrix (Fin 1) (Fin 1) (ZMod 2) → ℝ := fun X => if X = 0 then 1 else 0
    ∃ (hunif : IsProbDist unif),
      Cslib.BitString.IsSmallBias 0 (toBitMatrixPMF unif hunif) ∧
      ¬ Cslib.BitString.IsSmallBias (1 / 2) (toBitMatrixPMF delta isProbDist_dirac) := by
  intro unif delta
  have hunif : IsProbDist unif := by
    refine ⟨fun _ => by norm_num [unif], ?_⟩
    have hcard : Fintype.card (Matrix (Fin 1) (Fin 1) (ZMod 2)) = 2 := by decide
    simp [unif, hcard]
  refine ⟨hunif, ?_, ?_⟩
  · rw [isSmallBias_toBitMatrixPMF_iff]
    intro M hM
    have hM1 : M = Matrix.of ![![1]] := by
      ext i j
      fin_cases i
      fin_cases j
      have h0 : M 0 0 ≠ 0 := fun hz => hM (by
        ext a b
        fin_cases a
        fin_cases b
        exact hz)
      have hval : M 0 0 = 0 ∨ M 0 0 = 1 := by
        generalize M 0 0 = b
        fin_cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hval with h | h
      · exact absurd h h0
      · simpa using h
    subst hM1
    have huniv :
        (Finset.univ : Finset (Matrix (Fin 1) (Fin 1) (ZMod 2))) =
          {0, Matrix.of ![![1]]} := by decide
    rw [matFourier, huniv, Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [show matInner (Matrix.of ![![(1 : ZMod 2)]]) 0 = 0 by decide,
      show matInner (Matrix.of ![![(1 : ZMod 2)]]) (Matrix.of ![![1]]) = 1 by decide]
    simp [unif, signBit]
  · rw [isSmallBias_toBitMatrixPMF_iff]
    intro hsb
    have hMne : (Matrix.of ![![(1 : ZMod 2)]] : Matrix (Fin 1) (Fin 1) (ZMod 2)) ≠ 0 := by decide
    have hle := hsb (Matrix.of ![![1]]) hMne
    have hval : matFourier delta (Matrix.of ![![1]]) = 1 := by
      rw [matFourier, Finset.sum_eq_single (0 : Matrix (Fin 1) (Fin 1) (ZMod 2))]
      · simp [delta, matInner, signBit]
      · intro X _ hX
        simp [delta, hX]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hval] at hle
    norm_num at hle

/-- Subadditivity of binary matrix rigidity (`rigidity_add_le`) on concrete `2 × 2` matrices:
`I₂` and the swap matrix each have rigidity `≤ 2` at rank `0`, so their sum has rigidity `≤ 4`
at rank `0` (and rigidity `0` at rank `1`). -/
example :
    ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) + Matrix.of ![![0, 1], ![1, 0]]).rigidity 0 ≤ 4 := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).rigidity 0 ≤ 2 := by
    rw [Matrix.rigidity_zero, diffCount_zero_eq_sum_col]
    decide
  have h2 : (Matrix.of ![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) (ZMod 2)).rigidity 0 ≤ 2 := by
    rw [Matrix.rigidity_zero, diffCount_zero_eq_sum_col]
    decide
  exact rigidity_add_le (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) (Matrix.of ![![0, 1], ![1, 0]]) h1 h2

end CslibFrontierTests.GoldreichTalBasic
