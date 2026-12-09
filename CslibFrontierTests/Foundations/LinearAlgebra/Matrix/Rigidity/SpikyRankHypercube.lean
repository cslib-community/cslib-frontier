/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.SpikyRankHypercube
import Mathlib.Algebra.Field.ZMod

set_option linter.privateModule false

/-!
# Tests for `SpikyRankHypercube`

Strict `module
`Matrix.hypercubeAdj` ordinary-`import` non-vacuity and regression
the binary-trie potential bound `Matrix.hypercubeAdj_rankOne_potential_bound`, the all-field
`Ω(n)` spiky-rank lower bound `Matrix.hypercubeAdj_spikyRank_ge` across `ℝ`, `ℚ`, and `ZMod 2`,
a concrete `¬ Matrix.IsSpiky` witness over `ZMod 2`, and the asymptotic real bound
`Matrix.hypercubeAdj_spikyRank_real_linear`.
-/

example :
    Matrix.hypercubeAdj (ZMod 2) 2 (fun _ => false) (fun _ => false) = 0 ∧
    Matrix.hypercubeAdj (ZMod 2) 2 (fun _ => false) (fun i => i == 0) = 1 ∧
    Matrix.hypercubeAdj (ZMod 2) 2 (fun _ => false) (fun _ => true) = 0 := by
  simp only [Matrix.hypercubeAdj_apply]
  decide

example :
    Matrix.hypercubeAdj ℝ 2 (fun _ => false) (fun _ => false) = 0 ∧
    Matrix.hypercubeAdj ℝ 2 (fun _ => false) (fun i => i == 0) = 1 ∧
    Matrix.hypercubeAdj ℝ 2 (fun _ => false) (fun _ => true) = 0 := by
  simp only [Matrix.hypercubeAdj_apply]
  refine ⟨ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide)⟩

example : 2 ≤ (Matrix.hypercubeAdj ℝ 5).spikyRank := by
  have h := Matrix.hypercubeAdj_spikyRank_ge ℝ 5
  omega

example : 2 ≤ (Matrix.hypercubeAdj ℚ 5).spikyRank := by
  have h := Matrix.hypercubeAdj_spikyRank_ge ℚ 5
  omega

example : 2 ≤ (Matrix.hypercubeAdj (ZMod 2) 5).spikyRank := by
  have h := Matrix.hypercubeAdj_spikyRank_ge (ZMod 2) 5
  omega

example : ¬ Matrix.IsSpiky (Matrix.hypercubeAdj (ZMod 2) 5) := by
  intro hspiky
  have hle : (Matrix.hypercubeAdj (ZMod 2) 5).spikyRank ≤ 1 :=
    Matrix.spikyRank_le_one_of_isSpiky hspiky
  have hge := Matrix.hypercubeAdj_spikyRank_ge (ZMod 2) 5
  omega

example :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧
      ∀ n ≥ N, c * (n : ℝ) ≤ ((Matrix.hypercubeAdj ℝ n).spikyRank : ℝ) :=
  Matrix.hypercubeAdj_spikyRank_real_linear

example {K : Type*} [Field K] (n : ℕ) : n ≤ 4 * (Matrix.hypercubeAdj K n).spikyRank :=
  Matrix.hypercubeAdj_spikyRank_ge K n

example :
    let U : Bool → Cslib.BitString 1 → ZMod 2 := fun b x => if x 0 = b then 1 else 0
    let V : Bool → Cslib.BitString 1 → ZMod 2 := fun b y => if y 0 = !b then 1 else 0
    1 * 2 ^ 1 ≤
      2 * ∑ b ∈ (Finset.univ : Finset Bool),
        ((Finset.univ.filter fun x => U b x ≠ 0).card +
          (Finset.univ.filter fun y => V b y ≠ 0).card - 1) := by
  intro U V
  refine Matrix.hypercubeAdj_rankOne_potential_bound (Finset.univ : Finset Bool) 1 U V ?_
  intro x y
  simp only [Matrix.hypercubeAdj_apply, Finset.card_filter, Fin.sum_univ_one, U, V,
    Fintype.sum_bool]
  cases hx : x 0 <;> cases hy : y 0 <;> simp

example :
    let U : Bool → Cslib.BitString 1 → ℝ := fun b x => if x 0 = b then 1 else 0
    let V : Bool → Cslib.BitString 1 → ℝ := fun b y => if y 0 = !b then 1 else 0
    1 * 2 ^ 1 ≤
      2 * ∑ b ∈ (Finset.univ : Finset Bool),
        ((Finset.univ.filter fun x => U b x ≠ 0).card +
          (Finset.univ.filter fun y => V b y ≠ 0).card - 1) := by
  intro U V
  refine Matrix.hypercubeAdj_rankOne_potential_bound (Finset.univ : Finset Bool) 1 U V ?_
  intro x y
  simp only [Matrix.hypercubeAdj_apply, Finset.card_filter, Fin.sum_univ_one, U, V,
    Fintype.sum_bool]
  cases hx : x 0 <;> cases hy : y 0 <;> simp
