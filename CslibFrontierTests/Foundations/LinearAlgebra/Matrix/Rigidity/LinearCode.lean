/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.LinearCode
import Mathlib.Tactic.NormNum

/-!
# Tests for Linear-Code Matrix Rigidity and Justesen Rigidity

Concrete checks for `Matrix.linearCode_rigidity_ge_div_mul_dist`,
`Matrix.distinctRows_two_mul_rigidity_ge`, `Matrix.stackRows`, `Matrix.mul_rigidity_le_stackRows`,
`Matrix.justesenInDim`, `Matrix.justesenDim`, `Matrix.justesenInDim_bounds`,
`Matrix.justesenSquareMatrix_rigidity_allRank`, and `Matrix.justesenSquareMatrix_rigidity_logRank`.
-/

namespace CslibFrontierTests.LinearCodeRigidity

open Matrix

/-- Concrete `linearCode_rigidity_ge_div_mul_dist` and `mul_rigidity_le_stackRows` check over
`ZMod 2`, including zero-padding outside `k * m` rows. -/
example :
    let G : Matrix (Fin 1) (Fin 2) (ZMod 2) := !![1, 1]
    6 ≤ (stackRows 3 4 G).rigidity 0 ∧ stackRows 3 4 G 3 0 = 0 := by
  intro G
  have hdist : ∀ x : Fin 1 → ZMod 2, x ≠ 0 → 2 ≤ hammingNorm (x ᵥ* G) := by
    intro x hx
    have hv : ∀ v : ZMod 2, v ≠ 1 → v = 0 := by decide
    have hx0 : x 0 = 1 := by
      by_contra h
      exact hx (funext fun i => by fin_cases i; exact hv (x 0) h)
    have hwt : hammingNorm (x ᵥ* G) = 2 := by
      have hvec : x ᵥ* G = ![1, 1] := by
        ext j
        fin_cases j <;>
          simp only [vecMul, dotProduct, Fin.sum_univ_one, Fin.isValue, G, of_apply,
            cons_val_zero, hx0, one_mul]
      rw [hvec]
      decide
    omega
  have hG : 2 ≤ G.rigidity 0 := by
    simpa using linearCode_rigidity_ge_div_mul_dist G 2 hdist 0
  refine ⟨?_, by decide⟩
  calc 6 = 3 * 2 := by norm_num
    _ ≤ 3 * G.rigidity 0 := Nat.mul_le_mul_left 3 hG
    _ ≤ (stackRows 3 4 G).rigidity 0 := mul_rigidity_le_stackRows (by norm_num) G 0

/-- Concrete `distinctRows_two_mul_rigidity_ge` check at `r = 1` on a `3 × 3` matrix over `ZMod 2`
with pairwise row Hamming distance `2`. -/
example :
    let G : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 1, 0; 1, 0, 1; 0, 1, 1]
    1 ≤ G.rigidity 1 := by
  intro G
  have hdist : ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ → 2 ≤ hammingDist (G i₁) (G i₂) := by
    intro i₁ i₂ hne
    fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd rfl hne | decide
  have hbuck := distinctRows_two_mul_rigidity_ge G 2 hdist 1
  rw [ZMod.card 2] at hbuck
  omega

/-- Concrete `s = 1` parameter values, dimension bounds, all-rank bound at `r = 0`, and
logarithmic-rank bound at `r = 9` for `justesenSquareMatrix 1`. -/
example :
    justesenInDim 1 = 524288 ∧
    justesenDim 1 = 2097120 ∧
    3 * justesenInDim 1 ≤ justesenDim 1 ∧
    justesenDim 1 ≤ 4 * justesenInDim 1 ∧
    12884508675 ≤ (justesenSquareMatrix 1).rigidity 0 ∧
    6442254338 ≤ (justesenSquareMatrix 1).rigidity 9 := by
  have hdim1 : justesenInDim 1 = 524288 := by norm_num [justesenInDim]
  have hdim2 : justesenDim 1 = 2097120 := by norm_num [justesenDim]
  obtain ⟨hb1, hb2⟩ := justesenInDim_bounds (s := 1) (by decide)
  have hall := justesenSquareMatrix_rigidity_allRank (s := 1) (by decide) (r := 0)
    (by rw [hdim1]; norm_num)
  have hlog := justesenSquareMatrix_rigidity_logRank (s := 1) (by decide) (r := 9) (by
    rw [hdim1]
    have hl : Nat.log 2 524288 = 19 := by
      rw [show (524288 : ℕ) = 2 ^ 19 by norm_num, Nat.log_pow (by decide)]
    omega)
  rw (occs := .pos [1]) [hdim2] at hall hlog
  refine ⟨hdim1, hdim2, hb1, hb2, by omega, by omega⟩

end CslibFrontierTests.LinearCodeRigidity
