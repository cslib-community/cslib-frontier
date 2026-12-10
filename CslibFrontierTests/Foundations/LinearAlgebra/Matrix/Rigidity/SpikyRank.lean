/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.SpikyRank

set_option linter.privateModule false

/-!
# Boundary Witnesses for `Matrix.spikyRank`

Checked boundary witnesses confirming why `Matrix.spikyRank` requires both `[NonAssocSemiring K]`
and `[Finite m]` to guarantee finite spiky decompositions rather than returning `Nat.sInf ∅ = 0`.
-/

open Matrix

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.Rigidity.SpikyRank

/-- Wrapper over `ℤ` equipped with zero multiplication (`a * b = 0`), illustrating why
`Matrix.spikyRank` requires `[NonAssocSemiring K]` rather than bare `[AddCommMonoid K] [Mul K]`. -/
private structure ZeroMulInt where
  val : ℤ

private instance : AddCommMonoid ZeroMulInt where
  add a b := ⟨a.val + b.val⟩
  add_assoc a b c := congrArg ZeroMulInt.mk (add_assoc a.val b.val c.val)
  zero := ⟨0⟩
  zero_add a := congrArg ZeroMulInt.mk (zero_add a.val)
  add_zero a := congrArg ZeroMulInt.mk (add_zero a.val)
  nsmul n a := ⟨(n : ℤ) * a.val⟩
  nsmul_zero a := congrArg ZeroMulInt.mk (by simp)
  nsmul_succ n a := congrArg ZeroMulInt.mk (by rw [Nat.cast_succ, add_mul, one_mul]; rfl)
  add_comm a b := congrArg ZeroMulInt.mk (add_comm a.val b.val)

private instance : Mul ZeroMulInt where
  mul _ _ := ⟨0⟩

/-- Boundary witness (non-unital scalars): over an `AddCommMonoid` with zero multiplication, a
nonzero `1 × 1` matrix admits no finite spiky decomposition (so an unguarded `Nat.sInf` would
silently return `0`). -/
example :
    let A : Matrix (Fin 1) (Fin 1) ZeroMulInt := Matrix.of fun _ _ => ⟨1⟩
    A ≠ 0 ∧ ¬ ∃ (k : ℕ) (S : Fin k → SpikyMatrix (Fin 1) (Fin 1) ZeroMulInt),
      (∑ t, (S t).toMatrix) = A := by
  intro A
  refine ⟨fun h => ?_, ?_⟩
  · have h0 := congrArg ZeroMulInt.val (congrFun (congrFun h 0) 0)
    exact one_ne_zero h0
  · rintro ⟨k, S, hS⟩
    have hzero : ∀ t : Fin k, (S t).toMatrix 0 0 = (0 : ZeroMulInt) := fun t => by
      simp only [SpikyMatrix.toMatrix_apply]
      split_ifs <;> rfl
    have h0 := congrFun (congrFun hS 0) 0
    rw [Matrix.sum_apply] at h0
    simp only [hzero, Finset.sum_const_zero] at h0
    exact one_ne_zero (congrArg ZeroMulInt.val h0.symm)

/-- Boundary witness (infinite row index): the infinite block-diagonal Sylvester–Hadamard matrix
over `ℚ` admits no finite spiky decomposition (showing why `[Finite m]` is needed on
`Matrix.spikyRank`), whereas any finite-row matrix over `ℚ` (even with infinite columns `ℕ`)
admits a finite decomposition bounded by the number of rows. -/
example :
    (¬ ∃ (k : ℕ)
      (S : Fin k → SpikyMatrix (Σ d : ℕ, Fin (2 ^ d)) (Σ d : ℕ, Fin (2 ^ d)) ℚ),
      (∑ t, (S t).toMatrix) =
        Matrix.of fun p q =>
          if h : p.1 = q.1 then sylvesterHadamard ℚ p.1 p.2 (h ▸ q.2) else 0) ∧
    (let M : Matrix (Fin 2) ℕ ℚ := Matrix.of fun i j => ((i.val + 1) * (j + 1) : ℚ)
     M.spikyRank ≤ 2 ∧
       ∃ S : Fin M.spikyRank → SpikyMatrix (Fin 2) ℕ ℚ, (∑ t, (S t).toMatrix) = M) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, S, hS⟩
    let d := 6 * k + 1
    let ι : Fin (2 ^ d) → (Σ r : ℕ, Fin (2 ^ r)) := fun i => ⟨d, i⟩
    have hsub : (∑ t : Fin k, ((S t).submatrix ι ι).toMatrix) = sylvesterHadamard ℚ d := by
      ext i j
      have hij := congrFun (congrFun hS (ι i)) (ι j)
      simpa only [Matrix.sum_apply, SpikyMatrix.toMatrix_submatrix, Matrix.submatrix_apply,
        Matrix.of_apply, ι, ↓reduceDIte] using hij
    have hle : (sylvesterHadamard ℚ d).spikyRank ≤ k :=
      spikyRank_le_of_sum_eq (fun t => (S t).submatrix ι ι) hsub
    have hge : d ≤ 6 * (sylvesterHadamard ℚ d).spikyRank := sylvesterHadamard_spikyRank_ge ℚ d
    omega
  · intro M
    exact ⟨(spikyRank_le_card_rows M).trans_eq (Fintype.card_fin 2),
      exists_spikyDecomp_of_spikyRank_eq M⟩

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.Rigidity.SpikyRank
