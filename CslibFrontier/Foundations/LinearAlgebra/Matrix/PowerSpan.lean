/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Powers of a matrix below its size

By the Cayley–Hamilton theorem, every power of an `m × m` matrix is a combination of the powers with
exponent less than `m`.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset

/-- Every power of an `m × m` matrix is a combination of the powers below `m`. -/
theorem exists_pow_eq_sum_smul {F : Type*} [CommRing F] {m : ℕ} (P : Matrix (Fin m) (Fin m) F)
    (l : ℕ) : ∃ c : ℕ → F, P ^ l = ∑ i ∈ range m, c i • P ^ i := by
  nontriviality F
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, Subsingleton.elim _ _⟩
  have hne : P.charpoly ≠ 1 := fun h => by
    have := P.charpoly_natDegree_eq_dim
    rw [h, Polynomial.natDegree_one, Fintype.card_fin] at this
    omega
  have hdeg : (Polynomial.X ^ l %ₘ P.charpoly).natDegree < m :=
    (Polynomial.natDegree_modByMonic_lt _ P.charpoly_monic hne).trans_eq
      (by rw [charpoly_natDegree_eq_dim, Fintype.card_fin])
  exact ⟨_, by rw [pow_eq_aeval_mod_charpoly, Polynomial.aeval_eq_sum_range' hdeg]⟩

end Cslib.ForMathlib.Matrix
