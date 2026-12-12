/-
Copyright (c) 2026 Aviv Bar Natan and Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, finite tensor rank and its asymptotic growth)

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Rank
public import Mathlib.Analysis.Subadditive

/-!
# Asymptotic rank of a tensor

The asymptotic rank is the limit of the roots of the ranks of tensor powers (building on the
zero-`Real` tensor rank `Cslib.Tensor.rank` from `Foundations.LinearAlgebra.Tensor.Rank`). The limit
exists by submultiplicativity, including for a zero tensor and over a commutative semiring.
-/

public section

namespace Cslib.Tensor

variable {R X Y Z : Type*} [CommSemiring R] [Finite X] [Finite Y]

private theorem submultiplicative_rank_tpow (T : Tensor R X Y Z) :
    Submultiplicative (fun m : ℕ => (rank (tpow m T) : ℝ)) := by
  intro m n
  dsimp only
  have h : tpow (m + n) T = reindex (Fin.appendEquiv m n) (Fin.appendEquiv m n)
      (Fin.appendEquiv m n) (tprod (tpow m T) (tpow n T)) := by
    funext x y z
    exact Fin.prod_univ_add _
  rw [h, rank_reindex]
  exact_mod_cast rank_le_iff.mpr ((rank_spec (tpow m T)).tprod (rank_spec (tpow n T)))

/-- The infimum of the roots of the ranks of the positive tensor powers. -/
noncomputable def asymptoticRank (T : Tensor R X Y Z) : ℝ := (submultiplicative_rank_tpow T).lim

open Filter Topology in
/-- The roots of the ranks of tensor powers converge to the asymptotic rank. -/
theorem tendsto_rank_tpow (T : Tensor R X Y Z) :
    Tendsto (fun m : ℕ => (rank (tpow m T) : ℝ) ^ (m : ℝ)⁻¹) atTop (𝓝 (asymptoticRank T)) :=
  (submultiplicative_rank_tpow T).tendsto_lim fun _ => Nat.cast_nonneg _

end Cslib.Tensor
