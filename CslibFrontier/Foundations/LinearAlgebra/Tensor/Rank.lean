/-
Copyright (c) 2026 Aviv Bar Natan and Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, finite bilinear tensor rank)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Indicator

/-!
# Minimum Bilinear Tensor Rank (Zero-`Real`)

Defines the canonical minimum bilinear rank `Cslib.Tensor.rank` of an order-three tensor with
finite input index sets `[Finite X] [Finite Y]` over any commutative semiring `R`, factored out of
`CslibFrontier.Foundations.LinearAlgebra.Tensor.AsymptoticRank` so purely algebraic clients can use
numerical tensor rank without importing `Real` or `Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`).

## Main definitions

* `Cslib.Tensor.rank`: least number of rank-one terms in a bilinear decomposition of a tensor with
  finite input index sets `[Finite X] [Finite Y]`.

## Main results

* `Cslib.Tensor.rank_spec`: every tensor admits a decomposition attaining `rank T`.
* `Cslib.Tensor.rank_le_iff`: `rank T ≤ r ↔ Rank r T`.
* `Cslib.Tensor.rank_reindex`: reindexing along equivalences preserves `rank`.
* `Cslib.Tensor.rank_le_of_isRestriction`: monotonicity of `rank` under `IsRestriction`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Tensor

variable {R X Y Z : Type*} [CommSemiring R] [Finite X] [Finite Y]

private theorem exists_rank (T : Tensor R X Y Z) : ∃ r, Rank r T := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  exact ⟨Fintype.card X * Fintype.card Y, rank_of_factors_left_mid id id T⟩

open scoped Classical in
/-- The least number of simple terms in a rank decomposition of a tensor with finite inputs. -/
noncomputable def rank (T : Tensor R X Y Z) : ℕ := Nat.find (exists_rank T)

/-- A tensor admits a rank decomposition with the minimum number of terms. -/
theorem rank_spec (T : Tensor R X Y Z) : Rank (rank T) T := by
  classical
  exact Nat.find_spec (exists_rank T)

/-- The numerical rank is at most `r` exactly when the tensor has an `r`-term decomposition. -/
theorem rank_le_iff {T : Tensor R X Y Z} {r : ℕ} : rank T ≤ r ↔ Rank r T := by
  classical
  exact ⟨(rank_spec T).mono, Nat.find_min' (exists_rank T)⟩

/-- Reindexing a tensor along equivalences preserves its bilinear rank. -/
@[simp] theorem rank_reindex {X' Y' Z' : Type*} [Finite X'] [Finite Y']
    (e₁ : X ≃ X') (e₂ : Y ≃ Y') (e₃ : Z ≃ Z') (T : Tensor R X Y Z) :
    rank (reindex e₁ e₂ e₃ T) = rank T := by
  apply le_antisymm
  · exact rank_le_iff.mpr ((rank_spec T).reindex e₁ e₂ e₃)
  · have h := (rank_spec (reindex e₁ e₂ e₃ T)).reindex e₁.symm e₂.symm e₃.symm
    exact rank_le_iff.mpr (by simpa only [reindex_symm_reindex] using h)

/-- Tensor rank is monotone under tensor restriction. -/
theorem rank_le_of_isRestriction {X' Y' Z' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    {T : Tensor R X Y Z} {S : Tensor R X' Y' Z'}
    (h : IsRestriction T S) : rank T ≤ rank S :=
  rank_le_iff.mpr ((rank_spec S).of_isRestriction h)

end Cslib.Tensor
