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
* `Cslib.Tensor.rank_mm_of_not_isAddUnit_one`: exact matrix multiplication rank when
  `1` has no additive inverse.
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

open Finset in
/-- The rank of rectangular matrix multiplication is exactly `p * q * r` over any commutative
semiring where `1` has no additive inverse. This library deduction allows zero divisors.
Multiplying the equations for the nonzero entries and expanding gives a sum equal to `1`.
Some choice of one term per entry therefore has product with no additive inverse. If two
entries chose the same term, exchanging one leg would factor this product through a summand
of a zero entry, hence through an additive unit. -/
theorem rank_mm_of_not_isAddUnit_one (hR : ¬ IsAddUnit (1 : R)) (p q r : ℕ) :
    rank (mm p q r : Tensor R _ _ _) = p * q * r := by
  refine le_antisymm (rank_le_iff.mpr (rank_mm p q r)) ?_
  obtain ⟨A, B, C, h⟩ := rank_spec (mm p q r : Tensor R _ _ _)
  have off (x : Fin p × Fin q) (y : Fin q × Fin r) (z : Fin p × Fin r)
      (hxyz : ¬ (x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2)) :
      ∀ l, IsAddUnit (A l x * B l y * C z l) := by
    rw [← IsAddUnit.sum_univ_iff, ← restrict_unit, h, mm_apply, ite_eq_right hxyz]
    exact isAddUnit_zero
  let w : Fin p × Fin q × Fin r → Fin _ → R :=
    fun ⟨i, j, k⟩ l => A l (i, j) * B l (j, k) * C (i, k) l
  have hsum (u) : ∑ l, w u l = 1 := by
    obtain ⟨i, j, k⟩ := u
    simp [w, ← restrict_unit, h]
  have hp : ¬ IsAddUnit (∏ u, ∑ l, w u l) := by simpa only [hsum, prod_const_one] using hR
  rw [Fintype.prod_sum, IsAddUnit.sum_univ_iff, not_forall] at hp
  obtain ⟨f, hf⟩ := hp
  suffices Function.Injective f by
    simpa only [Fintype.card_prod, Fintype.card_fin, mul_assoc] using
      Fintype.card_le_of_injective f this
  rintro ⟨i, j, k⟩ ⟨i', j', k'⟩ he
  by_contra hne
  rw [← mul_prod_erase _ _ (mem_univ (i, j, k)),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm hne, mem_univ _⟩), ← mul_assoc, he] at hf
  apply hf
  apply IsAddUnit.mul_right
  let l := f (i', j', k')
  by_cases hij : i = i' ∧ j = j'
  · have hz := off (i, j) (j, k) (i', k') (by grind) l
    convert hz.mul_right (A l (i', j') * B l (j', k') * C (i, k) l) using 1
    dsimp only [w, l]
    ac_rfl
  · have hz := off (i, j) (j', k') (i', k') (by simpa using hij) l
    convert hz.mul_right (A l (i', j') * B l (j, k) * C (i, k) l) using 1
    dsimp only [w, l]
    ac_rfl

end Cslib.Tensor
