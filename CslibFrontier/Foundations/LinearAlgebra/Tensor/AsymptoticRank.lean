/-
Copyright (c) 2026 Aviv Bar Natan and Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, finite tensor rank and its asymptotic growth)

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.Analysis.Subadditive

/-!
# Rank and asymptotic rank of a tensor

The rank is the least number of rank-one terms in a decomposition. Finite input index sets
suffice, since one can use one term for each pair of inputs. The asymptotic rank is the limit
of the roots of the ranks of tensor powers. The limit exists by submultiplicativity, including
for a zero tensor and over a commutative semiring.
-/

public section

namespace Cslib.Tensor

variable {R X Y Z : Type*} [CommSemiring R] [Finite X] [Finite Y]

private theorem exists_rank (T : Tensor R X Y Z) : ∃ r, Rank r T := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let e := Fintype.equivFin (X × Y)
  refine ⟨_, Matrix.of fun k x => if (e.symm k).1 = x then 1 else 0,
    Matrix.of fun k y => if (e.symm k).2 = y then 1 else 0,
    Matrix.of fun z k => T (e.symm k).1 (e.symm k).2 z, ?_⟩
  funext x y z
  rw [restrict_unit]
  refine (Fintype.sum_equiv e.symm _ (fun i : X × Y =>
    (if i.1 = x then 1 else 0) * (if i.2 = y then 1 else 0) * T i.1 i.2 z)
    fun _ => rfl).trans ?_
  simp [Fintype.sum_prod_type, ite_mul, mul_ite]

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

@[simp] theorem rank_reindex {X' Y' Z' : Type*} [Finite X'] [Finite Y']
    (e₁ : X ≃ X') (e₂ : Y ≃ Y') (e₃ : Z ≃ Z') (T : Tensor R X Y Z) :
    rank (reindex e₁ e₂ e₃ T) = rank T := by
  apply le_antisymm
  · exact rank_le_iff.mpr ((rank_spec T).reindex e₁ e₂ e₃)
  · have h := (rank_spec (reindex e₁ e₂ e₃ T)).reindex e₁.symm e₂.symm e₃.symm
    exact rank_le_iff.mpr (by simpa only [reindex_symm_reindex] using h)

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
