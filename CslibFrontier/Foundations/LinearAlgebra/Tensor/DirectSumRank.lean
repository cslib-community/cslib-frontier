/-
Copyright (c) 2026 Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Indicator

/-!
# Zero-`Real` Tensor Rank and Direct Sums of Matrix-Multiplication Tensors

Shared strictly zero-`Real`, zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
definitions and basic lemmas for the minimum bilinear rank of a finite-input order-3 tensor
(`Cslib.Tensor.rank`, factored out of `Foundations.LinearAlgebra.Tensor.AsymptoticRank` so
algebraic clients avoid pulling in `Real`) and sigma-typed direct sums of rectangular
matrix-multiplication tensors (`Cslib.Tensor.dsumMM`).

## Main definitions

* `Cslib.Tensor.rank`: least number of rank-one terms in a bilinear decomposition of a tensor with
  finite input index sets `[Finite X] [Finite Y]`.
* `Cslib.Tensor.dsumMM`: sigma-typed direct sum of a family of matrix-multiplication tensors
  `⟨a i, b i, c i⟩`.

## Main results

* `Cslib.Tensor.rank_spec`, `Cslib.Tensor.rank_le_iff`, `Cslib.Tensor.rank_reindex`,
  `Cslib.Tensor.rank_le_of_isRestriction`: attainment, upper-bound characterization, reindexing
  invariance, and restriction monotonicity for `Cslib.Tensor.rank`.
* `Cslib.Tensor.dsumMM_apply`, `Cslib.Tensor.dsumMM_apply_same`: pointwise formulas for `dsumMM`.
* `Cslib.Tensor.rank_dsumMM`: block-diagonal rank subadditivity across blocks of `dsumMM`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Tensor

open Matrix Finset

/-! ### Minimum bilinear tensor rank -/

section Rank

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

end Rank

/-! ### Direct sums of matrix-multiplication tensors -/

/-- Direct sum of a family of matrix-multiplication tensors `⟨a i, b i, c i⟩` indexed by
`Σ i : ι, Fin (a i) × Fin (b i)` on the left, `Σ i : ι, Fin (b i) × Fin (c i)` on the right, and
`Σ i : ι, Fin (a i) × Fin (c i)` on the output. -/
@[expose] def dsumMM {R : Type*} [Zero R] [One R] {ι : Type*} [DecidableEq ι]
    (a b c : ι → ℕ) :
    Tensor R (Σ i : ι, Fin (a i) × Fin (b i))
             (Σ i : ι, Fin (b i) × Fin (c i))
             (Σ i : ι, Fin (a i) × Fin (c i))
  | ⟨i, (p₁, q₁)⟩, ⟨j, (q₂, r₁)⟩, ⟨k, (p₂, r₂)⟩ =>
      if i = j ∧ j = k ∧ p₁.val = p₂.val ∧ q₁.val = q₂.val ∧ r₁.val = r₂.val then 1 else 0

@[simp] theorem dsumMM_apply {R : Type*} [Zero R] [One R] {ι : Type*} [DecidableEq ι]
    (a b c : ι → ℕ) (i j k : ι) (p₁ : Fin (a i)) (q₁ : Fin (b i))
    (q₂ : Fin (b j)) (r₁ : Fin (c j)) (p₂ : Fin (a k)) (r₂ : Fin (c k)) :
    dsumMM (R := R) a b c ⟨i, (p₁, q₁)⟩ ⟨j, (q₂, r₁)⟩ ⟨k, (p₂, r₂)⟩ =
      if i = j ∧ j = k ∧ p₁.val = p₂.val ∧ q₁.val = q₂.val ∧ r₁.val = r₂.val then 1 else 0 :=
  rfl

theorem dsumMM_apply_same {R : Type*} [Zero R] [One R] {ι : Type*} [DecidableEq ι]
    (a b c : ι → ℕ) (i : ι) (u : Fin (a i) × Fin (b i))
    (v : Fin (b i) × Fin (c i)) (w : Fin (a i) × Fin (c i)) :
    dsumMM (R := R) a b c ⟨i, u⟩ ⟨i, v⟩ ⟨i, w⟩ = mm (a i) (b i) (c i) u v w := by
  obtain ⟨p₁, q₁⟩ := u
  obtain ⟨q₂, r₁⟩ := v
  obtain ⟨p₂, r₂⟩ := w
  simp only [dsumMM_apply, mm_apply, true_and, Fin.ext_iff]

/-- Block-diagonal bilinear rank witness for `dsumMM`: if each block `mm (a i) (b i) (c i)` has
rank at most `r i`, then `dsumMM a b c` has rank at most `∑ i, r i`. -/
theorem rank_dsumMM {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    {a b c r : ι → ℕ} (hr : ∀ i : ι, Rank (r i) (mm (a i) (b i) (c i) : Tensor R _ _ _)) :
    Rank (∑ i : ι, r i) (dsumMM (R := R) a b c) := by
  classical
  choose α β γ hαβγ using hr
  let eqv : (Σ i : ι, Fin (r i)) ≃ Fin (∑ i : ι, r i) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  let A : Matrix (Fin (∑ i : ι, r i)) (Σ i : ι, Fin (a i) × Fin (b i)) R :=
    Matrix.of fun t ⟨i, u⟩ =>
      if h : (eqv.symm t).1 = i then α i (h ▸ (eqv.symm t).2) u else 0
  let B : Matrix (Fin (∑ i : ι, r i)) (Σ j : ι, Fin (b j) × Fin (c j)) R :=
    Matrix.of fun t ⟨j, v⟩ =>
      if h : (eqv.symm t).1 = j then β j (h ▸ (eqv.symm t).2) v else 0
  let C : Matrix (Σ k : ι, Fin (a k) × Fin (c k)) (Fin (∑ i : ι, r i)) R :=
    Matrix.of fun ⟨k, w⟩ t =>
      if h : (eqv.symm t).1 = k then γ k w (h ▸ (eqv.symm t).2) else 0
  refine ⟨A, B, C, ?_⟩
  funext ⟨i, u⟩ ⟨j, v⟩ ⟨k, w⟩
  rw [restrict_unit]
  refine (Fintype.sum_equiv eqv.symm _
    (fun s : Σ l : ι, Fin (r l) =>
      (if h1 : s.1 = i then α i (h1 ▸ s.2) u else 0) *
      (if h2 : s.1 = j then β j (h2 ▸ s.2) v else 0) *
      (if h3 : s.1 = k then γ k w (h3 ▸ s.2) else 0)) (fun _ => rfl)).trans ?_
  rw [Fintype.sum_sigma]
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      rw [Fintype.sum_eq_single i]
      · simp only [↓reduceDIte]
        have hpt := congrFun (congrFun (congrFun (hαβγ i) u) v) w
        rw [restrict_unit] at hpt
        rw [hpt]
        exact (dsumMM_apply_same a b c i u v w).symm
      · intro l hl
        simp [hl]
    · rw [Finset.sum_eq_zero]
      · rcases u with ⟨p₁, q₁⟩; rcases v with ⟨q₂, r₁⟩; rcases w with ⟨p₂, r₂⟩
        simp [dsumMM_apply, hik]
      · intro l _
        by_cases hli : l = i
        · subst hli; simp [hik]
        · simp [hli]
  · rw [Finset.sum_eq_zero]
    · rcases u with ⟨p₁, q₁⟩; rcases v with ⟨q₂, r₁⟩; rcases w with ⟨p₂, r₂⟩
      simp [dsumMM_apply, hij]
    · intro l _
      by_cases hli : l = i
      · subst hli; simp [hij]
      · simp [hli]

end Cslib.Tensor

end
