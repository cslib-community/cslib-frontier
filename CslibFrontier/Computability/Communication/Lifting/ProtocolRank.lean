/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Protocol
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-!
# Rank witnesses for search protocols

An algebraic tiling is a family of matrices summing to the all-ones matrix. Each tile may
report any answer that is valid throughout its support. If a matrix agrees on each answer's
valid entries with a matrix of rank at most `t`, the rank of the original matrix is at most
`t` times the total rank of the tiling. A deterministic protocol gives one tile per leaf,
even when rows or columns of the witness repeat the same input.

## Main results

* `Cslib.Communication.card_le_rank_of_diagonal_block` and
  `Cslib.Communication.rank_le_two_mul_card_of_zero_block` compare witness ranks across levels.
* `Cslib.Communication.rank_le_sum_rank_mul_of_tiling` bounds witness rank by tiling cost.
* `Cslib.Communication.Protocol.rank_le_leafCount_mul` applies the bound to leaf rectangles.
-/

public section

namespace Cslib.Communication

variable {A B F I : Type*} [Field F] [Finite B]

/-- A nonzero constant diagonal on the distinguished principal block contributes its full
cardinality to the witness rank, independently of all other entries. -/
theorem card_le_rank_of_diagonal_block [Finite A] [DecidableEq A] (M : Matrix A A F)
    (s : Finset A) {c : F} (hc : c ≠ 0)
    (h : ∀ a ∈ s, ∀ b ∈ s, M a b = if a = b then c else 0) : s.card ≤ M.rank := by
  rw [← Fintype.card_coe]
  refine Matrix.card_le_rank_of_submatrix_eq_diagonal M (fun a : s => a.val) (fun b : s => b.val)
    (d := fun _ => c) (fun _ => hc) ?_
  ext a b
  rw [Matrix.submatrix_apply, h _ a.property _ b.property, Matrix.diagonal_apply]
  simp only [Subtype.val_inj]

/-- A witness vanishing outside the rows and columns indexed by `s` has rank at most
twice their common cardinality. -/
theorem rank_le_two_mul_card_of_zero_block [Finite A] (M : Matrix A A F) (s : Finset A)
    (h : ∀ a ∉ s, ∀ b ∉ s, M a b = 0) : M.rank ≤ 2 * s.card := by
  classical
  let R : Matrix A A F := Matrix.of fun a b => if a ∈ s then M a b else 0
  have hR : R.rank ≤ s.card :=
    Matrix.rank_le_card_of_support_subset R s <|
      Function.support_subset_iff'.2 fun a ha => funext fun _ => ite_eq_right ha
  have hC : (M - R).rank ≤ s.card := by
    rw [← Matrix.rank_transpose]
    refine Matrix.rank_le_card_of_support_subset _ s <| Function.support_subset_iff'.2 ?_
    intro b hb
    funext a
    change M a b - R a b = 0
    by_cases ha : a ∈ s
    · simp [R, ha]
    · simp [R, ha, h a ha b hb]
  calc
    M.rank = (M - R + R).rank := by rw [sub_add_cancel]
    _ ≤ (M - R).rank + R.rank := Cslib.ForMathlib.Matrix.rank_add_le _ _
    _ ≤ 2 * s.card := (Nat.add_le_add hC hR).trans_eq (two_mul s.card).symm

open Cslib.ForMathlib in
/-- A witness that agrees with a rank-`≤ t` matrix on each tile has rank at most the
sum of the tile ranks times `t`. The tile supports may overlap. -/
theorem rank_le_sum_rank_mul_of_tiling [Fintype I] (M : Matrix A B F) (N T : I → Matrix A B F)
    {t : ℕ} (h : ∀ i a b, T i a b ≠ 0 → M a b = N i a b)
    (hsum : ∑ i, T i = Matrix.of fun _ _ => (1 : F)) (hN : ∀ i, (N i).rank ≤ t) :
    M.rank ≤ (∑ i, (T i).rank) * t := by
  let W (i : I) := Matrix.of fun a b => T i a b * N i a b
  have hM : M = ∑ i, W i := by
    ext a b
    rw [Matrix.sum_apply]
    calc
      M a b = (∑ i, T i a b) * M a b := by
        rw [← Matrix.sum_apply, hsum, Matrix.of_apply, one_mul]
      _ = ∑ i, W i a b := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : T i a b = 0
        · simp [W, hi]
        · exact congrArg (T i a b * ·) (h i a b hi)
  rw [hM, Finset.sum_mul]
  exact (Matrix.rank_finset_sum_le _ W).trans <| Finset.sum_le_sum fun i _ =>
    (Matrix.rank_hadamard_le (T i) (N i)).trans (Nat.mul_le_mul_left _ (hN i))

/-- When the protocol's answer selects a rank-`≤ t` matrix agreeing with the witness at
the current entry, each leaf accounts for at most `t` units of rank. -/
theorem Protocol.rank_le_leafCount_mul {X Y : Type*} (p : Protocol X Y I)
    (x : A → X) (y : B → Y) (M : Matrix A B F) (N : I → Matrix A B F) {t : ℕ}
    (h : ∀ a b, M a b = N (p.run (x a) (y b)) a b) (hN : ∀ i, (N i).rank ≤ t) :
    M.rank ≤ p.leafCount * t := by
  classical
  let T (i : Fin p.leafCount) : Matrix A B F :=
    Matrix.of fun a b => if p.leaf (x a) (y b) = i then 1 else 0
  have hT (i : Fin p.leafCount) : (T i).rank ≤ 1 := by
    let u (a : A) : F := if x a ∈ p.leafAlice i then 1 else 0
    let v (b : B) : F := if y b ∈ p.leafBob i then 1 else 0
    have hTv : T i = Matrix.vecMulVec u v := by
      ext a b
      simp only [T, Matrix.of_apply, Matrix.vecMulVec_apply, u, v, ite_mul, one_mul,
        zero_mul, ← ite_and, Protocol.leaf_eq_iff]
    rw [hTv]
    exact Matrix.rank_vecMulVec_le u v
  refine (rank_le_sum_rank_mul_of_tiling M (fun i => N (p.leafOutput i)) T ?_ ?_
    (fun i => hN (p.leafOutput i))).trans (Nat.mul_le_mul_right _ ?_)
  · intro i a b hi
    have heq : p.leaf (x a) (y b) = i := by
      by_contra hne
      exact hi (ite_eq_right hne)
    rw [h a b, p.run_eq_leafOutput_leaf, heq]
  · ext a b
    simp [Matrix.sum_apply, T]
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hT i)

end Cslib.Communication
