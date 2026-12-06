/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The flattening bound for matrix multiplication

A bilinear algorithm for `p × q` by `q × r` matrix multiplication, over a nontrivial commutative
ring, needs at least `p r` multiplications (`Cslib.Tensor.mul_le_of_rank_mm`), one for each entry
of the product. The `p r` output coordinates of `⟨p, q, r⟩` are bilinear forms, and each is a
combination of the `s` rank-one forms of a decomposition. Evaluating the output coordinates on
the inputs `e_{i 0}` and `e_{0 k}` gives an identity minor of order `p r`. Every such minor
of a decomposition with `s` simple terms factors through `s` coordinates.

## Main results

* `Cslib.Tensor.Rank.rank_flattening_submatrix_le` bounds any selected flattening submatrix.
* `Cslib.Tensor.mm_output_minor` exhibits the identity minor of matrix multiplication.
* `Cslib.Tensor.mul_le_of_rank_mm`: `Rank s (mm p q r)` with `0 < q` gives `p * r ≤ s`.
* `Cslib.Tensor.mul_self_le_of_rank_mm`: `Rank s (mm v v v)` gives `v * v ≤ s`.
-/

public section

namespace Cslib.Tensor

variable {K : Type*} [CommRing K] [Nontrivial K]

/-- Every output flattening submatrix of a rank-`s` tensor has matrix rank at most `s`.
The row and column selectors may repeat. -/
theorem Rank.rank_flattening_submatrix_le {X Y Z I J : Type*} [Finite J] {s : ℕ}
    {T : Tensor K X Y Z} (h : Rank s T) (rows : I → Z) (left : J → X) (right : J → Y) :
    (Matrix.of fun i j => T (left j) (right j) (rows i)).rank ≤ s := by
  classical
  obtain ⟨α, β, γ, heq⟩ := h
  let A : Matrix I (Fin s) K := Matrix.of fun i k => γ (rows i) k
  let B : Matrix (Fin s) J K := Matrix.of fun k j => α k (left j) * β k (right j)
  have hfac : (Matrix.of fun i j => T (left j) (right j) (rows i)) = A * B := by
    ext i j
    rw [← heq, Matrix.of_apply, restrict_unit, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by simp only [A, B, Matrix.of_apply]; ring
  rw [hfac]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using Matrix.rank_le_card_width A)

section

variable {R : Type*} [Zero R] [One R]

/-- Fixing the shared inner index gives an identity minor on the output coordinates. -/
theorem mm_output_minor (p q r : ℕ) (j : Fin q) :
    (Matrix.of fun (z z' : Fin p × Fin r) => (mm p q r : Tensor R _ _ _)
      (z'.1, j) (j, z'.2) z) = 1 := by
  ext x y
  simp only [Matrix.of_apply, mm_apply, Matrix.one_apply]
  grind [Prod.ext_iff]

end

/-- **The flattening bound.** A rank decomposition of `⟨p, q, r⟩` with `q ≥ 1` has at least `p r`
terms. -/
theorem mul_le_of_rank_mm {p q r s : ℕ} (hq : 0 < q) (h : Rank s (mm p q r : Tensor K _ _ _)) :
    p * r ≤ s := by
  let j : Fin q := ⟨0, hq⟩
  have hle := h.rank_flattening_submatrix_le (id : Fin p × Fin r → _)
    (fun z : Fin p × Fin r => (z.1, j)) (fun z => (j, z.2))
  simpa only [id_eq, mm_output_minor, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin]
    using hle

/-- A rank decomposition of `⟨v, v, v⟩` has at least `v ^ 2` terms. -/
theorem mul_self_le_of_rank_mm {v s : ℕ} (h : Rank s (mm v v v : Tensor K _ _ _)) : v * v ≤ s := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp
  · exact mul_le_of_rank_mm hv h

end Cslib.Tensor
