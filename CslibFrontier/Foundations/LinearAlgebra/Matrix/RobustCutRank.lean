/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (normal form for flattenings of shared-index products)

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.RobustBlockRank

/-!
# Rank of a matrix of identity blocks under a norm error and a divisible error

The flattening of a product of shared indices across a cut is, after deleting zero rows and
columns, an all-ones matrix tensored with the identity of size `r`
[OpenAI2026ArithmeticTensorGeometry, §2]. This module abstracts that normal form.

A real matrix `Y` has *identity blocks* of size `r` indexed by a nonempty finite type `B` if:
* each block `β` is an `r × r` submatrix of `Y` equal to the identity;
* no entry of `Y` lies in two blocks;
* the blocks carry all of the squared Frobenius norm of `Y`, which is then `r · |B|`.

For such a `Y`, write `Y = Z + G + E`, where `Z` has entries in `2 ^ (-b) ℤ`, `G` has entries in
`2 ^ q ℤ`, and `‖E‖_F ≤ ε ‖Y‖_F` with `0 ≤ ε < 1`. The squared error on some block is at most
`ε ^ 2 r`. On that block, the identity-block bound `rank_bound_of_two_errors` applies, and the
rank of a submatrix is at most the rank of the whole. So the rank `R` of `Z` satisfies
`(1 - ε ^ 2) r (q - log₂ (1 + ε / √(1 - ε ^ 2))) ≤ (q + b) R`
[OpenAI2026ArithmeticTensorGeometry, Theorem 2.1].

## Main results

* `Cslib.ForMathlib.Matrix.rank_bound_of_identity_blocks`: the rank bound above.
* `Cslib.ForMathlib.Matrix.le_rank_of_identity_blocks`: with no denominators and no norm error
  (`b = 0`, `E = 0`) and `q ≥ 1`, the rank of `Z` is at least `r`. An arbitrarily large divisible
  error does not reduce the cut rank.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset

variable {m n B : Type*} [Fintype m] [Fintype n] [Fintype B]

/-- **Rank under a norm error and a divisible error**
[OpenAI2026ArithmeticTensorGeometry, Theorem 2.1], for a matrix `Y` of disjoint `r × r` identity
blocks indexed by a nonempty `B` that carry its squared Frobenius norm. If `Y = Z + G + E` with
`Z ∈ 2 ^ (-b) ℤ` and `G ∈ 2 ^ q ℤ` entrywise, `‖E‖_F ≤ ε ‖Y‖_F` and `0 ≤ ε < 1`, then every
`R ≥ rank Z` satisfies `(1 - ε ^ 2) r (q - log₂ (1 + ε / √(1 - ε ^ 2))) ≤ (q + b) R`. -/
theorem rank_bound_of_identity_blocks [Nonempty B] {r : ℕ} {Y : Matrix m n ℝ}
    (ρ : B → Fin r → m) (κ : B → Fin r → n)
    (hinj : Function.Injective fun x : B × Fin r × Fin r => (ρ x.1 x.2.1, κ x.1 x.2.2))
    (hblock : ∀ β, Y.submatrix (ρ β) (κ β) = 1)
    (hnorm : ∑ i, ∑ j, Y i j ^ 2 ≤ r * Fintype.card B)
    {Z G : Matrix m n ℤ} {E : Matrix m n ℝ} {b q R : ℕ} {ε : ℝ}
    (hY : ((2 : ℝ) ^ b)⁻¹ • Z.map (Int.cast : ℤ → ℝ) + (2 : ℝ) ^ q • G.map (Int.cast : ℤ → ℝ) +
      E = Y)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hE : ∑ i, ∑ j, E i j ^ 2 ≤ ε ^ 2 * ∑ i, ∑ j, Y i j ^ 2)
    (hR : (Z.map (Int.cast : ℤ → ℝ)).rank ≤ R) :
    (1 - ε ^ 2) * r * (q - Real.logb 2 (1 + ε / √(1 - ε ^ 2))) ≤ (q + b) * R := by
  classical
  -- the squared errors on the blocks sum to at most `‖E‖_F ^ 2`
  have hsplit : ∑ β, ∑ i, ∑ j, E (ρ β i) (κ β j) ^ 2 ≤ ∑ i, ∑ j, E i j ^ 2 := by
    calc ∑ β, ∑ i, ∑ j, E (ρ β i) (κ β j) ^ 2
        = ∑ x : B × Fin r × Fin r, E (ρ x.1 x.2.1) (κ x.1 x.2.2) ^ 2 := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ p ∈ univ.image fun x : B × Fin r × Fin r => (ρ x.1 x.2.1, κ x.1 x.2.2),
            E p.1 p.2 ^ 2 := by
          rw [sum_image fun x _ y _ hxy => hinj hxy]
      _ ≤ ∑ p : m × n, E p.1 p.2 ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => sq_nonneg _
      _ = ∑ i, ∑ j, E i j ^ 2 := Fintype.sum_prod_type' fun i j => E i j ^ 2
  -- hence some block has squared error at most `ε ^ 2 r`
  obtain ⟨β, -, hβ⟩ : ∃ β ∈ (univ : Finset B),
      ∑ i, ∑ j, E (ρ β i) (κ β j) ^ 2 ≤ ε ^ 2 * (r : ℝ) := by
    refine exists_le_of_sum_le univ_nonempty ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    nlinarith [hsplit, hE, hnorm, sq_nonneg ε]
  have hYβ : ((2 : ℝ) ^ b)⁻¹ • (Z.submatrix (ρ β) (κ β)).map (Int.cast : ℤ → ℝ) +
      (2 : ℝ) ^ q • (G.submatrix (ρ β) (κ β)).map (Int.cast : ℤ → ℝ) +
      E.submatrix (ρ β) (κ β) = 1 := by
    rw [← hblock β, ← hY]
    rfl
  have hRβ : ((Z.submatrix (ρ β) (κ β)).map (Int.cast : ℤ → ℝ)).rank ≤ R :=
    (rank_submatrix_le_of_finite_width (Z.map (Int.cast : ℤ → ℝ)) (ρ β) (κ β)).trans hR
  simpa using rank_bound_of_two_errors hYβ hε0 hε1 (by simpa using hβ) hRβ

/-- **Undiminished cut rank.** In the setting of `rank_bound_of_identity_blocks` with no
denominators and no norm error, `Y = Z + 2 ^ q • G` with `q ≥ 1` forces `rank Z ≥ r`, however
large `G` is. -/
theorem le_rank_of_identity_blocks [Nonempty B] {r : ℕ} {Y : Matrix m n ℝ}
    (ρ : B → Fin r → m) (κ : B → Fin r → n)
    (hinj : Function.Injective fun x : B × Fin r × Fin r => (ρ x.1 x.2.1, κ x.1 x.2.2))
    (hblock : ∀ β, Y.submatrix (ρ β) (κ β) = 1)
    (hnorm : ∑ i, ∑ j, Y i j ^ 2 ≤ r * Fintype.card B)
    {Z G : Matrix m n ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hY : Z.map (Int.cast : ℤ → ℝ) + (2 : ℝ) ^ q • G.map (Int.cast : ℤ → ℝ) = Y) :
    r ≤ (Z.map (Int.cast : ℤ → ℝ)).rank := by
  have h := rank_bound_of_identity_blocks (Z := Z) (G := G) (E := 0) (b := 0) (q := q)
    (R := (Z.map (Int.cast : ℤ → ℝ)).rank) (ε := 0) ρ κ hinj hblock hnorm
    (by simpa using hY) le_rfl one_pos (by simp) le_rfl
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  simp at h
  have h' : (r : ℝ) ≤ (Z.map (Int.cast : ℤ → ℝ)).rank := le_of_mul_le_mul_left (by linarith) hq'
  exact_mod_cast h'

/-- Two `1 × 1` identity blocks on the diagonal of the identity with two rows satisfy the
hypotheses of `le_rank_of_identity_blocks` with `r = 1`, so for `q = 1` any integer `Z`, `G` with
`Z + 2 • G = 1` have `rank Z ≥ 1`. -/
private example {Z G : Matrix (Fin 2) (Fin 2) ℤ}
    (hY : Z.map (Int.cast : ℤ → ℝ) + (2 : ℝ) ^ 1 • G.map (Int.cast : ℤ → ℝ) = 1) :
    1 ≤ (Z.map (Int.cast : ℤ → ℝ)).rank :=
  le_rank_of_identity_blocks (B := Fin 2) (r := 1) (fun β _ => β) (fun β _ => β)
    (fun x y h => by
      obtain ⟨β, i, j⟩ := x
      obtain ⟨β', i', j'⟩ := y
      simp only [Prod.mk.injEq] at h
      rw [Subsingleton.elim i i', Subsingleton.elim j j', h.1])
    (fun β => by ext i j; simp [Subsingleton.elim i j, _root_.Matrix.one_apply])
    (by simp [_root_.Matrix.one_apply]) le_rfl hY

end Cslib.ForMathlib.Matrix
