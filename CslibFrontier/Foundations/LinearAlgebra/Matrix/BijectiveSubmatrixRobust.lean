/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SubmatrixRobust
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Random
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

/-!
# Invertible submatrix-robust matrices

The restriction of a uniform matrix to any fixed block is uniform. The finite-field
rank bound from `Matrix.card_rank_le_mul_lt` therefore bounds the number of matrices
with a deficient block. A union bound over pairs of index sets still leaves an
invertible matrix whenever the bad fraction is less than one quarter.

## Main results

* `Matrix.exists_bijective_submatrixRobust_of_pow_le` works over every finite field.
* `Matrix.exists_bijective_submatrixRobust_sqrt` gives binary deficiency `⌊√(2 n + 3)⌋`,
  equal to `⌈√(2 n + 4)⌉ - 1`.
-/

public section

namespace Matrix

open Finset
open scoped Classical

variable {n : ℕ} {K : Type*} [Field K] [Fintype K]

/-- Count extensions of a block by exchanging its entries with those of an auxiliary matrix. -/
private theorem card_filter_submatrix_mul_le (S T : Set (Fin n))
    (L : Finset (Matrix S T K)) :
    #{A : Matrix (Fin n) (Fin n) K |
      A.submatrix (Subtype.val : S → Fin n) (Subtype.val : T → Fin n) ∈ L} *
      Fintype.card (Matrix S T K) ≤ #L * Fintype.card (Matrix (Fin n) (Fin n) K) := by
  classical
  let block (A : Matrix (Fin n) (Fin n) K) : Matrix S T K :=
    A.submatrix Subtype.val Subtype.val
  let pad (B : Matrix S T K) : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
    if hi : i ∈ S then if hj : j ∈ T then B ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  have hpad (A : Matrix (Fin n) (Fin n) K) (B : Matrix S T K) :
      block (A + pad B) = block A + B := by
    ext i j
    simp [block, pad, i.property, j.property]
  let swap (p : Matrix (Fin n) (Fin n) K × Matrix S T K) :=
    (block p.1, p.1 + pad p.2)
  have hinj : Function.Injective swap := by
    rintro ⟨A, B⟩ ⟨C, D⟩ h
    have h₁ : block A = block C := congrArg Prod.fst h
    have h₂ : A + pad B = C + pad D := congrArg Prod.snd h
    have h₃ := congrArg block h₂
    rw [hpad, hpad, h₁] at h₃
    obtain rfl := add_left_cancel h₃
    obtain rfl := add_right_cancel h₂
    rfl
  rw [← card_univ (α := Matrix S T K), ← card_univ (α := Matrix (Fin n) (Fin n) K),
    ← card_product, ← card_product]
  refine card_le_card_of_injOn swap (fun p hp => ?_) hinj.injOn
  exact mem_product.mpr ⟨(mem_filter.mp (mem_product.mp hp).1).2, mem_univ _⟩

/-- For a fixed square block the probability of deficiency greater than `t` is
strictly below `4 / q ^ ((t + 1) ^ 2)`. -/
private theorem card_deficient_block_mul_lt (S T : Set (Fin n)) (t : ℕ) :
    #{A : Matrix (Fin n) (Fin n) K |
      S.ncard = T.ncard ∧ A.blockRank S T + t < S.ncard} *
      Fintype.card K ^ ((t + 1) ^ 2) < 4 * Fintype.card (Matrix (Fin n) (Fin n) K) := by
  classical
  by_cases h : S.ncard = T.ncard ∧ t < S.ncard
  · let r := S.ncard - (t + 1)
    let L : Finset (Matrix S T K) := {B : Matrix S T K | B.rank ≤ r}
    let D : Finset (Matrix (Fin n) (Fin n) K) := {A |
      S.ncard = T.ncard ∧ A.blockRank S T + t < S.ncard}
    have hS : Fintype.card S - r = t + 1 := by
      rw [Set.fintypeCard_eq_ncard]
      unfold r
      omega
    have hT : Fintype.card T - r = t + 1 := by
      rw [Set.fintypeCard_eq_ncard, ← h.1]
      simpa only [Set.fintypeCard_eq_ncard] using hS
    have hcount := card_rank_le_mul_lt (m := S) (n := T) (K := K) r
    have hcard : Fintype.card (Matrix S T K) =
        Fintype.card K ^ (Fintype.card S * Fintype.card T) := by
      change Fintype.card (S → T → K) = _
      rw [Fintype.card_fun, Fintype.card_fun, ← pow_mul, mul_comm]
    rw [hS, hT, ← sq, ← hcard] at hcount
    have hext : #D * Fintype.card (Matrix S T K) ≤
        #L * Fintype.card (Matrix (Fin n) (Fin n) K) := by
      refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
        (card_filter_submatrix_mul_le S T L)
      intro A hA
      have hd := (mem_filter.mp hA).2.2
      rw [blockRank_eq_rank] at hd
      refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      unfold r
      omega
    refine Nat.lt_of_mul_lt_mul_right ?_ (a := Fintype.card (Matrix S T K))
    change #D * _ * _ < _
    rw [mul_right_comm #D]
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ hext) ?_
    rw [mul_right_comm #L, mul_right_comm 4]
    exact Nat.mul_lt_mul_of_pos_right hcount Fintype.card_pos
  · rw [filter_false_of_mem]
    · simp only [card_empty, zero_mul]
      positivity
    · intro A _ hA
      exact h ⟨hA.1, by have := hA.2; omega⟩

/-- A sufficient finite-field condition for simultaneous invertibility and square-block
robustness. The two factors of four come from the rank tail and the density of units. -/
theorem exists_bijective_submatrixRobust_of_pow_le (n t : ℕ)
    (h : 16 * 2 ^ n * 2 ^ n ≤ Fintype.card K ^ ((t + 1) ^ 2)) :
    ∃ A : Matrix (Fin n) (Fin n) K, Function.Bijective A.mulVec ∧ A.SubmatrixRobust t := by
  classical
  let D (p : Set (Fin n) × Set (Fin n)) : Finset (Matrix (Fin n) (Fin n) K) :=
    {A | p.1.ncard = p.2.ncard ∧ A.blockRank p.1 p.2 + t < p.1.ncard}
  let bad := univ.biUnion D
  let good := univ.image (fun A : GL (Fin n) K => A.val)
  have hgood : Fintype.card (Matrix (Fin n) (Fin n) K) ≤ 4 * #good := by
    have hi : Function.Injective (fun A : GL (Fin n) K => A.val) :=
      fun _ _ heq => Units.ext heq
    simpa only [good, card_image_of_injective _ hi, card_univ, Nat.card_eq_fintype_card] using
      card_matrix_le_four_mul_card_GL (K := K) n
  have hlt : #bad < #good := by
    refine Nat.lt_of_mul_lt_mul_right (a := Fintype.card K ^ ((t + 1) ^ 2)) ?_
    calc #bad * Fintype.card K ^ ((t + 1) ^ 2)
        ≤ (∑ p, #(D p)) * Fintype.card K ^ ((t + 1) ^ 2) :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ p, #(D p) * Fintype.card K ^ ((t + 1) ^ 2) := sum_mul ..
      _ < ∑ _p : Set (Fin n) × Set (Fin n), 4 * (4 * #good) :=
          sum_lt_sum_of_nonempty univ_nonempty fun p _ =>
            (card_deficient_block_mul_lt (K := K) p.1 p.2 t).trans_le (Nat.mul_le_mul_left 4 hgood)
      _ = #good * (16 * 2 ^ n * 2 ^ n) := by
          rw [sum_const, smul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_set,
            Fintype.card_fin]
          ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
  obtain ⟨A, hA, hbad⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨U, _, rfl⟩ := mem_image.mp hA
  refine ⟨U.val, ⟨mulVec_injective_iff_isUnit.mpr U.isUnit,
    mulVec_surjective_iff_isUnit.mpr U.isUnit⟩, fun S T hST => ?_⟩
  exact le_of_not_gt fun hgt => hbad <| mem_biUnion.mpr
    ⟨(S, T), mem_univ _, mem_filter.mpr ⟨mem_univ _, hST, hgt⟩⟩

/-- Invertible binary matrices with square-block deficiency at most `⌊√(2 n + 3)⌋`. -/
theorem exists_bijective_submatrixRobust_sqrt (n : ℕ) :
    ∃ A : Matrix (Fin n) (Fin n) (ZMod 2), Function.Bijective A.mulVec ∧
      A.SubmatrixRobust (Nat.sqrt (2 * n + 3)) := by
  refine exists_bijective_submatrixRobust_of_pow_le _ _ ?_
  rw [ZMod.card, show 16 = 2 ^ 4 by rfl, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := Nat.lt_succ_sqrt' (2 * n + 3); omega)

/-- The coarser deficiency used by the quantum frontier compiler. -/
theorem exists_bijective_submatrixRobust (n : ℕ) :
    ∃ N_mat : Matrix (Fin n) (Fin n) (ZMod 2),
      Function.Bijective N_mat.mulVec ∧
      N_mat.SubmatrixRobust (2 * (2 * Nat.sqrt n + 1)) := by
  obtain ⟨A, hA, hr⟩ := exists_bijective_submatrixRobust_sqrt n
  refine ⟨A, hA, hr.mono ?_⟩
  apply Nat.le_of_lt_succ
  rw [Nat.sqrt_lt]
  nlinarith [Nat.lt_succ_sqrt' n]

end Matrix
