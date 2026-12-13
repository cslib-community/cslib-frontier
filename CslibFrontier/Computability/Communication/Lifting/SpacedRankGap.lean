/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.Multilinear
public import Mathlib.LinearAlgebra.Matrix.Rank
public import CslibFrontier.Computability.Communication.Lifting.BalancedCorrelation
import CslibFrontier.Computability.Communication.Lifting.SpacedAlternatingTree
import CslibFrontier.Computability.Communication.Lifting.ProtocolRank
import CslibFrontier.Computability.Communication.Lifting.SpacedTensorLevels
import Mathlib.Tactic.Ring

/-!
# From multilinear degree to rank with a fixed index gadget

Suppose a polynomial with nonzero full coefficient agrees on each answer set with
a polynomial missing at least `d` variables per monomial. We exhibit a matrix on repeated
inputs to the balanced eight-letter index gadget. If `k` times a common upper bound on
the local ranks covers its rank, then `2 ^ (d / 12) ≤ 18 * k`, over the original field.

In the tensor bases of the alternating tree, a monomial missing `a` variables only contributes
at pairs of levels summing to `2 * K + a`. Thus the full coefficient gives a diagonal block,
whereas each local matrix is supported on high rows or high columns. Choose `K` by counting
levels. Only the auxiliary matrix grows with the degree. The communicated letters stay fixed.

## Main result

* `Cslib.Communication.Lifting.Spaced.exists_rank_gap` constructs the rank witness, including
  the two local input maps. The quantitative conclusion uses natural numbers throughout.
-/

public section

namespace Cslib.Communication.Lifting.Spaced

open Finset

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F] {H K : ℕ}

private def monomialMatrix (G : Vertex H → Vertex H → Bool)
    (W : ℕ → Matrix (Vertex H) (Vertex H) F) (K : ℕ) (S : Finset ι) :
    Matrix (ι → Vertex H) (ι → Vertex H) F :=
  Matrix.of fun a b =>
    witness ι W K a b * ∏ i ∈ S, (if G (a i) (b i) then (1 : F) else 0)

private def lifted (G : Vertex H → Vertex H → Bool)
    (W : ℕ → Matrix (Vertex H) (Vertex H) F) (K : ℕ) (c : Finset ι → F) :=
  ∑ S, c S • monomialMatrix G W K S

private theorem lifted_apply (G : Vertex H → Vertex H → Bool)
    (W : ℕ → Matrix (Vertex H) (Vertex H) F) (K : ℕ) (c : Finset ι → F)
    (a b : ι → Vertex H) :
    lifted G W K c a b = witness ι W K a b * evalMultilinear c (fun i => G (a i) (b i)) := by
  rw [lifted, Matrix.sum_apply, evalMultilinear, Finset.mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, monomialMatrix, Matrix.of_apply, mul_left_comm]

private theorem transform_apply (G : Vertex H → Vertex H → Bool)
    (W : ℕ → Matrix (Vertex H) (Vertex H) F) (K : ℕ) (c : Finset ι → F)
    (L R : Matrix (ι → Vertex H) (ι → Vertex H) F) (a b : ι → Vertex H) :
    (L * lifted G W K c * R) a b =
      ∑ S, c S * (L * monomialMatrix G W K S * R) a b := by
  rw [lifted, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

private theorem rank_transport {A : Type*} [Fintype A] [DecidableEq A]
    (L R L' R' : Matrix A A F) (hL : L' * L = 1) (hR : R * R' = 1) (M : Matrix A A F) :
    (L * M * R).rank = M.rank := by
  refine le_antisymm ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)) ?_
  have h : L' * (L * M * R) * R' = M := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc (L * M), hR, Matrix.mul_one, ← Matrix.mul_assoc,
      hL, Matrix.one_mul]
  calc
    M.rank = (L' * (L * M * R) * R').rank := congrArg Matrix.rank h.symm
    _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

private theorem rank_ratio {a s t m k : ℕ}
    (hs : 0 < s) (ht : t * 9 ^ (6 * a) ≤ s * 8 ^ (6 * a) * 9)
    (hm : s ≤ m) (hk : m ≤ k * (2 * t)) : 2 ^ a ≤ 18 * k := by
  have hpow : 2 ^ a * 8 ^ (6 * a) ≤ 9 ^ (6 * a) := by
    rw [pow_mul, pow_mul 9, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_right _ (show 0 < s * 8 ^ (6 * a) from
    Nat.mul_pos hs (Nat.pow_pos (by decide)))
  calc
    2 ^ a * (s * 8 ^ (6 * a)) = s * (2 ^ a * 8 ^ (6 * a)) := by ring
    _ ≤ s * 9 ^ (6 * a) := Nat.mul_le_mul_left s hpow
    _ ≤ k * (2 * t) * 9 ^ (6 * a) := Nat.mul_le_mul_right _ (hm.trans hk)
    _ = 2 * k * (t * 9 ^ (6 * a)) := by ring
    _ ≤ 2 * k * (s * 8 ^ (6 * a) * 9) := Nat.mul_le_mul_left _ ht
    _ = 18 * k * (s * 8 ^ (6 * a)) := by ring

omit [DecidableEq ι] in
/-- An all-field rank witness from a degree gap. The restriction maps may repeat rows and
columns. In particular any cover of the rank by `k` local rank budgets costs exponentially
many terms in `d`. -/
theorem exists_rank_gap {I : Type*} {d : ℕ} (c : Finset ι → F) (e : I → Finset ι → F)
    (hc : c univ ≠ 0) (he : ∀ i S, Fintype.card ι < S.card + d → e i S = 0) :
    ∃ (A : Type u) (_ : Fintype A) (x : A → ι → Fin 8) (y : A → ι → BalancedTable (Fin 8))
      (M : Matrix A A F) (N : I → Matrix A A F) (r : ℕ),
      (∀ a b i, evalMultilinear c (fun j => decide (x a j ∈ (y b j).val)) =
        evalMultilinear (e i) (fun j => decide (x a j ∈ (y b j).val)) → M a b = N i a b) ∧
      (∀ i, (N i).rank ≤ r) ∧ ∀ k : ℕ, M.rank ≤ k * r → 2 ^ (d / 12) ≤ 18 * k := by
  classical
  obtain ⟨H, k, hk, hs, ht⟩ := exists_level_count ι (6 * (d / 12))
  obtain ⟨x, y, L, R, W, L', R', hL, hR, hd, hu⟩ := exists_alternatingTree F H
  let G := fun a b => decide (x a ∈ (y b).val)
  let U := tensorMatrix (fun _ : ι => L)
  let V := tensorMatrix (fun _ : ι => R)
  let M := lifted (ι := ι) G W k
  let tail := univ.filter fun a : ι → Vertex H => k + 6 * (d / 12) ≤ wt a
  have hr (p : Finset ι → F) : (U * M p * V).rank = (M p).rank := by
    apply rank_transport U V (tensorMatrix (fun _ : ι => L')) (tensorMatrix (fun _ : ι => R'))
    · simp only [U, tensorMatrix_mul, hL, tensorMatrix_one]
    · simp only [V, tensorMatrix_mul, hR, tensorMatrix_one]
  refine ⟨ι → Vertex H, inferInstance, fun a j => x (a j), fun b j => y (b j),
    M c, fun i => M (e i), 2 * tail.card, ?_, ?_, ?_⟩
  · intro a b i hi
    dsimp only [M]
    rw [lifted_apply, lifted_apply]
    exact congrArg (witness ι W k a b * ·) hi
  · intro i
    rw [← hr]
    apply rank_le_two_mul_card_of_zero_block _ tail
    intro a ha b hb
    simp only [tail, mem_filter, mem_univ, true_and] at ha hb
    rw [show M (e i) = lifted G W k (e i) from rfl, transform_apply]
    refine sum_eq_zero fun S _ => ?_
    by_cases h : Fintype.card ι < S.card + d
    · rw [he i S h, zero_mul]
    · apply mul_eq_zero_of_right
      exact witness_zero (G := G) hk hd hu S a b (by omega)
  · intro l hl
    apply rank_ratio hs ht _ hl
    rw [← hr]
    apply card_le_rank_of_diagonal_block _ _ hc
    intro a ha b hb
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    rw [show M c = lifted G W k c from rfl, transform_apply, sum_eq_single univ]
    · unfold monomialMatrix U V
      rw [witness_full (G := G) hk hd]
      simp [ha']
    · intro S _ hS
      have hlt : S.card < Fintype.card ι := by
        simpa using card_lt_card (ssubset_univ_iff.mpr hS)
      apply mul_eq_zero_of_right
      exact witness_zero (G := G) hk hd hu S a b (by omega)
    · simp

end Cslib.Communication.Lifting.Spaced
