/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.Chebotarev
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import CslibFrontier.Foundations.Data.Nat.Choose.Two
import CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.PositiveChar
import CslibFrontier.Tactic.SumRing
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# DFT matrix rigidity pincer and `{-1, 0, 1}` rational cyclotomic descent

Purely algebraic formalization (without `Real` or `Complex`) of rank-`1` and all-rank rigidity
bounds for discrete Fourier transform matrices `Matrix.rootDFTMatrix`:

1. **Discrete Reiman pair counting and `C_6`-spike upper bound:** Every totally regular matrix
   obeys the convex-binomial and quadratic Reiman rank-`1` rigidity lower bounds, while every
   `rootDFTMatrix K n ζ` (`3 ≤ n`) obeys a universal rank-`1` upper bound strictly below
   `(n - 1) ^ 2`.
2. **Small exact rigidities and composite separations:** Exact all-field rank-`1` rigidities at
   `n ∈ {2, 3, 4, 5}`, strict sub-Reiman separation of composite `n ∈ {4, 6}` from all totally
   regular matrices, and Pillai periodic row-folding upper bounds for composite `a * b`.
3. **All-rank Shokrollahi–Spielman–Stemann lower bound and rational descent:** The all-rank
   convex-binomial rigidity lower bound for prime `rootDFTMatrix K p ζ` over characteristic zero
   descends via the cyclotomic power basis of `ℚ(ζ_p)` to the explicit parameter-free
   `{-1, 0, 1}` rational matrix `Matrix.cyclotomicPrimeDFTSquare ℚ p`.

## Main definitions

* `Matrix.balancedChooseSum`: convex minimum of `∑ i : Fin N, (c i).choose r` at fixed total `U`.
* `Matrix.sssChooseSum`: Shokrollahi–Spielman–Stemann convex-binomial sum for an `n × n` matrix
  with `s` modified entries at rank `r`.
* `Matrix.cyclotomicBasisCoeff`: `{-1, 0, 1}` coefficient of `ζ ^ e` in the power basis
  `1, ζ, …, ζ ^ (p - 2)` modulo `Φ_p`.
* `Matrix.cyclotomicPrimeDFT`: computable `{-1, 0, 1}` Galois power-basis expansion of prime
  `DFT_p`.
* `Matrix.cyclotomicPrimeDFTSquare`: square `((p - 1) * p) × ((p - 1) * p)` `{-1, 0, 1}` matrix
  tiling `p - 1` horizontal copies of `cyclotomicPrimeDFT`.

## Main results

* `Matrix.IsTotallyRegular.choose_two_sub_rigidity_one_le`: discrete Reiman rank-`1` lower bound
  for totally regular matrices.
* `Matrix.rigidity_one_rootDFTMatrix_le_spike`: universal `C_6`-spike rank-`1` upper bound for
  `rootDFTMatrix`.
* `Matrix.rigidity_one_rootDFTMatrix_two`, `Matrix.rigidity_one_rootDFTMatrix_three`,
  `Matrix.rigidity_one_rootDFTMatrix_five`,
  `Matrix.rigidity_one_rootDFTMatrix_four_lt_totallyRegular`,
  `Matrix.rigidity_one_rootDFTMatrix_six_lt_totallyRegular`: exact rank-`1` rigidities at
  `n ∈ {2, 3, 4, 5}` and strict sub-Reiman composite separation at `n ∈ {4, 6}`.
* `Matrix.rigidity_rootDFTMatrix_mul_le_pillai`: Pillai composite periodic row-folding bound.
* `Matrix.rootDFTMatrix_prime_choose_rigidity_lb`: all-rank Shokrollahi–Spielman–Stemann
  convex-binomial lower bound for prime `rootDFTMatrix`.
* `Matrix.cyclotomicPrimeDFTSquare_choose_rigidity_lb`: unconditional all-rank rigidity lower
  bound for `cyclotomicPrimeDFTSquare ℚ p`.

## Implementation notes

* The convex-binomial sums `Matrix.balancedChooseSum` and `Matrix.sssChooseSum` are `@[expose]`
  `abbrev`s so statements avoid inline `let` bindings while remaining definitionally identical to
  the expanded arithmetic expressions.
* Linear-rank (`r = Θ(p)`) Valiant rigidity for prime `DFT_p` remains open.

## References

* M. A. Shokrollahi, D. A. Spielman, and V. Stemann, *A remark on matrix rigidity*, Inform.
  Process. Lett. 64(6):283–285, 1997 (exact locator not verified offline).
-/

assert_not_exists Real

public section

namespace Matrix

open scoped BigOperators

/-- Minimum of `∑ i : Fin N, (c i).choose r` over `N` nonnegative integers summing to `U`,
attained by distributing `U` evenly between `U / N` and `U / N + 1`. -/
abbrev balancedChooseSum (N U r : ℕ) : ℕ :=
  (N - U % N) * (U / N).choose r + (U % N) * (U / N + 1).choose r

/-- Shokrollahi–Spielman–Stemann convex-binomial sum for an `n × n` matrix with `s` modified
entries at rank `r`: `(n - s % n) * C(n - s / n, r + 1) + (s % n) * C(n - s / n - 1, r + 1)`. -/
abbrev sssChooseSum (n s r : ℕ) : ℕ :=
  (n - s % n) * (n - s / n).choose (r + 1) + (s % n) * (n - s / n - 1).choose (r + 1)

section ReimanAndCounting

private theorem choose_succ_supporting_line (x q r : ℕ) :
    ((q.choose (r + 1) : ℕ) : ℤ) + ((x : ℤ) - (q : ℤ)) * ((q.choose r : ℕ) : ℤ) ≤
      ((x.choose (r + 1) : ℕ) : ℤ) := by
  have hbounds : ∀ a d : ℕ,
      (d : ℤ) * ((a.choose r : ℕ) : ℤ) ≤
        (((a + d).choose (r + 1) : ℕ) : ℤ) - ((a.choose (r + 1) : ℕ) : ℤ) ∧
      (((a + d).choose (r + 1) : ℕ) : ℤ) - ((a.choose (r + 1) : ℕ) : ℤ) ≤
        (d : ℤ) * (((a + d).choose r : ℕ) : ℤ) := fun a d => by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc]
      have hstep : (((a + d + 1).choose (r + 1) : ℕ) : ℤ) =
          (((a + d).choose (r + 1) : ℕ) : ℤ) + (((a + d).choose r : ℕ) : ℤ) := by
        rw [Nat.choose_succ_succ (a + d) r]
        push_cast
        ring
      have hlo : ((a.choose r : ℕ) : ℤ) ≤ (((a + d).choose r : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (Nat.choose_le_choose r (Nat.le_add_right a d))
      have hhi : (((a + d).choose r : ℕ) : ℤ) ≤ (((a + d + 1).choose r : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (Nat.choose_le_choose r (Nat.le_succ (a + d)))
      have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg d
      have hmul_hi : (d : ℤ) * (((a + d).choose r : ℕ) : ℤ) ≤
          (d : ℤ) * (((a + d + 1).choose r : ℕ) : ℤ) := mul_le_mul_of_nonneg_left hhi hd0
      rw [hstep, Nat.cast_add, Nat.cast_one]
      exact ⟨by linarith only [ih.left, hlo], by linarith only [ih.right, hhi, hmul_hi]⟩
  rcases le_total q x with hqx | hxq
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqx
    have h := (hbounds q d).left
    push_cast at h ⊢
    linarith only [h]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxq
    have h := (hbounds x d).right
    push_cast at h ⊢
    linarith only [h]

private theorem convex_sum_choose_succ_lb {N : ℕ} (c : Fin N → ℕ) (r U : ℕ)
    (hU : ∑ i : Fin N, c i = U) :
    balancedChooseSum N U (r + 1) ≤ ∑ i : Fin N, (c i).choose (r + 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hU0 : U = 0 := by simpa using hU.symm
    subst hU0
    simp [balancedChooseSum]
  · let q := U / N
    have hrem_le : U % N ≤ N := (Nat.mod_lt U hNpos).le
    have hdiv : N * q + U % N = U := Nat.div_add_mod U N
    have hsum_z : ∑ i : Fin N,
        (((q.choose (r + 1) : ℕ) : ℤ) + ((c i : ℤ) - (q : ℤ)) * ((q.choose r : ℕ) : ℤ)) ≤
        ∑ i : Fin N, (((c i).choose (r + 1) : ℕ) : ℤ) :=
      Finset.sum_le_sum fun i _ => choose_succ_supporting_line (c i) q r
    have hlhs : ∑ i : Fin N,
        (((q.choose (r + 1) : ℕ) : ℤ) + ((c i : ℤ) - (q : ℤ)) * ((q.choose r : ℕ) : ℤ)) =
        ((balancedChooseSum N U (r + 1) : ℕ) : ℤ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, balancedChooseSum,
        Nat.choose_succ_succ q r]
      have hU_eq : ∑ i : Fin N, (c i : ℤ) = (U : ℤ) := by
        rw [← Nat.cast_sum, hU]
      rw [hU_eq]
      have hdiv_z : (N : ℤ) * (q : ℤ) + ((U % N : ℕ) : ℤ) = (U : ℤ) := by exact_mod_cast hdiv
      have hsub_z : (((N - U % N : ℕ) : ℤ)) = (N : ℤ) - ((U % N : ℕ) : ℤ) :=
        Int.ofNat_sub hrem_le
      rw [Nat.cast_add, Nat.cast_mul, hsub_z, Nat.cast_mul, Nat.cast_add]
      linear_combination (q.choose r : ℤ) * hdiv_z.symm
    rw [hlhs, ← Nat.cast_sum] at hsum_z
    exact Int.ofNat_le.mp hsum_z

private theorem sum_clean_choose_le_of_isTotallyRegular {K : Type*} [Field K] [DecidableEq K]
    {m n r : ℕ} {A B : Matrix (Fin m) (Fin n) K} (hA : A.IsTotallyRegular) (hB : B.rank ≤ r) :
    (∑ i : Fin m, ((Finset.univ.filter fun j : Fin n => A i j = B i j).card).choose (r + 1)) ≤
      r * n.choose (r + 1) := by
  classical
  -- Double-count `(i, J)` with `|J| = r + 1` where `A` and `B` agree on `{i} × J`.
  have hrow : ∀ i : Fin m,
      ((Finset.univ.filter fun j : Fin n => A i j = B i j).card).choose (r + 1) =
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (r + 1),
          if ∀ j ∈ J, A i j = B i j then 1 else 0 := fun i => by
    rw [← Finset.card_powersetCard, ← Finset.card_filter]
    congr 1
    ext J
    simp [Finset.subset_iff, and_comm]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  -- Each `(r + 1)`-subset of columns agrees in at most `r` rows, else `B` has a nonsingular
  -- `(r + 1) × (r + 1)` submatrix contradicting `B.rank ≤ r`.
  have hcol_bound : ∀ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (r + 1),
      (∑ i : Fin m, if ∀ j ∈ J, A i j = B i j then 1 else 0) ≤ r := by
    intro J hJ
    have hsum_card : (Finset.univ.filter fun i : Fin m => ∀ j ∈ J, A i j = B i j).card =
        ∑ i : Fin m, if ∀ j ∈ J, A i j = B i j then 1 else 0 := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : ∀ j ∈ J, A i j = B i j <;> simp [h]
    rw [← hsum_card]
    by_contra hgt
    push Not at hgt
    obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hgt
    have hJ_card : J.card = r + 1 := (Finset.mem_powersetCard.mp hJ).right
    let eI : Fin (r + 1) ≃ {i : Fin m // i ∈ I} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hI_card])
    let eJ : Fin (r + 1) ≃ {j : Fin n // j ∈ J} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hJ_card])
    let f : Fin (r + 1) → Fin m := fun a => (eI a).val
    let g : Fin (r + 1) → Fin n := fun b => (eJ b).val
    have hf : Function.Injective f := Subtype.val_injective.comp eI.injective
    have hg : Function.Injective g := Subtype.val_injective.comp eJ.injective
    have hsub_eq : B.submatrix f g = A.submatrix f g := by
      ext a b
      have hi := (Finset.mem_filter.mp (hI_sub (eI a).property)).right
      exact (hi (g b) (eJ b).property).symm
    have hdet : (B.submatrix f g).det ≠ 0 := by
      rw [hsub_eq]
      exact hA (r + 1) f g hf hg
    have hrk_eq : (B.submatrix f g).rank = r + 1 :=
      (Matrix.rank_of_det_ne_zero hdet).trans (Fintype.card_fin (r + 1))
    have hrk_le : (B.submatrix f g).rank ≤ r := (Matrix.rank_submatrix_le B f g).trans hB
    omega
  calc ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (r + 1),
        ∑ i : Fin m, (if ∀ j ∈ J, A i j = B i j then 1 else 0)
      ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n)).powersetCard (r + 1), r :=
        Finset.sum_le_sum hcol_bound
    _ = r * n.choose (r + 1) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_comm]

private theorem sum_clean_add_diffCount {α : Type*} [DecidableEq α] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) α) :
    (∑ i : Fin m, (Finset.univ.filter fun j : Fin n => A i j = B i j).card) + diffCount A B =
      m * n := by
  rw [diffCount_eq_sum, ← Finset.sum_add_distrib]
  have hrow : ∀ i : Fin m,
      (Finset.univ.filter fun j : Fin n => A i j = B i j).card +
        (Finset.univ.filter fun j : Fin n => A i j ≠ B i j).card = n := fun i => by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ j : Fin n,
        (if A i j = B i j then 1 else 0) + (if A i j ≠ B i j then 1 else 0) = 1 := fun j => by
      by_cases h : A i j = B i j <;> simp [h]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end ReimanAndCounting

section AllFieldRigidity

variable {K : Type*} [Field K]

/-- Discrete Reiman pair bound and quadratic rank-`1` rigidity bound for every totally regular
`m × n` matrix over any field `K`. -/
theorem IsTotallyRegular.choose_two_sub_rigidity_one_le {m n : ℕ}
    (hn : 1 ≤ n) {A : Matrix (Fin m) (Fin n) K} (hA : A.IsTotallyRegular) :
    balancedChooseSum n (m * n - A.rigidity 1) 2 ≤ m.choose 2 ∧
      (m * n - A.rigidity 1) * (m * n - A.rigidity 1 - n) ≤ n * m * (m - 1) := by
  classical
  set u := m * n - A.rigidity 1
  obtain ⟨B, hBrank, hBdiff⟩ := exists_rigidity_eq A 1
  have hBt_rank : Bᵀ.rank ≤ 1 := (Matrix.rank_transpose B).trans_le hBrank
  have hdiff_t : diffCount Aᵀ Bᵀ = A.rigidity 1 := by
    rw [← hBdiff, diffCount_eq_card_filter, diffCount_eq_card_filter]
    refine Finset.card_bij (fun p _ => (p.snd, p.fst))
      (fun p hp => by
        have hne := (Finset.mem_filter.mp hp).right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp => ⟨(p.snd, p.fst), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).right⟩, rfl⟩)
  -- Apply discrete convexity to the column clean-entry counts of `A` vs `B`.
  let c : Fin n → ℕ := fun j => (Finset.univ.filter fun i : Fin m => Aᵀ j i = Bᵀ j i).card
  have hU_eq : ∑ j : Fin n, c j = u := by
    have hsum := sum_clean_add_diffCount Aᵀ Bᵀ
    rw [hdiff_t, mul_comm n m] at hsum
    dsimp only [u, c]
    omega
  have hreiman : balancedChooseSum n u 2 ≤ m.choose 2 :=
    (convex_sum_choose_succ_lb c 1 u hU_eq).trans
      ((sum_clean_choose_le_of_isTotallyRegular hA.transpose hBt_rank).trans_eq (one_mul _))
  refine ⟨hreiman, ?_⟩
  -- Deduce the quadratic inequality `u * (u - n) ≤ n * m * (m - 1)` from `2 * n * hreiman`.
  by_cases hun : u < n
  · rw [Nat.sub_eq_zero_of_le hun.le, mul_zero]
    exact Nat.zero_le _
  · push Not at hun
    have hmul : 2 * n * balancedChooseSum n u 2 ≤ 2 * n * m.choose 2 :=
      Nat.mul_le_mul_left (2 * n) hreiman
    have hrhs : 2 * n * m.choose 2 = n * m * (m - 1) := by
      calc 2 * n * m.choose 2 = n * (2 * m.choose 2) := by ring
        _ = n * (m * (m - 1)) := by rw [Nat.two_mul_choose_two m]
        _ = n * m * (m - 1) := by ring
    rw [hrhs] at hmul
    let q := u / n
    let rem := u % n
    have hq1 : 1 ≤ q := Nat.div_pos hun hn
    have hrem_le : rem ≤ n := (Nat.mod_lt u hn).le
    have hdiv : n * q + rem = u := Nat.div_add_mod u n
    have hlhs_eq : 2 * n * ((n - rem) * q.choose 2 + rem * (q + 1).choose 2) =
        n * ((n - rem) * (q * (q - 1)) + rem * ((q + 1) * q)) := by
      calc 2 * n * ((n - rem) * q.choose 2 + rem * (q + 1).choose 2)
          = n * ((n - rem) * (2 * q.choose 2) + rem * (2 * (q + 1).choose 2)) := by ring
        _ = n * ((n - rem) * (q * (q - 1)) + rem * ((q + 1) * q)) := by
            rw [Nat.two_mul_choose_two q, Nat.two_mul_choose_two (q + 1), Nat.add_sub_cancel]
    change 2 * n * ((n - rem) * q.choose 2 + rem * (q + 1).choose 2) ≤ n * m * (m - 1) at hmul
    rw [hlhs_eq] at hmul
    have hz_le : ((u * (u - n) : ℕ) : ℤ) ≤
        ((n * ((n - rem) * (q * (q - 1)) + rem * ((q + 1) * q)) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Int.ofNat_sub hun, Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
        Int.ofNat_sub hrem_le, Nat.cast_mul, Int.ofNat_sub hq1]
      push_cast
      have hdiv_z : (n : ℤ) * (q : ℤ) + (rem : ℤ) = (u : ℤ) := by exact_mod_cast hdiv
      have hrem0 : (0 : ℤ) ≤ rem := Int.natCast_nonneg rem
      have hnrem : (0 : ℤ) ≤ (n : ℤ) - (rem : ℤ) := sub_nonneg.mpr (Int.ofNat_le.mpr hrem_le)
      have hid : (n : ℤ) * (((n : ℤ) - rem) * (q * ((q : ℤ) - 1)) + rem * ((q + 1) * q)) -
          (u : ℤ) * ((u : ℤ) - n) = (rem : ℤ) * ((n : ℤ) - rem) := by
        rw [← hdiv_z]
        ring
      exact sub_nonneg.mp (hid ▸ mul_nonneg hrem0 hnrem)
    exact (Int.ofNat_le.mp hz_le).trans hmul

private theorem rank_vecMulVec_le_one {m n : ℕ}
    (u : Fin m → K) (v : Fin n → K) : (Matrix.vecMulVec u v).rank ≤ 1 := by
  rw [Matrix.vecMulVec_eq (Fin 1)]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 1))

private theorem le_rigidity_one_of_reiman {n c : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsTotallyRegular)
    (hc : n * n * (n - 1) < (n * n - (c - 1)) * (n * n - (c - 1) - n)) :
    c ≤ A.rigidity 1 := by
  have hlb := (hA.choose_two_sub_rigidity_one_le hn).right
  by_contra hlt
  have hle : n * n - (c - 1) ≤ n * n - A.rigidity 1 := by omega
  have hprod : (n * n - (c - 1)) * (n * n - (c - 1) - n) ≤
      (n * n - A.rigidity 1) * (n * n - A.rigidity 1 - n) :=
    Nat.mul_le_mul hle (by omega)
  omega

/-- Universal `C_6`-spike rank-`1` rigidity upper bound for `rootDFTMatrix K n ζ` for every `3 ≤ n`
(strictly below `(n - 1) ^ 2`). -/
theorem rigidity_one_rootDFTMatrix_le_spike {n : ℕ} (hn : 3 ≤ n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (rootDFTMatrix K n ζ).rigidity 1 ≤
      n ^ 2 - ((n - 1) + ∑ j ∈ Finset.Ico 1 n, max 2 (Nat.gcd j n)) ∧
    (rootDFTMatrix K n ζ).rigidity 1 ≤ n ^ 2 - 3 * n + 3 := by
  classical
  have hζn : ζ ^ n = 1 := hζ.pow_eq_one
  -- Construct the rank-1 spike approximation `B = u ⊗ v` with `u (n - 1) = ζ` and `u i = 1` else.
  let u : Fin n → K := fun i => if i.val = n - 1 then ζ else 1
  let v : Fin n → K := fun j =>
    if j.val = 0 ∨ 1 < Nat.gcd j.val n then 1 else ζ ^ ((n - 1) * j.val + (n - 1))
  let B : Matrix (Fin n) (Fin n) K := Matrix.vecMulVec u v
  have hBrank : B.rank ≤ 1 := rank_vecMulVec_le_one u v
  let A := rootDFTMatrix K n ζ
  -- Column `j = 0`: `A` and `B` agree on every row except `n - 1`.
  have hcol0 : n - 1 ≤
      (Finset.univ.filter fun i : Fin n => A i ⟨0, by omega⟩ = B i ⟨0, by omega⟩).card := by
    have hsub : (Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n)) ⊆
        Finset.univ.filter fun i : Fin n => A i ⟨0, by omega⟩ = B i ⟨0, by omega⟩ := by
      intro i hi
      have hi_ne : i.val ≠ n - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [A, B, u, v, hi_ne, Matrix.vecMulVec_apply]
    simpa [Finset.card_erase_of_mem] using Finset.card_le_card hsub
  -- Column `j ≥ 1`: agree in at least `gcd(j, n)` rows when `gcd > 1`, or 2 rows when `gcd = 1`.
  have hcol_pos : ∀ j : Fin n, 1 ≤ j.val →
      max 2 (Nat.gcd j.val n) ≤ (Finset.univ.filter fun i : Fin n => A i j = B i j).card := by
    intro j hj1
    have hj0 : j.val ≠ 0 := by omega
    by_cases hgcd : 1 < Nat.gcd j.val n
    · -- Non-coprime column: all `d = gcd(j, n)` multiples of `t = n / d` satisfy `ζ ^ (i * j) = 1`.
      let d := Nat.gcd j.val n
      rw [Nat.max_eq_right (by omega : 2 ≤ d)]
      let t := n / d
      have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right j.val n
      have hd_dvd_j : d ∣ j.val := Nat.gcd_dvd_left j.val n
      have hdt : d * t = n := Nat.mul_div_cancel' hd_dvd_n
      have hd_lt : d < n := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd_dvd_j) j.isLt
      have ht2 : 2 ≤ t := by
        by_contra hlt
        have : t ≤ 1 := by omega
        nlinarith
      let embd : ℕ → Fin n := fun s => if hs : s * t < n then ⟨s * t, hs⟩ else ⟨0, by omega⟩
      have hs_bound : ∀ s < d, s * t < n - 1 := fun s hs => by
        have hle : (s + 1) * t ≤ d * t := Nat.mul_le_mul_right t hs
        rw [add_mul, one_mul, hdt] at hle
        omega
      have hsub : (Finset.range d).image embd ⊆
          Finset.univ.filter fun i : Fin n => A i j = B i j := by
        intro i hi
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi
        have hst_lt1 : s * t < n - 1 := hs_bound s (Finset.mem_range.mp hs)
        have hst_lt : s * t < n := by omega
        have hst_ne : s * t ≠ n - 1 := by omega
        obtain ⟨qj, hqj⟩ := hd_dvd_j
        have hpow1 : ζ ^ ((s * t) * j.val) = 1 := by
          have hmul_n : (s * t) * j.val = n * (s * qj) := by
            rw [hqj, ← hdt]
            ring
          rw [hmul_n, pow_mul, hζn, one_pow]
        simp [A, B, u, v, embd, hst_lt, hst_ne, hgcd, hpow1, Matrix.vecMulVec_apply]
      have hinj : Set.InjOn embd (Finset.range d) := fun s₁ hs₁ s₂ hs₂ h => by
        have h1_lt : s₁ * t < n - 1 := hs_bound s₁ (Finset.mem_range.mp hs₁)
        have h2_lt : s₂ * t < n - 1 := hs_bound s₂ (Finset.mem_range.mp hs₂)
        have h1 : s₁ * t < n := by omega
        have h2 : s₂ * t < n := by omega
        have hmul_eq : s₁ * t = s₂ * t := by
          simpa only [embd, h1, h2, ↓reduceDIte, Fin.mk.injEq] using h
        exact Nat.mul_right_cancel (by omega : 0 < t) hmul_eq
      calc d = (Finset.range d).card := (Finset.card_range d).symm
        _ = ((Finset.range d).image embd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
    · -- Coprime column: `B` matches row `i₁ = n - 1` and the unique inverse row `i₂ ≠ i₁`.
      have hgcd1 : Nat.gcd j.val n = 1 := by
        have hpos : 0 < Nat.gcd j.val n := Nat.gcd_pos_of_pos_right j.val (by omega)
        omega
      rw [hgcd1, Nat.max_eq_left (by omega)]
      let i₁ : Fin n := ⟨n - 1, by omega⟩
      let target : ℕ := (n - 1) * j.val + (n - 1)
      let x_int : ℤ := (target : ℤ) * Nat.gcdA j.val n
      let x_nat : ℕ := (x_int % (n : ℤ)).toNat
      have hn_zpos : (0 : ℤ) < n := Int.natCast_pos.mpr (by omega)
      have hx_nonneg : 0 ≤ x_int % (n : ℤ) := Int.emod_nonneg x_int (ne_of_gt hn_zpos)
      have hx_lt_z : x_int % (n : ℤ) < n := Int.emod_lt_of_pos x_int hn_zpos
      have hx_cast : (x_nat : ℤ) = x_int % (n : ℤ) := Int.toNat_of_nonneg hx_nonneg
      have hx_lt : x_nat < n := Int.ofNat_lt.mp (hx_cast ▸ hx_lt_z)
      let i₂ : Fin n := ⟨x_nat, hx_lt⟩
      have hcong_z : (n : ℤ) ∣ ((x_nat * j.val : ℕ) : ℤ) - (target : ℤ) := by
        have hbez := Nat.gcd_eq_gcd_ab j.val n
        rw [hgcd1, Nat.cast_one] at hbez
        have hdiv_x := Int.emod_add_mul_ediv x_int (n : ℤ)
        rw [← hx_cast] at hdiv_x
        refine ⟨-(x_int / (n : ℤ)) * (j.val : ℤ) - (target : ℤ) * Nat.gcdB j.val n, ?_⟩
        push_cast
        dsimp only [x_int] at hdiv_x ⊢
        linear_combination (j.val : ℤ) * hdiv_x - (target : ℤ) * hbez
      have hi₂_ne : x_nat ≠ n - 1 := by
        intro heq
        obtain ⟨q, hq⟩ := heq ▸ hcong_z
        have hdvd_n1 : (n : ℤ) ∣ ((n - 1 : ℕ) : ℤ) := by
          refine ⟨-q, ?_⟩
          dsimp only [target] at hq
          push_cast at hq
          linear_combination -hq
        have hle_n : n ≤ n - 1 := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp hdvd_n1)
        omega
      have hi₁_ne_i₂ : i₁ ≠ i₂ := fun h => hi₂_ne (congrArg Fin.val h.symm)
      have hmod_eq : (x_nat * j.val) % n = target % n := by
        obtain ⟨q, hq⟩ := hcong_z
        have h1 : (((x_nat * j.val : ℕ) : ℤ)) = (target : ℤ) + (n : ℤ) * q := by
          linear_combination hq
        refine Int.ofNat_inj.mp ?_
        rw [Int.natCast_emod, Int.natCast_emod, h1, Int.add_mul_emod_self_left]
      have hvj : v j = ζ ^ target := by simp [v, hj0, hgcd, target]
      have hi₁_clean : A i₁ j = B i₁ j := by
        have hexp_n : target + 1 = (n - 1) * j.val + n := by omega
        change ζ ^ ((n - 1) * j.val) = u i₁ * v j
        have hu1 : u i₁ = ζ := by simp [u, i₁]
        rw [hu1, hvj, ← pow_succ', hexp_n, pow_add, hζn, mul_one]
      have hi₂_clean : A i₂ j = B i₂ j := by
        change ζ ^ (x_nat * j.val) = u i₂ * v j
        have hu2 : u i₂ = 1 := by simp [u, i₂, hi₂_ne]
        rw [hu2, hvj, one_mul, pow_eq_pow_mod (x_nat * j.val) hζn, hmod_eq,
          ← pow_eq_pow_mod target hζn]
      have hsub : ({i₁, i₂} : Finset (Fin n)) ⊆
          Finset.univ.filter fun i : Fin n => A i j = B i j := by
        simp [Finset.insert_subset_iff, hi₁_clean, hi₂_clean]
      calc 2 = ({i₁, i₂} : Finset (Fin n)).card := (Finset.card_pair hi₁_ne_i₂).symm
        _ ≤ _ := Finset.card_le_card hsub
  -- Sum clean entries across all columns to obtain both upper bounds.
  have hclean_sum : (n - 1) + ∑ m ∈ Finset.Ico 1 n, max 2 (Nat.gcd m n) ≤
      ∑ j : Fin n, (Finset.univ.filter fun i : Fin n => A i j = B i j).card := by
    let colClean : ℕ → ℕ := fun m =>
      if hm : m < n then
        (Finset.univ.filter fun i : Fin n => A i ⟨m, hm⟩ = B i ⟨m, hm⟩).card
      else 0
    have hcol_eq : ∀ j : Fin n,
        (Finset.univ.filter fun i : Fin n => A i j = B i j).card = colClean j.val := fun j => by
      simp [colClean, j.isLt]
    simp_rw [hcol_eq]
    rw [Fin.sum_univ_eq_sum_range colClean n]
    have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0_lt : 0 < n := by omega
    dsimp only [colClean]
    simp only [h0_lt, ↓reduceDIte]
    refine Nat.add_le_add hcol0 (Finset.sum_le_sum fun m hm => ?_)
    rcases Finset.mem_Ico.mp hm with ⟨hm1, hmn⟩
    simp only [hmn, ↓reduceDIte]
    exact hcol_pos ⟨m, hmn⟩ hm1
  have hclean_row_col :
      (∑ j : Fin n, (Finset.univ.filter fun i : Fin n => A i j = B i j).card) + diffCount A B =
        n ^ 2 := by
    have htr : ∑ j : Fin n, (Finset.univ.filter fun i : Fin n => A i j = B i j).card =
        ∑ i : Fin n, (Finset.univ.filter fun j : Fin n => A i j = B i j).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [htr, sq]
    exact sum_clean_add_diffCount A B
  have hfirst : A.rigidity 1 ≤
      n ^ 2 - ((n - 1) + ∑ j ∈ Finset.Ico 1 n, max 2 (Nat.gcd j n)) := by
    refine (rigidity_le hBrank).trans ?_
    omega
  have hsum_ge : 2 * (n - 1) ≤ ∑ j ∈ Finset.Ico 1 n, max 2 (Nat.gcd j n) := by
    calc 2 * (n - 1) = ∑ _ ∈ Finset.Ico 1 n, 2 := by
          rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ Finset.Ico 1 n, max 2 (Nat.gcd j n) :=
          Finset.sum_le_sum fun j _ => le_max_left 2 (Nat.gcd j n)
  refine ⟨hfirst, hfirst.trans ?_⟩
  have hn2 : 3 * n ≤ n ^ 2 + 3 := by nlinarith only [hn]
  omega

/-- Exact all-field rank-`1` rigidity of `rootDFTMatrix K 2 ζ`. -/
theorem rigidity_one_rootDFTMatrix_two {ζ : K} (hζ : IsPrimitiveRoot ζ 2) :
    (rootDFTMatrix K 2 ζ).rigidity 1 = 1 := by
  have hub : (rootDFTMatrix K 2 ζ).rigidity 1 ≤ 1 := by
    have h1 := rigidity_le_sq_sub (rootDFTMatrix K 2 ζ) 1
    rw [Fintype.card_fin] at h1
    exact h1.trans (by decide)
  have hreg : (rootDFTMatrix K 2 ζ).IsTotallyRegular :=
    isTotallyRegular_rootDFTMatrix_small (Or.inr (Or.inl rfl)) hζ
  exact le_antisymm hub (le_rigidity_one_of_reiman (by omega) hreg (by decide))

/-- Exact all-field rank-`1` rigidity of `rootDFTMatrix K 3 ζ`. -/
theorem rigidity_one_rootDFTMatrix_three {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    (rootDFTMatrix K 3 ζ).rigidity 1 = 3 := by
  have hub : (rootDFTMatrix K 3 ζ).rigidity 1 ≤ 3 :=
    (rigidity_one_rootDFTMatrix_le_spike (by omega) hζ).right
  have hreg : (rootDFTMatrix K 3 ζ).IsTotallyRegular :=
    isTotallyRegular_rootDFTMatrix_small (Or.inr (Or.inr (Or.inl rfl))) hζ
  exact le_antisymm hub (le_rigidity_one_of_reiman (by omega) hreg (by decide))

/-- Exact all-field rank-`1` rigidity of `rootDFTMatrix K 5 ζ`. -/
theorem rigidity_one_rootDFTMatrix_five {ζ : K} (hζ : IsPrimitiveRoot ζ 5) :
    (rootDFTMatrix K 5 ζ).rigidity 1 = 13 := by
  have hub0 := (rigidity_one_rootDFTMatrix_le_spike (by omega) hζ).left
  have hval : 5 ^ 2 - ((5 - 1) + ∑ j ∈ Finset.Ico 1 5, max 2 (Nat.gcd j 5)) = 13 := by decide
  rw [hval] at hub0
  have hreg : (rootDFTMatrix K 5 ζ).IsTotallyRegular :=
    isTotallyRegular_rootDFTMatrix_small (Or.inr (Or.inr (Or.inr rfl))) hζ
  exact le_antisymm hub0 (le_rigidity_one_of_reiman (by omega) hreg (by decide))

private theorem rigidity_one_rootDFTMatrix_le_of_exp {n : ℕ} {ζ : K}
    (hζ : ζ ^ n = 1) (u_exp v_exp : Fin n → ℕ) :
    (rootDFTMatrix K n ζ).rigidity 1 ≤
      (Finset.univ.filter fun p : Fin n × Fin n =>
        (u_exp p.fst + v_exp p.snd) % n ≠ (p.fst.val * p.snd.val) % n).card := by
  classical
  let u : Fin n → K := fun i => ζ ^ (u_exp i)
  let v : Fin n → K := fun j => ζ ^ (v_exp j)
  let B : Matrix (Fin n) (Fin n) K := Matrix.vecMulVec u v
  have hBrank : B.rank ≤ 1 := rank_vecMulVec_le_one u v
  refine (rigidity_le hBrank).trans ?_
  rw [diffCount_eq_card_filter]
  refine Finset.card_le_card fun p hp => ?_
  have hne : rootDFTMatrix K n ζ p.fst p.snd ≠ B p.fst p.snd := (Finset.mem_filter.mp hp).right
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun hmod => hne ?_⟩
  simp only [rootDFTMatrix_apply, B, Matrix.vecMulVec_apply, u, v, ← pow_add]
  rw [pow_eq_pow_mod (p.fst.val * p.snd.val) hζ, ← hmod,
    ← pow_eq_pow_mod (u_exp p.fst + v_exp p.snd) hζ]

/-- Exact rank-`1` rigidity `6` of composite `rootDFTMatrix K 4 ζ`, strictly below the universal
threshold `7` of every `4 × 4` totally regular matrix. -/
theorem rigidity_one_rootDFTMatrix_four_lt_totallyRegular {ζ : K}
    (hζ : IsPrimitiveRoot ζ 4) :
    (rootDFTMatrix K 4 ζ).rigidity 1 = 6 ∧
      ∀ A : Matrix (Fin 4) (Fin 4) K, A.IsTotallyRegular → 7 ≤ A.rigidity 1 := by
  classical
  refine ⟨le_antisymm ?_ ?_, fun A hA => le_rigidity_one_of_reiman (by omega) hA (by decide)⟩
  · -- Upper bound `≤ 6` via an explicit rank-`1` exponent pattern modulo `4`.
    have hub := rigidity_one_rootDFTMatrix_le_of_exp hζ.pow_eq_one ![0, 0, 0, 2] ![0, 1, 0, 3]
    have hc : (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
        ((![0, 0, 0, 2] : Fin 4 → ℕ) p.fst + (![0, 1, 0, 3] : Fin 4 → ℕ) p.snd) % 4 ≠
          (p.fst.val * p.snd.val) % 4).card = 6 := by decide
    exact hub.trans_eq hc
  · -- Lower bound `≥ 6`: consecutive columns of `DFT_4` can agree with a rank-`1` matrix in
    -- at most `5` entries combined (pairs `(0, 1)` and `(2, 3)` give at most `10` clean entries).
    rw [le_rigidity_iff]
    intro B hBrank
    let D := rootDFTMatrix K 4 ζ
    have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
    have hpow_inj : Function.Injective (fun i : Fin 4 => ζ ^ i.val) := fun i₁ i₂ heq =>
      Fin.ext (hζ.pow_inj i₁.isLt i₂.isLt heq)
    obtain ⟨u, v, huv⟩ : ∃ u v : Fin 4 → K, ∀ i j : Fin 4, B i j = u i * v j := by
      rcases Nat.eq_zero_or_pos B.rank with hr0 | hrpos
      · have hB0 : B = 0 := Matrix.rank_eq_zero_iff.mp hr0
        exact ⟨0, 0, fun i j => by simp [hB0]⟩
      · have hr1 : B.rank = 1 := by omega
        obtain ⟨C, M, hCM⟩ := B.exists_eq_mul_rank
        let z0 : Fin B.rank := ⟨0, hrpos⟩
        refine ⟨fun i => C i z0, fun j => M z0 j, fun i j => ?_⟩
        rw [hCM, Matrix.mul_apply, Finset.sum_eq_single z0]
        · intro t _ htz
          exfalso
          have htlt : t.val < 1 := lt_of_lt_of_eq t.isLt hr1
          have hz0 : z0.val = 0 := rfl
          exact htz (Fin.ext (by omega))
        · intro hz
          exact absurd (Finset.mem_univ z0) hz
    let S : Fin 4 → Finset (Fin 4) := fun j =>
      Finset.univ.filter fun i : Fin 4 => D i j = B i j
    have hpair_le_five : ∀ (j : Fin 4) (hjlt : j.val + 1 < 4),
        (S j).card + (S ⟨j.val + 1, hjlt⟩).card ≤ 5 := by
      intro j hjlt
      let j' : Fin 4 := ⟨j.val + 1, hjlt⟩
      have hinter : (S j ∩ S j').card ≤ 1 := by
        refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => ?_
        have h1j : D i₁ j = u i₁ * v j := by
          rw [← huv]
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp hi₁).left).right
        have h1j' : D i₁ j' = u i₁ * v j' := by
          rw [← huv]
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp hi₁).right).right
        have h2j : D i₂ j = u i₂ * v j := by
          rw [← huv]
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp hi₂).left).right
        have h2j' : D i₂ j' = u i₂ * v j' := by
          rw [← huv]
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp hi₂).right).right
        have hcross : D i₁ j' * D i₂ j = D i₁ j * D i₂ j' := by
          rw [h1j', h2j, h1j, h2j']
          ring
        simp only [D, rootDFTMatrix_apply, j', ← pow_add] at hcross
        have hexp1 : i₁.val * (j.val + 1) + i₂.val * j.val =
            (i₁.val + i₂.val) * j.val + i₁.val := by ring
        have hexp2 : i₁.val * j.val + i₂.val * (j.val + 1) =
            (i₁.val + i₂.val) * j.val + i₂.val := by ring
        rw [hexp1, hexp2, pow_add, pow_add] at hcross
        exact hpow_inj (mul_left_cancel₀ (pow_ne_zero _ hζ0) hcross)
      have hunion : (S j ∪ S j').card ≤ 4 :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
      have hcard_iu := Finset.card_union_add_card_inter (S j) (S j')
      change (S j).card + (S j').card ≤ 5
      omega
    have h01 := hpair_le_five 0 (by decide)
    have h23 := hpair_le_five 2 (by decide)
    have hsum_clean : (∑ j : Fin 4, (S j).card) ≤ 10 := by
      rw [Fin.sum_univ_four]
      change (S 0).card + (S 1).card ≤ 5 at h01
      change (S 2).card + (S 3).card ≤ 5 at h23
      omega
    have htotal : (∑ j : Fin 4, (S j).card) + diffCount D B = 16 := by
      have htr : ∑ j : Fin 4, (S j).card =
          ∑ i : Fin 4, (Finset.univ.filter fun j : Fin 4 => D i j = B i j).card := by
        dsimp only [S]
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      rw [htr]
      exact sum_clean_add_diffCount D B
    change 6 ≤ diffCount D B
    omega

/-- Rank-`1` rigidity at most `18` of composite `rootDFTMatrix K 6 ζ`, strictly below the universal
threshold `20` of every `6 × 6` totally regular matrix. -/
theorem rigidity_one_rootDFTMatrix_six_lt_totallyRegular {ζ : K}
    (hζ : IsPrimitiveRoot ζ 6) :
    (rootDFTMatrix K 6 ζ).rigidity 1 ≤ 18 ∧
      ∀ A : Matrix (Fin 6) (Fin 6) K, A.IsTotallyRegular → 20 ≤ A.rigidity 1 := by
  refine ⟨?_, fun A hA => le_rigidity_one_of_reiman (by omega) hA (by decide)⟩
  · have hub := rigidity_one_rootDFTMatrix_le_of_exp hζ.pow_eq_one
      ![0, 0, 0, 0, 0, 2] ![0, 3, 2, 0, 0, 5]
    have hc : (Finset.univ.filter fun p : Fin 6 × Fin 6 =>
        ((![0, 0, 0, 0, 0, 2] : Fin 6 → ℕ) p.fst +
          (![0, 3, 2, 0, 0, 5] : Fin 6 → ℕ) p.snd) % 6 ≠
          (p.fst.val * p.snd.val) % 6).card = 18 := by decide
    exact hub.trans_eq hc

/-- Composite periodic-row folding upper bound on rank-`a` rigidity of `rootDFTMatrix K (a * b) ζ`.
-/
theorem rigidity_rootDFTMatrix_mul_le_pillai {a b : ℕ}
    (ha : 1 ≤ a) (hb : 2 ≤ b) {ζ : K} (hζ : IsPrimitiveRoot ζ (a * b)) :
    (rootDFTMatrix K (a * b) ζ).rigidity a ≤
      (a * b) ^ 2 - a ^ 2 * ∑ q ∈ Finset.range b, Nat.gcd q b := by
  classical
  have hab_pos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
  -- Fold every row `i` periodically onto `i % a` via a rank-`≤ a` factorization `B = P * Q`.
  let P : Matrix (Fin (a * b)) (Fin a) K :=
    Matrix.of fun i r => if i.val % a = r.val then 1 else 0
  let Q : Matrix (Fin a) (Fin (a * b)) K :=
    Matrix.of fun r j => ζ ^ (r.val * j.val)
  let B : Matrix (Fin (a * b)) (Fin (a * b)) K := P * Q
  have hBrank : B.rank ≤ a :=
    (Matrix.rank_mul_le_left P Q).trans
      ((Matrix.rank_le_card_width P).trans_eq (Fintype.card_fin a))
  have hB_apply : ∀ i j : Fin (a * b), B i j = ζ ^ ((i.val % a) * j.val) := fun i j => by
    dsimp only [B]
    rw [Matrix.mul_apply]
    let r0 : Fin a := ⟨i.val % a, Nat.mod_lt i.val ha⟩
    rw [Finset.sum_eq_single r0]
    · simp [P, Q, r0]
    · intro r _ hr
      have hne : i.val % a ≠ r.val := fun h => hr (Fin.ext h.symm)
      simp [P, hne]
    · intro hr
      exact absurd (Finset.mem_univ r0) hr
  let A := rootDFTMatrix K (a * b) ζ
  -- Row `i` agrees with `B` on all `a * gcd(i / a, b)` columns divisible by `b / gcd(i / a, b)`.
  have hrow_clean : ∀ i : Fin (a * b),
      a * Nat.gcd (i.val / a) b ≤
        (Finset.univ.filter fun j : Fin (a * b) => A i j = B i j).card := by
    intro i
    let q := i.val / a
    let g := Nat.gcd q b
    have hg_dvd_b : g ∣ b := Nat.gcd_dvd_right q b
    have hg_dvd_q : g ∣ q := Nat.gcd_dvd_left q b
    let d := b / g
    have hdg : d * g = b := Nat.div_mul_cancel hg_dvd_b
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with hd0 | hpos
      · exfalso
        change d = 0 at hd0
        rw [hd0, zero_mul] at hdg
        omega
      · exact hpos
    let emb : ℕ → Fin (a * b) := fun m =>
      if hm : d * m < a * b then ⟨d * m, hm⟩ else ⟨0, hab_pos⟩
    have hm_bound : ∀ m < a * g, d * m < a * b := fun m hm => by
      calc d * m < d * (a * g) := Nat.mul_lt_mul_of_pos_left hm hd_pos
        _ = a * (d * g) := by ring
        _ = a * b := by rw [hdg]
    have hsub : (Finset.range (a * g)).image emb ⊆
        Finset.univ.filter fun j : Fin (a * b) => A i j = B i j := by
      intro j hj
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
      have hmlt : d * m < a * b := hm_bound m (Finset.mem_range.mp hm)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hB_apply]
      simp only [A, rootDFTMatrix_apply, emb, hmlt, ↓reduceDIte]
      obtain ⟨qq, hqq⟩ := hg_dvd_q
      let r_rem := i.val % a
      have hdiv_i : i.val = a * q + r_rem := (Nat.div_add_mod i.val a).symm
      have hexp : (a * (g * qq) + r_rem) * (d * m) =
          (a * b) * (qq * m) + r_rem * (d * m) := by
        rw [← hdg]
        ring
      have hexp' : i.val * (d * m) = (a * b) * (qq * m) + (i.val % a) * (d * m) := by
        conv_lhs => rw [hdiv_i, hqq]
        exact hexp
      rw [hexp', pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    have hinj : Set.InjOn emb (Finset.range (a * g)) := fun m₁ hm₁ m₂ hm₂ h => by
      have h1 := hm_bound m₁ (Finset.mem_range.mp hm₁)
      have h2 := hm_bound m₂ (Finset.mem_range.mp hm₂)
      have hdm : d * m₁ = d * m₂ := by
        simpa only [emb, h1, h2, ↓reduceDIte, Fin.mk.injEq] using h
      exact Nat.mul_left_cancel hd_pos hdm
    calc a * g = (Finset.range (a * g)).card := (Finset.card_range _).symm
      _ = ((Finset.range (a * g)).image emb).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  -- Group the row sum by quotient `q = i / a ∈ Fin b` and remainder `i % a ∈ Fin a`.
  have hsum_rows : a ^ 2 * ∑ q ∈ Finset.range b, Nat.gcd q b =
      ∑ i : Fin (a * b), a * Nat.gcd (i.val / a) b := by
    let e_qr : Fin b × Fin a ≃ Fin (a * b) :=
      { toFun := fun qr => ⟨a * qr.fst.val + qr.snd.val, by
          have hq := qr.fst.isLt
          have hr := qr.snd.isLt
          have h1 : a * qr.fst.val + qr.snd.val < a * (qr.fst.val + 1) := by
            rw [mul_add, mul_one]
            omega
          have h2 : a * (qr.fst.val + 1) ≤ a * b := Nat.mul_le_mul_left a (by omega)
          omega⟩
        invFun := fun i => (⟨i.val / a, Nat.div_lt_of_lt_mul i.isLt⟩, ⟨i.val % a, Nat.mod_lt _ ha⟩)
        left_inv := fun qr => by
          have hr := qr.snd.isLt
          ext
          · dsimp only
            rw [Nat.mul_add_div ha, Nat.div_eq_zero_iff.mpr (Or.inr hr), add_zero]
          · dsimp only
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        right_inv := fun i => Fin.ext (Nat.div_add_mod i.val a) }
    rw [← Equiv.sum_comp e_qr]
    have hdiv_qr : ∀ qr : Fin b × Fin a, (e_qr qr).val / a = qr.fst.val := fun qr => by
      simp only [e_qr, Equiv.coe_fn_mk]
      rw [Nat.mul_add_div ha, Nat.div_eq_zero_iff.mpr (Or.inr qr.snd.isLt), add_zero]
    simp_rw [hdiv_qr]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ q : Fin b, (∑ _ : Fin a, a * Nat.gcd q.val b) = a ^ 2 * Nat.gcd q.val b :=
      fun q => by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun q => Nat.gcd q b) b]
  have hclean_total : a ^ 2 * ∑ q ∈ Finset.range b, Nat.gcd q b ≤
      ∑ i : Fin (a * b), (Finset.univ.filter fun j : Fin (a * b) => A i j = B i j).card := by
    rw [hsum_rows]
    exact Finset.sum_le_sum fun i _ => hrow_clean i
  have hadd := sum_clean_add_diffCount A B
  rw [← sq] at hadd
  refine (rigidity_le hBrank).trans ?_
  dsimp only [A] at hadd hclean_total
  omega

end AllFieldRigidity

section CharZeroAndRationalDescent

/-- All-rank Shokrollahi–Spielman–Stemann convex-binomial rigidity lower bound for prime
`rootDFTMatrix K p ζ` across all `r < p` over any characteristic-zero field `K`
(after Shokrollahi, Spielman, and Stemann, 1997; exact locator not verified offline). -/
theorem rootDFTMatrix_prime_choose_rigidity_lb {K : Type*} [Field K] [CharZero K]
    {p r : ℕ} (hp : p.Prime) (hrp : r < p) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    sssChooseSum p ((rootDFTMatrix K p ζ).rigidity r) r ≤ r * p.choose (r + 1) := by
  classical
  set s := (rootDFTMatrix K p ζ).rigidity r
  have _ : r < p := hrp
  have hreg : (rootDFTMatrix K p ζ).IsTotallyRegular :=
    isTotallyRegular_rootDFTMatrix_of_prime hp hζ
  obtain ⟨B, hBrank, hBdiff⟩ := exists_rigidity_eq (rootDFTMatrix K p ζ) r
  let c : Fin p → ℕ := fun i =>
    (Finset.univ.filter fun j : Fin p => rootDFTMatrix K p ζ i j = B i j).card
  have hs_le : s ≤ p * p := by
    simpa only [Fintype.card_fin] using rigidity_le_card (rootDFTMatrix K p ζ) r
  have hU_eq : ∑ i : Fin p, c i = p * p - s := by
    have hsum := sum_clean_add_diffCount (rootDFTMatrix K p ζ) B
    rw [hBdiff] at hsum
    dsimp only [c, s] at hsum ⊢
    omega
  -- Combine discrete convexity on clean counts with total-regularity double counting.
  have hchain : balancedChooseSum p (p * p - s) (r + 1) ≤ r * p.choose (r + 1) :=
    (convex_sum_choose_succ_lb c r (p * p - s) hU_eq).trans
      (sum_clean_choose_le_of_isTotallyRegular hreg hBrank)
  -- Rewrite `(p * p - s) / p` and `(p * p - s) % p` in terms of `s / p` and `s % p`.
  have hp_pos : 0 < p := hp.pos
  have hs_div := Nat.div_add_mod s p
  dsimp only [sssChooseSum]
  dsimp only [balancedChooseSum] at hchain
  by_cases hrem0 : s % p = 0
  · have hU_val : p * p - s = (p - s / p) * p := by
      have hs_eq : s = s / p * p := by
        rw [mul_comm, ← Nat.add_zero (p * (s / p)), ← hrem0, hs_div]
      conv_lhs => rw [hs_eq]
      rw [Nat.sub_mul]
    rw [hU_val, Nat.mul_mod_left, Nat.mul_div_left _ hp_pos] at hchain
    rw [hrem0]
    simpa only [Nat.sub_zero, zero_mul, add_zero] using hchain
  · have hrem_lt : s % p < p := Nat.mod_lt s hp_pos
    have hqp_lt : s / p < p := Nat.div_lt_of_lt_mul
      (lt_of_le_of_ne hs_le fun heq => hrem0 (by rw [heq, Nat.mul_mod_right]))
    have hU_val : (p - s % p) + p * (p - s / p - 1) = p * p - s := by
      have hp_sum : (p - s / p - 1) + s / p + 1 = p := by omega
      have h1 : p * (p - s / p - 1) + p * (s / p) + p = p * p := by
        calc p * (p - s / p - 1) + p * (s / p) + p =
              p * ((p - s / p - 1) + (s / p) + 1) := by ring
          _ = p * p := by rw [hp_sum]
      omega
    have hpm_lt : p - s % p < p := by omega
    have hU_mod : (p * p - s) % p = p - s % p := by
      rw [← hU_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpm_lt]
    have hU_div : (p * p - s) / p = p - s / p - 1 := by
      rw [← hU_val, Nat.add_mul_div_left _ _ hp_pos,
        Nat.div_eq_zero_iff.mpr (Or.inr hpm_lt), zero_add]
    rw [hU_mod, hU_div, Nat.sub_sub_self hrem_lt.le,
      Nat.sub_add_cancel (Nat.sub_pos_of_lt hqp_lt), add_comm] at hchain
    exact hchain

/-- `{-1, 0, 1}` coefficient of `ζ ^ e` at coordinate `s` in the power basis `1, ζ, …, ζ ^ (p - 2)`
modulo the cyclotomic relation `1 + ζ + … + ζ ^ (p - 1) = 0`. -/
@[expose] def cyclotomicBasisCoeff (R : Type*) [CommRing R] (p s e : ℕ) : R :=
  if e = p - 1 then -1 else if e = s then 1 else 0

/-- Computable `{-1, 0, 1}`-entry Galois power-basis expansion of prime `DFT_p` over any ring `R`,
representing `(i, j) ↦ ζ ^ ((i * j) % p)` in the basis `1, ζ, …, ζ ^ (p - 2)` modulo `Φ_p`. -/
@[expose] def cyclotomicPrimeDFT (R : Type*) [CommRing R] (p : ℕ) :
    Matrix (Fin (p - 1) × Fin p) (Fin p) R :=
  Matrix.of fun si j => cyclotomicBasisCoeff R p si.fst.val ((si.snd.val * j.val) % p)

/-- Square `((p - 1) * p) × ((p - 1) * p)` `{-1, 0, 1}` matrix tiling `p - 1` horizontal copies of
`cyclotomicPrimeDFT R p`. -/
@[expose] def cyclotomicPrimeDFTSquare (R : Type*) [CommRing R] (p : ℕ) :
    Matrix (Fin ((p - 1) * p)) (Fin ((p - 1) * p)) R :=
  Matrix.of fun row col =>
    cyclotomicBasisCoeff R p (row.val / p) (((row.val % p) * (col.val % p)) % p)

/-- Power-basis reconstruction: contracting `cyclotomicPrimeDFT ℚ p` with `(1, ζ, …, ζ ^ (p - 2))`
recovers `rootDFTMatrix L p ζ` in any field `L` with a `p`-th root of unity satisfying
`∑ s < p, ζ ^ s = 0`. -/
private theorem cyclotomicPrimeDFT_expand {L : Type*} [Field L] {p : ℕ} (hp : p.Prime)
    {ζ : L} (hζp : ζ ^ p = 1) (hgeom0 : ∑ s ∈ Finset.range p, ζ ^ s = 0) (i j : Fin p) :
    ∑ s : Fin (p - 1), (cyclotomicPrimeDFT ℚ p (s, i) j : L) * ζ ^ s.val =
      rootDFTMatrix L p ζ i j := by
  rw [rootDFTMatrix_apply, pow_eq_pow_mod (i.val * j.val) hζp]
  set e := (i.val * j.val) % p with he_def
  have he_lt : e < p := Nat.mod_lt _ hp.pos
  by_cases hep : e = p - 1
  · have hterm : ∀ s : Fin (p - 1),
        (cyclotomicPrimeDFT ℚ p (s, i) j : L) * ζ ^ s.val = -(ζ ^ s.val) := fun s => by
      simp [cyclotomicPrimeDFT, cyclotomicBasisCoeff, ← he_def, hep]
    simp_rw [hterm]
    rw [Finset.sum_neg_distrib, Fin.sum_univ_eq_sum_range (fun s => ζ ^ s) (p - 1)]
    have hsplit_gen : ∀ m : ℕ, 1 ≤ m → ∑ s ∈ Finset.range m, ζ ^ s =
        (∑ s ∈ Finset.range (m - 1), ζ ^ s) + ζ ^ (m - 1) := fun m hm => by
      rcases m with _ | m'
      · omega
      · simp [Finset.sum_range_succ]
    have hsplit := hsplit_gen p hp.pos
    rw [hgeom0] at hsplit
    rw [hep]
    linear_combination hsplit
  · have he_lt1 : e < p - 1 := by omega
    let s0 : Fin (p - 1) := ⟨e, he_lt1⟩
    rw [Finset.sum_eq_single s0]
    · simp [cyclotomicPrimeDFT, cyclotomicBasisCoeff, s0, ← he_def, hep]
    · intro s _ hs0
      have hes : e ≠ s.val := fun h => hs0 (Fin.ext h.symm)
      simp [cyclotomicPrimeDFT, cyclotomicBasisCoeff, ← he_def, hep, hes]
    · intro hs0
      exact absurd (Finset.mem_univ s0) hs0

/-- Unconditional all-rank rigidity lower bound for the explicit `{-1, 0, 1}` rational matrix
`cyclotomicPrimeDFTSquare ℚ p` via Chebotarev descent from `ℚ(ζ_p)`. -/
theorem cyclotomicPrimeDFTSquare_choose_rigidity_lb {p r : ℕ} (hp : p.Prime) (hrp : r < p) :
    ∃ s₀ : ℕ, s₀ ≤ p ^ 2 ∧
      (p - 1) * s₀ ≤ (cyclotomicPrimeDFTSquare ℚ p).rigidity r ∧
      sssChooseSum p s₀ r ≤ r * p.choose (r + 1) := by
  classical
  -- Adjoin a primitive `p`-th root of unity `ζ` to `ℚ` via `primeCyclotomicRat p`.
  have : Fact (Irreducible (primeCyclotomicRat p)) := ⟨irreducible_primeCyclotomicRat hp⟩
  let L := AdjoinRoot (primeCyclotomicRat p)
  have hchar0 : CharZero L :=
    ⟨fun a b hab => by
      have hinj := (AdjoinRoot.of (primeCyclotomicRat p)).injective
      have hq : (a : ℚ) = (b : ℚ) := hinj (by simpa only [map_natCast] using hab)
      exact Nat.cast_injective hq⟩
  let ζ : L := AdjoinRoot.root (primeCyclotomicRat p)
  have hgeom0 : ∑ s ∈ Finset.range p, ζ ^ s = 0 := by
    have hr : Polynomial.eval₂ (AdjoinRoot.of (primeCyclotomicRat p)) ζ
        (∑ s ∈ Finset.range p, (Polynomial.X : Polynomial ℚ) ^ s) = 0 :=
      AdjoinRoot.eval₂_root (primeCyclotomicRat p)
    have hev : ∀ m : ℕ,
        Polynomial.eval₂ (AdjoinRoot.of (primeCyclotomicRat p)) ζ
          (∑ s ∈ Finset.range m, (Polynomial.X : Polynomial ℚ) ^ s) =
          ∑ s ∈ Finset.range m, ζ ^ s := fun m => by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, Polynomial.eval₂_add, ihm, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Finset.sum_range_succ]
    rwa [hev p] at hr
  have hζp : ζ ^ p = 1 := by
    have h0 := mul_geom_sum ζ p
    rw [hgeom0, mul_zero] at h0
    exact sub_eq_zero.mp h0.symm
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    rw [h1] at hgeom0
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hgeom0
    exact Nat.cast_ne_zero.mpr hp.ne_zero hgeom0
  have : Fact p.Prime := ⟨hp⟩
  have hζ_prim : IsPrimitiveRoot ζ p :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hζp hζ_ne1)
  let s₀ := (rootDFTMatrix L p ζ).rigidity r
  have hs₀_le : s₀ ≤ p ^ 2 := by
    rw [sq]
    simpa only [Fintype.card_fin] using rigidity_le_card (rootDFTMatrix L p ζ) r
  have hs₀_sss := rootDFTMatrix_prime_choose_rigidity_lb hp hrp hζ_prim
  -- Descend rank-`≤ r` approximations over `ℚ` to `L` to lower-bound `cyclotomicPrimeDFT ℚ p`.
  have hrect_lb : ∀ B : Matrix (Fin (p - 1) × Fin p) (Fin p) ℚ, B.rank ≤ r →
      s₀ ≤ diffCount (cyclotomicPrimeDFT ℚ p) B := by
    intro B hBrank
    obtain ⟨C, M, hCM⟩ := B.exists_eq_mul_rank
    let C' : Matrix (Fin p) (Fin B.rank) L :=
      Matrix.of fun i t => ∑ s : Fin (p - 1), (C (s, i) t : L) * ζ ^ s.val
    let M' : Matrix (Fin B.rank) (Fin p) L := M.map (Rat.castHom L)
    let B' : Matrix (Fin p) (Fin p) L := C' * M'
    have hB'_rank : B'.rank ≤ r :=
      ((Matrix.rank_mul_le_left C' M').trans
        ((Matrix.rank_le_card_width C').trans_eq (Fintype.card_fin B.rank))).trans hBrank
    have hB'_apply : ∀ i j : Fin p, B' i j = ∑ s : Fin (p - 1), (B (s, i) j : L) * ζ ^ s.val :=
      fun i j => by
        dsimp only [B', C', M']
        rw [Matrix.mul_apply]
        have hbij (s : Fin (p - 1)) : B (s, i) j = ∑ t : Fin B.rank, C (s, i) t * M t j := by
          conv_lhs => rw [hCM]
          rw [Matrix.mul_apply]
        sum_ring [Matrix.of_apply, Matrix.map_apply, Rat.coe_castHom, hbij, Rat.cast_sum,
          Rat.cast_mul]
    have hs₀_le_B' : s₀ ≤ diffCount (rootDFTMatrix L p ζ) B' := rigidity_le hB'_rank
    rw [diffCount_eq_card_filter] at hs₀_le_B' ⊢
    have hdirty_fiber :
        (Finset.univ.filter fun ij : Fin p × Fin p =>
          rootDFTMatrix L p ζ ij.fst ij.snd ≠ B' ij.fst ij.snd).card ≤
        ∑ ij : Fin p × Fin p,
          (Finset.univ.filter fun s : Fin (p - 1) =>
            cyclotomicPrimeDFT ℚ p (s, ij.fst) ij.snd ≠ B (s, ij.fst) ij.snd).card := by
      rw [Finset.card_filter]
      refine Finset.sum_le_sum fun ij _ => ?_
      by_cases heq : rootDFTMatrix L p ζ ij.fst ij.snd = B' ij.fst ij.snd
      · rw [heq]
        simp
      · simp only [heq, ne_eq, not_false_eq_true, ↓reduceIte]
        refine Finset.card_pos.mpr ?_
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        refine heq ?_
        rw [← cyclotomicPrimeDFT_expand hp hζp hgeom0 ij.fst ij.snd, hB'_apply ij.fst ij.snd]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hclean : cyclotomicPrimeDFT ℚ p (s, ij.fst) ij.snd = B (s, ij.fst) ij.snd := by
          by_contra hds
          have hmem : s ∈ Finset.univ.filter (fun s' : Fin (p - 1) =>
              cyclotomicPrimeDFT ℚ p (s', ij.fst) ij.snd ≠ B (s', ij.fst) ij.snd) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ s, hds⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty s hmem
        rw [hclean]
    have hsum_eq :
        (∑ ij : Fin p × Fin p,
          (Finset.univ.filter fun s : Fin (p - 1) =>
            cyclotomicPrimeDFT ℚ p (s, ij.fst) ij.snd ≠ B (s, ij.fst) ij.snd).card) =
        (Finset.univ.filter fun sij : (Fin (p - 1) × Fin p) × Fin p =>
          cyclotomicPrimeDFT ℚ p sij.fst sij.snd ≠ B sij.fst sij.snd).card := by
      sum_ring [Finset.card_filter, Fintype.sum_prod_type]
    exact hs₀_le_B'.trans (hdirty_fiber.trans_eq hsum_eq)
  -- Sum the rectangular lower bound across the `p - 1` horizontal blocks of the square tiling.
  refine ⟨s₀, hs₀_le, le_rigidity_iff.mpr fun Bsq hBsq => ?_, hs₀_sss⟩
  let e_sp : Fin (p - 1) × Fin p ≃ Fin ((p - 1) * p) :=
    { toFun := fun si => ⟨si.fst.val * p + si.snd.val, by
        have hs := si.fst.isLt
        have hi := si.snd.isLt
        have h1 : si.fst.val * p + si.snd.val < (si.fst.val + 1) * p := by
          rw [add_mul, one_mul]
          omega
        have h2 : (si.fst.val + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
        omega⟩
      invFun := fun x =>
        (⟨x.val / p, Nat.div_lt_of_lt_mul (mul_comm (p - 1) p ▸ x.isLt)⟩,
         ⟨x.val % p, Nat.mod_lt _ hp.pos⟩)
      left_inv := fun si => by
        have hi := si.snd.isLt
        ext
        · dsimp only
          rw [mul_comm si.fst.val p, Nat.mul_add_div hp.pos,
            Nat.div_eq_zero_iff.mpr (Or.inr hi), add_zero]
        · dsimp only
          rw [mul_comm si.fst.val p, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      right_inv := fun x => Fin.ext (by
        dsimp only
        rw [mul_comm _ p]
        exact Nat.div_add_mod x.val p) }
  have hsub_block : ∀ t : Fin (p - 1),
      (cyclotomicPrimeDFTSquare ℚ p).submatrix e_sp (fun j : Fin p => e_sp (t, j)) =
        cyclotomicPrimeDFT ℚ p := fun t => by
    ext si j
    simp only [Matrix.submatrix_apply, cyclotomicPrimeDFTSquare, cyclotomicPrimeDFT,
      Matrix.of_apply, e_sp, Equiv.coe_fn_mk]
    have hmod_r : (si.fst.val * p + si.snd.val) % p = si.snd.val := by
      rw [mul_comm si.fst.val p, Nat.mul_add_mod, Nat.mod_eq_of_lt si.snd.isLt]
    have hdiv_r : (si.fst.val * p + si.snd.val) / p = si.fst.val := by
      rw [mul_comm si.fst.val p, Nat.mul_add_div hp.pos,
        Nat.div_eq_zero_iff.mpr (Or.inr si.snd.isLt), add_zero]
    have hmod_c : (t.val * p + j.val) % p = j.val := by
      rw [mul_comm t.val p, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    rw [hmod_r, hdiv_r, hmod_c]
  have hblock_lb : ∀ t : Fin (p - 1),
      s₀ ≤ diffCount (cyclotomicPrimeDFT ℚ p)
        (Bsq.submatrix e_sp (fun j : Fin p => e_sp (t, j))) := fun t =>
    hrect_lb _ ((Matrix.rank_submatrix_le Bsq _ _).trans hBsq)
  rw [diffCount_eq_card_filter]
  have hsum_blocks :
      (Finset.univ.filter fun rc : Fin ((p - 1) * p) × Fin ((p - 1) * p) =>
        cyclotomicPrimeDFTSquare ℚ p rc.fst rc.snd ≠ Bsq rc.fst rc.snd).card =
      ∑ t : Fin (p - 1), diffCount (cyclotomicPrimeDFT ℚ p)
        (Bsq.submatrix e_sp (fun j : Fin p => e_sp (t, j))) := by
    simp_rw [diffCount_eq_card_filter, Finset.card_filter]
    let e_all : (Fin (p - 1) × ((Fin (p - 1) × Fin p) × Fin p)) ≃
        (Fin ((p - 1) * p) × Fin ((p - 1) * p)) :=
      { toFun := fun x => (e_sp x.snd.fst, e_sp (x.fst, x.snd.snd))
        invFun := fun rc => ((e_sp.symm rc.snd).fst, (e_sp.symm rc.fst, (e_sp.symm rc.snd).snd))
        left_inv := fun x => by simp
        right_inv := fun rc => by simp }
    rw [← Equiv.sum_comp e_all, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun sij _ => ?_
    have hcell := congr_fun₂ (hsub_block t) sij.fst sij.snd
    simp only [e_all, Equiv.coe_fn_mk, Matrix.submatrix_apply] at hcell ⊢
    exact ite_congr
      (propext ⟨fun h1 heq => h1 (hcell.trans heq), fun h2 heq => h2 (hcell.symm.trans heq)⟩)
      (fun _ => rfl) (fun _ => rfl)
  rw [hsum_blocks]
  calc (p - 1) * s₀ = ∑ _ : Fin (p - 1), s₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ t : Fin (p - 1), diffCount (cyclotomicPrimeDFT ℚ p)
          (Bsq.submatrix e_sp (fun j : Fin p => e_sp (t, j))) :=
        Finset.sum_le_sum fun t _ => hblock_lb t

end CharZeroAndRationalDescent

end Matrix
