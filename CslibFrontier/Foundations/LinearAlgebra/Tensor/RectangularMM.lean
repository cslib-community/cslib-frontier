/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Degeneration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Tactic.NatDegree
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary rectangular matrix multiplication `ω(1, 1/9, 1) ≤ 2`

Original self-contained, field-uniform bilinear rank upper bound on rectangular matrix
multiplication of size `N × (⌊N ^ (1 / 9)⌋ + 1)` by `(⌊N ^ (1 / 9)⌋ + 1) × N`:

`Tensor.Rank (rectMMConst * N ^ 2 * (Nat.log 2 N + 1) ^ 2) (Tensor.mm N (Nat.nthRoot 9 N + 1) N)`

over every infinite field `K` of arbitrary characteristic (including `char K = 2` and `char K = 0`),
and over every finite field `K` with `40 * (Nat.log 2 N / 13 + 1) < Fintype.card K`. In particular,
for every `ε > 0`, `Tensor.mm N (Nat.nthRoot 9 N + 1) N` has rank at most `N ^ (2 + ε)` for all
sufficiently large `N` (`eventually_rank_mm_rect_le_rpow`), proving `ω(1, 1/9, 1) ≤ 2` directly
without the laser method, Stirling's formula, or recursive tensor-power amplification.

These explicit rank bounds and constants are original formalizations built on the 10-term
`⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩` border-rank identity of Schönhage ([Bläser][Blaser2013], Section 7,
Lemma 7.1(3), pp. 29–30; [Alman and Vassilevska Williams][AlmanWilliams2026], Section 2.2,
Lemma 6 and Footnote 6, pp. 16–17; originally due to [Schönhage][Schonhage1981]) and Bini's
interpolation conversion ([Bini][Bini1980]), serving as the algebraic tensor-rank foundation toward
fast rectangular matrix multiplication in circuit-SAT pipelines ([Williams][Williams2014]):

1. **Exact 10-term `R[ε]` border-rank identity (`rectMMBaseTensor`, `isDegen_rectMMBaseTensor`):**
   Over any `[CommRing R]`, the `10`-term polynomial restriction
   `∑_{i, j < 3} (x_i + ε u_{i,j})(y_j + ε v_{i,j})(ε² z_{i,j} + w) - (∑_i x_i)(∑_j y_j) w`,
   with `u_{i,2} = 0`, `u_{2,s} = -(u_{0,s} + u_{1,s})`, `v_{2,j} = 0`, and
   `v_{r,2} = -(v_{r,0} + v_{r,1})`, has vanishing `ε⁰` and `ε¹` coefficients and `ε²` coefficient
   equal to the direct sum `⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩`, proving
   `IsDegen 2 (rectMMBaseTensor R) (unit 10)`. Internally, this polynomial witness has degree at
   most `4` in `ε`, which is used directly in Bini's conversion below.
2. **`(10 k)`-th tensor power and unique binomial peak
   (`isRestriction_dsum_mm_tpow_rectMMBaseTensor`):**
   Selecting the `k`-element subsets of `Fin (10 * k)` restricts `tpow (10 * k) rectMMBaseTensor`
   to `C_k = (10 * k).choose k` disjoint copies of `mm (3 ^ (9 * k)) (4 ^ k) (3 ^ (9 * k))`.
   Elementary term-ratio comparison shows `T(j) = (10 * k).choose j * 9 ^ (10 * k - j)` peaks
   uniquely at `j = k`, yielding `10 ^ (10 * k) ≤ (10 * k + 1) * C_k * 9 ^ (9 * k)` and, via
   Vandermonde's identity, `C_{k+1} * 9 ^ (9 * (k + 1)) ≤ C_k * 9 ^ (9 * k) * 10 ^ 10`.
3. **Direct-sum block packing (`rectMMBlockSize`, `rectLevelFor`):**
   Block matrix multiplication (`Cslib.Tensor.isRestriction_mm_mul_dsum`) embeds
   `mm (s * p) q (s * r)` into `s * s` disjoint copies of `mm p q r`. Setting `s_k = Nat.sqrt C_k`
   and `rectMMBlockSize k = s_k * 3 ^ (9 * k)` satisfies
   `10 ^ (10 * k) ≤ (40 * k + 4) * (rectMMBlockSize k) ^ 2` (`ten_pow_le_rectMMBlockSize_sq`),
   `rectMMBlockSize k < 4 ^ (9 * k)` for `k ≥ 1` (since `10 ^ 5 < 4 ^ 9 = 262144`), and
   `rectMMBlockSize (k + 1) ≤ 2 * 10 ^ 5 * rectMMBlockSize k`. Choosing the least level
   `rectLevelFor N` with `N ≤ rectMMBlockSize k` provides uniform padding for both algebraic rank
   bounds and downstream Word-RAM rectangular multiplication.
4. **Field-uniform Bini conversion and general-`N` padding
   (`rank_mm_rect_of_inj`, `rank_mm_rect`):**
   Applying `IsDegen.rank_tpow_of_natDegree_le_of_inj` at degree `40 * k` gives
   `Rank ((40 * k + 1) * 10 ^ (10 * k)) (mm (rectMMBlockSize k) (4 ^ k) (rectMMBlockSize k))`
   over any field with `40 * k + 1` distinct elements. Handling `N ≤ 1` directly (since
   `Nat.nthRoot 9 1 + 1 = 2 > 4 ^ 0`) and padding `N ≥ 2` via `rectLevelFor N` yields the explicit
   `O(N ^ 2 * (log₂ N + 1) ^ 2)` bound for every `N : ℕ`.

## Main definitions

* `Cslib.Tensor.rectMMBaseTensor`: the `⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩` base tensor on `Sum` index types.
* `Cslib.Tensor.rectMMBlockSize`: the block dimension `Nat.sqrt ((10 * k).choose k) * 3 ^ (9 * k)`.
* `Cslib.Tensor.rectLevelFor`: least tensor-power level `k` such that `n ≤ rectMMBlockSize k`.
* `Cslib.Tensor.rectMMConst`: the explicit leading constant `7216 * 10 ^ 10`.

## Main results

* `Cslib.Tensor.isDegen_rectMMBaseTensor`: characteristic-free order-`2` degeneration of `unit 10`
  to `rectMMBaseTensor` ([Bläser][Blaser2013], Section 7, Lemma 7.1(3), pp. 29–30;
  [Alman and Vassilevska Williams][AlmanWilliams2026], Section 2.2, Lemma 6 and Footnote 6,
  pp. 16–17; originally due to [Schönhage][Schonhage1981]).
* `Cslib.Tensor.isRestriction_dsum_mm_tpow_rectMMBaseTensor`: restriction of the `(10 * k)`-th
  tensor power to `(10 * k).choose k` copies of `mm (3 ^ (9 * k)) (4 ^ k) (3 ^ (9 * k))`.
* `Cslib.Tensor.rank_mm_rectMMBlockSize_of_inj`: bilinear rank bound at block size
  `rectMMBlockSize k`.
* `Cslib.Tensor.rank_mm_rect_of_inj`, `Cslib.Tensor.rank_mm_rect_of_card_gt`,
  `Cslib.Tensor.rank_mm_rect`: uniform `O(N ^ 2 * (Nat.log 2 N + 1) ^ 2)` rank bounds for
  `Tensor.mm N (Nat.nthRoot 9 N + 1) N` for all `N : ℕ`.
* `Cslib.Tensor.eventually_rank_mm_rect_le_rpow`: asymptotic `N ^ (2 + ε)` rank bound
  (`ω(1, 1/9, 1) ≤ 2`) over every infinite field.

## References

* [J. Alman and V. Vassilevska Williams, *Truly Subquadratic 3SUM and Truly Subcubic APSP via
  Triangles in Sparse Lopsided Graphs*][AlmanWilliams2026], Section 2.2, Lemma 6 and Footnote 6,
  pp. 16–17 (`arXiv:2610.06783v1`)
* [D. Bini, *Relations between exact and approximate bilinear algorithms*][Bini1980]
* [M. Bläser, *Fast Matrix Multiplication*][Blaser2013], Section 7, Lemma 7.1(3), pp. 29–30
* [A. Schönhage, *Partial and total matrix multiplication*][Schonhage1981] (original historical
  source; paywalled journal text not inspected firsthand, so no internal locator is claimed here)
* [R. Williams, *New Algorithms and Lower Bounds for Circuits With Linear Threshold
  Gates*][Williams2014]
-/

public section

namespace Cslib.Tensor

open Matrix Finset Polynomial

/-! ### Exact 10-term `R[ε]` border-rank identity for `⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩` -/

section BaseIdentity

/-- Left/right index type of `rectMMBaseTensor`: `Fin 3` for `⟨3, 1, 3⟩` and `Fin 2 × Fin 2` for
`⟨1, 4, 1⟩`. -/
abbrev RectMMInput := Fin 3 ⊕ (Fin 2 × Fin 2)

/-- Output index type of `rectMMBaseTensor`: `Fin 3 × Fin 3` for `⟨3, 1, 3⟩` and `Unit` for
`⟨1, 4, 1⟩`. -/
abbrev RectMMOutput := (Fin 3 × Fin 3) ⊕ Unit

/-- The `⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩` direct-sum base tensor over `R`:
`∑_{i, j < 3} x_i y_j z_{i,j} + ∑_{r, s < 2} u_{r,s} v_{r,s} w`. -/
@[expose] def rectMMBaseTensor (R : Type*) [Zero R] [One R] :
    Tensor R RectMMInput RectMMInput RectMMOutput
  | Sum.inl i, Sum.inl j, Sum.inl (i', j') => if i = i' ∧ j = j' then 1 else 0
  | Sum.inr a, Sum.inr b, Sum.inr () => if a = b then 1 else 0
  | _, _, _ => 0

private def uCoeff (R : Type*) [Ring R] (i j : Fin 3) (rs : Fin 2 × Fin 2) : R :=
  match i.val, j.val, rs.1.val, rs.2.val with
  | 0, 0, 0, 0 | 0, 1, 0, 1 | 1, 0, 1, 0 | 1, 1, 1, 1 => 1
  | 2, 0, _, 0 | 2, 1, _, 1 => -1
  | _, _, _, _ => 0

private def vCoeff (R : Type*) [Ring R] (i j : Fin 3) (rs : Fin 2 × Fin 2) : R :=
  match i.val, j.val, rs.1.val, rs.2.val with
  | 0, 0, 0, 0 | 0, 1, 0, 1 | 1, 0, 1, 0 | 1, 1, 1, 1 => 1
  | 0, 2, 0, _ | 1, 2, 1, _ => -1
  | _, _, _, _ => 0

private theorem sum_uCoeff {R : Type*} [Ring R] (j : Fin 3) (rs : Fin 2 × Fin 2) :
    ∑ i : Fin 3, uCoeff R i j rs = 0 := by
  obtain ⟨r, s⟩ := rs
  fin_cases j <;> fin_cases r <;> fin_cases s <;> simp [Fin.sum_univ_three, uCoeff]

private theorem sum_vCoeff {R : Type*} [Ring R] (i : Fin 3) (rs : Fin 2 × Fin 2) :
    ∑ j : Fin 3, vCoeff R i j rs = 0 := by
  obtain ⟨r, s⟩ := rs
  fin_cases i <;> fin_cases r <;> fin_cases s <;> simp [Fin.sum_univ_three, vCoeff]

private theorem sum_uCoeff_mul_vCoeff {R : Type*} [Ring R] (a b : Fin 2 × Fin 2) :
    ∑ p : Fin 3 × Fin 3, uCoeff R p.1 p.2 a * vCoeff R p.1 p.2 b = if a = b then 1 else 0 := by
  obtain ⟨r₁, s₁⟩ := a
  obtain ⟨r₂, s₂⟩ := b
  fin_cases r₁ <;> fin_cases s₁ <;> fin_cases r₂ <;> fin_cases s₂ <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, uCoeff, vCoeff]

private noncomputable def termEquiv : Fin 10 ≃ (Fin 3 × Fin 3) ⊕ Unit :=
  Fintype.equivFinOfCardEq (by decide) |>.symm

private noncomputable def baseLeft (R : Type*) [CommRing R] : Matrix (Fin 10) RectMMInput R[X] :=
  Matrix.of fun t x =>
    match termEquiv t, x with
    | Sum.inl (i, _), Sum.inl i' => if i' = i then 1 else 0
    | Sum.inl (i, j), Sum.inr rs => Polynomial.X * C (uCoeff R i j rs)
    | Sum.inr (), Sum.inl _ => 1
    | Sum.inr (), Sum.inr _ => 0

private noncomputable def baseRight (R : Type*) [CommRing R] : Matrix (Fin 10) RectMMInput R[X] :=
  Matrix.of fun t y =>
    match termEquiv t, y with
    | Sum.inl (_, j), Sum.inl j' => if j' = j then 1 else 0
    | Sum.inl (i, j), Sum.inr rs => Polynomial.X * C (vCoeff R i j rs)
    | Sum.inr (), Sum.inl _ => 1
    | Sum.inr (), Sum.inr _ => 0

private noncomputable def baseOut (R : Type*) [CommRing R] : Matrix RectMMOutput (Fin 10) R[X] :=
  Matrix.of fun z t =>
    match z, termEquiv t with
    | Sum.inl (i', j'), Sum.inl (i, j) => if (i', j') = (i, j) then Polynomial.X ^ 2 else 0
    | Sum.inr (), Sum.inl _ => 1
    | Sum.inl _, Sum.inr () => 0
    | Sum.inr (), Sum.inr () => -1

private noncomputable def baseError (R : Type*) [CommRing R] :
    Tensor R[X] RectMMInput RectMMInput RectMMOutput
  | Sum.inl i', Sum.inr rs, Sum.inl (i, j) => if i' = i then C (vCoeff R i j rs) else 0
  | Sum.inr rs, Sum.inl j', Sum.inl (i, j) => if j' = j then C (uCoeff R i j rs) else 0
  | Sum.inr a, Sum.inr b, Sum.inl (i, j) => Polynomial.X * C (uCoeff R i j a * vCoeff R i j b)
  | _, _, _ => 0

private theorem natDegree_baseLeft_le {R : Type*} [CommRing R] (t : Fin 10) (x : RectMMInput) :
    (baseLeft R t x).natDegree ≤ 1 := by
  dsimp only [baseLeft, Matrix.of_apply]
  rcases termEquiv t with ⟨i, j⟩ | ⟨⟩ <;> rcases x with i' | rs <;> dsimp only
  · split_ifs <;> simp
  · nat_degree
  · simp
  · simp

private theorem natDegree_baseRight_le {R : Type*} [CommRing R] (t : Fin 10) (y : RectMMInput) :
    (baseRight R t y).natDegree ≤ 1 := by
  dsimp only [baseRight, Matrix.of_apply]
  rcases termEquiv t with ⟨i, j⟩ | ⟨⟩ <;> rcases y with j' | rs <;> dsimp only
  · split_ifs <;> simp
  · nat_degree
  · simp
  · simp

private theorem natDegree_baseOut_le {R : Type*} [CommRing R] (z : RectMMOutput) (t : Fin 10) :
    (baseOut R z t).natDegree ≤ 2 := by
  dsimp only [baseOut, Matrix.of_apply]
  rcases z with ⟨i', j'⟩ | ⟨⟩ <;> rcases termEquiv t with ⟨i, j⟩ | ⟨⟩ <;> dsimp only
  · split_ifs
    · exact Polynomial.natDegree_X_pow_le 2
    · simp
  · simp
  · simp
  · simp

private theorem map_C_unit_ten {R : Type*} [CommRing R] :
    ((unit 10 : Tensor R _ _ _).map (C : R →+* R[X])) = unit 10 := by
  ext i j k
  simp only [Tensor.map_apply, unit_apply]
  split_ifs <;> simp

private theorem natDegree_restrict_base_le {R : Type*} [CommRing R]
    (x y : RectMMInput) (z : RectMMOutput) :
    (restrict (baseLeft R) (baseRight R) (baseOut R) ((unit 10).map C) x y z).natDegree ≤ 4 := by
  rw [map_C_unit_ten, restrict_unit]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
  have h1 := natDegree_baseLeft_le (R := R) t x
  have h2 := natDegree_baseRight_le (R := R) t y
  have h3 := natDegree_baseOut_le (R := R) z t
  exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add Polynomial.natDegree_mul_le h3).trans
    (by omega))

private theorem restrict_base_eq {R : Type*} [CommRing R] :
    restrict (baseLeft R) (baseRight R) (baseOut R) ((unit 10).map C) =
      (Polynomial.X ^ 2 : R[X]) • (rectMMBaseTensor R).map C +
        (Polynomial.X ^ 3 : R[X]) • baseError R := by
  funext x y z
  rw [map_C_unit_ten, restrict_unit]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Tensor.map_apply]
  have hsum :
      (∑ t : Fin 10, baseLeft R t x * baseRight R t y * baseOut R z t) =
        ∑ p : (Fin 3 × Fin 3) ⊕ Unit,
          baseLeft R (termEquiv.symm p) x * baseRight R (termEquiv.symm p) y *
            baseOut R z (termEquiv.symm p) :=
    Fintype.sum_equiv termEquiv _ _ fun t => by simp only [Equiv.symm_apply_apply]
  rw [hsum, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  simp only [baseLeft, baseRight, baseOut, Matrix.of_apply, Equiv.apply_symm_apply]
  rcases z with ⟨i, j⟩ | ⟨⟩
  · rw [Fintype.sum_eq_single (i, j) (fun ⟨i₁, j₁⟩ hne => by simp [hne.symm])]
    simp only [↓reduceIte, mul_zero, add_zero]
    rcases x with i' | a <;> rcases y with j' | b
    · by_cases hi : i' = i <;> by_cases hj : j' = j <;>
        simp [rectMMBaseTensor, baseError, hi, hj]
    · by_cases hi : i' = i
      · simp only [rectMMBaseTensor, baseError, hi, ↓reduceIte, one_mul, map_zero, mul_zero,
          zero_add]
        ring
      · simp [rectMMBaseTensor, baseError, hi]
    · by_cases hj : j' = j
      · simp only [rectMMBaseTensor, baseError, hj, ↓reduceIte, map_zero, mul_zero, zero_add]
        ring
      · simp [rectMMBaseTensor, baseError, hj]
    · simp only [rectMMBaseTensor, baseError, map_zero, mul_zero, zero_add, map_mul]
      ring
  · rcases x with i' | a <;> rcases y with j' | b
    · rw [Fintype.sum_eq_single (i', j') (fun ⟨i₁, j₁⟩ hne => by
        by_cases h1 : i' = i₁
        · have h2 : j' ≠ j₁ := fun h2 => hne (Prod.ext h1.symm h2.symm)
          simp [h1, h2]
        · simp [h1])]
      simp [rectMMBaseTensor, baseError]
    · simp only [Fintype.sum_prod_type, rectMMBaseTensor, baseError, mul_one, mul_zero,
        zero_mul, add_zero, map_zero]
      rw [Fintype.sum_eq_single i' (fun i hi => by simp [hi.symm])]
      simp only [↓reduceIte, one_mul, ← Finset.mul_sum, ← map_sum, sum_vCoeff, map_zero, mul_zero]
    · simp only [Fintype.sum_prod_type, rectMMBaseTensor, baseError, mul_one, mul_zero,
        zero_mul, add_zero, map_zero]
      rw [Finset.sum_comm, Fintype.sum_eq_single j' (fun j hj => by simp [hj.symm])]
      simp only [↓reduceIte, mul_one, ← Finset.mul_sum, ← map_sum, sum_uCoeff, map_zero, mul_zero]
    · simp only [rectMMBaseTensor, baseError, mul_one, mul_zero, zero_mul, add_zero]
      calc ∑ p : Fin 3 × Fin 3,
            Polynomial.X * C (uCoeff R p.1 p.2 a) * (Polynomial.X * C (vCoeff R p.1 p.2 b))
          = Polynomial.X ^ 2 *
              C (∑ p : Fin 3 × Fin 3, uCoeff R p.1 p.2 a * vCoeff R p.1 p.2 b) := by
              rw [map_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun p _ => by rw [map_mul]; ring
        _ = Polynomial.X ^ 2 * C (if a = b then (1 : R) else 0) := by rw [sum_uCoeff_mul_vCoeff]

/-- **Exact 10-term border-rank identity** ([Bläser][Blaser2013], Section 7, Lemma 7.1(3),
pp. 29–30, which states the general `⟨k, 1, n⟩ ⊕ ⟨1, (k - 1)(n - 1), 1⟩` border-rank bound and
proves the `k = n = 3` specialization formalized here; [Alman and Vassilevska
Williams][AlmanWilliams2026], Section 2.2, Lemma 6 and Footnote 6, pp. 16–17; originally due to
[Schönhage][Schonhage1981], paywalled original not inspected firsthand): over every commutative
ring `R`, `rectMMBaseTensor R` (`⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩`) is an order-`2` degeneration of
`unit 10`. -/
theorem isDegen_rectMMBaseTensor (R : Type*) [CommRing R] :
    IsDegen 2 (rectMMBaseTensor R) (unit 10) :=
  ⟨baseLeft R, baseRight R, baseOut R, baseError R, restrict_base_eq⟩

end BaseIdentity

/-! ### `(10 k)`-th tensor power restriction to `choose (10 * k) k` matrix products -/

section TensorPower

variable {R : Type*} [CommSemiring R]

private abbrev SubsetK (k : ℕ) := { S : Finset (Fin (10 * k)) // S.card = k }

private theorem card_subsetK (k : ℕ) : Fintype.card (SubsetK k) = (10 * k).choose k := by
  classical
  have e : SubsetK k ≃ ↥((Finset.univ : Finset (Fin (10 * k))).powersetCard k) :=
    { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩
      invFun := fun ⟨S, hS⟩ => ⟨S, (Finset.mem_powersetCard.mp hS).2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private noncomputable def eIn (k : ℕ) (S : SubsetK k) :
    { t : Fin (10 * k) // t ∈ S.val } ≃ Fin k :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, S.property])

private noncomputable def eOut (k : ℕ) (S : SubsetK k) :
    { t : Fin (10 * k) // t ∉ S.val } ≃ Fin (9 * k) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, S.property, Fintype.card_fin]; omega)

private def digits3 (k : ℕ) : Fin (3 ^ (9 * k)) ≃ (Fin (9 * k) → Fin 3) :=
  finFunctionFinEquiv.symm

private def digits4 (k : ℕ) : Fin (4 ^ k) ≃ (Fin k → Fin 2 × Fin 2) :=
  finFunctionFinEquiv.symm.trans
    (Equiv.piCongrRight fun _ => (finProdFinEquiv (m := 2) (n := 2)).symm)

private theorem isRestriction_dsum_subsetK_tpow (k : ℕ) :
    IsRestriction
      (dsum fun _ : SubsetK k => (mm (3 ^ (9 * k)) (4 ^ k) (3 ^ (9 * k)) : Tensor R _ _ _))
      (tpow (10 * k) (rectMMBaseTensor R)) := by
  classical
  let fL : SubsetK k × (Fin (3 ^ (9 * k)) × Fin (4 ^ k)) → Fin (10 * k) → RectMMInput :=
    fun ⟨S, a, b⟩ t =>
      if ht : t ∈ S.val then Sum.inr (digits4 k b (eIn k S ⟨t, ht⟩))
      else Sum.inl (digits3 k a (eOut k S ⟨t, ht⟩))
  let fR : SubsetK k × (Fin (4 ^ k) × Fin (3 ^ (9 * k))) → Fin (10 * k) → RectMMInput :=
    fun ⟨S, b, c⟩ t =>
      if ht : t ∈ S.val then Sum.inr (digits4 k b (eIn k S ⟨t, ht⟩))
      else Sum.inl (digits3 k c (eOut k S ⟨t, ht⟩))
  let fO : SubsetK k × (Fin (3 ^ (9 * k)) × Fin (3 ^ (9 * k))) → Fin (10 * k) → RectMMOutput :=
    fun ⟨S, a, c⟩ t =>
      if ht : t ∈ S.val then Sum.inr ()
      else Sum.inl (digits3 k a (eOut k S ⟨t, ht⟩), digits3 k c (eOut k S ⟨t, ht⟩))
  refine ⟨incl fL, incl fR, (incl fO)ᵀ, ?_⟩
  ext ⟨S₁, a₁, b₁⟩ ⟨S₂, b₂, c₂⟩ ⟨S₃, a₃, c₃⟩
  rw [restrict_incl]
  simp only [tpow_apply, dsum_apply, mm_apply]
  by_cases hS : S₁ = S₂ ∧ S₂ = S₃
  · rcases hS with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    have hterm (t : Fin (10 * k)) :
        rectMMBaseTensor R (fL (S₁, a₁, b₁) t) (fR (S₁, b₂, c₂) t) (fO (S₁, a₃, c₃) t) =
          if if ht : t ∈ S₁.val then
              digits4 k b₁ (eIn k S₁ ⟨t, ht⟩) = digits4 k b₂ (eIn k S₁ ⟨t, ht⟩)
            else
              digits3 k a₁ (eOut k S₁ ⟨t, ht⟩) = digits3 k a₃ (eOut k S₁ ⟨t, ht⟩) ∧
              digits3 k c₂ (eOut k S₁ ⟨t, ht⟩) = digits3 k c₃ (eOut k S₁ ⟨t, ht⟩)
          then 1 else 0 := by
      by_cases ht : t ∈ S₁.val <;> simp [fL, fR, fO, ht, rectMMBaseTensor]
    simp_rw [hterm, Fintype.prod_ite_zero, Finset.prod_const_one]
    refine if_congr ⟨fun hall => ?_, fun ⟨ha, hb, hc⟩ t => by subst ha hb hc; split_ifs <;> simp⟩
      rfl rfl
    have hOut (i : Fin (9 * k)) := hall ((eOut k S₁).symm i).val
    have hIn (i : Fin k) := hall ((eIn k S₁).symm i).val
    simp only [((eOut k S₁).symm _).property, ↓reduceDIte, Subtype.coe_eta,
      Equiv.apply_symm_apply] at hOut
    simp only [((eIn k S₁).symm _).property, ↓reduceDIte, Subtype.coe_eta,
      Equiv.apply_symm_apply] at hIn
    exact ⟨(digits3 k).injective (funext fun i => (hOut i).1),
      (digits4 k).injective (funext fun i => hIn i),
      (digits3 k).injective (funext fun i => (hOut i).2)⟩
  · simp only [hS, ↓reduceIte]
    have hdiff : ∃ t : Fin (10 * k), ¬ ((t ∈ S₁.val ↔ t ∈ S₂.val) ∧ (t ∈ S₂.val ↔ t ∈ S₃.val)) := by
      by_contra hall
      push Not at hall
      exact hS ⟨Subtype.ext (Finset.ext fun t => (hall t).1),
        Subtype.ext (Finset.ext fun t => (hall t).2)⟩
    obtain ⟨t, ht⟩ := hdiff
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    by_cases h1 : t ∈ S₁.val <;> by_cases h2 : t ∈ S₂.val <;> by_cases h3 : t ∈ S₃.val <;>
      simp [fL, fR, fO, h1, h2, h3, rectMMBaseTensor] at ht ⊢

/-- Selecting the `k`-subsets of `Fin (10 * k)` restricts the `(10 * k)`-th tensor power of
`rectMMBaseTensor R` to `(10 * k).choose k` disjoint copies of
`mm (3 ^ (9 * k)) (4 ^ k) (3 ^ (9 * k))`. -/
theorem isRestriction_dsum_mm_tpow_rectMMBaseTensor (k : ℕ) :
    IsRestriction
      (dsum fun _ : Fin ((10 * k).choose k) =>
        (mm (3 ^ (9 * k)) (4 ^ k) (3 ^ (9 * k)) : Tensor R _ _ _))
      (tpow (10 * k) (rectMMBaseTensor R)) := by
  classical
  have hcard : Fintype.card (Fin ((10 * k).choose k)) ≤ Fintype.card (SubsetK k) := by
    rw [Fintype.card_fin, card_subsetK]
  exact (isRestriction_dsum_const_of_card_le hcard _).trans (isRestriction_dsum_subsetK_tpow k)

end TensorPower

/-! ### Elementary binomial peak, block-size arithmetic, and level selection -/

section Arithmetic

/-- The rectangular block dimension `M_k = Nat.sqrt ((10 * k).choose k) * 3 ^ (9 * k)`. -/
@[expose] def rectMMBlockSize (k : ℕ) : ℕ :=
  Nat.sqrt ((10 * k).choose k) * 3 ^ (9 * k)

/-- Explicit leading constant `7216 * 10 ^ 10` in the general-`N` rank bound. -/
@[expose] def rectMMConst : ℕ := 7216 * 10 ^ 10

@[simp] theorem rectMMBlockSize_zero : rectMMBlockSize 0 = 1 := by
  simp [rectMMBlockSize]

private theorem rectMMBlockSize_sq (k : ℕ) :
    (rectMMBlockSize k) ^ 2 = (Nat.sqrt ((10 * k).choose k)) ^ 2 * 9 ^ (9 * k) := by
  rw [rectMMBlockSize, mul_pow, ← pow_mul, show 9 * k * 2 = 2 * (9 * k) by ring, pow_mul]
  norm_num

private theorem choose_le_four_mul_sqrt_sq (k : ℕ) :
    (10 * k).choose k ≤ 4 * (Nat.sqrt ((10 * k).choose k)) ^ 2 := by
  have hs1 : 1 ≤ Nat.sqrt ((10 * k).choose k) := Nat.sqrt_pos.mpr (Nat.choose_pos (by omega))
  have hlt : (10 * k).choose k < (Nat.sqrt ((10 * k).choose k) + 1) ^ 2 := Nat.lt_succ_sqrt' _
  nlinarith

/-- Lower bound relating `10 ^ (10 * k)` to `(rectMMBlockSize k) ^ 2`. -/
theorem ten_pow_le_rectMMBlockSize_sq (k : ℕ) :
    10 ^ (10 * k) ≤ (40 * k + 4) * (rectMMBlockSize k) ^ 2 := by
  have h1 := Cslib.add_one_pow_le_mul_choose_mul_pow 9 k
  have h2 := choose_le_four_mul_sqrt_sq k
  calc 10 ^ (10 * k)
      ≤ (10 * k + 1) * ((10 * k).choose k * 9 ^ (9 * k)) := h1
    _ ≤ (10 * k + 1) * ((4 * (Nat.sqrt ((10 * k).choose k)) ^ 2) * 9 ^ (9 * k)) := by gcongr
    _ = (40 * k + 4) * ((Nat.sqrt ((10 * k).choose k)) ^ 2 * 9 ^ (9 * k)) := by ring
    _ = (40 * k + 4) * (rectMMBlockSize k) ^ 2 := by rw [rectMMBlockSize_sq]

/-- Upper bound `rectMMBlockSize k ≤ 10 ^ (5 * k)`. -/
theorem rectMMBlockSize_le_ten_pow (k : ℕ) : rectMMBlockSize k ≤ 10 ^ (5 * k) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _) ?_
  have hs : (Nat.sqrt ((10 * k).choose k)) ^ 2 ≤ (10 * k).choose k := by
    rw [sq]; exact Nat.sqrt_le _
  calc (rectMMBlockSize k) ^ 2
      = (Nat.sqrt ((10 * k).choose k)) ^ 2 * 9 ^ (9 * k) := rectMMBlockSize_sq k
    _ ≤ (10 * k).choose k * 9 ^ (9 * k) := Nat.mul_le_mul_right _ hs
    _ ≤ 10 ^ (10 * k) := by
          simpa only [show 10 * k - k = 9 * k by omega] using
            Cslib.choose_mul_pow_le_add_one_pow 9 (10 * k) k
    _ = (10 ^ (5 * k)) ^ 2 := by rw [← pow_mul, show 5 * k * 2 = 10 * k by ring]

private theorem rectMMBlockSize_lt_four_pow {k : ℕ} (hk : 1 ≤ k) :
    rectMMBlockSize k < 4 ^ (9 * k) := by
  calc rectMMBlockSize k
      ≤ 10 ^ (5 * k) := rectMMBlockSize_le_ten_pow k
    _ = (10 ^ 5) ^ k := by rw [pow_mul]
    _ < (4 ^ 9) ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
    _ = 4 ^ (9 * k) := by rw [← pow_mul]

private theorem choose_succ_mul_nine_pow_le (k : ℕ) :
    (10 * (k + 1)).choose (k + 1) * 9 ^ (9 * (k + 1)) ≤
      (10 * k).choose k * 9 ^ (9 * k) * 10 ^ 10 := by
  rw [show 10 * (k + 1) = 10 + 10 * k by omega, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose 10 i * (10 * k).choose j),
    Finset.sum_mul]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (k + 2)) :
      Nat.choose 10 j * (10 * k).choose (k + 1 - j) * 9 ^ (9 * (k + 1)) ≤
        (10 * k).choose k * 9 ^ (9 * k) * (Nat.choose 10 j * 9 ^ (10 - j)) := by
    by_cases h : j ≤ 10 ∧ k + 1 - j ≤ 10 * k
    · have hjlt : j < k + 2 := Finset.mem_range.mp hj
      have hexp : 9 * (k + 1) = (10 * k - (k + 1 - j)) + (10 - j) := by omega
      rw [hexp, pow_add]
      calc Nat.choose 10 j * (10 * k).choose (k + 1 - j) *
            (9 ^ (10 * k - (k + 1 - j)) * 9 ^ (10 - j))
          = ((10 * k).choose (k + 1 - j) * 9 ^ (10 * k - (k + 1 - j))) *
              (Nat.choose 10 j * 9 ^ (10 - j)) := by ring
        _ ≤ ((10 * k).choose k * 9 ^ (9 * k)) * (Nat.choose 10 j * 9 ^ (10 - j)) :=
            Nat.mul_le_mul_right _ (Cslib.choose_mul_pow_le_peak 9 k (k + 1 - j))
    · rcases not_and_or.mp h with h10 | hk10
      · simp [Nat.choose_eq_zero_of_lt (show 10 < j by omega)]
      · simp [Nat.choose_eq_zero_of_lt (show 10 * k < k + 1 - j by omega)]
  have h10 : 10 ^ 10 = ∑ j ∈ Finset.range 11, Nat.choose 10 j * 9 ^ (10 - j) := by
    simpa only [one_pow, one_mul, Nat.cast_id, mul_comm (9 ^ _)] using
      (show (1 + 9 : ℕ) ^ 10 = _ from add_pow (1 : ℕ) 9 10)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, h10]
  refine Nat.mul_le_mul_left _ ?_
  calc ∑ j ∈ Finset.range (k + 2), Nat.choose 10 j * 9 ^ (10 - j)
      = ∑ j ∈ Finset.range (k + 2) ∩ Finset.range 11, Nat.choose 10 j * 9 ^ (10 - j) := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left fun j hj hnot => ?_
          simp only [Finset.mem_inter, Finset.mem_range] at hj hnot
          simp [Nat.choose_eq_zero_of_lt (show 10 < j by omega)]
    _ ≤ ∑ j ∈ Finset.range 11, Nat.choose 10 j * 9 ^ (10 - j) :=
          Finset.sum_le_sum_of_subset Finset.inter_subset_right

private theorem rectMMBlockSize_succ_le (k : ℕ) :
    rectMMBlockSize (k + 1) ≤ 2 * 10 ^ 5 * rectMMBlockSize k := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _) ?_
  have hs1 : (Nat.sqrt ((10 * (k + 1)).choose (k + 1))) ^ 2 ≤ (10 * (k + 1)).choose (k + 1) := by
    rw [sq]; exact Nat.sqrt_le _
  have hc := choose_succ_mul_nine_pow_le k
  have h4 := choose_le_four_mul_sqrt_sq k
  calc (rectMMBlockSize (k + 1)) ^ 2
      = (Nat.sqrt ((10 * (k + 1)).choose (k + 1))) ^ 2 * 9 ^ (9 * (k + 1)) :=
          rectMMBlockSize_sq (k + 1)
    _ ≤ (10 * (k + 1)).choose (k + 1) * 9 ^ (9 * (k + 1)) := Nat.mul_le_mul_right _ hs1
    _ ≤ (10 * k).choose k * 9 ^ (9 * k) * 10 ^ 10 := hc
    _ ≤ (4 * (Nat.sqrt ((10 * k).choose k)) ^ 2) * 9 ^ (9 * k) * 10 ^ 10 := by gcongr
    _ = (2 * 10 ^ 5) ^ 2 * ((Nat.sqrt ((10 * k).choose k)) ^ 2 * 9 ^ (9 * k)) := by ring
    _ = (2 * 10 ^ 5 * rectMMBlockSize k) ^ 2 := by rw [← rectMMBlockSize_sq]; ring

private theorem two_pow_thirteen_mul_le_rectMMBlockSize (k : ℕ) :
    2 ^ (13 * k) ≤ rectMMBlockSize k := by
  cases k with
  | zero => simp
  | succ k =>
      have h44 : 40 * (k + 1) + 4 ≤ 10 ^ (2 * (k + 1)) := by
        induction k with
        | zero => decide
        | succ k ih =>
            calc 40 * (k + 1 + 1) + 4
                ≤ 100 * (40 * (k + 1) + 4) := by omega
              _ ≤ 100 * 10 ^ (2 * (k + 1)) := Nat.mul_le_mul_left 100 ih
              _ = 10 ^ (2 * (k + 1 + 1)) := by
                  rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega, pow_add]; ring
      have h10 : 10 ^ (4 * (k + 1)) ≤ rectMMBlockSize (k + 1) := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _) ?_
        refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 10 ^ (2 * (k + 1)))
        calc 10 ^ (2 * (k + 1)) * (10 ^ (4 * (k + 1))) ^ 2
            = 10 ^ (10 * (k + 1)) := by
                rw [← pow_mul, ← pow_add, show 2 * (k + 1) + 4 * (k + 1) * 2 = 10 * (k + 1) by ring]
          _ ≤ (40 * (k + 1) + 4) * (rectMMBlockSize (k + 1)) ^ 2 :=
                ten_pow_le_rectMMBlockSize_sq (k + 1)
          _ ≤ 10 ^ (2 * (k + 1)) * (rectMMBlockSize (k + 1)) ^ 2 := Nat.mul_le_mul_right _ h44
      calc 2 ^ (13 * (k + 1))
          = (2 ^ 13) ^ (k + 1) := by rw [pow_mul]
        _ ≤ (10 ^ 4) ^ (k + 1) := Nat.pow_le_pow_left (by decide) _
        _ = 10 ^ (4 * (k + 1)) := by rw [← pow_mul]
        _ ≤ rectMMBlockSize (k + 1) := h10

private theorem rectLevelFor_exists (n : ℕ) : ∃ k : ℕ, n ≤ rectMMBlockSize k :=
  ⟨n, by
    calc n ≤ 2 ^ n := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (13 * n) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ rectMMBlockSize n := two_pow_thirteen_mul_le_rectMMBlockSize n⟩

/-- Least tensor-power level `k` such that `n ≤ rectMMBlockSize k`. -/
def rectLevelFor (n : ℕ) : ℕ :=
  Nat.find (rectLevelFor_exists n)

/-- `rectMMBlockSize (rectLevelFor n)` covers `n`. -/
theorem le_rectMMBlockSize_rectLevelFor (n : ℕ) : n ≤ rectMMBlockSize (rectLevelFor n) :=
  Nat.find_spec (rectLevelFor_exists n)

/-- Minimality of `rectLevelFor n`: every smaller level has block size strictly below `n`. -/
theorem rectMMBlockSize_lt_of_lt_rectLevelFor {n k : ℕ} (hk : k < rectLevelFor n) :
    rectMMBlockSize k < n :=
  Nat.lt_of_not_ge (Nat.find_min (rectLevelFor_exists n) hk)

/-- For `n ≤ 1`, the least covering level is `0`. -/
theorem rectLevelFor_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) : rectLevelFor n = 0 :=
  Nat.eq_zero_of_le_zero
    (Nat.find_min' (rectLevelFor_exists n) (by rw [rectMMBlockSize_zero]; omega))

private theorem one_le_rectLevelFor {n : ℕ} (hn : 2 ≤ n) : 1 ≤ rectLevelFor n := by
  by_contra! h0
  have hle := le_rectMMBlockSize_rectLevelFor n
  rw [show rectLevelFor n = 0 by omega, rectMMBlockSize_zero] at hle
  omega

/-- Consecutive-level padding bound: `rectMMBlockSize (rectLevelFor n) ≤ 2 * 10 ^ 5 * n`
whenever `1 ≤ n`. -/
theorem rectMMBlockSize_rectLevelFor_le {n : ℕ} (hn : 1 ≤ n) :
    rectMMBlockSize (rectLevelFor n) ≤ 2 * 10 ^ 5 * n := by
  by_cases hn1 : n ≤ 1
  · rw [rectLevelFor_eq_zero_of_le_one hn1, rectMMBlockSize_zero]
    omega
  · have hpos := one_le_rectLevelFor (show 2 ≤ n by omega)
    have hpred := rectMMBlockSize_lt_of_lt_rectLevelFor
      (show rectLevelFor n - 1 < rectLevelFor n by omega)
    rw [show rectLevelFor n = (rectLevelFor n - 1) + 1 by omega]
    exact (rectMMBlockSize_succ_le _).trans (Nat.mul_le_mul_left _ hpred.le)

/-- Logarithmic upper bound `rectLevelFor n ≤ Nat.log 2 n / 13 + 1` for all `n : ℕ`. -/
theorem rectLevelFor_le_log (n : ℕ) : rectLevelFor n ≤ Nat.log 2 n / 13 + 1 := by
  by_cases hn : n ≤ 1
  · rw [rectLevelFor_eq_zero_of_le_one hn]; omega
  · have hpos := one_le_rectLevelFor (show 2 ≤ n by omega)
    have hpred := rectMMBlockSize_lt_of_lt_rectLevelFor
      (show rectLevelFor n - 1 < rectLevelFor n by omega)
    have hlog : 13 * (rectLevelFor n - 1) ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by decide)
        ((two_pow_thirteen_mul_le_rectMMBlockSize _).trans hpred.le)
    omega

/-- Thin-dimension coverage: `Nat.nthRoot 9 n + 1 ≤ 4 ^ rectLevelFor n` whenever `2 ≤ n`. -/
theorem nthRoot_nine_add_one_le_four_pow_rectLevelFor {n : ℕ} (hn : 2 ≤ n) :
    Nat.nthRoot 9 n + 1 ≤ 4 ^ rectLevelFor n := by
  have hlt : n < (4 ^ rectLevelFor n) ^ 9 := by
    calc n ≤ rectMMBlockSize (rectLevelFor n) := le_rectMMBlockSize_rectLevelFor n
      _ < 4 ^ (9 * rectLevelFor n) := rectMMBlockSize_lt_four_pow (one_le_rectLevelFor hn)
      _ = (4 ^ rectLevelFor n) ^ 9 := by rw [← pow_mul, mul_comm]
  by_contra! hgt
  have hle : 4 ^ rectLevelFor n ≤ Nat.nthRoot 9 n := Nat.lt_succ_iff.mp hgt
  have hpow : (4 ^ rectLevelFor n) ^ 9 ≤ (Nat.nthRoot 9 n) ^ 9 := Nat.pow_le_pow_left hle 9
  have hroot : (Nat.nthRoot 9 n) ^ 9 ≤ n := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  omega

end Arithmetic

/-! ### Field-uniform rectangular matrix multiplication rank bounds -/

section RankBounds

variable {K : Type*} [Field K]

/-- Bilinear rank bound at block size `rectMMBlockSize k` over any field `K` admitting
`40 * k + 1` distinct points. -/
theorem rank_mm_rectMMBlockSize_of_inj (k : ℕ) (pts : Fin (40 * k + 1) → K)
    (hpts : Function.Injective pts) :
    Rank ((40 * k + 1) * 10 ^ (10 * k))
      (mm (R := K) (rectMMBlockSize k) (4 ^ k) (rectMMBlockSize k)) := by
  classical
  let e : Fin (4 * (10 * k) + 1) ≃ Fin (40 * k + 1) := finCongr (by ring)
  have hpow : Rank ((4 * (10 * k) + 1) * 10 ^ (10 * k)) (tpow (10 * k) (rectMMBaseTensor K)) :=
    IsDegen.rank_tpow_of_natDegree_le_of_inj (baseLeft K) (baseRight K) (baseOut K) (baseError K)
      restrict_base_eq natDegree_restrict_base_le (10 * k) (pts ∘ e) (hpts.comp e.injective)
  have hpow' : Rank ((40 * k + 1) * 10 ^ (10 * k)) (tpow (10 * k) (rectMMBaseTensor K)) :=
    hpow.mono (by rw [show 4 * (10 * k) = 40 * k by ring])
  let s := Nat.sqrt ((10 * k).choose k)
  have hcard : Fintype.card (Fin (s * 1 * s)) ≤ Fintype.card (Fin ((10 * k).choose k)) := by
    rw [Fintype.card_fin, Fintype.card_fin, mul_one]
    exact Nat.sqrt_le _
  have hpack :
      IsRestriction
        (mm (R := K) (rectMMBlockSize k) (4 ^ k) (rectMMBlockSize k))
        (tpow (10 * k) (rectMMBaseTensor K)) :=
    (isRestriction_mm_of_eq rfl (one_mul _).symm rfl).trans <|
      (isRestriction_mm_mul_dsum s 1 s (3 ^ (9 * k)) (4 ^ k) (3 ^ (9 * k))).trans <|
        (isRestriction_dsum_const_of_card_le hcard _).trans
          (isRestriction_dsum_mm_tpow_rectMMBaseTensor k)
  exact hpow'.of_isRestriction hpack

/-- **Field-uniform rectangular matrix multiplication rank bound (explicit evaluation points):**
for every `N : ℕ` and every field `K` with `40 * (Nat.log 2 N / 13 + 1) + 1` distinct elements,
`Tensor.mm N (Nat.nthRoot 9 N + 1) N` has bilinear rank at most
`rectMMConst * N ^ 2 * (Nat.log 2 N + 1) ^ 2`. -/
theorem rank_mm_rect_of_inj (N : ℕ)
    (pts : Fin (40 * (Nat.log 2 N / 13 + 1) + 1) → K) (hpts : Function.Injective pts) :
    Rank (rectMMConst * N ^ 2 * (Nat.log 2 N + 1) ^ 2)
      (mm (R := K) N (Nat.nthRoot 9 N + 1) N) := by
  classical
  by_cases hN : N ≤ 1
  · rcases N with _ | _ | N
    · exact (rank_mm (R := K) 0 (Nat.nthRoot 9 0 + 1) 0).mono (by simp)
    · have hroot : Nat.nthRoot 9 1 = 1 := Nat.nthRoot_eq_of_le_of_lt (by decide) (by decide)
      exact (rank_mm (R := K) 1 (Nat.nthRoot 9 1 + 1) 1).mono (by rw [hroot, rectMMConst]; norm_num)
    · omega
  · have hN2 : 2 ≤ N := by omega
    set k := rectLevelFor N
    have hk_le : k ≤ Nat.log 2 N / 13 + 1 := rectLevelFor_le_log N
    have hpts_k : 40 * k + 1 ≤ 40 * (Nat.log 2 N / 13 + 1) + 1 := by omega
    have hrank_k :=
      rank_mm_rectMMBlockSize_of_inj k (pts ∘ Fin.castLE hpts_k)
        (hpts.comp (Fin.castLE_injective hpts_k))
    have hpad :
        IsRestriction (mm (R := K) N (Nat.nthRoot 9 N + 1) N)
          (mm (R := K) (rectMMBlockSize k) (4 ^ k) (rectMMBlockSize k)) :=
      isRestriction_mm_of_le_rect (le_rectMMBlockSize_rectLevelFor N)
        (nthRoot_nine_add_one_le_four_pow_rectLevelFor hN2) (le_rectMMBlockSize_rectLevelFor N)
    refine (hrank_k.of_isRestriction hpad).mono ?_
    have hf1 : 40 * k + 1 ≤ 41 * (Nat.log 2 N + 1) := by omega
    have hf2 : 40 * k + 4 ≤ 44 * (Nat.log 2 N + 1) := by omega
    have hMsq : (rectMMBlockSize k) ^ 2 ≤ (2 * 10 ^ 5 * N) ^ 2 :=
      Nat.pow_le_pow_left (rectMMBlockSize_rectLevelFor_le (by omega)) 2
    calc (40 * k + 1) * 10 ^ (10 * k)
        ≤ (40 * k + 1) * ((40 * k + 4) * (rectMMBlockSize k) ^ 2) :=
          Nat.mul_le_mul_left _ (ten_pow_le_rectMMBlockSize_sq k)
      _ ≤ (41 * (Nat.log 2 N + 1)) * ((44 * (Nat.log 2 N + 1)) * (2 * 10 ^ 5 * N) ^ 2) := by
          gcongr
      _ = rectMMConst * N ^ 2 * (Nat.log 2 N + 1) ^ 2 := by rw [rectMMConst]; ring

/-- **Finite-field rectangular matrix multiplication rank bound:** for every `N : ℕ` and every
finite field `K` with `40 * (Nat.log 2 N / 13 + 1) < Fintype.card K`,
`Tensor.mm N (Nat.nthRoot 9 N + 1) N` has bilinear rank at most
`rectMMConst * N ^ 2 * (Nat.log 2 N + 1) ^ 2`. -/
theorem rank_mm_rect_of_card_gt [Fintype K] (N : ℕ)
    (hK : 40 * (Nat.log 2 N / 13 + 1) < Fintype.card K) :
    Rank (rectMMConst * N ^ 2 * (Nat.log 2 N + 1) ^ 2)
      (mm (R := K) N (Nat.nthRoot 9 N + 1) N) := by
  have hle : Fintype.card (Fin (40 * (Nat.log 2 N / 13 + 1) + 1)) ≤ Fintype.card K := by
    rw [Fintype.card_fin]
    exact hK
  exact (Function.Embedding.nonempty_of_card_le hle).elim fun e =>
    rank_mm_rect_of_inj N e e.injective

/-- **All-characteristic rectangular matrix multiplication rank bound (`ω(1, 1/9, 1) ≤ 2`):**
over every infinite field `K` (of arbitrary characteristic, including `char K = 2` and
`char K = 0`) and every `N : ℕ`, `Tensor.mm N (Nat.nthRoot 9 N + 1) N` has bilinear rank at most
`rectMMConst * N ^ 2 * (Nat.log 2 N + 1) ^ 2`. -/
theorem rank_mm_rect [Infinite K] (N : ℕ) :
    Rank (rectMMConst * N ^ 2 * (Nat.log 2 N + 1) ^ 2)
      (mm (R := K) N (Nat.nthRoot 9 N + 1) N) :=
  let e : Fin (40 * (Nat.log 2 N / 13 + 1) + 1) ↪ K :=
    Fin.valEmbedding.trans (Infinite.natEmbedding K)
  rank_mm_rect_of_inj N e e.injective

/-- **Asymptotic rectangular matrix multiplication exponent `ω(1, 1/9, 1) ≤ 2`:** over every
infinite field `K` and every `ε > 0`, for all sufficiently large `N`,
`Tensor.mm N (Nat.nthRoot 9 N + 1) N` admits a bilinear algorithm of rank at most
`N ^ (2 + ε)`. -/
theorem eventually_rank_mm_rect_le_rpow [Infinite K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ r : ℕ, Rank r (mm (R := K) N (Nat.nthRoot 9 N + 1) N) ∧ (r : ℝ) ≤ (N : ℝ) ^ (2 + ε) := by
  have hconst_pos : (0 : ℝ) < rectMMConst := by rw [rectMMConst]; positivity
  filter_upwards [Nat.eventually_mul_log_add_pow_le_rpow one_lt_two 0 1 2 hconst_pos hε,
    Filter.eventually_ge_atTop 1] with N hlog hN1
  refine ⟨rectMMConst * N ^ 2 * (Nat.log 2 N + 1) ^ 2, rank_mm_rect N, ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  simp only [Nat.add_zero, Nat.cast_one] at hlog
  calc ((rectMMConst * N ^ 2 * (Nat.log 2 N + 1) ^ 2 : ℕ) : ℝ)
      = (N : ℝ) ^ (2 : ℕ) * ((rectMMConst : ℝ) * ((Nat.log 2 N : ℝ) + 1) ^ 2) := by
          push_cast; ring
    _ ≤ (N : ℝ) ^ (2 : ℕ) * (N : ℝ) ^ ε := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (N : ℝ) ^ (2 + ε) := by rw [← Real.rpow_natCast, ← Real.rpow_add hNpos]; norm_num

end RankBounds

end Cslib.Tensor
