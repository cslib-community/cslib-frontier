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
import CslibFrontier.Tactic.NatDegree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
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

These statements and explicit constants are original formalizations following Schönhage's partial
matrix multiplication paradigm ([Schönhage][Schonhage1981];
[Bürgisser, Clausen and Shokrollahi][BurgisserClausenShokrollahi1997], Chapters 14–15) and Bini's
interpolation conversion ([Bini][Bini1980]), serving as the algebraic tensor-rank foundation toward
fast rectangular matrix multiplication in circuit-SAT pipelines ([Williams][Williams2014]):

1. **Exact 10-term `R[ε]` border-rank identity (`rectMMBaseTensor`, `isDegen_rectMMBaseTensor`):**
   Over any `[CommRing R]`, Schönhage's `10`-term polynomial restriction
   `∑_{i, j < 3} (x_i + ε u_{i,j})(y_j + ε v_{i,j})(ε² z_{i,j} + w) - (∑_i x_i)(∑_j y_j) w`,
   with `u_{i,2} = 0`, `u_{2,s} = -(u_{0,s} + u_{1,s})`, `v_{2,j} = 0`, and
   `v_{r,2} = -(v_{r,0} + v_{r,1})`, has degree at most `4` in `ε`, vanishing `ε⁰` and `ε¹`
   coefficients, and `ε²` coefficient equal to the direct sum `⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩`.
2. **`(10 k)`-th tensor power and unique binomial peak
   (`isRestriction_dsum_mm_tpow_rectMMBaseTensor`):**
   Selecting the `k`-element subsets of `Fin (10 * k)` restricts `tpow (10 * k) rectMMBaseTensor`
   to `C_k = (10 * k).choose k` disjoint copies of `mm (3 ^ (9 * k)) (4 ^ k) (3 ^ (9 * k))`.
   Elementary term-ratio comparison shows `T(j) = (10 * k).choose j * 9 ^ (10 * k - j)` peaks
   uniquely at `j = k`, yielding `10 ^ (10 * k) ≤ (10 * k + 1) * C_k * 9 ^ (9 * k)` and the
   consecutive ratio `C_{k+1} * 9 ^ 9 ≤ C_k * 10 ^ 10`.
3. **Direct-sum block packing (`isRestriction_mm_mul_dsum`, `rectMMBlockSize`, `rectLevelFor`):**
   Duplicating `s` row blocks and `s` column blocks embeds `mm (s * p) q (s * r)` into `s * s`
   disjoint copies of `mm p q r`. Setting `s_k = Nat.sqrt C_k` and
   `rectMMBlockSize k = s_k * 3 ^ (9 * k)` satisfies
   `10 ^ (10 * k) ≤ (40 * k + 4) * (rectMMBlockSize k) ^ 2`,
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

* `Cslib.Tensor.isRestriction_mm_mul_dsum`: block-packing `s * s` copies of `mm p q r` into
  `mm (s * p) q (s * r)`.
* `Cslib.Tensor.isDegen_rectMMBaseTensor`: characteristic-free order-`2` degeneration of `unit 10`
  to `rectMMBaseTensor` (with explicit degree-`≤ 4` witness).
* `Cslib.Tensor.isRestriction_dsum_mm_tpow_rectMMBaseTensor`: restriction of the `(10 * k)`-th
  tensor power to `(10 * k).choose k` copies of `mm (3 ^ (9 * k)) (4 ^ k) (3 ^ (9 * k))`.
* `Cslib.Tensor.rank_mm_rectMMBlockSize_of_inj`, `Cslib.Tensor.rank_mm_rectMMBlockSize_of_card_gt`:
  bilinear rank bounds at block sizes `rectMMBlockSize k`.
* `Cslib.Tensor.rank_mm_rect_of_inj`, `Cslib.Tensor.rank_mm_rect_of_card_gt`,
  `Cslib.Tensor.rank_mm_rect`: uniform `O(N ^ 2 * (Nat.log 2 N + 1) ^ 2)` rank bounds for
  `Tensor.mm N (Nat.nthRoot 9 N + 1) N` for all `N : ℕ`.
* `Cslib.Tensor.eventually_rank_mm_rect_le_rpow`: asymptotic `N ^ (2 + ε)` rank bound
  (`ω(1, 1/9, 1) ≤ 2`) over every infinite field.

## References

* [D. Bini, *Relations between exact and approximate bilinear algorithms*][Bini1980]
* [P. Bürgisser, M. Clausen, M. A. Shokrollahi, *Algebraic Complexity
  Theory*][BurgisserClausenShokrollahi1997], Chapters 14–15
* [A. Schönhage, *Partial and total matrix multiplication*][Schonhage1981]
* [R. Williams, *New Algorithms and Lower Bounds for Circuits With Linear Threshold
  Gates*][Williams2014]
-/

public section

namespace Cslib.Tensor

open Matrix Finset Polynomial

/-! ### Direct-sum block packing -/

section Structural

variable {R : Type*} [CommSemiring R]

/-- Block-packing `s * s` independent copies of `mm p q r` into `mm (s * p) q (s * r)` by
duplicating each `p × q` row block across `s` column blocks and each `q × r` column block across
`s` row blocks. -/
theorem isRestriction_mm_mul_dsum (s p q r : ℕ) :
    IsRestriction (mm (s * p) q (s * r) : Tensor R _ _ _)
      (dsum fun _ : Fin s × Fin s => (mm p q r : Tensor R _ _ _)) := by
  let α : Matrix ((Fin s × Fin s) × (Fin p × Fin q)) (Fin (s * p) × Fin q) R :=
    Matrix.of fun ⟨⟨u, _⟩, ⟨i, j⟩⟩ ⟨ip, j'⟩ => if finProdFinEquiv (u, i) = ip ∧ j = j' then 1 else 0
  let β : Matrix ((Fin s × Fin s) × (Fin q × Fin r)) (Fin q × Fin (s * r)) R :=
    Matrix.of fun ⟨⟨_, v⟩, ⟨j, l⟩⟩ ⟨j', lr⟩ => if j = j' ∧ finProdFinEquiv (v, l) = lr then 1 else 0
  let γ : Matrix (Fin (s * p) × Fin (s * r)) ((Fin s × Fin s) × (Fin p × Fin r)) R :=
    Matrix.of fun ⟨ip, lr⟩ ⟨⟨u, v⟩, ⟨i, l⟩⟩ =>
      if finProdFinEquiv (u, i) = ip ∧ finProdFinEquiv (v, l) = lr then 1 else 0
  refine ⟨α, β, γ, ?_⟩
  ext ⟨ip, j₁⟩ ⟨j₂, lr⟩ ⟨ip', lr'⟩
  rcases hip : finProdFinEquiv.symm ip' with ⟨u₀, i₀⟩
  rcases hlr : finProdFinEquiv.symm lr' with ⟨v₀, l₀⟩
  have hip' : finProdFinEquiv (u₀, i₀) = ip' := hip ▸ finProdFinEquiv.apply_symm_apply ip'
  have hlr' : finProdFinEquiv (v₀, l₀) = lr' := hlr ▸ finProdFinEquiv.apply_symm_apply lr'
  have hγ_zero : ∀ z : (Fin s × Fin s) × (Fin p × Fin r),
      z ≠ ((u₀, v₀), (i₀, l₀)) → γ (ip', lr') z = 0 := by
    rintro ⟨⟨u, v⟩, ⟨i, l⟩⟩ hz
    dsimp only [γ, Matrix.of_apply]
    split_ifs with h
    · exfalso
      apply hz
      have h1 := finProdFinEquiv.injective (h.1.trans hip'.symm)
      have h2 := finProdFinEquiv.injective (h.2.trans hlr'.symm)
      cases h1; cases h2; rfl
    · rfl
  simp only [restrict, mm_apply]
  trans ∑ x' : (Fin s × Fin s) × (Fin p × Fin q), ∑ y' : (Fin s × Fin s) × (Fin q × Fin r),
      α x' (ip, j₁) * β y' (j₂, lr) * γ (ip', lr') ((u₀, v₀), (i₀, l₀)) *
        dsum (fun _ : Fin s × Fin s => (mm p q r : Tensor R _ _ _)) x' y' ((u₀, v₀), (i₀, l₀))
  · refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
    exact Fintype.sum_eq_single ((u₀, v₀), (i₀, l₀)) fun z hz => by simp [hγ_zero z hz]
  rw [Fintype.sum_eq_single ((u₀, v₀), (i₀, j₁)) (fun ⟨uv, ij⟩ hne =>
    Finset.sum_eq_zero fun y' _ => by
      by_cases huv : uv = (u₀, v₀)
      · subst huv
        by_cases hi : ij.1 = i₀
        · have hj : ij.2 ≠ j₁ := fun hj => hne (Prod.ext rfl (Prod.ext hi hj))
          simp [α, hj]
        · simp [dsum_apply, hi]
      · have hne' : ¬ (uv = y'.1 ∧ y'.1 = (u₀, v₀)) := fun ⟨h1, h2⟩ => huv (h1.trans h2)
        simp [dsum_apply, hne'])]
  rw [Fintype.sum_eq_single ((u₀, v₀), (j₂, l₀)) (fun ⟨uv, jl⟩ hne => by
    by_cases huv : uv = (u₀, v₀)
    · subst huv
      by_cases hj : jl.1 = j₂
      · have hl : jl.2 ≠ l₀ := fun hl => hne (Prod.ext rfl (Prod.ext hj hl))
        simp [dsum_apply, hl]
      · simp [β, hj]
    · simp [dsum_apply, huv])]
  simp only [α, β, γ, Matrix.of_apply, dsum_apply, mm_apply, hip', hlr', and_self, and_true,
    true_and, ↓reduceIte, mul_one]
  by_cases h1 : ip' = ip <;> by_cases h2 : j₁ = j₂ <;> by_cases h3 : lr' = lr <;>
    simp [h1, h2, h3, Ne.symm]

end Structural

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

/-- **Exact 10-term border-rank identity:** over every commutative ring `R`, `rectMMBaseTensor R`
(`⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩`) is an order-`2` degeneration of `unit 10` (with witness degree `≤ 4`). -/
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
    refine ⟨(digits3 k).injective (funext fun i => ?_),
      (digits4 k).injective (funext fun i => ?_),
      (digits3 k).injective (funext fun i => ?_)⟩
    · have ht := hall ((eOut k S₁).symm i).val
      have hnot : ((eOut k S₁).symm i).val ∉ S₁.val := ((eOut k S₁).symm i).property
      simp only [hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] at ht
      exact ht.1
    · have ht := hall ((eIn k S₁).symm i).val
      have hmem : ((eIn k S₁).symm i).val ∈ S₁.val := ((eIn k S₁).symm i).property
      simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] at ht
      exact ht
    · have ht := hall ((eOut k S₁).symm i).val
      have hnot : ((eOut k S₁).symm i).val ∉ S₁.val := ((eOut k S₁).symm i).property
      simp only [hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] at ht
      exact ht.2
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

private theorem one_le_sqrt_choose (k : ℕ) : 1 ≤ Nat.sqrt ((10 * k).choose k) :=
  Nat.sqrt_pos.mpr (Nat.choose_pos (by omega))

theorem one_le_rectMMBlockSize (k : ℕ) : 1 ≤ rectMMBlockSize k :=
  Nat.mul_pos (one_le_sqrt_choose k) (by positivity)

private theorem rectMMBlockSize_sq (k : ℕ) :
    (rectMMBlockSize k) ^ 2 = (Nat.sqrt ((10 * k).choose k)) ^ 2 * 9 ^ (9 * k) := by
  rw [rectMMBlockSize, mul_pow, ← pow_mul, show 9 * k * 2 = 2 * (9 * k) by ring, pow_mul]
  norm_num

private theorem binomial_term_le_succ (k j : ℕ) (hj : j < k) :
    (10 * k).choose j * 9 ^ (10 * k - j) ≤
      (10 * k).choose (j + 1) * 9 ^ (10 * k - (j + 1)) := by
  have hsub : 10 * k - j = (10 * k - (j + 1)) + 1 := by omega
  have hch : (10 * k).choose (j + 1) * (j + 1) = (10 * k).choose j * (10 * k - j) := by
    simpa [mul_comm] using Nat.choose_succ_right_eq (10 * k) j
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos j)
  calc (10 * k).choose j * 9 ^ (10 * k - j) * (j + 1)
      = (10 * k).choose j * (9 * (j + 1)) * 9 ^ (10 * k - (j + 1)) := by
          rw [hsub, pow_succ]; ring
    _ ≤ (10 * k).choose j * (10 * k - j) * 9 ^ (10 * k - (j + 1)) := by gcongr; omega
    _ = (10 * k).choose (j + 1) * 9 ^ (10 * k - (j + 1)) * (j + 1) := by rw [← hch]; ring

private theorem binomial_term_succ_le (k j : ℕ) (hk : k ≤ j) (hj : j < 10 * k) :
    (10 * k).choose (j + 1) * 9 ^ (10 * k - (j + 1)) ≤
      (10 * k).choose j * 9 ^ (10 * k - j) := by
  have hsub : 10 * k - j = (10 * k - (j + 1)) + 1 := by omega
  have hch : (10 * k).choose (j + 1) * (j + 1) = (10 * k).choose j * (10 * k - j) := by
    simpa [mul_comm] using Nat.choose_succ_right_eq (10 * k) j
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos j)
  calc (10 * k).choose (j + 1) * 9 ^ (10 * k - (j + 1)) * (j + 1)
      = (10 * k).choose j * (10 * k - j) * 9 ^ (10 * k - (j + 1)) := by rw [← hch]; ring
    _ ≤ (10 * k).choose j * (9 * (j + 1)) * 9 ^ (10 * k - (j + 1)) := by gcongr; omega
    _ = (10 * k).choose j * 9 ^ (10 * k - j) * (j + 1) := by rw [hsub, pow_succ]; ring

private theorem binomial_term_le_peak (k j : ℕ) (hj : j ≤ 10 * k) :
    (10 * k).choose j * 9 ^ (10 * k - j) ≤ (10 * k).choose k * 9 ^ (9 * k) := by
  rw [show 9 * k = 10 * k - k by omega]
  rcases le_total j k with hjk | hkj
  · rcases Nat.exists_eq_add_of_le hjk with ⟨d, rfl⟩
    have hgo : ∀ m : ℕ, j + m ≤ j + d →
        (10 * (j + d)).choose j * 9 ^ (10 * (j + d) - j) ≤
          (10 * (j + d)).choose (j + m) * 9 ^ (10 * (j + d) - (j + m)) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
          have hstep :
              (10 * (j + d)).choose (j + m) * 9 ^ (10 * (j + d) - (j + m)) ≤
                (10 * (j + d)).choose (j + (m + 1)) * 9 ^ (10 * (j + d) - (j + (m + 1))) := by
            simpa only [Nat.add_assoc] using binomial_term_le_succ (j + d) (j + m) (by omega)
          exact (ih (by omega)).trans hstep
    exact hgo d le_rfl
  · rcases Nat.exists_eq_add_of_le hkj with ⟨d, rfl⟩
    induction d with
    | zero => simp
    | succ d ih =>
        have hstep :
            (10 * k).choose (k + (d + 1)) * 9 ^ (10 * k - (k + (d + 1))) ≤
              (10 * k).choose (k + d) * 9 ^ (10 * k - (k + d)) := by
          simpa only [Nat.add_assoc] using binomial_term_succ_le k (k + d) (by omega) (by omega)
        exact hstep.trans (ih (by omega) (by omega))

private theorem ten_pow_le_choose_peak (k : ℕ) :
    10 ^ (10 * k) ≤ (10 * k + 1) * ((10 * k).choose k * 9 ^ (9 * k)) := by
  have hsum : 10 ^ (10 * k) =
      ∑ j ∈ Finset.range (10 * k + 1), (10 * k).choose j * 9 ^ (10 * k - j) := by
    simpa only [one_pow, one_mul, Nat.cast_id, mul_comm (9 ^ _)] using
      (show (1 + 9 : ℕ) ^ (10 * k) = _ from add_pow (1 : ℕ) 9 (10 * k))
  rw [hsum]
  calc ∑ j ∈ Finset.range (10 * k + 1), (10 * k).choose j * 9 ^ (10 * k - j)
      ≤ ∑ _j ∈ Finset.range (10 * k + 1), (10 * k).choose k * 9 ^ (9 * k) :=
        Finset.sum_le_sum fun j hj => binomial_term_le_peak k j (Nat.lt_succ_iff.mp
          (Finset.mem_range.mp hj))
    _ = (10 * k + 1) * ((10 * k).choose k * 9 ^ (9 * k)) := by simp

private theorem choose_peak_le_ten_pow (k : ℕ) :
    (10 * k).choose k * 9 ^ (9 * k) ≤ 10 ^ (10 * k) := by
  have hsum : 10 ^ (10 * k) =
      ∑ j ∈ Finset.range (10 * k + 1), (10 * k).choose j * 9 ^ (10 * k - j) := by
    simpa only [one_pow, one_mul, Nat.cast_id, mul_comm (9 ^ _)] using
      (show (1 + 9 : ℕ) ^ (10 * k) = _ from add_pow (1 : ℕ) 9 (10 * k))
  rw [hsum]
  have hmem : k ∈ Finset.range (10 * k + 1) := Finset.mem_range.mpr (by omega)
  simpa [show 10 * k - k = 9 * k by omega] using
    Finset.single_le_sum (f := fun j => (10 * k).choose j * 9 ^ (10 * k - j))
      (fun _ _ => Nat.zero_le _) hmem

private theorem choose_le_four_mul_sqrt_sq (k : ℕ) :
    (10 * k).choose k ≤ 4 * (Nat.sqrt ((10 * k).choose k)) ^ 2 := by
  set s := Nat.sqrt ((10 * k).choose k)
  have hs1 : 1 ≤ s := one_le_sqrt_choose k
  have hlt : (10 * k).choose k < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  nlinarith

/-- Lower bound relating `10 ^ (10 * k)` to `(rectMMBlockSize k) ^ 2`. -/
theorem ten_pow_le_rectMMBlockSize_sq (k : ℕ) :
    10 ^ (10 * k) ≤ (40 * k + 4) * (rectMMBlockSize k) ^ 2 := by
  have h1 := ten_pow_le_choose_peak k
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
    _ ≤ 10 ^ (10 * k) := choose_peak_le_ten_pow k
    _ = (10 ^ (5 * k)) ^ 2 := by rw [← pow_mul, show 5 * k * 2 = 10 * k by ring]

/-- For `k ≥ 1`, `rectMMBlockSize k < 4 ^ (9 * k)` since `10 ^ 5 = 100000 < 262144 = 4 ^ 9`. -/
theorem rectMMBlockSize_lt_four_pow {k : ℕ} (hk : 1 ≤ k) :
    rectMMBlockSize k < 4 ^ (9 * k) := by
  calc rectMMBlockSize k
      ≤ 10 ^ (5 * k) := rectMMBlockSize_le_ten_pow k
    _ = (10 ^ 5) ^ k := by rw [pow_mul]
    _ < (4 ^ 9) ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
    _ = 4 ^ (9 * k) := by rw [← pow_mul]

/-- Exact factorial ratio step `C_{k+1} * 9 ^ 9 ≤ C_k * 10 ^ 10` for all `k : ℕ`. -/
private theorem choose_succ_mul_nine_pow_le (k : ℕ) :
    (10 * (k + 1)).choose (k + 1) * 9 ^ 9 ≤ (10 * k).choose k * 10 ^ 10 := by
  have h10 : (10 * (k + 1)).choose (k + 1) * (k + 1) = (10 * k + 9).choose k * (10 * k + 10) := by
    have h := Nat.add_one_mul_choose_eq (10 * k + 9) k
    rw [show 10 * (k + 1) = 10 * k + 9 + 1 by omega]
    linarith
  have hiter : ∀ d : ℕ,
      (10 * k + d).choose k * (∏ j ∈ Finset.Icc 1 d, (9 * k + j)) =
        (10 * k).choose k * (∏ j ∈ Finset.Icc 1 d, (10 * k + j)) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ d + 1),
          Finset.prod_Icc_succ_top (by omega : 1 ≤ d + 1)]
        have hs := (Nat.choose_mul_succ_eq (10 * k + d) k).symm
        rw [show 10 * k + d + 1 - k = 9 * k + (d + 1) by omega] at hs
        calc (10 * k + (d + 1)).choose k *
              ((∏ j ∈ Finset.Icc 1 d, (9 * k + j)) * (9 * k + (d + 1)))
            = ((10 * k + d + 1).choose k * (9 * k + (d + 1))) *
                ∏ j ∈ Finset.Icc 1 d, (9 * k + j) := by
                rw [show 10 * k + (d + 1) = 10 * k + d + 1 by omega]; ring
          _ = (10 * k + d).choose k * (10 * k + d + 1) *
                ∏ j ∈ Finset.Icc 1 d, (9 * k + j) := by rw [hs]
          _ = ((10 * k + d).choose k * ∏ j ∈ Finset.Icc 1 d, (9 * k + j)) *
                (10 * k + (d + 1)) := by ring
          _ = (10 * k).choose k *
                ((∏ j ∈ Finset.Icc 1 d, (10 * k + j)) * (10 * k + (d + 1))) := by rw [ih]; ring
  have hfactor :
      9 ^ 9 * (∏ j ∈ Finset.Icc 1 9, (10 * k + j)) ≤
        10 ^ 9 * (∏ j ∈ Finset.Icc 1 9, (9 * k + j)) := by
    have hcard : (Finset.Icc 1 9).card = 9 := by decide
    rw [show (9 : ℕ) ^ 9 = ∏ _j ∈ Finset.Icc 1 9, 9 by simp [hcard],
      show (10 : ℕ) ^ 9 = ∏ _j ∈ Finset.Icc 1 9, 10 by simp [hcard],
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun j hj => by have := (Finset.mem_Icc.mp hj).1; omega
  have hpos : 0 < (k + 1) * ∏ j ∈ Finset.Icc 1 9, (9 * k + j) :=
    Nat.mul_pos (Nat.succ_pos k)
      (Finset.prod_pos fun j hj => by have := (Finset.mem_Icc.mp hj).1; omega)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc (10 * (k + 1)).choose (k + 1) * 9 ^ 9 * ((k + 1) * ∏ j ∈ Finset.Icc 1 9, (9 * k + j))
      = 9 ^ 9 * ((10 * (k + 1)).choose (k + 1) * (k + 1)) *
          ∏ j ∈ Finset.Icc 1 9, (9 * k + j) := by ring
    _ = 9 ^ 9 * (10 * k + 10) *
          ((10 * k + 9).choose k * ∏ j ∈ Finset.Icc 1 9, (9 * k + j)) := by rw [h10]; ring
    _ = 9 ^ 9 * (10 * k + 10) *
          ((10 * k).choose k * ∏ j ∈ Finset.Icc 1 9, (10 * k + j)) := by rw [hiter 9]
    _ = (10 * k).choose k * (10 * (k + 1)) *
          (9 ^ 9 * ∏ j ∈ Finset.Icc 1 9, (10 * k + j)) := by ring
    _ ≤ (10 * k).choose k * (10 * (k + 1)) *
          (10 ^ 9 * ∏ j ∈ Finset.Icc 1 9, (9 * k + j)) := by gcongr
    _ = (10 * k).choose k * 10 ^ 10 * ((k + 1) * ∏ j ∈ Finset.Icc 1 9, (9 * k + j)) := by ring

/-- Consecutive block-size ratio `rectMMBlockSize (k + 1) ≤ 2 * 10 ^ 5 * rectMMBlockSize k`
for all `k : ℕ`, avoiding any `√k` padding loss. -/
theorem rectMMBlockSize_succ_le (k : ℕ) :
    rectMMBlockSize (k + 1) ≤ 2 * 10 ^ 5 * rectMMBlockSize k := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _) ?_
  have hs1 : (Nat.sqrt ((10 * (k + 1)).choose (k + 1))) ^ 2 ≤ (10 * (k + 1)).choose (k + 1) := by
    rw [sq]; exact Nat.sqrt_le _
  have hc := choose_succ_mul_nine_pow_le k
  have h4 := choose_le_four_mul_sqrt_sq k
  calc (rectMMBlockSize (k + 1)) ^ 2
      = (Nat.sqrt ((10 * (k + 1)).choose (k + 1))) ^ 2 * (9 ^ (9 * k) * 9 ^ 9) := by
          rw [rectMMBlockSize_sq, show 9 * (k + 1) = 9 * k + 9 by ring, pow_add]
    _ ≤ (10 * (k + 1)).choose (k + 1) * (9 ^ (9 * k) * 9 ^ 9) := Nat.mul_le_mul_right _ hs1
    _ = ((10 * (k + 1)).choose (k + 1) * 9 ^ 9) * 9 ^ (9 * k) := by ring
    _ ≤ ((10 * k).choose k * 10 ^ 10) * 9 ^ (9 * k) := Nat.mul_le_mul_right _ hc
    _ ≤ ((4 * (Nat.sqrt ((10 * k).choose k)) ^ 2) * 10 ^ 10) * 9 ^ (9 * k) := by gcongr
    _ = (2 * 10 ^ 5) ^ 2 * ((Nat.sqrt ((10 * k).choose k)) ^ 2 * 9 ^ (9 * k)) := by ring
    _ = (2 * 10 ^ 5 * rectMMBlockSize k) ^ 2 := by rw [← rectMMBlockSize_sq]; ring

/-- Exponential growth lower bound `2 ^ (13 * k) ≤ rectMMBlockSize k` for all `k : ℕ`. -/
theorem two_pow_thirteen_mul_le_rectMMBlockSize (k : ℕ) :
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

/-- For `2 ≤ n`, the least covering level is at least `1`. -/
theorem one_le_rectLevelFor {n : ℕ} (hn : 2 ≤ n) : 1 ≤ rectLevelFor n := by
  by_contra! h0
  have hle := le_rectMMBlockSize_rectLevelFor n
  rw [show rectLevelFor n = 0 by omega, rectMMBlockSize_zero] at hle
  omega

/-- Consecutive-level padding bound: `rectMMBlockSize (rectLevelFor n) ≤ 2 * 10 ^ 5 * n`
whenever `2 ≤ n`. -/
theorem rectMMBlockSize_rectLevelFor_le {n : ℕ} (hn : 2 ≤ n) :
    rectMMBlockSize (rectLevelFor n) ≤ 2 * 10 ^ 5 * n := by
  have hpos := one_le_rectLevelFor hn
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
  have hcard :
      Fintype.card (Fin (Nat.sqrt ((10 * k).choose k)) × Fin (Nat.sqrt ((10 * k).choose k))) ≤
        Fintype.card (Fin ((10 * k).choose k)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.sqrt_le _
  have hpack :
      IsRestriction
        (mm (R := K) (rectMMBlockSize k) (4 ^ k) (rectMMBlockSize k))
        (tpow (10 * k) (rectMMBaseTensor K)) :=
    (isRestriction_mm_mul_dsum (Nat.sqrt ((10 * k).choose k)) (3 ^ (9 * k)) (4 ^ k)
      (3 ^ (9 * k))).trans <|
      (isRestriction_dsum_const_of_card_le hcard _).trans
        (isRestriction_dsum_mm_tpow_rectMMBaseTensor k)
  exact hpow'.of_isRestriction hpack

/-- Block-size bilinear rank bound over any finite field `K` with `40 * k < Fintype.card K`. -/
theorem rank_mm_rectMMBlockSize_of_card_gt [Fintype K] (k : ℕ) (hK : 40 * k < Fintype.card K) :
    Rank ((40 * k + 1) * 10 ^ (10 * k))
      (mm (R := K) (rectMMBlockSize k) (4 ^ k) (rectMMBlockSize k)) := by
  have hle : Fintype.card (Fin (40 * k + 1)) ≤ Fintype.card K := by
    rw [Fintype.card_fin]
    exact hK
  exact (Function.Embedding.nonempty_of_card_le hle).elim fun e =>
    rank_mm_rectMMBlockSize_of_inj k e e.injective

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
      Nat.pow_le_pow_left (rectMMBlockSize_rectLevelFor_le hN2) 2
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
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hconst_pos : (0 : ℝ) < rectMMConst := by rw [rectMMConst]; positivity
  set C : ℝ := Real.sqrt (rectMMConst : ℝ) * (2 / Real.log 2)
  have hC_pos : 0 < C := by positivity
  have hev_log : ∀ᶠ N : ℕ in Filter.atTop, ‖Real.log (N : ℝ)‖ ≤ (1 / C) * ‖(N : ℝ) ^ (ε / 2)‖ :=
    ((isLittleO_log_rpow_atTop (show 0 < ε / 2 by linarith)).comp_tendsto
      tendsto_natCast_atTop_atTop).bound (by positivity)
  filter_upwards [hev_log, Filter.eventually_ge_atTop 2] with N hlog hN2
  refine ⟨rectMMConst * N ^ 2 * (Nat.log 2 N + 1) ^ 2, rank_mm_rect N, ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h2leN : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hlog2_le_logN : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h2leN
  have hlog_nat : ((Nat.log 2 N : ℕ) : ℝ) + 1 ≤ (2 / Real.log 2) * Real.log (N : ℝ) := by
    have h2 : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog2 : ((Nat.log 2 N : ℕ) : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos, ← Real.log_pow]
      exact Real.log_le_log (by positivity) h2
    have h1 : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2_le_logN
    have hmul : (2 / Real.log 2) * Real.log (N : ℝ) = 2 * (Real.log (N : ℝ) / Real.log 2) := by
      ring
    linarith
  rw [Real.norm_of_nonneg (hlog2_pos.le.trans hlog2_le_logN),
    Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hlog
  have hprod : Real.sqrt (rectMMConst : ℝ) * (((Nat.log 2 N : ℕ) : ℝ) + 1) ≤
      (N : ℝ) ^ (ε / 2) := by
    calc Real.sqrt (rectMMConst : ℝ) * (((Nat.log 2 N : ℕ) : ℝ) + 1)
        ≤ Real.sqrt (rectMMConst : ℝ) * ((2 / Real.log 2) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_nat (Real.sqrt_nonneg _)
      _ = C * Real.log (N : ℝ) := by dsimp only [C]; ring
      _ ≤ C * ((1 / C) * (N : ℝ) ^ (ε / 2)) := mul_le_mul_of_nonneg_left hlog hC_pos.le
      _ = (N : ℝ) ^ (ε / 2) := by field_simp
  have hsq : (rectMMConst : ℝ) * (((Nat.log 2 N : ℕ) : ℝ) + 1) ^ 2 ≤ (N : ℝ) ^ ε := by
    have h := pow_le_pow_left₀ (by positivity) hprod 2
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast hNpos.le] at h
    simpa [show ε / 2 * (2 : ℕ) = ε by norm_num] using h
  calc ((rectMMConst * N ^ 2 * (Nat.log 2 N + 1) ^ 2 : ℕ) : ℝ)
      = (N : ℝ) ^ (2 : ℕ) * ((rectMMConst : ℝ) * (((Nat.log 2 N : ℕ) : ℝ) + 1) ^ 2) := by
          push_cast; ring
    _ ≤ (N : ℝ) ^ (2 : ℕ) * (N : ℝ) ^ ε := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (N : ℝ) ^ (2 + ε) := by rw [← Real.rpow_natCast, ← Real.rpow_add hNpos]; norm_num

end RankBounds

end Cslib.Tensor
