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
import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary rectangular matrix multiplication `ω(1, 1/9, 1) ≤ 2`

Proves a self-contained, field-uniform bilinear rank upper bound on rectangular matrix
multiplication of size `N × (⌊N ^ (1 / 9)⌋ + 1)` by `(⌊N ^ (1 / 9)⌋ + 1) × N`:

`Tensor.Rank (rectMMConst * N ^ 2 * (Nat.log 2 N + 1) ^ 2) (Tensor.mm N (Nat.nthRoot 9 N + 1) N)`

over every infinite field `K` of arbitrary characteristic (including `char K = 2` and `char K = 0`),
and over every finite field `K` with `40 * (Nat.log 2 N / 13 + 1) < Fintype.card K`. In particular,
for every `ε > 0`, `Tensor.mm N (Nat.nthRoot 9 N + 1) N` has rank at most `N ^ (2 + ε)` for all
sufficiently large `N` (`eventually_rank_mm_rect_le_rpow`), formalizing `ω(1, 1/9, 1) ≤ 2` without
the laser method, Stirling's formula, or recursive tensor-power amplification.

The construction follows the Schönhage–Coppersmith partial-matrix-multiplication paradigm and
Bini's interpolation conversion ([Bini][Bini1980];
[Bürgisser, Clausen and Shokrollahi][BurgisserClausenShokrollahi1997], Chapters 14–15), serving as
the algebraic tensor-rank foundation toward fast rectangular matrix multiplication in circuit-SAT
pipelines ([Williams][Williams2014]):

1. **Exact 10-term `R[ε]` border-rank identity (`rectMMBaseTensor`, `isDegen_rectMMBaseTensor`):**
   Over any `[CommRing R]`, the `10`-term polynomial restriction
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
   exact consecutive ratio `C_{k+1} * 9 ^ 9 ≤ C_k * 10 ^ 10`.
3. **Direct-sum block packing (`isRestriction_mm_mul_dsum`, `rectMMBlockSize`):**
   Duplicating `s` row blocks and `s` column blocks embeds `mm (s * p) q (s * r)` into `s * s`
   disjoint copies of `mm p q r`. Setting `s_k = Nat.sqrt C_k` and
   `rectMMBlockSize k = s_k * 3 ^ (9 * k)` satisfies
   `10 ^ (10 * k) ≤ (40 * k + 4) * (rectMMBlockSize k) ^ 2`,
   `rectMMBlockSize k < 4 ^ (9 * k)` for `k ≥ 1` (since `10 ^ 5 < 4 ^ 9 = 262144`), and
   `rectMMBlockSize (k + 1) ≤ 2 * 10 ^ 5 * rectMMBlockSize k` (eliminating any `√k` padding loss).
4. **Field-uniform Bini conversion and general-`N` padding
   (`rank_mm_rect_of_inj`, `rank_mm_rect`):**
   Applying Lagrange interpolation (`Lagrange.coeff_eq_sum_coeff_basis_smul_eval`) at degree
   `40 * k` gives
   `Rank ((40 * k + 1) * 10 ^ (10 * k)) (mm (rectMMBlockSize k) (4 ^ k) (rectMMBlockSize k))`
   over any field with `40 * k + 1` distinct elements. Handling `N ≤ 1` directly (since
   `Nat.nthRoot 9 1 + 1 = 2 > 4 ^ 0`) and padding `N ≥ 2` to the least `rectMMBlockSize k ≥ N`
   yields the sharp `O(N ^ 2 * (log₂ N + 1) ^ 2)` bound for every `N : ℕ`.

## Main definitions

* `Cslib.Tensor.rectMMBaseTensor`: the `⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩` base tensor on `Sum` index types.
* `Cslib.Tensor.rectMMBlockSize`: the block dimension `Nat.sqrt ((10 * k).choose k) * 3 ^ (9 * k)`.
* `Cslib.Tensor.rectMMConst`: the explicit leading constant `7216 * 10 ^ 10`.

## Main results

* `Cslib.Tensor.isRestriction_mm_of_le_rect`: rectangular zero-padding for `Tensor.mm`.
* `Cslib.Tensor.isRestriction_mm_mul_dsum`: block-packing `s * s` copies of `mm p q r` into
  `mm (s * p) q (s * r)`.
* `Cslib.Tensor.isDegen_rectMMBaseTensor`: characteristic-free order-`2` degeneration of `unit 10`
  to `rectMMBaseTensor` (with explicit degree-`≤ 4` witness).
* `Cslib.Tensor.isRestriction_dsum_mm_tpow_rectMMBaseTensor`: restriction of the `(10 * k)`-th
  tensor power to `(10 * k).choose k` copies of `mm (3 ^ (9 * k)) (4 ^ k) (3 ^ (9 * k))`.
* `Cslib.Tensor.rank_mm_rectMMBlockSize_of_inj`,
  `Cslib.Tensor.rank_mm_rectMMBlockSize_sq_of_inj`,
  `Cslib.Tensor.rank_mm_rectMMBlockSize_of_card_gt`: sharp rank bounds at block sizes
  `rectMMBlockSize k`.
* `Cslib.Tensor.rank_mm_rect_of_inj`, `Cslib.Tensor.rank_mm_rect_of_card_gt`,
  `Cslib.Tensor.rank_mm_rect`: uniform `O(N ^ 2 * (Nat.log 2 N + 1) ^ 2)` rank bounds for
  `Tensor.mm N (Nat.nthRoot 9 N + 1) N` for all `N : ℕ`.
* `Cslib.Tensor.eventually_rank_mm_rect_le_rpow`: asymptotic `N ^ (2 + ε)` rank bound
  (`ω(1, 1/9, 1) ≤ 2`) over every infinite field.

## References

* [D. Bini, *Relations between exact and approximate bilinear algorithms*][Bini1980]
* [P. Bürgisser, M. Clausen, M. A. Shokrollahi, *Algebraic Complexity
  Theory*][BurgisserClausenShokrollahi1997], Chapters 14–15
* [R. Williams, *New Algorithms and Lower Bounds for Circuits With Linear Threshold
  Gates*][Williams2014]
-/

public section

namespace Cslib.Tensor

open Matrix Finset Polynomial

/-! ### Rectangular padding and direct-sum block packing -/

section Structural

variable {R : Type*} [CommSemiring R]

/-- Rectangular zero-padding of matrices: `mm p q r` is a restriction of `mm p' q' r'` whenever
`p ≤ p'`, `q ≤ q'`, and `r ≤ r'`. -/
theorem isRestriction_mm_of_le_rect {p q r p' q' r' : ℕ} (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') :
    IsRestriction (mm p q r : Tensor R _ _ _) (mm p' q' r') := by
  refine ⟨incl (Prod.map (Fin.castLE hp) (Fin.castLE hq)),
    incl (Prod.map (Fin.castLE hq) (Fin.castLE hr)),
    (incl (Prod.map (Fin.castLE hp) (Fin.castLE hr)))ᵀ, ?_⟩
  ext ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩
  simp [restrict_incl, Fin.castLE_inj]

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
  have hip' : finProdFinEquiv (u₀, i₀) = ip' := by
    rw [← hip]; exact finProdFinEquiv.apply_symm_apply ip'
  have hlr' : finProdFinEquiv (v₀, l₀) = lr' := by
    rw [← hlr]; exact finProdFinEquiv.apply_symm_apply lr'
  have hγ_zero : ∀ z : (Fin s × Fin s) × (Fin p × Fin r),
      z ≠ ((u₀, v₀), (i₀, l₀)) → γ (ip', lr') z = 0 := by
    rintro ⟨⟨u, v⟩, ⟨i, l⟩⟩ hz
    dsimp only [γ, Matrix.of_apply]
    split_ifs with h
    · exfalso
      apply hz
      have h1 : (u, i) = (u₀, i₀) := finProdFinEquiv.injective (h.1.trans hip'.symm)
      have h2 : (v, l) = (v₀, l₀) := finProdFinEquiv.injective (h.2.trans hlr'.symm)
      cases h1; cases h2; rfl
    · rfl
  simp only [restrict, mm_apply]
  trans ∑ x' : (Fin s × Fin s) × (Fin p × Fin q), ∑ y' : (Fin s × Fin s) × (Fin q × Fin r),
      α x' (ip, j₁) * β y' (j₂, lr) * γ (ip', lr') ((u₀, v₀), (i₀, l₀)) *
        dsum (fun _ : Fin s × Fin s => (mm p q r : Tensor R _ _ _)) x' y' ((u₀, v₀), (i₀, l₀))
  · refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
    exact Fintype.sum_eq_single ((u₀, v₀), (i₀, l₀)) fun z hz => by
      simp [hγ_zero z hz]
  rw [Fintype.sum_eq_single ((u₀, v₀), (i₀, j₁)) (fun ⟨uv, ij⟩ hne => by
    refine Finset.sum_eq_zero fun y' _ => ?_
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

/-- Left `ε`-perturbation coefficient `u_{i,j}`: `u_{i,2} = 0`, `u_{2,s} = -(u_{0,s} + u_{1,s})`,
and `u_{r,s}` for `r, s < 2`. -/
@[expose] def uCoeff (R : Type*) [Ring R] (i j : Fin 3) (rs : Fin 2 × Fin 2) : R :=
  match i.val, j.val, rs.1.val, rs.2.val with
  | 0, 0, 0, 0 => 1
  | 0, 1, 0, 1 => 1
  | 1, 0, 1, 0 => 1
  | 1, 1, 1, 1 => 1
  | 2, 0, _, 0 => -1
  | 2, 1, _, 1 => -1
  | _, _, _, _ => 0

/-- Right `ε`-perturbation coefficient `v_{i,j}`: `v_{2,j} = 0`, `v_{r,2} = -(v_{r,0} + v_{r,1})`,
and `v_{r,s}` for `r, s < 2`. -/
@[expose] def vCoeff (R : Type*) [Ring R] (i j : Fin 3) (rs : Fin 2 × Fin 2) : R :=
  match i.val, j.val, rs.1.val, rs.2.val with
  | 0, 0, 0, 0 => 1
  | 0, 1, 0, 1 => 1
  | 1, 0, 1, 0 => 1
  | 1, 1, 1, 1 => 1
  | 0, 2, 0, _ => -1
  | 1, 2, 1, _ => -1
  | _, _, _, _ => 0

private theorem sum_uCoeff {R : Type*} [Ring R] (j : Fin 3) (rs : Fin 2 × Fin 2) :
    ∑ i : Fin 3, uCoeff R i j rs = 0 := by
  obtain ⟨r, s⟩ := rs
  fin_cases j <;> fin_cases r <;> fin_cases s <;>
    simp [Fin.sum_univ_three, uCoeff]

private theorem sum_vCoeff {R : Type*} [Ring R] (i : Fin 3) (rs : Fin 2 × Fin 2) :
    ∑ j : Fin 3, vCoeff R i j rs = 0 := by
  obtain ⟨r, s⟩ := rs
  fin_cases i <;> fin_cases r <;> fin_cases s <;>
    simp [Fin.sum_univ_three, vCoeff]

private theorem sum_uCoeff_mul_vCoeff {R : Type*} [Ring R] (a b : Fin 2 × Fin 2) :
    ∑ p : Fin 3 × Fin 3, uCoeff R p.1 p.2 a * vCoeff R p.1 p.2 b = if a = b then 1 else 0 := by
  obtain ⟨r₁, s₁⟩ := a
  obtain ⟨r₂, s₂⟩ := b
  fin_cases r₁ <;> fin_cases s₁ <;> fin_cases r₂ <;> fin_cases s₂ <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, uCoeff, vCoeff]

/-- Canonical bijection indexing the `10` rank-`1` terms as `(Fin 3 × Fin 3) ⊕ Unit`. -/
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

/-- Error tensor `E(ε)` in the `10`-term border-rank identity for `rectMMBaseTensor R`. -/
@[expose] noncomputable def baseError (R : Type*) [CommRing R] :
    Tensor R[X] RectMMInput RectMMInput RectMMOutput
  | Sum.inl i', Sum.inr rs, Sum.inl (i, j) =>
      if i' = i then C (vCoeff R i j rs) else 0
  | Sum.inr rs, Sum.inl j', Sum.inl (i, j) =>
      if j' = j then C (uCoeff R i j rs) else 0
  | Sum.inr a, Sum.inr b, Sum.inl (i, j) =>
      Polynomial.X * C (uCoeff R i j a * vCoeff R i j b)
  | _, _, _ => 0

private theorem natDegree_baseLeft_le {R : Type*} [CommRing R] (t : Fin 10) (x : RectMMInput) :
    (baseLeft R t x).natDegree ≤ 1 := by
  dsimp only [baseLeft, Matrix.of_apply]
  cases ht : termEquiv t with
  | inl ij =>
      obtain ⟨i, j⟩ := ij
      cases x with
      | inl i' =>
          dsimp only
          split_ifs <;> simp
      | inr rs =>
          dsimp only
          exact (Polynomial.natDegree_mul_le).trans (by simp [Polynomial.natDegree_X_le])
  | inr u =>
      cases u
      cases x <;> simp

private theorem natDegree_baseRight_le {R : Type*} [CommRing R] (t : Fin 10) (y : RectMMInput) :
    (baseRight R t y).natDegree ≤ 1 := by
  dsimp only [baseRight, Matrix.of_apply]
  cases ht : termEquiv t with
  | inl ij =>
      obtain ⟨i, j⟩ := ij
      cases y with
      | inl j' =>
          dsimp only
          split_ifs <;> simp
      | inr rs =>
          dsimp only
          exact (Polynomial.natDegree_mul_le).trans (by simp [Polynomial.natDegree_X_le])
  | inr u =>
      cases u
      cases y <;> simp

private theorem natDegree_baseOut_le {R : Type*} [CommRing R] (z : RectMMOutput) (t : Fin 10) :
    (baseOut R z t).natDegree ≤ 2 := by
  dsimp only [baseOut, Matrix.of_apply]
  cases z with
  | inl ij' =>
      obtain ⟨i', j'⟩ := ij'
      cases ht : termEquiv t with
      | inl ij =>
          obtain ⟨i, j⟩ := ij
          dsimp only
          split_ifs
          · exact Polynomial.natDegree_X_pow_le 2
          · simp
      | inr u =>
          cases u
          simp
  | inr u =>
      cases u
      cases ht : termEquiv t with
      | inl ij => simp
      | inr u' => cases u'; simp

private theorem natDegree_restrict_base_le {R : Type*} [CommRing R]
    (x y : RectMMInput) (z : RectMMOutput) :
    (restrict (baseLeft R) (baseRight R) (baseOut R) ((unit 10).map C) x y z).natDegree ≤ 4 := by
  have hunit : ((unit 10 : Tensor R _ _ _).map (C : R →+* R[X])) = unit 10 := by
    ext i j k
    simp only [Tensor.map_apply, unit_apply]
    split_ifs <;> simp
  rw [hunit, restrict_unit]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
  have h1 := natDegree_baseLeft_le (R := R) t x
  have h2 := natDegree_baseRight_le (R := R) t y
  have h3 := natDegree_baseOut_le (R := R) z t
  exact (Polynomial.natDegree_mul_le).trans ((Nat.add_le_add Polynomial.natDegree_mul_le h3).trans
    (by omega))

private theorem restrict_base_eq {R : Type*} [CommRing R] :
    restrict (baseLeft R) (baseRight R) (baseOut R) ((unit 10).map C) =
      (Polynomial.X ^ 2 : R[X]) • (rectMMBaseTensor R).map C +
        (Polynomial.X ^ 3 : R[X]) • baseError R := by
  have hunit : ((unit 10 : Tensor R _ _ _).map (C : R →+* R[X])) = unit 10 := by
    ext i j k
    simp only [Tensor.map_apply, unit_apply]
    split_ifs <;> simp
  funext x y z
  rw [hunit, restrict_unit]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Tensor.map_apply]
  have hsum :
      (∑ t : Fin 10, baseLeft R t x * baseRight R t y * baseOut R z t) =
        ∑ p : (Fin 3 × Fin 3) ⊕ Unit,
          baseLeft R (termEquiv.symm p) x * baseRight R (termEquiv.symm p) y *
            baseOut R z (termEquiv.symm p) :=
    Fintype.sum_equiv termEquiv _ _ fun t => by simp only [Equiv.symm_apply_apply]
  rw [hsum, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  simp only [baseLeft, baseRight, baseOut, Matrix.of_apply, Equiv.apply_symm_apply]
  cases x with
  | inl i' =>
      cases y with
      | inl j' =>
          cases z with
          | inl ij =>
              obtain ⟨i, j⟩ := ij
              rw [Fintype.sum_eq_single (i, j) (fun ⟨i₁, j₁⟩ hne => by
                have : (i, j) ≠ (i₁, j₁) := hne.symm
                simp [this])]
              simp only [rectMMBaseTensor, baseError, mul_zero, add_zero, ite_true]
              by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj]
          | inr u =>
              cases u
              rw [Fintype.sum_eq_single (i', j') (fun ⟨i₁, j₁⟩ hne => by
                have : ¬ (i' = i₁ ∧ j' = j₁) := fun ⟨h1, h2⟩ => hne (Prod.ext h1.symm h2.symm)
                by_cases h1 : i' = i₁
                · have h2 : j' ≠ j₁ := fun h2 => this ⟨h1, h2⟩
                  simp [h1, h2]
                · simp [h1])]
              simp [rectMMBaseTensor, baseError]
      | inr rs =>
          cases z with
          | inl ij =>
              obtain ⟨i, j⟩ := ij
              rw [Fintype.sum_eq_single (i, j) (fun ⟨i₁, j₁⟩ hne => by
                have : (i, j) ≠ (i₁, j₁) := hne.symm
                simp [this])]
              simp only [rectMMBaseTensor, baseError, map_zero, mul_zero, zero_add, add_zero,
                ite_true]
              by_cases hi : i' = i
              · subst hi
                simp only [ite_true, one_mul]
                ring
              · simp [hi]
          | inr u =>
              cases u
              simp only [Fintype.sum_prod_type, rectMMBaseTensor, baseError, mul_one, mul_zero,
                zero_mul, add_zero, map_zero]
              rw [Fintype.sum_eq_single i' (fun i hi => by simp [hi.symm])]
              simp only [ite_true, one_mul, ← Finset.mul_sum, ← map_sum, sum_vCoeff, map_zero,
                mul_zero]
  | inr a =>
      cases y with
      | inl j' =>
          cases z with
          | inl ij =>
              obtain ⟨i, j⟩ := ij
              rw [Fintype.sum_eq_single (i, j) (fun ⟨i₁, j₁⟩ hne => by
                have : (i, j) ≠ (i₁, j₁) := hne.symm
                simp [this])]
              simp only [rectMMBaseTensor, baseError, map_zero, mul_zero, zero_add, add_zero,
                ite_true]
              by_cases hj : j' = j
              · subst hj
                simp only [ite_true, mul_one]
                ring
              · simp [hj]
          | inr u =>
              cases u
              simp only [Fintype.sum_prod_type, rectMMBaseTensor, baseError, mul_one, mul_zero,
                zero_mul, add_zero, map_zero]
              rw [Finset.sum_comm, Fintype.sum_eq_single j' (fun j hj => by simp [hj.symm])]
              simp only [ite_true, mul_one, ← Finset.mul_sum, ← map_sum, sum_uCoeff, map_zero,
                mul_zero]
      | inr b =>
          cases z with
          | inl ij =>
              obtain ⟨i, j⟩ := ij
              rw [Fintype.sum_eq_single (i, j) (fun ⟨i₁, j₁⟩ hne => by
                have : (i, j) ≠ (i₁, j₁) := hne.symm
                simp [this])]
              simp only [rectMMBaseTensor, baseError, map_zero, mul_zero, zero_add, add_zero,
                ite_true, map_mul]
              ring
          | inr u =>
              cases u
              simp only [rectMMBaseTensor, baseError, mul_one, mul_zero, zero_mul, add_zero]
              calc ∑ p : Fin 3 × Fin 3,
                    Polynomial.X * C (uCoeff R p.1 p.2 a) *
                      (Polynomial.X * C (vCoeff R p.1 p.2 b))
                  = Polynomial.X ^ 2 *
                      C (∑ p : Fin 3 × Fin 3, uCoeff R p.1 p.2 a * vCoeff R p.1 p.2 b) := by
                      rw [map_sum, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun p _ => ?_
                      rw [map_mul]
                      ring
                _ = Polynomial.X ^ 2 * C (if a = b then (1 : R) else 0) := by
                      rw [sum_uCoeff_mul_vCoeff]

/-- **Exact 10-term border-rank identity:** over every commutative ring `R`, `rectMMBaseTensor R`
(`⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩`) is an order-`2` degeneration of `unit 10` (with witness degree `≤ 4`). -/
theorem isDegen_rectMMBaseTensor (R : Type*) [CommRing R] :
    IsDegen 2 (rectMMBaseTensor R) (unit 10) :=
  ⟨baseLeft R, baseRight R, baseOut R, baseError R, restrict_base_eq⟩

/-- Both summands `mm 3 1 3` and `mm 1 4 1` restrict directly from `rectMMBaseTensor R`. -/
theorem isRestriction_mm_three_one_three_rectMMBaseTensor (R : Type*) [CommSemiring R] :
    IsRestriction (mm 3 1 3 : Tensor R _ _ _) (rectMMBaseTensor R) := by
  refine ⟨incl fun a => Sum.inl a.1, incl fun b => Sum.inl b.2,
    (incl fun c => Sum.inl c)ᵀ, ?_⟩
  ext ⟨i, ⟨_, _⟩⟩ ⟨⟨_, _⟩, j⟩ ⟨i', j'⟩
  simp [restrict_incl, rectMMBaseTensor, Fin.fin_one_eq_zero]

theorem isRestriction_mm_one_four_one_rectMMBaseTensor (R : Type*) [CommSemiring R] :
    IsRestriction (mm 1 4 1 : Tensor R _ _ _) (rectMMBaseTensor R) := by
  refine ⟨incl fun a => Sum.inr ((finProdFinEquiv (m := 2) (n := 2)).symm a.2),
    incl fun b => Sum.inr ((finProdFinEquiv (m := 2) (n := 2)).symm b.1),
    (incl fun _ => Sum.inr ())ᵀ, ?_⟩
  ext ⟨⟨_, _⟩, j₁⟩ ⟨j₂, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩
  simp [restrict_incl, rectMMBaseTensor, Fin.fin_one_eq_zero]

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
    rw [Fintype.card_subtype_compl, Fintype.card_coe, S.property, Fintype.card_fin]
    omega)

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
          if ht : t ∈ S₁.val then
            (if digits4 k b₁ (eIn k S₁ ⟨t, ht⟩) = digits4 k b₂ (eIn k S₁ ⟨t, ht⟩) then 1 else 0)
          else
            (if digits3 k a₁ (eOut k S₁ ⟨t, ht⟩) = digits3 k a₃ (eOut k S₁ ⟨t, ht⟩) ∧
                digits3 k c₂ (eOut k S₁ ⟨t, ht⟩) = digits3 k c₃ (eOut k S₁ ⟨t, ht⟩)
              then 1 else 0) := by
      by_cases ht : t ∈ S₁.val <;> simp [fL, fR, fO, ht, rectMMBaseTensor]
    simp_rw [hterm]
    by_cases hcond : a₁ = a₃ ∧ b₁ = b₂ ∧ c₂ = c₃
    · rcases hcond with ⟨rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      exact Finset.prod_eq_one fun t _ => by split_ifs <;> rfl
    · simp only [hcond, ↓reduceIte]
      have hex : ∃ t : Fin (10 * k),
          (if ht : t ∈ S₁.val then
            (if digits4 k b₁ (eIn k S₁ ⟨t, ht⟩) = digits4 k b₂ (eIn k S₁ ⟨t, ht⟩)
              then (1 : R) else 0)
          else
            (if digits3 k a₁ (eOut k S₁ ⟨t, ht⟩) = digits3 k a₃ (eOut k S₁ ⟨t, ht⟩) ∧
                digits3 k c₂ (eOut k S₁ ⟨t, ht⟩) = digits3 k c₃ (eOut k S₁ ⟨t, ht⟩)
              then 1 else 0)) = 0 := by
        by_cases ha : a₁ = a₃
        · by_cases hb : b₁ = b₂
          · have hc : c₂ ≠ c₃ := fun hc => hcond ⟨ha, hb, hc⟩
            have hne : digits3 k c₂ ≠ digits3 k c₃ := fun h => hc ((digits3 k).injective h)
            obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
            let t := (eOut k S₁).symm i
            refine ⟨t.val, ?_⟩
            have ht : t.val ∉ S₁.val := t.property
            have heq : eOut k S₁ ⟨t.val, ht⟩ = i := (eOut k S₁).apply_symm_apply i
            simp [ht, heq, hi]
          · have hne : digits4 k b₁ ≠ digits4 k b₂ := fun h => hb ((digits4 k).injective h)
            obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
            let t := (eIn k S₁).symm i
            refine ⟨t.val, ?_⟩
            have ht : t.val ∈ S₁.val := t.property
            have heq : eIn k S₁ ⟨t.val, ht⟩ = i := (eIn k S₁).apply_symm_apply i
            simp [ht, heq, hi]
        · have hne : digits3 k a₁ ≠ digits3 k a₃ := fun h => ha ((digits3 k).injective h)
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
          let t := (eOut k S₁).symm i
          refine ⟨t.val, ?_⟩
          have ht : t.val ∉ S₁.val := t.property
          have heq : eOut k S₁ ⟨t.val, ht⟩ = i := (eOut k S₁).apply_symm_apply i
          simp [ht, heq, hi]
      obtain ⟨t, ht⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ t) ht
  · simp only [hS, ↓reduceIte]
    have hdiff : ∃ t : Fin (10 * k), ¬ ((t ∈ S₁.val ↔ t ∈ S₂.val) ∧ (t ∈ S₂.val ↔ t ∈ S₃.val)) := by
      by_contra hall
      push Not at hall
      apply hS
      exact ⟨Subtype.ext (Finset.ext fun t => (hall t).1),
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

/-! ### Elementary binomial peak and block-size arithmetic -/

section Arithmetic

/-- The rectangular block dimension `M_k = Nat.sqrt ((10 * k).choose k) * 3 ^ (9 * k)`. -/
@[expose] def rectMMBlockSize (k : ℕ) : ℕ :=
  Nat.sqrt ((10 * k).choose k) * 3 ^ (9 * k)

/-- Explicit leading constant `7216 * 10 ^ 10` in the general-`N` rank bound. -/
@[expose] def rectMMConst : ℕ := 7216 * 10 ^ 10

@[simp] theorem rectMMBlockSize_zero : rectMMBlockSize 0 = 1 := by
  simp [rectMMBlockSize]

private theorem one_le_sqrt_choose (k : ℕ) : 1 ≤ Nat.sqrt ((10 * k).choose k) := by
  have hpos : 0 < (10 * k).choose k := Nat.choose_pos (by omega)
  exact Nat.sqrt_pos.mpr hpos

theorem one_le_rectMMBlockSize (k : ℕ) : 1 ≤ rectMMBlockSize k :=
  Nat.mul_pos (one_le_sqrt_choose k) (by positivity)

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
    _ ≤ (10 * k).choose j * (10 * k - j) * 9 ^ (10 * k - (j + 1)) := by
          gcongr; omega
    _ = (10 * k).choose (j + 1) * 9 ^ (10 * k - (j + 1)) * (j + 1) := by
          rw [← hch]; ring

private theorem binomial_term_succ_le (k j : ℕ) (hk : k ≤ j) (hj : j < 10 * k) :
    (10 * k).choose (j + 1) * 9 ^ (10 * k - (j + 1)) ≤
      (10 * k).choose j * 9 ^ (10 * k - j) := by
  have hsub : 10 * k - j = (10 * k - (j + 1)) + 1 := by omega
  have hch : (10 * k).choose (j + 1) * (j + 1) = (10 * k).choose j * (10 * k - j) := by
    simpa [mul_comm] using Nat.choose_succ_right_eq (10 * k) j
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos j)
  calc (10 * k).choose (j + 1) * 9 ^ (10 * k - (j + 1)) * (j + 1)
      = (10 * k).choose j * (10 * k - j) * 9 ^ (10 * k - (j + 1)) := by
          rw [← hch]; ring
    _ ≤ (10 * k).choose j * (9 * (j + 1)) * 9 ^ (10 * k - (j + 1)) := by
          gcongr; omega
    _ = (10 * k).choose j * 9 ^ (10 * k - j) * (j + 1) := by
          rw [hsub, pow_succ]; ring

private theorem binomial_term_le_peak (k j : ℕ) (hj : j ≤ 10 * k) :
    (10 * k).choose j * 9 ^ (10 * k - j) ≤ (10 * k).choose k * 9 ^ (9 * k) := by
  have hpeak : 10 * k - k = 9 * k := by omega
  rw [← hpeak]
  by_cases hjk : j ≤ k
  · rcases Nat.exists_eq_add_of_le hjk with ⟨d, hd⟩
    have hgo : ∀ m : ℕ, j + m ≤ k →
        (10 * k).choose j * 9 ^ (10 * k - j) ≤
          (10 * k).choose (j + m) * 9 ^ (10 * k - (j + m)) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
          have hstep :
              (10 * k).choose (j + m) * 9 ^ (10 * k - (j + m)) ≤
                (10 * k).choose (j + (m + 1)) * 9 ^ (10 * k - (j + (m + 1))) := by
            simpa only [Nat.add_assoc] using binomial_term_le_succ k (j + m) (by omega)
          exact (ih (by omega)).trans hstep
    simpa only [← hd] using hgo d (by omega)
  · have hkj : k ≤ j := by omega
    rcases Nat.exists_eq_add_of_le hkj with ⟨d, rfl⟩
    clear hjk hkj
    induction d with
    | zero => simp
    | succ d ih =>
        have hstep :
            (10 * k).choose (k + (d + 1)) * 9 ^ (10 * k - (k + (d + 1))) ≤
              (10 * k).choose (k + d) * 9 ^ (10 * k - (k + d)) := by
          simpa only [Nat.add_assoc] using binomial_term_succ_le k (k + d) (by omega) (by omega)
        exact hstep.trans (ih (by omega))

private theorem sum_binomial_terms (k : ℕ) :
    ∑ j ∈ Finset.range (10 * k + 1), (10 * k).choose j * 9 ^ (10 * k - j) = 10 ^ (10 * k) := by
  have h := add_pow (1 : ℕ) 9 (10 * k)
  rw [show (1 : ℕ) + 9 = 10 by decide] at h
  simpa only [one_pow, one_mul, Nat.cast_id, mul_comm (9 ^ _)] using h.symm

/-- Pigeonhole peak bound: `10 ^ (10 * k) ≤ (10 * k + 1) * (10 * k).choose k * 9 ^ (9 * k)`. -/
theorem ten_pow_le_choose_peak (k : ℕ) :
    10 ^ (10 * k) ≤ (10 * k + 1) * ((10 * k).choose k * 9 ^ (9 * k)) := by
  rw [← sum_binomial_terms k]
  calc ∑ j ∈ Finset.range (10 * k + 1), (10 * k).choose j * 9 ^ (10 * k - j)
      ≤ ∑ _j ∈ Finset.range (10 * k + 1), (10 * k).choose k * 9 ^ (9 * k) :=
        Finset.sum_le_sum fun j hj => binomial_term_le_peak k j (Nat.lt_succ_iff.mp
          (Finset.mem_range.mp hj))
    _ = (10 * k + 1) * ((10 * k).choose k * 9 ^ (9 * k)) := by
        simp

/-- Single-term upper bound: `(10 * k).choose k * 9 ^ (9 * k) ≤ 10 ^ (10 * k)`. -/
theorem choose_peak_le_ten_pow (k : ℕ) :
    (10 * k).choose k * 9 ^ (9 * k) ≤ 10 ^ (10 * k) := by
  rw [← sum_binomial_terms k]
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
  have hsq : (rectMMBlockSize k) ^ 2 = (Nat.sqrt ((10 * k).choose k)) ^ 2 * 9 ^ (9 * k) := by
    rw [rectMMBlockSize, mul_pow, ← pow_mul, show 9 * k * 2 = 2 * (9 * k) by ring, pow_mul]
    norm_num
  have h1 := ten_pow_le_choose_peak k
  have h2 := choose_le_four_mul_sqrt_sq k
  calc 10 ^ (10 * k)
      ≤ (10 * k + 1) * ((10 * k).choose k * 9 ^ (9 * k)) := h1
    _ ≤ (10 * k + 1) * ((4 * (Nat.sqrt ((10 * k).choose k)) ^ 2) * 9 ^ (9 * k)) := by gcongr
    _ = (40 * k + 4) * ((Nat.sqrt ((10 * k).choose k)) ^ 2 * 9 ^ (9 * k)) := by ring
    _ = (40 * k + 4) * (rectMMBlockSize k) ^ 2 := by rw [hsq]

/-- Upper bound `rectMMBlockSize k ≤ 10 ^ (5 * k)`. -/
theorem rectMMBlockSize_le_ten_pow (k : ℕ) : rectMMBlockSize k ≤ 10 ^ (5 * k) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _) ?_
  have hsq : (rectMMBlockSize k) ^ 2 = (Nat.sqrt ((10 * k).choose k)) ^ 2 * 9 ^ (9 * k) := by
    rw [rectMMBlockSize, mul_pow, ← pow_mul, show 9 * k * 2 = 2 * (9 * k) by ring, pow_mul]
    norm_num
  have hs : (Nat.sqrt ((10 * k).choose k)) ^ 2 ≤ (10 * k).choose k := by
    rw [sq]; exact Nat.sqrt_le _
  calc (rectMMBlockSize k) ^ 2
      = (Nat.sqrt ((10 * k).choose k)) ^ 2 * 9 ^ (9 * k) := hsq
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
  have hstep_n : ∀ m j, (m + 1).choose j * (m + 1 - j) = m.choose j * (m + 1) := by
    intro m j
    by_cases hjm : j ≤ m
    · have hfac1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hjm)
      have hfac2 := Nat.choose_mul_factorial_mul_factorial hjm
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      have hpos : 0 < j.factorial * (m - j).factorial := by positivity
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      calc (m + 1).choose j * (m + 1 - j) * (j.factorial * (m - j).factorial)
          = (m + 1).choose j * j.factorial * ((m - j + 1) * (m - j).factorial) := by
              rw [hsub]; ring
        _ = (m + 1).choose j * j.factorial * (m + 1 - j).factorial := by
              rw [hsub, ← Nat.factorial_succ]
        _ = (m + 1).factorial := hfac1
        _ = (m + 1) * m.factorial := Nat.factorial_succ m
        _ = (m + 1) * (m.choose j * j.factorial * (m - j).factorial) := by rw [hfac2]
        _ = m.choose j * (m + 1) * (j.factorial * (m - j).factorial) := by ring
    · have hj1 : m < j := by omega
      by_cases hjeq : j = m + 1
      · subst hjeq; simp
      · have hj2 : m + 1 < j := by omega
        simp [Nat.choose_eq_zero_of_lt hj1, Nat.choose_eq_zero_of_lt hj2]
  have h10 : (10 * (k + 1)).choose (k + 1) * (k + 1) = (10 * k + 9).choose k * (10 * k + 10) := by
    have h := Nat.add_one_mul_choose_eq (10 * k + 9) k
    have heq : 10 * (k + 1) = 10 * k + 9 + 1 := by omega
    rw [heq]
    linarith
  have hprod :
      (10 * k + 9).choose k * (∏ j ∈ Finset.Icc 1 9, (9 * k + j)) =
        (10 * k).choose k * (∏ j ∈ Finset.Icc 1 9, (10 * k + j)) := by
    have hiter : ∀ d : ℕ,
        (10 * k + d).choose k * (∏ j ∈ Finset.Icc 1 d, (9 * k + j)) =
          (10 * k).choose k * (∏ j ∈ Finset.Icc 1 d, (10 * k + j)) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
          rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ d + 1),
            Finset.prod_Icc_succ_top (by omega : 1 ≤ d + 1)]
          have hs := hstep_n (10 * k + d) k
          have hsub : 10 * k + d + 1 - k = 9 * k + (d + 1) := by omega
          rw [hsub] at hs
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
                  ((∏ j ∈ Finset.Icc 1 d, (10 * k + j)) * (10 * k + (d + 1))) := by
                  rw [ih]; ring
    exact hiter 9
  have hfactor :
      9 ^ 9 * (∏ j ∈ Finset.Icc 1 9, (10 * k + j)) ≤
        10 ^ 9 * (∏ j ∈ Finset.Icc 1 9, (9 * k + j)) := by
    have hcard : (Finset.Icc 1 9).card = 9 := by decide
    have h9 : (9 : ℕ) ^ 9 = ∏ _j ∈ Finset.Icc 1 9, 9 := by simp [hcard]
    have h10p : (10 : ℕ) ^ 9 = ∏ _j ∈ Finset.Icc 1 9, 10 := by simp [hcard]
    rw [h9, h10p, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun j hj => by
      have := (Finset.mem_Icc.mp hj).1
      omega
  have hpos : 0 < (k + 1) * ∏ j ∈ Finset.Icc 1 9, (9 * k + j) :=
    Nat.mul_pos (Nat.succ_pos k)
      (Finset.prod_pos fun j hj => by have := (Finset.mem_Icc.mp hj).1; omega)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc (10 * (k + 1)).choose (k + 1) * 9 ^ 9 *
        ((k + 1) * ∏ j ∈ Finset.Icc 1 9, (9 * k + j))
      = 9 ^ 9 * ((10 * (k + 1)).choose (k + 1) * (k + 1)) *
          ∏ j ∈ Finset.Icc 1 9, (9 * k + j) := by ring
    _ = 9 ^ 9 * ((10 * k + 9).choose k * (10 * k + 10)) *
          ∏ j ∈ Finset.Icc 1 9, (9 * k + j) := by rw [h10]
    _ = 9 ^ 9 * (10 * k + 10) *
          ((10 * k + 9).choose k * ∏ j ∈ Finset.Icc 1 9, (9 * k + j)) := by ring
    _ = 9 ^ 9 * (10 * k + 10) *
          ((10 * k).choose k * ∏ j ∈ Finset.Icc 1 9, (10 * k + j)) := by rw [hprod]
    _ = (10 * k).choose k * (10 * (k + 1)) *
          (9 ^ 9 * ∏ j ∈ Finset.Icc 1 9, (10 * k + j)) := by ring
    _ ≤ (10 * k).choose k * (10 * (k + 1)) *
          (10 ^ 9 * ∏ j ∈ Finset.Icc 1 9, (9 * k + j)) := by gcongr
    _ = (10 * k).choose k * 10 ^ 10 *
          ((k + 1) * ∏ j ∈ Finset.Icc 1 9, (9 * k + j)) := by ring

/-- Consecutive block-size ratio `rectMMBlockSize (k + 1) ≤ 2 * 10 ^ 5 * rectMMBlockSize k`
for all `k : ℕ`, avoiding any `√k` padding loss. -/
theorem rectMMBlockSize_succ_le (k : ℕ) :
    rectMMBlockSize (k + 1) ≤ 2 * 10 ^ 5 * rectMMBlockSize k := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _) ?_
  have hsq1 :
      (rectMMBlockSize (k + 1)) ^ 2 =
        (Nat.sqrt ((10 * (k + 1)).choose (k + 1))) ^ 2 * 9 ^ (9 * k + 9) := by
    rw [rectMMBlockSize, mul_pow, ← pow_mul, show 9 * (k + 1) * 2 = 2 * (9 * k + 9) by ring,
      pow_mul]
    norm_num
  have hsq0 :
      (rectMMBlockSize k) ^ 2 = (Nat.sqrt ((10 * k).choose k)) ^ 2 * 9 ^ (9 * k) := by
    rw [rectMMBlockSize, mul_pow, ← pow_mul, show 9 * k * 2 = 2 * (9 * k) by ring, pow_mul]
    norm_num
  have hs1 : (Nat.sqrt ((10 * (k + 1)).choose (k + 1))) ^ 2 ≤ (10 * (k + 1)).choose (k + 1) := by
    rw [sq]; exact Nat.sqrt_le _
  have hc := choose_succ_mul_nine_pow_le k
  have h4 := choose_le_four_mul_sqrt_sq k
  calc (rectMMBlockSize (k + 1)) ^ 2
      = (Nat.sqrt ((10 * (k + 1)).choose (k + 1))) ^ 2 * (9 ^ (9 * k) * 9 ^ 9) := by
          rw [hsq1, pow_add]
    _ ≤ (10 * (k + 1)).choose (k + 1) * (9 ^ (9 * k) * 9 ^ 9) := Nat.mul_le_mul_right _ hs1
    _ = ((10 * (k + 1)).choose (k + 1) * 9 ^ 9) * 9 ^ (9 * k) := by ring
    _ ≤ ((10 * k).choose k * 10 ^ 10) * 9 ^ (9 * k) := Nat.mul_le_mul_right _ hc
    _ ≤ ((4 * (Nat.sqrt ((10 * k).choose k)) ^ 2) * 10 ^ 10) * 9 ^ (9 * k) := by gcongr
    _ = (2 * 10 ^ 5) ^ 2 * ((Nat.sqrt ((10 * k).choose k)) ^ 2 * 9 ^ (9 * k)) := by ring
    _ = (2 * 10 ^ 5 * rectMMBlockSize k) ^ 2 := by rw [← hsq0]; ring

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
        have hpos : 0 < 10 ^ (2 * (k + 1)) := by positivity
        refine Nat.le_of_mul_le_mul_left ?_ hpos
        calc 10 ^ (2 * (k + 1)) * (10 ^ (4 * (k + 1))) ^ 2
            = 10 ^ (10 * (k + 1)) := by
                rw [← pow_mul, ← pow_add, show 2 * (k + 1) + 4 * (k + 1) * 2 = 10 * (k + 1) by ring]
          _ ≤ (40 * (k + 1) + 4) * (rectMMBlockSize (k + 1)) ^ 2 :=
                ten_pow_le_rectMMBlockSize_sq (k + 1)
          _ ≤ 10 ^ (2 * (k + 1)) * (rectMMBlockSize (k + 1)) ^ 2 :=
                Nat.mul_le_mul_right _ h44
      calc 2 ^ (13 * (k + 1))
          = (2 ^ 13) ^ (k + 1) := by rw [pow_mul]
        _ ≤ (10 ^ 4) ^ (k + 1) := Nat.pow_le_pow_left (by decide) _
        _ = 10 ^ (4 * (k + 1)) := by rw [← pow_mul]
        _ ≤ rectMMBlockSize (k + 1) := h10

private theorem nthRoot_nine_add_one_le_of_lt_pow {N a : ℕ} (h : N < a ^ 9) :
    Nat.nthRoot 9 N + 1 ≤ a := by
  by_contra! hlt
  have hle : a ≤ Nat.nthRoot 9 N := Nat.lt_succ_iff.mp hlt
  have hpow : a ^ 9 ≤ (Nat.nthRoot 9 N) ^ 9 := Nat.pow_le_pow_left hle 9
  have hroot : (Nat.nthRoot 9 N) ^ 9 ≤ N := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  omega

end Arithmetic

/-! ### Field-uniform rectangular matrix multiplication rank bounds -/

section RankBounds

variable {K : Type*} [Field K]

private theorem rank_smul {X Y Z : Type*} {r : ℕ} {T : Tensor K X Y Z} (c : K)
    (h : Rank r T) : Rank r (c • T) := by
  obtain ⟨α, β, γ, rfl⟩ := h
  refine ⟨α, β, c • γ, ?_⟩
  funext x y z
  simp only [Pi.smul_apply, smul_eq_mul, restrict_unit, Matrix.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem rank_finset_sum {ι X Y Z : Type*} (s : Finset ι)
    (r : ι → ℕ) (T : ι → Tensor K X Y Z) (h : ∀ i ∈ s, Rank (r i) (T i)) :
    Rank (∑ i ∈ s, r i) (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using Rank.zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem rank_tpow_rectMMBaseTensor_of_inj (k : ℕ) (pts : Fin (40 * k + 1) → K)
    (hpts : Function.Injective pts) :
    Rank ((40 * k + 1) * 10 ^ (10 * k)) (tpow (10 * k) (rectMMBaseTensor K)) := by
  classical
  let m : ℕ := 10 * k
  let S : Tensor K[X] RectMMInput RectMMInput RectMMOutput :=
    restrict (baseLeft K) (baseRight K) (baseOut K) ((unit 10).map C)
  let c : Fin (40 * k + 1) → K := fun j => (Lagrange.basis univ pts j).coeff (2 * m)
  let evalT : Fin (40 * k + 1) →
      Tensor K (Fin m → RectMMInput) (Fin m → RectMMInput) (Fin m → RectMMOutput) :=
    fun j => tpow m (S.map (Polynomial.evalRingHom (pts j)))
  have hS_rank (j : Fin (40 * k + 1)) :
      Rank 10 (S.map (Polynomial.evalRingHom (pts j))) := by
    let ev := Polynomial.evalRingHom (pts j)
    refine ⟨(baseLeft K).map ev, (baseRight K).map ev, (baseOut K).map ev, ?_⟩
    change restrict ((baseLeft K).map ev) ((baseRight K).map ev) ((baseOut K).map ev) (unit 10) =
      S.map ev
    rw [map_restrict]
    congr 1
    ext a b d
    simp only [Tensor.map_apply, ev, Polynomial.coe_evalRingHom, Polynomial.eval_C]
  have hT_eq : tpow m (rectMMBaseTensor K) = ∑ j : Fin (40 * k + 1), c j • evalT j := by
    funext x y z
    let p : K[X] := ∏ i : Fin m, S (x i) (y i) (z i)
    have hdeg : p.natDegree < #(univ : Finset (Fin (40 * k + 1))) := by
      have hle : p.natDegree ≤ 40 * k := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        calc ∑ i : Fin m, (S (x i) (y i) (z i)).natDegree
            ≤ ∑ _i : Fin m, 4 := Finset.sum_le_sum fun i _ => natDegree_restrict_base_le _ _ _
          _ = 40 * k := by simp [m]; ring
      simpa only [Finset.card_univ, Fintype.card_fin] using Nat.lt_succ_of_le hle
    have hcoeff : p.coeff (2 * m) = tpow m (rectMMBaseTensor K) x y z := by
      have hp : p = (Polynomial.X ^ (2 * m) : K[X]) *
          ∏ i : Fin m, (C (rectMMBaseTensor K (x i) (y i) (z i)) +
            Polynomial.X * baseError K (x i) (y i) (z i)) := by
        simp only [p, S, restrict_base_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Tensor.map_apply]
        calc ∏ i : Fin m, (Polynomial.X ^ 2 * C (rectMMBaseTensor K (x i) (y i) (z i)) +
              Polynomial.X ^ 3 * baseError K (x i) (y i) (z i))
            = ∏ i : Fin m, (Polynomial.X ^ 2 *
                (C (rectMMBaseTensor K (x i) (y i) (z i)) +
                  Polynomial.X * baseError K (x i) (y i) (z i))) :=
                Finset.prod_congr rfl fun i _ => by ring
          _ = (∏ _i : Fin m, (Polynomial.X ^ 2 : K[X])) *
                ∏ i : Fin m, (C (rectMMBaseTensor K (x i) (y i) (z i)) +
                  Polynomial.X * baseError K (x i) (y i) (z i)) := Finset.prod_mul_distrib
          _ = (Polynomial.X ^ (2 * m) : K[X]) *
                ∏ i : Fin m, (C (rectMMBaseTensor K (x i) (y i) (z i)) +
                  Polynomial.X * baseError K (x i) (y i) (z i)) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      rw [hp, Polynomial.coeff_X_pow_mul']
      simp only [le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.eval_prod, tpow_apply]
      simp [Polynomial.eval_C]
    have hinterp := Lagrange.coeff_eq_sum_coeff_basis_smul_eval (R := K) hpts.injOn hdeg (2 * m)
    rw [hcoeff] at hinterp
    rw [hinterp]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evalT, tpow_apply, Tensor.map_apply,
      Polynomial.coe_evalRingHom, c, p, Polynomial.eval_prod, Algebra.algebraMap_self,
      RingHom.id_apply]
  rw [hT_eq]
  have hsum := rank_finset_sum (univ : Finset (Fin (40 * k + 1))) (fun _ => 10 ^ m)
    (fun j => c j • evalT j) (fun j _ => rank_smul (c j) ((hS_rank j).tpow m))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, m] using hsum

/-- Sharp bilinear rank bound at block size `rectMMBlockSize k` over any field `K` admitting
`40 * k + 1` distinct points. -/
theorem rank_mm_rectMMBlockSize_of_inj (k : ℕ) (pts : Fin (40 * k + 1) → K)
    (hpts : Function.Injective pts) :
    Rank ((40 * k + 1) * 10 ^ (10 * k))
      (mm (R := K) (rectMMBlockSize k) (4 ^ k) (rectMMBlockSize k)) := by
  classical
  have hpow' :
      Rank ((40 * k + 1) * 10 ^ (10 * k)) (tpow (10 * k) (rectMMBaseTensor K)) :=
    rank_tpow_rectMMBaseTensor_of_inj k pts hpts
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

/-- Quadratic-times-`O(k ^ 2)` bilinear rank bound at block size `rectMMBlockSize k` over any
field `K` admitting `40 * k + 1` distinct points. -/
theorem rank_mm_rectMMBlockSize_sq_of_inj (k : ℕ) (pts : Fin (40 * k + 1) → K)
    (hpts : Function.Injective pts) :
    Rank ((40 * k + 1) * (40 * k + 4) * (rectMMBlockSize k) ^ 2)
      (mm (R := K) (rectMMBlockSize k) (4 ^ k) (rectMMBlockSize k)) :=
  (rank_mm_rectMMBlockSize_of_inj k pts hpts).mono <| by
    calc (40 * k + 1) * 10 ^ (10 * k)
        ≤ (40 * k + 1) * ((40 * k + 4) * (rectMMBlockSize k) ^ 2) :=
          Nat.mul_le_mul_left _ (ten_pow_le_rectMMBlockSize_sq k)
      _ = (40 * k + 1) * (40 * k + 4) * (rectMMBlockSize k) ^ 2 := by ring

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
    · have hroot : Nat.nthRoot 9 1 = 1 :=
        Nat.nthRoot_eq_of_le_of_lt (by decide) (by decide)
      exact (rank_mm (R := K) 1 (Nat.nthRoot 9 1 + 1) 1).mono (by
        rw [hroot, rectMMConst]; norm_num)
    · omega
  · have hN2 : 2 ≤ N := by omega
    have hex : ∃ k : ℕ, N ≤ rectMMBlockSize k := by
      refine ⟨N, ?_⟩
      calc N ≤ 2 ^ N := Nat.lt_two_pow_self.le
        _ ≤ 2 ^ (13 * N) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ rectMMBlockSize N := two_pow_thirteen_mul_le_rectMMBlockSize N
    let k : ℕ := Nat.find hex
    have hk_ge : N ≤ rectMMBlockSize k := Nat.find_spec hex
    have hk_pos : 1 ≤ k := by
      by_contra! hk0
      have : k = 0 := by omega
      rw [this, rectMMBlockSize_zero] at hk_ge
      omega
    obtain ⟨k₀, hk_eq⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by omega⟩
    have hk₀_lt : rectMMBlockSize k₀ < N :=
      Nat.lt_of_not_ge (Nat.find_min hex (show k₀ < k by omega))
    have hM_le : rectMMBlockSize k ≤ 2 * 10 ^ 5 * N := by
      rw [hk_eq]
      exact (rectMMBlockSize_succ_le k₀).trans (Nat.mul_le_mul_left _ hk₀_lt.le)
    have hlog_ge : 13 * k₀ ≤ Nat.log 2 N :=
      Nat.le_log_of_pow_le (by decide)
        ((two_pow_thirteen_mul_le_rectMMBlockSize k₀).trans hk₀_lt.le)
    have hk_le : k ≤ Nat.log 2 N / 13 + 1 := by omega
    have hpts_k : 40 * k + 1 ≤ 40 * (Nat.log 2 N / 13 + 1) + 1 := by omega
    have hrank_k :=
      rank_mm_rectMMBlockSize_sq_of_inj k (pts ∘ Fin.castLE hpts_k)
        (hpts.comp (Fin.castLE_injective hpts_k))
    have hroot_le : Nat.nthRoot 9 N + 1 ≤ 4 ^ k :=
      nthRoot_nine_add_one_le_of_lt_pow <| by
        calc N ≤ rectMMBlockSize k := hk_ge
          _ < 4 ^ (9 * k) := rectMMBlockSize_lt_four_pow hk_pos
          _ = (4 ^ k) ^ 9 := by rw [← pow_mul, mul_comm]
    have hpad :
        IsRestriction (mm (R := K) N (Nat.nthRoot 9 N + 1) N)
          (mm (R := K) (rectMMBlockSize k) (4 ^ k) (rectMMBlockSize k)) :=
      isRestriction_mm_of_le_rect hk_ge hroot_le hk_ge
    refine (hrank_k.of_isRestriction hpad).mono ?_
    have hf1 : 40 * k + 1 ≤ 41 * (Nat.log 2 N + 1) := by omega
    have hf2 : 40 * k + 4 ≤ 44 * (Nat.log 2 N + 1) := by omega
    have hMsq : (rectMMBlockSize k) ^ 2 ≤ (2 * 10 ^ 5 * N) ^ 2 := Nat.pow_le_pow_left hM_le 2
    calc (40 * k + 1) * (40 * k + 4) * (rectMMBlockSize k) ^ 2
        ≤ (41 * (Nat.log 2 N + 1)) * (44 * (Nat.log 2 N + 1)) * (2 * 10 ^ 5 * N) ^ 2 := by
          gcongr
      _ = rectMMConst * N ^ 2 * (Nat.log 2 N + 1) ^ 2 := by
          rw [rectMMConst]; ring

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
  set A : ℝ := 1 / Real.log 2 + 1
  have hA_pos : 0 < A := by positivity
  set S : ℝ := A * Real.sqrt (rectMMConst : ℝ) + 1
  have hS_pos : 0 < S := by positivity
  have hlo := (isLittleO_log_rpow_atTop (show 0 < ε / 2 by linarith)).comp_tendsto
    tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ N : ℕ in Filter.atTop,
      ‖Real.log (N : ℝ)‖ ≤ (1 / S) * ‖(N : ℝ) ^ (ε / 2)‖ :=
    hlo.bound (by positivity)
  have hev_pow : ∀ᶠ N : ℕ in Filter.atTop, S ≤ (N : ℝ) ^ (ε / 2) :=
    ((tendsto_rpow_atTop (show 0 < ε / 2 by linarith)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop S
  filter_upwards [hev_log, hev_pow, Filter.eventually_ge_atTop 2] with N hlog hpow hN2
  refine ⟨rectMMConst * N ^ 2 * (Nat.log 2 N + 1) ^ 2, rank_mm_rect N, ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog2_le : ((Nat.log 2 N : ℕ) : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    have h2 : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    rw [le_div_iff₀ hlog2_pos]
    calc ((Nat.log 2 N : ℕ) : ℝ) * Real.log 2
        = Real.log ((2 : ℝ) ^ (Nat.log 2 N)) := by rw [Real.log_pow]
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) h2
  have hlog_abs : ‖Real.log (N : ℝ)‖ = Real.log (N : ℝ) :=
    Real.norm_of_nonneg (Real.log_nonneg hN1)
  have hpow_abs : ‖(N : ℝ) ^ (ε / 2)‖ = (N : ℝ) ^ (ε / 2) :=
    Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _)
  rw [hlog_abs, hpow_abs] at hlog
  have h1 : Real.log (N : ℝ) / Real.log 2 ≤ (1 / Real.log 2 / S) * (N : ℝ) ^ (ε / 2) := by
    calc Real.log (N : ℝ) / Real.log 2
        = (1 / Real.log 2) * Real.log (N : ℝ) := by ring
      _ ≤ (1 / Real.log 2) * ((1 / S) * (N : ℝ) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (1 / Real.log 2 / S) * (N : ℝ) ^ (ε / 2) := by ring
  have h2 : (1 : ℝ) ≤ (1 / S) * (N : ℝ) ^ (ε / 2) := by
    rw [one_div_mul_eq_div, one_le_div hS_pos]
    exact hpow
  have hsum : ((Nat.log 2 N : ℕ) : ℝ) + 1 ≤ (A / S) * (N : ℝ) ^ (ε / 2) := by
    calc ((Nat.log 2 N : ℕ) : ℝ) + 1
        ≤ Real.log (N : ℝ) / Real.log 2 + 1 := by linarith
      _ ≤ (1 / Real.log 2 / S) * (N : ℝ) ^ (ε / 2) + (1 / S) * (N : ℝ) ^ (ε / 2) := by linarith
      _ = (A / S) * (N : ℝ) ^ (ε / 2) := by dsimp only [A]; ring
  have hprod_le : Real.sqrt (rectMMConst : ℝ) * (((Nat.log 2 N : ℕ) : ℝ) + 1) ≤
      (N : ℝ) ^ (ε / 2) := by
    have hcoef : Real.sqrt (rectMMConst : ℝ) * (A / S) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hS_pos]
      dsimp only [S]
      linarith
    calc Real.sqrt (rectMMConst : ℝ) * (((Nat.log 2 N : ℕ) : ℝ) + 1)
        ≤ Real.sqrt (rectMMConst : ℝ) * ((A / S) * (N : ℝ) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
      _ = (Real.sqrt (rectMMConst : ℝ) * (A / S)) * (N : ℝ) ^ (ε / 2) := by ring
      _ ≤ 1 * (N : ℝ) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ (ε / 2) := one_mul _
  have hsq_le : (rectMMConst : ℝ) * (((Nat.log 2 N : ℕ) : ℝ) + 1) ^ 2 ≤ (N : ℝ) ^ ε := by
    have hsq := pow_le_pow_left₀ (by positivity) hprod_le 2
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast hNpos.le] at hsq
    simpa [show ε / 2 * (2 : ℕ) = ε by norm_num] using hsq
  calc ((rectMMConst * N ^ 2 * (Nat.log 2 N + 1) ^ 2 : ℕ) : ℝ)
      = (N : ℝ) ^ (2 : ℕ) * ((rectMMConst : ℝ) * (((Nat.log 2 N : ℕ) : ℝ) + 1) ^ 2) := by
          push_cast; ring
    _ ≤ (N : ℝ) ^ (2 : ℕ) * (N : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = (N : ℝ) ^ (2 + ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hNpos]
          norm_num

end RankBounds

end Cslib.Tensor
