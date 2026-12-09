/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
public import CslibFrontier.Foundations.Combinatorics.Expander.BipartiteRotation
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Variance
import Mathlib.Algebra.BigOperators.Balance
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix discrepancy, second singular value, and the biregular expander mixing lemma

For any finite real rectangular matrix `M : Matrix X Y ℝ`, its **doubly-centered projection**
`Cslib.MatrixDiscrepancy.centerMatrix M` (`P_L M P_R`) subtracts the column means and row means
and adds back the grand mean:

`(centerMatrix M) x y = M x y - (∑ x', M x' y) / |X| - (∑ y', M x y') / |Y| + grandMean`,
where `grandMean = (∑ x' y', M x' y') / (|X| |Y|)`.

This annihilates constant vectors on both sides (`centerMatrix_mulVec_const`,
`transpose_centerMatrix_mulVec_const`) and restricts `M` to the subspaces orthogonal to the
all-ones vectors (`sum_mul_centerMatrix_mul_eq_centered`). Its Euclidean operator norm
`‖centerMatrix M‖` is characterized variationally (`l2_opNorm_centerMatrix_le_iff`): for `σ₂ ≥ 0`,
`‖centerMatrix M‖ ≤ σ₂` holds iff `|u ⬝ᵥ (M *ᵥ v)| ≤ σ₂ ‖u‖₂ ‖v‖₂` for all mean-zero
`u : X → ℝ` and `v : Y → ℝ`.

Applying `Matrix.abs_sum_mul_le_l2_opNorm` to `centerMatrix M` yields:

* **General bilinear discrepancy bound** (`abs_sum_centerMatrix_mul_le_l2_opNorm`) and its
  variational form (`abs_sum_centerMatrix_mul_le_of_bilinear`) for arbitrary matrices—including
  signed matrices with non-constant row/column sums and rectangular matrices with `|X| ≠ |Y|`—as
  well as the sharp subset/rectangle discrepancy bound (`abs_sum_centerMatrix_sub_le_l2_opNorm`).
* **Constant row/column sum & biregular expander mixing lemma** (`abs_sum_biregular_sub_le`,
  `sq_sum_biregular_sub_le`, `abs_card_interedges_biregular_sub_le`,
  `abs_card_interedges_biregular_sub_le_mul_sqrt`), generalizing the regular expander mixing
  lemma (`Cslib.RotationMap.abs_card_interedges_sub_le`,
  `Cslib.BipartiteRotationMap.abs_card_interedges_sub_le`;
  [Hoory, Linial and Wigderson, Lemma 2.5][HooryLinialWigderson2006]) to `(c, d)`-biregular
  graphs `Cslib.Bipartite.IsBiregular G c d` [Chung1997] [AlonSpencer2016].
* **Bridge to `BipartiteRotationMap`** (`l2_opNorm_centerMatrix_biadjMatrix`): for any `D`-regular
  bipartite rotation map `B`, `‖centerMatrix (biadjMatrix B)‖ = |D| · σ₂(B)`.

## Main definitions

* `Cslib.MatrixDiscrepancy.centerMatrix`: doubly-centered projection `P_L M P_R`.
* `Cslib.MatrixDiscrepancy.bipartiteAdjMatrix`: real `0/1` biadjacency matrix of a bipartite
  relation `G : ι → κ → Prop`.
* `Cslib.MatrixDiscrepancy.biadjMatrix`: real biadjacency matrix of a `BipartiteRotationMap`,
  counting parallel edges.

## Main results

* `Cslib.MatrixDiscrepancy.centerMatrix_mulVec_const`,
  `Cslib.MatrixDiscrepancy.transpose_centerMatrix_mulVec_const`: `centerMatrix M` annihilates
  constants on both sides.
* `Cslib.MatrixDiscrepancy.sum_mul_centerMatrix_mul_eq_centered`: bilinear centering identity.
* `Cslib.MatrixDiscrepancy.l2_opNorm_centerMatrix_le_iff`: variational characterization of the
  second singular value `‖centerMatrix M‖`.
* `Cslib.MatrixDiscrepancy.abs_sum_centerMatrix_mul_le_l2_opNorm`,
  `Cslib.MatrixDiscrepancy.abs_sum_centerMatrix_sub_le_l2_opNorm`: general bilinear and
  rectangle discrepancy bounds.
* `Cslib.MatrixDiscrepancy.abs_sum_biregular_sub_le`,
  `Cslib.MatrixDiscrepancy.sq_sum_biregular_sub_le`,
  `Cslib.MatrixDiscrepancy.abs_card_interedges_biregular_sub_le`,
  `Cslib.MatrixDiscrepancy.abs_card_interedges_biregular_sub_le_mul_sqrt`: biregular expander
  mixing lemma.
* `Cslib.MatrixDiscrepancy.l2_opNorm_centerMatrix_biadjMatrix`:
  `‖centerMatrix (biadjMatrix B)‖ = Fintype.card D * B.nontrivialSingularValue`.

## References

* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
* [F. R. K. Chung, *Spectral Graph Theory*][Chung1997]
* [N. Alon, J. H. Spencer, *The Probabilistic Method*][AlonSpencer2016]
-/

public section

namespace Cslib.MatrixDiscrepancy

open Finset Matrix
open scoped BigOperators

section CenterMatrix

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Doubly-centered projection `P_L M P_R` of a real rectangular matrix `M : Matrix X Y ℝ`,
obtained by subtracting column means and row means and adding back the grand mean. -/
@[expose] noncomputable def centerMatrix (M : Matrix X Y ℝ) : Matrix X Y ℝ :=
  let nX : ℝ := Fintype.card X
  let nY : ℝ := Fintype.card Y
  let total : ℝ := ∑ x, ∑ y, M x y
  Matrix.of fun x y =>
    M x y - (∑ x', M x' y) / nX - (∑ y', M x y') / nY + total / (nX * nY)

/-- Pointwise formula for `centerMatrix M`. -/
@[simp]
theorem centerMatrix_apply (M : Matrix X Y ℝ) (x : X) (y : Y) :
    centerMatrix M x y =
      M x y - (∑ x', M x' y) / Fintype.card X - (∑ y', M x y') / Fintype.card Y +
        (∑ x', ∑ y', M x' y') / (Fintype.card X * Fintype.card Y) :=
  rfl

/-- Every row of `centerMatrix M` sums to zero. -/
theorem sum_centerMatrix_row (M : Matrix X Y ℝ) (x : X) :
    ∑ y, centerMatrix M x y = 0 := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · simp
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨x⟩)
  have hYpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  simp only [centerMatrix_apply, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← sum_div]
  rw [Finset.sum_comm (f := fun y x' => M x' y)]
  field_simp
  ring

/-- Every column of `centerMatrix M` sums to zero. -/
theorem sum_centerMatrix_col (M : Matrix X Y ℝ) (y : Y) :
    ∑ x, centerMatrix M x y = 0 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have hYpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨y⟩)
  simp only [centerMatrix_apply, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← sum_div]
  field_simp
  ring

/-- `centerMatrix M` annihilates constant column vectors on the right. -/
@[simp]
theorem centerMatrix_mulVec_const (M : Matrix X Y ℝ) (c : ℝ) :
    centerMatrix M *ᵥ (fun _ => c) = 0 := by
  ext x
  simp only [mulVec, dotProduct, Pi.zero_apply, ← sum_mul, sum_centerMatrix_row, zero_mul]

/-- `(centerMatrix M)ᵀ` annihilates constant vectors on the right (equivalently, `centerMatrix M`
annihilates constant row vectors on the left). -/
@[simp]
theorem transpose_centerMatrix_mulVec_const (M : Matrix X Y ℝ) (c : ℝ) :
    (centerMatrix M)ᵀ *ᵥ (fun _ => c) = 0 := by
  ext y
  simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply, ← sum_mul, sum_centerMatrix_col,
    zero_mul]

/-- Expanded 4-term discrepancy identity for `∑ x, ∑ y, f x * centerMatrix M x y * g y`. -/
theorem sum_mul_centerMatrix_mul_eq_sub (M : Matrix X Y ℝ) (f : X → ℝ) (g : Y → ℝ) :
    ∑ x, ∑ y, f x * centerMatrix M x y * g y =
      ∑ x, ∑ y, f x * M x y * g y
        - ((∑ x', f x') / Fintype.card X) * ∑ x, ∑ y, M x y * g y
        - ((∑ y', g y') / Fintype.card Y) * ∑ x, ∑ y, f x * M x y
        + ((∑ x', f x') / Fintype.card X) * ((∑ y', g y') / Fintype.card Y) *
            ∑ x, ∑ y, M x y := by
  have hpt : ∀ x y, f x * centerMatrix M x y * g y =
      f x * M x y * g y
        - (f x / Fintype.card X) * ((∑ x', M x' y) * g y)
        - (g y / Fintype.card Y) * (f x * ∑ y', M x y')
        + (f x * g y / (Fintype.card X * Fintype.card Y)) * (∑ x', ∑ y', M x' y') := by
    intro x y
    simp only [centerMatrix_apply]
    ring
  simp only [hpt, sum_add_distrib, sum_sub_distrib]
  have hA : ∑ x, ∑ y, (f x / Fintype.card X) * ((∑ x', M x' y) * g y) =
      ((∑ x', f x') / Fintype.card X) * ∑ x, ∑ y, M x y * g y := by
    simp_rw [← mul_sum]
    rw [← sum_mul, ← sum_div]
    congr 1
    rw [Finset.sum_comm (f := fun x y => M x y * g y)]
    exact sum_congr rfl fun y _ => sum_mul univ (fun x' => M x' y) (g y)
  have hB : ∑ x, ∑ y, (g y / Fintype.card Y) * (f x * ∑ y', M x y') =
      ((∑ y', g y') / Fintype.card Y) * ∑ x, ∑ y, f x * M x y := by
    rw [Finset.sum_comm (f := fun x y => (g y / Fintype.card Y) * (f x * ∑ y', M x y'))]
    simp_rw [← mul_sum]
    rw [← sum_mul, ← sum_div]
  have hC : ∑ x, ∑ y, (f x * g y / (Fintype.card X * Fintype.card Y)) *
        (∑ x', ∑ y', M x' y') =
      ((∑ x', f x') / Fintype.card X) * ((∑ y', g y') / Fintype.card Y) *
        ∑ x, ∑ y, M x y := by
    simp_rw [← sum_mul]
    congr 1
    simp_rw [← sum_div]
    have hnum : ∑ x, ∑ y, f x * g y = (∑ x, f x) * ∑ y, g y := by
      simp only [← mul_sum, ← sum_mul]
    rw [hnum, div_mul_div_comm]
  rw [hA, hB, hC]

/-- The bilinear form of `centerMatrix M` equals the bilinear form of `M` on centered vectors. -/
theorem sum_mul_centerMatrix_mul_eq_centered (M : Matrix X Y ℝ) (f : X → ℝ) (g : Y → ℝ) :
    ∑ x, ∑ y, f x * centerMatrix M x y * g y =
      ∑ x, ∑ y, (f x - (∑ x', f x') / Fintype.card X) * M x y *
        (g y - (∑ y', g y') / Fintype.card Y) := by
  rw [sum_mul_centerMatrix_mul_eq_sub]
  have hpt : ∀ x y,
      (f x - (∑ x', f x') / Fintype.card X) * M x y * (g y - (∑ y', g y') / Fintype.card Y) =
        f x * M x y * g y
          - ((∑ x', f x') / Fintype.card X) * (M x y * g y)
          - ((∑ y', g y') / Fintype.card Y) * (f x * M x y)
          + ((∑ x', f x') / Fintype.card X) * ((∑ y', g y') / Fintype.card Y) * M x y := by
    intro x y
    ring
  simp only [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]

/-- On mean-zero vectors, `centerMatrix M` agrees with `M` as a bilinear form. -/
theorem sum_mul_centerMatrix_mul_of_sum_eq_zero (M : Matrix X Y ℝ) {u : X → ℝ} {v : Y → ℝ}
    (hu : ∑ x, u x = 0) (hv : ∑ y, v y = 0) :
    ∑ x, ∑ y, u x * centerMatrix M x y * v y = ∑ x, ∑ y, u x * M x y * v y := by
  rw [sum_mul_centerMatrix_mul_eq_centered, hu, hv]
  simp only [zero_div, sub_zero]

private theorem sum_sub_div_card_eq_zero (f : X → ℝ) :
    ∑ x, (f x - (∑ x', f x') / Fintype.card X) = 0 := by
  simp only [← Fintype.expect_eq_sum_div_card, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_mul_expect]
  ring

private theorem sum_sub_div_card_sq_le (f : X → ℝ) :
    ∑ x, (f x - (∑ x', f x') / Fintype.card X) ^ 2 ≤ ∑ x, f x ^ 2 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp
  have hexp : (∑ x', f x') / Fintype.card X = 𝔼 x', f x' :=
    (Fintype.expect_eq_sum_div_card f).symm
  have hvar : ∑ x, (f x - (∑ x', f x') / Fintype.card X) ^ 2 =
      ∑ x, f x ^ 2 - Fintype.card X * (𝔼 x, f x) ^ 2 := by
    simp_rw [hexp]
    rw [← Fintype.card_mul_expect (fun x => (f x - 𝔼 x', f x') ^ 2),
      Fintype.expect_sub_expect_sq, mul_sub, Fintype.card_mul_expect]
  rw [hvar]
  have hnn : 0 ≤ (Fintype.card X : ℝ) * (𝔼 x, f x) ^ 2 := by positivity
  linarith

end CenterMatrix

section SecondSingularValue

variable {X Y : Type*} [Fintype X] [Fintype Y]

open scoped Matrix.Norms.L2Operator

private theorem l2_opNorm_le_of_bilinear [DecidableEq Y]
    (M : Matrix X Y ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hM : ∀ (p : X → ℝ) (q : Y → ℝ),
      |∑ x : X, ∑ y : Y, p x * M x y * q y| ≤
        lam * √(∑ x : X, p x ^ 2) * √(∑ y : Y, q y ^ 2)) :
    ‖M‖ ≤ lam := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hlam fun v => ?_
  have hv_norm : ‖v‖ = √(∑ y : Y, v.ofLp y ^ 2) := by
    simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  have hMv_norm :
      ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap M) v‖ =
        √(∑ x : X, (M *ᵥ v.ofLp) x ^ 2) := by
    change ‖(WithLp.toLp 2 (M *ᵥ v.ofLp) : EuclideanSpace ℝ X)‖ = _
    simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  rw [hv_norm, hMv_norm]
  set s := √(∑ x : X, (M *ᵥ v.ofLp) x ^ 2)
  have hbil := hM (M *ᵥ v.ofLp) v.ofLp
  have heq : ∑ x : X, ∑ y : Y, (M *ᵥ v.ofLp) x * M x y * v.ofLp y =
      ∑ x : X, (M *ᵥ v.ofLp) x ^ 2 := by
    simp only [mul_assoc, ← Finset.mul_sum, Matrix.mulVec, dotProduct, sq]
  rw [heq, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hbil
  have hsq : s * s ≤ lam * s * √(∑ y : Y, v.ofLp y ^ 2) := by
    simpa only [s, Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] using hbil
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hs_nn with hs0 | hspos
  · rw [← hs0]; positivity
  · nlinarith

/-- If a real matrix `M : Matrix X Y ℝ` satisfies the mean-zero bilinear bound
`∑ x, ∑ y, u x * M x y * v y ≤ σ₂ * √(∑ x, u x ^ 2) * √(∑ y, v y ^ 2)` for `σ₂ ≥ 0`, then
`‖centerMatrix M‖ ≤ σ₂`. -/
theorem l2_opNorm_centerMatrix_le_of_bilinear [DecidableEq Y] (M : Matrix X Y ℝ)
    {σ₂ : ℝ} (hσ₂ : 0 ≤ σ₂)
    (h : ∀ u : X → ℝ, ∀ v : Y → ℝ, (∑ x, u x = 0) → (∑ y, v y = 0) →
      ∑ x, ∑ y, u x * M x y * v y ≤ σ₂ * √(∑ x, u x ^ 2) * √(∑ y, v y ^ 2)) :
    ‖centerMatrix M‖ ≤ σ₂ := by
  refine l2_opNorm_le_of_bilinear (centerMatrix M) hσ₂ fun p q => ?_
  rw [sum_mul_centerMatrix_mul_eq_centered]
  let p₀ : X → ℝ := fun x => p x - (∑ x', p x') / Fintype.card X
  let q₀ : Y → ℝ := fun y => q y - (∑ y', q y') / Fintype.card Y
  have hp0 : ∑ x, p₀ x = 0 := sum_sub_div_card_eq_zero p
  have hq0 : ∑ y, q₀ y = 0 := sum_sub_div_card_eq_zero q
  have hpos := h p₀ q₀ hp0 hq0
  have hneg := h (fun x => -p₀ x) q₀ (by simp only [sum_neg_distrib, hp0, neg_zero]) hq0
  simp only [neg_mul, sum_neg_distrib, neg_sq] at hneg
  have habs : |∑ x, ∑ y, p₀ x * M x y * q₀ y| ≤
      σ₂ * √(∑ x, p₀ x ^ 2) * √(∑ y, q₀ y ^ 2) := abs_le.2 ⟨by linarith, hpos⟩
  refine habs.trans ?_
  have hp_le := Real.sqrt_le_sqrt (sum_sub_div_card_sq_le p)
  have hq_le := Real.sqrt_le_sqrt (sum_sub_div_card_sq_le q)
  gcongr

/-- **Variational characterization of the second singular value (`‖centerMatrix M‖`)**:
for `σ₂ ≥ 0`, `‖centerMatrix M‖ ≤ σ₂` holds iff `|u ⬝ᵥ (M *ᵥ v)| ≤ σ₂ ‖u‖₂ ‖v‖₂` on all
mean-zero vectors `u : X → ℝ` and `v : Y → ℝ`. -/
theorem l2_opNorm_centerMatrix_le_iff [DecidableEq Y] (M : Matrix X Y ℝ)
    {σ₂ : ℝ} (hσ₂ : 0 ≤ σ₂) :
    ‖centerMatrix M‖ ≤ σ₂ ↔
      ∀ u : X → ℝ, ∀ v : Y → ℝ, (∑ x, u x = 0) → (∑ y, v y = 0) →
        |∑ x, ∑ y, u x * M x y * v y| ≤ σ₂ * √(∑ x, u x ^ 2) * √(∑ y, v y ^ 2) := by
  refine ⟨fun hnorm u v hu hv => ?_, fun h =>
    l2_opNorm_centerMatrix_le_of_bilinear M hσ₂ fun u v hu hv =>
      (le_abs_self _).trans (h u v hu hv)⟩
  rw [← sum_mul_centerMatrix_mul_of_sum_eq_zero M hu hv]
  refine (Matrix.abs_sum_mul_le_l2_opNorm (centerMatrix M) u v).trans ?_
  gcongr

/-- **General bilinear discrepancy bound (2nd singular value)**: for any finite real matrix
`M : Matrix X Y ℝ` and arbitrary functions `f : X → ℝ`, `g : Y → ℝ`, the centered bilinear form
`|∑ x, ∑ y, f x * centerMatrix M x y * g y|` is at most `‖centerMatrix M‖` times the centered
`ℓ²` norms of `f` and `g`. -/
theorem abs_sum_centerMatrix_mul_le_l2_opNorm [DecidableEq Y] (M : Matrix X Y ℝ)
    (f : X → ℝ) (g : Y → ℝ) :
    |∑ x, ∑ y, f x * centerMatrix M x y * g y| ≤
      ‖centerMatrix M‖ *
        √(∑ x, (f x - (∑ x', f x') / Fintype.card X) ^ 2) *
        √(∑ y, (g y - (∑ y', g y') / Fintype.card Y) ^ 2) := by
  let f₀ : X → ℝ := fun x => f x - (∑ x', f x') / Fintype.card X
  let g₀ : Y → ℝ := fun y => g y - (∑ y', g y') / Fintype.card Y
  have hsum : ∑ x, ∑ y, f x * centerMatrix M x y * g y =
      ∑ x, ∑ y, f₀ x * centerMatrix M x y * g₀ y := by
    rw [sum_mul_centerMatrix_mul_eq_centered,
      sum_mul_centerMatrix_mul_of_sum_eq_zero M (sum_sub_div_card_eq_zero f)
        (sum_sub_div_card_eq_zero g)]
  rw [hsum]
  exact Matrix.abs_sum_mul_le_l2_opNorm (centerMatrix M) f₀ g₀

/-- **Variational bilinear discrepancy bound**: if `M : Matrix X Y ℝ` satisfies the second
singular value bound `σ₂ ≥ 0` on mean-zero vectors, then for any `f : X → ℝ` and `g : Y → ℝ`,
the expanded 4-term discrepancy is at most `σ₂` times the centered `ℓ²` norms of `f` and `g`. -/
theorem abs_sum_centerMatrix_mul_le_of_bilinear (M : Matrix X Y ℝ) {σ₂ : ℝ} (hσ₂ : 0 ≤ σ₂)
    (hspec : ∀ u : X → ℝ, ∀ v : Y → ℝ, (∑ x, u x = 0) → (∑ y, v y = 0) →
      ∑ x, ∑ y, u x * M x y * v y ≤ σ₂ * √(∑ x, u x ^ 2) * √(∑ y, v y ^ 2))
    (f : X → ℝ) (g : Y → ℝ) :
    |∑ x, ∑ y, f x * M x y * g y
        - ((∑ x', f x') / Fintype.card X) * ∑ x, ∑ y, M x y * g y
        - ((∑ y', g y') / Fintype.card Y) * ∑ x, ∑ y, f x * M x y
        + ((∑ x', f x') / Fintype.card X) * ((∑ y', g y') / Fintype.card Y) *
            ∑ x, ∑ y, M x y| ≤
      σ₂ * √(∑ x, (f x - (∑ x', f x') / Fintype.card X) ^ 2) *
        √(∑ y, (g y - (∑ y', g y') / Fintype.card Y) ^ 2) := by
  classical
  rw [← sum_mul_centerMatrix_mul_eq_sub]
  refine (abs_sum_centerMatrix_mul_le_l2_opNorm M f g).trans ?_
  have hnorm := l2_opNorm_centerMatrix_le_of_bilinear M hσ₂ hspec
  gcongr

private theorem sum_boole_sub_div_card_sq [DecidableEq X] (U : Finset X) :
    ∑ x, ((if x ∈ U then (1 : ℝ) else 0) - (#U : ℝ) / Fintype.card X) ^ 2 =
      (#U : ℝ) * #Uᶜ / Fintype.card X := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [Subsingleton.elim U ∅]
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have hvar := Fintype.expect_sub_expect_sq (fun x : X => if x ∈ U then (1 : ℝ) else 0)
  simp only [Fintype.expect_boole_mem, Fintype.expect_boole_mem_sq, nnratCast_dens] at hvar
  rw [← Fintype.card_mul_expect (fun x =>
      ((if x ∈ U then (1 : ℝ) else 0) - (#U : ℝ) / Fintype.card X) ^ 2),
    hvar, card_compl, Nat.cast_sub (card_le_univ U)]
  field_simp

private theorem sum_boole_mul_centerMatrix [DecidableEq X] [DecidableEq Y]
    (M : Matrix X Y ℝ) (U : Finset X) (W : Finset Y) :
    ∑ x, ∑ y, (if x ∈ U then (1 : ℝ) else 0) * centerMatrix M x y *
        (if y ∈ W then (1 : ℝ) else 0) =
      ∑ x ∈ U, ∑ y ∈ W, M x y
        - (#U : ℝ) / Fintype.card X * ∑ x, ∑ y ∈ W, M x y
        - (#W : ℝ) / Fintype.card Y * ∑ x ∈ U, ∑ y, M x y
        + (#U : ℝ) * #W / (Fintype.card X * Fintype.card Y) * ∑ x, ∑ y, M x y := by
  rw [sum_mul_centerMatrix_mul_eq_sub]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, sum_boole,
    sum_ite_mem, sum_ite_irrel, sum_const_zero, filter_mem_eq_inter, univ_inter,
    div_mul_div_comm]

private theorem sqrt_mul_compl_div_le_sqrt [DecidableEq X] [DecidableEq Y]
    (U : Finset X) (W : Finset Y) :
    √((#U : ℝ) * #Uᶜ * #W * #Wᶜ) / √(Fintype.card X * Fintype.card Y) ≤ √((#U : ℝ) * #W) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [Subsingleton.elim U ∅]
  rcases isEmpty_or_nonempty Y with hY | hY
  · simp [Subsingleton.elim W ∅]
  have hXY : (0 : ℝ) < √(Fintype.card X * Fintype.card Y) :=
    Real.sqrt_pos.2 (mul_pos (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 Fintype.card_pos))
  rw [div_le_iff₀ hXY, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have hU : (#Uᶜ : ℝ) ≤ Fintype.card X := Nat.cast_le.2 (card_le_univ _)
  have hW : (#Wᶜ : ℝ) ≤ Fintype.card Y := Nat.cast_le.2 (card_le_univ _)
  calc (#U : ℝ) * #Uᶜ * #W * #Wᶜ = (#U * #W) * (#Uᶜ * #Wᶜ) := by ring
    _ ≤ (#U * #W) * (Fintype.card X * Fintype.card Y) := by gcongr

/-- **Sharp subset discrepancy bound for arbitrary matrices**: for any `M : Matrix X Y ℝ`
(including signed or unbalanced matrices) and `U : Finset X`, `W : Finset Y`, the centered
rectangle sum is bounded by `‖centerMatrix M‖ * √(|U| |Uᶜ| |W| |Wᶜ|) / √(|X| |Y|)`. -/
theorem abs_sum_centerMatrix_sub_le_l2_opNorm [DecidableEq X] [DecidableEq Y]
    (M : Matrix X Y ℝ) (U : Finset X) (W : Finset Y) :
    |∑ x ∈ U, ∑ y ∈ W, M x y
        - (#U : ℝ) / Fintype.card X * ∑ x, ∑ y ∈ W, M x y
        - (#W : ℝ) / Fintype.card Y * ∑ x ∈ U, ∑ y, M x y
        + (#U : ℝ) * #W / (Fintype.card X * Fintype.card Y) * ∑ x, ∑ y, M x y| ≤
      ‖centerMatrix M‖ * √((#U : ℝ) * #Uᶜ * #W * #Wᶜ) /
        √(Fintype.card X * Fintype.card Y) := by
  rw [← sum_boole_mul_centerMatrix]
  have h := abs_sum_centerMatrix_mul_le_l2_opNorm M
    (fun x => if x ∈ U then 1 else 0) (fun y => if y ∈ W then 1 else 0)
  simp only [sum_boole, filter_mem_eq_inter, univ_inter, sum_boole_sub_div_card_sq] at h
  refine h.trans_eq ?_
  have hdiv1 : √((#U : ℝ) * #Uᶜ / Fintype.card X) = √((#U : ℝ) * #Uᶜ) / √(Fintype.card X) :=
    Real.sqrt_div (by positivity) _
  have hdiv2 : √((#W : ℝ) * #Wᶜ / Fintype.card Y) = √((#W : ℝ) * #Wᶜ) / √(Fintype.card Y) :=
    Real.sqrt_div (by positivity) _
  rw [hdiv1, hdiv2, Real.sqrt_mul (by positivity : 0 ≤ (Fintype.card X : ℝ)),
    show (#U : ℝ) * #Uᶜ * #W * #Wᶜ = ((#U : ℝ) * #Uᶜ) * ((#W : ℝ) * #Wᶜ) by ring,
    Real.sqrt_mul (by positivity : 0 ≤ (#U : ℝ) * #Uᶜ)]
  ring

/-- **Standard subset discrepancy bound for arbitrary matrices**, bounded by
`‖centerMatrix M‖ * √(|U| |W|)`. -/
theorem abs_sum_centerMatrix_sub_le_l2_opNorm_mul_sqrt [DecidableEq Y]
    (M : Matrix X Y ℝ) (U : Finset X) (W : Finset Y) :
    |∑ x ∈ U, ∑ y ∈ W, M x y
        - (#U : ℝ) / Fintype.card X * ∑ x, ∑ y ∈ W, M x y
        - (#W : ℝ) / Fintype.card Y * ∑ x ∈ U, ∑ y, M x y
        + (#U : ℝ) * #W / (Fintype.card X * Fintype.card Y) * ∑ x, ∑ y, M x y| ≤
      ‖centerMatrix M‖ * √((#U : ℝ) * #W) := by
  classical
  refine (abs_sum_centerMatrix_sub_le_l2_opNorm M U W).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sqrt_mul_compl_div_le_sqrt U W) (norm_nonneg (centerMatrix M))

end SecondSingularValue

section Biregular

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Double counting for matrices with constant row sum `r` and constant column sum `c`:
`|X| * r = |Y| * c`. -/
theorem card_mul_rowSum_eq_card_mul_colSum (M : Matrix X Y ℝ) {r c : ℝ}
    (hrow : ∀ x, ∑ y, M x y = r) (hcol : ∀ y, ∑ x, M x y = c) :
    (Fintype.card X : ℝ) * r = Fintype.card Y * c := by
  have h1 : ∑ x, ∑ y, M x y = Fintype.card X * r := by
    simp only [hrow, sum_const, card_univ, nsmul_eq_mul]
  have h2 : ∑ x, ∑ y, M x y = Fintype.card Y * c := by
    rw [Finset.sum_comm (f := fun x y => M x y)]
    simp only [hcol, sum_const, card_univ, nsmul_eq_mul]
  exact h1.symm.trans h2

/-- When `M` has constant row sum `r` and constant column sum `c`, `centerMatrix M` equals
`M x y - r / |Y|`. -/
theorem centerMatrix_eq_sub_of_row_col_sum (M : Matrix X Y ℝ) {r c : ℝ}
    (hrow : ∀ x, ∑ y, M x y = r) (hcol : ∀ y, ∑ x, M x y = c) (x : X) (y : Y) :
    centerMatrix M x y = M x y - r / Fintype.card Y := by
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨x⟩)
  have hYpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨y⟩)
  have htot : ∑ x', ∑ y', M x' y' = Fintype.card X * r := by
    simp only [hrow, sum_const, card_univ, nsmul_eq_mul]
  have hbal := card_mul_rowSum_eq_card_mul_colSum M hrow hcol
  simp only [centerMatrix_apply, hrow x, hcol y, htot]
  field_simp
  linear_combination hbal

/-- For a matrix with constant column sum `c`, `centerMatrix M *ᵥ g` agrees with `M *ᵥ g` on every
mean-zero vector `g`. -/
theorem centerMatrix_mulVec_of_sum_eq_zero (M : Matrix X Y ℝ) {c : ℝ}
    (hcol : ∀ y, ∑ x, M x y = c) {g : Y → ℝ} (hg : ∑ y, g y = 0) :
    centerMatrix M *ᵥ g = M *ᵥ g := by
  ext x
  have hpt : ∀ y, centerMatrix M x y * g y =
      M x y * g y - (c / Fintype.card X + (∑ y', M x y') / Fintype.card Y -
        (∑ x', ∑ y', M x' y') / (Fintype.card X * Fintype.card Y)) * g y := by
    intro y
    rw [centerMatrix_apply, hcol y]
    ring
  simp only [mulVec, dotProduct, hpt, sum_sub_distrib, ← mul_sum, hg, mul_zero, sub_zero]

private theorem sum_mul_centerMatrix_mul_eq_biregular (M : Matrix X Y ℝ) {r c : ℝ}
    (hrow : ∀ x, ∑ y, M x y = r) (hcol : ∀ y, ∑ x, M x y = c) (f : X → ℝ) (g : Y → ℝ) :
    ∑ x, ∑ y, f x * centerMatrix M x y * g y =
      ∑ x, ∑ y, f x * M x y * g y - (r / Fintype.card Y) * (∑ x, f x) * (∑ y, g y) := by
  have hpt : ∀ x y, f x * centerMatrix M x y * g y =
      f x * M x y * g y - (r / Fintype.card Y) * (f x * g y) := by
    intro x y
    rw [centerMatrix_eq_sub_of_row_col_sum M hrow hcol x y]
    ring
  simp only [hpt, sum_sub_distrib, ← mul_sum, ← sum_mul]
  congr 1
  ring

open scoped Matrix.Norms.L2Operator in
/-- **Biregular bilinear expander mixing lemma**: for any matrix `M : Matrix X Y ℝ` with constant
row sum `r` and constant column sum `c`, and any functions `f : X → ℝ`, `g : Y → ℝ`,
`|∑ x y, f x * M x y * g y - (r / |Y|) * (∑ x, f x) * (∑ y, g y)|` is at most
`‖centerMatrix M‖` times the centered `ℓ²` norms of `f` and `g`. -/
theorem abs_sum_biregular_sub_le [DecidableEq Y] (M : Matrix X Y ℝ) {r c : ℝ}
    (hrow : ∀ x, ∑ y, M x y = r) (hcol : ∀ y, ∑ x, M x y = c) (f : X → ℝ) (g : Y → ℝ) :
    |∑ x, ∑ y, f x * M x y * g y - (r / Fintype.card Y) * (∑ x, f x) * (∑ y, g y)| ≤
      ‖centerMatrix M‖ *
        √(∑ x, (f x - (∑ x', f x') / Fintype.card X) ^ 2) *
        √(∑ y, (g y - (∑ y', g y') / Fintype.card Y) ^ 2) := by
  rw [← sum_mul_centerMatrix_mul_eq_biregular M hrow hcol f g]
  exact abs_sum_centerMatrix_mul_le_l2_opNorm M f g

open scoped Matrix.Norms.L2Operator in
/-- **Sharp squared rectangle discrepancy bound** for matrices with constant row sum `r` and
constant column sum `c` (including unbalanced biregular graphs with `|X| ≠ |Y|`). -/
theorem sq_sum_biregular_sub_le [DecidableEq X] [DecidableEq Y]
    (M : Matrix X Y ℝ) {r c : ℝ} (hrow : ∀ x, ∑ y, M x y = r) (hcol : ∀ y, ∑ x, M x y = c)
    (U : Finset X) (W : Finset Y) :
    (∑ x ∈ U, ∑ y ∈ W, M x y - r * #U * #W / Fintype.card Y) ^ 2 *
        (Fintype.card X * Fintype.card Y) ≤
      ‖centerMatrix M‖ ^ 2 * ((#U : ℝ) * #Uᶜ * #W * #Wᶜ) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [Subsingleton.elim U ∅]
  rcases isEmpty_or_nonempty Y with hY | hY
  · simp [Subsingleton.elim W ∅]
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have hYpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have h := abs_sum_biregular_sub_le M hrow hcol
    (fun x => if x ∈ U then 1 else 0) (fun y => if y ∈ W then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, sum_boole,
    sum_ite_mem, sum_ite_irrel, sum_const_zero, filter_mem_eq_inter, univ_inter,
    sum_boole_sub_div_card_sq] at h
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  have hlhs :
      (∑ x ∈ U, ∑ y ∈ W, M x y - (r / Fintype.card Y) * #U * #W) ^ 2 *
          (Fintype.card X * Fintype.card Y) =
        (∑ x ∈ U, ∑ y ∈ W, M x y - r * #U * #W / Fintype.card Y) ^ 2 *
          (Fintype.card X * Fintype.card Y) := by
    congr 2
    ring
  have hrhs :
      ‖centerMatrix M‖ ^ 2 * ((#U : ℝ) * #Uᶜ / Fintype.card X) *
          ((#W : ℝ) * #Wᶜ / Fintype.card Y) * (Fintype.card X * Fintype.card Y) =
        ‖centerMatrix M‖ ^ 2 * ((#U : ℝ) * #Uᶜ * #W * #Wᶜ) := by
    field_simp
  calc (∑ x ∈ U, ∑ y ∈ W, M x y - r * #U * #W / Fintype.card Y) ^ 2 *
        (Fintype.card X * Fintype.card Y)
      = (∑ x ∈ U, ∑ y ∈ W, M x y - (r / Fintype.card Y) * #U * #W) ^ 2 *
          (Fintype.card X * Fintype.card Y) := hlhs.symm
    _ ≤ (‖centerMatrix M‖ ^ 2 * ((#U : ℝ) * #Uᶜ / Fintype.card X) *
          ((#W : ℝ) * #Wᶜ / Fintype.card Y)) * (Fintype.card X * Fintype.card Y) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = ‖centerMatrix M‖ ^ 2 * ((#U : ℝ) * #Uᶜ * #W * #Wᶜ) := hrhs

/-- The real `0/1` biadjacency matrix of a decidable bipartite relation `G : ι → κ → Prop`. -/
@[expose] def bipartiteAdjMatrix {ι κ : Type*} (G : ι → κ → Prop) [∀ i j, Decidable (G i j)] :
    Matrix ι κ ℝ :=
  Matrix.of fun i j => if G i j then 1 else 0

/-- Pointwise entry of `bipartiteAdjMatrix G`. -/
@[simp]
theorem bipartiteAdjMatrix_apply {ι κ : Type*} (G : ι → κ → Prop) [∀ i j, Decidable (G i j)]
    (i : ι) (j : κ) :
    bipartiteAdjMatrix G i j = if G i j then 1 else 0 :=
  rfl

private theorem card_bipartite_interedges_eq_sum {ι κ : Type*} (G : ι → κ → Prop)
    [∀ i j, Decidable (G i j)] (U : Finset ι) (W : Finset κ) :
    (#({p ∈ U ×ˢ W | G p.1 p.2}) : ℝ) = ∑ i ∈ U, ∑ j ∈ W, bipartiteAdjMatrix G i j := by
  rw [← sum_product' (f := fun i j => bipartiteAdjMatrix G i j)]
  simp only [bipartiteAdjMatrix_apply, sum_boole]

private theorem rowSum_bipartiteAdjMatrix_of_isBiregular {ι κ : Type*} [Fintype ι] [Fintype κ]
    {G : ι → κ → Prop} [∀ i j, Decidable (G i j)] {c d : ℕ}
    (hG : Cslib.Bipartite.IsBiregular G c d) (i : ι) :
    ∑ j, bipartiteAdjMatrix G i j = c := by
  have hcard := hG.1 i
  simp only [bipartiteAdjMatrix_apply, sum_boole]
  exact_mod_cast (show #{j : κ | G i j} = c by
    simpa [Finset.bipartiteAbove] using hcard)

private theorem colSum_bipartiteAdjMatrix_of_isBiregular {ι κ : Type*} [Fintype ι] [Fintype κ]
    {G : ι → κ → Prop} [∀ i j, Decidable (G i j)] {c d : ℕ}
    (hG : Cslib.Bipartite.IsBiregular G c d) (j : κ) :
    ∑ i, bipartiteAdjMatrix G i j = d := by
  have hcard := hG.2 j
  simp only [bipartiteAdjMatrix_apply, sum_boole]
  exact_mod_cast (show #{i : ι | G i j} = d by
    simpa [Finset.bipartiteBelow] using hcard)

open scoped Matrix.Norms.L2Operator in
/-- **Biregular expander mixing lemma** (sharp complement form, generalizing
[Hoory, Linial and Wigderson, Lemma 2.5][HooryLinialWigderson2006]): for a `(c, d)`-biregular
bipartite graph `G : ι → κ → Prop` on `(|ι|, |κ|)` vertices, the number of edges between `U ⊆ ι`
and `W ⊆ κ` differs from `c |U| |W| / |κ|` by at most
`‖centerMatrix (bipartiteAdjMatrix G)‖ * √(|U| |Uᶜ| |W| |Wᶜ|) / √(|ι| |κ|)`. -/
theorem abs_card_interedges_biregular_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {G : ι → κ → Prop} [∀ i j, Decidable (G i j)] {c d : ℕ}
    (hG : Cslib.Bipartite.IsBiregular G c d) (U : Finset ι) (W : Finset κ) :
    |(#({p ∈ U ×ˢ W | G p.1 p.2}) : ℝ) - c * #U * #W / Fintype.card κ| ≤
      ‖centerMatrix (bipartiteAdjMatrix G)‖ * √((#U : ℝ) * #Uᶜ * #W * #Wᶜ) /
        √(Fintype.card ι * Fintype.card κ) := by
  rw [card_bipartite_interedges_eq_sum]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim U ∅]
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [Subsingleton.elim W ∅]
  have hsq := sq_sum_biregular_sub_le (bipartiteAdjMatrix G)
    (rowSum_bipartiteAdjMatrix_of_isBiregular hG)
    (colSum_bipartiteAdjMatrix_of_isBiregular hG) U W
  have hιpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hκpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    le_div_iff₀ (mul_pos hιpos hκpos)]
  exact hsq

open scoped Matrix.Norms.L2Operator in
/-- **Biregular expander mixing lemma** (standard `√(|U| |W|)` form): for a `(c, d)`-biregular
bipartite graph `G : ι → κ → Prop`,
`|e(U, W) - c |U| |W| / |κ|| ≤ ‖centerMatrix (bipartiteAdjMatrix G)‖ * √(|U| |W|)`. -/
theorem abs_card_interedges_biregular_sub_le_mul_sqrt {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {G : ι → κ → Prop} [∀ i j, Decidable (G i j)] {c d : ℕ}
    (hG : Cslib.Bipartite.IsBiregular G c d) (U : Finset ι) (W : Finset κ) :
    |(#({p ∈ U ×ˢ W | G p.1 p.2}) : ℝ) - c * #U * #W / Fintype.card κ| ≤
      ‖centerMatrix (bipartiteAdjMatrix G)‖ * √((#U : ℝ) * #W) := by
  classical
  refine (abs_card_interedges_biregular_sub_le hG U W).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sqrt_mul_compl_div_le_sqrt U W)
    (norm_nonneg (centerMatrix (bipartiteAdjMatrix G)))

end Biregular

section BipartiteRotationBridge

variable {L R D : Type*} [Fintype D] [DecidableEq R]

/-- The real biadjacency matrix of a `D`-regular bipartite rotation map `B`, counting parallel
edges from left vertex `u` to right vertex `v`. -/
@[expose] noncomputable def biadjMatrix (B : BipartiteRotationMap L R D) : Matrix L R ℝ :=
  Matrix.of fun u v => #{i : D | B.neighborRight u i = v}

/-- Pointwise entry of `biadjMatrix B`. -/
@[simp]
theorem biadjMatrix_apply (B : BipartiteRotationMap L R D) (u : L) (v : R) :
    biadjMatrix B u v = #{i : D | B.neighborRight u i = v} :=
  rfl

/-- Every row of `biadjMatrix B` sums to `|D|`. -/
theorem rowSum_biadjMatrix [Fintype R] (B : BipartiteRotationMap L R D) (u : L) :
    ∑ v, biadjMatrix B u v = Fintype.card D := by
  simp only [biadjMatrix_apply, ← Nat.cast_sum]
  exact_mod_cast (show ∑ v : R, #{i : D | B.neighborRight u i = v} = Fintype.card D by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := B.neighborRight u) (t := univ)
      fun _ _ => mem_univ _])

/-- Every column of `biadjMatrix B` sums to `|D|`. -/
theorem colSum_biadjMatrix [Fintype L] (B : BipartiteRotationMap L R D) (v : R) :
    ∑ u, biadjMatrix B u v = Fintype.card D := by
  simp only [biadjMatrix_apply, ← Nat.cast_sum]
  have hbij : #{p : L × D | B.neighborRight p.1 p.2 = v} = Fintype.card D := by
    rw [← card_univ]
    refine card_nbij' (fun p => (B.toRight p).2) (fun j => B.toRight.symm (v, j))
      (fun _ _ => mem_univ _)
      (fun j _ => by simp [BipartiteRotationMap.neighborRight, Prod.mk.eta])
      (fun p hp => by
        have h1 : (B.toRight p).1 = v := by
          have hp' := (mem_filter.1 (mem_coe.1 hp)).2
          simpa only [BipartiteRotationMap.neighborRight] using hp'
        exact (Equiv.symm_apply_eq B.toRight).2 (Prod.ext h1.symm rfl))
      (fun j _ => by simp)
  rw [← hbij]
  exact_mod_cast (show ∑ u : L, #{i : D | B.neighborRight u i = v} =
      #{p : L × D | B.neighborRight p.1 p.2 = v} by
    simp only [card_filter]
    rw [← univ_product_univ, sum_product])

/-- Multiplying `biadjMatrix B` by `g` equals `|D|` times `B.walkLeft g`. -/
theorem biadjMatrix_mulVec [Fintype R] (B : BipartiteRotationMap L R D) (g : R → ℝ) (u : L) :
    (biadjMatrix B *ᵥ g) u = Fintype.card D * B.walkLeft g u := by
  rw [BipartiteRotationMap.walkLeft_apply, Fintype.expect_eq_sum_div_card]
  rcases isEmpty_or_nonempty D with hD | hD
  · simp [mulVec, dotProduct]
  have hDpos : (0 : ℝ) < Fintype.card D := Nat.cast_pos.2 Fintype.card_pos
  rw [mul_div_cancel₀ _ hDpos.ne']
  have hfib : ∑ i : D, g (B.neighborRight u i) =
      ∑ v : R, #{i : D | B.neighborRight u i = v} * g v := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset D)) (t := (univ : Finset R))
      (g := B.neighborRight u) (fun _ _ => mem_univ _) (fun i => g (B.neighborRight u i))]
    refine sum_congr rfl fun v _ => ?_
    have hconst : ∑ i ∈ univ with B.neighborRight u i = v, g (B.neighborRight u i) =
        ∑ _i ∈ univ with B.neighborRight u _i = v, g v :=
      sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
    rw [hconst, sum_const, nsmul_eq_mul]
  rw [hfib]
  simp [mulVec, dotProduct, biadjMatrix_apply]

open scoped Matrix.Norms.L2Operator in
/-- **Bridge to `BipartiteRotationMap`**: for any `D`-regular bipartite rotation map `B`,
the Euclidean operator norm of `centerMatrix (biadjMatrix B)` equals
`|D| * B.nontrivialSingularValue`. -/
theorem l2_opNorm_centerMatrix_biadjMatrix [Fintype L] [Fintype R]
    (B : BipartiteRotationMap L R D) :
    ‖centerMatrix (biadjMatrix B)‖ = Fintype.card D * B.nontrivialSingularValue := by
  rcases isEmpty_or_nonempty D with hD | hD
  · have hzero : centerMatrix (biadjMatrix B) = 0 := by
      ext u v
      simp [centerMatrix_apply, biadjMatrix_apply]
    simp [hzero]
  have hLR : Fintype.card L = Fintype.card R := B.card_left_eq_card_right
  have hDpos : (0 : ℝ) < Fintype.card D := Nat.cast_pos.2 Fintype.card_pos
  have hsig_nn := B.nontrivialSingularValue_nonneg
  refine le_antisymm ?_ ?_
  · refine l2_opNorm_centerMatrix_le_of_bilinear (biadjMatrix B) (by positivity) fun u v hu hv => ?_
    have huE : 𝔼 x : L, u x = 0 := by rw [Fintype.expect_eq_sum_div_card, hu, zero_div]
    have hvE : 𝔼 y : R, v y = 0 := by rw [Fintype.expect_eq_sum_div_card, hv, zero_div]
    have hbd := B.expect_mul_walkLeft_sq_le huE hvE
    have hsum_eq : ∑ x, ∑ y, u x * biadjMatrix B x y * v y =
        Fintype.card L * Fintype.card D * 𝔼 x, u x * B.walkLeft v x := by
      have hrow : ∀ x, ∑ y, biadjMatrix B x y * v y = Fintype.card D * B.walkLeft v x :=
        biadjMatrix_mulVec B v
      simp only [mul_assoc, ← mul_sum, hrow]
      simp only [mul_left_comm (u _), ← mul_sum, ← Fintype.card_mul_expect]
      ring
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hsum_eq, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      ← Fintype.card_mul_expect (fun x => u x ^ 2),
      ← Fintype.card_mul_expect (fun y => v y ^ 2), ← hLR]
    calc (Fintype.card L : ℝ) ^ 2 * Fintype.card D ^ 2 * (𝔼 x, u x * B.walkLeft v x) ^ 2
        ≤ (Fintype.card L : ℝ) ^ 2 * Fintype.card D ^ 2 *
            (B.nontrivialSingularValue ^ 2 * (𝔼 x, u x ^ 2) * (𝔼 y, v y ^ 2)) := by
          gcongr
      _ = (Fintype.card D : ℝ) ^ 2 * B.nontrivialSingularValue ^ 2 *
            (Fintype.card L * 𝔼 x, u x ^ 2) * (Fintype.card L * 𝔼 y, v y ^ 2) := by ring
  · rw [← le_div_iff₀' hDpos]
    refine (B.nontrivialSingularValue_le_iff (by positivity)).2 fun g hg => ?_
    rcases (Fintype.card R).eq_zero_or_pos with hR | hR
    · have : IsEmpty R := Fintype.card_eq_zero_iff.1 hR
      have : IsEmpty L := Fintype.card_eq_zero_iff.1 (hLR.trans hR)
      simp
    have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 hR
    have hmulVec :
        (centerMatrix (biadjMatrix B) *ᵥ g) = fun u => Fintype.card D * B.walkLeft g u := by
      have hg0 : ∑ y, g y = 0 := by
        simpa [Fintype.expect_eq_sum_div_card, hRpos.ne'] using hg
      rw [centerMatrix_mulVec_of_sum_eq_zero (biadjMatrix B) (colSum_biadjMatrix B) hg0]
      exact funext (biadjMatrix_mulVec B g)
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (Matrix.l2_opNorm_mulVec (centerMatrix (biadjMatrix B)) (WithLp.toLp 2 g)) 2
    rw [mul_pow, WithLp.ofLp_toLp, hmulVec, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← Fintype.card_mul_expect (fun v => g v ^ 2)] at hsq
    change ∑ u : L, (Fintype.card D * B.walkLeft g u) ^ 2 ≤ _ at hsq
    simp only [mul_pow, ← mul_sum, ← Fintype.card_mul_expect, hLR] at hsq
    have hdiv := le_of_mul_le_mul_left (show (Fintype.card R : ℝ) * (Fintype.card D ^ 2 *
        𝔼 u, B.walkLeft g u ^ 2) ≤ Fintype.card R * (‖centerMatrix (biadjMatrix B)‖ ^ 2 *
        𝔼 v, g v ^ 2) by linarith) hRpos
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos hDpos)]
    exact hdiv

end BipartiteRotationBridge

end Cslib.MatrixDiscrepancy
