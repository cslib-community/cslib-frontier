/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.WordRAM.Multiword
public import Mathlib.Algebra.Order.Field.Rat
import CslibFrontier.Tactic.LinarithCast
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharp `2 ^ r` No-Pivot M-Matrix Bareiss Elimination

This module proves the sharp `2 ^ r` intermediate magnitude and no-pivot bounds for fraction-free
Bareiss–Jordan elimination (`Cslib.LinearAlgebra.bareissElimCols`) on absorbing half-average Markov
M-matrix systems `[2I - A | b]`.

## Main definitions and results

* `IsHalfAvgAbsorbing`: `Prop`-valued structure characterizing absorbing half-average integer
  sub-transition matrices `A` (`0 ≤ A i j`, row sums `≤ 2`, no nonempty closed subset with full
  row sum `2`).
* `IsHalfAvgSystem`: `Prop`-valued structure bundling `IsHalfAvgAbsorbing A` with a nonnegative
  RHS `b` satisfying `∑ j, A i j + b i ≤ 2`.
* `halfAvgMMatrix`, `halfAvgMMatrixQ`, `halfAvgSystemTable`, `halfAvgSystemMatrix`,
  `halfAvgBareissSol`, `bareissLimbs`.
* `bareissMatrix_prefix_bounds`: stage-`k` pivot positivity, off-diagonal nonpositivity, RHS
  nonnegativity, and `2 ^ r` entry magnitude bounds (`BareissPrefixBounds`).
* `bareissElimCols_halfAvgSystemTable`: identification of `bareissElimCols` with the exact
  Bareiss prefix matrix (`BareissElimColsSpec`).
* `mmatrix_bareiss_nopivot_bound`: unified no-pivot M-matrix Bareiss theorem (`BareissNoPivotSpec`)
  giving stage-wise sign/magnitude invariants, `1 ≤ det (2I - A) ≤ 2 ^ r`, and exactness of the
  rational solution `halfAvgBareissSol A b ∈ [0, 1]^r`.
* `mmatrix_bareiss_multiword_digits`: half-word limb representation bridge to
  `Cslib.WordRAM.Multiword`.

## Implementation notes

* Multi-conjunct predicates (`IsHalfAvgAbsorbing`, `IsHalfAvgSystem`, `BareissPrefixBounds`,
  `BareissElimColsSpec`, `BareissStageBounds`, `BareissNoPivotSpec`) are expressed as `Prop`-valued
  structures with named fields rather than nested conjunctions or `let`-bound theorem statements.
* `halfAvgMMatrixQ_mulVec_apply` and `halfAvgSystemMatrix` entry lemmas serve as normal forms to
  keep matrix-vector and submatrix proofs concise across this module and its consumers.
* The stage-`k` Bareiss bounds proof is factored into explicit Cramer formulas for pivoted rows
  and Schur-complement determinant formulas for non-pivoted rows.

## References

* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986].
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*][CLRS2009].
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset Matrix
open scoped BigOperators Matrix

/-! ## Absorbing half-average M-matrices and basic normal forms -/

/-- A square integer matrix `A` of order `r` represents an absorbing half-average Markov
sub-transition system: nonnegative entries, row sums at most `2`, and no nonempty closed subset
with full row sum `2`. -/
structure IsHalfAvgAbsorbing {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : Prop where
  /-- Every entry of `A` is nonnegative. -/
  nonneg : ∀ i j, 0 ≤ A i j
  /-- Every row sum of `A` is at most `2`. -/
  rowSum_le : ∀ i, ∑ j : Fin r, A i j ≤ 2
  /-- No nonempty subset `S` has full internal row sum `2` at every vertex of `S`. -/
  absorbing : ∀ S : Finset (Fin r), S.Nonempty → ∃ i ∈ S, ∑ j ∈ S, A i j < 2

/-- An absorbing half-average system `(A, b)` suitable for no-pivot M-matrix Bareiss elimination:
`A` is absorbing half-average, `b` is nonnegative, and each row satisfies
`∑ j, A i j + b i ≤ 2`. -/
structure IsHalfAvgSystem {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (b : Fin r → ℤ) : Prop where
  /-- The transition matrix `A` is absorbing half-average. -/
  absorbing : IsHalfAvgAbsorbing A
  /-- Every RHS entry is nonnegative. -/
  rhs_nonneg : ∀ i, 0 ≤ b i
  /-- Combined matrix row sum and RHS entry are at most `2`. -/
  rowSum_add_rhs_le : ∀ i, ∑ j : Fin r, A i j + b i ≤ 2

/-- The integer M-matrix `2I - A` associated with an absorbing half-average system `A`. -/
@[expose] def halfAvgMMatrix {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  (2 : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ) - A

/-- Rational cast of `halfAvgMMatrix A`. -/
@[expose] def halfAvgMMatrixQ {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℚ :=
  (halfAvgMMatrix A).map (Int.cast : ℤ → ℚ)

/-- Row-major integer table `[2I - A | b]` of size `r × (r + 1)` passed to Bareiss–Jordan
elimination. -/
@[expose] def halfAvgSystemTable {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (b : Fin r → ℤ) :
    Cslib.LinearAlgebra.IntTable :=
  Cslib.RowTable.tabulate r (r + 1) fun i j =>
    if hi : i < r then
      if hj : j < r then
        halfAvgMMatrix A ⟨i, hi⟩ ⟨j, hj⟩
      else
        b ⟨i, hi⟩
    else 0

/-- Augmented `r × (r + 1)` integer matrix `[2I - A | b]` for an absorbing half-average system. -/
@[expose] def halfAvgSystemMatrix {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (b : Fin r → ℤ) :
    Matrix (Fin r) (Fin (r + 1)) ℤ :=
  Matrix.of fun i j =>
    if hj : j.val < r then halfAvgMMatrix A i ⟨j.val, hj⟩ else b i

/-- Rational solution vector read off from the final Bareiss–Jordan state on `[2I - A | b]`. -/
@[expose] def halfAvgBareissSol {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (b : Fin r → ℤ)
    (i : Fin r) : ℚ :=
  let st := Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) r
  (st.table.entry i.val r : ℚ) / (st.pivotDet : ℚ)

/-- Number of half-word limbs of radix `2 ^ (w / 2)` needed to hold any signed integer bounded in
magnitude by `2 ^ r` (including sign/offset headroom `r + 2` bits). -/
@[expose] def bareissLimbs (r w : ℕ) : ℕ :=
  if w / 2 = 0 then r + 2 else (r + 2 + (w / 2 - 1)) / (w / 2)

/-- `bareissLimbs r w` is always at least `1`. -/
theorem bareissLimbs_pos (r w : ℕ) : 1 ≤ bareissLimbs r w := by
  unfold bareissLimbs
  split_ifs with h
  · omega
  · exact Nat.div_pos (by omega) (by omega)

/-- When the word width satisfies `2 * (r + 2) ≤ w`, a single half-word limb suffices. -/
theorem bareissLimbs_eq_one_of_le {r w : ℕ} (hw : 2 * (r + 2) ≤ w) :
    bareissLimbs r w = 1 := by
  unfold bareissLimbs
  have hhalf : r + 2 ≤ w / 2 := by omega
  have hne : w / 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

private theorem two_pow_le_radix_pow_bareissLimbs {r w : ℕ} (hw : 2 ≤ w) :
    2 ^ (r + 2) ≤ (Cslib.WordRAM.Multiword.radix w) ^ bareissLimbs r w := by
  rw [Cslib.WordRAM.Multiword.radix, ← pow_mul]
  refine Nat.pow_le_pow_right (by decide) ?_
  unfold bareissLimbs
  have hpos : 0 < w / 2 := by omega
  have hne : w / 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hmod := Nat.div_add_mod (r + 2 + (w / 2 - 1)) (w / 2)
  have hlt := Nat.mod_lt (r + 2 + (w / 2 - 1)) hpos
  omega

section HalfAvgNormalForms

variable {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (b : Fin r → ℤ)

/-- Entrywise expansion of `halfAvgMMatrix A = 2I - A`. -/
private theorem halfAvgMMatrix_apply (i j : Fin r) :
    halfAvgMMatrix A i j = (if i = j then (2 : ℤ) else 0) - A i j := by
  simp only [halfAvgMMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]

/-- Off-diagonal entry of `halfAvgMMatrix A = 2I - A` is `-A i j`. -/
theorem halfAvgMMatrix_apply_ne {i j : Fin r} (hij : i ≠ j) :
    halfAvgMMatrix A i j = -A i j := by
  rw [halfAvgMMatrix_apply, ite_eq_right hij, zero_sub]

/-- Entrywise expansion of `halfAvgMMatrixQ A`. -/
private theorem halfAvgMMatrixQ_apply (i j : Fin r) :
    halfAvgMMatrixQ A i j = (if i = j then (2 : ℚ) else 0) - (A i j : ℚ) := by
  rw [halfAvgMMatrixQ, Matrix.map_apply, halfAvgMMatrix_apply]
  split_ifs <;> push_cast <;> rfl

/-- Coordinate expansion of `halfAvgMMatrixQ A *ᵥ x`. -/
theorem halfAvgMMatrixQ_mulVec_apply (x : Fin r → ℚ) (i : Fin r) :
    (halfAvgMMatrixQ A *ᵥ x) i = 2 * x i - ∑ j : Fin r, (A i j : ℚ) * x j := by
  simp only [mulVec, dotProduct, halfAvgMMatrixQ_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  simp

/-- Action of `halfAvgMMatrixQ A` on the all-ones vector. -/
private theorem halfAvgMMatrixQ_mulVec_ones (i : Fin r) :
    (halfAvgMMatrixQ A *ᵥ fun _ => (1 : ℚ)) i = 2 - ∑ j : Fin r, (A i j : ℚ) := by
  rw [halfAvgMMatrixQ_mulVec_apply]
  simp

/-- Rational cast of the integer determinant of `halfAvgMMatrix A`. -/
private theorem cast_det_halfAvgMMatrix :
    ((halfAvgMMatrix A).det : ℚ) = (halfAvgMMatrixQ A).det :=
  RingHom.map_det (Int.castRingHom ℚ) (halfAvgMMatrix A)

/-- Entrywise agreement between `halfAvgSystemTable A b` and `halfAvgSystemMatrix A b`. -/
theorem halfAvgSystemTable_entry (i : Fin r) (j : Fin (r + 1)) :
    (halfAvgSystemTable A b).entry i.val j.val = halfAvgSystemMatrix A b i j := by
  rw [halfAvgSystemTable, Cslib.RowTable.entry_tabulate_of_lt _ i.isLt j.isLt,
    dite_eq_left i.isLt]
  rfl

private theorem halfAvgSystemMatrix_apply_lt (i : Fin r) {j : Fin (r + 1)} (hj : j.val < r) :
    halfAvgSystemMatrix A b i j = halfAvgMMatrix A i ⟨j.val, hj⟩ := by
  simp [halfAvgSystemMatrix, hj]

private theorem halfAvgSystemMatrix_apply_castLE {k : ℕ} (hk : k ≤ r) (i : Fin r) (s : Fin k) :
    halfAvgSystemMatrix A b i (Fin.castLE (Nat.le_trans hk (Nat.le_succ r)) s) =
      halfAvgMMatrix A i (Fin.castLE hk s) := by
  have hlt : (Fin.castLE (Nat.le_trans hk (Nat.le_succ r)) s).val < r :=
    Nat.lt_of_lt_of_le s.isLt hk
  rw [halfAvgSystemMatrix_apply_lt A b i hlt]
  rfl

end HalfAvgNormalForms

/-! ## M-matrix inverse positivity and determinant bounds for `IsHalfAvgAbsorbing` -/

namespace IsHalfAvgAbsorbing

section Properties

variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}

/-- Principal submatrices of an absorbing half-average matrix remain absorbing half-average. -/
private theorem submatrix_of_injective (hA : IsHalfAvgAbsorbing A) {k : ℕ} {f : Fin k → Fin r}
    (hf : Function.Injective f) :
    IsHalfAvgAbsorbing (A.submatrix f f) where
  nonneg i j := hA.nonneg (f i) (f j)
  rowSum_le i := by
    calc ∑ j : Fin k, A (f i) (f j)
        = ∑ x ∈ Finset.univ.image f, A (f i) x :=
          (Finset.sum_image fun a _ b _ hab => hf hab).symm
      _ ≤ ∑ x : Fin r, A (f i) x :=
          Finset.sum_le_univ_sum_of_nonneg fun x => hA.nonneg (f i) x
      _ ≤ 2 := hA.rowSum_le (f i)
  absorbing S hS := by
    obtain ⟨y, hy, hlt⟩ := hA.absorbing (S.image f) (hS.image f)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨i, hi, ?_⟩
    simpa only [Matrix.submatrix_apply,
      Finset.sum_image (f := fun x => A (f i) x) (fun a _ b _ hab => hf hab)] using hlt

/-- Inverse-positivity (M-matrix maximum principle): if `(2I - A) x ≥ 0` entrywise, then `x ≥ 0`. -/
theorem nonneg_of_mulVec_nonneg (hA : IsHalfAvgAbsorbing A) {x : Fin r → ℚ}
    (hx : ∀ i, 0 ≤ (halfAvgMMatrixQ A *ᵥ x) i) : ∀ i, 0 ≤ x i := by
  by_contra hnot
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  -- Isolate the nonempty minimizer set `S = argmin x` with negative minimum `m < 0`.
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let m : ℚ := Finset.univ.inf' hne x
  have hm_neg : m < 0 := lt_of_le_of_lt (Finset.inf'_le x (Finset.mem_univ i₀)) hi₀
  have hge_m : ∀ j, m ≤ x j := fun j => Finset.inf'_le x (Finset.mem_univ j)
  let S : Finset (Fin r) := Finset.univ.filter fun i => x i = m
  have hSne : S.Nonempty := by
    obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_inf' hne x
    exact ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁.symm⟩⟩
  -- By absorption, pick `i ∈ S` with internal row sum `< 2` and compare row `i` against `2m`.
  obtain ⟨i, hiS, hsumS⟩ := hA.absorbing S hSne
  have hxi : x i = m := (Finset.mem_filter.mp hiS).2
  have hge_row : 0 ≤ 2 * m - ∑ j : Fin r, (A i j : ℚ) * x j := by
    rw [← hxi, ← halfAvgMMatrixQ_mulVec_apply]
    exact hx i
  have hA_nonneg : ∀ j, (0 : ℚ) ≤ (A i j : ℚ) := fun j => by exact_mod_cast hA.nonneg i j
  have hA_sum : ∑ j : Fin r, (A i j : ℚ) ≤ 2 := by exact_mod_cast hA.rowSum_le i
  have hA_sumS : ∑ j ∈ S, (A i j : ℚ) < 2 := by exact_mod_cast hsumS
  have hsplit : ∑ j : Fin r, (A i j : ℚ) * x j =
      ∑ j ∈ S, (A i j : ℚ) * m + ∑ j ∈ Sᶜ, (A i j : ℚ) * x j := by
    rw [← Finset.sum_add_sum_compl S (f := fun j => (A i j : ℚ) * x j)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]
  have hlt_2m : 2 * m < ∑ j : Fin r, (A i j : ℚ) * x j := by
    rw [hsplit]
    by_cases hcompl : ∃ j ∈ Sᶜ, 0 < (A i j : ℚ)
    · obtain ⟨j₀, hj₀, hpos⟩ := hcompl
      have hxj₀ : m < x j₀ := by
        have hne_m : x j₀ ≠ m := fun heq =>
          (Finset.mem_compl.mp hj₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        exact lt_of_le_of_ne (hge_m j₀) hne_m.symm
      have hstrict : ∑ j ∈ Sᶜ, (A i j : ℚ) * m < ∑ j ∈ Sᶜ, (A i j : ℚ) * x j :=
        Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hge_m j) (hA_nonneg j))
          ⟨j₀, hj₀, mul_lt_mul_of_pos_left hxj₀ hpos⟩
      have htot : ∑ j ∈ S, (A i j : ℚ) * m + ∑ j ∈ Sᶜ, (A i j : ℚ) * m =
          (∑ j : Fin r, (A i j : ℚ)) * m := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, Finset.sum_add_sum_compl]
      have h2m : 2 * m ≤ (∑ j : Fin r, (A i j : ℚ)) * m :=
        mul_le_mul_of_nonpos_right hA_sum hm_neg.le
      linarith
    · push Not at hcompl
      have hzero : ∑ j ∈ Sᶜ, (A i j : ℚ) * x j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have h0 : (A i j : ℚ) = 0 := le_antisymm (hcompl j hj) (hA_nonneg j)
        simp [h0]
      rw [hzero, add_zero, ← Finset.sum_mul]
      exact mul_lt_mul_of_neg_right hA_sumS hm_neg
  linarith

/-- Every absorbing half-average M-matrix `2I - A` is nonsingular over `ℚ`. -/
theorem det_ne_zero_rat (hA : IsHalfAvgAbsorbing A) : (halfAvgMMatrixQ A).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx0, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos : ∀ i, 0 ≤ x i := hA.nonneg_of_mulVec_nonneg fun i => by simp [hMx]
  have hneg : ∀ i, 0 ≤ (-x) i := hA.nonneg_of_mulVec_nonneg fun i => by
    simp [Matrix.mulVec_neg, hMx]
  apply hx0
  funext i
  change x i = 0
  have h1 := hpos i
  have h2 : 0 ≤ -x i := hneg i
  linarith

/-- The inverse `(2I - A)⁻¹` has nonnegative entries over `ℚ`. -/
theorem inv_apply_nonneg (hA : IsHalfAvgAbsorbing A) (i j : Fin r) :
    0 ≤ (halfAvgMMatrixQ A)⁻¹ i j := by
  have hdet := hA.det_ne_zero_rat
  have hcol : ∀ k, (halfAvgMMatrixQ A *ᵥ fun t => (halfAvgMMatrixQ A)⁻¹ t j) k =
      if k = j then 1 else 0 := by
    intro k
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv (halfAvgMMatrixQ A)
      (isUnit_iff_ne_zero.mpr hdet)) k) j
    simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply] using hmul
  have hnn : ∀ k, 0 ≤ (halfAvgMMatrixQ A *ᵥ fun t => (halfAvgMMatrixQ A)⁻¹ t j) k := by
    intro k
    rw [hcol k]
    split_ifs <;> norm_num
  exact hA.nonneg_of_mulVec_nonneg hnn i

/-- Solutions to `(2I - A) x = y` with `0 ≤ y ≤ (2I - A) 1` lie in `[0, 1]^r`. -/
theorem inv_mulVec_mem_Icc (hA : IsHalfAvgAbsorbing A) {y : Fin r → ℚ}
    (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 2 - ∑ j : Fin r, (A i j : ℚ)) :
    ∀ i, 0 ≤ ((halfAvgMMatrixQ A)⁻¹ *ᵥ y) i ∧ ((halfAvgMMatrixQ A)⁻¹ *ᵥ y) i ≤ 1 := by
  have hdet := hA.det_ne_zero_rat
  have hMy : halfAvgMMatrixQ A *ᵥ ((halfAvgMMatrixQ A)⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hlow : ∀ i, 0 ≤ ((halfAvgMMatrixQ A)⁻¹ *ᵥ y) i :=
    hA.nonneg_of_mulVec_nonneg fun i => by
      rw [hMy]
      exact hy0 i
  have hhi : ∀ i, 0 ≤ (((fun _ : Fin r => (1 : ℚ)) - (halfAvgMMatrixQ A)⁻¹ *ᵥ y) i) :=
    hA.nonneg_of_mulVec_nonneg fun i => by
      rw [Matrix.mulVec_sub, Pi.sub_apply, hMy, halfAvgMMatrixQ_mulVec_ones]
      linarith [hy1 i]
  intro i
  have hi' := hhi i
  simp only [Pi.sub_apply] at hi'
  exact ⟨hlow i, by linarith⟩

end Properties

private def finSumUnitEquiv (k : ℕ) : Fin k ⊕ Unit ≃ Fin (k + 1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last k
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv := by
    rintro (i | ⟨⟩)
    · simp
    · simp
  right_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i

private theorem det_border_halfAvg {k : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hA : IsHalfAvgAbsorbing A) :
    (halfAvgMMatrixQ A).det =
      (halfAvgMMatrixQ (A.submatrix Fin.castSucc Fin.castSucc)).det *
        ((2 - (A (Fin.last k) (Fin.last k) : ℚ)) -
          (fun j : Fin k => (A (Fin.last k) j.castSucc : ℚ)) ⬝ᵥ
            ((halfAvgMMatrixQ (A.submatrix Fin.castSucc Fin.castSucc))⁻¹ *ᵥ
              fun i : Fin k => (A i.castSucc (Fin.last k) : ℚ))) := by
  let A₀ := A.submatrix Fin.castSucc Fin.castSucc
  have hA₀ : IsHalfAvgAbsorbing A₀ := hA.submatrix_of_injective (Fin.castSucc_injective k)
  let e := finSumUnitEquiv k
  have hre : (halfAvgMMatrixQ A).submatrix e e =
      Matrix.border (halfAvgMMatrixQ A₀)
        (fun i : Fin k => -(A i.castSucc (Fin.last k) : ℚ))
        (fun j : Fin k => -(A (Fin.last k) j.castSucc : ℚ))
        (2 - (A (Fin.last k) (Fin.last k) : ℚ)) := by
    ext i j
    rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
    · simp [e, finSumUnitEquiv, Matrix.border, halfAvgMMatrixQ_apply, A₀]
    · have hne : (Fin.castSucc i : Fin (k + 1)) ≠ Fin.last k := Fin.castSucc_ne_last i
      simp [e, finSumUnitEquiv, Matrix.border, halfAvgMMatrixQ_apply, hne]
    · have hne : Fin.last k ≠ (Fin.castSucc j : Fin (k + 1)) := (Fin.castSucc_ne_last j).symm
      simp [e, finSumUnitEquiv, Matrix.border, halfAvgMMatrixQ_apply, hne]
    · simp [e, finSumUnitEquiv, Matrix.border, halfAvgMMatrixQ_apply]
  have hdet_eq : (halfAvgMMatrixQ A).det = ((halfAvgMMatrixQ A).submatrix e e).det :=
    (Matrix.det_submatrix_equiv_self e (halfAvgMMatrixQ A)).symm
  rw [hdet_eq, hre, Matrix.det_border hA₀.det_ne_zero_rat]
  congr 1
  have hneg : (fun j : Fin k => -(A (Fin.last k) j.castSucc : ℚ)) ⬝ᵥ
      ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun i : Fin k => -(A i.castSucc (Fin.last k) : ℚ)) =
      (fun j : Fin k => (A (Fin.last k) j.castSucc : ℚ)) ⬝ᵥ
      ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun i : Fin k => (A i.castSucc (Fin.last k) : ℚ)) := by
    change (-(fun j : Fin k => (A (Fin.last k) j.castSucc : ℚ))) ⬝ᵥ
      ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ -(fun i : Fin k => (A i.castSucc (Fin.last k) : ℚ))) = _
    rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  rw [hneg]

/-- Every absorbing half-average M-matrix `2I - A` satisfies `1 ≤ det (2I - A) ≤ 2 ^ r`. -/
private theorem det_pos_and_le {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsHalfAvgAbsorbing A) :
    1 ≤ (halfAvgMMatrix A).det ∧ (halfAvgMMatrix A).det ≤ (2 : ℤ) ^ r := by
  induction r with
  | zero =>
    simp [halfAvgMMatrix]
  | succ k ih =>
    -- Apply the Schur-complement border formula on the leading `k × k` principal submatrix `A₀`.
    let A₀ := A.submatrix Fin.castSucc Fin.castSucc
    have hA₀ : IsHalfAvgAbsorbing A₀ := hA.submatrix_of_injective (Fin.castSucc_injective k)
    obtain ⟨hpos₀, hle₀⟩ := ih hA₀
    have hdetQ := det_border_halfAvg hA
    let u : Fin k → ℚ := fun i => (A i.castSucc (Fin.last k) : ℚ)
    let c : Fin k → ℚ := fun j => (A (Fin.last k) j.castSucc : ℚ)
    have hu0 : ∀ i, 0 ≤ u i := fun i => by
      dsimp only [u]
      exact_mod_cast hA.nonneg i.castSucc (Fin.last k)
    have hu1 : ∀ i, u i ≤ 2 - ∑ j : Fin k, (A₀ i j : ℚ) := fun i => by
      have htot : ∑ j : Fin (k + 1), A i.castSucc j ≤ 2 := hA.rowSum_le i.castSucc
      rw [Fin.sum_univ_castSucc] at htot
      have htotQ : (∑ j : Fin k, (A i.castSucc j.castSucc : ℚ)) +
          (A i.castSucc (Fin.last k) : ℚ) ≤ 2 := by exact_mod_cast htot
      simpa [u, A₀] using (sub_le_sub_right htotQ (∑ j : Fin k, (A i.castSucc j.castSucc : ℚ)))
    have hsol := hA₀.inv_mulVec_mem_Icc hu0 hu1
    -- Bound the scalar Schur complement `s ∈ (0, 2]`.
    set s : ℚ := (2 - (A (Fin.last k) (Fin.last k) : ℚ)) - c ⬝ᵥ ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ u)
    have hc_nonneg : ∀ j, 0 ≤ c j := fun j => by
      dsimp only [c]
      exact_mod_cast hA.nonneg (Fin.last k) j.castSucc
    have hdot_nonneg : 0 ≤ c ⬝ᵥ ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ u) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hc_nonneg j) (hsol j).1
    have hdot_le : c ⬝ᵥ ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ u) ≤ ∑ j : Fin k, c j := by
      refine Finset.sum_le_sum fun j _ => ?_
      calc c j * ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ u) j ≤ c j * 1 :=
            mul_le_mul_of_nonneg_left (hsol j).2 (hc_nonneg j)
        _ = c j := mul_one _
    have hlast_sum : ∑ j : Fin k, c j + (A (Fin.last k) (Fin.last k) : ℚ) ≤ 2 := by
      have htot := hA.rowSum_le (Fin.last k)
      rw [Fin.sum_univ_castSucc] at htot
      have htotQ : (∑ j : Fin k, (A (Fin.last k) j.castSucc : ℚ)) +
          (A (Fin.last k) (Fin.last k) : ℚ) ≤ 2 := by exact_mod_cast htot
      simpa [c] using htotQ
    have hs_nonneg : 0 ≤ s := by
      dsimp only [s]
      linarith
    have hs_le : s ≤ 2 := by
      have hdiag0 : (0 : ℚ) ≤ (A (Fin.last k) (Fin.last k) : ℚ) := by
        exact_mod_cast hA.nonneg (Fin.last k) (Fin.last k)
      dsimp only [s]
      linarith
    have hs_ne : s ≠ 0 := by
      intro hs0
      have hdet0 : (halfAvgMMatrixQ A).det = 0 := by rw [hdetQ, hs0, mul_zero]
      exact hA.det_ne_zero_rat hdet0
    have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg hs_ne.symm
    -- Lift the rational determinant bounds back to `ℤ`.
    have hcast := cast_det_halfAvgMMatrix A
    have hcast₀ := cast_det_halfAvgMMatrix A₀
    have hdetQ_pos : (0 : ℚ) < ((halfAvgMMatrix A).det : ℚ) := by
      rw [hcast, hdetQ, ← hcast₀]
      have h0 : (0 : ℚ) < ((halfAvgMMatrix A₀).det : ℚ) := by exact_mod_cast hpos₀
      exact mul_pos h0 hs_pos
    have hdetQ_le : ((halfAvgMMatrix A).det : ℚ) ≤ ((2 : ℤ) ^ (k + 1) : ℚ) := by
      rw [hcast, hdetQ, ← hcast₀]
      have hle₀Q : ((halfAvgMMatrix A₀).det : ℚ) ≤ ((2 : ℤ) ^ k : ℚ) := by exact_mod_cast hle₀
      calc ((halfAvgMMatrix A₀).det : ℚ) * s
          ≤ ((2 : ℤ) ^ k : ℚ) * 2 := mul_le_mul hle₀Q hs_le hs_nonneg (by positivity)
        _ = ((2 : ℤ) ^ (k + 1) : ℚ) := by
            push_cast
            ring
    have hdetZ_pos : (0 : ℤ) < (halfAvgMMatrix A).det := by exact_mod_cast hdetQ_pos
    have hdetZ_le : (halfAvgMMatrix A).det ≤ (2 : ℤ) ^ (k + 1) := by exact_mod_cast hdetQ_le
    exact ⟨by omega, hdetZ_le⟩

end IsHalfAvgAbsorbing

/-! ## Stage-by-stage no-pivot Bareiss–Jordan bounds for `[2I - A | b]` -/

/-- Stage-`k` sign, pivot-positivity, and `2 ^ r` magnitude invariants for the prefix Bareiss
matrix `Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk) (Fin.castLE _)`. -/
structure BareissPrefixBounds {r k : ℕ} (hk : k ≤ r) (A : Matrix (Fin r) (Fin r) ℤ)
    (b : Fin r → ℤ) : Prop where
  /-- Leading `k × k` pivot determinant is at least `1`. -/
  pivotDet_pos :
    1 ≤ Matrix.pivotDet (halfAvgSystemMatrix A b)
      (Fin.castLE hk) (Fin.castLE (Nat.le_trans hk (Nat.le_succ r)))
  /-- Leading `k × k` pivot determinant is at most `2 ^ k`. -/
  pivotDet_le :
    Matrix.pivotDet (halfAvgSystemMatrix A b)
      (Fin.castLE hk) (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) ≤ (2 : ℤ) ^ k
  /-- Every unpivoted diagonal entry `i ≥ k` is strictly positive (`≥ 1`). -/
  diag_pos : ∀ i : Fin r, k ≤ i.val →
    1 ≤ Matrix.bareissMatrix (halfAvgSystemMatrix A b)
      (Fin.castLE hk) (Fin.castLE (Nat.le_trans hk (Nat.le_succ r)))
      i ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  /-- Every off-diagonal matrix entry is nonpositive (`≤ 0`). -/
  offDiag_nonpos : ∀ i j : Fin r, i ≠ j →
    Matrix.bareissMatrix (halfAvgSystemMatrix A b)
      (Fin.castLE hk) (Fin.castLE (Nat.le_trans hk (Nat.le_succ r)))
      i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ≤ 0
  /-- Every RHS entry is nonnegative. -/
  rhs_nonneg : ∀ i : Fin r,
    0 ≤ Matrix.bareissMatrix (halfAvgSystemMatrix A b)
      (Fin.castLE hk) (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i (Fin.last r)
  /-- Every entry of the stage-`k` Bareiss table has magnitude at most `2 ^ r`. -/
  abs_le : ∀ (i : Fin r) (j : Fin (r + 1)),
    |Matrix.bareissMatrix (halfAvgSystemMatrix A b)
      (Fin.castLE hk) (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i j| ≤ (2 : ℤ) ^ r

/-- Identification of a `BareissState` with stage `k` of prefix Bareiss elimination on
`halfAvgSystemMatrix A b`. -/
structure BareissElimColsSpec {r k : ℕ} (hk : k ≤ r) (A : Matrix (Fin r) (Fin r) ℤ)
    (b : Fin r → ℤ) (st : Cslib.LinearAlgebra.BareissState) : Prop where
  /-- Table row count is `r`. -/
  numRows_eq : st.table.numRows = r
  /-- Table column count is `r + 1`. -/
  numCols_eq : st.table.numCols = r + 1
  /-- Pivoted rows are `0, 1, ..., k - 1` (no row swaps). -/
  pivotRows_eq : st.pivotRows = List.range k
  /-- Pivoted columns are `0, 1, ..., k - 1`. -/
  pivotCols_eq : st.pivotCols = List.range k
  /-- Running pivot determinant matches the `k × k` leading principal minor. -/
  pivotDet_eq : st.pivotDet = Matrix.pivotDet (halfAvgSystemMatrix A b)
    (Fin.castLE hk) (Fin.castLE (Nat.le_trans hk (Nat.le_succ r)))
  /-- Every table cell matches the corresponding `Matrix.bareissMatrix` determinant. -/
  entry_eq : ∀ (i : Fin r) (j : Fin (r + 1)),
    st.table.entry i.val j.val = Matrix.bareissMatrix (halfAvgSystemMatrix A b)
      (Fin.castLE hk) (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i j

/-- Stage-`k` invariants of `Cslib.LinearAlgebra.bareissElimCols` on an absorbing half-average
system of order `r`. -/
structure BareissStageBounds (r k : ℕ) (st : Cslib.LinearAlgebra.BareissState) : Prop where
  /-- Pivoted rows are `0, 1, ..., k - 1`. -/
  pivotRows_eq : st.pivotRows = List.range k
  /-- Pivoted columns are `0, 1, ..., k - 1`. -/
  pivotCols_eq : st.pivotCols = List.range k
  /-- Running pivot determinant is at least `1`. -/
  pivotDet_pos : 1 ≤ st.pivotDet
  /-- Running pivot determinant is at most `2 ^ k`. -/
  pivotDet_le : st.pivotDet ≤ (2 : ℤ) ^ k
  /-- Every remaining diagonal entry `i ≥ k` is at least `1`. -/
  diag_pos : ∀ i : Fin r, k ≤ i.val → 1 ≤ st.table.entry i.val i.val
  /-- Every off-diagonal matrix entry is nonpositive. -/
  offDiag_nonpos : ∀ i j : Fin r, i ≠ j → st.table.entry i.val j.val ≤ 0
  /-- Every RHS entry is nonnegative. -/
  rhs_nonneg : ∀ i : Fin r, 0 ≤ st.table.entry i.val r
  /-- Every entry of the table has absolute value at most `2 ^ r`. -/
  abs_le : ∀ (i : Fin r) (j : Fin (r + 1)), |st.table.entry i.val j.val| ≤ (2 : ℤ) ^ r

/-- Full specification of no-pivot M-matrix Bareiss–Jordan elimination on `[2I - A | b]`. -/
structure BareissNoPivotSpec {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (b : Fin r → ℤ) : Prop where
  /-- Stage-wise no-pivot sign and `2 ^ r` magnitude bounds for every `k ≤ r`. -/
  stage : ∀ k, k ≤ r →
    BareissStageBounds r k (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) k)
  /-- Full determinant is strictly positive (`≥ 1`). -/
  det_pos : 1 ≤ (halfAvgMMatrix A).det
  /-- Full determinant is at most `2 ^ r`. -/
  det_le : (halfAvgMMatrix A).det ≤ (2 : ℤ) ^ r
  /-- Final pivot determinant equals `det (2I - A)`. -/
  final_pivotDet_eq :
    (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) r).pivotDet =
      (halfAvgMMatrix A).det
  /-- The rational vector `halfAvgBareissSol A b` solves `(2I - A) x = b`. -/
  mulVec_sol : halfAvgMMatrixQ A *ᵥ halfAvgBareissSol A b = fun i => (b i : ℚ)
  /-- Every coordinate of `halfAvgBareissSol A b` lies in `[0, 1]`. -/
  sol_mem_Icc : ∀ i : Fin r, 0 ≤ halfAvgBareissSol A b i ∧ halfAvgBareissSol A b i ≤ 1

section PrefixBareissHelpers

private theorem snoc_prefixFin {r k : ℕ} (hk : k < r) :
    Fin.snoc (Fin.castLE (Nat.le_of_lt hk)) (⟨k, hk⟩ : Fin r) =
      Fin.castLE (Nat.succ_le_of_lt hk) := by
  ext a
  refine Fin.lastCases ?_ (fun b => ?_) a
  · simp
  · simp

private theorem det_snoc_border_eq {k : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin k) (Fin k) K) (col row : Fin k → K) (d : K) :
    (Matrix.of fun (i j : Fin (k + 1)) =>
      Fin.lastCases (Fin.lastCases d row j)
        (fun a => Fin.lastCases (col a) (fun b => M a b) j) i).det =
      (Matrix.border M col row d).det := by
  let e := IsHalfAvgAbsorbing.finSumUnitEquiv k
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext i j
  rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩ <;>
    simp [e, IsHalfAvgAbsorbing.finSumUnitEquiv, Matrix.border]

private theorem cramer_updateCol_rat {k : ℕ} (M : Matrix (Fin k) (Fin k) ℚ)
    (hM : M.det ≠ 0) (v : Fin k → ℚ) (a : Fin k) :
    (M.updateCol a v).det = M.det * (M⁻¹ *ᵥ v) a := by
  rw [← Matrix.cramer_apply, ← Matrix.det_smul_inv_mulVec_eq_cramer M v
    (isUnit_iff_ne_zero.mpr hM)]
  rfl

variable {r k : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {b : Fin r → ℤ}

private theorem prefix_submatrix_eq (hk : k ≤ r) :
    (halfAvgSystemMatrix A b).submatrix (Fin.castLE hk)
        (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) =
      halfAvgMMatrix (A.submatrix (Fin.castLE hk) (Fin.castLE hk)) := by
  ext a b'
  rw [Matrix.submatrix_apply, halfAvgSystemMatrix_apply_castLE A b hk,
    halfAvgMMatrix_apply, halfAvgMMatrix_apply]
  simp [Fin.ext_iff]

private theorem castLE_ne_of_ge (hk : k ≤ r) {i : Fin r} (hi : k ≤ i.val) (a : Fin k) :
    Fin.castLE hk a ≠ i := by
  intro ha
  have : a.val = i.val := by simpa using congrArg Fin.val ha
  omega

private theorem notMem_image_castLE (hk : k ≤ r) {j : Fin r} (hj : k ≤ j.val) :
    j ∉ Finset.univ.image (Fin.castLE hk) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro a ha
  exact castLE_ne_of_ge hk hj a ha

private theorem prefix_inv_mulVec_col_mem_Icc (hk : k ≤ r) (hA : IsHalfAvgAbsorbing A)
    {j : Fin r} (hj : k ≤ j.val) :
    ∀ a : Fin k,
      0 ≤ ((halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk)))⁻¹ *ᵥ
            fun t : Fin k => (A (Fin.castLE hk t) j : ℚ)) a ∧
        ((halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk)))⁻¹ *ᵥ
            fun t : Fin k => (A (Fin.castLE hk t) j : ℚ)) a ≤ 1 := by
  let S : Fin k → Fin r := Fin.castLE hk
  have hS_inj : Function.Injective S := Fin.castLE_injective hk
  have hA₀ : IsHalfAvgAbsorbing (A.submatrix S S) := hA.submatrix_of_injective hS_inj
  refine hA₀.inv_mulVec_mem_Icc (fun t => by exact_mod_cast hA.nonneg (S t) j) fun t => ?_
  have hnotmem : j ∉ Finset.univ.image S := notMem_image_castLE hk hj
  have hsum_le : ∑ s : Fin k, A (S t) (S s) + A (S t) j ≤ 2 := by
    have h1 : ∑ s : Fin k, A (S t) (S s) = ∑ x ∈ Finset.univ.image S, A (S t) x :=
      (Finset.sum_image fun a _ b' _ hab => hS_inj hab).symm
    rw [h1, add_comm, ← Finset.sum_insert hnotmem]
    exact (Finset.sum_le_univ_sum_of_nonneg fun x => hA.nonneg (S t) x).trans (hA.rowSum_le (S t))
  have hsumQ : ∑ s : Fin k, (A.submatrix S S t s : ℚ) + (A (S t) j : ℚ) ≤ 2 := by
    simpa only [Matrix.submatrix_apply] using
      (show (∑ s : Fin k, (A (S t) (S s) : ℚ)) + (A (S t) j : ℚ) ≤ 2 by exact_mod_cast hsum_le)
  linarith

private theorem prefix_inv_mulVec_rhs_mem_Icc (hk : k ≤ r) (hA : IsHalfAvgAbsorbing A)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ∑ j : Fin r, A i j + b i ≤ 2) :
    ∀ a : Fin k,
      0 ≤ ((halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk)))⁻¹ *ᵥ
            fun t : Fin k => (b (Fin.castLE hk t) : ℚ)) a ∧
        ((halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk)))⁻¹ *ᵥ
            fun t : Fin k => (b (Fin.castLE hk t) : ℚ)) a ≤ 1 := by
  let S : Fin k → Fin r := Fin.castLE hk
  have hS_inj : Function.Injective S := Fin.castLE_injective hk
  have hA₀ : IsHalfAvgAbsorbing (A.submatrix S S) := hA.submatrix_of_injective hS_inj
  refine hA₀.inv_mulVec_mem_Icc (fun t => by exact_mod_cast hb0 (S t)) fun t => ?_
  have hsum_le : ∑ s : Fin k, A (S t) (S s) + b (S t) ≤ 2 := by
    have h1 : ∑ s : Fin k, A (S t) (S s) ≤ ∑ x : Fin r, A (S t) x := by
      rw [← Finset.sum_image (f := fun x => A (S t) x) (fun a _ b' _ hab => hS_inj hab)]
      exact Finset.sum_le_univ_sum_of_nonneg fun x => hA.nonneg (S t) x
    linarith [hb1 (S t)]
  have hsumQ : ∑ s : Fin k, (A.submatrix S S t s : ℚ) + (b (S t) : ℚ) ≤ 2 := by
    simpa only [Matrix.submatrix_apply] using
      (show (∑ s : Fin k, (A (S t) (S s) : ℚ)) + (b (S t) : ℚ) ≤ 2 by exact_mod_cast hsum_le)
  linarith

private theorem bareissMatrix_prefix_pivot_eq (hk : k ≤ r) (hA : IsHalfAvgAbsorbing A)
    (a : Fin k) (j : Fin (r + 1)) :
    ((Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk)
        (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) (Fin.castLE hk a) j : ℤ) : ℚ) =
      (halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk))).det *
        ((halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk)))⁻¹ *ᵥ
          fun t : Fin k => (halfAvgSystemMatrix A b (Fin.castLE hk t) j : ℚ)) a := by
  let M := halfAvgSystemMatrix A b
  let S : Fin k → Fin r := Fin.castLE hk
  let C : Fin k → Fin (r + 1) := Fin.castLE (Nat.le_trans hk (Nat.le_succ r))
  let A₀ := A.submatrix S S
  have hS_inj : Function.Injective S := Fin.castLE_injective hk
  have hA₀ : IsHalfAvgAbsorbing A₀ := hA.submatrix_of_injective hS_inj
  rw [Matrix.bareissMatrix_pivot M hS_inj C a j]
  change (Int.castRingHom ℚ) (M.submatrix S (Function.update C a j)).det = _
  rw [RingHom.map_det (Int.castRingHom ℚ)]
  have hupd : (Int.castRingHom ℚ).mapMatrix (M.submatrix S (Function.update C a j)) =
      (halfAvgMMatrixQ A₀).updateCol a (fun t : Fin k => (M (S t) j : ℚ)) := by
    ext t s
    by_cases hsa : s = a
    · subst hsa
      simp [RingHom.mapMatrix_apply, Matrix.submatrix_apply, Matrix.updateCol_self]
    · rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
        Function.update_of_ne hsa, Matrix.updateCol_ne hsa]
      dsimp only [M, C]
      rw [halfAvgSystemMatrix_apply_castLE A b hk, halfAvgMMatrix_apply, halfAvgMMatrixQ_apply]
      change (((if S t = S s then (2 : ℤ) else 0) - A (S t) (S s) : ℤ) : ℚ) = _
      simp [S, A₀, Fin.ext_iff]
  rw [hupd, cramer_updateCol_rat _ hA₀.det_ne_zero_rat]

private theorem bareissMatrix_prefix_pivot_col_eq (hk : k ≤ r) (hA : IsHalfAvgAbsorbing A)
    (a : Fin k) {j : Fin r} (hj : k ≤ j.val) :
    ((Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk)
        (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) (Fin.castLE hk a)
        ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : ℤ) : ℚ) =
      -((halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk))).det *
        ((halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk)))⁻¹ *ᵥ
          fun t : Fin k => (A (Fin.castLE hk t) j : ℚ)) a) := by
  rw [bareissMatrix_prefix_pivot_eq hk hA a ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩]
  have hcol : (fun t : Fin k =>
      (halfAvgSystemMatrix A b (Fin.castLE hk t) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : ℚ)) =
      -(fun t : Fin k => (A (Fin.castLE hk t) j : ℚ)) := by
    funext t
    have hne : Fin.castLE hk t ≠ j := castLE_ne_of_ge hk hj t
    simp [halfAvgSystemMatrix, j.isLt, halfAvgMMatrix_apply_ne A hne]
  rw [hcol, Matrix.mulVec_neg, Pi.neg_apply, mul_neg]

private theorem bareissMatrix_prefix_pivot_rhs_eq (hk : k ≤ r) (hA : IsHalfAvgAbsorbing A)
    (a : Fin k) :
    ((Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk)
        (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) (Fin.castLE hk a) (Fin.last r) : ℤ) : ℚ) =
      (halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk))).det *
        ((halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk)))⁻¹ *ᵥ
          fun t : Fin k => (b (Fin.castLE hk t) : ℚ)) a := by
  rw [bareissMatrix_prefix_pivot_eq hk hA a (Fin.last r)]
  have hcol : (fun t : Fin k => (halfAvgSystemMatrix A b (Fin.castLE hk t) (Fin.last r) : ℚ)) =
      fun t : Fin k => (b (Fin.castLE hk t) : ℚ) := by
    funext t
    simp [halfAvgSystemMatrix]
  rw [hcol]

private theorem bareissMatrix_prefix_nonPivot_eq (hk : k ≤ r) (hA : IsHalfAvgAbsorbing A)
    {i : Fin r} (hi : k ≤ i.val) (j : Fin (r + 1)) :
    ((Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk)
        (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i j : ℤ) : ℚ) =
      (halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk))).det *
        ((halfAvgSystemMatrix A b i j : ℚ) +
          (fun s : Fin k => (A i (Fin.castLE hk s) : ℚ)) ⬝ᵥ
            ((halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk)))⁻¹ *ᵥ
              fun t : Fin k => (halfAvgSystemMatrix A b (Fin.castLE hk t) j : ℚ))) := by
  let M := halfAvgSystemMatrix A b
  let S : Fin k → Fin r := Fin.castLE hk
  let C : Fin k → Fin (r + 1) := Fin.castLE (Nat.le_trans hk (Nat.le_succ r))
  let A₀ := A.submatrix S S
  have hA₀ : IsHalfAvgAbsorbing A₀ := hA.submatrix_of_injective (Fin.castLE_injective hk)
  rw [Matrix.bareissMatrix_nonPivot M C (castLE_ne_of_ge hk hi) j]
  change (Int.castRingHom ℚ) (M.submatrix (Fin.snoc S i) (Fin.snoc C j)).det = _
  rw [RingHom.map_det (Int.castRingHom ℚ)]
  have hmat : (Int.castRingHom ℚ).mapMatrix (M.submatrix (Fin.snoc S i) (Fin.snoc C j)) =
      Matrix.of fun (p q : Fin (k + 1)) =>
        Fin.lastCases
          (Fin.lastCases (M i j : ℚ) (fun s : Fin k => -(A i (S s) : ℚ)) q)
          (fun t : Fin k =>
            Fin.lastCases (M (S t) j : ℚ) (fun s : Fin k => halfAvgMMatrixQ A₀ t s) q) p := by
    ext p q
    refine Fin.lastCases ?_ (fun t => ?_) p <;> refine Fin.lastCases ?_ (fun s => ?_) q
    · simp [RingHom.mapMatrix_apply, Matrix.submatrix_apply]
    · have hne : i ≠ S s := (castLE_ne_of_ge hk hi s).symm
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, Fin.snoc_last,
        Fin.snoc_castSucc, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
      dsimp only [M, C]
      rw [halfAvgSystemMatrix_apply_castLE A b hk]
      change ((halfAvgMMatrix A i (S s) : ℤ) : ℚ) = -(A i (S s) : ℚ)
      rw [halfAvgMMatrix_apply_ne A hne, Int.cast_neg]
    · simp [RingHom.mapMatrix_apply, Matrix.submatrix_apply]
    · rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, Fin.snoc_castSucc,
        Fin.snoc_castSucc, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      dsimp only [M, C]
      rw [halfAvgSystemMatrix_apply_castLE A b hk, halfAvgMMatrix_apply, halfAvgMMatrixQ_apply]
      change (((if S t = S s then (2 : ℤ) else 0) - A (S t) (S s) : ℤ) : ℚ) = _
      simp [S, A₀, Fin.ext_iff]
  rw [hmat, det_snoc_border_eq, Matrix.det_border hA₀.det_ne_zero_rat]
  congr 1
  change (M i j : ℚ) - (-(fun s : Fin k => (A i (S s) : ℚ))) ⬝ᵥ _ = _
  rw [neg_dotProduct, sub_neg_eq_add]

private theorem bareissMatrix_prefix_nonPivot_mat_eq (hk : k ≤ r) (hA : IsHalfAvgAbsorbing A)
    {i j : Fin r} (hi : k ≤ i.val) (hj : k ≤ j.val) :
    ((Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk)
        (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i
        ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : ℤ) : ℚ) =
      (halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk))).det *
        (((halfAvgMMatrix A i j : ℤ) : ℚ) -
          (fun s : Fin k => (A i (Fin.castLE hk s) : ℚ)) ⬝ᵥ
            ((halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk)))⁻¹ *ᵥ
              fun t : Fin k => (A (Fin.castLE hk t) j : ℚ))) := by
  rw [bareissMatrix_prefix_nonPivot_eq hk hA hi ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩]
  have hcol : (fun t : Fin k =>
      (halfAvgSystemMatrix A b (Fin.castLE hk t) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : ℚ)) =
      -(fun t : Fin k => (A (Fin.castLE hk t) j : ℚ)) := by
    funext t
    have hne : Fin.castLE hk t ≠ j := castLE_ne_of_ge hk hj t
    simp [halfAvgSystemMatrix, j.isLt, halfAvgMMatrix_apply_ne A hne]
  have hij_eq : (halfAvgSystemMatrix A b i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : ℚ) =
      ((halfAvgMMatrix A i j : ℤ) : ℚ) := by
    simp [halfAvgSystemMatrix, j.isLt]
  rw [hij_eq, hcol, Matrix.mulVec_neg, dotProduct_neg, ← sub_eq_add_neg]

private theorem bareissMatrix_prefix_nonPivot_rhs_eq (hk : k ≤ r) (hA : IsHalfAvgAbsorbing A)
    {i : Fin r} (hi : k ≤ i.val) :
    ((Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk)
        (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i (Fin.last r) : ℤ) : ℚ) =
      (halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk))).det *
        ((b i : ℚ) +
          (fun s : Fin k => (A i (Fin.castLE hk s) : ℚ)) ⬝ᵥ
            ((halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk)))⁻¹ *ᵥ
              fun t : Fin k => (b (Fin.castLE hk t) : ℚ))) := by
  rw [bareissMatrix_prefix_nonPivot_eq hk hA hi (Fin.last r)]
  have hcol : (fun t : Fin k => (halfAvgSystemMatrix A b (Fin.castLE hk t) (Fin.last r) : ℚ)) =
      fun t : Fin k => (b (Fin.castLE hk t) : ℚ) := by
    funext t
    simp [halfAvgSystemMatrix]
  have hi_eq : (halfAvgSystemMatrix A b i (Fin.last r) : ℚ) = (b i : ℚ) := by
    simp [halfAvgSystemMatrix]
  rw [hi_eq, hcol]

private theorem bareissMatrix_prefix_nonPivot_diag_bounds (hk : k ≤ r) (hA : IsHalfAvgAbsorbing A)
    {i : Fin r} (hi : k ≤ i.val) :
    1 ≤ Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk)
        (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ∧
      Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk)
        (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≤
        (2 : ℤ) ^ (k + 1) := by
  let M := halfAvgSystemMatrix A b
  let S : Fin k → Fin r := Fin.castLE hk
  let C : Fin k → Fin (r + 1) := Fin.castLE (Nat.le_trans hk (Nat.le_succ r))
  have hS_inj : Function.Injective S := Fin.castLE_injective hk
  have hsnoc_inj : Function.Injective (Fin.snoc S i) := by
    intro p q
    refine Fin.lastCases ?_ (fun a => ?_) p <;> refine Fin.lastCases ?_ (fun b' => ?_) q <;>
      intro hpq
    · rfl
    · rw [Fin.snoc_last, Fin.snoc_castSucc] at hpq
      exact absurd hpq.symm (castLE_ne_of_ge hk hi b')
    · rw [Fin.snoc_last, Fin.snoc_castSucc] at hpq
      exact absurd hpq (castLE_ne_of_ge hk hi a)
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hpq
      exact congrArg Fin.castSucc (hS_inj hpq)
  have hAi : IsHalfAvgAbsorbing (A.submatrix (Fin.snoc S i) (Fin.snoc S i)) :=
    hA.submatrix_of_injective hsnoc_inj
  have hEq : Matrix.bareissMatrix M S C i ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
      (halfAvgMMatrix (A.submatrix (Fin.snoc S i) (Fin.snoc S i))).det := by
    rw [Matrix.bareissMatrix_nonPivot M C (castLE_ne_of_ge hk hi) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩]
    congr 1
    ext p q
    refine Fin.lastCases ?_ (fun t => ?_) p <;> refine Fin.lastCases ?_ (fun s => ?_) q
    · simp [M, halfAvgSystemMatrix, i.isLt, halfAvgMMatrix_apply]
    · have hne : i ≠ S s := (castLE_ne_of_ge hk hi s).symm
      rw [Matrix.submatrix_apply, Fin.snoc_last, Fin.snoc_castSucc]
      dsimp only [M, C]
      rw [halfAvgSystemMatrix_apply_castLE A b hk, halfAvgMMatrix_apply_ne A hne,
        halfAvgMMatrix_apply_ne _ (Fin.castSucc_ne_last s).symm]
      simp [S]
    · have hne : S t ≠ i := castLE_ne_of_ge hk hi t
      rw [Matrix.submatrix_apply, Fin.snoc_last, Fin.snoc_castSucc]
      dsimp only [M]
      rw [halfAvgSystemMatrix_apply_lt A b _ i.isLt, halfAvgMMatrix_apply_ne A hne,
        halfAvgMMatrix_apply_ne _ (Fin.castSucc_ne_last t)]
      simp [S]
    · rw [Matrix.submatrix_apply, Fin.snoc_castSucc, Fin.snoc_castSucc]
      dsimp only [M, C]
      rw [halfAvgSystemMatrix_apply_castLE A b hk, halfAvgMMatrix_apply, halfAvgMMatrix_apply]
      simp [S, Fin.ext_iff]
  rw [hEq]
  exact hAi.det_pos_and_le

private theorem prefix_nonPivot_abs_le (hk : k ≤ r) (hA : IsHalfAvgAbsorbing A)
    {i : Fin r} (hi : k ≤ i.val) {c : ℚ} {y : Fin k → ℚ}
    (hc0 : 0 ≤ c) (hy : ∀ s, 0 ≤ y s ∧ y s ≤ 1)
    (hsum2 : c + ∑ s : Fin k, (A i (Fin.castLE hk s) : ℚ) ≤ 2) :
    |(halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk))).det *
        (c + (fun s : Fin k => (A i (Fin.castLE hk s) : ℚ)) ⬝ᵥ y)| ≤
      ((2 : ℤ) ^ r : ℚ) := by
  let S : Fin k → Fin r := Fin.castLE hk
  let A₀ := A.submatrix S S
  have hA₀ : IsHalfAvgAbsorbing A₀ := hA.submatrix_of_injective (Fin.castLE_injective hk)
  obtain ⟨hd_pos, hd_le⟩ := hA₀.det_pos_and_le
  have hcast_d := cast_det_halfAvgMMatrix A₀
  have hdQ_pos : (0 : ℚ) < (halfAvgMMatrixQ A₀).det := by
    rw [← hcast_d]
    exact_mod_cast (by omega : (0 : ℤ) < (halfAvgMMatrix A₀).det)
  have hk_lt_r : k + 1 ≤ r := by omega
  have h2d_le : 2 * (halfAvgMMatrix A₀).det ≤ (2 : ℤ) ^ r := by
    calc 2 * (halfAvgMMatrix A₀).det ≤ 2 * (2 : ℤ) ^ k := by linarith
      _ = (2 : ℤ) ^ (k + 1) := by ring
      _ ≤ (2 : ℤ) ^ r := pow_le_pow_right₀ (by norm_num) hk_lt_r
  have h2dQ : 2 * (halfAvgMMatrixQ A₀).det ≤ ((2 : ℤ) ^ r : ℚ) := by
    rw [← hcast_d]
    exact_mod_cast h2d_le
  have hdot0 : 0 ≤ (fun s : Fin k => (A i (S s) : ℚ)) ⬝ᵥ y :=
    Finset.sum_nonneg fun s _ =>
      mul_nonneg (by
        dsimp only
        exact_mod_cast hA.nonneg i (S s)) (hy s).1
  have hdot_le : (fun s : Fin k => (A i (S s) : ℚ)) ⬝ᵥ y ≤ ∑ s : Fin k, (A i (S s) : ℚ) :=
    Finset.sum_le_sum fun s _ => by
      have hAs : (0 : ℚ) ≤ (A i (S s) : ℚ) := by exact_mod_cast hA.nonneg i (S s)
      calc (A i (S s) : ℚ) * y s ≤ (A i (S s) : ℚ) * 1 :=
            mul_le_mul_of_nonneg_left (hy s).2 hAs
        _ = (A i (S s) : ℚ) := mul_one _
  rw [abs_mul, abs_of_pos hdQ_pos, abs_of_nonneg (by linarith)]
  calc (halfAvgMMatrixQ A₀).det * (c + (fun s : Fin k => (A i (S s) : ℚ)) ⬝ᵥ y)
      ≤ (halfAvgMMatrixQ A₀).det * 2 := mul_le_mul_of_nonneg_left (by linarith) hdQ_pos.le
    _ = 2 * (halfAvgMMatrixQ A₀).det := mul_comm _ _
    _ ≤ ((2 : ℤ) ^ r : ℚ) := h2dQ

private theorem prefix_pivot_abs_le (hk : k ≤ r) (hA : IsHalfAvgAbsorbing A)
    {y : ℚ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |(halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk))).det * y| ≤
      ((2 : ℤ) ^ r : ℚ) := by
  let S : Fin k → Fin r := Fin.castLE hk
  let A₀ := A.submatrix S S
  have hA₀ : IsHalfAvgAbsorbing A₀ := hA.submatrix_of_injective (Fin.castLE_injective hk)
  obtain ⟨hd_pos, hd_le⟩ := hA₀.det_pos_and_le
  have hd_le_r : (halfAvgMMatrix A₀).det ≤ (2 : ℤ) ^ r :=
    hd_le.trans (pow_le_pow_right₀ (by norm_num) hk)
  have hcast_d := cast_det_halfAvgMMatrix A₀
  have hdQ_pos : (0 : ℚ) < (halfAvgMMatrixQ A₀).det := by
    rw [← hcast_d]
    exact_mod_cast (by omega : (0 : ℤ) < (halfAvgMMatrix A₀).det)
  have hd_leQ : (halfAvgMMatrixQ A₀).det ≤ ((2 : ℤ) ^ r : ℚ) := by
    rw [← hcast_d]
    exact_mod_cast hd_le_r
  rw [abs_mul, abs_of_pos hdQ_pos, abs_of_nonneg hy0]
  calc (halfAvgMMatrixQ A₀).det * y ≤ (halfAvgMMatrixQ A₀).det * 1 :=
        mul_le_mul_of_nonneg_left hy1 hdQ_pos.le
    _ = (halfAvgMMatrixQ A₀).det := mul_one _
    _ ≤ ((2 : ℤ) ^ r : ℚ) := hd_leQ

private theorem det_halfAvgMMatrixQ_pos {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℤ}
    (hA₀ : IsHalfAvgAbsorbing A₀) :
    (0 : ℚ) < (halfAvgMMatrixQ A₀).det := by
  rw [← cast_det_halfAvgMMatrix A₀]
  have hpos := hA₀.det_pos_and_le.1
  exact_mod_cast (by omega : (0 : ℤ) < (halfAvgMMatrix A₀).det)

private theorem bareissMatrix_prefix_offDiag_nonpos (hk : k ≤ r) (hA : IsHalfAvgAbsorbing A)
    {i j : Fin r} (hij : i ≠ j) :
    Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk)
        (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i
        ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ≤ 0 := by
  let M := halfAvgSystemMatrix A b
  let S : Fin k → Fin r := Fin.castLE hk
  let C : Fin k → Fin (r + 1) := Fin.castLE (Nat.le_trans hk (Nat.le_succ r))
  let A₀ := A.submatrix S S
  have hA₀ : IsHalfAvgAbsorbing A₀ := hA.submatrix_of_injective (Fin.castLE_injective hk)
  have hdQ_pos : (0 : ℚ) < (halfAvgMMatrixQ A₀).det := det_halfAvgMMatrixQ_pos hA₀
  by_cases hi : i.val < k
  · let a : Fin k := ⟨i.val, hi⟩
    have hSa : S a = i := Fin.ext rfl
    rw [← hSa]
    by_cases hj : j.val < k
    · let b' : Fin k := ⟨j.val, hj⟩
      have hCb : C b' = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := Fin.ext rfl
      have hab : a ≠ b' := fun h => hij (Fin.ext (by simpa [a, b'] using congrArg Fin.val h))
      rw [← hCb, Matrix.bareissMatrix_pivot_col_ne M (Fin.castLE_injective hk) C hab]
    · have hj' : k ≤ j.val := Nat.le_of_not_lt hj
      have hQ : ((Matrix.bareissMatrix M S C (S a)
          ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : ℤ) : ℚ) ≤ 0 := by
        rw [bareissMatrix_prefix_pivot_col_eq hk hA a hj']
        have hnn := (prefix_inv_mulVec_col_mem_Icc hk hA hj' a).1
        nlinarith
      exact_mod_cast hQ
  · have hi' : k ≤ i.val := Nat.le_of_not_lt hi
    by_cases hj : j.val < k
    · let b' : Fin k := ⟨j.val, hj⟩
      have hCb : C b' = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := Fin.ext rfl
      rw [← hCb, Matrix.bareissMatrix_nonPivot_col M C (castLE_ne_of_ge hk hi') b']
    · have hj' : k ≤ j.val := Nat.le_of_not_lt hj
      have hQ : ((Matrix.bareissMatrix M S C i
          ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : ℤ) : ℚ) ≤ 0 := by
        rw [bareissMatrix_prefix_nonPivot_mat_eq hk hA hi' hj', halfAvgMMatrix_apply_ne A hij]
        have hAij : (0 : ℚ) ≤ (A i j : ℚ) := by exact_mod_cast hA.nonneg i j
        have hdot : 0 ≤ (fun s : Fin k => (A i (S s) : ℚ)) ⬝ᵥ
            ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun t : Fin k => (A (S t) j : ℚ)) :=
          Finset.sum_nonneg fun s _ =>
            mul_nonneg (by dsimp only; exact_mod_cast hA.nonneg i (S s))
              (prefix_inv_mulVec_col_mem_Icc hk hA hj' s).1
        cast_nlinarith
      exact_mod_cast hQ

private theorem bareissMatrix_prefix_rhs_nonneg (hk : k ≤ r) (hA : IsHalfAvgAbsorbing A)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ∑ j : Fin r, A i j + b i ≤ 2) (i : Fin r) :
    0 ≤ Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk)
        (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i (Fin.last r) := by
  let M := halfAvgSystemMatrix A b
  let S : Fin k → Fin r := Fin.castLE hk
  let C : Fin k → Fin (r + 1) := Fin.castLE (Nat.le_trans hk (Nat.le_succ r))
  let A₀ := A.submatrix S S
  have hA₀ : IsHalfAvgAbsorbing A₀ := hA.submatrix_of_injective (Fin.castLE_injective hk)
  have hdQ_pos : (0 : ℚ) < (halfAvgMMatrixQ A₀).det := det_halfAvgMMatrixQ_pos hA₀
  have hcol_rhs := prefix_inv_mulVec_rhs_mem_Icc hk hA hb0 hb1
  by_cases hi : i.val < k
  · let a : Fin k := ⟨i.val, hi⟩
    have hSa : S a = i := Fin.ext rfl
    rw [← hSa]
    have hQ : (0 : ℚ) ≤ ((Matrix.bareissMatrix M S C (S a) (Fin.last r) : ℤ) : ℚ) := by
      rw [bareissMatrix_prefix_pivot_rhs_eq hk hA a]
      exact mul_nonneg hdQ_pos.le (hcol_rhs a).1
    exact_mod_cast hQ
  · have hi' : k ≤ i.val := Nat.le_of_not_lt hi
    have hQ : (0 : ℚ) ≤ ((Matrix.bareissMatrix M S C i (Fin.last r) : ℤ) : ℚ) := by
      rw [bareissMatrix_prefix_nonPivot_rhs_eq hk hA hi']
      have hbi : (0 : ℚ) ≤ (b i : ℚ) := by exact_mod_cast hb0 i
      have hdot : 0 ≤ (fun s : Fin k => (A i (S s) : ℚ)) ⬝ᵥ
          ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun t : Fin k => (b (S t) : ℚ)) :=
        Finset.sum_nonneg fun s _ =>
          mul_nonneg (by
            dsimp only
            exact_mod_cast hA.nonneg i (S s)) (hcol_rhs s).1
      exact mul_nonneg hdQ_pos.le (by linarith)
    exact_mod_cast hQ

private theorem bareissMatrix_prefix_mat_abs_le (hk : k ≤ r) (hA : IsHalfAvgAbsorbing A)
    (i jf : Fin r) :
    |Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk)
        (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i
        ⟨jf.val, Nat.lt_succ_of_lt jf.isLt⟩| ≤ (2 : ℤ) ^ r := by
  let S : Fin k → Fin r := Fin.castLE hk
  let A₀ := A.submatrix S S
  have hA₀ : IsHalfAvgAbsorbing A₀ := hA.submatrix_of_injective (Fin.castLE_injective hk)
  let M := halfAvgSystemMatrix A b
  let C : Fin k → Fin (r + 1) := Fin.castLE (Nat.le_trans hk (Nat.le_succ r))
  by_cases hi : i.val < k
  · let a : Fin k := ⟨i.val, hi⟩
    have hSa : S a = i := Fin.ext rfl
    rw [← hSa]
    by_cases hj : jf.val < k
    · let b' : Fin k := ⟨jf.val, hj⟩
      have hCb : C b' = ⟨jf.val, Nat.lt_succ_of_lt jf.isLt⟩ := Fin.ext rfl
      rw [← hCb]
      by_cases hab : a = b'
      · obtain ⟨hd_pos, hd_le⟩ := hA₀.det_pos_and_le
        have hpdet_eq : Matrix.pivotDet M S C = (halfAvgMMatrix A₀).det := by
          change (M.submatrix S C).det = _
          rw [prefix_submatrix_eq hk]
        rw [hab, Matrix.bareissMatrix_pivot_col_self M (Fin.castLE_injective hk) C b', hpdet_eq,
          abs_of_nonneg (by omega)]
        exact hd_le.trans (pow_le_pow_right₀ (by norm_num) hk)
      · rw [Matrix.bareissMatrix_pivot_col_ne M (Fin.castLE_injective hk) C hab, abs_zero]
        positivity
    · have hj' : k ≤ jf.val := Nat.le_of_not_lt hj
      have hQ : |((Matrix.bareissMatrix M S C (S a)
          ⟨jf.val, Nat.lt_succ_of_lt jf.isLt⟩ : ℤ) : ℚ)| ≤ ((2 : ℤ) ^ r : ℚ) := by
        rw [bareissMatrix_prefix_pivot_col_eq hk hA a hj', abs_neg]
        exact prefix_pivot_abs_le hk hA (prefix_inv_mulVec_col_mem_Icc hk hA hj' a).1
          (prefix_inv_mulVec_col_mem_Icc hk hA hj' a).2
      exact_mod_cast hQ
  · have hi' : k ≤ i.val := Nat.le_of_not_lt hi
    by_cases hj : jf.val < k
    · let b' : Fin k := ⟨jf.val, hj⟩
      have hCb : C b' = ⟨jf.val, Nat.lt_succ_of_lt jf.isLt⟩ := Fin.ext rfl
      rw [← hCb, Matrix.bareissMatrix_nonPivot_col M C (castLE_ne_of_ge hk hi') b', abs_zero]
      positivity
    · have hj' : k ≤ jf.val := Nat.le_of_not_lt hj
      by_cases hij : i = jf
      · rw [← hij]
        obtain ⟨h1, h2⟩ := bareissMatrix_prefix_nonPivot_diag_bounds (b := b) hk hA hi'
        rw [abs_of_nonneg (by omega)]
        exact h2.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      · have hQ : |((Matrix.bareissMatrix M S C i
            ⟨jf.val, Nat.lt_succ_of_lt jf.isLt⟩ : ℤ) : ℚ)| ≤ ((2 : ℤ) ^ r : ℚ) := by
          rw [bareissMatrix_prefix_nonPivot_mat_eq hk hA hi' hj', halfAvgMMatrix_apply_ne A hij]
          push_cast
          have hsum2 : (A i jf : ℚ) + ∑ s : Fin k, (A i (S s) : ℚ) ≤ 2 := by
            have hZ : A i jf + ∑ s : Fin k, A i (S s) ≤ 2 := by
              rw [← Finset.sum_image (f := fun x => A i x)
                  (fun a _ b' _ hab => Fin.castLE_injective hk hab),
                ← Finset.sum_insert (notMem_image_castLE hk hj')]
              exact (Finset.sum_le_univ_sum_of_nonneg fun x => hA.nonneg i x).trans
                (hA.rowSum_le i)
            exact_mod_cast hZ
          have hneg : (halfAvgMMatrixQ A₀).det *
              (-(A i jf : ℚ) - (fun s : Fin k => (A i (S s) : ℚ)) ⬝ᵥ
                ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun t : Fin k => (A (S t) jf : ℚ))) =
              -((halfAvgMMatrixQ A₀).det * ((A i jf : ℚ) +
                (fun s : Fin k => (A i (S s) : ℚ)) ⬝ᵥ
                ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun t : Fin k => (A (S t) jf : ℚ)))) := by ring
          rw [hneg, abs_neg]
          exact prefix_nonPivot_abs_le hk hA hi' (by exact_mod_cast hA.nonneg i jf)
            (prefix_inv_mulVec_col_mem_Icc hk hA hj') hsum2
        exact_mod_cast hQ

private theorem bareissMatrix_prefix_rhs_abs_le (hk : k ≤ r) (hA : IsHalfAvgAbsorbing A)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ∑ j : Fin r, A i j + b i ≤ 2) (i : Fin r) :
    |Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk)
        (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i (Fin.last r)| ≤ (2 : ℤ) ^ r := by
  let M := halfAvgSystemMatrix A b
  let S : Fin k → Fin r := Fin.castLE hk
  let C : Fin k → Fin (r + 1) := Fin.castLE (Nat.le_trans hk (Nat.le_succ r))
  have hS_inj : Function.Injective S := Fin.castLE_injective hk
  have hcol_rhs := prefix_inv_mulVec_rhs_mem_Icc hk hA hb0 hb1
  by_cases hi : i.val < k
  · let a : Fin k := ⟨i.val, hi⟩
    have hSa : S a = i := Fin.ext rfl
    rw [← hSa]
    have hQ : |((Matrix.bareissMatrix M S C (S a) (Fin.last r) : ℤ) : ℚ)| ≤
        ((2 : ℤ) ^ r : ℚ) := by
      rw [bareissMatrix_prefix_pivot_rhs_eq hk hA a]
      exact prefix_pivot_abs_le hk hA (hcol_rhs a).1 (hcol_rhs a).2
    exact_mod_cast hQ
  · have hi' : k ≤ i.val := Nat.le_of_not_lt hi
    have hQ : |((Matrix.bareissMatrix M S C i (Fin.last r) : ℤ) : ℚ)| ≤
        ((2 : ℤ) ^ r : ℚ) := by
      rw [bareissMatrix_prefix_nonPivot_rhs_eq hk hA hi']
      have hsum2 : (b i : ℚ) + ∑ s : Fin k, (A i (S s) : ℚ) ≤ 2 := by
        have hZ : ∑ s : Fin k, A i (S s) + b i ≤ 2 := by
          have h1 : ∑ s : Fin k, A i (S s) ≤ ∑ x : Fin r, A i x := by
            rw [← Finset.sum_image (f := fun x => A i x) (fun a _ b' _ hab => hS_inj hab)]
            exact Finset.sum_le_univ_sum_of_nonneg fun x => hA.nonneg i x
          linarith [hb1 i]
        cast_linarith [hZ]
      exact prefix_nonPivot_abs_le hk hA hi' (by exact_mod_cast hb0 i) hcol_rhs hsum2
    exact_mod_cast hQ

end PrefixBareissHelpers

/-- Stage-`k` Bareiss–Jordan sign, pivot-positivity, and `2 ^ r` magnitude bounds for the initial
`k`-prefix elimination of `[2I - A | b]`. -/
theorem bareissMatrix_prefix_bounds {r k : ℕ} (hk : k ≤ r)
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : IsHalfAvgAbsorbing A)
    {b : Fin r → ℤ} (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ∑ j : Fin r, A i j + b i ≤ 2) :
    BareissPrefixBounds hk A b := by
  let M := halfAvgSystemMatrix A b
  let S : Fin k → Fin r := Fin.castLE hk
  let C : Fin k → Fin (r + 1) := Fin.castLE (Nat.le_trans hk (Nat.le_succ r))
  have hA₀ : IsHalfAvgAbsorbing (A.submatrix S S) :=
    hA.submatrix_of_injective (Fin.castLE_injective hk)
  have hpdet_eq : Matrix.pivotDet M S C = (halfAvgMMatrix (A.submatrix S S)).det := by
    change (M.submatrix S C).det = _
    rw [prefix_submatrix_eq hk]
  obtain ⟨hd_pos, hd_le⟩ := hA₀.det_pos_and_le
  refine
    { pivotDet_pos := hpdet_eq ▸ hd_pos
      pivotDet_le := hpdet_eq ▸ hd_le
      diag_pos := fun i hi => (bareissMatrix_prefix_nonPivot_diag_bounds hk hA hi).1
      offDiag_nonpos := fun _ _ hij => bareissMatrix_prefix_offDiag_nonpos hk hA hij
      rhs_nonneg := fun i => bareissMatrix_prefix_rhs_nonneg hk hA hb0 hb1 i
      abs_le := fun i j => ?_ }
  by_cases hjl : j.val < r
  · exact bareissMatrix_prefix_mat_abs_le hk hA i ⟨j.val, hjl⟩
  · have hj_eq : j = Fin.last r := by
      refine Fin.ext ?_
      simp only [Fin.val_last]
      omega
    rw [hj_eq]
    exact bareissMatrix_prefix_rhs_abs_le hk hA hb0 hb1 i

/-- When the first `k` rows are already pivoted and entry `(k, k)` is nonzero, `findPivotRow`
selects row `k` without pivoting. -/
theorem findPivotRow_range_eq_some {st : Cslib.LinearAlgebra.BareissState} {k : ℕ}
    (hk : k < st.table.numRows) (hrows : st.pivotRows = List.range k)
    (hnz : st.table.entry k k ≠ 0) :
    Cslib.LinearAlgebra.findPivotRow st k = some k := by
  unfold Cslib.LinearAlgebra.findPivotRow
  rw [hrows, List.find?_eq_some_iff_append]
  refine ⟨by simp [hnz], List.range k, (List.range (st.table.numRows - (k + 1))).map (· + (k + 1)),
    ?_, ?_⟩
  · have hlen : k + 1 + (st.table.numRows - (k + 1)) = st.table.numRows := by omega
    conv_lhs => rw [← hlen, List.range_add, List.range_succ]
    simp [List.append_assoc, Nat.add_comm]
  · intro x hx
    simp [hx]

/-- Stage-by-stage identification of `bareissElimCols (halfAvgSystemTable A b) k` with the prefix
Bareiss matrix `Matrix.bareissMatrix (halfAvgSystemMatrix A b)`. -/
theorem bareissElimCols_halfAvgSystemTable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsHalfAvgAbsorbing A) {b : Fin r → ℤ}
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ∑ j : Fin r, A i j + b i ≤ 2) {k : ℕ} (hk : k ≤ r) :
    BareissElimColsSpec hk A b
      (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) k) := by
  let T := halfAvgSystemTable A b
  let M := halfAvgSystemMatrix A b
  induction k with
  | zero =>
    refine
      { numRows_eq := rfl
        numCols_eq := rfl
        pivotRows_eq := rfl
        pivotCols_eq := rfl
        pivotDet_eq := (Matrix.pivotDet_zero M _ _).symm
        entry_eq := fun i j => by
          rw [Matrix.bareissMatrix_zero]
          exact halfAvgSystemTable_entry A b i j }
  | succ k ih =>
    have hk_le : k ≤ r := Nat.le_of_succ_le hk
    have hih := ih hk_le
    set st := Cslib.LinearAlgebra.bareissElimCols T k
    let S : Fin k → Fin r := Fin.castLE hk_le
    let C : Fin k → Fin (r + 1) := Fin.castLE (Nat.le_trans hk_le (Nat.le_succ r))
    have hbnd := bareissMatrix_prefix_bounds hk_le hA hb0 hb1
    have hΔ : Matrix.pivotDet M S C ≠ 0 := by
      have h1 : 1 ≤ Matrix.pivotDet M S C := hbnd.pivotDet_pos
      omega
    have hΔ' : Matrix.bareissMatrix M S C ⟨k, hk⟩ ⟨k, Nat.lt_succ_of_lt hk⟩ ≠ 0 := by
      have h2 : 1 ≤ Matrix.bareissMatrix M S C ⟨k, hk⟩ ⟨k, Nat.lt_succ_of_lt hk⟩ :=
        hbnd.diag_pos ⟨k, hk⟩ le_rfl
      omega
    have hfind : Cslib.LinearAlgebra.findPivotRow st k = some k := by
      refine findPivotRow_range_eq_some (hih.numRows_eq.symm ▸ hk) hih.pivotRows_eq ?_
      rw [hih.entry_eq ⟨k, hk⟩ ⟨k, Nat.lt_succ_of_lt hk⟩]
      exact hΔ'
    have hp_notMem : ∀ a : Fin k, S a ≠ ⟨k, hk⟩ := castLE_ne_of_ge hk_le le_rfl
    have hstep_eq : Cslib.LinearAlgebra.bareissElimCols T (k + 1) =
        Cslib.LinearAlgebra.bareissStep st k := by
      simp [Cslib.LinearAlgebra.bareissElimCols, st, List.range_succ]
    rw [hstep_eq]
    refine
      { numRows_eq := by simp [Cslib.LinearAlgebra.bareissStep, hfind, hih.numRows_eq]
        numCols_eq := by simp [Cslib.LinearAlgebra.bareissStep, hfind, hih.numCols_eq]
        pivotRows_eq := by
          simp [Cslib.LinearAlgebra.bareissStep, hfind, hih.pivotRows_eq, List.range_succ]
        pivotCols_eq := by
          simp [Cslib.LinearAlgebra.bareissStep, hfind, hih.pivotCols_eq, List.range_succ]
        pivotDet_eq := ?_
        entry_eq := ?_ }
    · simp only [Cslib.LinearAlgebra.bareissStep, hfind]
      rw [hih.entry_eq ⟨k, hk⟩ ⟨k, Nat.lt_succ_of_lt hk⟩,
        Matrix.bareissMatrix_nonPivot M C hp_notMem ⟨k, Nat.lt_succ_of_lt hk⟩,
        ← snoc_prefixFin hk, ← snoc_prefixFin (Nat.lt_succ_of_lt hk)]
      rfl
    · intro i j
      simp only [Cslib.LinearAlgebra.bareissStep, hfind, hih.numRows_eq, hih.numCols_eq]
      rw [Cslib.RowTable.entry_tabulate_of_lt _ i.isLt j.isLt,
        ← snoc_prefixFin hk, ← snoc_prefixFin (Nat.lt_succ_of_lt hk)]
      by_cases hik : i.val = k
      · have hi_eq : i = ⟨k, hk⟩ := Fin.ext hik
        rw [ite_eq_left hik, hi_eq, hih.entry_eq ⟨k, hk⟩ j]
        exact ((Matrix.pivotDet_mul_bareissMatrix_snoc_int M hΔ hp_notMem
          ⟨k, Nat.lt_succ_of_lt hk⟩ hΔ' ⟨k, hk⟩ j).1 rfl).symm
      · have hi_ne : i ≠ ⟨k, hk⟩ := fun h => hik (congrArg Fin.val h)
        rw [ite_eq_right hik, hih.entry_eq ⟨k, hk⟩ ⟨k, Nat.lt_succ_of_lt hk⟩, hih.entry_eq i j,
          hih.entry_eq i ⟨k, Nat.lt_succ_of_lt hk⟩, hih.entry_eq ⟨k, hk⟩ j, hih.pivotDet_eq]
        exact Matrix.bareissStep_ediv_eq_int M hΔ hp_notMem ⟨k, Nat.lt_succ_of_lt hk⟩ hΔ' hi_ne j

/-- **Sharp `2 ^ r` no-pivot M-matrix Bareiss theorem**: for every absorbing `r × r` half-average
Markov matrix `A` and valid RHS `b`, fraction-free Bareiss–Jordan elimination
(`Cslib.LinearAlgebra.bareissElimCols`) on `[2I - A | b]` requires zero row pivoting, preserves
M-matrix off-diagonal signs, satisfies `1 ≤ det (2I - A) ≤ 2 ^ r`, keeps every entry at every
stage `k ≤ r` bounded in absolute value by `2 ^ r`, and returns the exact unique solution
`halfAvgBareissSol A b ∈ [0, 1]^r` of `(2I - A) x = b`. -/
theorem mmatrix_bareiss_nopivot_bound {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsHalfAvgAbsorbing A) {b : Fin r → ℤ}
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ∑ j : Fin r, A i j + b i ≤ 2) :
    BareissNoPivotSpec A b := by
  let M := halfAvgSystemMatrix A b
  -- Phase 1: transfer stage-wise prefix bounds through `bareissElimCols_halfAvgSystemTable`.
  have hstage : ∀ k (hk : k ≤ r),
      BareissStageBounds r k (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) k) := by
    intro k hk
    have hspec := bareissElimCols_halfAvgSystemTable hA hb0 hb1 hk
    have hbnd := bareissMatrix_prefix_bounds hk hA hb0 hb1
    exact
      { pivotRows_eq := hspec.pivotRows_eq
        pivotCols_eq := hspec.pivotCols_eq
        pivotDet_pos := hspec.pivotDet_eq ▸ hbnd.pivotDet_pos
        pivotDet_le := hspec.pivotDet_eq ▸ hbnd.pivotDet_le
        diag_pos := fun i hi => by
          rw [hspec.entry_eq i ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩]
          exact hbnd.diag_pos i hi
        offDiag_nonpos := fun i j hij => by
          rw [hspec.entry_eq i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩]
          exact hbnd.offDiag_nonpos i j hij
        rhs_nonneg := fun i => by
          have htr := hspec.entry_eq i (Fin.last r)
          simp only [Fin.val_last] at htr
          rw [htr]
          exact hbnd.rhs_nonneg i
        abs_le := fun i j => by
          rw [hspec.entry_eq i j]
          exact hbnd.abs_le i j }
  -- Phase 2: identify the final pivot determinant and rational solution vector.
  have hspec_r := bareissElimCols_halfAvgSystemTable hA hb0 hb1 le_rfl
  have hsub_id : M.submatrix (Fin.castLE (le_refl r)) (Fin.castLE (Nat.le_succ r)) =
      halfAvgMMatrix A := by
    ext i j
    simp [M, halfAvgSystemMatrix, j.isLt]
  have hpdet_final :
      (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) r).pivotDet =
        (halfAvgMMatrix A).det := by
    rw [hspec_r.pivotDet_eq]
    change (M.submatrix (Fin.castLE (le_refl r)) (Fin.castLE (Nat.le_succ r))).det = _
    rw [hsub_id]
  have hx_eq : halfAvgBareissSol A b = (halfAvgMMatrixQ A)⁻¹ *ᵥ (fun i => (b i : ℚ)) := by
    funext i
    have hB :
        ((Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) r).table.entry i.val r : ℚ) =
          (halfAvgMMatrixQ A).det * ((halfAvgMMatrixQ A)⁻¹ *ᵥ fun t => (b t : ℚ)) i := by
      have htr := hspec_r.entry_eq i (Fin.last r)
      simp only [Fin.val_last] at htr
      rw [htr]
      have hS_i : Fin.castLE (le_refl r) i = i := Fin.ext rfl
      conv_lhs => rw [← hS_i]
      rw [bareissMatrix_prefix_pivot_rhs_eq (le_refl r) hA i]
      rfl
    have hdpQ :
        ((Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) r).pivotDet : ℚ) =
          (halfAvgMMatrixQ A).det := by
      rw [hpdet_final, cast_det_halfAvgMMatrix]
    dsimp only [halfAvgBareissSol]
    rw [hB, hdpQ, mul_div_cancel_left₀ _ hA.det_ne_zero_rat]
  obtain ⟨hd1, hd2⟩ := hA.det_pos_and_le
  refine
    { stage := hstage
      det_pos := hd1
      det_le := hd2
      final_pivotDet_eq := hpdet_final
      mulVec_sol := ?_
      sol_mem_Icc := ?_ }
  · rw [hx_eq, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_ne_zero_rat), Matrix.one_mulVec]
  · rw [hx_eq]
    refine hA.inv_mulVec_mem_Icc (fun i => by exact_mod_cast hb0 i) fun i => ?_
    cast_linarith [hb1 i]

/-- **Multiword limb representation bridge**: at any word width `w ≥ 2`, every intermediate integer
entry produced by Bareiss–Jordan elimination on an absorbing half-average system `[2I - A | b]`
has magnitude representable in `bareissLimbs r w` half-word digits of radix
`Cslib.WordRAM.Multiword.radix w`. -/
theorem mmatrix_bareiss_multiword_digits {r w : ℕ} (hw : 2 ≤ w)
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : IsHalfAvgAbsorbing A)
    {b : Fin r → ℤ} (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ∑ j : Fin r, A i j + b i ≤ 2)
    (k : ℕ) (hk : k ≤ r) (i : Fin r) (j : Fin (r + 1)) :
    ∃ digits : Fin (bareissLimbs r w) → ℕ,
      (∀ t, digits t < Cslib.WordRAM.Multiword.radix w) ∧
      Nat.ofDigits (Cslib.WordRAM.Multiword.radix w) (List.ofFn digits) =
        ((Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) k).table.entry
          i.val j.val).natAbs := by
  have hle := ((mmatrix_bareiss_nopivot_bound hA hb0 hb1).stage k hk).abs_le i j
  have hnat : ((Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) k).table.entry
      i.val j.val).natAbs ≤ 2 ^ r := by
    have hZ : (((Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) k).table.entry
        i.val j.val).natAbs : ℤ) ≤ ((2 ^ r : ℕ) : ℤ) := by
      simpa [Int.natCast_natAbs] using hle
    exact_mod_cast hZ
  have hlt : ((Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) k).table.entry
      i.val j.val).natAbs <
      (Cslib.WordRAM.Multiword.radix w) ^ bareissLimbs r w :=
    lt_of_le_of_lt hnat (lt_of_lt_of_le
      (Nat.pow_lt_pow_right (by decide) (by omega : r < r + 2))
      (two_pow_le_radix_pow_bareissLimbs hw))
  exact Nat.exists_ofDigits_ofFn hlt

end Cslib.Algorithms.WordRAM.StochasticGame
