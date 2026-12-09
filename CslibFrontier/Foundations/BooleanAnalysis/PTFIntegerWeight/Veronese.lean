/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.RootBound
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyBinet
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Veronese determinant identities, sharpened Cramer bounds, and Cauchy–Binet barrier

This module formalizes exact determinant identities, sharpened `{0, 1}`-basis Cramer bounds, and a
Cauchy–Binet tightness barrier for the degree-`d` Veronese evaluation matrices over the Boolean cube
(`{0, 1}ⁿ` monomials vs. `{-1, +1}ⁿ` characters), supporting integer-weight bounds for polynomial
threshold functions [ODonnell2014] [Muroga1971] [Hastad1994].

Let `N := Fintype.card (veroneseIndex n d) = ∑_{j ≤ d} C(n, j)` and
`K(n, d) := veroneseDegreeSum n d = ∑_{j ≤ d} j * C(n, j)`. Every `N × N` submatrix of the
`{0, 1}`-monomial Veronese matrix `V_{n, d}` and the `{-1, +1}`-character Veronese matrix `Ψ_d`
satisfies `|det Ψ_d[R]| = 2 ^ K(n, d) * |det V_{n, d}[R]|`, yielding the sharpened Hadamard bound
`(det V_{n, d}[R]) ^ 2 * 4 ^ K(n, d) ≤ N ^ N` and corresponding column-replacement Cramer bounds
(including the exact `4 ^ (K(n, d) - (d - 1))` factor for top-degree monomials and
`4 ^ (n ^ 2 - n + 1)` for all non-constant `d = 2` monomials). Conversely, Cauchy–Binet on
`Ψ_dᵀ * Ψ_d = 2 ^ n • I_N` proves `∑_{|R| = N} (det Ψ_d[R]) ^ 2 = 2 ^ (n * N)`, so whenever `2 ≤ N`
there exists an injective row selection `R` with `(det Ψ_d[R]) ^ 2 > N!` and
`(det V_{n, d}[R]) ^ 2 > N! / 4 ^ K(n, d)`.

## Main definitions

* `Cslib.BitString.veroneseIndex`: subsets `S : Finset (Fin n)` of cardinality at most `d`.
* `Cslib.BitString.veroneseDegreeSum`: the total degree sum `K(n, d) = ∑_{|S| ≤ d} |S|`.
* `Cslib.BitString.veroneseBitMatrix`: the `N × N` `{0, 1}`-monomial Veronese submatrix on `N`
  selected Boolean cube points.
* `Cslib.BitString.veroneseSignMatrix`: the `N × N` `{-1, +1}`-character Veronese submatrix on `N`
  selected Boolean cube points.
* `Cslib.BitString.veroneseSignMatrixSubset`: the `N × N` `{-1, +1}`-character Veronese submatrix
  indexed by an `N`-element subset `R : Finset (Fin n → Bool)`.

## Main results

* `Cslib.BitString.card_veroneseIndex_eq_sum_choose`,
  `Cslib.BitString.veroneseDegreeSum_eq_sum_choose`, `Cslib.BitString.veroneseDegreeSum_two`:
  exact binomial formulas `N = ∑_{j ≤ d} C(n, j)`, `K(n, d) = ∑_{j ≤ d} j * C(n, j)`, and
  `K(n, 2) = n ^ 2`.
* `Cslib.BitString.abs_det_veroneseSignMatrix_eq`: **Theorem 3.1** exact identity
  `|det Ψ_d[R]| = 2 ^ K(n, d) * |det V_{n, d}[R]|`.
* `Cslib.BitString.sq_det_veroneseSignMatrix_le`, `Cslib.BitString.sq_det_veroneseBitMatrix_le`:
  **Theorem 3.1** Hadamard upper bounds `(det Ψ_d[R]) ^ 2 ≤ N ^ N` and
  `(det V_{n, d}[R]) ^ 2 * 4 ^ K(n, d) ≤ N ^ N`.
* `Cslib.BitString.sq_det_veroneseBitMatrix_updateCol_le`,
  `Cslib.BitString.abs_det_veroneseBitMatrix_updateCol_top_le`,
  `Cslib.BitString.abs_det_veroneseBitMatrix_updateCol_degTwo_one_le`,
  `Cslib.BitString.abs_det_veroneseBitMatrix_updateCol_degTwo_le`: **Theorem 3.2** sharpened Cramer
  column-replacement upper bounds for general nonempty `S`, top-degree `#S = d`, and `d = 2`.
* `Cslib.BitString.sum_sq_det_veroneseSignMatrix`,
  `Cslib.BitString.exists_sq_det_veroneseBitMatrix_gt`: **Theorem 3.3** Cauchy–Binet identity
  `∑_{|R| = N} (det Ψ_d[R]) ^ 2 = 2 ^ (n * N)` and existence of an `N`-row selection achieving
  `(det Ψ_d[R]) ^ 2 > N!` and `(det V_{n, d}[R]) ^ 2 > N! / 4 ^ K(n, d)`.

## References

* [J. Håstad, *On the size of weights for threshold gates*][Hastad1994]
* [S. Muroga, *Threshold Logic and Its Applications*][Muroga1971]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Matrix
open scoped BigOperators

/-! ### Veronese index type, degree sum, and evaluation matrices -/

/-- Index type for degree-at-most-`d` multilinear monomials on `n` Boolean variables: subsets
`S : Finset (Fin n)` with `#S ≤ d`. -/
abbrev veroneseIndex (n d : ℕ) : Type :=
  {S : Finset (Fin n) // #S ≤ d}

/-- Total degree sum `K(n, d) = ∑_{|S| ≤ d} |S|` of all degree-at-most-`d` monomials on `n`
variables. -/
@[expose] def veroneseDegreeSum (n d : ℕ) : ℕ :=
  ∑ S : veroneseIndex n d, #S.val

/-- The `N × N` `{0, 1}`-monomial Veronese submatrix `V_{n, d}[R]` evaluated at `rows`. -/
@[expose] def veroneseBitMatrix (n d : ℕ)
    (rows : veroneseIndex n d → (Fin n → Bool)) :
    Matrix (veroneseIndex n d) (veroneseIndex n d) ℝ :=
  fun r S => monomial ℝ S.val (rows r)

/-- The `N × N` `{-1, +1}`-character Veronese submatrix `Ψ_d[R]` evaluated at `rows`. -/
@[expose] def veroneseSignMatrix (n d : ℕ)
    (rows : veroneseIndex n d → (Fin n → Bool)) :
    Matrix (veroneseIndex n d) (veroneseIndex n d) ℝ :=
  fun r S => chi ℝ S.val (rows r)

/-- The `N × N` `{-1, +1}`-character Veronese submatrix on an `N`-element subset
`R : Finset (Fin n → Bool)` (ordered by a chosen equivalence `veroneseIndex n d ≃ R`; its squared
determinant is invariant under row permutations), or `0` if
`#R ≠ Fintype.card (veroneseIndex n d)`. -/
@[expose] noncomputable def veroneseSignMatrixSubset (n d : ℕ)
    (R : Finset (Fin n → Bool)) :
    Matrix (veroneseIndex n d) (veroneseIndex n d) ℝ :=
  if h : #R = Fintype.card (veroneseIndex n d) then
    let e : veroneseIndex n d ≃ R :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe, h])
    veroneseSignMatrix n d (fun r => (e r).val)
  else
    0

/-! ### Private helper lemmas for triangular determinants and Hadamard's inequality -/

private theorem chi_eq_sum_powerset_monomial {ι : Type*}
    (S : Finset ι) (x : ι → Bool) :
    chi ℝ S x = ∑ U ∈ S.powerset, (-2 : ℝ) ^ #U * monomial ℝ U x := by
  have hbit (i : ι) : signVal (x i) = 1 + (-2 : ℝ) * bitVal ℝ (x i) := by
    rw [signVal_eq_one_sub_two_mul_bitVal]
    ring
  rw [chi_eq_prod_signVal]
  simp only [hbit]
  rw [prod_one_add]
  refine sum_congr rfl fun U _ => ?_
  rw [monomial, prod_mul_distrib, prod_const]

private theorem monomial_eq_zero_or_one {ι : Type*} (U : Finset ι) (x : ι → Bool) :
    monomial ℝ U x = 0 ∨ monomial ℝ U x = 1 := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    exact Or.inr (by simp only [monomial, prod_empty])
  | insert i U hi ih =>
    rw [monomial, prod_insert hi, ← monomial]
    cases x i
    · exact Or.inl (by simp only [bitVal_false, zero_mul])
    · simpa only [bitVal_true, one_mul] using ih

private theorem sum_veroneseIndex_ite_subset {n d : ℕ} (S : veroneseIndex n d)
    (f : Finset (Fin n) → ℝ) :
    (∑ U : veroneseIndex n d, if U.val ⊆ S.val then f U.val else 0) =
      ∑ U ∈ S.val.powerset, f U := by
  rw [← sum_filter]
  refine sum_bij (fun U _ => U.val) ?_ ?_ ?_ ?_
  · intro U hU
    exact mem_powerset.2 (mem_filter.1 hU).2
  · intro U₁ _ U₂ _ h
    exact Subtype.ext h
  · intro T hT
    have hTS : T ⊆ S.val := mem_powerset.1 hT
    exact ⟨⟨T, (card_le_card hTS).trans S.property⟩, mem_filter.2 ⟨mem_univ _, hTS⟩, rfl⟩
  · intro U _
    rfl

private theorem det_eq_prod_diag_of_card_triangular {n d : ℕ}
    (T : Matrix (veroneseIndex n d) (veroneseIndex n d) ℝ)
    (hT : ∀ W U : veroneseIndex n d, T W U ≠ 0 → W = U ∨ #W.val < #U.val) :
    T.det = ∏ U : veroneseIndex n d, T U U := by
  let b : veroneseIndex n d → ℕ := fun S => #S.val
  have hbt : T.BlockTriangular b := by
    intro W U hlt
    by_contra hne
    rcases hT W U hne with rfl | hlt'
    · exact lt_irrefl _ hlt
    · exact not_lt_of_gt hlt hlt'
  rw [hbt.det]
  have hdiag : ∀ k ∈ univ.image b,
      (T.toSquareBlock b k).det = ∏ W : {W : veroneseIndex n d // b W = k}, T W.val W.val := by
    intro k _
    have heq : T.toSquareBlock b k = Matrix.diagonal (fun W => T W.val W.val) := by
      ext W U
      simp only [toSquareBlock_def, diagonal_apply]
      split_ifs with hWU
      · subst hWU; rfl
      · by_contra hne
        rcases hT W.val U.val hne with h | hlt
        · exact hWU (Subtype.ext h)
        · have hcard : #W.val.val = #U.val.val := W.property.trans U.property.symm
          exact lt_irrefl _ (hcard ▸ hlt)
    rw [heq, det_diagonal]
  rw [prod_congr rfl hdiag]
  have hsub : ∀ k ∈ univ.image b,
      (∏ W : {W : veroneseIndex n d // b W = k}, T W.val W.val) =
        ∏ W ∈ univ.filter (fun W : veroneseIndex n d => b W = k), T W W := by
    intro k _
    refine prod_bij (fun W _ => W.val) ?_ ?_ ?_ ?_
    · intro W _
      exact mem_filter.2 ⟨mem_univ _, W.property⟩
    · intro W₁ _ W₂ _ h
      exact Subtype.ext h
    · intro W hW
      exact ⟨⟨W, (mem_filter.1 hW).2⟩, mem_univ _, rfl⟩
    · intro W _
      rfl
  rw [prod_congr rfl hsub]
  exact Finset.prod_fiberwise_of_maps_to (fun W _ => mem_image_of_mem b (mem_univ W)) _

private theorem det_sq_le_card_pow_card_of_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : ∀ i j, |A i j| ≤ 1) :
    A.det ^ 2 ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι := by
  let N := Fintype.card ι
  let e : ι ≃ Fin N := Fintype.equivFin ι
  let B : Matrix (Fin N) (Fin N) ℝ := A.submatrix e.symm e.symm
  have hdet : B.det = A.det := Matrix.det_submatrix_equiv_self e.symm A
  have hhad := Matrix.hadamard_det_sq_le (K := ℝ) B
  simp only [Real.norm_eq_abs, sq_abs, hdet] at hhad
  refine hhad.trans ?_
  calc (∏ i : Fin N, ∑ j : Fin N, (B i j) ^ 2)
      ≤ ∏ _i : Fin N, (N : ℝ) := by
        refine prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => sq_nonneg _) fun i _ => ?_
        calc (∑ j : Fin N, (B i j) ^ 2)
            ≤ ∑ _j : Fin N, (1 : ℝ) := by
              refine sum_le_sum fun j _ => ?_
              have h1 : |B i j| ≤ 1 := hA (e.symm i) (e.symm j)
              nlinarith [sq_abs (B i j), abs_nonneg (B i j)]
          _ = (N : ℝ) := by
              simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    _ = (N : ℝ) ^ N := by
        simp only [prod_const, card_univ, Fintype.card_fin]

private theorem two_pow_sq_eq_four_pow (k : ℕ) :
    ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-! ### Theorem 3.1: Exact Veronese determinant identity and Hadamard upper bound -/

private theorem filter_card_le_eq_powersetCard {n d j : ℕ} (hj : j ≤ d) :
    ((univ : Finset (Finset (Fin n))).filter (fun S => #S ≤ d)).filter (fun S => #S = j) =
      (univ : Finset (Fin n)).powersetCard j := by
  ext S
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hj, h⟩⟩

/-- Exact cardinality of `veroneseIndex n d`: `N = ∑_{j ≤ d} C(n, j)`. -/
theorem card_veroneseIndex_eq_sum_choose (n d : ℕ) :
    Fintype.card (veroneseIndex n d) = ∑ j ∈ range (d + 1), n.choose j := by
  rw [Fintype.card_subtype, card_eq_sum_ones,
    ← sum_fiberwise_of_maps_to (t := range (d + 1)) (g := Finset.card)]
  · refine sum_congr rfl fun j hj => ?_
    rw [filter_card_le_eq_powersetCard (Nat.lt_succ_iff.1 (mem_range.1 hj)),
      sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  · intro S hS
    exact mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hS).2)

/-- Exact formula for the Veronese degree sum: `K(n, d) = ∑_{j ≤ d} j * C(n, j)`. -/
theorem veroneseDegreeSum_eq_sum_choose (n d : ℕ) :
    veroneseDegreeSum n d = ∑ j ∈ range (d + 1), j * n.choose j := by
  have hsub : veroneseDegreeSum n d =
      ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => #S ≤ d), #S := by
    rw [veroneseDegreeSum]
    refine sum_bij (fun S _ => S.val)
      (fun S _ => mem_filter.2 ⟨mem_univ _, S.property⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun S hS => ⟨⟨S, (mem_filter.1 hS).2⟩, mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hsub, ← sum_fiberwise_of_maps_to (t := range (d + 1)) (g := Finset.card)]
  · refine sum_congr rfl fun j hj => ?_
    rw [filter_card_le_eq_powersetCard (Nat.lt_succ_iff.1 (mem_range.1 hj)),
      sum_congr rfl fun S hS => (mem_powersetCard.1 hS).2,
      sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  · intro S hS
    exact mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hS).2)

/-- For degree `d = 2`, the Veronese degree sum satisfies `K(n, 2) = n ^ 2`. -/
theorem veroneseDegreeSum_two (n : ℕ) : veroneseDegreeSum n 2 = n ^ 2 := by
  rw [veroneseDegreeSum_eq_sum_choose, sum_range_succ, sum_range_succ, sum_range_one]
  simp only [zero_mul, zero_add, one_mul, Nat.choose_one_right]
  have h2 : ∀ m : ℕ, m + 2 * m.choose 2 = m ^ 2 := by
    intro m
    induction m with
    | zero => simp only [Nat.choose_zero_succ, mul_zero, add_zero, zero_pow two_ne_zero]
    | succ k ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      linarith
  exact h2 n

/-- **Theorem 3.1 (Exact Veronese determinant identity)**: for every selection of `N` points on
the `n`-dimensional Boolean cube,
`|(veroneseSignMatrix n d rows).det| = 2 ^ K(n, d) * |(veroneseBitMatrix n d rows).det|`. -/
theorem abs_det_veroneseSignMatrix_eq (n d : ℕ)
    (rows : veroneseIndex n d → (Fin n → Bool)) :
    |(veroneseSignMatrix n d rows).det| =
      (2 : ℝ) ^ veroneseDegreeSum n d * |(veroneseBitMatrix n d rows).det| := by
  let T : Matrix (veroneseIndex n d) (veroneseIndex n d) ℝ :=
    fun U S => if U.val ⊆ S.val then (-2 : ℝ) ^ #U.val else 0
  have hmul : veroneseSignMatrix n d rows = veroneseBitMatrix n d rows * T := by
    ext r S
    rw [Matrix.mul_apply]
    simp only [veroneseSignMatrix, veroneseBitMatrix, T, mul_ite, mul_zero]
    rw [sum_veroneseIndex_ite_subset S (fun U => monomial ℝ U (rows r) * (-2 : ℝ) ^ #U),
      chi_eq_sum_powerset_monomial]
    exact sum_congr rfl fun U _ => mul_comm _ _
  have hTdet : T.det = ∏ S : veroneseIndex n d, (-2 : ℝ) ^ #S.val := by
    rw [det_eq_prod_diag_of_card_triangular T]
    · refine prod_congr rfl fun S _ => ?_
      simp only [T, subset_refl, ↓reduceIte]
    · intro W U hne
      have hsub : W.val ⊆ U.val := by
        by_contra hns
        exact hne (by simp only [T, hns, ↓reduceIte])
      by_cases hWU : W = U
      · exact Or.inl hWU
      · refine Or.inr (card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, ?_⟩))
        intro heq
        exact hWU (Subtype.ext heq)
  have hTabs : |T.det| = (2 : ℝ) ^ veroneseDegreeSum n d := by
    rw [hTdet, abs_prod]
    have hpow : (∏ S : veroneseIndex n d, |(-2 : ℝ) ^ #S.val|) =
        ∏ S : veroneseIndex n d, (2 : ℝ) ^ #S.val := by
      refine prod_congr rfl fun S _ => ?_
      rw [abs_pow, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    rw [hpow, prod_pow_eq_pow_sum, veroneseDegreeSum]
  rw [hmul, det_mul, abs_mul, hTabs, mul_comm]

/-- **Theorem 3.1 (Hadamard upper bound on `Ψ_d[R]`)**:
`(det Ψ_d[R]) ^ 2 ≤ N ^ N` where `N = Fintype.card (veroneseIndex n d)`. -/
theorem sq_det_veroneseSignMatrix_le (n d : ℕ)
    (rows : veroneseIndex n d → (Fin n → Bool)) :
    (veroneseSignMatrix n d rows).det ^ 2 ≤
      (Fintype.card (veroneseIndex n d) : ℝ) ^ Fintype.card (veroneseIndex n d) := by
  refine det_sq_le_card_pow_card_of_abs_le_one (veroneseSignMatrix n d rows) fun r S => ?_
  simp only [veroneseSignMatrix, abs_chi, le_refl]

/-- **Theorem 3.1 (Sharpened Veronese `{0, 1}`-determinant upper bound)**:
`(det V_{n, d}[R]) ^ 2 * 4 ^ K(n, d) ≤ N ^ N`. -/
theorem sq_det_veroneseBitMatrix_le (n d : ℕ)
    (rows : veroneseIndex n d → (Fin n → Bool)) :
    (veroneseBitMatrix n d rows).det ^ 2 * (4 : ℝ) ^ veroneseDegreeSum n d ≤
      (Fintype.card (veroneseIndex n d) : ℝ) ^ Fintype.card (veroneseIndex n d) := by
  have hsq : (veroneseSignMatrix n d rows).det ^ 2 =
      (veroneseBitMatrix n d rows).det ^ 2 * (4 : ℝ) ^ veroneseDegreeSum n d := by
    have habs := abs_det_veroneseSignMatrix_eq n d rows
    have h := congrArg (fun x : ℝ => x ^ 2) habs
    simp only [sq_abs, mul_pow] at h
    rw [h, two_pow_sq_eq_four_pow, mul_comm]
  rw [← hsq]
  exact sq_det_veroneseSignMatrix_le n d rows

/-! ### Theorem 3.2: Sharpened Cramer column-replacement bounds -/

private def updateColTransform {n d : ℕ} (S : veroneseIndex n d) :
    Matrix (veroneseIndex n d) (veroneseIndex n d) ℝ := fun W U =>
  if S.val ⊆ U.val then
    if W = U then 2
    else if W = ⟨∅, by simp⟩ then (if U = S then 1 else -1)
    else 0
  else
    if W.val ⊆ U.val then (-2 : ℝ) ^ #W.val else 0

private theorem abs_det_updateColTransform {n d : ℕ} {S : veroneseIndex n d} (hS : S.val ≠ ∅) :
    |(updateColTransform S).det| =
      (2 : ℝ) ^ (∑ U : veroneseIndex n d, if S.val ⊆ U.val then 1 else #U.val) := by
  have htri : ∀ W U : veroneseIndex n d,
      updateColTransform S W U ≠ 0 → W = U ∨ #W.val < #U.val := by
    intro W U hne
    by_cases hWU : W = U
    · exact Or.inl hWU
    · refine Or.inr ?_
      by_cases hSU : S.val ⊆ U.val
      · simp only [updateColTransform, hSU, hWU, ↓reduceIte] at hne
        by_cases hWe0 : W = ⟨∅, by simp⟩
        · subst hWe0
          have hSpos : 0 < #S.val := card_pos.2 (ne_empty_iff_nonempty.1 hS)
          have hcard : #S.val ≤ #U.val := card_le_card hSU
          simp only [card_empty]; omega
        · simp only [hWe0, ↓reduceIte, ne_eq, not_true_eq_false] at hne
      · simp only [updateColTransform, hSU, ↓reduceIte] at hne
        have hsub : W.val ⊆ U.val := by by_contra hns; simp [hns] at hne
        exact card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => hWU (Subtype.ext h)⟩)
  rw [det_eq_prod_diag_of_card_triangular _ htri, abs_prod, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun U _ => ?_
  by_cases hSU : S.val ⊆ U.val
  · simp only [updateColTransform, hSU, ↓reduceIte, pow_one,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  · simp only [updateColTransform, hSU, subset_refl, ↓reduceIte, abs_pow, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]

/-- **Theorem 3.2 (General sharpened Cramer column-replacement bound)**: replacing any nonempty
column `S` of `V_{n, d}[R]` by a vector `b ∈ {0, -1}^N` satisfies
`(det V_{n, d}[R]^{(S ← b)}) ^ 2 * 4 ^ E(S) ≤ N ^ N`, where
`E(S) = ∑_{U : |U| ≤ d} (if S ⊆ U then 1 else |U|)`. -/
theorem sq_det_veroneseBitMatrix_updateCol_le (n d : ℕ)
    (rows : veroneseIndex n d → (Fin n → Bool))
    (S : veroneseIndex n d) (hS : S.val ≠ ∅)
    (b : veroneseIndex n d → ℝ) (hb : ∀ r, b r = 0 ∨ b r = -1) :
    ((veroneseBitMatrix n d rows).updateCol S b).det ^ 2 *
        (4 : ℝ) ^ (∑ U : veroneseIndex n d, if S.val ⊆ U.val then 1 else #U.val) ≤
      (Fintype.card (veroneseIndex n d) : ℝ) ^ Fintype.card (veroneseIndex n d) := by
  let e0 : veroneseIndex n d := ⟨∅, by simp⟩
  have he0_ne_S : e0 ≠ S := fun h => hS (congrArg Subtype.val h).symm
  let A : Matrix (veroneseIndex n d) (veroneseIndex n d) ℝ :=
    (veroneseBitMatrix n d rows).updateCol S b
  let T := updateColTransform S
  have hAT_abs : ∀ r U : veroneseIndex n d, |(A * T) r U| ≤ 1 := by
    intro r U
    rw [Matrix.mul_apply]
    by_cases hSU : S.val ⊆ U.val
    · have hUe0 : U ≠ e0 := fun h => by subst h; exact hS (subset_empty.1 hSU)
      have hsub : (∑ W : veroneseIndex n d, A r W * T W U) =
          ∑ W ∈ ({U, e0} : Finset (veroneseIndex n d)), A r W * T W U := by
        symm
        refine sum_subset (subset_univ _) fun W _ hW => ?_
        have hWU : W ≠ U := fun h => hW (h ▸ mem_insert_self _ _)
        have hWe0 : W ≠ e0 := fun h => hW (h ▸ mem_insert_of_mem (mem_singleton_self _))
        simp only [T, updateColTransform, e0, hSU, hWU, hWe0, ↓reduceIte, mul_zero]
      rw [hsub, sum_pair hUe0]
      have hAe0 : A r e0 = 1 := by
        simp only [A, updateCol_apply, he0_ne_S, ↓reduceIte, veroneseBitMatrix, e0, monomial,
          prod_empty]
      have hTU : T U U = 2 := by simp only [T, updateColTransform, hSU, ↓reduceIte]
      have hTe0 : T e0 U = if U = S then 1 else -1 := by
        simp only [T, updateColTransform, hSU, hUe0.symm, ↓reduceIte, e0]
      rw [hAe0, one_mul, hTU, hTe0]
      by_cases hUS : U = S
      · subst hUS
        simp only [A, updateCol_apply, ↓reduceIte]
        rcases hb r with h | h <;> rw [h] <;> norm_num
      · simp only [A, updateCol_apply, hUS, ↓reduceIte, veroneseBitMatrix]
        rcases monomial_eq_zero_or_one U.val (rows r) with h | h <;> rw [h] <;> norm_num
    · have hterm : ∀ W : veroneseIndex n d, A r W * T W U =
          if W.val ⊆ U.val then monomial ℝ W.val (rows r) * (-2 : ℝ) ^ #W.val else 0 := by
        intro W
        simp only [T, updateColTransform, hSU, ↓reduceIte, mul_ite, mul_zero]
        split_ifs with hWU
        · have hWS : W ≠ S := fun h => hSU (h ▸ hWU)
          simp only [A, updateCol_apply, hWS, ↓reduceIte, veroneseBitMatrix]
        · rfl
      rw [sum_congr rfl fun W _ => hterm W,
        sum_veroneseIndex_ite_subset U (fun W => monomial ℝ W (rows r) * (-2 : ℝ) ^ #W),
        show (∑ W ∈ U.val.powerset, monomial ℝ W (rows r) * (-2 : ℝ) ^ #W) = chi ℝ U.val (rows r)
          from by rw [chi_eq_sum_powerset_monomial]; exact sum_congr rfl fun _ _ => mul_comm _ _,
        abs_chi]
  have hhad := det_sq_le_card_pow_card_of_abs_le_one (A * T) hAT_abs
  have hdet_sq : (A * T).det ^ 2 =
      A.det ^ 2 *
        (4 : ℝ) ^ (∑ U : veroneseIndex n d, if S.val ⊆ U.val then 1 else #U.val) := by
    rw [det_mul, mul_pow, ← sq_abs T.det, abs_det_updateColTransform hS, two_pow_sq_eq_four_pow]
  rwa [← hdet_sq]

/-- **Theorem 3.2 (Sharpened Cramer bound for top-degree monomials `#S = d`)**:
for `1 ≤ d`, `#S.val = d`, and `b ∈ {0, -1}^N`,
`(det V_{n, d}[R]^{(S ← b)}) ^ 2 * 4 ^ (K(n, d) - (d - 1)) ≤ N ^ N`. -/
theorem abs_det_veroneseBitMatrix_updateCol_top_le (n d : ℕ) (hd : 1 ≤ d)
    (rows : veroneseIndex n d → (Fin n → Bool))
    (S : veroneseIndex n d) (hS : #S.val = d)
    (b : veroneseIndex n d → ℝ) (hb : ∀ r, b r = 0 ∨ b r = -1) :
    ((veroneseBitMatrix n d rows).updateCol S b).det ^ 2 *
        (4 : ℝ) ^ (veroneseDegreeSum n d - (d - 1)) ≤
      (Fintype.card (veroneseIndex n d) : ℝ) ^ Fintype.card (veroneseIndex n d) := by
  have hS_ne : S.val ≠ ∅ := by
    intro h0
    rw [h0, card_empty] at hS
    omega
  have hexp : (∑ U : veroneseIndex n d, if S.val ⊆ U.val then 1 else #U.val) =
      veroneseDegreeSum n d - (d - 1) := by
    have hiff : ∀ U : veroneseIndex n d, S.val ⊆ U.val ↔ U = S := by
      intro U
      constructor
      · intro hSU
        have hle : #U.val ≤ #S.val := by rw [hS]; exact U.property
        exact Subtype.ext (eq_of_subset_of_card_le hSU hle).symm
      · rintro rfl
        exact subset_refl _
    have hlhs : (∑ U : veroneseIndex n d, if S.val ⊆ U.val then 1 else #U.val) =
        1 + ∑ U ∈ univ.erase S, #U.val := by
      rw [← add_sum_erase _ _ (mem_univ S)]
      simp only [subset_refl, ↓reduceIte]
      congr 1
      refine sum_congr rfl fun U hU => ?_
      have hne : U ≠ S := ne_of_mem_erase hU
      have hns : ¬ S.val ⊆ U.val := mt (hiff U).1 hne
      simp only [hns, ↓reduceIte]
    have hrhs : veroneseDegreeSum n d = d + ∑ U ∈ univ.erase S, #U.val := by
      rw [veroneseDegreeSum, ← add_sum_erase _ _ (mem_univ S), hS]
    rw [hlhs, hrhs]
    omega
  rw [← hexp]
  exact sq_det_veroneseBitMatrix_updateCol_le n d rows S hS_ne b hb

/-- **Theorem 3.2 (Sharpened Cramer bound for `d = 2`, degree-`1` monomials `#S = 1`)**:
for `1 ≤ n`, `#S.val = 1`, and `b ∈ {0, -1}^N`,
`(det V_{n, 2}[R]^{(S ← b)}) ^ 2 * 4 ^ (n ^ 2 - n + 1) ≤ N ^ N`. -/
theorem abs_det_veroneseBitMatrix_updateCol_degTwo_one_le (n : ℕ) (hn : 1 ≤ n)
    (rows : veroneseIndex n 2 → (Fin n → Bool))
    (S : veroneseIndex n 2) (hS : #S.val = 1)
    (b : veroneseIndex n 2 → ℝ) (hb : ∀ r, b r = 0 ∨ b r = -1) :
    ((veroneseBitMatrix n 2 rows).updateCol S b).det ^ 2 *
        (4 : ℝ) ^ (n ^ 2 - n + 1) ≤
      (Fintype.card (veroneseIndex n 2) : ℝ) ^ Fintype.card (veroneseIndex n 2) := by
  obtain ⟨i, hi⟩ := card_eq_one.1 hS
  have hS_ne : S.val ≠ ∅ := by
    rw [hi]
    exact (singleton_nonempty i).ne_empty
  have hpoint : ∀ U : veroneseIndex n 2,
      #U.val = (if S.val ⊆ U.val then 1 else #U.val) + (if S.val ⊂ U.val then 1 else 0) := by
    intro U
    by_cases hSU : S.val ⊆ U.val
    · by_cases hSSU : S.val ⊂ U.val
      · have hlt : 1 < #U.val := by rw [← hS]; exact card_lt_card hSSU
        have hle : #U.val ≤ 2 := U.property
        simp only [hSU, hSSU, ↓reduceIte]
        omega
      · have heq : S.val = U.val := by
          by_contra hne
          exact hSSU (Finset.ssubset_iff_subset_ne.2 ⟨hSU, hne⟩)
        rw [← heq, hS]
        simp only [subset_refl, ssubset_irrefl, ↓reduceIte, add_zero]
    · have hSSU : ¬ S.val ⊂ U.val := fun h => hSU h.subset
      simp only [hSU, hSSU, ↓reduceIte, add_zero]
  have hsum_eq : veroneseDegreeSum n 2 =
      (∑ U : veroneseIndex n 2, if S.val ⊆ U.val then 1 else #U.val) +
        #(univ.filter (fun U : veroneseIndex n 2 => S.val ⊂ U.val)) := by
    rw [veroneseDegreeSum, sum_congr rfl fun U _ => hpoint U, sum_add_distrib, sum_boole,
      Nat.cast_id]
  have hfilt_card : #(univ.filter (fun U : veroneseIndex n 2 => S.val ⊂ U.val)) = n - 1 := by
    have hbij : #(univ.filter (fun U : veroneseIndex n 2 => S.val ⊂ U.val)) =
        #((univ : Finset (Fin n)).erase i) := by
      symm
      refine card_bij (fun j hj =>
          ⟨{i, j}, by
            rw [card_pair (ne_of_mem_erase hj).symm]⟩) ?_ ?_ ?_
      · intro j hj
        have hji : j ≠ i := ne_of_mem_erase hj
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rw [hi]
        refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
        · intro x hx
          rw [mem_singleton.1 hx]
          exact mem_insert_self i {j}
        · intro heq
          have hjmem : j ∈ ({i} : Finset (Fin n)) := by
            rw [heq]
            exact mem_insert_of_mem (mem_singleton_self j)
          exact hji (mem_singleton.1 hjmem)
      · intro j₁ hj₁ j₂ hj₂ heq
        have hset : ({i, j₁} : Finset (Fin n)) = {i, j₂} := congrArg Subtype.val heq
        have hmem : j₁ ∈ ({i, j₂} : Finset (Fin n)) := by
          rw [← hset]
          exact mem_insert_of_mem (mem_singleton_self j₁)
        rcases mem_insert.1 hmem with rfl | hj12
        · exact absurd rfl (ne_of_mem_erase hj₁)
        · exact mem_singleton.1 hj12
      · intro U hU
        have hSSU : {i} ⊂ U.val := by rw [← hi]; exact (mem_filter.1 hU).2
        have hlt : 1 < #U.val := by simpa only [card_singleton] using card_lt_card hSSU
        have hcard2 : #U.val = 2 := by have := U.property; omega
        have hi_mem : i ∈ U.val := hSSU.subset (mem_singleton_self i)
        have herase_card : #(U.val.erase i) = 1 := by
          rw [card_erase_of_mem hi_mem, hcard2]
        obtain ⟨j, hj_eq⟩ := card_eq_one.1 herase_card
        have hj_mem : j ∈ U.val.erase i := by rw [hj_eq]; exact mem_singleton_self j
        have hji : j ≠ i := ne_of_mem_erase hj_mem
        refine ⟨j, mem_erase.2 ⟨hji, mem_univ j⟩, Subtype.ext ?_⟩
        calc ({i, j} : Finset (Fin n))
            = insert i (U.val.erase i) := by rw [hj_eq]
          _ = U.val := insert_erase hi_mem
    rw [hbij, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have hn_le_sq : n ≤ n ^ 2 := by
    calc n = n * 1 := (mul_one n).symm
      _ ≤ n * n := Nat.mul_le_mul_left n hn
      _ = n ^ 2 := (sq n).symm
  have hexp : (∑ U : veroneseIndex n 2, if S.val ⊆ U.val then 1 else #U.val) =
      n ^ 2 - n + 1 := by
    rw [veroneseDegreeSum_two, hfilt_card] at hsum_eq
    omega
  rw [← hexp]
  exact sq_det_veroneseBitMatrix_updateCol_le n 2 rows S hS_ne b hb

/-- **Theorem 3.2 (Unified `d = 2` non-constant Cramer bound)**: for `1 ≤ n`, any non-constant
monomial `S : veroneseIndex n 2` (`S.val ≠ ∅`), and any `b ∈ {0, -1}^N`,
`(det V_{n, 2}[R]^{(S ← b)}) ^ 2 * 4 ^ (n ^ 2 - n + 1) ≤ N ^ N`. -/
theorem abs_det_veroneseBitMatrix_updateCol_degTwo_le (n : ℕ) (hn : 1 ≤ n)
    (rows : veroneseIndex n 2 → (Fin n → Bool))
    (S : veroneseIndex n 2) (hS : S.val ≠ ∅)
    (b : veroneseIndex n 2 → ℝ) (hb : ∀ r, b r = 0 ∨ b r = -1) :
    ((veroneseBitMatrix n 2 rows).updateCol S b).det ^ 2 *
        (4 : ℝ) ^ (n ^ 2 - n + 1) ≤
      (Fintype.card (veroneseIndex n 2) : ℝ) ^ Fintype.card (veroneseIndex n 2) := by
  have hpos : 0 < #S.val := card_pos.2 (ne_empty_iff_nonempty.1 hS)
  have hle2 : #S.val ≤ 2 := S.property
  rcases (by omega : #S.val = 1 ∨ #S.val = 2) with h1 | h2
  · exact abs_det_veroneseBitMatrix_updateCol_degTwo_one_le n hn rows S h1 b hb
  · have h2le : 2 ≤ n := by
      have hsub : #S.val ≤ Fintype.card (Fin n) := card_le_univ S.val
      simpa only [h2, Fintype.card_fin] using hsub
    have htop := abs_det_veroneseBitMatrix_updateCol_top_le n 2 (by omega) rows S h2 b hb
    rw [veroneseDegreeSum_two] at htop
    have hexp_le : n ^ 2 - n + 1 ≤ n ^ 2 - (2 - 1) := by
      have hn_le_sq : n ≤ n ^ 2 := by
        calc n = n * 1 := (mul_one n).symm
          _ ≤ n * n := Nat.mul_le_mul_left n hn
          _ = n ^ 2 := (sq n).symm
      omega
    have hpow_le : (4 : ℝ) ^ (n ^ 2 - n + 1) ≤ (4 : ℝ) ^ (n ^ 2 - (2 - 1)) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hexp_le
    exact (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)).trans htop

/-! ### Theorem 3.3: Cauchy–Binet identity and tightness barrier -/

private theorem det_sq_veroneseSignMatrix_comp_perm {n d : ℕ}
    (rows : veroneseIndex n d → (Fin n → Bool))
    (σ : Equiv.Perm (veroneseIndex n d)) :
    (veroneseSignMatrix n d (rows ∘ σ)).det ^ 2 = (veroneseSignMatrix n d rows).det ^ 2 := by
  have hsub : veroneseSignMatrix n d (rows ∘ σ) =
      (veroneseSignMatrix n d rows).submatrix σ id := rfl
  rw [hsub, Matrix.det_permute, mul_pow]
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simp only [h, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_pow,
        neg_one_sq]
  rw [hsign, one_mul]

private theorem det_sq_veroneseSignMatrix_eq_subset {n d : ℕ}
    (R : Finset (Fin n → Bool)) (hR : #R = Fintype.card (veroneseIndex n d))
    (f : veroneseIndex n d ≃ R) :
    (veroneseSignMatrix n d (fun r => (f r).val)).det ^ 2 =
      (veroneseSignMatrixSubset n d R).det ^ 2 := by
  simp only [veroneseSignMatrixSubset, hR, ↓reduceDIte]
  let e : veroneseIndex n d ≃ R :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hR])
  let σ : Equiv.Perm (veroneseIndex n d) := f.trans e.symm
  have hcomp : (fun r => (f r).val) = (fun r => (e r).val) ∘ σ := by
    funext r
    simp only [Function.comp_apply, σ, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [hcomp]
  exact det_sq_veroneseSignMatrix_comp_perm (fun r => (e r).val) σ

/-- The number of degree-at-most-`d` monomials on `n` variables is at most `2 ^ n`. -/
theorem card_veroneseIndex_le_two_pow (n d : ℕ) :
    Fintype.card (veroneseIndex n d) ≤ 2 ^ n := by
  calc Fintype.card (veroneseIndex n d)
      ≤ Fintype.card (Finset (Fin n)) := Fintype.card_subtype_le _
    _ = 2 ^ n := by simp only [Fintype.card_finset, Fintype.card_fin]

/-- Whenever `1 ≤ n` and `1 ≤ d`, there are at least `2` monomials of degree at most `d`. -/
theorem two_le_card_veroneseIndex {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    2 ≤ Fintype.card (veroneseIndex n d) := by
  let e0 : veroneseIndex n d := ⟨∅, by simp only [card_empty, Nat.zero_le]⟩
  let e1 : veroneseIndex n d := ⟨{⟨0, by omega⟩}, by simp only [card_singleton, hd]⟩
  have hne : e0 ≠ e1 := fun h =>
    (singleton_nonempty (⟨0, by omega⟩ : Fin n)).ne_empty (congrArg Subtype.val h).symm
  calc 2 = #({e0, e1} : Finset (veroneseIndex n d)) := (card_pair hne).symm
    _ ≤ Fintype.card (veroneseIndex n d) := card_le_univ _

private theorem choose_mul_factorial_lt_pow {M N : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M) :
    M.choose N * N.factorial < M ^ N := by
  have hdesc : M.choose N * N.factorial = ∏ i ∈ range N, (M - i) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  have hpow : M ^ N = ∏ _i ∈ range N, M := by
    simp only [prod_const, card_range]
  rw [hdesc, hpow]
  have h1mem : 1 ∈ range N := mem_range.2 (by omega)
  rw [← mul_prod_erase _ _ h1mem, ← mul_prod_erase (range N) (fun _ => M) h1mem]
  have hM1 : M - 1 < M := by omega
  have hrest_le : ∏ i ∈ (range N).erase 1, (M - i) ≤ ∏ _i ∈ (range N).erase 1, M :=
    prod_le_prod fun i _ => Nat.sub_le M i
  have hrest_pos : 0 < ∏ _i ∈ (range N).erase 1, M :=
    prod_pos fun _ _ => by omega
  exact (Nat.mul_le_mul_left (M - 1) hrest_le).trans_lt (Nat.mul_lt_mul_of_pos_right hM1 hrest_pos)

/-- **Theorem 3.3 (Cauchy–Binet identity for the sign-basis Veronese matrix)**:
summing `(det Ψ_d[R]) ^ 2` over all `N`-element subsets `R ⊆ (Fin n → Bool)` yields
`2 ^ (n * N)`. -/
theorem sum_sq_det_veroneseSignMatrix (n d : ℕ) :
    ∑ R ∈ (univ : Finset (Fin n → Bool)).powersetCard (Fintype.card (veroneseIndex n d)),
      (veroneseSignMatrixSubset n d R).det ^ 2 =
      (2 : ℝ) ^ (n * Fintype.card (veroneseIndex n d)) := by
  let N : ℕ := Fintype.card (veroneseIndex n d)
  let e : veroneseIndex n d ≃ Fin N := Fintype.equivFin (veroneseIndex n d)
  let _ : LinearOrder (Fin n → Bool) :=
    LinearOrder.lift' (Fintype.equivFin (Fin n → Bool)) (Fintype.equivFin _).injective
  let Ψ : Matrix (Fin n → Bool) (veroneseIndex n d) ℝ := fun x S => chi ℝ S.val x
  have hgram : Ψᵀ * Ψ = ((2 : ℝ) ^ n) • (1 : Matrix (veroneseIndex n d) (veroneseIndex n d) ℝ) := by
    ext S T
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hsum : (∑ x : Fin n → Bool, Ψᵀ S x * Ψ x T) =
        ∑ x : Fin n → Bool, chi ℝ (symmDiff S.val T.val) x := by
      refine sum_congr rfl fun x _ => ?_
      rw [Matrix.transpose_apply]
      simp only [Ψ, chi_mul_chi]
    rw [hsum, sum_chi, Fintype.card_fin]
    have hiff : symmDiff S.val T.val = ∅ ↔ S = T := by
      rw [← bot_eq_empty, symmDiff_eq_bot, Subtype.ext_iff]
    simp only [hiff, mul_ite, mul_one, mul_zero]
  have hdet_lhs : (Ψᵀ * Ψ).det = (2 : ℝ) ^ (n * N) := by
    rw [hgram, det_smul, det_one, mul_one, ← pow_mul]
  have hcb := Matrix.det_mul_eq_sum_powersetCard_of_equiv e Ψᵀ Ψ
  have hterms : ∀ s : Set.powersetCard (Fin n → Bool) N,
      (Ψᵀ.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s ∘ e)).det *
        (Ψ.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s ∘ e) id).det =
      (veroneseSignMatrixSubset n d s.val).det ^ 2 := by
    intro s
    let f : veroneseIndex n d ≃ s.val := e.trans (s.val.orderIsoOfFin s.property).toEquiv
    have hf_eq : Set.powersetCard.ofFinEmbEquiv.symm s ∘ e = fun r => (f r).val := by
      funext r
      rfl
    have htrans : Ψᵀ.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s ∘ e) =
        (Ψ.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s ∘ e) id)ᵀ := rfl
    have hmat : Ψ.submatrix (fun r => (f r).val) id =
        veroneseSignMatrix n d (fun r => (f r).val) := rfl
    rw [htrans, det_transpose, hf_eq, hmat, ← sq]
    exact det_sq_veroneseSignMatrix_eq_subset s.val s.property f
  rw [hdet_lhs] at hcb
  rw [hcb, sum_congr rfl fun s _ => hterms s]
  symm
  refine sum_bij (fun s _ => s.val) ?_ ?_ ?_ ?_
  · intro s _
    exact mem_powersetCard.2 ⟨subset_univ _, s.property⟩
  · intro s₁ _ s₂ _ h
    exact Subtype.ext h
  · intro R hR
    exact ⟨⟨R, (mem_powersetCard.1 hR).2⟩, mem_univ _, rfl⟩
  · intro s _
    rfl

/-- **Theorem 3.3 (Cauchy–Binet tightness barrier)**: whenever `2 ≤ N` (for instance `1 ≤ n` and
`1 ≤ d`), there exists an injective row selection `rows : veroneseIndex n d → (Fin n → Bool)`
satisfying both `(det Ψ_d[R]) ^ 2 > N!` and `(det V_{n, d}[R]) ^ 2 > N! / 4 ^ K(n, d)`. -/
theorem exists_sq_det_veroneseBitMatrix_gt (n d : ℕ)
    (hN : 2 ≤ Fintype.card (veroneseIndex n d)) :
    ∃ rows : veroneseIndex n d → (Fin n → Bool),
      Function.Injective rows ∧
      ((Fintype.card (veroneseIndex n d)).factorial : ℝ) <
        (veroneseSignMatrix n d rows).det ^ 2 ∧
      ((Fintype.card (veroneseIndex n d)).factorial : ℝ) /
          (4 : ℝ) ^ veroneseDegreeSum n d <
        (veroneseBitMatrix n d rows).det ^ 2 := by
  let N : ℕ := Fintype.card (veroneseIndex n d)
  let P : Finset (Finset (Fin n → Bool)) := (univ : Finset (Fin n → Bool)).powersetCard N
  have hN_le : N ≤ 2 ^ n := card_veroneseIndex_le_two_pow n d
  have hP_card : #P = (2 ^ n).choose N := by
    simp only [P, card_powersetCard, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hsum_lt : ∑ _R ∈ P, (N.factorial : ℝ) <
      ∑ R ∈ P, (veroneseSignMatrixSubset n d R).det ^ 2 := by
    rw [sum_const, nsmul_eq_mul, hP_card, sum_sq_det_veroneseSignMatrix]
    have hnat : (2 ^ n).choose N * N.factorial < (2 ^ n) ^ N :=
      choose_mul_factorial_lt_pow hN hN_le
    have hcast : (((2 ^ n).choose N * N.factorial : ℕ) : ℝ) < (((2 ^ n) ^ N : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] using hcast
  obtain ⟨R, hR_mem, hR_lt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  have hR_card : #R = Fintype.card (veroneseIndex n d) := (mem_powersetCard.1 hR_mem).2
  let e : veroneseIndex n d ≃ R :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hR_card])
  let rows : veroneseIndex n d → (Fin n → Bool) := fun r => (e r).val
  have hrows_inj : Function.Injective rows := Subtype.val_injective.comp e.injective
  have hmat_eq : veroneseSignMatrixSubset n d R = veroneseSignMatrix n d rows := by
    simp only [veroneseSignMatrixSubset, hR_card, ↓reduceDIte, rows, e]
  rw [hmat_eq] at hR_lt
  refine ⟨rows, hrows_inj, hR_lt, ?_⟩
  have hsq : (veroneseSignMatrix n d rows).det ^ 2 =
      (4 : ℝ) ^ veroneseDegreeSum n d * (veroneseBitMatrix n d rows).det ^ 2 := by
    have habs := abs_det_veroneseSignMatrix_eq n d rows
    have h := congrArg (fun x : ℝ => x ^ 2) habs
    simp only [sq_abs, mul_pow] at h
    rw [h, two_pow_sq_eq_four_pow]
  rw [div_lt_iff₀' (by positivity : (0 : ℝ) < (4 : ℝ) ^ veroneseDegreeSum n d), ← hsq]
  exact hR_lt

end Cslib.BitString
