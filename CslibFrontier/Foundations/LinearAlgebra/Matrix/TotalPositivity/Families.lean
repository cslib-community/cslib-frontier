/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivity.Fekete
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Canonical totally positive matrix families

Strict total positivity over arbitrary linearly ordered fields for four classical matrix families:
generalized `ℕ`-exponent alternant matrices, Vandermonde matrices, rectangular additive Cauchy
matrices `(x i + y j)⁻¹`, and rectangular symmetric Pascal matrices `C(i + j, i)`.

## Main definitions

* `Cslib.LinearAlgebra.TotalPositivity.alternantMatrix`: generalized `ℕ`-exponent alternant
  matrix `(alternantMatrix x α) i j = x i ^ α j`.
* `Cslib.LinearAlgebra.TotalPositivity.ordCauchyMatrix`: rectangular Cauchy matrix
  `(ordCauchyMatrix x y) i j = (x i + y j)⁻¹`.
* `Cslib.LinearAlgebra.TotalPositivity.pascalMatrix`: rectangular symmetric Pascal matrix
  `(pascalMatrix R m n) i j = C(i + j, i)`.

## Main results

* `Cslib.LinearAlgebra.TotalPositivity.det_alternantMatrix_pos`,
  `Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_alternantMatrix`,
  `Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_vandermonde`: positivity of square
  alternant determinants and strict total positivity of alternant and Vandermonde matrices.
* `Cslib.LinearAlgebra.TotalPositivity.det_ordCauchyMatrix`,
  `Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_ordCauchyMatrix`: Cauchy's
  double-alternant determinant identity and strict total positivity of Cauchy matrices.
* `Cslib.LinearAlgebra.TotalPositivity.orderedMinor_pascalMatrix_initial`,
  `Cslib.LinearAlgebra.TotalPositivity.det_pascalMatrix`,
  `Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_pascalMatrix`: unit initial-contiguous
  minors, unit determinant, and strict total positivity of Pascal matrices.

## Implementation notes

* `det_alternantMatrix_pos` shifts exponents by `α 0`, subtracts row `0` from all lower rows,
  factors the resulting geometric sums `x i ^ m - x 0 ^ m = (x i - x 0) * ∑ x i ^ β * x 0 ^ ...`
  as a matrix product `P * Q`, and applies Cauchy–Binet (`single_le_orderedMinor_mul`) using a
  `0`-`1` interlacing determinant lemma (`det_interlacing_step_zero_or_one`).
* `det_ordCauchyMatrix` proves Cauchy's double-alternant formula by inductive Gaussian row and
  column elimination (`det_ordCauchyMatrix_div`), complementing the subtraction-convention
  nonsingularity theorem `Matrix.det_cauchy_ne_zero` in
  `CslibFrontier/Foundations/Data/Matrix/TotallyRegular.lean`.
* `orderedMinor_pascalMatrix_initial` evaluates shifted Pascal blocks (`det_shiftedPascal`) by
  subtracting adjacent columns via Pascal's identity, and `isTotallyPositive_pascalMatrix` then
  follows in two lines from the Gasca–Peña initial-minor criterion.
* `assert_not_exists Real` guards the strictly ordered-field scope.

## References

* A.-L. Cauchy (1841), Cauchy double-alternant determinant formula (exact locator not verified
  offline).
* M. Gasca & J. M. Peña, *Linear Algebra Appl.* (1992), initial-minor criterion applied to Pascal
  matrices (exact locator not verified offline).
-/

assert_not_exists Real

public section

namespace Cslib.LinearAlgebra.TotalPositivity

open Finset _root_.Matrix
open scoped BigOperators

/-! ### 1. Matrix family definitions -/

section Definitions

/-- Generalized `ℕ`-exponent alternant matrix `(alternantMatrix x α) i j = x i ^ α j`. -/
@[expose] def alternantMatrix {R : Type*} [CommRing R] {m n : ℕ}
    (x : Fin m → R) (α : Fin n → ℕ) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j => x i ^ α j

/-- Rectangular Cauchy matrix `(ordCauchyMatrix x y) i j = (x i + y j)⁻¹`. -/
@[expose] def ordCauchyMatrix {K : Type*} [Field K] {m n : ℕ}
    (x : Fin m → K) (y : Fin n → K) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j => (x i + y j)⁻¹

/-- Rectangular symmetric Pascal matrix `(pascalMatrix R m n) i j = C(i + j, i)`. -/
@[expose] def pascalMatrix (R : Type*) [CommRing R] (m n : ℕ) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j => ((i.val + j.val).choose i.val : R)

end Definitions

/-! ### 2. Generalized alternant and Vandermonde total positivity -/

section AlternantAndVandermonde

private theorem det_eq_one_of_isLowerTriangular_diag_one {R : Type*} [CommRing R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (htri : M.IsLowerTriangular) (hdiag : ∀ i, M i i = 1) :
    M.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular M htri]
  exact Finset.prod_eq_one fun i _ => hdiag i

/-- For strictly increasing `β, α : Fin k → ℕ`, the `0`-`1` step matrix `R s j = [β s < α j]`
has determinant `1` when `β` and `α` strictly interlace, and `0` otherwise. -/
private theorem det_interlacing_step_zero_or_one {R : Type*} [CommRing R]
    {k : ℕ} {β α : Fin k → ℕ} (hβ : StrictMono β) (hα : StrictMono α) :
    (Matrix.of fun s j : Fin k => if β s < α j then (1 : R) else 0).det = 0 ∨
      (Matrix.of fun s j : Fin k => if β s < α j then (1 : R) else 0).det = 1 := by
  set M : Matrix (Fin k) (Fin k) R := Matrix.of fun s j => if β s < α j then 1 else 0
  by_cases hdiag : ∀ s : Fin k, β s < α s
  · by_cases hinter : ∀ s : ℕ, (hs : s + 1 < k) → α ⟨s, by omega⟩ ≤ β ⟨s + 1, hs⟩
    · -- Interlacing holds: `M` is unit upper-triangular, so `M.det = 1`.
      right
      rw [← Matrix.det_transpose]
      refine det_eq_one_of_isLowerTriangular_diag_one (fun j s hjs => ?_) (fun s => ?_)
      · simp only [M, Matrix.transpose_apply, Matrix.of_apply]
        have hlt : j.val < s.val := hjs
        have hjs1 : j.val + 1 < k := by
          have := s.isLt
          omega
        have h1 : α j ≤ β ⟨j.val + 1, hjs1⟩ := hinter j.val hjs1
        have h2 : β ⟨j.val + 1, hjs1⟩ ≤ β s := hβ.monotone (Fin.mk_le_mk.mpr (by omega))
        simp [not_lt_of_ge (le_trans h1 h2)]
      · simp [M, hdiag s]
    · -- First interlacing failure `s₀`: rows `s₀` and `s₀ + 1` of `M` are equal.
      left
      push Not at hinter
      have hex : ∃ s : ℕ, ∃ hs : s + 1 < k, β ⟨s + 1, hs⟩ < α ⟨s, by omega⟩ := hinter
      classical
      let s₀ : ℕ := Nat.find hex
      rcases Nat.find_spec hex with ⟨hs₀_lt, hviol⟩
      have hmin : ∀ s' < s₀, ∀ hs' : s' + 1 < k, α ⟨s', by omega⟩ ≤ β ⟨s' + 1, hs'⟩ := by
        intro s' hs' hs'lt
        by_contra hlt
        push Not at hlt
        exact Nat.find_min hex hs' ⟨hs'lt, hlt⟩
      let r₀ : Fin k := ⟨s₀, by omega⟩
      let r₁ : Fin k := ⟨s₀ + 1, hs₀_lt⟩
      have hr01 : r₀ ≠ r₁ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [r₀, r₁] at hv
        omega
      have hrows : M r₀ = M r₁ := by
        funext j
        simp only [M, Matrix.of_apply]
        by_cases hj : s₀ ≤ j.val
        · have hα_le : α r₀ ≤ α j := hα.monotone (Fin.mk_le_mk.mpr hj)
          have h1 : β r₁ < α j := lt_of_lt_of_le hviol hα_le
          have h0 : β r₀ < α j := lt_trans (hβ (Fin.mk_lt_mk.mpr (by omega))) h1
          simp [h0, h1]
        · have hs0_pos : 0 < s₀ := by omega
          have hprev := hmin (s₀ - 1) (by omega) (by omega)
          have hα_le : α j ≤ α ⟨s₀ - 1, by omega⟩ := hα.monotone (Fin.mk_le_mk.mpr (by omega))
          have hr0_eq : (⟨s₀ - 1 + 1, by omega⟩ : Fin k) = r₀ := by
            ext
            dsimp [r₀]
            omega
          rw [hr0_eq] at hprev
          have hle0 : α j ≤ β r₀ := le_trans hα_le hprev
          have hle1 : α j ≤ β r₁ := le_trans hle0 (le_of_lt (hβ (Fin.mk_lt_mk.mpr (by omega))))
          simp [not_lt_of_ge hle0, not_lt_of_ge hle1]
      exact Matrix.det_zero_of_row_eq hr01 hrows
  · -- Diagonal failure `α s ≤ β s`: block split at `s` gives `B₂₁ = 0` and zero col `0` of `B₂₂`.
    left
    push Not at hdiag
    rcases hdiag with ⟨s, hs⟩
    have hcast_eq : s.val + (k - s.val) = k := by
      have := s.isLt
      omega
    let e : Fin s.val ⊕ Fin (k - s.val) ≃ Fin k := finSumFinEquiv.trans (finCongr hcast_eq)
    rw [← Matrix.det_submatrix_equiv_self e M]
    set B := M.submatrix e e
    have hB21 : Matrix.toBlocks₂₁ B = 0 := by
      ext a b
      change M (Fin.cast hcast_eq (Fin.natAdd s.val a))
        (Fin.cast hcast_eq (Fin.castAdd (k - s.val) b)) = 0
      have h1 : α (Fin.cast hcast_eq (Fin.castAdd (k - s.val) b)) ≤ α s :=
        hα.monotone (Fin.le_def.mpr (by simp [Nat.le_of_lt b.isLt]))
      have h2 : β s ≤ β (Fin.cast hcast_eq (Fin.natAdd s.val a)) :=
        hβ.monotone (Fin.le_def.mpr (by simp))
      have hnot : ¬ (β (Fin.cast hcast_eq (Fin.natAdd s.val a)) <
          α (Fin.cast hcast_eq (Fin.castAdd (k - s.val) b))) :=
        not_lt_of_ge (le_trans (le_trans h1 hs) h2)
      simp [M, hnot]
    have hB22 : (Matrix.toBlocks₂₂ B).det = 0 := by
      have hkpos : 0 < k - s.val := by
        have := s.isLt
        omega
      rw [Matrix.det_eq_zero_of_column_eq_zero (⟨0, hkpos⟩ : Fin (k - s.val))]
      intro a
      change M (Fin.cast hcast_eq (Fin.natAdd s.val a))
        (Fin.cast hcast_eq (Fin.natAdd s.val ⟨0, hkpos⟩)) = 0
      have hcol : Fin.cast hcast_eq (Fin.natAdd s.val (⟨0, hkpos⟩ : Fin (k - s.val))) = s := by
        ext
        simp
      have hrow : β s ≤ β (Fin.cast hcast_eq (Fin.natAdd s.val a)) :=
        hβ.monotone (Fin.le_def.mpr (by simp))
      rw [hcol]
      simp [M, not_lt_of_ge (le_trans hs hrow)]
    rw [← Matrix.fromBlocks_toBlocks B, hB21, Matrix.det_fromBlocks_zero₂₁, hB22, mul_zero]

section FieldAlternant

variable {K : Type*} [Field K]

/-- Geometric-sum coefficient matrix `Q β j = [β < α' j.succ] * x₀ ^ (α' j.succ - 1 - β)`. -/
private def geomSumFactor {k N : ℕ} (x₀ : K) (α' : Fin (k + 2) → ℕ) :
    Matrix (Fin N) (Fin (k + 1)) K :=
  Matrix.of fun β j => if β.val < α' j.succ then x₀ ^ (α' j.succ - 1 - β.val) else 0

/-- Factor the geometric-sum minor matrix on a `(k + 1)`-element row set `S` into diagonal powers
of `x₀` and a `0`-`1` interlacing matrix. -/
private theorem orderedMinor_geomSumFactor_eq {k N : ℕ} {x₀ : K} (hx₀ : x₀ ≠ 0)
    {α' : Fin (k + 2) → ℕ} (S : Finset (Fin N)) (hScard : S.card = k + 1) :
    orderedMinor (geomSumFactor (N := N) x₀ α') S Finset.univ
        (hScard.trans (Fintype.card_fin _).symm) =
      (∏ s : Fin (k + 1), (x₀ ^ (S.orderEmbOfFin hScard s).val)⁻¹) *
        (Matrix.of fun s j : Fin (k + 1) =>
          if (S.orderEmbOfFin hScard s).val < α' j.succ then (1 : K) else 0).det *
        (∏ j : Fin (k + 1), x₀ ^ (α' j.succ - 1)) := by
  set Q : Matrix (Fin N) (Fin (k + 1)) K := geomSumFactor x₀ α'
  set eS := S.orderEmbOfFin hScard
  set M : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
    Matrix.of fun s j => if (eS s).val < α' j.succ then 1 else 0
  have hEq : orderedMinor Q S Finset.univ (hScard.trans (Fintype.card_fin _).symm) =
      (Q.submatrix eS id).det :=
    orderedMinor_eq_det_of_strictMono Q S Finset.univ _ hScard
      (fun a => Finset.orderEmbOfFin_mem S hScard a) eS.strictMono
      (fun _ => Finset.mem_univ _) strictMono_id
  rw [hEq]
  have hmat : Q.submatrix eS id =
      Matrix.diagonal (fun s : Fin (k + 1) => (x₀ ^ (eS s).val)⁻¹) * M *
        Matrix.diagonal (fun j : Fin (k + 1) => x₀ ^ (α' j.succ - 1)) := by
    ext s j
    rw [Matrix.submatrix_apply, id_eq, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Q, geomSumFactor, M, Matrix.of_apply]
    by_cases hlt : (eS s).val < α' j.succ
    · simp only [hlt, ↓reduceIte, mul_one]
      have hexp : (eS s).val + (α' j.succ - 1 - (eS s).val) = α' j.succ - 1 := by omega
      have hpow : (x₀ ^ (eS s).val)⁻¹ * x₀ ^ (α' j.succ - 1) =
          x₀ ^ (α' j.succ - 1 - (eS s).val) := by
        conv_lhs => rw [← hexp]
        rw [pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx₀), one_mul]
      exact hpow.symm
    · simp [hlt]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]

/-- Subtracting row `0` from all lower rows of a zero-shifted alternant matrix reduces its
determinant to `(∏ (x i.succ - x 0)) * (P * Q).det`, where `P` is a Vandermonde-type matrix and
`Q` collects the geometric-sum weights. -/
private theorem det_alternantMatrix_zero_elim {k : ℕ} {x : Fin (k + 2) → K}
    {α' : Fin (k + 2) → ℕ} (hα'_zero : α' 0 = 0) (hα'_mono : StrictMono α') :
    (alternantMatrix x α').det =
      (∏ i : Fin (k + 1), (x i.succ - x 0)) *
        ((Matrix.of fun (i : Fin (k + 1)) (β : Fin (α' (Fin.last (k + 1)))) =>
            x i.succ ^ β.val) *
          geomSumFactor (N := α' (Fin.last (k + 1))) (x 0) α').det := by
  set N : ℕ := α' (Fin.last (k + 1))
  set P : Matrix (Fin (k + 1)) (Fin N) K := Matrix.of fun i β => x i.succ ^ β.val
  set Q : Matrix (Fin N) (Fin (k + 1)) K := geomSumFactor (x 0) α'
  let E : Matrix (Fin (k + 2)) (Fin (k + 2)) K :=
    Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0
  have hEdet : E.det = 1 := by
    refine det_eq_one_of_isLowerTriangular_diag_one (fun i j hij => ?_) (fun i => by simp [E])
    have hne : i ≠ j := ne_of_lt hij
    have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
    simp [E, hne, hj0]
  have hEA_zero : ∀ j : Fin (k + 2), (E * alternantMatrix x α') 0 j = x 0 ^ α' j := by
    intro j
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (k + 2))]
    · simp [E, alternantMatrix]
    · intro r _ hr
      simp [E, hr.symm, hr]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hEA_succ : ∀ (i : Fin (k + 1)) (j : Fin (k + 2)),
      (E * alternantMatrix x α') i.succ j = x i.succ ^ α' j - x 0 ^ α' j := by
    intro i j
    rw [Matrix.mul_apply]
    have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
    rw [← Finset.sum_subset (Finset.subset_univ ({i.succ, 0} : Finset (Fin (k + 2))))]
    · rw [Finset.sum_pair hne]
      simp only [E, Matrix.of_apply, ↓reduceIte, hne, alternantMatrix]
      ring
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      have hne1 : i.succ ≠ r := fun h => hr.left h.symm
      simp [E, hne1, hr.right]
  have hα'_le : ∀ j : Fin (k + 1), α' j.succ ≤ N := fun j =>
    hα'_mono.monotone (Fin.le_last j.succ)
  -- Expand `(E * alternantMatrix x α').det` along column `0` (whose entries vanish below row `0`).
  have hdet_E : (alternantMatrix x α').det = (E * alternantMatrix x α').det := by
    rw [Matrix.det_mul, hEdet, one_mul]
  rw [hdet_E, Matrix.det_succ_column (E * alternantMatrix x α') 0,
    Finset.sum_eq_single (0 : Fin (k + 2))]
  · simp only [Fin.val_zero, add_zero, pow_zero, one_mul, hEA_zero 0, hα'_zero]
    have hB_eq :
        (E * alternantMatrix x α').submatrix (0 : Fin (k + 2)).succAbove
          (0 : Fin (k + 2)).succAbove =
        Matrix.diagonal (fun i : Fin (k + 1) => x i.succ - x 0) * (P * Q) := by
      ext i j
      rw [Matrix.submatrix_apply, Fin.succAbove_zero, hEA_succ, Matrix.diagonal_mul,
        Matrix.mul_apply]
      have hsum :
          ∑ β : Fin N, x i.succ ^ β.val *
            (if β.val < α' j.succ then x 0 ^ (α' j.succ - 1 - β.val) else 0) =
          ∑ β ∈ Finset.range (α' j.succ), x i.succ ^ β * x 0 ^ (α' j.succ - 1 - β) := by
        rw [← Finset.sum_subset (Finset.subset_univ
          ((Finset.univ : Finset (Fin N)).filter fun β => β.val < α' j.succ))]
        · refine Finset.sum_bij (fun β _ => β.val) ?_ ?_ ?_ ?_
          · intro β hβ
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hβ).right
          · intro β₁ _ β₂ _ h
            exact Fin.ext h
          · intro b hb
            have hblt : b < α' j.succ := Finset.mem_range.mp hb
            have hleN := hα'_le j
            exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblt⟩, rfl⟩
          · intro β hβ
            simp [(Finset.mem_filter.mp hβ).right]
        · intro β _ hβ
          have hnot : ¬ (β.val < α' j.succ) := by simpa [Finset.mem_filter] using hβ
          simp [hnot]
      change x i.succ ^ α' j.succ - x 0 ^ α' j.succ =
        (x i.succ - x 0) * ∑ β : Fin N, P i β * Q β j
      dsimp only [P, Q, geomSumFactor, Matrix.of_apply]
      rw [hsum, mul_comm, geom_sum₂_mul]
    rw [hB_eq, Matrix.det_mul, Matrix.det_diagonal]
  · intro i _ hi
    obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
    rw [hEA_succ i' 0, hα'_zero, pow_zero, pow_zero, sub_self, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end FieldAlternant

section OrderedFieldAlternant

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Strict positivity of square generalized `ℕ`-exponent alternant determinants. -/
theorem det_alternantMatrix_pos :
    ∀ {n : ℕ} {x : Fin n → K} {α : Fin n → ℕ},
      (∀ i, 0 < x i) → StrictMono x → StrictMono α →
      0 < (alternantMatrix x α).det
  | 0, _, _, _, _, _ => by
    rw [Matrix.det_isEmpty]
    exact zero_lt_one
  | 1, x, α, hxpos, _, _ => by
    rw [Matrix.det_fin_one]
    exact pow_pos (hxpos 0) _
  | k + 2, x, α, hxpos, hx, hα => by
    -- Shift exponents down by `α 0`, factoring out `∏ x i ^ α 0 > 0`.
    let α' : Fin (k + 2) → ℕ := fun j => α j - α 0
    have hα'_zero : α' 0 = 0 := Nat.sub_self _
    have hα'_mono : StrictMono α' := fun a _ hab =>
      Nat.sub_lt_sub_right (hα.monotone (Fin.zero_le a)) (hα hab)
    have hfactor0 : alternantMatrix x α =
        Matrix.diagonal (fun i => x i ^ α 0) * alternantMatrix x α' := by
      ext i j
      simp only [Matrix.diagonal_mul, alternantMatrix, Matrix.of_apply, ← pow_add, α']
      rw [Nat.add_sub_of_le (hα.monotone (Fin.zero_le j))]
    rw [hfactor0, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_pos (Finset.prod_pos fun i _ => pow_pos (hxpos i) _) ?_
    -- Eliminate row `0` and apply Cauchy–Binet to `P * Q`.
    rw [det_alternantMatrix_zero_elim hα'_zero hα'_mono]
    refine mul_pos (Finset.prod_pos fun i _ => sub_pos.mpr (hx (Fin.succ_pos i))) ?_
    set N : ℕ := α' (Fin.last (k + 1))
    set P : Matrix (Fin (k + 1)) (Fin N) K := Matrix.of fun i β => x i.succ ^ β.val
    set Q : Matrix (Fin N) (Fin (k + 1)) K := geomSumFactor (x 0) α'
    have hα'_pos : ∀ j : Fin (k + 1), 0 < α' j.succ := fun j =>
      hα'_zero ▸ hα'_mono (Fin.succ_pos j)
    have hα'_le : ∀ j : Fin (k + 1), α' j.succ ≤ N := fun j =>
      hα'_mono.monotone (Fin.le_last j.succ)
    rw [← orderedMinor_univ (P * Q)]
    have hP_pos :
        ∀ (S : Finset (Fin N)) (hS : (Finset.univ : Finset (Fin (k + 1))).card = S.card),
        0 < orderedMinor P Finset.univ S hS := by
      intro S hS
      have hScard : S.card = k + 1 := by simpa [Fintype.card_fin] using hS.symm
      let eS := S.orderEmbOfFin hScard
      have hEq : orderedMinor P Finset.univ S hS =
          (alternantMatrix (x ∘ Fin.succ) (fun s : Fin (k + 1) => (eS s).val)).det :=
        orderedMinor_eq_det_of_strictMono P Finset.univ S hS (Fintype.card_fin _)
          (fun _ => Finset.mem_univ _) strictMono_id
          (fun b => Finset.orderEmbOfFin_mem S hScard b) eS.strictMono
      rw [hEq]
      exact det_alternantMatrix_pos (fun i => hxpos i.succ)
        (fun _ _ h => hx (Fin.succ_lt_succ_iff.mpr h))
        (fun _ _ h => eS.strictMono h)
    have hQ_nn : ∀ (S : Finset (Fin N)) (hS : (Finset.univ : Finset (Fin (k + 1))).card = S.card),
        0 ≤ orderedMinor Q S Finset.univ (hS.symm.trans rfl) := by
      intro S hS
      have hScard : S.card = k + 1 := by simpa [Fintype.card_fin] using hS.symm
      rw [orderedMinor_congr Q rfl rfl (hS.symm.trans rfl)
          (hScard.trans (Fintype.card_fin _).symm),
        orderedMinor_geomSumFactor_eq (ne_of_gt (hxpos 0)) S hScard]
      have hR := det_interlacing_step_zero_or_one (R := K)
        (fun _ _ h => (S.orderEmbOfFin hScard).strictMono h)
        (fun _ _ h => hα'_mono (Fin.succ_lt_succ_iff.mpr h))
      have hRnn : 0 ≤ (Matrix.of fun s j : Fin (k + 1) =>
          if (S.orderEmbOfFin hScard s).val < α' j.succ then (1 : K) else 0).det := by
        rcases hR with h0 | h1
        · rw [h0]
        · rw [h1]
          exact zero_le_one
      exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ =>
        inv_nonneg.mpr (le_of_lt (pow_pos (hxpos 0) _))) hRnn)
        (Finset.prod_nonneg fun _ _ => le_of_lt (pow_pos (hxpos 0) _))
    -- The top-exponent witness `S₀ = {α' j.succ - 1}` yields a strictly positive Cauchy–Binet term.
    let f₀ : Fin (k + 1) → Fin N := fun j =>
      ⟨α' j.succ - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (hα'_pos j) Nat.one_pos) (hα'_le j)⟩
    have hf₀_mono : StrictMono f₀ := fun a _ hab =>
      Fin.mk_lt_mk.mpr (Nat.sub_lt_sub_right (hα'_pos a)
        (hα'_mono (Fin.succ_lt_succ_iff.mpr hab)))
    let S₀ : Finset (Fin N) := Finset.univ.image f₀
    have hS0_card : S₀.card = k + 1 := by
      rw [Finset.card_image_of_injective _ hf₀_mono.injective, Finset.card_univ, Fintype.card_fin]
    have hS0_emb : S₀.orderEmbOfFin hS0_card = OrderEmbedding.ofStrictMono f₀ hf₀_mono := by
      have h := Finset.orderEmbOfFin_unique hS0_card
        (fun a => Finset.mem_image_of_mem f₀ (Finset.mem_univ a)) hf₀_mono
      ext a
      exact congrArg Fin.val (congrFun h a).symm
    have hIS0 : (Finset.univ : Finset (Fin (k + 1))).card = S₀.card := by
      simpa [Fintype.card_fin] using hS0_card.symm
    have hQ0_pos : 0 < orderedMinor Q S₀ Finset.univ (hIS0.symm.trans rfl) := by
      rw [orderedMinor_congr Q rfl rfl _ (hS0_card.trans (Fintype.card_fin _).symm),
        orderedMinor_geomSumFactor_eq (ne_of_gt (hxpos 0)) S₀ hS0_card]
      have hR1 : (Matrix.of fun s j : Fin (k + 1) =>
          if (S₀.orderEmbOfFin hS0_card s).val < α' j.succ then (1 : K) else 0).det = 1 := by
        rw [← Matrix.det_transpose]
        refine det_eq_one_of_isLowerTriangular_diag_one (fun j s hjs => ?_) (fun s => ?_)
        · simp only [Matrix.transpose_apply, Matrix.of_apply, hS0_emb,
            OrderEmbedding.coe_ofStrictMono, f₀]
          have hnot : ¬ (α' s.succ - 1 < α' j.succ) :=
            Nat.not_lt.mpr (Nat.le_sub_one_of_lt (hα'_mono (Fin.succ_lt_succ_iff.mpr hjs)))
          simp [hnot]
        · simp only [Matrix.transpose_apply, Matrix.of_apply, hS0_emb,
            OrderEmbedding.coe_ofStrictMono, f₀]
          simp [Nat.sub_lt (hα'_pos s) Nat.one_pos]
      rw [hR1]
      exact mul_pos (mul_pos (Finset.prod_pos fun _ _ => inv_pos.mpr (pow_pos (hxpos 0) _))
        zero_lt_one) (Finset.prod_pos fun _ _ => pow_pos (hxpos 0) _)
    have hle := single_le_orderedMinor_mul P Q Finset.univ Finset.univ rfl S₀ hIS0
      (fun S hS => mul_nonneg (le_of_lt (hP_pos S hS)) (hQ_nn S hS))
    exact lt_of_lt_of_le (mul_pos (hP_pos S₀ hIS0) hQ0_pos) hle

/-- Total positivity of rectangular generalized `ℕ`-exponent alternant matrices. -/
theorem isTotallyPositive_alternantMatrix {m n : ℕ} {x : Fin m → K} {α : Fin n → ℕ}
    (hxpos : ∀ i, 0 < x i) (hx : StrictMono x) (hα : StrictMono α) :
    IsTotallyPositive (alternantMatrix x α) := by
  intro I J hIJ _
  unfold orderedMinor
  have hsub : (alternantMatrix x α).submatrix (I.orderEmbOfFin rfl)
      (J.orderEmbOfFin hIJ.symm) =
      alternantMatrix (x ∘ I.orderEmbOfFin rfl) (α ∘ J.orderEmbOfFin hIJ.symm) := rfl
  rw [hsub]
  exact det_alternantMatrix_pos (fun a => hxpos _)
    (fun _ _ h => hx ((I.orderEmbOfFin rfl).strictMono h))
    (fun _ _ h => hα ((J.orderEmbOfFin hIJ.symm).strictMono h))

/-- Strict Vandermonde total positivity for strictly increasing positive nodes. -/
theorem isTotallyPositive_vandermonde {n : ℕ} {x : Fin n → K}
    (hxpos : ∀ i, 0 < x i) (hx : StrictMono x) :
    IsTotallyPositive (Matrix.vandermonde x) := by
  have heq : Matrix.vandermonde x = alternantMatrix x Fin.val := by
    ext i j
    simp [Matrix.vandermonde, alternantMatrix]
  rw [heq]
  exact isTotallyPositive_alternantMatrix hxpos hx Fin.val_strictMono

end OrderedFieldAlternant

end AlternantAndVandermonde

/-! ### 3. Cauchy determinant formula and total positivity -/

section Cauchy

private theorem prod_lt_pairs_succ {R : Type*} [CommRing R] {d : ℕ} (f : Fin (d + 1) → R) :
    ∏ r : Fin (d + 1), ∏ r' ∈ Finset.univ.filter (r < ·), (f r' - f r) =
      (∏ r' : Fin d, (f r'.succ - f 0)) *
        ∏ r : Fin d, ∏ r' ∈ Finset.univ.filter (r < ·), (f r'.succ - f r.succ) := by
  rw [Fin.prod_univ_succ]
  congr 1
  · symm
    refine Finset.prod_bij (fun r' _ => r'.succ)
      (fun r' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos r'⟩)
      (fun _ _ _ _ h => Fin.succ_injective _ h)
      (fun r' hr' => ?_) (fun _ _ => rfl)
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (Finset.mem_filter.mp hr').right)
    exact ⟨k, Finset.mem_univ k, rfl⟩
  · refine Finset.prod_congr rfl fun r _ => ?_
    symm
    refine Finset.prod_bij (fun r' _ => r'.succ)
      (fun r' hr' =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr
          (Finset.mem_filter.mp hr').right⟩)
      (fun _ _ _ _ h => Fin.succ_injective _ h)
      (fun r' hr' => ?_) (fun _ _ => rfl)
    have hlt : r.succ < r' := (Finset.mem_filter.mp hr').right
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr
      (ne_of_gt (lt_of_le_of_lt (Fin.zero_le r.succ) hlt))
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, Fin.succ_lt_succ_iff.mp hlt⟩, rfl⟩

private theorem det_ordCauchyMatrix_div {K : Type*} [Field K] {d : ℕ} (x y : Fin d → K)
    (hxy : ∀ r s, x r + y s ≠ 0) :
    (ordCauchyMatrix x y).det =
      (∏ r : Fin d, ∏ r' ∈ Finset.univ.filter (r < ·), (x r' - x r)) *
      (∏ s : Fin d, ∏ s' ∈ Finset.univ.filter (s < ·), (y s' - y s)) /
      ∏ r : Fin d, ∏ s : Fin d, (x r + y s) := by
  induction d with
  | zero =>
    simp only [Matrix.det_isEmpty, Finset.univ_eq_empty, Finset.prod_empty, mul_one, div_one]
  | succ d ih =>
    -- Subtract row `0` via `L`, then clear row `0` past column `0` via `U`.
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) K := ordCauchyMatrix x y
    let L : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
      Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0
    let U : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
      Matrix.of fun i j =>
        if i = j then 1 else if i = 0 then -((x 0 + y 0) * (x 0 + y j)⁻¹) else 0
    have hL_det : L.det = 1 :=
      det_eq_one_of_isLowerTriangular_diag_one
        (fun i j (hij : i < j) => by
          simp [L, ne_of_lt hij, ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)])
        (fun i => by simp [L])
    have hU_det : U.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular fun i j (hij : j < i) => by
        simp [U, ne_of_gt hij, ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hij)]]
      simp [U]
    have hLM0 (s : Fin (d + 1)) : (L * M) 0 s = (x 0 + y s)⁻¹ := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have htail : ∑ k : Fin d, L 0 k.succ * M k.succ s = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [L, (Fin.succ_ne_zero k).symm]
      rw [htail, add_zero]
      simp [L, M, ordCauchyMatrix]
    have hLMs (r : Fin d) (s : Fin (d + 1)) :
        (L * M) r.succ s = (x r.succ + y s)⁻¹ - (x 0 + y s)⁻¹ := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ,
        Finset.sum_eq_single_of_mem r (Finset.mem_univ r) fun k _ hkr => by simp [L, hkr.symm]]
      simp only [L, M, ordCauchyMatrix, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte]
      ring
    have hA00 : (L * M * U) 0 0 = (x 0 + y 0)⁻¹ := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ, hLM0]
      have htail : ∑ k : Fin d, (L * M) 0 k.succ * U k.succ 0 = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [U]
      rw [htail, add_zero]
      simp [U]
    have hLMU_succ (i : Fin (d + 1)) (s : Fin d) :
        (L * M * U) i s.succ =
          -(L * M) i 0 * ((x 0 + y 0) * (x 0 + y s.succ)⁻¹) + (L * M) i s.succ := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ,
        Finset.sum_eq_single_of_mem s (Finset.mem_univ s) fun k _ hks => by simp [U, hks]]
      simp only [U, Matrix.of_apply, (Fin.succ_ne_zero s).symm, ↓reduceIte]
      ring
    have hA0s (s : Fin d) : (L * M * U) 0 s.succ = 0 := by
      rw [hLMU_succ, hLM0, hLM0]
      field_simp [hxy 0 0, hxy 0 s.succ]
      ring
    have hAss (r s : Fin d) : (L * M * U) r.succ s.succ =
        ((x r.succ - x 0) / (x r.succ + y 0)) * ((y s.succ - y 0) / (x 0 + y s.succ)) *
          (x r.succ + y s.succ)⁻¹ := by
      rw [hLMU_succ, hLMs r 0, hLMs r s.succ]
      field_simp [hxy 0 0, hxy 0 s.succ, hxy r.succ 0, hxy r.succ s.succ]
      ring
    -- Factor out the `(0, 0)` pivot and diagonal scalings, then apply the inductive hypothesis.
    have hdet_eq : M.det = (x 0 + y 0)⁻¹ * ((L * M * U).submatrix Fin.succ Fin.succ).det := by
      have h1 : M.det = (L * M * U).det := by
        rw [Matrix.det_mul, Matrix.det_mul, hL_det, hU_det, one_mul, mul_one]
      rw [h1, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have htail : ∑ s : Fin d, (-1 : K) ^ (s.succ : ℕ) * (L * M * U) 0 s.succ *
          ((L * M * U).submatrix Fin.succ s.succ.succAbove).det = 0 :=
        Finset.sum_eq_zero fun s _ => by rw [hA0s s, mul_zero, zero_mul]
      rw [htail, add_zero, hA00, Fin.val_zero, pow_zero, one_mul]
      rfl
    let α : Fin d → K := fun r => (x r.succ - x 0) / (x r.succ + y 0)
    let β : Fin d → K := fun s => (y s.succ - y 0) / (x 0 + y s.succ)
    have hsub : (L * M * U).submatrix Fin.succ Fin.succ =
        Matrix.diagonal α * ordCauchyMatrix (x ∘ Fin.succ) (y ∘ Fin.succ) * Matrix.diagonal β := by
      ext r s
      rw [Matrix.submatrix_apply, hAss r s, Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [α, β, ordCauchyMatrix, Matrix.of_apply, Function.comp_apply]
      ring
    change M.det = _
    rw [hdet_eq, hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      ih (x ∘ Fin.succ) (y ∘ Fin.succ) (fun r s => hxy r.succ s.succ)]
    have hprod_xy : ∏ r : Fin (d + 1), ∏ s : Fin (d + 1), (x r + y s) =
        (x 0 + y 0) * (∏ s : Fin d, (x 0 + y s.succ)) * (∏ r : Fin d, (x r.succ + y 0)) *
          ∏ r : Fin d, ∏ s : Fin d, (x r.succ + y s.succ) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have hinner : ∏ r : Fin d, ∏ s : Fin (d + 1), (x r.succ + y s) =
          (∏ r : Fin d, (x r.succ + y 0)) * ∏ r : Fin d, ∏ s : Fin d, (x r.succ + y s.succ) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun r _ => Fin.prod_univ_succ _
      rw [hinner]
      ring
    rw [prod_lt_pairs_succ x, prod_lt_pairs_succ y, hprod_xy]
    simp only [α, β, Function.comp_apply, Finset.prod_div_distrib]
    have hd00 : x 0 + y 0 ≠ 0 := hxy 0 0
    have hdx : ∏ r : Fin d, (x r.succ + y 0) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ => hxy r.succ 0
    have hdy : ∏ s : Fin d, (x 0 + y s.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ => hxy 0 s.succ
    have hdxy : ∏ r : Fin d, ∏ s : Fin d, (x r.succ + y s.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ =>
        Finset.prod_ne_zero_iff.mpr fun s _ => hxy r.succ s.succ
    field_simp

/-- **Cauchy's double-alternant determinant formula** over any field `K`, proved by inductive
Gaussian row and column elimination. -/
theorem det_ordCauchyMatrix {K : Type*} [Field K] {n : ℕ} (x y : Fin n → K)
    (hxy : ∀ i j, x i + y j ≠ 0) :
    (ordCauchyMatrix x y).det * (∏ i : Fin n, ∏ j : Fin n, (x i + y j)) =
      (∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.fst < p.snd),
        (x p.snd - x p.fst)) *
      (∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.fst < p.snd),
        (y p.snd - y p.fst)) := by
  have hden : (∏ i : Fin n, ∏ j : Fin n, (x i + y j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => hxy i j
  have hprod : ∀ f : Fin n → K,
      (∏ r : Fin n, ∏ r' ∈ Finset.univ.filter (r < ·), (f r' - f r)) =
        ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.fst < p.snd),
          (f p.snd - f p.fst) := fun f => by
    rw [Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Finset.prod_filter]
  rw [det_ordCauchyMatrix_div x y hxy, div_mul_cancel₀ _ hden, hprod x, hprod y]

/-- Total positivity of rectangular Cauchy matrices for strictly increasing `x, y` with
`0 < x i + y j`. -/
theorem isTotallyPositive_ordCauchyMatrix {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m n : ℕ} {x : Fin m → K} {y : Fin n → K}
    (hx : StrictMono x) (hy : StrictMono y) (hxy : ∀ i j, 0 < x i + y j) :
    IsTotallyPositive (ordCauchyMatrix x y) := by
  intro I J hIJ _
  unfold orderedMinor
  let x' : Fin I.card → K := x ∘ I.orderEmbOfFin rfl
  let y' : Fin I.card → K := y ∘ J.orderEmbOfFin hIJ.symm
  have hsub : (ordCauchyMatrix x y).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm) =
      ordCauchyMatrix x' y' := rfl
  rw [hsub]
  have hdet := det_ordCauchyMatrix x' y' (fun a b => ne_of_gt (hxy _ _))
  have hden : 0 < ∏ i : Fin I.card, ∏ j : Fin I.card, (x' i + y' j) :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => hxy _ _
  have hnum1 : 0 < ∏ p ∈ (Finset.univ : Finset (Fin I.card × Fin I.card)).filter
      (fun p => p.fst < p.snd), (x' p.snd - x' p.fst) :=
    Finset.prod_pos fun p hp => sub_pos.mpr
      (hx ((I.orderEmbOfFin rfl).strictMono (Finset.mem_filter.mp hp).right))
  have hnum2 : 0 < ∏ p ∈ (Finset.univ : Finset (Fin I.card × Fin I.card)).filter
      (fun p => p.fst < p.snd), (y' p.snd - y' p.fst) :=
    Finset.prod_pos fun p hp => sub_pos.mpr
      (hy ((J.orderEmbOfFin hIJ.symm).strictMono (Finset.mem_filter.mp hp).right))
  have hprod : 0 < (ordCauchyMatrix x' y').det *
      (∏ i : Fin I.card, ∏ j : Fin I.card, (x' i + y' j)) :=
    hdet.symm ▸ mul_pos hnum1 hnum2
  exact pos_of_mul_pos_left hprod (le_of_lt hden)

end Cauchy

/-! ### 4. Pascal matrix minors, determinant, and total positivity -/

section Pascal

private theorem det_shiftedPascal {R : Type*} [CommRing R] :
    ∀ (k b : ℕ),
      (Matrix.of fun (i j : Fin k) => ((b + i.val + j.val).choose i.val : R)).det = 1
  | 0, _ => Matrix.det_isEmpty
  | k + 1, b => by
    set M : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
      Matrix.of fun i j => ((b + i.val + j.val).choose i.val : R)
    -- Right-multiply by unit upper-bidiagonal `U` subtracting column `j` from column `j + 1`.
    let U : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
      Matrix.of fun i j => if i = j then 1 else if j.val = i.val + 1 then -1 else 0
    have hUdet : U.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular (fun i j hij => by
        have hne : i ≠ j := ne_of_gt hij
        have hnv : j.val ≠ i.val + 1 := by
          have : j.val < i.val := hij
          omega
        simp [U, hne, hnv])]
      simp [U]
    have hMU_col0 : ∀ i : Fin (k + 1), (M * U) i 0 = M i 0 := fun i => by
      rw [Matrix.mul_apply,
        Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) fun x _ hx => by simp [U, hx]]
      simp [U]
    have hMU_colSucc : ∀ (i : Fin (k + 1)) (j : Fin k),
        (M * U) i j.succ = M i j.succ - M i j.castSucc := fun i j => by
      rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ {j.succ, j.castSucc})]
      · have hne : j.succ ≠ j.castSucc := Fin.ne_of_val_ne (by simp)
        rw [Finset.sum_pair hne]
        simp only [U, Matrix.of_apply, ↓reduceIte, hne.symm, Fin.val_succ, Fin.val_castSucc]
        ring
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        have hnv : j.val ≠ x.val := fun hv => hx.right (Fin.ext hv.symm)
        simp [U, hx.left, hnv]
    have hMU_row0 : ∀ j : Fin (k + 1), (M * U) 0 j = if j = 0 then 1 else 0 :=
      Fin.cases (by simp [hMU_col0, M]) fun j' => by simp [hMU_colSucc, M]
    have hMU_succ : ∀ (i j : Fin k),
        (M * U) i.succ j.succ = (((b + 1) + i.val + j.val).choose i.val : R) := fun i j => by
      rw [hMU_colSucc]
      simp only [M, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
      have hch : (b + (i.val + 1) + (j.val + 1)).choose (i.val + 1) =
          (b + (i.val + 1) + j.val).choose i.val + (b + (i.val + 1) + j.val).choose (i.val + 1) :=
        Nat.choose_succ_succ (b + (i.val + 1) + j.val) i.val
      have heq : b + (i.val + 1) + j.val = (b + 1) + i.val + j.val := by omega
      rw [hch, heq]
      push_cast
      ring
    have hdet_U : M.det = (M * U).det := by rw [Matrix.det_mul, hUdet, mul_one]
    rw [hdet_U, Matrix.det_succ_row_zero (M * U),
      Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) fun j _ hj => by simp [hMU_row0 j, hj]]
    simp only [Fin.val_zero, pow_zero, one_mul, hMU_row0 0, ↓reduceIte]
    have hsub : (M * U).submatrix Fin.succ (0 : Fin (k + 1)).succAbove =
        Matrix.of fun (i j : Fin k) => (((b + 1) + i.val + j.val).choose i.val : R) := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hMU_succ, Matrix.of_apply]
    rw [hsub]
    exact det_shiftedPascal k (b + 1)

/-- Every initial-contiguous minor of the Pascal matrix equals `1` over any commutative ring. -/
theorem orderedMinor_pascalMatrix_initial {R : Type*} [CommRing R] {m n : ℕ}
    (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card)
    (hIc : IsContiguousFinset I) (hJc : IsContiguousFinset J)
    (hinit : IsInitialFinset I ∨ IsInitialFinset J) :
    orderedMinor (pascalMatrix R m n) I J hIJ = 1 := by
  have hrow0 : ∀ {p q : ℕ} (b k : ℕ) (hk : 0 + k ≤ p) (hb : b + k ≤ q),
      orderedMinor (pascalMatrix R p q) (blockFinset 0 k) (blockFinset b k)
        (by rw [card_blockFinset _ _ hk, card_blockFinset _ _ hb]) = 1 := by
    intro p q b k hk hb
    rw [orderedMinor_blockFinset (pascalMatrix R p q) 0 b k hk hb]
    have hsub : (pascalMatrix R p q).submatrix
        (fun r : Fin k => ⟨0 + r.val, by omega⟩) (fun c : Fin k => ⟨b + c.val, by omega⟩) =
        Matrix.of fun (i j : Fin k) => ((b + i.val + j.val).choose i.val : R) := by
      ext i j
      simp only [pascalMatrix, Matrix.submatrix_apply, Matrix.of_apply, Nat.zero_add]
      congr 2
      omega
    rw [hsub]
    exact det_shiftedPascal k b
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · exact orderedMinor_eq_one_of_eq_empty (pascalMatrix R m n) hIJ rfl
  · rcases exists_orderedMinor_blockFinset_of_isContiguous (pascalMatrix R m n)
        hIJ hIne hIc hJc with ⟨a, b, ha, hb, _, hiI, hiJ, hEq⟩
    rw [hEq]
    rcases hinit with hinitI | hinitJ
    · obtain rfl := hiI hinitI
      exact hrow0 b I.card ha hb
    · obtain rfl := hiJ hinitJ
      have hT : (pascalMatrix R m n).transpose = pascalMatrix R n m := by
        ext i j
        simp only [pascalMatrix, Matrix.transpose_apply, Matrix.of_apply]
        rw [Nat.add_comm j.val i.val, Nat.choose_symm_add]
      rw [← Matrix.transpose_transpose (pascalMatrix R m n), orderedMinor_transpose, hT]
      exact hrow0 a I.card hb ha

/-- Every square Pascal matrix has determinant `1` over any commutative ring. -/
theorem det_pascalMatrix (R : Type*) [CommRing R] (n : ℕ) : (pascalMatrix R n n).det = 1 := by
  rw [← orderedMinor_univ]
  exact orderedMinor_pascalMatrix_initial Finset.univ Finset.univ rfl
    (fun _ _ _ _ _ _ _ => Finset.mem_univ _)
    (fun _ _ _ _ _ _ _ => Finset.mem_univ _)
    (Or.inl fun _ _ _ _ => Finset.mem_univ _)

/-- Every rectangular Pascal matrix over a linearly ordered field is totally positive. -/
theorem isTotallyPositive_pascalMatrix (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (m n : ℕ) : IsTotallyPositive (pascalMatrix K m n) := by
  rw [isTotallyPositive_iff_initialContiguous]
  intro I J hIJ _ hIc hJc hinit
  rw [orderedMinor_pascalMatrix_initial I J hIJ hIc hJc hinit]
  exact zero_lt_one

end Pascal

end Cslib.LinearAlgebra.TotalPositivity
