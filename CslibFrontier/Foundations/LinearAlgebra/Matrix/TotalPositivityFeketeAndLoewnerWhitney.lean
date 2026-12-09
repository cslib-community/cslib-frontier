/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Vandermonde

import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Bareiss
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyBinet
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin

/-!
# Ordered-field total positivity, Fekete, Gasca–Peña, and Loewner–Whitney

Purely algebraic, strictly zero-`Real` theory of square ordered minors, totally positive and
totally nonnegative matrices over arbitrary linearly ordered fields, contiguous and initial-minor
positivity criteria, unique elementary bidiagonal factorizations, sign-variation diminishing
theorems, and canonical totally positive matrix families.

## Relationship to Mathlib and sibling modules

* Mathlib's `Matrix.IsTotallyNonneg` (`Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg`)
  applies only to square matrices `Matrix ι ι R`, whereas `IsTotallyNonnegative` and
  `IsTotallyPositive` here cover rectangular `m × n` matrices (`Matrix (Fin m) (Fin n) R`) needed
  for rectangular Cauchy–Binet product closure (`IsTotallyNonnegative.mul`, `IsTotallyPositive.mul`)
  and rectangular Schoenberg–Gantmacher–Krein variation-diminishing (`maxSignChanges_mulVec_le`,
  `strictSignChanges_mulVec_le`).
* In `CslibFrontier/Foundations/Data/Matrix/TotallyRegular.lean`, `Matrix.cauchy` uses the
  subtraction convention `(x i - y j)⁻¹` for superregularity, while `Matrix.det_cauchy` already
  proves the additive `(x r + y s)⁻¹` determinant identity on `Fin d × Fin d`. Here
  `ordCauchyMatrix` packages the rectangular `(x i + y j)⁻¹` matrix on `Fin m × Fin n`, and
  `det_ordCauchyMatrix` delegates directly to `Matrix.det_cauchy` via private import (clearing the
  nonzero denominator product and flattening the triangular pair product).
* Internally, this module reuses `Matrix.det_cauchy` from `TotallyRegular.lean`,
  `Matrix.det_mul_eq_sum_powersetCard` from `CauchyBinet.lean`,
  `Matrix.border` / `Matrix.det_mul_det_fromBlocks_fin2` from `Bareiss.lean`, and
  `Matrix.exists_submatrix_det_ne_zero` from `KroneckerRank.lean` via private imports, keeping the
  public import surface strictly `CslibFrontier.Init` and Mathlib. Symmetric `pascalMatrix`
  (`C(i + j, i)`, strictly TP with unit initial minors) complements the binomial determinant
  nonnegativity in `LindstromGesselViennotAndJacobiTrudi.lean` (under
  `CslibFrontier/Foundations/Combinatorics/`).

## Main definitions

* `Cslib.LinearAlgebra.TotalPositivity.orderedMinor`: square ordered minor of a matrix on equal-size
  row and column finsets.
* `Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive`,
  `Cslib.LinearAlgebra.TotalPositivity.IsTotallyNonnegative`: strict and weak total positivity.
* `Cslib.LinearAlgebra.TotalPositivity.IsContiguousFinset`,
  `Cslib.LinearAlgebra.TotalPositivity.IsInitialFinset`: contiguous and initial index sets.
* `Cslib.LinearAlgebra.TotalPositivity.lowerJacobiShear`,
  `Cslib.LinearAlgebra.TotalPositivity.upperJacobiShear`,
  `Cslib.LinearAlgebra.TotalPositivity.LoewnerWhitneyData`,
  `Cslib.LinearAlgebra.TotalPositivity.LoewnerWhitneyData.toMatrix`: elementary Jacobi bidiagonal
  shears and Neville / Loewner–Whitney factorization data.
* `Cslib.LinearAlgebra.TotalPositivity.boolSignFlips`,
  `Cslib.LinearAlgebra.TotalPositivity.strictSignChanges`,
  `Cslib.LinearAlgebra.TotalPositivity.maxSignChanges`: minimum (`S⁻`) and maximum (`S⁺`) sign
  variation counts.
* `Cslib.LinearAlgebra.TotalPositivity.alternantMatrix`,
  `Cslib.LinearAlgebra.TotalPositivity.ordCauchyMatrix`,
  `Cslib.LinearAlgebra.TotalPositivity.pascalMatrix`: generalized alternant, Cauchy, and Pascal
  matrix families.

## Main results

* `Cslib.LinearAlgebra.TotalPositivity.orderedMinor_mul`: all-`CommRing` Cauchy–Binet formula for
  ordered minors.
* `Cslib.LinearAlgebra.TotalPositivity.desnanot_jacobi_det`: all-`CommRing` Desnanot–Jacobi /
  Sylvester determinantal condensation identity.
* `Cslib.LinearAlgebra.TotalPositivity.IsTotallyNonnegative.mul`,
  `Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.mul`,
  `Cslib.LinearAlgebra.TotalPositivity.exists_isTotallyPositive_mul_not_of_lt`,
  `Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.checkerboard_inv`: closure laws for
  total positivity and nonnegativity, sharpness of the `min m n ≤ p` inner-dimension condition, and
  checkerboard-signed inverse preservation.
* `Cslib.LinearAlgebra.TotalPositivity.card_initialContiguousPairs`,
  `Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_iff_contiguous`,
  `Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_iff_initialContiguous`,
  `Cslib.LinearAlgebra.TotalPositivity.exists_contiguous_nonneg_not_isTotallyNonnegative`: exact
  `m * n` count of initial-contiguous minors, Fekete's contiguous-minor criterion, the Gasca–Peña
  initial-minor criterion, and `3 × 3` counterexamples showing failure for weak total nonnegativity.
* `Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_iff_loewnerWhitney`,
  `Cslib.LinearAlgebra.TotalPositivity.LoewnerWhitneyData.eq_of_toMatrix_eq`,
  `Cslib.LinearAlgebra.TotalPositivity.LoewnerWhitneyData.isTotallyNonnegative`: Loewner–Whitney
  unique elementary bidiagonal factorization.
* `Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.maxSignChanges_mulVec_le`,
  `Cslib.LinearAlgebra.TotalPositivity.IsTotallyNonnegative.strictSignChanges_mulVec_le`:
  Schoenberg–Gantmacher–Krein strong and weak variation-diminishing theorems over every ordered
  field.
* `Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_vandermonde`,
  `Cslib.LinearAlgebra.TotalPositivity.det_alternantMatrix_pos`,
  `Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_alternantMatrix`,
  `Cslib.LinearAlgebra.TotalPositivity.det_ordCauchyMatrix`,
  `Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_ordCauchyMatrix`,
  `Cslib.LinearAlgebra.TotalPositivity.orderedMinor_pascalMatrix_initial`,
  `Cslib.LinearAlgebra.TotalPositivity.det_pascalMatrix`,
  `Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_pascalMatrix`: strict total positivity of
  Vandermonde, generalized `ℕ`-exponent alternant, Cauchy, and Pascal matrices.

## References

* A.-L. Cauchy (1812, 1841) and J. P. M. Binet (1812), Cauchy–Binet formula and Cauchy determinant
  (exact locators not verified offline).
* P. Desnanot (1819), C. G. J. Jacobi (1833), and J. J. Sylvester (1851), determinantal
  condensation identity (exact locators not verified offline).
* M. Fekete, *Rend. Circ. Mat. Palermo* (1912), contiguous-minor criterion for strict total
  positivity (exact locators not verified offline).
* I. J. Schoenberg, *Math. Z.* (1930), and F. R. Gantmacher & M. G. Krein (1937/1950),
  variation-diminishing properties of totally positive and totally nonnegative matrices
  (exact locators not verified offline).
* A. M. Whitney, *J. Analyse Math.* (1952), and C. Loewner, *Math. Z.* (1955), elementary
  bidiagonal factorization of totally positive matrices (exact locators not verified offline).
* M. Gasca & J. M. Peña, *Linear Algebra Appl.* (1992), initial-minor criterion and Neville
  elimination for total positivity (exact locators not verified offline).
-/

assert_not_exists Real

public section

namespace Cslib.LinearAlgebra.TotalPositivity

open Finset _root_.Matrix
open scoped BigOperators

/-! ### 1. Square ordered minors, Cauchy–Binet, Desnanot–Jacobi, & TP/TN closure -/

/-- The square `I.card × I.card` minor of `M : Matrix (Fin m) (Fin n) R` on rows `I` and columns
`J` (`hIJ : I.card = J.card`), both enumerated in strictly increasing order on `Fin I.card`. -/
@[expose] def orderedMinor {R : Type*} [CommRing R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (I : Finset (Fin m)) (J : Finset (Fin n))
    (hIJ : I.card = J.card) : R :=
  (M.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det

private theorem orderEmbOfFin_cast {α : Type*} [LinearOrder α] (s : Finset α) {k l : ℕ}
    (hk : s.card = k) (hl : s.card = l) (a : Fin l) :
    s.orderEmbOfFin hk (finCongr (hl.symm.trans hk) a) = s.orderEmbOfFin hl a := by
  have h : (fun x : Fin l => s.orderEmbOfFin hk (finCongr (hl.symm.trans hk) x)) =
      s.orderEmbOfFin hl :=
    Finset.orderEmbOfFin_unique hl (fun x => Finset.orderEmbOfFin_mem s hk _)
      (fun x y hxy => (s.orderEmbOfFin hk).strictMono (Fin.cast_strictMono (hl.symm.trans hk) hxy))
  exact congrFun h a

private theorem orderedMinor_eq_det_of_strictMono {R : Type*} [CommRing R] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (I : Finset (Fin m)) (J : Finset (Fin n))
    (hIJ : I.card = J.card) (hIk : I.card = k)
    {f : Fin k → Fin m} (hf_mem : ∀ a, f a ∈ I) (hf_mono : StrictMono f)
    {g : Fin k → Fin n} (hg_mem : ∀ b, g b ∈ J) (hg_mono : StrictMono g) :
    orderedMinor A I J hIJ = (A.submatrix f g).det := by
  have hJk : J.card = k := hIJ.symm.trans hIk
  have hf : f = I.orderEmbOfFin hIk := Finset.orderEmbOfFin_unique hIk hf_mem hf_mono
  have hg : g = J.orderEmbOfFin hJk := Finset.orderEmbOfFin_unique hJk hg_mem hg_mono
  unfold orderedMinor
  let e : Fin I.card ≃ Fin k := finCongr hIk
  rw [← Matrix.det_submatrix_equiv_self e.symm]
  apply congrArg Matrix.det
  ext a b
  have h1 : I.orderEmbOfFin rfl (e.symm a) = f a := by
    rw [hf]
    exact orderEmbOfFin_cast I rfl hIk a
  have h2 : J.orderEmbOfFin hIJ.symm (e.symm b) = g b := by
    rw [hg]
    exact orderEmbOfFin_cast J hIJ.symm hJk b
  simp only [Matrix.submatrix_apply, h1, h2]

private theorem orderedMinor_univ {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    orderedMinor A Finset.univ Finset.univ rfl = A.det := by
  rw [orderedMinor_eq_det_of_strictMono A Finset.univ Finset.univ rfl (Fintype.card_fin n)
    (fun _ => Finset.mem_univ _) strictMono_id (fun _ => Finset.mem_univ _) strictMono_id]
  rfl

private theorem orderedMinor_eq_one_of_eq_empty {R : Type*} [CommRing R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) {I : Finset (Fin m)} {J : Finset (Fin n)}
    (hIJ : I.card = J.card) (hI : I = ∅) : orderedMinor M I J hIJ = 1 := by
  subst hI
  unfold orderedMinor
  let e := finCongr (Finset.card_empty : (∅ : Finset (Fin m)).card = 0)
  rw [← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_isEmpty]

private theorem card_add_card_compl_fin {n : ℕ} (S : Finset (Fin n)) :
    S.card + Sᶜ.card = n := by
  rw [Finset.card_add_card_compl, Fintype.card_fin]

/-- **All-`CommRing` Cauchy–Binet formula for ordered minors:** holds unconditionally for all
dimensions `m, p, n : ℕ`, including `I = ∅` and `I.card > p`. -/
theorem orderedMinor_mul {R : Type*} [CommRing R] {m p n : ℕ}
    (A : Matrix (Fin m) (Fin p) R) (B : Matrix (Fin p) (Fin n) R)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card) :
    orderedMinor (A * B) I J hIJ =
      ∑ S ∈ ((Finset.univ : Finset (Fin p)).powersetCard I.card).attach,
        orderedMinor A I S.val (Finset.mem_powersetCard.mp S.property).right.symm *
          orderedMinor B S.val J
            ((Finset.mem_powersetCard.mp S.property).right.trans hIJ) := by
  classical
  set k := I.card
  set eI := I.orderEmbOfFin rfl
  set eJ := J.orderEmbOfFin hIJ.symm
  have hsub : (A * B).submatrix eI eJ = A.submatrix eI id * B.submatrix id eJ := by
    ext a b
    simp [Matrix.mul_apply]
  unfold orderedMinor
  rw [hsub, Matrix.det_mul_eq_sum_powersetCard]
  let φ : {S : Finset (Fin p) // S ∈ (Finset.univ : Finset (Fin p)).powersetCard k} ≃
      Set.powersetCard (Fin p) k :=
    { toFun := fun S => ⟨S.val, (Finset.mem_powersetCard.mp S.property).right⟩
      invFun := fun s => ⟨s.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.prop⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  symm
  rw [← Finset.univ_eq_attach]
  refine Fintype.sum_equiv φ _ _ fun S => ?_
  have hcard : S.val.card = k := (Finset.mem_powersetCard.mp S.property).right
  have hemb : Set.powersetCard.ofFinEmbEquiv.symm (φ S) = S.val.orderEmbOfFin hcard := rfl
  rw [hemb]
  have hA : (A.submatrix (I.orderEmbOfFin rfl) (S.val.orderEmbOfFin hcard.symm.symm)).det =
      ((A.submatrix eI id).submatrix id (S.val.orderEmbOfFin hcard)).det := rfl
  have hB :
      (B.submatrix (S.val.orderEmbOfFin rfl) (J.orderEmbOfFin (hcard.trans hIJ).symm)).det =
        ((B.submatrix id eJ).submatrix (S.val.orderEmbOfFin hcard) id).det := by
    let fCast : Fin S.val.card ≃ Fin k := finCongr hcard
    rw [← Matrix.det_submatrix_equiv_self fCast.symm]
    apply congrArg Matrix.det
    ext a b
    have h1 : S.val.orderEmbOfFin rfl (fCast.symm a) = S.val.orderEmbOfFin hcard a :=
      orderEmbOfFin_cast S.val rfl hcard a
    have h2 : J.orderEmbOfFin (hcard.trans hIJ).symm (fCast.symm b) = eJ b :=
      orderEmbOfFin_cast J (hcard.trans hIJ).symm hIJ.symm b
    simp only [Matrix.submatrix_apply, id_eq, h1, h2]
  rw [hA, hB]

private theorem desnanot_jacobi_det_of_field {K : Type*} [Field K] {k : ℕ}
    (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K)
    (hinner : (A.submatrix (fun i : Fin k => (Fin.castSucc i).succ)
      (fun i : Fin k => (Fin.castSucc i).succ)).det ≠ 0) :
    let dropFirst : Fin (k + 1) → Fin (k + 2) := Fin.succ
    let dropLast : Fin (k + 1) → Fin (k + 2) := Fin.castSucc
    let dropBoth : Fin k → Fin (k + 2) := fun i => (Fin.castSucc i).succ
    A.det * (A.submatrix dropBoth dropBoth).det =
      (A.submatrix dropFirst dropFirst).det * (A.submatrix dropLast dropLast).det -
        (A.submatrix dropFirst dropLast).det * (A.submatrix dropLast dropFirst).det := by
  intro dropFirst dropLast dropBoth
  let e : Fin k ⊕ Fin 2 ≃ Fin (k + 2) :=
    { toFun := Sum.elim dropBoth fun r => if r = 0 then 0 else Fin.last (k + 1)
      invFun := fun i =>
        if h0 : i = 0 then Sum.inr 0
        else if hlast : i = Fin.last (k + 1) then Sum.inr 1
        else Sum.inl ⟨i.val - 1, by
          have h1 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
          have h2 : i.val ≠ k + 1 := fun hv => hlast (Fin.ext hv)
          omega⟩
      left_inv := fun x => by
        rcases x with i | r
        · have h1 : dropBoth i ≠ 0 := Fin.succ_ne_zero _
          have h2 : dropBoth i ≠ Fin.last (k + 1) := by
            intro h
            have hv := congrArg Fin.val h
            simp only [dropBoth, Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hv
            omega
          simp [h1, h2, dropBoth]
        · fin_cases r
          · simp
          · simp
      right_inv := fun i => by
        by_cases h0 : i = 0
        · simp [h0]
        · by_cases hlast : i = Fin.last (k + 1)
          · simp [hlast]
          · simp only [h0, ↓reduceDIte, hlast, Sum.elim_inl, dropBoth]
            ext
            have h1 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
            simp only [Fin.val_succ, Fin.val_castSucc]
            omega }
  let e₀ : Fin k ⊕ Unit ≃ Fin (k + 1) :=
    { toFun := Sum.elim Fin.succ (fun _ => 0)
      invFun := fun i => Fin.cases (Sum.inr ()) Sum.inl i
      left_inv := fun x => by rcases x with i | ⟨⟩ <;> simp
      right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
  let e₁ : Fin k ⊕ Unit ≃ Fin (k + 1) :=
    { toFun := Sum.elim Fin.castSucc (fun _ => Fin.last k)
      invFun := fun i => Fin.lastCases (Sum.inr ()) Sum.inl i
      left_inv := fun x => by rcases x with i | ⟨⟩ <;> simp
      right_inv := fun i => by refine Fin.lastCases ?_ ?_ i <;> simp }
  set M := A.submatrix dropBoth dropBoth
  set b₀ : Fin k → K := fun i => A (dropBoth i) 0
  set b₁ : Fin k → K := fun i => A (dropBoth i) (Fin.last (k + 1))
  set c₀ : Fin k → K := fun j => A 0 (dropBoth j)
  set c₁ : Fin k → K := fun j => A (Fin.last (k + 1)) (dropBoth j)
  have hAe : A.submatrix e e =
      Matrix.fromBlocks M
        (Matrix.of fun i (j : Fin 2) => if j = 0 then b₀ i else b₁ i)
        (Matrix.of fun (i : Fin 2) j => if i = 0 then c₀ j else c₁ j)
        ![![A 0 0, A 0 (Fin.last (k + 1))],
          ![A (Fin.last (k + 1)) 0, A (Fin.last (k + 1)) (Fin.last (k + 1))]] := by
    ext x y
    rcases x with i | r <;> rcases y with j | s
    · rfl
    · fin_cases s <;> rfl
    · fin_cases r <;> rfl
    · fin_cases r <;> fin_cases s <;> rfl
  have hb00 : Matrix.border M b₀ c₀ (A 0 0) =
      (A.submatrix dropLast dropLast).submatrix e₀ e₀ := by
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;>
      simp [Matrix.border, M, b₀, c₀, e₀, dropLast, dropBoth, Fin.castSucc_succ]
  have hb11 : Matrix.border M b₁ c₁ (A (Fin.last (k + 1)) (Fin.last (k + 1))) =
      (A.submatrix dropFirst dropFirst).submatrix e₁ e₁ := by
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;>
      simp [Matrix.border, M, b₁, c₁, e₁, dropFirst, dropBoth, Fin.succ_last]
  have hb10 : Matrix.border M b₀ c₁ (A (Fin.last (k + 1)) 0) =
      (A.submatrix dropFirst dropLast).submatrix e₁ e₀ := by
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;>
      simp [Matrix.border, M, b₀, c₁, e₀, e₁, dropFirst, dropLast, dropBoth, Fin.castSucc_succ,
        Fin.succ_last]
  have hb01 : Matrix.border M b₁ c₀ (A 0 (Fin.last (k + 1))) =
      (A.submatrix dropLast dropFirst).submatrix e₀ e₁ := by
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;>
      simp [Matrix.border, M, b₁, c₀, e₀, e₁, dropFirst, dropLast, dropBoth, Fin.castSucc_succ,
        Fin.succ_last]
  have hmain := Matrix.det_mul_det_fromBlocks_fin2 hinner b₀ b₁ c₀ c₁
    (A 0 0) (A 0 (Fin.last (k + 1)))
    (A (Fin.last (k + 1)) 0) (A (Fin.last (k + 1)) (Fin.last (k + 1)))
  rw [← hAe, Matrix.det_submatrix_equiv_self e A, hb00, hb11, hb10, hb01,
    Matrix.det_submatrix_equiv_self e₀, Matrix.det_submatrix_equiv_self e₁] at hmain
  let σ : Equiv.Perm (Fin (k + 1)) := e₀.symm.trans e₁
  have hdet10 : ((A.submatrix dropFirst dropLast).submatrix e₁ e₀).det =
      (Equiv.Perm.sign σ : K) * (A.submatrix dropFirst dropLast).det := by
    have hcomp : (A.submatrix dropFirst dropLast).submatrix e₁ e₀ =
        ((A.submatrix dropFirst dropLast).submatrix σ id).submatrix e₀ e₀ := by
      ext x y
      simp [σ]
    rw [hcomp, Matrix.det_submatrix_equiv_self e₀, Matrix.det_permute]
  have hdet01 : ((A.submatrix dropLast dropFirst).submatrix e₀ e₁).det =
      (Equiv.Perm.sign σ : K) * (A.submatrix dropLast dropFirst).det := by
    have hcomp : (A.submatrix dropLast dropFirst).submatrix e₀ e₁ =
        ((A.submatrix dropLast dropFirst).submatrix σ.symm id).submatrix e₁ e₁ := by
      ext x y
      simp [σ]
    rw [hcomp, Matrix.det_submatrix_equiv_self e₁, Matrix.det_permute, Equiv.Perm.sign_symm]
  have hsign2 : ((Equiv.Perm.sign σ : ℤ) : K) * ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hdet10, hdet01] at hmain
  calc
    A.det * M.det = M.det * A.det := mul_comm _ _
    _ = (A.submatrix dropLast dropLast).det * (A.submatrix dropFirst dropFirst).det -
          ((Equiv.Perm.sign σ : K) * (A.submatrix dropFirst dropLast).det) *
          ((Equiv.Perm.sign σ : K) * (A.submatrix dropLast dropFirst).det) := hmain
    _ = (A.submatrix dropFirst dropFirst).det * (A.submatrix dropLast dropLast).det -
          ((Equiv.Perm.sign σ : ℤ) : K) * ((Equiv.Perm.sign σ : ℤ) : K) *
            ((A.submatrix dropFirst dropLast).det * (A.submatrix dropLast dropFirst).det) := by
          ring
    _ = (A.submatrix dropFirst dropFirst).det * (A.submatrix dropLast dropLast).det -
          (A.submatrix dropFirst dropLast).det * (A.submatrix dropLast dropFirst).det := by
          rw [hsign2, one_mul]

/-- **Desnanot–Jacobi / Sylvester determinantal identity** over every commutative ring `R` and
every size `k + 2 ≥ 2`. -/
theorem desnanot_jacobi_det {R : Type*} [CommRing R] {k : ℕ}
    (A : Matrix (Fin (k + 2)) (Fin (k + 2)) R) :
    let dropFirst : Fin (k + 1) → Fin (k + 2) := Fin.succ
    let dropLast : Fin (k + 1) → Fin (k + 2) := Fin.castSucc
    let dropBoth : Fin k → Fin (k + 2) := fun i => (Fin.castSucc i).succ
    A.det * (A.submatrix dropBoth dropBoth).det =
      (A.submatrix dropFirst dropFirst).det * (A.submatrix dropLast dropLast).det -
        (A.submatrix dropFirst dropLast).det * (A.submatrix dropLast dropFirst).det := by
  intro dropFirst dropLast dropBoth
  let P := MvPolynomial (Fin (k + 2) × Fin (k + 2)) ℤ
  let U : Matrix (Fin (k + 2)) (Fin (k + 2)) P := Matrix.of fun i j => MvPolynomial.X (i, j)
  let ι : P →+* FractionRing P := algebraMap P (FractionRing P)
  have hinnerP : (U.submatrix dropBoth dropBoth).det ≠ 0 := by
    intro h0
    let ev : P →+* ℤ := MvPolynomial.eval (fun p => if p.fst = p.snd then (1 : ℤ) else 0)
    have h1 := congrArg ev h0
    rw [map_zero, RingHom.map_det ev (U.submatrix dropBoth dropBoth)] at h1
    have hId : ev.mapMatrix (U.submatrix dropBoth dropBoth) = (1 : Matrix (Fin k) (Fin k) ℤ) := by
      ext i j
      change MvPolynomial.eval (fun p : Fin (k + 2) × Fin (k + 2) =>
          if p.fst = p.snd then (1 : ℤ) else 0) (MvPolynomial.X (dropBoth i, dropBoth j)) =
        (1 : Matrix (Fin k) (Fin k) ℤ) i j
      rw [MvPolynomial.eval_X]
      simp [Matrix.one_apply, dropBoth]
    rw [hId, Matrix.det_one] at h1
    exact one_ne_zero h1
  have hinnerF : ((U.map ι).submatrix dropBoth dropBoth).det ≠ 0 := by
    have hmap : (U.map ι).submatrix dropBoth dropBoth =
        ι.mapMatrix (U.submatrix dropBoth dropBoth) := rfl
    rw [hmap, ← RingHom.map_det]
    intro h0
    exact hinnerP (IsFractionRing.injective P (FractionRing P) (by rwa [map_zero]))
  have hF := desnanot_jacobi_det_of_field (U.map ι) hinnerF
  have hP : U.det * (U.submatrix dropBoth dropBoth).det =
      (U.submatrix dropFirst dropFirst).det * (U.submatrix dropLast dropLast).det -
        (U.submatrix dropFirst dropLast).det * (U.submatrix dropLast dropFirst).det := by
    apply IsFractionRing.injective P (FractionRing P)
    simp only [map_mul, map_sub, RingHom.map_det]
    exact hF
  let φ : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p => A p.fst p.snd)
  have hUA : φ.mapMatrix U = A := by
    ext i j
    change MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p : Fin (k + 2) × Fin (k + 2) =>
      A p.fst p.snd) (MvPolynomial.X (i, j)) = A i j
    exact MvPolynomial.eval₂Hom_X' _ _ (i, j)
  have hR := congrArg φ hP
  simp only [map_mul, map_sub, RingHom.map_det] at hR
  have hsubmap : ∀ {n : ℕ} (f g : Fin n → Fin (k + 2)),
      φ.mapMatrix (U.submatrix f g) = A.submatrix f g := by
    intro n f g
    rw [← hUA]
    rfl
  simpa only [hUA, hsubmap] using hR

/-- A matrix `M` is **totally positive** if every nonempty square ordered minor is strictly
positive. -/
@[expose] def IsTotallyPositive {R : Type*} [CommRing R] [LinearOrder R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
    I.Nonempty → 0 < orderedMinor M I J hIJ

/-- A matrix `M` is **totally nonnegative** if every square ordered minor is nonnegative. -/
@[expose] def IsTotallyNonnegative {R : Type*} [CommRing R] [LinearOrder R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
    0 ≤ orderedMinor M I J hIJ

/-- Every totally positive matrix is totally nonnegative. -/
theorem IsTotallyPositive.isTotallyNonnegative {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m n : ℕ} {M : Matrix (Fin m) (Fin n) R}
    (hM : IsTotallyPositive M) : IsTotallyNonnegative M := by
  intro I J hIJ
  rcases I.eq_empty_or_nonempty with rfl | hne
  · rw [orderedMinor_eq_one_of_eq_empty M hIJ rfl]
    exact zero_le_one
  · exact le_of_lt (hM I J hIJ hne)

/-- Products of totally nonnegative matrices are totally nonnegative for all dimensions. -/
theorem IsTotallyNonnegative.mul {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m p n : ℕ} {A : Matrix (Fin m) (Fin p) R}
    {B : Matrix (Fin p) (Fin n) R} (hA : IsTotallyNonnegative A)
    (hB : IsTotallyNonnegative B) : IsTotallyNonnegative (A * B) := by
  intro I J hIJ
  rw [orderedMinor_mul]
  refine Finset.sum_nonneg fun S _ => ?_
  exact mul_nonneg (hA I S.val _) (hB S.val J _)

/-- Products of totally positive matrices are totally positive under the sharp inner-dimension
bound `min m n ≤ p`. -/
theorem IsTotallyPositive.mul {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m p n : ℕ} (hp : min m n ≤ p)
    {A : Matrix (Fin m) (Fin p) R} {B : Matrix (Fin p) (Fin n) R}
    (hA : IsTotallyPositive A) (hB : IsTotallyPositive B) : IsTotallyPositive (A * B) := by
  intro I J hIJ hI
  rw [orderedMinor_mul]
  have hle_m : I.card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ I
  have hle_n : I.card ≤ n := by
    rw [hIJ]
    simpa [Fintype.card_fin] using Finset.card_le_univ J
  have hle_p : I.card ≤ (Finset.univ : Finset (Fin p)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact le_trans (le_min hle_m hle_n) hp
  have hne : (((Finset.univ : Finset (Fin p)).powersetCard I.card).attach).Nonempty := by
    rw [Finset.attach_nonempty_iff]
    exact Finset.powersetCard_nonempty.mpr hle_p
  refine Finset.sum_pos (fun S _ => ?_) hne
  have hScard : S.val.card = I.card := (Finset.mem_powersetCard.mp S.property).right
  have hSne : S.val.Nonempty := Finset.card_pos.mp (hScard.symm ▸ Finset.card_pos.mpr hI)
  exact mul_pos (hA I S.val _ hI) (hB S.val J _ hSne)

/-- Sharpness of `min m n ≤ p` in `IsTotallyPositive.mul`: there exist totally positive `2 × 1`
and `1 × 2` matrices over `ℚ` whose product is not totally positive. -/
theorem exists_isTotallyPositive_mul_not_of_lt :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℚ) (B : Matrix (Fin 1) (Fin 2) ℚ),
      IsTotallyPositive A ∧ IsTotallyPositive B ∧ ¬ IsTotallyPositive (A * B) := by
  let A : Matrix (Fin 2) (Fin 1) ℚ := !![1; 1]
  let B : Matrix (Fin 1) (Fin 2) ℚ := !![1, 1]
  have htp : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ), (m = 1 ∨ n = 1) →
      (∀ i j, 0 < M i j) → IsTotallyPositive M := by
    intro m n M h1 hpos I J hIJ hI
    have hcard : I.card = 1 := by
      have hIm : I.card ≤ m := by simpa using Finset.card_le_univ I
      have hJn : J.card ≤ n := by simpa using Finset.card_le_univ J
      have hIpos : 1 ≤ I.card := Finset.card_pos.mpr hI
      omega
    unfold orderedMinor
    let e := finCongr hcard
    rw [← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_fin_one]
    exact hpos _ _
  refine ⟨A, B, htp A (Or.inr rfl) (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [A]),
    htp B (Or.inl rfl) (fun i j => by fin_cases i; fin_cases j <;> norm_num [B]), ?_⟩
  intro hAB
  have hpos := hAB Finset.univ Finset.univ rfl Finset.univ_nonempty
  rw [orderedMinor_univ, Matrix.det_fin_two] at hpos
  norm_num [A, B, Matrix.mul_apply] at hpos

private theorem orderedMinor_transpose {R : Type*} [CommRing R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (I : Finset (Fin n)) (J : Finset (Fin m))
    (hIJ : I.card = J.card) :
    orderedMinor M.transpose I J hIJ = orderedMinor M J I hIJ.symm := by
  unfold orderedMinor
  rw [← Matrix.det_transpose]
  let e : Fin I.card ≃ Fin J.card := finCongr hIJ
  rw [← Matrix.det_submatrix_equiv_self e.symm]
  apply congrArg Matrix.det
  ext a b
  have h1 : J.orderEmbOfFin hIJ.symm (e.symm a) = J.orderEmbOfFin rfl a :=
    orderEmbOfFin_cast J hIJ.symm rfl a
  have h2 : I.orderEmbOfFin rfl (e.symm b) = I.orderEmbOfFin hIJ.symm.symm b :=
    orderEmbOfFin_cast I rfl hIJ.symm.symm b
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, h1, h2]

/-- The transpose of a totally positive matrix is totally positive. -/
theorem IsTotallyPositive.transpose {R : Type*} [CommRing R] [LinearOrder R] {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) R} (hM : IsTotallyPositive M) : IsTotallyPositive M.transpose := by
  intro I J hIJ hI
  rw [orderedMinor_transpose]
  have hJ : J.Nonempty := Finset.card_pos.mp (hIJ ▸ Finset.card_pos.mpr hI)
  exact hM J I hIJ.symm hJ

/-- The transpose of a totally nonnegative matrix is totally nonnegative. -/
theorem IsTotallyNonnegative.transpose {R : Type*} [CommRing R] [LinearOrder R] {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) R} (hM : IsTotallyNonnegative M) :
    IsTotallyNonnegative M.transpose := by
  intro I J hIJ
  rw [orderedMinor_transpose]
  exact hM J I hIJ.symm

private theorem rev_comp_orderEmbOfFin {m k : ℕ} (I : Finset (Fin m)) (hI : I.card = k) :
    let I' := I.map ⟨Fin.rev, Fin.rev_injective⟩
    ∀ a : Fin k, Fin.rev (I.orderEmbOfFin hI a) =
      I'.orderEmbOfFin (by simp [I', hI]) (Fin.rev a) := by
  intro I'
  have hcard : I'.card = k := by simp [I', hI]
  let f : Fin k → Fin m := fun a => Fin.rev (I.orderEmbOfFin hI (Fin.rev a))
  have hf_mem : ∀ a : Fin k, f a ∈ I' := by
    intro a
    exact Finset.mem_map.mpr ⟨I.orderEmbOfFin hI (Fin.rev a),
      Finset.orderEmbOfFin_mem I hI _, rfl⟩
  have hf_mono : StrictMono f := by
    intro a b hab
    exact Fin.rev_lt_rev.mpr ((I.orderEmbOfFin hI).strictMono (Fin.rev_lt_rev.mpr hab))
  have huniq := Finset.orderEmbOfFin_unique hcard hf_mem hf_mono
  intro a
  have h := congrFun huniq (Fin.rev a)
  simpa [f, Fin.rev_rev] using h

/-- Simultaneously reversing both row and column order preserves total positivity. -/
theorem IsTotallyPositive.rev_submatrix {R : Type*} [CommRing R] [LinearOrder R] {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) R} (hM : IsTotallyPositive M) :
    IsTotallyPositive (M.submatrix Fin.rev Fin.rev) := by
  intro I J hIJ hI
  let I' := I.map ⟨Fin.rev, Fin.rev_injective⟩
  let J' := J.map ⟨Fin.rev, Fin.rev_injective⟩
  have hI'card : I'.card = I.card := Finset.card_map _
  have hJ'card : J'.card = J.card := Finset.card_map _
  have hI'J' : I'.card = J'.card := hI'card.trans (hIJ.trans hJ'card.symm)
  have hI'ne : I'.Nonempty := Finset.Nonempty.map hI
  have hminor : orderedMinor (M.submatrix Fin.rev Fin.rev) I J hIJ =
      orderedMinor M I' J' hI'J' := by
    unfold orderedMinor
    rw [← Matrix.det_submatrix_equiv_self Fin.revPerm]
    let e := finCongr hI'card.symm
    rw [← Matrix.det_submatrix_equiv_self e.symm]
    congr 1
    ext a b
    have h1 := rev_comp_orderEmbOfFin I rfl (Fin.rev (e.symm a))
    have h2 := rev_comp_orderEmbOfFin J hIJ.symm (Fin.rev (e.symm b))
    have h1c : I'.orderEmbOfFin hI'card (e.symm a) = I'.orderEmbOfFin rfl a :=
      orderEmbOfFin_cast I' hI'card rfl a
    have h2c : J'.orderEmbOfFin (hJ'card.trans hIJ.symm) (e.symm b) =
        J'.orderEmbOfFin hI'J'.symm b :=
      orderEmbOfFin_cast J' (hJ'card.trans hIJ.symm) hI'J'.symm b
    simp only [Matrix.submatrix_apply, Fin.revPerm_apply]
    rw [h1, h2, Fin.rev_rev, Fin.rev_rev, h1c, h2c]
  rw [hminor]
  exact hM I' J' hI'J' hI'ne

/-- Scaling rows and columns by strictly positive diagonal matrices preserves total positivity. -/
theorem IsTotallyPositive.diagonal_mul_diagonal {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m n : ℕ} {M : Matrix (Fin m) (Fin n) R}
    (hM : IsTotallyPositive M) {d₁ : Fin m → R} {d₂ : Fin n → R}
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    IsTotallyPositive (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) := by
  intro I J hIJ hI
  unfold orderedMinor
  have hsub :
      (Matrix.diagonal d₁ * M * Matrix.diagonal d₂).submatrix
        (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm) =
      Matrix.diagonal (d₁ ∘ I.orderEmbOfFin rfl) *
        M.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm) *
        Matrix.diagonal (d₂ ∘ J.orderEmbOfFin hIJ.symm) := by
    ext a b
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  exact mul_pos (mul_pos (Finset.prod_pos fun a _ => hd₁ _) (hM I J hIJ hI))
    (Finset.prod_pos fun b _ => hd₂ _)

private def shuffleEquiv {n : ℕ} (S : Finset (Fin n)) : Fin S.card ⊕ Fin Sᶜ.card ≃ Fin n :=
  { toFun := Sum.elim (S.orderEmbOfFin rfl) (Sᶜ.orderEmbOfFin rfl)
    invFun := fun i =>
      if h : i ∈ S then Sum.inl ((S.orderIsoOfFin rfl).symm ⟨i, h⟩)
      else Sum.inr ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, Finset.mem_compl.mpr h⟩)
    left_inv := fun x => by
      rcases x with a | b
      · have hmem : S.orderEmbOfFin rfl a ∈ S := Finset.orderEmbOfFin_mem S rfl a
        simp only [Sum.elim_inl, hmem, ↓reduceDIte]
        congr 1
        exact (S.orderIsoOfFin rfl).symm_apply_apply a
      · have hmem : Sᶜ.orderEmbOfFin rfl b ∈ Sᶜ := Finset.orderEmbOfFin_mem Sᶜ rfl b
        have hnmem : Sᶜ.orderEmbOfFin rfl b ∉ S := Finset.mem_compl.mp hmem
        simp only [Sum.elim_inr, hnmem, ↓reduceDIte]
        congr 1
        exact (Sᶜ.orderIsoOfFin rfl).symm_apply_apply b
    right_inv := fun i => by
      by_cases h : i ∈ S
      · simp only [h, ↓reduceDIte, Sum.elim_inl]
        exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, h⟩)
      · simp only [h, ↓reduceDIte, Sum.elim_inr]
        exact congrArg Subtype.val
          ((Sᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨i, Finset.mem_compl.mpr h⟩) }

private def shufflePerm {n : ℕ} (S : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  ((finCongr (card_add_card_compl_fin S).symm).trans finSumFinEquiv.symm).trans (shuffleEquiv S)

private theorem sign_shufflePerm {n : ℕ} (S : Finset (Fin n)) :
    Equiv.Perm.sign (shufflePerm S) =
      (-1 : ℤˣ) ^ ((∑ i ∈ S, i.val) + ∑ a : Fin S.card, a.val) := by
  induction n with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    have hp : shufflePerm (∅ : Finset (Fin 0)) = 1 := Subsingleton.elim _ _
    have hsum0 : (∑ a : Fin (∅ : Finset (Fin 0)).card, a.val) = 0 :=
      Finset.sum_eq_zero fun a _ => by have := a.isLt; simp at this
    rw [hp, map_one, Finset.sum_empty, hsum0]
    simp
  | succ m ih =>
    let S' : Finset (Fin m) := Finset.univ.filter fun j => j.succ ∈ S
    have hsumS : S.card + Sᶜ.card = m + 1 := card_add_card_compl_fin S
    have hsumS' : S'.card + S'ᶜ.card = m := card_add_card_compl_fin S'
    have hemb_insert_zero : ∀ {T : Finset (Fin (m + 1))} {T' : Finset (Fin m)}
        (hT : T = insert 0 (T'.map ⟨Fin.succ, Fin.succ_injective _⟩))
        (hcard : T.card = T'.card + 1) (a : Fin T.card),
        T.orderEmbOfFin rfl a =
          Fin.cases 0 (fun b => (T'.orderEmbOfFin rfl b).succ) (finCongr hcard a) := by
      intro T T' hT hcard
      let g : Fin T.card → Fin (m + 1) :=
        fun a => Fin.cases 0 (fun b => (T'.orderEmbOfFin rfl b).succ) (finCongr hcard a)
      have hg_mem : ∀ a, g a ∈ T := fun a => by
        dsimp only [g]
        generalize finCongr hcard a = u
        refine Fin.cases (hT ▸ Finset.mem_insert_self 0 _) (fun b => ?_) u
        rw [hT]
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨T'.orderEmbOfFin rfl b, Finset.orderEmbOfFin_mem T' rfl b, rfl⟩)
      have hg_mono : StrictMono g := by
        intro a₁ a₂ hlt
        dsimp only [g]
        have hlt' : finCongr hcard a₁ < finCongr hcard a₂ := hlt
        generalize finCongr hcard a₁ = u₁, finCongr hcard a₂ = u₂ at hlt' ⊢
        revert hlt'
        refine Fin.cases ?_ ?_ u₁ <;> refine Fin.cases ?_ ?_ u₂
        · intro hlt'; exact absurd hlt' (lt_irrefl _)
        · intro _ _; exact Fin.succ_pos _
        · intro _ hlt'; exact absurd hlt' (Fin.not_lt_zero _)
        · intro b₁ b₂ hlt'
          simp only [Fin.cases_succ, Fin.succ_lt_succ_iff] at hlt' ⊢
          exact (T'.orderEmbOfFin rfl).strictMono hlt'
      exact fun a => congrFun (Finset.orderEmbOfFin_unique rfl hg_mem hg_mono).symm a
    have hemb_map_succ : ∀ {T : Finset (Fin (m + 1))} {T' : Finset (Fin m)}
        (hT : T = T'.map ⟨Fin.succ, Fin.succ_injective _⟩)
        (hcard : T.card = T'.card) (b : Fin T.card),
        T.orderEmbOfFin rfl b = (T'.orderEmbOfFin rfl (finCongr hcard b)).succ := by
      intro T T' hT hcard
      let g : Fin T.card → Fin (m + 1) :=
        fun b => (T'.orderEmbOfFin rfl (finCongr hcard b)).succ
      have hg_mem : ∀ b, g b ∈ T := fun b => by
        rw [hT]
        exact Finset.mem_map.mpr
          ⟨T'.orderEmbOfFin rfl _, Finset.orderEmbOfFin_mem T' rfl _, rfl⟩
      have hg_mono : StrictMono g := fun _ _ hlt =>
        Fin.succ_lt_succ_iff.mpr ((T'.orderEmbOfFin rfl).strictMono hlt)
      exact fun b => congrFun (Finset.orderEmbOfFin_unique rfl hg_mem hg_mono).symm b
    have hfs_inl : ∀ {p : ℕ} (T : Finset (Fin p)) (x : Fin p) (hlt : x.val < T.card),
        finSumFinEquiv.symm (finCongr (card_add_card_compl_fin T).symm x) =
          Sum.inl ⟨x.val, hlt⟩ := fun T x hlt => by
      apply finSumFinEquiv.injective; ext; simp [finSumFinEquiv_apply_left]
    have hfs_inr : ∀ {p : ℕ} (T : Finset (Fin p)) (x : Fin p) (hge : T.card ≤ x.val)
        (hlt : x.val - T.card < Tᶜ.card),
        finSumFinEquiv.symm (finCongr (card_add_card_compl_fin T).symm x) =
          Sum.inr ⟨x.val - T.card, hlt⟩ := fun T x hge hlt => by
      apply finSumFinEquiv.injective; ext; simp [finSumFinEquiv_apply_right]; omega
    by_cases h0 : (0 : Fin (m + 1)) ∈ S
    · have hS_eq : S = insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective _⟩) := by
        ext i; refine Fin.cases (by simp [h0]) (fun j => by simp [S']) i
      have h0not : (0 : Fin (m + 1)) ∉ S'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by simp
      have hScard : S.card = S'.card + 1 := by
        rw [hS_eq, Finset.card_insert_of_notMem h0not, Finset.card_map]
      have hSc_eq : Sᶜ = S'ᶜ.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext i; refine Fin.cases (by simp [h0]) (fun j => by simp [S']) i
      have hSccard : Sᶜ.card = S'ᶜ.card := by rw [hSc_eq, Finset.card_map]
      have hembS := hemb_insert_zero hS_eq hScard
      have hembSc := hemb_map_succ hSc_eq hSccard
      have hperm : shufflePerm S = Equiv.Perm.decomposeFin.symm (0, shufflePerm S') := by
        ext x
        refine Fin.cases ?_ ?_ x
        · have h0lt : (0 : Fin (m + 1)).val < S.card := by simp [hScard]
          simp only [Equiv.Perm.decomposeFin_symm_apply_zero, shufflePerm, Equiv.trans_apply,
            hfs_inl S 0 h0lt, shuffleEquiv, Equiv.coe_fn_mk, Sum.elim_inl, hembS]
          have hz : finCongr hScard ⟨(0 : Fin (m + 1)).val, h0lt⟩ = 0 := Fin.ext rfl
          rw [hz, Fin.cases_zero]
        · intro y
          rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
          by_cases hy : y.val < S'.card
          · have hlt : y.succ.val < S.card := by simp [hScard]; omega
            simp only [shufflePerm, Equiv.trans_apply, hfs_inl S y.succ hlt, hfs_inl S' y hy,
              shuffleEquiv, Equiv.coe_fn_mk, Sum.elim_inl, hembS]
            have hsuc : finCongr hScard ⟨y.succ.val, hlt⟩ = (⟨y.val, hy⟩ : Fin S'.card).succ :=
              Fin.ext rfl
            rw [hsuc, Fin.cases_succ]
          · have hge : S.card ≤ y.succ.val := by simp [hScard]; omega
            have hlt : y.succ.val - S.card < Sᶜ.card := by have := y.isLt; omega
            have hlt' : y.val - S'.card < S'ᶜ.card := by have := y.isLt; omega
            simp only [shufflePerm, Equiv.trans_apply, hfs_inr S y.succ hge hlt,
              hfs_inr S' y (by omega) hlt', shuffleEquiv, Equiv.coe_fn_mk, Sum.elim_inr, hembSc]
            congr 2; ext; simp [hScard]
      rw [hperm, Equiv.Perm.decomposeFin.symm_sign, ite_eq_left rfl, one_mul, ih S']
      have hsumSval : ∑ i ∈ S, i.val = (∑ j ∈ S', j.val) + S'.card := by
        rw [hS_eq, Finset.sum_insert h0not, Finset.sum_map]
        simp [Finset.sum_add_distrib]
      have hsumA : ∑ a : Fin S.card, a.val = (∑ a : Fin S'.card, a.val) + S'.card := by
        rw [← Equiv.sum_comp (finCongr hScard).symm]
        simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.sum_univ_castSucc,
          Fin.val_castSucc, Fin.val_last]
      rw [hsumSval, hsumA]
      have hexp :
          ((∑ j ∈ S', j.val) + S'.card) + ((∑ a : Fin S'.card, a.val) + S'.card) =
          ((∑ j ∈ S', j.val) + ∑ a : Fin S'.card, a.val) + 2 * S'.card := by omega
      rw [hexp, pow_add _ _ (2 * S'.card), pow_mul]
      simp
    · have hS_eq : S = S'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext i; refine Fin.cases (by simp [h0]) (fun j => by simp [S']) i
      have hScard : S.card = S'.card := by rw [hS_eq, Finset.card_map]
      have hSc_eq : Sᶜ = insert 0 (S'ᶜ.map ⟨Fin.succ, Fin.succ_injective _⟩) := by
        ext i; refine Fin.cases (by simp [h0]) (fun j => by simp [S']) i
      have h0cnot : (0 : Fin (m + 1)) ∉ S'ᶜ.map ⟨Fin.succ, Fin.succ_injective _⟩ := by simp
      have hSccard : Sᶜ.card = S'ᶜ.card + 1 := by
        rw [hSc_eq, Finset.card_insert_of_notMem h0cnot, Finset.card_map]
      have hembS := hemb_map_succ hS_eq hScard
      have hembSc := hemb_insert_zero hSc_eq hSccard
      have hk_lt : S.card < m + 1 := by omega
      let kFin : Fin (m + 1) := ⟨S.card, hk_lt⟩
      have hperm : shufflePerm S =
          Equiv.Perm.decomposeFin.symm (0, shufflePerm S') * Fin.cycleRange kFin := by
        ext x
        rw [Equiv.Perm.mul_apply]
        rcases lt_trichotomy x kFin with hlt | rfl | hgt
        · have hx_lt : x.val < S.card := hlt
          have hx_lt' : (⟨x.val, by omega⟩ : Fin m).val < S'.card := by dsimp; omega
          have hcyc : Fin.cycleRange kFin x = (⟨x.val, by omega⟩ : Fin m).succ := by
            ext; rw [Fin.coe_cycleRange_of_lt hlt, Fin.val_succ]
          rw [hcyc, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
          simp only [shufflePerm, Equiv.trans_apply, hfs_inl S x hx_lt,
            hfs_inl S' ⟨x.val, by omega⟩ hx_lt', shuffleEquiv, Equiv.coe_fn_mk,
            Sum.elim_inl, hembS]
          rfl
        · rw [Fin.cycleRange_self, Equiv.Perm.decomposeFin_symm_apply_zero]
          have h0lt : kFin.val - S.card < Sᶜ.card := by dsimp [kFin]; omega
          simp only [shufflePerm, Equiv.trans_apply, hfs_inr S kFin (by simp [kFin]) h0lt,
            shuffleEquiv, Equiv.coe_fn_mk, Sum.elim_inr, hembSc]
          have hz : finCongr hSccard ⟨kFin.val - S.card, h0lt⟩ = 0 := by ext; simp [kFin]
          rw [hz, Fin.cases_zero]
        · have hx_gt : S.card < x.val := hgt
          have hcyc : Fin.cycleRange kFin x = x := Fin.cycleRange_of_gt hgt
          let x' : Fin m := ⟨x.val - 1, by have := x.isLt; omega⟩
          have hxsucc : x = x'.succ := by ext; simp [x']; omega
          rw [hcyc, hxsucc, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
            Equiv.refl_apply, ← hxsucc]
          have hlt1 : x.val - S.card < Sᶜ.card := by have := x.isLt; omega
          have hge2 : S'.card ≤ x'.val := by dsimp [x']; omega
          have hlt2 : x'.val - S'.card < S'ᶜ.card := by have := x.isLt; dsimp [x']; omega
          simp only [shufflePerm, Equiv.trans_apply, hfs_inr S x (by omega) hlt1,
            hfs_inr S' x' hge2 hlt2, shuffleEquiv, Equiv.coe_fn_mk, Sum.elim_inr, hembSc]
          have hsuc : finCongr hSccard ⟨x.val - S.card, hlt1⟩ =
              (⟨x'.val - S'.card, hlt2⟩ : Fin S'ᶜ.card).succ := by
            ext; simp [x']; omega
          rw [hsuc, Fin.cases_succ]
      rw [hperm, map_mul, Equiv.Perm.decomposeFin.symm_sign, ite_eq_left rfl, one_mul,
        Fin.sign_cycleRange, ih S']
      have hsumSval : ∑ i ∈ S, i.val = (∑ j ∈ S', j.val) + S'.card := by
        rw [hS_eq, Finset.sum_map]
        simp [Finset.sum_add_distrib]
      have hsumA : ∑ a : Fin S.card, a.val = ∑ a : Fin S'.card, a.val := by
        rw [← Equiv.sum_comp (finCongr hScard).symm]
        rfl
      rw [hsumSval, hsumA]
      have hexp :
          ((∑ j ∈ S', j.val) + S'.card) + ∑ a : Fin S'.card, a.val =
          ((∑ j ∈ S', j.val) + ∑ a : Fin S'.card, a.val) + kFin.val := by
        simp only [kFin]; omega
      rw [hexp, pow_add _ _ kFin.val]

private theorem det_checkerboard_inv_minor {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hdet : A.det ≠ 0)
    (I J : Finset (Fin n)) (hIJ : I.card = J.card) :
    let Jmat : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun i => (-1 : K) ^ i.val
    orderedMinor (Jmat * A⁻¹ * Jmat) I J hIJ * A.det =
      orderedMinor A Jᶜ Iᶜ (by rw [Finset.card_compl, Finset.card_compl, hIJ]) := by
  intro Jmat
  have hcompCard : Iᶜ.card = Jᶜ.card := by rw [Finset.card_compl, Finset.card_compl, hIJ]
  let eI : Fin I.card ⊕ Fin Iᶜ.card ≃ Fin n := shuffleEquiv I
  let eJ : Fin I.card ⊕ Fin Iᶜ.card ≃ Fin n :=
    (Equiv.sumCongr (finCongr hIJ) (finCongr hcompCard)).trans (shuffleEquiv J)
  let B : Matrix (Fin I.card ⊕ Fin Iᶜ.card) (Fin I.card ⊕ Fin Iᶜ.card) K :=
    A⁻¹.submatrix eI eJ
  let C : Matrix (Fin I.card ⊕ Fin Iᶜ.card) (Fin I.card ⊕ Fin Iᶜ.card) K :=
    A.submatrix eJ eI
  have hBC : B * C = 1 := by
    have h1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
    have hsub : B * C = (A⁻¹ * A).submatrix eI eI :=
      (Matrix.submatrix_mul A⁻¹ A eI eJ eI eJ.bijective).symm
    rw [hsub, h1]
    exact Matrix.submatrix_one_equiv eI
  let B₁₁ := Matrix.toBlocks₁₁ B
  let B₁₂ := Matrix.toBlocks₁₂ B
  let C₁₁ := Matrix.toBlocks₁₁ C
  let C₁₂ := Matrix.toBlocks₁₂ C
  let C₂₁ := Matrix.toBlocks₂₁ C
  let C₂₂ := Matrix.toBlocks₂₂ C
  have hXmul : Matrix.fromBlocks B₁₁ B₁₂ 0 1 * C = Matrix.fromBlocks 1 0 C₂₁ C₂₂ := by
    have hCeq : C = Matrix.fromBlocks C₁₁ C₁₂ C₂₁ C₂₂ := (Matrix.fromBlocks_toBlocks C).symm
    have hBeq : B = Matrix.fromBlocks B₁₁ B₁₂ (Matrix.toBlocks₂₁ B) (Matrix.toBlocks₂₂ B) :=
      (Matrix.fromBlocks_toBlocks B).symm
    have hmul1 : Matrix.fromBlocks (B₁₁ * C₁₁ + B₁₂ * C₂₁) (B₁₁ * C₁₂ + B₁₂ * C₂₂)
        (Matrix.toBlocks₂₁ B * C₁₁ + Matrix.toBlocks₂₂ B * C₂₁)
        (Matrix.toBlocks₂₁ B * C₁₂ + Matrix.toBlocks₂₂ B * C₂₂) =
        Matrix.fromBlocks (1 : Matrix (Fin I.card) (Fin I.card) K) 0 0 1 := by
      rw [← Matrix.fromBlocks_multiply, ← hBeq, ← hCeq, hBC, Matrix.fromBlocks_one]
    rcases Matrix.fromBlocks_inj.mp hmul1 with ⟨h11, h12, _, _⟩
    conv_lhs => rw [hCeq]
    rw [Matrix.fromBlocks_multiply, h11, h12]
    simp
  have hjac : B₁₁.det * C.det = C₂₂.det := by
    have h := congrArg Matrix.det hXmul
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at h
    exact h
  have hB11 : B₁₁.det = orderedMinor A⁻¹ I J hIJ := by
    unfold orderedMinor
    apply congrArg Matrix.det
    ext a b
    have hb : J.orderEmbOfFin rfl (finCongr hIJ b) = J.orderEmbOfFin hIJ.symm b :=
      orderEmbOfFin_cast J rfl hIJ.symm b
    simp only [B₁₁, B, Matrix.toBlocks₁₁, Matrix.submatrix_apply, Matrix.of_apply, eI, eJ,
      Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, shuffleEquiv, Equiv.coe_fn_mk,
      Sum.elim_inl, hb]
  have hC22 : C₂₂.det = orderedMinor A Jᶜ Iᶜ hcompCard.symm := by
    unfold orderedMinor
    let ec := finCongr hcompCard
    rw [← Matrix.det_submatrix_equiv_self ec.symm]
    apply congrArg Matrix.det
    ext a b
    have h1 : Jᶜ.orderEmbOfFin rfl (ec (ec.symm a)) = Jᶜ.orderEmbOfFin rfl a := by simp
    have h2 : Iᶜ.orderEmbOfFin rfl (ec.symm b) = Iᶜ.orderEmbOfFin hcompCard b :=
      orderEmbOfFin_cast Iᶜ rfl hcompCard b
    simp only [C₂₂, C, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, eI, eJ,
      Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, shuffleEquiv, Equiv.coe_fn_mk,
      Sum.elim_inr, ec, h1, h2]
  have hCdet : C.det =
      ((-1 : K) ^ ((∑ i ∈ I, i.val) + ∑ j ∈ J, j.val)) * A.det := by
    let σ : Equiv.Perm (Fin n) := (shufflePerm J) * (shufflePerm I)⁻¹
    have hcomp : C = (A.submatrix σ id).submatrix eI eI := by
      ext x y
      have hkey : σ (eI x) = eJ x := by
        simp only [σ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, shufflePerm, Equiv.trans_apply,
          Equiv.symm_trans_apply]
        have heIx : (shuffleEquiv I).symm (eI x) = x := (shuffleEquiv I).symm_apply_apply x
        rw [heIx]
        rcases x with a | b
        · simp only [eJ, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
          congr 1
          apply finSumFinEquiv.injective
          ext
          simp [finSumFinEquiv_apply_left]
        · simp only [eJ, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
          congr 1
          apply finSumFinEquiv.injective
          ext
          simp [finSumFinEquiv_apply_right, hIJ]
      simp [C, hkey]
    rw [hcomp, Matrix.det_submatrix_equiv_self eI, Matrix.det_permute, map_mul, map_inv,
      Int.units_inv_eq_self, sign_shufflePerm J, sign_shufflePerm I]
    have hsumA : ∑ a : Fin J.card, a.val = ∑ a : Fin I.card, a.val := by
      rw [← Equiv.sum_comp (finCongr hIJ)]
      rfl
    have hpow :
        ((-1 : ℤˣ) ^ ((∑ j ∈ J, j.val) + ∑ a : Fin J.card, a.val) *
          (-1 : ℤˣ) ^ ((∑ i ∈ I, i.val) + ∑ a : Fin I.card, a.val) : ℤˣ) =
        (-1 : ℤˣ) ^ ((∑ i ∈ I, i.val) + ∑ j ∈ J, j.val) := by
      rw [hsumA, ← pow_add]
      have hexp :
          ((∑ j ∈ J, j.val) + ∑ a : Fin I.card, a.val) +
            ((∑ i ∈ I, i.val) + ∑ a : Fin I.card, a.val) =
          ((∑ i ∈ I, i.val) + ∑ j ∈ J, j.val) + 2 * ∑ a : Fin I.card, a.val := by omega
      rw [hexp, pow_add, pow_mul]
      simp
    rw [hpow]
    simp [Units.val_pow_eq_pow_val]
  have hJminor : orderedMinor (Jmat * A⁻¹ * Jmat) I J hIJ =
      ((-1 : K) ^ ((∑ i ∈ I, i.val) + ∑ j ∈ J, j.val)) * orderedMinor A⁻¹ I J hIJ := by
    unfold orderedMinor
    have hsub :
        (Jmat * A⁻¹ * Jmat).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm) =
        Matrix.diagonal (fun a => (-1 : K) ^ (I.orderEmbOfFin rfl a).val) *
          A⁻¹.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm) *
          Matrix.diagonal (fun b => (-1 : K) ^ (J.orderEmbOfFin hIJ.symm b).val) := by
      ext a b
      simp [Jmat, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    have hprod : ∀ (S : Finset (Fin n)) (hS : S.card = I.card),
        ∏ a : Fin I.card, (-1 : K) ^ (S.orderEmbOfFin hS a).val =
          (-1 : K) ^ (∑ i ∈ S, i.val) := fun S hS => by
      rw [← Finset.prod_pow_eq_pow_sum]
      calc
        ∏ a : Fin I.card, (-1 : K) ^ (S.orderEmbOfFin hS a).val =
            ∏ x : S, (-1 : K) ^ x.val.val :=
          Fintype.prod_equiv (S.orderIsoOfFin hS).toEquiv _ _ (fun _ => rfl)
        _ = ∏ i ∈ S, (-1 : K) ^ i.val := Finset.prod_coe_sort S (fun i : Fin n => (-1 : K) ^ i.val)
    rw [hprod I rfl, hprod J hIJ.symm, pow_add]
    ring
  rw [hJminor, mul_right_comm, ← hCdet, ← hB11, mul_comm, hjac, hC22]

/-- Every square totally positive matrix over an ordered field is nonsingular and its
checkerboard-signed inverse `J * A⁻¹ * J` is totally positive. -/
theorem IsTotallyPositive.checkerboard_inv {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hA : IsTotallyPositive A) :
    let J : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun i => (-1 : K) ^ i.val
    IsUnit A.det ∧ IsTotallyPositive (J * A⁻¹ * J) := by
  intro J
  have hdet_pos : 0 < A.det := by
    cases n with
    | zero =>
      rw [Matrix.det_isEmpty]
      exact zero_lt_one
    | succ m =>
      have hpos := hA Finset.univ Finset.univ rfl Finset.univ_nonempty
      rwa [orderedMinor_univ] at hpos
  refine ⟨isUnit_iff_ne_zero.mpr (ne_of_gt hdet_pos), ?_⟩
  intro I Kset hIK _
  have hjac := det_checkerboard_inv_minor A (ne_of_gt hdet_pos) I Kset hIK
  have hrhs_pos : 0 < orderedMinor A Ksetᶜ Iᶜ
      (by rw [Finset.card_compl, Finset.card_compl, hIK]) := by
    rcases Ksetᶜ.eq_empty_or_nonempty with hemp | hne
    · rw [orderedMinor_eq_one_of_eq_empty A _ hemp]
      exact zero_lt_one
    · exact hA Ksetᶜ Iᶜ _ hne
  have hprod_pos : 0 < orderedMinor (J * A⁻¹ * J) I Kset hIK * A.det := hjac.symm ▸ hrhs_pos
  exact pos_of_mul_pos_left hprod_pos (le_of_lt hdet_pos)

/-! ### 2. Fekete (1912) contiguous-minor & Gasca–Peña (1992) `m * n` initial-minor criteria -/

/-- A finset `I : Finset (Fin m)` is **contiguous** (order-convex) if `i, j ∈ I` and `i ≤ k ≤ j`
imply `k ∈ I`. -/
@[expose] def IsContiguousFinset {m : ℕ} (I : Finset (Fin m)) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, ∀ k : Fin m, i ≤ k → k ≤ j → k ∈ I

/-- A finset `I : Finset (Fin m)` is **initial** if it is downward-closed in `Fin m`. -/
@[expose] def IsInitialFinset {m : ℕ} (I : Finset (Fin m)) : Prop :=
  ∀ i ∈ I, ∀ i' : Fin m, i' ≤ i → i' ∈ I

instance instDecidableIsContiguousFinset {m : ℕ} (I : Finset (Fin m)) :
    Decidable (IsContiguousFinset I) :=
  inferInstanceAs (Decidable (∀ i ∈ I, ∀ j ∈ I, ∀ k : Fin m, i ≤ k → k ≤ j → k ∈ I))

instance instDecidableIsInitialFinset {m : ℕ} (I : Finset (Fin m)) :
    Decidable (IsInitialFinset I) :=
  inferInstanceAs (Decidable (∀ i ∈ I, ∀ i' : Fin m, i' ≤ i → i' ∈ I))

private theorem orderedMinor_congr {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) {I₁ I₂ : Finset (Fin m)} {J₁ J₂ : Finset (Fin n)}
    (hI : I₁ = I₂) (hJ : J₁ = J₂) (h₁ : I₁.card = J₁.card) (h₂ : I₂.card = J₂.card) :
    orderedMinor A I₁ J₁ h₁ = orderedMinor A I₂ J₂ h₂ := by
  subst hI hJ
  rfl

private def blockFinset {m : ℕ} (a k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => a ≤ i.val ∧ i.val < a + k

private theorem mem_blockFinset {m : ℕ} (a k : ℕ) (i : Fin m) :
    i ∈ blockFinset a k ↔ a ≤ i.val ∧ i.val < a + k := by
  simp [blockFinset]

private theorem card_blockFinset {m : ℕ} (a k : ℕ) (h : a + k ≤ m) :
    (blockFinset a k : Finset (Fin m)).card = k := by
  have hbij : (blockFinset a k : Finset (Fin m)).card = (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val - a, by
        have hm := (mem_blockFinset a k i).mp hi; omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (mem_blockFinset a k i₁).mp hi₁
      have h2 := (mem_blockFinset a k i₂).mp hi₂
      have hv := congrArg Fin.val heq
      ext
      dsimp only at hv
      omega
    · intro r _
      refine ⟨⟨a + r.val, by omega⟩,
        (mem_blockFinset a k _).mpr ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
      ext
      simp
  simpa [Fintype.card_fin] using hbij

private theorem isContiguousFinset_blockFinset {m : ℕ} (a k : ℕ) :
    IsContiguousFinset (blockFinset a k : Finset (Fin m)) := by
  intro i hi j hj x hix hxj
  have hi' := (mem_blockFinset a k i).mp hi
  have hj' := (mem_blockFinset a k j).mp hj
  exact (mem_blockFinset a k x).mpr ⟨le_trans hi'.left hix, lt_of_le_of_lt hxj hj'.right⟩

private theorem isInitialFinset_blockFinset_iff {m : ℕ} (a k : ℕ) (h : a + k ≤ m) (hk : 1 ≤ k) :
    IsInitialFinset (blockFinset a k : Finset (Fin m)) ↔ a = 0 := by
  constructor
  · intro hinit
    have ha_mem : (⟨a, by omega⟩ : Fin m) ∈ blockFinset a k :=
      (mem_blockFinset a k _).mpr ⟨le_rfl, by dsimp; omega⟩
    have h0_mem : (⟨0, by omega⟩ : Fin m) ∈ blockFinset a k :=
      hinit ⟨a, by omega⟩ ha_mem ⟨0, by omega⟩ (Fin.mk_le_mk.mpr (Nat.zero_le a))
    have h0' := (mem_blockFinset a k _).mp h0_mem
    dsimp only at h0'
    omega
  · intro ha i hi i' hi'
    subst ha
    have hi'' := (mem_blockFinset 0 k i).mp hi
    exact (mem_blockFinset 0 k i').mpr ⟨Nat.zero_le _, lt_of_le_of_lt hi' hi''.right⟩

private theorem exists_blockFinset_of_isContiguous {m : ℕ} {I : Finset (Fin m)}
    (hI : I.Nonempty) (hIc : IsContiguousFinset I) :
    let a := (I.min' hI).val
    let k := I.card
    a + k ≤ m ∧ I = blockFinset a k := by
  intro a k
  set lo := I.min' hI
  set hi := I.max' hI
  have hle : lo ≤ hi := Finset.min'_le I hi (Finset.max'_mem I hI)
  have hIeq : I = blockFinset lo.val (hi.val + 1 - lo.val) := by
    ext x
    rw [mem_blockFinset]
    constructor
    · intro hx
      have h1 : lo ≤ x := Finset.min'_le I x hx
      have h2 : x ≤ hi := Finset.le_max' I x hx
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact hIc lo (Finset.min'_mem I hI) hi (Finset.max'_mem I hI) x h1 (by omega)
  have hcard : k = hi.val + 1 - lo.val := by
    change I.card = hi.val + 1 - lo.val
    rw [hIeq, card_blockFinset _ _ (by have := hi.isLt; omega)]
  have hbound : a + k ≤ m := by
    have := hi.isLt
    change lo.val + k ≤ m
    omega
  refine ⟨hbound, ?_⟩
  ext x
  rw [hIeq, mem_blockFinset, mem_blockFinset]
  change (lo.val ≤ x.val ∧ x.val < lo.val + (hi.val + 1 - lo.val)) ↔
    (lo.val ≤ x.val ∧ x.val < lo.val + k)
  omega

private theorem blockFinset_max' {m : ℕ} (a k : ℕ) (h : a + k ≤ m) (hk : 1 ≤ k)
    (hne : (blockFinset a k : Finset (Fin m)).Nonempty) :
    (blockFinset a k : Finset (Fin m)).max' hne = ⟨a + k - 1, by omega⟩ := by
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun x hx => ?_
    have hx' := (mem_blockFinset a k x).mp hx
    exact Fin.mk_le_mk.mpr (by omega)
  · refine Finset.le_max' _ _ ?_
    exact (mem_blockFinset a k _).mpr ⟨by dsimp; omega, by dsimp; omega⟩

private theorem orderedMinor_blockFinset {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (a b k : ℕ) (ha : a + k ≤ m) (hb : b + k ≤ n) :
    orderedMinor A (blockFinset a k) (blockFinset b k)
        (by rw [card_blockFinset _ _ ha, card_blockFinset _ _ hb]) =
      (A.submatrix (fun r : Fin k => ⟨a + r.val, by omega⟩)
        (fun c : Fin k => ⟨b + c.val, by omega⟩)).det := by
  refine orderedMinor_eq_det_of_strictMono A (blockFinset a k) (blockFinset b k) _
    (card_blockFinset a k ha) ?_ ?_ ?_ ?_
  · intro r; exact (mem_blockFinset a k _).mpr ⟨by dsimp; omega, by dsimp; omega⟩
  · intro r₁ r₂ hlt; exact Fin.mk_lt_mk.mpr (by omega)
  · intro c; exact (mem_blockFinset b k _).mpr ⟨by dsimp; omega, by dsimp; omega⟩
  · intro c₁ c₂ hlt; exact Fin.mk_lt_mk.mpr (by omega)

private theorem exists_blockFinset_pair_of_isContiguous {m n : ℕ}
    {I : Finset (Fin m)} {J : Finset (Fin n)} (hIJ : I.card = J.card)
    (hIne : I.Nonempty) (hIc : IsContiguousFinset I) (hJc : IsContiguousFinset J) :
    ∃ (a b : ℕ) (_ha : a + I.card ≤ m) (_hb : b + I.card ≤ n),
      1 ≤ I.card ∧ I = blockFinset a I.card ∧ J = blockFinset b I.card ∧
      (IsInitialFinset I → a = 0) ∧ (IsInitialFinset J → b = 0) := by
  have hJne : J.Nonempty := Finset.card_pos.mp (hIJ ▸ Finset.card_pos.mpr hIne)
  rcases exists_blockFinset_of_isContiguous hIne hIc with ⟨ha, hIeq⟩
  rcases exists_blockFinset_of_isContiguous hJne hJc with ⟨hb, hJeq⟩
  have hk1 : 1 ≤ I.card := Finset.card_pos.mpr hIne
  have hb' : (J.min' hJne).val + I.card ≤ n := by omega
  have hJeq' : J = blockFinset (J.min' hJne).val I.card := hIJ ▸ hJeq
  exact ⟨(I.min' hIne).val, (J.min' hJne).val, ha, hb', hk1, hIeq, hJeq',
    fun hi => (isInitialFinset_blockFinset_iff _ _ ha hk1).mp (hIeq ▸ hi),
    fun hj => (isInitialFinset_blockFinset_iff _ _ hb' hk1).mp (hJeq' ▸ hj)⟩

private theorem exists_orderedMinor_blockFinset_of_isContiguous {R : Type*} [CommRing R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) {I : Finset (Fin m)} {J : Finset (Fin n)}
    (hIJ : I.card = J.card) (hIne : I.Nonempty)
    (hIc : IsContiguousFinset I) (hJc : IsContiguousFinset J) :
    ∃ (a b : ℕ) (ha : a + I.card ≤ m) (hb : b + I.card ≤ n),
      1 ≤ I.card ∧ (IsInitialFinset I → a = 0) ∧ (IsInitialFinset J → b = 0) ∧
      orderedMinor M I J hIJ = orderedMinor M (blockFinset a I.card) (blockFinset b I.card)
        (by rw [card_blockFinset _ _ ha, card_blockFinset _ _ hb]) := by
  rcases exists_blockFinset_pair_of_isContiguous hIJ hIne hIc hJc with
    ⟨a, b, ha, hb, hk, hIeq, hJeq, hiI, hiJ⟩
  exact ⟨a, b, ha, hb, hk, hiI, hiJ, orderedMinor_congr M hIeq hJeq hIJ _⟩

/-- Exact count of nonempty equal-size initial-contiguous minor pairs of an `m × n` matrix. -/
theorem card_initialContiguousPairs (m n : ℕ) :
    ((Finset.univ : Finset (Finset (Fin m) × Finset (Fin n))).filter fun p =>
      p.fst.card = p.snd.card ∧ p.fst.Nonempty ∧
      IsContiguousFinset p.fst ∧ IsContiguousFinset p.snd ∧
      (IsInitialFinset p.fst ∨ IsInitialFinset p.snd)).card = m * n := by
  have hbij :
      ((Finset.univ : Finset (Finset (Fin m) × Finset (Fin n))).filter fun p =>
        p.fst.card = p.snd.card ∧ p.fst.Nonempty ∧
        IsContiguousFinset p.fst ∧ IsContiguousFinset p.snd ∧
        (IsInitialFinset p.fst ∨ IsInitialFinset p.snd)).card =
      (Finset.univ : Finset (Fin m × Fin n)).card := by
    refine Finset.card_bij
      (fun p hp =>
        let hneI : p.fst.Nonempty := (Finset.mem_filter.mp hp).right.right.left
        let hcard : p.fst.card = p.snd.card := (Finset.mem_filter.mp hp).right.left
        let hneJ : p.snd.Nonempty := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hneI)
        (p.fst.max' hneI, p.snd.max' hneJ))
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).right
      have h2 := (Finset.mem_filter.mp hp₂).right
      have hneJ₁ : p₁.snd.Nonempty :=
        Finset.card_pos.mp (h1.left ▸ Finset.card_pos.mpr h1.right.left)
      have hneJ₂ : p₂.snd.Nonempty :=
        Finset.card_pos.mp (h2.left ▸ Finset.card_pos.mpr h2.right.left)
      rcases exists_blockFinset_pair_of_isContiguous h1.left h1.right.left h1.right.right.left
          h1.right.right.right.left with
        ⟨a₁, b₁, ha₁, hb₁, hk₁, hI₁, hJ₁, hiI₁, hiJ₁⟩
      rcases exists_blockFinset_pair_of_isContiguous h2.left h2.right.left h2.right.right.left
          h2.right.right.right.left with
        ⟨a₂, b₂, ha₂, hb₂, hk₂, hI₂, hJ₂, hiI₂, hiJ₂⟩
      have hinit₁ : a₁ = 0 ∨ b₁ = 0 := h1.right.right.right.right.imp hiI₁ hiJ₁
      have hinit₂ : a₂ = 0 ∨ b₂ = 0 := h2.right.right.right.right.imp hiI₂ hiJ₂
      have hmax_of : ∀ {r a k : ℕ} {S : Finset (Fin r)} (hne : S.Nonempty)
          (ha : a + k ≤ r) (hk : 1 ≤ k) (hS : S = blockFinset a k),
          (S.max' hne).val = a + k - 1 := by
        intro r a k S hne ha hk hS
        have hm := blockFinset_max' a k ha hk (hS ▸ hne)
        have hm' : S.max' hne = ⟨a + k - 1, by omega⟩ := by simpa [← hS] using hm
        exact congrArg Fin.val hm'
      have hmaxI₁ := hmax_of h1.right.left ha₁ hk₁ hI₁
      have hmaxJ₁ := hmax_of hneJ₁ hb₁ hk₁ hJ₁
      have hmaxI₂ := hmax_of h2.right.left ha₂ hk₂ hI₂
      have hmaxJ₂ := hmax_of hneJ₂ hb₂ hk₂ hJ₂
      have hfst : (p₁.fst.max' h1.right.left).val = (p₂.fst.max' h2.right.left).val :=
        congrArg (fun q : Fin m × Fin n => q.fst.val) heq
      have hsnd : (p₁.snd.max' hneJ₁).val = (p₂.snd.max' hneJ₂).val :=
        congrArg (fun q : Fin m × Fin n => q.snd.val) heq
      have hcardEq : p₁.fst.card = p₂.fst.card := by omega
      have haEq : a₁ = a₂ := by omega
      have hbEq : b₁ = b₂ := by omega
      exact Prod.ext (by rw [hI₁, hI₂, haEq, hcardEq]) (by rw [hJ₁, hJ₂, hbEq, hcardEq])
    · intro q _
      set r := min q.fst.val q.snd.val
      have ha : (q.fst.val - r) + (r + 1) ≤ m := by have := q.fst.isLt; omega
      have hb : (q.snd.val - r) + (r + 1) ≤ n := by have := q.snd.isLt; omega
      let I : Finset (Fin m) := blockFinset (q.fst.val - r) (r + 1)
      let J : Finset (Fin n) := blockFinset (q.snd.val - r) (r + 1)
      have hneI : I.Nonempty := Finset.card_pos.mp (by rw [card_blockFinset _ _ ha]; omega)
      have hneJ : J.Nonempty := Finset.card_pos.mp (by rw [card_blockFinset _ _ hb]; omega)
      have hmem : (I, J) ∈ (Finset.univ : Finset (Finset (Fin m) × Finset (Fin n))).filter
          fun p => p.fst.card = p.snd.card ∧ p.fst.Nonempty ∧
            IsContiguousFinset p.fst ∧ IsContiguousFinset p.snd ∧
            (IsInitialFinset p.fst ∨ IsInitialFinset p.snd) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, hneI,
          isContiguousFinset_blockFinset _ _, isContiguousFinset_blockFinset _ _, ?_⟩
        · rw [card_blockFinset _ _ ha, card_blockFinset _ _ hb]
        · rcases le_total q.fst.val q.snd.val with hle | hle
          · left
            rw [isInitialFinset_blockFinset_iff _ _ ha (by omega)]
            omega
          · right
            rw [isInitialFinset_blockFinset_iff _ _ hb (by omega)]
            omega
      refine ⟨(I, J), hmem, ?_⟩
      ext
      · have hm := blockFinset_max' (q.fst.val - r) (r + 1) ha (by omega) hneI
        simpa [I] using congrArg Fin.val hm |> fun h => by dsimp only at h; omega
      · have hm := blockFinset_max' (q.snd.val - r) (r + 1) hb (by omega) hneJ
        simpa [J] using congrArg Fin.val hm |> fun h => by dsimp only at h; omega
  simpa [Fintype.card_prod, Fintype.card_fin] using hbij

private theorem blockMinor_pos_of_initialContiguous {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (hinit : ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
      I.Nonempty → IsContiguousFinset I → IsContiguousFinset J →
      (IsInitialFinset I ∨ IsInitialFinset J) → 0 < orderedMinor A I J hIJ) :
    ∀ s a b k (ha : a + k ≤ m) (hb : b + k ≤ n), a + b = s → 1 ≤ k →
      0 < orderedMinor A (blockFinset a k) (blockFinset b k)
        (by rw [card_blockFinset _ _ ha, card_blockFinset _ _ hb]) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ihs =>
    intro a b k
    induction k with
    | zero => intro _ _ _ hk; omega
    | succ k' ihk =>
      intro ha hb hs _
      rcases Nat.eq_zero_or_pos a with rfl | hapos
      · refine hinit (blockFinset 0 (k' + 1)) (blockFinset b (k' + 1)) _ ?_
          (isContiguousFinset_blockFinset _ _) (isContiguousFinset_blockFinset _ _) ?_
        · exact Finset.card_pos.mp (by rw [card_blockFinset _ _ ha]; omega)
        · left; exact (isInitialFinset_blockFinset_iff 0 (k' + 1) ha (by omega)).mpr rfl
      · rcases Nat.eq_zero_or_pos b with rfl | hbpos
        · refine hinit (blockFinset a (k' + 1)) (blockFinset 0 (k' + 1)) _ ?_
            (isContiguousFinset_blockFinset _ _) (isContiguousFinset_blockFinset _ _) ?_
          · exact Finset.card_pos.mp (by rw [card_blockFinset _ _ ha]; omega)
          · right; exact (isInitialFinset_blockFinset_iff 0 (k' + 1) hb (by omega)).mpr rfl
        · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hapos)
          obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hbpos)
          have ha_big : a' + (k' + 2) ≤ m := by omega
          have hb_big : b' + (k' + 2) ≤ n := by omega
          let M : Matrix (Fin (k' + 2)) (Fin (k' + 2)) K :=
            A.submatrix (fun r : Fin (k' + 2) => ⟨a' + r.val, by omega⟩)
              (fun c : Fin (k' + 2) => ⟨b' + c.val, by omega⟩)
          have hdj := desnanot_jacobi_det M
          dsimp only at hdj
          have hMdet : M.det =
              orderedMinor A (blockFinset a' (k' + 2)) (blockFinset b' (k' + 2))
                (by rw [card_blockFinset _ _ ha_big, card_blockFinset _ _ hb_big]) :=
            (orderedMinor_blockFinset A a' b' (k' + 2) ha_big hb_big).symm
          have hblock_det : ∀ {p q r : ℕ} (hp : p + r ≤ m) (hq : q + r ≤ n)
              (f g : Fin r → Fin (k' + 2))
              (_ : ∀ i : Fin r, a' + (f i).val = p + i.val)
              (_ : ∀ j : Fin r, b' + (g j).val = q + j.val),
              (M.submatrix f g).det =
                orderedMinor A (blockFinset p r) (blockFinset q r)
                  (by rw [card_blockFinset _ _ hp, card_blockFinset _ _ hq]) := by
            intro p q r hp hq f g hf hg
            rw [orderedMinor_blockFinset A p q r hp hq]
            apply congrArg Matrix.det
            ext i j
            simp only [M, Matrix.submatrix_apply]
            congr 1
            · exact Fin.ext (hf i)
            · exact Fin.ext (hg j)
          have hFF := hblock_det ha hb Fin.succ Fin.succ
            (fun i => by simp; omega) (fun j => by simp; omega)
          have hLL := hblock_det (by omega : a' + (k' + 1) ≤ m) (by omega : b' + (k' + 1) ≤ n)
            Fin.castSucc Fin.castSucc (fun _ => rfl) (fun _ => rfl)
          have hFL := hblock_det ha (by omega : b' + (k' + 1) ≤ n) Fin.succ Fin.castSucc
            (fun i => by simp; omega) (fun _ => rfl)
          have hLF := hblock_det (by omega : a' + (k' + 1) ≤ m) hb Fin.castSucc Fin.succ
            (fun _ => rfl) (fun j => by simp; omega)
          have hinner_pos : 0 < (M.submatrix (fun i : Fin k' => i.castSucc.succ)
              (fun i : Fin k' => i.castSucc.succ)).det := by
            cases k' with
            | zero =>
              rw [Matrix.det_isEmpty]
              exact zero_lt_one
            | succ k'' =>
              rw [hblock_det (by omega : a' + 1 + (k'' + 1) ≤ m)
                (by omega : b' + 1 + (k'' + 1) ≤ n)
                (fun i : Fin (k'' + 1) => i.castSucc.succ)
                (fun i : Fin (k'' + 1) => i.castSucc.succ)
                (fun i => by simp; omega) (fun j => by simp; omega)]
              exact ihk (by omega) (by omega) hs (by omega)
          have hM_pos : 0 < M.det := by
            rw [hMdet]
            exact ihs (a' + b') (by omega) a' b' (k' + 2) ha_big hb_big rfl (by omega)
          have hLL_pos : 0 < (M.submatrix Fin.castSucc Fin.castSucc).det := by
            rw [hLL]
            exact ihs (a' + b') (by omega) a' b' (k' + 1) (by omega) (by omega) rfl (by omega)
          have hFL_pos : 0 < (M.submatrix Fin.succ Fin.castSucc).det := by
            rw [hFL]
            exact ihs ((a' + 1) + b') (by omega) (a' + 1) b' (k' + 1) ha (by omega) rfl (by omega)
          have hLF_pos : 0 < (M.submatrix Fin.castSucc Fin.succ).det := by
            rw [hLF]
            exact ihs (a' + (b' + 1)) (by omega) a' (b' + 1) (k' + 1) (by omega) hb rfl (by omega)
          have hprod : 0 < (M.submatrix Fin.succ Fin.succ).det *
              (M.submatrix Fin.castSucc Fin.castSucc).det := by
            have heq : (M.submatrix Fin.succ Fin.succ).det *
                (M.submatrix Fin.castSucc Fin.castSucc).det =
                M.det * (M.submatrix (fun i : Fin k' => i.castSucc.succ)
                  (fun i : Fin k' => i.castSucc.succ)).det +
                (M.submatrix Fin.succ Fin.castSucc).det *
                  (M.submatrix Fin.castSucc Fin.succ).det := by
              rw [hdj]
              ring
            rw [heq]
            exact add_pos (mul_pos hM_pos hinner_pos) (mul_pos hFL_pos hLF_pos)
          rw [← hFF]
          exact pos_of_mul_pos_left hprod (le_of_lt hLL_pos)

private theorem fekete_three_term_det {R : Type*} [CommRing R] {k : ℕ}
    (C : Matrix (Fin (k + 2)) (Fin (k + 1)) R) (t' : Fin k) :
    let t : Fin (k + 2) := (Fin.castSucc t').succ
    let dropBoth : Fin k → Fin (k + 2) := fun i => (Fin.castSucc i).succ
    (C.submatrix t.succAbove id).det * (C.submatrix dropBoth Fin.succ).det =
      (C.submatrix (Fin.succ ∘ t'.castSucc.succAbove) Fin.succ).det *
        (C.submatrix Fin.castSucc id).det +
      (C.submatrix Fin.succ id).det *
        (C.submatrix (Fin.castSucc ∘ t'.succ.succAbove) Fin.succ).det := by
  intro t dropBoth
  let M : Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
    Matrix.of fun i j => Fin.lastCases (if i = t then 1 else 0) (fun j' => C i j') j
  have hdj := desnanot_jacobi_det M
  dsimp only at hdj
  have hM_last : ∀ i : Fin (k + 2), M i (Fin.last (k + 1)) = if i = t then 1 else 0 := fun i => by
    simp [M]
  have hM_cast : ∀ (i : Fin (k + 2)) (j : Fin (k + 1)), M i j.castSucc = C i j := fun i j => by
    simp [M]
  have hdet_last : ∀ {m : ℕ} (N : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (r : Fin (m + 1)),
      (∀ i, N i (Fin.last m) = if i = r then 1 else 0) →
      N.det = (-1 : R) ^ (r.val + m) * (N.submatrix r.succAbove Fin.castSucc).det := by
    intro m N r hcol
    rw [Matrix.det_succ_column N (Fin.last m), Finset.sum_eq_single r]
    · simp only [Fin.val_last, hcol r, ↓reduceIte, mul_one]
      congr 2; ext i j; simp [Matrix.submatrix_apply, Fin.succAbove_last]
    · intro i _ hir; simp [hcol i, hir]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hM_det : M.det = (-1 : R) ^ (t.val + (k + 1)) * (C.submatrix t.succAbove id).det := by
    rw [hdet_last M t hM_last]
    congr 2; ext i j; simp [hM_cast]
  have hM_both : M.submatrix dropBoth dropBoth = C.submatrix dropBoth Fin.succ := by
    ext i j
    have hsucc : dropBoth j = (Fin.succ j).castSucc := by ext; simp [dropBoth]
    simp only [Matrix.submatrix_apply, hsucc, hM_cast]
  have hM_LL : M.submatrix Fin.castSucc Fin.castSucc = C.submatrix Fin.castSucc id := by
    ext i j; simp [hM_cast]
  have hM_FL : M.submatrix Fin.succ Fin.castSucc = C.submatrix Fin.succ id := by
    ext i j; simp [hM_cast]
  have hcol_succ : ∀ j : Fin k, Fin.succ j.castSucc = (Fin.succ j).castSucc := fun j => by
    ext; simp
  have hM_FF : (M.submatrix Fin.succ Fin.succ).det =
      (-1 : R) ^ (t'.val + k) *
        (C.submatrix (Fin.succ ∘ t'.castSucc.succAbove) Fin.succ).det := by
    rw [hdet_last (M.submatrix Fin.succ Fin.succ) t'.castSucc (fun i => by
      simp only [Matrix.submatrix_apply, Fin.succ_last, hM_last, t]
      by_cases hi : i = t'.castSucc
      · simp [hi]
      · simp [hi])]
    simp only [Fin.val_castSucc]
    congr 2; ext i j
    simp only [Matrix.submatrix_apply, hcol_succ, hM_cast, Function.comp_apply]
  have hM_LF : (M.submatrix Fin.castSucc Fin.succ).det =
      (-1 : R) ^ (t.val + k) *
        (C.submatrix (Fin.castSucc ∘ t'.succ.succAbove) Fin.succ).det := by
    rw [hdet_last (M.submatrix Fin.castSucc Fin.succ) t'.succ (fun i => by
      simp only [Matrix.submatrix_apply, Fin.succ_last, hM_last]
      have hcast : t'.succ.castSucc = t := by ext; simp [t]
      by_cases hi : i = t'.succ
      · simp [hi, hcast]
      · have hne : i.castSucc ≠ t := fun h => hi (Fin.castSucc_injective _ (h.trans hcast.symm))
        simp [hi, hne])]
    have hval : t'.succ.val = t.val := by simp [t]
    rw [hval]
    congr 2; ext i j
    simp only [Matrix.submatrix_apply, hcol_succ, hM_cast, Function.comp_apply]
  set s : R := (-1 : R) ^ (t'.val + k)
  have hs1 : (-1 : R) ^ (t.val + (k + 1)) = s := by
    have hexp : t.val + (k + 1) = (t'.val + k) + 2 := by simp [t]; omega
    rw [hexp, pow_add]
    simp [s]
  have hs2 : (-1 : R) ^ (t.val + k) = -s := by
    have hexp : t.val + k = (t'.val + k) + 1 := by simp [t]; omega
    rw [hexp, pow_succ]
    ring
  have hs_sq : s * s = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  rw [hM_det, hM_both, hM_FF, hM_LL, hM_FL, hM_LF, hs1, hs2] at hdj
  have hmul := congrArg (fun x => s * x) hdj
  calc
    (C.submatrix t.succAbove id).det * (C.submatrix dropBoth Fin.succ).det
        = (s * s) * ((C.submatrix t.succAbove id).det * (C.submatrix dropBoth Fin.succ).det) := by
          rw [hs_sq, one_mul]
    _ = s * (s * (C.submatrix t.succAbove id).det * (C.submatrix dropBoth Fin.succ).det) := by ring
    _ = s * (s * (C.submatrix (Fin.succ ∘ t'.castSucc.succAbove) Fin.succ).det *
            (C.submatrix Fin.castSucc id).det -
          (C.submatrix Fin.succ id).det *
            (-s * (C.submatrix (Fin.castSucc ∘ t'.succ.succAbove) Fin.succ).det)) := hmul
    _ = (s * s) * ((C.submatrix (Fin.succ ∘ t'.castSucc.succAbove) Fin.succ).det *
            (C.submatrix Fin.castSucc id).det +
          (C.submatrix Fin.succ id).det *
            (C.submatrix (Fin.castSucc ∘ t'.succ.succAbove) Fin.succ).det) := by ring
    _ = _ := by rw [hs_sq, one_mul]

private theorem orderedMinor_pos_of_contiguous_col {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (hcontig : ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
      I.Nonempty → IsContiguousFinset I → IsContiguousFinset J →
      0 < orderedMinor A I J hIJ) :
    ∀ c (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
      I.card = c → I.Nonempty → IsContiguousFinset J → 0 < orderedMinor A I J hIJ := by
  intro c
  induction c with
  | zero =>
    intro I _ _ hc hne _
    have := Finset.card_pos.mpr hne
    omega
  | succ c' ihc =>
    cases c' with
    | zero =>
      intro I J hIJ hc hne hJc
      refine hcontig I J hIJ hne ?_ hJc
      intro i hi j hj x hix hxj
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hc
      simp only [Finset.mem_singleton] at hi hj ⊢
      subst hi; subst hj
      exact le_antisymm hxj hix
    | succ k =>
      have hdisp :
          ∀ d (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
            I.card = k + 2 → (hI : I.Nonempty) →
            (I.max' hI).val + 1 - (I.min' hI).val - I.card = d →
            IsContiguousFinset J → 0 < orderedMinor A I J hIJ := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ihd =>
          intro I J hIJ hcard hI hd hJc
          by_cases hIc : IsContiguousFinset I
          · exact hcontig I J hIJ hI hIc hJc
          · have hex : ∃ x : Fin m, I.min' hI < x ∧ x < I.max' hI ∧ x ∉ I := by
              unfold IsContiguousFinset at hIc
              push Not at hIc
              rcases hIc with ⟨i, hi, j, hj, x, hix, hxj, hxnot⟩
              have hmin : I.min' hI ≤ i := Finset.min'_le I i hi
              have hmax : j ≤ I.max' hI := Finset.le_max' I j hj
              have hne1 : I.min' hI ≠ x := fun h => hxnot (h ▸ Finset.min'_mem I hI)
              have hne2 : x ≠ I.max' hI := fun h => hxnot (h ▸ Finset.max'_mem I hI)
              exact ⟨x, lt_of_le_of_ne (le_trans hmin hix) hne1,
                lt_of_le_of_ne (le_trans hxj hmax) hne2, hxnot⟩
            rcases hex with ⟨x, hminx, hxmax, hxnot⟩
            let I' := insert x I
            have hI'card : I'.card = k + 3 := by
              rw [Finset.card_insert_of_notMem hxnot, hcard]
            have hI'ne : I'.Nonempty := Finset.insert_nonempty x I
            have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
            have hJcard : J.card = k + 2 := by omega
            let eI' : Fin (k + 3) ↪o Fin m := I'.orderEmbOfFin hI'card
            let eJ : Fin (k + 2) ↪o Fin n := J.orderEmbOfFin hJcard
            have hx_mem : x ∈ I' := Finset.mem_insert_self x I
            obtain ⟨t, ht⟩ : ∃ t : Fin (k + 3), eI' t = x := by
              have hmem : x ∈ Set.range eI' := by
                rw [Finset.range_orderEmbOfFin]
                exact hx_mem
              exact hmem
            have hbounds : ∀ y ∈ I', I.min' hI ≤ y ∧ y ≤ I.max' hI := fun y hy => by
              rcases Finset.mem_insert.mp hy with rfl | hyI
              · exact ⟨le_of_lt hminx, le_of_lt hxmax⟩
              · exact ⟨Finset.min'_le I y hyI, Finset.le_max' I y hyI⟩
            have hminI' : eI' 0 = I.min' hI := by
              have h0 : eI' 0 = I'.min' hI'ne := Finset.orderEmbOfFin_zero hI'card (by omega)
              rw [h0]
              exact le_antisymm
                (Finset.min'_le I' _ (Finset.mem_insert_of_mem (Finset.min'_mem I hI)))
                (Finset.le_min' I' hI'ne _ fun y hy => (hbounds y hy).left)
            have hmaxI' : eI' (Fin.last (k + 2)) = I.max' hI := by
              have hlast : eI' (Fin.last (k + 2)) = I'.max' hI'ne :=
                Finset.orderEmbOfFin_last hI'card (by omega)
              rw [hlast]
              exact le_antisymm
                (Finset.max'_le I' hI'ne _ fun y hy => (hbounds y hy).right)
                (Finset.le_max' I' _ (Finset.mem_insert_of_mem (Finset.max'_mem I hI)))
            have ht0 : 0 < t.val := by
              by_contra h
              have htzero : t = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
              rw [htzero, hminI'] at ht
              exact ne_of_lt hminx ht
            have htlast : t.val < k + 2 := by
              by_contra h
              have hteq : t = Fin.last (k + 2) :=
                Fin.ext (by simp only [Fin.val_last]; have := t.isLt; omega)
              rw [hteq, hmaxI'] at ht
              exact ne_of_lt hxmax ht.symm
            let t' : Fin (k + 1) := ⟨t.val - 1, by omega⟩
            have ht_eq : (Fin.castSucc t').succ = t := by ext; simp [t']; omega
            let C : Matrix (Fin (k + 3)) (Fin (k + 2)) K := A.submatrix eI' eJ
            have h3 := fekete_three_term_det C t'
            dsimp only at h3
            rw [ht_eq] at h3
            let J_R := J.erase (eJ 0)
            have hJR_card : J_R.card = k + 1 := by
              rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J hJcard 0), hJcard]
              omega
            have hJR_contig : IsContiguousFinset J_R := by
              intro a ha b hb y hay hyb
              have ha' := Finset.mem_erase.mp ha
              have hb' := Finset.mem_erase.mp hb
              refine Finset.mem_erase.mpr ⟨?_, hJc a ha'.right b hb'.right y hay hyb⟩
              have he0 : eJ 0 = J.min' hJne := Finset.orderEmbOfFin_zero hJcard (by omega)
              have hlt : eJ 0 < a :=
                lt_of_le_of_ne (he0 ▸ Finset.min'_le J a ha'.right) ha'.left.symm
              exact ne_of_gt (lt_of_lt_of_le hlt hay)
            have hJR_mem : ∀ j : Fin (k + 1), eJ j.succ ∈ J_R := by
              intro j
              refine Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem J hJcard j.succ⟩
              exact ne_of_gt (eJ.strictMono (Fin.succ_pos j))
            have hJR_mono : StrictMono (fun j : Fin (k + 1) => eJ j.succ) :=
              fun _ _ hlt => eJ.strictMono (Fin.succ_lt_succ_iff.mpr hlt)
            -- 1. Main minor: C.submatrix t.succAbove id = orderedMinor A I J
            have hD1 : (C.submatrix t.succAbove id).det = orderedMinor A I J hIJ := by
              symm
              refine orderedMinor_eq_det_of_strictMono A I J hIJ hcard ?_ ?_ ?_ ?_
              · intro a
                have hmem := Finset.orderEmbOfFin_mem I' hI'card (t.succAbove a)
                have hne : eI' (t.succAbove a) ≠ x := by
                  rw [← ht]
                  exact eI'.injective.ne (Fin.succAbove_ne t a)
                rcases Finset.mem_insert.mp hmem with hEq | hIn
                · exact absurd hEq hne
                · exact hIn
              · exact fun _ _ hlt => eI'.strictMono (Fin.strictMono_succAbove t hlt)
              · exact fun b => Finset.orderEmbOfFin_mem J hJcard b
              · exact eJ.strictMono
            -- 2. I_both := (I'.erase (eI' 0)).erase (eI' (Fin.last (k + 2)))
            let I_both := (I'.erase (eI' 0)).erase (eI' (Fin.last (k + 2)))
            have h0_ne_last : eI' 0 ≠ eI' (Fin.last (k + 2)) :=
              eI'.injective.ne (by intro h; have := congrArg Fin.val h; simp at this)
            have hIboth_card : I_both.card = k + 1 := by
              have hm1 : eI' (Fin.last (k + 2)) ∈ I'.erase (eI' 0) :=
                Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.orderEmbOfFin_mem I' hI'card _⟩
              rw [Finset.card_erase_of_mem hm1,
                Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I' hI'card 0), hI'card]
              omega
            have hIboth_ne : I_both.Nonempty := Finset.card_pos.mp (by omega)
            have hD2 : (C.submatrix (fun i : Fin (k + 1) => i.castSucc.succ) Fin.succ).det =
                orderedMinor A I_both J_R (by rw [hIboth_card, hJR_card]) := by
              symm
              refine orderedMinor_eq_det_of_strictMono A I_both J_R _ hIboth_card ?_ ?_
                hJR_mem hJR_mono
              · intro a
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
                  Finset.orderEmbOfFin_mem I' hI'card _⟩⟩
                · exact eI'.injective.ne
                    (by intro h; have := congrArg Fin.val h; simp at this; omega)
                · exact eI'.injective.ne (Fin.succ_ne_zero _)
              · exact fun _ _ hlt => eI'.strictMono (by exact Fin.succ_lt_succ_iff.mpr hlt)
            -- 3. I_no0 := I.erase (eI' 0)
            let I_no0 := I.erase (I.min' hI)
            have hIno0_card : I_no0.card = k + 1 := by
              rw [Finset.card_erase_of_mem (Finset.min'_mem I hI), hcard]
              omega
            have hIno0_ne : I_no0.Nonempty := Finset.card_pos.mp (by omega)
            have hD3 : (C.submatrix (Fin.succ ∘ t'.castSucc.succAbove) Fin.succ).det =
                orderedMinor A I_no0 J_R (by rw [hIno0_card, hJR_card]) := by
              symm
              refine orderedMinor_eq_det_of_strictMono A I_no0 J_R _ hIno0_card ?_ ?_
                hJR_mem hJR_mono
              · intro a
                have hmem := Finset.orderEmbOfFin_mem I' hI'card (t'.castSucc.succAbove a).succ
                have hne_x : eI' (t'.castSucc.succAbove a).succ ≠ x := by
                  rw [← ht, ← ht_eq]
                  exact eI'.injective.ne (fun h => Fin.succAbove_ne t'.castSucc a
                    (Fin.succ_injective _ h))
                have hmemI : eI' (t'.castSucc.succAbove a).succ ∈ I := by
                  rcases Finset.mem_insert.mp hmem with hEq | hIn
                  · exact absurd hEq hne_x
                  · exact hIn
                refine Finset.mem_erase.mpr ⟨?_, hmemI⟩
                rw [← hminI']
                exact eI'.injective.ne (Fin.succ_ne_zero _)
              · exact fun _ _ hlt => eI'.strictMono
                  (Fin.succ_lt_succ_iff.mpr (Fin.strictMono_succAbove t'.castSucc hlt))
            -- 4. I_nolast := I'.erase (I.max' hI)
            let I_nolast := I'.erase (I.max' hI)
            have hInolast_card : I_nolast.card = k + 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem (Finset.max'_mem I hI)),
                hI'card]
              omega
            have hInolast_ne : I_nolast.Nonempty := Finset.card_pos.mp (by omega)
            have hD4 : (C.submatrix Fin.castSucc id).det =
                orderedMinor A I_nolast J (by rw [hInolast_card, hJcard]) := by
              symm
              refine orderedMinor_eq_det_of_strictMono A I_nolast J _ hInolast_card ?_ ?_
                (fun b => Finset.orderEmbOfFin_mem J hJcard b) eJ.strictMono
              · intro a
                refine Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem I' hI'card _⟩
                rw [← hmaxI']
                exact eI'.injective.ne (Fin.castSucc_ne_last a)
              · exact fun _ _ hlt => eI'.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hlt)
            -- 5. I_nofirst := I'.erase (I.min' hI)
            let I_nofirst := I'.erase (I.min' hI)
            have hInofirst_card : I_nofirst.card = k + 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem (Finset.min'_mem I hI)),
                hI'card]
              omega
            have hInofirst_ne : I_nofirst.Nonempty := Finset.card_pos.mp (by omega)
            have hD5 : (C.submatrix Fin.succ id).det =
                orderedMinor A I_nofirst J (by rw [hInofirst_card, hJcard]) := by
              symm
              refine orderedMinor_eq_det_of_strictMono A I_nofirst J _ hInofirst_card ?_ ?_
                (fun b => Finset.orderEmbOfFin_mem J hJcard b) eJ.strictMono
              · intro a
                refine Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem I' hI'card _⟩
                rw [← hminI']
                exact eI'.injective.ne (Fin.succ_ne_zero a)
              · exact fun _ _ hlt => eI'.strictMono (Fin.succ_lt_succ_iff.mpr hlt)
            -- 6. I_nomax := I.erase (I.max' hI)
            let I_nomax := I.erase (I.max' hI)
            have hInomax_card : I_nomax.card = k + 1 := by
              rw [Finset.card_erase_of_mem (Finset.max'_mem I hI), hcard]
              omega
            have hInomax_ne : I_nomax.Nonempty := Finset.card_pos.mp (by omega)
            have hD6 : (C.submatrix (Fin.castSucc ∘ t'.succ.succAbove) Fin.succ).det =
                orderedMinor A I_nomax J_R (by rw [hInomax_card, hJR_card]) := by
              symm
              refine orderedMinor_eq_det_of_strictMono A I_nomax J_R _ hInomax_card ?_ ?_
                hJR_mem hJR_mono
              · intro a
                have hmem := Finset.orderEmbOfFin_mem I' hI'card (t'.succ.succAbove a).castSucc
                have hne_x : eI' (t'.succ.succAbove a).castSucc ≠ x := by
                  rw [← ht]
                  intro hEq
                  have h1 := eI'.injective hEq
                  have h2 : (t'.succ.succAbove a).val = t'.succ.val := by
                    have := congrArg Fin.val h1; simp [t'] at this ⊢; omega
                  exact Fin.succAbove_ne t'.succ a (Fin.ext h2)
                have hmemI : eI' (t'.succ.succAbove a).castSucc ∈ I := by
                  rcases Finset.mem_insert.mp hmem with hEq | hIn
                  · exact absurd hEq hne_x
                  · exact hIn
                refine Finset.mem_erase.mpr ⟨?_, hmemI⟩
                rw [← hmaxI']
                exact eI'.injective.ne (Fin.castSucc_ne_last _)
              · exact fun _ _ hlt => eI'.strictMono
                  (Fin.castSucc_lt_castSucc_iff.mpr (Fin.strictMono_succAbove t'.succ hlt))
            -- Positivity of the 5 RHS / denominator factors:
            have hpos2 : 0 < orderedMinor A I_both J_R (by rw [hIboth_card, hJR_card]) :=
              ihc I_both J_R _ hIboth_card hIboth_ne hJR_contig
            have hpos3 : 0 < orderedMinor A I_no0 J_R (by rw [hIno0_card, hJR_card]) :=
              ihc I_no0 J_R _ hIno0_card hIno0_ne hJR_contig
            have hpos6 : 0 < orderedMinor A I_nomax J_R (by rw [hInomax_card, hJR_card]) :=
              ihc I_nomax J_R _ hInomax_card hInomax_ne hJR_contig
            -- Dispersion strictly drops for I_nolast and I_nofirst!
            have hdisp_pos : 0 < d := by
              have hstrict : I.card < (I.max' hI).val + 1 - (I.min' hI).val := by
                have hsub : I ⊂ blockFinset (I.min' hI).val
                    ((I.max' hI).val + 1 - (I.min' hI).val) := by
                  rw [Finset.ssubset_iff_of_subset]
                  · refine ⟨x, (mem_blockFinset _ _ x).mpr ⟨le_of_lt hminx, by omega⟩, hxnot⟩
                  · intro y hy
                    rw [mem_blockFinset]
                    have h1 := Finset.min'_le I y hy
                    have h2 := Finset.le_max' I y hy
                    exact ⟨h1, by omega⟩
                have hclt := Finset.card_lt_card hsub
                rwa [card_blockFinset _ _ (by have := (I.max' hI).isLt; omega)] at hclt
              omega
            have hdisp4 :
                (I_nolast.max' hInolast_ne).val + 1 - (I_nolast.min' hInolast_ne).val -
                  I_nolast.card < d := by
              have h1 := Finset.mem_erase.mp (Finset.max'_mem I_nolast hInolast_ne)
              have hmax_lt : (I_nolast.max' hInolast_ne).val < (I.max' hI).val :=
                Fin.lt_def.mp (lt_of_le_of_ne (hbounds _ h1.right).right h1.left)
              have hmin_ge : (I.min' hI).val ≤ (I_nolast.min' hInolast_ne).val :=
                (hbounds _ (Finset.mem_erase.mp (Finset.min'_mem I_nolast hInolast_ne)).right).left
              omega
            have hdisp5 :
                (I_nofirst.max' hInofirst_ne).val + 1 - (I_nofirst.min' hInofirst_ne).val -
                  I_nofirst.card < d := by
              have h1 := Finset.mem_erase.mp (Finset.min'_mem I_nofirst hInofirst_ne)
              have hmin_gt : (I.min' hI).val < (I_nofirst.min' hInofirst_ne).val :=
                Fin.lt_def.mp (lt_of_le_of_ne (hbounds _ h1.right).left h1.left.symm)
              have hmax_le : (I_nofirst.max' hInofirst_ne).val ≤ (I.max' hI).val :=
                (hbounds _
                  (Finset.mem_erase.mp (Finset.max'_mem I_nofirst hInofirst_ne)).right).right
              omega
            have hpos4 : 0 < orderedMinor A I_nolast J (by rw [hInolast_card, hJcard]) :=
              ihd _ hdisp4 I_nolast J _ hInolast_card hInolast_ne rfl hJc
            have hpos5 : 0 < orderedMinor A I_nofirst J (by rw [hInofirst_card, hJcard]) :=
              ihd _ hdisp5 I_nofirst J _ hInofirst_card hInofirst_ne rfl hJc
            rw [hD1, hD2, hD3, hD4, hD5, hD6] at h3
            have hprod : 0 < orderedMinor A I J hIJ *
                orderedMinor A I_both J_R (by rw [hIboth_card, hJR_card]) := by
              rw [h3]
              exact add_pos (mul_pos hpos3 hpos4) (mul_pos hpos5 hpos6)
            exact pos_of_mul_pos_left hprod (le_of_lt hpos2)
      intro I J hIJ hcard hne hJc
      exact hdisp _ I J hIJ hcard hne rfl hJc

/-- **Fekete's contiguous-minor criterion:** a matrix over a linearly ordered field is totally
positive iff all nonempty contiguous square minors are strictly positive. -/
theorem isTotallyPositive_iff_contiguous {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    IsTotallyPositive A ↔
      ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
        I.Nonempty → IsContiguousFinset I → IsContiguousFinset J →
        0 < orderedMinor A I J hIJ := by
  constructor
  · intro hA I J hIJ hne _ _
    exact hA I J hIJ hne
  · intro hcontig
    have hpass1 : ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
        I.Nonempty → IsContiguousFinset J → 0 < orderedMinor A I J hIJ :=
      fun I J hIJ hne hJc => orderedMinor_pos_of_contiguous_col A hcontig I.card I J hIJ rfl hne hJc
    intro I J hIJ hIne
    have hJne : J.Nonempty := Finset.card_pos.mp (hIJ ▸ Finset.card_pos.mpr hIne)
    -- Apply row-gap elimination to the transpose restricted to rows `I`.
    let A_I : Matrix (Fin n) (Fin I.card) K := (A.submatrix (I.orderEmbOfFin rfl) id).transpose
    have hAI_contig : ∀ (J' : Finset (Fin n)) (S : Finset (Fin I.card)) (hJS : J'.card = S.card),
        J'.Nonempty → IsContiguousFinset J' → IsContiguousFinset S →
        0 < orderedMinor A_I J' S hJS := by
      intro J' S hJS hJ'ne hJ'c _
      let I' := S.map (I.orderEmbOfFin rfl).toEmbedding
      have hI'card : I'.card = S.card := Finset.card_map _
      have hI'J' : I'.card = J'.card := hI'card.trans hJS.symm
      have hI'ne : I'.Nonempty := Finset.card_pos.mp (by
        have := Finset.card_pos.mpr hJ'ne; omega)
      have hEq : orderedMinor A_I J' S hJS = orderedMinor A I' J' hI'J' := by
        rw [orderedMinor_transpose]
        have h1 : orderedMinor (A.submatrix (I.orderEmbOfFin rfl) id) S J' hJS.symm =
            orderedMinor A I' J' hI'J' := by
          symm
          refine orderedMinor_eq_det_of_strictMono A I' J' hI'J' hI'card ?_ ?_
            (fun b => Finset.orderEmbOfFin_mem J' hJS _) (J'.orderEmbOfFin hJS).strictMono
          · intro a
            exact Finset.mem_map.mpr
              ⟨S.orderEmbOfFin rfl a, Finset.orderEmbOfFin_mem S rfl a, rfl⟩
          · exact fun _ _ hlt =>
              (I.orderEmbOfFin rfl).strictMono ((S.orderEmbOfFin rfl).strictMono hlt)
        exact h1
      rw [hEq]
      exact hpass1 I' J' hI'J' hI'ne hJ'c
    have hAI_pos := orderedMinor_pos_of_contiguous_col A_I hAI_contig J.card J Finset.univ
      (by simp [hIJ]) rfl hJne (fun _ _ _ _ _ _ _ => Finset.mem_univ _)
    have hEqFinal : orderedMinor A_I J Finset.univ (by simp [hIJ]) = orderedMinor A I J hIJ := by
      rw [orderedMinor_transpose,
        orderedMinor_eq_det_of_strictMono (A.submatrix (I.orderEmbOfFin rfl) id) Finset.univ J
          (by simp [hIJ]) (Fintype.card_fin I.card)
          (fun _ => Finset.mem_univ _) strictMono_id
          (fun b => Finset.orderEmbOfFin_mem J hIJ.symm b) (J.orderEmbOfFin hIJ.symm).strictMono]
      rfl
    rwa [hEqFinal] at hAI_pos

/-- **Gasca–Peña initial-minor criterion:** a matrix over a linearly ordered field is totally
positive iff all `m * n` nonempty initial-contiguous minors are strictly positive. -/
theorem isTotallyPositive_iff_initialContiguous {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    IsTotallyPositive A ↔
      ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
        I.Nonempty → IsContiguousFinset I → IsContiguousFinset J →
        (IsInitialFinset I ∨ IsInitialFinset J) →
        0 < orderedMinor A I J hIJ := by
  constructor
  · intro hA I J hIJ hne _ _ _
    exact hA I J hIJ hne
  · intro hinit
    rw [isTotallyPositive_iff_contiguous]
    intro I J hIJ hIne hIc hJc
    rcases exists_orderedMinor_blockFinset_of_isContiguous A hIJ hIne hIc hJc with
      ⟨a, b, ha, hb, hk, _, _, hEq⟩
    rw [hEq]
    exact blockMinor_pos_of_initialContiguous A hinit (a + b) a b I.card ha hb rfl hk

/-- Sharpness for weak total nonnegativity: over `ℚ`, there exist `3 × 3` matrices where
nonnegativity of all initial-contiguous minors fails to imply nonnegativity of all contiguous
minors, and where nonnegativity of all contiguous minors fails to imply total nonnegativity. -/
theorem exists_contiguous_nonneg_not_isTotallyNonnegative :
    (∃ A : Matrix (Fin 3) (Fin 3) ℚ,
      (∀ I J hIJ, I.Nonempty → IsContiguousFinset I → IsContiguousFinset J →
        (IsInitialFinset I ∨ IsInitialFinset J) → 0 ≤ orderedMinor A I J hIJ) ∧
      ∃ I J hIJ, IsContiguousFinset I ∧ IsContiguousFinset J ∧ orderedMinor A I J hIJ < 0) ∧
    (∃ B : Matrix (Fin 3) (Fin 3) ℚ,
      (∀ I J hIJ, I.Nonempty → IsContiguousFinset I → IsContiguousFinset J →
        0 ≤ orderedMinor B I J hIJ) ∧
      ¬ IsTotallyNonnegative B) := by
  let A : Matrix (Fin 3) (Fin 3) ℚ := fun i j => if i = 2 ∧ j = 2 then 0 else 1
  let B : Matrix (Fin 3) (Fin 3) ℚ := fun i j =>
    if i = 0 then (j.val : ℚ) else if i = 1 then 0 else 1
  have h3check : ∀ (M : Matrix (Fin 3) (Fin 3) ℚ) (P : ℕ → ℕ → Prop),
      (∀ a b : Fin 3, 0 ≤ M a b) →
      (∀ a b : Fin 2, P a.val b.val →
        0 ≤ M a.castSucc b.castSucc * M a.succ b.succ -
            M a.castSucc b.succ * M a.succ b.castSucc) →
      0 ≤ M.det →
      ∀ (a b k : ℕ) (ha : a + k ≤ 3) (hb : b + k ≤ 3), 1 ≤ k → P a b →
        0 ≤ orderedMinor M (blockFinset a k) (blockFinset b k)
          (by rw [card_blockFinset _ _ ha, card_blockFinset _ _ hb]) := by
    intro M P h1 h2 h3 a b k ha hb hk hP
    rw [orderedMinor_blockFinset M a b k ha hb]
    have hk3 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk3 with rfl | rfl | rfl
    · rw [Matrix.det_fin_one]; exact h1 ⟨a, by omega⟩ ⟨b, by omega⟩
    · rw [Matrix.det_fin_two]; exact h2 ⟨a, by omega⟩ ⟨b, by omega⟩ hP
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0 hb0
      have hsub : M.submatrix (fun r : Fin 3 => ⟨0 + r.val, by omega⟩)
          (fun c : Fin 3 => ⟨0 + c.val, by omega⟩) = M := by
        ext r c; simp
      rw [hsub]
      exact h3
  constructor
  · refine ⟨A, ?_, ?_⟩
    · intro I J hIJ hIne hIc hJc hinit
      rcases exists_orderedMinor_blockFinset_of_isContiguous A hIJ hIne hIc hJc with
        ⟨a, b, ha, hb, hk, hiI, hiJ, hEq⟩
      rw [hEq]
      have hA1 : ∀ i j : Fin 3, 0 ≤ A i j := fun i j => by dsimp only [A]; split_ifs <;> norm_num
      have hA2 : ∀ a b : Fin 2, (a.val = 0 ∨ b.val = 0) →
          0 ≤ A a.castSucc b.castSucc * A a.succ b.succ -
              A a.castSucc b.succ * A a.succ b.castSucc := fun a b h => by
        rcases h with ha0 | hb0
        · have ha' : a = 0 := Fin.ext ha0; subst ha'; simp [A]
        · have hb' : b = 0 := Fin.ext hb0; subst hb'; simp [A]
      have hA3 : 0 ≤ A.det := by
        rw [Matrix.det_zero_of_row_eq (by decide : (0 : Fin 3) ≠ 1) (by ext j; simp [A])]
      exact h3check A (fun a b => a = 0 ∨ b = 0) hA1 hA2 hA3 a b I.card ha hb hk (hinit.imp hiI hiJ)
    · refine ⟨blockFinset 1 2, blockFinset 1 2, rfl,
        isContiguousFinset_blockFinset _ _, isContiguousFinset_blockFinset _ _, ?_⟩
      rw [orderedMinor_blockFinset A 1 1 2 (by omega) (by omega), Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply]
      simp [A, Fin.ext_iff]
  · refine ⟨B, ?_, ?_⟩
    · intro I J hIJ hIne hIc hJc
      rcases exists_orderedMinor_blockFinset_of_isContiguous B hIJ hIne hIc hJc with
        ⟨a, b, ha, hb, hk, _, _, hEq⟩
      rw [hEq]
      have hB1 : ∀ i j : Fin 3, 0 ≤ B i j := fun i j => by dsimp only [B]; split_ifs <;> positivity
      have hB2 : ∀ a b : Fin 2, True →
          0 ≤ B a.castSucc b.castSucc * B a.succ b.succ -
              B a.castSucc b.succ * B a.succ b.castSucc := fun a b _ => by
        fin_cases a <;> simp [B]
      have hB3 : 0 ≤ B.det := by
        rw [Matrix.det_eq_zero_of_row_eq_zero 1 fun j => by simp [B]]
      exact h3check B (fun _ _ => True) hB1 hB2 hB3 a b I.card ha hb hk trivial
    · intro hB
      let I : Finset (Fin 3) := {0, 2}
      let J : Finset (Fin 3) := {1, 2}
      have hIJ : I.card = J.card := by decide
      have hnn := hB I J hIJ
      have hEq : orderedMinor B I J hIJ = (B.submatrix ![0, 2] ![1, 2]).det :=
        orderedMinor_eq_det_of_strictMono B I J hIJ (by decide)
          (by decide) (by decide) (by decide) (by decide)
      rw [hEq, Matrix.det_fin_two] at hnn
      simp only [Matrix.submatrix_apply] at hnn
      simp [B] at hnn

/-! ### 3. Loewner–Whitney bidiagonal factorization (`iff`!) & variation-diminishing -/

/-- Elementary lower Jacobi bidiagonal shear `1 + c E_{i+1, i}` on `Fin n`. -/
@[expose] def lowerJacobiShear {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin (n - 1)) (c : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.transvection ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ c

/-- Elementary upper Jacobi bidiagonal shear `1 + c E_{i, i+1}` on `Fin n`. -/
@[expose] def upperJacobiShear {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin (n - 1)) (c : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.transvection ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ c

/-- Canonical `n²`-parameter Loewner–Whitney / Neville bidiagonal factorization data for an
`n × n` matrix. -/
structure LoewnerWhitneyData (n : ℕ) (R : Type*) where
  /-- Lower Neville multiplier at stage `s` and step `t`. -/
  lower : (s : Fin n) → Fin (n - 1 - s.val) → R
  /-- Diagonal pivot entries `d_0, …, d_{n-1}`. -/
  diag : Fin n → R
  /-- Upper Neville multiplier at stage `s` and step `t`. -/
  upper : (s : Fin n) → Fin (n - 1 - s.val) → R

/-- Strict positivity of all Loewner–Whitney parameters. -/
@[expose] def LoewnerWhitneyData.IsPositive {R : Type*} [LinearOrder R] [Zero R] {n : ℕ}
    (P : LoewnerWhitneyData n R) : Prop :=
  (∀ s t, 0 < P.lower s t) ∧ (∀ s, 0 < P.diag s) ∧ (∀ s t, 0 < P.upper s t)

/-- Nonnegativity of all Loewner–Whitney parameters. -/
@[expose] def LoewnerWhitneyData.IsNonnegative {R : Type*} [LinearOrder R] [Zero R] {n : ℕ}
    (P : LoewnerWhitneyData n R) : Prop :=
  (∀ s t, 0 ≤ P.lower s t) ∧ (∀ s, 0 ≤ P.diag s) ∧ (∀ s t, 0 ≤ P.upper s t)

/-- Matrix assembled from elementary Jacobi bidiagonal shears and diagonal pivots. -/
@[expose] def LoewnerWhitneyData.toMatrix {R : Type*} [CommRing R] {n : ℕ}
    (P : LoewnerWhitneyData n R) : Matrix (Fin n) (Fin n) R :=
  (((List.finRange n).map fun s =>
    ((List.finRange (n - 1 - s.val)).map fun t =>
      lowerJacobiShear ⟨n - 2 - t.val, by omega⟩ (P.lower s t)).prod).prod) *
  Matrix.diagonal P.diag *
  (((List.finRange n).reverse.map fun s =>
    ((List.finRange (n - 1 - s.val)).reverse.map fun t =>
      upperJacobiShear ⟨n - 2 - t.val, by omega⟩ (P.upper s t)).prod).prod)

private theorem upperJacobiShear_eq_transpose {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin (n - 1)) (c : R) :
    upperJacobiShear i c = (lowerJacobiShear i c).transpose := by
  ext a b
  simp only [upperJacobiShear, lowerJacobiShear, Matrix.transvection, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hab : a = b
  · subst hab
    have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h1 : ¬ ((⟨i.val, by omega⟩ : Fin n) = a ∧ (⟨i.val + 1, by omega⟩ : Fin n) = a) := by
      rintro ⟨rfl, h2⟩; exact hne h2.symm
    have h2 : ¬ ((⟨i.val + 1, by omega⟩ : Fin n) = a ∧ (⟨i.val, by omega⟩ : Fin n) = a) := by
      rintro ⟨rfl, h2⟩; exact hne h2
    simp [h1, h2]
  · simp [hab, Ne.symm hab, and_comm]

private theorem list_prod_transpose {R : Type*} [CommRing R] {n : ℕ}
    (L : List (Matrix (Fin n) (Fin n) R)) :
    L.prod.transpose = (L.reverse.map Matrix.transpose).prod := by
  induction L with
  | nil => simp
  | cons M rest ih =>
    simp [List.prod_cons, Matrix.transpose_mul, ih, List.reverse_cons, List.map_append,
      List.prod_append]

private theorem lwUpperProd_eq_transpose {R : Type*} [CommRing R] {n : ℕ}
    (f : ∀ s : Fin n, Fin (n - 1 - s.val) → R) :
    ((List.finRange n).reverse.map fun s =>
      ((List.finRange (n - 1 - s.val)).reverse.map fun t =>
        upperJacobiShear (n := n) ⟨n - 2 - t.val, by have := s.isLt; have := t.isLt; omega⟩
          (f s t)).prod).prod =
    (((List.finRange n).map fun s =>
      ((List.finRange (n - 1 - s.val)).map fun t =>
        lowerJacobiShear (n := n) ⟨n - 2 - t.val, by have := s.isLt; have := t.isLt; omega⟩
          (f s t)).prod).prod).transpose := by
  rw [list_prod_transpose, ← List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply, list_prod_transpose, ← List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  exact upperJacobiShear_eq_transpose _ _

private theorem isTotallyNonnegative_diagonal {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {d : Fin n → R} (hd : ∀ i, 0 ≤ d i) :
    IsTotallyNonnegative (Matrix.diagonal d) := by
  intro I J hIJ
  unfold orderedMinor
  by_cases hEq : I = J
  · subst hEq
    have hsub : (Matrix.diagonal d).submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl) =
        Matrix.diagonal (d ∘ I.orderEmbOfFin rfl) := by
      ext a b
      simp [Matrix.diagonal_apply]
    rw [hsub, Matrix.det_diagonal]
    exact Finset.prod_nonneg fun a _ => hd _
  · have hex : ∃ a : Fin I.card, I.orderEmbOfFin rfl a ∉ J := by
      by_contra h
      push Not at h
      have hsub : I ⊆ J := by
        intro x hx
        have hrange : x ∈ Set.range (I.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        rcases hrange with ⟨a, rfl⟩
        exact h a
      exact hEq (Finset.eq_of_subset_of_card_le hsub (le_of_eq hIJ.symm))
    rcases hex with ⟨a, ha⟩
    rw [Matrix.det_eq_zero_of_row_eq_zero a]
    intro b
    have hne : I.orderEmbOfFin rfl a ≠ J.orderEmbOfFin hIJ.symm b :=
      fun heq => ha (heq ▸ Finset.orderEmbOfFin_mem J hIJ.symm b)
    simp [hne]

private theorem isTotallyNonnegative_one {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} :
    IsTotallyNonnegative (1 : Matrix (Fin n) (Fin n) R) := by
  rw [← Matrix.diagonal_one]
  exact isTotallyNonnegative_diagonal fun _ => zero_le_one

private theorem det_one_submatrix_nonneg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n k : ℕ} {f g : Fin k → Fin n}
    (hf : StrictMono f) (hg : StrictMono g) :
    0 ≤ ((1 : Matrix (Fin n) (Fin n) R).submatrix f g).det := by
  have hcard : ∀ {u : Fin k → Fin n}, StrictMono u → (Finset.univ.image u).card = k :=
    fun hu => by simpa using Finset.card_image_of_injective Finset.univ hu.injective
  have hEq := orderedMinor_eq_det_of_strictMono (1 : Matrix (Fin n) (Fin n) R)
    (Finset.univ.image f) (Finset.univ.image g) ((hcard hf).trans (hcard hg).symm) (hcard hf)
    (fun a => Finset.mem_image_of_mem f (Finset.mem_univ a)) hf
    (fun b => Finset.mem_image_of_mem g (Finset.mem_univ b)) hg
  rw [← hEq]
  exact isTotallyNonnegative_one _ _ _

private theorem isTotallyNonnegative_lowerJacobiShear {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} (i : Fin (n - 1)) {c : R} (hc : 0 ≤ c) :
    IsTotallyNonnegative (lowerJacobiShear i c) := by
  intro I J hIJ
  unfold orderedMinor
  set f := I.orderEmbOfFin rfl
  set g := J.orderEmbOfFin hIJ.symm
  set r₁ : Fin n := ⟨i.val + 1, by omega⟩
  set r₀ : Fin n := ⟨i.val, by omega⟩
  by_cases hr₁ : r₁ ∈ I
  · obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin I.card, f a₀ = r₁ := by
      have hm : r₁ ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hr₁
      exact hm
    let M₁ : Matrix (Fin I.card) (Fin I.card) R := (1 : Matrix (Fin n) (Fin n) R).submatrix f g
    let u : Fin I.card → R := fun b => if r₁ = g b then 1 else 0
    let v : Fin I.card → R := fun b => if r₀ = g b then 1 else 0
    have hsplit : (lowerJacobiShear i c).submatrix f g = M₁.updateRow a₀ (u + c • v) := by
      ext a b
      by_cases ha : a = a₀
      · subst ha
        simp only [Matrix.submatrix_apply, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, lowerJacobiShear, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
          Matrix.single_apply, ha₀, u, v]
        change (if r₁ = g b then (1 : R) else 0) + (if r₁ = r₁ ∧ r₀ = g b then c else 0) =
          (if r₁ = g b then 1 else 0) + c * (if r₀ = g b then 1 else 0)
        by_cases hgb : r₀ = g b <;> simp [hgb]
      · have hne : r₁ ≠ f a := fun h => ha (f.injective (h.symm.trans ha₀.symm))
        simp only [Matrix.submatrix_apply, Matrix.updateRow_ne ha, M₁, lowerJacobiShear,
          Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
        change (if f a = g b then (1 : R) else 0) + (if r₁ = f a ∧ r₀ = g b then c else 0) =
          if f a = g b then 1 else 0
        simp [hne]
    have hM1eq : M₁.updateRow a₀ u = M₁ := by
      ext a b
      by_cases ha : a = a₀
      · subst ha; simp [M₁, Matrix.one_apply, u, ha₀]
      · simp [Matrix.updateRow_ne ha]
    rw [hsplit, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hM1eq]
    have h1 : 0 ≤ M₁.det := det_one_submatrix_nonneg f.strictMono g.strictMono
    have h2 : 0 ≤ (M₁.updateRow a₀ v).det := by
      by_cases hr₀ : r₀ ∈ I
      · obtain ⟨a₁, ha₁⟩ : ∃ a₁ : Fin I.card, f a₁ = r₀ := by
          have hm : r₀ ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hr₀
          exact hm
        have ha01 : a₀ ≠ a₁ := by
          intro h
          have hv := congrArg Fin.val (ha₀.symm.trans (h ▸ ha₁))
          dsimp [r₁, r₀] at hv
          omega
        have hrows : (M₁.updateRow a₀ v) a₀ = (M₁.updateRow a₀ v) a₁ := by
          ext b
          simp [Matrix.updateRow_self, Matrix.updateRow_ne ha01.symm, M₁, Matrix.one_apply, v, ha₁]
        rw [Matrix.det_zero_of_row_eq ha01 hrows]
      · let f' : Fin I.card → Fin n := Function.update f a₀ r₀
        have hf'_mono : StrictMono f' := by
          intro a b hab
          by_cases ha : a = a₀
          · have hne : b ≠ a₀ := ne_of_gt (ha ▸ hab)
            simp only [f', ha, Function.update_self, Function.update_of_ne hne]
            have hlt : r₁ < f b := ha₀ ▸ f.strictMono (ha ▸ hab)
            have hr01 : r₀ < r₁ := Fin.mk_lt_mk.mpr (by omega)
            exact lt_trans hr01 hlt
          · by_cases hb : b = a₀
            · simp only [f', hb, Function.update_self, Function.update_of_ne ha]
              have hlt : f a < r₁ := ha₀ ▸ f.strictMono (hb ▸ hab)
              have hne : f a ≠ r₀ := fun h => hr₀ (h ▸ Finset.orderEmbOfFin_mem I rfl a)
              have hlt_val : (f a).val < i.val + 1 := hlt
              have hne_val : (f a).val ≠ i.val := fun hv => hne (Fin.ext hv)
              exact Fin.lt_def.mpr (by dsimp [r₀]; omega)
            · simp only [f', Function.update_of_ne ha, Function.update_of_ne hb]
              exact f.strictMono hab
        have hM2eq : M₁.updateRow a₀ v = (1 : Matrix (Fin n) (Fin n) R).submatrix f' g := by
          ext a b
          by_cases ha : a = a₀
          · subst ha; simp [f', v, Matrix.one_apply]
          · simp [f', M₁, Matrix.updateRow_ne ha, Function.update_of_ne ha, Matrix.one_apply]
        rw [hM2eq]
        exact det_one_submatrix_nonneg hf'_mono g.strictMono
    exact add_nonneg h1 (mul_nonneg hc h2)
  · have hsub : (lowerJacobiShear i c).submatrix f g =
        (1 : Matrix (Fin n) (Fin n) R).submatrix f g := by
      ext a b
      have hne : r₁ ≠ f a := fun h => hr₁ (h.symm ▸ Finset.orderEmbOfFin_mem I rfl a)
      simp only [Matrix.submatrix_apply, lowerJacobiShear, Matrix.transvection, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply]
      change (if f a = g b then (1 : R) else 0) + (if r₁ = f a ∧ r₀ = g b then c else 0) =
        if f a = g b then 1 else 0
      simp [hne]
    rw [hsub]
    exact det_one_submatrix_nonneg f.strictMono g.strictMono

private theorem isTotallyNonnegative_list_prod {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} (L : List (Matrix (Fin n) (Fin n) R))
    (hL : ∀ M ∈ L, IsTotallyNonnegative M) :
    IsTotallyNonnegative L.prod := by
  induction L with
  | nil => exact isTotallyNonnegative_one
  | cons M rest ih =>
    rw [List.prod_cons]
    exact (hL M List.mem_cons_self).mul (ih fun X hX => hL X (List.mem_cons_of_mem M hX))

/-- Nonnegative Loewner–Whitney parameters always yield a totally nonnegative matrix. -/
theorem LoewnerWhitneyData.isTotallyNonnegative {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {P : LoewnerWhitneyData n R} (hP : P.IsNonnegative) :
    IsTotallyNonnegative P.toMatrix := by
  have hlow : ∀ (f : ∀ s : Fin n, Fin (n - 1 - s.val) → R), (∀ s t, 0 ≤ f s t) →
      IsTotallyNonnegative
        (((List.finRange n).map fun s =>
          ((List.finRange (n - 1 - s.val)).map fun t =>
            lowerJacobiShear (n := n) ⟨n - 2 - t.val, by have := s.isLt; have := t.isLt; omega⟩
              (f s t)).prod).prod) := fun f hf =>
    isTotallyNonnegative_list_prod _ fun M hM => by
      rcases List.mem_map.mp hM with ⟨s, _, rfl⟩
      refine isTotallyNonnegative_list_prod _ fun X hX => ?_
      rcases List.mem_map.mp hX with ⟨t, _, rfl⟩
      exact isTotallyNonnegative_lowerJacobiShear _ (hf s t)
  unfold LoewnerWhitneyData.toMatrix
  rw [lwUpperProd_eq_transpose P.upper]
  exact ((hlow P.lower hP.left).mul
    (isTotallyNonnegative_diagonal hP.right.left)).mul (hlow P.upper hP.right.right).transpose

private def stageZeroLower {R : Type*} [CommRing R] {m : ℕ} (ℓ : Fin m → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  ((List.finRange m).map fun t =>
    lowerJacobiShear ⟨m - 1 - t.val, by omega⟩ (ℓ t)).prod

private def lowerBidiagInv {R : Type*} [CommRing R] {m : ℕ} (ℓ : Fin m → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j =>
    if i = j then 1
    else if h : i.val = j.val + 1 then -(ℓ ⟨m - 1 - j.val, by have := i.isLt; omega⟩)
    else 0

private def partialLower {R : Type*} [CommRing R] {m : ℕ} (ℓ : Fin m → R) (k : ℕ)
    (hk : k ≤ m) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  ((List.finRange k).map fun t =>
    lowerJacobiShear ⟨m - 1 - t.val, by omega⟩ (ℓ ⟨t.val, by omega⟩)).prod

private def partialBidiagInv {R : Type*} [CommRing R] {m : ℕ} (ℓ : Fin m → R) (k : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j =>
    if i = j then 1
    else if h : i.val = j.val + 1 ∧ m - k ≤ j.val then
      -(ℓ ⟨m - 1 - j.val, by have := i.isLt; omega⟩)
    else 0

private theorem lowerJacobiShear_mul_neg {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin (n - 1)) (c : R) :
    lowerJacobiShear i (-c) * lowerJacobiShear i c = 1 := by
  let a : Fin n := ⟨i.val + 1, by omega⟩
  let b : Fin n := ⟨i.val, by omega⟩
  have hne : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have h0 : Matrix.single a b (-c) * Matrix.single a b c = 0 := by
    ext x y
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hzb : b = z
    · subst hzb; simp [Matrix.single_apply, hne]
    · simp [Matrix.single_apply, hzb]
  change (1 + Matrix.single a b (-c)) * (1 + Matrix.single a b c) = 1
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, h0, add_zero]
  ext x y
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> ring

private theorem lowerJacobiShear_neg_mul {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin (n - 1)) (c : R) :
    lowerJacobiShear i c * lowerJacobiShear i (-c) = 1 := by
  simpa using lowerJacobiShear_mul_neg i (-c)

private theorem partialBidiagInv_succ {R : Type*} [CommRing R] {m : ℕ} (ℓ : Fin m → R)
    (k : ℕ) (hk : k < m) :
    partialBidiagInv ℓ (k + 1) =
      lowerJacobiShear ⟨m - 1 - k, by omega⟩ (-(ℓ ⟨k, hk⟩)) * partialBidiagInv ℓ k := by
  ext i j
  let r₁ : Fin (m + 1) := ⟨m - 1 - k + 1, by omega⟩
  let r₀ : Fin (m + 1) := ⟨m - 1 - k, by omega⟩
  change partialBidiagInv ℓ (k + 1) i j =
    (Matrix.transvection r₁ r₀ (-(ℓ ⟨k, hk⟩)) * partialBidiagInv ℓ k) i j
  by_cases hi : i = r₁
  · subst hi
    rw [Matrix.transvection_mul_apply_same]
    simp only [partialBidiagInv, Matrix.of_apply]
    have h1 : ¬ (r₁.val = j.val + 1 ∧ m - k ≤ j.val) := by
      rintro ⟨hv, hle⟩; dsimp [r₁] at hv; omega
    have h2 : ¬ (r₀.val = j.val + 1 ∧ m - k ≤ j.val) := by
      rintro ⟨hv, hle⟩; dsimp [r₀] at hv; omega
    simp only [h1, h2, ↓reduceDIte]
    by_cases hj1 : r₁ = j
    · subst hj1
      have hne : r₀ ≠ r₁ := by intro h; have := congrArg Fin.val h; dsimp [r₀, r₁] at this; omega
      simp [hne]
    · by_cases hj0 : r₀ = j
      · subst hj0
        have hcond : r₁.val = r₀.val + 1 ∧ m - (k + 1) ≤ r₀.val := by
          dsimp [r₁, r₀]; omega
        have hidx : (⟨m - 1 - r₀.val, by have := r₁.isLt; omega⟩ : Fin m) = ⟨k, hk⟩ := by
          ext; dsimp [r₀]; omega
        simp [hj1, hcond, hidx]
      · have hcond : ¬ (r₁.val = j.val + 1 ∧ m - (k + 1) ≤ j.val) := by
          rintro ⟨hv, _⟩
          apply hj0
          ext; dsimp [r₀, r₁] at hv ⊢; omega
        rw [ite_eq_right hj1, ite_eq_right hj1, ite_eq_right hj0, dite_eq_right hcond]
        ring
  · have hmul : (Matrix.transvection r₁ r₀ (-(ℓ ⟨k, hk⟩)) * partialBidiagInv ℓ k) i j =
        partialBidiagInv ℓ k i j := by
      simp [Matrix.transvection, Matrix.add_mul, hi]
    rw [hmul]
    simp only [partialBidiagInv, Matrix.of_apply]
    by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_right hij, ite_eq_right hij]
      by_cases hcond : i.val = j.val + 1 ∧ m - k ≤ j.val
      · have hcond' : i.val = j.val + 1 ∧ m - (k + 1) ≤ j.val := ⟨hcond.left, by omega⟩
        rw [dite_eq_left hcond', dite_eq_left hcond]
      · have hne : i.val ≠ m - 1 - k + 1 := fun hv => hi (Fin.ext hv)
        have hcond' : ¬ (i.val = j.val + 1 ∧ m - (k + 1) ≤ j.val) := by
          rintro ⟨h1, h2⟩; exact hcond ⟨h1, by omega⟩
        rw [dite_eq_right hcond', dite_eq_right hcond]

private theorem partialLower_inv_both {R : Type*} [CommRing R] {m : ℕ} (ℓ : Fin m → R)
    (k : ℕ) (hk : k ≤ m) :
    partialBidiagInv ℓ k * partialLower ℓ k hk = 1 ∧
      partialLower ℓ k hk * partialBidiagInv ℓ k = 1 := by
  induction k with
  | zero =>
    have h1 : partialLower ℓ 0 hk = 1 := by simp [partialLower]
    have h2 : partialBidiagInv ℓ 0 = 1 := by
      ext i j
      simp only [partialBidiagInv, Matrix.of_apply, Matrix.one_apply, Nat.sub_zero]
      by_cases hij : i = j
      · simp [hij]
      · have hcond : ¬ (i.val = j.val + 1 ∧ m ≤ j.val) := by
          rintro ⟨h1, h2⟩; have := i.isLt; omega
        simp [hij, hcond]
    simp [h1, h2]
  | succ k ih =>
    have hklt : k < m := by omega
    have hpl : partialLower ℓ (k + 1) hk =
        partialLower ℓ k (by omega) * lowerJacobiShear ⟨m - 1 - k, by omega⟩ (ℓ ⟨k, hklt⟩) := by
      unfold partialLower
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, List.map_map]
      rfl
    have hpb := partialBidiagInv_succ ℓ k hklt
    rcases ih (by omega) with ⟨ihl, ihr⟩
    constructor
    · rw [hpb, hpl, Matrix.mul_assoc, ← Matrix.mul_assoc (partialBidiagInv ℓ k), ihl,
        Matrix.one_mul, lowerJacobiShear_mul_neg]
    · rw [hpl, hpb, Matrix.mul_assoc, ← Matrix.mul_assoc (lowerJacobiShear _ _),
        lowerJacobiShear_neg_mul, Matrix.one_mul, ihr]

private theorem lowerBidiagInv_mul_stageZeroLower {R : Type*} [CommRing R] {m : ℕ}
    (ℓ : Fin m → R) :
    lowerBidiagInv ℓ * stageZeroLower ℓ = 1 := by
  have h1 : lowerBidiagInv ℓ = partialBidiagInv ℓ m := by
    ext i j; simp [lowerBidiagInv, partialBidiagInv]
  have h2 : stageZeroLower ℓ = partialLower ℓ m le_rfl := rfl
  rw [h1, h2]
  exact (partialLower_inv_both ℓ m le_rfl).left

private theorem stageZeroLower_mul_lowerBidiagInv {R : Type*} [CommRing R] {m : ℕ}
    (ℓ : Fin m → R) :
    stageZeroLower ℓ * lowerBidiagInv ℓ = 1 := by
  have h1 : lowerBidiagInv ℓ = partialBidiagInv ℓ m := by
    ext i j; simp [lowerBidiagInv, partialBidiagInv]
  have h2 : stageZeroLower ℓ = partialLower ℓ m le_rfl := rfl
  rw [h1, h2]
  exact (partialLower_inv_both ℓ m le_rfl).right

private theorem lowerBidiagInv_mul_apply_zero {R : Type*} [CommRing R] {m n : ℕ}
    (ℓ : Fin m → R) (A : Matrix (Fin (m + 1)) (Fin n) R) (j : Fin n) :
    (lowerBidiagInv ℓ * A) 0 j = A 0 j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp [lowerBidiagInv]
  · intro x _ hx
    have hne : (0 : Fin (m + 1)) ≠ x := hx.symm
    simp [lowerBidiagInv, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem lowerBidiagInv_mul_apply_succ {R : Type*} [CommRing R] {m n : ℕ}
    (ℓ : Fin m → R) (A : Matrix (Fin (m + 1)) (Fin n) R) (i : Fin m) (j : Fin n) :
    (lowerBidiagInv ℓ * A) i.succ j =
      A i.succ j - ℓ ⟨m - 1 - i.val, by omega⟩ * A i.castSucc j := by
  rw [Matrix.mul_apply]
  have hne : i.succ ≠ i.castSucc := by
    intro h; have := congrArg Fin.val h; simp at this
  have hsub : ∀ x : Fin (m + 1), x ≠ i.succ → x ≠ i.castSucc →
      lowerBidiagInv ℓ i.succ x * A x j = 0 := by
    intro x hx1 hx2
    have hval : i.succ.val ≠ x.val + 1 := by
      intro hv; apply hx2; ext; simp at hv ⊢; omega
    simp only [lowerBidiagInv, Matrix.of_apply]
    rw [ite_eq_right hx1.symm, dite_eq_right hval, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ ({i.succ, i.castSucc} : Finset (Fin (m + 1))))]
  · rw [Finset.sum_pair hne]
    have hv : i.succ.val = i.castSucc.val + 1 := by simp
    simp only [lowerBidiagInv, Matrix.of_apply, ↓reduceIte, one_mul, hne, hv, ↓reduceDIte,
      Fin.val_castSucc, neg_mul]
    ring
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hsub x hx.left hx.right

private def IsUnitLowerTri {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Prop :=
  (∀ i j : Fin n, i < j → M i j = 0) ∧ (∀ i : Fin n, M i i = 1)

private theorem isUnitLowerTri_one {R : Type*} [CommRing R] {n : ℕ} :
    IsUnitLowerTri (1 : Matrix (Fin n) (Fin n) R) :=
  ⟨fun _ _ h => by simp [ne_of_lt h], fun _ => by simp⟩

private theorem isUnitLowerTri_mul {R : Type*} [CommRing R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsUnitLowerTri A) (hB : IsUnitLowerTri B) :
    IsUnitLowerTri (A * B) := by
  refine ⟨fun i j hij => Matrix.BlockTriangular.mul (b := OrderDual.toDual)
      (fun _ _ h => hA.left _ _ h) (fun _ _ h => hB.left _ _ h) hij, fun i => ?_⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hA.right i, hB.right i, one_mul]
  · intro x _ hxi
    rcases lt_or_gt_of_ne hxi with hlt | hgt
    · rw [hB.left x i hlt, mul_zero]
    · rw [hA.left i x hgt, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

private theorem isUnitLowerTri_lowerJacobiShear {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin (n - 1)) (c : R) : IsUnitLowerTri (lowerJacobiShear i c) := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · have hne : a ≠ b := ne_of_lt hab
    have hnot : ¬ ((⟨i.val + 1, by omega⟩ : Fin n) = a ∧ (⟨i.val, by omega⟩ : Fin n) = b) := by
      rintro ⟨ha, hb⟩
      have hva := congrArg Fin.val ha
      have hvb := congrArg Fin.val hb
      dsimp at hva hvb
      have : a.val < b.val := hab
      omega
    simp [lowerJacobiShear, Matrix.transvection, hne, hnot]
  · have hnot : ¬ ((⟨i.val + 1, by omega⟩ : Fin n) = a ∧ (⟨i.val, by omega⟩ : Fin n) = a) := by
      rintro ⟨h1, h2⟩
      have := congrArg Fin.val (h1.trans h2.symm)
      dsimp at this; omega
    simp [lowerJacobiShear, Matrix.transvection, hnot]

private theorem isUnitLowerTri_stageZeroLower {R : Type*} [CommRing R] {m : ℕ} (ℓ : Fin m → R) :
    IsUnitLowerTri (stageZeroLower ℓ) := by
  have hprod : ∀ L : List (Matrix (Fin (m + 1)) (Fin (m + 1)) R),
      (∀ X ∈ L, IsUnitLowerTri X) → IsUnitLowerTri L.prod := by
    intro L hL
    induction L with
    | nil => exact isUnitLowerTri_one
    | cons X rest ih =>
      rw [List.prod_cons]
      exact isUnitLowerTri_mul (hL X List.mem_cons_self)
        (ih fun Y hY => hL Y (List.mem_cons_of_mem X hY))
  refine hprod _ fun X hX => ?_
  rcases List.mem_map.mp hX with ⟨t, _, rfl⟩
  exact isUnitLowerTri_lowerJacobiShear _ _

private theorem det_of_isUnitLowerTri {R : Type*} [CommRing R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsUnitLowerTri M) : M.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular M (fun _ _ h => hM.left _ _ h)]
  exact Finset.prod_eq_one fun i _ => hM.right i

private theorem isUnitLowerTri_lowerBidiagInv {R : Type*} [CommRing R] {m : ℕ}
    (ℓ : Fin m → R) : IsUnitLowerTri (lowerBidiagInv ℓ) := by
  refine ⟨fun i j hij => ?_, fun i => by simp [lowerBidiagInv]⟩
  have hne : i ≠ j := ne_of_lt hij
  have hnv : i.val ≠ j.val + 1 := by have : i.val < j.val := hij; omega
  simp [lowerBidiagInv, hne, hnv]

private def blockCons {R : Type*} [CommRing R] {m : ℕ} (d₀ : R)
    (B : Matrix (Fin m) (Fin m) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases d₀ (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => B i' j') j) i

private theorem blockCons_succ_zero {R : Type*} [CommRing R] {m : ℕ} (d₀ : R)
    (B : Matrix (Fin m) (Fin m) R) (i : Fin m) : blockCons d₀ B i.succ 0 = 0 := rfl

private theorem blockCons_succ_succ {R : Type*} [CommRing R] {m : ℕ} (d₀ : R)
    (B : Matrix (Fin m) (Fin m) R) (i j : Fin m) : blockCons d₀ B i.succ j.succ = B i j := rfl

private theorem blockCons_one {R : Type*} [CommRing R] {m : ℕ} :
    blockCons (1 : R) (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [blockCons]
  · simp [blockCons, Matrix.one_apply, (Fin.succ_ne_zero j').symm]
  · simp [blockCons, Matrix.one_apply, Fin.succ_ne_zero i']
  · simp [blockCons, Matrix.one_apply]

private theorem blockCons_mul {R : Type*} [CommRing R] {m : ℕ} (d₁ d₂ : R)
    (B₁ B₂ : Matrix (Fin m) (Fin m) R) :
    blockCons d₁ B₁ * blockCons d₂ B₂ = blockCons (d₁ * d₂) (B₁ * B₂) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [blockCons]
  · simp [blockCons]
  · simp [blockCons]
  · simp [blockCons, Matrix.mul_apply]

private theorem blockCons_transpose {R : Type*} [CommRing R] {m : ℕ} (d₀ : R)
    (B : Matrix (Fin m) (Fin m) R) :
    (blockCons d₀ B).transpose = blockCons d₀ B.transpose := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> rfl

private theorem blockCons_diagonal {R : Type*} [CommRing R] {m : ℕ} (d : Fin (m + 1) → R) :
    Matrix.diagonal d = blockCons (d 0) (Matrix.diagonal (d ∘ Fin.succ)) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [blockCons]
  · simp [blockCons, Matrix.diagonal_apply, (Fin.succ_ne_zero j').symm]
  · simp [blockCons, Matrix.diagonal_apply, Fin.succ_ne_zero i']
  · simp [blockCons, Matrix.diagonal_apply]

private theorem blockCons_lowerJacobiShear {R : Type*} [CommRing R] {m : ℕ}
    (i : Fin (m - 1)) (c : R) :
    blockCons (1 : R) (lowerJacobiShear i c) =
      lowerJacobiShear (n := m + 1) ⟨i.val + 1, by omega⟩ c := by
  ext a b
  refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
  · have hne : (⟨i.val + 1 + 1, by omega⟩ : Fin (m + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [blockCons, lowerJacobiShear, Matrix.transvection, Matrix.single_apply, hne]
  · have hne : (⟨i.val + 1 + 1, by omega⟩ : Fin (m + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [blockCons, lowerJacobiShear, Matrix.transvection, Matrix.one_apply, Matrix.single_apply,
      hne, (Fin.succ_ne_zero b').symm]
  · have hne : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [blockCons, lowerJacobiShear, Matrix.transvection, Matrix.one_apply, Matrix.single_apply,
      hne, Fin.succ_ne_zero a']
  · simp only [blockCons_succ_succ, lowerJacobiShear, Matrix.transvection, Matrix.add_apply,
      Matrix.one_apply, Fin.succ_inj, Matrix.single_apply]
    have h1 : (⟨i.val + 1 + 1, by omega⟩ : Fin (m + 1)) = a'.succ ↔
        (⟨i.val + 1, by omega⟩ : Fin m) = a' := by
      constructor <;> intro h <;> ext <;> have hv := congrArg Fin.val h <;> simp at hv ⊢ <;> omega
    have h2 : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) = b'.succ ↔
        (⟨i.val, by omega⟩ : Fin m) = b' := by
      constructor <;> intro h <;> ext <;> have hv := congrArg Fin.val h <;> simp at hv ⊢ <;> omega
    simp [h1, h2]

private def lwLower0 {R : Type*} {m : ℕ} (P : LoewnerWhitneyData (m + 1) R) : Fin m → R :=
  fun t => P.lower 0 (Fin.cast (by simp) t)

private def lwUpper0 {R : Type*} {m : ℕ} (P : LoewnerWhitneyData (m + 1) R) : Fin m → R :=
  fun t => P.upper 0 (Fin.cast (by simp) t)

private def lwTail {R : Type*} {m : ℕ} (P : LoewnerWhitneyData (m + 1) R) :
    LoewnerWhitneyData m R where
  lower s t := P.lower s.succ (Fin.cast (by simp; omega) t)
  diag s := P.diag s.succ
  upper s t := P.upper s.succ (Fin.cast (by simp; omega) t)

private def lwCons {R : Type*} {m : ℕ} (ℓ : Fin m → R) (d₀ : R) (u : Fin m → R)
    (P : LoewnerWhitneyData m R) : LoewnerWhitneyData (m + 1) R where
  lower s := Fin.cases (motive := fun s => Fin ((m + 1) - 1 - s.val) → R)
    (fun t => ℓ (Fin.cast (by simp) t)) (fun s' t => P.lower s' (Fin.cast (by simp; omega) t)) s
  diag := Fin.cons d₀ P.diag
  upper s := Fin.cases (motive := fun s => Fin ((m + 1) - 1 - s.val) → R)
    (fun t => u (Fin.cast (by simp) t)) (fun s' t => P.upper s' (Fin.cast (by simp; omega) t)) s

private theorem lwLower0_lwCons {R : Type*} {m : ℕ} (ℓ : Fin m → R) (d₀ : R) (u : Fin m → R)
    (P : LoewnerWhitneyData m R) : lwLower0 (lwCons ℓ d₀ u P) = ℓ := by
  funext t
  dsimp only [lwLower0, lwCons]
  rw [Fin.cases_zero]
  rfl

private theorem lwUpper0_lwCons {R : Type*} {m : ℕ} (ℓ : Fin m → R) (d₀ : R) (u : Fin m → R)
    (P : LoewnerWhitneyData m R) : lwUpper0 (lwCons ℓ d₀ u P) = u := by
  funext t
  dsimp only [lwUpper0, lwCons]
  rw [Fin.cases_zero]
  rfl

private theorem lwTail_lwCons {R : Type*} {m : ℕ} (ℓ : Fin m → R) (d₀ : R) (u : Fin m → R)
    (P : LoewnerWhitneyData m R) : lwTail (lwCons ℓ d₀ u P) = P := by
  cases P
  dsimp only [lwTail, lwCons]
  congr 1

private theorem lwData_toMatrix_succ {R : Type*} [CommRing R] {m : ℕ}
    (P : LoewnerWhitneyData (m + 1) R) :
    P.toMatrix =
      stageZeroLower (lwLower0 P) * blockCons (P.diag 0) (lwTail P).toMatrix *
        (stageZeroLower (lwUpper0 P)).transpose := by
  have hblockProd : ∀ (L : List (Matrix (Fin m) (Fin m) R)),
      (L.map (blockCons (1 : R))).prod = blockCons (1 : R) L.prod := by
    intro L
    induction L with
    | nil => simp [blockCons_one]
    | cons X rest ih =>
      rw [List.map_cons, List.prod_cons, ih, blockCons_mul, one_mul, List.prod_cons]
  have hmap_cast : ∀ {a b : ℕ} (h : a = b) (f : Fin a → Matrix (Fin (m + 1)) (Fin (m + 1)) R),
      ((List.finRange a).map f).prod =
        ((List.finRange b).map fun t => f (Fin.cast h.symm t)).prod := by
    rintro a _ rfl f; rfl
  have hlower_eq : ∀ (f : ∀ s : Fin (m + 1), Fin ((m + 1) - 1 - s.val) → R),
      (((List.finRange (m + 1)).map fun s =>
        ((List.finRange ((m + 1) - 1 - s.val)).map fun t =>
          lowerJacobiShear (n := m + 1) ⟨(m + 1) - 2 - t.val, by have := t.isLt; omega⟩
            (f s t)).prod).prod) =
      stageZeroLower (fun t => f 0 (Fin.cast (by simp) t)) *
        blockCons (1 : R)
          (((List.finRange m).map fun s =>
            ((List.finRange (m - 1 - s.val)).map fun t =>
              lowerJacobiShear (n := m) ⟨m - 2 - t.val, by have := t.isLt; omega⟩
                (f s.succ (Fin.cast (by simp; omega) t))).prod).prod) := by
    intro f
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    congr 1
    rw [← hblockProd, List.map_map]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply]
    rw [hmap_cast (by simp; omega : (m + 1) - 1 - s.succ.val = m - 1 - s.val)]
    rw [← hblockProd, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply]
    rw [blockCons_lowerJacobiShear]
    congr 1
    ext; dsimp; have := t.isLt; omega
  have hupper_eq :
      (((List.finRange (m + 1)).reverse.map fun s =>
        ((List.finRange ((m + 1) - 1 - s.val)).reverse.map fun t =>
          upperJacobiShear ⟨(m + 1) - 2 - t.val, by have := t.isLt; omega⟩
            (P.upper s t)).prod).prod) =
      blockCons (1 : R)
        (((List.finRange m).reverse.map fun s =>
          ((List.finRange (m - 1 - s.val)).reverse.map fun t =>
            upperJacobiShear ⟨m - 2 - t.val, by have := t.isLt; omega⟩
              ((lwTail P).upper s t)).prod).prod) *
      (stageZeroLower (lwUpper0 P)).transpose := by
    rw [lwUpperProd_eq_transpose P.upper, lwUpperProd_eq_transpose (lwTail P).upper,
      hlower_eq P.upper, Matrix.transpose_mul, blockCons_transpose]
    rfl
  unfold LoewnerWhitneyData.toMatrix
  rw [hlower_eq P.lower, hupper_eq, blockCons_diagonal]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (blockCons (1 : R) _), blockCons_mul, one_mul,
    ← Matrix.mul_assoc (blockCons (P.diag 0) _), blockCons_mul, mul_one]
  exact congrArg (stageZeroLower (lwLower0 P) * ·)
    (congrArg (· * (stageZeroLower (lwUpper0 P)).transpose)
      (congrArg (blockCons (P.diag 0)) (Matrix.mul_assoc _ _ _)))

private theorem blockCons_mul_stageZeroLower_transpose_col0 {R : Type*} [CommRing R] {m : ℕ}
    (u : Fin m → R) (d₀ : R) (B : Matrix (Fin m) (Fin m) R) (i : Fin (m + 1)) :
    (blockCons d₀ B * (stageZeroLower u).transpose) i 0 = if i = 0 then d₀ else 0 := by
  have hU := isUnitLowerTri_stageZeroLower u
  rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (m + 1))]
  · rw [Matrix.transpose_apply, hU.right 0, mul_one]
    refine Fin.cases rfl (fun i' => by simp [blockCons]) i
  · intro x _ hx
    rw [Matrix.transpose_apply, hU.left 0 x (Fin.pos_of_ne_zero hx), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem mul_stageZeroLower_transpose_col0 {R : Type*} [CommRing R] {m : ℕ}
    (ℓ u : Fin m → R) (d₀ : R) (B : Matrix (Fin m) (Fin m) R) :
    let A := stageZeroLower ℓ * blockCons d₀ B * (stageZeroLower u).transpose
    A 0 0 = d₀ ∧
      (∀ i : Fin m, A i.succ 0 = ℓ ⟨m - 1 - i.val, by omega⟩ * A i.castSucc 0) ∧
      (∀ j : Fin m, A 0 j.succ = u ⟨m - 1 - j.val, by omega⟩ * A 0 j.castSucc) := by
  intro A
  have hcol_aux : ∀ (ℓ' u' : Fin m → R) (B' : Matrix (Fin m) (Fin m) R),
      let M := stageZeroLower ℓ' * blockCons d₀ B' * (stageZeroLower u').transpose
      M 0 0 = d₀ ∧ ∀ i : Fin m, M i.succ 0 = ℓ' ⟨m - 1 - i.val, by omega⟩ * M i.castSucc 0 := by
    intro ℓ' u' B' M
    have hL := isUnitLowerTri_stageZeroLower ℓ'
    have hA00 : M 0 0 = d₀ := by
      dsimp only [M]
      rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (m + 1))]
      · rw [blockCons_mul_stageZeroLower_transpose_col0, ite_eq_left rfl, hL.right 0, one_mul]
      · intro x _ hx; rw [blockCons_mul_stageZeroLower_transpose_col0, ite_eq_right hx, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨hA00, fun i => ?_⟩
    have hmul : lowerBidiagInv ℓ' * M = blockCons d₀ B' * (stageZeroLower u').transpose := by
      simp only [M, ← Matrix.mul_assoc, lowerBidiagInv_mul_stageZeroLower, Matrix.one_mul]
    have h0 : (lowerBidiagInv ℓ' * M) i.succ 0 = 0 := by
      rw [hmul, blockCons_mul_stageZeroLower_transpose_col0, ite_eq_right (Fin.succ_ne_zero i)]
    rw [lowerBidiagInv_mul_apply_succ] at h0
    exact sub_eq_zero.mp h0
  rcases hcol_aux ℓ u B with ⟨hA00, hcol⟩
  have hAT : A.transpose =
      stageZeroLower u * blockCons d₀ B.transpose * (stageZeroLower ℓ).transpose := by
    simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose, blockCons_transpose,
      Matrix.mul_assoc]
  have hrow : ∀ j : Fin m, A 0 j.succ = u ⟨m - 1 - j.val, by omega⟩ * A 0 j.castSucc := by
    have h := (hcol_aux u ℓ B.transpose).right
    simpa [← hAT, Matrix.transpose_apply] using h
  exact ⟨hA00, hcol, hrow⟩

private theorem orderedMinor_stageZero_initialCol {R : Type*} [CommRing R] {m : ℕ}
    (ℓ u : Fin m → R) (d₀ : R) (B : Matrix (Fin m) (Fin m) R)
    (a k : ℕ) (ha : a + (k + 1) ≤ m + 1) :
    let A := stageZeroLower ℓ * blockCons d₀ B * (stageZeroLower u).transpose
    orderedMinor A (blockFinset a (k + 1)) (blockFinset 0 (k + 1))
        (by rw [card_blockFinset _ _ ha, card_blockFinset _ _ (by omega)]) =
      A ⟨a, by omega⟩ 0 *
        orderedMinor B (blockFinset a k) (blockFinset 0 k)
          (by rw [card_blockFinset _ _ (by omega), card_blockFinset _ _ (by omega)]) := by
  intro A
  rw [orderedMinor_blockFinset A a 0 (k + 1) ha (by omega),
    orderedMinor_blockFinset B a 0 k (by omega) (by omega)]
  set M_A : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    A.submatrix (fun r : Fin (k + 1) => ⟨a + r.val, by omega⟩)
      (fun c : Fin (k + 1) => ⟨0 + c.val, by omega⟩)
  let ℓ' : Fin k → R := fun t => ℓ ⟨m - 1 - (a + (k - 1 - t.val)), by omega⟩
  let S : Matrix (Fin (k + 1)) (Fin (k + 1)) R := lowerBidiagInv ℓ'
  have hSdet : S.det = 1 := det_of_isUnitLowerTri (isUnitLowerTri_lowerBidiagInv ℓ')
  have hMA : M_A.det = (S * M_A).det := by rw [Matrix.det_mul, hSdet, one_mul]
  let A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    blockCons d₀ B * (stageZeroLower u).transpose
  have hLA : lowerBidiagInv ℓ * A = A₁ := by
    simp only [A, A₁, ← Matrix.mul_assoc, lowerBidiagInv_mul_stageZeroLower, Matrix.one_mul]
  have hSM_zero : ∀ c : Fin (k + 1),
      (S * M_A) 0 c = A ⟨a, by omega⟩ ⟨c.val, by omega⟩ := fun c => by
    rw [lowerBidiagInv_mul_apply_zero]
    simp [M_A]
  have hSM_succ : ∀ (r : Fin k) (c : Fin (k + 1)),
      (S * M_A) r.succ c = A₁ ⟨a + r.val + 1, by omega⟩ ⟨c.val, by omega⟩ := fun r c => by
    rw [lowerBidiagInv_mul_apply_succ]
    have hidx : (⟨m - 1 - (a + (k - 1 - (k - 1 - r.val))), by omega⟩ : Fin m) =
        ⟨m - 1 - (a + r.val), by omega⟩ := by ext; dsimp; omega
    have h1 : (⟨a + r.val, by omega⟩ : Fin m).succ = ⟨a + r.val + 1, by omega⟩ := by ext; simp
    have h2 : (⟨a + r.val, by omega⟩ : Fin m).castSucc = ⟨a + r.val, by omega⟩ := by ext; simp
    have h3 : (⟨a + (r.val + 1), by omega⟩ : Fin (m + 1)) = ⟨a + r.val + 1, by omega⟩ := by
      ext; dsimp; omega
    simp only [ℓ', hidx, M_A, Matrix.submatrix_apply, Fin.val_succ, Fin.val_castSucc, Nat.zero_add]
    rw [← hLA, ← h1, lowerBidiagInv_mul_apply_succ, h1, h2, h3]
  have hU := isUnitLowerTri_stageZeroLower u
  have hA1_col0 : ∀ r : Fin k, A₁ ⟨a + r.val + 1, by omega⟩ 0 = 0 := fun r => by
    dsimp only [A₁]
    rw [blockCons_mul_stageZeroLower_transpose_col0]
    exact ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this)
  rw [hMA, Matrix.det_succ_column (S * M_A) 0]
  rw [Finset.sum_eq_single (0 : Fin (k + 1))]
  · simp only [Fin.val_zero, add_zero, pow_zero, one_mul, hSM_zero 0]
    congr 1
    let U_sub : Matrix (Fin k) (Fin k) R :=
      Matrix.of fun p q => (stageZeroLower u).transpose ⟨p.val + 1, by omega⟩ ⟨q.val + 1, by omega⟩
    have hUsub_det : U_sub.det = 1 := by
      rw [← Matrix.det_transpose]
      refine det_of_isUnitLowerTri ⟨fun p q hpq => ?_, fun p => ?_⟩
      · simp only [U_sub, Matrix.transpose_apply, Matrix.of_apply]
        exact hU.left ⟨p.val + 1, by omega⟩ ⟨q.val + 1, by omega⟩
          (Fin.mk_lt_mk.mpr (by have : p.val < q.val := hpq; omega))
      · simp only [U_sub, Matrix.transpose_apply, Matrix.of_apply]
        exact hU.right _
    have hprod :
        (S * M_A).submatrix (0 : Fin (k + 1)).succAbove (0 : Fin (k + 1)).succAbove =
        B.submatrix (fun r : Fin k => ⟨a + r.val, by omega⟩)
          (fun c : Fin k => ⟨0 + c.val, by omega⟩) * U_sub := by
      ext r c
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hSM_succ r c.succ, Fin.val_succ]
      change (blockCons d₀ B * (stageZeroLower u).transpose)
        ⟨a + r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩ = _
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hsucc : (⟨a + r.val + 1, by omega⟩ : Fin (m + 1)) =
          (⟨a + r.val, by omega⟩ : Fin m).succ := by ext; simp
      rw [Fin.sum_univ_succ, hsucc, blockCons_succ_zero, zero_mul, zero_add]
      have hsum :
          ∑ x : Fin m, B ⟨a + r.val, by omega⟩ x *
            (stageZeroLower u).transpose x.succ ⟨c.val + 1, by omega⟩ =
          ∑ p : Fin k, B ⟨a + r.val, by omega⟩ ⟨0 + p.val, by omega⟩ * U_sub p c := by
        rw [← Finset.sum_subset (Finset.subset_univ (blockFinset 0 k : Finset (Fin m)))]
        · refine Finset.sum_bij (fun (x : Fin m) hx =>
              (⟨x.val, by have := (mem_blockFinset 0 k x).mp hx; omega⟩ : Fin k))
            ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x₁ _ x₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro p _
            refine ⟨⟨p.val, by omega⟩, (mem_blockFinset 0 k _).mpr
              ⟨Nat.zero_le _, by dsimp; omega⟩, ?_⟩
            ext; rfl
          · intro x hx
            simp only [U_sub, Matrix.of_apply, Nat.zero_add]
            congr 2
        · intro x _ hx
          have hge : k ≤ x.val := by
            rw [mem_blockFinset] at hx
            omega
          have hlt : (⟨c.val + 1, by omega⟩ : Fin (m + 1)) < x.succ := by
            exact Fin.mk_lt_mk.mpr (by have := c.isLt; simp; omega)
          rw [Matrix.transpose_apply, hU.left _ _ hlt, mul_zero]
      exact hsum
    rw [hprod, Matrix.det_mul, hUsub_det, mul_one]
  · intro r _ hr
    obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr hr
    have h0 : (S * M_A) r'.succ 0 = 0 := by
      rw [hSM_succ r' 0]
      exact hA1_col0 r'
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem orderedMinor_stageZero_initialRow {R : Type*} [CommRing R] {m : ℕ}
    (ℓ u : Fin m → R) (d₀ : R) (B : Matrix (Fin m) (Fin m) R)
    (b k : ℕ) (hb : b + (k + 1) ≤ m + 1) :
    let A := stageZeroLower ℓ * blockCons d₀ B * (stageZeroLower u).transpose
    orderedMinor A (blockFinset 0 (k + 1)) (blockFinset b (k + 1))
        (by rw [card_blockFinset _ _ (by omega), card_blockFinset _ _ hb]) =
      A 0 ⟨b, by omega⟩ *
        orderedMinor B (blockFinset 0 k) (blockFinset b k)
          (by rw [card_blockFinset _ _ (by omega), card_blockFinset _ _ (by omega)]) := by
  intro A
  have hAT : A.transpose =
      stageZeroLower u * blockCons d₀ B.transpose * (stageZeroLower ℓ).transpose := by
    simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose, blockCons_transpose,
      Matrix.mul_assoc]
  have h := orderedMinor_stageZero_initialCol u ℓ d₀ B.transpose b k hb
  dsimp only at h
  rw [← hAT, orderedMinor_transpose, orderedMinor_transpose] at h
  simpa [Matrix.transpose_apply] using h

private theorem isTotallyPositive_toMatrix_of_isPositive {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (P : LoewnerWhitneyData n K) (hP : P.IsPositive) :
    IsTotallyPositive P.toMatrix := by
  induction n with
  | zero =>
    intro I _ _ hI
    rcases hI with ⟨i, _⟩
    exact Fin.elim0 i
  | succ m ih =>
    have htail : (lwTail P).IsPositive :=
      ⟨fun s t => hP.left s.succ _, fun s => hP.right.left s.succ,
        fun s t => hP.right.right s.succ _⟩
    have hB : IsTotallyPositive (lwTail P).toMatrix := ih (lwTail P) htail
    rw [lwData_toMatrix_succ P]
    set A := stageZeroLower (lwLower0 P) * blockCons (P.diag 0) (lwTail P).toMatrix *
      (stageZeroLower (lwUpper0 P)).transpose
    have hrel := mul_stageZeroLower_transpose_col0 (lwLower0 P) (lwUpper0 P) (P.diag 0)
      (lwTail P).toMatrix
    dsimp only at hrel
    have hcol_pos : ∀ i : Fin (m + 1), 0 < A i 0 := by
      intro i
      refine Fin.induction ?_ ?_ i
      · change 0 < (stageZeroLower (lwLower0 P) * blockCons (P.diag 0) (lwTail P).toMatrix *
          (stageZeroLower (lwUpper0 P)).transpose) 0 0
        rw [hrel.left]; exact hP.right.left 0
      · intro i' hi'
        change 0 < (stageZeroLower (lwLower0 P) * blockCons (P.diag 0) (lwTail P).toMatrix *
          (stageZeroLower (lwUpper0 P)).transpose) i'.succ 0
        rw [hrel.right.left i']
        exact mul_pos (hP.left 0 _) hi'
    have hrow_pos : ∀ j : Fin (m + 1), 0 < A 0 j := by
      intro j
      refine Fin.induction ?_ ?_ j
      · change 0 < (stageZeroLower (lwLower0 P) * blockCons (P.diag 0) (lwTail P).toMatrix *
          (stageZeroLower (lwUpper0 P)).transpose) 0 0
        rw [hrel.left]; exact hP.right.left 0
      · intro j' hj'
        change 0 < (stageZeroLower (lwLower0 P) * blockCons (P.diag 0) (lwTail P).toMatrix *
          (stageZeroLower (lwUpper0 P)).transpose) 0 j'.succ
        rw [hrel.right.right j']
        exact mul_pos (hP.right.right 0 _) hj'
    rw [isTotallyPositive_iff_initialContiguous]
    intro I J hIJ hIne hIc hJc hinit
    have hJne : J.Nonempty := Finset.card_pos.mp (hIJ ▸ Finset.card_pos.mpr hIne)
    rcases exists_blockFinset_of_isContiguous hIne hIc with ⟨ha, hIeq⟩
    rcases exists_blockFinset_of_isContiguous hJne hJc with ⟨hb, hJeq⟩
    have hk1 : 1 ≤ I.card := Finset.card_pos.mpr hIne
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : I.card ≠ 0)
    have ha' : (I.min' hIne).val + (k + 1) ≤ m + 1 := by omega
    have hb' : (J.min' hJne).val + (k + 1) ≤ m + 1 := by omega
    have hIeq' : I = blockFinset (I.min' hIne).val (k + 1) := by rwa [hk] at hIeq
    have hJeq' : J = blockFinset (J.min' hJne).val (k + 1) := by rwa [← hIJ, hk] at hJeq
    rcases hinit with hinitI | hinitJ
    · have ha0 : (I.min' hIne).val = 0 :=
        (isInitialFinset_blockFinset_iff _ _ ha' (by omega)).mp (hIeq' ▸ hinitI)
      have hIeq0 : I = blockFinset 0 (k + 1) := ha0 ▸ hIeq'
      rw [orderedMinor_congr A hIeq0 hJeq' hIJ
          (by rw [card_blockFinset _ _ (by omega), card_blockFinset _ _ hb'])]
      rw [orderedMinor_stageZero_initialRow (hb := hb')]
      refine mul_pos (hrow_pos _) ?_
      cases k with
      | zero =>
        rw [orderedMinor_blockFinset (ha := by omega) (hb := by omega), Matrix.det_isEmpty]
        exact zero_lt_one
      | succ k' =>
        exact hB _ _ _ (Finset.card_pos.mp (by rw [card_blockFinset _ _ (by omega)]; omega))
    · have hb0 : (J.min' hJne).val = 0 :=
        (isInitialFinset_blockFinset_iff _ _ hb' (by omega)).mp (hJeq' ▸ hinitJ)
      have hJeq0 : J = blockFinset 0 (k + 1) := hb0 ▸ hJeq'
      rw [orderedMinor_congr A hIeq' hJeq0 hIJ
          (by rw [card_blockFinset _ _ ha', card_blockFinset _ _ (by omega)])]
      rw [orderedMinor_stageZero_initialCol (ha := ha')]
      refine mul_pos (hcol_pos _) ?_
      cases k with
      | zero =>
        rw [orderedMinor_blockFinset (ha := by omega) (hb := by omega), Matrix.det_isEmpty]
        exact zero_lt_one
      | succ k' =>
        exact hB _ _ _ (Finset.card_pos.mp (by rw [card_blockFinset _ _ (by omega)]; omega))

private theorem entry_pos_of_isTotallyPositive {R : Type*} [CommRing R] [LinearOrder R]
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) R} (hA : IsTotallyPositive A)
    (i : Fin m) (j : Fin n) : 0 < A i j := by
  have hpos := hA {i} {j} (by simp) (Finset.singleton_nonempty i)
  have heq : orderedMinor A {i} {j} (by simp) = A i j := by
    rw [orderedMinor_eq_det_of_strictMono A {i} {j} (by simp) (Finset.card_singleton i)
      (f := fun _ : Fin 1 => i) (fun _ => Finset.mem_singleton_self i)
      (fun a b h => by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _))
      (g := fun _ : Fin 1 => j) (fun _ => Finset.mem_singleton_self j)
      (fun a b h => by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _)),
      Matrix.det_fin_one]
    rfl
  rwa [heq] at hpos

/-- **Loewner–Whitney bidiagonal factorization theorem:** a square matrix over an ordered field
is totally positive iff it is `P.toMatrix` for strictly positive `LoewnerWhitneyData`. -/
theorem isTotallyPositive_iff_loewnerWhitney {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    IsTotallyPositive A ↔ ∃ P : LoewnerWhitneyData n K, P.IsPositive ∧ P.toMatrix = A := by
  constructor
  · induction n with
    | zero =>
      intro _
      refine ⟨⟨fun s => Fin.elim0 s, Fin.elim0, fun s => Fin.elim0 s⟩,
        ⟨fun s => Fin.elim0 s, fun s => Fin.elim0 s, fun s => Fin.elim0 s⟩,
        Subsingleton.elim _ _⟩
    | succ m ih =>
      intro hA
      have hEntryPos : ∀ i j : Fin (m + 1), 0 < A i j := entry_pos_of_isTotallyPositive hA
      let d₀ : K := A 0 0
      let ℓ : Fin m → K := fun t => A ⟨m - t.val, by omega⟩ 0 / A ⟨m - 1 - t.val, by omega⟩ 0
      let u : Fin m → K := fun t => A 0 ⟨m - t.val, by omega⟩ / A 0 ⟨m - 1 - t.val, by omega⟩
      have hd₀ : 0 < d₀ := hEntryPos 0 0
      have hℓ : ∀ t, 0 < ℓ t := fun t => div_pos (hEntryPos _ _) (hEntryPos _ _)
      have hu : ∀ t, 0 < u t := fun t => div_pos (hEntryPos _ _) (hEntryPos _ _)
      let M := lowerBidiagInv ℓ * A * (lowerBidiagInv u).transpose
      let B : Matrix (Fin m) (Fin m) K := M.submatrix Fin.succ Fin.succ
      have hmul_col0 : ∀ (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (v : Fin m → K)
          (i : Fin (m + 1)), (X * (lowerBidiagInv v).transpose) i 0 = X i 0 := fun X v i => by
        rw [← Matrix.transpose_apply (X * _), Matrix.transpose_mul, Matrix.transpose_transpose,
          lowerBidiagInv_mul_apply_zero, Matrix.transpose_apply]
      have hkill_col0 : ∀ (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
          (hX : ∀ i : Fin (m + 1), X i 0 ≠ 0) (i : Fin m),
          (lowerBidiagInv (fun t : Fin m =>
            X ⟨m - t.val, by omega⟩ 0 / X ⟨m - 1 - t.val, by omega⟩ 0) * X) i.succ 0 = 0 := by
        intro X hX i
        rw [lowerBidiagInv_mul_apply_succ]
        have h1 : (⟨m - (m - 1 - i.val), by omega⟩ : Fin (m + 1)) = i.succ := by
          ext; simp; omega
        have h2 : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin (m + 1)) = i.castSucc := by
          ext; simp; omega
        simp only [h1, h2]
        rw [div_mul_cancel₀ _ (hX i.castSucc), sub_self]
      have hM00 : M 0 0 = d₀ := by
        dsimp only [M]
        rw [hmul_col0, lowerBidiagInv_mul_apply_zero]
      have hM_succ0 : ∀ i : Fin m, M i.succ 0 = 0 := fun i => by
        dsimp only [M]
        rw [hmul_col0]
        exact hkill_col0 A (fun r => ne_of_gt (hEntryPos r 0)) i
      have hM_0succ : ∀ j : Fin m, M 0 j.succ = 0 := fun j => by
        have hT : M.transpose = lowerBidiagInv u * A.transpose * (lowerBidiagInv ℓ).transpose := by
          simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        change M.transpose j.succ 0 = 0
        rw [hT, hmul_col0]
        exact hkill_col0 A.transpose (fun r => ne_of_gt (hEntryPos 0 r)) j
      have hMblock : M = blockCons d₀ B := by
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · exact hM00
        · exact hM_0succ j'
        · exact hM_succ0 i'
        · rfl
      have hA_eq : A = stageZeroLower ℓ * blockCons d₀ B * (stageZeroLower u).transpose := by
        rw [← hMblock]
        have hUT : (lowerBidiagInv u).transpose * (stageZeroLower u).transpose = 1 := by
          rw [← Matrix.transpose_mul, stageZeroLower_mul_lowerBidiagInv, Matrix.transpose_one]
        calc
          A = 1 * A * 1 := by simp
          _ = (stageZeroLower ℓ * lowerBidiagInv ℓ) * A *
                ((lowerBidiagInv u).transpose * (stageZeroLower u).transpose) := by
              rw [stageZeroLower_mul_lowerBidiagInv, hUT]
          _ = stageZeroLower ℓ * M * (stageZeroLower u).transpose := by
              simp only [M, Matrix.mul_assoc]
      have hB : IsTotallyPositive B := by
        rw [isTotallyPositive_iff_initialContiguous]
        intro I J hIJ hIne hIc hJc hinit
        rcases exists_orderedMinor_blockFinset_of_isContiguous B hIJ hIne hIc hJc with
          ⟨a, b, ha, hb, _, hiI, hiJ, hEq⟩
        rw [hEq]
        rcases hinit with hinitI | hinitJ
        · obtain rfl := hiI hinitI
          have hrel := orderedMinor_stageZero_initialRow ℓ u d₀ B b I.card (by omega)
          dsimp only at hrel
          rw [← hA_eq] at hrel
          have hposA : 0 < orderedMinor A (blockFinset 0 (I.card + 1)) (blockFinset b (I.card + 1))
              (by rw [card_blockFinset _ _ (by omega), card_blockFinset _ _ (by omega)]) :=
            hA _ _ _ (Finset.card_pos.mp (by rw [card_blockFinset _ _ (by omega)]; omega))
          rw [hrel] at hposA
          exact pos_of_mul_pos_right hposA (le_of_lt (hEntryPos 0 _))
        · obtain rfl := hiJ hinitJ
          have hrel := orderedMinor_stageZero_initialCol ℓ u d₀ B a I.card (by omega)
          dsimp only at hrel
          rw [← hA_eq] at hrel
          have hposA : 0 < orderedMinor A (blockFinset a (I.card + 1)) (blockFinset 0 (I.card + 1))
              (by rw [card_blockFinset _ _ (by omega), card_blockFinset _ _ (by omega)]) :=
            hA _ _ _ (Finset.card_pos.mp (by rw [card_blockFinset _ _ (by omega)]; omega))
          rw [hrel] at hposA
          exact pos_of_mul_pos_right hposA (le_of_lt (hEntryPos _ 0))
      rcases ih B hB with ⟨PB, hPBpos, hPBeq⟩
      refine ⟨lwCons ℓ d₀ u PB, ?_, ?_⟩
      · refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩
        · refine Fin.cases (motive := fun s => ∀ t, 0 < (lwCons ℓ d₀ u PB).lower s t)
            (fun t => hℓ _) (fun s' t => hPBpos.left s' _) s
        · refine Fin.cases hd₀ hPBpos.right.left s
        · refine Fin.cases (motive := fun s => ∀ t, 0 < (lwCons ℓ d₀ u PB).upper s t)
            (fun t => hu _) (fun s' t => hPBpos.right.right s' _) s
      · rw [lwData_toMatrix_succ, lwLower0_lwCons, lwUpper0_lwCons, lwTail_lwCons, hPBeq]
        exact hA_eq.symm
  · rintro ⟨P, hP, rfl⟩
    exact isTotallyPositive_toMatrix_of_isPositive P hP

/-- Uniqueness of strictly positive Loewner–Whitney bidiagonal factorization parameters. -/
theorem LoewnerWhitneyData.eq_of_toMatrix_eq {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} {P₁ P₂ : LoewnerWhitneyData n K}
    (h₁ : P₁.IsPositive) (h₂ : P₂.IsPositive) (heq : P₁.toMatrix = P₂.toMatrix) :
    P₁ = P₂ := by
  induction n with
  | zero =>
    cases P₁; cases P₂
    congr <;> funext s <;> exact Fin.elim0 s
  | succ m ih =>
    have hA : IsTotallyPositive P₁.toMatrix := isTotallyPositive_toMatrix_of_isPositive P₁ h₁
    have hEntryPos : ∀ i j : Fin (m + 1), 0 < P₁.toMatrix i j := entry_pos_of_isTotallyPositive hA
    have hrel1 := mul_stageZeroLower_transpose_col0 (lwLower0 P₁) (lwUpper0 P₁) (P₁.diag 0)
      (lwTail P₁).toMatrix
    have hrel2 := mul_stageZeroLower_transpose_col0 (lwLower0 P₂) (lwUpper0 P₂) (P₂.diag 0)
      (lwTail P₂).toMatrix
    dsimp only at hrel1 hrel2
    rw [← lwData_toMatrix_succ P₁] at hrel1
    rw [← lwData_toMatrix_succ P₂] at hrel2
    have hdiag0 : P₁.diag 0 = P₂.diag 0 := by
      rw [← hrel1.left, heq, hrel2.left]
    have hparam_eq : ∀ {f₁ f₂ : Fin m → K} {v : Fin (m + 1) → K},
        (∀ i : Fin m, 0 < v i.castSucc) →
        (∀ i : Fin m, v i.succ = f₁ ⟨m - 1 - i.val, by omega⟩ * v i.castSucc) →
        (∀ i : Fin m, v i.succ = f₂ ⟨m - 1 - i.val, by omega⟩ * v i.castSucc) →
        f₁ = f₂ := fun hv h1' h2' => by
      funext t
      let i : Fin m := ⟨m - 1 - t.val, by omega⟩
      have hi : (⟨m - 1 - i.val, by omega⟩ : Fin m) = t := by ext; dsimp [i]; omega
      have e1 := h1' i
      have e2 := h2' i
      rw [hi] at e1 e2
      exact mul_right_cancel₀ (ne_of_gt (hv i)) (e1.symm.trans e2)
    have hlower0 : lwLower0 P₁ = lwLower0 P₂ :=
      hparam_eq (v := fun i => P₁.toMatrix i 0) (fun i => hEntryPos i.castSucc 0)
        hrel1.right.left (fun i => by simpa [heq] using hrel2.right.left i)
    have hupper0 : lwUpper0 P₁ = lwUpper0 P₂ :=
      hparam_eq (v := fun j => P₁.toMatrix 0 j) (fun j => hEntryPos 0 j.castSucc)
        hrel1.right.right (fun j => by simpa [heq] using hrel2.right.right j)
    have htail_mat : (lwTail P₁).toMatrix = (lwTail P₂).toMatrix := by
      rw [lwData_toMatrix_succ P₁, lwData_toMatrix_succ P₂, hlower0, hupper0] at heq
      have hcancel := congrArg (fun X => lowerBidiagInv (lwLower0 P₂) * X *
        (lowerBidiagInv (lwUpper0 P₂)).transpose) heq
      have hUT : (stageZeroLower (lwUpper0 P₂)).transpose *
          (lowerBidiagInv (lwUpper0 P₂)).transpose = 1 := by
        rw [← Matrix.transpose_mul, lowerBidiagInv_mul_stageZeroLower, Matrix.transpose_one]
      simp only [Matrix.mul_assoc, hUT, Matrix.mul_one] at hcancel
      simp only [← Matrix.mul_assoc, lowerBidiagInv_mul_stageZeroLower, Matrix.one_mul] at hcancel
      ext i j
      have hij := congrFun (congrFun hcancel i.succ) j.succ
      simpa [blockCons_succ_succ] using hij
    have htail_eq : lwTail P₁ = lwTail P₂ :=
      ih ⟨fun s t => h₁.left s.succ _, fun s => h₁.right.left s.succ,
          fun s t => h₁.right.right s.succ _⟩
        ⟨fun s t => h₂.left s.succ _, fun s => h₂.right.left s.succ,
          fun s t => h₂.right.right s.succ _⟩
        htail_mat
    have hcons_eq : ∀ P : LoewnerWhitneyData (m + 1) K,
        lwCons (lwLower0 P) (P.diag 0) (lwUpper0 P) (lwTail P) = P := by
      rintro ⟨l, d, u⟩
      dsimp only [lwCons, lwLower0, lwUpper0, lwTail]
      congr 1
      · funext s
        refine Fin.cases (motive := fun s => _ = l s) ?_ (fun _ => ?_) s <;> (funext _; rfl)
      · funext s; exact Fin.cases rfl (fun _ => rfl) s
      · funext s
        refine Fin.cases (motive := fun s => _ = u s) ?_ (fun _ => ?_) s <;> (funext _; rfl)
    rw [← hcons_eq P₁, ← hcons_eq P₂, hlower0, hdiag0, hupper0, htail_eq]

/-- Number of adjacent flips in a list of booleans. -/
@[expose] def boolSignFlips : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a != b then 1 else 0) + boolSignFlips (b :: rest)

/-- Strict sign changes `S⁻(x)`: sign alternations of `x` after removing zero entries. -/
@[expose] def strictSignChanges {R : Type*} [CommRing R] [LinearOrder R] {n : ℕ}
    (x : Fin n → R) : ℕ :=
  boolSignFlips (((List.ofFn x).filter fun a => decide (a ≠ 0)).map fun a => decide (0 < a))

/-- Maximum sign changes `S⁺(x)`: maximum sign flips over all sign assignments to zero entries. -/
@[expose] def maxSignChanges {R : Type*} [CommRing R] [LinearOrder R] {n : ℕ}
    (x : Fin n → R) : ℕ :=
  (Finset.univ : Finset (Fin n → Bool)).sup fun s =>
    boolSignFlips (List.ofFn fun i => if x i = 0 then s i else decide (0 < x i))

private theorem boolSignFlips_le_cons (a : Bool) (l : List Bool) :
    boolSignFlips l ≤ boolSignFlips (a :: l) := by
  cases l with
  | nil => simp [boolSignFlips]
  | cons b rest =>
    simp only [boolSignFlips]
    omega

private theorem bool_tri (a b c : Bool) :
    (if a != b then 1 else 0) ≤ (if a != c then 1 else 0) + (if c != b then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem single_le_sum_attach_aux {α K : Type*} [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] (s : Finset α) (f : {x // x ∈ s} → K)
    (hf : ∀ x ∈ s.attach, 0 ≤ f x) (a : α) (ha : a ∈ s) :
    f ⟨a, ha⟩ ≤ ∑ x ∈ s.attach, f x :=
  Finset.single_le_sum hf (Finset.mem_attach s ⟨a, ha⟩)

private theorem single_le_orderedMinor_mul {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m p n : ℕ} (A : Matrix (Fin m) (Fin p) K)
    (B : Matrix (Fin p) (Fin n) K) (I : Finset (Fin m)) (J : Finset (Fin n))
    (hIJ : I.card = J.card) (S₀ : Finset (Fin p)) (hIS : I.card = S₀.card)
    (hnonneg : ∀ (S : Finset (Fin p)) (hS : I.card = S.card),
      0 ≤ orderedMinor A I S hS * orderedMinor B S J (hS.symm.trans hIJ)) :
    orderedMinor A I S₀ hIS * orderedMinor B S₀ J (hIS.symm.trans hIJ) ≤
      orderedMinor (A * B) I J hIJ := by
  rw [orderedMinor_mul]
  have hS0_mem : S₀ ∈ (Finset.univ : Finset (Fin p)).powersetCard I.card :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIS.symm⟩
  exact single_le_sum_attach_aux ((Finset.univ : Finset (Fin p)).powersetCard I.card)
    (fun S => orderedMinor A I S.val (Finset.mem_powersetCard.mp S.property).right.symm *
      orderedMinor B S.val J ((Finset.mem_powersetCard.mp S.property).right.trans hIJ))
    (fun S _ => hnonneg S.val (Finset.mem_powersetCard.mp S.property).right.symm)
    S₀ hS0_mem

private theorem boolSignFlips_cons_le_of_sublist :
    ∀ {l₂ l₁ : List Bool} (a : Bool), List.Sublist l₁ l₂ →
      boolSignFlips (a :: l₁) ≤ boolSignFlips (a :: l₂)
  | [], l₁, a, h => by
    have hnil : l₁ = [] := List.sublist_nil.mp h
    subst hnil
    exact le_rfl
  | c :: t₂, l₁, a, h => by
    cases l₁ with
    | nil => simp [boolSignFlips]
    | cons b t₁ =>
      cases h with
      | cons _ hsub =>
        have ih := boolSignFlips_cons_le_of_sublist c hsub
        have htri := bool_tri a b c
        simp only [boolSignFlips] at ih ⊢
        omega
      | cons_cons _ hsub =>
        have ih := boolSignFlips_cons_le_of_sublist c hsub
        simp only [boolSignFlips]
        omega

private theorem boolSignFlips_le_of_sublist {l₁ l₂ : List Bool} (h : List.Sublist l₁ l₂) :
    boolSignFlips l₁ ≤ boolSignFlips l₂ := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => exact le_trans ih (boolSignFlips_le_cons a _)
  | cons_cons a hsub _ => exact boolSignFlips_cons_le_of_sublist a hsub

private theorem filter_map_sublist_sign {R : Type*} [CommRing R] [LinearOrder R]
    (l : List R) :
    List.Sublist ((l.filter fun a => decide (a ≠ 0)).map (fun a => decide (0 < a)))
      (l.map fun a => if a = 0 then false else decide (0 < a)) := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons a rest ih =>
    by_cases ha : a = 0
    · simp only [List.filter_cons, ha, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.map_cons]
      exact List.Sublist.cons _ ih
    · simp only [List.filter_cons, ha, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
        List.map_cons]
      exact List.Sublist.cons_cons _ ih

/-- Strict sign changes never exceed maximum sign changes. -/
theorem strictSignChanges_le_maxSignChanges {R : Type*} [CommRing R] [LinearOrder R]
    {n : ℕ} (x : Fin n → R) :
    strictSignChanges x ≤ maxSignChanges x := by
  unfold strictSignChanges maxSignChanges
  let s₀ : Fin n → Bool := fun _ => false
  have hsub :
      List.Sublist
        (((List.ofFn x).filter fun a => decide (a ≠ 0)).map (fun a => decide (0 < a)))
        (List.ofFn fun i => if x i = 0 then s₀ i else decide (0 < x i)) := by
    have h1 := filter_map_sublist_sign (List.ofFn x)
    rwa [List.map_ofFn] at h1
  exact le_trans (boolSignFlips_le_of_sublist hsub)
    (Finset.le_sup (f := fun s =>
      boolSignFlips (List.ofFn fun i => if x i = 0 then s i else decide (0 < x i)))
      (Finset.mem_univ s₀))

private theorem exists_alternating_sublist {α : Type*} :
    ∀ (rest : List (α × Bool)) (a : α) (b : Bool) (k : ℕ),
      k ≤ boolSignFlips (b :: rest.map Prod.snd) →
      ∃ (sub : List (α × Bool)),
        List.Sublist sub ((a, b) :: rest) ∧ ∃ (hlen : sub.length = k + 1),
          ∀ (r : Fin (k + 1)),
            (sub.get (Fin.cast hlen.symm r)).snd = if Even r.val then b else !b
  | [], a, b, k, hk => by
    simp only [List.map_nil, boolSignFlips, Nat.le_zero] at hk
    subst hk
    refine ⟨[(a, b)], List.Sublist.refl _, rfl, fun r => ?_⟩
    fin_cases r
    simp
  | (a', b') :: tail, a, b, k, hk => by
    cases k with
    | zero =>
      refine ⟨[(a, b)], List.Sublist.cons_cons _ (List.nil_sublist _), rfl, fun r => ?_⟩
      fin_cases r
      simp
    | succ k' =>
      simp only [List.map_cons, boolSignFlips] at hk
      by_cases hbb' : b = b'
      · subst hbb'
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, zero_add] at hk
        rcases exists_alternating_sublist tail a' b (k' + 1) hk with ⟨sub, hsub, hlen, halt⟩
        exact ⟨sub, List.Sublist.cons _ hsub, hlen, halt⟩
      · have hne : (b != b') = true := by cases b <;> cases b' <;> simp_all
        have hb'eq : b' = !b := by cases b <;> cases b' <;> simp_all
        simp only [hne, ↓reduceIte] at hk
        have hk' : k' ≤ boolSignFlips (b' :: tail.map Prod.snd) := by omega
        rcases exists_alternating_sublist tail a' b' k' hk' with ⟨sub', hsub', hlen', halt'⟩
        refine ⟨(a, b) :: sub', List.Sublist.cons_cons _ hsub', by simp [hlen'], fun r => ?_⟩
        refine Fin.cases ?_ (fun r' => ?_) r
        · simp
        · have hstep := halt' r'
          rw [hb'eq] at hstep
          have hget : (((a, b) :: sub').get (Fin.cast (by simp [hlen']) r'.succ)) =
              sub'.get (Fin.cast hlen'.symm r') := by
            simp [List.get_eq_getElem]
          rw [hget, hstep]
          by_cases he : Even r'.val
          · have ho : ¬ Even (r'.val + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
            simp [he, ho, Fin.val_succ]
          · have he' : Even (r'.val + 1) := by rw [Nat.even_add_one]; exact he
            simp [he, he', Fin.val_succ, Bool.not_not]

private theorem exists_alternating_orderEmb {m k : ℕ}
    {L : List (Fin m × Bool)} (hLne : L ≠ [])
    (hpair : (L.map Prod.fst).Pairwise (· < ·))
    (hk : k ≤ boolSignFlips (L.map Prod.snd)) :
    ∃ (idx : Fin (k + 1) ↪o Fin m) (b₀ : Bool),
      ∀ r : Fin (k + 1), (idx r, if Even r.val then b₀ else !b₀) ∈ L := by
  obtain ⟨⟨i₀, b₀⟩, rest, hLeq⟩ := List.exists_cons_of_ne_nil hLne
  have hk' : k ≤ boolSignFlips (b₀ :: rest.map Prod.snd) := by
    have hcons : b₀ :: rest.map Prod.snd = L.map Prod.snd := by rw [hLeq]; rfl
    rwa [hcons]
  rcases exists_alternating_sublist rest i₀ b₀ k hk' with ⟨sub, hsub, hlen, halt⟩
  rw [← hLeq] at hsub
  have hpair_sub : (sub.map Prod.fst).Pairwise (· < ·) :=
    hpair.sublist (hsub.map Prod.fst)
  let idxFn : Fin (k + 1) → Fin m := fun r => (sub.get (Fin.cast hlen.symm r)).fst
  have hidx_mono : StrictMono idxFn := by
    intro r₁ r₂ hlt
    have hpw := List.pairwise_iff_getElem.mp hpair_sub
    have h1 := hpw r₁.val r₂.val (by rw [List.length_map, hlen]; exact r₁.isLt)
      (by rw [List.length_map, hlen]; exact r₂.isLt) hlt
    simpa [idxFn, List.get_eq_getElem] using h1
  refine ⟨OrderEmbedding.ofStrictMono idxFn hidx_mono, b₀, fun r => ?_⟩
  have hmem : sub.get (Fin.cast hlen.symm r) ∈ L := hsub.subset (List.get_mem sub _)
  have hpair_eq : (idxFn r, if Even r.val then b₀ else !b₀) = sub.get (Fin.cast hlen.symm r) := by
    ext
    · rfl
    · exact (halt r).symm
  simpa [OrderEmbedding.coe_ofStrictMono, hpair_eq] using hmem

private theorem altSign_mul_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {b₀ : Bool} {k : ℕ} {a : K} (ha : a ≠ 0)
    (hsgn : decide (0 < a) = if Even k then b₀ else !b₀) :
    0 < (if b₀ then (1 : K) else -1) * (-1 : K) ^ k * a := by
  have hpow : (-1 : K) ^ k = if Even k then 1 else -1 := by
    by_cases he : Even k
    · simp [he, he.neg_one_pow]
    · simp [he, (Nat.not_even_iff_odd.mp he).neg_one_pow]
  rw [hpow]
  by_cases he : Even k <;> cases b₀ <;>
    simp only [he, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true, one_mul, neg_mul,
      mul_one, mul_neg, neg_neg, decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at hsgn ⊢
  · exact neg_pos.mpr (lt_of_le_of_ne hsgn ha)
  · exact hsgn
  · exact hsgn
  · exact neg_pos.mpr (lt_of_le_of_ne hsgn ha)

private theorem exists_alternating_of_maxSignChanges {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m k : ℕ} {y : Fin m → K}
    (hk : k ≤ maxSignChanges y) (hkpos : 1 ≤ k) :
    ∃ (idx : Fin (k + 1) ↪o Fin m) (ε₀ : K), (ε₀ = 1 ∨ ε₀ = -1) ∧
      ∀ r : Fin (k + 1), 0 ≤ ε₀ * (-1 : K) ^ r.val * y (idx r) := by
  have hm : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    have h0 : maxSignChanges y = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun s _ => by simp [boolSignFlips])
    omega
  obtain ⟨s, _, hs⟩ : ∃ s ∈ (Finset.univ : Finset (Fin m → Bool)),
      k ≤ boolSignFlips (List.ofFn fun i => if y i = 0 then s i else decide (0 < y i)) := by
    by_contra hall
    push Not at hall
    have hlt : maxSignChanges y < k := by
      unfold maxSignChanges
      rw [Finset.sup_lt_iff (by omega : 0 < k)]
      exact hall
    omega
  let f : Fin m → Bool := fun i => if y i = 0 then s i else decide (0 < y i)
  let L : List (Fin m × Bool) := (List.finRange m).map fun i => (i, f i)
  have hLmap : L.map Prod.snd = List.ofFn f := by rw [List.map_map, List.ofFn_eq_map]; rfl
  have hLne : L ≠ [] := fun h => by have := congrArg List.length h; simp [L] at this; omega
  have hpair_L : (L.map Prod.fst).Pairwise (· < ·) := by
    have hfst : L.map Prod.fst = List.finRange m := by simp [L, List.map_map, Function.comp_def]
    rw [hfst]; exact List.pairwise_lt_finRange m
  rcases exists_alternating_orderEmb hLne hpair_L (hLmap.symm ▸ hs) with ⟨idx, b₀, hmem⟩
  refine ⟨idx, if b₀ then 1 else -1, by cases b₀ <;> simp, fun r => ?_⟩
  rcases List.mem_map.mp (hmem r) with ⟨j, _, hj⟩
  have hj1 : j = idx r := congrArg Prod.fst hj
  have hsign : f (idx r) = if Even r.val then b₀ else !b₀ := by
    rw [← hj1]; exact congrArg Prod.snd hj
  by_cases hy0 : y (idx r) = 0
  · simp [hy0]
  · simp only [f, hy0, ↓reduceIte] at hsign
    exact le_of_lt (altSign_mul_pos hy0 hsign)

private theorem exists_strict_alternating_of_strictSignChanges {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m k : ℕ} {y : Fin m → K}
    (hk : k ≤ strictSignChanges y) (hkpos : 1 ≤ k) :
    ∃ (idx : Fin (k + 1) ↪o Fin m) (ε₀ : K), (ε₀ = 1 ∨ ε₀ = -1) ∧
      ∀ r : Fin (k + 1), 0 < ε₀ * (-1 : K) ^ r.val * y (idx r) := by
  let nz : List (Fin m) := (List.finRange m).filter fun i => decide (y i ≠ 0)
  let L : List (Fin m × Bool) := nz.map fun i => (i, decide (0 < y i))
  have hLmap : L.map Prod.snd =
      ((List.ofFn y).filter fun a => decide (a ≠ 0)).map (fun a => decide (0 < a)) := by
    rw [List.ofFn_eq_map, List.filter_map, List.map_map, List.map_map]; rfl
  have hLne : L ≠ [] := fun h => by
    have h0 : strictSignChanges y = 0 := by
      unfold strictSignChanges; rw [← hLmap, h, List.map_nil, boolSignFlips]
    omega
  have hpair_L : (L.map Prod.fst).Pairwise (· < ·) := by
    have hfst : L.map Prod.fst = nz := by simp [L, List.map_map, Function.comp_def]
    rw [hfst]; exact (List.pairwise_lt_finRange m).sublist List.filter_sublist
  have hkL : k ≤ boolSignFlips (L.map Prod.snd) := by
    rw [hLmap]; exact hk
  rcases exists_alternating_orderEmb hLne hpair_L hkL with ⟨idx, b₀, hmem⟩
  refine ⟨idx, if b₀ then 1 else -1, by cases b₀ <;> simp, fun r => ?_⟩
  rcases List.mem_map.mp (hmem r) with ⟨j, hjnz, hj⟩
  have hj1 : j = idx r := congrArg Prod.fst hj
  have hy0 : y (idx r) ≠ 0 := by
    rw [← hj1]; simpa using (List.mem_filter.mp hjnz).right
  have hsign : decide (0 < y (idx r)) = if Even r.val then b₀ else !b₀ := by
    rw [← hj1]; exact congrArg Prod.snd hj
  exact altSign_mul_pos hy0 hsign

private def groupBoolRuns {α : Type*} : List (α × Bool) → List (List α × Bool)
  | [] => []
  | (a, b) :: rest =>
    match groupBoolRuns rest with
    | [] => [([a], b)]
    | (xs, b') :: tail =>
      if b = b' then (a :: xs, b') :: tail
      else ([a], b) :: (xs, b') :: tail

private theorem groupBoolRuns_spec {α : Type*} :
    ∀ (rest : List (α × Bool)) (a : α) (b : Bool),
      let G := groupBoolRuns ((a, b) :: rest)
      G.length = boolSignFlips (b :: rest.map Prod.snd) + 1 ∧
      (∀ p ∈ G, p.fst ≠ []) ∧
      (G.map Prod.fst).flatten = a :: rest.map Prod.fst ∧
      (∀ (t : ℕ) (ht : t < G.length), (G[t]'ht).snd = if Even t then b else !b) ∧
      (∀ p ∈ G, ∀ x ∈ p.fst, (x, p.snd) ∈ (a, b) :: rest)
  | [], a, b => by
    refine ⟨rfl, ?_, rfl, ?_, ?_⟩
    · intro p hp; simp only [groupBoolRuns, List.mem_singleton] at hp; subst hp; simp
    · intro t ht
      have ht0 : t = 0 := by simp [groupBoolRuns] at ht; omega
      subst ht0
      simp [groupBoolRuns]
    · intro p hp x hx
      simp only [groupBoolRuns, List.mem_singleton] at hp
      subst hp
      simp only [List.mem_singleton] at hx
      subst hx
      exact List.mem_cons_self
  | (a', b') :: tail, a, b => by
    have ih := groupBoolRuns_spec tail a' b'
    dsimp only at ih
    rcases ih with ⟨hlen, hne, hflat, halt, hmem⟩
    have hGne : groupBoolRuns ((a', b') :: tail) ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen
    obtain ⟨⟨xs, b''⟩, gtail, hGeq⟩ := List.exists_cons_of_ne_nil hGne
    have hb'' : b'' = b' := by
      have h0 := halt 0 (by rw [hGeq]; simp)
      simp only [hGeq, List.getElem_cons_zero, Even.zero, ↓reduceIte] at h0
      exact h0
    subst b''
    by_cases hbb' : b = b'
    · subst b'
      have hstep : groupBoolRuns ((a, b) :: (a', b) :: tail) = (a :: xs, b) :: gtail := by
        rw [groupBoolRuns, hGeq]
        simp
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [hstep, List.map_cons, boolSignFlips, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, zero_add]
        rw [hGeq] at hlen
        simpa using hlen
      · intro p hp
        rw [hstep] at hp
        rcases List.mem_cons.mp hp with rfl | hpt
        · simp
        · exact hne p (hGeq ▸ List.mem_cons_of_mem _ hpt)
      · rw [hstep, List.map_cons, List.flatten_cons]
        rw [hGeq, List.map_cons, List.flatten_cons] at hflat
        simpa using hflat
      · intro t ht
        have hlt : t < (groupBoolRuns ((a', b) :: tail)).length := by
          rw [hGeq]; rw [hstep] at ht; exact ht
        have ht' := halt t hlt
        have hsame : ((groupBoolRuns ((a, b) :: (a', b) :: tail))[t]'ht).snd =
            ((groupBoolRuns ((a', b) :: tail))[t]'hlt).snd := by
          cases t with
          | zero => simp [hstep, hGeq]
          | succ v' => simp [hstep, hGeq]
        rw [hsame, ht']
      · intro p hp x hx
        rw [hstep] at hp
        rcases List.mem_cons.mp hp with rfl | hpt
        · rcases List.mem_cons.mp hx with rfl | hxs
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmem (xs, b) (hGeq ▸ List.mem_cons_self) x hxs)
        · exact List.mem_cons_of_mem _ (hmem p (hGeq ▸ List.mem_cons_of_mem _ hpt) x hx)
    · have hneB : (b != b') = true := by cases b <;> cases b' <;> simp_all
      have hb'eq : b' = !b := by cases b <;> cases b' <;> simp_all
      have hstep : groupBoolRuns ((a, b) :: (a', b') :: tail) =
          ([a], b) :: (xs, b') :: gtail := by
        rw [groupBoolRuns, hGeq]
        simp [hbb']
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [hstep, List.map_cons, boolSignFlips, hneB, ↓reduceIte]
        rw [hGeq] at hlen
        simp only [List.length_cons] at hlen ⊢
        omega
      · intro p hp
        rw [hstep] at hp
        rcases List.mem_cons.mp hp with rfl | hpt
        · simp
        · exact hne p (hGeq ▸ hpt)
      · rw [hstep, List.map_cons, List.flatten_cons, List.singleton_append]
        rw [hGeq] at hflat
        simpa using hflat
      · intro t ht
        cases t with
        | zero => simp [hstep]
        | succ v' =>
          have hlt : v' < (groupBoolRuns ((a', b') :: tail)).length := by
            rw [hGeq]; rw [hstep] at ht; simp at ht ⊢; omega
          have ht' := halt v' hlt
          have hsame : ((groupBoolRuns ((a, b) :: (a', b') :: tail))[v' + 1]'ht).snd =
              ((groupBoolRuns ((a', b') :: tail))[v']'hlt).snd := by
            simp [hstep, hGeq]
          rw [hsame, ht', hb'eq]
          by_cases he : Even v'
          · have ho : ¬ Even (v' + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
            simp [he, ho]
          · have he' : Even (v' + 1) := by rw [Nat.even_add_one]; exact he
            simp [he, he']
      · intro p hp x hx
        rw [hstep] at hp
        rcases List.mem_cons.mp hp with rfl | hpt
        · simp only [List.mem_singleton] at hx
          subst hx
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem p (hGeq ▸ hpt) x hx)

private theorem exists_sign_blocks_of_ne_zero {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    let s := strictSignChanges x
    ∃ (B : Fin (s + 1) → Finset (Fin n)) (δ₀ : K), (δ₀ = 1 ∨ δ₀ = -1) ∧
      (∀ t₁ t₂ : Fin (s + 1), t₁ < t₂ → ∀ j₁ ∈ B t₁, ∀ j₂ ∈ B t₂, j₁ < j₂) ∧
      (∀ j : Fin n, x j ≠ 0 → ∃ t : Fin (s + 1), j ∈ B t) ∧
      (∀ t : Fin (s + 1), (B t).Nonempty) ∧
      (∀ t : Fin (s + 1), ∀ j ∈ B t, x j ≠ 0 ∧ x j = (δ₀ * (-1 : K) ^ t.val) * |x j|) := by
  intro s
  let nz : List (Fin n) := (List.finRange n).filter fun j => decide (x j ≠ 0)
  let L : List (Fin n × Bool) := nz.map fun j => (j, decide (0 < x j))
  have hLne : L ≠ [] := by
    intro h
    apply hx
    funext j
    by_contra hj
    have hmem : j ∈ nz := List.mem_filter.mpr ⟨List.mem_finRange j, by simpa using hj⟩
    have : (j, decide (0 < x j)) ∈ L := List.mem_map.mpr ⟨j, hmem, rfl⟩
    rw [h] at this
    exact List.not_mem_nil this
  obtain ⟨⟨j₀, b₀⟩, rest, hLeq⟩ := List.exists_cons_of_ne_nil hLne
  have hspec := groupBoolRuns_spec rest j₀ b₀
  dsimp only at hspec
  rw [← hLeq] at hspec
  rcases hspec with ⟨hlen, hne, hflat, halt, hmem⟩
  have hs_eq : boolSignFlips (b₀ :: rest.map Prod.snd) = s := by
    have hcons : b₀ :: rest.map Prod.snd = L.map Prod.snd := by rw [hLeq]; rfl
    rw [hcons]
    unfold s strictSignChanges
    rw [List.ofFn_eq_map, List.filter_map, List.map_map, List.map_map]
    rfl
  have hGlen : (groupBoolRuns L).length = s + 1 := by omega
  let B : Fin (s + 1) → Finset (Fin n) :=
    fun t => ((groupBoolRuns L)[t.val]'(by omega)).fst.toFinset
  let δ₀ : K := if b₀ then 1 else -1
  have hpair_flat : (((groupBoolRuns L).map Prod.fst).flatten).Pairwise (· < ·) := by
    have heq : ((groupBoolRuns L).map Prod.fst).flatten = nz := by
      rw [hflat]
      have h1 : j₀ :: rest.map Prod.fst = L.map Prod.fst := by rw [hLeq]; rfl
      rw [h1]
      simp [L, List.map_map, Function.comp_def]
    rw [heq]
    exact (List.pairwise_lt_finRange n).sublist List.filter_sublist
  refine ⟨B, δ₀, by cases b₀ <;> simp [δ₀], ?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ ht₁₂ j₁ hj₁ j₂ hj₂
    have hpw := (List.pairwise_flatten.mp hpair_flat).right
    have hpw_get := List.pairwise_iff_getElem.mp hpw
    have h1 := hpw_get t₁.val t₂.val (by rw [List.length_map, hGlen]; exact t₁.isLt)
      (by rw [List.length_map, hGlen]; exact t₂.isLt) ht₁₂
    have hj₁' : j₁ ∈ ((groupBoolRuns L)[t₁.val]'(by omega)).fst :=
      List.mem_toFinset.mp hj₁
    have hj₂' : j₂ ∈ ((groupBoolRuns L)[t₂.val]'(by omega)).fst :=
      List.mem_toFinset.mp hj₂
    exact h1 j₁ (by simpa using hj₁') j₂ (by simpa using hj₂')
  · intro j hj
    have hjnz : j ∈ nz := List.mem_filter.mpr ⟨List.mem_finRange j, by simpa using hj⟩
    have hmemFlat : j ∈ ((groupBoolRuns L).map Prod.fst).flatten := by
      have heq : ((groupBoolRuns L).map Prod.fst).flatten = nz := by
        rw [hflat]
        have h1 : j₀ :: rest.map Prod.fst = L.map Prod.fst := by rw [hLeq]; rfl
        rw [h1]
        simp [L, List.map_map, Function.comp_def]
      rwa [heq]
    rcases List.mem_flatten.mp hmemFlat with ⟨xs, hxs, hjxs⟩
    rcases List.mem_map.mp hxs with ⟨p, hp, rfl⟩
    rcases List.mem_iff_getElem.mp hp with ⟨t', ht', rfl⟩
    refine ⟨⟨t', by omega⟩, ?_⟩
    simp only [B, List.mem_toFinset]
    exact hjxs
  · intro t
    have hne_list := hne _ (List.getElem_mem (l := groupBoolRuns L) (n := t.val)
      (by have := t.isLt; omega))
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hne_list
    exact ⟨j, List.mem_toFinset.mpr hj⟩
  · intro t j hj
    have hj' : j ∈ ((groupBoolRuns L)[t.val]'(by omega)).fst :=
      List.mem_toFinset.mp hj
    have hpair_mem := hmem _ (List.getElem_mem (l := groupBoolRuns L) (n := t.val)
      (by have := t.isLt; omega)) j hj'
    rcases List.mem_map.mp hpair_mem with ⟨j', hj'nz, hj'eq⟩
    have hjEq : j' = j := congrArg Prod.fst hj'eq
    subst j'
    have hjne : x j ≠ 0 := by
      have := (List.mem_filter.mp hj'nz).right
      simpa using this
    have hsgn_eq : decide (0 < x j) =
        ((groupBoolRuns L)[t.val]'(by omega)).snd := congrArg Prod.snd hj'eq
    have halt_t := halt t.val (by omega)
    rw [halt_t] at hsgn_eq
    refine ⟨hjne, ?_⟩
    have hpos : 0 < (δ₀ * (-1 : K) ^ t.val) * x j := altSign_mul_pos hjne hsgn_eq
    have hu : δ₀ * (-1 : K) ^ t.val = 1 ∨ δ₀ * (-1 : K) ^ t.val = -1 := by
      rcases neg_one_pow_eq_or K t.val with h | h <;> cases b₀ <;> simp [δ₀, h]
    rcases hu with hu | hu
    · rw [hu] at hpos ⊢; rw [one_mul] at hpos ⊢; exact (abs_of_pos hpos).symm
    · rw [hu] at hpos ⊢
      have hneg : x j < 0 := by linarith
      rw [abs_of_neg hneg]; ring

private theorem maxSignChanges_mulVec_le_of_minors_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m n : ℕ} {A : Matrix (Fin m) (Fin n) K} {x : Fin n → K}
    (hx : x ≠ 0)
    (hminors : ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
      I.card = strictSignChanges x + 1 → 0 < orderedMinor A I J hIJ) :
    maxSignChanges (A *ᵥ x) ≤ strictSignChanges x := by
  by_contra hlt
  push Not at hlt
  set s := strictSignChanges x
  have hs1 : s + 1 ≤ maxSignChanges (A *ᵥ x) := hlt
  rcases exists_alternating_of_maxSignChanges hs1 (by omega) with ⟨idx, ε₀, hε₀, hysign⟩
  rcases exists_sign_blocks_of_ne_zero hx with ⟨B, δ₀, hδ₀, hBord, hBcov, hBne, hBsgn⟩
  have hBdisj : ∀ t₁ t₂ : Fin (s + 1), t₁ ≠ t₂ → Disjoint (B t₁) (B t₂) := by
    intro t₁ t₂ hne
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact lt_irrefl j (hBord t₁ t₂ h1 j hj₁ j hj₂)
    · exact lt_irrefl j (hBord t₂ t₁ h2 j hj₂ j hj₁)
  let Xmat : Matrix (Fin n) (Fin (s + 1)) K :=
    Matrix.of fun j t => if j ∈ B t then |x j| else 0
  let v : Fin (s + 1) → K := fun t => δ₀ * (-1 : K) ^ t.val
  have hXv : Xmat *ᵥ v = x := by
    funext j
    rw [Matrix.mulVec, dotProduct]
    by_cases hj : x j = 0
    · refine (Finset.sum_eq_zero fun t _ => ?_).trans hj.symm
      by_cases hm : j ∈ B t
      · exact absurd hj (hBsgn t j hm).left
      · simp [Xmat, hm]
    · rcases hBcov j hj with ⟨t₀, ht₀⟩
      rw [Finset.sum_eq_single t₀]
      · simp only [Xmat, Matrix.of_apply, ht₀, ↓reduceIte, v]
        rw [mul_comm, ← (hBsgn t₀ j ht₀).right]
      · intro t _ hne
        have hnot : j ∉ B t := Finset.disjoint_left.mp (hBdisj t₀ t hne.symm) ht₀
        simp [Xmat, hnot]
      · intro h; exact absurd (Finset.mem_univ t₀) h
  let W : Matrix (Fin (s + 2)) (Fin (s + 1)) K := A.submatrix idx id * Xmat
  have hWv : W *ᵥ v = (A *ᵥ x) ∘ idx := by
    funext r
    have h1 : (W *ᵥ v) r = ((A.submatrix idx id) *ᵥ (Xmat *ᵥ v)) r := by
      simp [W, Matrix.mulVec_mulVec]
    rw [h1, hXv]
    simp [Matrix.mulVec, dotProduct]
  have hWminor_pos : ∀ r : Fin (s + 2), 0 < (W.submatrix r.succAbove id).det := by
    intro r
    let I_r : Finset (Fin m) := Finset.univ.image (idx ∘ r.succAbove)
    have hIr_mono : StrictMono (idx ∘ r.succAbove) :=
      fun _ _ h => idx.strictMono (Fin.strictMono_succAbove r h)
    have hIr_card : I_r.card = s + 1 := by
      rw [Finset.card_image_of_injective _ hIr_mono.injective, Finset.card_univ, Fintype.card_fin]
    have hminor_eq : (W.submatrix r.succAbove id).det =
        orderedMinor (A * Xmat) I_r Finset.univ (by simp [hIr_card]) := by
      symm
      refine orderedMinor_eq_det_of_strictMono (A * Xmat) I_r Finset.univ _ hIr_card
        (fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a)) hIr_mono
        (fun _ => Finset.mem_univ _) strictMono_id |>.trans ?_
      apply congrArg Matrix.det
      ext a b
      simp [W, Matrix.mul_apply]
    rw [hminor_eq]
    have hXminor_nonneg : ∀ (S : Finset (Fin n)) (hIS : I_r.card = S.card),
        0 ≤ orderedMinor Xmat S Finset.univ (hIS.symm.trans (by simp [hIr_card])) := by
      intro S hIS
      have hScard : S.card = s + 1 := hIS.symm.trans hIr_card
      let eS : Fin (s + 1) ↪o Fin n := S.orderEmbOfFin hScard
      have hEq : orderedMinor Xmat S Finset.univ (hIS.symm.trans (by simp [hIr_card])) =
          (Xmat.submatrix eS id).det :=
        orderedMinor_eq_det_of_strictMono Xmat S Finset.univ
          (hIS.symm.trans (by simp [hIr_card])) hScard
          (fun a => Finset.orderEmbOfFin_mem S hScard a) eS.strictMono
          (fun _ => Finset.mem_univ _) strictMono_id
      rw [hEq]
      by_cases hall : ∀ t : Fin (s + 1), eS t ∈ B t
      · have hdiag : Xmat.submatrix eS id = Matrix.diagonal fun t => |x (eS t)| := by
          ext a b
          by_cases hab : a = b
          · subst hab; simp [Xmat, hall a]
          · have hnot : eS a ∉ B b := Finset.disjoint_left.mp (hBdisj a b hab) (hall a)
            simp [Xmat, hnot, hab]
        rw [hdiag, Matrix.det_diagonal]
        exact Finset.prod_nonneg fun t _ => abs_nonneg _
      · push Not at hall
        have hzero : (Xmat.submatrix eS id).det = 0 := by
          by_cases hcov : ∀ a : Fin (s + 1), ∃ t : Fin (s + 1), eS a ∈ B t
          · choose φ hφ using hcov
            have hφ_mono : Monotone φ := by
              intro a₁ a₂ hle
              by_contra hgt
              push Not at hgt
              have hlt_e := hBord (φ a₂) (φ a₁) hgt (eS a₂) (hφ a₂) (eS a₁) (hφ a₁)
              have hle_e : eS a₁ ≤ eS a₂ := eS.monotone hle
              exact not_lt_of_ge hle_e hlt_e
            have hnot_inj : ¬ Function.Injective φ := by
              intro hinj
              have hstrict : StrictMono φ := hφ_mono.strictMono_of_injective hinj
              have hφid : φ = id := by
                have h1 := Finset.orderEmbOfFin_unique (Fintype.card_fin (s + 1))
                  (fun a => Finset.mem_univ (φ a)) hstrict
                have h2 := Finset.orderEmbOfFin_unique (Fintype.card_fin (s + 1))
                  (fun a => Finset.mem_univ a) strictMono_id
                exact h1.trans h2.symm
              rcases hall with ⟨t, ht⟩
              exact ht (by simpa [hφid] using hφ t)
            have hnot_surj : ¬ Function.Surjective φ := fun hsurj =>
              hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
            unfold Function.Surjective at hnot_surj
            push Not at hnot_surj
            rcases hnot_surj with ⟨t₀, ht₀⟩
            rw [Matrix.det_eq_zero_of_column_eq_zero t₀]
            intro a
            have hne : φ a ≠ t₀ := ht₀ a
            have hnot : eS a ∉ B t₀ := Finset.disjoint_left.mp (hBdisj (φ a) t₀ hne) (hφ a)
            simp [Xmat, hnot]
          · push Not at hcov
            rcases hcov with ⟨a, ha⟩
            rw [Matrix.det_eq_zero_of_row_eq_zero a]
            intro t
            simp [Xmat, ha t]
        rw [hzero]
    have hS0_exists : ∃ j : Fin (s + 1) → Fin n, ∀ t, j t ∈ B t :=
      ⟨fun t => (hBne t).choose, fun t => (hBne t).choose_spec⟩
    rcases hS0_exists with ⟨j0, hj0⟩
    have hj0_mono : StrictMono j0 := fun t₁ t₂ h => hBord t₁ t₂ h _ (hj0 t₁) _ (hj0 t₂)
    let S₀ : Finset (Fin n) := Finset.univ.image j0
    have hS0_card : S₀.card = s + 1 := by
      rw [Finset.card_image_of_injective _ hj0_mono.injective, Finset.card_univ, Fintype.card_fin]
    have hS0_pos :
        0 < orderedMinor A I_r S₀ (hIr_card.trans hS0_card.symm) *
          orderedMinor Xmat S₀ Finset.univ ((hIr_card.trans hS0_card.symm).symm.trans
            (by simp [hIr_card])) := by
      refine mul_pos (hminors I_r S₀ _ hIr_card) ?_
      have hEq : orderedMinor Xmat S₀ Finset.univ
          ((hIr_card.trans hS0_card.symm).symm.trans (by simp [hIr_card])) =
          (Xmat.submatrix j0 id).det :=
        orderedMinor_eq_det_of_strictMono Xmat S₀ Finset.univ
          ((hIr_card.trans hS0_card.symm).symm.trans (by simp [hIr_card])) hS0_card
          (fun a => Finset.mem_image_of_mem j0 (Finset.mem_univ a)) hj0_mono
          (fun _ => Finset.mem_univ _) strictMono_id
      have hdiag : Xmat.submatrix j0 id = Matrix.diagonal fun t => |x (j0 t)| := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp [Xmat, hj0 a]
        · have hnot : j0 a ∉ B b := Finset.disjoint_left.mp (hBdisj a b hab) (hj0 a)
          simp [Xmat, hnot, hab]
      rw [hEq, hdiag, Matrix.det_diagonal]
      exact Finset.prod_pos fun t _ => abs_pos.mpr (hBsgn t (j0 t) (hj0 t)).left
    have hsum_ge := single_le_orderedMinor_mul A Xmat I_r Finset.univ (by simp [hIr_card])
      S₀ (hIr_card.trans hS0_card.symm)
      (fun S hIS => mul_nonneg (le_of_lt (hminors I_r S hIS hIr_card)) (hXminor_nonneg S hIS))
    exact lt_of_lt_of_le hS0_pos hsum_ge
  let N : Matrix (Fin (s + 2)) (Fin (s + 2)) K :=
    Matrix.of fun r c => Fin.cases ((A *ᵥ x) (idx r)) (fun t => W r t) c
  have hNdet : N.det = 0 := by
    let u : Fin (s + 2) → K := Fin.cons (-1 : K) v
    have hu_ne : u ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp [u] at this
    have hNu : N *ᵥ u = 0 := by
      funext r
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      have hrow : ∑ t : Fin (s + 1), N r t.succ * u t.succ = (W *ᵥ v) r := rfl
      rw [hrow, hWv]
      simp [N, u]
    by_contra hdet
    have hinj := Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det N).mpr (isUnit_iff_ne_zero.mpr hdet))
    exact hu_ne (hinj (by rw [hNu, Matrix.mulVec_zero]))
  have hexp := Matrix.det_succ_column N 0
  rw [hNdet] at hexp
  have hsum0 : ∑ r : Fin (s + 2),
      (ε₀ * (-1 : K) ^ r.val * (A *ᵥ x) (idx r)) * (W.submatrix r.succAbove id).det = 0 := by
    have hεmul := congrArg (fun z => ε₀ * z) hexp.symm
    rw [mul_zero, Finset.mul_sum] at hεmul
    rw [← hεmul]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsub : N.submatrix r.succAbove (0 : Fin (s + 2)).succAbove =
        W.submatrix r.succAbove id := by
      ext a b; simp [N, Fin.succAbove_zero]
    simp only [hsub, Fin.val_zero, add_zero, N, Matrix.of_apply, Fin.cases_zero]
    ring
  have hall_zero : ∀ r : Fin (s + 2), (A *ᵥ x) (idx r) = 0 := by
    have hterm0 : ∀ r ∈ (Finset.univ : Finset (Fin (s + 2))),
        (ε₀ * (-1 : K) ^ r.val * (A *ᵥ x) (idx r)) * (W.submatrix r.succAbove id).det = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        mul_nonneg (hysign r) (le_of_lt (hWminor_pos r))).mp hsum0
    intro r
    have h := hterm0 r (Finset.mem_univ r)
    rcases mul_eq_zero.mp h with h1 | h2
    · have hunit : ε₀ * (-1 : K) ^ r.val ≠ 0 := by
        refine mul_ne_zero ?_ (pow_ne_zero _ (by norm_num))
        rcases hε₀ with rfl | rfl <;> norm_num
      exact (mul_eq_zero.mp h1).resolve_left hunit
    · exact absurd h2 (ne_of_gt (hWminor_pos r))
  have hWlast : (W.submatrix (Fin.last (s + 1)).succAbove id) *ᵥ v = 0 := by
    funext q
    change (W *ᵥ v) ((Fin.last (s + 1)).succAbove q) = 0
    rw [hWv]
    exact hall_zero _
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp only [v, Fin.val_zero, pow_zero, mul_one, Pi.zero_apply] at this
    rcases hδ₀ with rfl | rfl <;> norm_num at this
  have hinj := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (ne_of_gt (hWminor_pos (Fin.last (s + 1))))))
  exact hv_ne (hinj (by rw [hWlast, Matrix.mulVec_zero]))

/-- **Schoenberg–Gantmacher–Krein strong variation-diminishing theorem:** every totally positive
matrix over an ordered field satisfies `maxSignChanges (A *ᵥ x) ≤ strictSignChanges x` for all
nonzero vectors `x`. -/
theorem IsTotallyPositive.maxSignChanges_mulVec_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m n : ℕ} {A : Matrix (Fin m) (Fin n) K}
    (hA : IsTotallyPositive A) {x : Fin n → K} (hx : x ≠ 0) :
    maxSignChanges (A *ᵥ x) ≤ strictSignChanges x :=
  maxSignChanges_mulVec_le_of_minors_pos hx fun I J hIJ hc =>
    hA I J hIJ (Finset.card_pos.mp (by omega))

private def lwConst {K : Type*} [One K] (d : ℕ) (t : K) : LoewnerWhitneyData d K where
  lower _ _ := t
  diag _ := 1
  upper _ _ := t

private theorem abs_sum_mul_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : ℕ} {u v : Fin p → K} {Cu Cv : K} (hCu : 0 ≤ Cu)
    (hu : ∀ a, |u a| ≤ Cu) (hv : ∀ a, |v a| ≤ Cv) :
    |∑ a : Fin p, u a * v a| ≤ (p : K) * (Cu * Cv) := by
  calc
    |∑ a : Fin p, u a * v a| ≤ ∑ a : Fin p, |u a * v a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin p, (Cu * Cv) := Finset.sum_le_sum fun a _ => by
        rw [abs_mul]
        exact mul_le_mul (hu a) (hv a) (abs_nonneg _) hCu
    _ = (p : K) * (Cu * Cv) := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem exists_lipschitz_mat_mul {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} {F G : K → Matrix (Fin d) (Fin d) K}
    (hF : ∃ C : K, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ i j, |(F t - 1) i j| ≤ C * t)
    (hG : ∃ C : K, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ i j, |(G t - 1) i j| ≤ C * t) :
    ∃ C : K, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ i j, |(F t * G t - 1) i j| ≤ C * t := by
  rcases hF with ⟨C₁, hC₁, hF'⟩
  rcases hG with ⟨C₂, hC₂, hG'⟩
  refine ⟨C₁ + C₂ + (d : K) * (C₁ * C₂), by positivity, fun t ht0 ht1 i j => ?_⟩
  have hdec : F t * G t - 1 = (F t - 1) * (G t - 1) + (F t - 1) + (G t - 1) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [hdec]
  have h1 : |((F t - 1) * (G t - 1)) i j| ≤ (d : K) * (C₁ * C₂) * t := by
    rw [Matrix.mul_apply]
    calc
      |∑ x : Fin d, (F t - 1) i x * (G t - 1) x j|
          ≤ (d : K) * ((C₁ * t) * (C₂ * t)) :=
        abs_sum_mul_le (mul_nonneg hC₁ ht0) (fun x => hF' t ht0 ht1 i x)
          (fun x => hG' t ht0 ht1 x j)
      _ = (d : K) * (C₁ * C₂) * (t * t) := by ring
      _ ≤ (d : K) * (C₁ * C₂) * (1 * t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht1 ht0) (by positivity)
      _ = (d : K) * (C₁ * C₂) * t := by ring
  have h2 := hF' t ht0 ht1 i j
  have h3 := hG' t ht0 ht1 i j
  calc
    |((F t - 1) * (G t - 1) + (F t - 1) + (G t - 1)) i j|
        ≤ |((F t - 1) * (G t - 1)) i j + (F t - 1) i j| + |(G t - 1) i j| := abs_add_le _ _
    _ ≤ (|((F t - 1) * (G t - 1)) i j| + |(F t - 1) i j|) + |(G t - 1) i j| :=
        add_le_add_left (abs_add_le _ _) _
    _ ≤ ((d : K) * (C₁ * C₂) * t + C₁ * t) + C₂ * t := by linarith
    _ = (C₁ + C₂ + (d : K) * (C₁ * C₂)) * t := by ring

private theorem exists_lipschitz_list_prod {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} (L : List (K → Matrix (Fin d) (Fin d) K))
    (hL : ∀ F ∈ L, ∃ C : K, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ i j, |(F t - 1) i j| ≤ C * t) :
    ∃ C : K, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ i j,
      |((L.map fun F => F t).prod - 1) i j| ≤ C * t := by
  induction L with
  | nil =>
    refine ⟨0, le_rfl, fun t _ _ i j => ?_⟩
    simp
  | cons F rest ih =>
    have hF := hL F List.mem_cons_self
    have hR := ih fun G hG => hL G (List.mem_cons_of_mem F hG)
    simpa [List.map_cons, List.prod_cons] using exists_lipschitz_mat_mul hF hR

private theorem exists_lipschitz_lwConst {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (d : ℕ) :
    ∃ C : K, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ i j,
      |((lwConst d t).toMatrix - 1) i j| ≤ C * t := by
  have hlowShear : ∀ idx : Fin (d - 1),
      ∃ C : K, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ i j,
        |(lowerJacobiShear idx t - 1) i j| ≤ C * t := by
    intro idx
    refine ⟨1, zero_le_one, fun t ht0 _ i j => ?_⟩
    simp only [lowerJacobiShear, Matrix.transvection, add_sub_cancel_left, Matrix.single_apply,
      one_mul]
    split_ifs
    · rw [abs_of_nonneg ht0]
    · simp [ht0]
  let FL : List (K → Matrix (Fin d) (Fin d) K) :=
    (List.finRange d).map fun s t =>
      ((List.finRange (d - 1 - s.val)).map fun k =>
        lowerJacobiShear (n := d) ⟨d - 2 - k.val, by have := s.isLt; have := k.isLt; omega⟩
          t).prod
  have hL : ∃ C : K, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ i j,
      |((((List.finRange d).map fun s =>
        ((List.finRange (d - 1 - s.val)).map fun k =>
          lowerJacobiShear (n := d) ⟨d - 2 - k.val, by have := s.isLt; have := k.isLt; omega⟩
            t).prod).prod) - 1) i j| ≤ C * t := by
    have hFL := exists_lipschitz_list_prod FL fun F hF => by
      rcases List.mem_map.mp hF with ⟨s, _, rfl⟩
      let GList : List (K → Matrix (Fin d) (Fin d) K) :=
        (List.finRange (d - 1 - s.val)).map fun k t =>
          lowerJacobiShear (n := d) ⟨d - 2 - k.val, by have := s.isLt; have := k.isLt; omega⟩ t
      have hGL := exists_lipschitz_list_prod GList fun G hG => by
        rcases List.mem_map.mp hG with ⟨k, _, rfl⟩
        exact hlowShear _
      simpa [GList, List.map_map, Function.comp_def] using hGL
    simpa [FL, List.map_map, Function.comp_def] using hFL
  have hU : ∃ C : K, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ i j,
      |((((List.finRange d).reverse.map fun s =>
        ((List.finRange (d - 1 - s.val)).reverse.map fun k =>
          upperJacobiShear (n := d) ⟨d - 2 - k.val, by have := s.isLt; have := k.isLt; omega⟩
            t).prod).prod) - 1) i j| ≤ C * t := by
    rcases hL with ⟨C, hC, hbd⟩
    refine ⟨C, hC, fun t ht0 ht1 i j => ?_⟩
    rw [lwUpperProd_eq_transpose (fun _ _ => t)]
    simpa [Matrix.transpose_apply, Matrix.one_apply, eq_comm] using hbd t ht0 ht1 j i
  rcases exists_lipschitz_mat_mul hL hU with ⟨C, hC, hbd⟩
  refine ⟨C, hC, fun t ht0 ht1 i j => ?_⟩
  have hdiag : Matrix.diagonal (lwConst d t).diag = (1 : Matrix (Fin d) (Fin d) K) := by
    simp [lwConst]
  have heq : (lwConst d t).toMatrix =
      (((List.finRange d).map fun s =>
        ((List.finRange (d - 1 - s.val)).map fun k =>
          lowerJacobiShear ⟨d - 2 - k.val, by omega⟩ t).prod).prod) *
      (((List.finRange d).reverse.map fun s =>
        ((List.finRange (d - 1 - s.val)).reverse.map fun k =>
          upperJacobiShear ⟨d - 2 - k.val, by omega⟩ t).prod).prod) := by
    unfold LoewnerWhitneyData.toMatrix
    rw [hdiag, Matrix.mul_one]
    rfl
  rw [heq]
  exact hbd t ht0 ht1 i j

private theorem exists_orderedMinor_ne_zero_of_le_rank {K : Type*} [Field K] {m n q : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (hq : q ≤ A.rank) :
    ∃ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
      I.card = q ∧ orderedMinor A I J hIJ ≠ 0 := by
  obtain ⟨r, c, hr, hc, hdet⟩ := Matrix.exists_submatrix_det_ne_zero A
  have hli_full : LinearIndependent K (A.submatrix r c).row :=
    Matrix.linearIndependent_row_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hdet))
  let r₀ : Fin q → Fin m := r ∘ Fin.castLE hq
  let B : Matrix (Fin q) (Fin A.rank) K := A.submatrix r₀ c
  have hBrank : B.rank = q := by
    have hli : LinearIndependent K B.row :=
      hli_full.comp (Fin.castLE hq) (Fin.castLE_injective hq)
    simpa only [Fintype.card_fin] using hli.rank_matrix
  obtain ⟨r₁, c₁, hr₁, hc₁, hBdet⟩ := Matrix.exists_submatrix_det_ne_zero B
  let e : Fin B.rank ≃ Fin q := finCongr hBrank
  let f : Fin q → Fin m := r₀ ∘ r₁ ∘ e.symm
  let g : Fin q → Fin n := c ∘ c₁ ∘ e.symm
  have hf : Function.Injective f :=
    (hr.comp (Fin.castLE_injective hq)).comp (hr₁.comp e.symm.injective)
  have hg : Function.Injective g := hc.comp (hc₁.comp e.symm.injective)
  have hord : ∀ {d : ℕ} (u : Fin q → Fin d) (hu : Function.Injective u),
      ∃ (S : Finset (Fin d)) (hS : S.card = q) (π : Equiv.Perm (Fin q)),
        ∀ a, S.orderEmbOfFin hS (π a) = u a := fun {d} u hu => by
    let S : Finset (Fin d) := Finset.univ.image u
    have hS : S.card = q := by simpa using Finset.card_image_of_injective Finset.univ hu
    let eS : Fin q ≃ S :=
      Equiv.ofBijective (fun a => ⟨u a, Finset.mem_image_of_mem u (Finset.mem_univ a)⟩)
        ⟨fun _ _ h => hu (congrArg Subtype.val h), fun ⟨_, hx⟩ => by
          rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact ⟨a, rfl⟩⟩
    exact ⟨S, hS, eS.trans (S.orderIsoOfFin hS).symm.toEquiv, fun a =>
      congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply (eS a))⟩
  rcases hord f hf with ⟨I, hI, σ, hσ⟩
  rcases hord g hg with ⟨J, hJ, τ, hτ⟩
  refine ⟨I, J, hI.trans hJ.symm, hI, ?_⟩
  have hfg_det : (A.submatrix f g).det ≠ 0 := by
    have hsub : A.submatrix f g = (B.submatrix r₁ c₁).submatrix e.symm e.symm := rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
    exact hBdet
  rw [orderedMinor_eq_det_of_strictMono A I J (hI.trans hJ.symm) hI
    (fun a => Finset.orderEmbOfFin_mem I hI a) (I.orderEmbOfFin hI).strictMono
    (fun b => Finset.orderEmbOfFin_mem J hJ b) (J.orderEmbOfFin hJ).strictMono]
  intro hzero
  apply hfg_det
  have hsub : A.submatrix f g =
      ((A.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).submatrix σ id).submatrix id τ := by
    ext a b
    simp only [Matrix.submatrix_apply, id_eq, hσ, hτ]
  rw [hsub, Matrix.det_permute', Matrix.det_permute, hzero, mul_zero, mul_zero]

private theorem strictSignChanges_le_of_same_sign {K : Type*} [CommRing K] [LinearOrder K]
    {m : ℕ} {y z : Fin m → K}
    (hsame : ∀ i : Fin m, y i ≠ 0 → z i ≠ 0 ∧ (0 < y i ↔ 0 < z i)) :
    strictSignChanges y ≤ strictSignChanges z := by
  unfold strictSignChanges
  have hsub : ∀ l : List (Fin m),
      List.Sublist
        (((l.map y).filter fun a => decide (a ≠ 0)).map (fun a => decide (0 < a)))
        (((l.map z).filter fun a => decide (a ≠ 0)).map (fun a => decide (0 < a))) := by
    intro l
    induction l with
    | nil => exact List.Sublist.slnil
    | cons i rest ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases hy : y i = 0
      · simp only [hy, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hz : z i = 0
        · simp only [hz, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ih
        · simp only [hz, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons]
          exact List.Sublist.cons _ ih
      · have hz := (hsame i hy).left
        have hpos : decide (0 < y i) = decide (0 < z i) := by
          simp [(hsame i hy).right]
        simp only [hy, hz, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, hpos]
        exact List.Sublist.cons_cons _ ih
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  exact boolSignFlips_le_of_sublist (hsub (List.finRange m))

private theorem strictSignChanges_zero {R : Type*} [CommRing R] [LinearOrder R] (m : ℕ) :
    strictSignChanges (0 : Fin m → R) = 0 := by
  unfold strictSignChanges
  have hfil : ((List.ofFn (0 : Fin m → R)).filter fun a => decide (a ≠ 0)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
    simp
  rw [hfil, List.map_nil, boolSignFlips]

/-- **Schoenberg–Gantmacher–Krein weak variation-diminishing theorem:** every totally nonnegative
matrix over an ordered field satisfies `strictSignChanges (A *ᵥ x) ≤ strictSignChanges x`. -/
theorem IsTotallyNonnegative.strictSignChanges_mulVec_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m n : ℕ} {A : Matrix (Fin m) (Fin n) K}
    (hA : IsTotallyNonnegative A) (x : Fin n → K) :
    strictSignChanges (A *ᵥ x) ≤ strictSignChanges x := by
  set r := A.rank
  by_cases hr0 : r = 0
  · have hA0 : A = 0 := by
      by_contra hne
      have hex : ∃ i j, A i j ≠ 0 := by
        by_contra h; push Not at h; exact hne (Matrix.ext fun i j => h i j)
      rcases hex with ⟨i, j, hij⟩
      have h1 : (A.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).det ≠ 0 := by
        rw [Matrix.det_fin_one]; exact hij
      have hrank1 := Matrix.rank_of_det_ne_zero h1
      have hle := Matrix.rank_submatrix_le A (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
      simp only [Fintype.card_fin] at hrank1
      omega
    subst hA0
    rw [Matrix.zero_mulVec, strictSignChanges_zero]
    exact Nat.zero_le _
  · by_contra hgt
    push Not at hgt
    set s := strictSignChanges x
    have hx_ne : x ≠ 0 := by
      intro hx0
      subst hx0
      rw [Matrix.mulVec_zero, strictSignChanges_zero] at hgt
      omega
    let y : Fin m → K := A *ᵥ x
    rcases exists_lipschitz_lwConst (K := K) m with ⟨Cm, hCm, hMm⟩
    rcases exists_lipschitz_lwConst (K := K) n with ⟨Cn, hCn, hMn⟩
    let M_A : K := ∑ i : Fin m, ∑ j : Fin n, |A i j|
    let M_x : K := ∑ j : Fin n, |x j|
    have hMA_nn : 0 ≤ M_A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hMx_nn : 0 ≤ M_x := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hA_le : ∀ i j, |A i j| ≤ M_A := fun i j =>
      le_trans (Finset.single_le_sum (fun b _ => abs_nonneg (A i b)) (Finset.mem_univ j))
        (Finset.single_le_sum (f := fun a : Fin m => ∑ b : Fin n, |A a b|)
          (fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    have hx_le : ∀ j, |x j| ≤ M_x := fun j =>
      Finset.single_le_sum (fun b _ => abs_nonneg (x b)) (Finset.mem_univ j)
    let C_all : K :=
      ((m : K) * (n : K) * (n : K) * Cm * M_A * Cn +
        (m : K) * (n : K) * Cm * M_A + (n : K) * (n : K) * M_A * Cn) * M_x
    have hCall_nn : 0 ≤ C_all := by positivity
    have hdiff : ∀ t : K, 0 ≤ t → t ≤ 1 → ∀ i : Fin m,
        |(((lwConst m t).toMatrix * A * (lwConst n t).toMatrix) *ᵥ x) i - y i| ≤ C_all * t := by
      intro t ht0 ht1 i
      let Em := (lwConst m t).toMatrix - 1
      let En := (lwConst n t).toMatrix - 1
      have hdecomp :
          (lwConst m t).toMatrix * A * (lwConst n t).toMatrix - A =
          Em * A * En + Em * A + A * En := by
        simp only [Em, En, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
        abel
      have hentry : ∀ j : Fin n,
          |((lwConst m t).toMatrix * A * (lwConst n t).toMatrix - A) i j| ≤
          ((m : K) * (n : K) * Cm * M_A * Cn + (m : K) * Cm * M_A + (n : K) * M_A * Cn) * t := by
        intro j
        rw [hdecomp]
        have hEA : ∀ b : Fin n, |(Em * A) i b| ≤ (m : K) * (Cm * t * M_A) := fun b => by
          rw [Matrix.mul_apply]
          exact abs_sum_mul_le (mul_nonneg hCm ht0) (fun a => hMm t ht0 ht1 i a)
            (fun a => hA_le a b)
        have hb1 : |(Em * A * En) i j| ≤ (m : K) * (n : K) * Cm * M_A * Cn * t := by
          rw [Matrix.mul_apply]
          calc
            |∑ b : Fin n, (Em * A) i b * En b j|
                ≤ (n : K) * (((m : K) * (Cm * t * M_A)) * (Cn * t)) :=
              abs_sum_mul_le (by positivity) hEA (fun b => hMn t ht0 ht1 b j)
            _ = (m : K) * (n : K) * Cm * M_A * Cn * (t * t) := by ring
            _ ≤ (m : K) * (n : K) * Cm * M_A * Cn * (1 * t) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht1 ht0) (by positivity)
            _ = (m : K) * (n : K) * Cm * M_A * Cn * t := by ring
        have hb2 : |(Em * A) i j| ≤ (m : K) * Cm * M_A * t := by
          calc |(Em * A) i j| ≤ (m : K) * (Cm * t * M_A) := hEA j
            _ = (m : K) * Cm * M_A * t := by ring
        have hb3 : |(A * En) i j| ≤ (n : K) * M_A * Cn * t := by
          rw [Matrix.mul_apply]
          calc |∑ b : Fin n, A i b * En b j| ≤ (n : K) * (M_A * (Cn * t)) :=
                abs_sum_mul_le hMA_nn (fun b => hA_le i b) (fun b => hMn t ht0 ht1 b j)
            _ = (n : K) * M_A * Cn * t := by ring
        calc
          |(Em * A * En + Em * A + A * En) i j|
              ≤ |(Em * A * En) i j + (Em * A) i j| + |(A * En) i j| := abs_add_le _ _
          _ ≤ (|(Em * A * En) i j| + |(Em * A) i j|) + |(A * En) i j| :=
              add_le_add_left (abs_add_le _ _) _
          _ ≤ ((m : K) * (n : K) * Cm * M_A * Cn * t + (m : K) * Cm * M_A * t) +
                (n : K) * M_A * Cn * t := by linarith
          _ = ((m : K) * (n : K) * Cm * M_A * Cn + (m : K) * Cm * M_A +
                (n : K) * M_A * Cn) * t := by ring
      have hvec : (((lwConst m t).toMatrix * A * (lwConst n t).toMatrix) *ᵥ x) i - y i =
          (((lwConst m t).toMatrix * A * (lwConst n t).toMatrix - A) *ᵥ x) i := by
        simp [y, Matrix.sub_mulVec]
      rw [hvec, Matrix.mulVec, dotProduct]
      calc
        |∑ j : Fin n, ((lwConst m t).toMatrix * A * (lwConst n t).toMatrix - A) i j * x j|
            ≤ (n : K) * (((m : K) * (n : K) * Cm * M_A * Cn + (m : K) * Cm * M_A +
                (n : K) * M_A * Cn) * t * M_x) :=
          abs_sum_mul_le (by positivity) hentry hx_le
        _ = C_all * t := by dsimp only [C_all]; ring
    let Snz : Finset (Fin m) := Finset.univ.filter fun i => y i ≠ 0
    have hSnz : Snz.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hy0 : y = 0 := by
        funext i
        by_contra hi
        have : i ∈ Snz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hempty] at this
        exact Finset.notMem_empty i this
      have h0 : strictSignChanges y = 0 := by
        rw [hy0, strictSignChanges_zero]
      change s < strictSignChanges y at hgt
      omega
    let δ : K := Snz.inf' hSnz fun i => |y i|
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      exact abs_pos.mpr (Finset.mem_filter.mp hi).right
    let t₀ : K := min 1 (δ / (2 * (C_all + 1)))
    have ht0_pos : 0 < t₀ := lt_min zero_lt_one (div_pos hδ_pos (by positivity))
    have ht0_le1 : t₀ ≤ 1 := min_le_left _ _
    let Mm := (lwConst m t₀).toMatrix
    let Mn := (lwConst n t₀).toMatrix
    let At := Mm * A * Mn
    let y₀ := At *ᵥ x
    have hMm_tp : IsTotallyPositive Mm :=
      isTotallyPositive_toMatrix_of_isPositive (lwConst m t₀)
        ⟨fun _ _ => ht0_pos, fun _ => zero_lt_one, fun _ _ => ht0_pos⟩
    have hMn_tp : IsTotallyPositive Mn :=
      isTotallyPositive_toMatrix_of_isPositive (lwConst n t₀)
        ⟨fun _ _ => ht0_pos, fun _ => zero_lt_one, fun _ _ => ht0_pos⟩
    have hsame : ∀ i : Fin m, y i ≠ 0 → y₀ i ≠ 0 ∧ (0 < y i ↔ 0 < y₀ i) := by
      intro i hi
      have hδle : δ ≤ |y i| := Finset.inf'_le (fun j => |y j|)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      have hclose : |y₀ i - y i| < |y i| := by
        calc
          |y₀ i - y i| ≤ C_all * t₀ := hdiff t₀ (le_of_lt ht0_pos) ht0_le1 i
          _ < (C_all + 1) * t₀ := by nlinarith
          _ ≤ (C_all + 1) * (δ / (2 * (C_all + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = δ / 2 := by field_simp
          _ < δ := half_lt_self hδ_pos
          _ ≤ |y i| := hδle
      have h1 : y i - |y i| < y₀ i ∧ y₀ i < y i + |y i| := by
        have habs := abs_lt.mp hclose
        constructor <;> linarith
      rcases lt_or_gt_of_ne hi with hneg | hpos
      · rw [abs_of_neg hneg] at h1
        have hy0neg : y₀ i < 0 := by linarith
        exact ⟨ne_of_lt hy0neg, ⟨fun h => absurd h (not_lt_of_gt hneg),
          fun h => absurd h (not_lt_of_gt hy0neg)⟩⟩
      · rw [abs_of_pos hpos] at h1
        have hy0pos : 0 < y₀ i := by linarith
        exact ⟨ne_of_gt hy0pos, ⟨fun _ => hy0pos, fun _ => hpos⟩⟩
    have hy0_sc : s + 1 ≤ strictSignChanges y₀ :=
      le_trans hgt (strictSignChanges_le_of_same_sign hsame)
    have hAt_minors : ∀ q, 1 ≤ q → q ≤ r →
        ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
          I.card = q → 0 < orderedMinor At I J hIJ := by
      intro q hq1 hqr I J hIJ hIq
      rcases exists_orderedMinor_ne_zero_of_le_rank A hqr with ⟨I₁, J₁, hI₁J₁, hI₁q, hne1⟩
      have hpos1 : 0 < orderedMinor A I₁ J₁ hI₁J₁ := lt_of_le_of_ne (hA I₁ J₁ hI₁J₁) hne1.symm
      have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
      have hJ1ne : J₁.Nonempty := Finset.card_pos.mp (by omega)
      have hIJ1 : I.card = J₁.card := by omega
      have hII1 : I.card = I₁.card := by omega
      have hterm_pos :
          0 < orderedMinor (Mm * A) I J₁ hIJ1 * orderedMinor Mn J₁ J (hIJ1.symm.trans hIJ) := by
        refine mul_pos ?_ (hMn_tp J₁ J _ hJ1ne)
        have hinner_pos :
            0 < orderedMinor Mm I I₁ hII1 * orderedMinor A I₁ J₁ (hII1.symm.trans hIJ1) :=
          mul_pos (hMm_tp I I₁ hII1 hIne) hpos1
        have hinner_le := single_le_orderedMinor_mul Mm A I J₁ hIJ1 I₁ hII1
          (fun S hS => mul_nonneg (hMm_tp.isTotallyNonnegative I S hS) (hA S J₁ _))
        exact lt_of_lt_of_le hinner_pos hinner_le
      have houter_le := single_le_orderedMinor_mul (Mm * A) Mn I J hIJ J₁ hIJ1
        (fun T hT => mul_nonneg ((hMm_tp.isTotallyNonnegative.mul hA) I T hT)
          (hMn_tp.isTotallyNonnegative T J _))
      exact lt_of_lt_of_le hterm_pos houter_le
    by_cases hsr : s + 1 ≤ r
    · have hle := maxSignChanges_mulVec_le_of_minors_pos (A := At) hx_ne
        (fun I J hIJ hc => hAt_minors (s + 1) (by omega) hsr I J hIJ hc)
      have hle2 := le_trans (strictSignChanges_le_maxSignChanges y₀) hle
      omega
    · have hrs : r ≤ s := by omega
      have hy0_r : r ≤ strictSignChanges y₀ := le_trans hrs (by omega)
      have hr1 : 1 ≤ r := by omega
      rcases exists_strict_alternating_of_strictSignChanges hy0_r hr1 with ⟨idx, ε₀, hε₀, hysgn⟩
      have hr_le_n : r ≤ n := Matrix.rank_le_width A
      let T₀ : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter fun j => j.val < r
      have hT0_card : T₀.card = r := by
        have hT0_eq : T₀ = blockFinset 0 r := by
          ext j; simp [T₀, blockFinset]
        rw [hT0_eq, card_blockFinset _ _ (by omega)]
      let eT0 : Fin r ↪o Fin n := T₀.orderEmbOfFin hT0_card
      let N : Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
        Matrix.of fun q c => Fin.cases (y₀ (idx q)) (fun j => At (idx q) (eT0 j)) c
      let Z : Matrix (Fin n) (Fin (r + 1)) K :=
        Matrix.of fun k c => Fin.cases (x k) (fun j => if k = eT0 j then 1 else 0) c
      have hNZ : (At.submatrix idx id) * Z = N := by
        ext q c
        refine Fin.cases ?_ (fun j => ?_) c
        · simp [N, Z, y₀, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        · rw [Matrix.mul_apply, Finset.sum_eq_single (eT0 j)]
          · simp [N, Z]
          · intro k _ hk; simp [Z, hk]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hNrank : N.rank ≤ r := by
        rw [← hNZ]
        calc
          ((At.submatrix idx id) * Z).rank ≤ (At.submatrix idx id).rank :=
            Matrix.rank_mul_le_left _ _
          _ ≤ At.rank := Matrix.rank_submatrix_le At idx id
          _ ≤ (Mm * A).rank := Matrix.rank_mul_le_left (Mm * A) Mn
          _ ≤ A.rank := Matrix.rank_mul_le_right Mm A
      have hNdet : N.det = 0 := by
        by_contra hne
        have := Matrix.rank_of_det_ne_zero hne
        simp only [Fintype.card_fin] at this
        omega
      have hexp := Matrix.det_succ_column N 0
      rw [hNdet] at hexp
      have hsum_pos :
          0 < ∑ q : Fin (r + 1),
            (ε₀ * (-1 : K) ^ q.val * y₀ (idx q)) *
              (N.submatrix q.succAbove (0 : Fin (r + 1)).succAbove).det := by
        refine Finset.sum_pos (fun q _ => ?_) Finset.univ_nonempty
        refine mul_pos (hysgn q) ?_
        let I_q : Finset (Fin m) := Finset.univ.image (idx ∘ q.succAbove)
        have hIq_mono : StrictMono (idx ∘ q.succAbove) :=
          fun _ _ h => idx.strictMono (Fin.strictMono_succAbove q h)
        have hIq_card : I_q.card = r := by
          rw [Finset.card_image_of_injective _ hIq_mono.injective, Finset.card_univ,
            Fintype.card_fin]
        have hEq : (N.submatrix q.succAbove (0 : Fin (r + 1)).succAbove).det =
            orderedMinor At I_q T₀ (hIq_card.trans hT0_card.symm) := by
          symm
          refine orderedMinor_eq_det_of_strictMono At I_q T₀ _ hIq_card
            (fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a)) hIq_mono
            (fun b => Finset.orderEmbOfFin_mem T₀ hT0_card b) eT0.strictMono |>.trans ?_
          apply congrArg Matrix.det
          ext a b
          simp only [N, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_zero, Fin.cases_succ,
            Function.comp_apply]
          rfl
        rw [hEq]
        exact hAt_minors r hr1 le_rfl I_q T₀ _ hIq_card
      have hsum_zero :
          ∑ q : Fin (r + 1),
            (ε₀ * (-1 : K) ^ q.val * y₀ (idx q)) *
              (N.submatrix q.succAbove (0 : Fin (r + 1)).succAbove).det = 0 := by
        have hεmul := congrArg (fun z => ε₀ * z) hexp.symm
        rw [mul_zero, Finset.mul_sum] at hεmul
        rw [← hεmul]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Fin.val_zero, add_zero, N, Matrix.of_apply, Fin.cases_zero]
        ring
      exact lt_irrefl 0 (hsum_zero ▸ hsum_pos)

/-! ### 4. Canonical all-ordered-field totally positive matrix atlas -/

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

private theorem det_interlacing_step_nonneg {K : Type*} [CommRing K]
    {k : ℕ} {β α : Fin k → ℕ}
    (hβ : StrictMono β) (hα : StrictMono α) :
    let R : Matrix (Fin k) (Fin k) K := Matrix.of fun s j => if β s < α j then 1 else 0
    R.det = 0 ∨ R.det = 1 := by
  intro R
  by_cases hdiag : ∀ s : Fin k, β s < α s
  · by_cases hinter : ∀ s : ℕ, (hs : s + 1 < k) → α ⟨s, by omega⟩ ≤ β ⟨s + 1, hs⟩
    · right
      rw [← Matrix.det_transpose]
      refine det_of_isUnitLowerTri ⟨fun j s hjs => ?_, fun s => ?_⟩
      · simp only [R, Matrix.transpose_apply, Matrix.of_apply]
        have hlt : j.val < s.val := hjs
        have hjs1 : j.val + 1 < k := by have := s.isLt; omega
        have h1 : α j ≤ β ⟨j.val + 1, hjs1⟩ := hinter j.val hjs1
        have h2 : β ⟨j.val + 1, hjs1⟩ ≤ β s := hβ.monotone (Fin.mk_le_mk.mpr (by omega))
        have hnot : ¬ (β s < α j) := not_lt_of_ge (le_trans h1 h2)
        simp [hnot]
      · simp [R, hdiag s]
    · left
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
      have hr01 : r₀ ≠ r₁ := by intro h; have := congrArg Fin.val h; dsimp [r₀, r₁] at this; omega
      have hrows : R r₀ = R r₁ := by
        funext j
        simp only [R, Matrix.of_apply]
        by_cases hj : s₀ ≤ j.val
        · have hα_le : α r₀ ≤ α j := hα.monotone (Fin.mk_le_mk.mpr hj)
          have h1 : β r₁ < α j := lt_of_lt_of_le hviol hα_le
          have h0 : β r₀ < α j := lt_trans (hβ (Fin.mk_lt_mk.mpr (by omega))) h1
          simp [h0, h1]
        · have hs0_pos : 0 < s₀ := by omega
          have hprev := hmin (s₀ - 1) (by omega) (by omega)
          have hα_le : α j ≤ α ⟨s₀ - 1, by omega⟩ := hα.monotone (Fin.mk_le_mk.mpr (by omega))
          have hr0_eq : (⟨s₀ - 1 + 1, by omega⟩ : Fin k) = r₀ := by ext; dsimp [r₀]; omega
          rw [hr0_eq] at hprev
          have hle0 : α j ≤ β r₀ := le_trans hα_le hprev
          have hle1 : α j ≤ β r₁ := le_trans hle0 (le_of_lt (hβ (Fin.mk_lt_mk.mpr (by omega))))
          simp [not_lt_of_ge hle0, not_lt_of_ge hle1]
      exact Matrix.det_zero_of_row_eq hr01 hrows
  · left
    push Not at hdiag
    rcases hdiag with ⟨s, hs⟩
    let e : Fin s.val ⊕ Fin (k - s.val) ≃ Fin k :=
      finSumFinEquiv.trans (finCongr (by have := s.isLt; omega))
    rw [← Matrix.det_submatrix_equiv_self e R]
    set B := R.submatrix e e
    have hB21 : Matrix.toBlocks₂₁ B = 0 := by
      ext a b
      simp only [Matrix.toBlocks₂₁, B, Matrix.submatrix_apply, Matrix.of_apply, Matrix.zero_apply,
        R, e, Equiv.trans_apply, finCongr_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right]
      have hcast_eq : s.val + (k - s.val) = k := by have := s.isLt; omega
      have h1 : α (Fin.cast hcast_eq (Fin.castAdd (k - s.val) b)) ≤ α s :=
        hα.monotone (Fin.le_def.mpr (by simp [Nat.le_of_lt b.isLt]))
      have h2 : β s ≤ β (Fin.cast hcast_eq (Fin.natAdd s.val a)) :=
        hβ.monotone (Fin.le_def.mpr (by simp))
      have hnot : ¬ (β (Fin.cast hcast_eq (Fin.natAdd s.val a)) <
          α (Fin.cast hcast_eq (Fin.castAdd (k - s.val) b))) :=
        not_lt_of_ge (le_trans (le_trans h1 hs) h2)
      simp [hnot]
    have hB22 : (Matrix.toBlocks₂₂ B).det = 0 := by
      have hkpos : 0 < k - s.val := by have := s.isLt; omega
      rw [Matrix.det_eq_zero_of_column_eq_zero (⟨0, hkpos⟩ : Fin (k - s.val))]
      intro a
      simp only [Matrix.toBlocks₂₂, B, Matrix.submatrix_apply, Matrix.of_apply, R, e,
        Equiv.trans_apply, finCongr_apply, finSumFinEquiv_apply_right]
      have hcast_eq : s.val + (k - s.val) = k := by have := s.isLt; omega
      have hcol : Fin.cast hcast_eq (Fin.natAdd s.val (⟨0, hkpos⟩ : Fin (k - s.val))) = s := by
        ext; simp
      have hrow : β s ≤ β (Fin.cast hcast_eq (Fin.natAdd s.val a)) :=
        hβ.monotone (Fin.le_def.mpr (by simp))
      rw [hcol]
      simp [not_lt_of_ge (le_trans hs hrow)]
    rw [← Matrix.fromBlocks_toBlocks B, hB21, Matrix.det_fromBlocks_zero₂₁, hB22, mul_zero]

private theorem det_alternantMatrix_pos_aux {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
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
    let α' : Fin (k + 2) → ℕ := fun j => α j - α 0
    have hα'_zero : α' 0 = 0 := Nat.sub_self _
    have hα'_mono : StrictMono α' := by
      intro a b hab
      have h0a : α 0 ≤ α a := hα.monotone (Fin.zero_le a)
      have hab' : α a < α b := hα hab
      dsimp [α']; omega
    have hfactor0 : alternantMatrix x α =
        Matrix.diagonal (fun i => x i ^ α 0) * alternantMatrix x α' := by
      ext i j
      simp only [Matrix.diagonal_mul, alternantMatrix, Matrix.of_apply, ← pow_add]
      have h0j : α 0 ≤ α j := hα.monotone (Fin.zero_le j)
      congr 1
      dsimp [α']; omega
    rw [hfactor0, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_pos (Finset.prod_pos fun i _ => pow_pos (hxpos i) _) ?_
    let E : Matrix (Fin (k + 2)) (Fin (k + 2)) K :=
      Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0
    have hE_tri : IsUnitLowerTri E := by
      refine ⟨fun i j hij => ?_, fun i => by simp [E]⟩
      have hne : i ≠ j := ne_of_lt hij
      have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
      simp [E, hne, hj0]
    have hEdet : E.det = 1 := det_of_isUnitLowerTri hE_tri
    have hEA_eq : (alternantMatrix x α').det = (E * alternantMatrix x α').det := by
      rw [Matrix.det_mul, hEdet, one_mul]
    rw [hEA_eq]
    have hEA_zero : ∀ j : Fin (k + 2), (E * alternantMatrix x α') 0 j = x 0 ^ α' j := by
      intro j
      rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (k + 2))]
      · simp [E, alternantMatrix]
      · intro r _ hr; simp [E, hr.symm, hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hEA_succ : ∀ (i : Fin (k + 1)) (j : Fin (k + 2)),
        (E * alternantMatrix x α') i.succ j = x i.succ ^ α' j - x 0 ^ α' j := by
      intro i j
      rw [Matrix.mul_apply]
      have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
      rw [← Finset.sum_subset (Finset.subset_univ ({i.succ, 0} : Finset (Fin (k + 2))))]
      · rw [Finset.sum_pair hne]
        simp only [E, Matrix.of_apply, ↓reduceIte, one_mul, hne, neg_mul, alternantMatrix]
        ring
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have hne1 : i.succ ≠ r := fun h => hr.left h.symm
        simp [E, hne1, hr.right]
    rw [Matrix.det_succ_column (E * alternantMatrix x α') 0]
    rw [Finset.sum_eq_single (0 : Fin (k + 2))]
    · simp only [Fin.val_zero, add_zero, pow_zero, one_mul, hEA_zero 0, hα'_zero]
      let B : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
        (E * alternantMatrix x α').submatrix (0 : Fin (k + 2)).succAbove
          (0 : Fin (k + 2)).succAbove
      change 0 < B.det
      let N : ℕ := α' (Fin.last (k + 1))
      have hα'_pos : ∀ j : Fin (k + 1), 0 < α' j.succ := fun j =>
        hα'_zero ▸ hα'_mono (Fin.succ_pos j)
      have hα'_le : ∀ j : Fin (k + 1), α' j.succ ≤ N := fun j =>
        hα'_mono.monotone (Fin.le_last j.succ)
      let P : Matrix (Fin (k + 1)) (Fin N) K := Matrix.of fun i β => x i.succ ^ β.val
      let Q : Matrix (Fin N) (Fin (k + 1)) K :=
        Matrix.of fun β j => if β.val < α' j.succ then x 0 ^ (α' j.succ - 1 - β.val) else 0
      have hB_eq : B = Matrix.diagonal (fun i : Fin (k + 1) => x i.succ - x 0) * (P * Q) := by
        ext i j
        rw [Matrix.diagonal_mul]
        simp only [B, Matrix.submatrix_apply, Fin.succAbove_zero, hEA_succ, Matrix.mul_apply,
          P, Q, Matrix.of_apply]
        have hsum :
            ∑ β : Fin N, x i.succ ^ β.val *
              (if β.val < α' j.succ then x 0 ^ (α' j.succ - 1 - β.val) else 0) =
            ∑ β ∈ Finset.range (α' j.succ), x i.succ ^ β * x 0 ^ (α' j.succ - 1 - β) := by
          rw [← Finset.sum_subset (Finset.subset_univ
            ((Finset.univ : Finset (Fin N)).filter fun β => β.val < α' j.succ))]
          · refine Finset.sum_bij (fun β _ => β.val) ?_ ?_ ?_ ?_
            · intro β hβ
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hβ).right
            · intro β₁ _ β₂ _ h; exact Fin.ext h
            · intro b hb
              have hblt : b < α' j.succ := Finset.mem_range.mp hb
              have hleN := hα'_le j
              exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblt⟩, rfl⟩
            · intro β hβ
              have hlt := (Finset.mem_filter.mp hβ).right
              simp [hlt]
          · intro β _ hβ
            have hnot : ¬ (β.val < α' j.succ) := by
              simpa [Finset.mem_filter] using hβ
            simp [hnot]
        rw [hsum, mul_comm, geom_sum₂_mul]
      rw [hB_eq, Matrix.det_mul, Matrix.det_diagonal]
      refine mul_pos (Finset.prod_pos fun i _ => sub_pos.mpr (hx (Fin.succ_pos i))) ?_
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
        exact det_alternantMatrix_pos_aux (fun i => hxpos i.succ)
          (fun _ _ h => hx (Fin.succ_lt_succ_iff.mpr h))
          (fun _ _ h => eS.strictMono h)
      have hQ_factor : ∀ (S : Finset (Fin N)) (hScard : S.card = k + 1),
          let eS := S.orderEmbOfFin hScard
          let R : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
            Matrix.of fun s j => if (eS s).val < α' j.succ then 1 else 0
          orderedMinor Q S Finset.univ (hScard.trans (Fintype.card_fin _).symm) =
            (∏ s : Fin (k + 1), (x 0 ^ (eS s).val)⁻¹) * R.det *
              (∏ j : Fin (k + 1), x 0 ^ (α' j.succ - 1)) := by
        intro S hScard eS R
        have hEq : orderedMinor Q S Finset.univ (hScard.trans (Fintype.card_fin _).symm) =
            (Q.submatrix eS id).det :=
          orderedMinor_eq_det_of_strictMono Q S Finset.univ _ hScard
            (fun a => Finset.orderEmbOfFin_mem S hScard a) eS.strictMono
            (fun _ => Finset.mem_univ _) strictMono_id
        rw [hEq]
        have hmat : Q.submatrix eS id =
            Matrix.diagonal (fun s : Fin (k + 1) => (x 0 ^ (eS s).val)⁻¹) * R *
              Matrix.diagonal (fun j : Fin (k + 1) => x 0 ^ (α' j.succ - 1)) := by
          ext s j
          simp only [Matrix.submatrix_apply, id_eq, Matrix.diagonal_mul, Matrix.mul_diagonal,
            Q, R, Matrix.of_apply]
          by_cases hlt : (eS s).val < α' j.succ
          · simp only [hlt, ↓reduceIte, mul_one]
            have hx0 : x 0 ≠ 0 := ne_of_gt (hxpos 0)
            have hexp : (eS s).val + (α' j.succ - 1 - (eS s).val) = α' j.succ - 1 := by omega
            have hpow : (x 0 ^ (eS s).val)⁻¹ * x 0 ^ (α' j.succ - 1) =
                x 0 ^ (α' j.succ - 1 - (eS s).val) := by
              conv_lhs => rw [← hexp]
              rw [pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx0), one_mul]
            exact hpow.symm
          · simp [hlt]
        rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      have hQ_nn : ∀ (S : Finset (Fin N)) (hS : (Finset.univ : Finset (Fin (k + 1))).card = S.card),
          0 ≤ orderedMinor Q S Finset.univ (hS.symm.trans rfl) := by
        intro S hS
        have hScard : S.card = k + 1 := by simpa [Fintype.card_fin] using hS.symm
        have hf := hQ_factor S hScard
        dsimp only at hf
        rw [orderedMinor_congr Q rfl rfl (hS.symm.trans rfl)
          (hScard.trans (Fintype.card_fin _).symm), hf]
        have hR := det_interlacing_step_nonneg (K := K)
          (fun _ _ h => (S.orderEmbOfFin hScard).strictMono h)
          (fun _ _ h => hα'_mono (Fin.succ_lt_succ_iff.mpr h))
        have hRnn : 0 ≤ (Matrix.of fun s j : Fin (k + 1) =>
            if (S.orderEmbOfFin hScard s).val < α' j.succ then (1 : K) else 0).det := by
          rcases hR with h0 | h1
          · rw [h0]
          · rw [h1]; exact zero_le_one
        exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ =>
          inv_nonneg.mpr (le_of_lt (pow_pos (hxpos 0) _))) hRnn)
          (Finset.prod_nonneg fun _ _ => le_of_lt (pow_pos (hxpos 0) _))
      let f₀ : Fin (k + 1) → Fin N := fun j =>
        ⟨α' j.succ - 1, by have h1 := hα'_pos j; have h2 := hα'_le j; omega⟩
      have hf₀_mono : StrictMono f₀ := by
        intro a b hab
        have h1 := hα'_pos a
        have h2 := hα'_mono (Fin.succ_lt_succ_iff.mpr hab)
        exact Fin.mk_lt_mk.mpr (by omega)
      let S₀ : Finset (Fin N) := Finset.univ.image f₀
      have hS0_card : S₀.card = k + 1 := by
        rw [Finset.card_image_of_injective _ hf₀_mono.injective, Finset.card_univ, Fintype.card_fin]
      have hS0_emb : S₀.orderEmbOfFin hS0_card = OrderEmbedding.ofStrictMono f₀ hf₀_mono := by
        have h := Finset.orderEmbOfFin_unique hS0_card
          (fun a => Finset.mem_image_of_mem f₀ (Finset.mem_univ a)) hf₀_mono
        ext a
        change (S₀.orderEmbOfFin hS0_card a).val = (f₀ a).val
        exact congrArg Fin.val (congrFun h a).symm
      have hQ0_pos :
          0 < orderedMinor Q S₀ Finset.univ ((by simpa [Fintype.card_fin] using hS0_card.symm :
            (Finset.univ : Finset (Fin (k + 1))).card = S₀.card).symm.trans rfl) := by
        have hf := hQ_factor S₀ hS0_card
        dsimp only at hf
        rw [orderedMinor_congr Q rfl rfl _ (hS0_card.trans (Fintype.card_fin _).symm), hf]
        have hR1 : (Matrix.of fun s j : Fin (k + 1) =>
            if (S₀.orderEmbOfFin hS0_card s).val < α' j.succ then (1 : K) else 0).det = 1 := by
          rw [← Matrix.det_transpose]
          refine det_of_isUnitLowerTri ⟨fun j s hjs => ?_, fun s => ?_⟩
          · simp only [Matrix.transpose_apply, Matrix.of_apply, hS0_emb,
              OrderEmbedding.coe_ofStrictMono, f₀]
            have h1 := hα'_mono (Fin.succ_lt_succ_iff.mpr hjs)
            have hnot : ¬ (α' s.succ - 1 < α' j.succ) := by omega
            simp [hnot]
          · simp only [Matrix.transpose_apply, Matrix.of_apply, hS0_emb,
              OrderEmbedding.coe_ofStrictMono, f₀]
            have h1 := hα'_pos s
            have hlt : α' s.succ - 1 < α' s.succ := by omega
            simp [hlt]
        rw [hR1]
        exact mul_pos (mul_pos (Finset.prod_pos fun _ _ => inv_pos.mpr (pow_pos (hxpos 0) _))
          zero_lt_one) (Finset.prod_pos fun _ _ => pow_pos (hxpos 0) _)
      have hIS0 : (Finset.univ : Finset (Fin (k + 1))).card = S₀.card := by
        simpa [Fintype.card_fin] using hS0_card.symm
      have hle := single_le_orderedMinor_mul P Q Finset.univ Finset.univ rfl S₀ hIS0
        (fun S hS => mul_nonneg (le_of_lt (hP_pos S hS)) (hQ_nn S hS))
      exact lt_of_lt_of_le (mul_pos (hP_pos S₀ hIS0) hQ0_pos) hle
    · intro i _ hi
      obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
      rw [hEA_succ i' 0, hα'_zero, pow_zero, pow_zero, sub_self, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Strict positivity of square generalized `ℕ`-exponent alternant determinants. -/
theorem det_alternantMatrix_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} {x : Fin n → K} {α : Fin n → ℕ}
    (hxpos : ∀ i, 0 < x i) (hx : StrictMono x) (hα : StrictMono α) :
    0 < (alternantMatrix x α).det :=
  det_alternantMatrix_pos_aux hxpos hx hα

/-- Total positivity of rectangular generalized `ℕ`-exponent alternant matrices. -/
theorem isTotallyPositive_alternantMatrix {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m n : ℕ} {x : Fin m → K} {α : Fin n → ℕ}
    (hxpos : ∀ i, 0 < x i) (hx : StrictMono x) (hα : StrictMono α) :
    IsTotallyPositive (alternantMatrix x α) := by
  intro I J hIJ _
  unfold orderedMinor
  have hsub : (alternantMatrix x α).submatrix (I.orderEmbOfFin rfl)
      (J.orderEmbOfFin hIJ.symm) =
      alternantMatrix (x ∘ I.orderEmbOfFin rfl) (α ∘ J.orderEmbOfFin hIJ.symm) := rfl
  rw [hsub]
  exact det_alternantMatrix_pos_aux (fun a => hxpos _)
    (fun _ _ h => hx ((I.orderEmbOfFin rfl).strictMono h))
    (fun _ _ h => hα ((J.orderEmbOfFin hIJ.symm).strictMono h))

/-- Strict Vandermonde total positivity for strictly increasing positive nodes. -/
theorem isTotallyPositive_vandermonde {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} {x : Fin n → K}
    (hxpos : ∀ i, 0 < x i) (hx : StrictMono x) :
    IsTotallyPositive (Matrix.vandermonde x) := by
  have heq : Matrix.vandermonde x = alternantMatrix x Fin.val := by
    ext i j; simp [Matrix.vandermonde, alternantMatrix]
  rw [heq]
  exact isTotallyPositive_alternantMatrix hxpos hx Fin.val_strictMono

private theorem det_cauchy_tp {K : Type*} [Field K] {d : ℕ} (x y : Fin d → K)
    (hxy : ∀ r s, x r + y s ≠ 0) :
    Matrix.det (Matrix.of fun r s : Fin d => (x r + y s)⁻¹) =
      (∏ r : Fin d, ∏ r' ∈ Finset.univ.filter (r < ·), (x r' - x r)) *
      (∏ s : Fin d, ∏ s' ∈ Finset.univ.filter (s < ·), (y s' - y s)) /
      ∏ r : Fin d, ∏ s : Fin d, (x r + y s) := by
  induction d with
  | zero => simp only [det_isEmpty, univ_eq_empty, prod_empty, mul_one, div_one]
  | succ d ih =>
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) K := Matrix.of fun r s => (x r + y s)⁻¹
    let L : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
      Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0
    let U : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
      Matrix.of fun i j =>
        if i = j then 1 else if i = 0 then -((x 0 + y 0) * (x 0 + y j)⁻¹) else 0
    have hL_tri : L.IsLowerTriangular := fun i j hij => by
      have hne : i ≠ j := ne_of_lt hij
      have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
      simp only [L, of_apply, hne, hj0, ↓reduceIte]
    have hL_det : L.det = 1 := by
      rw [det_of_isLowerTriangular L hL_tri]
      simp only [L, of_apply, ↓reduceIte, prod_const_one]
    have hU_tri : U.IsUpperTriangular := fun i j hij => by
      have hne : i ≠ j := ne_of_gt hij
      have hi0 : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hij)
      simp only [U, of_apply, hne, hi0, ↓reduceIte]
    have hU_det : U.det = 1 := by
      rw [det_of_isUpperTriangular hU_tri]
      simp only [U, of_apply, ↓reduceIte, prod_const_one]
    have hLM0 (s : Fin (d + 1)) : (L * M) 0 s = (x 0 + y s)⁻¹ := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [L, M, of_apply, ↓reduceIte, one_mul, Fin.succ_ne_zero]
      have h0 : ∑ k : Fin d, (if (0 : Fin (d + 1)) = k.succ then (1 : K) else 0) *
          (x k.succ + y s)⁻¹ = 0 :=
        sum_eq_zero fun k _ => by simp only [(Fin.succ_ne_zero k).symm, ↓reduceIte, zero_mul]
      rw [h0, add_zero]
    have hLMs (r : Fin d) (s : Fin (d + 1)) :
        (L * M) r.succ s = (x r.succ + y s)⁻¹ - (x 0 + y s)⁻¹ := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have htail : ∑ k : Fin d, L r.succ k.succ * M k.succ s = (x r.succ + y s)⁻¹ := by
        rw [sum_eq_single r]
        · simp only [L, M, of_apply, ↓reduceIte, one_mul]
        · intro k _ hkr
          simp only [L, of_apply, Fin.succ_inj, hkr.symm, Fin.succ_ne_zero, ↓reduceIte, zero_mul]
        · intro hr; exact absurd (mem_univ r) hr
      rw [htail]
      simp only [L, M, of_apply, Fin.succ_ne_zero, ↓reduceIte]
      ring
    have hA00 : (L * M * U) 0 0 = (x 0 + y 0)⁻¹ := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ, hLM0]
      simp only [U, of_apply, Fin.succ_ne_zero, ↓reduceIte, mul_one, mul_zero, sum_const_zero,
        add_zero]
    have hLMU_succ (i : Fin (d + 1)) (s : Fin d) :
        (L * M * U) i s.succ =
          -(L * M) i 0 * ((x 0 + y 0) * (x 0 + y s.succ)⁻¹) + (L * M) i s.succ := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have htail : ∑ k : Fin d, (L * M) i k.succ * U k.succ s.succ = (L * M) i s.succ := by
        rw [sum_eq_single s]
        · simp only [U, of_apply, ↓reduceIte, mul_one]
        · intro k _ hks
          simp only [U, of_apply, Fin.succ_inj, hks, Fin.succ_ne_zero, ↓reduceIte, mul_zero]
        · intro hs; exact absurd (mem_univ s) hs
      rw [htail]
      simp only [U, of_apply, (Fin.succ_ne_zero s).symm, ↓reduceIte]
      ring
    have hA0s (s : Fin d) : (L * M * U) 0 s.succ = 0 := by
      rw [hLMU_succ, hLM0, hLM0]
      have h00 := hxy 0 0
      have h0s := hxy 0 s.succ
      field_simp
      ring
    have hAss (r s : Fin d) : (L * M * U) r.succ s.succ =
        ((x r.succ - x 0) / (x r.succ + y 0)) * ((y s.succ - y 0) / (x 0 + y s.succ)) *
          (x r.succ + y s.succ)⁻¹ := by
      rw [hLMU_succ, hLMs r 0, hLMs r s.succ]
      have h00 := hxy 0 0
      have h0s := hxy 0 s.succ
      have hr0 := hxy r.succ 0
      have hrs := hxy r.succ s.succ
      field_simp
      ring
    have hdet_eq : M.det = (x 0 + y 0)⁻¹ * ((L * M * U).submatrix Fin.succ Fin.succ).det := by
      have h1 : M.det = (L * M * U).det := by
        rw [det_mul, det_mul, hL_det, hU_det, one_mul, mul_one]
      rw [h1, det_succ_row_zero, Fin.sum_univ_succ]
      have htail : ∑ s : Fin d, (-1 : K) ^ (s.succ : ℕ) * (L * M * U) 0 s.succ *
          ((L * M * U).submatrix Fin.succ s.succ.succAbove).det = 0 :=
        sum_eq_zero fun s _ => by rw [hA0s s, mul_zero, zero_mul]
      rw [htail, add_zero, hA00, Fin.val_zero, pow_zero, one_mul]
      rfl
    let α : Fin d → K := fun r => (x r.succ - x 0) / (x r.succ + y 0)
    let β : Fin d → K := fun s => (y s.succ - y 0) / (x 0 + y s.succ)
    let M' : Matrix (Fin d) (Fin d) K := Matrix.of fun r s => (x r.succ + y s.succ)⁻¹
    have hsub : (L * M * U).submatrix Fin.succ Fin.succ = diagonal α * M' * diagonal β := by
      ext r s
      simp only [submatrix_apply, diagonal_mul, mul_diagonal, α, β, M', of_apply, hAss r s]
      ring
    rw [hdet_eq, hsub, det_mul, det_mul, det_diagonal, det_diagonal,
      ih (fun r => x r.succ) (fun s => y s.succ) (fun r s => hxy r.succ s.succ)]
    have hprod_split (f : Fin (d + 1) → K) :
        ∏ r : Fin (d + 1), ∏ r' ∈ univ.filter (r < ·), (f r' - f r) =
          (∏ r' : Fin d, (f r'.succ - f 0)) *
            ∏ r : Fin d, ∏ r' ∈ univ.filter (r < ·), (f r'.succ - f r.succ) := by
      rw [Fin.prod_univ_succ]
      congr 1
      · symm
        refine prod_bij (fun r' _ => r'.succ)
          (fun r' _ => mem_filter.mpr ⟨mem_univ _, Fin.succ_pos r'⟩)
          (fun _ _ _ _ h => Fin.succ_injective _ h)
          (fun r' hr' => ?_) (fun _ _ => rfl)
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (mem_filter.mp hr').2)
        exact ⟨k, mem_univ k, rfl⟩
      · refine prod_congr rfl fun r _ => ?_
        symm
        refine prod_bij (fun r' _ => r'.succ)
          (fun r' hr' =>
            mem_filter.mpr ⟨mem_univ _, Fin.succ_lt_succ_iff.mpr (mem_filter.mp hr').2⟩)
          (fun _ _ _ _ h => Fin.succ_injective _ h)
          (fun r' hr' => ?_) (fun _ _ => rfl)
        have hlt : r.succ < r' := (mem_filter.mp hr').2
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr
          (ne_of_gt (lt_of_le_of_lt (Fin.zero_le r.succ) hlt))
        exact ⟨k, mem_filter.mpr ⟨mem_univ k, Fin.succ_lt_succ_iff.mp hlt⟩, rfl⟩
    have hprod_xy : ∏ r : Fin (d + 1), ∏ s : Fin (d + 1), (x r + y s) =
        (x 0 + y 0) * (∏ s : Fin d, (x 0 + y s.succ)) * (∏ r : Fin d, (x r.succ + y 0)) *
          ∏ r : Fin d, ∏ s : Fin d, (x r.succ + y s.succ) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have hinner : ∏ r : Fin d, ∏ s : Fin (d + 1), (x r.succ + y s) =
          (∏ r : Fin d, (x r.succ + y 0)) * ∏ r : Fin d, ∏ s : Fin d, (x r.succ + y s.succ) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun r _ => Fin.prod_univ_succ _
      rw [hinner]
      ring
    rw [hprod_split x, hprod_split y, hprod_xy]
    simp only [α, β, prod_div_distrib]
    have hd00 : x 0 + y 0 ≠ 0 := hxy 0 0
    have hdx : ∏ r : Fin d, (x r.succ + y 0) ≠ 0 := prod_ne_zero_iff.mpr fun r _ => hxy r.succ 0
    have hdy : ∏ s : Fin d, (x 0 + y s.succ) ≠ 0 := prod_ne_zero_iff.mpr fun s _ => hxy 0 s.succ
    have hdxy : ∏ r : Fin d, ∏ s : Fin d, (x r.succ + y s.succ) ≠ 0 :=
      prod_ne_zero_iff.mpr fun r _ => prod_ne_zero_iff.mpr fun s _ => hxy r.succ s.succ
    field_simp


/-- **Cauchy's double-alternant determinant formula** over any field `K`, derived from
`Matrix.det_cauchy` (`CslibFrontier.Foundations.Data.Matrix.TotallyRegular`). -/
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
  rw [ordCauchyMatrix, det_cauchy_tp x y hxy, div_mul_cancel₀ _ hden, hprod x, hprod y]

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

private theorem det_shiftedPascal {R : Type*} [CommRing R] :
    ∀ (k b : ℕ),
      (Matrix.of fun (i j : Fin k) => ((b + i.val + j.val).choose i.val : R)).det = 1
  | 0, _ => Matrix.det_isEmpty
  | k + 1, b => by
    set M : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
      Matrix.of fun i j => ((b + i.val + j.val).choose i.val : R)
    let U : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
      (lowerBidiagInv (fun _ : Fin k => (1 : R))).transpose
    have hUdet : U.det = 1 := by
      rw [Matrix.det_transpose]
      exact det_of_isUnitLowerTri (isUnitLowerTri_lowerBidiagInv _)
    have hMU : M.det = (M * U).det := by rw [Matrix.det_mul, hUdet, mul_one]
    have hMU_row0 : ∀ j : Fin (k + 1), (M * U) 0 j = if j = 0 then 1 else 0 := by
      intro j
      rw [← Matrix.transpose_apply (M * U), Matrix.transpose_mul, Matrix.transpose_transpose]
      refine Fin.cases ?_ (fun j' => ?_) j
      · rw [lowerBidiagInv_mul_apply_zero]
        simp [M]
      · rw [lowerBidiagInv_mul_apply_succ]
        simp [M]
    have hMU_succ : ∀ (i j : Fin k),
        (M * U) i.succ j.succ = (((b + 1) + i.val + j.val).choose i.val : R) := by
      intro i j
      rw [← Matrix.transpose_apply (M * U), Matrix.transpose_mul, Matrix.transpose_transpose,
        lowerBidiagInv_mul_apply_succ]
      simp only [M, Matrix.transpose_apply, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc,
        one_mul]
      have h1 : b + (i.val + 1) + (j.val + 1) = (b + i.val + j.val + 1) + 1 := by omega
      have h2 : b + (i.val + 1) + j.val = b + i.val + j.val + 1 := by omega
      have h3 : (b + 1) + i.val + j.val = b + i.val + j.val + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ]
      push_cast
      ring
    rw [hMU, Matrix.det_succ_row_zero (M * U), Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, hMU_row0 0, ↓reduceIte]
      have hsub : (M * U).submatrix Fin.succ (0 : Fin (k + 1)).succAbove =
          Matrix.of fun (i j : Fin k) => (((b + 1) + i.val + j.val).choose i.val : R) := by
        ext i j
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hMU_succ, Matrix.of_apply]
      rw [hsub]
      exact det_shiftedPascal k (b + 1)
    · intro j _ hj; simp [hMU_row0 j, hj]
    · intro h; exact absurd (Finset.mem_univ _) h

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
      congr 2; omega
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

end Cslib.LinearAlgebra.TotalPositivity
