/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.HermiteNormalFormPIDModulesAndJordanChevalley
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyBinet
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Smith Normal Form, Frobenius Rational Canonical Form, Gerstenhaber, and Schur–Jacobson

Purely algebraic formalization (without `Real`, `Complex`, or algebraic geometry) of three linked
pillars of canonical matrix theory:

1. **H. J. S. Smith's (1861) normal form** over every principal ideal domain `R` (reusing
   `smith_normal_form_pid` and `smithDiagMatrix` from
   `CslibFrontier.Foundations.LinearAlgebra.HermiteNormalFormPIDModulesAndJordanChevalley`),
   determinantal-divisor ideal identity (via `Matrix.det_mul_eq_sum_powersetCard` from
   `CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyBinet`) and associate uniqueness, linear
   Diophantine solvability (`iff`), primitive column extension to `GL_n(R)` and `SL_n(R)`, and
   exact `ℤ`-lattice cokernel cardinality.
2. **G. Frobenius's (1878/1879) rational canonical form** over every field `F`, similarity
   (`IsConj`) classification `iff`, Noether–Deuring field-extension similarity descent (`iff`),
   exact centralizer dimension formula for `Subalgebra.centralizer F {A}`, and nonderogatory
   characterization (`iff`, valid for all `n : ℕ` including `n = 0`).
3. **M. Gerstenhaber's (1961) two-commuting-matrices theorem** (`dim F[A, B] ≤ n`, via A. R.
   Wadsworth's 1990 Frobenius–Cayley–Hamilton spanning family) and **I. Schur (1905) / N.
   Jacobson's (1944) sharp commutative subalgebra theorem** (`dim 𝒜 ≤ ⌊n² / 4⌋ + 1`, via W. H.
   Gustafson's 1976 Nakayama injection) over every field `F` (including finite fields and
   characteristic `2`), together with exact attainment on `schurExtremalSubalgebra F n` and a
   `4`-matrix `4 × 4` witness of dimension `5 > 4`.

For comparison with related modules:
`CslibFrontier/Foundations/LinearAlgebra/HermiteNormalFormPIDModulesAndJordanChevalley` proves
non-Euclidean PID Smith diagonalization (`smith_normal_form_pid`), Hermite normal form, PID module
structure, Jordan canonical form, and Jordan–Chevalley decomposition;
`CslibFrontier/Foundations/LinearAlgebra/Matrix/CauchyBinet` proves Cauchy–Binet via exterior
powers; `.../IntegerSolution` treats bounded integer linear systems; `Mathlib.Algebra.Module.PID`
develops module structure theory over PIDs; and `Mathlib.LinearAlgebra.FreeModule.PID` gives
abstract basis-level submodule Smith normal form (`Submodule.smithNormalForm`). Building on
`smith_normal_form_pid`, `smithDiagMatrix`, `matrixListBlockDiag`, and
`Matrix.det_mul_eq_sum_powersetCard`, this module develops full-length Smith determinantal-divisor
ideals, associate uniqueness, Diophantine solvability `iff`, `GL_n`/`SL_n` column completion,
Frobenius rational canonical form, centralizer dimensions, Gerstenhaber's theorem, and
Schur–Jacobson's sharp bound.

## Main definitions

* `subminorDet`, `detDivisorIdeal`: order-embedded `k × k` minor determinants and `k`-th
  determinantal-divisor ideal.
* `companionMat`, `companionBlockDiag`: Frobenius companion matrices and their block-diagonal
  direct sums (via `matrixListBlockDiag`).
* `IsRCFList`, `invariantFactors`: rational canonical form invariant-factor predicate (via `IsConj`)
  and canonical invariant-factor list.
* `schurExtremalSubalgebra` (with `@[simp]` carrier spec `mem_schurExtremalSubalgebra_iff`):
  explicit commutative `F`-subalgebra attaining `⌊n² / 4⌋ + 1`.

## Main results

* `exists_smithNormalForm`, `detDivisorIdeal_eq_span_prod`, `smithNormalForm_associated_unique`:
  full-length Smith normal form over any PID (`IsPrincipalIdealRing`), determinantal-divisor ideal
  identity, and uniqueness up to associates.
* `exists_mulVec_eq_iff_dvd`, `span_range_eq_top_iff_exists_gl_col`,
  `span_range_eq_top_iff_exists_sl_col`, `natCard_int_quotient_colSpan`: Diophantine solvability,
  unimodular column completion in `GL_n` and `SL_n` over any PID, and `ℤ`-lattice cokernel order.
* `charpoly_and_minpoly_companionMat`, `existsUnique_rcfList`, `invariantFactors_spec`,
  `isConj_iff_invariantFactors_eq`, `isConj_map_iff`: Frobenius RCF existence and uniqueness,
  similarity classification, and field-extension similarity descent.
* `finrank_matrixCentralizer`, `minpoly_eq_charpoly_iff`: exact centralizer dimension formula and
  three-way nonderogatory characterization (for all `n : ℕ`).
* `gerstenhaber_commuting_finrank_le`: Gerstenhaber's bound `finrank F F[A, B] ≤ n` over arbitrary
  fields.
* `schur_jacobson_commutative_finrank_le`, `schurExtremalSubalgebra_comm_and_finrank`,
  `exists_four_commuting_matrices_finrank_five`: Schur–Jacobson's sharp `⌊n² / 4⌋ + 1` bound across
  all characteristics, exact attainment, and a four-generator `4 × 4` counterexample to the
  `n`-bound.

## References

* H. J. S. Smith, *On systems of linear indeterminate equations and congruences*, Philos. Trans.
  Roy. Soc. London 151 (1861), 293–326.
* G. Frobenius, *Ueber lineare Substitutionen und bilineare Formen*, J. Reine Angew. Math. 84
  (1878), 1–63; *Theorie der linearen Formen mit ganzen Coefficienten*, J. Reine Angew. Math. 86
  (1879), 146–208.
* I. Schur, *Zur Theorie der vertauschbaren Matrizen*, J. Reine Angew. Math. 130 (1905), 66–76.
* N. Jacobson, *Schur's theorems on commutative matrices*, Bull. Amer. Math. Soc. 50 (1944),
  431–436.
* M. Gerstenhaber, *On dominance and varieties of commuting matrices*, Ann. of Math. (2) 73 (1961),
  324–348.
* W. H. Gustafson, *On maximal commutative algebras of linear transformations*, J. Algebra 42
  (1976), 557–563.
* A. R. Wadsworth, *The algebra generated by two commuting matrices*, Linear and Multilinear
  Algebra 27 (1990), 159–162.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Matrix.SmithFrobeniusGerstenhaber

open scoped BigOperators
open Cslib.LinearAlgebra.HermitePIDAndJordanChevalley
  (smithDiagMatrix smith_normal_form_pid matrixListBlockDiag)

universe u v

/-! ### 1. H. J. S. Smith's (1861) normal form, Cauchy–Binet uniqueness, & lattice consequences -/

private lemma smithDiagMatrix_min_apply {R : Type u} [Zero R] {m n : ℕ}
    (d : Fin (min m n) → R) (i : Fin m) (j : Fin n) :
    smithDiagMatrix m n (min m n) d i j =
      if h : i.val = j.val then d ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, h ▸ j.isLt⟩⟩ else 0 := by
  simp only [smithDiagMatrix]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.left h2
  · exact absurd ⟨h2, Nat.lt_min.mpr ⟨i.isLt, h2 ▸ j.isLt⟩⟩ h1
  · rfl

private lemma isUnit_det_mul {R : Type u} [CommRing R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsUnit A.det) (hB : IsUnit B.det) :
    IsUnit (A * B).det := by
  rw [Matrix.det_mul]
  exact hA.mul hB

private lemma exists_inv_of_isUnit_det {R : Type u} [CommRing R] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) R} (hP : IsUnit P.det) :
    ∃ P' : Matrix (Fin n) (Fin n) R, IsUnit P'.det ∧ P' * P = 1 ∧ P * P' = 1 := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det P).mpr hP
  refine ⟨(u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ),
    (Matrix.isUnit_iff_isUnit_det _).mp u⁻¹.isUnit, ?_, ?_⟩
  · rw [← hu]
    exact u.inv_mul
  · rw [← hu]
    exact u.mul_inv

private lemma det_permMatrix_isUnit {R : Type u} [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    IsUnit ((1 : Matrix (Fin n) (Fin n) R).submatrix σ id).det := by
  rw [Matrix.det_permute, Matrix.det_one, mul_one]
  exact ((Equiv.Perm.sign σ).map (Int.castRingHom R).toMonoidHom).isUnit

private lemma permMatrix_mul_apply {R : Type u} [CommRing R] {m n : ℕ}
    (σ : Equiv.Perm (Fin m)) (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    ((1 : Matrix (Fin m) (Fin m) R).submatrix σ id * A) i j = A (σ i) j := by
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single_of_mem (σ i) (Finset.mem_univ _)]
  · simp only [↓reduceIte, one_mul]
  · intro b _ hb
    simp only [Ne.symm hb, ↓reduceIte, zero_mul]

private lemma mul_permMatrix_apply {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (τ : Equiv.Perm (Fin n)) (i : Fin m) (j : Fin n) :
    (A * (1 : Matrix (Fin n) (Fin n) R).submatrix id τ) i j = A i (τ j) := by
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single_of_mem (τ j) (Finset.mem_univ _)]
  · simp only [↓reduceIte, mul_one]
  · intro b _ hb
    simp only [hb, ↓reduceIte, mul_zero]

private lemma det_permMatrix'_isUnit {R : Type u} [CommRing R] {n : ℕ}
    (τ : Equiv.Perm (Fin n)) :
    IsUnit ((1 : Matrix (Fin n) (Fin n) R).submatrix id τ).det := by
  rw [Matrix.det_permute', Matrix.det_one, mul_one]
  exact ((Equiv.Perm.sign τ).map (Int.castRingHom R).toMonoidHom).isUnit

/-- H. J. S. Smith's (1861) normal form existence over every principal ideal domain `R` (valid for
all `m, n : ℕ`, including `m = 0`, `n = 0`, rectangular, and rank-deficient matrices), in
full-length `Fin (min m n)` diagonal form (allowing trailing zeros) derived from
`smith_normal_form_pid`. -/
theorem exists_smithNormalForm {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    ∃ (P : Matrix (Fin m) (Fin m) R) (Q : Matrix (Fin n) (Fin n) R) (d : Fin (min m n) → R),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * A * Q = smithDiagMatrix m n (min m n) d ∧
      ∀ i j : Fin (min m n), i ≤ j → d i ∣ d j := by
  obtain ⟨r, d₀, ⟨hr, _, hdvd₀⟩, U, V, hUAV⟩ := smith_normal_form_pid A
  let d : Fin (min m n) → R := fun k => if hk : k.val < r then d₀ ⟨k.val, hk⟩ else 0
  refine ⟨U.val, V.val, d, (Matrix.isUnit_iff_isUnit_det _).mp U.isUnit,
    (Matrix.isUnit_iff_isUnit_det _).mp V.isUnit, ?_, ?_⟩
  · rw [hUAV]
    ext i j
    simp only [smithDiagMatrix, d]
    split_ifs <;> first | rfl | omega
  · intro i j hij
    simp only [d]
    split_ifs with hi hj hj
    · exact hdvd₀ ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · exact dvd_zero _
    · omega
    · exact dvd_refl 0

/-- Order-embedded `k × k` minor determinant of an `m × n` matrix. -/
@[expose] def subminorDet {R : Type u} [CommRing R] {m n k : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (f : Fin k ↪o Fin m) (g : Fin k ↪o Fin n) : R :=
  (A.submatrix f g).det

/-- `k`-th determinantal-divisor ideal generated by all `k × k` minors of `A`. -/
@[expose] noncomputable def detDivisorIdeal {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (k : ℕ) : Ideal R :=
  Ideal.span {x : R | ∃ (f : Fin k ↪o Fin m) (g : Fin k ↪o Fin n), x = subminorDet A f g}

private lemma detDivisorIdeal_transpose {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (k : ℕ) :
    detDivisorIdeal A.transpose k = detDivisorIdeal A k := by
  unfold detDivisorIdeal
  congr 1
  ext x
  constructor <;> rintro ⟨f, g, rfl⟩
  · refine ⟨g, f, ?_⟩
    unfold subminorDet
    rw [← Matrix.det_transpose]
    rfl
  · refine ⟨g, f, ?_⟩
    unfold subminorDet
    rw [← Matrix.det_transpose]
    rfl

private lemma detDivisorIdeal_mul_le_left {R : Type u} [CommRing R] {m p n : ℕ}
    (X : Matrix (Fin m) (Fin p) R) (Y : Matrix (Fin p) (Fin n) R) (k : ℕ) :
    detDivisorIdeal (X * Y) k ≤ detDivisorIdeal X k := by
  unfold detDivisorIdeal
  rw [Ideal.span_le]
  rintro _ ⟨f, g, rfl⟩
  rw [SetLike.mem_coe, subminorDet, Matrix.submatrix_mul X Y f id g Function.bijective_id,
    Matrix.det_mul_eq_sum_powersetCard]
  refine Ideal.sum_mem _ fun s _ => Ideal.mul_mem_right _ _ ?_
  exact Ideal.subset_span ⟨f, Set.powersetCard.ofFinEmbEquiv.symm s, rfl⟩

private lemma detDivisorIdeal_mul_le_right {R : Type u} [CommRing R] {m p n : ℕ}
    (X : Matrix (Fin m) (Fin p) R) (Y : Matrix (Fin p) (Fin n) R) (k : ℕ) :
    detDivisorIdeal (X * Y) k ≤ detDivisorIdeal Y k := by
  rw [← detDivisorIdeal_transpose (X * Y), Matrix.transpose_mul, ← detDivisorIdeal_transpose Y]
  exact detDivisorIdeal_mul_le_left Y.transpose X.transpose k

private lemma strictMono_fin_val_le {k m : ℕ} (f : Fin k ↪o Fin m) (r : Fin k) :
    r.val ≤ (f r).val := by
  rcases r with ⟨r, hr⟩
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    have hlt : (f ⟨r, Nat.lt_of_succ_lt hr⟩).val < (f ⟨r + 1, hr⟩).val :=
      f.strictMono (show (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin k) < ⟨r + 1, hr⟩ from Nat.lt_succ_self r)
    have hle : r ≤ (f ⟨r, Nat.lt_of_succ_lt hr⟩).val := ih (Nat.lt_of_succ_lt hr)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hle hlt)

private lemma perm_eq_one_of_strictMono {k : ℕ} (σ : Equiv.Perm (Fin k))
    (hσ : StrictMono σ) : σ = 1 := by
  ext r
  have h1 : r.val ≤ (σ r).val := strictMono_fin_val_le (OrderEmbedding.ofStrictMono σ hσ) r
  have hσinv : StrictMono σ.symm := by
    intro a b hab
    by_contra hle
    have hge : σ.symm b ≤ σ.symm a := not_lt.mp hle
    have hba : b ≤ a := by
      have := hσ.monotone hge
      simpa only [Equiv.apply_symm_apply] using this
    exact not_lt_of_ge hba hab
  have h2 : (σ r).val ≤ r.val := by
    have hle := strictMono_fin_val_le (OrderEmbedding.ofStrictMono σ.symm hσinv) (σ r)
    have hval : ((OrderEmbedding.ofStrictMono σ.symm hσinv) (σ r)).val = r.val := by
      change (σ.symm (σ r)).val = r.val
      rw [Equiv.symm_apply_apply]
    omega
  exact le_antisymm h2 h1

/-- Cauchy–Binet determinantal-divisor ideal identity: for every `k ≤ min m n` (including `k = 0`,
where `Ideal.span {1} = ⊤`), `detDivisorIdeal A k` equals the principal ideal generated by
`d 0 * d 1 * ⋯ * d (k - 1)`. -/
theorem detDivisorIdeal_eq_span_prod {R : Type u} [CommRing R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} {P : Matrix (Fin m) (Fin m) R}
    {Q : Matrix (Fin n) (Fin n) R} {d : Fin (min m n) → R}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (hPAQ : P * A * Q = smithDiagMatrix m n (min m n) d)
    (hdvd : ∀ i j : Fin (min m n), i ≤ j → d i ∣ d j) {k : ℕ} (hk : k ≤ min m n) :
    detDivisorIdeal A k =
      Ideal.span ({∏ r : Fin k, d ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩} : Set R) := by
  obtain ⟨P', _, hP'P, _⟩ := exists_inv_of_isUnit_det hP
  obtain ⟨Q', _, _, hQQ'⟩ := exists_inv_of_isUnit_det hQ
  have hD_eq : detDivisorIdeal A k = detDivisorIdeal (smithDiagMatrix m n (min m n) d) k := by
    apply le_antisymm
    · have hAeq : A = P' * smithDiagMatrix m n (min m n) d * Q' := by
        rw [← hPAQ]
        calc A = (P' * P) * A * (Q * Q') := by
              rw [hP'P, hQQ', Matrix.one_mul, Matrix.mul_one]
          _ = P' * (P * A * Q) * Q' := by simp only [Matrix.mul_assoc]
      rw [hAeq]
      exact (detDivisorIdeal_mul_le_left _ _ k).trans (detDivisorIdeal_mul_le_right _ _ k)
    · rw [← hPAQ]
      exact (detDivisorIdeal_mul_le_left _ _ k).trans (detDivisorIdeal_mul_le_right _ _ k)
  rw [hD_eq]
  apply le_antisymm
  · unfold detDivisorIdeal
    rw [Ideal.span_le]
    rintro _ ⟨f, g, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    by_cases hfg : ∀ r : Fin k, (f r).val = (g r).val
    · have hsub : (smithDiagMatrix m n (min m n) d).submatrix f g =
          Matrix.diagonal fun r : Fin k =>
            d ⟨(f r).val, Nat.lt_min.mpr ⟨(f r).isLt, (hfg r) ▸ (g r).isLt⟩⟩ := by
        ext r c
        by_cases hrc : r = c
        · subst hrc
          simp only [Matrix.submatrix_apply, smithDiagMatrix_min_apply, hfg r, ↓reduceDIte,
            Matrix.diagonal_apply_eq]
        · have hne : (f r).val ≠ (g c).val := by
            rw [← hfg c]
            exact fun h => hrc (f.injective (Fin.ext h))
          simp only [Matrix.submatrix_apply, smithDiagMatrix_min_apply, hne, ↓reduceDIte,
            Matrix.diagonal_apply_ne _ hrc]
      rw [subminorDet, hsub, Matrix.det_diagonal]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun r _ => hdvd _ _ ?_
      change r.val ≤ (f r).val
      exact strictMono_fin_val_le f r
    · have hzero : subminorDet (smithDiagMatrix m n (min m n) d) f g = 0 := by
        rw [subminorDet, Matrix.det_apply]
        refine Finset.sum_eq_zero fun σ _ => ?_
        by_cases hmatch : ∀ r : Fin k, (f (σ r)).val = (g r).val
        · exfalso
          have hσmono : StrictMono σ := by
            intro a b hab
            have hlt : (f (σ a)).val < (f (σ b)).val := by
              rw [hmatch a, hmatch b]
              exact g.strictMono hab
            exact f.strictMono.lt_iff_lt.mp hlt
          have hσ1 : σ = 1 := perm_eq_one_of_strictMono σ hσmono
          subst hσ1
          exact hfg fun r => by simpa only [Equiv.Perm.coe_one, id_eq] using hmatch r
        · push Not at hmatch
          rcases hmatch with ⟨r, hr⟩
          have hprod : ∏ c : Fin k, smithDiagMatrix m n (min m n) d (f (σ c)) (g c) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ r) (by
              simp only [smithDiagMatrix_min_apply, hr, ↓reduceDIte])
          simp only [Matrix.submatrix_apply, hprod, smul_zero]
      rw [hzero]
      exact dvd_zero _
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    let f₀ : Fin k ↪o Fin m :=
      OrderEmbedding.ofStrictMono
        (fun r : Fin k => ⟨r.val, Nat.lt_of_lt_of_le r.isLt (hk.trans (Nat.min_le_left m n))⟩)
        (fun _ _ h => h)
    let g₀ : Fin k ↪o Fin n :=
      OrderEmbedding.ofStrictMono
        (fun c : Fin k => ⟨c.val, Nat.lt_of_lt_of_le c.isLt (hk.trans (Nat.min_le_right m n))⟩)
        (fun _ _ h => h)
    have hmin_eq : subminorDet (smithDiagMatrix m n (min m n) d) f₀ g₀ =
        ∏ r : Fin k, d ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩ := by
      have hsub : (smithDiagMatrix m n (min m n) d).submatrix f₀ g₀ =
          Matrix.diagonal fun r : Fin k => d ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩ := by
        ext r c
        have hf₀ : (f₀ r).val = r.val := rfl
        have hg₀ : (g₀ c).val = c.val := rfl
        by_cases hrc : r = c
        · subst hrc
          simp only [Matrix.submatrix_apply, smithDiagMatrix_min_apply, hf₀, hg₀, ↓reduceDIte,
            Matrix.diagonal_apply_eq]
        · have hne : r.val ≠ c.val := fun h => hrc (Fin.ext h)
          simp only [Matrix.submatrix_apply, smithDiagMatrix_min_apply, hf₀, hg₀, hne, ↓reduceDIte,
            Matrix.diagonal_apply_ne _ hrc]
      rw [subminorDet, hsub, Matrix.det_diagonal]
    rw [← hmin_eq]
    exact Ideal.subset_span ⟨f₀, g₀, rfl⟩

/-- Uniqueness of Smith invariant factors up to unit associates over every integral domain `R`
(handling both nonzero invariant factors and trailing zeros). -/
theorem smithNormalForm_associated_unique {R : Type u} [CommRing R] [IsDomain R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R}
    {P₁ P₂ : Matrix (Fin m) (Fin m) R} {Q₁ Q₂ : Matrix (Fin n) (Fin n) R}
    {d₁ d₂ : Fin (min m n) → R}
    (hP₁ : IsUnit P₁.det) (hQ₁ : IsUnit Q₁.det)
    (h₁ : P₁ * A * Q₁ = smithDiagMatrix m n (min m n) d₁)
    (hdvd₁ : ∀ i j : Fin (min m n), i ≤ j → d₁ i ∣ d₁ j)
    (hP₂ : IsUnit P₂.det) (hQ₂ : IsUnit Q₂.det)
    (h₂ : P₂ * A * Q₂ = smithDiagMatrix m n (min m n) d₂)
    (hdvd₂ : ∀ i j : Fin (min m n), i ≤ j → d₂ i ∣ d₂ j) :
    ∀ i : Fin (min m n), Associated (d₁ i) (d₂ i) := by
  intro i
  have hΔ : ∀ (k : ℕ) (hk : k ≤ min m n),
      Associated (∏ r : Fin k, d₁ ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩)
        (∏ r : Fin k, d₂ ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩) := by
    intro k hk
    rw [← Ideal.span_singleton_eq_span_singleton,
      ← detDivisorIdeal_eq_span_prod hP₁ hQ₁ h₁ hdvd₁ hk,
      ← detDivisorIdeal_eq_span_prod hP₂ hQ₂ h₂ hdvd₂ hk]
  have hprev := hΔ i.val (Nat.le_of_lt i.isLt)
  have hnext := hΔ (i.val + 1) i.isLt
  set Δ₁ := ∏ r : Fin i.val, d₁ ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩
  set Δ₂ := ∏ r : Fin i.val, d₂ ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩
  have hstep₁ : (∏ r : Fin (i.val + 1), d₁ ⟨r.val, Nat.lt_of_lt_of_le r.isLt i.isLt⟩) =
      Δ₁ * d₁ i := by
    rw [Fin.prod_univ_castSucc]
    rfl
  have hstep₂ : (∏ r : Fin (i.val + 1), d₂ ⟨r.val, Nat.lt_of_lt_of_le r.isLt i.isLt⟩) =
      Δ₂ * d₂ i := by
    rw [Fin.prod_univ_castSucc]
    rfl
  rw [hstep₁, hstep₂] at hnext
  by_cases hΔ1 : Δ₁ = 0
  · have hd1z : d₁ i = 0 := by
      rcases Finset.prod_eq_zero_iff.mp hΔ1 with ⟨r, _, hr⟩
      have h0 : (0 : R) ∣ d₁ i := hr ▸ hdvd₁ ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ i
        (Nat.le_of_lt r.isLt)
      exact zero_dvd_iff.mp h0
    have hΔ2 : Δ₂ = 0 := by
      rw [hΔ1] at hprev
      exact (associated_zero_iff_eq_zero Δ₂).mp hprev.symm
    have hd2z : d₂ i = 0 := by
      rcases Finset.prod_eq_zero_iff.mp hΔ2 with ⟨r, _, hr⟩
      have h0 : (0 : R) ∣ d₂ i := hr ▸ hdvd₂ ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ i
        (Nat.le_of_lt r.isLt)
      exact zero_dvd_iff.mp h0
    rw [hd1z, hd2z]
  · rcases hprev with ⟨u, hu⟩
    rcases hnext with ⟨v, hv⟩
    have heq : Δ₁ * (d₁ i * (v : R)) = Δ₁ * ((u : R) * d₂ i) := by
      calc Δ₁ * (d₁ i * (v : R)) = Δ₁ * d₁ i * (v : R) := by ring
        _ = Δ₂ * d₂ i := hv
        _ = (Δ₁ * (u : R)) * d₂ i := by rw [← hu]
        _ = Δ₁ * ((u : R) * d₂ i) := by ring
    have hcancel := mul_left_cancel₀ hΔ1 heq
    refine ⟨v * u⁻¹, ?_⟩
    calc d₁ i * ((v * u⁻¹ : Rˣ) : R) = (d₁ i * (v : R)) * (u⁻¹ : Rˣ) := by
          simp only [Units.val_mul]
          ring
      _ = ((u : R) * d₂ i) * (u⁻¹ : Rˣ) := by rw [hcancel]
      _ = d₂ i * ((u : R) * (u⁻¹ : Rˣ)) := by ring
      _ = d₂ i := by simp only [Units.mul_inv, mul_one]

/-- Complete linear Diophantine solvability criterion (`iff`) via Smith normal form. -/
theorem exists_mulVec_eq_iff_dvd {R : Type u} [CommRing R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} {P : Matrix (Fin m) (Fin m) R}
    {Q : Matrix (Fin n) (Fin n) R} {d : Fin (min m n) → R}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (hPAQ : P * A * Q = smithDiagMatrix m n (min m n) d)
    (b : Fin m → R) :
    (∃ x : Fin n → R, A.mulVec x = b) ↔
      (∀ i : Fin (min m n),
        d i ∣ (P.mulVec b) ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left m n)⟩) ∧
      (∀ i : Fin m, min m n ≤ i.val → (P.mulVec b) i = 0) := by
  obtain ⟨P', _, hP'P, _⟩ := exists_inv_of_isUnit_det hP
  obtain ⟨Q', _, _, hQQ'⟩ := exists_inv_of_isUnit_det hQ
  have hdiag_mv : ∀ (y : Fin n → R) (i : Fin m),
      (smithDiagMatrix m n (min m n) d).mulVec y i =
        if hi : i.val < min m n then
          d ⟨i.val, hi⟩ * y ⟨i.val, Nat.lt_of_lt_of_le hi (Nat.min_le_right m n)⟩
        else 0 := by
    intro y i
    simp only [Matrix.mulVec, dotProduct, smithDiagMatrix_min_apply]
    split_ifs with hi
    · let j₀ : Fin n := ⟨i.val, Nat.lt_of_lt_of_le hi (Nat.min_le_right m n)⟩
      rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _)]
      · simp only [j₀, ↓reduceDIte]
      · intro j _ hj
        have hne : i.val ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp only [hne, ↓reduceDIte, zero_mul]
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hne : i.val ≠ j.val := by
        intro h
        exact hi (Nat.lt_min.mpr ⟨i.isLt, h ▸ j.isLt⟩)
      simp only [hne, ↓reduceDIte, zero_mul]
  constructor
  · rintro ⟨x, rfl⟩
    let y := Q'.mulVec x
    have hy : (smithDiagMatrix m n (min m n) d).mulVec y = P.mulVec (A.mulVec x) := by
      calc (smithDiagMatrix m n (min m n) d).mulVec y
          = (P * A * Q).mulVec (Q'.mulVec x) := by rw [← hPAQ]
        _ = ((P * A * Q) * Q').mulVec x := by rw [Matrix.mulVec_mulVec]
        _ = (P * A * (Q * Q')).mulVec x := by rw [Matrix.mul_assoc]
        _ = (P * A).mulVec x := by rw [hQQ', Matrix.mul_one]
        _ = P.mulVec (A.mulVec x) := by rw [← Matrix.mulVec_mulVec]
    constructor
    · intro i
      have hrow := congrFun hy ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left m n)⟩
      rw [hdiag_mv] at hrow
      simp only [i.isLt, ↓reduceDIte, Fin.eta] at hrow
      exact ⟨y ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right m n)⟩, hrow.symm⟩
    · intro i hi
      have hrow := congrFun hy i
      rw [hdiag_mv] at hrow
      have hnot : ¬ i.val < min m n := not_lt.mpr hi
      simp only [hnot, ↓reduceDIte] at hrow
      exact hrow.symm
  · rintro ⟨hdvd, hzero⟩
    choose c hc using hdvd
    let y : Fin n → R := fun j =>
      if hj : j.val < min m n then c ⟨j.val, hj⟩ else 0
    refine ⟨Q.mulVec y, ?_⟩
    have hPb : P.mulVec (A.mulVec (Q.mulVec y)) = P.mulVec b := by
      calc P.mulVec (A.mulVec (Q.mulVec y)) = (P * A * Q).mulVec y := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (smithDiagMatrix m n (min m n) d).mulVec y := by rw [hPAQ]
        _ = P.mulVec b := by
            ext i
            rw [hdiag_mv]
            split_ifs with hi
            · simp only [y, hi, ↓reduceDIte]
              exact (hc ⟨i.val, hi⟩).symm
            · exact (hzero i (not_lt.mp hi)).symm
    calc A.mulVec (Q.mulVec y) = (P' * P).mulVec (A.mulVec (Q.mulVec y)) := by
          rw [hP'P, Matrix.one_mulVec]
      _ = P'.mulVec (P.mulVec (A.mulVec (Q.mulVec y))) := by rw [← Matrix.mulVec_mulVec]
      _ = P'.mulVec (P.mulVec b) := by rw [hPb]
      _ = (P' * P).mulVec b := by rw [Matrix.mulVec_mulVec]
      _ = b := by rw [hP'P, Matrix.one_mulVec]

/-- Primitive vector extension to `GL_n(R)` (`1 ≤ n`) over every principal ideal domain `R`. -/
theorem span_range_eq_top_iff_exists_gl_col {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {n : ℕ} (hn : 1 ≤ n) (v : Fin n → R) :
    Ideal.span (Set.range v) = ⊤ ↔
      ∃ M : Matrix (Fin n) (Fin n) R, IsUnit M.det ∧ ∀ i : Fin n, M i ⟨0, hn⟩ = v i := by
  constructor
  · intro htop
    let A : Matrix (Fin n) (Fin 1) R := Matrix.of fun i _ => v i
    obtain ⟨P, Q, d, hP, hQ, hPAQ, hdvd⟩ := exists_smithNormalForm A
    have h0min : 0 < min n 1 := by omega
    have hdet1 : detDivisorIdeal A 1 = Ideal.span (Set.range v) := by
      unfold detDivisorIdeal
      congr 1
      ext x
      constructor
      · rintro ⟨f, g, rfl⟩
        refine ⟨f 0, ?_⟩
        simp only [subminorDet, Matrix.det_fin_one, Matrix.submatrix_apply, Matrix.of_apply, A]
      · rintro ⟨i, rfl⟩
        let f : Fin 1 ↪o Fin n :=
          OrderEmbedding.ofStrictMono (fun _ => i) (fun a b hab => by
            have := Subsingleton.elim a b
            exact absurd this (ne_of_lt hab))
        refine ⟨f, RelEmbedding.refl (· ≤ ·), ?_⟩
        have hf0 : f 0 = i := rfl
        simp only [subminorDet, Matrix.det_fin_one, Matrix.submatrix_apply, Matrix.of_apply, A, hf0]
    have hspan_d : Ideal.span ({d ⟨0, h0min⟩} : Set R) = ⊤ := by
      have h := detDivisorIdeal_eq_span_prod hP hQ hPAQ hdvd (k := 1) (by omega)
      rw [hdet1, htop] at h
      have hprod : (∏ r : Fin 1, d ⟨r.val, Nat.lt_of_lt_of_le r.isLt (by omega)⟩) =
          d ⟨0, h0min⟩ := by
        rw [Fin.prod_univ_one]
        rfl
      rw [hprod] at h
      exact h.symm
    have hd0_unit : IsUnit (d ⟨0, h0min⟩) := Ideal.span_singleton_eq_top.mp hspan_d
    obtain ⟨P', hP', hP'P, _⟩ := exists_inv_of_isUnit_det hP
    obtain ⟨Q', hQ', _, hQQ'⟩ := exists_inv_of_isUnit_det hQ
    have hQ'00 : IsUnit (Q' 0 0) := by
      simpa only [Matrix.det_fin_one] using hQ'
    let u : R := d ⟨0, h0min⟩ * Q' 0 0
    have hu : IsUnit u := hd0_unit.mul hQ'00
    let D : Matrix (Fin n) (Fin n) R := Matrix.diagonal fun j : Fin n => if j.val = 0 then u else 1
    have hD_det : IsUnit D.det := by
      rw [Matrix.det_diagonal]
      have hprod : (∏ j : Fin n, if j.val = 0 then u else 1) = u := by
        rw [Finset.prod_eq_single_of_mem (⟨0, hn⟩ : Fin n) (Finset.mem_univ _)]
        · simp only [↓reduceIte]
        · intro b _ hb
          have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext h)
          simp only [hb0, ↓reduceIte]
      rw [hprod]
      exact hu
    refine ⟨P' * D, isUnit_det_mul hP' hD_det, ?_⟩
    intro i
    have hPA : P * A = smithDiagMatrix n 1 (min n 1) d * Q' := by
      calc P * A = (P * A) * (Q * Q') := by rw [hQQ', Matrix.mul_one]
        _ = (P * A * Q) * Q' := by simp only [Matrix.mul_assoc]
        _ = smithDiagMatrix n 1 (min n 1) d * Q' := by rw [hPAQ]
    have hA_eq : A = P' * (smithDiagMatrix n 1 (min n 1) d * Q') := by
      rw [← hPA, ← Matrix.mul_assoc, hP'P, Matrix.one_mul]
    have hPD : (P' * D) i ⟨0, hn⟩ = P' i ⟨0, hn⟩ * u := by
      simp only [D, Matrix.mul_diagonal, ↓reduceIte]
    have hcolA : (P' * (smithDiagMatrix n 1 (min n 1) d * Q')) i 0 = P' i ⟨0, hn⟩ * u := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (⟨0, hn⟩ : Fin n) (Finset.mem_univ _)]
      · simp only [Matrix.mul_apply, Fin.sum_univ_one, smithDiagMatrix_min_apply,
          Fin.val_zero, ↓reduceDIte, u]
      · intro k _ hk
        have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
        simp only [Matrix.mul_apply, Fin.sum_univ_one, smithDiagMatrix_min_apply,
          Fin.val_zero, hk0, ↓reduceDIte, zero_mul, mul_zero]
    rw [hPD, ← hcolA, ← hA_eq]
    rfl
  · rintro ⟨M, hM, hcol⟩
    obtain ⟨M', _, hM'M, _⟩ := exists_inv_of_isUnit_det hM
    rw [Ideal.eq_top_iff_one]
    have hsum : ∑ i : Fin n, M' ⟨0, hn⟩ i * v i = 1 := by
      have h00 := congrFun (congrFun hM'M ⟨0, hn⟩) ⟨0, hn⟩
      simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h00
      simpa only [hcol] using h00
    rw [← hsum]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- Primitive vector extension to `SL_n(R)` (`2 ≤ n`) over every principal ideal domain `R`. -/
theorem span_range_eq_top_iff_exists_sl_col {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {n : ℕ} (hn : 2 ≤ n) (v : Fin n → R) :
    Ideal.span (Set.range v) = ⊤ ↔
      ∃ M : Matrix (Fin n) (Fin n) R,
        M.det = 1 ∧ ∀ i : Fin n, M i ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ = v i := by
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
  rw [span_range_eq_top_iff_exists_gl_col hn1 v]
  constructor
  · rintro ⟨M₀, hM₀, hcol⟩
    obtain ⟨u, hu⟩ := hM₀
    let D : Matrix (Fin n) (Fin n) R :=
      Matrix.diagonal fun j : Fin n => if j.val = 1 then (u⁻¹ : Rˣ) else 1
    have hD_det : D.det = (u⁻¹ : Rˣ) := by
      rw [Matrix.det_diagonal, Finset.prod_eq_single_of_mem (⟨1, hn⟩ : Fin n) (Finset.mem_univ _)]
      · simp only [↓reduceIte]
      · intro b _ hb
        have hb1 : b.val ≠ 1 := fun h => hb (Fin.ext h)
        simp only [hb1, ↓reduceIte]
    refine ⟨M₀ * D, ?_, ?_⟩
    · rw [Matrix.det_mul, ← hu, hD_det, Units.mul_inv]
    · intro i
      simp only [D, Matrix.mul_diagonal, Nat.zero_ne_one, ↓reduceIte, mul_one]
      exact hcol i
  · rintro ⟨M, hdet, hcol⟩
    exact ⟨M, hdet.symm ▸ isUnit_one, hcol⟩

/-- Exact finite `ℤ`-lattice cokernel cardinality `|ℤ^m / A(ℤ^n)| = |∏ i, d i|` (for `m ≤ n` with
all invariant factors nonzero, including `m = 0` and square `m = n` where `|∏ d i| = |A.det|`). -/
theorem natCard_int_quotient_colSpan {m n : ℕ} (hm : m ≤ n) {A : Matrix (Fin m) (Fin n) ℤ}
    {P : Matrix (Fin m) (Fin m) ℤ} {Q : Matrix (Fin n) (Fin n) ℤ} {d : Fin (min m n) → ℤ}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (hPAQ : P * A * Q = smithDiagMatrix m n (min m n) d)
    (hnez : ∀ i : Fin (min m n), d i ≠ 0) :
    Nat.card ((Fin m → ℤ) ⧸ Submodule.span ℤ (Set.range A.transpose)) =
      (∏ i : Fin (min m n), d i).natAbs := by
  have hmin : min m n = m := Nat.min_eq_left hm
  let d' : Fin m → ℤ := fun i => d ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, Nat.lt_of_lt_of_le i.isLt hm⟩⟩
  have hnez' : ∀ i : Fin m, NeZero (d' i).natAbs := fun i =>
    ⟨Int.natAbs_ne_zero.mpr (hnez ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, Nat.lt_of_lt_of_le i.isLt hm⟩⟩)⟩
  let _ : ∀ i : Fin m, NeZero (d' i).natAbs := hnez'
  let ψ : (Fin m → ℤ) →+ ∀ i : Fin m, ZMod (d' i).natAbs :=
    { toFun := fun x i => ((P.mulVec x i : ℤ) : ZMod (d' i).natAbs)
      map_zero' := by
        ext i
        simp only [Matrix.mulVec_zero, Pi.zero_apply, Int.cast_zero]
      map_add' := fun x y => by
        ext i
        simp only [Matrix.mulVec_add, Pi.add_apply, Int.cast_add] }
  obtain ⟨P', _, hP'P, hPP'⟩ := exists_inv_of_isUnit_det hP
  have hsurj : Function.Surjective ψ := by
    intro z
    have hlift : ∀ i : Fin m, ∃ t : ℤ, (t : ZMod (d' i).natAbs) = z i :=
      fun i => ZMod.intCast_surjective (z i)
    choose t ht using hlift
    refine ⟨P'.mulVec t, ?_⟩
    ext i
    simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec_mulVec, hPP',
      Matrix.one_mulVec, ht]
  have hspan_eq_range :
      ∀ x : Fin m → ℤ, x ∈ Submodule.span ℤ (Set.range A.transpose) ↔
        ∃ y : Fin n → ℤ, A.mulVec y = x := by
    intro x
    have hrange : Submodule.span ℤ (Set.range A.transpose) = LinearMap.range A.mulVecLin := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        refine ⟨Pi.single j 1, ?_⟩
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Matrix.transpose_apply]
      · rintro _ ⟨y, rfl⟩
        have hdecomp : A.mulVecLin y = ∑ j : Fin n, y j • A.transpose j := by
          ext i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply, mul_comm]
        rw [hdecomp]
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [hrange]
    rfl
  have hker : ψ.ker = (Submodule.span ℤ (Set.range A.transpose)).toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, hspan_eq_range,
      exists_mulVec_eq_iff_dvd hP hQ hPAQ]
    constructor
    · intro hψ
      refine ⟨fun i => ?_, fun i hi => by omega⟩
      have hi0 := congrFun hψ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left m n)⟩
      simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply,
        ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd, d', Fin.eta] at hi0
      exact hi0
    · rintro ⟨hdvd, _⟩
      ext i
      simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply,
        ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd, d']
      exact hdvd ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, Nat.lt_of_lt_of_le i.isLt hm⟩⟩
  have hequiv : ((Fin m → ℤ) ⧸ Submodule.span ℤ (Set.range A.transpose)) ≃+
      (∀ i : Fin m, ZMod (d' i).natAbs) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)
  rw [Nat.card_congr hequiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [ZMod.card]
  have hprod_eq : (∏ i : Fin m, (d' i).natAbs) = (∏ i : Fin (min m n), (d i).natAbs) := by
    refine Fintype.prod_equiv (finCongr hmin.symm) _ _ fun i => ?_
    rfl
  rw [hprod_eq]
  have hnatAbs_prod : ∀ s : Finset (Fin (min m n)),
      (∏ i ∈ s, d i).natAbs = ∏ i ∈ s, (d i).natAbs := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp only [Finset.prod_empty, Int.natAbs_one]
    | cons a s ha ih =>
      simp only [Finset.prod_cons, Int.natAbs_mul, ih]
  exact (hnatAbs_prod Finset.univ).symm

/-! ### 2. G. Frobenius's (1878/1879) rational canonical form, descent, & centralizer dimension -/

private lemma minpoly_eq_one_of_subsingleton {F : Type u} [Field F] {A : Type*}
    [Ring A] [Algebra F A] [Subsingleton A] (x : A) :
    minpoly F x = 1 := by
  symm
  refine minpoly.unique' F x Polynomial.monic_one
    (by rw [map_one]; exact Subsingleton.elim _ _) fun q hq => Or.inl ?_
  by_contra hq0
  rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_one] at hq
  exact absurd (WithBot.coe_lt_coe.mp hq) (Nat.not_lt_zero _)

private lemma eq_zero_of_mulVec_eq_zero {R : Type u} [Semiring R] {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) R} (h : ∀ v : Fin n → R, M.mulVec v = 0) : M = 0 := by
  ext i j
  have hcol := congrFun (h (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one] at hcol
  exact hcol

/-- Frobenius companion matrix of a polynomial `f` of size `d × d`, with subdiagonal `1`s and last
column `-f.coeff i`. -/
@[expose] noncomputable def companionMat {F : Type u} [CommRing F] (d : ℕ)
    (f : Polynomial F) : Matrix (Fin d) (Fin d) F :=
  Matrix.of fun i j =>
    (if j.val + 1 = i.val then (1 : F) else 0) +
    (if j.val = d - 1 then -f.coeff i.val else 0)

private lemma companionMat_mulVec_single_lt {F : Type u} [CommRing F] {d : ℕ}
    (f : Polynomial F) (k : ℕ) (hk : k + 1 < d) :
    (companionMat d f).mulVec (Pi.single (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin d) (1 : F)) =
      Pi.single (⟨k + 1, hk⟩ : Fin d) (1 : F) := by
  ext i
  rw [Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, companionMat, Matrix.of_apply]
  have hne : k ≠ d - 1 := by omega
  simp only [hne, ↓reduceIte, add_zero]
  by_cases hi : k + 1 = i.val
  · have heq : i = ⟨k + 1, hk⟩ := Fin.ext hi.symm
    subst heq
    simp only [↓reduceIte, Pi.single_eq_same]
  · have hneq : i ≠ ⟨k + 1, hk⟩ := fun h => hi (congrArg Fin.val h).symm
    simp only [hi, ↓reduceIte, Pi.single_eq_of_ne hneq]

private lemma companionMat_pow_mulVec_zero {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    (f : Polynomial F) (k : ℕ) (hk : k < d) :
    ((companionMat d f) ^ k).mulVec (Pi.single (⟨0, hd⟩ : Fin d) (1 : F)) =
      Pi.single (⟨k, hk⟩ : Fin d) (1 : F) := by
  induction k with
  | zero => simp only [pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (Nat.lt_of_succ_lt hk)]
    exact companionMat_mulVec_single_lt f k hk

private lemma companionMat_mulVec_last {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    (f : Polynomial F) :
    (companionMat d f).mulVec (Pi.single (⟨d - 1, by omega⟩ : Fin d) (1 : F)) =
      fun i : Fin d => -f.coeff i.val := by
  ext i
  rw [Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, companionMat, Matrix.of_apply]
  have hne : d - 1 + 1 ≠ i.val := by omega
  simp only [hne, ↓reduceIte, zero_add]

private lemma companionMat_pow_d_mulVec_zero {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    (f : Polynomial F) :
    ((companionMat d f) ^ d).mulVec (Pi.single (⟨0, hd⟩ : Fin d) (1 : F)) =
      fun i : Fin d => -f.coeff i.val := by
  have hpow : (companionMat d f) ^ d = companionMat d f * (companionMat d f) ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [hpow, ← Matrix.mulVec_mulVec, companionMat_pow_mulVec_zero hd f (d - 1) (by omega)]
  exact companionMat_mulVec_last hd f

private lemma monic_eq_X_pow_add_sum {F : Type u} [CommRing F] {d : ℕ}
    {f : Polynomial F} (hf : f.Monic) (hdeg : f.natDegree = d) :
    f = Polynomial.X ^ d + ∑ k ∈ Finset.range d, Polynomial.C (f.coeff k) * Polynomial.X ^ k := by
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  by_cases hkd : k < d
  · have hne : k ≠ d := ne_of_lt hkd
    simp only [hkd, hne, ↓reduceIte, zero_add]
  · by_cases heq : k = d
    · subst heq
      simp only [lt_irrefl, ↓reduceIte, add_zero]
      rw [← hdeg]
      exact hf.leadingCoeff
    · have hgt : f.natDegree < k := by omega
      simp only [hkd, heq, ↓reduceIte, add_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt

private lemma eq_of_associated_of_monic {F : Type u} [Field F] {p q : Polynomial F}
    (hass : Associated p q) (hp : p.Monic) (hq : q.Monic) : p = q := by
  rcases hass with ⟨u, hu⟩
  have hlc := congrArg Polynomial.leadingCoeff hu
  rw [Polynomial.leadingCoeff_mul, hp.leadingCoeff, one_mul, hq.leadingCoeff] at hlc
  have huc : (u : Polynomial F) = 1 :=
    Polynomial.eq_one_of_monic_natDegree_zero hlc (Polynomial.natDegree_eq_zero_of_isUnit u.isUnit)
  rw [← hu, huc, mul_one]

private lemma aeval_companionMat_mulVec_zero_of_lt {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    (f g : Polynomial F) (hg : ∀ k : ℕ, d ≤ k → g.coeff k = 0) :
    (Polynomial.aeval (companionMat d f) g).mulVec (Pi.single (⟨0, hd⟩ : Fin d) (1 : F)) =
      fun i : Fin d => g.coeff i.val := by
  have hsum : g = ∑ k ∈ Finset.range d, Polynomial.C (g.coeff k) * Polynomial.X ^ k := by
    ext k
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · rfl
    · exact hg k (not_lt.mp hk)
  conv_lhs => rw [hsum]
  rw [map_sum]
  ext i
  simp only [Matrix.sum_mulVec, Finset.sum_apply, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem i.val (Finset.mem_range.mpr i.isLt)]
  · rw [companionMat_pow_mulVec_zero hd f i.val i.isLt, Pi.single_eq_same, mul_one]
  · intro k hk hki
    have hkd : k < d := Finset.mem_range.mp hk
    rw [companionMat_pow_mulVec_zero hd f k hkd,
      Pi.single_eq_of_ne (fun h => hki (congrArg Fin.val h).symm), mul_zero]

private lemma aeval_companionMat_eq_zero_of_mulVec_zero {F : Type u} [CommRing F] {d : ℕ}
    (hd : 1 ≤ d) (f g : Polynomial F)
    (hkill0 : (Polynomial.aeval (companionMat d f) g).mulVec
      (Pi.single (⟨0, hd⟩ : Fin d) (1 : F)) = 0) :
    Polynomial.aeval (companionMat d f) g = 0 := by
  set C := companionMat d f
  have hcomm : ∀ k : ℕ, Polynomial.aeval C g * C ^ k = C ^ k * Polynomial.aeval C g := by
    intro k
    have hX : Polynomial.aeval C ((Polynomial.X : Polynomial F) ^ k) = C ^ k := by
      rw [map_pow, Polynomial.aeval_X]
    rw [← hX, ← map_mul, mul_comm, map_mul]
  ext i j
  have hj := congrFun (by
    calc (Polynomial.aeval C g).mulVec (Pi.single j (1 : F))
        = (Polynomial.aeval C g).mulVec ((C ^ j.val).mulVec (Pi.single (⟨0, hd⟩ : Fin d) 1)) := by
            rw [companionMat_pow_mulVec_zero hd f j.val j.isLt]
      _ = (Polynomial.aeval C g * C ^ j.val).mulVec (Pi.single (⟨0, hd⟩ : Fin d) 1) := by
            rw [Matrix.mulVec_mulVec]
      _ = (C ^ j.val * Polynomial.aeval C g).mulVec (Pi.single (⟨0, hd⟩ : Fin d) 1) := by
            rw [hcomm j.val]
      _ = (C ^ j.val).mulVec ((Polynomial.aeval C g).mulVec (Pi.single (⟨0, hd⟩ : Fin d) 1)) := by
            rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hkill0, Matrix.mulVec_zero]) i
  rw [Matrix.mulVec_single_one] at hj
  exact hj

private lemma aeval_companionMat_self {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    {f : Polynomial F} (hf : f.Monic) (hdeg : f.natDegree = d) :
    Polynomial.aeval (companionMat d f) f = 0 := by
  apply aeval_companionMat_eq_zero_of_mulVec_zero hd f f
  set C := companionMat d f
  let g : Polynomial F := ∑ k ∈ Finset.range d, Polynomial.C (f.coeff k) * Polynomial.X ^ k
  have hg : ∀ k : ℕ, d ≤ k → g.coeff k = 0 := by
    intro k hk
    simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, not_lt.mpr hk, ↓reduceIte]
  have hgc : ∀ i : Fin d, g.coeff i.val = f.coeff i.val := by
    intro i
    simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, i.isLt, ↓reduceIte]
  have hfg : f = Polynomial.X ^ d + g := monic_eq_X_pow_add_sum hf hdeg
  conv_lhs => rw [hfg]
  rw [map_add, map_pow, Polynomial.aeval_X, Matrix.add_mulVec,
    companionMat_pow_d_mulVec_zero hd f, aeval_companionMat_mulVec_zero_of_lt hd f g hg]
  ext i
  simp only [Pi.add_apply, Pi.zero_apply, hgc, neg_add_cancel]

/-- Exact characteristic polynomial and minimal polynomial of a Frobenius companion matrix
(valid for every `d : ℕ`, including `d = 0` where `f = 1`). -/
theorem charpoly_and_minpoly_companionMat {F : Type u} [Field F] {d : ℕ}
    {f : Polynomial F} (hf : f.Monic) (hdeg : f.natDegree = d) :
    (companionMat d f).charpoly = f ∧ minpoly F (companionMat d f) = f := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hdeg
    subst hf1
    exact ⟨Matrix.charpoly_isEmpty, minpoly_eq_one_of_subsingleton _⟩
  · have hmin : minpoly F (companionMat d f) = f := by
      symm
      apply minpoly.unique' F (companionMat d f) hf (aeval_companionMat_self hd hf hdeg)
      intro q hq
      by_cases hq0 : q = 0
      · exact Or.inl hq0
      · right
        intro haeval
        have hqlt : q.natDegree < d := by
          rw [← hdeg]
          have hlt : q.degree < (f.natDegree : WithBot ℕ) := by
            rwa [← Polynomial.degree_eq_natDegree hf.ne_zero]
          exact (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr hlt
        have hcoef : ∀ k : ℕ, d ≤ k → q.coeff k = 0 :=
          fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hqlt hk)
        have hv := aeval_companionMat_mulVec_zero_of_lt hd f q hcoef
        rw [haeval, Matrix.zero_mulVec] at hv
        apply hq0
        ext k
        by_cases hkd : k < d
        · exact (congrFun hv ⟨k, hkd⟩).symm
        · exact hcoef k (not_lt.mp hkd)
    refine ⟨?_, hmin⟩
    have hdvd : f ∣ (companionMat d f).charpoly := by
      have h := Matrix.minpoly_dvd_charpoly (companionMat d f)
      rwa [hmin] at h
    have hcp_monic : (companionMat d f).charpoly.Monic := Matrix.charpoly_monic _
    have hcp_deg : (companionMat d f).charpoly.natDegree = f.natDegree := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hdeg]
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq
      exact hcp_monic.ne_zero hq
    have hqdeg : q.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hq
      rw [hf.natDegree_mul' hq0, hcp_deg] at h1
      omega
    have hqmonic : q.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hq
      rw [hcp_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hf.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqmonic hqdeg
    rw [hq, hq1, mul_one]

/-- Block-diagonal direct sum of Frobenius companion matrices for a list `fs` of polynomials,
where each `f ∈ fs` contributes an `f.natDegree × f.natDegree` companion block (assembled via
`matrixListBlockDiag`). -/
@[expose] noncomputable def companionBlockDiag {F : Type u} [CommRing F]
    (fs : List (Polynomial F)) :
    Matrix (Fin (fs.map Polynomial.natDegree).sum) (Fin (fs.map Polynomial.natDegree).sum) F :=
  (matrixListBlockDiag
    (fs.map fun f => (⟨f.natDegree, companionMat f.natDegree f⟩ :
      Σ k : ℕ, Matrix (Fin k) (Fin k) F))).submatrix
    (Fin.cast (by rw [List.map_map]; rfl))
    (Fin.cast (by rw [List.map_map]; rfl))

/-- Predicate that `fs` is a valid Frobenius rational-canonical-form invariant-factor list for `A`
(monic, positive-degree, divisibility-chained `f₀ ∣ f₁ ∣ ⋯`, degree sum `n`, similar via `IsConj`
to `A`). -/
@[expose] def IsRCFList {F : Type u} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (fs : List (Polynomial F)) : Prop :=
  (∀ f ∈ fs, f.Monic) ∧
  (∀ f ∈ fs, 1 ≤ f.natDegree) ∧
  ∃ hsum : (fs.map Polynomial.natDegree).sum = n,
    fs.IsChain (· ∣ ·) ∧
    IsConj A
      ((companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm))

private lemma poly_left_div_linear {S : Type*} [Ring S] (b : S) (f : Polynomial S) :
    ∃ (u : Polynomial S) (r : S), f = (Polynomial.X - Polynomial.C b) * u + Polynomial.C r := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rcases hp with ⟨u₁, r₁, hp⟩
    rcases hq with ⟨u₂, r₂, hq⟩
    refine ⟨u₁ + u₂, r₁ + r₂, ?_⟩
    rw [hp, hq, mul_add, map_add]
    abel
  | monomial n a =>
    induction n generalizing a with
    | zero =>
      refine ⟨0, a, ?_⟩
      simp only [Polynomial.monomial_zero_left, mul_zero, zero_add]
    | succ n ih =>
      rcases ih (b * a) with ⟨u, r, hu⟩
      refine ⟨Polynomial.monomial n a + u, r, ?_⟩
      have hX : Polynomial.X * Polynomial.monomial n a = Polynomial.monomial (n + 1) a := by
        rw [Polynomial.X_mul_monomial]
      have hC : Polynomial.C b * Polynomial.monomial n a = Polynomial.monomial n (b * a) := by
        rw [Polynomial.C_mul_monomial]
      calc Polynomial.monomial (n + 1) a
          = Polynomial.X * Polynomial.monomial n a := hX.symm
        _ = (Polynomial.X - Polynomial.C b) * Polynomial.monomial n a +
              Polynomial.monomial n (b * a) := by
            rw [sub_mul, hC, sub_add_cancel]
        _ = (Polynomial.X - Polynomial.C b) * (Polynomial.monomial n a + u) + Polynomial.C r := by
            rw [hu, mul_add, add_assoc]

private lemma poly_left_div_linear_unique {S : Type*} [Ring S] (b : S)
    (w : Polynomial S) (r : S) (h : (Polynomial.X - Polynomial.C b) * w + Polynomial.C r = 0) :
    w = 0 ∧ r = 0 := by
  have hw : w = 0 := by
    by_contra hw0
    set d := w.natDegree
    have hcoeff := congrArg (fun p : Polynomial S => p.coeff (d + 1)) h
    simp only [Polynomial.coeff_add, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_C, Nat.add_one_ne_zero, ↓reduceIte,
      Polynomial.coeff_zero, add_zero] at hcoeff
    have hwd1 : w.coeff (d + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self d)
    rw [hwd1, mul_zero, sub_zero] at hcoeff
    exact Polynomial.leadingCoeff_ne_zero.mpr hw0 hcoeff
  rw [hw, mul_zero, zero_add] at h
  have hr : r = 0 := by
    have h0 := congrArg (fun p : Polynomial S => p.coeff 0) h
    simpa only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] using h0
  exact ⟨hw, hr⟩

private lemma isConj_iff_charmatrix_equiv {F : Type u} [CommRing F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) :
    IsConj A B ↔
      ∃ (P Q : Matrix (Fin n) (Fin n) (Polynomial F)),
        IsUnit P.det ∧ IsUnit Q.det ∧ P * Matrix.charmatrix A * Q = Matrix.charmatrix B := by
  constructor
  · rintro ⟨c, hc⟩
    have hPA : c.val * A = B * c.val := hc.eq
    refine ⟨c.val.map Polynomial.C, c⁻¹.val.map Polynomial.C, ?_, ?_, ?_⟩
    · rw [show (c.val.map Polynomial.C).det = Polynomial.C c.val.det from
        (RingHom.map_det Polynomial.C c.val).symm]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp c.isUnit).map Polynomial.C
    · rw [show (c⁻¹.val.map Polynomial.C).det = Polynomial.C c⁻¹.val.det from
        (RingHom.map_det Polynomial.C c⁻¹.val).symm]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp c⁻¹.isUnit).map Polynomial.C
    · have h1 : c.val.map Polynomial.C * Matrix.charmatrix A =
          Matrix.charmatrix B * c.val.map Polynomial.C :=
        (Matrix.charmatrix_mul_map_C_of_mul_eq_mul hPA.symm).symm
      rw [h1, Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv,
        Matrix.map_one Polynomial.C (map_zero _) (map_one _), Matrix.mul_one]
  · rintro ⟨P, Q, hP, hQ, hPAQ⟩
    obtain ⟨P', _, hP'P, hPP'⟩ := exists_inv_of_isUnit_det hP
    obtain ⟨Q', _, _, hQQ'⟩ := exists_inv_of_isUnit_det hQ
    have h1 : P * Matrix.charmatrix A = Matrix.charmatrix B * Q' := by
      calc P * Matrix.charmatrix A = (P * Matrix.charmatrix A * Q) * Q' := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hQQ', Matrix.mul_one]
        _ = Matrix.charmatrix B * Q' := by rw [hPAQ]
    set p := matPolyEquiv P
    set p' := matPolyEquiv P'
    set q' := matPolyEquiv Q'
    have hm1 : p * (Polynomial.X - Polynomial.C A) = (Polynomial.X - Polynomial.C B) * q' := by
      have := congrArg matPolyEquiv h1
      simpa only [map_mul, Matrix.matPolyEquiv_charmatrix] using this
    have hpp' : p * p' = 1 := by
      have := congrArg matPolyEquiv hPP'
      simpa only [map_mul, map_one] using this
    obtain ⟨u, P₀, hp⟩ := poly_left_div_linear B p
    obtain ⟨v, R₀, hp'⟩ := poly_left_div_linear A p'
    have hcomm_CP₀ : Polynomial.C P₀ * (Polynomial.X - Polynomial.C A) =
        (Polynomial.X - Polynomial.C B) * Polynomial.C P₀ + Polynomial.C (B * P₀ - P₀ * A) := by
      have hX : Polynomial.C P₀ * Polynomial.X = Polynomial.X * Polynomial.C P₀ :=
        (Polynomial.commute_X (Polynomial.C P₀)).symm
      rw [mul_sub, sub_mul, hX, ← map_mul, ← map_mul, map_sub]
      abel
    have hsim_eq : (Polynomial.X - Polynomial.C B) *
        (u * (Polynomial.X - Polynomial.C A) + Polynomial.C P₀ - q') +
        Polynomial.C (B * P₀ - P₀ * A) = 0 := by
      have hcalc : (Polynomial.X - Polynomial.C B) *
          (u * (Polynomial.X - Polynomial.C A) + Polynomial.C P₀ - q') +
          Polynomial.C (B * P₀ - P₀ * A) =
          p * (Polynomial.X - Polynomial.C A) - (Polynomial.X - Polynomial.C B) * q' := by
        rw [hp, add_mul, hcomm_CP₀, mul_sub, mul_add, mul_assoc]
        abel
      rw [hcalc, hm1, sub_self]
    have hPA : P₀ * A = B * P₀ := by
      have h0 := (poly_left_div_linear_unique B _ _ hsim_eq).right
      exact (sub_eq_zero.mp h0).symm
    have hinv_eq : (Polynomial.X - Polynomial.C B) * (q' * v + u * Polynomial.C R₀) +
        Polynomial.C (P₀ * R₀ - 1) = 0 := by
      have hcalc : (Polynomial.X - Polynomial.C B) * (q' * v + u * Polynomial.C R₀) +
          Polynomial.C (P₀ * R₀ - 1) = p * p' - 1 := by
        calc (Polynomial.X - Polynomial.C B) * (q' * v + u * Polynomial.C R₀) +
              Polynomial.C (P₀ * R₀ - 1)
            = (Polynomial.X - Polynomial.C B) * q' * v +
                (Polynomial.X - Polynomial.C B) * u * Polynomial.C R₀ +
                Polynomial.C P₀ * Polynomial.C R₀ - 1 := by
              rw [mul_add, ← mul_assoc, ← mul_assoc, map_sub, map_mul, map_one]
              abel
          _ = p * ((Polynomial.X - Polynomial.C A) * v) +
                ((Polynomial.X - Polynomial.C B) * u + Polynomial.C P₀) * Polynomial.C R₀ - 1 := by
              rw [← hm1, mul_assoc, add_mul]
              abel
          _ = p * ((Polynomial.X - Polynomial.C A) * v + Polynomial.C R₀) - 1 := by
              rw [← hp, mul_add]
          _ = p * p' - 1 := by rw [← hp']
      rw [hcalc, hpp', sub_self]
    have hP₀R₀ : P₀ * R₀ = 1 := sub_eq_zero.mp (poly_left_div_linear_unique B _ _ hinv_eq).right
    obtain ⟨c, hc⟩ :=
      (Matrix.isUnit_iff_isUnit_det P₀).mpr (Matrix.isUnit_det_of_right_inverse hP₀R₀)
    exact ⟨c, hc.symm ▸ hPA⟩

private lemma associated_prod_snf_det {R : Type u} [CommRing R] {d : ℕ}
    {M P Q : Matrix (Fin d) (Fin d) R} {s : Fin (min d d) → R}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (hPMQ : P * M * Q = smithDiagMatrix d d (min d d) s) :
    Associated (∏ i : Fin d, s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩) M.det := by
  let s' : Fin d → R := fun i => s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩
  have h1 := congrArg Matrix.det hPMQ
  rw [Matrix.det_mul, Matrix.det_mul] at h1
  have hdiag_eq : smithDiagMatrix d d (min d d) s = Matrix.diagonal s' := by
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      simp only [smithDiagMatrix_min_apply, ↓reduceDIte, Matrix.diagonal_apply_eq, s']
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [smithDiagMatrix_min_apply, hne, ↓reduceDIte, Matrix.diagonal_apply_ne _ hij]
  rw [hdiag_eq, Matrix.det_diagonal] at h1
  obtain ⟨u, hu⟩ := hP.mul hQ
  refine ⟨u⁻¹, ?_⟩
  calc (∏ i : Fin d, s' i) * (u⁻¹ : Rˣ)
      = (P.det * M.det * Q.det) * (u⁻¹ : Rˣ) := by rw [← h1]
    _ = M.det * ((P.det * Q.det) * (u⁻¹ : Rˣ)) := by ring
    _ = M.det * ((u : R) * (u⁻¹ : Rˣ)) := by rw [hu]
    _ = M.det := by simp only [Units.mul_inv, mul_one]

private lemma charmatrix_companionMat_snf {F : Type u} [Field F] {d : ℕ} (hd : 1 ≤ d)
    {f : Polynomial F} (hf : f.Monic) (hdeg : f.natDegree = d) :
    ∃ (P Q : Matrix (Fin d) (Fin d) (Polynomial F)),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * Matrix.charmatrix (companionMat d f) * Q =
        Matrix.diagonal fun i : Fin d => if i.val = d - 1 then f else 1 := by
  set M := Matrix.charmatrix (companionMat d f)
  obtain ⟨P, Q, s, hP, hQ, hPMQ, hdvd⟩ := exists_smithNormalForm M
  let s' : Fin d → Polynomial F := fun i => s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩
  have hprod_unit : IsUnit (∏ r : Fin (d - 1), s ⟨r.val, by omega⟩) := by
    let f_emb : Fin (d - 1) ↪o Fin d :=
      OrderEmbedding.ofStrictMono (fun r => ⟨r.val + 1, by omega⟩)
        (fun _ _ h => Nat.add_lt_add_right h 1)
    let g_emb : Fin (d - 1) ↪o Fin d :=
      OrderEmbedding.ofStrictMono (fun c => ⟨c.val, by omega⟩) (fun _ _ h => h)
    let N : Matrix (Fin (d - 1)) (Fin (d - 1)) (Polynomial F) := M.submatrix f_emb g_emb
    have hN_tri : N.IsUpperTriangular := by
      intro r c hcr
      have hne1 : f_emb r ≠ g_emb c := fun h => by
        have hv : r.val + 1 = c.val := congrArg Fin.val h
        have hlt : c.val < r.val := hcr
        omega
      have hne2 : (g_emb c).val + 1 ≠ (f_emb r).val := by
        change c.val + 1 ≠ r.val + 1
        have hlt : c.val < r.val := hcr
        omega
      have hne3 : (g_emb c).val ≠ d - 1 := by
        change c.val ≠ d - 1
        omega
      simp only [N, Matrix.submatrix_apply, M, Matrix.charmatrix_apply_ne _ _ _ hne1, companionMat,
        Matrix.of_apply, hne2, hne3, ↓reduceIte, add_zero, map_zero, neg_zero]
    have hN_diag : ∀ r : Fin (d - 1), N r r = -1 := by
      intro r
      have hne1 : f_emb r ≠ g_emb r := fun h => by
        have hv : r.val + 1 = r.val := congrArg Fin.val h
        omega
      have heq2 : (g_emb r).val + 1 = (f_emb r).val := rfl
      have hne3 : (g_emb r).val ≠ d - 1 := by
        change r.val ≠ d - 1
        omega
      simp only [N, Matrix.submatrix_apply, M, Matrix.charmatrix_apply_ne _ _ _ hne1, companionMat,
        Matrix.of_apply, heq2, hne3, ↓reduceIte, add_zero, map_one]
    have hN_unit : IsUnit N.det := by
      rw [Matrix.det_of_isUpperTriangular hN_tri]
      simp only [hN_diag, Finset.prod_const, Finset.card_fin]
      exact (isUnit_one.neg).pow (d - 1)
    have hmem : N.det ∈ detDivisorIdeal M (d - 1) := Ideal.subset_span ⟨f_emb, g_emb, rfl⟩
    rw [detDivisorIdeal_eq_span_prod hP hQ hPMQ hdvd (k := d - 1) (by omega),
      Ideal.mem_span_singleton] at hmem
    exact isUnit_of_dvd_unit hmem hN_unit
  have hs_unit : ∀ i : Fin d, i.val < d - 1 → IsUnit (s' i) := fun i hi =>
    isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun r : Fin (d - 1) => s ⟨r.val, by omega⟩)
      (Finset.mem_univ ⟨i.val, hi⟩)) hprod_unit
  have hdet_assoc : Associated (∏ i : Fin d, s' i) f :=
    (charpoly_and_minpoly_companionMat hf hdeg).left ▸ associated_prod_snf_det hP hQ hPMQ
  have hlast_assoc : Associated (s' ⟨d - 1, by omega⟩) f := by
    have hsplit : (∏ i : Fin d, s' i) =
        (∏ r : Fin (d - 1), s ⟨r.val, by omega⟩) * s' ⟨d - 1, by omega⟩ := by
      have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
      rw [← Fintype.prod_equiv (finCongr hd1).symm
        (fun j : Fin ((d - 1) + 1) => s' ⟨j.val, by omega⟩)
        (fun i : Fin d => s' i) (fun j => by congr 1), Fin.prod_univ_castSucc]
      rfl
    rw [hsplit] at hdet_assoc
    obtain ⟨u, hu⟩ := hprod_unit
    exact Associated.trans ⟨u, by ring⟩ (hu ▸ hdet_assoc)
  have hscale : ∀ i : Fin d, ∃ u : (Polynomial F)ˣ,
      (u : Polynomial F) * s' i = if i.val = d - 1 then f else 1 := by
    intro i
    by_cases hi : i.val = d - 1
    · rcases hlast_assoc with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      simp only [hi, ↓reduceIte]
      rw [show i = ⟨d - 1, by omega⟩ from Fin.ext hi, mul_comm, hu]
    · obtain ⟨u, hu⟩ := hs_unit i (by omega)
      exact ⟨u⁻¹, by simp only [hi, ↓reduceIte, ← hu, Units.inv_mul]⟩
  choose u hu using hscale
  let D : Matrix (Fin d) (Fin d) (Polynomial F) := Matrix.diagonal fun i => (u i : Polynomial F)
  have hD : IsUnit D.det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_iff.mpr fun i _ => (u i).isUnit
  refine ⟨D * P, Q, isUnit_det_mul hD hP, hQ, ?_⟩
  rw [show D * P * M * Q = D * (P * M * Q) by simp only [Matrix.mul_assoc], hPMQ]
  refine Matrix.ext fun i j => ?_
  by_cases hij : i = j
  · subst hij
    simp only [D, Matrix.diagonal_mul, smithDiagMatrix_min_apply, ↓reduceDIte,
      Matrix.diagonal_apply_eq]
    exact hu i
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [D, Matrix.diagonal_mul, smithDiagMatrix_min_apply, hne, ↓reduceDIte,
      mul_zero, Matrix.diagonal_apply_ne _ hij]

private def cyclicShiftFun {N : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < N) (i : Fin N) : Fin N :=
  if h1 : i.val < a then i
  else if h2 : i.val < b then ⟨i.val + 1, by omega⟩
  else if h3 : i.val = b then ⟨a, by omega⟩
  else i

private def cyclicShiftInv {N : ℕ} (a b : ℕ) (hb : b < N) (i : Fin N) : Fin N :=
  if h1 : i.val < a then i
  else if h2 : i.val = a then ⟨b, hb⟩
  else if h3 : i.val ≤ b then ⟨i.val - 1, by omega⟩
  else i

private theorem cyclicShiftFun_left_inv {N : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < N) (i : Fin N) :
    cyclicShiftInv a b hb (cyclicShiftFun a b hab hb i) = i := by
  ext
  unfold cyclicShiftInv cyclicShiftFun
  by_cases h1 : i.val < a
  · simp only [h1, ↓reduceDIte]
  · by_cases h2 : i.val < b
    · have hne1 : ¬ i.val + 1 < a := by omega
      have hne2 : i.val + 1 ≠ a := by omega
      have hle3 : i.val + 1 ≤ b := by omega
      simp only [h1, h2, hne1, hne2, hle3, ↓reduceDIte]
      omega
    · by_cases h3 : i.val = b
      · have hne1 : ¬ a < a := lt_irrefl a
        simp only [h1, h2, ↓reduceDIte]
        simp only [h3, ↓reduceDIte, hne1]
      · have hne2 : i.val ≠ a := by omega
        have hne3 : ¬ i.val ≤ b := by omega
        simp only [h1, h2, h3, hne2, hne3, ↓reduceDIte]

private theorem cyclicShiftFun_right_inv {N : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < N)
    (i : Fin N) :
    cyclicShiftFun a b hab hb (cyclicShiftInv a b hb i) = i := by
  ext
  unfold cyclicShiftInv cyclicShiftFun
  by_cases h1 : i.val < a
  · simp only [h1, ↓reduceDIte]
  · by_cases h2 : i.val = a
    · have hne1 : ¬ b < a := by omega
      have hne2 : ¬ b < b := lt_irrefl b
      simp only [h1, ↓reduceDIte]
      simp only [h2, ↓reduceDIte, hne1, hne2]
    · by_cases h3 : i.val ≤ b
      · have hne1 : ¬ i.val - 1 < a := by omega
        have hlt2 : i.val - 1 < b := by omega
        simp only [h1, h2, h3, hne1, hlt2, ↓reduceDIte]
        omega
      · have hne2 : ¬ i.val < b := by omega
        have hne3 : i.val ≠ b := by omega
        simp only [h1, h2, h3, hne2, hne3, ↓reduceDIte]

private def cyclicShiftPerm {N : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < N) :
    Equiv.Perm (Fin N) where
  toFun := cyclicShiftFun a b hab hb
  invFun := cyclicShiftInv a b hb
  left_inv := cyclicShiftFun_left_inv a b hab hb
  right_inv := cyclicShiftFun_right_inv a b hab hb

private lemma companionBlockDiag_cons_apply {F : Type u} [CommRing F]
    (f : Polynomial F) (rest : List (Polynomial F))
    (i j : Fin ((f :: rest).map Polynomial.natDegree).sum) :
    companionBlockDiag (f :: rest) i j =
      if hi : i.val < f.natDegree then
        if hj : j.val < f.natDegree then companionMat f.natDegree f ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < f.natDegree then 0
        else companionBlockDiag rest
          ⟨i.val - f.natDegree, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩
          ⟨j.val - f.natDegree, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hj) j.isLt⟩ :=
  rfl

private lemma finSumFinEquiv_symm_inl {m n : ℕ} (i : Fin (m + n)) (hi : i.val < m) :
    (finSumFinEquiv (m := m) (n := n)).symm i = Sum.inl ⟨i.val, hi⟩ := by
  apply (finSumFinEquiv (m := m) (n := n)).injective
  rw [Equiv.apply_symm_apply]
  ext
  exact (congrArg Fin.val (finSumFinEquiv_apply_left (⟨i.val, hi⟩ : Fin m) (n := n))).symm

private lemma finSumFinEquiv_symm_inr {m n : ℕ} (i : Fin (m + n)) (hi : ¬ i.val < m) :
    (finSumFinEquiv (m := m) (n := n)).symm i =
      Sum.inr ⟨i.val - m, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩ := by
  apply (finSumFinEquiv (m := m) (n := n)).injective
  rw [Equiv.apply_symm_apply]
  ext
  simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]
  omega

private lemma companionBlockDiag_cons_eq_fromBlocks {F : Type u} [CommRing F]
    (f : Polynomial F) (rest : List (Polynomial F)) :
    companionBlockDiag (f :: rest) =
      (Matrix.fromBlocks (companionMat f.natDegree f) 0 0
        (companionBlockDiag rest)).submatrix
        (finSumFinEquiv (m := f.natDegree) (n := (rest.map Polynomial.natDegree).sum)).symm
        (finSumFinEquiv (m := f.natDegree) (n := (rest.map Polynomial.natDegree).sum)).symm := by
  ext i j
  let e := finSumFinEquiv (m := f.natDegree) (n := (rest.map Polynomial.natDegree).sum)
  let i' : Fin (f.natDegree + (rest.map Polynomial.natDegree).sum) := i
  let j' : Fin (f.natDegree + (rest.map Polynomial.natDegree).sum) := j
  change companionBlockDiag (f :: rest) i j =
    Matrix.fromBlocks (companionMat f.natDegree f) 0 0 (companionBlockDiag rest) (e.symm i')
      (e.symm j')
  rw [companionBlockDiag_cons_apply]
  by_cases hi : i.val < f.natDegree
  · have hi' : e.symm i' = Sum.inl ⟨i.val, hi⟩ := finSumFinEquiv_symm_inl i' hi
    by_cases hj : j.val < f.natDegree
    · have hj' : e.symm j' = Sum.inl ⟨j.val, hj⟩ := finSumFinEquiv_symm_inl j' hj
      simp only [hi, hj, ↓reduceDIte, hi', hj', Matrix.fromBlocks_apply₁₁]
    · have hj' : e.symm j' = Sum.inr
          ⟨j.val - f.natDegree, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hj) j.isLt⟩ :=
        finSumFinEquiv_symm_inr j' hj
      simp only [hi, hj, ↓reduceDIte, hi', hj', Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  · have hi' : e.symm i' = Sum.inr
        ⟨i.val - f.natDegree, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩ :=
      finSumFinEquiv_symm_inr i' hi
    by_cases hj : j.val < f.natDegree
    · have hj' : e.symm j' = Sum.inl ⟨j.val, hj⟩ := finSumFinEquiv_symm_inl j' hj
      simp only [hi, hj, ↓reduceDIte, hi', hj', Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · have hj' : e.symm j' = Sum.inr
          ⟨j.val - f.natDegree, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hj) j.isLt⟩ :=
        finSumFinEquiv_symm_inr j' hj
      simp only [hi, hj, ↓reduceDIte, hi', hj', Matrix.fromBlocks_apply₂₂]

private lemma length_le_sum_natDegree {F : Type u} [CommRing F]
    (fs : List (Polynomial F)) (hdeg : ∀ f ∈ fs, 1 ≤ f.natDegree) :
    fs.length ≤ (fs.map Polynomial.natDegree).sum := by
  induction fs with
  | nil => simp only [List.length_nil, List.map_nil, List.sum_nil, le_refl]
  | cons f rest ih =>
    have hf := hdeg f (List.mem_cons_self ..)
    have hrest := ih (fun g hg => hdeg g (List.mem_cons_of_mem f hg))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private lemma charmatrix_companionBlockDiag_snf {F : Type u} [Field F]
    (fs : List (Polynomial F)) (hmonic : ∀ f ∈ fs, f.Monic)
    (hdeg : ∀ f ∈ fs, 1 ≤ f.natDegree) :
    ∃ (P Q : Matrix (Fin (fs.map Polynomial.natDegree).sum)
        (Fin (fs.map Polynomial.natDegree).sum) (Polynomial F)),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * Matrix.charmatrix (companionBlockDiag fs) * Q =
        Matrix.diagonal fun i : Fin (fs.map Polynomial.natDegree).sum =>
          if h : i.val < (fs.map Polynomial.natDegree).sum - fs.length then (1 : Polynomial F)
          else fs[i.val - ((fs.map Polynomial.natDegree).sum - fs.length)]'(by
            have hle := length_le_sum_natDegree fs hdeg
            omega) := by
  induction fs with
  | nil =>
    refine ⟨1, 1, by simp only [Matrix.det_one, isUnit_one],
      by simp only [Matrix.det_one, isUnit_one], ?_⟩
    ext i j
    exact Fin.elim0 i
  | cons f rest ih =>
    have hf_monic : f.Monic := hmonic f (List.mem_cons_self ..)
    have hf_deg : 1 ≤ f.natDegree := hdeg f (List.mem_cons_self ..)
    have hrest_monic : ∀ g ∈ rest, g.Monic := fun g hg => hmonic g (List.mem_cons_of_mem f hg)
    have hrest_deg : ∀ g ∈ rest, 1 ≤ g.natDegree := fun g hg => hdeg g (List.mem_cons_of_mem f hg)
    obtain ⟨P₁, Q₁, hP₁, hQ₁, hSNF₁⟩ := charmatrix_companionMat_snf hf_deg hf_monic rfl
    obtain ⟨P₂, Q₂, hP₂, hQ₂, hSNF₂⟩ := ih hrest_monic hrest_deg
    let d := f.natDegree
    let M := (rest.map Polynomial.natDegree).sum
    let r := rest.length
    have hrM : r ≤ M := length_le_sum_natDegree rest hrest_deg
    let e : Fin d ⊕ Fin M ≃ Fin ((f :: rest).map Polynomial.natDegree).sum :=
      finSumFinEquiv (m := d) (n := M)
    let P_blk := (Matrix.fromBlocks P₁ 0 0 P₂).submatrix e.symm e.symm
    let Q_blk := (Matrix.fromBlocks Q₁ 0 0 Q₂).submatrix e.symm e.symm
    have hP_blk : IsUnit P_blk.det := by
      simp only [P_blk, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂]
      exact hP₁.mul hP₂
    have hQ_blk : IsUnit Q_blk.det := by
      simp only [Q_blk, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂]
      exact hQ₁.mul hQ₂
    let w : Fin ((f :: rest).map Polynomial.natDegree).sum → Polynomial F := fun i =>
      if hi : i.val < d then
        if i.val = d - 1 then f else 1
      else
        if h2 : i.val - d < M - r then 1
        else rest[i.val - d - (M - r)]'(by
          have hlt : i.val < d + M := i.isLt
          omega)
    have hblk_eq : P_blk * Matrix.charmatrix (companionBlockDiag (f :: rest)) * Q_blk =
        Matrix.diagonal w := by
      have hcm : Matrix.charmatrix (companionBlockDiag (f :: rest)) =
          (Matrix.fromBlocks (Matrix.charmatrix (companionMat f.natDegree f)) 0 0
            (Matrix.charmatrix (companionBlockDiag rest))).submatrix e.symm e.symm := by
        rw [companionBlockDiag_cons_eq_fromBlocks f rest]
        have hreindex := Matrix.charmatrix_reindex
          (M := Matrix.fromBlocks (companionMat f.natDegree f) 0 0 (companionBlockDiag rest)) e
        rw [Matrix.charmatrix_fromBlocks, Matrix.map_zero Polynomial.C (map_zero _), neg_zero,
          Matrix.map_zero Polynomial.C (map_zero _), neg_zero] at hreindex
        exact hreindex
      rw [hcm]
      dsimp only [P_blk, Q_blk]
      rw [← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective,
        ← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [hSNF₁, hSNF₂]
      refine Matrix.ext fun i j => ?_
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_eq]
        by_cases hi : i.val < d
        · have hi_eq : e.symm i = Sum.inl ⟨i.val, hi⟩ := finSumFinEquiv_symm_inl i hi
          rw [hi_eq]
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq, w, hi, ↓reduceDIte]
          rfl
        · have hi_eq : e.symm i = Sum.inr
              ⟨i.val - d, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩ :=
            finSumFinEquiv_symm_inr i hi
          rw [hi_eq]
          simp only [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq, w, hi, ↓reduceDIte]
          rfl
      · simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ hij]
        have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
        cases h1 : e.symm i with
        | inl a =>
          cases h2 : e.symm j with
          | inl b =>
            have hab : a ≠ b := fun h => hne (by rw [h1, h2, h])
            simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_ne _ hab]
          | inr b => simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        | inr a =>
          cases h2 : e.symm j with
          | inl b => simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          | inr b =>
            have hab : a ≠ b := fun h => hne (by rw [h1, h2, h])
            simp only [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_ne _ hab]
    have hlt_shift : d - 1 + (M - r) < ((f :: rest).map Polynomial.natDegree).sum := by
      change d - 1 + (M - r) < d + M
      omega
    let σ := cyclicShiftPerm (d - 1) (d - 1 + (M - r)) (by omega) hlt_shift
    let E_l : Matrix (Fin ((f :: rest).map Polynomial.natDegree).sum)
        (Fin ((f :: rest).map Polynomial.natDegree).sum) (Polynomial F) :=
      (1 : Matrix _ _ (Polynomial F)).submatrix σ id
    let E_r : Matrix (Fin ((f :: rest).map Polynomial.natDegree).sum)
        (Fin ((f :: rest).map Polynomial.natDegree).sum) (Polynomial F) :=
      (1 : Matrix _ _ (Polynomial F)).submatrix id σ
    refine ⟨E_l * P_blk, Q_blk * E_r, isUnit_det_mul (det_permMatrix_isUnit σ) hP_blk,
      isUnit_det_mul hQ_blk (det_permMatrix'_isUnit σ), ?_⟩
    rw [show (E_l * P_blk) * Matrix.charmatrix (companionBlockDiag (f :: rest)) * (Q_blk * E_r) =
        E_l * (P_blk * Matrix.charmatrix (companionBlockDiag (f :: rest)) * Q_blk) * E_r by
        simp only [Matrix.mul_assoc], hblk_eq]
    refine Matrix.ext fun i j => ?_
    rw [mul_permMatrix_apply, permMatrix_mul_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      have hlen : ((f :: rest).map Polynomial.natDegree).sum - (f :: rest).length =
          d - 1 + (M - r) := by
        simp only [List.map_cons, List.sum_cons, List.length_cons, d, M, r]
        omega
      have hilt : i.val < d + M := i.isLt
      by_cases h1 : i.val < d - 1
      · have hσ : (σ i).val = i.val := by
          simp only [σ, cyclicShiftPerm, Equiv.coe_fn_mk, cyclicShiftFun, h1, ↓reduceDIte]
        have hlt_len : i.val < ((f :: rest).map Polynomial.natDegree).sum - (f :: rest).length := by
          omega
        have hlt_d : (σ i).val < d := by omega
        have hne_d : (σ i).val ≠ d - 1 := by omega
        simp only [w, hlt_d, hne_d, hlt_len, ↓reduceDIte, ↓reduceIte]
      · by_cases h2 : i.val < d - 1 + (M - r)
        · have hσ : (σ i).val = i.val + 1 := by
            simp only [σ, cyclicShiftPerm, Equiv.coe_fn_mk, cyclicShiftFun, h1, h2, ↓reduceDIte]
          have hlt_len :
              i.val < ((f :: rest).map Polynomial.natDegree).sum - (f :: rest).length := by omega
          have hge_d : ¬ (σ i).val < d := by omega
          have hlt_mr : (σ i).val - d < M - r := by omega
          simp only [w, hge_d, hlt_mr, hlt_len, ↓reduceDIte]
        · by_cases h3 : i.val = d - 1 + (M - r)
          · have hσ : (σ i).val = d - 1 := by
              simp only [σ, cyclicShiftPerm, Equiv.coe_fn_mk, cyclicShiftFun, h1, h2, ↓reduceDIte]
              simp only [h3, ↓reduceDIte]
            have hge_len : ¬ i.val <
                ((f :: rest).map Polynomial.natDegree).sum - (f :: rest).length := by omega
            have hlt_d : d - 1 < d := by omega
            have hzero : i.val - (((f :: rest).map Polynomial.natDegree).sum - (f :: rest).length) =
                0 := by omega
            simp only [w, hσ, hlt_d, hge_len, hzero, ↓reduceDIte, ↓reduceIte,
              List.getElem_cons_zero]
          · have hσ : (σ i).val = i.val := by
              simp only [σ, cyclicShiftPerm, Equiv.coe_fn_mk, cyclicShiftFun, h1, h2, h3,
                ↓reduceDIte]
            have hge_len : ¬ i.val <
                ((f :: rest).map Polynomial.natDegree).sum - (f :: rest).length := by omega
            have hge_d : ¬ (σ i).val < d := by omega
            have hge_mr : ¬ (σ i).val - d < M - r := by omega
            have hpos : i.val - (((f :: rest).map Polynomial.natDegree).sum - (f :: rest).length) =
                ((σ i).val - d - (M - r)) + 1 := by omega
            simp only [w, hge_d, hge_mr, hge_len, hpos, ↓reduceDIte, List.getElem_cons_succ]
    · have hσne : σ i ≠ σ j := fun h => hij (σ.injective h)
      simp only [Matrix.diagonal_apply_ne _ hσne, Matrix.diagonal_apply_ne _ hij]

private lemma isChain_dvd_getElem {R : Type*} [CommRing R] {fs : List R}
    (hchain : fs.IsChain (· ∣ ·)) {i j : ℕ} (hij : i ≤ j) (hj : j < fs.length) :
    fs[i]'(Nat.lt_of_le_of_lt hij hj) ∣ fs[j]'hj := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact dvd_refl _
  · exact (List.pairwise_iff_getElem.mp hchain.pairwise) i j (Nat.lt_of_lt_of_le hlt (le_of_lt hj))
      hj hlt

private lemma charmatrix_companionBlockDiag_submatrix_snf {F : Type u} [Field F] {n : ℕ}
    (fs : List (Polynomial F)) (hmonic : ∀ f ∈ fs, f.Monic)
    (hdeg : ∀ f ∈ fs, 1 ≤ f.natDegree) (hsum : (fs.map Polynomial.natDegree).sum = n) :
    ∃ (P Q : Matrix (Fin n) (Fin n) (Polynomial F)),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * Matrix.charmatrix
        ((companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm)) * Q =
        Matrix.diagonal fun i : Fin n =>
          if h : i.val < n - fs.length then (1 : Polynomial F)
          else fs[i.val - (n - fs.length)]'(by
            have hle := length_le_sum_natDegree fs hdeg
            have := i.isLt
            omega) := by
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hSNF₁⟩ := charmatrix_companionBlockDiag_snf fs hmonic hdeg
  let e : Fin (fs.map Polynomial.natDegree).sum ≃ Fin n := finCongr hsum
  let P₁' := P₁.submatrix e.symm e.symm
  let Q₁' := Q₁.submatrix e.symm e.symm
  refine ⟨P₁', Q₁', ?_, ?_, ?_⟩
  · rw [Matrix.det_submatrix_equiv_self]
    exact hP₁
  · rw [Matrix.det_submatrix_equiv_self]
    exact hQ₁
  · have hcm_sub : Matrix.charmatrix
        ((companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm)) =
        (Matrix.charmatrix (companionBlockDiag fs)).submatrix e.symm e.symm := by
      have h := Matrix.charmatrix_reindex e (M := companionBlockDiag fs)
      simpa only [Matrix.reindex_apply, e, finCongr_symm] using h
    rw [hcm_sub]
    have hmul : P₁' * (Matrix.charmatrix (companionBlockDiag fs)).submatrix e.symm e.symm *
        Q₁' = (P₁ * Matrix.charmatrix (companionBlockDiag fs) * Q₁).submatrix
          e.symm e.symm := by
      simp only [P₁', Q₁', ← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm]
    rw [hmul, hSNF₁]
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_eq]
      have hval : (e.symm i).val = i.val := rfl
      simp only [hval, hsum]
    · have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ hne,
        Matrix.diagonal_apply_ne _ hij]

private lemma isRCFList_charmatrix_snf {F : Type u} [Field F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} {fs : List (Polynomial F)} (hrcf : IsRCFList A fs) :
    ∃ (P Q : Matrix (Fin n) (Fin n) (Polynomial F)),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * Matrix.charmatrix A * Q = smithDiagMatrix n n (min n n) (fun i : Fin (min n n) =>
        if h : i.val < n - fs.length then (1 : Polynomial F)
        else fs[i.val - (n - fs.length)]'(by
          rcases hrcf with ⟨_, hdeg, hsum, _, _⟩
          have hle := length_le_sum_natDegree fs hdeg
          have := i.isLt
          omega)) ∧
      ∀ i j : Fin (min n n), i ≤ j →
        (if h : i.val < n - fs.length then (1 : Polynomial F)
        else fs[i.val - (n - fs.length)]'(by
          rcases hrcf with ⟨_, hdeg, hsum, _, _⟩
          have hle := length_le_sum_natDegree fs hdeg
          have := i.isLt
          omega)) ∣
        (if h : j.val < n - fs.length then (1 : Polynomial F)
        else fs[j.val - (n - fs.length)]'(by
          rcases hrcf with ⟨_, hdeg, hsum, _, _⟩
          have hle := length_le_sum_natDegree fs hdeg
          have := j.isLt
          omega)) := by
  rcases hrcf with ⟨hmonic, hdeg, hsum, hchain, hsim⟩
  obtain ⟨P₀, Q₀, hP₀, hQ₀, hPAQ₀⟩ := (isConj_iff_charmatrix_equiv _ _).mp hsim
  obtain ⟨P₁', Q₁', hP₁', hQ₁', hSNF₁'⟩ :=
    charmatrix_companionBlockDiag_submatrix_snf fs hmonic hdeg hsum
  refine ⟨P₁' * P₀, Q₀ * Q₁', isUnit_det_mul hP₁' hP₀, isUnit_det_mul hQ₀ hQ₁', ?_, ?_⟩
  · have hassoc : (P₁' * P₀) * Matrix.charmatrix A * (Q₀ * Q₁') =
        P₁' * (P₀ * Matrix.charmatrix A * Q₀) * Q₁' := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hPAQ₀, hSNF₁']
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, smithDiagMatrix_min_apply, ↓reduceDIte]
    · have hvne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [Matrix.diagonal_apply_ne _ hij, smithDiagMatrix_min_apply, hvne, ↓reduceDIte]
  · intro i j hij
    by_cases hi : i.val < n - fs.length
    · simp only [hi, ↓reduceDIte, one_dvd]
    · have hj : ¬ j.val < n - fs.length := by
        have : i.val ≤ j.val := hij
        omega
      simp only [hi, hj, ↓reduceDIte]
      apply isChain_dvd_getElem hchain
      have : i.val ≤ j.val := hij
      omega

private lemma rcfList_unique {F : Type u} [Field F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
    {fs gs : List (Polynomial F)} (hfs : IsRCFList A fs) (hgs : IsRCFList A gs) : gs = fs := by
  obtain ⟨Pa, Qa, hPa, hQa, hSNFa, hdvda⟩ := isRCFList_charmatrix_snf hgs
  obtain ⟨Pb, Qb, hPb, hQb, hSNFb, hdvdb⟩ := isRCFList_charmatrix_snf hfs
  have hassoc := smithNormalForm_associated_unique hPa hQa hSNFa hdvda hPb hQb hSNFb hdvdb
  rcases hfs with ⟨hfs_monic, hfs_deg, hfs_sum, _, _⟩
  rcases hgs with ⟨hgs_monic, hgs_deg, hgs_sum, _, _⟩
  have hlen_le_g : gs.length ≤ n := by
    have := length_le_sum_natDegree gs hgs_deg
    omega
  have hlen_le_f : fs.length ≤ n := by
    have := length_le_sum_natDegree fs hfs_deg
    omega
  have hdiag_eq : ∀ i : Fin n,
      (if h : i.val < n - gs.length then (1 : Polynomial F)
       else gs[i.val - (n - gs.length)]'(by
        have := i.isLt
        omega)) =
      (if h : i.val < n - fs.length then (1 : Polynomial F)
       else fs[i.val - (n - fs.length)]'(by
        have := i.isLt
        omega)) := fun i =>
    eq_of_associated_of_monic (hassoc ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩)
      (by split_ifs <;> first | exact Polynomial.monic_one | exact hgs_monic _ (List.getElem_mem _))
      (by split_ifs <;> first | exact Polynomial.monic_one | exact hfs_monic _ (List.getElem_mem _))
  have hlen_eq : gs.length = fs.length := by
    have hnot_lt : ∀ (l₁ l₂ : List (Polynomial F)),
        (∀ f ∈ l₂, 1 ≤ f.natDegree) → l₁.length ≤ n → l₂.length ≤ n →
        (∀ i : Fin n,
          (if h : i.val < n - l₁.length then (1 : Polynomial F)
           else l₁[i.val - (n - l₁.length)]'(by have := i.isLt; omega)) =
          (if h : i.val < n - l₂.length then (1 : Polynomial F)
           else l₂[i.val - (n - l₂.length)]'(by have := i.isLt; omega))) →
        ¬ l₁.length < l₂.length := by
      intro l₁ l₂ hl₂_deg hl₁_le hl₂_le heq hlt
      have h := heq ⟨n - l₂.length, by omega⟩
      have h1 : n - l₂.length < n - l₁.length := by omega
      have h2 : ¬ n - l₂.length < n - l₂.length := lt_irrefl _
      simp only [h1, h2, ↓reduceDIte] at h
      have hdeg1 := hl₂_deg _
        (List.getElem_mem (by omega : n - l₂.length - (n - l₂.length) < l₂.length))
      rw [← h, Polynomial.natDegree_one] at hdeg1
      omega
    exact le_antisymm
      (not_lt.mp (hnot_lt fs gs hgs_deg hlen_le_f hlen_le_g fun i => (hdiag_eq i).symm))
      (not_lt.mp (hnot_lt gs fs hfs_deg hlen_le_g hlen_le_f hdiag_eq))
  refine List.ext_getElem hlen_eq fun k hkg hkf => ?_
  have h := hdiag_eq ⟨n - gs.length + k, by omega⟩
  have h1 : ¬ n - gs.length + k < n - gs.length := by omega
  have h2 : ¬ n - gs.length + k < n - fs.length := by omega
  simp only [h1, h2, ↓reduceDIte] at h
  convert h using 2 <;> omega

/-- G. Frobenius's (1878/1879) existence and uniqueness of the rational canonical form over every
field `F` (including `n = 0` with unique `fs = []`). -/
theorem existsUnique_rcfList (F : Type u) [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    ∃! fs : List (Polynomial F), IsRCFList A fs := by
  obtain ⟨P, Q, s, hP, hQ, hPAQ, hdvd⟩ := exists_smithNormalForm (Matrix.charmatrix A)
  let s' : Fin n → Polynomial F := fun i => s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩
  have hprod_assoc : Associated (∏ i : Fin n, s' i) A.charpoly :=
    associated_prod_snf_det hP hQ hPAQ
  have hs_ne : ∀ i : Fin n, s' i ≠ 0 := by
    intro i hi
    have h0 : (∏ j : Fin n, s' j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [h0] at hprod_assoc
    exact (Matrix.charpoly_monic A).ne_zero ((associated_zero_iff_eq_zero _).mp hprod_assoc.symm)
  let d' : Fin n → Polynomial F := fun i => Polynomial.C (s' i).leadingCoeff⁻¹ * s' i
  have hd'_monic : ∀ i : Fin n, (d' i).Monic := fun i => by
    have hlc : (s' i).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hs_ne i)
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  have hd'_assoc : ∀ i : Fin n, Associated (s' i) (d' i) := fun i => by
    have hlc : (s' i).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hs_ne i)
    obtain ⟨u, hu'⟩ := Polynomial.isUnit_C.mpr (inv_ne_zero hlc).isUnit
    exact ⟨u, by rw [hu', mul_comm]⟩
  have hd'_dvd : ∀ i j : Fin n, i ≤ j → d' i ∣ d' j := fun i j hij =>
    (hd'_assoc i).symm.dvd.trans
      ((hdvd ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩
        ⟨j.val, Nat.lt_min.mpr ⟨j.isLt, j.isLt⟩⟩ hij).trans (hd'_assoc j).dvd)
  have hprod_d' : (∏ i : Fin n, d' i) = A.charpoly := by
    have hmon : (∏ i : Fin n, d' i).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ => hd'_monic i
    have hass_prod : Associated (∏ i : Fin n, d' i) (∏ i : Fin n, s' i) :=
      Associated.prod Finset.univ d' s' fun i _ => (hd'_assoc i).symm
    exact eq_of_associated_of_monic (hass_prod.trans hprod_assoc) hmon (Matrix.charpoly_monic A)
  have hsum_d' : ∑ i : Fin n, (d' i).natDegree = n := by
    have h := congrArg Polynomial.natDegree hprod_d'
    rw [Polynomial.natDegree_prod _ _ (fun i _ => (hd'_monic i).ne_zero),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
    exact h
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (d' i).natDegree = 0
  set k₀ := S₀.card
  have hk₀_le : k₀ ≤ n :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (le_of_eq (Finset.card_fin n))
  have hS₀_down : ∀ {i j : Fin n}, i ≤ j → j ∈ S₀ → i ∈ S₀ := by
    intro i j hij hj
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hd1 : d' i ∣ 1 :=
      (Polynomial.eq_one_of_monic_natDegree_zero (hd'_monic j) hj) ▸ hd'_dvd i j hij
    exact Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hd1)
  have hS₀_iff : ∀ i : Fin n, i ∈ S₀ ↔ i.val < k₀ := by
    let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < k₀
    have hT_card : T.card = k₀ := by
      by_cases hk : k₀ < n
      · have hT_eq : T = Finset.Iio (⟨k₀, hk⟩ : Fin n) := by
          ext i
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio,
            Fin.lt_def]
        rw [hT_eq, Fin.card_Iio]
      · have hT_eq : T = Finset.univ := by
          ext i
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        rw [hT_eq, Finset.card_fin]
        omega
    have hsub : S₀ ⊆ T := by
      intro i hi
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      have hIic : Finset.Iic i ⊆ S₀ := fun j hj => hS₀_down (Finset.mem_Iic.mp hj) hi
      have hle := Finset.card_le_card hIic
      rw [Fin.card_Iic] at hle
      omega
    have heq : S₀ = T := Finset.eq_of_subset_of_card_le hsub (by rw [hT_card])
    intro i
    rw [heq]
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  let fs : List (Polynomial F) := List.ofFn fun j : Fin (n - k₀) => d' ⟨k₀ + j.val, by omega⟩
  have hfs_len : fs.length = n - k₀ := List.length_ofFn
  have hfs_monic : ∀ f ∈ fs, f.Monic := by
    intro f hf
    rw [List.mem_ofFn] at hf
    rcases hf with ⟨j, rfl⟩
    exact hd'_monic _
  have hfs_deg : ∀ f ∈ fs, 1 ≤ f.natDegree := by
    intro f hf
    rw [List.mem_ofFn] at hf
    rcases hf with ⟨j, rfl⟩
    by_contra h0
    have hlt : k₀ + j.val < k₀ := (hS₀_iff ⟨k₀ + j.val, by omega⟩).mp
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    omega
  have hfs_sum : (fs.map Polynomial.natDegree).sum = n := by
    rw [← hsum_d', show fs.map Polynomial.natDegree =
        List.ofFn fun j : Fin (n - k₀) => (d' ⟨k₀ + j.val, by omega⟩).natDegree by
        simp only [fs, List.map_ofFn, Function.comp_def], List.sum_ofFn]
    have hpart : ∑ i : Fin n, (d' i).natDegree =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => k₀ ≤ i.val), (d' i).natDegree := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      have hlt : i.val < k₀ := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
        exact hi
      exact (Finset.mem_filter.mp ((hS₀_iff i).mpr hlt)).right
    rw [hpart]
    refine Finset.sum_bij (fun (j : Fin (n - k₀)) _ => (⟨k₀ + j.val, by omega⟩ : Fin n))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right k₀ j.val⟩)
      (fun _ _ _ _ h => Fin.ext (by
        have := congrArg (Fin.val (n := n)) h
        dsimp only at this
        omega))
      (fun i hi => ⟨⟨i.val - k₀, by
        have := (Finset.mem_filter.mp hi).right
        omega⟩, Finset.mem_univ _, Fin.ext (by
        have := (Finset.mem_filter.mp hi).right
        dsimp only
        omega)⟩)
      (fun _ _ => rfl)
  have hfs_chain : fs.IsChain (· ∣ ·) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [fs, List.getElem_ofFn]
    exact hd'_dvd _ _ (by change k₀ + i ≤ k₀ + (i + 1); omega)
  have hPAQ_d' : ∃ (P₁ : Matrix (Fin n) (Fin n) (Polynomial F)),
      IsUnit P₁.det ∧ P₁ * Matrix.charmatrix A * Q = Matrix.diagonal d' := by
    let D : Matrix (Fin n) (Fin n) (Polynomial F) :=
      Matrix.diagonal fun i => Polynomial.C (s' i).leadingCoeff⁻¹
    have hD : IsUnit D.det := by
      rw [Matrix.det_diagonal]
      exact IsUnit.prod_iff.mpr fun i _ =>
        Polynomial.isUnit_C.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hs_ne i))).isUnit
    refine ⟨D * P, isUnit_det_mul hD hP, ?_⟩
    rw [show D * P * Matrix.charmatrix A * Q = D * (P * Matrix.charmatrix A * Q) by
      simp only [Matrix.mul_assoc], hPAQ]
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      simp only [D, Matrix.diagonal_mul, smithDiagMatrix_min_apply, ↓reduceDIte,
        Matrix.diagonal_apply_eq, d', s']
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [D, Matrix.diagonal_mul, smithDiagMatrix_min_apply, hne, ↓reduceDIte,
        mul_zero, Matrix.diagonal_apply_ne _ hij]
  have hsim : IsConj A
      ((companionBlockDiag fs).submatrix (finCongr hfs_sum.symm)
        (finCongr hfs_sum.symm)) := by
    rw [isConj_iff_charmatrix_equiv]
    obtain ⟨P₁, hP₁, h1⟩ := hPAQ_d'
    obtain ⟨P₂', Q₂', hP₂', hQ₂', h2⟩ :=
      charmatrix_companionBlockDiag_submatrix_snf fs hfs_monic hfs_deg hfs_sum
    have h2' : P₂' * Matrix.charmatrix
        ((companionBlockDiag fs).submatrix (finCongr hfs_sum.symm)
          (finCongr hfs_sum.symm)) * Q₂' = Matrix.diagonal d' := by
      rw [h2]
      refine Matrix.ext fun i j => ?_
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, show n - fs.length = k₀ by omega]
        split_ifs with hi
        · exact (Polynomial.eq_one_of_monic_natDegree_zero (hd'_monic i)
            (Finset.mem_filter.mp ((hS₀_iff i).mpr hi)).right).symm
        · simp only [fs, List.getElem_ofFn]
          congr 1
          exact Fin.ext (by change k₀ + (i.val - k₀) = i.val; omega)
      · simp only [Matrix.diagonal_apply_ne _ hij]
    obtain ⟨P₂i, hP₂i, hP₂iL, _⟩ := exists_inv_of_isUnit_det hP₂'
    obtain ⟨Q₂i, hQ₂i, _, hQ₂iR⟩ := exists_inv_of_isUnit_det hQ₂'
    refine ⟨P₂i * P₁, Q * Q₂i, isUnit_det_mul hP₂i hP₁, isUnit_det_mul hQ hQ₂i, ?_⟩
    calc (P₂i * P₁) * Matrix.charmatrix A * (Q * Q₂i)
        = P₂i * (P₁ * Matrix.charmatrix A * Q) * Q₂i := by simp only [Matrix.mul_assoc]
      _ = P₂i * (P₂' * Matrix.charmatrix ((companionBlockDiag fs).submatrix
            (finCongr hfs_sum.symm) (finCongr hfs_sum.symm)) * Q₂') * Q₂i := by rw [h1, ← h2']
      _ = (P₂i * P₂') * Matrix.charmatrix ((companionBlockDiag fs).submatrix
            (finCongr hfs_sum.symm) (finCongr hfs_sum.symm)) * (Q₂' * Q₂i) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.charmatrix ((companionBlockDiag fs).submatrix
            (finCongr hfs_sum.symm) (finCongr hfs_sum.symm)) := by
          rw [hP₂iL, hQ₂iR, Matrix.one_mul, Matrix.mul_one]
  exact ⟨fs, ⟨hfs_monic, hfs_deg, hfs_sum, hfs_chain, hsim⟩,
    fun gs hgs => rcfList_unique ⟨hfs_monic, hfs_deg, hfs_sum, hfs_chain, hsim⟩ hgs⟩

/-- Canonical list of non-unit monic Frobenius invariant factors of `A` over `F`. -/
@[expose] noncomputable def invariantFactors (F : Type u) [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) : List (Polynomial F) :=
  (existsUnique_rcfList F A).choose

private def blockEquivToFun {F : Type u} [CommRing F] :
    (fs : List (Polynomial F)) →
      ((k : Fin fs.length) × Fin (fs[k.val]'(k.isLt)).natDegree) →
        Fin (fs.map Polynomial.natDegree).sum
  | [], p => Fin.elim0 p.fst
  | f :: rest, ⟨k, i⟩ =>
    Fin.cases
      (motive := fun x : Fin (f :: rest).length =>
        Fin ((f :: rest)[x.val]'(x.isLt)).natDegree →
          Fin ((f :: rest).map Polynomial.natDegree).sum)
      (fun i => finSumFinEquiv (m := f.natDegree) (n := (rest.map Polynomial.natDegree).sum)
        (Sum.inl i))
      (fun k' i => finSumFinEquiv (m := f.natDegree) (n := (rest.map Polynomial.natDegree).sum)
        (Sum.inr (blockEquivToFun rest ⟨k', i⟩)))
      k i

private def blockEquivInvFun {F : Type u} [CommRing F] :
    (fs : List (Polynomial F)) →
      Fin (fs.map Polynomial.natDegree).sum →
        ((k : Fin fs.length) × Fin (fs[k.val]'(k.isLt)).natDegree)
  | [], i => Fin.elim0 i
  | f :: rest, idx =>
    match (finSumFinEquiv (m := f.natDegree)
      (n := (rest.map Polynomial.natDegree).sum)).symm idx with
    | Sum.inl i => ⟨0, i⟩
    | Sum.inr j =>
      let p := blockEquivInvFun rest j
      ⟨p.fst.succ, p.snd⟩

private theorem blockEquiv_left_inv {F : Type u} [CommRing F] :
    ∀ (fs : List (Polynomial F)) (p : (k : Fin fs.length) × Fin (fs[k.val]'(k.isLt)).natDegree),
      blockEquivInvFun fs (blockEquivToFun fs p) = p
  | [], p => Fin.elim0 p.fst
  | f :: rest, ⟨k, i⟩ => by
    let e := finSumFinEquiv (m := f.natDegree) (n := (rest.map Polynomial.natDegree).sum)
    cases k using Fin.cases with
    | zero =>
      change (match e.symm (e (Sum.inl i)) with
        | Sum.inl i => (⟨0, i⟩ : (k : Fin (f :: rest).length) ×
            Fin ((f :: rest)[k.val]'(k.isLt)).natDegree)
        | Sum.inr j => ⟨(blockEquivInvFun rest j).fst.succ, (blockEquivInvFun rest j).snd⟩) = ⟨0, i⟩
      rw [e.symm_apply_apply]
    | succ k' =>
      change (match e.symm (e (Sum.inr (blockEquivToFun rest ⟨k', i⟩))) with
        | Sum.inl i => (⟨0, i⟩ : (k : Fin (f :: rest).length) ×
            Fin ((f :: rest)[k.val]'(k.isLt)).natDegree)
        | Sum.inr j => ⟨(blockEquivInvFun rest j).fst.succ, (blockEquivInvFun rest j).snd⟩) =
        ⟨k'.succ, i⟩
      rw [e.symm_apply_apply]
      exact congrArg
        (fun p : (m : Fin rest.length) × Fin (rest[m.val]'(m.isLt)).natDegree =>
          (⟨p.fst.succ, p.snd⟩ : (k : Fin (f :: rest).length) ×
            Fin ((f :: rest)[k.val]'(k.isLt)).natDegree))
        (blockEquiv_left_inv rest ⟨k', i⟩)

private theorem blockEquiv_right_inv {F : Type u} [CommRing F] :
    ∀ (fs : List (Polynomial F)) (idx : Fin (fs.map Polynomial.natDegree).sum),
      blockEquivToFun fs (blockEquivInvFun fs idx) = idx
  | [], i => Fin.elim0 i
  | f :: rest, idx => by
    let e := finSumFinEquiv (m := f.natDegree) (n := (rest.map Polynomial.natDegree).sum)
    unfold blockEquivInvFun
    have hidx : e (e.symm idx) = idx := e.apply_symm_apply idx
    cases h : e.symm idx with
    | inl i =>
      change e (Sum.inl i) = idx
      rwa [h] at hidx
    | inr j =>
      change e (Sum.inr (blockEquivToFun rest
        ⟨(blockEquivInvFun rest j).fst, (blockEquivInvFun rest j).snd⟩)) = idx
      rw [blockEquiv_right_inv rest j]
      rwa [h] at hidx

private def blockEquiv {F : Type u} [CommRing F] (fs : List (Polynomial F)) :
    ((k : Fin fs.length) × Fin (fs[k.val]'(k.isLt)).natDegree) ≃
      Fin (fs.map Polynomial.natDegree).sum where
  toFun := blockEquivToFun fs
  invFun := blockEquivInvFun fs
  left_inv := blockEquiv_left_inv fs
  right_inv := blockEquiv_right_inv fs

private lemma companionBlockDiag_apply_blockEquiv {F : Type u} [CommRing F]
    (fs : List (Polynomial F))
    (k₁ k₂ : Fin fs.length) (i : Fin (fs[k₁.val]'(k₁.isLt)).natDegree)
    (j : Fin (fs[k₂.val]'(k₂.isLt)).natDegree) :
    companionBlockDiag fs (blockEquiv fs ⟨k₁, i⟩) (blockEquiv fs ⟨k₂, j⟩) =
      if h : k₁ = k₂ then
        companionMat (fs[k₁.val]'(k₁.isLt)).natDegree (fs[k₁.val]'(k₁.isLt)) i (h ▸ j)
      else 0 := by
  induction fs with
  | nil => exact Fin.elim0 k₁
  | cons f rest ih =>
    rw [companionBlockDiag_cons_eq_fromBlocks]
    let e : Fin f.natDegree ⊕ Fin (rest.map Polynomial.natDegree).sum ≃
        Fin ((f :: rest).map Polynomial.natDegree).sum :=
      finSumFinEquiv (m := f.natDegree) (n := (rest.map Polynomial.natDegree).sum)
    cases k₁ using Fin.cases with
    | zero =>
      cases k₂ using Fin.cases with
      | zero =>
        change Matrix.fromBlocks _ 0 0 _ (e.symm (e (Sum.inl i))) (e.symm (e (Sum.inl j))) = _
        rw [e.symm_apply_apply, e.symm_apply_apply]
        simp only [↓reduceDIte]
        rfl
      | succ k₂' =>
        change Matrix.fromBlocks _ 0 0 _ (e.symm (e (Sum.inl i)))
          (e.symm (e (Sum.inr (blockEquiv rest ⟨k₂', j⟩)))) = _
        rw [e.symm_apply_apply, e.symm_apply_apply]
        have hne : (0 : Fin (rest.length + 1)) ≠ k₂'.succ := (Fin.succ_ne_zero k₂').symm
        simp only [hne, ↓reduceDIte]
        rfl
    | succ k₁' =>
      cases k₂ using Fin.cases with
      | zero =>
        change Matrix.fromBlocks _ 0 0 _
          (e.symm (e (Sum.inr (blockEquiv rest ⟨k₁', i⟩)))) (e.symm (e (Sum.inl j))) = _
        rw [e.symm_apply_apply, e.symm_apply_apply]
        have hne : k₁'.succ ≠ (0 : Fin (rest.length + 1)) := Fin.succ_ne_zero k₁'
        simp only [hne, ↓reduceDIte]
        rfl
      | succ k₂' =>
        change Matrix.fromBlocks _ 0 0 _
          (e.symm (e (Sum.inr (blockEquiv rest ⟨k₁', i⟩))))
          (e.symm (e (Sum.inr (blockEquiv rest ⟨k₂', j⟩)))) = _
        rw [e.symm_apply_apply, e.symm_apply_apply]
        rw [Matrix.fromBlocks_apply₂₂, ih k₁' k₂' i j]
        by_cases hk : k₁' = k₂'
        · subst hk
          simp only [↓reduceDIte]
          rfl
        · have hne : k₁'.succ ≠ k₂'.succ := fun h => hk (Fin.succ_inj.mp h)
          simp only [hk, hne, ↓reduceDIte]

private def blockVec {F : Type u} [CommRing F] (fs : List (Polynomial F))
    (k : Fin fs.length) (v : Fin (fs[k.val]'(k.isLt)).natDegree → F) :
    Fin (fs.map Polynomial.natDegree).sum → F := fun idx =>
  let p := (blockEquiv fs).symm idx
  if h : p.fst = k then v (h ▸ p.snd) else 0

private lemma blockVec_blockEquiv {F : Type u} [CommRing F] (fs : List (Polynomial F))
    (k l : Fin fs.length) (v : Fin (fs[k.val]'(k.isLt)).natDegree → F)
    (i : Fin (fs[l.val]'(l.isLt)).natDegree) :
    blockVec fs k v (blockEquiv fs ⟨l, i⟩) = if h : l = k then v (h ▸ i) else 0 :=
  congrArg (fun p : (m : Fin fs.length) × Fin (fs[m.val]'(m.isLt)).natDegree =>
    if h : p.fst = k then v (h ▸ p.snd) else 0) ((blockEquiv fs).symm_apply_apply ⟨l, i⟩)

private lemma companionBlockDiag_mulVec_blockVec {F : Type u} [CommRing F]
    (fs : List (Polynomial F))
    (k : Fin fs.length) (v : Fin (fs[k.val]'(k.isLt)).natDegree → F) :
    (companionBlockDiag fs).mulVec (blockVec fs k v) =
      blockVec fs k ((companionMat (fs[k.val]'(k.isLt)).natDegree
        (fs[k.val]'(k.isLt))).mulVec v) := by
  refine funext fun idx => ?_
  obtain ⟨⟨l, i⟩, rfl⟩ := (blockEquiv fs).surjective idx
  rw [blockVec_blockEquiv, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (blockEquiv fs)]
  rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · by_cases hlk : l = k
    · subst hlk
      simp only [↓reduceDIte]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [companionBlockDiag_apply_blockEquiv, blockVec_blockEquiv]
      simp only [↓reduceDIte]
    · simp only [hlk, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [companionBlockDiag_apply_blockEquiv]
      simp only [hlk, ↓reduceDIte, zero_mul]
  · intro m _ hmk
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [blockVec_blockEquiv]
    simp only [hmk, ↓reduceDIte, mul_zero]

private lemma aeval_companionBlockDiag_mulVec_blockVec {F : Type u} [CommRing F]
    (fs : List (Polynomial F))
    (p : Polynomial F) (k : Fin fs.length) (v : Fin (fs[k.val]'(k.isLt)).natDegree → F) :
    (Polynomial.aeval (companionBlockDiag fs) p).mulVec (blockVec fs k v) =
      blockVec fs k ((Polynomial.aeval
        (companionMat (fs[k.val]'(k.isLt)).natDegree (fs[k.val]'(k.isLt))) p).mulVec v) := by
  have hpow : ∀ m : ℕ, ((companionBlockDiag fs) ^ m).mulVec (blockVec fs k v) =
      blockVec fs k (((companionMat (fs[k.val]'(k.isLt)).natDegree
        (fs[k.val]'(k.isLt))) ^ m).mulVec v) := by
    intro m
    induction m with
    | zero => simp only [pow_zero, Matrix.one_mulVec]
    | succ m ih =>
      rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih,
        companionBlockDiag_mulVec_blockVec]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Matrix.add_mulVec, Matrix.add_mulVec, hp, hq]
    ext idx
    simp only [Pi.add_apply, blockVec]
    split_ifs
    · rfl
    · simp only [add_zero]
  | monomial m a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.one_mul, Matrix.smul_mulVec, Matrix.smul_mulVec, hpow m]
    ext idx
    simp only [Pi.smul_apply, blockVec]
    split_ifs
    · rfl
    · simp only [smul_zero]

private lemma charpoly_companionBlockDiag {F : Type u} [Field F]
    (fs : List (Polynomial F)) (hmonic : ∀ f ∈ fs, f.Monic)
    (hdeg : ∀ f ∈ fs, 1 ≤ f.natDegree) :
    (companionBlockDiag fs).charpoly = fs.prod := by
  induction fs with
  | nil =>
    rw [List.prod_nil]
    exact @Matrix.charpoly_isEmpty _ _ _ _ _ Fin.isEmpty _
  | cons f rest ih =>
    let blk := Matrix.fromBlocks (companionMat f.natDegree f) 0 0 (companionBlockDiag rest)
    let e : Fin f.natDegree ⊕ Fin (rest.map Polynomial.natDegree).sum ≃
        Fin ((f :: rest).map Polynomial.natDegree).sum :=
      finSumFinEquiv (m := f.natDegree) (n := (rest.map Polynomial.natDegree).sum)
    have hcb : companionBlockDiag (f :: rest) = blk.submatrix e.symm e.symm :=
      companionBlockDiag_cons_eq_fromBlocks f rest
    have hcm : (blk.submatrix e.symm e.symm).charmatrix = blk.charmatrix.submatrix e.symm e.symm :=
      by simpa only [Matrix.reindex_apply] using Matrix.charmatrix_reindex e (M := blk)
    rw [hcb]
    change (blk.submatrix e.symm e.symm).charmatrix.det = (f :: rest).prod
    rw [hcm, Matrix.det_submatrix_equiv_self, Matrix.charmatrix_fromBlocks,
      Matrix.map_zero Polynomial.C (map_zero _), neg_zero,
      Matrix.map_zero Polynomial.C (map_zero _), neg_zero,
      Matrix.det_fromBlocks_zero₁₂, List.prod_cons]
    have h1 : (Matrix.charmatrix (companionMat f.natDegree f)).det = f :=
      (charpoly_and_minpoly_companionMat (hmonic f (List.mem_cons_self ..)) rfl).left
    have h2 : (Matrix.charmatrix (companionBlockDiag rest)).det = rest.prod :=
      ih (fun g hg => hmonic g (List.mem_cons_of_mem f hg))
        (fun g hg => hdeg g (List.mem_cons_of_mem f hg))
    rw [h1, h2]

private lemma charpoly_eq_of_isConj {F : Type u} [CommRing F] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) F} (h : IsConj A B) :
    A.charpoly = B.charpoly := by
  rcases h with ⟨c, hc⟩
  have hB : B = c.val * A * c⁻¹.val := by
    rw [hc.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [hB, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

private def conjAlgEquiv {F : Type u} [CommRing F] {n : ℕ}
    (c : (Matrix (Fin n) (Fin n) F)ˣ) :
    Matrix (Fin n) (Fin n) F ≃ₐ[F] Matrix (Fin n) (Fin n) F where
  toFun X := c.val * X * c⁻¹.val
  invFun Y := c⁻¹.val * Y * c.val
  left_inv X := by
    calc c⁻¹.val * (c.val * X * c⁻¹.val) * c.val
        = (c⁻¹.val * c.val) * X * (c⁻¹.val * c.val) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [Units.inv_mul, Matrix.one_mul, Matrix.mul_one]
  right_inv Y := by
    calc c.val * (c⁻¹.val * Y * c.val) * c⁻¹.val
        = (c.val * c⁻¹.val) * Y * (c.val * c⁻¹.val) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
  map_mul' X Y := by
    calc c.val * (X * Y) * c⁻¹.val
        = c.val * X * (c⁻¹.val * c.val) * Y * c⁻¹.val := by
          rw [Units.inv_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (c.val * X * c⁻¹.val) * (c.val * Y * c⁻¹.val) := by simp only [Matrix.mul_assoc]
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by simp only [Matrix.mul_smul, Matrix.smul_mul]

private lemma minpoly_eq_of_isConj {F : Type u} [Field F] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) F} (h : IsConj A B) :
    minpoly F A = minpoly F B := by
  rcases h with ⟨c, hc⟩
  have hφA : conjAlgEquiv c A = B := by
    change c.val * A * c⁻¹.val = B
    rw [hc.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [← hφA]
  exact (minpoly.algEquiv_eq (conjAlgEquiv c) A).symm

/-- Complete specification of `invariantFactors F A`: RCF validity, product `= A.charpoly`, and
last invariant factor `= minpoly F A` (for `1 ≤ n`). -/
theorem invariantFactors_spec (F : Type u) [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    IsRCFList A (invariantFactors F A) ∧
    (invariantFactors F A).prod = A.charpoly ∧
    (1 ≤ n → (invariantFactors F A).getLast? = some (minpoly F A)) := by
  have hrcf : IsRCFList A (invariantFactors F A) := (existsUnique_rcfList F A).choose_spec.left
  set fs := invariantFactors F A
  rcases hrcf with ⟨hmonic, hdeg, hsum, hchain, hsim⟩
  have hcp : fs.prod = A.charpoly := by
    rw [charpoly_eq_of_isConj hsim, ← charpoly_companionBlockDiag fs hmonic hdeg]
    have hcm : Matrix.charmatrix
        ((companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm)) =
        (Matrix.charmatrix (companionBlockDiag fs)).submatrix
          (finCongr hsum).symm (finCongr hsum).symm := by
      have h := Matrix.charmatrix_reindex (finCongr hsum) (M := companionBlockDiag fs)
      simpa only [Matrix.reindex_apply, finCongr_symm] using h
    change (Matrix.charmatrix _).det = (Matrix.charmatrix _).det
    rw [hcm, Matrix.det_submatrix_equiv_self]
  refine ⟨⟨hmonic, hdeg, hsum, hchain, hsim⟩, hcp, fun hn => ?_⟩
  have hne : fs ≠ [] := by
    intro h0
    rw [h0, List.map_nil, List.sum_nil] at hsum
    omega
  rw [List.getLast?_eq_some_getLast hne]
  congr 1
  symm
  set g := fs.getLast hne
  have hg_mem : g ∈ fs := List.getLast_mem hne
  have hg_monic : g.Monic := hmonic g hg_mem
  have hC_min : minpoly F (companionBlockDiag fs) = g := by
    symm
    apply minpoly.unique' F (companionBlockDiag fs) hg_monic
    · ext r c
      obtain ⟨⟨k, i⟩, rfl⟩ := (blockEquiv fs).surjective c
      have hv : (Polynomial.aeval (companionBlockDiag fs) g).mulVec
          (blockVec fs k (Pi.single i 1)) = 0 := by
        rw [aeval_companionBlockDiag_mulVec_blockVec]
        have hdvd : fs[k.val]'(k.isLt) ∣ g := by
          have hg_eq : g = fs[fs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
              Nat.zero_lt_one) := List.getLast_eq_getElem hne
          rw [hg_eq]
          exact isChain_dvd_getElem hchain (by omega) _
        rcases hdvd with ⟨q, hq⟩
        rw [hq, map_mul, aeval_companionMat_self (hdeg _ (List.getElem_mem k.isLt))
          (hmonic _ (List.getElem_mem k.isLt)) rfl, zero_mul, Matrix.zero_mulVec]
        ext idx
        simp only [blockVec, Pi.zero_apply, dite_eq_ite, ite_self]
      have hcol := congrFun hv r
      have hbv : blockVec fs k (Pi.single i (1 : F)) = Pi.single (blockEquiv fs ⟨k, i⟩) 1 := by
        ext idx
        obtain ⟨⟨l, j⟩, rfl⟩ := (blockEquiv fs).surjective idx
        rw [blockVec_blockEquiv]
        by_cases hlk : l = k
        · subst hlk
          simp only [↓reduceDIte, Pi.single_apply, (blockEquiv fs).injective.eq_iff,
            Sigma.mk.inj_iff, true_and, heq_eq_eq]
        · have hne' : blockEquiv fs ⟨l, j⟩ ≠ blockEquiv fs ⟨k, i⟩ := fun h =>
            hlk (congrArg Sigma.fst ((blockEquiv fs).injective h))
          simp only [hlk, ↓reduceDIte, Pi.single_apply, hne', ↓reduceIte]
      rw [hbv, Matrix.mulVec_single_one] at hcol
      exact hcol
    · intro q hq
      by_cases hq0 : q = 0
      · exact Or.inl hq0
      · right
        intro haeval
        have hlast : fs.length - 1 < fs.length :=
          Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
        let k₀ : Fin fs.length := ⟨fs.length - 1, hlast⟩
        have hgk : fs[k₀.val]'(k₀.isLt) = g := (List.getLast_eq_getElem hne).symm
        have haeval_k : Polynomial.aeval
            (companionMat (fs[k₀.val]'(k₀.isLt)).natDegree (fs[k₀.val]'(k₀.isLt))) q = 0 := by
          ext i j
          have hv := aeval_companionBlockDiag_mulVec_blockVec fs q k₀ (Pi.single j 1)
          rw [haeval, Matrix.zero_mulVec] at hv
          have hi := congrFun hv (blockEquiv fs ⟨k₀, i⟩)
          rw [blockVec_blockEquiv, Matrix.mulVec_single_one] at hi
          simpa only [↓reduceDIte, Matrix.col_apply, Pi.zero_apply, Matrix.zero_apply] using hi.symm
        have hdvd : minpoly F (companionMat (fs[k₀.val]'(k₀.isLt)).natDegree
            (fs[k₀.val]'(k₀.isLt))) ∣ q := minpoly.dvd F _ haeval_k
        rw [(charpoly_and_minpoly_companionMat (hmonic _ (List.getElem_mem k₀.isLt)) rfl).right,
          hgk] at hdvd
        exact not_lt_of_ge (Polynomial.degree_le_of_dvd hdvd hq0) hq
  rw [minpoly_eq_of_isConj hsim, ← hC_min]
  have hre : (companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm) =
      Matrix.reindexAlgEquiv F F (finCongr hsum) (companionBlockDiag fs) := rfl
  rw [hre]
  exact minpoly.algEquiv_eq (Matrix.reindexAlgEquiv F F (finCongr hsum)) _

/-- Frobenius matrix-similarity classification (`iff`): two matrices over `F` are similar (`IsConj`)
iff they have identical invariant-factor lists. -/
theorem isConj_iff_invariantFactors_eq (F : Type u) [Field F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) :
    IsConj A B ↔ invariantFactors F A = invariantFactors F B := by
  have hA := (invariantFactors_spec F A).left
  have hB := (invariantFactors_spec F B).left
  constructor
  · intro hsim
    rcases hA with ⟨hmonic, hdeg, hsum, hchain, hAsim⟩
    have hBrcf : IsRCFList B (invariantFactors F A) :=
      ⟨hmonic, hdeg, hsum, hchain, hsim.symm.trans hAsim⟩
    exact ((existsUnique_rcfList F B).unique hB hBrcf).symm
  · intro heq
    rcases hA with ⟨_, _, hsumA, _, hAsim⟩
    rcases hB with ⟨_, _, hsumB, _, hBsim⟩
    have hmat : ∀ (fs₁ fs₂ : List (Polynomial F))
        (hs₁ : (fs₁.map Polynomial.natDegree).sum = n)
        (hs₂ : (fs₂.map Polynomial.natDegree).sum = n),
        fs₁ = fs₂ →
        (companionBlockDiag fs₁).submatrix (finCongr hs₁.symm) (finCongr hs₁.symm) =
        (companionBlockDiag fs₂).submatrix (finCongr hs₂.symm) (finCongr hs₂.symm) := by
      rintro fs₁ _ hs₁ hs₂ rfl
      rfl
    rw [hmat _ _ hsumA hsumB heq] at hAsim
    exact hAsim.trans hBsim.symm

private lemma isConj_map {F : Type u} {K : Type v} [CommRing F] [CommRing K]
    (φ : F →+* K) {n : ℕ} {A B : Matrix (Fin n) (Fin n) F} (h : IsConj A B) :
    IsConj (A.map φ) (B.map φ) := by
  rcases h with ⟨c, hc⟩
  exact ⟨Units.map (RingHom.mapMatrix φ).toMonoidHom c, by
    change c.val.map φ * A.map φ = B.map φ * c.val.map φ
    rw [← Matrix.map_mul, ← Matrix.map_mul, hc.eq]⟩

private lemma companionBlockDiag_map {F : Type u} {K : Type v} [Field F] [Field K]
    (φ : F →+* K) (fs : List (Polynomial F))
    (hsum : ((fs.map (Polynomial.map φ)).map Polynomial.natDegree).sum =
      (fs.map Polynomial.natDegree).sum) :
    (companionBlockDiag (fs.map (Polynomial.map φ))).submatrix
        (finCongr hsum.symm) (finCongr hsum.symm) =
      (companionBlockDiag fs).map φ := by
  induction fs with
  | nil =>
    ext i j
    exact Fin.elim0 i
  | cons f rest ih =>
    have hf_deg : (f.map φ).natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective φ.injective f
    have hrest_sum : ((rest.map (Polynomial.map φ)).map Polynomial.natDegree).sum =
        (rest.map Polynomial.natDegree).sum := by
      simp only [List.map_cons, List.sum_cons, hf_deg] at hsum
      omega
    ext i j
    change companionBlockDiag (f.map φ :: rest.map (Polynomial.map φ))
        (Fin.cast hsum.symm i) (Fin.cast hsum.symm j) =
      φ (companionBlockDiag (f :: rest) i j)
    rw [companionBlockDiag_cons_apply, companionBlockDiag_cons_apply]
    have hival : (Fin.cast hsum.symm i).val = i.val := rfl
    have hjval : (Fin.cast hsum.symm j).val = j.val := rfl
    by_cases hi : i.val < f.natDegree
    · have hi' : (Fin.cast hsum.symm i).val < (f.map φ).natDegree := by
        rw [hival, hf_deg]
        exact hi
      by_cases hj : j.val < f.natDegree
      · have hj' : (Fin.cast hsum.symm j).val < (f.map φ).natDegree := by
          rw [hjval, hf_deg]
          exact hj
        simp only [hi, hj, hi', hj', ↓reduceDIte]
        simp only [companionMat, Matrix.of_apply, hival, hjval, hf_deg, map_add, apply_ite φ,
          map_one, map_zero, map_neg, Polynomial.coeff_map]
      · have hj' : ¬ (Fin.cast hsum.symm j).val < (f.map φ).natDegree := by
          rw [hjval, hf_deg]
          exact hj
        simp only [hi, hj, hi', hj', ↓reduceDIte, map_zero]
    · have hi' : ¬ (Fin.cast hsum.symm i).val < (f.map φ).natDegree := by
        rw [hival, hf_deg]
        exact hi
      by_cases hj : j.val < f.natDegree
      · have hj' : (Fin.cast hsum.symm j).val < (f.map φ).natDegree := by
          rw [hjval, hf_deg]
          exact hj
        simp only [hi, hj, hi', hj', ↓reduceDIte, map_zero]
      · have hj' : ¬ (Fin.cast hsum.symm j).val < (f.map φ).natDegree := by
          rw [hjval, hf_deg]
          exact hj
        simp only [hi, hj, hi', hj', ↓reduceDIte]
        have hrec := congrFun (congrFun (ih hrest_sum)
          ⟨i.val - f.natDegree, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩)
          ⟨j.val - f.natDegree, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hj) j.isLt⟩
        simp only [Matrix.submatrix_apply, Matrix.map_apply, finCongr_apply] at hrec
        rw [← hrec]
        congr 1
        · exact Fin.ext (show (Fin.cast hsum.symm i).val - (f.map φ).natDegree =
            i.val - f.natDegree by rw [hival, hf_deg])
        · exact Fin.ext (show (Fin.cast hsum.symm j).val - (f.map φ).natDegree =
            j.val - f.natDegree by rw [hjval, hf_deg])

/-- Noether–Deuring / Frobenius field-extension descent (`iff`): for every field extension `K / F`
(finite or infinite, separable or inseparable), `A` and `B` are similar (`IsConj`) over `K` iff
they are similar over `F`. -/
theorem isConj_map_iff (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K]
    {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    IsConj (A.map (algebraMap F K)) (B.map (algebraMap F K)) ↔ IsConj A B := by
  let φ : F →+* K := algebraMap F K
  have hinv_map : ∀ M : Matrix (Fin n) (Fin n) F,
      invariantFactors K (M.map φ) = (invariantFactors F M).map (Polynomial.map φ) := by
    intro M
    have hM := (invariantFactors_spec F M).left
    rcases hM with ⟨hmonic, hdeg, hsum, hchain, hsim⟩
    set fs := invariantFactors F M
    have hmonic' : ∀ g ∈ fs.map (Polynomial.map φ), g.Monic := by
      intro g hg
      rcases List.mem_map.mp hg with ⟨f, hf, rfl⟩
      exact (hmonic f hf).map φ
    have hdeg' : ∀ g ∈ fs.map (Polynomial.map φ), 1 ≤ g.natDegree := by
      intro g hg
      rcases List.mem_map.mp hg with ⟨f, hf, rfl⟩
      rw [Polynomial.natDegree_map_eq_of_injective φ.injective]
      exact hdeg f hf
    have hsum' : ((fs.map (Polynomial.map φ)).map Polynomial.natDegree).sum = n := by
      rw [List.map_map]
      have hcongr : fs.map (Polynomial.natDegree ∘ Polynomial.map φ) =
          fs.map Polynomial.natDegree :=
        List.map_congr_left fun f _ => by
          change (f.map φ).natDegree = f.natDegree
          exact Polynomial.natDegree_map_eq_of_injective φ.injective f
      rw [hcongr, hsum]
    have hchain' : (fs.map (Polynomial.map φ)).IsChain (· ∣ ·) := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact Polynomial.map_dvd φ ((List.isChain_iff_getElem.mp hchain) i hi)
    have hsim' : IsConj (M.map φ)
        ((companionBlockDiag (fs.map (Polynomial.map φ))).submatrix
          (finCongr hsum'.symm) (finCongr hsum'.symm)) := by
      have h1 := isConj_map φ hsim
      have hcb := companionBlockDiag_map φ fs (hsum'.trans hsum.symm)
      have hsub : ((companionBlockDiag fs).submatrix (finCongr hsum.symm)
          (finCongr hsum.symm)).map φ =
          (companionBlockDiag (fs.map (Polynomial.map φ))).submatrix
            (finCongr hsum'.symm) (finCongr hsum'.symm) := by
        ext i j
        have hcb_ij := congrFun (congrFun hcb (finCongr hsum.symm i)) (finCongr hsum.symm j)
        simp only [Matrix.map_apply, Matrix.submatrix_apply, finCongr_apply] at hcb_ij ⊢
        rw [← hcb_ij]
        rfl
      rw [hsub] at h1
      exact h1
    exact (existsUnique_rcfList K (M.map φ)).unique
      (invariantFactors_spec K (M.map φ)).left ⟨hmonic', hdeg', hsum', hchain', hsim'⟩
  rw [isConj_iff_invariantFactors_eq K, isConj_iff_invariantFactors_eq F,
    hinv_map A, hinv_map B]
  exact List.map_injective_iff.mpr (Polynomial.map_injective φ φ.injective) |>.eq_iff

private def intertwinerSubmodule {F : Type u} [Field F] {d₁ d₂ : ℕ}
    (C₁ : Matrix (Fin d₁) (Fin d₁) F) (C₂ : Matrix (Fin d₂) (Fin d₂) F) :
    Submodule F (Matrix (Fin d₁) (Fin d₂) F) where
  carrier := {Y | C₁ * Y = Y * C₂}
  add_mem' := fun {X Y} hX hY => by
    change C₁ * (X + Y) = (X + Y) * C₂
    rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
  zero_mem' := by
    change C₁ * 0 = 0 * C₂
    rw [Matrix.mul_zero, Matrix.zero_mul]
  smul_mem' := fun c {X} hX => by
    change C₁ * (c • X) = (c • X) * C₂
    rw [Matrix.mul_smul, Matrix.smul_mul, hX]

private noncomputable def finPoly {F : Type u} [CommRing F] {d : ℕ} (a : Fin d → F) :
    Polynomial F :=
  ∑ j : Fin d, Polynomial.C (a j) * Polynomial.X ^ j.val

private lemma finPoly_add {F : Type u} [CommRing F] {d : ℕ} (a b : Fin d → F) :
    finPoly (a + b) = finPoly a + finPoly b := by
  unfold finPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, map_add, add_mul]

private lemma finPoly_smul {F : Type u} [CommRing F] {d : ℕ} (c : F) (a : Fin d → F) :
    finPoly (c • a) = Polynomial.C c * finPoly a := by
  unfold finPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

private lemma finPoly_coeff_lt {F : Type u} [CommRing F] {d : ℕ} (a : Fin d → F) (j : Fin d) :
    (finPoly a).coeff j.val = a j := by
  simp only [finPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma finPoly_coeff_ge {F : Type u} [CommRing F] {d : ℕ} (a : Fin d → F)
    {k : ℕ} (hk : d ≤ k) : (finPoly a).coeff k = 0 := by
  simp only [finPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hne : k ≠ j.val := by omega
  simp only [hne, ↓reduceIte]

private lemma finPoly_eq_of_coeff_zero {F : Type u} [CommRing F] {d : ℕ}
    (p : Polynomial F) (hp : ∀ k : ℕ, d ≤ k → p.coeff k = 0) :
    finPoly (fun j : Fin d => p.coeff j.val) = p := by
  ext k
  by_cases hk : k < d
  · exact finPoly_coeff_lt (fun j : Fin d => p.coeff j.val) ⟨k, hk⟩
  · rw [finPoly_coeff_ge _ (not_lt.mp hk), hp k (not_lt.mp hk)]

private lemma natDegree_finPoly_lt {F : Type u} [Field F] {d : ℕ} (hd : 0 < d) (a : Fin d → F) :
    (finPoly a).natDegree < d := by
  have hle : ∀ s : Finset (Fin d),
      (∑ j ∈ s, Polynomial.C (a j) * Polynomial.X ^ j.val).natDegree < d := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty, Polynomial.natDegree_zero]
      exact hd
    | cons b s hb ih =>
      rw [Finset.sum_cons]
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
        (max_lt (lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le (a b) b.val) b.isLt) ih)
  exact hle Finset.univ

private lemma coeff_modByMonic_eq_zero_of_le {R : Type*} [CommRing R] [Nontrivial R]
    (p m : Polynomial R) (hm : m.Monic) {k : ℕ} (hk : m.natDegree ≤ k) :
    (p %ₘ m).coeff k = 0 := by
  by_cases hr0 : p %ₘ m = 0
  · rw [hr0, Polynomial.coeff_zero]
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hdeg_lt : (p %ₘ m).degree < (m.natDegree : WithBot ℕ) := by
      have := Polynomial.degree_modByMonic_lt p hm
      rwa [Polynomial.degree_eq_natDegree hm.ne_zero] at this
    exact lt_of_lt_of_le ((Polynomial.natDegree_lt_iff_degree_lt hr0).mpr hdeg_lt) hk

private lemma aeval_mem_adjoin_singleton {F : Type u} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (p : Polynomial F) :
    Polynomial.aeval A p ∈ Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F)) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨p, rfl⟩

private lemma fin_sum_natDegree_eq_sum_map {F : Type u} [Semiring F] (fs : List (Polynomial F)) :
    ∑ k : Fin fs.length, (fs[k.val]'(k.isLt)).natDegree = (fs.map Polynomial.natDegree).sum := by
  have hmap : fs.map Polynomial.natDegree =
      List.ofFn fun k : Fin fs.length => (fs[k.val]'(k.isLt)).natDegree := by
    refine List.ext_getElem (by simp only [List.length_map, List.length_ofFn]) fun i _ _ => ?_
    simp only [List.getElem_map, List.getElem_ofFn]
  rw [hmap, List.sum_ofFn]

private lemma finrank_intertwiner_companionMat {F : Type u} [Field F] {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) {f₁ f₂ : Polynomial F}
    (hf₁ : f₁.Monic) (hf₂ : f₂.Monic) (hdeg₁ : f₁.natDegree = d₁) (hdeg₂ : f₂.natDegree = d₂)
    (hdvd : f₁ ∣ f₂ ∨ f₂ ∣ f₁) :
    Module.finrank F (intertwinerSubmodule (companionMat d₁ f₁) (companionMat d₂ f₂)) =
      min d₁ d₂ := by
  set C₁ := companionMat d₁ f₁
  set C₂ := companionMat d₂ f₂
  let L := intertwinerSubmodule C₁ C₂
  let K : Submodule F (Fin d₁ → F) := LinearMap.ker (Polynomial.aeval C₁ f₂).mulVecLin
  have hcol_rec : ∀ (Y : Matrix (Fin d₁) (Fin d₂) F), C₁ * Y = Y * C₂ →
      ∀ (j : Fin d₂), Y.mulVec (Pi.single j 1) =
        (C₁ ^ j.val).mulVec (Y.mulVec (Pi.single ⟨0, hd₂⟩ 1)) := by
    intro Y hY ⟨j, hj⟩
    induction j with
    | zero => simp only [pow_zero, Matrix.one_mulVec]
    | succ j ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih (Nat.lt_of_succ_lt hj), Matrix.mulVec_mulVec,
        hY, ← Matrix.mulVec_mulVec, companionMat_mulVec_single_lt f₂ j hj]
  have hsum_aeval : ∀ v : Fin d₁ → F,
      (Polynomial.aeval C₁ f₂).mulVec v =
        (C₁ ^ d₂).mulVec v + ∑ j : Fin d₂, f₂.coeff j.val • (C₁ ^ j.val).mulVec v := by
    intro v
    conv_lhs => rw [monic_eq_X_pow_add_sum hf₂ hdeg₂]
    rw [map_add, map_pow, Polynomial.aeval_X, map_sum, Matrix.add_mulVec, Matrix.sum_mulVec,
      ← Fin.sum_univ_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec]
  let φ : L ≃ₗ[F] K :=
    { toFun := fun Y => ⟨Y.val.mulVec (Pi.single ⟨0, hd₂⟩ 1), by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hsum_aeval]
        have hY : C₁ * Y.val = Y.val * C₂ := Y.property
        have hlast : (C₁ ^ d₂).mulVec (Y.val.mulVec (Pi.single ⟨0, hd₂⟩ 1)) =
            Y.val.mulVec (fun j : Fin d₂ => -f₂.coeff j.val) := by
          rw [show C₁ ^ d₂ = C₁ * C₁ ^ (d₂ - 1) by rw [← pow_succ', Nat.sub_add_cancel hd₂],
            ← Matrix.mulVec_mulVec, ← hcol_rec Y.val hY ⟨d₂ - 1, by omega⟩, Matrix.mulVec_mulVec,
            hY, ← Matrix.mulVec_mulVec, companionMat_mulVec_last hd₂ f₂]
        rw [hlast]
        ext i
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hcol_sum : ∑ j : Fin d₂, f₂.coeff j.val *
            ((C₁ ^ j.val).mulVec (Y.val.mulVec (Pi.single ⟨0, hd₂⟩ 1))) i =
            ∑ j : Fin d₂, Y.val i j * f₂.coeff j.val := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hcol_rec Y.val hY j, Matrix.mulVec_single_one, Matrix.col_apply, mul_comm]
        rw [hcol_sum]
        simp only [Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib, neg_add_cancel]⟩
      invFun := fun v => ⟨Matrix.of fun i j => ((C₁ ^ j.val).mulVec v.val) i, by
        let Y : Matrix (Fin d₁) (Fin d₂) F := Matrix.of fun i j => ((C₁ ^ j.val).mulVec v.val) i
        change C₁ * Y = Y * C₂
        have hcol_v : ∀ c : Fin d₂, Y.mulVec (Pi.single c 1) = (C₁ ^ c.val).mulVec v.val := by
          intro c
          ext r
          rw [Matrix.mulVec_single_one]
          rfl
        have hcol_e : ∀ (M : Matrix (Fin d₁) (Fin d₂) F) (i : Fin d₁) (j : Fin d₂),
            M i j = (M.mulVec (Pi.single j 1)) i := fun M i j => by
          rw [Matrix.mulVec_single_one, Matrix.col_apply]
        ext i j
        rw [hcol_e (C₁ * Y), hcol_e (Y * C₂), ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hcol_v j]
        by_cases hj : j.val + 1 < d₂
        · rw [companionMat_mulVec_single_lt f₂ j.val hj, hcol_v ⟨j.val + 1, hj⟩,
            Matrix.mulVec_mulVec, ← pow_succ']
        · have hj_eq : j = ⟨d₂ - 1, by omega⟩ :=
            Fin.ext (show j.val = d₂ - 1 by have := j.isLt; omega)
          rw [hj_eq, companionMat_mulVec_last hd₂ f₂, Matrix.mulVec_mulVec, ← pow_succ',
            Nat.sub_add_cancel hd₂]
          have hv : (C₁ ^ d₂).mulVec v.val +
              ∑ c : Fin d₂, f₂.coeff c.val • (C₁ ^ c.val).mulVec v.val = 0 := by
            rw [← hsum_aeval]
            exact v.property
          have hvi := congrFun hv i
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply] at hvi
          have hrhs : Y.mulVec (fun c : Fin d₂ => -f₂.coeff c.val) i =
              -(∑ c : Fin d₂, f₂.coeff c.val * ((C₁ ^ c.val).mulVec v.val) i) := by
            simp only [Y, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_neg,
              Finset.sum_neg_distrib]
            congr 1
            refine Finset.sum_congr rfl fun c _ => mul_comm _ _
          rw [hrhs]
          exact eq_neg_of_add_eq_zero_left hvi⟩
      map_add' := fun _ _ => by
        ext i
        simp only [Submodule.coe_add, Matrix.add_mulVec, Pi.add_apply]
      map_smul' := fun _ _ => by
        ext i
        simp only [Submodule.coe_smul, Matrix.smul_mulVec, RingHom.id_apply, Pi.smul_apply]
      left_inv := fun Y => by
        ext i j
        have h := congrFun (hcol_rec Y.val Y.property j) i
        rw [Matrix.mulVec_single_one] at h
        exact h.symm
      right_inv := fun v => by
        ext i
        change ((Matrix.of fun (r : Fin d₁) (c : Fin d₂) => ((C₁ ^ c.val).mulVec v.val) r).mulVec
          (Pi.single ⟨0, hd₂⟩ 1)) i = v.val i
        rw [Matrix.mulVec_single_one, Matrix.col_apply]
        simp only [Matrix.of_apply, pow_zero, Matrix.one_mulVec] }
  change Module.finrank F L = min d₁ d₂
  rw [LinearEquiv.finrank_eq φ]
  rcases hdvd with hd12 | hd21
  · have hle : d₁ ≤ d₂ := by
      rw [← hdeg₁, ← hdeg₂]
      exact Polynomial.natDegree_le_of_dvd hd12 hf₂.ne_zero
    rw [Nat.min_eq_left hle]
    rcases hd12 with ⟨q, hq⟩
    have hzero : Polynomial.aeval C₁ f₂ = 0 := by
      rw [hq, map_mul, aeval_companionMat_self hd₁ hf₁ hdeg₁, zero_mul]
    have htop : K = ⊤ := eq_top_iff.mpr fun v _ => by
      simp only [K, LinearMap.mem_ker, Matrix.mulVecLin_apply, hzero, Matrix.zero_mulVec]
    rw [htop, finrank_top, Module.finrank_fin_fun]
  · have hle : d₂ ≤ d₁ := by
      rw [← hdeg₁, ← hdeg₂]
      exact Polynomial.natDegree_le_of_dvd hd21 hf₁.ne_zero
    rw [Nat.min_eq_right hle]
    rcases hd21 with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := fun h0 => hf₁.ne_zero (by rw [hq, h0, mul_zero])
    have hq_deg : q.natDegree = d₁ - d₂ := by
      have h := congrArg Polynomial.natDegree hq
      rw [hf₂.natDegree_mul' hq_ne, hdeg₁, hdeg₂] at h
      omega
    let ψ : (Fin d₂ → F) →ₗ[F] K :=
      { toFun := fun a =>
          ⟨(Polynomial.aeval C₁ (q * finPoly a)).mulVec (Pi.single ⟨0, hd₁⟩ 1), by
            rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul,
              ← mul_assoc, ← hq, map_mul, aeval_companionMat_self hd₁ hf₁ hdeg₁, zero_mul,
              Matrix.zero_mulVec]⟩
        map_add' := fun a b => by
          ext i
          change ((Polynomial.aeval C₁ (q * finPoly (a + b))).mulVec _) i = _
          rw [finPoly_add, mul_add, map_add, Matrix.add_mulVec, Pi.add_apply]
          rfl
        map_smul' := fun c a => by
          ext i
          change ((Polynomial.aeval C₁ (q * finPoly (c • a))).mulVec _) i = _
          rw [finPoly_smul, ← mul_assoc, mul_comm q (Polynomial.C c), mul_assoc, map_mul,
            Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
            Matrix.smul_mulVec, Pi.smul_apply]
          rfl }
    have hψ_bij : Function.Bijective ψ := by
      constructor
      · intro a b hab
        have hsub : ψ (a - b) = 0 := by rw [map_sub, hab, sub_self]
        have hcoef_lt : ∀ k : ℕ, d₁ ≤ k → (q * finPoly (a - b)).coeff k = 0 := by
          intro k hk
          by_cases hh0 : finPoly (a - b) = 0
          · rw [hh0, mul_zero, Polynomial.coeff_zero]
          · apply Polynomial.coeff_eq_zero_of_natDegree_lt
            have hh_deg := natDegree_finPoly_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hd₂) (a - b)
            have hmul_deg := Polynomial.natDegree_mul_le (p := q) (q := finPoly (a - b))
            omega
        have hqh0 : q * finPoly (a - b) = 0 := by
          have hv := congrArg Subtype.val hsub
          dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk] at hv
          rw [aeval_companionMat_mulVec_zero_of_lt hd₁ f₁ _ hcoef_lt] at hv
          ext k
          by_cases hk : k < d₁
          · exact congrFun hv ⟨k, hk⟩
          · exact hcoef_lt k (not_lt.mp hk)
        have hh0 : finPoly (a - b) = 0 := (mul_eq_zero.mp hqh0).resolve_left hq_ne
        ext j
        have hj := congrArg (fun p : Polynomial F => p.coeff j.val) hh0
        rw [finPoly_coeff_lt, Polynomial.coeff_zero, Pi.sub_apply] at hj
        exact sub_eq_zero.mp hj
      · rintro ⟨v, hv⟩
        have hgv : (Polynomial.aeval C₁ (finPoly v)).mulVec (Pi.single ⟨0, hd₁⟩ 1) = v := by
          rw [aeval_companionMat_mulVec_zero_of_lt hd₁ f₁ _ (fun _ => finPoly_coeff_ge v)]
          ext i
          exact finPoly_coeff_lt v i
        have hf2g_kill : Polynomial.aeval C₁ (f₂ * finPoly v) = 0 :=
          aeval_companionMat_eq_zero_of_mulVec_zero hd₁ f₁ _ (by
            rw [map_mul, ← Matrix.mulVec_mulVec, hgv]
            exact hv)
        have hf1_dvd : f₁ ∣ f₂ * finPoly v := by
          have hd := minpoly.dvd F C₁ hf2g_kill
          rwa [(charpoly_and_minpoly_companionMat hf₁ hdeg₁).right] at hd
        rcases hf1_dvd with ⟨r, hr⟩
        have hq_dvd : q ∣ finPoly v :=
          ⟨r, mul_left_cancel₀ hf₂.ne_zero (by rw [← mul_assoc, ← hq, hr])⟩
        rcases hq_dvd with ⟨h, hh⟩
        have hh_lt : ∀ k : ℕ, d₂ ≤ k → h.coeff k = 0 := by
          intro k hk
          by_cases hh0 : h = 0
          · rw [hh0, Polynomial.coeff_zero]
          · apply Polynomial.coeff_eq_zero_of_natDegree_lt
            have hg_deg := natDegree_finPoly_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hd₁) v
            have hqh : q.natDegree + h.natDegree = (finPoly v).natDegree := by
              rw [hh, Polynomial.natDegree_mul hq_ne hh0]
            omega
        refine ⟨fun j => h.coeff j.val, ?_⟩
        ext i
        dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [finPoly_eq_of_coeff_zero h hh_lt, ← hh, hgv]
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective ψ hψ_bij), Module.finrank_fin_fun]

/-- G. Frobenius's (1878) exact centralizer dimension formula for
`Subalgebra.centralizer F ({A} : Set (Matrix (Fin n) (Fin n) F))` in terms of the degrees of the
invariant factors of `A` (valid for all `n ≥ 0`). -/
theorem finrank_matrixCentralizer (F : Type u) [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    let fs := invariantFactors F A
    Module.finrank F (Subalgebra.centralizer F ({A} : Set (Matrix (Fin n) (Fin n) F))) =
      ∑ k : Fin fs.length, (2 * (fs.length - 1 - k.val) + 1) * (fs[k.val]'(k.isLt)).natDegree := by
  dsimp only
  set fs := invariantFactors F A
  rcases (invariantFactors_spec F A).left with ⟨hmonic, hdeg, hsum, hchain, c, hc⟩
  set C := companionBlockDiag fs
  let φ : Matrix (Fin n) (Fin n) F ≃ₐ[F]
      Matrix (Fin (fs.map Polynomial.natDegree).sum) (Fin (fs.map Polynomial.natDegree).sum) F :=
    (conjAlgEquiv c).trans (Matrix.reindexAlgEquiv F F (finCongr hsum.symm))
  have hφA : φ A = C := by
    have h1 : conjAlgEquiv c A = C.submatrix (finCongr hsum.symm) (finCongr hsum.symm) := by
      change c.val * A * c⁻¹.val = _
      rw [hc.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    change Matrix.reindex (finCongr hsum.symm) (finCongr hsum.symm) (conjAlgEquiv c A) = C
    rw [h1, Matrix.reindex_apply, Matrix.submatrix_submatrix]
    ext i j
    simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.apply_symm_apply]
  have hmap_cent : Subalgebra.map φ.toAlgHom
      (Subalgebra.centralizer F ({A} : Set (Matrix (Fin n) (Fin n) F))) =
      Subalgebra.centralizer F ({C} : Set _) := by
    ext Y
    simp only [Subalgebra.mem_map, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff,
      forall_eq, AlgEquiv.coe_toAlgHom]
    constructor
    · rintro ⟨X, hX, rfl⟩
      rw [← hφA, ← map_mul, ← map_mul, hX]
    · intro hY
      refine ⟨φ.symm Y, ?_, φ.apply_symm_apply Y⟩
      apply φ.injective
      rw [map_mul, map_mul, hφA, φ.apply_symm_apply, hY]
  have hcent_eq : Module.finrank F (Subalgebra.centralizer F ({A} : Set _)) =
      Module.finrank F (Subalgebra.centralizer F ({C} : Set _)) := by
    have h := (Subalgebra.equivMapOfInjective
      (Subalgebra.centralizer F ({A} : Set _)) φ.toAlgHom φ.injective).toLinearEquiv.finrank_eq
    rwa [hmap_cent] at h
  rw [hcent_eq]
  let d : Fin fs.length → ℕ := fun k => (fs[k.val]'(k.isLt)).natDegree
  let Cblk : ∀ k : Fin fs.length, Matrix (Fin (d k)) (Fin (d k)) F := fun k =>
    companionMat (fs[k.val]'(k.isLt)).natDegree (fs[k.val]'(k.isLt))
  have hCmul : ∀ (M : Matrix _ _ F) (i j : Fin fs.length) (r : Fin (d i)) (c' : Fin (d j)),
      (C * M) (blockEquiv fs ⟨i, r⟩) (blockEquiv fs ⟨j, c'⟩) =
        ∑ y : Fin (d i), Cblk i r y * M (blockEquiv fs ⟨i, y⟩) (blockEquiv fs ⟨j, c'⟩) := by
    intro M i j r c'
    rw [Matrix.mul_apply, ← Equiv.sum_comp (blockEquiv fs), Fintype.sum_sigma,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · refine Finset.sum_congr rfl fun y _ => ?_
      simp only [C, companionBlockDiag_apply_blockEquiv, ↓reduceDIte, Cblk]
    · intro x _ hxi
      refine Finset.sum_eq_zero fun y _ => ?_
      simp only [C, companionBlockDiag_apply_blockEquiv, Ne.symm hxi, ↓reduceDIte, zero_mul]
  have hmulC : ∀ (M : Matrix _ _ F) (i j : Fin fs.length) (r : Fin (d i)) (c' : Fin (d j)),
      (M * C) (blockEquiv fs ⟨i, r⟩) (blockEquiv fs ⟨j, c'⟩) =
        ∑ y : Fin (d j), M (blockEquiv fs ⟨i, r⟩) (blockEquiv fs ⟨j, y⟩) * Cblk j y c' := by
    intro M i j r c'
    rw [Matrix.mul_apply, ← Equiv.sum_comp (blockEquiv fs), Fintype.sum_sigma,
      Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · refine Finset.sum_congr rfl fun y _ => ?_
      simp only [C, companionBlockDiag_apply_blockEquiv, ↓reduceDIte, Cblk]
    · intro x _ hxj
      refine Finset.sum_eq_zero fun y _ => ?_
      simp only [C, companionBlockDiag_apply_blockEquiv, hxj, ↓reduceDIte, mul_zero]
  let mkBlk : ((i : Fin fs.length) → (j : Fin fs.length) → intertwinerSubmodule (Cblk i) (Cblk j)) →
      Matrix (Fin (fs.map Polynomial.natDegree).sum) (Fin (fs.map Polynomial.natDegree).sum) F :=
    fun B => Matrix.of fun a b =>
      (B ((blockEquiv fs).symm a).fst ((blockEquiv fs).symm b).fst).val
        ((blockEquiv fs).symm a).snd ((blockEquiv fs).symm b).snd
  have hmkBlk_ev : ∀ B (k₁ k₂ : Fin fs.length)
      (r₁ : Fin (fs[k₁.val]'(k₁.isLt)).natDegree) (c₂ : Fin (fs[k₂.val]'(k₂.isLt)).natDegree),
      mkBlk B (blockEquiv fs ⟨k₁, r₁⟩) (blockEquiv fs ⟨k₂, c₂⟩) = (B k₁ k₂).val r₁ c₂ := by
    intro B k₁ k₂ r₁ c₂
    simp only [mkBlk, Matrix.of_apply]
    have h1 := congrArg (fun p : (m : Fin fs.length) × Fin (fs[m.val]'(m.isLt)).natDegree =>
      (B p.fst ((blockEquiv fs).symm (blockEquiv fs ⟨k₂, c₂⟩)).fst).val p.snd
        ((blockEquiv fs).symm (blockEquiv fs ⟨k₂, c₂⟩)).snd)
      ((blockEquiv fs).symm_apply_apply ⟨k₁, r₁⟩)
    have h2 := congrArg (fun q : (m : Fin fs.length) × Fin (fs[m.val]'(m.isLt)).natDegree =>
      (B k₁ q.fst).val r₁ q.snd)
      ((blockEquiv fs).symm_apply_apply ⟨k₂, c₂⟩)
    exact h1.trans h2
  let toBlk : Subalgebra.centralizer F ({C} : Set _) →
      (i : Fin fs.length) → (j : Fin fs.length) → intertwinerSubmodule (Cblk i) (Cblk j) :=
    fun Z i j =>
      ⟨Matrix.of fun r c' => Z.val (blockEquiv fs ⟨i, r⟩) (blockEquiv fs ⟨j, c'⟩), by
        have hZ : C * Z.val = Z.val * C :=
          (Subalgebra.mem_centralizer_iff (R := F)).mp Z.property C rfl
        ext r c'
        have hEntry := congrFun (congrFun hZ (blockEquiv fs ⟨i, r⟩)) (blockEquiv fs ⟨j, c'⟩)
        rw [hCmul, hmulC] at hEntry
        simpa only [Matrix.mul_apply, Matrix.of_apply] using hEntry⟩
  let Φ : Subalgebra.centralizer F ({C} : Set _) ≃ₗ[F]
      (i : Fin fs.length) → (j : Fin fs.length) → intertwinerSubmodule (Cblk i) (Cblk j) :=
    { toFun := toBlk
      invFun := fun B => ⟨mkBlk B, by
        rw [Subalgebra.mem_centralizer_iff]
        rintro _ rfl
        ext a b
        obtain ⟨⟨i, r⟩, rfl⟩ := (blockEquiv fs).surjective a
        obtain ⟨⟨j, c'⟩, rfl⟩ := (blockEquiv fs).surjective b
        rw [hCmul, hmulC]
        have hBij := congrFun (congrFun (B i j).property r) c'
        simp only [Matrix.mul_apply] at hBij
        simpa only [hmkBlk_ev] using hBij⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun Z => by
        ext a b
        obtain ⟨⟨i, r⟩, rfl⟩ := (blockEquiv fs).surjective a
        obtain ⟨⟨j, c'⟩, rfl⟩ := (blockEquiv fs).surjective b
        exact hmkBlk_ev (toBlk Z) i j r c'
      right_inv := fun B => by
        ext i j r c'
        exact hmkBlk_ev B i j r c' }
  rw [LinearEquiv.finrank_eq Φ, Module.finrank_pi_fintype]
  have hinner : ∀ i : Fin fs.length,
      Module.finrank F ((j : Fin fs.length) → intertwinerSubmodule (Cblk i) (Cblk j)) =
        ∑ j : Fin fs.length, d (min i j) := by
    intro i
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd_mono : ∀ a b : Fin fs.length, a ≤ b → d a ≤ d b := fun a b hab =>
      Polynomial.natDegree_le_of_dvd (isChain_dvd_getElem hchain hab b.isLt)
        (hmonic _ (List.getElem_mem b.isLt)).ne_zero
    have hmin_eq : min (d i) (d j) = d (min i j) := by
      rcases le_total i j with hij | hji
      · rw [min_eq_left hij, min_eq_left (hd_mono i j hij)]
      · rw [min_eq_right hji, min_eq_right (hd_mono j i hji)]
    rw [← hmin_eq]
    refine finrank_intertwiner_companionMat (hdeg _ (List.getElem_mem i.isLt))
      (hdeg _ (List.getElem_mem j.isLt)) (hmonic _ (List.getElem_mem i.isLt))
      (hmonic _ (List.getElem_mem j.isLt)) rfl rfl ?_
    rcases le_total i.val j.val with hij | hji
    · exact Or.inl (isChain_dvd_getElem hchain hij j.isLt)
    · exact Or.inr (isChain_dvd_getElem hchain hji i.isLt)
  simp_rw [hinner]
  have hsplit : ∀ i j : Fin fs.length, d (min i j) =
      (if i < j then d i else 0) + (if j < i then d j else 0) + (if i = j then d i else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [min_eq_left (le_of_lt hij), hij, lt_asymm hij, ne_of_lt hij, ↓reduceIte, add_zero]
    · simp only [min_self, lt_irrefl, ↓reduceIte, zero_add]
    · simp only [min_eq_right (le_of_lt hji), hji, lt_asymm hji, ne_of_gt hji, ↓reduceIte,
        zero_add, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hgt : ∑ i : Fin fs.length, ∑ j : Fin fs.length, (if i < j then d i else 0) =
      ∑ k : Fin fs.length, (fs.length - 1 - k.val) * d k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hfilt : Finset.univ.filter (fun j : Fin fs.length => i < j) = Finset.Ioi i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    rw [hfilt, Fin.card_Ioi]
  have hlt : ∑ i : Fin fs.length, ∑ j : Fin fs.length, (if j < i then d j else 0) =
      ∑ k : Fin fs.length, (fs.length - 1 - k.val) * d k := by
    rw [Finset.sum_comm]
    exact hgt
  have heq : ∑ i : Fin fs.length, ∑ j : Fin fs.length, (if i = j then d i else 0) =
      ∑ k : Fin fs.length, d k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hgt, hlt, heq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma finrank_adjoin_singleton_eq_natDegree_minpoly {F : Type u} [Field F] {n : ℕ}
    (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) F) :
    Module.finrank F (Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))) =
      (minpoly F A).natDegree := by
  set m := minpoly F A
  set d := m.natDegree
  have hm_monic : m.Monic := minpoly.monic (Matrix.isIntegral A)
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let φ : (Fin d → F) →ₗ[F] Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F)) :=
    { toFun := fun c => ⟨Polynomial.aeval A (finPoly c), aeval_mem_adjoin_singleton A _⟩
      map_add' := fun a b => by
        ext r s
        simp only [finPoly_add, map_add, Subalgebra.coe_add, Matrix.add_apply]
      map_smul' := fun t a => by
        ext r s
        simp only [finPoly_smul, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_mul, Matrix.one_mul, RingHom.id_apply, Subalgebra.coe_smul,
          Matrix.smul_apply] }
  have hbij : Function.Bijective φ := by
    constructor
    · intro a b hab
      have hsub : φ (a - b) = 0 := by rw [map_sub, hab, sub_self]
      have hp_aeval : Polynomial.aeval A (finPoly (a - b)) = 0 := congrArg Subtype.val hsub
      have hp0 : finPoly (a - b) = 0 := by
        by_contra hne
        have hle : d ≤ (finPoly (a - b)).natDegree :=
          Polynomial.natDegree_le_of_dvd (minpoly.dvd F A hp_aeval) hne
        have hd_pos : 0 < d := by
          by_contra hd0
          have hm1 : m = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm_monic (by omega)
          have haev : Polynomial.aeval A m = 0 := minpoly.aeval F A
          rw [hm1, map_one] at haev
          exact one_ne_zero haev
        have hlt := natDegree_finPoly_lt hd_pos (a - b)
        omega
      ext i
      have hi := congrArg (fun q : Polynomial F => q.coeff i.val) hp0
      rw [finPoly_coeff_lt, Polynomial.coeff_zero, Pi.sub_apply] at hi
      exact sub_eq_zero.mp hi
    · rintro ⟨B, hB⟩
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hB
      rcases hB with ⟨p, rfl⟩
      let r := p %ₘ m
      have hr_eval : Polynomial.aeval A r = Polynomial.aeval A p := by
        have h := congrArg (Polynomial.aeval A) (Polynomial.modByMonic_add_div p m)
        rw [map_add, map_mul, minpoly.aeval F A, zero_mul, add_zero] at h
        exact h
      refine ⟨fun i => r.coeff i.val, ?_⟩
      ext a b
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [finPoly_eq_of_coeff_zero r (fun _ => coeff_modByMonic_eq_zero_of_le p m hm_monic),
        hr_eval]
      rfl
  rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ hbij), Module.finrank_fin_fun]

/-- Complete nonderogatory (cyclic) matrix characterization (valid for all `n : ℕ`, including
`n = 0`): `minpoly = charpoly` iff `finrank Z(A) = n` iff every matrix commuting with `A` is a
polynomial in `A`. -/
theorem minpoly_eq_charpoly_iff (F : Type u) [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    (minpoly F A = A.charpoly ↔
      Module.finrank F (Subalgebra.centralizer F ({A} : Set (Matrix (Fin n) (Fin n) F))) = n) ∧
    (minpoly F A = A.charpoly ↔
      ∀ B : Matrix (Fin n) (Fin n) F,
        A * B = B * A → B ∈ Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hmc : minpoly F A = A.charpoly :=
      (minpoly_eq_one_of_subsingleton A).trans Matrix.charpoly_isEmpty.symm
    refine ⟨iff_of_true hmc Module.finrank_zero_of_subsingleton,
      iff_of_true hmc fun B _ => Subsingleton.elim B 0 ▸ Subalgebra.zero_mem _⟩
  have hspec := invariantFactors_spec F A
  have hcent := finrank_matrixCentralizer F A
  dsimp only at hcent
  set fs := invariantFactors F A
  rcases hspec with ⟨⟨hmonic, hdeg, hsum, _, _⟩, hprod, hlast⟩
  have hne : fs ≠ [] := fun h0 => by
    rw [h0, List.map_nil, List.sum_nil] at hsum
    omega
  have hlen_pos : 1 ≤ fs.length := List.length_pos_of_ne_nil hne
  have hmin_last : minpoly F A = fs[fs.length - 1]'(by omega) := by
    have h1 := hlast hn
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne] at h1
    exact (Option.some.inj h1).symm
  have hsum_fin : ∑ k : Fin fs.length, (fs[k.val]'(k.isLt)).natDegree = n :=
    (fin_sum_natDegree_eq_sum_map fs).trans hsum
  have hge_n : n ≤ Module.finrank F (Subalgebra.centralizer F ({A} : Set _)) := by
    rw [hcent]
    calc n = ∑ k : Fin fs.length, (fs[k.val]'(k.isLt)).natDegree := hsum_fin.symm
      _ ≤ ∑ k : Fin fs.length,
            (2 * (fs.length - 1 - k.val) + 1) * (fs[k.val]'(k.isLt)).natDegree :=
          Finset.sum_le_sum fun k _ => Nat.le_mul_of_pos_left _ (by omega)
  have hlen1_iff_min : minpoly F A = A.charpoly ↔ fs.length = 1 := by
    constructor
    · intro hmc
      have hdeg_min : (fs[fs.length - 1]'(by omega)).natDegree = n := by
        rw [← hmin_last, hmc, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      by_contra hlen
      have h0_lt : 0 < fs.length := by omega
      have h0_ne : (⟨0, h0_lt⟩ : Fin fs.length) ≠ ⟨fs.length - 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h
        dsimp only at this
        omega
      have htwo := Finset.sum_le_sum_of_subset
        (f := fun k : Fin fs.length => (fs[k.val]'(k.isLt)).natDegree)
        (Finset.subset_univ ({⟨0, h0_lt⟩, ⟨fs.length - 1, by omega⟩} : Finset (Fin fs.length)))
      rw [Finset.sum_pair h0_ne, hsum_fin] at htwo
      dsimp only at htwo
      have hdeg0 := hdeg _ (List.getElem_mem h0_lt)
      omega
    · intro hlen1
      rw [← hprod, hmin_last]
      obtain ⟨f, hfs_eq⟩ := List.length_eq_one_iff.mp hlen1
      simp only [hfs_eq, List.length_cons, List.length_nil, Nat.add_sub_cancel,
        List.getElem_cons_zero, List.prod_cons, List.prod_nil, mul_one]
  have hlen1_iff_cent :
      Module.finrank F (Subalgebra.centralizer F ({A} : Set _)) = n ↔ fs.length = 1 := by
    constructor
    · intro hdim
      by_contra hlen
      have h0_lt : 0 < fs.length := by omega
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun k : Fin fs.length =>
          (2 * (fs.length - 1 - k.val) + 1) * (fs[k.val]'(k.isLt)).natDegree)
        (Finset.mem_univ (⟨0, h0_lt⟩ : Fin fs.length))
      have hsplit' := Finset.add_sum_erase Finset.univ
        (fun k : Fin fs.length => (fs[k.val]'(k.isLt)).natDegree)
        (Finset.mem_univ (⟨0, h0_lt⟩ : Fin fs.length))
      rw [hsum_fin] at hsplit'
      have hrest_le : ∑ k ∈ Finset.univ.erase (⟨0, h0_lt⟩ : Fin fs.length),
            (fs[k.val]'(k.isLt)).natDegree ≤
          ∑ k ∈ Finset.univ.erase (⟨0, h0_lt⟩ : Fin fs.length),
            (2 * (fs.length - 1 - k.val) + 1) * (fs[k.val]'(k.isLt)).natDegree :=
        Finset.sum_le_sum fun k _ => Nat.le_mul_of_pos_left _ (by omega)
      have hdeg0 := hdeg _ (List.getElem_mem h0_lt)
      have hmul : 3 * (fs[0]'h0_lt).natDegree ≤
          (2 * (fs.length - 1 - 0) + 1) * (fs[0]'h0_lt).natDegree :=
        Nat.mul_le_mul_right _ (by omega)
      rw [hcent] at hdim
      dsimp only at hsplit hsplit'
      linarith
    · intro hlen1
      rw [hcent]
      refine (Finset.sum_congr rfl fun k _ => ?_).trans hsum_fin
      have hk0 : fs.length - 1 - k.val = 0 := by omega
      rw [hk0]
      simp only [mul_zero, zero_add, one_mul]
  have hfirst := hlen1_iff_min.trans hlen1_iff_cent.symm
  refine ⟨hfirst, ?_⟩
  have hle_alg : Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F)) ≤
      Subalgebra.centralizer F ({A} : Set _) := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    rfl
  constructor
  · intro hmc B hAB
    have hdim_adj :
        Module.finrank F (Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))).toSubmodule =
        Module.finrank F (Subalgebra.centralizer F ({A} : Set _)).toSubmodule := by
      change Module.finrank F (Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))) =
        Module.finrank F (Subalgebra.centralizer F ({A} : Set _))
      rw [finrank_adjoin_singleton_eq_natDegree_minpoly hn A, hmc,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hfirst.mp hmc]
    have hsub_eq := Submodule.eq_of_le_of_finrank_eq
      (S₁ := (Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))).toSubmodule)
      (S₂ := (Subalgebra.centralizer F ({A} : Set _)).toSubmodule) hle_alg hdim_adj
    have hBmem : B ∈ (Subalgebra.centralizer F ({A} : Set _)).toSubmodule := by
      rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      exact hAB
    rwa [← hsub_eq] at hBmem
  · intro hall
    have hfin_le : Module.finrank F (Subalgebra.centralizer F ({A} : Set _)) ≤
        Module.finrank F (Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))) :=
      Submodule.finrank_mono
        (s := (Subalgebra.centralizer F ({A} : Set _)).toSubmodule)
        (t := (Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))).toSubmodule)
        fun B hB => hall B ((Subalgebra.mem_centralizer_iff (R := F)).mp hB A rfl)
    rw [finrank_adjoin_singleton_eq_natDegree_minpoly hn A] at hfin_le
    have hmin_le : (minpoly F A).natDegree ≤ n := by
      have h := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A)
        (Matrix.charpoly_monic A).ne_zero
      rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
    exact hfirst.mpr (le_antisymm (le_trans hfin_le hmin_le) hge_n)

/-! ### 3. Gerstenhaber's (1961) commuting theorem & Schur–Jacobson's (1905/1944) sharp bound -/

private lemma finrank_le_card_of_surjective_fin {F : Type u} [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] {ι : Type*} [Fintype ι]
    (f : (ι → F) →ₗ[F] V) (hsurj : Function.Surjective f) :
    Module.finrank F V ≤ Fintype.card ι := by
  have htop : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hle : Module.finrank F (LinearMap.range f) ≤ Module.finrank F (ι → F) :=
    LinearMap.finrank_range_le f
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at hle
  exact hle

private lemma adjoin_comm_of_comm {F : Type u} [Field F] {n : ℕ}
    {s : Set (Matrix (Fin n) (Fin n) F)} (hcomm : ∀ X ∈ s, ∀ Y ∈ s, X * Y = Y * X) :
    ∀ X ∈ Algebra.adjoin F s, ∀ Y ∈ Algebra.adjoin F s, X * Y = Y * X := by
  have h1 : ∀ X ∈ s, ∀ Y ∈ Algebra.adjoin F s, X * Y = Y * X := by
    intro X hX Y hY
    refine Algebra.adjoin_induction
      (p := fun Y _ => X * Y = Y * X)
      (fun Z hZ => hcomm X hX Z hZ)
      (fun r => by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul])
      (fun Y₁ Y₂ _ _ h₁ h₂ => by rw [Matrix.mul_add, Matrix.add_mul, h₁, h₂])
      (fun Y₁ Y₂ _ _ h₁ h₂ => by
        rw [← Matrix.mul_assoc, h₁, Matrix.mul_assoc, h₂, ← Matrix.mul_assoc])
      hY
  intro X hX Y hY
  refine Algebra.adjoin_induction
    (p := fun X _ => X * Y = Y * X)
    (fun Z hZ => h1 Z hZ Y hY)
    (fun r => by
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul])
    (fun X₁ X₂ _ _ h₁ h₂ => by rw [Matrix.add_mul, Matrix.mul_add, h₁, h₂])
    (fun X₁ X₂ _ _ h₁ h₂ => by
      rw [Matrix.mul_assoc, h₂, ← Matrix.mul_assoc, h₁, Matrix.mul_assoc])
    hX

private abbrev subalgebraCommRing {F : Type u} [Field F] {N : ℕ}
    {R : Subalgebra F (Matrix (Fin N) (Fin N) F)}
    (hcomm : ∀ X ∈ R, ∀ Y ∈ R, X * Y = Y * X) : CommRing R :=
  { (inferInstance : Ring R) with
    mul_comm := fun X Y => Subtype.ext (hcomm X.val X.property Y.val Y.property) }

private lemma wadsworth_charpoly_annihilates {F : Type u} [Field F] {N s : ℕ}
    {A B : Matrix (Fin N) (Fin N) F}
    {R S : Subalgebra F (Matrix (Fin N) (Fin N) F)}
    (hR_comm : ∀ X ∈ R, ∀ Y ∈ R, X * Y = Y * X)
    (hS_comm : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X)
    (hR_le_S : R ≤ S) (hA_mem : ∀ p : Polynomial F, Polynomial.aeval A p ∈ R)
    (hB_mem : B ∈ S) (inc : R →+* S) (hinc : ∀ x : R, (inc x).val = x.val)
    (ev : Polynomial R →+* S)
    (hev_C : ∀ x : R, ev (Polynomial.C x) = inc x) (hev_X : ev Polynomial.X = ⟨B, hB_mem⟩)
    (g : Fin s → Polynomial F) (hg_dvd : ∀ k₁ k₂ : Fin s, k₁ ≤ k₂ → g k₂ ∣ g k₁)
    (v : Fin s → (Fin N → F))
    (hv_ann : ∀ k : Fin s, (Polynomial.aeval A (g k)).mulVec (v k) = 0)
    (hv_gen : ∀ u : Fin N → F, ∃ p : Fin s → Polynomial F,
      u = ∑ k : Fin s, (Polynomial.aeval A (p k)).mulVec (v k))
    (rmat : Fin s → Fin s → R)
    (hrmat : ∀ j : Fin s, B.mulVec (v j) = ∑ i : Fin s, (rmat j i).val.mulVec (v i))
    (m : ℕ) (hm : m ≤ s) :
    letI : CommRing R := subalgebraCommRing hR_comm
    let fm : Polynomial F := if h : m < s then g ⟨m, h⟩ else 1
    let Mmat : Matrix (Fin m) (Fin m) (Polynomial R) :=
      Matrix.charmatrix (Matrix.of fun j i : Fin m =>
        rmat ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)
    Polynomial.aeval A fm * (ev Mmat.det).val = 0 := by
  let _ : CommRing R := subalgebraCommRing hR_comm
  let _ : CommRing S := subalgebraCommRing hS_comm
  intro fm Mmat
  let Afm : Matrix (Fin N) (Fin N) F := Polynomial.aeval A fm
  have hAfm_mem : Afm ∈ R := hA_mem fm
  let w : Fin s → (Fin N → F) := fun j => Afm.mulVec (v j)
  have hw_zero : ∀ i : Fin s, m ≤ i.val → w i = 0 := by
    intro i hi
    have hm_lt : m < s := lt_of_le_of_lt hi i.isLt
    rcases hg_dvd ⟨m, hm_lt⟩ i hi with ⟨q, hq⟩
    change (Polynomial.aeval A fm).mulVec (v i) = 0
    rw [show fm = g ⟨m, hm_lt⟩ by simp only [fm, hm_lt, ↓reduceDIte], hq, mul_comm, map_mul,
      ← Matrix.mulVec_mulVec, hv_ann i, Matrix.mulVec_zero]
  have hsys : ∀ j : Fin m,
      ∑ i : Fin m, (ev (Mmat j i)).val.mulVec (w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) = 0 := by
    intro j
    let j' : Fin s := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
    have hBw : B.mulVec (w j') =
        ∑ i : Fin m, (rmat j' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩).val.mulVec
          (w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) := by
      have hfull : B.mulVec (w j') = ∑ i : Fin s, (rmat j' i).val.mulVec (w i) := by
        rw [Matrix.mulVec_mulVec, hS_comm B hB_mem Afm (hR_le_S hAfm_mem),
          ← Matrix.mulVec_mulVec, hrmat j', Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_mulVec, hR_comm Afm hAfm_mem (rmat j' i).val (rmat j' i).property,
          ← Matrix.mulVec_mulVec]
      let term : ℕ → (Fin N → F) := fun k =>
        if hk : k < s then (rmat j' ⟨k, hk⟩).val.mulVec (w ⟨k, hk⟩) else 0
      rw [hfull]
      have hs_eq : ∑ i : Fin s, (rmat j' i).val.mulVec (w i) = ∑ k ∈ Finset.range s, term k := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ => by simp only [term, i.isLt, ↓reduceDIte]
      have hm_eq : ∑ i : Fin m, (rmat j' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩).val.mulVec
          (w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) = ∑ k ∈ Finset.range m, term k := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ => by
          simp only [term, Nat.lt_of_lt_of_le i.isLt hm, ↓reduceDIte]
      rw [hs_eq, hm_eq]
      symm
      refine Finset.sum_subset (Finset.range_mono hm) fun k hk hkm => ?_
      have hks : k < s := Finset.mem_range.mp hk
      have hge : m ≤ k := not_lt.mp (by simpa only [Finset.mem_range] using hkm)
      simp only [term, hks, ↓reduceDIte, hw_zero ⟨k, hks⟩ hge, Matrix.mulVec_zero]
    have hterm : ∀ i : Fin m, (ev (Mmat j i)).val =
        (if j = i then B else 0) - (rmat j' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩).val := by
      intro i
      by_cases hji : j = i
      · subst hji
        simp only [Mmat, Matrix.charmatrix_apply_eq, Matrix.of_apply, map_sub, hev_X, hev_C,
          Subalgebra.coe_sub, ↓reduceIte, hinc, j']
      · simp only [Mmat, Matrix.charmatrix_apply_ne _ _ _ hji, Matrix.of_apply, map_neg, hev_C,
          Subalgebra.coe_neg, hji, ↓reduceIte, zero_sub, hinc, j']
    simp_rw [hterm, Matrix.sub_mulVec]
    rw [Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp only [↓reduceIte, j', hBw, sub_self]
    · intro i _ hij
      simp only [Ne.symm hij, ↓reduceIte, Matrix.zero_mulVec]
  have hkill_w : ∀ l : Fin s, (ev Mmat.det).val.mulVec (w l) = 0 := by
    intro l
    by_cases hl : l.val < m
    · let l₀ : Fin m := ⟨l.val, hl⟩
      have hzero_sum : ∑ j : Fin m, (ev (Mmat.adjugate l₀ j)).val.mulVec
          (∑ i : Fin m, (ev (Mmat j i)).val.mulVec
            (w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hsys j, Matrix.mulVec_zero]
      simp_rw [Matrix.mulVec_sum, Matrix.mulVec_mulVec] at hzero_sum
      rw [Finset.sum_comm] at hzero_sum
      have hcollapse : ∀ i : Fin m,
          ∑ j : Fin m, ((ev (Mmat.adjugate l₀ j)).val * (ev (Mmat j i)).val).mulVec
            (w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) =
          (ev ((Mmat.adjugate * Mmat) l₀ i)).val.mulVec
            (w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) := by
        intro i
        rw [← Matrix.sum_mulVec]
        congr 1
        simp only [Matrix.mul_apply, map_sum, map_mul]
        exact (map_sum S.val
          (fun x => ev (Mmat.adjugate l₀ x) * ev (Mmat x i)) Finset.univ).symm
      simp_rw [hcollapse, Matrix.adjugate_mul] at hzero_sum
      rw [Finset.sum_eq_single_of_mem l₀ (Finset.mem_univ _)] at hzero_sum
      · simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, l₀] using
          hzero_sum
      · intro i _ hil
        simp only [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hil), smul_eq_mul, mul_zero,
          map_zero, ZeroMemClass.coe_zero, Matrix.zero_mulVec]
    · rw [hw_zero l (not_lt.mp hl), Matrix.mulVec_zero]
  set T := Afm * (ev Mmat.det).val
  have hT_mem : T ∈ S := Subalgebra.mul_mem S (hR_le_S hAfm_mem) (ev Mmat.det).property
  refine eq_zero_of_mulVec_eq_zero fun u => ?_
  obtain ⟨p, rfl⟩ := hv_gen u
  rw [Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.mulVec_mulVec, hS_comm T hT_mem _ (hR_le_S (hA_mem (p k))), ← Matrix.mulVec_mulVec,
    show T = (ev Mmat.det).val * Afm from
      hS_comm Afm (hR_le_S hAfm_mem) (ev Mmat.det).val (ev Mmat.det).property,
    ← Matrix.mulVec_mulVec, hkill_w k, Matrix.mulVec_zero]

private lemma gerstenhaber_companionBlockDiag {F : Type u} [Field F]
    (fs : List (Polynomial F)) (hmonic : ∀ f ∈ fs, f.Monic)
    (hdeg : ∀ f ∈ fs, 1 ≤ f.natDegree) (hchain : fs.IsChain (· ∣ ·))
    (B : Matrix (Fin (fs.map Polynomial.natDegree).sum)
      (Fin (fs.map Polynomial.natDegree).sum) F)
    (hcomm : companionBlockDiag fs * B = B * companionBlockDiag fs) :
    Module.finrank F (Algebra.adjoin F
      ({companionBlockDiag fs, B} : Set (Matrix (Fin (fs.map Polynomial.natDegree).sum)
        (Fin (fs.map Polynomial.natDegree).sum) F))) ≤
      (fs.map Polynomial.natDegree).sum := by
  let N := (fs.map Polynomial.natDegree).sum
  let A := companionBlockDiag fs
  by_cases hN : N = 0
  · have _ : IsEmpty (Fin N) := hN ▸ Fin.isEmpty
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le N
  have _ : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
  let s := fs.length
  let eRev : Fin s ≃ Fin s := Fin.revPerm
  let g : Fin s → Polynomial F := fun k => fs[(eRev k).val]'((eRev k).isLt)
  have hg_monic : ∀ k : Fin s, (g k).Monic := fun k => hmonic _ (List.getElem_mem _)
  have hg_deg : ∀ k : Fin s, 1 ≤ (g k).natDegree := fun k => hdeg _ (List.getElem_mem _)
  have hg_dvd : ∀ k₁ k₂ : Fin s, k₁ ≤ k₂ → g k₂ ∣ g k₁ := fun k₁ k₂ hle =>
    isChain_dvd_getElem hchain (Fin.rev_le_rev.mpr hle) (eRev k₁).isLt
  let v : Fin s → (Fin N → F) := fun k => blockVec fs (eRev k) (Pi.single ⟨0, hg_deg k⟩ (1 : F))
  have hv_ann : ∀ k : Fin s, (Polynomial.aeval A (g k)).mulVec (v k) = 0 := by
    intro k
    rw [aeval_companionBlockDiag_mulVec_blockVec,
      aeval_companionMat_self (hg_deg k) (hg_monic k) rfl, Matrix.zero_mulVec]
    ext idx
    simp only [blockVec, Pi.zero_apply, dite_eq_ite, ite_self]
  have hv_gen : ∀ u : Fin N → F, ∃ p : Fin s → Polynomial F,
      u = ∑ k : Fin s, (Polynomial.aeval A (p k)).mulVec (v k) := by
    intro u
    refine ⟨fun k => finPoly (fun j : Fin (g k).natDegree => u (blockEquiv fs ⟨eRev k, j⟩)), ?_⟩
    ext idx
    obtain ⟨⟨l, i⟩, rfl⟩ := (blockEquiv fs).surjective idx
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (eRev l) (Finset.mem_univ _)]
    · rw [aeval_companionBlockDiag_mulVec_blockVec, blockVec_blockEquiv,
        aeval_companionMat_mulVec_zero_of_lt _ _ _ (fun _ => finPoly_coeff_ge _)]
      have hl_eq : l = eRev (eRev l) := (eRev.apply_symm_apply l).symm
      rw [dite_eq_left_of_eq_true (eq_true hl_eq)]
      dsimp only
      rw [finPoly_coeff_lt]
      have hpair_eq : ∀ (l₁ l₂ : Fin s) (hl : l₁ = l₂)
          (j : Fin (fs[l₁.val]'(l₁.isLt)).natDegree),
          (⟨l₂, hl ▸ j⟩ : (m : Fin s) × Fin (fs[m.val]'(m.isLt)).natDegree) = ⟨l₁, j⟩ := by
        rintro l₁ _ rfl j
        rfl
      rw [hpair_eq l (eRev (eRev l)) hl_eq i]
    · intro k _ hkl
      rw [aeval_companionBlockDiag_mulVec_blockVec, blockVec_blockEquiv]
      have hne : l ≠ eRev k := fun h => hkl (by rw [h]; exact (eRev.symm_apply_apply k).symm)
      simp only [hne, ↓reduceDIte]
  let R := Algebra.adjoin F ({A} : Set (Matrix (Fin N) (Fin N) F))
  let S := Algebra.adjoin F ({A, B} : Set (Matrix (Fin N) (Fin N) F))
  have hR_le_S : R ≤ S := Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert A _))
  have hS_comm : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X :=
    adjoin_comm_of_comm fun X hX Y hY => by
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
        first | rfl | exact hcomm | exact hcomm.symm
  have hR_comm : ∀ X ∈ R, ∀ Y ∈ R, X * Y = Y * X :=
    fun X hX Y hY => hS_comm X (hR_le_S hX) Y (hR_le_S hY)
  let _ : CommRing R := subalgebraCommRing hR_comm
  let _ : CommRing S := subalgebraCommRing hS_comm
  have _ : Nontrivial R := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  let inc : R →+* S := (Subalgebra.inclusion hR_le_S).toRingHom
  have hB_mem : B ∈ S := Algebra.subset_adjoin (Set.mem_insert_of_mem A rfl)
  let ev : Polynomial R →+* S := Polynomial.eval₂RingHom inc ⟨B, hB_mem⟩
  have hev_C : ∀ x : R, ev (Polynomial.C x) = inc x := fun x => Polynomial.eval₂_C inc _
  have hev_X : ev Polynomial.X = ⟨B, hB_mem⟩ := Polynomial.eval₂_X inc _
  have hev_surj : Function.Surjective ev := by
    rintro ⟨X, hX⟩
    suffices ∃ Q : Polynomial R, (ev Q).val = X by
      rcases this with ⟨Q, hQ⟩
      exact ⟨Q, Subtype.ext hQ⟩
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hX
    · rintro _ (rfl | rfl)
      · exact ⟨Polynomial.C ⟨A, Algebra.subset_adjoin rfl⟩, by rw [hev_C]; rfl⟩
      · exact ⟨Polynomial.X, by rw [hev_X]⟩
    · intro c
      exact ⟨Polynomial.C ⟨algebraMap F _ c, Subalgebra.algebraMap_mem R c⟩, by rw [hev_C]; rfl⟩
    · rintro _ _ _ _ ⟨Q₁, rfl⟩ ⟨Q₂, rfl⟩
      exact ⟨Q₁ + Q₂, by rw [map_add]; rfl⟩
    · rintro _ _ _ _ ⟨Q₁, rfl⟩ ⟨Q₂, rfl⟩
      exact ⟨Q₁ * Q₂, by rw [map_mul]; rfl⟩
  have hB_exp : ∀ j : Fin s, ∃ r : Fin s → R,
      B.mulVec (v j) = ∑ i : Fin s, (r i).val.mulVec (v i) := fun j => by
    obtain ⟨p, hp⟩ := hv_gen (B.mulVec (v j))
    exact ⟨fun i => ⟨Polynomial.aeval A (p i), aeval_mem_adjoin_singleton A (p i)⟩, hp⟩
  choose rmat hrmat using hB_exp
  let Dpoly : ∀ (m : ℕ) (_ : m ≤ s), Polynomial R := fun m hm =>
    (Matrix.charmatrix (Matrix.of fun j i : Fin m =>
      rmat ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)).det
  have hD_monic : ∀ (m : ℕ) (hm : m ≤ s), (Dpoly m hm).Monic := fun _ _ => Matrix.charpoly_monic _
  have hD_deg : ∀ (m : ℕ) (hm : m ≤ s), (Dpoly m hm).natDegree = m := fun m hm => by
    change (Matrix.charpoly _).natDegree = m
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hkey := wadsworth_charpoly_annihilates hR_comm hS_comm hR_le_S
    (aeval_mem_adjoin_singleton A) hB_mem inc (fun _ => rfl) ev hev_C hev_X g hg_dvd v hv_ann
    hv_gen rmat hrmat
  let ι := (k : Fin s) × Fin (g k).natDegree
  have hcard_ι : Fintype.card ι = N := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (Fintype.sum_equiv eRev _ _ fun _ => rfl).trans (fin_sum_natDegree_eq_sum_map fs)
  have hA_mem : A ∈ S := hR_le_S (Algebra.subset_adjoin rfl)
  let gen : ι → S := fun ⟨k, j⟩ =>
    ⟨A, hA_mem⟩ ^ j.val * ev (Dpoly k.val (Nat.le_of_lt k.isLt))
  let lin : (ι → F) →ₗ[F] S :=
    { toFun := fun c => ∑ p : ι, c p • gen p
      map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hspan_ev : ∀ (k : ℕ) (hk : k ≤ s) (Q : Polynomial R),
      (∀ t : ℕ, k ≤ t → Q.coeff t = 0) → ev Q ∈ LinearMap.range lin := by
    intro k
    induction k with
    | zero =>
      intro _ Q hQ
      have hQ0 : Q = 0 := AddMonoidAlgebra.ext (Finsupp.ext fun t => hQ t (Nat.zero_le t))
      rw [hQ0, map_zero]
      exact Submodule.zero_mem _
    | succ k ih =>
      intro hk Q hQ
      have hk_lt : k < s := hk
      let c : R := Q.coeff k
      let Q' : Polynomial R := Q - Polynomial.C c * Dpoly k (Nat.le_of_lt hk_lt)
      have hQ'_lt : ∀ t : ℕ, k ≤ t → Q'.coeff t = 0 := by
        intro t ht
        simp only [Q', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        by_cases htk : t = k
        · subst htk
          have hlc : (Dpoly t (Nat.le_of_lt hk_lt)).coeff t = 1 :=
            calc (Dpoly t (Nat.le_of_lt hk_lt)).coeff t
                = (Dpoly t (Nat.le_of_lt hk_lt)).coeff (Dpoly t (Nat.le_of_lt hk_lt)).natDegree :=
                  congrArg _ (hD_deg t (Nat.le_of_lt hk_lt)).symm
              _ = 1 := (hD_monic t (Nat.le_of_lt hk_lt)).leadingCoeff
          rw [hlc, mul_one, sub_self]
        · have hgt : k < t := lt_of_le_of_ne ht (Ne.symm htk)
          have hDt : (Dpoly k (Nat.le_of_lt hk_lt)).coeff t = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt
              (by rw [hD_deg k (Nat.le_of_lt hk_lt)]; exact hgt)
          rw [hQ t (Nat.succ_le_of_lt hgt), hDt, mul_zero, sub_zero]
      have hc_mem : inc c * ev (Dpoly k (Nat.le_of_lt hk_lt)) ∈ LinearMap.range lin := by
        have hcR : c.val ∈ Algebra.adjoin F ({A} : Set _) := c.property
        rw [Algebra.adjoin_singleton_eq_range_aeval] at hcR
        rcases hcR with ⟨q, hq⟩
        let gk := g ⟨k, hk_lt⟩
        let r := q %ₘ gk
        have hkey_k : Polynomial.aeval A gk * (ev (Dpoly k (Nat.le_of_lt hk_lt))).val = 0 := by
          simpa only [hk_lt, ↓reduceDIte] using hkey k (Nat.le_of_lt hk_lt)
        have hrem_eq : c.val * (ev (Dpoly k (Nat.le_of_lt hk_lt))).val =
            Polynomial.aeval A r * (ev (Dpoly k (Nat.le_of_lt hk_lt))).val := by
          have hq_eq : c.val =
              Polynomial.aeval A r + Polynomial.aeval A (q /ₘ gk) * Polynomial.aeval A gk := by
            conv_lhs => rw [← hq, ← Polynomial.modByMonic_add_div q gk]
            rw [mul_comm gk, map_add, map_mul]
            rfl
          rw [hq_eq, Matrix.add_mul, Matrix.mul_assoc, hkey_k, Matrix.mul_zero, add_zero]
        refine ⟨fun p => if p.fst = ⟨k, hk_lt⟩ then r.coeff p.snd.val else 0, Subtype.ext ?_⟩
        change (∑ p : ι, _ • gen p).val = c.val * (ev (Dpoly k (Nat.le_of_lt hk_lt))).val
        rw [hrem_eq,
          show (∑ p : ι, _ • gen p).val = ∑ p : ι, (_ • gen p).val from map_sum S.val _ _,
          Fintype.sum_sigma, Finset.sum_eq_single_of_mem (⟨k, hk_lt⟩ : Fin s) (Finset.mem_univ _)]
        · conv_rhs =>
            rw [← finPoly_eq_of_coeff_zero r
              (fun _ => coeff_modByMonic_eq_zero_of_le q gk (hg_monic ⟨k, hk_lt⟩)),
              finPoly, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [↓reduceIte, gen, Subalgebra.coe_smul, Subalgebra.coe_mul,
            SubmonoidClass.coe_pow, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
        · intro k' _ hne
          refine Finset.sum_eq_zero fun j _ => ?_
          simp only [hne, ↓reduceIte, zero_smul, ZeroMemClass.coe_zero]
      have hdecomp : ev Q = ev Q' + inc c * ev (Dpoly k (Nat.le_of_lt hk_lt)) := by
        conv_lhs => rw [show Q = Q' + Polynomial.C c * Dpoly k (Nat.le_of_lt hk_lt) from
          (sub_add_cancel _ _).symm, map_add, map_mul, hev_C]
      rw [hdecomp]
      exact Submodule.add_mem _ (ih (Nat.le_of_lt hk_lt) Q' hQ'_lt) hc_mem
  have hlin_surj : Function.Surjective lin := by
    intro x
    obtain ⟨Q, rfl⟩ := hev_surj x
    have hDs_zero : ev (Dpoly s le_rfl) = 0 := Subtype.ext (by
      change (ev (Dpoly s le_rfl)).val = 0
      simpa only [lt_irrefl, ↓reduceDIte, map_one, Matrix.one_mul] using hkey s le_rfl)
    have hev_eq : ev Q = ev (Q %ₘ Dpoly s le_rfl) := by
      have h := congrArg ev (Polynomial.modByMonic_add_div Q (Dpoly s le_rfl))
      rw [map_add, map_mul, hDs_zero, zero_mul, add_zero] at h
      exact h.symm
    rw [hev_eq]
    exact hspan_ev s le_rfl (Q %ₘ Dpoly s le_rfl) fun _ ht =>
      coeff_modByMonic_eq_zero_of_le Q (Dpoly s le_rfl) (hD_monic s le_rfl)
        (by rw [hD_deg s le_rfl]; exact ht)
  exact (finrank_le_card_of_surjective_fin lin hlin_surj).trans (le_of_eq hcard_ι)

/-- M. Gerstenhaber's (1961) commuting-matrices theorem over EVERY field `F` (finite or infinite,
arbitrary characteristic, including `n = 0`): any two commuting `n × n` matrices generate a
unital `F`-subalgebra of dimension at most `n`. -/
theorem gerstenhaber_commuting_finrank_le (F : Type u) [Field F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) (hcomm : A * B = B * A) :
    Module.finrank F (Algebra.adjoin F ({A, B} : Set (Matrix (Fin n) (Fin n) F))) ≤ n := by
  set fs := invariantFactors F A
  rcases (invariantFactors_spec F A).left with ⟨hmonic, hdeg, hsum, hchain, c, hc⟩
  let φ : Matrix (Fin n) (Fin n) F ≃ₐ[F]
      Matrix (Fin (fs.map Polynomial.natDegree).sum) (Fin (fs.map Polynomial.natDegree).sum) F :=
    (conjAlgEquiv c).trans (Matrix.reindexAlgEquiv F F (finCongr hsum.symm))
  have hφA : φ A = companionBlockDiag fs := by
    have h1 : conjAlgEquiv c A =
        (companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm) := by
      change c.val * A * c⁻¹.val = _
      rw [hc.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    change Matrix.reindex (finCongr hsum.symm) (finCongr hsum.symm) (conjAlgEquiv c A) = _
    rw [h1, Matrix.reindex_apply, Matrix.submatrix_submatrix]
    ext i j
    simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.apply_symm_apply]
  have hcomm' : companionBlockDiag fs * φ B = φ B * companionBlockDiag fs := by
    rw [← hφA, ← map_mul, ← map_mul, hcomm]
  have hfin : Module.finrank F (Algebra.adjoin F ({A, B} : Set _)) =
      Module.finrank F (Algebra.adjoin F ({φ A, φ B} : Set _)) := by
    have h := (Subalgebra.equivMapOfInjective (Algebra.adjoin F ({A, B} : Set _))
      φ.toAlgHom φ.injective).toLinearEquiv.finrank_eq
    rwa [AlgHom.map_adjoin, AlgEquiv.coe_toAlgHom, Set.image_pair] at h
  rw [hfin, hφA]
  exact (gerstenhaber_companionBlockDiag fs hmonic hdeg hchain (φ B) hcomm').trans (le_of_eq hsum)

private lemma schur_split_ineq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a ^ 2 / 4 + 1) + (b ^ 2 / 4 + 1) ≤ (a + b) ^ 2 / 4 + 1 := by
  have hsq : 4 * (a ^ 2 / 4) + 4 * (b ^ 2 / 4) + 4 ≤ (a + b) ^ 2 := by
    have ha4 : 4 * (a ^ 2 / 4) ≤ a ^ 2 := Nat.mul_div_le (a ^ 2) 4
    have hb4 : 4 * (b ^ 2 / 4) ≤ b ^ 2 := Nat.mul_div_le (b ^ 2) 4
    by_cases h11 : a = 1 ∧ b = 1
    · rcases h11 with ⟨rfl, rfl⟩
      decide
    · have h2ab : 4 ≤ 2 * a * b := by
        have : 2 ≤ a ∨ 2 ≤ b := by omega
        rcases this with h2 | h2 <;> nlinarith
      nlinarith
  have hdiv := Nat.div_le_div_right (c := 4) hsq
  have hlhs : (4 * (a ^ 2 / 4) + 4 * (b ^ 2 / 4) + 4) / 4 = a ^ 2 / 4 + b ^ 2 / 4 + 1 := by omega
  omega

private lemma exists_eigenvector_of_charpoly_isRoot {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {r : K} (hr : A.charpoly.IsRoot r) :
    ∃ x : Fin n → K, x ≠ 0 ∧ (A - r • (1 : Matrix (Fin n) (Fin n) K)).mulVec x = 0 := by
  have hdet0 : (Matrix.scalar (Fin n) r - A).det = 0 := by
    rw [← Matrix.eval_charpoly, hr]
  have hker_ne : LinearMap.ker (Matrix.scalar (Fin n) r - A).mulVecLin ≠ ⊥ := by
    intro hbot
    obtain ⟨e, he⟩ := LinearMap.exists_leftInverse_of_injective _ hbot
    have hLA : LinearMap.toMatrix' e * (Matrix.scalar (Fin n) r - A) = 1 := by
      apply Matrix.mulVecLin_injective
      rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one, LinearMap.mulVecLin_toMatrix']
      exact he
    exact Matrix.det_ne_zero_of_left_inverse hLA hdet0
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨x, hx0, ?_⟩
  have hneg : A - r • (1 : Matrix (Fin n) (Fin n) K) = -(Matrix.scalar (Fin n) r - A) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs <;> ring
  rw [hneg, Matrix.neg_mulVec, show (Matrix.scalar (Fin n) r - A).mulVec x = 0 from hx, neg_zero]

private lemma finrank_ker_aeval_pos_of_isRoot {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {p : Polynomial K} {r : K}
    (hp_root : p.IsRoot r) (hcp_root : A.charpoly.IsRoot r) :
    1 ≤ Module.finrank K (LinearMap.ker (Polynomial.aeval A p).mulVecLin) := by
  obtain ⟨x, hx0, hxA⟩ := exists_eigenvector_of_charpoly_isRoot hcp_root
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hp_root
  have hxV : x ∈ LinearMap.ker (Polynomial.aeval A p).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hq, mul_comm, map_mul, map_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      ← Matrix.mulVec_mulVec, hxA, Matrix.mulVec_zero]
  by_contra h0
  have hbot : LinearMap.ker (Polynomial.aeval A p).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  rw [hbot, Submodule.mem_bot] at hxV
  exact hx0 hxV

private def restrictToInvariant {K : Type*} [Field K] {n : ℕ}
    {𝒜 : Subalgebra K (Matrix (Fin n) (Fin n) K)}
    (U : Submodule K (Fin n → K)) (hU : ∀ (B : 𝒜) (x : Fin n → K), x ∈ U → B.val.mulVec x ∈ U) :
    𝒜 →ₐ[K] Module.End K U where
  toFun B :=
    { toFun := fun x => ⟨B.val.mulVec x.val, hU B x.val x.property⟩
      map_add' := fun x y => Subtype.ext (Matrix.mulVec_add B.val x.val y.val)
      map_smul' := fun c x => Subtype.ext (Matrix.mulVec_smul B.val c x.val) }
  map_one' := by
    ext x i
    exact congrFun (Matrix.one_mulVec x.val) i
  map_mul' B₁ B₂ := by
    ext x i
    exact congrFun (Matrix.mulVec_mulVec x.val B₁.val B₂.val).symm i
  map_zero' := by
    ext x i
    exact congrFun (Matrix.zero_mulVec x.val) i
  map_add' B₁ B₂ := by
    ext x i
    exact congrFun (Matrix.add_mulVec B₁.val B₂.val x.val) i
  commutes' c := by
    ext x i
    simp only [Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, OneMemClass.coe_one,
      Matrix.smul_mulVec, Matrix.one_mulVec, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply]
    rfl

private lemma comm_algHom_range {K : Type*} [Field K] {A B : Type*} [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (hcomm : ∀ x y : A, x * y = y * x) :
    ∀ X ∈ f.range, ∀ Y ∈ f.range, X * Y = Y * X := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [← map_mul, ← map_mul, hcomm x y]

private lemma schur_local_nilpotent_finrank_le {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (𝒜 : Subalgebra K (Matrix (Fin n) (Fin n) K))
    (hcomm : ∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, X * Y = Y * X)
    (hnilp_char : ∀ A ∈ 𝒜, ∃ r : K, (A - r • (1 : Matrix (Fin n) (Fin n) K)) ^ n = 0) :
    Module.finrank K 𝒜 ≤ n ^ 2 / 4 + 1 := by
  let _ : CommRing 𝒜 :=
    { (inferInstance : Ring 𝒜) with
      mul_comm := fun X Y => Subtype.ext (hcomm X.val X.property Y.val Y.property) }
  have hadd_nilp : ∀ {N₁ N₂ : Matrix (Fin n) (Fin n) K}, N₁ ∈ 𝒜 → N₂ ∈ 𝒜 →
      N₁ ^ n = 0 → N₂ ^ n = 0 → (N₁ + N₂) ^ n = 0 := by
    intro N₁ N₂ hN₁ hN₂ h1 h2
    have hsum_mem : N₁ + N₂ ∈ 𝒜 := Subalgebra.add_mem 𝒜 hN₁ hN₂
    obtain ⟨r, hr⟩ := hnilp_char (N₁ + N₂) hsum_mem
    have hnil_sum : IsNilpotent (N₁ + N₂) :=
      Commute.isNilpotent_add (hcomm N₁ hN₁ N₂ hN₂) ⟨n, h1⟩ ⟨n, h2⟩
    have hsub_mem : N₁ + N₂ - r • (1 : Matrix (Fin n) (Fin n) K) ∈ 𝒜 :=
      Subalgebra.sub_mem 𝒜 hsum_mem (Subalgebra.smul_mem 𝒜 (Subalgebra.one_mem 𝒜) r)
    obtain ⟨k, hk⟩ : IsNilpotent (r • (1 : Matrix (Fin n) (Fin n) K)) := by
      have h := Commute.isNilpotent_sub (hcomm _ hsum_mem _ hsub_mem) hnil_sum ⟨n, hr⟩
      rwa [sub_sub_cancel] at h
    have hr0 : r = 0 := by
      rw [← Algebra.algebraMap_eq_smul_one, ← map_pow, Algebra.algebraMap_eq_smul_one] at hk
      have h00 := congrFun (congrFun hk ⟨0, hn⟩) ⟨0, hn⟩
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.zero_apply] at h00
      exact eq_zero_of_pow_eq_zero h00
    rwa [hr0, zero_smul, sub_zero] at hr
  let 𝒩 : Submodule K 𝒜 :=
    { carrier := {N : 𝒜 | N.val ^ n = 0}
      add_mem' := fun {N₁ N₂} h₁ h₂ => hadd_nilp N₁.property N₂.property h₁ h₂
      zero_mem' := zero_pow (by omega)
      smul_mem' := fun c {N} hN => by
        change (c • N.val) ^ n = 0
        rw [smul_pow, hN, smul_zero] }
  have hdim_𝒜_le : Module.finrank K 𝒜 ≤ 1 + Module.finrank K 𝒩 := by
    have htop_eq : Submodule.span K {(1 : 𝒜)} ⊔ 𝒩 = ⊤ := eq_top_iff.mpr fun A _ => by
      obtain ⟨r, hr⟩ := hnilp_char A.val A.property
      rw [show A = r • (1 : 𝒜) + (A - r • (1 : 𝒜)) from (add_sub_cancel _ _).symm]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ r (Submodule.subset_span rfl)) hr
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {(1 : 𝒜)}) 𝒩
    rw [htop_eq, finrank_top] at hsup
    have h1 : Module.finrank K (Submodule.span K ({(1 : 𝒜)} : Set 𝒜)) ≤ 1 := by
      simpa only [Set.toFinset_singleton, Finset.card_singleton] using
        finrank_span_le_card ({(1 : 𝒜)} : Set 𝒜)
    omega
  let W : Submodule K (Fin n → K) :=
    Submodule.span K {y : Fin n → K | ∃ (N : 𝒩) (x : Fin n → K), N.val.val.mulVec x = y}
  set q := Module.finrank K W
  have hq_le : q ≤ n := by
    have h := Submodule.finrank_le W
    rwa [Module.finrank_fin_fun] at h
  set p := n - q
  have hquot_dim : Module.finrank K ((Fin n → K) ⧸ W) = p := by
    have h := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun] at h
    omega
  let bQ := (Module.finBasis K ((Fin n → K) ⧸ W)).reindex (finCongr hquot_dim)
  choose v hv using fun i : Fin p => Submodule.Quotient.mk_surjective W (bQ i)
  let V𝒜 : Submodule K (Fin n → K) :=
    Submodule.span K {y : Fin n → K | ∃ (A : 𝒜) (i : Fin p), A.val.mulVec (v i) = y}
  have hV𝒜_inv : ∀ (A : 𝒜) (x : Fin n → K), x ∈ V𝒜 → A.val.mulVec x ∈ V𝒜 := by
    intro A x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨B, i, rfl⟩
      rw [Matrix.mulVec_mulVec]
      exact Submodule.subset_span ⟨A * B, i, rfl⟩
    · rw [Matrix.mulVec_zero]
      exact Submodule.zero_mem _
    · intro _ _ _ _ hx' hy'
      rw [Matrix.mulVec_add]
      exact Submodule.add_mem _ hx' hy'
    · intro c _ _ hx'
      rw [Matrix.mulVec_smul]
      exact Submodule.smul_mem _ c hx'
  have hV𝒜_sup_W : V𝒜 ⊔ W = ⊤ := eq_top_iff.mpr fun x _ => by
    let u : Fin n → K := ∑ i : Fin p, (bQ.repr (Submodule.Quotient.mk x) i) • v i
    have hu : u ∈ V𝒜 := Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, i, Matrix.one_mulVec (v i)⟩)
    have hdiff : x - u ∈ W := by
      rw [← Submodule.Quotient.mk_eq_zero W]
      change Submodule.mkQ W (x - u) = 0
      rw [map_sub, sub_eq_zero, map_sum]
      change Submodule.Quotient.mk (p := W) x = _
      conv_lhs => rw [← bQ.sum_repr (Submodule.Quotient.mk (p := W) x)]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, ← hv i]; rfl
    rw [show x = u + (x - u) from (add_sub_cancel u x).symm]
    exact Submodule.add_mem_sup hu hdiff
  set m := Module.finrank K 𝒩
  let bN : Module.Basis (Fin m) K 𝒩 := Module.finBasis K 𝒩
  let Wpow : ℕ → Submodule K (Fin n → K) := fun k =>
    Submodule.span K {y : Fin n → K | ∃ (idx : Fin k → Fin m) (x : Fin n → K),
      (∏ r : Fin k, (bN (idx r)).val).val.mulVec x = y}
  have hV𝒜_sup_Wpow : ∀ k : ℕ, V𝒜 ⊔ Wpow k = ⊤ := by
    intro k
    induction k with
    | zero =>
      refine eq_top_iff.mpr fun x _ => Submodule.mem_sup_right (Submodule.subset_span
        ⟨Fin.elim0, x, by
          simp only [Finset.univ_eq_empty, Finset.prod_empty, OneMemClass.coe_one,
            Matrix.one_mulVec]⟩)
    | succ k ih =>
      rw [← hV𝒜_sup_W]
      refine le_antisymm (le_top.trans (hV𝒜_sup_W.symm ▸ le_rfl))
        (sup_le le_sup_left (Submodule.span_le.mpr ?_))
      rintro _ ⟨N, x, rfl⟩
      rcases Submodule.mem_sup.mp (ih.symm ▸ Submodule.mem_top (x := x)) with ⟨u, hu, w, hw, rfl⟩
      rw [Matrix.mulVec_add]
      refine Submodule.add_mem_sup (hV𝒜_inv N.val u hu) ?_
      have hN_rep : N.val.val = ∑ t : Fin m, (bN.repr N t) • (bN t).val.val := by
        have h := congrArg (fun z : 𝒩 => z.val.val) (bN.sum_repr N).symm
        rwa [show (∑ t : Fin m, bN.repr N t • bN t).val =
            ∑ t : Fin m, (bN.repr N t • bN t).val from map_sum 𝒩.subtype _ _,
          show (∑ t : Fin m, (bN.repr N t • bN t).val).val =
            ∑ t : Fin m, (bN.repr N t • bN t).val.val from map_sum 𝒜.val _ _] at h
      rw [hN_rep, Matrix.sum_mulVec]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [Matrix.smul_mulVec]
      refine Submodule.smul_mem _ _ (Submodule.span_induction ?_ ?_ ?_ ?_ hw)
      · rintro _ ⟨idx, z, rfl⟩
        rw [Matrix.mulVec_mulVec]
        exact Submodule.subset_span ⟨Fin.cons t idx, z, by rw [Fin.prod_univ_succ]; rfl⟩
      · rw [Matrix.mulVec_zero]
        exact Submodule.zero_mem _
      · intro _ _ _ _ ha hb
        rw [Matrix.mulVec_add]
        exact Submodule.add_mem _ ha hb
      · intro c _ _ ha
        rw [Matrix.mulVec_smul]
        exact Submodule.smul_mem _ c ha
  have hWpow_bot : Wpow (m * n + 1) = ⊥ := eq_bot_iff.mpr (Submodule.span_le.mpr fun _ h => by
    rcases h with ⟨idx, x, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot]
    have hfiber : ∃ t : Fin m,
        n ≤ (Finset.univ.filter fun r : Fin (m * n + 1) => idx r = t).card := by
      by_contra hall
      push Not at hall
      have hsum_le : ∑ t : Fin m,
          (Finset.univ.filter fun r : Fin (m * n + 1) => idx r = t).card ≤ m * n :=
        (Finset.sum_le_sum fun t _ => Nat.le_of_lt (hall t)).trans_eq
          (by simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul])
      have hcard := Finset.card_eq_sum_card_fiberwise
        (f := idx) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_fin] at hcard
      omega
    rcases hfiber with ⟨t, ht⟩
    let S_t : Finset (Fin (m * n + 1)) := Finset.univ.filter fun r => idx r = t
    have h1 : (∏ r : Fin (m * n + 1), (bN (idx r)).val) =
        (∏ r ∈ S_t, (bN (idx r)).val) * (∏ r ∈ Finset.univ \ S_t, (bN (idx r)).val) := by
      have := Finset.prod_union (s₁ := S_t) (s₂ := Finset.univ \ S_t) Finset.disjoint_sdiff
        (f := fun r => (bN (idx r)).val)
      rwa [Finset.union_sdiff_of_subset (Finset.subset_univ S_t)] at this
    have hSt_pow : (∏ r ∈ S_t, (bN (idx r)).val) = (bN t).val ^ S_t.card := by
      rw [Finset.prod_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).right],
        Finset.prod_const]
    have hpow0 : ((bN t).val ^ S_t.card).val = 0 := by
      rw [SubmonoidClass.coe_pow, ← Nat.add_sub_of_le ht, pow_add, (bN t).property,
        Matrix.zero_mul]
    rw [h1, hSt_pow, Subalgebra.coe_mul, hpow0, Matrix.zero_mul, Matrix.zero_mulVec])
  have hV𝒜_top : V𝒜 = ⊤ := by
    have h := hV𝒜_sup_Wpow (m * n + 1)
    rwa [hWpow_bot, sup_bot_eq] at h
  let Φ : 𝒩 →ₗ[K] (Fin p → W) :=
    { toFun := fun N i => ⟨N.val.val.mulVec (v i), Submodule.subset_span ⟨N, v i, rfl⟩⟩
      map_add' := fun _ _ => by
        ext i j
        simp only [Submodule.coe_add, Subalgebra.coe_add, Matrix.add_mulVec, Pi.add_apply]
      map_smul' := fun _ _ => by
        ext i j
        simp only [Submodule.coe_smul, Subalgebra.coe_smul, Matrix.smul_mulVec,
          RingHom.id_apply, Pi.smul_apply] }
  have hΦ_inj : Function.Injective Φ := LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun N hN => by
    have hNv : ∀ i : Fin p, N.val.val.mulVec (v i) = 0 := fun i =>
      congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hN) i)
    refine (Submodule.mem_bot K).mpr
      (Subtype.ext (Subtype.ext (eq_zero_of_mulVec_eq_zero fun x => ?_)))
    have hx : x ∈ V𝒜 := hV𝒜_top.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun y _ => N.val.val.mulVec y = 0) ?_
      (Matrix.mulVec_zero _) ?_ ?_ hx
    · rintro _ ⟨A, i, rfl⟩
      rw [Matrix.mulVec_mulVec, hcomm N.val.val N.val.property A.val A.property,
        ← Matrix.mulVec_mulVec, hNv i, Matrix.mulVec_zero]
    · intro _ _ _ _ ha hb
      rw [Matrix.mulVec_add, ha, hb, add_zero]
    · intro c _ _ ha
      rw [Matrix.mulVec_smul, ha, smul_zero])
  have hdim_𝒩_le : Module.finrank K 𝒩 ≤ p * q := by
    have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
    rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hle
  have hpq_le : p * q ≤ n ^ 2 / 4 := by
    have h4 : 4 * (p * q) ≤ n ^ 2 := by
      have hpq_z : (p : ℤ) + (q : ℤ) = (n : ℤ) := by exact_mod_cast Nat.sub_add_cancel hq_le
      have h4z : (4 : ℤ) * ((p : ℤ) * (q : ℤ)) ≤ (n : ℤ) ^ 2 := by
        nlinarith [sq_nonneg ((p : ℤ) - (q : ℤ))]
      exact_mod_cast h4z
    simpa only [Nat.mul_div_cancel_left _ (by decide : 0 < 4)] using
      Nat.div_le_div_right (c := 4) h4
  omega

private lemma schur_coprime_charpoly_split {K : Type*} [Field K] {n : ℕ}
    (𝒜 : Subalgebra K (Matrix (Fin n) (Fin n) K))
    (hcomm : ∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, X * Y = Y * X)
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ 𝒜) {f₁ g : Polynomial K} {r₁ r₂ : K}
    (hfac : A.charpoly = f₁ * g) (hcop : IsCoprime f₁ g)
    (hr₁ : f₁.IsRoot r₁) (hr₂ : g.IsRoot r₂) :
    ∃ (a b : ℕ) (𝒜₁ : Subalgebra K (Matrix (Fin a) (Fin a) K))
      (𝒜₂ : Subalgebra K (Matrix (Fin b) (Fin b) K)),
      1 ≤ a ∧ 1 ≤ b ∧ a + b = n ∧
      (∀ X ∈ 𝒜₁, ∀ Y ∈ 𝒜₁, X * Y = Y * X) ∧
      (∀ X ∈ 𝒜₂, ∀ Y ∈ 𝒜₂, X * Y = Y * X) ∧
      Module.finrank K 𝒜 ≤ Module.finrank K 𝒜₁ + Module.finrank K 𝒜₂ := by
  let _ : CommRing 𝒜 :=
    { (inferInstance : Ring 𝒜) with
      mul_comm := fun X Y => Subtype.ext (hcomm X.val X.property Y.val Y.property) }
  rcases hcop with ⟨u, v, huv⟩
  let V₁ := LinearMap.ker (Polynomial.aeval A f₁).mulVecLin
  let V₂ := LinearMap.ker (Polynomial.aeval A g).mulVecLin
  have hinf : V₁ ⊓ V₂ = ⊥ := eq_bot_iff.mpr fun x ⟨hx₁, hx₂⟩ => (Submodule.mem_bot K).mpr (by
    have h1 : (Polynomial.aeval A (u * f₁ + v * g)).mulVec x = x := by
      rw [huv, map_one, Matrix.one_mulVec]
    rw [map_add, map_mul, map_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, show (Polynomial.aeval A f₁).mulVec x = 0 from hx₁,
      show (Polynomial.aeval A g).mulVec x = 0 from hx₂, Matrix.mulVec_zero,
      Matrix.mulVec_zero, add_zero] at h1
    exact h1.symm)
  have hsup : V₁ ⊔ V₂ = ⊤ := eq_top_iff.mpr fun x _ => by
    rw [show x = (Polynomial.aeval A (v * g)).mulVec x + (Polynomial.aeval A (u * f₁)).mulVec x
      by rw [← Matrix.add_mulVec, ← map_add, add_comm, huv, map_one, Matrix.one_mulVec]]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul,
        show f₁ * (v * g) = v * (f₁ * g) by ring, ← hfac, map_mul,
        Matrix.aeval_self_charpoly A, Matrix.mul_zero, Matrix.zero_mulVec]
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul,
        show g * (u * f₁) = u * (f₁ * g) by ring, ← hfac, map_mul,
        Matrix.aeval_self_charpoly A, Matrix.mul_zero, Matrix.zero_mulVec]
  have hV₁_nontriv : 1 ≤ Module.finrank K V₁ :=
    finrank_ker_aeval_pos_of_isRoot hr₁
      (by rw [Polynomial.IsRoot, hfac, Polynomial.eval_mul, hr₁, zero_mul])
  have hV₂_nontriv : 1 ≤ Module.finrank K V₂ :=
    finrank_ker_aeval_pos_of_isRoot hr₂
      (by rw [Polynomial.IsRoot, hfac, Polynomial.eval_mul, hr₂, mul_zero])
  set a := Module.finrank K V₁
  set b := Module.finrank K V₂
  have hab_sum : a + b = n := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
    rw [hsup, hinf, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun] at h
    exact h.symm
  have hinv : ∀ (B : 𝒜) (p : Polynomial K) (x : Fin n → K),
      (Polynomial.aeval A p).mulVec x = 0 →
      (Polynomial.aeval A p).mulVec (B.val.mulVec x) = 0 := by
    intro B p x hx
    have hp_mem : Polynomial.aeval A p ∈ 𝒜 :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hA) (aeval_mem_adjoin_singleton A p)
    rw [Matrix.mulVec_mulVec, hcomm _ hp_mem B.val B.property, ← Matrix.mulVec_mulVec, hx,
      Matrix.mulVec_zero]
  let b₁ := Module.finBasis K V₁
  let b₂ := Module.finBasis K V₂
  let ρ₁ := (LinearMap.toMatrixAlgEquiv b₁).toAlgHom.comp
    (restrictToInvariant V₁ (fun B => hinv B f₁))
  let ρ₂ := (LinearMap.toMatrixAlgEquiv b₂).toAlgHom.comp
    (restrictToInvariant V₂ (fun B => hinv B g))
  let pairMap : 𝒜 →ₗ[K] (ρ₁.range × ρ₂.range) :=
    { toFun := fun B => (⟨ρ₁ B, ⟨B, rfl⟩⟩, ⟨ρ₂ B, ⟨B, rfl⟩⟩)
      map_add' := fun B₁ B₂ =>
        Prod.ext (Subtype.ext (map_add _ B₁ B₂)) (Subtype.ext (map_add _ B₁ B₂))
      map_smul' := fun c B =>
        Prod.ext (Subtype.ext (map_smul _ c B)) (Subtype.ext (map_smul _ c B)) }
  have hpair_inj : Function.Injective pairMap :=
    LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun B hB => by
      have hkill₁ : ∀ x ∈ V₁, B.val.mulVec x = 0 := fun x hx =>
        congrArg Subtype.val (LinearMap.congr_fun ((LinearMap.toMatrixAlgEquiv b₁).injective
          ((congrArg (fun p => p.fst.val) (LinearMap.mem_ker.mp hB)).trans (map_zero _).symm))
          ⟨x, hx⟩)
      have hkill₂ : ∀ x ∈ V₂, B.val.mulVec x = 0 := fun x hx =>
        congrArg Subtype.val (LinearMap.congr_fun ((LinearMap.toMatrixAlgEquiv b₂).injective
          ((congrArg (fun p => p.snd.val) (LinearMap.mem_ker.mp hB)).trans (map_zero _).symm))
          ⟨x, hx⟩)
      refine (Submodule.mem_bot K).mpr (Subtype.ext (eq_zero_of_mulVec_eq_zero fun x => ?_))
      rcases Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top (x := x)) with
        ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      rw [Matrix.mulVec_add, hkill₁ x₁ hx₁, hkill₂ x₂ hx₂, add_zero])
  refine ⟨a, b, ρ₁.range, ρ₂.range, hV₁_nontriv, hV₂_nontriv, hab_sum,
    comm_algHom_range ρ₁ mul_comm, comm_algHom_range ρ₂ mul_comm, ?_⟩
  simpa only [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hpair_inj

private lemma schur_jacobson_isAlgClosed (K : Type v) [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) (𝒜 : Subalgebra K (Matrix (Fin n) (Fin n) K)),
      (∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, X * Y = Y * X) →
      Module.finrank K 𝒜 ≤ n ^ 2 / 4 + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒜 hcomm
    by_cases hn0 : n = 0
    · subst hn0
      rw [Module.finrank_zero_of_subsingleton]
      exact Nat.zero_le _
    by_cases hn1 : n = 1
    · subst hn1
      have hle := Submodule.finrank_le 𝒜.toSubmodule
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self] at hle
      omega
    by_cases hlocal : ∀ A ∈ 𝒜, ∃ r : K, A.charpoly = (Polynomial.X - Polynomial.C r) ^ n
    · refine schur_local_nilpotent_finrank_le (by omega) 𝒜 hcomm fun A hA => ?_
      obtain ⟨r, hr⟩ := hlocal A hA
      have hch := Matrix.aeval_self_charpoly A
      rw [hr, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one] at hch
      exact ⟨r, hch⟩
    · push Not at hlocal
      rcases hlocal with ⟨A, hA, hnotpow⟩
      have hcp_deg : A.charpoly.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic A).ne_zero,
          Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        exact fun h => hn0 (Nat.cast_inj.mp h)
      obtain ⟨r, hr_root⟩ := IsAlgClosed.exists_root A.charpoly hcp_deg
      obtain ⟨g, hfac, hg_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
        A.charpoly (Matrix.charpoly_monic A).ne_zero r
      set m := Polynomial.rootMultiplicity r A.charpoly
      have hm1 : 1 ≤ m :=
        (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic A).ne_zero).mpr hr_root
      have hg_ne : g ≠ 0 := fun h0 => (Matrix.charpoly_monic A).ne_zero (by rw [hfac, h0, mul_zero])
      have hpow_monic : ((Polynomial.X - Polynomial.C r) ^ m).Monic :=
        (Polynomial.monic_X_sub_C r).pow m
      have hdeg_sum : m + g.natDegree = n := by
        have h1 := congrArg Polynomial.natDegree hfac
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hpow_monic.natDegree_mul' hg_ne,
          Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h1
        exact h1.symm
      have hg_pos : 1 ≤ g.natDegree := by
        by_contra hg0
        have hg_monic : g.Monic := by
          have hlc := congrArg Polynomial.leadingCoeff hfac
          rw [(Matrix.charpoly_monic A).leadingCoeff, Polynomial.leadingCoeff_mul,
            hpow_monic.leadingCoeff, one_mul] at hlc
          exact hlc.symm
        have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_monic (by omega)
        rw [hg1, mul_one, show m = n by omega] at hfac
        exact hnotpow r hfac
      obtain ⟨s, hs_root⟩ := IsAlgClosed.exists_root g (by
        rw [Polynomial.degree_eq_natDegree hg_ne]
        exact fun h => by
          have : g.natDegree = 0 := Nat.cast_inj.mp h
          omega)
      have hf₁_root : ((Polynomial.X - Polynomial.C r) ^ m).IsRoot r := by
        rw [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_self, zero_pow (by omega)]
      have hcop : IsCoprime ((Polynomial.X - Polynomial.C r) ^ m) g :=
        ((Polynomial.irreducible_X_sub_C r).coprime_iff_not_dvd.mpr hg_ndvd).pow_left
      obtain ⟨a, b, 𝒜₁, 𝒜₂, ha1, hb1, hab, hcomm₁, hcomm₂, hdim_le⟩ :=
        schur_coprime_charpoly_split 𝒜 hcomm hA hfac hcop hf₁_root hs_root
      calc Module.finrank K 𝒜 ≤ Module.finrank K 𝒜₁ + Module.finrank K 𝒜₂ := hdim_le
        _ ≤ (a ^ 2 / 4 + 1) + (b ^ 2 / 4 + 1) :=
          Nat.add_le_add (ih a (by omega) 𝒜₁ hcomm₁) (ih b (by omega) 𝒜₂ hcomm₂)
        _ ≤ (a + b) ^ 2 / 4 + 1 := schur_split_ineq ha1 hb1
        _ = n ^ 2 / 4 + 1 := by rw [hab]

/-- I. Schur (1905) and N. Jacobson's (1944) maximum commutative subalgebra theorem over EVERY
field `F` (including finite fields and `char F = 2`): every commutative `F`-subalgebra of
`Matrix (Fin n) (Fin n) F` has dimension at most `n ^ 2 / 4 + 1`. -/
theorem schur_jacobson_commutative_finrank_le (F : Type u) [Field F] {n : ℕ}
    (𝒜 : Subalgebra F (Matrix (Fin n) (Fin n) F))
    (hcomm : ∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, X * Y = Y * X) :
    Module.finrank F 𝒜 ≤ n ^ 2 / 4 + 1 := by
  let K := AlgebraicClosure F
  let φ : F →+* K := algebraMap F K
  let 𝒜K : Subalgebra K (Matrix (Fin n) (Fin n) K) :=
    Algebra.adjoin K ((fun M : Matrix (Fin n) (Fin n) F => M.map φ) '' (𝒜 : Set _))
  have hcommK : ∀ X ∈ 𝒜K, ∀ Y ∈ 𝒜K, X * Y = Y * X :=
    adjoin_comm_of_comm fun X hX Y hY => by
      rcases hX with ⟨M, hM, rfl⟩
      rcases hY with ⟨N, hN, rfl⟩
      rw [← Matrix.map_mul, ← Matrix.map_mul, hcomm M hM N hN]
  have hle_K : Module.finrank F 𝒜 ≤ Module.finrank K 𝒜K := by
    set d := Module.finrank F 𝒜
    let b : Module.Basis (Fin d) F 𝒜 := Module.finBasis F 𝒜
    let Bmat : Matrix (Fin n × Fin n) (Fin d) F := Matrix.of fun p i => (b i).val p.fst p.snd
    have hB_inj : LinearMap.ker Bmat.mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
      rw [Submodule.mem_bot]
      have hcomb : ∑ i : Fin d, c i • b i = 0 := by
        apply Subtype.ext
        ext r s
        have hEntry := congrFun hc (r, s)
        have hsum_val : (∑ i : Fin d, c i • b i).val r s = ∑ i : Fin d, c i * (b i).val r s := by
          rw [show (∑ i : Fin d, c i • b i).val = ∑ i : Fin d, (c i • b i).val from
            map_sum 𝒜.val _ _, Matrix.sum_apply]
          refine Finset.sum_congr rfl fun i _ => rfl
        rw [hsum_val]
        simpa only [Matrix.mulVec, dotProduct, Bmat, Matrix.of_apply, Pi.zero_apply,
          Matrix.zero_apply, ZeroMemClass.coe_zero, mul_comm] using hEntry
      have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent c hcomb
      exact funext hlin
    obtain ⟨L, hLB⟩ := LinearMap.exists_leftInverse_of_injective Bmat.mulVecLin hB_inj
    let Lmat : Matrix (Fin d) (Fin n × Fin n) F := LinearMap.toMatrix' L
    have hmat_id : Lmat * Bmat = 1 := by
      apply Matrix.mulVecLin_injective
      rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one, LinearMap.mulVecLin_toMatrix']
      exact hLB
    let v : Fin d → 𝒜K := fun i =>
      ⟨(b i).val.map φ, Algebra.subset_adjoin ⟨(b i).val, (b i).property, rfl⟩⟩
    have hv_li : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmul : (Bmat.map φ).mulVec c = 0 := by
        ext ⟨r, s⟩
        have hEntry := congrFun (congrFun (congrArg Subtype.val hc) r) s
        have hsum_val : (∑ i : Fin d, c i • v i).val r s =
            ∑ i : Fin d, c i * φ ((b i).val r s) := by
          rw [show (∑ i : Fin d, c i • v i).val = ∑ i : Fin d, (c i • v i).val from
            map_sum 𝒜K.val _ _, Matrix.sum_apply]
          refine Finset.sum_congr rfl fun i _ => rfl
        rw [hsum_val] at hEntry
        simpa only [Matrix.mulVec, dotProduct, Bmat, Matrix.map_apply, Matrix.of_apply,
          Pi.zero_apply, Matrix.zero_apply, ZeroMemClass.coe_zero, mul_comm] using hEntry
      have hc0 : c = 0 := by
        calc c = (1 : Matrix (Fin d) (Fin d) K).mulVec c := (Matrix.one_mulVec c).symm
          _ = ((Lmat * Bmat).map φ).mulVec c := by
              rw [hmat_id, Matrix.map_one φ (map_zero _) (map_one _)]
          _ = (Lmat.map φ * Bmat.map φ).mulVec c := by rw [Matrix.map_mul]
          _ = (Lmat.map φ).mulVec ((Bmat.map φ).mulVec c) := by rw [← Matrix.mulVec_mulVec]
          _ = 0 := by rw [hmul, Matrix.mulVec_zero]
      exact congrFun hc0
    have hcard := hv_li.fintype_card_le_finrank
    rwa [Fintype.card_fin] at hcard
  exact hle_K.trans (schur_jacobson_isAlgClosed K n 𝒜K hcommK)

/-- Explicit Schur extremal commutative `F`-subalgebra `{c • 1 + [[0, X], [0, 0]]}` of rectangular
top-right `(n / 2) × (n - n / 2)` square-zero matrices plus scalars. -/
noncomputable def schurExtremalSubalgebra (F : Type u) [Field F] (n : ℕ) :
    Subalgebra F (Matrix (Fin n) (Fin n) F) where
  carrier := {M : Matrix (Fin n) (Fin n) F |
    ∃ c : F, ∀ i j : Fin n, (n / 2 ≤ i.val ∨ j.val < n / 2) → M i j = if i = j then c else 0}
  add_mem' := fun {M₁ M₂} h₁ h₂ => by
    rcases h₁ with ⟨c₁, h₁⟩
    rcases h₂ with ⟨c₂, h₂⟩
    refine ⟨c₁ + c₂, fun i j hij => ?_⟩
    simp only [Matrix.add_apply, h₁ i j hij, h₂ i j hij]
    split_ifs <;> simp only [add_zero]
  mul_mem' := fun {M₁ M₂} h₁ h₂ => by
    rcases h₁ with ⟨c₁, h₁⟩
    rcases h₂ with ⟨c₂, h₂⟩
    refine ⟨c₁ * c₂, fun i j hij => ?_⟩
    rw [Matrix.mul_apply]
    rcases hij with hi | hj
    · rw [Finset.sum_eq_single i]
      · rw [h₁ i i (Or.inl hi), h₂ i j (Or.inl hi)]
        simp only [↓reduceIte, mul_ite, mul_zero]
      · intro k _ hki
        rw [h₁ i k (Or.inl hi)]
        simp only [Ne.symm hki, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single j]
      · rw [h₁ i j (Or.inr hj), h₂ j j (Or.inr hj)]
        simp only [↓reduceIte, ite_mul, zero_mul]
      · intro k _ hkj
        rw [h₂ k j (Or.inr hj)]
        simp only [hkj, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  algebraMap_mem' := fun r =>
    ⟨r, fun i j _ => by
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]⟩

/-- Exact carrier characterization of `schurExtremalSubalgebra F n`. -/
@[simp] theorem mem_schurExtremalSubalgebra_iff (F : Type u) [Field F] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) F) :
    M ∈ schurExtremalSubalgebra F n ↔
      ∃ c : F, ∀ i j : Fin n,
        (n / 2 ≤ i.val ∨ j.val < n / 2) → M i j = if i = j then c else 0 :=
  Iff.rfl

/-- Exact attainment `finrank = n ^ 2 / 4 + 1` of `schurExtremalSubalgebra F n` over every field
`F` and every `n ≥ 1`. -/
theorem schurExtremalSubalgebra_comm_and_finrank (F : Type u) [Field F] {n : ℕ} (hn : 1 ≤ n) :
    (∀ X ∈ schurExtremalSubalgebra F n, ∀ Y ∈ schurExtremalSubalgebra F n, X * Y = Y * X) ∧
    Module.finrank F (schurExtremalSubalgebra F n) = n ^ 2 / 4 + 1 := by
  constructor
  · intro X hX Y hY
    rcases (mem_schurExtremalSubalgebra_iff F n X).mp hX with ⟨c₁, h₁⟩
    rcases (mem_schurExtremalSubalgebra_iff F n Y).mp hY with ⟨c₂, h₂⟩
    let N₁ : Matrix (Fin n) (Fin n) F := X - c₁ • 1
    let N₂ : Matrix (Fin n) (Fin n) F := Y - c₂ • 1
    have hN_mul : ∀ (A B : Matrix (Fin n) (Fin n) F),
        (∀ i j : Fin n, (n / 2 ≤ i.val ∨ j.val < n / 2) → A i j = 0) →
        (∀ i j : Fin n, (n / 2 ≤ i.val ∨ j.val < n / 2) → B i j = 0) →
        A * B = 0 := by
      intro A B hA hB
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val < n / 2
      · rw [hA i k (Or.inr hk), zero_mul]
      · rw [hB k j (Or.inl (not_lt.mp hk)), mul_zero]
    have hN₁ : ∀ i j : Fin n, (n / 2 ≤ i.val ∨ j.val < n / 2) → N₁ i j = 0 := fun i j hij => by
      simp only [N₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, h₁ i j hij, sub_self]
    have hN₂ : ∀ i j : Fin n, (n / 2 ≤ i.val ∨ j.val < n / 2) → N₂ i j = 0 := fun i j hij => by
      simp only [N₂, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, h₂ i j hij, sub_self]
    have hXeq : X = c₁ • 1 + N₁ := (add_sub_cancel _ _).symm
    have hYeq : Y = c₂ • 1 + N₂ := (add_sub_cancel _ _).symm
    rw [hXeq, hYeq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, hN_mul N₁ N₂ hN₁ hN₂, hN_mul N₂ N₁ hN₂ hN₁]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      add_zero]
    rw [mul_comm c₁ c₂, add_assoc, add_comm (c₁ • N₂), ← add_assoc]
  · set p := n / 2
    set q := n - p
    have h0_cond : p ≤ (⟨0, hn⟩ : Fin n).val ∨ (⟨0, hn⟩ : Fin n).val < p := by
      change p ≤ 0 ∨ 0 < p
      omega
    let e : schurExtremalSubalgebra F n ≃ₗ[F] (F × (Fin p → Fin q → F)) :=
      { toFun := fun M =>
          (M.val ⟨0, hn⟩ ⟨0, hn⟩,
            fun a b => M.val ⟨a.val, by omega⟩ ⟨p + b.val, by omega⟩)
        invFun := fun z =>
          ⟨Matrix.of fun i j =>
            (if i = j then z.fst else 0) +
            (if hi : i.val < p then
              if hj : p ≤ j.val then z.snd ⟨i.val, hi⟩ ⟨j.val - p, by omega⟩ else 0
            else 0), by
            refine ⟨z.fst, fun i j hij => ?_⟩
            simp only [Matrix.of_apply]
            rcases hij with hi | hj
            · have hni : ¬ i.val < p := not_lt.mpr hi
              simp only [hni, ↓reduceDIte, add_zero]
            · by_cases hi : i.val < p
              · have hnj : ¬ p ≤ j.val := not_le.mpr hj
                simp only [hi, hnj, ↓reduceDIte, add_zero]
              · simp only [hi, ↓reduceDIte, add_zero]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun M => by
          rcases (mem_schurExtremalSubalgebra_iff F n M.val).mp M.property with ⟨c, hc⟩
          have hc0 : M.val ⟨0, hn⟩ ⟨0, hn⟩ = c := by
            simpa only [↓reduceIte] using hc ⟨0, hn⟩ ⟨0, hn⟩ h0_cond
          apply Subtype.ext
          ext i j
          simp only [Matrix.of_apply, hc0]
          by_cases hi : i.val < p
          · by_cases hj : p ≤ j.val
            · have hne : i ≠ j := fun heq => by
                subst heq
                omega
              simp only [hi, hj, hne, ↓reduceDIte, ↓reduceIte, zero_add]
              exact congrArg₂ M.val (Fin.ext rfl)
                (Fin.ext (by
                  change p + (j.val - p) = j.val
                  omega))
            · simp only [hi, hj, ↓reduceDIte, add_zero]
              exact (hc i j (Or.inr (not_le.mp hj))).symm
          · simp only [hi, ↓reduceDIte, add_zero]
            exact (hc i j (Or.inl (not_lt.mp hi))).symm
        right_inv := fun ⟨c, X⟩ => by
          apply Prod.ext
          · simp only [Matrix.of_apply, ↓reduceIte]
            by_cases h0 : (0 : ℕ) < p
            · have hn0 : ¬ p ≤ (0 : ℕ) := by omega
              simp only [h0, hn0, ↓reduceDIte, add_zero]
            · simp only [h0, ↓reduceDIte, add_zero]
          · ext a b
            have ha : a.val < p := a.isLt
            have hb : p ≤ p + b.val := Nat.le_add_right p b.val
            have hne : (⟨a.val, by omega⟩ : Fin n) ≠ ⟨p + b.val, by omega⟩ := fun h => by
              have := congrArg Fin.val h
              dsimp only at this
              omega
            simp only [Matrix.of_apply, hne, ↓reduceIte, zero_add, ha, hb, ↓reduceDIte,
              Nat.add_sub_cancel_left] }
    rw [LinearEquiv.finrank_eq e, Module.finrank_prod, Module.finrank_self,
      Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have hpq : p * q = n ^ 2 / 4 := by
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · have hn2 : n = 2 * p := by omega
        have hq2 : q = p := by omega
        rw [hq2, hn2, show (2 * p) ^ 2 = 4 * (p * p) by ring,
          Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      · have hn2 : n = 2 * p + 1 := by omega
        have hq2 : q = p + 1 := by omega
        rw [hq2, hn2, show (2 * p + 1) ^ 2 = 4 * (p * (p + 1)) + 1 by ring]
        omega
    rw [hpq, add_comm]

/-- Strict failure of Gerstenhaber's bound for `4` commuting matrices over EVERY field `F`: at
`n = 4`, the `4` top-right elementary matrices generate a `5 > 4`-dimensional commutative unital
`F`-subalgebra. -/
theorem exists_four_commuting_matrices_finrank_five (F : Type u) [Field F] :
    ∃ M₀ M₁ M₂ M₃ : Matrix (Fin 4) (Fin 4) F,
      (∀ X ∈ ({M₀, M₁, M₂, M₃} : Set (Matrix (Fin 4) (Fin 4) F)),
        ∀ Y ∈ ({M₀, M₁, M₂, M₃} : Set (Matrix (Fin 4) (Fin 4) F)), X * Y = Y * X) ∧
      Module.finrank F
        (Algebra.adjoin F ({M₀, M₁, M₂, M₃} : Set (Matrix (Fin 4) (Fin 4) F))) = 5 := by
  let M₀ : Matrix (Fin 4) (Fin 4) F := Matrix.single 0 2 1
  let M₁ : Matrix (Fin 4) (Fin 4) F := Matrix.single 0 3 1
  let M₂ : Matrix (Fin 4) (Fin 4) F := Matrix.single 1 2 1
  let M₃ : Matrix (Fin 4) (Fin 4) F := Matrix.single 1 3 1
  have hmem_single : ∀ (a b : Fin 4), a.val < 2 → 2 ≤ b.val →
      Matrix.single a b (1 : F) ∈ schurExtremalSubalgebra F 4 := by
    intro a b ha hb
    refine ⟨0, fun i j hij => ?_⟩
    have hne : ¬ (a = i ∧ b = j) := by
      rintro ⟨rfl, rfl⟩
      omega
    simp only [Matrix.single, Matrix.of_apply, hne, ↓reduceIte, ite_self]
  have h0 : M₀ ∈ schurExtremalSubalgebra F 4 := hmem_single 0 2 (by decide) (by decide)
  have h1 : M₁ ∈ schurExtremalSubalgebra F 4 := hmem_single 0 3 (by decide) (by decide)
  have h2 : M₂ ∈ schurExtremalSubalgebra F 4 := hmem_single 1 2 (by decide) (by decide)
  have h3 : M₃ ∈ schurExtremalSubalgebra F 4 := hmem_single 1 3 (by decide) (by decide)
  have hschur := schurExtremalSubalgebra_comm_and_finrank F (n := 4) (by decide)
  have hsub_eq : Algebra.adjoin F ({M₀, M₁, M₂, M₃} : Set (Matrix (Fin 4) (Fin 4) F)) =
      schurExtremalSubalgebra F 4 := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      intro X hX
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with rfl | rfl | rfl | rfl <;> assumption
    · intro M hM
      rcases (mem_schurExtremalSubalgebra_iff F 4 M).mp hM with ⟨c, hc⟩
      have hdecomp : M = algebraMap F (Matrix (Fin 4) (Fin 4) F) c +
          M 0 2 • M₀ + M 0 3 • M₁ + M 1 2 • M₂ + M 1 3 • M₃ := by
        ext i j
        have hsingle : ∀ (a b : Fin 4),
            (Matrix.single a b (1 : F)) i j = if a = i ∧ b = j then 1 else 0 := fun _ _ => rfl
        simp only [Matrix.add_apply, Matrix.smul_apply, Algebra.algebraMap_eq_smul_one,
          Matrix.one_apply, smul_eq_mul, M₀, M₁, M₂, M₃, hsingle]
        by_cases htr : i.val < 2 ∧ 2 ≤ j.val
        · have hne : i ≠ j := fun h => by
            subst h
            omega
          have hi01 : i = 0 ∨ i = 1 := by
            rcases i with ⟨iv, hiv⟩
            have hi2 : iv < 2 := htr.left
            interval_cases iv
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hj23 : j = 2 ∨ j = 3 := by
            rcases j with ⟨jv, hjv⟩
            have hj2 : 2 ≤ jv := htr.right
            interval_cases jv
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hi01 with rfl | rfl <;> rcases hj23 with rfl | rfl <;>
            simp only [Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero,
              add_zero, zero_add]
        · have hcond : 4 / 2 ≤ i.val ∨ j.val < 4 / 2 := by omega
          rw [hc i j hcond]
          have hne02 : ¬ ((0 : Fin 4) = i ∧ (2 : Fin 4) = j) := by
            rintro ⟨rfl, rfl⟩
            exact htr ⟨by decide, by decide⟩
          have hne03 : ¬ ((0 : Fin 4) = i ∧ (3 : Fin 4) = j) := by
            rintro ⟨rfl, rfl⟩
            exact htr ⟨by decide, by decide⟩
          have hne12 : ¬ ((1 : Fin 4) = i ∧ (2 : Fin 4) = j) := by
            rintro ⟨rfl, rfl⟩
            exact htr ⟨by decide, by decide⟩
          have hne13 : ¬ ((1 : Fin 4) = i ∧ (3 : Fin 4) = j) := by
            rintro ⟨rfl, rfl⟩
            exact htr ⟨by decide, by decide⟩
          simp only [hne02, hne03, hne12, hne13, ↓reduceIte, mul_zero, add_zero, mul_ite, mul_one]
      rw [hdecomp]
      refine Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.add_mem _
        (Subalgebra.algebraMap_mem _ c)
        (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp only [Set.mem_insert_iff, true_or]))
          _))
        (Subalgebra.smul_mem _ (Algebra.subset_adjoin
          (by simp only [Set.mem_insert_iff, true_or, or_true])) _))
        (Subalgebra.smul_mem _ (Algebra.subset_adjoin
          (by simp only [Set.mem_insert_iff, true_or, or_true])) _))
        (Subalgebra.smul_mem _ (Algebra.subset_adjoin
          (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true])) _)
  refine ⟨M₀, M₁, M₂, M₃, ?_, ?_⟩
  · intro X hX Y hY
    have hX' : X ∈ schurExtremalSubalgebra F 4 := by
      rw [← hsub_eq]
      exact Algebra.subset_adjoin hX
    have hY' : Y ∈ schurExtremalSubalgebra F 4 := by
      rw [← hsub_eq]
      exact Algebra.subset_adjoin hY
    exact hschur.left X hX' Y hY'
  · rw [hsub_eq, hschur.right]
    rfl

end Cslib.Matrix.SmithFrobeniusGerstenhaber
