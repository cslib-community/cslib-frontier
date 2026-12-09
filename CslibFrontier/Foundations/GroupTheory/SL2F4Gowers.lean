/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.IcosahedralRep
public import CslibFrontier.Foundations.GroupTheory.SL2F4
public import CslibFrontier.Foundations.GroupTheory.SL2F4Fourier
public import CslibFrontier.Foundations.RepresentationTheory.MatrixFourierConvolution
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
import CslibFrontier.Foundations.GroupTheory.SL2F4Steinberg
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Abelian Harmonic Analysis and Gowers Quasirandomness on `SL₂(𝔽₄)`

This module develops finite-group matrix Fourier analysis and establishes exact Peter–Weyl
inversion, Plancherel / Parseval identities, the sharp minimum nontrivial representation dimension
`d_min = 3` over fields of characteristic `≠ 2`, Gowers (2008) quasirandom mixing (in both sharp
centered-variance and normalized `L²` forms), the product-free subset ceiling `#A ≤ 24`, and the
Babai–Nikolov–Pyber (2008) triple-product coverage theorem on `SL₂(𝔽₄) ≅ A₅`.

1. **Generic finite-group matrix Fourier transform and convolution** (re-exported from
   `CslibFrontier.Foundations.RepresentationTheory.MatrixFourierConvolution`):
   * `Cslib.fourierMat`, `Cslib.groupConv`, and `Cslib.frobNormSq`,
   * `Cslib.fourierMat_groupConv` and `Cslib.frobNormSq_eq_trace_mul_transpose`,
   * `Cslib.frobNormSq_mul_le` and `Cslib.trace_mul_transpose_sq_le` (Cauchy–Schwarz and
     Frobenius submultiplicativity over `ℝ`).
2. **Orthonormal real irreducible representations of `SL₂(𝔽₄)`:**
   `Cslib.GF4.icosahedralRepSL2` (`ρ₃`) and `Cslib.GF4.icosahedralConjRepSL2` (`ρ₃'`) are already
   orthogonal in `SO(3, ℝ)`. Because `stdPermRep4` and `symTracelessRep5` in
   `CslibFrontier.Foundations.GroupTheory.SL2F4Fourier` use pure-integer non-orthonormal bases, we
   construct their orthogonal equivalents `Cslib.GF4.stdPermRep4OrthSL2` (via the `5 × 4` Helmert
   isometry onto `1⊥`) and `Cslib.GF4.symTracelessRep5OrthSL2` (via an orthonormal basis of
   traceless symmetric `3 × 3` matrices), proving orthogonality and pointwise character equality
   with `stdPermRep4SL2` and `symTracelessRep5SL2`.
3. **Peter–Weyl inversion, Plancherel, and Parseval on `SL₂(𝔽₄)`:**
   Combining matrix orthogonality `(ρ g)ᵀ = ρ g⁻¹` with `Cslib.regularChar_a5` gives
   `Cslib.GF4.peterWeyl_inversion_sl2GF4`, `Cslib.GF4.plancherel_inner_sl2GF4`, and
   `Cslib.GF4.parseval_sl2GF4` (`1² + 3² + 3² + 4² + 5² = 60`).
4. **Quasirandomness (`d_min = 3`), product-free bound (`#A ≤ 24`), and triple products:**
   * `Cslib.GF4.three_le_dim_of_nontrivial_rep_sl2GF4`: by simplicity of `A₅` and
     `Cslib.GF4.not_exists_injective_hom_sl2GF4_gl_of_char_ne_two`, every nontrivial homomorphism
     `GF4.SL2 →* Matrix (Fin d) (Fin d) K` over a field `K` with `2 ≠ 0` has `3 ≤ d`.
   * `Cslib.GF4.gowers_mixing_centered_sq_sl2GF4` and `Cslib.GF4.gowers_mixing_sl2GF4`: sharp
     centered-variance and normalized `L²` trilinear mixing bounds with constant `d_min = 3`.
   * `Cslib.GF4.card_mul_le_of_disjoint_mul_sl2GF4`: disjointness of `A * B` and `C` forces
     `3 * A.card * B.card * C.card ≤ (60 - A.card) * (60 - B.card) * (60 - C.card)`.
   * `Cslib.GF4.card_le_twentyFour_of_productFree_sl2GF4`: every product-free subset `A` of
     `SL₂(𝔽₄)` satisfies `A.card ≤ 24` (since `3 * 25³ = 46875 > 42875 = 35³`).
   * `Cslib.GF4.mul_triple_eq_univ_sl2GF4` and
     `Cslib.GF4.mul_triple_eq_univ_of_card_ge_twentyFive_sl2GF4`: Babai–Nikolov–Pyber triple-product
     coverage (`A * B * C = SL₂(𝔽₄)` whenever `(60 - #A)(60 - #B)(60 - #C) < 3 #A #B #C`, and in
     particular whenever `25 ≤ #A, #B, #C`).

## Main definitions

* `Cslib.GF4.stdPermRep4OrthSL2`: orthogonal 4D standard permutation representation of `SL₂(𝔽₄)`.
* `Cslib.GF4.symTracelessRep5OrthSL2`: orthogonal 5D traceless symmetric adjoint representation of
  `SL₂(𝔽₄)`.
  (`Cslib.fourierMat`, `Cslib.groupConv`, and `Cslib.frobNormSq` are defined in
  `CslibFrontier.Foundations.RepresentationTheory.MatrixFourierConvolution` and re-exported here.)

## Main results

* `Cslib.frobNormSq_mul_le`, `Cslib.trace_mul_transpose_sq_le`: real Frobenius Cauchy–Schwarz and
  submultiplicativity bounds (complementing the re-exported `Cslib.fourierMat_groupConv` and
  `Cslib.frobNormSq_eq_trace_mul_transpose`).
* `Cslib.GF4.stdPermRep4OrthSL2_orthogonal`, `Cslib.GF4.trace_stdPermRep4OrthSL2`,
  `Cslib.GF4.symTracelessRep5OrthSL2_orthogonal`, `Cslib.GF4.trace_symTracelessRep5OrthSL2`:
  orthogonality and character agreement for the 4D and 5D representations.
* `Cslib.GF4.peterWeyl_inversion_sl2GF4`, `Cslib.GF4.plancherel_inner_sl2GF4`,
  `Cslib.GF4.parseval_sl2GF4`: exact non-Abelian Fourier inversion, Plancherel, and Parseval on
  `SL₂(𝔽₄)`.
* `Cslib.GF4.three_le_dim_of_nontrivial_rep_sl2GF4`: sharp minimum nontrivial representation
  dimension `3 ≤ d` over any field of characteristic `≠ 2`.
* `Cslib.GF4.gowers_mixing_centered_sq_sl2GF4`, `Cslib.GF4.gowers_mixing_sl2GF4`: Gowers
  quasirandom mixing inequalities on `SL₂(𝔽₄)`.
* `Cslib.GF4.card_mul_le_of_disjoint_mul_sl2GF4`,
  `Cslib.GF4.card_le_twentyFour_of_productFree_sl2GF4`: centered Gowers avoidance bound and
  `#A ≤ 24` product-free ceiling on `SL₂(𝔽₄)` (tight for the centered Gowers cubic inequality
  `3 * k ^ 3 ≤ (60 - k) ^ 3`: `3 * 24³ = 41472 ≤ 46656 = 36³` vs.
  `3 * 25³ = 46875 > 42875 = 35³`; the exact maximum product-free size in `SL₂(𝔽₄)` is not proved
  here, with a size-`12` witness in tests).
* `Cslib.GF4.mul_triple_eq_univ_sl2GF4`,
  `Cslib.GF4.mul_triple_eq_univ_of_card_ge_twentyFive_sl2GF4`: Babai–Nikolov–Pyber triple-product
  coverage on `SL₂(𝔽₄)`.
-/

public section

namespace Cslib

open Matrix Finset

/-! ### Section 1: Real Frobenius submultiplicativity and Cauchy–Schwarz -/

/-- Real Frobenius norm squared is nonnegative. -/
private theorem frobNormSq_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- **Frobenius submultiplicativity over `ℝ`:** `‖A * B‖_F² ≤ ‖A‖_F² * ‖B‖_F²`. -/
theorem frobNormSq_mul_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  calc frobNormSq (A * B)
      = ∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin d, A i k * B k j) ^ 2 := by
          simp only [frobNormSq, Matrix.mul_apply, sq]
    _ ≤ ∑ i : Fin d, ∑ j : Fin d,
          (∑ k : Fin d, A i k ^ 2) * (∑ k : Fin d, B k j ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_mul_sq_le_sq_mul_sq univ (fun k => A i k) (fun k => B k j)
    _ = (∑ i : Fin d, ∑ k : Fin d, A i k ^ 2) *
          (∑ j : Fin d, ∑ k : Fin d, B k j ^ 2) := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = frobNormSq A * frobNormSq B := by
          rw [Finset.sum_comm (s := univ) (t := univ) (f := fun j k => B k j ^ 2)]
          simp only [frobNormSq, sq]

/-- **Frobenius Cauchy–Schwarz inequality over `ℝ`:** `(A * Bᵀ).trace² ≤ ‖A‖_F² * ‖B‖_F²`. -/
theorem trace_mul_transpose_sq_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    (A * Bᵀ).trace ^ 2 ≤ frobNormSq A * frobNormSq B := by
  have htr : (A * Bᵀ).trace = ∑ p : Fin d × Fin d, A p.1 p.2 * B p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hf : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      frobNormSq M = ∑ p : Fin d × Fin d, M p.1 p.2 ^ 2 := fun M => by
    rw [Fintype.sum_prod_type]
    simp only [frobNormSq, sq]
  rw [htr, hf A, hf B]
  exact Finset.sum_mul_sq_le_sq_mul_sq univ (fun p : Fin d × Fin d => A p.1 p.2)
    (fun p : Fin d × Fin d => B p.1 p.2)

/-! ### Section 2: Orthonormalized 4D and 5D real irreps of `SL₂(𝔽₄)` -/

namespace GF4

private theorem inv_sqrt_sq {r : ℝ} (hr : 0 ≤ r) : ((Real.sqrt r)⁻¹) ^ 2 = r⁻¹ := by
  rw [inv_pow, Real.sq_sqrt hr]

/-- The `5 × 4` Helmert isometry matrix whose columns form an orthonormal basis of
`{v : Fin 5 → ℝ | ∑ i, v i = 0}`. -/
private noncomputable def helmertMat : Matrix (Fin 5) (Fin 4) ℝ :=
  let s2 := (Real.sqrt 2)⁻¹
  let s6 := (Real.sqrt 6)⁻¹
  let s12 := (Real.sqrt 12)⁻¹
  let s20 := (Real.sqrt 20)⁻¹
  !![ s2,     s6,      s12,      s20;
     -s2,     s6,      s12,      s20;
       0, -2 * s6,     s12,      s20;
       0,      0, -3 * s12,      s20;
       0,      0,        0, -4 * s20]

private theorem helmertMat_transpose_mul : helmertMatᵀ * helmertMat = 1 := by
  refine Matrix.ext fun i j => ?_
  have h2 : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := inv_sqrt_sq (by norm_num)
  have h6 : ((Real.sqrt 6)⁻¹) ^ 2 = (6 : ℝ)⁻¹ := inv_sqrt_sq (by norm_num)
  have h12 : ((Real.sqrt 12)⁻¹) ^ 2 = (12 : ℝ)⁻¹ := inv_sqrt_sq (by norm_num)
  have h20 : ((Real.sqrt 20)⁻¹) ^ 2 = (20 : ℝ)⁻¹ := inv_sqrt_sq (by norm_num)
  by_cases hij : i = j
  · subst hij
    fin_cases i <;>
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, helmertMat,
        Fin.sum_univ_five, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
        Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte];
        ring_nf; simp only [h2, h6, h12, h20]; norm_num)
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij |
        (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, helmertMat,
          Fin.sum_univ_five, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
          Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte,
          Fin.reduceEq]; ring)

private def onesMat5 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun _ _ => 1

private theorem helmertMat_mul_transpose :
    helmertMat * helmertMatᵀ = 1 - (1 / 5 : ℝ) • onesMat5 := by
  refine Matrix.ext fun i j => ?_
  have h2 : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := inv_sqrt_sq (by norm_num)
  have h6 : ((Real.sqrt 6)⁻¹) ^ 2 = (6 : ℝ)⁻¹ := inv_sqrt_sq (by norm_num)
  have h12 : ((Real.sqrt 12)⁻¹) ^ 2 = (12 : ℝ)⁻¹ := inv_sqrt_sq (by norm_num)
  have h20 : ((Real.sqrt 20)⁻¹) ^ 2 = (20 : ℝ)⁻¹ := inv_sqrt_sq (by norm_num)
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, onesMat5, helmertMat, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Fin.reduceEq];
      ring_nf; simp only [h2, h6, h12, h20]; norm_num)

private theorem helmertMat_transpose_mul_onesMat5 : helmertMatᵀ * onesMat5 = 0 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, onesMat5, helmertMat,
      Fin.sum_univ_five, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; ring)

private def permMat5 (π : Equiv.Perm (Fin 5)) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j => if π j = i then 1 else 0

private theorem permMat5_one : permMat5 1 = 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [permMat5, Matrix.of_apply, Equiv.Perm.coe_one, id_eq, Matrix.one_apply, eq_comm]

private theorem permMat5_mul (π σ : Equiv.Perm (Fin 5)) :
    permMat5 (π * σ) = permMat5 π * permMat5 σ := by
  refine Matrix.ext fun i j => ?_
  simp only [permMat5, Matrix.of_apply, Matrix.mul_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (σ j)]
  · simp only [↓reduceIte, mul_one]; rfl
  · intro k _ hk
    simp only [hk.symm, ↓reduceIte, mul_zero]
  · intro h; exact absurd (mem_univ _) h

private theorem permMat5_transpose (π : Equiv.Perm (Fin 5)) :
    (permMat5 π)ᵀ = permMat5 π⁻¹ := by
  refine Matrix.ext fun i j => ?_
  simp only [permMat5, Matrix.transpose_apply, Matrix.of_apply]
  have hiff : π i = j ↔ π⁻¹ j = i := by
    constructor <;> intro h <;> subst h <;> simp
  simp only [hiff]

private theorem permMat5_mul_onesMat5 (π : Equiv.Perm (Fin 5)) :
    permMat5 π * onesMat5 = onesMat5 := by
  refine Matrix.ext fun i j => ?_
  simp only [permMat5, onesMat5, Matrix.mul_apply, Matrix.of_apply, mul_one]
  rw [Finset.sum_eq_single (π⁻¹ i)]
  · simp
  · intro k _ hk
    have hne : π k ≠ i := fun h => hk (by rw [← h]; simp)
    simp only [hne, ↓reduceIte]
  · intro h; exact absurd (mem_univ _) h

/-- **Orthogonal 4D standard permutation representation of `SL₂(𝔽₄)`**, acting on
`{v : Fin 5 → ℝ | ∑ i, v i = 0}` in the orthonormal Helmert basis. -/
noncomputable def stdPermRep4OrthSL2 : GF4.SL2 →* Matrix (Fin 4) (Fin 4) ℝ where
  toFun g := helmertMatᵀ * permMat5 (sl2GF4EquivAlternatingGroup g).val * helmertMat
  map_one' := by
    rw [map_one, Subgroup.coe_one, permMat5_one, Matrix.mul_one, helmertMat_transpose_mul]
  map_mul' a b := by
    rw [map_mul, Subgroup.coe_mul, permMat5_mul]
    calc helmertMatᵀ * (permMat5 (sl2GF4EquivAlternatingGroup a).val *
            permMat5 (sl2GF4EquivAlternatingGroup b).val) * helmertMat
        = helmertMatᵀ * permMat5 (sl2GF4EquivAlternatingGroup a).val *
            (1 - (1 / 5 : ℝ) • onesMat5) *
            permMat5 (sl2GF4EquivAlternatingGroup b).val * helmertMat := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.mul_assoc, permMat5_mul_onesMat5]
            rw [← Matrix.mul_assoc helmertMatᵀ onesMat5, helmertMat_transpose_mul_onesMat5,
              Matrix.zero_mul, smul_zero, sub_zero]
      _ = (helmertMatᵀ * permMat5 (sl2GF4EquivAlternatingGroup a).val * helmertMat) *
            (helmertMatᵀ * permMat5 (sl2GF4EquivAlternatingGroup b).val * helmertMat) := by
            rw [← helmertMat_mul_transpose]
            simp only [Matrix.mul_assoc]

/-- Every matrix in the image of `stdPermRep4OrthSL2` is orthogonal (`Mᵀ * M = 1`). -/
theorem stdPermRep4OrthSL2_orthogonal (g : GF4.SL2) :
    (stdPermRep4OrthSL2 g)ᵀ * stdPermRep4OrthSL2 g = 1 := by
  have ht : (stdPermRep4OrthSL2 g)ᵀ = stdPermRep4OrthSL2 g⁻¹ := by
    change (helmertMatᵀ * permMat5 (sl2GF4EquivAlternatingGroup g).val * helmertMat)ᵀ =
      helmertMatᵀ * permMat5 (sl2GF4EquivAlternatingGroup g⁻¹).val * helmertMat
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, permMat5_transpose,
      Matrix.mul_assoc, map_inv, Subgroup.coe_inv]
  rw [ht, ← map_mul, inv_mul_cancel, map_one]

/-- `stdPermRep4OrthSL2` has the same character as `stdPermRep4SL2`. -/
theorem trace_stdPermRep4OrthSL2 (g : GF4.SL2) :
    (stdPermRep4OrthSL2 g).trace = (stdPermRep4SL2 g).val.trace := by
  let a := sl2GF4EquivAlternatingGroup g
  change (helmertMatᵀ * permMat5 a.val * helmertMat).trace = (stdPermRep4 a).val.trace
  rw [trace_stdPermRep4, Matrix.trace_mul_comm, ← Matrix.mul_assoc, helmertMat_mul_transpose,
    Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, Matrix.trace_mul_comm onesMat5, permMat5_mul_onesMat5]
  have htr_p : (permMat5 a.val).trace =
      ((Finset.univ.filter fun i : Fin 5 => a.val i = i).card : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply, permMat5, Matrix.of_apply, Finset.sum_boole]
  have htr_ones : onesMat5.trace = 5 := by
    simp only [Matrix.trace, Matrix.diag_apply, onesMat5, Matrix.of_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  rw [htr_p, htr_ones]
  norm_num

/-- Normalization factors for the Frobenius-orthonormal basis of traceless symmetric `3 × 3`
real matrices. -/
private noncomputable def orthSymScale5 (i : Fin 5) : ℝ :=
  if i = 4 then (Real.sqrt 6)⁻¹ else (Real.sqrt 2)⁻¹

/-- Integer directions of the Frobenius-orthonormal basis of traceless symmetric `3 × 3` real
matrices. -/
private def orthSymInt5 : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ
  | ⟨0, _⟩ => !![0, 1, 0; 1, 0, 0; 0, 0, 0]
  | ⟨1, _⟩ => !![0, 0, 1; 0, 0, 0; 1, 0, 0]
  | ⟨2, _⟩ => !![0, 0, 0; 0, 0, 1; 0, 1, 0]
  | ⟨3, _⟩ => !![1, 0, 0; 0, -1, 0; 0, 0, 0]
  | ⟨4, _⟩ => !![1, 0, 0; 0, 1, 0; 0, 0, -2]

/-- Orthonormal basis of traceless symmetric `3 × 3` real matrices under the Frobenius inner
product `(X * Y).trace`. -/
private noncomputable def orthSymBasis5 (i : Fin 5) : Matrix (Fin 3) (Fin 3) ℝ :=
  orthSymScale5 i • orthSymInt5 i

private theorem orthSymScale5_sq (i : Fin 5) :
    orthSymScale5 i ^ 2 = if i = 4 then (6 : ℝ)⁻¹ else (2 : ℝ)⁻¹ := by
  dsimp only [orthSymScale5]
  split_ifs <;> exact inv_sqrt_sq (by norm_num)

private theorem orthSymBasis5_symm (j : Fin 5) : (orthSymBasis5 j)ᵀ = orthSymBasis5 j := by
  refine Matrix.ext fun r s => ?_
  rw [orthSymBasis5, Matrix.transpose_smul]
  fin_cases j <;> fin_cases r <;> fin_cases s <;> simp [orthSymInt5]

private theorem orthSymBasis5_trace (j : Fin 5) : (orthSymBasis5 j).trace = 0 := by
  rw [orthSymBasis5, Matrix.trace_smul, smul_eq_mul]
  suffices h : (orthSymInt5 j).trace = 0 by rw [h, mul_zero]
  fin_cases j <;>
    (simp only [orthSymInt5, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue]; norm_num)

private theorem orthSymBasis5_inner (i j : Fin 5) :
    (orthSymBasis5 i * orthSymBasis5 j).trace = if i = j then 1 else 0 := by
  rw [orthSymBasis5, orthSymBasis5, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    fin_cases i <;>
      (simp only [orthSymInt5, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, ↓reduceIte];
        rw [← mul_assoc, ← sq, orthSymScale5_sq]; norm_num)
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij |
        (simp only [orthSymInt5, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Fin.reduceEq]; norm_num)

private theorem orthSymBasis5_repr {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hsym : Yᵀ = Y) (htr : Y.trace = 0) :
    Y = ∑ k : Fin 5, (orthSymBasis5 k * Y).trace • orthSymBasis5 k := by
  have hterm : ∀ k : Fin 5,
      (orthSymBasis5 k * Y).trace • orthSymBasis5 k =
        (orthSymScale5 k ^ 2 * (orthSymInt5 k * Y).trace) • orthSymInt5 k := fun k => by
    rw [orthSymBasis5, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_smul]
    congr 1; ring
  simp_rw [hterm, orthSymScale5_sq]
  have hsym_eq : ∀ a b : Fin 3, Y b a = Y a b := fun a b => congrFun (congrFun hsym a) b
  rw [Matrix.trace, Fin.sum_univ_three] at htr
  simp only [Matrix.diag_apply] at htr
  refine Matrix.ext fun r s => ?_
  fin_cases r <;> fin_cases s <;>
    (simp only [Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_five, orthSymInt5,
      smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, ↓reduceIte, Fin.reduceEq];
      linarith [hsym_eq 0 1, hsym_eq 0 2, hsym_eq 1 2])

/-- Helper: for any orthogonal matrix representation `ρ`, `(ρ g)ᵀ = ρ g⁻¹`. -/
private theorem transpose_eq_inv_of_orth {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ) (horth : ∀ x : G, (ρ x)ᵀ * ρ x = 1) (g : G) :
    (ρ g)ᵀ = ρ g⁻¹ := by
  calc (ρ g)ᵀ = (ρ g)ᵀ * (ρ g * ρ g⁻¹) := by rw [← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    _ = ((ρ g)ᵀ * ρ g) * ρ g⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = ρ g⁻¹ := by rw [horth g, Matrix.one_mul]

/-- **Orthogonal 5D symmetric traceless adjoint representation of `SL₂(𝔽₄)`**, given by the
conjugation action `X ↦ ρ₃(g) X ρ₃(g)ᵀ` in the Frobenius-orthonormal basis `orthSymBasis5`. -/
noncomputable def symTracelessRep5OrthSL2 : GF4.SL2 →* Matrix (Fin 5) (Fin 5) ℝ where
  toFun g := Matrix.of fun i j =>
    (orthSymBasis5 i * ((icosahedralRepSL2 g).val * orthSymBasis5 j *
        (icosahedralRepSL2 g).valᵀ)).trace
  map_one' := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul,
      Matrix.transpose_one, Matrix.mul_one, orthSymBasis5_inner, Matrix.one_apply]
  map_mul' a b := by
    refine Matrix.ext fun i j => ?_
    set Q₁ := (icosahedralRepSL2 a).val
    set Q₂ := (icosahedralRepSL2 b).val
    set Y := Q₂ * orthSymBasis5 j * Q₂ᵀ
    have hY_sym : Yᵀ = Y := by
      simp only [Y, Matrix.transpose_mul, Matrix.transpose_transpose, orthSymBasis5_symm,
        Matrix.mul_assoc]
    have hY_tr : Y.trace = 0 := by
      simp only [Y]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, icosahedralRepSL2_orthogonal b,
        Matrix.one_mul, orthSymBasis5_trace]
    have hconj : (Q₁ * Q₂) * orthSymBasis5 j * (Q₁ * Q₂)ᵀ =
        ∑ k : Fin 5, (orthSymBasis5 k * Y).trace • (Q₁ * orthSymBasis5 k * Q₁ᵀ) := by
      calc (Q₁ * Q₂) * orthSymBasis5 j * (Q₁ * Q₂)ᵀ
          = Q₁ * Y * Q₁ᵀ := by simp only [Y, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Q₁ * (∑ k : Fin 5, (orthSymBasis5 k * Y).trace • orthSymBasis5 k) * Q₁ᵀ := by
              rw [← orthSymBasis5_repr hY_sym hY_tr]
        _ = ∑ k : Fin 5, (orthSymBasis5 k * Y).trace • (Q₁ * orthSymBasis5 k * Q₁ᵀ) := by
              simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.of_apply, Matrix.mul_apply, map_mul, Matrix.SpecialLinearGroup.coe_mul]
    change (orthSymBasis5 i * ((Q₁ * Q₂) * orthSymBasis5 j * (Q₁ * Q₂)ᵀ)).trace = _
    rw [hconj, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]

/-- Every matrix in the image of `symTracelessRep5OrthSL2` is orthogonal (`Mᵀ * M = 1`). -/
theorem symTracelessRep5OrthSL2_orthogonal (g : GF4.SL2) :
    (symTracelessRep5OrthSL2 g)ᵀ * symTracelessRep5OrthSL2 g = 1 := by
  have hQt : (icosahedralRepSL2 g).valᵀ = (icosahedralRepSL2 g⁻¹).val :=
    transpose_eq_inv_of_orth (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2)
      icosahedralRepSL2_orthogonal g
  have ht : (symTracelessRep5OrthSL2 g)ᵀ = symTracelessRep5OrthSL2 g⁻¹ := by
    refine Matrix.ext fun i j => ?_
    change (orthSymBasis5 j *
        ((icosahedralRepSL2 g).val * orthSymBasis5 i * (icosahedralRepSL2 g).valᵀ)).trace =
      (orthSymBasis5 i *
        ((icosahedralRepSL2 g⁻¹).val * orthSymBasis5 j * (icosahedralRepSL2 g⁻¹).valᵀ)).trace
    rw [← hQt, Matrix.transpose_transpose]
    calc (orthSymBasis5 j *
            ((icosahedralRepSL2 g).val * orthSymBasis5 i * (icosahedralRepSL2 g).valᵀ)).trace
        = ((orthSymBasis5 j * (icosahedralRepSL2 g).val) *
            (orthSymBasis5 i * (icosahedralRepSL2 g).valᵀ)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((orthSymBasis5 i * (icosahedralRepSL2 g).valᵀ) *
            (orthSymBasis5 j * (icosahedralRepSL2 g).val)).trace :=
            Matrix.trace_mul_comm _ _
      _ = (orthSymBasis5 i *
            ((icosahedralRepSL2 g).valᵀ * orthSymBasis5 j * (icosahedralRepSL2 g).val)).trace := by
            simp only [Matrix.mul_assoc]
  rw [ht, ← map_mul, inv_mul_cancel, map_one]

/-- `symTracelessRep5OrthSL2` has the same character as `symTracelessRep5SL2`. -/
theorem trace_symTracelessRep5OrthSL2 (g : GF4.SL2) :
    (symTracelessRep5OrthSL2 g).trace = (symTracelessRep5SL2 g).val.trace := by
  let a := sl2GF4EquivAlternatingGroup g
  set Q := (icosahedralRep a).val
  have hsq : (icosahedralRep (a ^ 2)).val = Q * Q := by
    rw [map_pow, Matrix.SpecialLinearGroup.coe_pow, sq]
  have htr_orth : (Qᵀ * Q).trace = 3 := by
    rw [icosahedralRep_orthogonal a, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hterm : ∀ i : Fin 5,
      (orthSymBasis5 i * (Q * orthSymBasis5 i * Qᵀ)).trace =
        orthSymScale5 i ^ 2 * (orthSymInt5 i * (Q * orthSymInt5 i * Qᵀ)).trace := fun i => by
    simp only [orthSymBasis5, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    ring
  change (∑ i : Fin 5, (orthSymBasis5 i * (Q * orthSymBasis5 i * Qᵀ)).trace) =
    (symTracelessRep5 a).val.trace
  rw [trace_symTracelessRep5, hsq]
  simp_rw [hterm, orthSymScale5_sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three] at htr_orth
  simp only [Fin.sum_univ_five, orthSymInt5, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
    ↓reduceIte, Fin.reduceEq]
  linarith

/-! ### Section 3: Peter–Weyl inversion, Plancherel, and Parseval on `SL₂(𝔽₄)` -/

private theorem trace_fourierMat_mul_transpose_of_orth {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ) (horth : ∀ x : G, (ρ x)ᵀ * ρ x = 1)
    (f : G → ℝ) (g : G) :
    (fourierMat ρ f * (ρ g)ᵀ).trace = ∑ x : G, f x * (ρ (x * g⁻¹)).trace := by
  rw [transpose_eq_inv_of_orth ρ horth g]
  simp only [fourierMat, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, ← map_mul]

private theorem sum_trace_mul_transpose_mul {G : Type*} [MulOneClass G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (h : G → ℝ) :
    (∑ g : G, (M * (ρ g)ᵀ).trace * h g) = (M * (fourierMat ρ h)ᵀ).trace := by
  simp only [fourierMat, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.mul_sum,
    Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun g _ => mul_comm _ _

/-- **Peter–Weyl Fourier inversion on `SL₂(𝔽₄)`:** every real function `f : GF4.SL2 → ℝ` is
reconstructed pointwise from its matrix Fourier coefficients at the five orthogonal real irreps
`{1, ρ₃, ρ₃', ρ₄, ρ₅}` (`1² + 3² + 3² + 4² + 5² = 60`). -/
theorem peterWeyl_inversion_sl2GF4 (f : GF4.SL2 → ℝ) (g : GF4.SL2) :
    60 * f g =
      (∑ x : GF4.SL2, f x) +
      3 * (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) f *
        (icosahedralRepSL2 g).valᵀ).trace +
      3 * (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) f *
        (icosahedralConjRepSL2 g).valᵀ).trace +
      4 * (fourierMat stdPermRep4OrthSL2 f * (stdPermRep4OrthSL2 g)ᵀ).trace +
      5 * (fourierMat symTracelessRep5OrthSL2 f * (symTracelessRep5OrthSL2 g)ᵀ).trace := by
  have horth3' : ∀ x : GF4.SL2,
      ((Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) x)ᵀ *
        (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) x = 1 :=
    fun x => icosahedralConjRep_orthogonal (sl2GF4EquivAlternatingGroup x)
  have hcoe3 : (icosahedralRepSL2 g).val =
      (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) g := rfl
  have hcoe3' : (icosahedralConjRepSL2 g).val =
      (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) g := rfl
  rw [hcoe3, hcoe3',
      trace_fourierMat_mul_transpose_of_orth
        (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2)
        icosahedralRepSL2_orthogonal f g,
      trace_fourierMat_mul_transpose_of_orth
        (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2)
        horth3' f g,
      trace_fourierMat_mul_transpose_of_orth stdPermRep4OrthSL2
        stdPermRep4OrthSL2_orthogonal f g,
      trace_fourierMat_mul_transpose_of_orth symTracelessRep5OrthSL2
        symTracelessRep5OrthSL2_orthogonal f g]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm : ∀ x : GF4.SL2,
      f x + 3 * (f x * (icosahedralRepSL2 (x * g⁻¹)).val.trace) +
        3 * (f x * (icosahedralConjRepSL2 (x * g⁻¹)).val.trace) +
        4 * (f x * (stdPermRep4OrthSL2 (x * g⁻¹)).trace) +
        5 * (f x * (symTracelessRep5OrthSL2 (x * g⁻¹)).trace) =
      if x = g then 60 * f g else 0 := fun x => by
    rw [trace_stdPermRep4OrthSL2, trace_symTracelessRep5OrthSL2]
    have hfac :
        f x + 3 * (f x * (icosahedralRepSL2 (x * g⁻¹)).val.trace) +
          3 * (f x * (icosahedralConjRepSL2 (x * g⁻¹)).val.trace) +
          4 * (f x * (stdPermRep4SL2 (x * g⁻¹)).val.trace) +
          5 * (f x * (symTracelessRep5SL2 (x * g⁻¹)).val.trace) =
        f x * (1 + 3 * (icosahedralRep (sl2GF4EquivAlternatingGroup (x * g⁻¹))).val.trace +
          3 * (icosahedralConjRep (sl2GF4EquivAlternatingGroup (x * g⁻¹))).val.trace +
          4 * (stdPermRep4 (sl2GF4EquivAlternatingGroup (x * g⁻¹))).val.trace +
          5 * (symTracelessRep5 (sl2GF4EquivAlternatingGroup (x * g⁻¹))).val.trace) := by
      simp only [icosahedralRepSL2, icosahedralConjRepSL2, stdPermRep4SL2, symTracelessRep5SL2,
        MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      ring
    rw [hfac, regularChar_a5]
    have hiff : sl2GF4EquivAlternatingGroup (x * g⁻¹) = 1 ↔ x = g := by
      rw [map_eq_one_iff _ sl2GF4EquivAlternatingGroup.injective, mul_inv_eq_one]
    by_cases hxg : x = g
    · subst hxg
      simp only [hiff.mpr rfl, ↓reduceIte, mul_comm]
    · simp only [mt hiff.mp hxg, hxg, ↓reduceIte, mul_zero]
  symm
  calc (∑ x : GF4.SL2,
          (f x + 3 * (f x * ((Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2)
              (x * g⁻¹)).trace) +
            3 * (f x * ((Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2)
              (x * g⁻¹)).trace) +
            4 * (f x * (stdPermRep4OrthSL2 (x * g⁻¹)).trace) +
            5 * (f x * (symTracelessRep5OrthSL2 (x * g⁻¹)).trace)))
      = ∑ x : GF4.SL2, if x = g then 60 * f g else 0 :=
          Finset.sum_congr rfl fun x _ => hterm x
    _ = 60 * f g := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Plancherel inner-product identity on `SL₂(𝔽₄)`.** -/
theorem plancherel_inner_sl2GF4 (f h : GF4.SL2 → ℝ) :
    60 * ∑ g : GF4.SL2, f g * h g =
      (∑ x : GF4.SL2, f x) * (∑ y : GF4.SL2, h y) +
      3 * (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) f *
        (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) h)ᵀ).trace +
      3 * (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) f *
        (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) h)ᵀ).trace +
      4 * (fourierMat stdPermRep4OrthSL2 f * (fourierMat stdPermRep4OrthSL2 h)ᵀ).trace +
      5 * (fourierMat symTracelessRep5OrthSL2 f *
        (fourierMat symTracelessRep5OrthSL2 h)ᵀ).trace := by
  rw [Finset.mul_sum]
  have hstep : ∀ g : GF4.SL2, 60 * (f g * h g) = (60 * f g) * h g := fun g => by ring
  have hcoe3 : ∀ g : GF4.SL2, (icosahedralRepSL2 g).val =
      (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) g := fun _ => rfl
  have hcoe3' : ∀ g : GF4.SL2, (icosahedralConjRepSL2 g).val =
      (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) g := fun _ => rfl
  simp_rw [hstep, peterWeyl_inversion_sl2GF4 f, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, hcoe3, hcoe3']
  rw [sum_trace_mul_transpose_mul (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2),
    sum_trace_mul_transpose_mul (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2),
    sum_trace_mul_transpose_mul stdPermRep4OrthSL2,
    sum_trace_mul_transpose_mul symTracelessRep5OrthSL2]

/-- **Parseval identity on `SL₂(𝔽₄)`.** -/
theorem parseval_sl2GF4 (f : GF4.SL2 → ℝ) :
    60 * ∑ g : GF4.SL2, f g ^ 2 =
      (∑ x : GF4.SL2, f x) ^ 2 +
      3 * frobNormSq
        (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) f) +
      3 * frobNormSq
        (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) f) +
      4 * frobNormSq (fourierMat stdPermRep4OrthSL2 f) +
      5 * frobNormSq (fourierMat symTracelessRep5OrthSL2 f) := by
  simpa only [sq, frobNormSq_eq_trace_mul_transpose] using plancherel_inner_sl2GF4 f f

/-! ### Section 4: Minimum nontrivial representation dimension `d_min = 3` -/

/-- **Minimum nontrivial linear representation dimension of `SL₂(𝔽₄)` over fields of characteristic
`≠ 2`:** by simplicity of `A₅ ≅ SL₂(𝔽₄)` and
`Cslib.GF4.not_exists_injective_hom_sl2GF4_gl_of_char_ne_two`, every nontrivial homomorphism
`GF4.SL2 →* Matrix (Fin d) (Fin d) K` has `3 ≤ d` (sharp over `ℝ` via `icosahedralRepSL2`). -/
theorem three_le_dim_of_nontrivial_rep_sl2GF4
    {K : Type*} [Field K] [NeZero (2 : K)] {d : ℕ}
    (ρ : GF4.SL2 →* Matrix (Fin d) (Fin d) K) (hρ : ∃ g : GF4.SL2, ρ g ≠ 1) :
    3 ≤ d := by
  by_contra hlt
  have hle : d ≤ 2 := by omega
  let φ : GF4.SL2 →* Matrix.GeneralLinearGroup (Fin d) K := MonoidHom.toHomUnits ρ
  let ψ : alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin d) K :=
    φ.comp sl2GF4EquivAlternatingGroup.symm.toMonoidHom
  have hker_ne_top : ψ.ker ≠ ⊤ := by
    obtain ⟨g, hg⟩ := hρ
    intro htop
    have hmem : sl2GF4EquivAlternatingGroup g ∈ ψ.ker := htop ▸ Subgroup.mem_top _
    rw [MonoidHom.mem_ker] at hmem
    have hval : ρ g = 1 := by
      have := congrArg Units.val hmem
      simpa only [ψ, φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply, MonoidHom.coe_toHomUnits, Units.val_one] using this
    exact hg hval
  have hker_bot : ψ.ker = ⊥ := by
    have hsimp : IsSimpleGroup (alternatingGroup (Fin 5)) :=
      alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
    have _ : ψ.ker.Normal := ψ.normal_ker
    exact (hsimp.eq_bot_or_eq_top_of_normal ψ.ker).resolve_right hker_ne_top
  have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hker_bot
  have hφ_inj : Function.Injective φ := fun a b hab => by
    apply sl2GF4EquivAlternatingGroup.injective
    apply hψ_inj
    simpa only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
      using hab
  exact not_exists_injective_hom_sl2GF4_gl_of_char_ne_two K d hle ⟨φ, hφ_inj⟩

/-! ### Section 5: Gowers (2008) quasirandomness and Babai–Nikolov–Pyber triple products -/

private theorem triple_sum_eq_sum_groupConv {G : Type*} [Group G] [Fintype G]
    (f g h : G → ℝ) :
    (∑ x : G, ∑ y : G, f x * g y * h (x * y)) = ∑ z : G, groupConv f g z * h z := by
  simp only [groupConv, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun y => ?_
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]

/-- Per-representation Gowers trilinear bound for any `d ≥ 3`:
`√3 * |d * tr(A * B * Cᵀ)| ≤ √(d * ‖A‖_F²) * √(d * ‖B‖_F²) * √(d * ‖C‖_F²)`. -/
private theorem gowers_term_bound {m : ℕ} {d : ℝ} (hd : 3 ≤ d)
    (A B C : Matrix (Fin m) (Fin m) ℝ) :
    Real.sqrt 3 * |d * (A * B * Cᵀ).trace| ≤
      Real.sqrt (d * frobNormSq A) * Real.sqrt (d * frobNormSq B) *
        Real.sqrt (d * frobNormSq C) := by
  have hA := frobNormSq_nonneg A
  have hB := frobNormSq_nonneg B
  have hC := frobNormSq_nonneg C
  have hd0 : 0 ≤ d := by linarith
  have hsq :
      (Real.sqrt 3 * |d * (A * B * Cᵀ).trace|) ^ 2 ≤
        (Real.sqrt (d * frobNormSq A) * Real.sqrt (d * frobNormSq B) *
          Real.sqrt (d * frobNormSq C)) ^ 2 := by
    have htr : (A * B * Cᵀ).trace ^ 2 ≤ frobNormSq A * frobNormSq B * frobNormSq C :=
      (trace_mul_transpose_sq_le (A * B) C).trans
        (mul_le_mul_of_nonneg_right (frobNormSq_mul_le A B) hC)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_abs, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg hd0 hA), Real.sq_sqrt (mul_nonneg hd0 hB),
      Real.sq_sqrt (mul_nonneg hd0 hC)]
    calc 3 * (d ^ 2 * (A * B * Cᵀ).trace ^ 2)
        ≤ 3 * (d ^ 2 * (frobNormSq A * frobNormSq B * frobNormSq C)) := by
            have h1 := mul_le_mul_of_nonneg_left htr (sq_nonneg d)
            nlinarith
      _ ≤ d * (d ^ 2 * (frobNormSq A * frobNormSq B * frobNormSq C)) :=
            mul_le_mul_of_nonneg_right hd (by positivity)
      _ = d * frobNormSq A * (d * frobNormSq B) * (d * frobNormSq C) := by ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Sharp centered-variance Gowers mixing inequality on `SL₂(𝔽₄)` (`d_min = 3`):**
`3 * (60 * ∑ x y, f x * g y * h (x * y) - (∑ f)(∑ g)(∑ h))² ≤ Var(f) * Var(g) * Var(h)`, where
`Var(u) = 60 * ∑ x, u x ^ 2 - (∑ x, u x) ^ 2`. -/
theorem gowers_mixing_centered_sq_sl2GF4 (f g h : GF4.SL2 → ℝ) :
    3 * (60 * (∑ x : GF4.SL2, ∑ y : GF4.SL2, f x * g y * h (x * y)) -
          (∑ x : GF4.SL2, f x) * (∑ y : GF4.SL2, g y) * (∑ z : GF4.SL2, h z)) ^ 2 ≤
      (60 * (∑ x : GF4.SL2, f x ^ 2) - (∑ x : GF4.SL2, f x) ^ 2) *
      (60 * (∑ y : GF4.SL2, g y ^ 2) - (∑ y : GF4.SL2, g y) ^ 2) *
      (60 * (∑ z : GF4.SL2, h z ^ 2) - (∑ z : GF4.SL2, h z) ^ 2) := by
  let ρ₃ := Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2
  let ρ₃' := Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2
  let t : Fin 4 → ℝ :=
    ![3 * (fourierMat ρ₃ f * fourierMat ρ₃ g * (fourierMat ρ₃ h)ᵀ).trace,
      3 * (fourierMat ρ₃' f * fourierMat ρ₃' g * (fourierMat ρ₃' h)ᵀ).trace,
      4 * (fourierMat stdPermRep4OrthSL2 f * fourierMat stdPermRep4OrthSL2 g *
        (fourierMat stdPermRep4OrthSL2 h)ᵀ).trace,
      5 * (fourierMat symTracelessRep5OrthSL2 f * fourierMat symTracelessRep5OrthSL2 g *
        (fourierMat symTracelessRep5OrthSL2 h)ᵀ).trace]
  let w : (GF4.SL2 → ℝ) → Fin 4 → ℝ := fun u =>
    ![Real.sqrt (3 * frobNormSq (fourierMat ρ₃ u)),
      Real.sqrt (3 * frobNormSq (fourierMat ρ₃' u)),
      Real.sqrt (4 * frobNormSq (fourierMat stdPermRep4OrthSL2 u)),
      Real.sqrt (5 * frobNormSq (fourierMat symTracelessRep5OrthSL2 u))]
  have hvar : ∀ u : GF4.SL2 → ℝ,
      60 * (∑ x : GF4.SL2, u x ^ 2) - (∑ x : GF4.SL2, u x) ^ 2 = ∑ k : Fin 4, w u k ^ 2 := by
    intro u
    have hp := parseval_sl2GF4 u
    simp only [Fin.sum_univ_four, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (frobNormSq_nonneg _)),
      Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (frobNormSq_nonneg _)),
      Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (frobNormSq_nonneg _))]
    change 60 * (∑ x : GF4.SL2, u x ^ 2) - (∑ x : GF4.SL2, u x) ^ 2 =
      3 * frobNormSq (fourierMat ρ₃ u) + 3 * frobNormSq (fourierMat ρ₃' u) +
        4 * frobNormSq (fourierMat stdPermRep4OrthSL2 u) +
        5 * frobNormSq (fourierMat symTracelessRep5OrthSL2 u)
    linarith [hp]
  have hdiff :
      60 * (∑ x : GF4.SL2, ∑ y : GF4.SL2, f x * g y * h (x * y)) -
        (∑ x : GF4.SL2, f x) * (∑ y : GF4.SL2, g y) * (∑ z : GF4.SL2, h z) =
      ∑ k : Fin 4, t k := by
    rw [triple_sum_eq_sum_groupConv, plancherel_inner_sl2GF4 (groupConv f g) h,
      MatrixFourier.sum_groupConv, fourierMat_groupConv, fourierMat_groupConv,
      fourierMat_groupConv,
      fourierMat_groupConv]
    simp only [Fin.sum_univ_four, t, ρ₃, ρ₃', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hdiff, hvar f, hvar g, hvar h]
  have hw_nonneg : ∀ (u : GF4.SL2 → ℝ) (k : Fin 4), 0 ≤ w u k := fun u k => by
    fin_cases k <;> exact Real.sqrt_nonneg _
  have ht_le : ∀ k : Fin 4, Real.sqrt 3 * |t k| ≤ w f k * w g k * w h k := fun k => by
    fin_cases k
    · exact gowers_term_bound (by norm_num) _ _ _
    · exact gowers_term_bound (by norm_num) _ _ _
    · exact gowers_term_bound (by norm_num) _ _ _
    · exact gowers_term_bound (by norm_num) _ _ _
  have hwf_le : ∀ k : Fin 4, w f k ≤ Real.sqrt (∑ j : Fin 4, w f j ^ 2) := fun k => by
    rw [← Real.sqrt_sq (hw_nonneg f k)]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun j _ => sq_nonneg (w f j)) (mem_univ k))
  have hsum_le :
      Real.sqrt 3 * |∑ k : Fin 4, t k| ≤
        Real.sqrt (∑ j : Fin 4, w f j ^ 2) * ∑ k : Fin 4, w g k * w h k := by
    calc Real.sqrt 3 * |∑ k : Fin 4, t k|
        ≤ Real.sqrt 3 * ∑ k : Fin 4, |t k| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs t univ) (Real.sqrt_nonneg 3)
      _ = ∑ k : Fin 4, Real.sqrt 3 * |t k| := Finset.mul_sum _ _ _
      _ ≤ ∑ k : Fin 4, w f k * w g k * w h k :=
            Finset.sum_le_sum fun k _ => ht_le k
      _ ≤ ∑ k : Fin 4, Real.sqrt (∑ j : Fin 4, w f j ^ 2) * (w g k * w h k) :=
            Finset.sum_le_sum fun k _ => by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right (hwf_le k)
                (mul_nonneg (hw_nonneg g k) (hw_nonneg h k))
      _ = Real.sqrt (∑ j : Fin 4, w f j ^ 2) * ∑ k : Fin 4, w g k * w h k :=
            (Finset.mul_sum _ _ _).symm
  have hsq_le :
      3 * (∑ k : Fin 4, t k) ^ 2 ≤
        (∑ j : Fin 4, w f j ^ 2) * (∑ k : Fin 4, w g k * w h k) ^ 2 := by
    have h0 : 0 ≤ Real.sqrt 3 * |∑ k : Fin 4, t k| := by positivity
    have hpow := pow_le_pow_left₀ h0 hsum_le 2
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_abs, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (w f j))] at hpow
    exact hpow
  have hcs : (∑ k : Fin 4, w g k * w h k) ^ 2 ≤
      (∑ k : Fin 4, w g k ^ 2) * (∑ k : Fin 4, w h k ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq univ (w g) (w h)
  calc 3 * (∑ k : Fin 4, t k) ^ 2
      ≤ (∑ j : Fin 4, w f j ^ 2) * (∑ k : Fin 4, w g k * w h k) ^ 2 := hsq_le
    _ ≤ (∑ j : Fin 4, w f j ^ 2) * ((∑ k : Fin 4, w g k ^ 2) * (∑ k : Fin 4, w h k ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (Finset.sum_nonneg fun j _ => sq_nonneg (w f j))
    _ = (∑ j : Fin 4, w f j ^ 2) * (∑ k : Fin 4, w g k ^ 2) * (∑ k : Fin 4, w h k ^ 2) := by
          ring

/-- **Normalized `L²` Gowers (2008) mixing inequality on `SL₂(𝔽₄)` (`d_min = 3`):**
`|𝔼_{x,y}[f(x)g(y)h(xy)] - 𝔼[f]𝔼[g]𝔼[h]| ≤ ‖f‖₂ ‖g‖₂ ‖h‖₂ / √3`. -/
theorem gowers_mixing_sl2GF4 (f g h : GF4.SL2 → ℝ) :
    |(∑ x : GF4.SL2, ∑ y : GF4.SL2, f x * g y * h (x * y)) / 60 ^ 2 -
        ((∑ x : GF4.SL2, f x) / 60) * ((∑ y : GF4.SL2, g y) / 60) *
          ((∑ z : GF4.SL2, h z) / 60)| ≤
      Real.sqrt ((∑ x : GF4.SL2, f x ^ 2) / 60) *
        Real.sqrt ((∑ y : GF4.SL2, g y ^ 2) / 60) *
        Real.sqrt ((∑ z : GF4.SL2, h z ^ 2) / 60) / Real.sqrt 3 := by
  have hvar_nn : ∀ u : GF4.SL2 → ℝ,
      0 ≤ 60 * (∑ x : GF4.SL2, u x ^ 2) - (∑ x : GF4.SL2, u x) ^ 2 := fun u => by
    have hp := parseval_sl2GF4 u
    have h1 := frobNormSq_nonneg
      (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) u)
    have h2 := frobNormSq_nonneg
      (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) u)
    have h3 := frobNormSq_nonneg (fourierMat stdPermRep4OrthSL2 u)
    have h4 := frobNormSq_nonneg (fourierMat symTracelessRep5OrthSL2 u)
    linarith
  have hvar_le : ∀ u : GF4.SL2 → ℝ,
      60 * (∑ x : GF4.SL2, u x ^ 2) - (∑ x : GF4.SL2, u x) ^ 2 ≤
        60 * (∑ x : GF4.SL2, u x ^ 2) := fun u => by
    linarith [sq_nonneg (∑ x : GF4.SL2, u x)]
  have hcent := gowers_mixing_centered_sq_sl2GF4 f g h
  have hsq_nn : ∀ u : GF4.SL2 → ℝ, 0 ≤ ∑ x : GF4.SL2, u x ^ 2 := fun u =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have huncent :
      3 * (60 * (∑ x : GF4.SL2, ∑ y : GF4.SL2, f x * g y * h (x * y)) -
            (∑ x : GF4.SL2, f x) * (∑ y : GF4.SL2, g y) * (∑ z : GF4.SL2, h z)) ^ 2 ≤
        (60 * (∑ x : GF4.SL2, f x ^ 2)) * (60 * (∑ y : GF4.SL2, g y ^ 2)) *
          (60 * (∑ z : GF4.SL2, h z ^ 2)) :=
    hcent.trans (mul_le_mul
      (mul_le_mul (hvar_le f) (hvar_le g) (hvar_nn g) (mul_nonneg (by norm_num) (hsq_nn f)))
      (hvar_le h) (hvar_nn h)
      (mul_nonneg (mul_nonneg (by norm_num) (hsq_nn f)) (mul_nonneg (by norm_num) (hsq_nn g))))
  have hf2 : 0 ≤ (∑ x : GF4.SL2, f x ^ 2) / 60 := div_nonneg (hsq_nn f) (by norm_num)
  have hg2 : 0 ≤ (∑ y : GF4.SL2, g y ^ 2) / 60 := div_nonneg (hsq_nn g) (by norm_num)
  have hh2 : 0 ≤ (∑ z : GF4.SL2, h z ^ 2) / 60 := div_nonneg (hsq_nn h) (by norm_num)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, div_pow, mul_pow, mul_pow, Real.sq_sqrt hf2, Real.sq_sqrt hg2, Real.sq_sqrt hh2,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith

/-- **Centered Gowers avoidance bound on `SL₂(𝔽₄)`:** if `A * B` is disjoint from `C`, then
`3 * #A * #B * #C ≤ (60 - #A) * (60 - #B) * (60 - #C)`. -/
theorem card_mul_le_of_disjoint_mul_sl2GF4 (A B C : Finset GF4.SL2)
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, a * b ∉ C) :
    3 * A.card * B.card * C.card ≤ (60 - A.card) * (60 - B.card) * (60 - C.card) := by
  by_cases hzero : A.card = 0 ∨ B.card = 0 ∨ C.card = 0
  · rcases hzero with h | h | h <;> simp [h]
  push Not at hzero
  obtain ⟨hA0, hB0, hC0⟩ := hzero
  let ind : Finset GF4.SL2 → GF4.SL2 → ℝ := fun S x => if x ∈ S then 1 else 0
  have hind_sum : ∀ S : Finset GF4.SL2, (∑ x : GF4.SL2, ind S x) = (S.card : ℝ) := fun S => by
    simp only [ind, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hind_sq : ∀ S : Finset GF4.SL2, (∑ x : GF4.SL2, ind S x ^ 2) = (S.card : ℝ) := fun S => by
    have hsq : ∀ x : GF4.SL2, ind S x ^ 2 = ind S x := fun x => by
      dsimp only [ind]; split_ifs <;> norm_num
    simp_rw [hsq, hind_sum]
  have htriple : (∑ x : GF4.SL2, ∑ y : GF4.SL2, ind A x * ind B y * ind C (x * y)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    dsimp only [ind]
    split_ifs with hx hy hxy <;> first | exact absurd hxy (hdisj x hx y hy) | norm_num
  have hmix := gowers_mixing_centered_sq_sl2GF4 (ind A) (ind B) (ind C)
  rw [htriple, hind_sum A, hind_sum B, hind_sum C, hind_sq A, hind_sq B, hind_sq C] at hmix
  have hpos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) := by positivity
  have hreal :
      3 * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) ≤
        (60 - (A.card : ℝ)) * (60 - (B.card : ℝ)) * (60 - (C.card : ℝ)) := by
    nlinarith
  have hAle : A.card ≤ 60 := (Finset.card_le_univ A).trans_eq card_SL2
  have hBle : B.card ≤ 60 := (Finset.card_le_univ B).trans_eq card_SL2
  have hCle : C.card ≤ 60 := (Finset.card_le_univ C).trans_eq card_SL2
  have hcast :
      ((3 * A.card * B.card * C.card : ℕ) : ℝ) ≤
        (((60 - A.card) * (60 - B.card) * (60 - C.card) : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hAle, Nat.cast_sub hBle,
      Nat.cast_sub hCle] using hreal
  exact_mod_cast hcast

/-- **Centered Gowers product-free bound on `SL₂(𝔽₄)`:** every product-free subset `A` of
`SL₂(𝔽₄)` has cardinality at most `24` (`3 * 25³ = 46875 > 42875 = 35³`). -/
theorem card_le_twentyFour_of_productFree_sl2GF4 (A : Finset GF4.SL2)
    (hpf : ∀ a ∈ A, ∀ b ∈ A, a * b ∉ A) :
    A.card ≤ 24 := by
  have h := card_mul_le_of_disjoint_mul_sl2GF4 A A A hpf
  by_contra hgt
  have h25 : 25 ≤ A.card := by omega
  have h35 : 60 - A.card ≤ 35 := by omega
  have hlhs : 3 * 25 * 25 * 25 ≤ 3 * A.card * A.card * A.card :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h25) h25) h25
  have hrhs : (60 - A.card) * (60 - A.card) * (60 - A.card) ≤ 35 * 35 * 35 :=
    Nat.mul_le_mul (Nat.mul_le_mul h35 h35) h35
  omega

/-- **Babai–Nikolov–Pyber (2008) triple-product coverage on `SL₂(𝔽₄)`:** whenever
`(60 - #A) * (60 - #B) * (60 - #C) < 3 * #A * #B * #C`, every element of `SL₂(𝔽₄)` factors as
`a * b * c` with `a ∈ A`, `b ∈ B`, `c ∈ C`. -/
theorem mul_triple_eq_univ_sl2GF4 {A B C : Finset GF4.SL2}
    (hcard : (60 - A.card) * (60 - B.card) * (60 - C.card) <
      3 * A.card * B.card * C.card)
    (g : GF4.SL2) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a * b * c = g := by
  by_contra hno
  push Not at hno
  let C' : Finset GF4.SL2 := C.image fun c => g * c⁻¹
  have hC'_card : C'.card = C.card :=
    Finset.card_image_of_injective C fun c₁ c₂ h =>
      inv_injective (mul_left_cancel h)
  have hdisj : ∀ a ∈ A, ∀ b ∈ B, a * b ∉ C' := by
    intro a ha b hb hab
    obtain ⟨c, hc, hcg⟩ := Finset.mem_image.mp hab
    apply hno a ha b hb c hc
    rw [← hcg, inv_mul_cancel_right]
  have hle := card_mul_le_of_disjoint_mul_sl2GF4 A B C' hdisj
  rw [hC'_card] at hle
  omega

/-- **Symmetric threshold form of Babai–Nikolov–Pyber on `SL₂(𝔽₄)`:** any three subsets of size at
least `25` satisfy `A * B * C = SL₂(𝔽₄)`. -/
theorem mul_triple_eq_univ_of_card_ge_twentyFive_sl2GF4 {A B C : Finset GF4.SL2}
    (hA : 25 ≤ A.card) (hB : 25 ≤ B.card) (hC : 25 ≤ C.card) (g : GF4.SL2) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a * b * c = g := by
  refine mul_triple_eq_univ_sl2GF4 ?_ g
  have hA35 : 60 - A.card ≤ 35 := by omega
  have hB35 : 60 - B.card ≤ 35 := by omega
  have hC35 : 60 - C.card ≤ 35 := by omega
  have hlhs : (60 - A.card) * (60 - B.card) * (60 - C.card) ≤ 35 * 35 * 35 :=
    Nat.mul_le_mul (Nat.mul_le_mul hA35 hB35) hC35
  have hrhs : 3 * 25 * 25 * 25 ≤ 3 * A.card * B.card * C.card :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hA) hB) hC
  omega

end GF4

end Cslib
