/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.SymplecticBasic

import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.IwasawaPSL
import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.Sp4ZMod2
import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.SymplecticGroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.Tactic.LinearCombination

/-!
# All-Field Simplicity Dichotomy for `PSp_{2m}(K)` and Finite-Field Orders

Jordan–Dickson–Dieudonné complete all-field simplicity and perfectness dichotomy for the
projective symplectic groups `ProjSp m K` (`2 ≤ m`), finite-field order relations, and simplicity
and order `1,451,520` of `PSp_6(𝔽_2) ≃* Sp_6(𝔽_2)`.

## Main definitions

* `ProjSp`: projective symplectic group `PSp_{2m}(K) := SympMatGroup m K ⧸ Z(SympMatGroup m K)`.

## Main results

* `sympMatGroup_commutator_eq_top_iff`: for `2 ≤ m`, `Sp_{2m}(K)` is perfect if and only if
  `(m, |K|) ≠ (2, 2)`.
* `projSp_isSimpleGroup_iff`: for `2 ≤ m`, `PSp_{2m}(K)` is simple if and only if
  `(m, |K|) ≠ (2, 2)`.
* `projSp_finite_card`: finite-field Lagrange order relation
  `Nat.card (ProjSp m F) * Nat.gcd 2 (Fintype.card F - 1) = Fintype.card (SympMatGroup m F)`.
* `projSp_three_zmod2_isSimpleGroup`, `projSp_three_zmod2_card`: simplicity and order
  `1,451,520` of `PSp_6(𝔽_2)`.

## Implementation notes

Perfectness of `Sp_{2m}(K)` outside `(2, 𝔽_2)` uses commutators between block-diagonal elements
`sympBlockDiag` and Siegel transvection matrices `sympBlockSiegel` to realize `sympTransvec e₀ c`
as a commutator (or product of two commutators when `char K = 2, |K| = 2, m ≥ 3`). Simplicity of
`PSp_{2m}(K)` then follows from `iwasawa_primitive_simplicity` applied to the faithful action on
projective space `ℙ K (Fin (2 * m) → K)`, where the stabilizer of `[e₀]` has exactly two nontrivial
suborbits (orthogonal and non-orthogonal lines) and is therefore maximal. In the exceptional case
`m = 2, |K| = 2`, `ProjSp 2 K ≃* Sp_4(𝔽_2) ≃* S_6` is neither simple nor perfect.

## References

* L. E. Dickson, *Linear Groups with an Exposition of the Galois Field Theory*, Teubner (1901).
* K. Iwasawa, *Über die Einfachheit der speziellen projektiven Gruppen*, Proc. Imp. Acad. Tokyo
  (1941).
* J. Dieudonné, *Sur les groupes classiques*, Hermann (1948).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.SymplecticPSLAndBruhat

open scoped BigOperators LinearAlgebra.Projectivization Matrix Pointwise

universe u

/-- Projective symplectic group `PSp_{2m}(K) := Sp_{2m}(K) ⧸ Z(Sp_{2m}(K))`. -/
abbrev ProjSp (m : ℕ) (K : Type u) [CommRing K] : Type u :=
  SympMatGroup m K ⧸ Subgroup.center (SympMatGroup m K)

section SiegelBlocks

variable {m : ℕ} {K : Type u} [CommRing K]

/-- Block-diagonal symplectic matrix `diag(A, (A⁻¹)ᵀ)` in Darboux coordinates. -/
private def sympBlockDiag (A : Matrix.GeneralLinearGroup (Fin m) K) : SympMatGroup m K :=
  let e := darbouxEquiv m
  let mkB (X Y : Matrix (Fin m) (Fin m) K) : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
    (Matrix.fromBlocks X 0 0 Y).submatrix e.symm e.symm
  have hBmul : ∀ X₁ Y₁ X₂ Y₂ : Matrix (Fin m) (Fin m) K,
      mkB X₁ Y₁ * mkB X₂ Y₂ = mkB (X₁ * X₂) (Y₁ * Y₂) := fun X₁ Y₁ X₂ Y₂ => by
    simp only [mkB, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
  have hAt : A.val.transpose * A.inv.transpose = 1 := by
    rw [← Matrix.transpose_mul, A.inv_val, Matrix.transpose_one]
  have hAt' : A.inv.transpose * A.val.transpose = 1 := by
    rw [← Matrix.transpose_mul, A.val_inv, Matrix.transpose_one]
  ⟨{ val := mkB A.val A.inv.transpose
     inv := mkB A.inv A.val.transpose
     val_inv := by
       rw [hBmul, A.val_inv, hAt']
       simp only [mkB, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
     inv_val := by
       rw [hBmul, A.inv_val, hAt]
       simp only [mkB, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv] },
   (mem_sympMatGroup_iff _).mpr (by
     change IsSympMatrix (mkB A.val A.inv.transpose)
     rw [isSympMatrix_iff_mem_symplecticGroup]
     simp [mkB, e, SymplecticGroup.fromBlocks_mem_iff, ← Matrix.transpose_mul])⟩

/-- Upper-triangular Siegel matrix `[[1, S], [0, 1]]` in Darboux coordinates. -/
private def sympBlockSiegelMat (S : Matrix (Fin m) (Fin m) K) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  (Matrix.fromBlocks 1 S 0 1).submatrix (darbouxEquiv m).symm (darbouxEquiv m).symm

private lemma sympBlockSiegelMat_mul (S₁ S₂ : Matrix (Fin m) (Fin m) K) :
    sympBlockSiegelMat S₁ * sympBlockSiegelMat S₂ = sympBlockSiegelMat (S₁ + S₂) := by
  simp [sympBlockSiegelMat, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    add_comm S₂ S₁]

private lemma sympBlockSiegelMat_zero :
    sympBlockSiegelMat (0 : Matrix (Fin m) (Fin m) K) = 1 := by
  simp only [sympBlockSiegelMat, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

private def sympBlockSiegel (S : Matrix (Fin m) (Fin m) K) (hS : S.transpose = S) :
    SympMatGroup m K :=
  ⟨{ val := sympBlockSiegelMat S
     inv := sympBlockSiegelMat (-S)
     val_inv := by rw [sympBlockSiegelMat_mul, add_neg_cancel, sympBlockSiegelMat_zero]
     inv_val := by rw [sympBlockSiegelMat_mul, neg_add_cancel, sympBlockSiegelMat_zero] },
   (mem_sympMatGroup_iff _).mpr (by
     change IsSympMatrix (sympBlockSiegelMat S)
     rw [isSympMatrix_iff_mem_symplecticGroup]
     simp [sympBlockSiegelMat, SymplecticGroup.fromBlocks_mem_iff, hS])⟩

private lemma sympBlockDiag_conj_siegel (A : Matrix.GeneralLinearGroup (Fin m) K)
    (S : Matrix (Fin m) (Fin m) K) (hS : S.transpose = S) :
    sympBlockDiag A * sympBlockSiegel S hS * (sympBlockDiag A)⁻¹ * (sympBlockSiegel S hS)⁻¹ =
      sympBlockSiegel (A.val * S * A.val.transpose - S)
        (by rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hS, Matrix.mul_assoc]) := by
  apply Subtype.ext
  apply Units.ext
  change (Matrix.fromBlocks A.val 0 0 A.inv.transpose).submatrix
      (darbouxEquiv m).symm (darbouxEquiv m).symm *
    sympBlockSiegelMat S *
    (Matrix.fromBlocks A.inv 0 0 A.val.transpose).submatrix
      (darbouxEquiv m).symm (darbouxEquiv m).symm *
    sympBlockSiegelMat (-S) = sympBlockSiegelMat (A.val * S * A.val.transpose - S)
  simp [sympBlockSiegelMat, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    ← Matrix.transpose_mul, sub_eq_add_neg, add_comm (-S)]

private lemma sympTransvec_e0_eq_siegel (hm : 1 ≤ m) (c : K) :
    sympTransvec (Pi.single (⟨0, by omega⟩ : Fin (2 * m)) (1 : K)) c =
      sympBlockSiegel (Matrix.single (⟨0, by omega⟩ : Fin m) ⟨0, by omega⟩ (-c))
        (by
          ext i j
          simp only [Matrix.transpose_apply, Matrix.single_apply, and_comm]) := by
  apply Subtype.ext
  apply Units.ext
  rw [sympTransvec_val]
  apply (Matrix.reindex (darbouxEquiv m).symm (darbouxEquiv m).symm).injective
  have he0 : darbouxEquiv m (Sum.inl ⟨0, hm⟩) = ⟨0, by omega⟩ := darbouxEquiv_inl ⟨0, hm⟩
  have hf0 : darbouxEquiv m (Sum.inr ⟨0, hm⟩) = ⟨m, by omega⟩ := darbouxEquiv_inr ⟨0, hm⟩
  have hJe0 : darbouxSympForm m K *ᵥ Pi.single (⟨0, by omega⟩ : Fin (2 * m)) (1 : K) =
      -Pi.single ⟨m, by omega⟩ 1 := by
    funext b
    rw [darbouxSympForm_mulVec_apply, Pi.neg_apply]
    split_ifs with hb
    · have hne : (⟨b.val + m, by omega⟩ : Fin (2 * m)) ≠ ⟨0, by omega⟩ :=
        Fin.ne_of_val_ne (show b.val + m ≠ 0 by omega)
      have hne' : b ≠ ⟨m, by omega⟩ := Fin.ne_of_val_ne (show b.val ≠ m by omega)
      simp [hne, hne']
    · have hiff : b.val - m = 0 ↔ b.val = m := by omega
      simp only [Pi.single_apply, Fin.ext_iff, hiff]
  change (sympTransvecMat (Pi.single ⟨0, by omega⟩ 1) c).submatrix (darbouxEquiv m)
      (darbouxEquiv m) =
    (sympBlockSiegelMat (Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ (-c))).submatrix (darbouxEquiv m)
      (darbouxEquiv m)
  simp only [sympBlockSiegelMat, sympTransvecMat, hJe0, Matrix.submatrix_submatrix,
    Equiv.symm_comp_self, Matrix.submatrix_id_id]
  ext (i | i) (j | j)
  · simp [-darbouxEquiv_inl, -darbouxEquiv_inr, ← he0, ← hf0, Matrix.one_apply, Pi.single_apply]
  · by_cases hi : i = ⟨0, hm⟩ <;> by_cases hj : j = ⟨0, hm⟩ <;>
      simp [-darbouxEquiv_inl, -darbouxEquiv_inr, ← he0, ← hf0, Pi.single_apply, hi, hj, eq_comm]
  · simp [-darbouxEquiv_inl, -darbouxEquiv_inr, ← he0, ← hf0, Pi.single_apply]
  · simp [-darbouxEquiv_inl, -darbouxEquiv_inr, ← he0, ← hf0, Matrix.one_apply, Pi.single_apply]

private lemma sympTransvec_zero (c : K) : sympTransvec (0 : Fin (2 * m) → K) c = 1 := by
  apply Subtype.ext
  apply Units.ext
  rw [sympTransvec_val]
  ext i j
  simp [sympTransvecMat]

end SiegelBlocks

section Perfectness

variable {K : Type u} [Field K]

/-- Every symplectic group `Sp_{2m}(K)` with `2 ≤ m` and `(m, |K|) ≠ (2, 2)` is perfect. -/
private lemma sympMatGroup_perfect_of_cond {m : ℕ} (hm : 2 ≤ m)
    (hcond : m = 2 → ∃ a : K, a ≠ 0 ∧ a ≠ 1) :
    (⁅(⊤ : Subgroup (SympMatGroup m K)), (⊤ : Subgroup (SympMatGroup m K))⁆ :
      Subgroup (SympMatGroup m K)) = ⊤ := by
  set D := (⁅(⊤ : Subgroup (SympMatGroup m K)), (⊤ : Subgroup (SympMatGroup m K))⁆ :
    Subgroup (SympMatGroup m K))
  have hD_norm : D.Normal := Subgroup.commutator_normal ⊤ ⊤
  let e0 : Fin (2 * m) → K := Pi.single ⟨0, by omega⟩ 1
  have he0_ne : e0 ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := Fin.ne_of_val_ne Nat.zero_ne_one
  -- Show that every transvection along `e₀` lies in the derived subgroup `D`.
  have he0_in : ∀ c : K, sympTransvec e0 c ∈ D := by
    intro c
    rw [sympTransvec_e0_eq_siegel (by omega)]
    have hcomm_mem : ∀ (A : Matrix.GeneralLinearGroup (Fin m) K)
        (S : Matrix (Fin m) (Fin m) K) (hS : S.transpose = S),
        sympBlockSiegel (A.val * S * A.val.transpose - S)
          (by rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, hS, Matrix.mul_assoc]) ∈ D := by
      intro A S hS
      rw [← sympBlockDiag_conj_siegel A S hS]
      exact Subgroup.commutator_mem_commutator trivial trivial
    have hcomm_of_eq : ∀ (A : Matrix.GeneralLinearGroup (Fin m) K)
        (S : Matrix (Fin m) (Fin m) K) (hS : S.transpose = S),
        A.val * S * A.val.transpose - S = Matrix.single i0 i0 (-c) →
        sympBlockSiegel (Matrix.single i0 i0 (-c))
          (by
            ext i j
            simp only [Matrix.transpose_apply, Matrix.single_apply, and_comm]) ∈ D := by
      intro A S hS hcalc
      have heq : sympBlockSiegel (Matrix.single i0 i0 (-c))
            (by
              ext i j
              simp only [Matrix.transpose_apply, Matrix.single_apply, and_comm]) =
          sympBlockSiegel (A.val * S * A.val.transpose - S)
            (by rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
              Matrix.transpose_transpose, hS, Matrix.mul_assoc]) := by
        apply Subtype.ext
        apply Units.ext
        change sympBlockSiegelMat _ = sympBlockSiegelMat _
        rw [hcalc]
      rw [heq]
      exact hcomm_mem A S hS
    by_cases h2 : (2 : K) ≠ 0
    · -- Case 1: `char K ≠ 2`, using a `2 × 2` upper transvection `A` and symmetric `S`.
      let A : Matrix.GeneralLinearGroup (Fin m) K :=
        { val := Matrix.transvection i0 i1 1
          inv := Matrix.transvection i0 i1 (-1)
          val_inv := by
            rw [Matrix.transvection_mul_transvection_same i0 i1 h01, add_neg_cancel,
              Matrix.transvection_zero]
          inv_val := by
            rw [Matrix.transvection_mul_transvection_same i0 i1 h01, neg_add_cancel,
              Matrix.transvection_zero] }
      let t : K := (-c) * (2 : K)⁻¹
      let S : Matrix (Fin m) (Fin m) K := Matrix.single i0 i1 t + Matrix.single i1 i0 t
      have hS : S.transpose = S := by
        ext r s
        simp only [S, Matrix.transpose_apply, Matrix.add_apply, Matrix.single_apply,
          add_comm, and_comm]
      have hcalc : A.val * S * A.val.transpose - S = Matrix.single i0 i0 (-c) := by
        ext r s
        have hAS : A.val * S = Matrix.single i0 i0 t + Matrix.single i0 i1 t +
            Matrix.single i1 i0 t := by
          simp only [A, S, Matrix.transvection, Matrix.add_mul, Matrix.mul_add,
            Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ h01.symm, one_mul,
            add_zero]
          abel
        have hAt : A.val.transpose = 1 + Matrix.single i1 i0 1 := by
          ext a b
          simp only [A, Matrix.transvection, Matrix.transpose_apply, Matrix.add_apply,
            Matrix.one_apply, Matrix.single_apply, eq_comm, and_comm]
        rw [hAS, hAt, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.add_mul,
          Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ h01,
          Matrix.single_mul_single_of_ne _ _ _ _ h01, mul_one, add_zero, zero_add]
        simp only [S, Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply]
        by_cases hr : r = i0 <;> by_cases hs : s = i0
        · subst hr hs
          have h2t : t + t = -c := by
            simp only [t]
            rw [← two_mul, mul_comm (2 : K), mul_assoc, inv_mul_cancel₀ h2, mul_one]
          simp [h01.symm, h2t]
        · simp only [hr, Ne.symm hs, and_false, ↓reduceIte]
          ring
        · simp only [hs, Ne.symm hr, false_and, ↓reduceIte]
          ring
        · simp only [Ne.symm hr, Ne.symm hs, and_false, false_and, ↓reduceIte]
          ring
      exact hcomm_of_eq A S hS hcalc
    · push Not at h2
      have hchar2 : ∀ x : K, x + x = 0 := fun x => by
        calc x + x = (2 : K) * x := by ring
        _ = 0 := by rw [h2, zero_mul]
      have hneg : ∀ x : K, -x = x := fun x =>
        eq_of_sub_eq_zero (by linear_combination -hchar2 x)
      by_cases hex_a : ∃ a : K, a ≠ 0 ∧ a ≠ 1
      · -- Case 2: `char K = 2` and `|K| > 2`, using diagonal scaling by `a ∉ {0, 1}`.
        obtain ⟨a, ha0, ha1⟩ := hex_a
        have ha2 : a * a - 1 ≠ 0 := by
          intro h0
          have hfac : (a - 1) * (a - 1) = 0 := by
            have : (a - 1) * (a - 1) = a * a - 1 - (a + a) + 2 := by ring
            rw [this, h0, hchar2 a, h2]
            ring
          exact ha1 (sub_eq_zero.mp ((mul_eq_zero.mp hfac).elim id id))
        let A : Matrix.GeneralLinearGroup (Fin m) K :=
          { val := Matrix.diagonal fun k => if k = i0 then a else 1
            inv := Matrix.diagonal fun k => if k = i0 then a⁻¹ else 1
            val_inv := by
              rw [Matrix.diagonal_mul_diagonal]
              ext r s
              simp only [Matrix.diagonal_apply, Matrix.one_apply]
              split_ifs <;> first | exact mul_inv_cancel₀ ha0 | exact mul_one 1 | rfl
            inv_val := by
              rw [Matrix.diagonal_mul_diagonal]
              ext r s
              simp only [Matrix.diagonal_apply, Matrix.one_apply]
              split_ifs <;> first | exact inv_mul_cancel₀ ha0 | exact mul_one 1 | rfl }
        let S : Matrix (Fin m) (Fin m) K := Matrix.single i0 i0 ((-c) * (a * a - 1)⁻¹)
        have hS : S.transpose = S := by
          ext r s
          simp only [S, Matrix.transpose_apply, Matrix.single_apply, and_comm]
        have hcalc : A.val * S * A.val.transpose - S = Matrix.single i0 i0 (-c) := by
          ext r s
          simp only [A, S, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal,
            Matrix.sub_apply, Matrix.single_apply]
          by_cases hr : r = i0 <;> by_cases hs : s = i0
          · subst hr hs
            simp only [↓reduceIte, and_self]
            have : a * ((-c) * (a * a - 1)⁻¹) * a - (-c) * (a * a - 1)⁻¹ =
                (-c) * ((a * a - 1) * (a * a - 1)⁻¹) := by ring
            rw [this, mul_inv_cancel₀ ha2, mul_one]
          · simp [hr, hs, Ne.symm hs]
          · simp [hr, hs, Ne.symm hr]
          · simp [hr, hs, Ne.symm hr, Ne.symm hs]
        exact hcomm_of_eq A S hS hcalc
      · -- Case 3: `|K| = 2` and `m ≥ 3`, cancelling off-diagonal terms via a product of two
        -- commutators supported on coordinates `{0, 1, 2}`.
        have hm3 : 3 ≤ m := by
          by_contra hlt
          exact hex_a (hcond (by omega))
        let i2 : Fin m := ⟨2, by omega⟩
        have h02 : i0 ≠ i2 := Fin.ne_of_val_ne (show 0 ≠ 2 by omega)
        have h12 : i1 ≠ i2 := Fin.ne_of_val_ne (show 1 ≠ 2 by omega)
        let A₁ : Matrix.GeneralLinearGroup (Fin m) K :=
          { val := Matrix.transvection i0 i2 1
            inv := Matrix.transvection i0 i2 (-1)
            val_inv := by
              rw [Matrix.transvection_mul_transvection_same i0 i2 h02, add_neg_cancel,
                Matrix.transvection_zero]
            inv_val := by
              rw [Matrix.transvection_mul_transvection_same i0 i2 h02, neg_add_cancel,
                Matrix.transvection_zero] }
        let S₁ : Matrix (Fin m) (Fin m) K := Matrix.single i1 i2 c + Matrix.single i2 i1 c
        have hS₁ : S₁.transpose = S₁ := by
          ext r s
          simp only [S₁, Matrix.transpose_apply, Matrix.add_apply, Matrix.single_apply,
            add_comm, and_comm]
        have hcalc1 : A₁.val * S₁ * A₁.val.transpose - S₁ =
            Matrix.single i0 i1 c + Matrix.single i1 i0 c := by
          have hA₁S : A₁.val * S₁ = S₁ + Matrix.single i0 i1 c := by
            simp only [A₁, S₁, Matrix.transvection, Matrix.add_mul, Matrix.mul_add,
              Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ h12.symm,
              one_mul, add_zero]
            abel
          have hA₁t : A₁.val.transpose = 1 + Matrix.single i2 i0 1 := by
            ext a b
            simp only [A₁, Matrix.transvection, Matrix.transpose_apply, Matrix.add_apply,
              Matrix.one_apply, Matrix.single_apply, eq_comm, and_comm]
          rw [hA₁S, hA₁t, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
          simp only [S₁, Matrix.add_mul, Matrix.single_mul_single_same,
            Matrix.single_mul_single_of_ne _ _ _ _ h12, mul_one, add_zero]
          ext r s
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply]
          ring
        let A₂ : Matrix.GeneralLinearGroup (Fin m) K :=
          { val := Matrix.transvection i0 i1 1
            inv := Matrix.transvection i0 i1 (-1)
            val_inv := by
              rw [Matrix.transvection_mul_transvection_same i0 i1 h01, add_neg_cancel,
                Matrix.transvection_zero]
            inv_val := by
              rw [Matrix.transvection_mul_transvection_same i0 i1 h01, neg_add_cancel,
                Matrix.transvection_zero] }
        let S₂ : Matrix (Fin m) (Fin m) K := Matrix.single i1 i1 c
        have hS₂ : S₂.transpose = S₂ := by
          ext r s
          simp only [S₂, Matrix.transpose_apply, Matrix.single_apply, and_comm]
        have hcalc2 : A₂.val * S₂ * A₂.val.transpose - S₂ =
            Matrix.single i0 i0 c + (Matrix.single i0 i1 c + Matrix.single i1 i0 c) := by
          have hA₂S : A₂.val * S₂ = S₂ + Matrix.single i0 i1 c := by
            simp only [A₂, S₂, Matrix.transvection, Matrix.add_mul,
              Matrix.single_mul_single_same, one_mul]
          have hA₂t : A₂.val.transpose = 1 + Matrix.single i1 i0 1 := by
            ext a b
            simp only [A₂, Matrix.transvection, Matrix.transpose_apply, Matrix.add_apply,
              Matrix.one_apply, Matrix.single_apply, eq_comm, and_comm]
          rw [hA₂S, hA₂t, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
          simp only [S₂, Matrix.single_mul_single_same, mul_one]
          ext r s
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply]
          ring
        have h1_in := hcomm_mem A₁ S₁ hS₁
        have h2_in := hcomm_mem A₂ S₂ hS₂
        have hprod_eq : sympBlockSiegel (Matrix.single i0 i0 (-c))
              (by
                ext i j
                simp only [Matrix.transpose_apply, Matrix.single_apply, and_comm]) =
            sympBlockSiegel (A₂.val * S₂ * A₂.val.transpose - S₂)
              (by rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
                Matrix.transpose_transpose, hS₂, Matrix.mul_assoc]) *
            sympBlockSiegel (A₁.val * S₁ * A₁.val.transpose - S₁)
              (by rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
                Matrix.transpose_transpose, hS₁, Matrix.mul_assoc]) := by
          apply Subtype.ext
          apply Units.ext
          change sympBlockSiegelMat _ = sympBlockSiegelMat _ * sympBlockSiegelMat _
          rw [sympBlockSiegelMat_mul, hcalc1, hcalc2]
          congr 1
          ext r s
          simp only [Matrix.add_apply, Matrix.single_apply]
          rw [hneg c]
          have hcancel : ∀ x y : K, x + (y + y) = x := fun x y => by rw [hchar2 y, add_zero]
          calc
            (if i0 = r ∧ i0 = s then c else 0)
                = (if i0 = r ∧ i0 = s then c else 0) +
                  (((if i0 = r ∧ i1 = s then c else 0) + (if i1 = r ∧ i0 = s then c else 0)) +
                   ((if i0 = r ∧ i1 = s then c else 0) + (if i1 = r ∧ i0 = s then c else 0))) :=
                  (hcancel _ _).symm
            _ = _ := by ring
        rw [hprod_eq]
        exact D.mul_mem h2_in h1_in
  -- Conjugate `sympTransvec e₀ c ∈ D` to every nonzero vector `u` and apply transvection
  -- generation.
  rw [eq_top_iff, ← sympMatGroup_eq_closure_transvec m K, Subgroup.closure_le]
  rintro _ ⟨u, c, rfl⟩
  by_cases hu : u = 0
  · subst hu
    rw [sympTransvec_zero]
    exact D.one_mem
  · obtain ⟨g, hg⟩ := sympMatGroup_transitive_nonzero m K e0 u he0_ne hu
    have hconj := sympTransvec_conj g e0 c
    rw [hg] at hconj
    rw [← hconj]
    exact hD_norm.conj_mem _ (he0_in c) g

end Perfectness

section ExceptionalField

private lemma zmod2_ringEquiv_of_two_elems {K : Type u} [Field K]
    (h2 : ∀ a : K, a = 0 ∨ a = 1) : Nonempty (ZMod 2 ≃+* K) := by
  let _ : DecidableEq K := Classical.decEq K
  have h11 : (1 : K) + 1 = 0 := by
    rcases h2 (1 + 1) with h0 | h1
    · exact h0
    · exact absurd (add_left_cancel (h1.trans (add_zero (1 : K)).symm)) one_ne_zero
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  let f : ZMod 2 → K := fun x => if x = 0 then 0 else 1
  let g : K → ZMod 2 := fun a => if a = 0 then 0 else 1
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h11z : (1 : ZMod 2) + 1 = 0 := by decide
  refine ⟨⟨⟨f, g, fun x => ?_, fun a => ?_⟩, fun x y => ?_, fun x y => ?_⟩⟩
  · rcases hz2 x with rfl | rfl <;> simp [f, g, h10]
  · rcases h2 a with rfl | rfl <;> simp [g, f, h10]
  · rcases hz2 x with rfl | rfl <;> rcases hz2 y with rfl | rfl <;> simp [f, h10]
  · rcases hz2 x with rfl | rfl <;> rcases hz2 y with rfl | rfl <;> simp [f, h10, h11z, h11]

private def sympMatGroupMapRingEquiv (m : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : SympMatGroup m R ≃* SympMatGroup m S where
  toFun g :=
    ⟨{ val := g.val.val.map e
       inv := g.val.inv.map e
       val_inv := by
         rw [← Matrix.map_mul, g.val.val_inv, Matrix.map_one e (map_zero e) (map_one e)]
       inv_val := by
         rw [← Matrix.map_mul, g.val.inv_val, Matrix.map_one e (map_zero e) (map_one e)] },
     (mem_sympMatGroup_iff _).mpr (by
       change (g.val.val.map e).transpose * darbouxSympForm m S * g.val.val.map e =
         darbouxSympForm m S
       have hJ : (darbouxSympForm m R).map e = darbouxSympForm m S := by
         ext i j
         simp only [Matrix.map_apply, darbouxSympForm, Matrix.of_apply]
         split_ifs <;> simp
       have hsymp : g.val.val.transpose * darbouxSympForm m R * g.val.val =
           darbouxSympForm m R := sympMatGroup_isSymp g
       rw [← hJ, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hsymp])⟩
  invFun g :=
    ⟨{ val := g.val.val.map e.symm
       inv := g.val.inv.map e.symm
       val_inv := by
         rw [← Matrix.map_mul, g.val.val_inv,
           Matrix.map_one e.symm (map_zero e.symm) (map_one e.symm)]
       inv_val := by
         rw [← Matrix.map_mul, g.val.inv_val,
           Matrix.map_one e.symm (map_zero e.symm) (map_one e.symm)] },
     (mem_sympMatGroup_iff _).mpr (by
       change (g.val.val.map e.symm).transpose * darbouxSympForm m R * g.val.val.map e.symm =
         darbouxSympForm m R
       have hJ : (darbouxSympForm m S).map e.symm = darbouxSympForm m R := by
         ext i j
         simp only [Matrix.map_apply, darbouxSympForm, Matrix.of_apply]
         split_ifs <;> simp
       have hsymp : g.val.val.transpose * darbouxSympForm m S * g.val.val =
           darbouxSympForm m S := sympMatGroup_isSymp g
       rw [← hJ, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hsymp])⟩
  left_inv g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    simp
  right_inv g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    simp
  map_mul' a b := by
    apply Subtype.ext
    apply Units.ext
    exact Matrix.map_mul

/-- When `m = 2` and `K` has only two elements, `PSp_4(K)` is not simple and `Sp_4(K)` is not
perfect (both transport from `Sp_4(𝔽_2) ≃* S_6`). -/
private lemma projSp_exceptional_two_elems {m : ℕ} {K : Type u} [Field K]
    (hneg : ¬ (m = 2 → ∃ a : K, a ≠ 0 ∧ a ≠ 1)) :
    ¬ IsSimpleGroup (ProjSp m K) ∧
      (⁅(⊤ : Subgroup (SympMatGroup m K)), (⊤ : Subgroup (SympMatGroup m K))⁆ :
        Subgroup (SympMatGroup m K)) ≠ ⊤ := by
  push Not at hneg
  obtain ⟨hm2, h2⟩ := hneg
  subst hm2
  have h2' : ∀ a : K, a = 0 ∨ a = 1 := fun a => by
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · exact Or.inr (h2 a ha0)
  obtain ⟨eR⟩ := zmod2_ringEquiv_of_two_elems h2'
  let eG : SympMatGroup 2 (ZMod 2) ≃* SympMatGroup 2 K := sympMatGroupMapRingEquiv 2 eR
  have hZbot : Subgroup.center (SympMatGroup 2 K) = ⊥ := by
    have h11 : (-1 : K) = 1 := by
      have h0 : (1 : K) + 1 = 0 := by
        have hadd := map_add eR 1 1
        have h11z : (1 : ZMod 2) + 1 = 0 := by decide
        rw [h11z, map_zero, map_one] at hadd
        exact hadd.symm
      exact eq_of_sub_eq_zero (by linear_combination -h0)
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    apply Subtype.ext
    apply Units.ext
    rcases (mem_center_sympMatGroup_iff (by decide : 1 ≤ 2) g).mp hg with h | h
    · exact h
    · rw [h]
      change (-1 : Matrix (Fin 4) (Fin 4) K) = (1 : Matrix (Fin 4) (Fin 4) K)
      ext i j
      simp only [Matrix.neg_apply, Matrix.one_apply]
      split_ifs
      · exact h11
      · exact neg_zero
  let eQ : ProjSp 2 K ≃* SympMatGroup 2 (ZMod 2) :=
    ((QuotientGroup.quotientMulEquivOfEq hZbot).trans QuotientGroup.quotientBot).trans eG.symm
  constructor
  · intro hS
    exact not_isSimpleGroup_sympMatGroup_two_zmod2 eQ.symm.isSimpleGroup
  · intro hperf
    have hmap : (⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))), ⊤⁆ :
        Subgroup (SympMatGroup 2 (ZMod 2))).map eG.toMonoidHom = ⊤ := by
      rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ eG.surjective, hperf]
    have htop : (⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))), ⊤⁆ :
        Subgroup (SympMatGroup 2 (ZMod 2))) = ⊤ := by
      have hsub := Subgroup.comap_map_eq_self_of_injective (f := eG.toMonoidHom) eG.injective
        (⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))), ⊤⁆ : Subgroup (SympMatGroup 2 (ZMod 2)))
      rw [← hsub, hmap, Subgroup.comap_top]
    have h360 := natCard_sympMatGroup_two_zmod2_derived
    rw [htop, Subgroup.card_top, Nat.card_eq_fintype_card, sympMatGroup_two_zmod2_card] at h360
    omega

end ExceptionalField

section SimplicityDichotomy

variable {K : Type u} [Field K]

/-- Action of `PSp_{2m}(K)` on projective space `ℙ K (Fin (2 * m) → K)`. -/
private def projSpActionHom (m : ℕ) (K : Type u) [Field K] (hm : 1 ≤ m) :
    ProjSp m K →* Equiv.Perm (ℙ K (Fin (2 * m) → K)) :=
  QuotientGroup.lift _ (MulAction.toPermHom (SympMatGroup m K) (ℙ K (Fin (2 * m) → K)))
    fun z hz => by
      rw [MonoidHom.mem_ker]
      ext x
      induction x using Projectivization.ind with
      | h v hv =>
        rw [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.one_apply,
          Subgroup.smul_def, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
        rcases (mem_center_sympMatGroup_iff hm z).mp hz with h1 | h1
        · exact ⟨1, by
            change (1 : K) • v = z.val.val *ᵥ v
            rw [h1, Matrix.one_mulVec, one_smul]⟩
        · exact ⟨-1, by
            change (-1 : K) • v = z.val.val *ᵥ v
            rw [h1, Matrix.neg_mulVec, Matrix.one_mulVec, neg_one_smul]⟩

/-- Jordan–Dickson–Dieudonné all-field simplicity dichotomy for `PSp_{2m}(K)` (`2 ≤ m`):
`PSp_{2m}(K)` is simple if and only if `(m, |K|) ≠ (2, 2)`. -/
theorem projSp_isSimpleGroup_iff (m : ℕ) (K : Type u) [Field K] (hm : 2 ≤ m) :
    IsSimpleGroup (ProjSp m K) ↔ (m = 2 → ∃ a : K, a ≠ 0 ∧ a ≠ 1) := by
  refine ⟨fun hS => ?_, fun hcond => ?_⟩
  · by_contra hneg
    exact (projSp_exceptional_two_elems hneg).left hS
  have hperf_Sp := sympMatGroup_perfect_of_cond hm hcond
  let _ : MulAction (ProjSp m K) (ℙ K (Fin (2 * m) → K)) :=
    MulAction.compHom _ (projSpActionHom m K (by omega))
  have hsmul_mk : ∀ (g : SympMatGroup m K) (v : Fin (2 * m) → K) (hv : v ≠ 0),
      (QuotientGroup.mk g : ProjSp m K) • Projectivization.mk K v hv =
        Projectivization.mk K (g.val.val *ᵥ v) ((smul_ne_zero_iff_ne g).mpr hv) :=
    fun _ _ _ => rfl
  -- Phase 1: faithfulness and transitivity on `ℙ K (Fin (2 * m) → K)`.
  have hfaith : ∀ q : ProjSp m K, (∀ x : ℙ K (Fin (2 * m) → K), q • x = x) → q = 1 := by
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [QuotientGroup.eq_one_iff, mem_center_sympMatGroup_iff (by omega)]
    refine symp_eq_one_or_neg_one_of_scale (by omega) g fun v hv => ?_
    have hqv := hq (Projectivization.mk K v hv)
    rw [hsmul_mk, Projectivization.mk_eq_mk_iff'] at hqv
    obtain ⟨c, hc⟩ := hqv
    exact ⟨c, hc.symm⟩
  let e0 : Fin (2 * m) → K := Pi.single ⟨0, by omega⟩ 1
  let e1 : Fin (2 * m) → K := Pi.single ⟨1, by omega⟩ 1
  let f0 : Fin (2 * m) → K := Pi.single ⟨m, by omega⟩ 1
  have he0_ne : e0 ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  have he1_ne : e1 ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  have hf0_ne : f0 ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  let x₀ : ℙ K (Fin (2 * m) → K) := Projectivization.mk K e0 he0_ne
  have htrans : ∀ x : ℙ K (Fin (2 * m) → K), ∃ q : ProjSp m K, q • x₀ = x := by
    intro x
    induction x using Projectivization.ind with
    | h v hv =>
      obtain ⟨g, hg⟩ := sympMatGroup_transitive_nonzero m K e0 v he0_ne hv
      refine ⟨QuotientGroup.mk g, ?_⟩
      rw [hsmul_mk, Projectivization.mk_eq_mk_iff']
      exact ⟨1, by rw [one_smul, hg]⟩
  have hBe0 : ∀ v : Fin (2 * m) → K, sympFormPair e0 v = v ⟨m, by omega⟩ := by
    intro v
    have h0m : (0 : ℕ) < m := by omega
    simp [e0, darbouxSympForm_mulVec_apply, h0m]
  have hef0 : sympFormPair e0 f0 = 1 := by
    rw [hBe0]
    simp [f0]
  -- Phase 2: stabilizer of `[e₀]` acts transitively on the two nontrivial suborbits `O₂`
  -- (lines not orthogonal to `e₀`) and `O₁` (lines orthogonal to `e₀`, distinct from `[e₀]`).
  have hO2_trans : ∀ v : Fin (2 * m) → K, (hv : v ≠ 0) → sympFormPair e0 v ≠ 0 →
      ∃ s ∈ MulAction.stabilizer (ProjSp m K) x₀,
        s • Projectivization.mk K f0 hf0_ne = Projectivization.mk K v hv := by
    intro v hv hpair
    have h1 : sympFormPair e0 ((sympFormPair e0 v)⁻¹ • v) = 1 := by
      rw [sympFormPair_smul_right, inv_mul_cancel₀ hpair]
    obtain ⟨g, _, hge, hgv⟩ := transvec_closure_trans_hyperbolic hef0 h1
    refine ⟨QuotientGroup.mk g, ?_, ?_⟩
    · rw [MulAction.mem_stabilizer_iff, hsmul_mk, Projectivization.mk_eq_mk_iff']
      exact ⟨1, by rw [one_smul, hge]⟩
    · rw [hsmul_mk, Projectivization.mk_eq_mk_iff']
      exact ⟨(sympFormPair e0 v)⁻¹, hgv.symm⟩
  have hO1_trans : ∀ v : Fin (2 * m) → K, (hv : v ≠ 0) → Projectivization.mk K v hv ≠ x₀ →
      sympFormPair e0 v = 0 →
      ∃ s ∈ MulAction.stabilizer (ProjSp m K) x₀,
        s • Projectivization.mk K e1 he1_ne = Projectivization.mk K v hv := by
    intro v hv hvx0 hpair0
    have hfind_f : ∀ w : Fin (2 * m) → K, (hw : w ≠ 0) → Projectivization.mk K w hw ≠ x₀ →
        sympFormPair e0 w = 0 →
        ∃ f : Fin (2 * m) → K, sympFormPair e0 f = 1 ∧ sympFormPair w f = 0 := by
      intro w hw hwx0 hwp
      have hex_k : ∃ k : Fin (2 * m), k.val ≠ 0 ∧ w k ≠ 0 := by
        by_contra hall
        push Not at hall
        have hw_eq : w = w ⟨0, by omega⟩ • e0 := by
          ext k
          by_cases hk : k.val = 0
          · have hk' : k = ⟨0, by omega⟩ := Fin.ext hk
            rw [hk']
            simp [e0]
          · have hne : k ≠ ⟨0, by omega⟩ := fun h => hk (by rw [h])
            simp [e0, hne, hall k hk]
        exact hwx0 ((Projectivization.mk_eq_mk_iff' K w e0 hw he0_ne).mpr
          ⟨w ⟨0, by omega⟩, hw_eq.symm⟩)
      obtain ⟨k, hk0, hwk⟩ := hex_k
      let j : Fin (2 * m) :=
        if h : k.val < m then ⟨k.val + m, by omega⟩ else ⟨k.val - m, by omega⟩
      let x : Fin (2 * m) → K := Pi.single j 1
      have hj_ne_m : j ≠ ⟨m, by omega⟩ := Fin.ne_of_val_ne (by
        dsimp only [j]
        split_ifs <;> dsimp only <;> omega)
      have hBex : sympFormPair e0 x = 0 := by
        rw [hBe0]
        exact Pi.single_eq_of_ne hj_ne_m.symm 1
      have hBwx : sympFormPair w x ≠ 0 := by
        rw [sympFormPair_antisymm, sympFormPair_single_left, darbouxSympForm_mulVec_apply]
        by_cases hk : k.val < m
        · have hj : ¬ j.val < m := by
            simp only [j, hk, ↓reduceDIte]
            omega
          have hjk : (⟨j.val - m, by omega⟩ : Fin (2 * m)) = k := Fin.ext (by
            simp only [j, hk, ↓reduceDIte]
            omega)
          simp only [hj, ↓reduceDIte, hjk, neg_neg]
          exact hwk
        · have hj : j.val < m := by
            simp only [j, hk, ↓reduceDIte]
            omega
          have hjk : (⟨j.val + m, by omega⟩ : Fin (2 * m)) = k := Fin.ext (by
            simp only [j, hk, ↓reduceDIte]
            omega)
          simp only [hj, ↓reduceDIte, hjk]
          exact neg_ne_zero.mpr hwk
      refine ⟨f0 - (sympFormPair w f0 * (sympFormPair w x)⁻¹) • x, ?_, ?_⟩
      · rw [sympFormPair_sub_right, sympFormPair_smul_right, hef0, hBex, mul_zero, sub_zero]
      · rw [sympFormPair_sub_right, sympFormPair_smul_right, mul_assoc, inv_mul_cancel₀ hBwx,
          mul_one, sub_self]
    obtain ⟨f₁, hf₁e, hf₁v⟩ := hfind_f v hv hvx0 hpair0
    obtain ⟨t, _, hte, htf⟩ := transvec_closure_trans_hyperbolic hf₁e hef0
    set v' := t.val.val *ᵥ v
    have hv'0 : v' ⟨0, by omega⟩ = 0 := by
      have h : sympFormPair v' f0 = v' ⟨0, by omega⟩ := by
        rw [sympFormPair_antisymm, sympFormPair_single_left, darbouxSympForm_mulVec_apply]
        have hm_not : ¬ m < m := Nat.lt_irrefl m
        have hsub : (⟨m - m, by omega⟩ : Fin (2 * m)) = ⟨0, by omega⟩ :=
          Fin.ext (Nat.sub_self m)
        simp only [hm_not, ↓reduceDIte, hsub, neg_neg]
      rw [← h, ← htf, sympFormPair_mulVec (sympMatGroup_isSymp t), hf₁v]
    have hv'm : v' ⟨m, by omega⟩ = 0 := by
      rw [← hBe0 v', ← hte, sympFormPair_mulVec (sympMatGroup_isSymp t), hpair0]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    let w_sub : Fin (2 * m') → K := fun k => v' (sympEmbIdx m' k)
    let e1_sub : Fin (2 * m') → K := fun k => e1 (sympEmbIdx m' k)
    have hw_ne : w_sub ≠ 0 := by
      intro h0
      apply hv
      have hv'zero : v' = 0 := by
        ext i
        by_cases hi0 : i.val = 0
        · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi']
          exact hv'0
        · by_cases him : i.val = m' + 1
          · have hi' : i = ⟨m' + 1, by omega⟩ := Fin.ext him
            rw [hi']
            exact hv'm
          · let k : Fin (2 * m') :=
              if h : i.val < m' + 1 then ⟨i.val - 1, by omega⟩ else ⟨i.val - 2, by omega⟩
            have hk : sympEmbIdx m' k = i := sympEmbIdx_unemb_right (not_or.mpr ⟨hi0, him⟩)
            rw [← hk]
            exact congrFun h0 k
      have h1 := congrArg (t.val.inv *ᵥ ·) hv'zero
      rw [Matrix.mulVec_mulVec, t.val.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    have he1s_ne : e1_sub ≠ 0 := by
      intro h0
      have h := congrFun h0 ⟨0, by omega⟩
      have h0m : (0 : ℕ) < m' := by omega
      have hemb0 : sympEmbIdx m' ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
        simp [sympEmbIdx, h0m]
      simp [e1_sub, hemb0, e1] at h
    obtain ⟨h', hh'⟩ := sympMatGroup_transitive_nonzero m' K e1_sub w_sub he1s_ne hw_ne
    have hlift_e1 : (sympLift m' K h').val.val *ᵥ e1 = v' := by
      ext i
      rw [sympLift_val]
      simp only [Matrix.mulVec, dotProduct]
      rw [fin_sum_symp_split]
      · by_cases hi : i.val = 0 ∨ i.val = m' + 1
        · rcases hi with h0 | hm1
          · have hi' : i = ⟨0, by omega⟩ := Fin.ext h0
            rw [hi', hv'0]
            refine Finset.sum_eq_zero fun k _ => ?_
            have hne : (⟨0, by omega⟩ : Fin (2 * (m' + 1))) ≠ sympEmbIdx m' k := fun h =>
              sympEmbIdx_ne k (Or.inl (congrArg Fin.val h).symm)
            simp only [sympLiftMat, Matrix.of_apply, true_or, hne, ↓reduceDIte, ↓reduceIte,
              zero_mul]
          · have hi' : i = ⟨m' + 1, by omega⟩ := Fin.ext hm1
            rw [hi', hv'm]
            refine Finset.sum_eq_zero fun k _ => ?_
            have hne : (⟨m' + 1, by omega⟩ : Fin (2 * (m' + 1))) ≠ sympEmbIdx m' k := fun h =>
              sympEmbIdx_ne k (Or.inr (congrArg Fin.val h).symm)
            simp only [sympLiftMat, Matrix.of_apply, or_true, hne, ↓reduceDIte, ↓reduceIte,
              zero_mul]
        · let i' : Fin (2 * m') :=
            if h : i.val < m' + 1 then ⟨i.val - 1, by omega⟩ else ⟨i.val - 2, by omega⟩
          have hi' : sympEmbIdx m' i' = i := sympEmbIdx_unemb_right hi
          rw [← hi']
          have hterm : ∀ k : Fin (2 * m'),
              sympLiftMat h'.val.val (sympEmbIdx m' i') (sympEmbIdx m' k) * e1 (sympEmbIdx m' k) =
              h'.val.val i' k * e1_sub k := fun k => by rw [sympLiftMat_apply_emb]
          simp_rw [hterm]
          exact congrFun hh' i'
      · have hne : (⟨0, by omega⟩ : Fin (2 * (m' + 1))) ≠ ⟨1, by omega⟩ :=
          Fin.ne_of_val_ne Nat.zero_ne_one
        simp only [e1, Pi.single_eq_of_ne hne, mul_zero]
      · have hne : (⟨m' + 1, by omega⟩ : Fin (2 * (m' + 1))) ≠ ⟨1, by omega⟩ :=
          Fin.ne_of_val_ne (show m' + 1 ≠ 1 by omega)
        simp only [e1, Pi.single_eq_of_ne hne, mul_zero]
    let s : SympMatGroup (m' + 1) K := t⁻¹ * sympLift m' K h'
    have hfix_l := (mem_range_sympLift_iff (sympLift m' K h')).mp ⟨h', rfl⟩
    refine ⟨QuotientGroup.mk s, ?_, ?_⟩
    · rw [MulAction.mem_stabilizer_iff, hsmul_mk, Projectivization.mk_eq_mk_iff']
      refine ⟨1, ?_⟩
      rw [one_smul]
      change e0 = (t⁻¹.val.val * (sympLift m' K h').val.val) *ᵥ e0
      have hfe : (sympLift m' K h').val.val *ᵥ e0 = e0 := hfix_l.left
      rw [← Matrix.mulVec_mulVec, hfe]
      conv_rhs => rw [← hte]
      rw [Matrix.mulVec_mulVec]
      change e0 = (t⁻¹.val * t.val).val *ᵥ e0
      rw [Subgroup.coe_inv, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    · rw [hsmul_mk, Projectivization.mk_eq_mk_iff']
      refine ⟨1, ?_⟩
      rw [one_smul]
      change v = (t⁻¹.val.val * (sympLift m' K h').val.val) *ᵥ e1
      rw [← Matrix.mulVec_mulVec, hlift_e1, Matrix.mulVec_mulVec]
      change v = (t⁻¹.val * t.val).val *ᵥ v
      rw [Subgroup.coe_inv, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  -- Phase 3: primitivity (maximality of `stabilizer (ProjSp m K) x₀`).
  have hxf0 : Projectivization.mk K f0 hf0_ne ≠ x₀ := by
    intro h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K f0 e0 hf0_ne he0_ne).mp h
    have hm0 := congrFun hc ⟨m, by omega⟩
    have hne : (⟨m, by omega⟩ : Fin (2 * m)) ≠ ⟨0, by omega⟩ :=
      Fin.ne_of_val_ne (show m ≠ 0 by omega)
    simp [f0, e0, hne] at hm0
  have hstab_ne_top : MulAction.stabilizer (ProjSp m K) x₀ ≠ ⊤ := by
    intro htop
    obtain ⟨q, hq⟩ := htrans (Projectivization.mk K f0 hf0_ne)
    have hfix : q • x₀ = x₀ := MulAction.mem_stabilizer_iff.mp (htop.symm ▸ trivial)
    exact hxf0 (hq.symm.trans hfix)
  have hstab_max : ∀ H : Subgroup (ProjSp m K), MulAction.stabilizer (ProjSp m K) x₀ < H →
      H = ⊤ := by
    intro H hlt
    obtain ⟨h, hhH, hhS⟩ : ∃ h ∈ H, h ∉ MulAction.stabilizer (ProjSp m K) x₀ := by
      by_contra hall
      push Not at hall
      exact hlt.ne (le_antisymm hlt.le hall)
    have hmem_of_fix : ∀ {h₀ t : ProjSp m K} {y : ℙ K (Fin (2 * m) → K)},
        h₀ ∈ H → h₀ • x₀ = y → t • y = y → t ∈ H := by
      intro h₀ t y hh₀ hy hfix
      have hconjS : h₀⁻¹ * t * h₀ ∈ MulAction.stabilizer (ProjSp m K) x₀ := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hy, hfix, ← hy, inv_smul_smul]
      have heq : t = h₀ * (h₀⁻¹ * t * h₀) * h₀⁻¹ := by simp [mul_assoc]
      rw [heq]
      exact H.mul_mem (H.mul_mem hh₀ (hlt.le hconjS)) (H.inv_mem hh₀)
    -- If `H` hits suborbit `O₁` (`[e₁]`), conjugating `τ_{f₀, 1}` lets `H` hit `O₂` (`[f₀]`).
    have hit_O1_to_O2 : (∃ h₁ ∈ H, h₁ • x₀ = Projectivization.mk K e1 he1_ne) →
        ∃ h₂ ∈ H, h₂ • x₀ = Projectivization.mk K f0 hf0_ne := by
      rintro ⟨h₁, hh₁H, hh₁e1⟩
      let τf : ProjSp m K := QuotientGroup.mk (sympTransvec f0 1)
      have hτf_fix : τf • Projectivization.mk K e1 he1_ne =
          Projectivization.mk K e1 he1_ne := by
        rw [hsmul_mk, Projectivization.mk_eq_mk_iff']
        refine ⟨1, ?_⟩
        rw [sympTransvec_val, sympTransvecMat_mulVec, one_smul]
        have hB : sympFormPair e1 f0 = 0 := by
          have h1m : (1 : ℕ) < m := by omega
          have hne : (⟨1 + m, by omega⟩ : Fin (2 * m)) ≠ ⟨m, by omega⟩ :=
            Fin.ne_of_val_ne (show 1 + m ≠ m by omega)
          simp only [e1, f0, sympFormPair_single_left, darbouxSympForm_mulVec_apply, h1m,
            ↓reduceDIte, Pi.single_eq_of_ne hne]
        rw [hB, mul_zero, zero_smul, add_zero]
      have hτf_H : τf ∈ H := hmem_of_fix hh₁H hh₁e1 hτf_fix
      have hact : sympTransvecMat f0 1 *ᵥ e0 = e0 + f0 := by
        rw [sympTransvecMat_mulVec, hef0, mul_one, one_smul]
      have he0f0_ne : e0 + f0 ≠ 0 := fun h0 => by
        have h := congrFun h0 ⟨0, by omega⟩
        have hne : (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨m, by omega⟩ :=
          Fin.ne_of_val_ne (show 0 ≠ m by omega)
        simp [e0, f0, hne] at h
      have hB_hit : sympFormPair e0 (e0 + f0) ≠ 0 := by
        rw [sympFormPair_add_right, sympFormPair_self, zero_add, hef0]
        exact one_ne_zero
      obtain ⟨s, hsS, hs_map⟩ := hO2_trans (e0 + f0) he0f0_ne hB_hit
      refine ⟨s⁻¹ * τf, H.mul_mem (H.inv_mem (hlt.le hsS)) hτf_H, ?_⟩
      rw [mul_smul]
      have hτx0 : τf • x₀ = Projectivization.mk K (e0 + f0) he0f0_ne := by
        rw [hsmul_mk, Projectivization.mk_eq_mk_iff']
        exact ⟨1, by rw [sympTransvec_val, one_smul, hact]⟩
      rw [hτx0, ← hs_map, inv_smul_smul]
    -- Conversely, if `H` hits `O₂` (`[f₀]`), conjugating a block-diagonal transvection hits `O₁`.
    have hit_O2_to_O1 : (∃ h₂ ∈ H, h₂ • x₀ = Projectivization.mk K f0 hf0_ne) →
        ∃ h₁ ∈ H, h₁ • x₀ = Projectivization.mk K e1 he1_ne := by
      rintro ⟨h₂, hh₂H, hh₂f0⟩
      let i0 : Fin m := ⟨0, by omega⟩
      let i1 : Fin m := ⟨1, by omega⟩
      have h10 : i1 ≠ i0 := Fin.ne_of_val_ne Nat.one_ne_zero
      let A : Matrix.GeneralLinearGroup (Fin m) K :=
        { val := Matrix.transvection i1 i0 1
          inv := Matrix.transvection i1 i0 (-1)
          val_inv := by
            rw [Matrix.transvection_mul_transvection_same i1 i0 h10, add_neg_cancel,
              Matrix.transvection_zero]
          inv_val := by
            rw [Matrix.transvection_mul_transvection_same i1 i0 h10, neg_add_cancel,
              Matrix.transvection_zero] }
      let bD : ProjSp m K := QuotientGroup.mk (sympBlockDiag A)
      have he0_eq : darbouxEquiv m (Sum.inl i0) = ⟨0, by omega⟩ := darbouxEquiv_inl i0
      have he1_eq : darbouxEquiv m (Sum.inl i1) = ⟨1, by omega⟩ := darbouxEquiv_inl i1
      have hf0_eq : darbouxEquiv m (Sum.inr i0) = ⟨m, by omega⟩ := darbouxEquiv_inr i0
      have hbD_f0 : (sympBlockDiag A).val.val *ᵥ f0 = f0 := by
        funext k
        obtain ⟨x, rfl⟩ := (darbouxEquiv m).surjective k
        simp only [f0, ← hf0_eq, Matrix.mulVec_single_one, Matrix.col_apply, sympBlockDiag,
          Matrix.submatrix_apply, Equiv.symm_apply_apply, Pi.single_apply,
          Equiv.apply_eq_iff_eq]
        cases x with
        | inl j => simp
        | inr j => simp [A, Matrix.transvection, Matrix.one_apply, h10, eq_comm]
      have hbD_H : bD ∈ H := by
        refine hmem_of_fix hh₂H hh₂f0 ?_
        rw [hsmul_mk, Projectivization.mk_eq_mk_iff']
        exact ⟨1, by rw [one_smul, hbD_f0]⟩
      have hbD_e0 : (sympBlockDiag A).val.val *ᵥ e0 = e0 + e1 := by
        funext k
        obtain ⟨x, rfl⟩ := (darbouxEquiv m).surjective k
        simp only [e0, e1, ← he0_eq, ← he1_eq, Matrix.mulVec_single_one, Matrix.col_apply,
          sympBlockDiag, Matrix.submatrix_apply, Equiv.symm_apply_apply, Pi.add_apply,
          Pi.single_apply, Equiv.apply_eq_iff_eq]
        cases x with
        | inl j => simp [A, Matrix.transvection, Matrix.one_apply, Matrix.single_apply, eq_comm]
        | inr j => simp
      have he01_ne : e0 + e1 ≠ 0 := fun h0 => by
        have h := congrFun h0 ⟨0, by omega⟩
        have hne : (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ :=
          Fin.ne_of_val_ne Nat.zero_ne_one
        simp [e0, e1, hne] at h
      have he01_x0 : Projectivization.mk K (e0 + e1) he01_ne ≠ x₀ := by
        intro h
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K (e0 + e1) e0 he01_ne he0_ne).mp h
        have h1 := congrFun hc ⟨1, by omega⟩
        have hne : (⟨1, by omega⟩ : Fin (2 * m)) ≠ ⟨0, by omega⟩ :=
          Fin.ne_of_val_ne Nat.one_ne_zero
        simp [e0, e1, hne] at h1
      have hBe01 : sympFormPair e0 (e0 + e1) = 0 := by
        rw [hBe0]
        have hne0 : (⟨m, by omega⟩ : Fin (2 * m)) ≠ ⟨0, by omega⟩ :=
          Fin.ne_of_val_ne (show m ≠ 0 by omega)
        have hne1 : (⟨m, by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ :=
          Fin.ne_of_val_ne (show m ≠ 1 by omega)
        simp [e0, e1, hne0, hne1]
      obtain ⟨s, hsS, hs_map⟩ := hO1_trans (e0 + e1) he01_ne he01_x0 hBe01
      refine ⟨s⁻¹ * bD, H.mul_mem (H.inv_mem (hlt.le hsS)) hbD_H, ?_⟩
      rw [mul_smul]
      have hbDx0 : bD • x₀ = Projectivization.mk K (e0 + e1) he01_ne := by
        rw [hsmul_mk, Projectivization.mk_eq_mk_iff']
        exact ⟨1, by rw [one_smul, hbD_e0]⟩
      rw [hbDx0, ← hs_map, inv_smul_smul]
    -- Combine both suborbits: `H` acts transitively on `ℙ K (Fin (2 * m) → K)`, hence `H = ⊤`.
    have hboth : (∃ h₁ ∈ H, h₁ • x₀ = Projectivization.mk K e1 he1_ne) ∧
        (∃ h₂ ∈ H, h₂ • x₀ = Projectivization.mk K f0 hf0_ne) := by
      let v := (h • x₀).rep
      have hv_ne : v ≠ 0 := (h • x₀).rep_ne_zero
      have hv : Projectivization.mk K v hv_ne = h • x₀ := Projectivization.mk_rep (h • x₀)
      by_cases hBv : sympFormPair e0 v = 0
      · have hvx0 : Projectivization.mk K v hv_ne ≠ x₀ := hv.symm ▸ hhS
        obtain ⟨s, hsS, hs_map⟩ := hO1_trans v hv_ne hvx0 hBv
        have h1 : ∃ h₁ ∈ H, h₁ • x₀ = Projectivization.mk K e1 he1_ne :=
          ⟨s⁻¹ * h, H.mul_mem (H.inv_mem (hlt.le hsS)) hhH, by
            rw [mul_smul, ← hv, ← hs_map, inv_smul_smul]⟩
        exact ⟨h1, hit_O1_to_O2 h1⟩
      · obtain ⟨s, hsS, hs_map⟩ := hO2_trans v hv_ne hBv
        have h2 : ∃ h₂ ∈ H, h₂ • x₀ = Projectivization.mk K f0 hf0_ne :=
          ⟨s⁻¹ * h, H.mul_mem (H.inv_mem (hlt.le hsS)) hhH, by
            rw [mul_smul, ← hv, ← hs_map, inv_smul_smul]⟩
        exact ⟨hit_O2_to_O1 h2, h2⟩
    rw [eq_top_iff]
    intro q _
    by_cases hqx : q • x₀ = x₀
    · exact hlt.le hqx
    · let v := (q • x₀).rep
      have hv_ne : v ≠ 0 := (q • x₀).rep_ne_zero
      have hv : Projectivization.mk K v hv_ne = q • x₀ := Projectivization.mk_rep (q • x₀)
      have hexH : ∃ h' ∈ H, h' • x₀ = q • x₀ := by
        by_cases hBv : sympFormPair e0 v = 0
        · obtain ⟨h₁, hh₁H, hh₁⟩ := hboth.left
          obtain ⟨s, hsS, hs_map⟩ := hO1_trans v hv_ne (hv.symm ▸ hqx) hBv
          exact ⟨s * h₁, H.mul_mem (hlt.le hsS) hh₁H, by rw [mul_smul, hh₁, hs_map, hv]⟩
        · obtain ⟨h₂, hh₂H, hh₂⟩ := hboth.right
          obtain ⟨s, hsS, hs_map⟩ := hO2_trans v hv_ne hBv
          exact ⟨s * h₂, H.mul_mem (hlt.le hsS) hh₂H, by rw [mul_smul, hh₂, hs_map, hv]⟩
      obtain ⟨h', hh'H, hh'q⟩ := hexH
      have hrest : h'⁻¹ * q ∈ MulAction.stabilizer (ProjSp m K) x₀ := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, ← hh'q, inv_smul_smul]
      have hqeq : q = h' * (h'⁻¹ * q) := by simp
      rw [hqeq]
      exact H.mul_mem hh'H (hlt.le hrest)
  -- Phase 4: perfectness of `PSp_{2m}(K)` and the abelian normal transvection subgroup `A`.
  have hperf_PSp :
      (⁅(⊤ : Subgroup (ProjSp m K)), (⊤ : Subgroup (ProjSp m K))⁆ :
        Subgroup (ProjSp m K)) = ⊤ := by
    have hmap : ((⁅(⊤ : Subgroup (SympMatGroup m K)), (⊤ : Subgroup (SympMatGroup m K))⁆ :
        Subgroup (SympMatGroup m K))).map
        (QuotientGroup.mk' (Subgroup.center (SympMatGroup m K))) =
        (⁅(⊤ : Subgroup (ProjSp m K)), (⊤ : Subgroup (ProjSp m K))⁆ : Subgroup (ProjSp m K)) := by
      rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ QuotientGroup.mk_surjective]
    rw [hperf_Sp, Subgroup.map_top_of_surjective _ QuotientGroup.mk_surjective] at hmap
    exact hmap.symm
  let π := QuotientGroup.mk' (Subgroup.center (SympMatGroup m K))
  let A_Sp : Subgroup (SympMatGroup m K) :=
    { carrier := {t | ∃ c : K, t = sympTransvec e0 c}
      one_mem' := ⟨0, by
        apply Subtype.ext
        apply Units.ext
        rw [sympTransvec_val]
        exact (sympTransvecMat_zero e0).symm⟩
      mul_mem' := by
        rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
        exact ⟨c + d, (sympTransvec_add e0 c d).symm⟩
      inv_mem' := by
        rintro _ ⟨c, rfl⟩
        refine ⟨-c, ?_⟩
        rw [inv_eq_iff_mul_eq_one, ← sympTransvec_add e0 c (-c), add_neg_cancel]
        apply Subtype.ext
        apply Units.ext
        rw [sympTransvec_val]
        exact sympTransvecMat_zero e0 }
  let A : Subgroup (ProjSp m K) := A_Sp.map π
  have hAnorm : ∀ s ∈ MulAction.stabilizer (ProjSp m K) x₀, ∀ a ∈ A, s * a * s⁻¹ ∈ A := by
    rintro s hs _ ⟨_, ⟨c, rfl⟩, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
    rw [MulAction.mem_stabilizer_iff, hsmul_mk, Projectivization.mk_eq_mk_iff'] at hs
    obtain ⟨r, hgr⟩ := hs
    have hconj := sympTransvec_conj g e0 c
    have hscale_t : sympTransvec (r • e0) c = sympTransvec e0 (c * r * r) := by
      apply Subtype.ext
      apply Units.ext
      rw [sympTransvec_val, sympTransvec_val]
      ext i j
      simp only [sympTransvecMat, Matrix.add_apply, Matrix.of_apply, Pi.smul_apply,
        Matrix.mulVec_smul, smul_eq_mul]
      ring
    refine ⟨sympTransvec e0 (c * r * r), ⟨c * r * r, rfl⟩, ?_⟩
    change π (sympTransvec e0 (c * r * r)) = π g * π (sympTransvec e0 c) * (π g)⁻¹
    have hgr' : g.val.val *ᵥ e0 = r • e0 := hgr.symm
    rw [← hscale_t, ← hgr', ← map_inv π, ← map_mul π, ← map_mul π, hconj]
  have hAab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ _ ⟨_, ⟨d, rfl⟩, rfl⟩
    rw [← map_mul, ← map_mul]
    congr 1
    rw [← sympTransvec_add e0 c d, ← sympTransvec_add e0 d c, add_comm]
  have hAgen : Subgroup.closure {y : ProjSp m K | ∃ g : ProjSp m K, ∃ a ∈ A, y = g * a * g⁻¹} =
      ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg_mem : g ∈ Subgroup.closure {t : SympMatGroup m K |
        ∃ (u : Fin (2 * m) → K) (c : K), t = sympTransvec u c} := by
      rw [sympMatGroup_eq_closure_transvec m K]
      trivial
    refine Subgroup.closure_induction
      (p := fun x _ => (QuotientGroup.mk x : ProjSp m K) ∈
        Subgroup.closure {y : ProjSp m K | ∃ p : ProjSp m K, ∃ a ∈ A, y = p * a * p⁻¹})
      ?_ ?_ ?_ ?_ hg_mem
    · rintro _ ⟨u, c, rfl⟩
      by_cases hu : u = 0
      · subst hu
        rw [sympTransvec_zero, QuotientGroup.mk_one]
        exact Subgroup.one_mem _
      · obtain ⟨h, hh⟩ := sympMatGroup_transitive_nonzero m K e0 u he0_ne hu
        have hconj := sympTransvec_conj h e0 c
        rw [hh] at hconj
        apply Subgroup.subset_closure
        refine ⟨π h, π (sympTransvec e0 c), ⟨sympTransvec e0 c, ⟨c, rfl⟩, rfl⟩, ?_⟩
        change π (sympTransvec u c) = π h * π (sympTransvec e0 c) * (π h)⁻¹
        rw [← map_inv π, ← map_mul π, ← map_mul π, hconj]
    · exact Subgroup.one_mem _
    · intro x y _ _ hx hy
      rw [QuotientGroup.mk_mul]
      exact Subgroup.mul_mem _ hx hy
    · intro x _ hx
      rw [QuotientGroup.mk_inv]
      exact Subgroup.inv_mem _ hx
  exact iwasawa_primitive_simplicity hfaith x₀ htrans hstab_ne_top hstab_max hperf_PSp
    A hAnorm hAab hAgen

/-- Complete all-field perfectness dichotomy for `Sp_{2m}(K)` (`2 ≤ m`):
`Sp_{2m}(K)` is perfect if and only if `(m, |K|) ≠ (2, 2)`. -/
theorem sympMatGroup_commutator_eq_top_iff (m : ℕ) (K : Type u) [Field K] (hm : 2 ≤ m) :
    (⁅(⊤ : Subgroup (SympMatGroup m K)), (⊤ : Subgroup (SympMatGroup m K))⁆ :
      Subgroup (SympMatGroup m K)) = ⊤ ↔ (m = 2 → ∃ a : K, a ≠ 0 ∧ a ≠ 1) :=
  ⟨fun hP => by
     by_contra hneg
     exact (projSp_exceptional_two_elems hneg).right hP,
   sympMatGroup_perfect_of_cond hm⟩

end SimplicityDichotomy

section FiniteOrders

/-- Finite-field order relation between `PSp_{2m}(F)` and `Sp_{2m}(F)` (`1 ≤ m`). -/
theorem projSp_finite_card (m : ℕ) (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] (hm : 1 ≤ m) :
    Nat.card (ProjSp m F) * Nat.gcd 2 (Fintype.card F - 1) = Fintype.card (SympMatGroup m F) := by
  have hcard_Z :
      Nat.card (Subgroup.center (SympMatGroup m F)) = Nat.gcd 2 (Fintype.card F - 1) := by
    let eZ : Subgroup.center (SympMatGroup m F) ≃ rootsOfUnity 2 F :=
      { toFun := fun g =>
          rootsOfUnity.mkOfPowEq (g.val.val.val ⟨0, by omega⟩ ⟨0, by omega⟩) (by
            rcases (mem_center_sympMatGroup_iff hm g.val).mp g.property with h | h
            · simp [h]
            · simp [h])
        invFun := fun c =>
          have hsq : (c.val.val : F) ^ 2 = 1 := by
            have := congrArg Units.val ((mem_rootsOfUnity 2 c.val).mp c.property)
            simpa only [Units.val_pow_eq_pow_val, Units.val_one] using this
          have hsymp : IsSympMatrix (c.val.val • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) F)) := by
            rw [IsSympMatrix, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, ← sq, hsq, one_smul]
          ⟨⟨sympMatrixToUnit _ hsymp, (mem_sympMatGroup_iff _).mpr <| by
              rw [sympMatrixToUnit_val]
              exact hsymp⟩,
            (mem_center_sympMatGroup_iff hm _).mpr (by
              rw [sympMatrixToUnit_val]
              rcases sq_eq_one_iff.mp hsq with h1 | h2
              · left
                rw [h1, one_smul]
              · right
                rw [h2, neg_one_smul])⟩
        left_inv := fun g => by
          apply Subtype.ext
          apply Subtype.ext
          apply Units.ext
          rw [sympMatrixToUnit_val]
          rcases (mem_center_sympMatGroup_iff hm g.val).mp g.property with h | h
          · change (g.val.val.val ⟨0, by omega⟩ ⟨0, by omega⟩) • 1 = g.val.val.val
            rw [h, Matrix.one_apply_eq, one_smul]
          · change (g.val.val.val ⟨0, by omega⟩ ⟨0, by omega⟩) • 1 = g.val.val.val
            rw [h, Matrix.neg_apply, Matrix.one_apply_eq, neg_one_smul]
        right_inv := fun c => by
          apply Subtype.ext
          apply Units.ext
          simp [sympMatrixToUnit_val] }
    rw [Nat.card_congr eZ, nat_card_rootsOfUnity_eq_gcd 2]
  rw [← hcard_Z, ← Nat.card_eq_fintype_card]
  have hidx := Subgroup.index_mul_card (Subgroup.center (SympMatGroup m F))
  rw [Subgroup.index_eq_card] at hidx
  exact hidx

/-- `PSp_6(𝔽_2) ≃* Sp_6(𝔽_2)` is simple. -/
theorem projSp_three_zmod2_isSimpleGroup : IsSimpleGroup (ProjSp 3 (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (projSp_isSimpleGroup_iff 3 (ZMod 2) (by omega)).mpr (fun h => by omega)

/-- `PSp_6(𝔽_2) ≃* Sp_6(𝔽_2)` has order `1,451,520`. -/
theorem projSp_three_zmod2_card : Nat.card (ProjSp 3 (ZMod 2)) = 1451520 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmul := projSp_finite_card 3 (ZMod 2) (by omega)
  rw [sympMatGroup_card 3 (ZMod 2), ZMod.card, Nat.add_sub_cancel_right 1 1,
    Nat.gcd_one_right, mul_one] at hmul
  have hval : 2 ^ (3 ^ 2) * ∏ j : Fin 3, (2 ^ (2 * (j.val + 1)) - 1) = 1451520 := by decide
  exact hmul.trans hval

end FiniteOrders

end Cslib.GroupTheory.SymplecticPSLAndBruhat
