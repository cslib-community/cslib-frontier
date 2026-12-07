/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.EquivariantReynolds
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Init
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Client tests for `EquivariantReynolds`

Exercises every headline theorem of `EquivariantReynolds` on concrete instances:
* finite-group Reynolds projection, `LinearMap.IsProj.isCompl`, `A^G`-module identity, and
  Hilbert's ideal contraction (`ideal_comap_map_fixedSubalgebra_eq_self`) for `Equiv.Perm (Fin 2)`
  acting on `Fin 2 → ℚ`;
* coordinate-permutation `renameReynolds` invariance, degree, homogeneity, and circuit-size bounds
  on an asymmetric binary polynomial;
* equivariant Nullstellensatz (`exists_equivariant_ns_proof`), `IPS`, and `IPS_LIN` symmetry
  reduction on explicit asymmetric refutations of `algFPHP 2 1 ℚ`, `algFPHP 2 1 (ZMod 3)`, and the
  `n = 0` boundary case `algFPHP 2 0 ℚ`.
-/

set_option linter.privateModule false

open MvPolynomial Cslib.Circuits.Arithmetic Cslib.Logic.PL.IPS Cslib.Logic.PL.Algebraic
open Cslib.Logic.PL

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.EquivariantReynolds

/-! ### 1. Finite-group Reynolds projection & Hilbert ideal contraction on `Fin 2 → ℚ` -/

section PermTwoAction

private instance : MulSemiringAction (Equiv.Perm (Fin 2)) (Fin 2 → ℚ) where
  smul g f i := f (g⁻¹ i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

private instance : SMulCommClass (Equiv.Perm (Fin 2)) ℚ (Fin 2 → ℚ) where
  smul_comm _ _ _ := rfl

private theorem card_perm_fin2_eq : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

private theorem card_perm_fin2_unit : IsUnit (Fintype.card (Equiv.Perm (Fin 2)) : ℚ) := by
  rw [card_perm_fin2_eq]
  norm_num

example :
    LinearMap.IsProj (fixedSubmodule (Equiv.Perm (Fin 2)) ℚ (Fin 2 → ℚ))
      (reynoldsLinearMap (Equiv.Perm (Fin 2)) card_perm_fin2_unit) ∧
    IsCompl (fixedSubmodule (Equiv.Perm (Fin 2)) ℚ (Fin 2 → ℚ))
      (LinearMap.ker (reynoldsLinearMap (Equiv.Perm (Fin 2)) card_perm_fin2_unit)) ∧
    ∀ I : Ideal (FixedPoints.subalgebra ℚ (Fin 2 → ℚ) (Equiv.Perm (Fin 2))),
      (I.map (FixedPoints.subalgebra ℚ (Fin 2 → ℚ) (Equiv.Perm (Fin 2))).val.toRingHom).comap
        (FixedPoints.subalgebra ℚ (Fin 2 → ℚ) (Equiv.Perm (Fin 2))).val.toRingHom = I :=
  ⟨isProj_reynoldsLinearMap card_perm_fin2_unit,
    (isProj_reynoldsLinearMap card_perm_fin2_unit).isCompl,
    fun I => ideal_comap_map_fixedSubalgebra_eq_self card_perm_fin2_unit I⟩

example (g : Equiv.Perm (Fin 2)) (a b : Fin 2 → ℚ) (ha : ∀ σ : Equiv.Perm (Fin 2), σ • a = a) :
    g • reynoldsLinearMap (Equiv.Perm (Fin 2)) card_perm_fin2_unit (a * b) =
      a * reynoldsLinearMap (Equiv.Perm (Fin 2)) card_perm_fin2_unit b := by
  rw [reynoldsLinearMap_smul_left, reynoldsLinearMap_mul_left_of_fixed card_perm_fin2_unit ha]

end PermTwoAction

/-! ### 2. `renameReynolds`: invariance, degree, homogeneity, and circuit-size preservation -/

example :
    let P : MvPolynomial (Fin 2) ℚ := X 0 * X 0 + X 0 * X 1
    let R := renameReynolds (MonoidHom.id (Equiv.Perm (Fin 2))) card_perm_fin2_unit P
    (∀ g : Equiv.Perm (Fin 2), rename g R = R) ∧
    R.totalDegree ≤ P.totalDegree ∧
    R.IsHomogeneous 2 ∧
    ComputedWithin R 19 := by
  intro P R
  have hhom : P.IsHomogeneous 2 := by
    have h0 : (X 0 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 1 := isHomogeneous_X ℚ 0
    have h1 : (X 1 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 1 := isHomogeneous_X ℚ 1
    exact (h0.mul h0).add (h0.mul h1)
  have hcw : ComputedWithin P 7 := by
    have h0 : ComputedWithin (X 0 : MvPolynomial (Fin 2) ℚ) 1 := computedWithin_X 0
    have h1 : ComputedWithin (X 1 : MvPolynomial (Fin 2) ℚ) 1 := computedWithin_X 1
    exact ((h0.mul h0).add (h0.mul h1)).mono (by decide)
  have hcwR := hcw.renameReynolds (MonoidHom.id (Equiv.Perm (Fin 2))) card_perm_fin2_unit
  rw [card_perm_fin2_eq] at hcwR
  exact ⟨fun g => rename_renameReynolds (MonoidHom.id (Equiv.Perm (Fin 2))) card_perm_fin2_unit g P,
    totalDegree_renameReynolds_le (MonoidHom.id (Equiv.Perm (Fin 2))) card_perm_fin2_unit P,
    IsHomogeneous.renameReynolds (MonoidHom.id (Equiv.Perm (Fin 2))) card_perm_fin2_unit hhom,
    hcwR⟩

/-! ### 3. Asymmetric-to-symmetric `NS`, `IPS`, and `IPS_LIN` refutations of `algFPHP 2 1` -/

private theorem exists_asymm_linearRefutation_algFPHP_2_1 (R : Type*) [CommRing R] :
    ∃ C : Certificate (Fin 2 × Fin 1) R (algFPHP 2 1 R).length,
      IsLinearRefutation (algFPHP 2 1 R) C ∧ C.degree ≤ 2 := by
  obtain ⟨i0, hi0⟩ := List.mem_iff_get.1
    (algPHP_sublist_algFPHP.subset (algPHPPigeonPoly_mem_algPHP (m := 2) (n := 1) (R := R) 0))
  obtain ⟨i1, hi1⟩ := List.mem_iff_get.1
    (algPHP_sublist_algFPHP.subset (algPHPPigeonPoly_mem_algPHP (m := 2) (n := 1) (R := R) 1))
  obtain ⟨ih, hih⟩ := List.mem_iff_get.1 (algPHP_sublist_algFPHP.subset
    (algPHPHoleAxiom_mem_algPHP (m := 2) (n := 1) (R := R) (by decide : (0 : Fin 2) ≠ 1)
      (0 : Fin 1)))
  let P : MvPolynomial ((Fin 2 × Fin 1) ⊕ Fin (algFPHP 2 1 R).length) R :=
    X (Sum.inr i0) + X (Sum.inl (0, 0)) * X (Sum.inr i1) + X (Sum.inr ih)
  have hcw : ComputedWithin P 7 := by
    have h0 : ComputedWithin (X (Sum.inr i0) :
        MvPolynomial ((Fin 2 × Fin 1) ⊕ Fin (algFPHP 2 1 R).length) R) 1 := computedWithin_X _
    have hx : ComputedWithin (X (Sum.inl (0, 0)) :
        MvPolynomial ((Fin 2 × Fin 1) ⊕ Fin (algFPHP 2 1 R).length) R) 1 := computedWithin_X _
    have h1 : ComputedWithin (X (Sum.inr i1) :
        MvPolynomial ((Fin 2 × Fin 1) ⊕ Fin (algFPHP 2 1 R).length) R) 1 := computedWithin_X _
    have hh : ComputedWithin (X (Sum.inr ih) :
        MvPolynomial ((Fin 2 × Fin 1) ⊕ Fin (algFPHP 2 1 R).length) R) 1 := computedWithin_X _
    exact ((h0.add (hx.mul h1)).add hh).mono (by decide)
  obtain ⟨C, hCpoly, _⟩ := (exists_certificate_iff_computedWithin P 7).2 hcw
  have hlin : IsLinearInAxioms P :=
    ((isLinearInAxioms_X_inr i0).add ((isLinearInAxioms_X_inr i1).X_inl_mul (0, 0))).add
      (isLinearInAxioms_X_inr ih)
  have hsubst : substAxioms (algFPHP 2 1 R) P = 1 := by
    simp only [P, substAxioms, map_add, map_mul, aeval_X, Sum.elim_inr, Sum.elim_inl, hi0, hi1, hih,
      algPHPPigeonPoly, sumEqOnePoly, Fin.sum_univ_one]
    ring
  have hdeg : P.totalDegree ≤ 2 := by
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · exact (totalDegree_monomial_le _ _).trans (by simp)
    · refine (totalDegree_mul _ _).trans ?_
      have hx1 : (X (Sum.inl (0, 0)) :
          MvPolynomial ((Fin 2 × Fin 1) ⊕ Fin (algFPHP 2 1 R).length) R).totalDegree ≤ 1 :=
        (totalDegree_monomial_le _ _).trans (by simp)
      have hy1 : (X (Sum.inr i1) :
          MvPolynomial ((Fin 2 × Fin 1) ⊕ Fin (algFPHP 2 1 R).length) R).totalDegree ≤ 1 :=
        (totalDegree_monomial_le _ _).trans (by simp)
      omega
    · exact (totalDegree_monomial_le _ _).trans (by simp)
  exact ⟨C, ⟨⟨hCpoly ▸ hlin.substZero_eq_zero, hCpoly ▸ hsubst⟩, hCpoly ▸ hlin⟩,
    show C.poly.totalDegree ≤ 2 from hCpoly ▸ hdeg⟩

example :
    (algFPHPSymmetry 2 1 ℚ).varAct (Equiv.swap 0 1, 1) (0, 0) = (1, 0) ∧
    ∃ C' : Certificate (Fin 2 × Fin 1) ℚ (algFPHP 2 1 ℚ).length,
      IsLinearRefutation (algFPHP 2 1 ℚ) C' ∧
      (∀ g : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 1),
        rename ((algFPHPSymmetry 2 1 ℚ).certAct g) C'.poly = C'.poly) ∧
      C'.degree ≤ 2 := by
  obtain ⟨C, hC, hdeg⟩ := exists_asymm_linearRefutation_algFPHP_2_1 ℚ
  have hu : IsUnit (((2 : ℕ).factorial * (1 : ℕ).factorial : ℕ) : ℚ) := by norm_num
  obtain ⟨C', href, hinv, hd, _⟩ := exists_symm_invariant_ips_linearRefutation_algFPHP hu hC
  exact ⟨by simp, C', href, hinv, hd.trans hdeg⟩

example : ∃ C' : Certificate (Fin 2 × Fin 1) (ZMod 3) (algFPHP 2 1 (ZMod 3)).length,
    IsRefutation (algFPHP 2 1 (ZMod 3)) C' ∧
    IsLinearRefutation (algFPHP 2 1 (ZMod 3)) C' ∧
    (∀ g : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 1),
      rename ((algFPHPSymmetry 2 1 (ZMod 3)).certAct g) C'.poly = C'.poly) ∧
    C'.degree ≤ 2 := by
  obtain ⟨C, hC, hdeg⟩ := exists_asymm_linearRefutation_algFPHP_2_1 (ZMod 3)
  have hu : IsUnit (((2 : ℕ).factorial * (1 : ℕ).factorial : ℕ) : ZMod 3) := by decide
  obtain ⟨C', href, hinv, hd, _⟩ := exists_symm_invariant_ips_linearRefutation_algFPHP hu hC
  exact ⟨C', href.1, href, hinv, hd.trans hdeg⟩

/-- Equivariant Nullstellensatz multiplier witness on `algFPHP 2 1 ℚ`. -/
example : ∃ P' : Fin (algFPHP 2 1 ℚ).length → MvPolynomial (Fin 2 × Fin 1) ℚ,
    NS.IsProof (algFPHP 2 1 ℚ) P' 1 ∧
    (∀ (g : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 1)) (i : Fin (algFPHP 2 1 ℚ).length),
      P' ((algFPHPSymmetry 2 1 ℚ).axAct g i) =
        rename ((algFPHPSymmetry 2 1 ℚ).varAct g) (P' i)) := by
  classical
  obtain ⟨i0, hi0⟩ := List.mem_iff_get.1
    (algPHP_sublist_algFPHP.subset (algPHPPigeonPoly_mem_algPHP (m := 2) (n := 1) (R := ℚ) 0))
  obtain ⟨i1, hi1⟩ := List.mem_iff_get.1
    (algPHP_sublist_algFPHP.subset (algPHPPigeonPoly_mem_algPHP (m := 2) (n := 1) (R := ℚ) 1))
  obtain ⟨ih, hih⟩ := List.mem_iff_get.1 (algPHP_sublist_algFPHP.subset
    (algPHPHoleAxiom_mem_algPHP (m := 2) (n := 1) (R := ℚ) (by decide : (0 : Fin 2) ≠ 1)
      (0 : Fin 1)))
  let P : Fin (algFPHP 2 1 ℚ).length → MvPolynomial (Fin 2 × Fin 1) ℚ := fun i =>
    (if i = i0 then 1 else 0) + (if i = i1 then X (0, 0) else 0) + (if i = ih then 1 else 0)
  have hP : NS.IsProof (algFPHP 2 1 ℚ) P 1 := by
    change (∑ i : Fin (algFPHP 2 1 ℚ).length, (algFPHP 2 1 ℚ).get i * P i) = 1
    simp only [P, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hi0, hi1, hih,
      algPHPPigeonPoly, sumEqOnePoly, Fin.sum_univ_one]
    ring
  have hG : IsUnit (Fintype.card (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 1)) : ℚ) := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
    norm_num
  obtain ⟨P', hproof, hequiv, _⟩ :=
    (algFPHPSymmetry 2 1 ℚ).exists_equivariant_ns_proof hG hP (fun _ => map_one _)
  exact ⟨P', hproof, hequiv⟩

/-- Boundary witness: `n = 0` (`algFPHP 2 0 ℚ` has duplicate `1` axioms). -/
example : ∃ C' : Certificate (Fin 2 × Fin 0) ℚ (algFPHP 2 0 ℚ).length,
    IsRefutation (algFPHP 2 0 ℚ) C' ∧
    (∀ g : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 0),
      rename ((algFPHPSymmetry 2 0 ℚ).certAct g) C'.poly = C'.poly) := by
  obtain ⟨i0, hi0⟩ := List.mem_iff_get.1 (algPHP_sublist_algFPHP.subset
    (algPHPPigeonPoly_zero (m := 2) (R := ℚ) 0 ▸ algPHPPigeonPoly_mem_algPHP 0))
  obtain ⟨C, hCpoly, _⟩ :=
    (exists_certificate_iff_computedWithin
      (X (Sum.inr i0) : MvPolynomial ((Fin 2 × Fin 0) ⊕ Fin (algFPHP 2 0 ℚ).length) ℚ) 1).2
      (computedWithin_X _)
  have href : IsRefutation (algFPHP 2 0 ℚ) C :=
    ⟨hCpoly ▸ (isLinearInAxioms_X_inr i0).substZero_eq_zero, by
      rw [hCpoly, substAxioms_X_inr, hi0]⟩
  have hu : IsUnit (((2 : ℕ).factorial * (0 : ℕ).factorial : ℕ) : ℚ) := by norm_num
  obtain ⟨C', href', hinv, _, _⟩ := exists_symm_invariant_ips_refutation_algFPHP hu href
  exact ⟨C', href', hinv⟩

end CslibFrontierTests.Computability.Circuit.Arithmetic.EquivariantReynolds
