/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.FieldTheory.OreLinearizedStickelbergerAndRabin
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Ore Linearized Polynomials, Normal Bases, Rabin, and Stickelberger–Swan

Concrete binder-free non-vacuous witnesses covering all five sections, plus a zero-axiom guard for
the computable `swanSquarefreeEvenFactors`.
-/

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.FieldTheory.OreLinearizedStickelbergerAndRabin

open Cslib.FieldTheory.OreStickelberger

/-! ### 1. E. H. Moore's determinant and `F`-linear independence -/

example : (oreMooreMatrix (ZMod 2) (Fin.elim0 : Fin 0 → ZMod 2)).det = 1 := by
  rw [det_oreMooreMatrix]
  simp

example : (oreMooreMatrix (ZMod 3) ![(2 : ZMod 3)]).det = 2 := by
  rw [det_oreMooreMatrix]
  simp

example : (oreMooreMatrix (ZMod 3) ![(1 : ZMod 3), 2]).det = 0 := by
  rw [det_oreMooreMatrix]
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Fin.sum_univ_zero, sub_zero,
    Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, pow_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Fin.sum_univ_one, smul_eq_mul]
  exact Finset.prod_eq_zero (Finset.mem_univ (fun _ : Fin 1 => (2 : ZMod 3))) (by simp)

example : ¬ LinearIndependent (ZMod 3) ![(1 : ZMod 3), 2] := by
  rw [linearIndependent_iff_det_oreMooreMatrix_ne_zero]
  push Not
  rw [det_oreMooreMatrix]
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Fin.sum_univ_zero, sub_zero,
    Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, pow_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Fin.sum_univ_one, smul_eq_mul]
  exact Finset.prod_eq_zero (Finset.mem_univ (fun _ : Fin 1 => (2 : ZMod 3))) (by simp)

example : LinearIndependent (ZMod 3) ![(2 : ZMod 3)] := by
  rw [linearIndependent_iff_det_oreMooreMatrix_ne_zero, det_oreMooreMatrix]
  simp only [Fin.prod_univ_one, Fin.val_zero, Fin.sum_univ_zero, sub_zero, Finset.prod_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, pow_one, Matrix.cons_val_zero]
  decide

/-- Irreducibility of `X ^ 2 + X + 1` over `ZMod 2`, used to construct `GF(4)` in tests. -/
theorem irred_quad_zmod2 :
    Irreducible ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · have hdeg : ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1).natDegree = 2 := by
      compute_degree!
    simp [hdeg]
  · intro x hx
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hx
    fin_cases x <;> revert hx <;> decide

private instance instFactIrredQuadZMod2 :
    Fact (Irreducible ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1)) :=
  ⟨irred_quad_zmod2⟩

private abbrev GF4 := AdjoinRoot ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1)

example :
    let α : GF4 := AdjoinRoot.root _
    (oreMooreMatrix (ZMod 2) ![(1 : GF4), α]).det = 1 ∧
      LinearIndependent (ZMod 2) ![(1 : GF4), α] := by
  set α : GF4 := AdjoinRoot.root _
  have hroot : α ^ 2 + α + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1)
    simpa [α] using h
  have h2 : (2 : GF4) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) GF4) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  have hdet : (oreMooreMatrix (ZMod 2) ![(1 : GF4), α]).det = 1 := by
    rw [det_oreMooreMatrix]
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Fin.sum_univ_zero, sub_zero,
      Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, pow_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Fin.sum_univ_one]
    have h0 : (![(1 : GF4), α] : Fin 2 → GF4) ⟨0, by decide⟩ = 1 := rfl
    simp only [h0]
    have hprod : (∏ c : Fin 1 → ZMod 2, (α - c 0 • (1 : GF4))) = α * (α - 1) := by
      rw [Fintype.prod_equiv (Equiv.funUnique (Fin 1) (ZMod 2))
        (fun c : Fin 1 → ZMod 2 => α - c 0 • (1 : GF4))
        (fun x : ZMod 2 => α - x • (1 : GF4)) (fun _ => rfl)]
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
      simp
    rw [hprod]
    linear_combination hroot - α * h2 - h2
  refine ⟨hdet, ?_⟩
  rw [linearIndependent_iff_det_oreMooreMatrix_ne_zero, hdet]
  exact one_ne_zero

/-! ### 2. Ore's `q`-linearized subspace and affine-coset vanishing polynomials -/

example : subspaceVanishingPoly (ZMod 3) (⊥ : Submodule (ZMod 3) (ZMod 3)) = Polynomial.X := by
  have hspec := subspaceVanishingPoly_spec (ZMod 3) (⊥ : Submodule (ZMod 3) (ZMod 3))
  have hdeg : (subspaceVanishingPoly (ZMod 3) (⊥ : Submodule (ZMod 3) (ZMod 3))).natDegree = 1 := by
    rw [hspec.right.left, finrank_bot, pow_zero]
  have h0 : (subspaceVanishingPoly (ZMod 3) (⊥ : Submodule (ZMod 3) (ZMod 3))).eval 0 = 0 :=
    (hspec.right.right.right 0).mpr (Submodule.zero_mem _)
  have hc0 : (subspaceVanishingPoly (ZMod 3) (⊥ : Submodule (ZMod 3) (ZMod 3))).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact h0
  ext k
  by_cases hk0 : k = 0
  · subst hk0; simp [hc0]
  · by_cases hk1 : k = 1
    · subst hk1
      have hlc := hspec.left.leadingCoeff
      rw [Polynomial.leadingCoeff, hdeg] at hlc
      simp [hlc]
    · have hgt :
          (subspaceVanishingPoly (ZMod 3) (⊥ : Submodule (ZMod 3) (ZMod 3))).natDegree < k := by
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_X,
        ite_eq_right (Ne.symm hk1)]

example :
    let : Fintype (⊤ : Submodule (ZMod 3) (ZMod 3)) :=
      Fintype.ofEquiv (ZMod 3) Submodule.topEquiv.toEquiv.symm
    subspaceVanishingPoly (ZMod 3) (⊤ : Submodule (ZMod 3) (ZMod 3)) =
      Polynomial.X ^ 3 - Polynomial.X := by
  let : Fintype (⊤ : Submodule (ZMod 3) (ZMod 3)) :=
    Fintype.ofEquiv (ZMod 3) Submodule.topEquiv.toEquiv.symm
  dsimp only
  have hspec := subspaceVanishingPoly_spec (ZMod 3) (⊤ : Submodule (ZMod 3) (ZMod 3))
  have hfin : Module.finrank (ZMod 3) (⊤ : Submodule (ZMod 3) (ZMod 3)) = 1 := by
    rw [finrank_top, Module.finrank_self]
  have hdeg : (subspaceVanishingPoly (ZMod 3) (⊤ : Submodule (ZMod 3) (ZMod 3))).natDegree = 3 := by
    rw [hspec.right.left, hfin, pow_one, ZMod.card]
  have hsupp := hspec.right.right.left
  have hc0 : (subspaceVanishingPoly (ZMod 3) (⊤ : Submodule (ZMod 3) (ZMod 3))).coeff 0 = 0 := by
    by_contra hne
    obtain ⟨i, _, heq⟩ := hsupp 0 hne
    rw [ZMod.card] at heq
    have : 1 ≤ 3 ^ i := Nat.one_le_pow i 3 (by decide)
    omega
  have hc2 : (subspaceVanishingPoly (ZMod 3) (⊤ : Submodule (ZMod 3) (ZMod 3))).coeff 2 = 0 := by
    by_contra hne
    obtain ⟨i, hi, heq⟩ := hsupp 2 hne
    rw [ZMod.card] at heq
    rw [hfin] at hi
    interval_cases i <;> omega
  have hc3 : (subspaceVanishingPoly (ZMod 3) (⊤ : Submodule (ZMod 3) (ZMod 3))).coeff 3 = 1 := by
    have hlc := hspec.left.leadingCoeff
    rwa [Polynomial.leadingCoeff, hdeg] at hlc
  have hev1 : (subspaceVanishingPoly (ZMod 3) (⊤ : Submodule (ZMod 3) (ZMod 3))).eval 1 = 0 :=
    (hspec.right.right.right 1).mpr trivial
  have hsum : (subspaceVanishingPoly (ZMod 3) (⊤ : Submodule (ZMod 3) (ZMod 3))).eval 1 =
      (subspaceVanishingPoly (ZMod 3) (⊤ : Submodule (ZMod 3) (ZMod 3))).coeff 0 +
      (subspaceVanishingPoly (ZMod 3) (⊤ : Submodule (ZMod 3) (ZMod 3))).coeff 1 +
      (subspaceVanishingPoly (ZMod 3) (⊤ : Submodule (ZMod 3) (ZMod 3))).coeff 2 +
      (subspaceVanishingPoly (ZMod 3) (⊤ : Submodule (ZMod 3) (ZMod 3))).coeff 3 := by
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hc1 : (subspaceVanishingPoly (ZMod 3) (⊤ : Submodule (ZMod 3) (ZMod 3))).coeff 1 = -1 := by
    rw [hc0, hc2, hc3, zero_add, add_zero] at hsum
    rw [hev1] at hsum
    linear_combination -hsum
  ext k
  rcases lt_or_ge 3 k with hgt | hle
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, show k ≠ 3 by omega,
      show (1 : ℕ) ≠ k by omega]
  · interval_cases k
    · simp [hc0]
    · simp [hc1]
    · simp [hc2, Polynomial.coeff_X]
    · simp [hc3, Polynomial.coeff_X]

example :
    (∏ u : (⊥ : Submodule (ZMod 3) (ZMod 3)),
        (Polynomial.X - Polynomial.C ((1 : ZMod 3) + u.val))) =
      subspaceVanishingPoly (ZMod 3) (⊥ : Submodule (ZMod 3) (ZMod 3)) -
        Polynomial.C ((subspaceVanishingPoly (ZMod 3) (⊥ : Submodule (ZMod 3) (ZMod 3))).eval 1) :=
  prod_sub_affineCoset_eq_subspaceVanishingPoly (ZMod 3) (⊥ : Submodule (ZMod 3) (ZMod 3)) 1

example :
    let : Fintype (⊤ : Submodule (ZMod 3) (ZMod 3)) :=
      Fintype.ofEquiv (ZMod 3) Submodule.topEquiv.toEquiv.symm
    (subspaceVanishingPoly (ZMod 3) (⊤ : Submodule (ZMod 3) (ZMod 3))).eval (1 + 2) =
      (subspaceVanishingPoly (ZMod 3) (⊤ : Submodule (ZMod 3) (ZMod 3))).eval 1 +
        (subspaceVanishingPoly (ZMod 3) (⊤ : Submodule (ZMod 3) (ZMod 3))).eval 2 := by
  let : Fintype (⊤ : Submodule (ZMod 3) (ZMod 3)) :=
    Fintype.ofEquiv (ZMod 3) Submodule.topEquiv.toEquiv.symm
  exact (eval_subspaceVanishingPoly_linear (ZMod 3) (⊤ : Submodule (ZMod 3) (ZMod 3))).left 1 2

example :
    let : Fintype (⊤ : Submodule (ZMod 3) (ZMod 3)) :=
      Fintype.ofEquiv (ZMod 3) Submodule.topEquiv.toEquiv.symm
    (Finset.univ.image fun x : ZMod 3 =>
      (subspaceVanishingPoly (ZMod 3) (⊤ : Submodule (ZMod 3) (ZMod 3))).eval x).card = 1 := by
  let : Fintype (⊤ : Submodule (ZMod 3) (ZMod 3)) :=
    Fintype.ofEquiv (ZMod 3) Submodule.topEquiv.toEquiv.symm
  dsimp only
  have hcard :=
    (card_image_eval_subspaceVanishingPoly (ZMod 3) (⊤ : Submodule (ZMod 3) (ZMod 3))).right
  have htop : Fintype.card (⊤ : Submodule (ZMod 3) (ZMod 3)) = Fintype.card (ZMod 3) :=
    Fintype.card_congr Submodule.topEquiv.toEquiv
  rw [hcard, htop, Nat.div_self Fintype.card_pos]

/-! ### 3. Hensel–Ore polynomial Euler totient and normal-basis enumeration -/

example :
    polyEulerTotient (ZMod 2) (((Polynomial.X : Polynomial (ZMod 2)) - 1) ^ 4) = 8 := by
  rw [show ((Polynomial.X : Polynomial (ZMod 2)) - 1) = Polynomial.X - Polynomial.C 1 by simp,
    polyEulerTotient_irred_pow (ZMod 2) (Polynomial.irreducible_X_sub_C 1) (by decide),
    Polynomial.natDegree_X_sub_C]
  simp [ZMod.card]

example :
    polyEulerTotient (ZMod 3) (((Polynomial.X : Polynomial (ZMod 3)) - 1) ^ 3) = 18 := by
  rw [show ((Polynomial.X : Polynomial (ZMod 3)) - 1) = Polynomial.X - Polynomial.C 1 by simp,
    polyEulerTotient_irred_pow (ZMod 3) (Polynomial.irreducible_X_sub_C 1) (by decide),
    Polynomial.natDegree_X_sub_C]
  simp [ZMod.card]

example :
    polyEulerTotient (ZMod 2)
      (((Polynomial.X : Polynomial (ZMod 2)) - 1) * (Polynomial.X ^ 2 + Polynomial.X + 1)) = 3 := by
  have hirr2 : Irreducible ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1) := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
    · have hdeg : ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1).natDegree = 2 := by
        compute_degree!
      simp [hdeg]
    · intro x hx
      rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one] at hx
      fin_cases x <;> revert hx <;> decide
  have hcop : IsCoprime ((Polynomial.X : Polynomial (ZMod 2)) - 1)
      (Polynomial.X ^ 2 + Polynomial.X + 1) := by
    rw [show ((Polynomial.X : Polynomial (ZMod 2)) - 1) = Polynomial.X - Polynomial.C 1 by simp]
    refine (Polynomial.irreducible_X_sub_C (1 : ZMod 2)).coprime_iff_not_dvd.mpr fun hdvd => ?_
    have hroot : ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1).IsRoot 1 :=
      Polynomial.dvd_iff_isRoot.mp hdvd
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hroot
    revert hroot; decide
  rw [polyEulerTotient_mul_coprime (ZMod 2) hcop]
  have h1 : polyEulerTotient (ZMod 2) ((Polynomial.X : Polynomial (ZMod 2)) - 1) = 1 := by
    rw [show ((Polynomial.X : Polynomial (ZMod 2)) - 1) =
      (Polynomial.X - Polynomial.C 1) ^ 1 by simp,
      polyEulerTotient_irred_pow (ZMod 2) (Polynomial.irreducible_X_sub_C 1) (by decide),
      Polynomial.natDegree_X_sub_C]
    simp [ZMod.card]
  have h2 : polyEulerTotient (ZMod 2) (Polynomial.X ^ 2 + Polynomial.X + 1) = 3 := by
    have hdeg : ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1).natDegree = 2 := by
      compute_degree!
    rw [show ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1) =
      (Polynomial.X ^ 2 + Polynomial.X + 1) ^ 1 by simp]
    rw [polyEulerTotient_irred_pow (ZMod 2) hirr2 (by decide)]
    simp [ZMod.card, hdeg]
  rw [h1, h2]

example :
    let P : Polynomial (ZMod 2) := Polynomial.X - 1
    let c : Fin P.natDegree → ZMod 2 := fun _ => 1
    let g : Polynomial (ZMod 2) := ∑ i : Fin P.natDegree, Polynomial.monomial i.val (c i)
    ((EuclideanDomain.gcd g P).natDegree = 0 ∧ (EuclideanDomain.gcd g P).coeff 0 ≠ 0) ↔
      IsCoprime g P :=
  polyEulerTotient_coeff_iff (ZMod 2) (Polynomial.X - 1) (fun _ => 1)

example : IsFrobOrbitLinearIndependent (ZMod 3) 1 (2 : ZMod 3) := by decide

example : ¬ IsFrobOrbitLinearIndependent (ZMod 3) 1 (0 : ZMod 3) := by decide

example : ¬ IsFrobOrbitLinearIndependent (ZMod 3) 2 (1 : ZMod 3) := by decide

example : IsNormalBasisElem (ZMod 2) (1 : ZMod 2) ∧ ¬ IsNormalBasisElem (ZMod 2) (0 : ZMod 2) := by
  constructor
  · rw [isNormalBasisElem_iff_isFrobOrbitLinearIndependent, Module.finrank_self]
    decide
  · intro h
    have h0 := h.left.ne_zero ⟨0, by rw [Module.finrank_self]; decide⟩
    simp at h0

example :
    let α : GF4 := AdjoinRoot.root _
    IsNormalBasisElem (ZMod 2) α ∧
      ¬ IsNormalBasisElem (ZMod 2) (0 : GF4) ∧
      ¬ IsNormalBasisElem (ZMod 2) (1 : GF4) := by
  set α : GF4 := AdjoinRoot.root _
  let hpb := AdjoinRoot.powerBasis (K := ZMod 2) irred_quad_zmod2.ne_zero
  have hfin : Module.finrank (ZMod 2) GF4 = 2 := by
    rw [hpb.finrank, AdjoinRoot.powerBasis_dim]
    compute_degree!
  have : Module.Finite (ZMod 2) GF4 := hpb.finite
  have hroot : α ^ 2 + α + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1)
    simpa [α] using h
  have h2 : (2 : GF4) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) GF4) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [isNormalBasisElem_iff_isFrobOrbitLinearIndependent, hfin]
    unfold IsFrobOrbitLinearIndependent
    rw [linearIndependent_iff_det_oreMooreMatrix_ne_zero, det_oreMooreMatrix]
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Fin.sum_univ_zero, sub_zero,
      Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, pow_one,
      ZMod.card, Fin.sum_univ_one]
    have hprod : (∏ c : Fin 1 → ZMod 2, (α ^ 2 - c 0 • α)) = α ^ 2 * (α ^ 2 - α) := by
      rw [Fintype.prod_equiv (Equiv.funUnique (Fin 1) (ZMod 2))
        (fun c : Fin 1 → ZMod 2 => α ^ 2 - c 0 • α)
        (fun x : ZMod 2 => α ^ 2 - x • α) (fun _ => rfl)]
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
      simp
    rw [hprod]
    have heq1 : α * (α ^ 2 * (α ^ 2 - α)) = 1 := by
      have hα2 : α ^ 2 = α + 1 := by linear_combination hroot - α * h2 - h2
      calc α * (α ^ 2 * (α ^ 2 - α)) = α * ((α + 1) * (α + 1 - α)) := by rw [hα2]
        _ = α ^ 2 + α := by ring
        _ = 1 := by linear_combination hroot - h2
    rw [heq1]
    exact one_ne_zero
  · intro h
    have h0 := h.left.ne_zero ⟨0, by omega⟩
    simp at h0
  · intro h
    rw [isNormalBasisElem_iff_isFrobOrbitLinearIndependent, hfin] at h
    unfold IsFrobOrbitLinearIndependent at h
    have hrel := Fintype.linearIndependent_iff.mp h (fun _ => (1 : ZMod 2)) (by
      simp [h2]) ⟨0, by decide⟩
    exact one_ne_zero hrel

example :
    ¬ IsNormalBasisElem (ZMod 2) (0 : GaloisField 2 4) ∧
      ¬ IsNormalBasisElem (ZMod 2) (1 : GaloisField 2 4) := by
  let : Fintype (GaloisField 2 4) := Fintype.ofFinite _
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 4)
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide), ZMod.card] at h1
    exact Nat.pow_right_injective (by decide : 1 < 2) h1.symm
  constructor
  · intro h
    have h0 := h.left.ne_zero ⟨0, by omega⟩
    simp at h0
  · intro h
    have h2 : (2 : GaloisField 2 4) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) (GaloisField 2 4)) 2,
        show (2 : ZMod 2) = 0 from rfl, map_zero]
    let c : Fin (Module.finrank (ZMod 2) (GaloisField 2 4)) → ZMod 2 := fun i =>
      if i.val < 2 then 1 else 0
    have hsum : ∑ i : Fin (Module.finrank (ZMod 2) (GaloisField 2 4)),
        c i • (1 : GaloisField 2 4) ^ (Fintype.card (ZMod 2) ^ i.val) = 0 := by
      rw [Fintype.sum_equiv (Fin.castOrderIso hfin).toEquiv
        (fun i : Fin (Module.finrank (ZMod 2) (GaloisField 2 4)) =>
          c i • (1 : GaloisField 2 4) ^ (Fintype.card (ZMod 2) ^ i.val))
        (fun j : Fin 4 => (if j.val < 2 then (1 : ZMod 2) else 0) • (1 : GaloisField 2 4))
        (fun i => by simp only [c, one_pow]; rfl)]
      rw [Fin.sum_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
        show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
        show ¬ (2 : ℕ) < 2 by decide, show ¬ (3 : ℕ) < 2 by decide,
        ↓reduceIte, one_smul, zero_smul, add_zero]
      linear_combination h2
    have hc0 := Fintype.linearIndependent_iff.mp h.left c hsum ⟨0, by omega⟩
    simp [c] at hc0

example :
    ∃ (instF : Fintype (GaloisField 2 4)) (instD : DecidableEq (GaloisField 2 4)),
      @Finset.card (GaloisField 2 4)
        (@Finset.filter (GaloisField 2 4)
          (fun α => IsNormalBasisElem (ZMod 2) α)
          (fun α => @instDecidableIsNormalBasisElem (ZMod 2) (GaloisField 2 4) _ _ _ instD _ _ α)
          (@Finset.univ (GaloisField 2 4) instF)) = 8 := by
  let : Fintype (GaloisField 2 4) := Fintype.ofFinite _
  let : DecidableEq (GaloisField 2 4) := Classical.decEq _
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 4)
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide), ZMod.card] at h1
    exact Nat.pow_right_injective (by decide : 1 < 2) h1.symm
  have hcnt := card_normalBasisElems_char_pow (ZMod 2) (GaloisField 2 4) (p := 2) (a := 2)
    Nat.prime_two hfin
  rw [ZMod.card] at hcnt
  exact hcnt.trans (by decide)

example :
    ∃ (instF : Fintype (GaloisField 3 3)) (instD : DecidableEq (GaloisField 3 3)),
      @Finset.card (GaloisField 3 3)
        (@Finset.filter (GaloisField 3 3)
          (fun α => IsNormalBasisElem (ZMod 3) α)
          (fun α => @instDecidableIsNormalBasisElem (ZMod 3) (GaloisField 3 3) _ _ _ instD _ _ α)
          (@Finset.univ (GaloisField 3 3) instF)) = 18 := by
  let : Fintype (GaloisField 3 3) := Fintype.ofFinite _
  let : DecidableEq (GaloisField 3 3) := Classical.decEq _
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hfin : Module.finrank (ZMod 3) (GaloisField 3 3) = 3 := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 3) (V := GaloisField 3 3)
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 3 (by decide), ZMod.card] at h1
    exact Nat.pow_right_injective (by decide : 1 < 3) h1.symm
  have hcnt := card_normalBasisElems_char_pow (ZMod 3) (GaloisField 3 3) (p := 3) (a := 1)
    Nat.prime_three hfin
  rw [ZMod.card] at hcnt
  exact hcnt.trans (by decide)

example :
    ∃ (instF : Fintype (GaloisField 2 3)) (instD : DecidableEq (GaloisField 2 3)),
      @Finset.card (GaloisField 2 3)
        (@Finset.filter (GaloisField 2 3)
          (fun α => IsNormalBasisElem (ZMod 2) α)
          (fun α => @instDecidableIsNormalBasisElem (ZMod 2) (GaloisField 2 3) _ _ _ instD _ _ α)
          (@Finset.univ (GaloisField 2 3) instF)) = 3 := by
  let : Fintype (GaloisField 2 3) := Fintype.ofFinite _
  let : DecidableEq (GaloisField 2 3) := Classical.decEq _
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 3)
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide), ZMod.card] at h1
    exact Nat.pow_right_injective (by decide : 1 < 2) h1.symm
  have hcnt :=
    (card_normalBasisElems_eq_polyEulerTotient (ZMod 2) (GaloisField 2 3)).left
  rw [hfin] at hcnt
  rw [hcnt]
  have hfac : ((Polynomial.X : Polynomial (ZMod 2)) ^ 3 - 1) =
      (Polynomial.X - 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) := by ring
  rw [hfac]
  have hirr2 : Irreducible ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1) := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
    · have hdeg : ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1).natDegree = 2 := by
        compute_degree!
      simp [hdeg]
    · intro x hx
      rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one] at hx
      fin_cases x <;> revert hx <;> decide
  have hcop : IsCoprime ((Polynomial.X : Polynomial (ZMod 2)) - 1)
      (Polynomial.X ^ 2 + Polynomial.X + 1) := by
    rw [show ((Polynomial.X : Polynomial (ZMod 2)) - 1) = Polynomial.X - Polynomial.C 1 by simp]
    refine (Polynomial.irreducible_X_sub_C (1 : ZMod 2)).coprime_iff_not_dvd.mpr fun hdvd => ?_
    have hroot : ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1).IsRoot 1 :=
      Polynomial.dvd_iff_isRoot.mp hdvd
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hroot
    revert hroot; decide
  rw [polyEulerTotient_mul_coprime (ZMod 2) hcop]
  have h1 : polyEulerTotient (ZMod 2) ((Polynomial.X : Polynomial (ZMod 2)) - 1) = 1 := by
    rw [show ((Polynomial.X : Polynomial (ZMod 2)) - 1) =
      (Polynomial.X - Polynomial.C 1) ^ 1 by simp,
      polyEulerTotient_irred_pow (ZMod 2) (Polynomial.irreducible_X_sub_C 1) (by decide),
      Polynomial.natDegree_X_sub_C]
    simp [ZMod.card]
  have h2 : polyEulerTotient (ZMod 2) (Polynomial.X ^ 2 + Polynomial.X + 1) = 3 := by
    have hdeg : ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1).natDegree = 2 := by
      compute_degree!
    rw [show ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1) =
      (Polynomial.X ^ 2 + Polynomial.X + 1) ^ 1 by simp]
    rw [polyEulerTotient_irred_pow (ZMod 2) hirr2 (by decide)]
    simp [ZMod.card, hdeg]
  rw [h1, h2]

/-! ### 4. Gauss–Dedekind Möbius formula and Rabin's irreducibility test -/

example : (monicIrredOfDeg (ZMod 2) 6).card = 9 := by
  have h := (mul_card_monicIrredOfDeg_eq_sum_moebius (ZMod 2) (n := 6) (by decide)).left
  rw [ZMod.card] at h
  have hdiv : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  have hm1 : ArithmeticFunction.moebius 1 = 1 := ArithmeticFunction.moebius_apply_one
  have hm2 : ArithmeticFunction.moebius 2 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have hm3 : ArithmeticFunction.moebius 3 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_three
  have hm6 : ArithmeticFunction.moebius 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), hm2, hm3]
    rfl
  rw [hdiv] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    Nat.reduceDiv, hm1, hm2, hm3, hm6] at h
  omega

example : (monicIrredOfDeg (ZMod 3) 4).card = 18 := by
  have h := (mul_card_monicIrredOfDeg_eq_sum_moebius (ZMod 3) (n := 4) (by decide)).left
  rw [ZMod.card] at h
  have hdiv : (4 : ℕ).divisors = {1, 2, 4} := by decide
  have hm1 : ArithmeticFunction.moebius 1 = 1 := ArithmeticFunction.moebius_apply_one
  have hm2 : ArithmeticFunction.moebius 2 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have hm4 : ArithmeticFunction.moebius 4 = 0 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl,
      ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by decide)]
    rfl
  rw [hdiv] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Nat.div_one, Nat.reduceDiv,
    hm1, hm2, hm4] at h
  omega

example :
    (Polynomial.X : Polynomial (ZMod 2)) ^ 4 - Polynomial.X =
      ∏ d ∈ (2 : ℕ).divisors, ∏ f ∈ monicIrredOfDeg (ZMod 2) d, f := by
  simpa [ZMod.card] using X_pow_card_pow_sub_X_eq_prod (ZMod 2) (n := 2) (by decide)

example :
    ((Polynomial.X : Polynomial (ZMod 2)) ^ 3 + Polynomial.X + 1) ∈ monicIrredOfDeg (ZMod 2) 3 := by
  rw [mem_monicIrredOfDeg_iff]
  have hdeg : ((Polynomial.X : Polynomial (ZMod 2)) ^ 3 + Polynomial.X + 1).natDegree = 3 := by
    compute_degree!
  refine ⟨by monicity!, hdeg, ?_⟩
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · simp [hdeg]
  · intro x hx
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hx
    fin_cases x <;> revert hx <;> decide

example : Irreducible ((Polynomial.X : Polynomial (ZMod 2)) ^ 3 + Polynomial.X + 1) ∧
    ¬ Irreducible ((Polynomial.X : Polynomial (ZMod 2)) ^ 5 + Polynomial.X + 1) := by
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [← map_ofNat Polynomial.C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  constructor
  · have hdeg : ((Polynomial.X : Polynomial (ZMod 2)) ^ 3 + Polynomial.X + 1).natDegree = 3 := by
      compute_degree!
    rw [rabin_irreducible_iff (ZMod 2), hdeg, ZMod.card]
    refine ⟨by decide, ?_, ?_⟩
    · refine ⟨Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X, ?_⟩
      have hid : ((Polynomial.X : Polynomial (ZMod 2)) ^ 3 + Polynomial.X + 1) *
          (Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X) -
          (Polynomial.X ^ 2 ^ 3 - Polynomial.X) =
          2 * (Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 +
            Polynomial.X ^ 2 + Polynomial.X) := by ring
      rw [h2, zero_mul] at hid
      exact (sub_eq_zero.mp hid).symm
    · intro p hp
      have hp3 : p = 3 := by
        rw [Nat.prime_three.primeFactors, Finset.mem_singleton] at hp
        exact hp
      subst hp3
      refine ⟨1, Polynomial.X + 1, ?_⟩
      rw [show 3 / 3 = 1 by decide, pow_one]
      have hid : (1 : Polynomial (ZMod 2)) *
            ((Polynomial.X : Polynomial (ZMod 2)) ^ 3 + Polynomial.X + 1) +
          (Polynomial.X + 1) * (Polynomial.X ^ 2 - Polynomial.X) - 1 =
          2 * Polynomial.X ^ 3 := by ring
      rw [h2, zero_mul] at hid
      exact sub_eq_zero.mp hid
  · intro hirr
    have hfac : ((Polynomial.X : Polynomial (ZMod 2)) ^ 5 + Polynomial.X + 1) =
        (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) := by
      have hid : ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1) *
          (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) -
          (Polynomial.X ^ 5 + Polynomial.X + 1) =
          2 * (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2) := by ring
      rw [h2, zero_mul] at hid
      exact (sub_eq_zero.mp hid).symm
    rcases hirr.isUnit_or_isUnit hfac with hu | hu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h2d : ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1).natDegree = 2 := by
        compute_degree!
      omega
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h3d : ((Polynomial.X : Polynomial (ZMod 2)) ^ 3 + Polynomial.X ^ 2 + 1).natDegree = 3 :=
        by compute_degree!
      omega

example : monicPolyOfCoeffs (ZMod 2) 2 ![1, 1] = Polynomial.X ^ 2 + Polynomial.X + 1 := by
  simp [monicPolyOfCoeffs, Fin.sum_univ_two, Polynomial.monomial_one_right_eq_X_pow]
  ring

/-! ### 5. Stickelberger, Carlitz `mod 8`, and Swan trinomial discriminants -/

example :
    monicIrredFactorCount (ZMod 2)
      ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1) = 1 :=
  monicIrredFactorCount_of_irreducible (ZMod 2) irred_quad_zmod2

example :
    Polynomial.discr (((Polynomial.X : Polynomial ℤ) - 1) * (Polynomial.X + 1)) = 4 := by
  have hm1 : ((Polynomial.X : Polynomial ℤ) - 1).Monic := Polynomial.monic_X_sub_C 1
  have hm2 : ((Polynomial.X : Polynomial ℤ) + 1).Monic := by monicity!
  rw [discr_mul_of_monic hm1 hm2]
  have hd1 : ((Polynomial.X : Polynomial ℤ) - 1).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
  have hd2 : ((Polynomial.X : Polynomial ℤ) + 1).natDegree = 1 := by compute_degree!
  have hdisc1 : ((Polynomial.X : Polynomial ℤ) - 1).discr = 1 :=
    Polynomial.discr_of_degree_eq_one
      (by rw [Polynomial.degree_eq_natDegree hm1.ne_zero, hd1]; rfl)
  have hdisc2 : ((Polynomial.X : Polynomial ℤ) + 1).discr = 1 :=
    Polynomial.discr_of_degree_eq_one
      (by rw [Polynomial.degree_eq_natDegree hm2.ne_zero, hd2]; rfl)
  have hres :
      Polynomial.resultant ((Polynomial.X : Polynomial ℤ) - 1) (Polynomial.X + 1) 1 1 = 2 := by
    rw [show (Polynomial.X : Polynomial ℤ) - 1 = Polynomial.X - Polynomial.C 1 by simp,
      Polynomial.resultant_X_sub_C_left (hg := hd2.le)]
    simp
  rw [hd1, hd2, hdisc1, hdisc2, hres]
  norm_num

example :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    monicIrredFactorCount (ZMod 5) ((Polynomial.X : Polynomial (ZMod 5)) ^ 2 + Polynomial.C 2) % 2 =
      1 := by
  have hnoRoot : ∀ x : ZMod 5, x ^ 2 + 2 ≠ 0 := by decide
  have hnoSq : ∀ u : ZMod 5, (2 : ZMod 5) ≠ u * u := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f : Polynomial (ZMod 5) := Polynomial.X ^ 2 + Polynomial.C 2
  have hfeq : f = Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C 2 := by
    simp [f]
  have hf_mon : f.Monic := by rw [hfeq]; monicity!
  have hf_deg : f.natDegree = 2 := by dsimp only [f]; compute_degree!
  have hf_irr : Irreducible f := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
    · simp [hf_deg]
    · intro x hx
      rw [Polynomial.IsRoot.def] at hx
      dsimp only [f] at hx
      rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hx
      exact hnoRoot x hx
  have hst := stickelberger_parity_iff (ZMod 5) (by decide) hf_mon hf_irr.squarefree
  have hdisc : f.discr = 2 := by
    have hdeg2 : f.degree = 2 := by rw [Polynomial.degree_eq_natDegree hf_mon.ne_zero, hf_deg]; rfl
    rw [Polynomial.discr_of_degree_eq_two hdeg2]
    simp [f]
    rfl
  have hnsq : ¬ IsSquare f.discr := by
    rw [hdisc]
    rintro ⟨u, hu⟩
    exact hnoSq u hu
  have hne : monicIrredFactorCount (ZMod 5) f % 2 ≠ f.natDegree % 2 := fun h =>
    hnsq (hst.mp h)
  rw [hf_deg] at hne
  change monicIrredFactorCount (ZMod 5) f % 2 = 1
  omega

example :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    monicIrredFactorCount (ZMod 5) ((Polynomial.X : Polynomial (ZMod 5)) ^ 2 - 1) % 2 = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f : Polynomial (ZMod 5) := Polynomial.X ^ 2 - 1
  have hfeq : f = Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C (-1) := by
    simp [f, sub_eq_add_neg]
  have hf_mon : f.Monic := by rw [hfeq]; monicity!
  have hf_deg : f.natDegree = 2 := by rw [hfeq]; compute_degree!
  have hfac : f = (Polynomial.X - 1) * (Polynomial.X + 1) := by
    dsimp only [f]; ring
  have hcop : IsCoprime ((Polynomial.X : Polynomial (ZMod 5)) - 1) (Polynomial.X + 1) := by
    refine ⟨Polynomial.C (-3), Polynomial.C 3, ?_⟩
    have h6 : (6 : Polynomial (ZMod 5)) = 1 := by
      rw [← map_ofNat Polynomial.C 6, show (6 : ZMod 5) = 1 from rfl, map_one]
    have h3 : Polynomial.C (-3 : ZMod 5) * (Polynomial.X - 1) +
        Polynomial.C (3 : ZMod 5) * (Polynomial.X + 1) = 6 := by
      simp only [map_neg, map_ofNat]; ring
    rw [h3, h6]
  have hsq : Squarefree f := by
    rw [hfac]
    exact squarefree_mul_iff.mpr ⟨hcop.isRelPrime,
      (Polynomial.irreducible_X_sub_C (1 : ZMod 5)).squarefree,
      (show Irreducible ((Polynomial.X : Polynomial (ZMod 5)) + 1) by
        simpa [sub_neg_eq_add] using Polynomial.irreducible_X_sub_C (-1 : ZMod 5)).squarefree⟩
  have hst := stickelberger_parity_iff (ZMod 5) (by decide) hf_mon hsq
  have hdisc : f.discr = 4 := by
    have hdeg2 : f.degree = 2 := by rw [Polynomial.degree_eq_natDegree hf_mon.ne_zero, hf_deg]; rfl
    rw [Polynomial.discr_of_degree_eq_two hdeg2]
    simp [f, Polynomial.coeff_one]
  have hsq4 : IsSquare f.discr := ⟨2, by rw [hdisc]; rfl⟩
  have heq := hst.mpr hsq4
  rw [hf_deg] at heq
  exact heq

example :
    ∃ (instF : Fintype (GaloisField 3 2)) (instD : DecidableEq (GaloisField 3 2)),
      @monicIrredFactorCount (GaloisField 3 2) _ instF instD
        ((Polynomial.X : Polynomial (GaloisField 3 2)) ^ 2 - 1) % 2 = 0 := by
  let : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  let : DecidableEq (GaloisField 3 2) := Classical.decEq _
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hcard : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
    norm_num
  let f : Polynomial (GaloisField 3 2) := Polynomial.X ^ 2 - 1
  have hfeq : f = Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C (-1) := by
    simp [f, sub_eq_add_neg]
  have hf_mon : f.Monic := by rw [hfeq]; monicity!
  have hf_deg : f.natDegree = 2 := by rw [hfeq]; compute_degree!
  have hfac : f = (Polynomial.X - 1) * (Polynomial.X + 1) := by
    dsimp only [f]; ring
  have h2ne : (2 : GaloisField 3 2) ≠ 0 := by
    intro h0
    have hchar : CharP (GaloisField 3 2) 3 := inferInstance
    have h2' := (CharP.cast_eq_zero_iff (GaloisField 3 2) 3 2).mp (by simpa using h0)
    omega
  have hcop : IsCoprime ((Polynomial.X : Polynomial (GaloisField 3 2)) - 1) (Polynomial.X + 1) := by
    refine ⟨Polynomial.C (-(2 : GaloisField 3 2)⁻¹), Polynomial.C ((2 : GaloisField 3 2)⁻¹), ?_⟩
    have : Polynomial.C (-(2 : GaloisField 3 2)⁻¹) * (Polynomial.X - 1) +
        Polynomial.C ((2 : GaloisField 3 2)⁻¹) * (Polynomial.X + 1) =
        Polynomial.C ((2 : GaloisField 3 2)⁻¹ * 2) := by
      simp only [map_neg, map_mul, map_ofNat]; ring
    rw [this, inv_mul_cancel₀ h2ne, map_one]
  have hsq : Squarefree f := by
    rw [hfac]
    exact squarefree_mul_iff.mpr ⟨hcop.isRelPrime,
      (Polynomial.irreducible_X_sub_C (1 : GaloisField 3 2)).squarefree,
      (show Irreducible ((Polynomial.X : Polynomial (GaloisField 3 2)) + 1) by
        simpa [sub_neg_eq_add] using
          Polynomial.irreducible_X_sub_C (-1 : GaloisField 3 2)).squarefree⟩
  have hst := stickelberger_parity_iff (GaloisField 3 2) (by rw [hcard]) hf_mon hsq
  have hdisc : f.discr = 4 := by
    have hdeg2 : f.degree = 2 := by rw [Polynomial.degree_eq_natDegree hf_mon.ne_zero, hf_deg]; rfl
    rw [Polynomial.discr_of_degree_eq_two hdeg2]
    simp [f, Polynomial.coeff_one]
  have hsq4 : IsSquare f.discr := ⟨2, by rw [hdisc]; ring⟩
  have heq := hst.mpr hsq4
  rw [hf_deg] at heq
  exact heq

example :
    let f : Polynomial ℤ := Polynomial.X ^ 3 + Polynomial.X + 1
    f.discr = -31 ∧
    f.discr % 8 = 1 ∧
    monicIrredFactorCount (ZMod 2) (f.map (Int.castRingHom (ZMod 2))) % 2 = 1 := by
  dsimp only
  let f : Polynomial ℤ := Polynomial.X ^ 3 + Polynomial.X + 1
  have hfeq : f = Polynomial.X ^ 3 + Polynomial.C 1 * Polynomial.X + Polynomial.C 1 := by
    simp [f]
  have hf_mon : f.Monic := by rw [hfeq]; monicity!
  have hf_deg : f.natDegree = 3 := by rw [hfeq]; compute_degree!
  have hmap : f.map (Int.castRingHom (ZMod 2)) = Polynomial.X ^ 3 + Polynomial.X ^ 1 + 1 := by
    simp [f]
  have hsq : Squarefree (f.map (Int.castRingHom (ZMod 2))) := by
    rw [hmap]
    exact (swan_zmod_two_trinomial_iff (n := 3) (k := 1) (by decide) (by decide)).left.mpr
      (by decide)
  have hc := carlitz_stickelberger_mod_eight hf_mon hsq
  have hdisc : f.discr = -31 := by
    rw [show f = Polynomial.X ^ 3 + Polynomial.C 1 * Polynomial.X ^ 1 + Polynomial.C 1 by simp [f],
      discr_trinomial (n := 3) (k := 1) (by decide) (by decide) (by decide) 1 1]
    norm_num
  refine ⟨hdisc, by rw [hdisc]; decide, ?_⟩
  have hiff := hc.right.right.mpr (by rw [hdisc]; decide)
  rw [hf_deg] at hiff
  exact hiff

example :
    let f : Polynomial ℤ := Polynomial.X ^ 4 + Polynomial.X + 1
    f.discr = 229 ∧
    f.discr % 8 = 5 ∧
    monicIrredFactorCount (ZMod 2) (f.map (Int.castRingHom (ZMod 2))) % 2 = 1 := by
  dsimp only
  let f : Polynomial ℤ := Polynomial.X ^ 4 + Polynomial.X + 1
  have hfeq : f = Polynomial.X ^ 4 + Polynomial.C 1 * Polynomial.X ^ 1 + Polynomial.C 1 := by
    simp [f]
  have hf_mon : f.Monic := by rw [hfeq]; monicity!
  have hf_deg : f.natDegree = 4 := by rw [hfeq]; compute_degree!
  have hmap : f.map (Int.castRingHom (ZMod 2)) = Polynomial.X ^ 4 + Polynomial.X ^ 1 + 1 := by
    simp [f]
  have hsq : Squarefree (f.map (Int.castRingHom (ZMod 2))) := by
    rw [hmap]
    exact (swan_zmod_two_trinomial_iff (n := 4) (k := 1) (by decide) (by decide)).left.mpr
      (by decide)
  have hc := carlitz_stickelberger_mod_eight hf_mon hsq
  have hdisc : f.discr = 229 := by
    rw [hfeq, discr_trinomial (n := 4) (k := 1) (by decide) (by decide) (by decide) 1 1]
    norm_num
  refine ⟨hdisc, by rw [hdisc]; decide, ?_⟩
  have hne : monicIrredFactorCount (ZMod 2) (f.map (Int.castRingHom (ZMod 2))) % 2 ≠
      f.natDegree % 2 := fun h => by
    have h1 := hc.right.right.mp h
    rw [hdisc] at h1
    revert h1; decide
  rw [hf_deg] at hne
  change monicIrredFactorCount (ZMod 2) (f.map (Int.castRingHom (ZMod 2))) % 2 = 1
  omega

example :
    Polynomial.discr
        ((Polynomial.X : Polynomial (ZMod 8)) ^ 4 + Polynomial.C 3 * Polynomial.X ^ 2 +
          Polynomial.C 5) = 0 := by
  have h := discr_trinomial_general (R := ZMod 8) (n := 4) (k := 2)
    (by decide) (by decide) (3 : ZMod 8) 5
  dsimp only at h
  rw [h, show Nat.gcd 4 2 = 2 by decide]
  decide

example :
    Polynomial.discr
        ((Polynomial.X : Polynomial ℤ) ^ 4 + Polynomial.C 1 * Polynomial.X ^ 2 +
          Polynomial.C 1) = 144 := by
  have h := discr_trinomial_general (R := ℤ) (n := 4) (k := 2)
    (by decide) (by decide) 1 1
  dsimp only at h
  rw [h]
  decide

example :
    swanSquarefreeEvenFactors 4 2 = false ∧
    swanSquarefreeEvenFactors 6 1 = false ∧
    swanSquarefreeEvenFactors 8 3 = true ∧
    swanSquarefreeEvenFactors 5 1 = true ∧
    swanSquarefreeEvenFactors 7 1 = false ∧
    swanSquarefreeEvenFactors 9 1 = false ∧
    swanSquarefreeEvenFactors 9 3 = true := by
  decide

example :
    ¬ Squarefree ((Polynomial.X : Polynomial (ZMod 2)) ^ 4 + Polynomial.X ^ 2 + 1) ∧
    monicIrredFactorCount (ZMod 2)
      ((Polynomial.X : Polynomial (ZMod 2)) ^ 8 + Polynomial.X ^ 3 + 1) %
      2 = 0 := by
  refine ⟨?_, ?_⟩
  · exact mt (swan_zmod_two_trinomial_iff (n := 4) (k := 2) (by decide) (by decide)).left.mp
      (by decide)
  · exact ((swan_zmod_two_trinomial_iff (n := 8) (k := 3) (by decide) (by decide)).right
      (by decide)).mpr (by decide)

example :
    ¬ Irreducible ((Polynomial.X : Polynomial (ZMod 2)) ^ 8 + Polynomial.X ^ 3 + 1) ∧
    ¬ Irreducible ((Polynomial.X : Polynomial (ZMod 2)) ^ 16 + Polynomial.X ^ 5 + 1) :=
  ⟨swan_not_irreducible_trinomial_of_eight_dvd (by decide) (by decide) (by decide),
    swan_not_irreducible_trinomial_of_eight_dvd (by decide) (by decide) (by decide)⟩

/-! ### 6. Zero-axiom guard for computable `swanSquarefreeEvenFactors` -/

/-- info: 'Cslib.FieldTheory.OreStickelberger.swanSquarefreeEvenFactors'
does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.FieldTheory.OreStickelberger.swanSquarefreeEvenFactors

end CslibFrontierTests.Foundations.FieldTheory.OreLinearizedStickelbergerAndRabin
