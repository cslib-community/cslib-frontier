/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Algebra.SymmetricPolynomialsNewtonGirardAndDiscriminant
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Client Tests for `SymmetricPolynomialsNewtonGirardAndDiscriminant`

Verifies:
* strictly zero `Real` and zero `Complex` dependencies (`assert_not_exists Real`,
  `assert_not_exists Complex`);
* concrete non-vacuous witnesses across `ZMod 1` (zero ring), `ZMod 2` (characteristic `2`,
  including Cauchy's alternating counterexample), `ZMod 3` (characteristic `3`, where `18 = 0` and
  `27 = 0` in the cubic discriminant), `ZMod 4` (zero divisors, including inhomogeneous weighted
  degree), `ZMod 15` (`2`-regular ring with zero divisors), and `ℤ`, exercising all 10 public
  theorems on canonical Mathlib `MvPolynomial.esymm`, `MvPolynomial.hsymm`, `MvPolynomial.psum`,
  `MvPolynomial.IsSymmetric`, and `MvPolynomial.esymmAlgHom`;
* `#guard_msgs` standard-axiom verification on all 10 public theorems.
-/

set_option linter.privateModule false

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Algebra.SymmetricPolynomialsNewtonGirardAndDiscriminant

open Cslib.Algebra.SymmetricAndDiscriminant
open scoped BigOperators

/-! ### 1. Exact Weighted Degree Witnesses (`ZMod 4` zero-divisor inhomogeneous witness) -/

example :
    let g : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 * MvPolynomial.X 1
    let f : MvPolynomial (Fin 2) ℤ := (MvPolynomial.esymmAlgHom (Fin 2) ℤ 2 g).val
    g.support.sup (fun α => ∑ i : Fin 2, (i.val + 1) * α i) = f.totalDegree :=
  (gauss_symm_weightedDegree_eq rfl).right

example :
    let g : MvPolynomial (Fin 0) (ZMod 1) := 0
    let f : MvPolynomial (Fin 0) (ZMod 1) := (MvPolynomial.esymmAlgHom (Fin 0) (ZMod 1) 0 g).val
    g.support.sup (fun α => ∑ i : Fin 0, (i.val + 1) * α i) = f.totalDegree :=
  (gauss_symm_weightedDegree_eq rfl).right

/-- Inhomogeneous witness over `ZMod 4` with zero-divisor coefficient `2`:
`g = 1 + 2 X_0 + X_0 X_1` has nonzero terms of isobaric weights `0`, `1`, and `3`, and
`f = (MvPolynomial.esymmAlgHom (Fin 2) (ZMod 4) 2 g).val` has exact total degree `3`. -/
example :
    let g : MvPolynomial (Fin 2) (ZMod 4) :=
      1 + MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1
    let f : MvPolynomial (Fin 2) (ZMod 4) := (MvPolynomial.esymmAlgHom (Fin 2) (ZMod 4) 2 g).val
    (0 : Fin 2 →₀ ℕ) ∈ g.support ∧
      Finsupp.single 0 1 ∈ g.support ∧
      (Finsupp.single 0 1 + Finsupp.single 1 1) ∈ g.support ∧
      g.support.sup (fun α => ∑ i : Fin 2, (i.val + 1) * α i) = f.totalDegree ∧
      f.totalDegree = 3 := by
  intro g f
  let m₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let m₂ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hne01 : (0 : Fin 2 →₀ ℕ) ≠ m₁ := fun h => by
    have h0 := congr_arg (fun x : Fin 2 →₀ ℕ => x 0) h
    simp only [m₁, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same] at h0
    omega
  have hne02 : (0 : Fin 2 →₀ ℕ) ≠ m₂ := fun h => by
    have h0 := congr_arg (fun x : Fin 2 →₀ ℕ => x 0) h
    simp only [m₂, Finsupp.coe_zero, Finsupp.coe_add, Pi.zero_apply, Pi.add_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0
    omega
  have hne12 : m₁ ≠ m₂ := fun h => by
    have h1 := congr_arg (fun x : Fin 2 →₀ ℕ => x 1) h
    simp only [m₁, m₂, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h1
    omega
  have hg_mon : g =
      MvPolynomial.monomial 0 1 +
        MvPolynomial.monomial m₁ 2 +
        MvPolynomial.monomial m₂ 1 := by
    simp only [g, m₁, m₂, MvPolynomial.one_def, MvPolynomial.X, MvPolynomial.C_mul_monomial,
      mul_one, MvPolynomial.monomial_mul_monomial]
  have hcoeff : ∀ α : Fin 2 →₀ ℕ,
      g.coeff α =
        (if 0 = α then 1 else 0) + (if m₁ = α then 2 else 0) + (if m₂ = α then 1 else 0) := by
    intro α
    rw [hg_mon, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  have hm0 : (0 : Fin 2 →₀ ℕ) ∈ g.support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    simp only [↓reduceIte, hne01.symm, hne02.symm, add_zero]
    decide
  have hm1 : m₁ ∈ g.support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    simp only [hne01, ↓reduceIte, hne12.symm, zero_add, add_zero]
    decide
  have hm2 : m₂ ∈ g.support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    simp only [hne02, hne12, ↓reduceIte, add_zero, zero_add]
    decide
  have hdeg := gauss_symm_weightedDegree_eq (g := g) (f := f) rfl
  have hw2 : (∑ i : Fin 2, (i.val + 1) * m₂ i) = 3 := by
    simp only [m₂, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    decide
  refine ⟨hm0, hm1, hm2, hdeg.right, ?_⟩
  rw [← hdeg.right]
  apply le_antisymm
  · refine Finset.sup_le fun α hα => ?_
    rw [MvPolynomial.mem_support_iff, hcoeff] at hα
    by_cases h0 : 0 = α
    · subst h0
      simp only [Fin.sum_univ_two, Finsupp.coe_zero, Pi.zero_apply, mul_zero, add_zero, zero_le]
    · by_cases h1 : m₁ = α
      · subst h1
        simp only [m₁, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, add_zero]
        omega
      · by_cases h2 : m₂ = α
        · subst h2
          omega
        · simp only [h0, h1, h2, ↓reduceIte, add_zero] at hα
          exact absurd rfl hα
  · rw [← hw2]
    exact Finset.le_sup (f := fun α => ∑ i : Fin 2, (i.val + 1) * α i) hm2

/-! ### 2. Girard–Newton and Brioschi–Trudi Determinants -/

example :
    ((4 : MvPolynomial (Fin 2) (ZMod 4)) * MvPolynomial.esymm (Fin 2) (ZMod 4) 4 =
        ∑ j ∈ Finset.Icc 1 4,
          (-1 : MvPolynomial (Fin 2) (ZMod 4)) ^ (j - 1) *
            MvPolynomial.esymm (Fin 2) (ZMod 4) (4 - j) * MvPolynomial.psum (Fin 2) (ZMod 4) j) ∧
      ((3 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.hsymm (Fin 2) ℤ 3 =
        ∑ j ∈ Finset.Icc 1 3,
          MvPolynomial.hsymm (Fin 2) ℤ (3 - j) * MvPolynomial.psum (Fin 2) ℤ j) :=
  ⟨(girard_newton_identities (ZMod 4) 2 (by decide : 1 ≤ 4)).left,
    (girard_newton_identities ℤ 2 (by decide : 1 ≤ 3)).right.right⟩

example :
    MvPolynomial.psum (Fin 3) (ZMod 4) 4 = (brioschiElemToPowMatrix (ZMod 4) 3 4).det ∧
      (6 : MvPolynomial (Fin 3) ℤ) * MvPolynomial.esymm (Fin 3) ℤ 3 =
        (brioschiPowToElemMatrix ℤ 3 3).det ∧
      MvPolynomial.hsymm (Fin 3) (ZMod 2) 4 = (trudiElemToCompHomMatrix (ZMod 2) 3 4).det := by
  refine ⟨(brioschi_and_trudi_det_identities (ZMod 4) 3).left 4 (by decide), ?_,
    (brioschi_and_trudi_det_identities (ZMod 2) 3).right.right 4⟩
  exact (brioschi_and_trudi_det_identities ℤ 3).right.left 3

/-! ### 3. Cauchy `2`-Regular `iff`, Universal Discriminants `n = 0..4`, & Ferrari–Lagrange -/

example :
    ∃! s : MvPolynomial (Fin 3) (ZMod 15),
      s.IsSymmetric ∧
        altVandermondePoly (ZMod 15) 3 * MvPolynomial.esymm (Fin 3) (ZMod 15) 1 =
          altVandermondePoly (ZMod 15) 3 * s := by
  have h2reg : ∀ r : ZMod 15, 2 * r = 0 → r = 0 := by decide
  have hsymm : (MvPolynomial.esymm (Fin 3) (ZMod 15) 1).IsSymmetric :=
    MvPolynomial.esymm_isSymmetric (Fin 3) (ZMod 15) 1
  exact (cauchy_altMvPoly_iff_of_two_regular h2reg _).mp
    (((cauchy_altMvPoly_all_iff_two_regular_and_charTwo (ZMod 15)
      (by decide : 2 ≤ 3)).left.mpr h2reg _).mpr ⟨_, hsymm, rfl⟩)

example :
    ¬ (∀ f : MvPolynomial (Fin 2) (ZMod 4),
        IsAltMvPoly f ↔ ∃ s : MvPolynomial (Fin 2) (ZMod 4),
          s.IsSymmetric ∧ f = altVandermondePoly (ZMod 4) 2 * s) ∧
      (let f2 : MvPolynomial (Fin 2) (ZMod 2) :=
          MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2
       IsAltMvPoly f2 ∧
         ¬ ∃ s : MvPolynomial (Fin 2) (ZMod 2), f2 = altVandermondePoly (ZMod 2) 2 * s) := by
  have h := cauchy_altMvPoly_all_iff_two_regular_and_charTwo (ZMod 4) (by decide : 2 ≤ 2)
  refine ⟨fun hall => ?_, h.right⟩
  have hnot : ¬ ∀ r : ZMod 4, 2 * r = 0 → r = 0 := by decide
  exact hnot (h.left.mp hall)

example :
    (MvPolynomial.esymmAlgHom (Fin 3) (ZMod 2) 3
        (MvPolynomial.map (Int.castRingHom (ZMod 2)) (univDiscrimPoly 3))).val =
        altVandermondePoly (ZMod 2) 3 ^ 2 ∧
      (MvPolynomial.esymmAlgHom (Fin 4) (ZMod 4) 4
          (MvPolynomial.map (Int.castRingHom (ZMod 4)) (univDiscrimPoly 4))).val =
        (Matrix.of fun i j : Fin 4 =>
          MvPolynomial.psum (Fin 4) (ZMod 4) (i.val + j.val)).det ∧
      (∏ i : Fin 3,
          Polynomial.eval (MvPolynomial.X i)
            (Polynomial.derivative
              (∏ j : Fin 3,
                (Polynomial.X -
                  Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin 3) (ZMod 4)))))) =
        (-1 : MvPolynomial (Fin 3) (ZMod 4)) ^ (3 * (3 - 1) / 2) *
          altVandermondePoly (ZMod 4) 3 ^ 2 ∧
      (∃ P Q : MvPolynomial (Fin 4) ℤ, univDiscrimPoly 4 = P ^ 2 - 4 * Q) :=
  ⟨(univDiscrimPoly_spec_and_hankel (ZMod 2) 3).right.left,
    (univDiscrimPoly_spec_and_hankel (ZMod 4) 4).right.left.trans
      (univDiscrimPoly_spec_and_hankel (ZMod 4) 4).right.right.left,
    (univDiscrimPoly_spec_and_hankel (ZMod 4) 3).right.right.right,
    univDiscrimPoly_stickelberger_mod_four 4⟩

/-- Characteristic-`3` (`ZMod 3`) cubic discriminant witness: `18 e_1 e_2 e_3` and `-27 e_3^2`
vanish, reducing `disc_3` to `e_1^2 e_2^2 - e_2^3 - e_1^3 e_3` (and `-p^3` on `Y^3 + p Y + q`). -/
example (e₁ e₂ e₃ p q : ZMod 3) :
    MvPolynomial.eval (![e₁, e₂, e₃] : Fin 3 → ZMod 3)
        (MvPolynomial.map (Int.castRingHom (ZMod 3)) (univDiscrimPoly 3)) =
      e₁ ^ 2 * e₂ ^ 2 - e₂ ^ 3 - e₁ ^ 3 * e₃ ∧
    MvPolynomial.eval (![0, p, -q] : Fin 3 → ZMod 3)
        (MvPolynomial.map (Int.castRingHom (ZMod 3)) (univDiscrimPoly 3)) = -p ^ 3 := by
  have h4 : (4 : ZMod 3) = 1 := rfl
  have h18 : (18 : ZMod 3) = 0 := rfl
  have h27 : (27 : ZMod 3) = 0 := rfl
  constructor
  · rw [univDiscrimPoly_zero_one_two_three.right.right.right]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.map_X,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : (![e₁, e₂, e₃] : Fin 3 → ZMod 3) 2 = e₃ := rfl
    rw [h2, h4, h18, h27]
    ring
  · rw [univDiscrimPoly_zero_one_two_three.right.right.right]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.map_X,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : (![0, p, -q] : Fin 3 → ZMod 3) 2 = -q := rfl
    rw [h2, h4, h18, h27]
    ring

/-- Depressed cubic `Y^3 + p Y + q` (`e_1 = 0, e_2 = p, e_3 = -q`) has discriminant
`-4 p^3 - 27 q^2`, biquadratic `Y^4 + c` (`e_1 = e_2 = e_3 = 0, e_4 = c`) has discriminant
`256 c^3`, and Ferrari–Lagrange's resolvent satisfies all three conjuncts directly over `ZMod 4`
(and over `ℤ`). -/
example (p q c : ℤ) :
    MvPolynomial.eval (![0, p, -q] : Fin 3 → ℤ) (univDiscrimPoly 3) =
        -4 * p ^ 3 - 27 * q ^ 2 ∧
      MvPolynomial.eval (![0, 0, 0, c] : Fin 4 → ℤ) (univDiscrimPoly 4) = 256 * c ^ 3 ∧
      (∏ i : Fin 3, (Polynomial.X - Polynomial.C (ferrariResolventRoots (ZMod 4) i))) =
        Polynomial.X ^ 3 -
          Polynomial.C (MvPolynomial.esymm (Fin 4) (ZMod 4) 2) * Polynomial.X ^ 2 +
          Polynomial.C
            (MvPolynomial.esymm (Fin 4) (ZMod 4) 1 * MvPolynomial.esymm (Fin 4) (ZMod 4) 3 -
              4 * MvPolynomial.esymm (Fin 4) (ZMod 4) 4) * Polynomial.X -
          Polynomial.C
            (MvPolynomial.esymm (Fin 4) (ZMod 4) 1 ^ 2 * MvPolynomial.esymm (Fin 4) (ZMod 4) 4 -
              4 * MvPolynomial.esymm (Fin 4) (ZMod 4) 2 * MvPolynomial.esymm (Fin 4) (ZMod 4) 4 +
              MvPolynomial.esymm (Fin 4) (ZMod 4) 3 ^ 2) ∧
      (ferrariResolventRoots (ZMod 4) 0 - ferrariResolventRoots (ZMod 4) 1) *
          (ferrariResolventRoots (ZMod 4) 0 - ferrariResolventRoots (ZMod 4) 2) *
          (ferrariResolventRoots (ZMod 4) 1 - ferrariResolventRoots (ZMod 4) 2) =
        altVandermondePoly (ZMod 4) 4 ∧
      MvPolynomial.aeval (ferrariResolventCoeffs (ZMod 4))
          (MvPolynomial.map (Int.castRingHom (ZMod 4)) (univDiscrimPoly 3)) =
        MvPolynomial.map (Int.castRingHom (ZMod 4)) (univDiscrimPoly 4) := by
  refine ⟨?_, ?_, (ferrari_lagrange_quartic_resolvent (ZMod 4)).left,
    (ferrari_lagrange_quartic_resolvent (ZMod 4)).right.left,
    (ferrari_lagrange_quartic_resolvent (ZMod 4)).right.right⟩
  · rw [univDiscrimPoly_zero_one_two_three.right.right.right]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : (![0, p, -q] : Fin 3 → ℤ) 2 = -q := rfl
    rw [h2]
    ring
  · rw [univDiscrimPoly_four]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : (![0, 0, 0, c] : Fin 4 → ℤ) 2 = 0 := rfl
    have h3 : (![0, 0, 0, c] : Fin 4 → ℤ) 3 = c := rfl
    rw [h2, h3]
    ring

/-! ### 4. Standard-Axiom Verification (`#print axioms`) on All 10 Public Theorems -/

/--
info: 'Cslib.Algebra.SymmetricAndDiscriminant.gauss_symm_weightedDegree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gauss_symm_weightedDegree_eq

/--
info: 'Cslib.Algebra.SymmetricAndDiscriminant.girard_newton_identities' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms girard_newton_identities

/--
info: 'Cslib.Algebra.SymmetricAndDiscriminant.brioschi_and_trudi_det_identities' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms brioschi_and_trudi_det_identities

/--
info: 'Cslib.Algebra.SymmetricAndDiscriminant.cauchy_altMvPoly_iff_of_two_regular'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_altMvPoly_iff_of_two_regular

/--
info: 'Cslib.Algebra.SymmetricAndDiscriminant.cauchy_altMvPoly_all_iff_two_regular_and_charTwo'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_altMvPoly_all_iff_two_regular_and_charTwo

/--
info: 'Cslib.Algebra.SymmetricAndDiscriminant.univDiscrimPoly_spec_and_hankel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms univDiscrimPoly_spec_and_hankel

/--
info: 'Cslib.Algebra.SymmetricAndDiscriminant.univDiscrimPoly_stickelberger_mod_four'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms univDiscrimPoly_stickelberger_mod_four

/--
info: 'Cslib.Algebra.SymmetricAndDiscriminant.univDiscrimPoly_zero_one_two_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms univDiscrimPoly_zero_one_two_three

/--
info: 'Cslib.Algebra.SymmetricAndDiscriminant.univDiscrimPoly_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms univDiscrimPoly_four

/--
info: 'Cslib.Algebra.SymmetricAndDiscriminant.ferrari_lagrange_quartic_resolvent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ferrari_lagrange_quartic_resolvent

end CslibFrontierTests.Foundations.Algebra.SymmetricPolynomialsNewtonGirardAndDiscriminant
