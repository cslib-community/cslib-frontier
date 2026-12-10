/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.LindstromGesselViennotAndJacobiTrudi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Client Tests for `LindstromGesselViennotAndJacobiTrudi`

Verifies:
* strictly zero `Real` dependency (`assert_not_exists Real`);
* concrete non-vacuous witnesses over `ℤ`, `ZMod 2`, and `ZMod 4` covering the DAG resolvent,
  characteristic-free LGV determinant, duplicate-endpoint vanishing, alternating `e`/`h`
  convolution, conjugate partition duality, First & Second Jacobi–Trudi, single-row/column Schur
  identities, Cauchy bialternant, `S_n`-symmetry, exact vanishing criterion, Weyl `GL_n` dimension,
  Gessel–Viennot binomial minor total nonnegativity, Catalan Hankel determinants (on Mathlib
  `catalan`), and MacMahon's `a × b × c` plane-partition box formula (`PP(2,2,2) = 20`,
  `PP(3,3,3) = 980`);
* `#guard_msgs` standard-axiom verification on all 28 public declarations.
-/

set_option linter.privateModule false

assert_not_exists Real

namespace CslibFrontierTests.Foundations.Combinatorics.LindstromGesselViennotAndJacobiTrudi

open Cslib.Combinatorics.LGV
open scoped BigOperators

/-! ### 1. DAG Resolvent & Characteristic-Free LGV over `ℤ`, `ZMod 2`, `ZMod 4` -/

/-- Upper-triangular 4-vertex DAG with non-trivial weights over `ZMod 4`. -/
private def testDagW : Fin 4 → Fin 4 → ZMod 4 := fun i j =>
  if i.val < j.val then ((i.val + j.val : ℕ) : ZMod 4) else 0

example :
    Matrix.of testDagW ^ 4 = 0 ∧
    (1 - Matrix.of testDagW) * Matrix.of (dagPathWeightSum testDagW) = 1 := by
  have h := dagPathWeightSum_eq_geom_sum_and_mul_inv testDagW (fun i j hij => by
    simp [testDagW, not_lt.mpr hij])
  exact ⟨h.left, h.right.right⟩

example :
    Matrix.det (Matrix.of fun i j : Fin 2 =>
        dagPathWeightSum testDagW (![0, 1] i) (![2, 3] j)) =
      ∑ σ : Equiv.Perm (Fin 2), Equiv.Perm.sign σ •
        ∑ P ∈ nonIntersectingPathTuples 4 ![0, 1] (![2, 3] ∘ σ),
          ∏ i : Fin 2, dagPathWeight testDagW (P i) :=
  det_dagPathWeightSum_eq_sum_nonIntersecting testDagW ![0, 1] ![2, 3]

example :
    nonIntersectingPathTuples 4 (![0, 0] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) = ∅ := by
  refine nonIntersectingPathTuples_eq_empty_of_not_injective 4 _ _ (Or.inl ?_)
  intro hinj
  have h : (0 : Fin 2) = 1 := hinj rfl
  exact absurd h (by decide)

/-- Non-trivial planar/compatible 4-vertex DAG over `ZMod 4` (`0 → 2`, `1 → 3`, `det = 1`). -/
private def compatDagW : Fin 4 → Fin 4 → ZMod 4 := fun i j =>
  if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 1 else 0

example :
    Matrix.det (Matrix.of fun i j : Fin 2 =>
        dagPathWeightSum compatDagW (![0, 1] i) (![2, 3] j)) =
      ∑ P ∈ nonIntersectingPathTuples 4 ![0, 1] ![2, 3],
        ∏ i : Fin 2, dagPathWeight compatDagW (P i) :=
  det_dagPathWeightSum_eq_nonIntersecting_of_compatible compatDagW ![0, 1] ![2, 3] (by decide)

/-! ### 2. Symmetric Polynomials, Conjugate Partitions, Jacobi–Trudi, Cauchy, & Weyl -/

example :
    ∑ r ∈ Finset.range 4,
      (-1 : MvPolynomial (Fin 2) (ZMod 4)) ^ r *
        MvPolynomial.esymm (Fin 2) (ZMod 4) r * MvPolynomial.hsymm (Fin 2) (ZMod 4) (3 - r) = 0 :=
  sum_alt_esymm_mul_hsymm (ZMod 4) 2 (by decide : 1 ≤ 3)

private def hookPart : Fin 2 → ℕ := ![2, 1]

private theorem antitone_hookPart : Antitone hookPart := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [hookPart]

example :
    conjPartition hookPart 2 = ![2, 1] ∧
    Antitone (conjPartition hookPart 2) :=
  ⟨by funext j; fin_cases j <;> decide, antitone_conjPartition hookPart 2⟩

example :
    schurPoly ℤ 3 antitone_hookPart =
      Matrix.det (Matrix.of fun i j : Fin 2 =>
        if i.val ≤ hookPart i + j.val then
          MvPolynomial.hsymm (Fin 3) ℤ (hookPart i + j.val - i.val) else 0) ∧
    schurPoly (ZMod 2) 3 antitone_hookPart =
      Matrix.det (Matrix.of fun i j : Fin 2 =>
        let lam' := conjPartition hookPart 2
        if i.val ≤ lam' i + j.val then
          MvPolynomial.esymm (Fin 3) (ZMod 2) (lam' i + j.val - i.val) else 0) :=
  ⟨schurPoly_eq_det_hsymm ℤ 3 antitone_hookPart,
   schurPoly_eq_det_esymm (ZMod 2) 3 antitone_hookPart (fun i => by
     fin_cases i <;> decide)⟩

example :
    schurPoly (ZMod 2) 3 (fun (_ _ : Fin 1) _ => le_rfl : Antitone fun _ : Fin 1 => 2) =
      MvPolynomial.hsymm (Fin 3) (ZMod 2) 2 ∧
    schurPoly (ZMod 2) 3 (fun (_ _ : Fin 2) _ => le_rfl : Antitone fun _ : Fin 2 => 1) =
      MvPolynomial.esymm (Fin 3) (ZMod 2) 2 :=
  schurPoly_singleRow_and_singleCol (ZMod 2) 3 2

example :
    schurPoly (ZMod 2) 1 antitone_hookPart = 0 ∧
    schurPoly (ZMod 2) 2 antitone_hookPart ≠ 0 := by
  constructor
  · exact (schurPoly_eq_zero_iff (ZMod 2) antitone_hookPart).mpr
      ⟨1, le_rfl, by decide⟩
  · rw [ne_eq, schurPoly_eq_zero_iff (ZMod 2) antitone_hookPart]
    rintro ⟨i, hi, _⟩
    fin_cases i <;> simp at hi

private def hook3 : Fin 3 → ℕ := ![2, 1, 0]

private theorem antitone_hook3 : Antitone hook3 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [hook3]

/-- Weyl `GL_3` dimension formula for `λ = (2, 1, 0)`: `|SSYT((2,1,0), 3)| = 8`. -/
example : (ssytFinset antitone_hook3 3).card = 8 := by
  have h := card_ssytFinset_mul_prod_diff antitone_hook3
  have h1 : (∏ s : Fin 3, ∏ t ∈ Finset.Ioi s, (t.val - s.val)) = 2 := by decide
  have h2 : (∏ s : Fin 3, ∏ t ∈ Finset.Ioi s,
      ((hook3 s + (3 - 1 - s.val)) - (hook3 t + (3 - 1 - t.val)))) = 16 := by decide
  rw [h1, h2] at h
  omega

example (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial.rename σ (schurPoly (ZMod 4) 3 antitone_hook3) =
      schurPoly (ZMod 4) 3 antitone_hook3 :=
  rename_perm_schurPoly (ZMod 4) antitone_hook3 σ

example :
    Matrix.det (Matrix.of fun i j : Fin 3 =>
        (MvPolynomial.X i : MvPolynomial (Fin 3) (ZMod 2)) ^ (hook3 j + (3 - 1 - j.val))) =
      schurPoly (ZMod 2) 3 antitone_hook3 *
        Matrix.det (Matrix.of fun i j : Fin 3 =>
          (MvPolynomial.X i : MvPolynomial (Fin 3) (ZMod 2)) ^ (3 - 1 - j.val)) :=
  det_alternant_eq_schurPoly_mul_det_vandermonde (ZMod 2) antitone_hook3

/-! ### 3. Binomial TNN, Catalan Hankels, & MacMahon Plane Partitions -/

example :
    0 ≤ Matrix.det (Matrix.of fun i j : Fin 3 =>
      ((![2, 4, 5] i : ℕ).choose (![0, 1, 3] j : ℕ) : ℤ)) :=
  det_choose_nonneg
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all)
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all)

example :
    Matrix.det (Matrix.of fun i j : Fin 4 => (catalan (i.val + j.val) : ℤ)) = 1 ∧
    Matrix.det (Matrix.of fun i j : Fin 4 => (catalan (i.val + j.val + 1) : ZMod 4)) = 1 :=
  ⟨det_catalan_hankel ℤ 4, det_catalan_shifted_hankel (ZMod 4) 4⟩

/-- Exact MacMahon box counts `PP(2, 2, 2) = 20` and `PP(3, 3, 3) = 980`. -/
example :
    (planePartitions 2 2 2).card = 20 ∧
    (planePartitions 3 3 3).card = 980 := by
  have h2 := (card_planePartitions_macmahon 2 2 2).right.right.right
  have h3 := (card_planePartitions_macmahon 3 3 3).right.right.right
  have hc2 : (∏ i : Fin 2, ∏ j : Fin 2, ∏ m : Fin 2, (i.val + j.val + m.val + 2)) /
      (∏ i : Fin 2, ∏ j : Fin 2, ∏ m : Fin 2, (i.val + j.val + m.val + 1)) = 20 := by decide
  have hc3 : (∏ i : Fin 3, ∏ j : Fin 3, ∏ m : Fin 3, (i.val + j.val + m.val + 2)) /
      (∏ i : Fin 3, ∏ j : Fin 3, ∏ m : Fin 3, (i.val + j.val + m.val + 1)) = 980 := by decide
  exact ⟨h2.trans hc2, h3.trans hc3⟩

/-! ### 4. Standard-Axiom Audits (`100%` of Public Declarations) -/

/--
info: 'Cslib.Combinatorics.LGV.dagPaths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dagPaths

/-- info: 'Cslib.Combinatorics.LGV.dagPathWeight' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms dagPathWeight

/--
info: 'Cslib.Combinatorics.LGV.dagPathWeightSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dagPathWeightSum

/--
info: 'Cslib.Combinatorics.LGV.nonIntersectingPathTuples' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonIntersectingPathTuples

/--
info: 'Cslib.Combinatorics.LGV.dagPathWeightSum_eq_geom_sum_and_mul_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dagPathWeightSum_eq_geom_sum_and_mul_inv

/--
info: 'Cslib.Combinatorics.LGV.nonIntersectingPathTuples_eq_empty_of_not_injective' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonIntersectingPathTuples_eq_empty_of_not_injective

/--
info: 'Cslib.Combinatorics.LGV.det_dagPathWeightSum_eq_sum_nonIntersecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms det_dagPathWeightSum_eq_sum_nonIntersecting

/--
info: 'Cslib.Combinatorics.LGV.det_dagPathWeightSum_eq_nonIntersecting_of_compatible' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms det_dagPathWeightSum_eq_nonIntersecting_of_compatible

/--
info: 'Cslib.Combinatorics.LGV.sum_alt_esymm_mul_hsymm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_alt_esymm_mul_hsymm

/-- info: 'Cslib.Combinatorics.LGV.YoungCell' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms YoungCell

/--
info: 'Cslib.Combinatorics.LGV.ssytFinset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ssytFinset

/--
info: 'Cslib.Combinatorics.LGV.ssytWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ssytWeight

/--
info: 'Cslib.Combinatorics.LGV.schurPoly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms schurPoly

/--
info: 'Cslib.Combinatorics.LGV.conjPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms conjPartition

/--
info: 'Cslib.Combinatorics.LGV.antitone_conjPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms antitone_conjPartition

/--
info: 'Cslib.Combinatorics.LGV.lt_conjPartition_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lt_conjPartition_iff

/--
info: 'Cslib.Combinatorics.LGV.schurPoly_eq_det_hsymm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms schurPoly_eq_det_hsymm

/--
info: 'Cslib.Combinatorics.LGV.schurPoly_eq_det_esymm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms schurPoly_eq_det_esymm

/--
info: 'Cslib.Combinatorics.LGV.schurPoly_singleRow_and_singleCol' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms schurPoly_singleRow_and_singleCol

/--
info: 'Cslib.Combinatorics.LGV.det_alternant_eq_schurPoly_mul_det_vandermonde' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms det_alternant_eq_schurPoly_mul_det_vandermonde

/--
info: 'Cslib.Combinatorics.LGV.rename_perm_schurPoly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rename_perm_schurPoly

/--
info: 'Cslib.Combinatorics.LGV.schurPoly_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms schurPoly_eq_zero_iff

/--
info: 'Cslib.Combinatorics.LGV.card_ssytFinset_mul_prod_diff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_ssytFinset_mul_prod_diff

/--
info: 'Cslib.Combinatorics.LGV.det_choose_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms det_choose_nonneg

/--
info: 'Cslib.Combinatorics.LGV.det_catalan_hankel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms det_catalan_hankel

/--
info: 'Cslib.Combinatorics.LGV.det_catalan_shifted_hankel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms det_catalan_shifted_hankel

/--
info: 'Cslib.Combinatorics.LGV.planePartitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms planePartitions

/--
info: 'Cslib.Combinatorics.LGV.card_planePartitions_macmahon' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_planePartitions_macmahon

end CslibFrontierTests.Foundations.Combinatorics.LindstromGesselViennotAndJacobiTrudi
