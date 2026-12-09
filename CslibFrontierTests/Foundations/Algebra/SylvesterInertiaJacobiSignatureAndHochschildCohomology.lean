/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Algebra.SylvesterInertiaJacobiSignatureAndHochschildCohomology
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

/-!
# Checked Witnesses and Axiom Guards for `SylvesterInertiaJacobiSignatureAndHochschildCohomology`

Strict-module client (`plain import`, `0 import all`, `0 public decls`, `assert_not_exists Real`,
`assert_not_exists Complex`, `assert_not_exists CategoryTheory.Category`, `0 noncomputable`)
exercising every public theorem in `Cslib.Algebra.SylvesterInertiaAndHochschild` with
nontrivial, binder-free, full-conjunct witnesses (zero conjunct discarding) and `#guard_msgs`
standard-axiom audits on 100% of public theorems.
-/

assert_not_exists Real
assert_not_exists Complex
assert_not_exists CategoryTheory.Category

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Algebra.SylvesterInertiaAndHochschild

open Cslib.Algebra.SylvesterInertiaAndHochschild
open scoped BigOperators

private local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### 1. Lagrange diagonalization & Sylvester inertia uniqueness -/

example :
    let H : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]
    let H5 : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![0, 1; 1, 0]
    let R1 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 2, 4]
    let res := lagrangeCongrDiag (by norm_num : (2 : ℚ) ≠ 0) H
    let res5 := lagrangeCongrDiag (by decide : (2 : ZMod 5) ≠ 0) H5
    res.fst.val.transpose * H * res.fst.val = Matrix.diagonal res.snd ∧
    res5.fst.val.transpose * H5 * res5.fst.val = Matrix.diagonal res5.snd ∧
    diagInertiaTriple ![(2 : ℚ), -2] = diagInertiaTriple ![(2 : ℚ), -8] ∧
    ((let (p, q, z) := sylvesterInertia H; p + q + z = 2) ∧
      (∀ (P : Matrix.GeneralLinearGroup (Fin 2) ℚ) (d : Fin 2 → ℚ),
        P.val.transpose * H * P.val = Matrix.diagonal d →
        diagInertiaTriple d = sylvesterInertia H) ∧
      (∃! sig : ℕ × ℕ × ℕ,
        ∃ (P : Matrix.GeneralLinearGroup (Fin 2) ℚ) (d : Fin 2 → ℚ),
          P.val.transpose * H * P.val = Matrix.diagonal d ∧ diagInertiaTriple d = sig)) ∧
    sylvesterInertia H = (1, 1, 0) ∧
    ((let (p, q, z) := sylvesterInertia R1; p + q + z = 2) ∧
      (∀ (P : Matrix.GeneralLinearGroup (Fin 2) ℚ) (d : Fin 2 → ℚ),
        P.val.transpose * R1 * P.val = Matrix.diagonal d →
        diagInertiaTriple d = sylvesterInertia R1) ∧
      (∃! sig : ℕ × ℕ × ℕ,
        ∃ (P : Matrix.GeneralLinearGroup (Fin 2) ℚ) (d : Fin 2 → ℚ),
          P.val.transpose * R1 * P.val = Matrix.diagonal d ∧ diagInertiaTriple d = sig)) ∧
    sylvesterInertia R1 = (1, 0, 1) := by
  intro H H5 R1 res res5
  have hH : H.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hH5 : H5.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hR1 : R1.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  let Q₁ : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
    { val := !![1, 1; 1, -1]
      inv := !![(2 : ℚ)⁻¹, (2 : ℚ)⁻¹; (2 : ℚ)⁻¹, -(2 : ℚ)⁻¹]
      val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
      inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply] }
  let Q₂ : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
    { val := !![1, 2; 1, -2]
      inv := !![(2 : ℚ)⁻¹, (2 : ℚ)⁻¹; (4 : ℚ)⁻¹, -(4 : ℚ)⁻¹]
      val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
      inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply] }
  have hQ₁ : Q₁.val.transpose * H * Q₁.val = Matrix.diagonal ![(2 : ℚ), -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q₁, H, Matrix.mul_apply]
  have hQ₂ : Q₂.val.transpose * H * Q₂.val = Matrix.diagonal ![(2 : ℚ), -8] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q₂, H, Matrix.mul_apply]
  have hcongr := diagInertiaTriple_eq_of_congr hQ₁ hQ₂
  obtain ⟨hH_sum, hH_match, hH_uniq⟩ := sylvesterInertia_spec hH
  have hH_inert : sylvesterInertia H = (1, 1, 0) := by
    rw [← hH_match Q₁ ![(2 : ℚ), -2] hQ₁]
    decide
  let Q3 : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
    { val := !![1, -2; 0, 1]
      inv := !![1, 2; 0, 1]
      val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
      inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply] }
  have hQ3 : Q3.val.transpose * R1 * Q3.val = Matrix.diagonal ![(1 : ℚ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q3, R1, Matrix.mul_apply]
  obtain ⟨hR1_sum, hR1_match, hR1_uniq⟩ := sylvesterInertia_spec hR1
  have hR1_inert : sylvesterInertia R1 = (1, 0, 1) := by
    rw [← hR1_match Q3 ![(1 : ℚ), 0] hQ3]
    decide
  exact ⟨lagrangeCongrDiag_spec (by norm_num : (2 : ℚ) ≠ 0) hH,
    lagrangeCongrDiag_spec (by decide : (2 : ZMod 5) ≠ 0) hH5,
    hcongr, ⟨hH_sum, hH_match, hH_uniq⟩, hH_inert,
    ⟨hR1_sum, hR1_match, hR1_uniq⟩, hR1_inert⟩

/-! ### 2. Jacobi leading-minor diagonalization (`ℚ` & `ZMod 2`) & sign-change rule -/

example :
    let A : Matrix (Fin 3) (Fin 3) ℚ := !![1, 2, 0; 2, 1, 1; 0, 1, 2]
    let B : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 1, 0]
    let UA := jacobiUnitUpperDiag A
    let UB := jacobiUnitUpperDiag B
    (IsUnitUpperTri UA.val ∧
      UA.val.det = 1 ∧
      UA.val.transpose * A * UA.val = Matrix.diagonal (jacobiMinorRatio A) ∧
      ∀ (V : Matrix (Fin 3) (Fin 3) ℚ) (d : Fin 3 → ℚ),
        IsUnitUpperTri V → V.transpose * A * V = Matrix.diagonal d →
        V = UA.val ∧ d = jacobiMinorRatio A) ∧
    sylvesterInertia A = (2, 1, 0) ∧
    (IsUnitUpperTri UB.val ∧
      UB.val.det = 1 ∧
      UB.val.transpose * B * UB.val = Matrix.diagonal (jacobiMinorRatio B) ∧
      ∀ (V : Matrix (Fin 2) (Fin 2) (ZMod 2)) (d : Fin 2 → ZMod 2),
        IsUnitUpperTri V → V.transpose * B * V = Matrix.diagonal d →
        V = UB.val ∧ d = jacobiMinorRatio B) := by
  intro A B UA UB
  have hA : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hA0 : leadingMinor A 0 = 1 := by unfold leadingMinor; rw [Matrix.det_fin_one]; norm_num [A]
  have hA1 : leadingMinor A 1 = -3 := by unfold leadingMinor; rw [Matrix.det_fin_two]; norm_num [A]
  have hA2 : leadingMinor A 2 = -7 := by
    unfold leadingMinor; rw [Matrix.det_fin_three]; norm_num [A]
  have hAmin : ∀ k : Fin 3, leadingMinor A k ≠ 0 := by
    intro k
    fin_cases k
    · change leadingMinor A 0 ≠ 0; rw [hA0]; norm_num
    · change leadingMinor A 1 ≠ 0; rw [hA1]; norm_num
    · change leadingMinor A 2 ≠ 0; rw [hA2]; norm_num
  have hBmin : ∀ k : Fin 2, leadingMinor B k ≠ 0 := by
    intro k
    fin_cases k
    · unfold leadingMinor; rw [Matrix.det_fin_one]; decide
    · unfold leadingMinor; rw [Matrix.det_fin_two]; decide
  have hA_sig : sylvesterInertia A = (2, 1, 0) := by
    rw [jacobi_inertia_signChanges hA hAmin]
    have hc0 : leadingMinorChain A 0 = 1 := by simp [leadingMinorChain]
    have hc1 : leadingMinorChain A 1 = 1 := by simpa [leadingMinorChain] using hA0
    have hc2 : leadingMinorChain A 2 = -3 := by simpa [leadingMinorChain] using hA1
    have hc3 : leadingMinorChain A 3 = -7 := by simpa [leadingMinorChain] using hA2
    have hpres : jacobiSignPreservations A = 2 := by
      unfold jacobiSignPreservations
      have hfilt : (Finset.univ.filter fun k : Fin 3 =>
          0 < leadingMinorChain A k.castSucc * leadingMinorChain A k.succ) = {0, 2} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        fin_cases k
        · change (0 < leadingMinorChain A 0 * leadingMinorChain A 1) ↔
            (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))
          rw [hc0, hc1]; norm_num
        · change (0 < leadingMinorChain A 1 * leadingMinorChain A 2) ↔
            (1 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))
          rw [hc1, hc2]; norm_num
        · change (0 < leadingMinorChain A 2 * leadingMinorChain A 3) ↔
            (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))
          rw [hc2, hc3]; norm_num
      rw [hfilt]; decide
    have hchg : jacobiSignChanges A = 1 := by
      unfold jacobiSignChanges
      have hfilt : (Finset.univ.filter fun k : Fin 3 =>
          leadingMinorChain A k.castSucc * leadingMinorChain A k.succ < 0) = {1} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        fin_cases k
        · change (leadingMinorChain A 0 * leadingMinorChain A 1 < 0) ↔
            (0 : Fin 3) ∈ ({1} : Finset (Fin 3))
          rw [hc0, hc1]; norm_num
        · change (leadingMinorChain A 1 * leadingMinorChain A 2 < 0) ↔
            (1 : Fin 3) ∈ ({1} : Finset (Fin 3))
          rw [hc1, hc2]; norm_num
        · change (leadingMinorChain A 2 * leadingMinorChain A 3 < 0) ↔
            (2 : Fin 3) ∈ ({1} : Finset (Fin 3))
          rw [hc2, hc3]; norm_num
      rw [hfilt]; decide
    rw [hpres, hchg]
  exact ⟨jacobi_leadingMinor_diagonalization hA hAmin, hA_sig,
    jacobi_leadingMinor_diagonalization hB hBmin⟩

/-! ### 3. Diagonal-shift expansion (`ZMod 6`), Sylvester PD (`A_3`), & PSD + sharpness -/

example :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 6) := !![1, 2; 3, 4]
    let w : Fin 2 → ZMod 6 := ![5, 2]
    let A3 : Matrix (Fin 3) (Fin 3) ℚ := !![2, -1, 0; -1, 2, -1; 0, -1, 2]
    let R1 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 2, 4]
    (M + Matrix.diagonal w).det =
      ∑ S : Finset (Fin 2),
        (∏ i ∈ Finset.univ.filter (fun i : Fin 2 => i ∉ S), w i) * principalMinor M S ∧
    ((∀ x : Fin 3 → ℚ, x ≠ 0 → 0 < dotProduct x (A3.mulVec x)) ∧
      (∀ k : Fin 3, 0 < leadingMinor A3 k) ∧
      (∀ S : Finset (Fin 3), 0 < principalMinor A3 S) ∧
      sylvesterInertia A3 = (3, 0, 0)) ∧
    ((∀ x : Fin 2 → ℚ, 0 ≤ dotProduct x (R1.mulVec x)) ∧
      (∀ S : Finset (Fin 2), 0 ≤ principalMinor R1 S) ∧
      (let (_, q, _) := sylvesterInertia R1; q = 0)) ∧
    ((let (p, q, z) := sylvesterInertia R1; p + q + z = 2) ∧
      (∀ (P : Matrix.GeneralLinearGroup (Fin 2) ℚ) (d : Fin 2 → ℚ),
        P.val.transpose * R1 * P.val = Matrix.diagonal d →
        diagInertiaTriple d = sylvesterInertia R1) ∧
      (∃! sig : ℕ × ℕ × ℕ,
        ∃ (P : Matrix.GeneralLinearGroup (Fin 2) ℚ) (d : Fin 2 → ℚ),
          P.val.transpose * R1 * P.val = Matrix.diagonal d ∧ diagInertiaTriple d = sig)) ∧
    ((let C₂ : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 0, -1];
      C₂.IsSymm ∧ (∀ k : Fin 2, 0 ≤ leadingMinor C₂ k) ∧
        dotProduct ![(0 : ℚ), 1] (C₂.mulVec ![0, 1]) < 0 ∧ principalMinor C₂ {1} < 0) ∧
     (let C₃ : Matrix (Fin 3) (Fin 3) ℚ := !![1, 1, 0; 1, 1, 0; 0, 0, -1];
      C₃.IsSymm ∧ 0 < leadingMinor C₃ 0 ∧ (∀ k : Fin 3, 0 ≤ leadingMinor C₃ k) ∧
        dotProduct ![(0 : ℚ), 0, 1] (C₃.mulVec ![0, 0, 1]) < 0 ∧ principalMinor C₃ {2} < 0)) := by
  intro M w A3 R1
  have hA3 : A3.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hR1 : R1.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hA3_lead : ∀ k : Fin 3, 0 < leadingMinor A3 k := by
    intro k
    fin_cases k
    · unfold leadingMinor; rw [Matrix.det_fin_one]; norm_num [A3]
    · unfold leadingMinor; rw [Matrix.det_fin_two]; norm_num [A3]
    · unfold leadingMinor; rw [Matrix.det_fin_three]; norm_num [A3]
  obtain ⟨hPD_lead, hPD_princ, hPD_inert⟩ := sylvester_posDef_iff_leadingMinor hA3
  have hA3_PD : ∀ x : Fin 3 → ℚ, x ≠ 0 → 0 < dotProduct x (A3.mulVec x) := hPD_lead.mpr hA3_lead
  have hA3_princ : ∀ S : Finset (Fin 3), 0 < principalMinor A3 S := hPD_princ.mp hA3_PD
  have hA3_inert : sylvesterInertia A3 = (3, 0, 0) := hPD_inert.mp hA3_PD
  obtain ⟨hPSD_princ, hPSD_inert⟩ := sylvester_posSemidef_iff_principalMinor hR1
  obtain ⟨hR1_sum, hR1_match, hR1_uniq⟩ := sylvesterInertia_spec hR1
  have hR1_q0 : let (_, q, _) := sylvesterInertia R1; q = 0 := by
    let Q1 : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
      { val := !![1, -2; 0, 1]
        inv := !![1, 2; 0, 1]
        val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
        inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply] }
    have hQ1 : Q1.val.transpose * R1 * Q1.val = Matrix.diagonal ![(1 : ℚ), 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q1, R1, Matrix.mul_apply]
    have hR1_in : sylvesterInertia R1 = (1, 0, 1) := by
      rw [← hR1_match Q1 ![(1 : ℚ), 0] hQ1]
      decide
    rw [hR1_in]
  have hR1_PSD : ∀ x : Fin 2 → ℚ, 0 ≤ dotProduct x (R1.mulVec x) := hPSD_inert.mpr hR1_q0
  have hR1_princ : ∀ S : Finset (Fin 2), 0 ≤ principalMinor R1 S := hPSD_princ.mp hR1_PSD
  exact ⟨det_add_diagonal_eq_sum_principalMinor M w,
    ⟨hA3_PD, hA3_lead, hA3_princ, hA3_inert⟩,
    ⟨hR1_PSD, hR1_princ, hR1_q0⟩,
    ⟨hR1_sum, hR1_match, hR1_uniq⟩,
    sylvester_posSemidef_leadingMinor_sharpness ℚ⟩

/-! ### 4. Hochschild cochains, `Derivation` bridge, extensions, & Gerstenhaber deformations -/

example :
    let f := dualNumberDeformCocycle ℚ
    let d := dualNumberOuterDeriv ℚ
    (DualNumber.eps ∈ hochZeroSubmodule ℚ (DualNumber ℚ) (DualNumber ℚ) ↔
      DualNumber.eps ∈ Subalgebra.center ℚ (DualNumber ℚ)) ∧
    (d.toLinearMap (algebraMap ℚ (DualNumber ℚ) 3) = 0) ∧
    (hochDeriv1EquivDerivation ℚ (DualNumber ℚ) (DualNumber ℚ) d DualNumber.eps =
      DualNumber.eps) ∧
    (hochInnerDeriv ℚ (DualNumber ℚ) (DualNumber ℚ) DualNumber.eps = 0 ↔
      DualNumber.eps ∈ hochZeroSubmodule ℚ (DualNumber ℚ) (DualNumber ℚ)) ∧
    (hochDiff2 (hochCoboundary2Bilin d.toLinearMap) DualNumber.eps 1 DualNumber.eps = 0) ∧
    (∀ g : DualNumber ℚ →ₗ[ℚ] DualNumber ℚ,
      (∀ a b : DualNumber ℚ, f.toBilin a b = hochCoboundary2 g a b) → g 1 = 0) ∧
    Equivalence (IsHochCohomologous2 (R := ℚ) (A := DualNumber ℚ) (M := DualNumber ℚ)) ∧
    (∃ (fn : HochTwoCocycle ℚ (DualNumber ℚ) (DualNumber ℚ))
      (gn : DualNumber ℚ →ₗ[ℚ] DualNumber ℚ),
      ∀ a b : DualNumber ℚ, a * b = fn.toBilin a b + hochCoboundary2 gn a b) ∧
    ((∀ m n : DualNumber ℚ, sqZeroIncl f m * sqZeroIncl f n = 0) ∧
      (∀ x : SquareZeroAlgExt f, sqZeroProj f x = 0 ↔ ∃ m : DualNumber ℚ, sqZeroIncl f m = x)) ∧
    ((∀ Φ : SquareZeroAlgExt f →ₐ[ℚ] SquareZeroAlgExt (0 : HochTwoCocycle ℚ (DualNumber ℚ)
        (DualNumber ℚ)),
        (∀ m : DualNumber ℚ, Φ (sqZeroIncl f m) = sqZeroIncl 0 m) →
        (∀ x : SquareZeroAlgExt f, sqZeroProj 0 (Φ x) = sqZeroProj f x) →
        Function.Bijective Φ) ∧
      (IsSqZeroExtEquiv f 0 ↔ IsHochCohomologous2 f 0)) ∧
    ((∃ s : DualNumber ℚ →ₐ[ℚ] SquareZeroAlgExt f,
        ∀ a : DualNumber ℚ, sqZeroProj f (s a) = a) ↔ IsHochCoboundary2 f) ∧
    ((∀ x y z : DualNumber ℚ × DualNumber ℚ,
        gerstenhaberStar f.toBilin (gerstenhaberStar f.toBilin x y) z =
          gerstenhaberStar f.toBilin x (gerstenhaberStar f.toBilin y z)) ∧
      (∀ x : DualNumber ℚ × DualNumber ℚ,
        gerstenhaberStar f.toBilin (1, 0) x = x ∧
          gerstenhaberStar f.toBilin x (1, 0) = x)) ∧
    ((∃ g : DualNumber ℚ →ₗ[ℚ] DualNumber ℚ, g 1 = 0 ∧
        ∀ x y : DualNumber ℚ × DualNumber ℚ,
          let y₁ := gerstenhaberStar f.toBilin x y
          (y₁.fst, y₁.snd + g y₁.fst) =
            gerstenhaberStar (0 : HochTwoCocycle ℚ (DualNumber ℚ) (DualNumber ℚ)).toBilin
              (x.fst, x.snd + g x.fst) (y.fst, y.snd + g y.fst)) ↔
      IsHochCohomologous2 f 0) ∧
    (∀ x y : DualNumber ℚ × DualNumber ℚ,
      let y₀ := gerstenhaberStar (R := ℚ) 0 x y
      (y₀.fst, y₀.snd + d.toLinearMap y₀.fst) =
        gerstenhaberStar (R := ℚ) 0 (x.fst, x.snd + d.toLinearMap x.fst)
          (y.fst, y.snd + d.toLinearMap y.fst)) := by
  intro f d
  let mulBilin : DualNumber ℚ →ₗ[ℚ] DualNumber ℚ →ₗ[ℚ] DualNumber ℚ :=
    LinearMap.mul ℚ (DualNumber ℚ)
  have hmul_coc : ∀ a b c : DualNumber ℚ, hochDiff2 mulBilin a b c = 0 := by
    intro a b c
    change a * (b * c) - (a * b) * c + a * (b * c) - (a * b) * c = 0
    ring
  have hnorm : ∃ (fn : HochTwoCocycle ℚ (DualNumber ℚ) (DualNumber ℚ))
      (gn : DualNumber ℚ →ₗ[ℚ] DualNumber ℚ),
      ∀ a b : DualNumber ℚ, a * b = fn.toBilin a b + hochCoboundary2 gn a b :=
    hochschild_twoCocycle_normalization mulBilin hmul_coc
  have hAssoc : (∀ x y z : DualNumber ℚ × DualNumber ℚ,
        gerstenhaberStar f.toBilin (gerstenhaberStar f.toBilin x y) z =
          gerstenhaberStar f.toBilin x (gerstenhaberStar f.toBilin y z)) ∧
      (∀ x : DualNumber ℚ × DualNumber ℚ,
        gerstenhaberStar f.toBilin (1, 0) x = x ∧
          gerstenhaberStar f.toBilin x (1, 0) = x) :=
    (gerstenhaberStar_assoc_unit_iff f.toBilin).mpr
      ⟨f.cocycle', fun a => ⟨f.norm_left' a, f.norm_right' a⟩⟩
  have hAuto : ∀ x y : DualNumber ℚ × DualNumber ℚ,
      let y₀ := gerstenhaberStar (R := ℚ) 0 x y
      (y₀.fst, y₀.snd + d.toLinearMap y₀.fst) =
        gerstenhaberStar (R := ℚ) 0 (x.fst, x.snd + d.toLinearMap x.fst)
          (y.fst, y.snd + d.toLinearMap y.fst) :=
    (gerstenhaberStar_infinitesimalAut_iff d.toLinearMap).mpr fun a b => d.map_mul' a b
  exact ⟨hochZeroSubmodule_self_iff_mem_center DualNumber.eps,
    d.map_algebraMap 3,
    by rw [hochDeriv1EquivDerivation_apply, dualNumberOuterDeriv_apply]; rfl,
    hochInnerDeriv_eq_zero_iff DualNumber.eps,
    hochDiff2_coboundary2 d.toLinearMap DualNumber.eps 1 DualNumber.eps,
    hochCoboundary2_map_one f,
    isHochCohomologous2_equivalence ℚ (DualNumber ℚ) (DualNumber ℚ),
    hnorm,
    sqZeroAlgExt_exact_and_square_zero f,
    sqZeroAlgExt_equiv_iff_cohomologous f 0,
    sqZeroAlgExt_split_iff_coboundary f,
    hAssoc,
    gerstenhaberStar_gaugeEquiv_iff f 0,
    hAuto⟩

/-! ### 5. Separability rigidity (`M_2(ZMod 6)`, `(ZMod 5)[S_3]`) vs non-separable sharpness -/

example :
    (∀ X : Matrix (Fin 2) (Fin 2) (ZMod 6),
      X ∈ hochZeroSubmodule (ZMod 6) (Matrix (Fin 2) (Fin 2) (ZMod 6))
          (Matrix (Fin 2) (Fin 2) (ZMod 6)) ↔
        ∃ r : ZMod 6, X = algebraMap (ZMod 6) (Matrix (Fin 2) (Fin 2) (ZMod 6)) r) ∧
    (HH1Vanishes (ZMod 6) (Matrix (Fin 2) (Fin 2) (ZMod 6)) (Matrix (Fin 2) (Fin 2) (ZMod 6)) ∧
      HH2Vanishes (ZMod 6) (Matrix (Fin 2) (Fin 2) (ZMod 6)) (Matrix (Fin 2) (Fin 2) (ZMod 6))) ∧
    (∃ C : SeparabilityCasimir (ZMod 5) (MonoidAlgebra (ZMod 5) (Equiv.Perm (Fin 3)))
        (Equiv.Perm (Fin 3)),
      ∀ g : Equiv.Perm (Fin 3),
        C.left g = (1 : ZMod 5) • MonoidAlgebra.single g 1 ∧
          C.right g = MonoidAlgebra.single g⁻¹ 1) ∧
    (HH1Vanishes (ZMod 5) (MonoidAlgebra (ZMod 5) (Equiv.Perm (Fin 3)))
        (MonoidAlgebra (ZMod 5) (Equiv.Perm (Fin 3))) ∧
      HH2Vanishes (ZMod 5) (MonoidAlgebra (ZMod 5) (Equiv.Perm (Fin 3)))
        (MonoidAlgebra (ZMod 5) (Equiv.Perm (Fin 3)))) ∧
    (¬ IsHochInnerDeriv1 (dualNumberOuterDeriv ℤ) ∧
      ¬ HH1Vanishes ℤ (DualNumber ℤ) (DualNumber ℤ) ∧
      ¬ IsHochCoboundary2 (dualNumberDeformCocycle ℤ) ∧
      ¬ (∃ s : DualNumber ℤ →ₐ[ℤ] SquareZeroAlgExt (dualNumberDeformCocycle ℤ),
          ∀ a : DualNumber ℤ, sqZeroProj (dualNumberDeformCocycle ℤ) (s a) = a) ∧
      ¬ HH2Vanishes ℤ (DualNumber ℤ) (DualNumber ℤ) ∧
      (∀ (ι : Type) [Fintype ι], IsEmpty (SeparabilityCasimir ℤ (DualNumber ℤ) ι))) ∧
    (¬ IsHochInnerDeriv1 (dualNumberOuterDeriv (ZMod 2)) ∧
      ¬ HH1Vanishes (ZMod 2) (DualNumber (ZMod 2)) (DualNumber (ZMod 2)) ∧
      ¬ IsHochCoboundary2 (dualNumberDeformCocycle (ZMod 2)) ∧
      ¬ (∃ s : DualNumber (ZMod 2) →ₐ[ZMod 2] SquareZeroAlgExt (dualNumberDeformCocycle (ZMod 2)),
          ∀ a : DualNumber (ZMod 2), sqZeroProj (dualNumberDeformCocycle (ZMod 2)) (s a) = a) ∧
      ¬ HH2Vanishes (ZMod 2) (DualNumber (ZMod 2)) (DualNumber (ZMod 2)) ∧
      (∀ (ι : Type) [Fintype ι],
        IsEmpty (SeparabilityCasimir (ZMod 2) (DualNumber (ZMod 2)) ι))) ∧
    (¬ HH1Vanishes (ZMod 2) (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 2)))
        (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 2))) ∧
      ¬ HH2Vanishes (ZMod 2) (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 2)))
        (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 2)))) := by
  have hS3_unit : IsUnit (Fintype.card (Equiv.Perm (Fin 3)) : ZMod 5) := by
    have hcard : (Fintype.card (Equiv.Perm (Fin 3)) : ZMod 5) = 1 := by decide
    rw [hcard]
    exact isUnit_one
  have hS3_cas := monoidAlgebra_separabilityCasimir_exists (R := ZMod 5) (G := Equiv.Perm (Fin 3))
    (1 : ZMod 5) (by decide)
  exact ⟨matrix_hochZeroSubmodule_eq_scalars (ZMod 6) 1,
    matrix_hochschild_vanishing (ZMod 6) 1 (Matrix (Fin 2) (Fin 2) (ZMod 6)),
    hS3_cas,
    monoidAlgebra_hochschild_vanishing (R := ZMod 5) (G := Equiv.Perm (Fin 3))
      (M := MonoidAlgebra (ZMod 5) (Equiv.Perm (Fin 3))) hS3_unit,
    dualNumber_hochschild_nonvanishing.{0, 0} ℤ,
    dualNumber_hochschild_nonvanishing.{0, 0} (ZMod 2),
    modTwoGroupAlg_hochschild_nonvanishing⟩

/-! ### 6. Direct witness of `separable_hh1_and_hh2_vanish` on `matrixSeparabilityCasimir` -/

example :
    (matrixSeparabilityCasimir (ZMod 6) 1).left 0 = Matrix.single 0 0 1 ∧
    (matrixSeparabilityCasimir (ZMod 6) 1).right 1 = Matrix.single 0 1 1 ∧
    (HH1Vanishes (ZMod 6) (Matrix (Fin 2) (Fin 2) (ZMod 6)) (Matrix (Fin 2) (Fin 2) (ZMod 6)) ∧
      HH2Vanishes (ZMod 6) (Matrix (Fin 2) (Fin 2) (ZMod 6)) (Matrix (Fin 2) (Fin 2) (ZMod 6))) :=
  ⟨matrixSeparabilityCasimir_left (ZMod 6) 1 0,
    matrixSeparabilityCasimir_right (ZMod 6) 1 1,
    separable_hh1_and_hh2_vanish (matrixSeparabilityCasimir (ZMod 6) 1)⟩

/-! ### 7. Axiom audit on 100% of public theorems -/

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.lagrangeCongrDiag_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lagrangeCongrDiag_spec

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.diagInertiaTriple_eq_of_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms diagInertiaTriple_eq_of_congr

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.sylvesterInertia_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sylvesterInertia_spec

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.jacobi_leadingMinor_diagonalization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jacobi_leadingMinor_diagonalization

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.jacobi_inertia_signChanges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jacobi_inertia_signChanges

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.det_add_diagonal_eq_sum_principalMinor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms det_add_diagonal_eq_sum_principalMinor

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.sylvester_posDef_iff_leadingMinor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sylvester_posDef_iff_leadingMinor

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.sylvester_posSemidef_iff_principalMinor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sylvester_posSemidef_iff_principalMinor

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.sylvester_posSemidef_leadingMinor_sharpness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sylvester_posSemidef_leadingMinor_sharpness

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.hochZeroSubmodule_self_iff_mem_center' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hochZeroSubmodule_self_iff_mem_center

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.HochDeriv1.zero_toLinearMap' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HochDeriv1.zero_toLinearMap

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.HochDeriv1.add_toLinearMap' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HochDeriv1.add_toLinearMap

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.HochDeriv1.neg_toLinearMap' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HochDeriv1.neg_toLinearMap

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.HochDeriv1.sub_toLinearMap' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HochDeriv1.sub_toLinearMap

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.HochDeriv1.smul_toLinearMap' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HochDeriv1.smul_toLinearMap

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.HochDeriv1.map_algebraMap' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HochDeriv1.map_algebraMap

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.hochDeriv1EquivDerivation_apply' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hochDeriv1EquivDerivation_apply

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.hochDeriv1EquivDerivation_symm_apply' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hochDeriv1EquivDerivation_symm_apply

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.hochInnerDeriv_apply' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hochInnerDeriv_apply

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.hochInnerDeriv_eq_zero_iff' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hochInnerDeriv_eq_zero_iff

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.hochCoboundary2Bilin_apply' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hochCoboundary2Bilin_apply

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.hochDiff2_coboundary2' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hochDiff2_coboundary2

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.HochTwoCocycle.zero_toBilin' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HochTwoCocycle.zero_toBilin

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.HochTwoCocycle.add_toBilin' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HochTwoCocycle.add_toBilin

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.HochTwoCocycle.neg_toBilin' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HochTwoCocycle.neg_toBilin

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.HochTwoCocycle.sub_toBilin' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HochTwoCocycle.sub_toBilin

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.HochTwoCocycle.smul_toBilin' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HochTwoCocycle.smul_toBilin

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.hochCoboundary2_map_one' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hochCoboundary2_map_one

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.isHochCohomologous2_equivalence' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isHochCohomologous2_equivalence

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.hochschild_twoCocycle_normalization' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hochschild_twoCocycle_normalization

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.SquareZeroAlgExt.one_eq' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SquareZeroAlgExt.one_eq

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.SquareZeroAlgExt.add_eq' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SquareZeroAlgExt.add_eq

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.SquareZeroAlgExt.mul_eq' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SquareZeroAlgExt.mul_eq

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.SquareZeroAlgExt.algebraMap_eq' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SquareZeroAlgExt.algebraMap_eq

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.sqZeroProj_apply' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sqZeroProj_apply

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.sqZeroIncl_apply' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sqZeroIncl_apply

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.sqZeroAlgExt_exact_and_square_zero' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sqZeroAlgExt_exact_and_square_zero

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.sqZeroAlgExt_equiv_iff_cohomologous' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sqZeroAlgExt_equiv_iff_cohomologous

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.sqZeroAlgExt_split_iff_coboundary' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sqZeroAlgExt_split_iff_coboundary

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.gerstenhaberStar_assoc_unit_iff' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gerstenhaberStar_assoc_unit_iff

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.gerstenhaberStar_gaugeEquiv_iff' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gerstenhaberStar_gaugeEquiv_iff

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.gerstenhaberStar_infinitesimalAut_iff' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gerstenhaberStar_infinitesimalAut_iff

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.separable_hh1_and_hh2_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms separable_hh1_and_hh2_vanish

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.matrixSeparabilityCasimir_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms matrixSeparabilityCasimir_left

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.matrixSeparabilityCasimir_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms matrixSeparabilityCasimir_right

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.matrix_hochZeroSubmodule_eq_scalars' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms matrix_hochZeroSubmodule_eq_scalars

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.matrix_hochschild_vanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms matrix_hochschild_vanishing

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.monoidAlgebra_separabilityCasimir_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms monoidAlgebra_separabilityCasimir_exists

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.monoidAlgebra_hochschild_vanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms monoidAlgebra_hochschild_vanishing

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.dualNumberOuterDeriv_apply' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dualNumberOuterDeriv_apply

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.dualNumberDeformCocycle_apply' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dualNumberDeformCocycle_apply

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.dualNumber_hochschild_nonvanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dualNumber_hochschild_nonvanishing

/--
info: 'Cslib.Algebra.SylvesterInertiaAndHochschild.modTwoGroupAlg_hochschild_nonvanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modTwoGroupAlg_hochschild_nonvanishing

end CslibFrontierTests.Foundations.Algebra.SylvesterInertiaAndHochschild
