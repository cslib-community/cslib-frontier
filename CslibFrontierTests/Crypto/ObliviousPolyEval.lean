/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.ObliviousPolyEval
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Naor–Pinkas oblivious polynomial evaluation

Focused completeness, `simCurveDist` support, and negative-boundary witnesses over `ZMod 7`
(including `0 ∈ Set.range pts7WithZero` for recovery, nonzero `R.eval 0` shifting
`reconstruct_evalPoint_eq`, two distinct polynomials agreeing at `S.eval 0`, `simCurveDist` point
masses inside/outside its support, and insufficient-mask-degree separation for `maskedCurveDist`
and `evalViewDist`).
-/

public section

namespace CslibFrontierTests.Crypto.ObliviousPolyEval

open Cslib.Crypto.Protocols.ObliviousPolyEval
open Cslib.Crypto.Protocols.SecretSharing
open scoped ENNReal

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Distinct nonzero query coordinates `![1, 2, 4]` over `ZMod 7`. -/
@[expose] def pts7 : Fin 3 → ZMod 7 := ![1, 2, 4]

/-- Distinct query coordinates `![0, 1, 2]` over `ZMod 7` (contains `0`, valid for recovery). -/
@[expose] def pts7WithZero : Fin 3 → ZMod 7 := ![0, 1, 2]

/-- Sender polynomial `P₇(y) = 2 y² + 3 y + 5` over `ZMod 7` (`P₇(3) = 4`). -/
@[expose] noncomputable def senderPoly7A : Polynomial (ZMod 7) :=
  Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 5

/-- Distinct sender polynomial `P₇'(y) = y² + 2` over `ZMod 7`, agreeing with `P₇` at `3`
(`P₇'(3) = 4`, while `P₇'(0) = 2 ≠ 5 = P₇(0)`). -/
@[expose] noncomputable def senderPoly7B : Polynomial (ZMod 7) :=
  Polynomial.X ^ 2 + Polynomial.C 2

/-- Receiver hiding curve `S₇(x) = 3 + 5 x` over `ZMod 7` (`S₇(0) = 3`). -/
@[expose] noncomputable def curvePoly7 : Polynomial (ZMod 7) :=
  Shamir.Polynomial.sharingPolynomial (3 : ZMod 7) (Shamir.Polynomial.tailPolynomial 1 ![5])

/-- Sender masking polynomial `R₇(x) = x * (4 + 6 x)` over `ZMod 7` (`R₇(0) = 0`). -/
@[expose] noncomputable def maskPoly7 : Polynomial (ZMod 7) :=
  Polynomial.X * Shamir.Polynomial.tailPolynomial 2 ![4, 6]

private theorem natDegree_senderPoly7A : senderPoly7A.natDegree ≤ 2 := by
  rw [senderPoly7A]
  refine (Polynomial.natDegree_add_le _ _).trans
    (max_le ?_ (by simp only [Polynomial.natDegree_C, Nat.zero_le]))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact Polynomial.natDegree_mul_le.trans
      (by simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add, le_rfl])
  · exact Polynomial.natDegree_mul_le.trans
      (by simp only [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add, Nat.one_le_ofNat])

private theorem natDegree_senderPoly7B : senderPoly7B.natDegree ≤ 2 := by
  rw [senderPoly7B]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp only [Polynomial.natDegree_X_pow, le_rfl])
      (by simp only [Polynomial.natDegree_C, Nat.zero_le]))

private theorem natDegree_curvePoly7 : curvePoly7.natDegree ≤ 1 :=
  Shamir.Polynomial.natDegree_sharingPolynomial_le 3 (Shamir.Polynomial.tailPolynomial 1 ![5])
    (Shamir.Polynomial.tailPolynomial_degree_lt 1 ![5])

private theorem natDegree_maskPoly7 : maskPoly7.natDegree ≤ 2 := by
  have h := Shamir.Polynomial.natDegree_sharingPolynomial_le (0 : ZMod 7)
    (Shamir.Polynomial.tailPolynomial 2 ![4, 6])
    (Shamir.Polynomial.tailPolynomial_degree_lt 2 ![4, 6])
  simpa only [maskPoly7, Shamir.Polynomial.sharingPolynomial, map_zero, zero_add] using h

private theorem degree_comp_lt_three {P : Polynomial (ZMod 7)} (hP : P.natDegree ≤ 2) :
    (P.comp curvePoly7).degree < ((3 : ℕ) : WithBot ℕ) :=
  Polynomial.degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le
      (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul hP natDegree_curvePoly7))))

private theorem curvePoly7_eq : curvePoly7 = Polynomial.C 3 + Polynomial.C 5 * Polynomial.X := by
  rw [curvePoly7, Shamir.Polynomial.sharingPolynomial]
  have ht : Shamir.Polynomial.tailPolynomial 1 (![5] : Fin 1 → ZMod 7) = Polynomial.C 5 := by
    ext n
    cases n with
    | zero =>
      simpa only [Polynomial.coeff_C_zero, Fin.val_zero, Matrix.cons_val_zero] using
        Shamir.Polynomial.tailPolynomial_coeff 1 (![5] : Fin 1 → ZMod 7) 0
    | succ n =>
      rw [Polynomial.coeff_C_succ]
      exact Polynomial.coeff_eq_zero_of_degree_lt
        ((Shamir.Polynomial.tailPolynomial_degree_lt 1 (![5] : Fin 1 → ZMod 7)).trans_le
          (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)))
  rw [ht, mul_comm]

/-- Reconstruction witnesses over `ZMod 7` (including `0 ∈ Set.range pts7WithZero`), non-vacuity
witness that distinct `senderPoly7A`, `senderPoly7B` agree at `curvePoly7.eval 0 = 3`,
`evalViewDist_eq_simViewDist`, and `simCurveDist` mass inside and outside its support. -/
theorem ope_zmod7_completeness_and_sim :
    Shamir.Polynomial.reconstruct pts7
      (fun i => evalPoint senderPoly7A maskPoly7 (pts7 i) (curvePoly7.eval (pts7 i))) = 4 ∧
    Shamir.Polynomial.reconstruct pts7WithZero
      (fun i => evalPoint senderPoly7A
        (Polynomial.X * Shamir.Polynomial.tailPolynomial 2 ![4, 6]) (pts7WithZero i)
        ((Shamir.Polynomial.sharingPolynomial 3
          (Shamir.Polynomial.tailPolynomial 1 ![5])).eval (pts7WithZero i))) = 4 ∧
    senderPoly7A.eval (curvePoly7.eval 0) = senderPoly7B.eval (curvePoly7.eval 0) ∧
    senderPoly7A.eval 0 ≠ senderPoly7B.eval 0 ∧
    evalViewDist 2 pts7 senderPoly7A curvePoly7 = simViewDist 2 pts7 4 ∧
    simCurveDist 2 (4 : ZMod 7) (Polynomial.C 4 + Polynomial.X ^ 2) = (7 : ℝ≥0∞)⁻¹ ^ 2 ∧
    simCurveDist 2 (4 : ZMod 7) (Polynomial.C 5) = 0 ∧
    simCurveDist 2 (4 : ZMod 7) (Polynomial.C 4 + Polynomial.X ^ 3) = 0 := by
  have hR0 : maskPoly7.eval 0 = 0 := by
    simp only [maskPoly7, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
  have hS0 : curvePoly7.eval 0 = 3 := by
    simp only [curvePoly7, Shamir.Polynomial.sharingPolynomial_eval, zero_mul, add_zero]
  have hA3 : senderPoly7A.eval 3 = 4 := by
    simp only [senderPoly7A, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    decide
  have hB3 : senderPoly7B.eval 3 = 4 := by
    simp only [senderPoly7B, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    decide
  have hne0 : senderPoly7A.eval 0 ≠ senderPoly7B.eval 0 := by
    simp only [senderPoly7A, senderPoly7B, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    decide
  have hmemDeg :
      (Polynomial.C (4 : ZMod 7) + Polynomial.X ^ 2).degree < ((3 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_add_le _ _).trans_lt
      (max_lt (Polynomial.degree_C_le.trans_lt (by decide))
        (by simp only [Polynomial.degree_X_pow]; decide))
  have hmem0 : (Polynomial.C (4 : ZMod 7) + Polynomial.X ^ 2).eval 0 = 4 := by
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    decide
  have hbad0 : ¬ ((Polynomial.C (5 : ZMod 7)).degree < (3 : ℕ) ∧
      (Polynomial.C (5 : ZMod 7)).eval 0 = 4) := fun h => by
    simp only [Polynomial.eval_C] at h
    exact absurd h.right (by decide)
  have hbadDeg : ¬ ((Polynomial.C (4 : ZMod 7) + Polynomial.X ^ 3).degree < ((3 : ℕ) : WithBot ℕ) ∧
      (Polynomial.C (4 : ZMod 7) + Polynomial.X ^ 3).eval 0 = 4) := fun h => by
    have hdeg3 : (Polynomial.C (4 : ZMod 7) + Polynomial.X ^ 3).degree = ((3 : ℕ) : WithBot ℕ) := by
      rw [add_comm, Polynomial.degree_add_eq_left_of_degree_lt]
      · simp only [Polynomial.degree_X_pow]
      · exact Polynomial.degree_C_le.trans_lt (by simp only [Polynomial.degree_X_pow]; decide)
    exact absurd (hdeg3 ▸ h.left) (by decide)
  exact ⟨(reconstruct_ope_complete natDegree_senderPoly7A natDegree_curvePoly7 natDegree_maskPoly7
      (by decide) hR0 hS0 (by decide) (by decide)).trans hA3,
    (reconstruct_ope_shamir_complete ![4, 6] ![5] 3 natDegree_senderPoly7A (by decide)
      (by decide) (by decide)).trans hA3,
    by rw [hS0, hA3, hB3], hne0,
    (evalViewDist_eq_simViewDist pts7 (degree_comp_lt_three natDegree_senderPoly7A)).trans
      (by rw [hS0, hA3]),
    by simpa only [ZMod.card, Nat.cast_ofNat] using simCurveDist_apply_of_mem hmemDeg hmem0,
    simCurveDist_apply_of_not_mem hbad0,
    simCurveDist_apply_of_not_mem hbadDeg⟩

/-- Sharp negative boundaries over `ZMod 7`: insufficient mask degree (`dR = 0` and `dR = 1 < 2`)
distinguishing both `maskedCurveDist` and `evalViewDist`, and nonzero mask constant term shifting
reconstruction from `4` to `6`. -/
theorem ope_zmod7_negative_boundaries :
    maskedCurveDist 0 senderPoly7A curvePoly7 ≠ maskedCurveDist 0 senderPoly7B curvePoly7 ∧
    maskedCurveDist 1 senderPoly7A curvePoly7 ≠ maskedCurveDist 1 senderPoly7B curvePoly7 ∧
    evalViewDist 1 pts7 senderPoly7A curvePoly7 ≠ evalViewDist 1 pts7 senderPoly7B curvePoly7 ∧
    Shamir.Polynomial.reconstruct pts7
      (fun i => evalPoint senderPoly7A (Polynomial.C 2 + maskPoly7) (pts7 i)
        (curvePoly7.eval (pts7 i))) = 6 ∧
    Shamir.Polynomial.reconstruct pts7
      (fun i => evalPoint senderPoly7A (Polynomial.C 2 + maskPoly7) (pts7 i)
        (curvePoly7.eval (pts7 i))) ≠ senderPoly7A.eval (curvePoly7.eval 0) := by
  have hcoeff2 :
      (senderPoly7A.comp curvePoly7).coeff 2 ≠ (senderPoly7B.comp curvePoly7).coeff 2 := by
    rw [curvePoly7_eq, senderPoly7A, senderPoly7B]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, sq,
      add_mul, mul_add, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_add,
      Polynomial.coeff_mul_C, Polynomial.coeff_mul_X, Polynomial.coeff_C]
    decide
  have hdegA : (senderPoly7A.comp curvePoly7).degree < Fintype.card (Fin 3) := by
    simpa only [Fintype.card_fin] using degree_comp_lt_three natDegree_senderPoly7A
  have hdegB : (senderPoly7B.comp curvePoly7).degree < Fintype.card (Fin 3) := by
    simpa only [Fintype.card_fin] using degree_comp_lt_three natDegree_senderPoly7B
  have hbadRdeg : (Polynomial.C (2 : ZMod 7) + maskPoly7).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp only [Polynomial.natDegree_C, Nat.zero_le]) natDegree_maskPoly7)
  have hbadMdeg : (maskedCurve senderPoly7A (Polynomial.C 2 + maskPoly7) curvePoly7).degree <
      Fintype.card (Fin 3) := by
    simpa only [Fintype.card_fin] using
      degree_maskedCurve_lt_succ natDegree_senderPoly7A natDegree_curvePoly7 hbadRdeg (by decide)
  have hbadR0 : (Polynomial.C (2 : ZMod 7) + maskPoly7).eval 0 = 2 := by
    simp only [maskPoly7, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, zero_mul, add_zero]
  have hA3 : senderPoly7A.eval (curvePoly7.eval 0) = 4 := by
    simp only [curvePoly7, Shamir.Polynomial.sharingPolynomial_eval, zero_mul, add_zero,
      senderPoly7A, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    decide
  have hrec6 : Shamir.Polynomial.reconstruct pts7
      (fun i => evalPoint senderPoly7A (Polynomial.C 2 + maskPoly7) (pts7 i)
        (curvePoly7.eval (pts7 i))) = 6 :=
    (reconstruct_evalPoint_eq (by decide) hbadMdeg).trans (by rw [hbadR0, hA3]; decide)
  exact ⟨maskedCurveDist_ne_of_coeff_ne (by decide) hcoeff2,
    maskedCurveDist_ne_of_coeff_ne (by decide) hcoeff2,
    evalViewDist_ne_of_coeff_ne (by decide) hdegA hdegB (by decide) (by decide) hcoeff2,
    hrec6, by rw [hrec6, hA3]; decide⟩

end CslibFrontierTests.Crypto.ObliviousPolyEval
