/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Pfaffian
public import Mathlib.Data.ZMod.Basic

/-!
# Client tests for `CslibFrontier.Foundations.LinearAlgebra.Matrix.Pfaffian`

Exercises `Matrix.pfaffian`, `Matrix.pfaffian_sq`, `Matrix.stdSkew`, and `Matrix.skewPerturb` from
a strict `module` client:
* exact `4 × 4` alternating integer matrix (`Pf(A) = 28`, `det(A) = 784 = 28²`),
* characteristic-`2` (`ZMod 2`) alternating matrix verifying `Pf(A)² = det(A)`,
* characteristic-`2` counterexample (`I₂` over `ZMod 2`) showing `Aᵀ = -A` without `∀ i, A i i = 0`
  fails `Pf(A)² = det(A)`,
* concrete `2 × 2` `skewPerturb` coefficient and recurrence check.
-/

@[expose] public section

namespace CslibFrontierTests.Pfaffian

open Matrix

/-- Non-degenerate `4 × 4` alternating integer matrix with upper entries `(2, 3, 5, 7, 11, 13)`. -/
def alt4Int : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => 2   | 1, 0 => -2
    | 0, 2 => 3   | 2, 0 => -3
    | 0, 3 => 5   | 3, 0 => -5
    | 1, 2 => 7   | 2, 1 => -7
    | 1, 3 => 11  | 3, 1 => -11
    | 2, 3 => 13  | 3, 2 => -13
    | _, _ => 0

/-- `alt4Int` is alternating (`Aᵀ = -A` and zero diagonal), has `Pf(alt4Int) = 28`, and satisfies
Cayley's identity `Pf(alt4Int)² = det(alt4Int) = 784`. -/
example : alt4Int.pfaffian = 28 ∧ alt4Int.det = 784 := by
  have hpf : alt4Int.pfaffian = 28 := by decide
  have hskew : alt4Intᵀ = -alt4Int := by decide
  have hdiag : ∀ i : Fin (2 * 2), alt4Int i i = 0 := by decide
  have hsq := pfaffian_sq hskew hdiag
  rw [hpf] at hsq
  exact ⟨hpf, by omega⟩

/-- Characteristic-`2` reduction of `alt4Int` over `ZMod 2` (`Pf = 28 ≡ 0`, `det = 0`), plus a
nonzero-Pfaffian characteristic-`2` witness (`stdSkew 2` with `Pf = 1`, `det = 1`). -/
def alt4ZMod2 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) (ZMod 2) :=
  alt4Int.map (Int.castRingHom (ZMod 2))

example : alt4ZMod2.pfaffian = 0 ∧ alt4ZMod2.det = 0 ∧
    (stdSkew (R := ZMod 2) 2).pfaffian = 1 ∧ (stdSkew (R := ZMod 2) 2).det = 1 := by
  have hpf : alt4ZMod2.pfaffian = 0 := by
    rw [alt4ZMod2, pfaffian_map]
    have h28 : alt4Int.pfaffian = 28 := by decide
    rw [h28]
    decide
  have hskew : alt4ZMod2ᵀ = -alt4ZMod2 := by decide
  have hdiag : ∀ i : Fin (2 * 2), alt4ZMod2 i i = 0 := by decide
  have hsq := pfaffian_sq hskew hdiag
  rw [hpf] at hsq
  have hstd_pf : (stdSkew (R := ZMod 2) 2).pfaffian = 1 := pfaffian_stdSkew 2
  have hstd_sq := pfaffian_sq (stdSkew_transpose (R := ZMod 2) 2) (stdSkew_diag (R := ZMod 2) 2)
  rw [hstd_pf] at hstd_sq
  exact ⟨hpf, by simpa using hsq.symm, hstd_pf, by simpa using hstd_sq.symm⟩

/-- Boundary counterexample over `ZMod 2`: the `2 × 2` identity satisfies `I₂ᵀ = -I₂` in
characteristic `2` yet violates `Pf(I₂)² = det(I₂)` (`0 ≠ 1`), witnessing that `∀ i, A i i = 0`
cannot be dropped from `Matrix.pfaffian_sq`. -/
example :
    ((1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) (ZMod 2))ᵀ =
      -(1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) (ZMod 2))) ∧
    (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) (ZMod 2)).pfaffian ^ 2 ≠
      (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) (ZMod 2)).det := by
  decide

/-- Concrete `2 × 2` `skewPerturb` coefficients and quadratic recurrence at `j = 1`. -/
example :
    let B : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℤ := (3 : ℤ) • stdSkew 1
    (skewPerturb B).pfaffian.coeff 0 = 1 ∧
      (skewPerturb B).pfaffian.coeff 1 = 3 ∧
      2 * (skewPerturb B).pfaffian.coeff 1 = (skewPerturb B).det.coeff 1 := by
  intro B
  have hB_skew : Bᵀ = -B := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hB_diag : ∀ i : Fin (2 * 1), B i i = 0 := by decide
  have hpfB : B.pfaffian = 3 := by decide
  have hrec := skewPerturb_pfaffian_recurrence hB_skew hB_diag (j := 1) le_rfl
  simp only [Finset.Ico_self, Finset.sum_empty, add_zero] at hrec
  exact ⟨skewPerturb_pfaffian_coeff_zero B, (skewPerturb_pfaffian_coeff_top B).trans hpfB, hrec⟩

end CslibFrontierTests.Pfaffian
