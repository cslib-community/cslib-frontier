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

Exercises `Matrix.pfaffian`, `Matrix.pfaffian_sq`, `Matrix.pfaffian_submatrix_perm`, and
`Matrix.stdSkew` from a strict `module` client:
* exact `4 × 4` alternating integer matrix (`Pf(A) = 28`, `det(A) = 784 = 28²`, and sign flip under
  a congruent row/column swap),
* characteristic-`2` (`ZMod 2`) alternating matrix verifying `Pf(A)² = det(A)`,
* characteristic-`2` counterexample (`I₂` over `ZMod 2`) showing `Aᵀ = -A` without `∀ i, A i i = 0`
  fails `Pf(A)² = det(A)`.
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

/-- `alt4Int` is alternating (`Aᵀ = -A` and zero diagonal), has `Pf(alt4Int) = 28`, satisfies
Cayley's identity `Pf(alt4Int)² = det(alt4Int) = 784`, and flips sign under swapping rows/columns
`0` and `1`. -/
private theorem pfaffian_alt4Int : alt4Int.pfaffian = 28 := by
  simp only [pfaffian, show List.finRange (2 * 2) = [0, 1, 2, 3] from rfl,
    Cslib.Pfaffian.wick_cons, Cslib.Pfaffian.contract_cons, Cslib.Pfaffian.contract_nil,
    Cslib.Pfaffian.wick_nil]
  decide

example : alt4Int.pfaffian = 28 ∧ alt4Int.det = 784 ∧
    (alt4Int.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1)).pfaffian = -28 := by
  have hpf : alt4Int.pfaffian = 28 := pfaffian_alt4Int
  have hskew : alt4Intᵀ = -alt4Int := by decide
  have hdiag : ∀ i : Fin (2 * 2), alt4Int i i = 0 := by decide
  have hsq := pfaffian_sq hskew hdiag
  rw [hpf] at hsq
  have hswap := pfaffian_submatrix_perm hskew (Equiv.swap (0 : Fin (2 * 2)) 1)
  rw [hpf, Equiv.Perm.sign_swap (by decide)] at hswap
  exact ⟨hpf, by omega, by simpa using hswap⟩

/-- Characteristic-`2` reduction of `alt4Int` over `ZMod 2` (`Pf = 28 ≡ 0`, `det = 0`), plus a
nonzero-Pfaffian characteristic-`2` witness (`stdSkew 2` with `Pf = 1`, `det = 1`). -/
def alt4ZMod2 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) (ZMod 2) :=
  alt4Int.map (Int.castRingHom (ZMod 2))

example : alt4ZMod2.pfaffian = 0 ∧ alt4ZMod2.det = 0 ∧
    (stdSkew (R := ZMod 2) 2).pfaffian = 1 ∧ (stdSkew (R := ZMod 2) 2).det = 1 := by
  have hpf : alt4ZMod2.pfaffian = 0 := by
    rw [alt4ZMod2, pfaffian_map, pfaffian_alt4Int]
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
  have hpf : (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) (ZMod 2)).pfaffian = 0 := by
    simp only [pfaffian, show List.finRange (2 * 1) = [0, 1] from rfl, Cslib.Pfaffian.wick_pair]
    decide
  rw [hpf]
  decide

end CslibFrontierTests.Pfaffian
