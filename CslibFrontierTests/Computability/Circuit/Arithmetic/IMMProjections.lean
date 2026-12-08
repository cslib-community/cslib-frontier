/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Circuit.Arithmetic.IMMProjections
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Client tests for `IMMProjections`

Exercises every public declaration of
`CslibFrontier.Computability.Circuit.Arithmetic.IMMProjections` from a strict `module` client
using ordinary `import` (zero `import all`, zero `native_decide`):

* Concrete branching-program-to-permanent evaluation over the commutative semiring `ℕ`
  (`Matrix.eq_permanent_submatrix_add_one_of_eq_single_add_vecMul`) on a 3-vertex DAG.
* Characteristic-free `0/1` identity-matrix truncation of `IMM` (`projection_immTruncSubst`,
  `isProjection_imm_of_le`) over `ℕ`, `ZMod 2`, and `ZMod 5`, including the `d' = 0` boundary.
* Layered specialization branching program and determinant/permanent projections of `IMM_{n,d}`
  (`isSubstABP_imm`, `isProjection_imm_det`, `isProjection_imm_permanent`,
  `IsSubstABP.isProjection_permanent`) across `ZMod 2`, `ZMod 3`, and `ℤ` at `d = 1` and `d = 2`.
* Concrete `SPFormula.exists_of_isProjection` pullback preserving `nodeCount` and `productDepth`.
-/

-- Regression tests intentionally export no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.IMMProjections

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial
open scoped Matrix

/-! ### Branching programs as permanents over the commutative semiring `ℕ` -/

/-- Strictly upper-triangular adjacency matrix on `Fin 3` with edge weights `0 → 1 : 2`,
`1 → 2 : 3`, and `0 → 2 : 5` (total `0 → 2` path weight `2 * 3 + 5 = 11`). -/
private def dag3 : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => 2
    | 1, 2 => 3
    | 0, 2 => 5
    | _, _ => 0

example : ((dag3 + 1).submatrix Fin.castSucc Fin.succ).permanent = 11 := by
  let q : Fin 3 → ℕ := ![1, 2, 11]
  have hN : ∀ i j : Fin 3, j ≤ i → dag3 i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [dag3, Fin.le_iff_val_le_val]
  have hq : q = Pi.single 0 1 + q ᵥ* dag3 := by
    funext j
    fin_cases j <;> decide
  exact (Matrix.eq_permanent_submatrix_add_one_of_eq_single_add_vecMul dag3 hN hq).symm

/-! ### `0/1` truncation and `IMM → DET` / `IMM → PERM` projections -/

example :
    projection (immTruncSubst ℕ 2 0 3) (imm ℕ 2 3) = imm ℕ 2 0 ∧
    projection (immTruncSubst (ZMod 2) 2 2 3) (imm (ZMod 2) 2 3) = imm (ZMod 2) 2 2 ∧
    projection (immTruncSubst (ZMod 5) 2 2 4) (imm (ZMod 5) 2 4) = imm (ZMod 5) 2 2 ∧
    IsProjection (imm ℕ 2 2) (imm ℕ 2 2) :=
  ⟨projection_immTruncSubst (by omega : 0 ≤ 3),
    projection_immTruncSubst (by omega : 2 ≤ 3),
    projection_immTruncSubst (by omega : 2 ≤ 4),
    isProjection_imm_of_le (le_refl 2)⟩

example :
    IsSubstABP 0 (imm (ZMod 2) 2 1) ∧
    IsProjection (imm (ZMod 2) 2 1) (genericMatrix (ZMod 2) 1).permanent ∧
    IsProjection (imm (ZMod 2) 2 2) (genericMatrix (ZMod 2) 3).det ∧
    IsProjection (imm (ZMod 2) 2 2) (genericMatrix (ZMod 2) 3).permanent ∧
    IsProjection (imm (ZMod 3) 2 2) (genericMatrix (ZMod 3) 3).permanent ∧
    IsProjection (imm ℤ 2 2) (genericMatrix ℤ 3).det := by
  have habp1 : IsSubstABP 0 (imm (ZMod 2) 2 1) := by
    simpa using isSubstABP_imm (K := ZMod 2) (n := 2) (d := 1) le_rfl
  exact ⟨habp1, habp1.isProjection_permanent,
    isProjection_imm_det (by omega : 1 ≤ 2),
    isProjection_imm_permanent (by omega : 1 ≤ 2),
    isProjection_imm_permanent (by omega : 1 ≤ 2),
    isProjection_imm_det (by omega : 1 ≤ 2)⟩

/-! ### `SPFormula.exists_of_isProjection` pullback witness -/

example : ∃ G : SPFormula (ZMod 2) 1,
    rename (Equiv.refl (Fin 1)) G.polynomial = (X 0 : MvPolynomial (Fin 1) (ZMod 2)) * C 1 ∧
    G.nodeCount ≤ 3 ∧ G.productDepth ≤ 1 := by
  let F : SPFormula (ZMod 2) 2 :=
    SPFormula.mul (m := 2) fun i => if i = 0 then .input 0 else .input 1
  have hFpoly : F.polynomial = X 0 * X 1 := by
    rw [SPFormula.polynomial_mul, Fin.prod_univ_two]
    rfl
  have hproj : IsProjection ((X 0 : MvPolynomial (Fin 1) (ZMod 2)) * C 1)
      (rename (id : Fin 2 → Fin 2) F.polynomial) := by
    refine ⟨fun i => if i = 0 then Sum.inl 0 else Sum.inr 1, ?_⟩
    rw [rename_id, AlgHom.id_apply, hFpoly, map_mul, projection_X, projection_X]
    simp
  obtain ⟨G, hGp, hGn, hGd⟩ :=
    SPFormula.exists_of_isProjection id (Equiv.refl (Fin 1)) hproj
  have hnc : F.nodeCount = 3 := by
    simp [F, SPFormula.mul, Formula.nodeCount_gate, Fin.sum_univ_two]
  have hpd : F.productDepth = 1 := by
    rw [SPFormula.productDepth_mul]
    have hsup : (Finset.univ.sup fun i : Fin 2 =>
        SPFormula.productDepth
          (if i = 0 then (Formula.input 0 : SPFormula (ZMod 2) 2) else .input 1)) = 0 :=
      Nat.le_zero.mp (Finset.sup_le fun i _ => by fin_cases i <;> rfl)
    rw [hsup]
  exact ⟨G, hGp, hGn.trans_eq hnc, hGd.trans_eq hpd⟩

end CslibFrontierTests.Computability.Circuit.Arithmetic.IMMProjections
