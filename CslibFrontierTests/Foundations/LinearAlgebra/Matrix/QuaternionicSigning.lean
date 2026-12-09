/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.QuaternionicSigning
import Mathlib.Tactic.NormNum

/-! # Tests for Quaternionic Symplectic Rank-Two Matrix Signing Bound -/

public section

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.QuaternionicSigning

open Cslib.QuatMatrix Finset
open scoped BigOperators

/-- Concrete `d = 1, m = 4, δ = 1 / 4 < 1 / 2` (parallel `j`-quaternions where all-`+1` gives
`24 / 25 > √3 / 2`) and `d = 1, m = 2, δ = 1 / 2` signing witnesses with nonzero summands. -/
example :
    let u : Fin 4 → Fin 1 → Quaternion ℝ := fun _ => ![⟨0, 0, 3 / 10, 0⟩]
    let v : Fin 4 → Fin 1 → Quaternion ℝ := fun _ => ![⟨0, 0, 4 / 10, 0⟩]
    (quatOuter (u 0) (v 0) + quatOuter (v 0) (u 0) ≠ 0) ∧
    (∃ σ : Fin 4 → ℝ, (∀ e, σ e = 1 ∨ σ e = -1) ∧
      let A := ∑ e : Fin 4, σ e • (quatOuter (u e) (v e) + quatOuter (v e) (u e))
      ∀ (hA : IsQuatHerm A) (k : Fin (2 * 1)),
        (hA.isHermitian).eigenvalues k < 2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4))) ∧
    (let u2 : Fin 2 → Fin 1 → Quaternion ℝ := fun _ => ![⟨0, 0, 1 / 2, 0⟩]
      let v2 : Fin 2 → Fin 1 → Quaternion ℝ := fun _ => ![⟨0, 0, 1 / 2, 0⟩]
      (quatOuter (u2 0) (v2 0) + quatOuter (v2 0) (u2 0) ≠ 0) ∧
      ∃ σ : Fin 2 → ℝ, (∀ e, σ e = 1 ∨ σ e = -1) ∧
        let A := ∑ e : Fin 2, σ e • (quatOuter (u2 e) (v2 e) + quatOuter (v2 e) (u2 e))
        ∀ (hA : IsQuatHerm A) (k : Fin (2 * 1)),
          (hA.isHermitian).eigenvalues k ≤ 2 * Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2))) := by
  intro u v
  have hnz1 : quatOuter (u 0) (v 0) + quatOuter (v 0) (u 0) ≠ 0 := fun h => by
    have h00 := congrArg (fun M => (M 0 0).re) h
    simp [u, v, quatOuter] at h00; norm_num at h00
  have hsum1 : ∑ e : Fin 4, chiMat (quatOuter (u e) (u e) + quatOuter (v e) (v e)) = 1 := by
    have he (e : Fin 4) :
        chiMat (quatOuter (u e) (u e) + quatOuter (v e) (v e)) = (1 / 4 : ℂ) • 1 := by
      refine Matrix.ext fun r c => ?_
      fin_cases r <;> fin_cases c <;>
        simp [chiMat, quatC1, quatC2, quatOuter, u, v, Complex.ext_iff] <;> norm_num
    simp_rw [he, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  have hnorm1 (e : Fin 4) :
      ∑ j : Fin 1, (Quaternion.normSq (u e j) + Quaternion.normSq (v e j)) ≤ (1 / 4 : ℝ) := by
    simp [u, v, Quaternion.normSq_def]; norm_num
  obtain ⟨σ1, hσ1, hlt1⟩ := exists_quaternionic_signing_lambda_max_lt (by decide : 0 < 1) u v
    (by norm_num) (by norm_num) hsum1 hnorm1
  refine ⟨hnz1, ⟨σ1, hσ1, fun hA k => (hlt1 hA k).2 (by norm_num)⟩, ?_⟩
  intro u2 v2
  have hnz2 : quatOuter (u2 0) (v2 0) + quatOuter (v2 0) (u2 0) ≠ 0 := fun h => by
    have h00 := congrArg (fun M => (M 0 0).re) h
    simp [u2, v2, quatOuter] at h00
  have hsum2 : ∑ e : Fin 2, chiMat (quatOuter (u2 e) (u2 e) + quatOuter (v2 e) (v2 e)) = 1 := by
    have he (e : Fin 2) :
        chiMat (quatOuter (u2 e) (u2 e) + quatOuter (v2 e) (v2 e)) = (1 / 2 : ℂ) • 1 := by
      refine Matrix.ext fun r c => ?_
      fin_cases r <;> fin_cases c <;>
        simp [chiMat, quatC1, quatC2, quatOuter, u2, v2, Complex.ext_iff] <;> norm_num
    simp_rw [he, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  have hnorm2 (e : Fin 2) :
      ∑ j : Fin 1, (Quaternion.normSq (u2 e j) + Quaternion.normSq (v2 e j)) ≤ (1 / 2 : ℝ) := by
    simp [u2, v2, Quaternion.normSq_def]; norm_num
  obtain ⟨σ2, hσ2, hle2⟩ := exists_quaternionic_signing_lambda_max_lt (by decide : 0 < 1) u2 v2
    (by norm_num) (by norm_num) hsum2 hnorm2
  exact ⟨hnz2, σ2, hσ2, fun hA k => (hle2 hA k).1⟩

/--
info: 'Cslib.QuatMatrix.exists_quaternionic_signing_lambda_max_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.exists_quaternionic_signing_lambda_max_lt

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.QuaternionicSigning
