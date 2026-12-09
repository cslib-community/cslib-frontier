/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.EgorychevAndAlexandrovUniqueness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `EgorychevAndAlexandrovUniqueness`

Concrete non-vacuous witnesses (both equality and strict-inequality regimes, plus `n = 0, 1, 2, 3`
including boundary matrices with zero entries, `m = 1` inductive Alexandrov rigidity, and non-`Fin`
`Bool` indexing) and standard-3 `#print axioms` audits for every public theorem in
`CslibFrontier.Foundations.LinearAlgebra.Matrix.EgorychevAndAlexandrovUniqueness`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.EgorychevAndAlexandrovUniqueness

open Matrix

/-! ### Concrete witnesses for van der Waerden uniqueness (`Fin n` and `Bool`) -/

private noncomputable def uniformTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ => (1 : ℝ) / (2 : ℝ)

private theorem uniformTwo_mem_ds : uniformTwo ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ => by norm_num [uniformTwo], fun _ => by norm_num [uniformTwo, Fin.sum_univ_two],
    fun _ => by norm_num [uniformTwo, Fin.sum_univ_two]⟩

/-- Equality witness: `J₂ / 2` attains permanent `2! / 2^2 = 1/2`. -/
example : uniformTwo.permanent = ((2 : ℕ).factorial : ℝ) / (2 : ℝ) ^ 2 :=
  (permanent_eq_factorial_div_pow_iff uniformTwo_mem_ds).mpr (by
    ext i j; simp only [uniformTwo, Matrix.of_apply, Nat.cast_ofNat])

/-- Strict non-equality witness: `1 : Matrix (Fin 2) (Fin 2) ℝ` does not attain `2! / 2^2`. -/
example : (1 : Matrix (Fin 2) (Fin 2) ℝ).permanent ≠ ((2 : ℕ).factorial : ℝ) / (2 : ℝ) ^ 2 := by
  intro heq
  have h1_ds : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ doublyStochastic ℝ (Fin 2) := one_mem _
  have h := (permanent_eq_factorial_div_pow_iff h1_ds).mp heq
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.one_apply_eq, Matrix.of_apply, Nat.cast_ofNat] at h00
  norm_num at h00

/-- Non-`Fin` finite-type uniqueness witness on `Bool`. -/
example :
    (Matrix.of fun _ _ : Bool => (1 : ℝ) / (Fintype.card Bool : ℝ)).permanent =
      ((Fintype.card Bool).factorial : ℝ) / (Fintype.card Bool : ℝ) ^ Fintype.card Bool := by
  have hds : (Matrix.of fun _ _ : Bool => (1 : ℝ) / (Fintype.card Bool : ℝ)) ∈
      doublyStochastic ℝ Bool := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun _ _ => by simp only [Matrix.of_apply, Fintype.card_bool, Nat.cast_ofNat]; norm_num,
      fun _ => by simp [Fintype.card_bool], fun _ => by simp [Fintype.card_bool]⟩
  exact (permanent_eq_factorial_div_pow_of_fintype_iff hds).mpr rfl

example :
    (1 : Matrix Bool Bool ℝ).permanent ≠
      ((Fintype.card Bool).factorial : ℝ) / (Fintype.card Bool : ℝ) ^ Fintype.card Bool := by
  intro heq
  have h := (permanent_eq_factorial_div_pow_of_fintype_iff
    (one_mem (doublyStochastic ℝ Bool))).mp heq
  have h00 := congrFun (congrFun h false) false
  simp only [Matrix.one_apply_eq, Matrix.of_apply, Fintype.card_bool, Nat.cast_ofNat] at h00
  norm_num at h00

/-- Boundary `n = 0` uniqueness witness. -/
example : (1 : Matrix (Fin 0) (Fin 0) ℝ).permanent = ((0 : ℕ).factorial : ℝ) / (0 : ℝ) ^ 0 := by
  have h0_ds : (1 : Matrix (Fin 0) (Fin 0) ℝ) ∈ doublyStochastic ℝ (Fin 0) := one_mem _
  simpa only [Nat.cast_zero] using
    (permanent_eq_factorial_div_pow_iff h0_ds).mpr (by ext i; exact Fin.elim0 i)

/-- Boundary `n = 1` uniqueness witness. -/
example : (1 : Matrix (Fin 1) (Fin 1) ℝ).permanent = ((1 : ℕ).factorial : ℝ) / (1 : ℝ) ^ 1 := by
  have h1_ds : (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ doublyStochastic ℝ (Fin 1) := one_mem _
  simpa only [Nat.cast_one] using (permanent_eq_factorial_div_pow_iff h1_ds).mpr (by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.one_apply_eq, Matrix.of_apply, Nat.cast_one, div_one])

/-- Boundary `n = 3` (`m + 3` branch) witness with zero entries: `I₃` does not attain `3! / 3^3`. -/
example : (1 : Matrix (Fin 3) (Fin 3) ℝ).permanent ≠ ((3 : ℕ).factorial : ℝ) / (3 : ℝ) ^ 3 := by
  intro heq
  have h3_ds : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ doublyStochastic ℝ (Fin 3) := one_mem _
  have h := (permanent_eq_factorial_div_pow_iff h3_ds).mp heq
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.one_apply_eq, Matrix.of_apply, Nat.cast_ofNat] at h00
  norm_num at h00

/-! ### Concrete witness for London's minimizer subpermanent theorem -/

example :
    uniformTwo.permanent ≤
        (uniformTwo.submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove).permanent ∧
    (uniformTwo.submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove).permanent =
      uniformTwo.permanent := by
  have hmin : ∀ B ∈ doublyStochastic ℝ (Fin 2), uniformTwo.permanent ≤ B.permanent := by
    intro B hB
    have hu : uniformTwo.permanent = ((2 : ℕ).factorial : ℝ) / (2 : ℝ) ^ 2 :=
      (permanent_eq_factorial_div_pow_iff uniformTwo_mem_ds).mpr (by
        ext i j; simp only [uniformTwo, Matrix.of_apply, Nat.cast_ofNat])
    rw [hu]
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using Matrix.factorial_div_pow_le_permanent hB
  have hlon := london_permanent_le_subpermanent uniformTwo_mem_ds hmin 0 0
  exact ⟨hlon.1, hlon.2 (by norm_num [uniformTwo])⟩

/-! ### Concrete witnesses for Egorychev permanent & Alexandrov mixed-discriminant rigidity -/

/-- Proportional positive columns achieve equality in `permanent_alexandrov_fenchel_eq_iff`. -/
example :
    (Matrix.of fun i j => Matrix.appendPair (Fin.elim0 : Fin 0 → Fin 2 → ℝ)
        ![(3 : ℝ), 6] ![(3 : ℝ), 6] j i).permanent *
      (Matrix.of fun i j => Matrix.appendPair (Fin.elim0 : Fin 0 → Fin 2 → ℝ)
        ![(1 : ℝ), 2] ![(1 : ℝ), 2] j i).permanent =
      (Matrix.of fun i j => Matrix.appendPair (Fin.elim0 : Fin 0 → Fin 2 → ℝ)
        ![(3 : ℝ), 6] ![(1 : ℝ), 2] j i).permanent ^ 2 := by
  have hb : ∀ i : Fin 2, 0 < (![(1 : ℝ), 2] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  refine (permanent_alexandrov_fenchel_eq_iff (c := Fin.elim0) (fun r => r.elim0)
    ![(3 : ℝ), 6] hb).mpr ⟨3, ?_⟩
  ext i; fin_cases i <;> norm_num

/-- Non-proportional positive columns fail equality in `permanent_alexandrov_fenchel_eq_iff`. -/
example :
    (Matrix.of fun i j => Matrix.appendPair (Fin.elim0 : Fin 0 → Fin 2 → ℝ)
        ![(1 : ℝ), 1] ![(1 : ℝ), 1] j i).permanent *
      (Matrix.of fun i j => Matrix.appendPair (Fin.elim0 : Fin 0 → Fin 2 → ℝ)
        ![(1 : ℝ), 2] ![(1 : ℝ), 2] j i).permanent ≠
      (Matrix.of fun i j => Matrix.appendPair (Fin.elim0 : Fin 0 → Fin 2 → ℝ)
        ![(1 : ℝ), 1] ![(1 : ℝ), 2] j i).permanent ^ 2 := by
  have hb : ∀ i : Fin 2, 0 < (![(1 : ℝ), 2] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  intro heq
  obtain ⟨t, ht⟩ := (permanent_alexandrov_fenchel_eq_iff (c := Fin.elim0) (fun r => r.elim0)
    ![(1 : ℝ), 1] hb).mp heq
  have h0 := congrFun ht 0
  have h1 := congrFun ht 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  linarith

/-- Proportional symmetric/PosDef matrices achieve equality in Alexandrov rigidity. -/
example :
    Matrix.mixedDiscriminant (Matrix.appendPair (Fin.elim0 : Fin 0 → Matrix (Fin 2) (Fin 2) ℝ)
        ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ((3 : ℝ) • 1)) *
      Matrix.mixedDiscriminant (Matrix.appendPair (Fin.elim0 : Fin 0 → Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1) =
      (Matrix.mixedDiscriminant (Matrix.appendPair (Fin.elim0 : Fin 0 → Matrix (Fin 2) (Fin 2) ℝ)
        ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1)) ^ 2 := by
  have hA : ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm := Matrix.isSymm_one.smul 3
  exact (mixedDiscriminant_alexandrov_fenchel_eq_iff (Q := Fin.elim0) (fun r => r.elim0)
    hA Matrix.PosDef.one).mpr ⟨3, rfl⟩

/-- Non-proportional diagonal symmetric matrix fails equality in Alexandrov rigidity. -/
example :
    Matrix.mixedDiscriminant (Matrix.appendPair (Fin.elim0 : Fin 0 → Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix.diagonal ![(1 : ℝ), 2]) (Matrix.diagonal ![(1 : ℝ), 2])) *
      Matrix.mixedDiscriminant (Matrix.appendPair (Fin.elim0 : Fin 0 → Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1) ≠
      (Matrix.mixedDiscriminant (Matrix.appendPair (Fin.elim0 : Fin 0 → Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix.diagonal ![(1 : ℝ), 2]) 1)) ^ 2 := by
  intro heq
  have hA : (Matrix.diagonal ![(1 : ℝ), 2]).IsSymm := Matrix.isSymm_diagonal _
  obtain ⟨t, ht⟩ := (mixedDiscriminant_alexandrov_fenchel_eq_iff (Q := Fin.elim0)
    (fun r => r.elim0) hA Matrix.PosDef.one).mp heq
  have h00 := congrFun (congrFun ht 0) 0
  have h11 := congrFun (congrFun ht 1) 1
  simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11
  linarith

/-- Inductive-step (`m = 1`, `Fin 3`) witness for Alexandrov mixed-discriminant rigidity. -/
example :
    Matrix.mixedDiscriminant
        (Matrix.appendPair (fun _ : Fin 1 => (1 : Matrix (Fin 3) (Fin 3) ℝ))
          (Matrix.diagonal ![(1 : ℝ), 2, 3]) (Matrix.diagonal ![(1 : ℝ), 2, 3])) *
      Matrix.mixedDiscriminant
        (Matrix.appendPair (fun _ : Fin 1 => (1 : Matrix (Fin 3) (Fin 3) ℝ))
          (1 : Matrix (Fin 3) (Fin 3) ℝ) 1) ≠
      (Matrix.mixedDiscriminant
        (Matrix.appendPair (fun _ : Fin 1 => (1 : Matrix (Fin 3) (Fin 3) ℝ))
          (Matrix.diagonal ![(1 : ℝ), 2, 3]) 1)) ^ 2 := by
  intro heq
  have hA : (Matrix.diagonal ![(1 : ℝ), 2, 3]).IsSymm := Matrix.isSymm_diagonal _
  obtain ⟨t, ht⟩ := (mixedDiscriminant_alexandrov_fenchel_eq_iff
    (Q := fun _ : Fin 1 => (1 : Matrix (Fin 3) (Fin 3) ℝ)) (fun _ => Matrix.PosDef.one)
    hA Matrix.PosDef.one).mp heq
  have h00 := congrFun (congrFun ht 0) 0
  have h11 := congrFun (congrFun ht 1) 1
  simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11
  linarith

/-! ### Standard-3 `#print axioms` audits on every public headline theorem -/

/--
info: 'Matrix.mixedDiscriminant_alexandrov_fenchel_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mixedDiscriminant_alexandrov_fenchel_eq_iff

/--
info: 'Matrix.permanent_alexandrov_fenchel_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.permanent_alexandrov_fenchel_eq_iff

/--
info: 'Matrix.london_permanent_le_subpermanent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.london_permanent_le_subpermanent

/--
info: 'Matrix.permanent_eq_factorial_div_pow_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.permanent_eq_factorial_div_pow_iff

/--
info: 'Matrix.permanent_eq_factorial_div_pow_of_fintype_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.permanent_eq_factorial_div_pow_of_fintype_iff

end CslibFrontierTests.EgorychevAndAlexandrovUniqueness
