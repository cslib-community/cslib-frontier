/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.AlonPerturbedIdentityAndXorSplitting
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete non-vacuity and axiom-guard tests for `AlonPerturbedIdentityAndXorSplitting`

Exercises all 9 public theorems of
`CslibFrontier.Foundations.LinearAlgebra.Matrix.AlonPerturbedIdentityAndXorSplitting` on concrete,
non-vacuous witnesses (including non-symmetric matrices, `k = 0` digit-product boundary, tight
boundary cases `N = 64, ε = 1 / 8`, sharp `ℙ¹(𝔽₃)` equality, and `W(3, 2)` / `W(3, 4)` symplectic
splittings), and guards the axiom footprints of all 9 public theorems.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.AlonPerturbedIdentityAndXorSplitting

open Finset Matrix

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
noncomputable local instance : Fintype (GaloisField 2 2) := Fintype.ofFinite _

/-! ### 1. Hadamard-power rank bounds (`rank_hadamardPow_*`) -/

private def sampleRat : Matrix (Fin 2) (Fin 2) ℚ :=
  !![1, 1; 1, 2]

private def sampleGF2 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 1, 0; 1, 0, 1; 0, 1, 1]

private def sampleGF3 : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  !![1, 2, 0; 2, 1, 1; 0, 1, 2]

example :
    (sampleRat.map fun x => x ^ 0).rank ≤ (sampleRat.rank + 0 - 1).choose 0 ∧
    (sampleRat.map fun x => x ^ 2).rank ≤ (sampleRat.rank + 2 - 1).choose 2 ∧
    (sampleRat.map fun x => x ^ 3).rank ≤ (sampleRat.rank + 3 - 1).choose 3 :=
  ⟨rank_hadamardPow_le_choose sampleRat,
    rank_hadamardPow_le_choose sampleRat,
    rank_hadamardPow_le_choose sampleRat⟩

example :
    (sampleGF2.map fun x => x ^ 0).rank ≤
      ((Nat.digits 2 0).map fun d => (sampleGF2.rank + d - 1).choose d).prod ∧
    (sampleGF2.map fun x => x ^ 2).rank ≤
      ((Nat.digits 2 2).map fun d => (sampleGF2.rank + d - 1).choose d).prod ∧
    (sampleGF2.map fun x => x ^ 3).rank ≤
      ((Nat.digits 2 3).map fun d => (sampleGF2.rank + d - 1).choose d).prod ∧
    (sampleGF3.map fun x => x ^ 4).rank ≤
      ((Nat.digits 3 4).map fun d => (sampleGF3.rank + d - 1).choose d).prod :=
  ⟨rank_hadamardPow_charP_le_prod_digits (p := 2) sampleGF2,
    rank_hadamardPow_charP_le_prod_digits (p := 2) sampleGF2,
    rank_hadamardPow_charP_le_prod_digits (p := 2) sampleGF2,
    rank_hadamardPow_charP_le_prod_digits (p := 3) sampleGF3⟩

/-! ### 2. Finite-field zero-diagonal bounds and `ℙ¹(K)` rank-`2` attainment -/

private def p1GF3 : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  !![0, 1, 2, 1; 2, 0, 1, 1; 1, 2, 0, 1; 2, 2, 2, 0]

example : 4 ≤ ((p1GF3.rank + 3 - 2).choose (3 - 1)) ^ 1 + 1 := by
  have hcard : Fintype.card (ZMod 3) = 3 ^ 1 := by decide
  have hdiag : ∀ i : Fin 4, p1GF3 i i = 0 := by intro i; fin_cases i <;> decide
  have hoff : ∀ i j : Fin 4, i ≠ j → p1GF3 i j ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  exact card_le_choose_pow_succ_of_zeroDiag_offDiag_ne_zero (p := 3) (f := 1) hcard p1GF3
    hdiag hoff

private def p1GF2 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![0, 1, 1; 1, 0, 1; 1, 1, 0]

example : 3 ≤ p1GF2.rank ^ 1 + 1 := by
  have hcard : Fintype.card (ZMod 2) = 2 ^ 1 := by decide
  have hdiag : ∀ i : Fin 3, p1GF2 i i = 0 := by intro i; fin_cases i <;> decide
  have hoff : ∀ i j : Fin 3, i ≠ j → p1GF2 i j ≠ 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [p1GF2]
  exact card_le_rank_pow_succ_of_zeroDiag_offDiag_ne_zero_charTwo (f := 1) hcard p1GF2 hdiag hoff

example :
    (∃ M : Matrix (Fin (Fintype.card (ZMod 3) + 1)) (Fin (Fintype.card (ZMod 3) + 1)) (ZMod 3),
      M.rank = 2 ∧ (∀ i, M i i = 0) ∧ (∀ i j, i ≠ j → M i j ≠ 0)) ∧
    (∃ M : Matrix (Fin (Fintype.card (GaloisField 2 2) + 1))
        (Fin (Fintype.card (GaloisField 2 2) + 1)) (GaloisField 2 2),
      M.rank = 2 ∧ (∀ i, M i i = 0) ∧ (∀ i j, i ≠ j → M i j ≠ 0)) :=
  ⟨exists_zeroDiag_offDiag_ne_zero_rank_two_card_succ (ZMod 3),
    exists_zeroDiag_offDiag_ne_zero_rank_two_card_succ (GaloisField 2 2)⟩

/-! ### 3. Alon perturbed-identity bounds -/

example :
    let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = j then 1 else 1 / 8
    4 ≤ 2 * (M.rank + 1 - 1).choose 1 := by
  dsimp only
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = j then 1 else 1 / 8
  refine alon_perturbed_identity_choose_ge (N := 4) (m := 4) (k := 1)
    (by decide) le_rfl M (ε := 1 / 8) ?_ ?_ (by norm_num)
  · intro i; simp only [M, Matrix.of_apply, ↓reduceIte]; norm_num
  · intro i j hij; simp only [M, Matrix.of_apply, hij, ↓reduceIte]; norm_num

example :
    let M : Matrix (Fin 64) (Fin 64) ℝ := Matrix.of fun i j => if i = j then 1 / 2 else 1 / 8
    Real.log (64 : ℝ) / (384 * (1 / 8 : ℝ) ^ 2 * Real.log (1 / (1 / 8 : ℝ))) < (M.rank : ℝ) := by
  dsimp only
  let M : Matrix (Fin 64) (Fin 64) ℝ := Matrix.of fun i j => if i = j then 1 / 2 else 1 / 8
  have hsqrt : √(64 : ℝ) = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine alon_perturbed_identity_rank_gt (N := 64) le_rfl M (ε := 1 / 8)
    (by rw [Nat.cast_ofNat, hsqrt]) le_rfl ?_ ?_
  · intro i; simp only [M, Matrix.of_apply, ↓reduceIte]; norm_num
  · intro i j hij; simp only [M, Matrix.of_apply, hij, ↓reduceIte]; norm_num

/-! ### 4. `I_N = A ⊕ B` codegree bounds and symplectic `W(2d - 1, 2 ^ m)` witnesses -/

private def xorNonSymA : Matrix (Fin 3) (Fin 3) Bool :=
  !![true, true, false; false, true, true; false, false, true]

private def xorNonSymB : Matrix (Fin 3) (Fin 3) Bool :=
  !![false, true, false; false, false, true; false, false, false]

example :
    ¬ xorNonSymB.IsSymm ∧
    3 ≤ 0 + (1 + 2) *
        (xorNonSymA.map fun b => if b then (1 : ZMod 2) else 0).rank ^ 2 := by
  refine ⟨?_, ?_⟩
  · intro hsym
    have h01 := congrFun (congrFun hsym 0) 1
    simp only [Matrix.transpose_apply, xorNonSymB, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h01
    exact absurd h01 (by decide)
  · refine identity_xor_codegree_card_le (ZMod 2) (b₀ := 0) (d := 1) xorNonSymA xorNonSymB
      ?_ ?_ ?_
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · decide
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private def xorSymA : Matrix (Fin 3) (Fin 3) Bool :=
  !![true, true, true; true, true, true; true, true, true]

private def xorSymB : Matrix (Fin 3) (Fin 3) Bool :=
  !![false, true, true; true, false, true; true, true, false]

example :
    3 ≤ 0 + (1 + 2) * (xorSymA.map fun b => if b then (1 : ℚ) else 0).rank ^ 2 := by
  refine identity_xor_codegree_card_le ℚ (b₀ := 0) (d := 1) xorSymA xorSymB ?_ ?_ ?_
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · decide
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

example :
    (∃ A B : Matrix (Fin 15) (Fin 15) Bool,
      A.IsSymm ∧ B.IsSymm ∧
      (∀ i j, xor (A i j) (B i j) = decide (i = j)) ∧
      (∀ i, B i i = false) ∧
      (∀ i j, i ≠ j → #(univ.filter fun c : Fin 15 => B i c = true ∧ B j c = true) ≤ 3) ∧
      (A.map fun b => if b then (1 : ZMod 2) else 0).rank ≤ 5) ∧
    (∃ A B : Matrix (Fin 85) (Fin 85) Bool,
      A.IsSymm ∧ B.IsSymm ∧
      (∀ i j, xor (A i j) (B i j) = decide (i = j)) ∧
      (∀ i, B i i = false) ∧
      (∀ i j, i ≠ j → #(univ.filter fun c : Fin 85 => B i c = true ∧ B j c = true) ≤ 5) ∧
      (A.map fun b => if b then (1 : ZMod 2) else 0).rank ≤ 17) :=
  ⟨exists_symplectic_identity_xor_zmodTwo_rank_le 2 1 (by decide) (by decide),
    exists_symplectic_identity_xor_zmodTwo_rank_le 2 2 (by decide) (by decide)⟩

/-! ### 5. Standard-axiom guards on all 9 public theorems -/

/--
info: 'Matrix.rank_hadamardPow_le_choose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.rank_hadamardPow_le_choose

/--
info: 'Matrix.rank_hadamardPow_charP_le_prod_digits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.rank_hadamardPow_charP_le_prod_digits

/--
info: 'Matrix.card_le_choose_pow_succ_of_zeroDiag_offDiag_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.card_le_choose_pow_succ_of_zeroDiag_offDiag_ne_zero

/--
info: 'Matrix.card_le_rank_pow_succ_of_zeroDiag_offDiag_ne_zero_charTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.card_le_rank_pow_succ_of_zeroDiag_offDiag_ne_zero_charTwo

/--
info: 'Matrix.exists_zeroDiag_offDiag_ne_zero_rank_two_card_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_zeroDiag_offDiag_ne_zero_rank_two_card_succ

/--
info: 'Matrix.alon_perturbed_identity_choose_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.alon_perturbed_identity_choose_ge

/--
info: 'Matrix.alon_perturbed_identity_rank_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.alon_perturbed_identity_rank_gt

/--
info: 'Matrix.identity_xor_codegree_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.identity_xor_codegree_card_le

/--
info: 'Matrix.exists_symplectic_identity_xor_zmodTwo_rank_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_symplectic_identity_xor_zmodTwo_rank_le

end CslibFrontierTests.Foundations.AlonPerturbedIdentityAndXorSplitting
