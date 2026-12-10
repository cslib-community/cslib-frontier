/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Algebra.MvPolynomial.FewnomialCircuitsAndTrinomials
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for `CslibFrontier.Foundations.Algebra.MvPolynomial.FewnomialCircuitsAndTrinomials`

Concrete non-vacuous witnesses and standard-axiom audits for the Gale logarithmic master-function
bound, real-exponent and `MvPolynomial` fewnomial simplex/circuit bounds and attainment, and the
Li–Rojas–Wang / Dickenstein–Rojas–Rusek–Shih bivariate and multivariate trinomial theorems.

AI-agent assisted formalization; NOT human peer review.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Algebra.MvPolynomial.FewnomialCircuitsAndTrinomials

open _root_.MvPolynomial Finset
open scoped BigOperators

/-- Concrete non-vacuous `n = 1` Gale logarithmic master-function witness
`-log 4 + 2 log(1 + t) - log(1/4 + t)`, attaining exact equality `Z.ncard = 2` at `{0, 2}`. -/
example :
    let a : Fin 2 → ℝ := ![1, 1]
    let b : Fin 2 → ℝ := ![1, 1 / 4]
    let w : Fin 2 → ℝ := ![2, -1]
    let c : ℝ := -Real.log 4
    let Z := {t : ℝ | (∀ j, 0 < b j + a j * t) ∧
      c + ∑ j : Fin 2, w j * Real.log (b j + a j * t) = 0}
    Z.Finite ∧ Z.ncard = 2 := by
  intro a b w c Z
  have hstat : ∃ t₀ : ℝ, (∀ j, 0 < b j + a j * t₀) ∧
      ∑ j : Fin 2, w j * a j / (b j + a j * t₀) ≠ 0 := by
    refine ⟨0, fun j => by fin_cases j <;> norm_num [a, b], ?_⟩
    rw [Fin.sum_univ_two]
    norm_num [a, b, w]
  rcases ncard_zeros_galeLogMaster_le a b w c hstat with ⟨hfin, hle⟩
  have h0 : (0 : ℝ) ∈ Z := by
    refine ⟨fun j => by fin_cases j <;> norm_num [a, b], ?_⟩
    rw [Fin.sum_univ_two]
    simp only [a, b, w, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, Real.log_one, one_div, Real.log_inv]
    ring
  have h2 : (2 : ℝ) ∈ Z := by
    refine ⟨fun j => by fin_cases j <;> norm_num [a, b], ?_⟩
    rw [Fin.sum_univ_two]
    simp only [a, b, w, c, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (1 : ℝ) + 1 * 2 = 3 := by norm_num
    have h2' : (1 / 4 : ℝ) + 1 * 2 = 3 ^ 2 / 4 := by norm_num
    rw [h1, h2', Real.log_div (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have hsub : ({0, 2} : Set ℝ) ⊆ Z := by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨h0, h2⟩
  have hge : 2 ≤ Z.ncard := by
    have hp : ({0, 2} : Set ℝ).ncard = 2 := Set.ncard_pair (by norm_num)
    exact hp ▸ Set.ncard_le_ncard hsub hfin
  exact ⟨hfin, le_antisymm hle hge⟩

/-- Concrete non-vacuous `n = 1` fewnomial simplex witness `x₀ - 2 = 0`, attaining `Z.ncard = 1` at
`![2]`. -/
example :
    let Cmat : Fin 1 → Fin 2 → ℝ := ![![1, -2]]
    let α : Fin 2 → Fin 1 → ℝ := ![![1], ![0]]
    let Z := {x : Fin 1 → ℝ | (∀ r, 0 < x r) ∧
      (∀ i, ∑ j : Fin 2, Cmat i j * ∏ r : Fin 1, (x r) ^ (α j r) = 0) ∧
      (fewnomialJacMatrix Cmat α x).det ≠ 0}
    Z.Finite ∧ Z.ncard = 1 := by
  intro Cmat α Z
  rcases ncard_nondegPosZeros_fewnomialSimplex_le le_rfl Cmat α with ⟨hfin, hle⟩
  have hmem : (![2] : Fin 1 → ℝ) ∈ Z := by
    refine ⟨fun r => by fin_cases r; norm_num, fun i => ?_, ?_⟩
    · fin_cases i
      simp [Cmat, α, Fin.sum_univ_two]
    · simp [fewnomialJacMatrix, Cmat, α, Fin.sum_univ_two]
  have hge : 1 ≤ Z.ncard := by
    have hs : ({(![2] : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)).ncard = 1 := Set.ncard_singleton _
    exact hs.symm.le.trans (Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hmem) hfin)
  exact ⟨hfin, le_antisymm hle hge⟩

/-- Concrete non-vacuous `n = 1` real-exponent and `MvPolynomial` circuit witnesses on
`X₀^2 - 3 X₀ + 2`, attaining `Z.ncard = 2` at `{![1], ![2]}`, plus `n = 3` attainment check. -/
example :
    let Cmat : Fin 1 → Fin 3 → ℝ := ![![1, -3, 2]]
    let α : Fin 3 → Fin 1 → ℝ := ![![2], ![1], ![0]]
    let P : Fin 1 → MvPolynomial (Fin 1) ℝ := ![X 0 ^ 2 - C 3 * X 0 + C 2]
    let Zf := {x : Fin 1 → ℝ | (∀ r, 0 < x r) ∧
      (∀ i, ∑ j : Fin 3, Cmat i j * ∏ r : Fin 1, (x r) ^ (α j r) = 0) ∧
      (fewnomialJacMatrix Cmat α x).det ≠ 0}
    let Zp := {x : Fin 1 → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (P i) = 0) ∧
      ((jacobianMatrix P).map (eval x)).det ≠ 0}
    Zf.ncard = 2 ∧ Zp.ncard = 2 ∧
    ∃ (P₃ : Fin 3 → MvPolynomial (Fin 3) ℝ) (S₃ : Finset (Fin 3 →₀ ℕ)),
      S₃.card = 5 ∧
      {x : Fin 3 → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (P₃ i) = 0) ∧
        ((jacobianMatrix P₃).map (eval x)).det ≠ 0}.ncard = 4 := by
  intro Cmat α P Zf Zp
  let S : Finset (Fin 1 →₀ ℕ) := {0, Finsupp.single 0 1, Finsupp.single 0 2}
  rcases ncard_nondegPosZeros_fewnomialCircuit_le le_rfl Cmat α with ⟨hZf_fin, hZf_le⟩
  have hsupp : ∀ i, (P i).support ⊆ S := by
    intro i m hm
    fin_cases i
    simp only [P, Matrix.cons_val_fin_one, mem_support_iff] at hm
    have hm_eq : m = Finsupp.single 0 (m 0) := by
      refine Finsupp.ext fun r => ?_
      fin_cases r
      simp
    rcases (show m 0 = 0 ∨ m 0 = 1 ∨ m 0 = 2 ∨ (m 0 ≠ 0 ∧ m 0 ≠ 1 ∧ m 0 ≠ 2) by omega) with
      h0 | h1 | h2 | ⟨h0, h1, h2⟩
    · rw [hm_eq, h0]; simp [S]
    · rw [hm_eq, h1]; simp [S]
    · rw [hm_eq, h2]; simp [S]
    · exfalso
      apply hm
      have ne0 : m ≠ 0 := fun h => h0 (by simp [h])
      have ne1 : m ≠ Finsupp.single 0 1 := fun h => h1 (by simp [h])
      have ne2 : m ≠ Finsupp.single 0 2 := fun h => h2 (by simp [h])
      simp [coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, ne0.symm, ne1.symm, ne2.symm]
  have hScard : S.card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  rcases ncard_nondegPosZeros_mvPolyCircuit_le le_rfl P S hsupp hScard with ⟨hZp_fin, hZp_le⟩
  have hne12 : (![1] : Fin 1 → ℝ) ≠ ![2] := fun h => by
    have h0 := congr_fun h 0
    norm_num at h0
  have hf1 : (![1] : Fin 1 → ℝ) ∈ Zf := by
    refine ⟨fun r => by fin_cases r; norm_num, fun i => ?_, ?_⟩
    · fin_cases i
      simp [Cmat, α, Fin.sum_univ_three]
      norm_num
    · simp [fewnomialJacMatrix, Cmat, α, Fin.sum_univ_three]
      norm_num
  have hf2 : (![2] : Fin 1 → ℝ) ∈ Zf := by
    refine ⟨fun r => by fin_cases r; norm_num, fun i => ?_, ?_⟩
    · fin_cases i
      simp [Cmat, α, Fin.sum_univ_three]
      norm_num
    · simp [fewnomialJacMatrix, Cmat, α, Fin.sum_univ_three]
      norm_num
  have hp1 : (![1] : Fin 1 → ℝ) ∈ Zp := by
    refine ⟨fun r => by fin_cases r; norm_num, fun i => by fin_cases i; simp [P]; norm_num, ?_⟩
    simp [Matrix.map_apply, jacobianMatrix, P, sq, pderiv_X]
    norm_num
  have hp2 : (![2] : Fin 1 → ℝ) ∈ Zp := by
    refine ⟨fun r => by fin_cases r; norm_num, fun i => by fin_cases i; simp [P]; norm_num, ?_⟩
    simp [Matrix.map_apply, jacobianMatrix, P, sq, pderiv_X]
    norm_num
  have hpair : ({(![1] : Fin 1 → ℝ), ![2]} : Set (Fin 1 → ℝ)).ncard = 2 := Set.ncard_pair hne12
  have hZf_ge : 2 ≤ Zf.ncard := by
    refine hpair ▸ Set.ncard_le_ncard ?_ hZf_fin
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hf1, hf2⟩
  have hZp_ge : 2 ≤ Zp.ncard := by
    refine hpair ▸ Set.ncard_le_ncard ?_ hZp_fin
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hp1, hp2⟩
  obtain ⟨P₃, S₃, _, hS₃, _, hZ₃, _⟩ := exists_mvPolyCircuit_nondegPosZeros_eq 3 (by omega)
  exact ⟨le_antisymm hZf_le hZf_ge, le_antisymm hZp_le hZp_ge, P₃, S₃, hS₃, hZ₃⟩

/-- Concrete non-vacuous Beta trinomial, bivariate real-exponent trinomial, DRRS `= 5`, and
`n = 4, 5` Kushnirenko refutation checks (`25 > 16`, `50 > 32`). -/
example :
    let c : Fin 3 → ℝ := ![1, -1, 3 / 16]
    let a : Fin 3 → ℝ := ![2, 1, 0]
    let b : Fin 3 → ℝ := ![0, 0, 0]
    let Zb := {w : ℝ | 0 < w ∧ w < 1 ∧ ∑ i : Fin 3, c i * w ^ (a i) * (1 - w) ^ (b i) = 0}
    let c₀ : Fin 3 → ℝ := ![1, -2, 0]
    let a₀ : Fin 3 → ℝ := ![1, 0, 0]
    let b₀ : Fin 3 → ℝ := ![0, 0, 0]
    let c₁ : Fin 3 → ℝ := ![1, -3, 2]
    let a₁ : Fin 3 → ℝ := ![0, 0, 0]
    let b₁ : Fin 3 → ℝ := ![2, 1, 0]
    let f₀ := fun x : Fin 2 → ℝ => ∑ j : Fin 3, c₀ j * (x 0) ^ (a₀ j) * (x 1) ^ (b₀ j)
    let f₁ := fun x : Fin 2 → ℝ => ∑ j : Fin 3, c₁ j * (x 0) ^ (a₁ j) * (x 1) ^ (b₁ j)
    let detJ := fun x : Fin 2 → ℝ =>
      (∑ j, c₀ j * a₀ j * (x 0)⁻¹ * (x 0) ^ (a₀ j) * (x 1) ^ (b₀ j)) *
        (∑ j, c₁ j * b₁ j * (x 1)⁻¹ * (x 0) ^ (a₁ j) * (x 1) ^ (b₁ j)) -
      (∑ j, c₀ j * b₀ j * (x 1)⁻¹ * (x 0) ^ (a₀ j) * (x 1) ^ (b₀ j)) *
        (∑ j, c₁ j * a₁ j * (x 0)⁻¹ * (x 0) ^ (a₁ j) * (x 1) ^ (b₁ j))
    let Zt := {x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1 ∧ f₀ x = 0 ∧ f₁ x = 0 ∧ detJ x ≠ 0}
    eval (![1, 1] : Fin 2 → ℝ) (drrsTrinomialSys 0) = 44 / 31 ∧
    2 ≤ Zb.ncard ∧ Zb.ncard ≤ 5 ∧
    2 ≤ Zt.ncard ∧ Zt.ncard ≤ 5 ∧
    {x : Fin 2 → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (drrsTrinomialSys i) = 0) ∧
      ((jacobianMatrix drrsTrinomialSys).map (eval x)).det ≠ 0}.ncard = 5 ∧
    (∃ P₄ : Fin 4 → MvPolynomial (Fin 4) ℝ, (∀ i, (P₄ i).support.card ≤ 3) ∧
      {x : Fin 4 → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (P₄ i) = 0) ∧
        ((jacobianMatrix P₄).map (eval x)).det ≠ 0}.ncard = 25) ∧
    (∃ P₅ : Fin 5 → MvPolynomial (Fin 5) ℝ, (∀ i, (P₅ i).support.card ≤ 3) ∧
      {x : Fin 5 → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (P₅ i) = 0) ∧
        ((jacobianMatrix P₅).map (eval x)).det ≠ 0}.ncard = 50) := by
  intro c a b Zb c₀ a₀ b₀ c₁ a₁ b₁ f₀ f₁ detJ Zt
  have hne : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 ∧
      ∑ i : Fin 3, c i * w₀ ^ (a i) * (1 - w₀) ^ (b i) ≠ 0 := by
    refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    rw [Fin.sum_univ_three]
    simp only [c, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Real.rpow_zero, Real.rpow_one, Real.rpow_two]
    norm_num
  rcases ncard_zeros_betaTrinomial_le c a b hne with ⟨hZb_fin, hZb_le⟩
  have hb1 : (1 / 4 : ℝ) ∈ Zb := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [Fin.sum_univ_three]
    simp only [c, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Real.rpow_zero, Real.rpow_one, Real.rpow_two]
    norm_num
  have hb2 : (3 / 4 : ℝ) ∈ Zb := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [Fin.sum_univ_three]
    simp only [c, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Real.rpow_zero, Real.rpow_one, Real.rpow_two]
    norm_num
  have hZb_ge : 2 ≤ Zb.ncard := by
    have hp : ({(1 / 4 : ℝ), 3 / 4} : Set ℝ).ncard = 2 := Set.ncard_pair (by norm_num)
    refine hp ▸ Set.ncard_le_ncard ?_ hZb_fin
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hb1, hb2⟩
  rcases ncard_nondegPosZeros_bivariateTrinomials_le c₀ a₀ b₀ c₁ a₁ b₁ with ⟨hZt_fin, hZt_le⟩
  have ht1 : (![2, 1] : Fin 2 → ℝ) ∈ Zt := by
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
    · simp only [f₀, f₁, detJ, c₀, a₀, b₀, c₁, a₁, b₁, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Real.rpow_zero, Real.rpow_one, Real.rpow_two]
      norm_num
  have ht2 : (![2, 2] : Fin 2 → ℝ) ∈ Zt := by
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
    · simp only [f₀, f₁, detJ, c₀, a₀, b₀, c₁, a₁, b₁, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Real.rpow_zero, Real.rpow_one, Real.rpow_two]
      norm_num
  have hne_t : (![2, 1] : Fin 2 → ℝ) ≠ ![2, 2] := fun h => by
    have h1 := congr_fun h 1
    norm_num at h1
  have hZt_ge : 2 ≤ Zt.ncard := by
    have hp : ({(![2, 1] : Fin 2 → ℝ), ![2, 2]} : Set (Fin 2 → ℝ)).ncard = 2 :=
      Set.ncard_pair hne_t
    refine hp.symm.le.trans (Set.ncard_le_ncard ?_ hZt_fin)
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨ht1, ht2⟩
  rcases drrsTrinomialSys_nondegPosZeros_eq_five with ⟨_, _, hdrrs5⟩
  obtain ⟨P₄, hP₄s, _, _, hP₄c⟩ := exists_mvPolyTrinomialSys_nondegPosZeros_eq 4 (by omega)
  obtain ⟨P₅, hP₅s, _, _, hP₅c⟩ := exists_mvPolyTrinomialSys_nondegPosZeros_eq 5 (by omega)
  refine ⟨by simp [drrsTrinomialSys], hZb_ge, hZb_le, hZt_ge, hZt_le, hdrrs5,
    ⟨P₄, hP₄s, by simpa using hP₄c⟩, ⟨P₅, hP₅s, by simpa using hP₅c⟩⟩

/--
info: 'MvPolynomial.ncard_zeros_galeLogMaster_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MvPolynomial.ncard_zeros_galeLogMaster_le

/--
info: 'MvPolynomial.ncard_nondegPosZeros_fewnomialSimplex_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MvPolynomial.ncard_nondegPosZeros_fewnomialSimplex_le

/--
info: 'MvPolynomial.ncard_nondegPosZeros_fewnomialCircuit_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MvPolynomial.ncard_nondegPosZeros_fewnomialCircuit_le

/--
info: 'MvPolynomial.ncard_nondegPosZeros_mvPolyCircuit_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MvPolynomial.ncard_nondegPosZeros_mvPolyCircuit_le

/--
info: 'MvPolynomial.exists_mvPolyCircuit_nondegPosZeros_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MvPolynomial.exists_mvPolyCircuit_nondegPosZeros_eq

/--
info: 'MvPolynomial.ncard_zeros_betaTrinomial_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MvPolynomial.ncard_zeros_betaTrinomial_le

/--
info: 'MvPolynomial.ncard_nondegPosZeros_bivariateTrinomials_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MvPolynomial.ncard_nondegPosZeros_bivariateTrinomials_le

/--
info: 'MvPolynomial.drrsTrinomialSys_nondegPosZeros_eq_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MvPolynomial.drrsTrinomialSys_nondegPosZeros_eq_five

/--
info: 'MvPolynomial.exists_mvPolyTrinomialSys_nondegPosZeros_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MvPolynomial.exists_mvPolyTrinomialSys_nondegPosZeros_eq

end CslibFrontierTests.Foundations.Algebra.MvPolynomial.FewnomialCircuitsAndTrinomials
