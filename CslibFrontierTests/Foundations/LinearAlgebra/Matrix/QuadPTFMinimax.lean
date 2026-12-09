/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.QuadPTFMinimax
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for Quadratic PTF Energy-to-Margin Minimax Duality

Exercises nontrivial feasible and infeasible witnesses, exact minimax attainment, and
standard-axiom checks for all headline theorems in
`CslibFrontier.Foundations.LinearAlgebra.Matrix.QuadPTFMinimax`.
-/

public section

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.QuadPTFMinimax

open _root_.Matrix Cslib.BitString Cslib.QuadPTF Convexity Finset
open scoped MatrixOrder

/-- Positive witness: `id : Bool → Bool` over `Φ b = ![1, signVal b]` achieves exact minimax
ratio `optQuadRatio Φ id = 1` and `minQuadSpecCorr Φ id = 1`. -/
example :
    let boolFeature : Bool → (Fin 2 → ℝ) := fun b => ![1, signVal b]
    optQuadRatio boolFeature id = 1 ∧ minQuadSpecCorr boolFeature id = 1 := by
  intro boolFeature
  let P : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec ![1, 1] ![1, 1]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec ![1, -1] ![1, -1]
  have hP : P.PosSemidef := by
    simpa [P] using Matrix.posSemidef_vecMulVec_self_star ![(1 : ℝ), 1]
  have hQ : Q.PosSemidef := by
    simpa [Q] using Matrix.posSemidef_vecMulVec_self_star ![(1 : ℝ), -1]
  have hB : -((P + Q)) ≤ P - Q ∧ P - Q ≤ P + Q := by
    rw [Matrix.le_iff, Matrix.le_iff]
    constructor
    · rw [sub_neg_eq_add, show (P - Q) + (P + Q) = (2 : ℝ) • P by ext i j; simp; ring]
      exact hP.smul (by norm_num)
    · rw [show P + Q - (P - Q) = (2 : ℝ) • Q by ext i j; simp; ring]
      exact hQ.smul (by norm_num)
  have hm : ∀ b : Bool, 0 < signVal (id b) * (boolFeature b ⬝ᵥ ((P - Q) *ᵥ boolFeature b)) := by
    intro b
    cases b <;> simp [P, Q, boolFeature, dotProduct, mulVec, Fin.sum_univ_two]
  have hr : ∀ b : Bool,
      boolFeature b ⬝ᵥ ((P + Q) *ᵥ boolFeature b) ≤
        1 * (signVal (id b) * (boolFeature b ⬝ᵥ ((P - Q) *ᵥ boolFeature b))) := by
    intro b
    cases b <;> simp [P, Q, boolFeature, dotProduct, mulVec, Fin.sum_univ_two]
  obtain ⟨cert⟩ := quadPTFCert_of_loewner hB.1 hB.2 hm hr
  have hopt_le : optQuadRatio boolFeature id ≤ 1 := optQuadRatio_le_of_cert le_rfl ⟨cert⟩
  have hle_opt : 1 ≤ optQuadRatio boolFeature id :=
    le_optQuadRatio ⟨1, le_rfl, ⟨cert⟩⟩ fun _ hρ _ => hρ
  have hmin_ge : 1 ≤ minQuadSpecCorr boolFeature id := by
    obtain ⟨μ₀, -, heq⟩ := exists_isMin_quadSpecCorr boolFeature id
    rw [heq]
    simpa using weak_duality_quadPTF cert μ₀
  have hmin_le : minQuadSpecCorr boolFeature id ≤ 1 := (minQuadSpecCorr_mem_Icc _ _).2
  exact ⟨le_antisymm hopt_le hle_opt, le_antisymm hmin_le hmin_ge⟩

/-- Negative witness: `id : Bool → Bool` over constant `Φ _ _ = 1` has zero signed correlation
under uniform `μ`, so `¬ HasQuadPTF (fun _ _ => 1) id`. -/
example : ¬ HasQuadPTF (fun (_ : Bool) (_ : Fin 1) => (1 : ℝ)) id := by
  rw [hasQuadPTF_iff_forall_signedCorrMatrix_ne_zero]
  push Not
  refine ⟨StdSimplex.ofFintype (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num), ?_⟩
  ext i j
  fin_cases i; fin_cases j
  simp [signedCorrMatrix, StdSimplex.weights_ofFintype, vecMulVec]

/--
info: 'Cslib.QuadPTF.QuadPTFCert.one_le_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuadPTF.QuadPTFCert.one_le_ratio

/--
info: 'Cslib.QuadPTF.quadPTFCert_of_loewner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuadPTF.quadPTFCert_of_loewner

/--
info: 'Cslib.QuadPTF.quadSpecCorr_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuadPTF.quadSpecCorr_mem_Icc

/--
info: 'Cslib.QuadPTF.quadSpecCorr_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuadPTF.quadSpecCorr_attained

/--
info: 'Cslib.QuadPTF.quadSpecCorr_le_of_loewner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuadPTF.quadSpecCorr_le_of_loewner

/--
info: 'Cslib.QuadPTF.exists_isMin_quadSpecCorr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuadPTF.exists_isMin_quadSpecCorr

/--
info: 'Cslib.QuadPTF.minQuadSpecCorr_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuadPTF.minQuadSpecCorr_mem_Icc

/--
info: 'Cslib.QuadPTF.weak_duality_quadPTF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuadPTF.weak_duality_quadPTF

/--
info: 'Cslib.QuadPTF.strong_duality_quadPTF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuadPTF.strong_duality_quadPTF

/--
info: 'Cslib.QuadPTF.optQuadRatio_le_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuadPTF.optQuadRatio_le_of_cert

/--
info: 'Cslib.QuadPTF.le_optQuadRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuadPTF.le_optQuadRatio

/--
info: 'Cslib.QuadPTF.minQuadSpecCorr_inv_eq_optQuadRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuadPTF.minQuadSpecCorr_inv_eq_optQuadRatio

/--
info: 'Cslib.QuadPTF.hasQuadPTF_iff_minQuadSpecCorr_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuadPTF.hasQuadPTF_iff_minQuadSpecCorr_pos

/--
info: 'Cslib.QuadPTF.hasQuadPTF_iff_forall_signedCorrMatrix_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuadPTF.hasQuadPTF_iff_forall_signedCorrMatrix_ne_zero

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.QuadPTFMinimax
