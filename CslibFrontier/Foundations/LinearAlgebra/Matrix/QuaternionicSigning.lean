/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.QuaternionicInterlacing

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quaternionic Symplectic Rank-Two Matrix Signing Bound

Establishes the quaternionic matrix signing bound `exists_quaternionic_signing_lambda_max_lt`:
for `u₁, ..., u_m, v₁, ..., v_m ∈ ℍ^d` with `∑ₑ χ(uₑ uₑ* + vₑ vₑ*) = I_{2d}` and
`‖uₑ‖₂² + ‖vₑ‖₂² ≤ δ ∈ (0, 1/2]`, there exists `σ ∈ {±1}^m` with
`λ_max(∑ₑ σₑ χ(uₑ vₑ* + vₑ uₑ*)) ≤ 2√(δ(1 - δ))`, strict whenever `δ < 1 / 2`.
Each `χ(uₑ uₑ*)` has complex rank `≤ 2` (quaternionic rank `≤ 1`).

## Main results

* `Cslib.QuatMatrix.exists_quaternionic_signing_lambda_max_lt`: quaternionic matrix signing bound
  via specialization of `exists_quaternionic_interlacing_lambda_min_gt`.
-/

public section

namespace Cslib.QuatMatrix

open _root_.Matrix Finset Cslib.InterlacingFamilies
open scoped BigOperators ComplexOrder

section QuaternionicSigning

private theorem eigenvalue_lt_of_sub_posDef {N : Type*} [Fintype N] [DecidableEq N]
    {B : Matrix N N ℂ} (hB : B.IsHermitian) {μ : ℝ} (hPD : ((μ : ℂ) • 1 - B).PosDef) (k : N) :
    hB.eigenvalues k < μ := by
  let v : N → ℂ := ⇑(hB.eigenvectorBasis k)
  have hv_dot : star v ⬝ᵥ v = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hB.eigenvectorBasis.orthonormal.1 k]
    simp
  have hv0 : v ≠ 0 := fun h => by have := hv_dot; simp [h] at this
  have hpos := hPD.re_dotProduct_pos hv0
  have hcalc : star v ⬝ᵥ (((μ : ℂ) • (1 : Matrix N N ℂ) - B) *ᵥ v) =
      (μ : ℂ) * (star v ⬝ᵥ v) - star v ⬝ᵥ (B *ᵥ v) := by
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hcalc, hv_dot, mul_one, map_sub, ← Complex.coe_algebraMap, RCLike.ofReal_re,
    ← hB.eigenvalues_eq k] at hpos
  linarith

private theorem eigenvalue_le_of_sub_posSemidef {N : Type*} [Fintype N] [DecidableEq N]
    {B : Matrix N N ℂ} (hB : B.IsHermitian) (hPSD : ((1 : Matrix N N ℂ) - B).PosSemidef)
    (k : N) : hB.eigenvalues k ≤ 1 := by
  let v : N → ℂ := ⇑(hB.eigenvectorBasis k)
  have hv_dot : star v ⬝ᵥ v = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hB.eigenvectorBasis.orthonormal.1 k]
    simp
  have hnn := hPSD.re_dotProduct_nonneg v
  rw [sub_mulVec, dotProduct_sub, one_mulVec, hv_dot, map_sub, RCLike.one_re,
    ← hB.eigenvalues_eq k] at hnn
  linarith

private theorem quatOuter_sub_smul {d : ℕ} (σ : ℝ) (hσ : σ ^ 2 = 1)
    (u v : Fin d → Quaternion ℝ) :
    quatOuter (u - σ • v) (u - σ • v) =
      quatOuter u u + quatOuter v v - σ • (quatOuter u v + quatOuter v u) := by
  have hs (q : Quaternion ℝ) : star (σ • q) = σ • star q := by
    ext <;> simp
  refine Matrix.ext fun i j => ?_
  simp only [quatOuter, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Pi.sub_apply, Pi.smul_apply, star_sub, hs, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_add, smul_smul, ← sq, hσ, one_smul]
  abel

private theorem quat_normSq_parallelogram (x y : Quaternion ℝ) :
    Quaternion.normSq (x - y) + Quaternion.normSq (x + y) =
      2 * (Quaternion.normSq x + Quaternion.normSq y) := by
  simp [Quaternion.normSq_def]; ring

private theorem quatOuter_pm_sum {d : ℕ} (a b : Fin d → Quaternion ℝ) :
    quatOuter (a - b) (a - b) + quatOuter (a + b) (a + b) =
      (2 : ℝ) • (quatOuter a a + quatOuter b b) := by
  rw [show a - b = a - (1 : ℝ) • b by simp, quatOuter_sub_smul 1 (one_pow 2),
    show a + b = a - (-1 : ℝ) • b by simp, quatOuter_sub_smul (-1) (by norm_num)]
  refine Matrix.ext fun i j => ?_; simp; module

private theorem chiMat_quatOuter_pm_sub {d m : ℕ} (u v : Fin m → Fin d → Quaternion ℝ)
    (g : Fin m → Bool)
    (hsum : ∑ e : Fin m, chiMat (quatOuter (u e) (u e) + quatOuter (v e) (v e)) = 1) :
    let vec : Fin m → Bool → Fin d → Quaternion ℝ := fun e b => if b then u e - v e else u e + v e
    let σ : Fin m → ℝ := fun e => if g e then 1 else -1
    chiMat (∑ e : Fin m, quatOuter (vec e (g e)) (vec e (g e))) =
      1 - chiMat (∑ e : Fin m, σ e • (quatOuter (u e) (v e) + quatOuter (v e) (u e))) := by
  intro vec σ; rw [← hsum]; simp only [chiMat_sum, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [← chiMat_sub]; congr 1
  by_cases hb : g e
  · simp only [σ, vec, hb, ↓reduceIte]
    rw [show u e - v e = u e - (1 : ℝ) • v e by simp, quatOuter_sub_smul 1 (one_pow 2)]
  · simp only [σ, vec, hb, Bool.false_eq_true, ↓reduceIte]
    rw [show u e + v e = u e - (-1 : ℝ) • v e by simp, quatOuter_sub_smul (-1) (by norm_num)]

/-- **Quaternionic matrix signing bound**: given vectors `u₁, ..., u_m, v₁, ..., v_m ∈ ℍ^d`
with `∑ₑ χ(uₑ uₑ* + vₑ vₑ*) = I_{2d}` and `‖uₑ‖₂² + ‖vₑ‖₂² ≤ δ ∈ (0, 1/2]`, there exists a sign
vector `σ ∈ {±1}^m` such that `λ_max(∑ₑ σₑ χ(uₑ vₑ* + vₑ uₑ*)) ≤ 2√(δ(1 - δ))`, with strict
inequality whenever `δ < 1 / 2`. -/
theorem exists_quaternionic_signing_lambda_max_lt {d m : ℕ} (hd : 0 < d)
    (u v : Fin m → Fin d → Quaternion ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hsum : ∑ e : Fin m, chiMat (quatOuter (u e) (u e) + quatOuter (v e) (v e)) = 1)
    (hnorm : ∀ e : Fin m, ∑ j : Fin d,
      (Quaternion.normSq (u e j) + Quaternion.normSq (v e j)) ≤ δ) :
    ∃ σ : Fin m → ℝ, (∀ e, σ e = 1 ∨ σ e = -1) ∧
      let A := ∑ e : Fin m, σ e • (quatOuter (u e) (v e) + quatOuter (v e) (u e))
      ∀ (hA : IsQuatHerm A) (k : Fin (2 * d)),
        (hA.isHermitian).eigenvalues k ≤ 2 * Real.sqrt (δ * (1 - δ)) ∧
          (δ < 1 / 2 → (hA.isHermitian).eigenvalues k < 2 * Real.sqrt (δ * (1 - δ))) := by
  by_cases hhalf : δ = 1 / 2
  · refine ⟨fun _ => 1, fun _ => Or.inl rfl, fun hA k => ?_⟩
    have hPSD : ((1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) - chiMat (∑ e : Fin m,
        (1 : ℝ) • (quatOuter (u e) (v e) + quatOuter (v e) (u e)))).PosSemidef := by
      have heq : (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) - chiMat (∑ e : Fin m, (1 : ℝ) •
          (quatOuter (u e) (v e) + quatOuter (v e) (u e))) =
          ∑ e : Fin m, chiMat (quatOuter (u e - v e) (u e - v e)) := by
        rw [← hsum, chiMat_sum, ← Finset.sum_sub_distrib]
        exact sum_congr rfl fun e _ => by
          rw [← chiMat_sub, show u e - v e = u e - (1 : ℝ) • v e by simp,
            quatOuter_sub_smul 1 (one_pow 2)]
      rw [heq]; exact Matrix.posSemidef_sum univ fun e _ => chiMat_quatOuter_posSemidef _
    have hsq : 2 * Real.sqrt (δ * (1 - δ)) = 1 := by
      rw [hhalf, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; norm_num
    exact ⟨(eigenvalue_le_of_sub_posSemidef hA.isHermitian hPSD k).trans_eq hsq.symm,
      fun hlt => absurd hhalf hlt.ne⟩
  · have hδlt : δ < 1 / 2 := lt_of_le_of_ne hδ1 hhalf
    let vec : Fin m → Bool → Fin d → Quaternion ℝ := fun e b => if b then u e - v e else u e + v e
    have hsum' : ∑ e : Fin m, ∑ b : Bool,
        (1 / 2 : ℝ) • chiMat (quatOuter (vec e b) (vec e b)) = 1 := by
      have hch (r : ℝ) (M : Matrix (Fin d) (Fin d) (Quaternion ℝ)) :
          r • chiMat M = chiMat (r • M) := by rw [chiMat_smul]; rfl
      rw [← hsum]; refine sum_congr rfl fun e _ => ?_
      simp only [Fintype.sum_bool, vec, ↓reduceIte, Bool.false_eq_true, hch, ← chiMat_add,
        ← smul_add, quatOuter_pm_sum, smul_smul]; norm_num
    have htr' : ∀ e : Fin m, ∑ b : Bool,
        (1 / 2 : ℝ) * (∑ j : Fin d, Quaternion.normSq (vec e b j)) ≤ δ := fun e => by
      simp only [Fintype.sum_bool, vec, ↓reduceIte, Bool.false_eq_true, ← mul_add]
      rw [← sum_add_distrib]
      simp_rw [Pi.sub_apply, Pi.add_apply, quat_normSq_parallelogram]
      rw [← Finset.mul_sum]; linarith [hnorm e]
    obtain ⟨g, _, hmin⟩ := exists_quaternionic_interlacing_lambda_min_gt hd
      (fun _ _ => (1 / 2 : ℝ)) (fun _ _ => by norm_num) (fun _ => by simp) vec hδ0 hδlt hsum' htr'
    let σ : Fin m → ℝ := fun e => if g e then 1 else -1
    refine ⟨σ, fun e => by by_cases hb : g e <;> simp [σ, hb], fun hA k => ?_⟩
    let W := ∑ e : Fin m, quatOuter (vec e (g e)) (vec e (g e))
    have hW : IsQuatHerm W := isQuatHerm_sum univ fun e _ => isQuatHerm_quatOuter _
    have hsub_eq : ((2 * Real.sqrt (δ * (1 - δ)) : ℝ) : ℂ) • (1 : Matrix (Fin (2 * d))
        (Fin (2 * d)) ℂ) - chiMat (∑ e : Fin m, σ e • (quatOuter (u e) (v e) +
        quatOuter (v e) (u e))) =
        chiMat W - ((1 - 2 * Real.sqrt (δ * (1 - δ)) : ℝ) : ℂ) • 1 := by
      rw [show chiMat W = 1 - chiMat (∑ e : Fin m, σ e • (quatOuter (u e) (v e) +
        quatOuter (v e) (u e))) from chiMat_quatOuter_pm_sub u v g hsum]
      ext a b; simp; ring
    have hW_lt : 1 - 2 * Real.sqrt (δ * (1 - δ)) < minRoot (qdetCharPoly W) := by
      obtain ⟨j, hj⟩ := (qdetCharPoly_spec hW).2.2.2.1 _
        (mem_roots_minRoot_and_maxRoot (qdetCharPoly_spec hW).2.1
          (by rw [(qdetCharPoly_spec hW).2.2.1]; omega)).1
      exact hj ▸ hmin hW j
    have hlt := eigenvalue_lt_of_sub_posDef hA.isHermitian
      (hsub_eq ▸ posDef_chiMat_of_lt_minRoot hW hW_lt) k
    exact ⟨hlt.le, fun _ => hlt⟩

end QuaternionicSigning

end Cslib.QuatMatrix
