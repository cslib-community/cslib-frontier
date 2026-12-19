/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.JordanProjectors
public import CslibFrontier.Foundations.Quantum.Walk.SzegedyWalk.Decomposition
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Szegedy Quantum Walk: `λ = ±1` Eigenspaces, 2D Jordan Planes, and Projector Bridge

Characterizes the `λ = ±1` eigenspaces of `szegedyWalk P` and `szegedyStep P`, derives exact
`T`-step 2D Jordan-plane rotations (`jordanOrtho`), builds the canonical `ProjectorPair`
(`szegedyProjectorPair P`) and Marriott–Watrous spectral mixture, and establishes exact block
dimensions and cross-block orthogonality for `szegedySpanBlock`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Matrix ComplexOrder Cslib.Quantum
open Cslib.Probability

public section

namespace Cslib.Quantum

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem star_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (u : n → ℂ) (v : m → ℂ) :
    star (M.mulVec u) ⬝ᵥ v = star u ⬝ᵥ Mᴴ.mulVec v := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]

/-! ### Exact `λ = ±1` eigenspace characterizations -/

/-- A vector `ψ` is fixed by `szegedyWalk P` if and only if `Π_A ψ = Π_B ψ`. -/
theorem szegedyWalk_mulVec_eq_self_iff_projA_eq_projB (P : MarkovChain V) (ψ : V × V → ℂ) :
    szegedyWalk P *ᵥ ψ = ψ ↔ szegedyProjA P *ᵥ ψ = szegedyProjB P *ᵥ ψ := by
  have hR : szegedyWalk P *ᵥ ψ = ψ ↔ szegedyRefA P *ᵥ ψ = szegedyRefB P *ᵥ ψ :=
    ⟨fun h => by simpa only [szegedyWalk, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        szegedyRefB_mul_self, Matrix.one_mul] using congrArg (szegedyRefB P).mulVec h,
     fun h => by rw [szegedyWalk, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_mulVec,
        szegedyRefB_mul_self, Matrix.one_mulVec]⟩
  rw [hR, szegedyRefA, szegedyRefB, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, sub_left_inj]
  exact ⟨fun h => funext fun p => mul_left_cancel₀ two_ne_zero (congrFun h p),
    congrArg ((2 : ℂ) • ·)⟩

/-- Complete orthogonal decomposition of the `λ = 1` eigenspace of `szegedyWalk P`. -/
theorem szegedyWalk_eigenspace_one_decomp (P : MarkovChain V) {ψ : V × V → ℂ}
    (hψ : szegedyWalk P *ᵥ ψ = ψ) :
    ∃ (ψ_perp : V × V → ℂ) (v_pos v_neg : V → ℂ),
      ψ = ψ_perp + szegedyIsometryA P *ᵥ v_pos + szegedyIsometryA P *ᵥ v_neg ∧
      (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 ∧ (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 ∧
      discriminantC P *ᵥ v_pos = v_pos ∧ discriminantC P *ᵥ v_neg = -v_neg ∧
      star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_pos) = 0 ∧
      star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_neg) = 0 ∧
      star (szegedyIsometryA P *ᵥ v_pos) ⬝ᵥ (szegedyIsometryA P *ᵥ v_neg) = 0 := by
  let u := (szegedyIsometryA P)ᴴ *ᵥ ψ
  let w := (szegedyIsometryB P)ᴴ *ᵥ ψ
  have hAuBw : szegedyIsometryA P *ᵥ u = szegedyIsometryB P *ᵥ w := by
    simpa only [u, w, szegedyProjA, szegedyProjB, Matrix.mulVec_mulVec] using
      (szegedyWalk_mulVec_eq_self_iff_projA_eq_projB P ψ).1 hψ
  have huDw : u = discriminantC P *ᵥ w := by
    simpa only [Matrix.mulVec_mulVec, szegedy_simps, Matrix.one_mulVec] using
      congrArg (szegedyIsometryA P)ᴴ.mulVec hAuBw
  have hwDu : w = discriminantC P *ᵥ u := by
    simpa only [Matrix.mulVec_mulVec, szegedy_simps, Matrix.one_mulVec] using
      (congrArg (szegedyIsometryB P)ᴴ.mulVec hAuBw).symm
  have hD2u : discriminantC P *ᵥ (discriminantC P *ᵥ u) = u := by rw [← hwDu, ← huDw]
  let ψ_perp := ψ - szegedyIsometryA P *ᵥ u
  let v_pos := (2 : ℂ)⁻¹ • (u + discriminantC P *ᵥ u)
  let v_neg := (2 : ℂ)⁻¹ • (u - discriminantC P *ᵥ u)
  have hsum_v : v_pos + v_neg = u := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero,
      one_smul]
  have hkerA : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, isometryA_conjTranspose_mul_isometryA,
      Matrix.one_mulVec, sub_self]
  have hkerB : (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, isometryB_conjTranspose_mul_isometryA,
      ← hwDu, sub_self]
  have hvpos : discriminantC P *ᵥ v_pos = v_pos := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, hD2u, add_comm]
  have hvneg : discriminantC P *ᵥ v_neg = -v_neg := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hD2u, ← smul_neg, neg_sub]
  have horth_perp (v : V → ℂ) : star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v) = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose (szegedyIsometryA P), ← star_mulVec_dotProduct,
      hkerA, star_zero, zero_dotProduct]
  have horth3 : star (szegedyIsometryA P *ᵥ v_pos) ⬝ᵥ (szegedyIsometryA P *ᵥ v_neg) = 0 := by
    rw [dotProduct_star_isometryA_mulVec]
    refine self_eq_neg.mp ?_
    conv_lhs => rw [← hvpos]
    rw [star_mulVec_dotProduct, (discriminantC_isHermitian P).eq, hvneg, dotProduct_neg]
  exact ⟨ψ_perp, v_pos, v_neg, by rw [add_assoc, ← Matrix.mulVec_add, hsum_v, sub_add_cancel],
    hkerA, hkerB, hvpos, hvneg, horth_perp v_pos, horth_perp v_neg, horth3⟩

/-- Exact characterization of the `λ = 1` eigenspace of `szegedyWalk P`. -/
theorem szegedyWalk_eigenspace_one_iff (P : MarkovChain V) (ψ : V × V → ℂ) :
    szegedyWalk P *ᵥ ψ = ψ ↔
      ∃ (ψ_perp : V × V → ℂ) (v_pos v_neg : V → ℂ),
        ψ = ψ_perp + szegedyIsometryA P *ᵥ v_pos + szegedyIsometryA P *ᵥ v_neg ∧
        (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 ∧ (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 ∧
        discriminantC P *ᵥ v_pos = v_pos ∧ discriminantC P *ᵥ v_neg = -v_neg ∧
        star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_pos) = 0 ∧
        star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_neg) = 0 ∧
        star (szegedyIsometryA P *ᵥ v_pos) ⬝ᵥ (szegedyIsometryA P *ᵥ v_neg) = 0 :=
  ⟨szegedyWalk_eigenspace_one_decomp P, by
    rintro ⟨ψ_perp, v_pos, v_neg, rfl, hkerA, hkerB, hvpos, hvneg, -, -, -⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_add, szegedyWalk_mulVec_of_inert P hkerA hkerB,
      szegedyWalk_mulVec_liftA_of_eigen_one P hvpos,
      szegedyWalk_mulVec_liftA_of_eigen_neg_one P hvneg]⟩

/-- Uniqueness of the `λ = 1` eigenspace decomposition of `szegedyWalk P`. -/
theorem szegedyWalk_eigenspace_one_decomp_unique (P : MarkovChain V)
    {ψ_perp ψ_perp' : V × V → ℂ} {v_pos v_pos' v_neg v_neg' : V → ℂ}
    (heq : ψ_perp + szegedyIsometryA P *ᵥ v_pos + szegedyIsometryA P *ᵥ v_neg =
      ψ_perp' + szegedyIsometryA P *ᵥ v_pos' + szegedyIsometryA P *ᵥ v_neg')
    (hkerA : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0) (hkerA' : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp' = 0)
    (hpos : discriminantC P *ᵥ v_pos = v_pos) (hpos' : discriminantC P *ᵥ v_pos' = v_pos')
    (hneg : discriminantC P *ᵥ v_neg = -v_neg) (hneg' : discriminantC P *ᵥ v_neg' = -v_neg') :
    ψ_perp = ψ_perp' ∧ v_pos = v_pos' ∧ v_neg = v_neg' := by
  have hsum : v_pos + v_neg = v_pos' + v_neg' := by
    simpa [Matrix.mulVec_add, Matrix.mulVec_mulVec, hkerA, hkerA'] using
      congrArg (szegedyIsometryA P)ᴴ.mulVec heq
  have hdiff : v_pos - v_neg = v_pos' - v_neg' := by
    simpa only [Matrix.mulVec_add, hpos, hpos', hneg, hneg', ← sub_eq_add_neg] using
      congrArg (discriminantC P).mulVec hsum
  have hvpos : v_pos = v_pos' := funext fun x =>
    mul_left_cancel₀ two_ne_zero (by
      have h1 := congrFun hsum x
      have h2 := congrFun hdiff x
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
      linear_combination h1 + h2)
  subst hvpos
  have hvneg : v_neg = v_neg' := add_left_cancel hsum
  subst hvneg
  exact ⟨add_right_cancel (add_right_cancel heq), rfl, rfl⟩

private theorem szegedyStep_eigenspace_sign_iff (P : MarkovChain V) (ψ : V × V → ℂ) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) :
    szegedyStep P *ᵥ ψ = ε • ψ ↔
      ∃ (ψ_perp : V × V → ℂ) (v : V → ℂ),
        ψ = ψ_perp + szegedyIsometryA P *ᵥ v ∧
        (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 ∧ (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 ∧
        szegedySwap V *ᵥ ψ_perp = (-ε) • ψ_perp ∧ discriminantC P *ᵥ v = ε • v ∧
        star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v) = 0 := by
  constructor
  · intro hψ
    have hW : szegedyWalk P *ᵥ ψ = ψ := by
      rw [szegedyWalk_mulVec_of_step_eigen P hψ,
        show ε * ε = 1 by rcases hε with rfl | rfl <;> norm_num, one_smul]
    rcases szegedyWalk_eigenspace_one_decomp P hW with
      ⟨ψ_perp, v_pos, v_neg, hdecomp, hkerA, hkerB, hpos, hneg, horth1, horth2, -⟩
    have hS : -(szegedySwap V *ᵥ ψ_perp) + szegedyIsometryA P *ᵥ v_pos -
        szegedyIsometryA P *ᵥ v_neg =
        ε • (ψ_perp + szegedyIsometryA P *ᵥ v_pos + szegedyIsometryA P *ᵥ v_neg) := by
      have h1 := hψ
      nth_rw 1 [hdecomp] at h1
      rwa [Matrix.mulVec_add, Matrix.mulVec_add, szegedyStep_mulVec_of_kerA P hkerA,
        szegedyStep_mulVec_liftA_of_eigen_one P hpos,
        szegedyStep_mulVec_liftA_of_eigen_neg_one P hneg, ← sub_eq_add_neg, hdecomp] at h1
    have hAproj : v_pos - v_neg = ε • (v_pos + v_neg) := by
      simpa only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, szegedy_simps, Matrix.one_mulVec, hkerA, hkerB, neg_zero,
        zero_add] using congrArg (szegedyIsometryA P)ᴴ.mulVec hS
    have hswap {v : V → ℂ} (hSv : -(szegedySwap V *ᵥ ψ_perp) + ε • (szegedyIsometryA P *ᵥ v) =
        ε • (ψ_perp + szegedyIsometryA P *ᵥ v)) : szegedySwap V *ᵥ ψ_perp = (-ε) • ψ_perp := by
      rw [neg_smul]
      exact neg_eq_iff_eq_neg.1 (add_right_cancel (by rwa [smul_add] at hSv))
    rcases hε with rfl | rfl
    · have hvneg0 : v_neg = 0 := by
        rw [one_smul, sub_eq_add_neg] at hAproj
        exact neg_eq_self.mp (add_left_cancel hAproj)
      simp only [hvneg0, Matrix.mulVec_zero, sub_zero, add_zero] at hS hdecomp
      exact ⟨ψ_perp, v_pos, hdecomp, hkerA, hkerB, hswap (by simpa only [one_smul] using hS),
        by rwa [one_smul], horth1⟩
    · have hvpos0 : v_pos = 0 := by
        rw [neg_one_smul, neg_add, ← sub_eq_add_neg] at hAproj
        exact self_eq_neg.mp (sub_left_inj.mp hAproj)
      simp only [hvpos0, Matrix.mulVec_zero, add_zero, sub_eq_add_neg] at hS hdecomp
      exact ⟨ψ_perp, v_neg, hdecomp, hkerA, hkerB, hswap (by simpa only [neg_one_smul] using hS),
        by rwa [neg_one_smul], horth2⟩
  · rintro ⟨ψ_perp, v, rfl, hkerA, -, hswap, hv, -⟩
    rw [Matrix.mulVec_add, szegedyStep_mulVec_of_kerA P hkerA, hswap, neg_smul, neg_neg, smul_add]
    rcases hε with rfl | rfl
    · simp only [one_smul] at hv ⊢
      rw [szegedyStep_mulVec_liftA_of_eigen_one P hv]
    · simp only [neg_one_smul] at hv ⊢
      rw [szegedyStep_mulVec_liftA_of_eigen_neg_one P hv]

/-- Exact characterization of the `λ = +1` eigenspace of `szegedyStep P`. -/
theorem szegedyStep_eigenspace_one_iff (P : MarkovChain V) (ψ : V × V → ℂ) :
    szegedyStep P *ᵥ ψ = ψ ↔
      ∃ (ψ_perp : V × V → ℂ) (v_pos : V → ℂ),
        ψ = ψ_perp + szegedyIsometryA P *ᵥ v_pos ∧
        (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 ∧ (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 ∧
        szegedySwap V *ᵥ ψ_perp = -ψ_perp ∧ discriminantC P *ᵥ v_pos = v_pos ∧
        star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_pos) = 0 := by
  simpa only [one_smul, neg_one_smul] using szegedyStep_eigenspace_sign_iff P ψ (Or.inl rfl)

/-- Exact characterization of the `λ = -1` eigenspace of `szegedyStep P`. -/
theorem szegedyStep_eigenspace_neg_one_iff (P : MarkovChain V) (ψ : V × V → ℂ) :
    szegedyStep P *ᵥ ψ = -ψ ↔
      ∃ (ψ_perp : V × V → ℂ) (v_neg : V → ℂ),
        ψ = ψ_perp + szegedyIsometryA P *ᵥ v_neg ∧
        (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 ∧ (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 ∧
        szegedySwap V *ᵥ ψ_perp = ψ_perp ∧ discriminantC P *ᵥ v_neg = -v_neg ∧
        star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_neg) = 0 := by
  simpa only [neg_one_smul, neg_neg, one_smul] using
    szegedyStep_eigenspace_sign_iff P ψ (Or.inr rfl)

/-- Uniqueness of the `λ = +1` eigenspace decomposition of `szegedyStep P`. -/
theorem szegedyStep_eigenspace_one_decomp_unique (P : MarkovChain V)
    {ψ_perp ψ_perp' : V × V → ℂ} {v_pos v_pos' : V → ℂ}
    (heq : ψ_perp + szegedyIsometryA P *ᵥ v_pos = ψ_perp' + szegedyIsometryA P *ᵥ v_pos')
    (hkerA : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0) (hkerA' : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp' = 0) :
    ψ_perp = ψ_perp' ∧ v_pos = v_pos' := by
  have hv : v_pos = v_pos' := by
    simpa [Matrix.mulVec_add, Matrix.mulVec_mulVec, hkerA, hkerA'] using
      congrArg (szegedyIsometryA P)ᴴ.mulVec heq
  subst hv
  exact ⟨add_right_cancel heq, rfl⟩

/-- Uniqueness of the `λ = -1` eigenspace decomposition of `szegedyStep P`. -/
theorem szegedyStep_eigenspace_neg_one_decomp_unique (P : MarkovChain V)
    {ψ_perp ψ_perp' : V × V → ℂ} {v_neg v_neg' : V → ℂ}
    (heq : ψ_perp + szegedyIsometryA P *ᵥ v_neg = ψ_perp' + szegedyIsometryA P *ᵥ v_neg')
    (hkerA : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0) (hkerA' : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp' = 0) :
    ψ_perp = ψ_perp' ∧ v_neg = v_neg' :=
  szegedyStep_eigenspace_one_decomp_unique P heq hkerA hkerA'

/-! ### 2D Jordan plane and rotation iteration -/

/-- Orthogonal partner of `A *ᵥ v` in `span {A *ᵥ v, B *ᵥ v}` for eigenangle `θ`. -/
@[expose] noncomputable def jordanOrtho (P : MarkovChain V) (v : V → ℂ) (θ : ℝ) : V × V → ℂ :=
  ((Real.sin θ)⁻¹ : ℂ) •
    (szegedyIsometryB P *ᵥ v - (Real.cos θ : ℂ) • (szegedyIsometryA P *ᵥ v))

/-- Expansion of `B *ᵥ v` in the `(A *ᵥ v, jordanOrtho P v θ)` basis. -/
theorem szegedyIsometryB_mulVec_eq_jordan (P : MarkovChain V) (v : V → ℂ) {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) :
    szegedyIsometryB P *ᵥ v =
      (Real.cos θ : ℂ) • (szegedyIsometryA P *ᵥ v) + (Real.sin θ : ℂ) • jordanOrtho P v θ := by
  rw [jordanOrtho, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hsin), one_smul,
    add_sub_cancel]

private theorem sin_sq_add_cos_sq_C (θ : ℝ) : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.sin_sq_add_cos_sq θ

/-- `A *ᵥ v` and `jordanOrtho P v θ` are orthogonal. -/
theorem star_isometryA_dotProduct_jordanOrtho (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) :
    star (szegedyIsometryA P *ᵥ v) ⬝ᵥ jordanOrtho P v θ = 0 := by
  simp [jordanOrtho, dotProduct_sub, szegedy_simps, hv]

/-- `jordanOrtho P v θ` has the same squared norm as `v`. -/
theorem star_jordanOrtho_dotProduct_self (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) :
    star (jordanOrtho P v θ) ⬝ᵥ jordanOrtho P v θ = star v ⬝ᵥ v := by
  have hj : jordanOrtho P v θ =
      (-((Real.sin θ : ℂ)⁻¹ * (Real.cos θ : ℂ))) • (szegedyIsometryA P *ᵥ v) +
        ((Real.sin θ : ℂ)⁻¹) • (szegedyIsometryB P *ᵥ v) := by
    rw [jordanOrtho, smul_sub, smul_smul, sub_eq_neg_add, neg_smul]
  rw [hj, dotProduct_star_linComb_isometry P hv]
  simp only [star_neg, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
  linear_combination (Real.sin θ : ℂ)⁻¹ ^ 2 * (star v ⬝ᵥ v) * -(sin_sq_add_cos_sq_C θ) +
    ((Real.sin θ : ℂ)⁻¹ * (Real.sin θ : ℂ) + 1) * (star v ⬝ᵥ v) *
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hsin)

/-- For a unit eigenvector `v` of `discriminantC P` with eigenvalue `cos θ` (`sin θ ≠ 0`),
`(A *ᵥ v, jordanOrtho P v θ)` is orthonormal. -/
theorem orthonormal_jordanPlane_of_unit (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v)
    (hunit : star v ⬝ᵥ v = 1) :
    Orthonormal ℂ (fun i : Fin 2 =>
      if i = 0 then WithLp.toLp 2 (szegedyIsometryA P *ᵥ v)
      else WithLp.toLp 2 (jordanOrtho P v θ)) := orthonormal_iff_ite.mpr fun i j => by
  have hinner (x y : V × V → ℂ) : inner ℂ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = star x ⬝ᵥ y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm]
  · rw [hinner, dotProduct_star_isometryA_mulVec, hunit]
  · rw [hinner, star_isometryA_dotProduct_jordanOrtho P hv]
  · rw [← inner_conj_symm, hinner, star_isometryA_dotProduct_jordanOrtho P hv, map_zero]
  · rw [hinner, star_jordanOrtho_dotProduct_self P hsin hv, hunit]

private theorem szegedyStep_mulVec_jordanOrtho (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) :
    szegedyStep P *ᵥ jordanOrtho P v θ =
      -(Real.sin θ : ℂ) • (szegedyIsometryA P *ᵥ v) + (Real.cos θ : ℂ) • jordanOrtho P v θ := by
  have hkerA : (szegedyIsometryA P)ᴴ *ᵥ jordanOrtho P v θ = 0 := by
    simp [jordanOrtho, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hv]
  rw [szegedyStep_mulVec_of_kerA P hkerA, jordanOrtho, Matrix.mulVec_smul, Matrix.mulVec_sub,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, szegedySwap_mul_isometryB,
    szegedySwap_mul_isometryA, szegedyIsometryB_mulVec_eq_jordan P v hsin]
  ext p
  simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (Real.sin θ : ℂ)⁻¹ * (szegedyIsometryA P *ᵥ v) p * sin_sq_add_cos_sq_C θ -
    (Real.sin θ : ℂ) * (szegedyIsometryA P *ᵥ v) p *
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hsin)

/-- Exact `T`-step 2D plane rotation of `szegedyStep P ^ T` on `span {A *ᵥ v, B *ᵥ v}`. -/
theorem szegedyStep_pow_mulVec_jordanPlane (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) (T : ℕ) (α : ℝ) :
    (szegedyStep P ^ T) *ᵥ
        ((Real.cos α : ℂ) • (szegedyIsometryA P *ᵥ v) + (Real.sin α : ℂ) • jordanOrtho P v θ) =
      (Real.cos (α + (T : ℝ) * θ) : ℂ) • (szegedyIsometryA P *ᵥ v) +
        (Real.sin (α + (T : ℝ) * θ) : ℂ) • jordanOrtho P v θ := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, szegedyStep_mulVec_liftA, szegedyIsometryB_mulVec_eq_jordan P v hsin,
      szegedyStep_mulVec_jordanOrtho P hsin hv,
      show α + ((k + 1 : ℕ) : ℝ) * θ = (α + (k : ℝ) * θ) + θ by
        push_cast
        ring,
      Real.cos_add (α + (k : ℝ) * θ) θ, Real.sin_add (α + (k : ℝ) * θ) θ]
    ext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul]
    ring

/-- Exact `T`-step 2D plane rotation of `szegedyWalk P ^ T` on `span {A *ᵥ v, B *ᵥ v}`. -/
theorem szegedyWalk_pow_mulVec_jordanPlane (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) (T : ℕ) (α : ℝ) :
    (szegedyWalk P ^ T) *ᵥ
        ((Real.cos α : ℂ) • (szegedyIsometryA P *ᵥ v) + (Real.sin α : ℂ) • jordanOrtho P v θ) =
      (Real.cos (α + 2 * (T : ℝ) * θ) : ℂ) • (szegedyIsometryA P *ᵥ v) +
        (Real.sin (α + 2 * (T : ℝ) * θ) : ℂ) • jordanOrtho P v θ := by
  rw [show szegedyWalk P ^ T = szegedyStep P ^ (2 * T) by
      rw [szegedyWalk_eq_step_mul_step, ← sq, ← pow_mul],
    szegedyStep_pow_mulVec_jordanPlane P hsin hv (2 * T) α,
    show α + ((2 * T : ℕ) : ℝ) * θ = α + 2 * (T : ℝ) * θ by
      push_cast
      ring]

/-- Single-step 2D plane rotation of `szegedyWalk P` on `span {A *ᵥ v, B *ᵥ v}`. -/
theorem szegedyWalk_mulVec_jordanPlane (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) (α : ℝ) :
    szegedyWalk P *ᵥ
        ((Real.cos α : ℂ) • (szegedyIsometryA P *ᵥ v) + (Real.sin α : ℂ) • jordanOrtho P v θ) =
      (Real.cos (α + 2 * θ) : ℂ) • (szegedyIsometryA P *ᵥ v) +
        (Real.sin (α + 2 * θ) : ℂ) • jordanOrtho P v θ := by
  simpa using szegedyWalk_pow_mulVec_jordanPlane P hsin hv 1 α

/-- `T`-step rotation of `szegedyWalk P ^ T` starting from `szegedyIsometryA P *ᵥ v`. -/
theorem szegedyWalk_pow_mulVec_isometryA (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) (T : ℕ) :
    (szegedyWalk P ^ T) *ᵥ (szegedyIsometryA P *ᵥ v) =
      (Real.cos (2 * (T : ℝ) * θ) : ℂ) • (szegedyIsometryA P *ᵥ v) +
        (Real.sin (2 * (T : ℝ) * θ) : ℂ) • jordanOrtho P v θ := by
  simpa using szegedyWalk_pow_mulVec_jordanPlane P hsin hv T 0

omit [DecidableEq V] in
private theorem real_eigen_to_cos_discriminantC (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (hμ : |μ| < 1) (hv : (discriminant P).mulVec v = μ • v) :
    Real.sin (Real.arccos μ) ≠ 0 ∧
      discriminantC P *ᵥ (fun x => (v x : ℂ)) =
        (Real.cos (Real.arccos μ) : ℂ) • (fun x => (v x : ℂ)) :=
  ⟨by rw [Real.sin_arccos]
      exact (Real.sqrt_pos.2
        (sub_pos.2 (sq_abs μ ▸ pow_lt_one₀ (abs_nonneg μ) hμ two_ne_zero))).ne',
   (Real.cos_arccos (abs_lt.1 hμ).1.le (abs_lt.1 hμ).2.le).symm ▸
     discriminantC_mulVec_ofReal_comp P hv⟩

/-- Real-eigenvector specialization of `szegedyWalk_pow_mulVec_jordanPlane`. -/
theorem szegedyWalk_pow_mulVec_of_real_eigen (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (hμ : |μ| < 1) (hv : (discriminant P).mulVec v = μ • v) (T : ℕ) (α : ℝ) :
    let vC : V → ℂ := fun x => (v x : ℂ)
    let θ : ℝ := Real.arccos μ
    (szegedyWalk P ^ T) *ᵥ
        ((Real.cos α : ℂ) • (szegedyIsometryA P *ᵥ vC) + (Real.sin α : ℂ) • jordanOrtho P vC θ) =
      (Real.cos (α + 2 * (T : ℝ) * θ) : ℂ) • (szegedyIsometryA P *ᵥ vC) +
        (Real.sin (α + 2 * (T : ℝ) * θ) : ℂ) • jordanOrtho P vC θ :=
  let ⟨hsin, hvC⟩ := real_eigen_to_cos_discriminantC P hμ hv
  szegedyWalk_pow_mulVec_jordanPlane P hsin hvC T α

/-- Real-eigenvector specialization of `szegedyStep_pow_mulVec_jordanPlane`. -/
theorem szegedyStep_pow_mulVec_of_real_eigen (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (hμ : |μ| < 1) (hv : (discriminant P).mulVec v = μ • v) (T : ℕ) (α : ℝ) :
    let vC : V → ℂ := fun x => (v x : ℂ)
    let θ : ℝ := Real.arccos μ
    (szegedyStep P ^ T) *ᵥ
        ((Real.cos α : ℂ) • (szegedyIsometryA P *ᵥ vC) + (Real.sin α : ℂ) • jordanOrtho P vC θ) =
      (Real.cos (α + (T : ℝ) * θ) : ℂ) • (szegedyIsometryA P *ᵥ vC) +
        (Real.sin (α + (T : ℝ) * θ) : ℂ) • jordanOrtho P vC θ :=
  let ⟨hsin, hvC⟩ := real_eigen_to_cos_discriminantC P hμ hv
  szegedyStep_pow_mulVec_jordanPlane P hsin hvC T α

/-! ### Canonical `ProjectorPair` and Marriott–Watrous spectral bridge -/

/-- The canonical `ProjectorPair` `(Π_A, Π_B)` on `EuclideanSpace ℂ (V × V)` associated to `P`. -/
@[expose] noncomputable def szegedyProjectorPair (P : MarkovChain V) :
    ProjectorPair (EuclideanSpace ℂ (V × V)) where
  P0 := Matrix.toEuclideanCLM (𝕜 := ℂ) (szegedyProjA P)
  P1 := Matrix.toEuclideanCLM (𝕜 := ℂ) (szegedyProjB P)
  isIdemp_P0 := by rw [← map_mul, szegedyProjA_mul_self]
  isSelfAdjoint_P0 := by
    rw [IsSelfAdjoint, ← map_star, Matrix.star_eq_conjTranspose, (szegedyProjA_isHermitian P).eq]
  isIdemp_P1 := by rw [← map_mul, szegedyProjB_mul_self]
  isSelfAdjoint_P1 := by
    rw [IsSelfAdjoint, ← map_star, Matrix.star_eq_conjTranspose, (szegedyProjB_isHermitian P).eq]

/-- First projector of `szegedyProjectorPair P`. -/
@[simp] theorem szegedyProjectorPair_P0 (P : MarkovChain V) :
    (szegedyProjectorPair P).P0 = Matrix.toEuclideanCLM (𝕜 := ℂ) (szegedyProjA P) := rfl

/-- Second projector of `szegedyProjectorPair P`. -/
@[simp] theorem szegedyProjectorPair_P1 (P : MarkovChain V) :
    (szegedyProjectorPair P).P1 = Matrix.toEuclideanCLM (𝕜 := ℂ) (szegedyProjB P) := rfl

private theorem norm_sq_sum_smul_of_inner_eq_zero {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : ι → ℂ) (u : ι → E) (horth : ∀ j k : ι, j ≠ k → inner ℂ (u j) (u k) = 0) :
    ‖∑ j : ι, c j • u j‖ ^ 2 = ∑ j : ι, ‖c j‖ ^ 2 * ‖u j‖ ^ 2 := by
  classical
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, sum_inner, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum, Finset.sum_eq_single j
      (fun k _ hkj => by simp [inner_smul_left, inner_smul_right, horth j k hkj.symm])
      (by simp), ← @InnerProductSpace.norm_sq_eq_re_inner ℂ, norm_smul, mul_pow]

/-- Jordan acceptance operator `(szegedyProjectorPair P).acceptOp = Π_A Π_B Π_A`. -/
theorem szegedyProjectorPair_acceptOp_eq (P : MarkovChain V) :
    (szegedyProjectorPair P).acceptOp =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (szegedyIsometryA P * (discriminantC P * discriminantC P) * (szegedyIsometryA P)ᴴ) := by
  simp only [ProjectorPair.acceptOp, szegedyProjectorPair_P0, szegedyProjectorPair_P1, ← map_mul,
    szegedyProjA_mul_projB_mul_projA]

/-- `(szegedyProjectorPair P).P0` fixes every lifted vector `A v`. -/
theorem szegedyProjectorPair_P0_isometryA (P : MarkovChain V) (v : V → ℂ) :
    (szegedyProjectorPair P).P0 (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v)) =
      WithLp.toLp 2 ((szegedyIsometryA P).mulVec v) := by
  simp [Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec]

/-- `(szegedyProjectorPair P).P1` fixes every lifted vector `B v`. -/
theorem szegedyProjectorPair_P1_isometryB (P : MarkovChain V) (v : V → ℂ) :
    (szegedyProjectorPair P).P1 (WithLp.toLp 2 ((szegedyIsometryB P).mulVec v)) =
      WithLp.toLp 2 ((szegedyIsometryB P).mulVec v) := by
  simp [Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec]

/-- Action of `(szegedyProjectorPair P).P1` on `A v`: `Π_B (A v) = B (D_ℂ v)`. -/
theorem szegedyProjectorPair_P1_isometryA (P : MarkovChain V) (v : V → ℂ) :
    (szegedyProjectorPair P).P1 (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v)) =
      WithLp.toLp 2 ((szegedyIsometryB P).mulVec ((discriminantC P).mulVec v)) := by
  simp [Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec]

attribute [szegedy_simps]
  szegedyProjectorPair_P0_isometryA szegedyProjectorPair_P1_isometryB
  szegedyProjectorPair_P1_isometryA

/-- Complex eigenvector `D_ℂ v = μ • v` lifts via `A` to a `μ²`-eigenvector of `acceptOp`. -/
theorem szegedyProjectorPair_acceptOp_mulVecC (P : MarkovChain V) {μ : ℝ} {v : V → ℂ}
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    (szegedyProjectorPair P).acceptOp (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v)) =
      ((μ ^ 2 : ℝ) : ℂ) • WithLp.toLp 2 ((szegedyIsometryA P).mulVec v) := by
  rw [szegedyProjectorPair_acceptOp_eq, Matrix.toEuclideanCLM_toLp, ← WithLp.toLp_smul]
  congr 1
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    isometryA_conjTranspose_mul_isometryA, Matrix.mul_one, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul, Matrix.mulVec_smul]
  simp [sq]

/-- Real eigenpair `(μ, v)` of `discriminant P` lifts via `A` to a `μ²`-eigenpair of `acceptOp`. -/
theorem szegedyProjectorPair_acceptOp_mulVec (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (heig : (discriminant P).mulVec v = μ • v) :
    (szegedyProjectorPair P).acceptOp
        (WithLp.toLp 2 ((szegedyIsometryA P).mulVec (Complex.ofReal ∘ v))) =
      ((μ ^ 2 : ℝ) : ℂ) • WithLp.toLp 2 ((szegedyIsometryA P).mulVec (Complex.ofReal ∘ v)) :=
  szegedyProjectorPair_acceptOp_mulVecC P (discriminantC_mulVec_ofReal_comp P heig)

/-- Exact squared norm `‖P1 (A v)‖² = μ² ‖v‖²` for `D_ℂ v = μ • v`. -/
theorem szegedyProjectorPair_norm_sq_P1_mulVecC (P : MarkovChain V) {μ : ℝ} {v : V → ℂ}
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    ‖(szegedyProjectorPair P).P1 (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v))‖ ^ 2 =
      μ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
  simpa only [norm_szegedyIsometryA_mulVec] using (szegedyProjectorPair P).norm_sq_P1_of_eigen
    (szegedyProjectorPair_P0_isometryA P v) (szegedyProjectorPair_acceptOp_mulVecC P heig)

/-- Exact squared norm `‖P1 (A v_ℂ)‖² = μ² ‖v_ℂ‖²` for a real eigenpair `(μ, v)`. -/
theorem szegedyProjectorPair_norm_sq_P1_mulVec (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (heig : (discriminant P).mulVec v = μ • v) :
    ‖(szegedyProjectorPair P).P1
        (WithLp.toLp 2 ((szegedyIsometryA P).mulVec (Complex.ofReal ∘ v)))‖ ^ 2 =
      μ ^ 2 * ‖WithLp.toLp 2 (Complex.ofReal ∘ v)‖ ^ 2 :=
  szegedyProjectorPair_norm_sq_P1_mulVecC P (discriminantC_mulVec_ofReal_comp P heig)

/-- Exact complementary squared norm `‖(1 - P1) (A v)‖² = (1 - μ²) ‖v‖²`. -/
theorem szegedyProjectorPair_norm_sq_one_sub_P1_mulVecC (P : MarkovChain V) {μ : ℝ} {v : V → ℂ}
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    ‖(1 - (szegedyProjectorPair P).P1) (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v))‖ ^ 2 =
      (1 - μ ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by
  simpa only [norm_szegedyIsometryA_mulVec] using
    (szegedyProjectorPair P).norm_sq_one_sub_P1_of_eigen
      (szegedyProjectorPair_P0_isometryA P v) (szegedyProjectorPair_acceptOp_mulVecC P heig)

/-- Marriott–Watrous alternating-measurement probability formula on a unit lifted eigenvector. -/
theorem szegedyProjectorPair_norm_sq_altChain_eigenvec (P : MarkovChain V) {μ : ℝ} {v : V → ℂ}
    (hv : ‖WithLp.toLp 2 v‖ = 1) (heig : (discriminantC P).mulVec v = (μ : ℂ) • v)
    {T : ℕ} (a : Fin T → Bool) :
    ‖((szegedyProjectorPair P).altChain a) (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v))‖ ^ 2 =
      (μ ^ 2) ^ (Finset.univ.filter fun t : Fin T => transitionBits a t = true).card *
        (1 - μ ^ 2) ^ (Finset.univ.filter fun t : Fin T => transitionBits a t = false).card :=
  (szegedyProjectorPair P).norm_sq_altChain_eigenvec (by rw [norm_szegedyIsometryA_mulVec, hv])
    (szegedyProjectorPair_P0_isometryA P v) (szegedyProjectorPair_acceptOp_mulVecC P heig) a

/-- Canonical lifted eigenbasis vector `A (b j)` built from `szegedyEigenbasis P`. -/
@[expose] noncomputable def szegedyEigenBasisVec (P : MarkovChain V) (j : V) :
    EuclideanSpace ℂ (V × V) :=
  WithLp.toLp 2 ((szegedyIsometryA P).mulVec (szegedyEigenbasis P j).ofLp)

/-- The canonical lifted eigenbasis vectors `szegedyEigenBasisVec P` are orthonormal. -/
theorem orthonormal_szegedyEigenBasisVec (P : MarkovChain V) :
    Orthonormal ℂ (szegedyEigenBasisVec P) := orthonormal_iff_ite.mpr fun i j => by
  simpa [szegedyEigenBasisVec] using orthonormal_iff_ite.mp (szegedyEigenbasis P).orthonormal i j

private theorem szegedyEigenBasisVec_sum_repr (P : MarkovChain V) {ξ : EuclideanSpace ℂ (V × V)}
    (hξP0 : (szegedyProjectorPair P).P0 ξ = ξ) :
    ξ = ∑ j : V, inner ℂ (szegedyEigenBasisVec P j) ξ • szegedyEigenBasisVec P j := by
  let u : EuclideanSpace ℂ V := Matrix.toEuclideanLin (szegedyIsometryA P)ᴴ ξ
  have hAu : Matrix.toEuclideanLin (szegedyIsometryA P) u = ξ := WithLp.ofLp_injective 2 <| by
    change (szegedyIsometryA P).mulVec ((szegedyIsometryA P)ᴴ.mulVec ξ.ofLp) = ξ.ofLp
    rw [Matrix.mulVec_mulVec]
    exact congrArg WithLp.ofLp hξP0
  conv_lhs => rw [← hAu, ← (szegedyEigenbasis P).sum_repr' u, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ← hAu]
  exact congrArg (· • _) (inner_toEuclideanLin_szegedyIsometryA P (szegedyEigenbasis P j) u).symm

/-- Canonical spectral alternating-measurement mixture for `szegedyProjectorPair P` with Jordan
acceptance probabilities `p j = (szegedyEigenvalue P j)² ∈ [0, 1]`. -/
theorem szegedyProjectorPair_spectral_altChain_mixture (P : MarkovChain V) :
    let ψ := szegedyEigenBasisVec P
    let p : V → ℝ := fun j => szegedyEigenvalue P j ^ 2
    (∀ j, ‖ψ j‖ = 1) ∧ (∀ j, (szegedyProjectorPair P).P0 (ψ j) = ψ j) ∧
    (∀ j, (szegedyProjectorPair P).acceptOp (ψ j) = (p j : ℂ) • ψ j) ∧
    (∀ j, 0 ≤ p j ∧ p j ≤ 1) ∧
    (∀ ξ : EuclideanSpace ℂ (V × V), (szegedyProjectorPair P).P0 ξ = ξ →
      (∑ j : V, ‖inner ℂ (ψ j) ξ‖ ^ 2 = ‖ξ‖ ^ 2) ∧
      (∑ j : V, ‖inner ℂ (ψ j) ξ‖ ^ 2 * p j = ‖(szegedyProjectorPair P).P1 ξ‖ ^ 2) ∧
      (∀ {T : ℕ} (a : Fin T → Bool),
        ‖((szegedyProjectorPair P).altChain a) ξ‖ ^ 2 =
          ∑ j : V, ‖inner ℂ (ψ j) ξ‖ ^ 2 *
            (p j ^ (Finset.univ.filter fun t : Fin T => transitionBits a t = true).card *
              (1 - p j) ^
                (Finset.univ.filter fun t : Fin T => transitionBits a t = false).card))) := by
  intro ψ p
  have horth : Orthonormal ℂ ψ := orthonormal_szegedyEigenBasisVec P
  have hP0 (j) : (szegedyProjectorPair P).P0 (ψ j) = ψ j := szegedyProjectorPair_P0_isometryA P _
  have hacc (j) : (szegedyProjectorPair P).acceptOp (ψ j) = (p j : ℂ) • ψ j :=
    szegedyProjectorPair_acceptOp_mulVecC P (szegedyEigenbasis_mulVec P j)
  refine ⟨horth.1, hP0, hacc, fun j => (szegedyProjectorPair P).eigenval_mem_Icc
    (horth.ne_zero j) (hP0 j) (hacc j), fun ξ hξP0 => ?_⟩
  have hξ_exp := szegedyEigenBasisVec_sum_repr P hξP0
  have hmap (L : EuclideanSpace ℂ (V × V) →L[ℂ] EuclideanSpace ℂ (V × V))
      (hLo : ∀ j k, j ≠ k → inner ℂ (L (ψ j)) (L (ψ k)) = 0) :
      ‖L ξ‖ ^ 2 = ∑ j : V, ‖inner ℂ (ψ j) ξ‖ ^ 2 * ‖L (ψ j)‖ ^ 2 := by
    conv_lhs => rw [hξ_exp, map_sum]
    simp only [map_smul]
    exact norm_sq_sum_smul_of_inner_eq_zero _ _ hLo
  refine ⟨by simpa [horth.1] using (hmap (.id ℂ _) fun _ _ hjk => horth.2 hjk).symm, ?_,
    fun {T} a => ?_⟩
  · rw [hmap _ fun j k hjk => by
      simp only [ψ, szegedyEigenBasisVec, szegedyProjectorPair_P1_isometryA,
        szegedyEigenbasis_mulVec, Matrix.mulVec_smul, WithLp.toLp_smul, inner_smul_left,
        inner_smul_right, szegedy_simps, WithLp.toLp_ofLp,
        (szegedyEigenbasis P).orthonormal.inner_eq_zero hjk, mul_zero]]
    refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    simpa [horth.1 j] using ((szegedyProjectorPair P).norm_sq_P1_of_eigen (hP0 j) (hacc j)).symm
  · rw [hmap _ fun j k hjk => (szegedyProjectorPair P).inner_altChain_eq_zero_of_orthog
      (hP0 j) (hP0 k) (hacc j) (hacc k) (horth.2 hjk) a]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg _ ((szegedyProjectorPair P).norm_sq_altChain_eigenvec (horth.1 j) (hP0 j) (hacc j) a)

/-! ### Exact geometry, orthogonality, and dimension of invariant Szegedy blocks -/

/-- The invariant subspace `span ℂ {A v, B v}` associated with `v : V → ℂ`. -/
@[expose] noncomputable def szegedySpanBlock (P : MarkovChain V) (v : V → ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (V × V)) :=
  Submodule.span ℂ
    {WithLp.toLp 2 ((szegedyIsometryA P).mulVec v), WithLp.toLp 2 ((szegedyIsometryB P).mulVec v)}

/-- Linear independence of the orthogonal pair `![w₊, w₋]` whenever `|μ| < 1` and `v ≠ 0`. -/
theorem linearIndependent_szegedyBlockVecPair (P : MarkovChain V) {v : V → ℂ} {μ : ℝ}
    (hv : v ≠ 0) (hμ : |μ| < 1) (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    LinearIndependent ℂ
      ![WithLp.toLp 2 (szegedyEigenvecPos P v (Real.arccos μ)),
        WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ))] := by
  have horth := inner_szegedyEigenvecPos_eigenvecNeg P (le_of_lt hμ) heig
  refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => ?_) (fun i j hij => ?_)
  · fin_cases i
    · exact fun h => szegedyEigenvecPos_ne_zero P hv hμ heig (congrArg WithLp.ofLp h)
    · exact fun h => szegedyEigenvecNeg_ne_zero P hv hμ heig (congrArg WithLp.ofLp h)
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact horth
    · rw [← inner_conj_symm]
      simpa only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_zero] using congrArg (starRingEnd ℂ) horth
    · exact absurd rfl hij

/-- Exact span equality `span {A v, B v} = span {w₊, w₋}` whenever `|μ| < 1`. -/
theorem szegedySpanBlock_eq_span_blockVecs (P : MarkovChain V) (v : V → ℂ) {μ : ℝ} (hμ : |μ| < 1) :
    szegedySpanBlock P v =
      Submodule.span ℂ
        {WithLp.toLp 2 (szegedyEigenvecPos P v (Real.arccos μ)),
         WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ))} := by
  set wPos : EuclideanSpace ℂ (V × V) := WithLp.toLp 2 (szegedyEigenvecPos P v (Real.arccos μ))
  set wNeg : EuclideanSpace ℂ (V × V) := WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ))
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · have hwP : wPos ∈ Submodule.span ℂ {wPos, wNeg} := Submodule.subset_span (Set.mem_insert _ _)
    have hwN : wNeg ∈ Submodule.span ℂ {wPos, wNeg} :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rintro _ (rfl | rfl)
    · rw [szegedyIsometryA_mulVec_eq_linComb_eigenvecs P v hμ, WithLp.toLp_smul, WithLp.toLp_sub]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hwP hwN)
    · rw [szegedyIsometryB_mulVec_eq_linComb_eigenvecs P v hμ, WithLp.toLp_smul, WithLp.toLp_sub,
        WithLp.toLp_smul, WithLp.toLp_smul]
      exact Submodule.smul_mem _ _
        (Submodule.sub_mem _ (Submodule.smul_mem _ _ hwP) (Submodule.smul_mem _ _ hwN))
  · rintro _ (rfl | rfl) <;>
      exact Submodule.sub_mem _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))

/-- Coordinate characterization of membership in `szegedySpanBlock P v` when `|μ| < 1`. -/
theorem mem_szegedySpanBlock_iff_exists_coords (P : MarkovChain V) (v : V → ℂ) {μ : ℝ}
    (hμ : |μ| < 1) (ψ : EuclideanSpace ℂ (V × V)) :
    ψ ∈ szegedySpanBlock P v ↔
      ∃ c₁ c₂ : ℂ,
        ψ = c₁ • WithLp.toLp 2 (szegedyEigenvecPos P v (Real.arccos μ)) +
          c₂ • WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ)) := by
  rw [szegedySpanBlock_eq_span_blockVecs P v hμ, Submodule.mem_span_pair]
  tauto

/-- Every invariant block with `|μ| < 1` and `v ≠ 0` has complex dimension `2`. -/
theorem finrank_szegedySpanBlock_eq_two (P : MarkovChain V) {v : V → ℂ} {μ : ℝ}
    (hv : v ≠ 0) (hμ : |μ| < 1) (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    Module.finrank ℂ (szegedySpanBlock P v) = 2 := by
  rw [szegedySpanBlock_eq_span_blockVecs P v hμ, show {WithLp.toLp 2 (szegedyEigenvecPos P v
      (Real.arccos μ)), WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ))} =
      Set.range ![WithLp.toLp 2 (szegedyEigenvecPos P v (Real.arccos μ)),
        WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ))] by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm],
    finrank_span_eq_card (linearIndependent_szegedyBlockVecPair P hv hμ heig)]
  exact Fintype.card_fin 2

/-- For boundary eigenvalues `|μ| = 1`, `B v = μ • A v` and `span {A v, B v} = span {A v}`. -/
theorem szegedySpanBlock_eq_span_isometryA_of_abs_eq_one (P : MarkovChain V) {v : V → ℂ} {μ : ℝ}
    (hμ : |μ| = 1) (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    WithLp.toLp 2 ((szegedyIsometryB P).mulVec v) =
        (μ : ℂ) • WithLp.toLp 2 ((szegedyIsometryA P).mulVec v) ∧
      szegedySpanBlock P v =
        Submodule.span ℂ {WithLp.toLp 2 ((szegedyIsometryA P).mulVec v)} := by
  have hBA : WithLp.toLp 2 ((szegedyIsometryB P).mulVec v) =
      (μ : ℂ) • WithLp.toLp 2 ((szegedyIsometryA P).mulVec v) := by
    rcases eq_or_eq_neg_of_abs_eq hμ with rfl | rfl
    · rw [Complex.ofReal_one, one_smul] at heig ⊢
      exact congrArg (WithLp.toLp 2) (szegedyIsometryA_mulVec_eq_B_of_eigen_one P heig).symm
    · rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at heig ⊢
      rw [szegedyIsometryB_mulVec_eq_neg_A_of_eigen_neg_one P heig, WithLp.toLp_neg]
  refine ⟨hBA, le_antisymm (Submodule.span_le.mpr fun x hx => ?_)
    (Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))⟩
  rcases hx with rfl | rfl
  · exact Submodule.subset_span (Set.mem_singleton _)
  · rw [hBA]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- Every boundary invariant block with `|μ| = 1` and `v ≠ 0` has complex dimension `1`. -/
theorem finrank_szegedySpanBlock_eq_one_of_abs_eq_one (P : MarkovChain V) {v : V → ℂ} {μ : ℝ}
    (hv : v ≠ 0) (hμ : |μ| = 1) (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    Module.finrank ℂ (szegedySpanBlock P v) = 1 := by
  rw [(szegedySpanBlock_eq_span_isometryA_of_abs_eq_one P hμ heig).2]
  exact finrank_span_singleton fun h0 =>
    szegedyIsometryA_mulVec_ne_zero P hv (congrArg WithLp.ofLp h0)

/-- Cross-block orthogonality: if `u` is orthogonal to an eigenvector `v` of `discriminantC P`,
then `szegedySpanBlock P u` and `szegedySpanBlock P v` are mutually orthogonal. -/
theorem szegedySpanBlock_orthogonal_of_orthogonal (P : MarkovChain V) {u v : V → ℂ} {ν : ℝ}
    (hv : (discriminantC P).mulVec v = (ν : ℂ) • v)
    (horth : inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = 0) :
    ∀ x ∈ szegedySpanBlock P u, ∀ y ∈ szegedySpanBlock P v, inner ℂ x y = 0 := by
  intro x hx y hy
  rcases Submodule.mem_span_pair.mp hx with ⟨a₁, a₂, rfl⟩
  rcases Submodule.mem_span_pair.mp hy with ⟨b₁, b₂, rfl⟩
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, szegedy_simps,
    hv, WithLp.toLp_smul, horth, mul_zero, add_zero]

end Cslib.Quantum
