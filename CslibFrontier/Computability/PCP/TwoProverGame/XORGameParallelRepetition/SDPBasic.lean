/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Tactic.SumRing

/-!
# Bipartite correlation SDP: primal, dual, weak duality, and AM–GM balancing

This file sets up the semidefinite program for bipartite correlation optimization
`β*(W) := sup_{‖u_x‖ = 1, ‖v_y‖ = 1} ∑ x y, W x y ⟪u_x, v_y⟫` over real matrices `W : Matrix X Y ℝ`
on finite index types `X, Y`, independently of game-theoretic definitions:

* `Cslib.PCP.TwoProverGame.sdpDualFeasible`: dual certificate predicate
  `[[Diag(a), -W], [-Wᵀ, Diag(b)]] ≽ 0`, closed under negation, rescaling, and Kronecker product.
* `Cslib.PCP.TwoProverGame.sdpPrimalObj` and `Cslib.PCP.TwoProverGame.sdpPrimalObj_le_sdpDual`:
  weak SDP duality bounding the primal correlation objective by `(∑ a + ∑ b) / 2`.
* `Cslib.PCP.TwoProverGame.exists_balanced_sdpDual`: AM–GM dual rescaling achieving
  `∑ a' ≤ t` and `∑ b' ≤ t`.
* `Cslib.PCP.TwoProverGame.bilinearOpt` and `Cslib.PCP.TwoProverGame.exists_bilinearOpt_attained`:
  compactness and attainment of the primal supremum over unit vectors in `EuclideanSpace ℝ`.

## References

* [R. Cleve, W. Slofstra, F. Unger, S. Upadhyay, *Perfect parallel repetition theorem for quantum
  XOR proof systems*][CleveSlofstraUngerUpadhyay2008]
-/

public section

namespace Cslib.PCP.TwoProverGame

open Matrix Finset Real
open scoped Kronecker MatrixOrder

section BilinearSDP

variable {X Y : Type*}

/-- Dual certificate matrix `[[Diag(a), -W], [-Wᵀ, Diag(b)]]` for the bipartite correlation SDP. -/
private noncomputable def sdpDualMat (W : Matrix X Y ℝ) (a : X → ℝ) (b : Y → ℝ) :
    Matrix (X ⊕ Y) (X ⊕ Y) ℝ :=
  open scoped Classical in
  Matrix.fromBlocks (Matrix.diagonal a) (-W) (-Wᵀ) (Matrix.diagonal b)

/-- Dual feasibility in the CSUU XOR-game SDP: `[[Diag(a), -W], [-Wᵀ, Diag(b)]] ≽ 0`. -/
def sdpDualFeasible [Finite X] [Finite Y] (W : Matrix X Y ℝ) (a : X → ℝ) (b : Y → ℝ) : Prop :=
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  (sdpDualMat W a b).PosSemidef

theorem sdpDualFeasible_iff_posSemidef [Finite X] [Finite Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ} :
    sdpDualFeasible W a b ↔
      let _ := Fintype.ofFinite X
      let _ := Fintype.ofFinite Y
      open scoped Classical in
      (Matrix.fromBlocks (Matrix.diagonal a) (-W) (-Wᵀ) (Matrix.diagonal b)).PosSemidef := by
  rfl

/-- Primal correlation objective `∑ x y, W x y * ⟪u x, v y⟫`. -/
noncomputable def sdpPrimalObj [Fintype X] [Fintype Y] (W : Matrix X Y ℝ) {m : ℕ}
    (u : X → EuclideanSpace ℝ (Fin m)) (v : Y → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ x : X, ∑ y : Y, W x y * inner ℝ (u x) (v y)

@[simp] theorem sdpPrimalObj_eq [Fintype X] [Fintype Y] (W : Matrix X Y ℝ) {m : ℕ}
    (u : X → EuclideanSpace ℝ (Fin m)) (v : Y → EuclideanSpace ℝ (Fin m)) :
    sdpPrimalObj W u v = ∑ x : X, ∑ y : Y, W x y * inner ℝ (u x) (v y) := by
  rw [sdpPrimalObj]

private theorem sdpDualMat_dotProduct_mulVec [Fintype X] [Fintype Y]
    (W : Matrix X Y ℝ) (a : X → ℝ) (b : Y → ℝ) (f : X → ℝ) (g : Y → ℝ) :
    star (Sum.elim f g) ⬝ᵥ (sdpDualMat W a b *ᵥ Sum.elim f g) =
      ∑ x : X, a x * f x ^ 2 + ∑ y : Y, b y * g y ^ 2 -
        2 * ∑ x : X, ∑ y : Y, W x y * f x * g y := by
  classical
  simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    sdpDualMat, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.transpose_apply]
  have hdiagX (x : X) : (∑ x' : X, Matrix.diagonal a x x' * f x') = a x * f x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'
      simp [Matrix.diagonal_apply_ne _ (Ne.symm hx')]
    · simp
  have hdiagY (y : Y) : (∑ y' : Y, Matrix.diagonal b y y' * g y') = b y * g y := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hy'
      simp [Matrix.diagonal_apply_ne _ (Ne.symm hy')]
    · simp
  simp_rw [hdiagX, hdiagY]
  sum_ring

private theorem sdpDualFeasible.eval_nonneg [Fintype X] [Fintype Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) (f : X → ℝ) (g : Y → ℝ) :
    0 ≤ ∑ x : X, a x * f x ^ 2 + ∑ y : Y, b y * g y ^ 2 -
      2 * ∑ x : X, ∑ y : Y, W x y * f x * g y := by
  have hpsd : (sdpDualMat W a b).PosSemidef := by
    rw [sdpDualFeasible] at h
    convert h
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (Sum.elim f g)
  rwa [sdpDualMat_dotProduct_mulVec] at hq

theorem sdpDualFeasible.nonneg_left [Finite X] [Finite Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) (x : X) : 0 ≤ a x := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  simpa [Pi.single_apply, mul_ite, ite_pow] using
    h.eval_nonneg (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) 0

theorem sdpDualFeasible.nonneg_right [Finite X] [Finite Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) (y : Y) : 0 ≤ b y := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  simpa [Pi.single_apply, mul_ite, ite_pow] using
    h.eval_nonneg 0 (Pi.single (M := fun _ => ℝ) y (1 : ℝ))

private theorem sum_le_of_norm_le_one {ι : Type*} [Fintype ι] {m : ℕ}
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (u : ι → EuclideanSpace ℝ (Fin m))
    (hu : ∀ i, ‖u i‖ ≤ 1) :
    (∑ k : Fin m, ∑ i : ι, c i * (u i).ofLp k ^ 2) ≤ ∑ i : ι, c i := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  have hnorm : ∑ k : Fin m, (u i).ofLp k ^ 2 ≤ 1 := by
    have hsq : ‖u i‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u i), hu i]
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hsq
  calc c i * ∑ k : Fin m, (u i).ofLp k ^ 2 ≤ c i * 1 :=
        mul_le_mul_of_nonneg_left hnorm (hc i)
    _ = c i := mul_one _

/-- **Weak SDP duality**: every dual certificate `(a, b)` bounds `sdpPrimalObj W u v` by
`(∑ a + ∑ b) / 2` for vectors of norm at most `1`. -/
theorem sdpPrimalObj_le_sdpDual [Fintype X] [Fintype Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) {m : ℕ} (u : X → EuclideanSpace ℝ (Fin m))
    (v : Y → EuclideanSpace ℝ (Fin m)) (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1) :
    sdpPrimalObj W u v ≤ ((∑ x : X, a x) + ∑ y : Y, b y) / 2 := by
  have hcoord (k : Fin m) :
      2 * ∑ x : X, ∑ y : Y, W x y * (u x).ofLp k * (v y).ofLp k ≤
        ∑ x : X, a x * (u x).ofLp k ^ 2 + ∑ y : Y, b y * (v y).ofLp k ^ 2 := by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2
      (Sum.elim (fun x => (u x).ofLp k) (fun y => (v y).ofLp k))
    rw [sdpDualMat_dotProduct_mulVec] at hq
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hcoord k
  have hlhs : (∑ k : Fin m, 2 * ∑ x : X, ∑ y : Y, W x y * (u x).ofLp k * (v y).ofLp k) =
      2 * sdpPrimalObj W u v := by
    sum_ring [sdpPrimalObj, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hrhs_x := sum_le_of_norm_le_one h.nonneg_left u hu
  have hrhs_y := sum_le_of_norm_le_one h.nonneg_right v hv
  rw [hlhs, Finset.sum_add_distrib] at hsum
  linarith

private theorem sdpDualMat_isSymm (W : Matrix X Y ℝ) (a : X → ℝ) (b : Y → ℝ) :
    (sdpDualMat W a b).IsHermitian := by
  ext p q
  cases p with
  | inl x => cases q with
    | inl x' =>
      by_cases h : x' = x <;> simp [sdpDualMat, Matrix.conjTranspose_apply, h, Ne.symm]
    | inr y' => simp [sdpDualMat, Matrix.conjTranspose_apply]
  | inr y => cases q with
    | inl x' => simp [sdpDualMat, Matrix.conjTranspose_apply]
    | inr y' =>
      by_cases h : y' = y <;> simp [sdpDualMat, Matrix.conjTranspose_apply, h, Ne.symm]

private theorem sdpDualFeasible.of_eval_nonneg [Fintype X] [Fintype Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : ∀ (f : X → ℝ) (g : Y → ℝ),
      0 ≤ ∑ x : X, a x * f x ^ 2 + ∑ y : Y, b y * g y ^ 2 -
        2 * ∑ x : X, ∑ y : Y, W x y * f x * g y) :
    sdpDualFeasible W a b := by
  classical
  have hpsd : (sdpDualMat W a b).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨sdpDualMat_isSymm W a b, fun z => ?_⟩
    have hrep : z = Sum.elim (fun x => z (Sum.inl x)) (fun y => z (Sum.inr y)) := by
      ext p
      cases p <;> rfl
    rw [hrep, sdpDualMat_dotProduct_mulVec]
    exact h _ _
  rw [sdpDualFeasible]
  convert hpsd

/-- Quadratic-form characterization of `sdpDualFeasible`: `[[Diag(a), -W], [-Wᵀ, Diag(b)]] ≽ 0`
holds iff `2 ∑_{x,y} W_{xy} f_x g_y ≤ ∑_x a_x f_x² + ∑_y b_y g_y²` for all real vectors `f, g`. -/
theorem sdpDualFeasible_iff_eval_nonneg [Fintype X] [Fintype Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ} :
    sdpDualFeasible W a b ↔
      ∀ (f : X → ℝ) (g : Y → ℝ),
        0 ≤ ∑ x : X, a x * f x ^ 2 + ∑ y : Y, b y * g y ^ 2 -
          2 * ∑ x : X, ∑ y : Y, W x y * f x * g y :=
  ⟨fun h => h.eval_nonneg, sdpDualFeasible.of_eval_nonneg⟩

theorem sdpDualFeasible.neg [Finite X] [Finite Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) : sdpDualFeasible (-W) a b := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  refine sdpDualFeasible.of_eval_nonneg fun f g => ?_
  simpa [neg_mul, mul_neg, neg_sq] using h.eval_nonneg f (-g)

theorem sdpDualFeasible.kronecker {X₁ Y₁ X₂ Y₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    {W₁ : Matrix X₁ Y₁ ℝ} {a₁ : X₁ → ℝ} {b₁ : Y₁ → ℝ}
    {W₂ : Matrix X₂ Y₂ ℝ} {a₂ : X₂ → ℝ} {b₂ : Y₂ → ℝ}
    (h₁ : sdpDualFeasible W₁ a₁ b₁) (h₂ : sdpDualFeasible W₂ a₂ b₂) :
    sdpDualFeasible (W₁ ⊗ₖ W₂) (fun x => a₁ x.1 * a₂ x.2) (fun y => b₁ y.1 * b₂ y.2) := by
  classical
  let _ := Fintype.ofFinite X₁
  let _ := Fintype.ofFinite Y₁
  let _ := Fintype.ofFinite X₂
  let _ := Fintype.ofFinite Y₂
  let Q : Matrix ((X₁ ⊕ Y₁) × (X₂ ⊕ Y₂)) ((X₁ ⊕ Y₁) × (X₂ ⊕ Y₂)) ℝ :=
    (1 / 2 : ℝ) • ((sdpDualMat (-W₁) a₁ b₁ ⊗ₖ sdpDualMat W₂ a₂ b₂) +
      (sdpDualMat W₁ a₁ b₁ ⊗ₖ sdpDualMat (-W₂) a₂ b₂))
  have hQ : Q.PosSemidef := by
    dsimp only [Q]
    exact ((Matrix.PosSemidef.kronecker h₁.neg h₂).add
      (Matrix.PosSemidef.kronecker h₁ h₂.neg)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  let emb : (X₁ × X₂) ⊕ (Y₁ × Y₂) → (X₁ ⊕ Y₁) × (X₂ ⊕ Y₂)
    | Sum.inl x => (Sum.inl x.1, Sum.inl x.2)
    | Sum.inr y => (Sum.inr y.1, Sum.inr y.2)
  have hsub : (Q.submatrix emb emb).PosSemidef := hQ.submatrix emb
  have heq : Q.submatrix emb emb =
      sdpDualMat (W₁ ⊗ₖ W₂) (fun x => a₁ x.1 * a₂ x.2) (fun y => b₁ y.1 * b₂ y.2) := by
    ext p q
    cases p with
    | inl x => cases q with
      | inl x' =>
        by_cases h1 : x.1 = x'.1
        · by_cases h2 : x.2 = x'.2
          · simp [Q, emb, sdpDualMat, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply,
              Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.ext_iff, h1, h2]
            ring
          · simp [Q, emb, sdpDualMat, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply,
              Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.ext_iff, h2]
        · simp [Q, emb, sdpDualMat, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply,
            Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.ext_iff, h1]
      | inr y' =>
        simp [Q, emb, sdpDualMat, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.kroneckerMap_apply]
        ring
    | inr y => cases q with
      | inl x' =>
        simp [Q, emb, sdpDualMat, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.kroneckerMap_apply]
        ring
      | inr y' =>
        by_cases h1 : y.1 = y'.1
        · by_cases h2 : y.2 = y'.2
          · simp [Q, emb, sdpDualMat, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply,
              Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.ext_iff, h1, h2]
            ring
          · simp [Q, emb, sdpDualMat, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply,
              Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.ext_iff, h2]
        · simp [Q, emb, sdpDualMat, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply,
            Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.ext_iff, h1]
  rw [sdpDualFeasible, ← heq]
  exact hsub

theorem sdpDualFeasible.rescale [Finite X] [Finite Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) {c : ℝ} (hc : 0 < c) :
    sdpDualFeasible W (c • a) (c⁻¹ • b) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  refine sdpDualFeasible.of_eval_nonneg fun f g => ?_
  have hz := h.eval_nonneg (fun x => √c * f x) (fun y => (√c)⁻¹ * g y)
  have hsqrt_ne : √c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hsq : √c ^ 2 = c := Real.sq_sqrt hc.le
  have heq :
      (∑ x : X, (c • a) x * f x ^ 2 + ∑ y : Y, (c⁻¹ • b) y * g y ^ 2 -
        2 * ∑ x : X, ∑ y : Y, W x y * f x * g y) =
      (∑ x : X, a x * (√c * f x) ^ 2 + ∑ y : Y, b y * ((√c)⁻¹ * g y) ^ 2 -
        2 * ∑ x : X, ∑ y : Y, W x y * (√c * f x) * ((√c)⁻¹ * g y)) := by
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hsq]
        ring
      · refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, hsq]
        ring
    · congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      field_simp [hsqrt_ne]
  rw [heq]
  exact hz

/-- **AM–GM dual balancing**
([Cleve, Slofstra, Unger, Upadhyay, §3][CleveSlofstraUngerUpadhyay2008]):
any dual certificate with objective at most `t` rescales to a balanced certificate with
`∑ a' ≤ t` and `∑ b' ≤ t`. -/
theorem exists_balanced_sdpDual [Fintype X] [Fintype Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) {t : ℝ}
    (hle : ((∑ x : X, a x) + ∑ y : Y, b y) / 2 ≤ t) :
    ∃ a' : X → ℝ, ∃ b' : Y → ℝ,
      sdpDualFeasible W a' b' ∧ (∑ x : X, a' x) ≤ t ∧ (∑ y : Y, b' y) ≤ t := by
  classical
  set A : ℝ := ∑ x : X, a x
  set B : ℝ := ∑ y : Y, b y
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun x _ => h.nonneg_left x
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun y _ => h.nonneg_right y
  have ht_nn : 0 ≤ t := by linarith
  have hW_zero (h0 : A = 0 ∨ B = 0) : W = 0 := by
    ext x y
    have hnorm := h.norm_apply_le_sqrt_mul_sqrt (Sum.inl x) (Sum.inr y)
    simp only [sdpDualMat, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.diagonal_apply_eq,
      Real.norm_eq_abs, RCLike.re_to_real, abs_neg] at hnorm
    have hsq : W x y ^ 2 ≤ a x * b y := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hnorm 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt (h.nonneg_left x),
        Real.sq_sqrt (h.nonneg_right y)] at h2
    have hprod0 : a x * b y = 0 := by
      rcases h0 with hA0 | hB0
      · have hax := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => h.nonneg_left x').mp
          hA0 x (Finset.mem_univ x)
        rw [hax, zero_mul]
      · have hby := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ => h.nonneg_right y').mp
          hB0 y (Finset.mem_univ y)
        rw [hby, mul_zero]
    exact sq_eq_zero_iff.mp (le_antisymm (hsq.trans_eq hprod0) (sq_nonneg _))
  have hz_mat : sdpDualMat (0 : Matrix X Y ℝ) 0 0 = 0 := by
    ext p q
    cases p <;> cases q <;> simp [sdpDualMat]
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · exact ⟨0, 0, by rw [sdpDualFeasible, hW_zero (Or.inl hA0.symm), hz_mat]; exact .zero,
      by simp [ht_nn], by simp [ht_nn]⟩
  · rcases hB_nn.eq_or_lt with hB0 | hB_pos
    · exact ⟨0, 0, by rw [sdpDualFeasible, hW_zero (Or.inr hB0.symm), hz_mat]; exact .zero,
        by simp [ht_nn], by simp [ht_nn]⟩
    · let c : ℝ := √(B / A)
      have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
      have hbal (U V : ℝ) (hU : 0 ≤ U) (hV : 0 < V) : √(U / V) * V = √(U * V) := by
        calc √(U / V) * V = (√U / √V) * (√V * √V) := by
              rw [Real.sqrt_div hU, Real.mul_self_sqrt hV.le]
          _ = √U * √V := by
              rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hV).ne']
          _ = √(U * V) := (Real.sqrt_mul hU V).symm
      refine ⟨c • a, c⁻¹ • b, h.rescale hc, ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        change c * A ≤ t
        rw [show c * A = √(A * B) by simpa [c, mul_comm A B] using hbal B A hB_nn hA_pos,
          Real.sqrt_le_left ht_nn]
        nlinarith [sq_nonneg (A - B)]
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        change c⁻¹ * B ≤ t
        rw [show c⁻¹ * B = √(A * B) by
              rw [show c⁻¹ = √(A / B) by
                simp [c, Real.sqrt_div hB_nn, inv_div, Real.sqrt_div hA_nn]]
              exact hbal A B hA_nn hB_pos,
          Real.sqrt_le_left ht_nn]
        nlinarith [sq_nonneg (A - B)]

variable [Fintype X] [Fintype Y]

/-- Maximum bipartite correlation value `β*(W) = sup_{‖u_x‖ = 1, ‖v_y‖ = 1} ∑ x y, W x y ⟪u_x, v_y⟫`
realized over Euclidean space of dimension `|X| + |Y|`. -/
noncomputable def bilinearOpt (W : Matrix X Y ℝ) : ℝ :=
  ⨆ (p : (X → Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) 1) ×
      (Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) 1)),
    ∑ x : X, ∑ y : Y, W x y * inner ℝ (p.1 x : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y))))
      (p.2 y)

theorem bilinearOpt_eq_ciSup (W : Matrix X Y ℝ) :
    bilinearOpt W =
      ⨆ (p : (X → Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) 1) ×
          (Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) 1)),
        ∑ x : X, ∑ y : Y, W x y *
          inner ℝ (p.1 x : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) (p.2 y) := by
  rfl

private theorem sphere_nonempty (m : ℕ) (hm : 0 < m) :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
  ⟨⟨EuclideanSpace.single ⟨0, hm⟩ 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩⟩

private theorem continuous_bilinear_sphere (W : Matrix X Y ℝ) :
    Continuous fun p :
        (X → Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) 1) ×
        (Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) 1) =>
      ∑ x : X, ∑ y : Y, W x y *
        inner ℝ (p.1 x : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) (p.2 y) :=
  continuous_finsetSum Finset.univ fun x _ =>
    continuous_finsetSum Finset.univ fun y _ =>
      continuous_const.mul <| Continuous.inner
        (continuous_subtypeVal.comp ((continuous_apply x).comp continuous_fst))
        (continuous_subtypeVal.comp ((continuous_apply y).comp continuous_snd))

/-- If `X ⊕ Y` is empty, `bilinearOpt W` vanishes. -/
theorem bilinearOpt_eq_zero_of_isEmpty {X Y : Type*} [Fintype X] [Fintype Y]
    (h : IsEmpty (X ⊕ Y)) (W : Matrix X Y ℝ) : bilinearOpt W = 0 := by
  let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) 1
  have : Nonempty ((X → Sph) × (Y → Sph)) :=
    ⟨(fun x => (h.elim (Sum.inl x)), fun y => (h.elim (Sum.inr y)))⟩
  rw [bilinearOpt]
  have h0 : ∀ p : (X → Sph) × (Y → Sph),
      ∑ x : X, ∑ y : Y, W x y *
        inner ℝ (p.1 x : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) (p.2 y) = 0 :=
    fun _ => Finset.sum_eq_zero fun x _ => (h.elim (Sum.inl x))
  simp only [h0, ciSup_const]

theorem exists_bilinearOpt_attained (W : Matrix X Y ℝ) :
    ∃ (u : X → EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y))))
      (v : Y → EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))),
      (∀ x, ‖u x‖ = 1) ∧ (∀ y, ‖v y‖ = 1) ∧ sdpPrimalObj W u v = bilinearOpt W := by
  rcases isEmpty_or_nonempty (X ⊕ Y) with hE | hXY
  · refine ⟨fun x => hE.elim (Sum.inl x), fun y => hE.elim (Sum.inr y),
      fun x => hE.elim (Sum.inl x), fun y => hE.elim (Sum.inr y), ?_⟩
    rw [bilinearOpt_eq_zero_of_isEmpty hE]
    exact Finset.sum_eq_zero fun x _ => hE.elim (Sum.inl x)
  have : Nonempty (X ⊕ Y) := hXY
  let d := Fintype.card (X ⊕ Y)
  have hd_pos : 0 < d := Fintype.card_pos
  let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  have : Nonempty Sph := sphere_nonempty d hd_pos
  have : CompactSpace Sph := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let F := fun p : (X → Sph) × (Y → Sph) =>
    ∑ x : X, ∑ y : Y, W x y * inner ℝ (p.1 x : EuclideanSpace ℝ (Fin d)) (p.2 y)
  have hF_cont : Continuous F := continuous_bilinear_sphere W
  obtain ⟨⟨u₀, v₀⟩, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF_cont.continuousOn
  have hF_eq : F (u₀, v₀) = bilinearOpt W := by
    apply le_antisymm
    · have hbdd : BddAbove (Set.range F) :=
        (Set.image_univ ▸ isCompact_univ.image hF_cont).bddAbove
      exact le_ciSup hbdd (u₀, v₀)
    · exact ciSup_le fun p => isMaxOn_iff.mp hmax p (Set.mem_univ p)
  exact ⟨fun x => (u₀ x).val, fun y => (v₀ y).val,
    fun x => mem_sphere_zero_iff_norm.mp (u₀ x).property,
    fun y => mem_sphere_zero_iff_norm.mp (v₀ y).property, hF_eq⟩

/-- Every unit-vector family of dimension `|X ⊕ Y|` has primal objective at most `bilinearOpt W`. -/
theorem sdpPrimalObj_unit_le_bilinearOpt (W : Matrix X Y ℝ)
    (u : X → EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y))))
    (v : Y → EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y))))
    (hu : ∀ x, ‖u x‖ = 1) (hv : ∀ y, ‖v y‖ = 1) :
    sdpPrimalObj W u v ≤ bilinearOpt W := by
  let d := Fintype.card (X ⊕ Y)
  let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  have : CompactSpace Sph := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let p0 : (X → Sph) × (Y → Sph) :=
    (fun x => ⟨u x, mem_sphere_zero_iff_norm.mpr (hu x)⟩,
     fun y => ⟨v y, mem_sphere_zero_iff_norm.mpr (hv y)⟩)
  have hbdd : BddAbove (Set.range fun p : (X → Sph) × (Y → Sph) =>
      ∑ x : X, ∑ y : Y, W x y *
        inner ℝ (p.1 x : EuclideanSpace ℝ (Fin d)) (p.2 y)) :=
    (Set.image_univ ▸ isCompact_univ.image (continuous_bilinear_sphere W)).bddAbove
  exact le_ciSup hbdd p0

theorem bilinearOpt_nonneg (W : Matrix X Y ℝ) : 0 ≤ bilinearOpt W := by
  by_cases hXY : Nonempty (X ⊕ Y)
  · let d := Fintype.card (X ⊕ Y)
    have hd_pos : 0 < d := Fintype.card_pos
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd_pos⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    have hpos := sdpPrimalObj_unit_le_bilinearOpt W (fun _ => e) (fun _ => e)
      (fun _ => he) (fun _ => he)
    have hneg := sdpPrimalObj_unit_le_bilinearOpt W (fun _ => -e) (fun _ => e)
      (fun _ => by simpa [norm_neg] using he) (fun _ => he)
    have hopp : sdpPrimalObj W (fun _ => -e) (fun _ => e) =
        -sdpPrimalObj W (fun _ => e) (fun _ => e) := by
      simp only [sdpPrimalObj, inner_neg_left, mul_neg, Finset.sum_neg_distrib]
    linarith
  · rw [bilinearOpt_eq_zero_of_isEmpty (not_nonempty_iff.mp hXY)]

/-- Bilinear Kronecker factorization for product weight arrays. -/
theorem sum_kronecker_mul {X₁ Y₁ X₂ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    (W₁ : Matrix X₁ Y₁ ℝ) (W₂ : Matrix X₂ Y₂ ℝ) (c₁ : X₁ → Y₁ → ℝ) (c₂ : X₂ → Y₂ → ℝ) :
    (∑ x : X₁ × X₂, ∑ y : Y₁ × Y₂, (W₁ ⊗ₖ W₂) x y * (c₁ x.1 y.1 * c₂ x.2 y.2)) =
      (∑ x₁ : X₁, ∑ y₁ : Y₁, W₁ x₁ y₁ * c₁ x₁ y₁) *
        (∑ x₂ : X₂, ∑ y₂ : Y₂, W₂ x₂ y₂ * c₂ x₂ y₂) := by
  sum_ring [Matrix.kroneckerMap_apply, Fintype.sum_prod_type]

end BilinearSDP

end Cslib.PCP.TwoProverGame
