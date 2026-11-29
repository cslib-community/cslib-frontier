/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
public import Mathlib.Analysis.Matrix.Order
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Loewner Order, Inflated Rounded Central Cuts, and LP Perturbation Reduction

This module establishes real-analytic and geometric foundations for finite-precision central-cut
ellipsoid algorithms for rational linear programming.

## Main definitions

- `Cslib.Analysis.Convex.paramE`, `paramKD`, `paramKR`, `paramKr`, `paramN`,
  `paramP`: explicit polynomial-in-`L` integer exponents and precision parameters.
- `Cslib.Analysis.Convex.perturbedPolytope`: the bounded
  `2 ^ (-paramKD L)`-perturbed polytope `P_ε(C, L) ⊆ ℝ^L`.

## Main results

- `det_le_det_of_le`, `inv_le_inv_of_le`: Loewner monotonicity of matrix determinant and
  antitonicity of matrix inverse on real positive definite matrices.
- `rounded_centralCut_containment_and_det`: if a symmetric approximation `A'` lies within relative
  Loewner error `η = 1 / (32 n (n + 1))` of the inflated central cut `α • centralCutShape A a`
  (`α = 1 + 1 / (4 n (n + 1))`) and `c'` lies within `A_ex⁻¹`-norm `η` of `centralCutCenter A c a`,
  then `E(A_ex, c_ex) ⊆ E(A', c')`, `det A' < exp (-1 / (2 (n + 1))) * det A`, and
  `(1 / 4) • A ≤ A' ≤ 4 • A`.
- `perturbedPolytope_subset_ball`, `exists_ball_subset_perturbedPolytope`,
  `perturbedPolytope_empty_of_notMem`: exact equivalence between `C ∈ LPFeasibility` and
  nonemptiness of `perturbedPolytope C L`, with explicit inner and outer ball radii.
- `ellipsoid_volume_contradiction`: volume contraction bound ruling out nonemptiness after
  `paramN L` rounded central cuts.
-/

public section

namespace Cslib.Analysis.Convex

open Finset Matrix MeasureTheory Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped Nat MatrixOrder

/-! ### Part 1: Loewner order, determinant and inverse monotonicity, and rounded central cuts -/

section Loewner

theorem posSemidef_sub_iff_le {ι : Type*} {A B : Matrix ι ι ℝ} :
    A ≤ B ↔ (B - A).PosSemidef := by rfl

theorem posDef_of_posDef_le {ι : Type*} {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hAB : A ≤ B) :
    B.PosDef := by
  have h : B = A + (B - A) := (add_sub_cancel A B).symm
  rw [h]
  exact hA.add_posSemidef hAB

theorem le_of_quad_le {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hAsym : A.IsSymm) (hBsym : B.IsSymm)
    (h : ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) : A ≤ B := by
  rw [posSemidef_sub_iff_le, posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hBsym.sub hAsym
  · simpa [star_trivial, sub_mulVec, dotProduct_sub] using sub_nonneg.mpr (h x)

theorem quad_le_of_le {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hAB : A ≤ B) (x : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
  have hnn : 0 ≤ x ⬝ᵥ ((B - A) *ᵥ x) := by simpa using hAB.dotProduct_mulVec_nonneg x
  simpa [sub_mulVec, dotProduct_sub, sub_nonneg] using hnn

theorem cong_le_cong {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (M : Matrix ι ι ℝ) (hAB : A ≤ B) :
    Mᵀ * A * M ≤ Mᵀ * B * M := by
  rw [posSemidef_sub_iff_le]
  have hsub : Mᵀ * B * M - Mᵀ * A * M = Mᴴ * (B - A) * M := by
    simp [Matrix.mul_sub, Matrix.sub_mul, conjTranspose_eq_transpose_of_trivial]
  rw [hsub]
  exact hAB.conjTranspose_mul_mul_same M

theorem smul_le_smul_of_nonneg {ι : Type*} {A B : Matrix ι ι ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hAB : A ≤ B) : c • A ≤ c • B := by
  rw [posSemidef_sub_iff_le, ← smul_sub]
  exact hAB.smul hc

theorem smul_le_smul_of_le_of_posSemidef {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) : c₁ • A ≤ c₂ • A := by
  rw [posSemidef_sub_iff_le, ← sub_smul]
  exact hA.smul (sub_nonneg.mpr hc)

private lemma posDef_sqrt_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ S : Matrix ι ι ℝ, Sᵀ = S ∧ S * A * S = 1 ∧ S.det ^ 2 = A.det⁻¹ ∧ S.PosDef := by
  set R := CFC.sqrt A
  have hRn : 0 ≤ R := CFC.sqrt_nonneg A
  have hRpsd : R.PosSemidef := nonneg_iff_posSemidef.mp hRn
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hRdet : R.det = √A.det := by simpa using hA.posSemidef.det_sqrt
  have hRdet_pos : 0 < R.det := by rw [hRdet]; exact Real.sqrt_pos.mpr hA.det_pos
  have hRpd : R.PosDef := hRpsd.posDef_iff_det_ne_zero.mpr hRdet_pos.ne'
  set S := R⁻¹
  have hSpd : S.PosDef := hRpd.inv
  have hSsym : Sᵀ = S := hSpd.isHermitian.isSymm.eq
  have hSR : S * R = 1 := nonsing_inv_mul R ((isUnit_iff_isUnit_det R).mp hRpd.isUnit)
  have hRS : R * S = 1 := mul_nonsing_inv R ((isUnit_iff_isUnit_det R).mp hRpd.isUnit)
  have hSAS : S * A * S = 1 := by
    calc S * A * S = S * (R * R) * S := by rw [hRR]
      _ = (S * R) * (R * S) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSR, hRS, Matrix.one_mul]
  have hSdet2 : S.det ^ 2 = A.det⁻¹ := by
    have hmul : (S * A * S).det = 1 := by rw [hSAS, det_one]
    rw [det_mul, det_mul] at hmul
    have hAdet : A.det ≠ 0 := hA.det_pos.ne'
    calc S.det ^ 2 = S.det * S.det := sq _
      _ = (S.det * A.det * S.det) * A.det⁻¹ := by field_simp
      _ = A.det⁻¹ := by rw [hmul, one_mul]
  exact ⟨S, hSsym, hSAS, hSdet2, hSpd⟩

/-- Loewner monotonicity of the determinant on real positive definite matrices. -/
theorem det_le_det_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hAB : A ≤ B) :
    A.det ≤ B.det := by
  obtain ⟨S, hSsym, hSAS, hSdet2, -⟩ := posDef_sqrt_inv hA
  set M := S * B * S
  have h1leM : (1 : Matrix ι ι ℝ) ≤ M := by
    have hc := cong_le_cong S hAB
    rwa [hSsym, hSAS] at hc
  have hMpd : M.PosDef := posDef_of_posDef_le PosDef.one h1leM
  have heig : ∀ i : ι, (1 : ℝ) ≤ hMpd.isHermitian.eigenvalues i := fun i ↦ by
    have hv := hMpd.isHermitian.eigenvalues_eq i
    simp only [RCLike.re_to_real, star_trivial] at hv
    set v : ι → ℝ := ⇑(hMpd.isHermitian.eigenvectorBasis i)
    have hnorm : v ⬝ᵥ v = 1 := by
      have h1 := hMpd.isHermitian.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h1
      have hsq : ∑ j : ι, ‖v j‖ ^ 2 = 1 := by
        have := congrArg (· ^ 2) h1
        simpa [Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)] using this
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
    have hq := quad_le_of_le h1leM v
    simpa [one_mulVec, hnorm, ← hv] using hq
  have hMdet : 1 ≤ M.det := by
    rw [hMpd.isHermitian.det_eq_prod_eigenvalues]
    have hprod : ∀ s : Finset ι, (1 : ℝ) ≤ ∏ i ∈ s, hMpd.isHermitian.eigenvalues i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha1 := heig a
        nlinarith
    exact hprod Finset.univ
  have hMdet_eq : M.det = B.det * A.det⁻¹ := by
    calc M.det = S.det * B.det * S.det := by simp [M, det_mul]
      _ = B.det * S.det ^ 2 := by ring
      _ = B.det * A.det⁻¹ := by rw [hSdet2]
  rw [hMdet_eq, le_mul_inv_iff₀ hA.det_pos, one_mul] at hMdet
  exact hMdet

private lemma inv_le_one_of_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (h1M : 1 ≤ M) :
    M⁻¹ ≤ 1 := by
  obtain ⟨T, hTsym, hTMT, -, hTpd⟩ := posDef_sqrt_inv hM
  have hc := cong_le_cong T h1M
  rw [hTsym, Matrix.mul_one, hTMT] at hc
  have hTT : T * T = M⁻¹ := by
    have hTunit : IsUnit T := hTpd.isUnit
    have hinv : M * (T * T) = 1 := by
      have h1 : T⁻¹ * (T * M * T) * T = T⁻¹ * 1 * T := by rw [hTMT]
      rw [Matrix.mul_one, nonsing_inv_mul _ ((isUnit_iff_isUnit_det T).mp hTunit)] at h1
      have h2 : T⁻¹ * (T * M * T) * T = (T⁻¹ * T) * (M * (T * T)) := by
        simp only [Matrix.mul_assoc]
      rw [h2, nonsing_inv_mul _ ((isUnit_iff_isUnit_det T).mp hTunit), Matrix.one_mul] at h1
      exact h1
    exact (inv_eq_right_inv hinv).symm
  rwa [hTT] at hc

/-- Loewner antitonicity of the inverse on real positive definite matrices. -/
theorem inv_le_inv_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hAB : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  obtain ⟨S, hSsym, hSAS, -, hSpd⟩ := posDef_sqrt_inv hA
  set M := S * B * S
  have h1M : (1 : Matrix ι ι ℝ) ≤ M := by
    have hc := cong_le_cong S hAB
    rwa [hSsym, hSAS] at hc
  have hMpd : M.PosDef := posDef_of_posDef_le PosDef.one h1M
  have hMinv : M⁻¹ ≤ 1 := inv_le_one_of_one_le hMpd h1M
  have hc := cong_le_cong S hMinv
  rw [hSsym, Matrix.mul_one] at hc
  have hSS : S * S = A⁻¹ := by
    have hSunit : IsUnit S := hSpd.isUnit
    have hinv : A * (S * S) = 1 := by
      have h1 : S⁻¹ * (S * A * S) * S = S⁻¹ * 1 * S := by rw [hSAS]
      rw [Matrix.mul_one, nonsing_inv_mul _ ((isUnit_iff_isUnit_det S).mp hSunit)] at h1
      have h2 : S⁻¹ * (S * A * S) * S = (S⁻¹ * S) * (A * (S * S)) := by
        simp only [Matrix.mul_assoc]
      rw [h2, nonsing_inv_mul _ ((isUnit_iff_isUnit_det S).mp hSunit), Matrix.one_mul] at h1
      exact h1
    exact (inv_eq_right_inv hinv).symm
  have hSMS : S * M⁻¹ * S = B⁻¹ := by
    have hSunit : IsUnit S := hSpd.isUnit
    have hmul : (S * M⁻¹ * S) * B = 1 := by
      have hMunit : IsUnit M := hMpd.isUnit
      have h1 : S * M⁻¹ * S * B * S = S := by
        calc S * M⁻¹ * S * B * S = S * (M⁻¹ * (S * B * S)) := by simp only [Matrix.mul_assoc]
          _ = S * (M⁻¹ * M) := rfl
          _ = S * 1 := by rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det M).mp hMunit)]
          _ = S := Matrix.mul_one S
      have h2 := congrArg (· * S⁻¹) h1
      simp only [Matrix.mul_assoc,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det S).mp hSunit), Matrix.mul_one] at h2
      simpa only [Matrix.mul_assoc] using h2
    exact (inv_eq_left_inv hmul).symm
  rwa [hSMS, hSS] at hc

private lemma abs_quad_le_of_entry_le {ι : Type*} [Fintype ι] {E : Matrix ι ι ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hE : ∀ i j, |E i j| ≤ ε) (x : ι → ℝ) :
    |x ⬝ᵥ (E *ᵥ x)| ≤ (Fintype.card ι : ℝ) * ε * (x ⬝ᵥ x) := by
  have h1 : x ⬝ᵥ (E *ᵥ x) = ∑ i : ι, ∑ j : ι, x i * E i j * x j := by
    simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [h1]
  have hsum : ∑ i : ι, ∑ j : ι, ε * ((x i ^ 2 + x j ^ 2) / 2) =
      (Fintype.card ι : ℝ) * ε * (x ⬝ᵥ x) := by
    have hinner : ∀ i : ι, ∑ j : ι, (x i ^ 2 + x j ^ 2) / 2 =
        ((Fintype.card ι : ℝ) * x i ^ 2 + ∑ j : ι, x j ^ 2) / 2 := fun i ↦ by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    simp_rw [← Finset.mul_sum, hinner, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [dotProduct, ← sq]
    ring
  calc |∑ i : ι, ∑ j : ι, x i * E i j * x j|
      ≤ ∑ i : ι, |∑ j : ι, x i * E i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ∑ j : ι, |x i * E i j * x j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ∑ j : ι, ε * ((x i ^ 2 + x j ^ 2) / 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hsq : |x i| * |x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
          have := two_mul_le_add_sq |x i| |x j|
          simp only [sq_abs] at this
          linarith
        calc |x i| * |E i j| * |x j| = |E i j| * (|x i| * |x j|) := by ring
          _ ≤ ε * (|x i| * |x j|) :=
              mul_le_mul_of_nonneg_right (hE i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ ≤ ε * ((x i ^ 2 + x j ^ 2) / 2) := mul_le_mul_of_nonneg_left hsq hε
    _ = (Fintype.card ι : ℝ) * ε * (x ⬝ᵥ x) := hsum

/-- A symmetric perturbation matrix with entrywise bound `ε` lies in `[-(n ε) • 1, (n ε) • 1]`. -/
theorem le_of_symm_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℝ} (hEsym : E.IsSymm) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ∀ i j, |E i j| ≤ ε) :
    (-((Fintype.card ι : ℝ) * ε)) • (1 : Matrix ι ι ℝ) ≤ E ∧
      E ≤ ((Fintype.card ι : ℝ) * ε) • (1 : Matrix ι ι ℝ) := by
  have h1sym : (1 : Matrix ι ι ℝ).IsSymm := isSymm_one
  refine ⟨le_of_quad_le (h1sym.smul _) hEsym fun x ↦ ?_,
    le_of_quad_le hEsym (h1sym.smul _) fun x ↦ ?_⟩
  · have h := (abs_le.mp (abs_quad_le_of_entry_le hε hE x)).1
    simpa [neg_smul, neg_mulVec, dotProduct_neg, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul] using h
  · have h := (abs_le.mp (abs_quad_le_of_entry_le hε hE x)).2
    simpa [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using h

/-- Rank-one central-cut direction outer product satisfies `b bᵀ ≤ A`. -/
theorem vecMulVec_centralCutDir_le {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {a : ι → ℝ} (ha : a ≠ 0) :
    vecMulVec (centralCutDir A a) (centralCutDir A a) ≤ A := by
  have hs : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa using hA.dotProduct_mulVec_pos ha
  have hsym : (vecMulVec (centralCutDir A a) (centralCutDir A a)).IsSymm := by
    ext i j; simp [vecMulVec_apply, mul_comm]
  refine le_of_quad_le hsym hA.isHermitian.isSymm fun v ↦ ?_
  have hcs := hA.star_dotProduct_mulVec_mul_le v a
  simp only [star_trivial] at hcs
  have hq : v ⬝ᵥ (vecMulVec (centralCutDir A a) (centralCutDir A a) *ᵥ v) =
      (v ⬝ᵥ (A *ᵥ a)) ^ 2 / (a ⬝ᵥ (A *ᵥ a)) := by
    rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (centralCutDir A a) v, centralCutDir, dotProduct_smul, smul_eq_mul]
    have hsq : (√(a ⬝ᵥ (A *ᵥ a)))⁻¹ * (√(a ⬝ᵥ (A *ᵥ a)))⁻¹ = (a ⬝ᵥ (A *ᵥ a))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hs.le]
    calc ((√(a ⬝ᵥ (A *ᵥ a)))⁻¹ * (v ⬝ᵥ (A *ᵥ a))) * ((√(a ⬝ᵥ (A *ᵥ a)))⁻¹ * (v ⬝ᵥ (A *ᵥ a)))
        = (v ⬝ᵥ (A *ᵥ a)) ^ 2 * ((√(a ⬝ᵥ (A *ᵥ a)))⁻¹ * (√(a ⬝ᵥ (A *ᵥ a)))⁻¹) := by ring
      _ = (v ⬝ᵥ (A *ᵥ a)) ^ 2 / (a ⬝ᵥ (A *ᵥ a)) := by rw [hsq, div_eq_mul_inv]
  rw [hq, div_le_iff₀ hs]
  simpa [sq, mul_comm] using hcs

/-- The exact central-cut shape matrix satisfies `(1 / 4) • A ≤ centralCutShape A a ≤ 2 • A`. -/
theorem centralCutShape_loewner_bounds {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {a : ι → ℝ} (ha : a ≠ 0) :
    ((1 : ℝ) / 4) • A ≤ centralCutShape A a ∧ centralCutShape A a ≤ (2 : ℝ) • A := by
  have hpos : 0 < Fintype.card ι :=
    Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp fun _ ↦ ha (Subsingleton.elim _ _))
  by_cases h1 : Fintype.card ι = 1
  · rw [centralCutShape_of_card_eq_one hA ha h1]
    exact ⟨le_rfl, smul_le_smul_of_le_of_posSemidef hA.posSemidef (by norm_num)⟩
  · have h2 : 2 ≤ Fintype.card ι := by omega
    set n : ℝ := (Fintype.card ι : ℝ)
    have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr h2
    have hnn : (0 : ℝ) < n ^ 2 - 1 := by nlinarith
    have hc1_lo : (1 : ℝ) / 4 ≤ n ^ 2 / (n ^ 2 - 1) := by
      rw [div_le_div_iff₀ (by norm_num) hnn]; nlinarith
    have hc1_hi : n ^ 2 / (n ^ 2 - 1) ≤ 2 := by
      rw [div_le_iff₀ hnn]; nlinarith
    have hc2_lo : (1 : ℝ) / 4 ≤ (n / (n + 1)) ^ 2 := by
      have h : (1 : ℝ) / 2 ≤ n / (n + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      nlinarith
    have hc2_hi : (n / (n + 1)) ^ 2 ≤ 2 := by
      have h : n / (n + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have h0 : 0 ≤ n / (n + 1) := by positivity
      nlinarith
    set B := vecMulVec (centralCutDir A a) (centralCutDir A a)
    have hB0 : B.PosSemidef := by
      simpa [B] using posSemidef_vecMulVec_self_star (centralCutDir A a)
    have hBA : (A - B).PosSemidef := vecMulVec_centralCutDir_le hA ha
    have hdef : centralCutShape A a =
        (n ^ 2 / (n ^ 2 - 1)) • (A - B) + (n / (n + 1)) ^ 2 • B := by
      rw [centralCutShape_of_two_le_card A a h2]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul, n, B]
      have hnn0 : ((Fintype.card ι : ℝ) ^ 2 - 1) ≠ 0 := by
        simpa [n] using hnn.ne'
      have hn10 : (Fintype.card ι : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hsplit : ∀ c : ℝ, c • A = c • (A - B) + c • B := fun c ↦ by
      rw [← smul_add, sub_add_cancel]
    rw [hdef]
    constructor
    · rw [hsplit]
      exact add_le_add (smul_le_smul_of_le_of_posSemidef hBA hc1_lo)
        (smul_le_smul_of_le_of_posSemidef hB0 hc2_lo)
    · rw [hsplit]
      exact add_le_add (smul_le_smul_of_le_of_posSemidef hBA hc1_hi)
        (smul_le_smul_of_le_of_posSemidef hB0 hc2_hi)

/-- Strict determinant contraction of an exact central cut:
`det (centralCutShape A a) < exp (-1 / (n + 1)) * det A`. -/
theorem det_centralCutShape_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {a : ι → ℝ} (ha : a ≠ 0) :
    (centralCutShape A a).det < Real.exp (-1 / ((Fintype.card ι : ℝ) + 1)) * A.det := by
  have hvol := volume_ellipsoid_centralCut_lt hA ha 0
  rw [volume_ellipsoid (hA.centralCutShape ha), volume_ellipsoid hA, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hvol
  have hlt_enn : ENNReal.ofReal √(centralCutShape A a).det <
      ENNReal.ofReal (Real.exp (-1 / (2 * ((Fintype.card ι : ℝ) + 1))) * √A.det) := by
    by_contra hge
    push Not at hge
    exact not_le_of_gt hvol (mul_le_mul_left hge _)
  have hpos_rhs : 0 < Real.exp (-1 / (2 * ((Fintype.card ι : ℝ) + 1))) * √A.det :=
    mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hA.det_pos)
  have hlt : √(centralCutShape A a).det <
      Real.exp (-1 / (2 * ((Fintype.card ι : ℝ) + 1))) * √A.det :=
    (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mp hlt_enn
  have hsq : (√(centralCutShape A a).det) ^ 2 <
      (Real.exp (-1 / (2 * ((Fintype.card ι : ℝ) + 1))) * √A.det) ^ 2 :=
    pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
  rw [Real.sq_sqrt (hA.centralCutShape ha).det_pos.le, mul_pow,
    Real.sq_sqrt hA.det_pos.le, ← Real.exp_natCast_mul] at hsq
  convert hsq using 3
  push_cast
  field_simp

/-- **Inflated rounded central-cut step**: if symmetric `A'` approximates `α • centralCutShape A a`
within relative Loewner tolerance `η = 1 / (32 n (n + 1))` where `α = 1 + 1 / (4 n (n + 1))`, and
`c'` approximates `centralCutCenter A c a` with `(c' - c_ex)ᵀ A_ex⁻¹ (c' - c_ex) ≤ η²`, then
`E(A_ex, c_ex) ⊆ E(A', c')`, `det A' < exp (-1 / (2 (n + 1))) * det A`, and
`(1 / 4) • A ≤ A' ≤ 4 • A`. -/
theorem rounded_centralCut_containment_and_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A A' : Matrix ι ι ℝ} {c c' a : ι → ℝ}
    (hA : A.PosDef) (ha : a ≠ 0)
    (hlo : (1 - 1 / (32 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1))) •
      ((1 + 1 / (4 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1))) •
        centralCutShape A a) ≤ A')
    (hhi : A' ≤ (1 + 1 / (32 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1))) •
      ((1 + 1 / (4 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1))) •
        centralCutShape A a))
    (hcerr : (c' - centralCutCenter A c a) ⬝ᵥ
      ((centralCutShape A a)⁻¹ *ᵥ (c' - centralCutCenter A c a)) ≤
      (1 / (32 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1))) ^ 2) :
    A'.PosDef ∧
      ellipsoid (centralCutShape A a) (centralCutCenter A c a) ⊆ ellipsoid A' c' ∧
      A'.det < Real.exp (-1 / (2 * ((Fintype.card ι : ℝ) + 1))) * A.det ∧
      ((1 : ℝ) / 4) • A ≤ A' ∧ A' ≤ (4 : ℝ) • A := by
  have hcard : 1 ≤ Fintype.card ι :=
    Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp fun _ ↦ ha (Subsingleton.elim _ _))
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hcard
  set T : ℝ := n * (n + 1)
  have hT2 : (2 : ℝ) ≤ T := by nlinarith
  set α : ℝ := 1 + 1 / (4 * T)
  set η : ℝ := 1 / (32 * T)
  have hα_pos : 0 < α := by positivity
  have hη_le : η ≤ 1 / 64 := by
    simp only [η]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h1mη_pos : 0 < 1 - η := by linarith
  set Aex := centralCutShape A a
  set cex := centralCutCenter A c a
  have hAex : Aex.PosDef := hA.centralCutShape ha
  have hlo' : ((1 - η) * α) • Aex ≤ A' := by simpa [mul_smul, α, η, T, mul_assoc] using hlo
  have hhi' : A' ≤ ((1 + η) * α) • Aex := by simpa [mul_smul, α, η, T, mul_assoc] using hhi
  have hA'pd : A'.PosDef := posDef_of_posDef_le (hAex.smul (mul_pos h1mη_pos hα_pos)) hlo'
  -- Containment: `E(Aex, cex) ⊆ E(A', c')`
  have hsub : ellipsoid Aex cex ⊆ ellipsoid A' c' := by
    intro x hx
    rw [mem_ellipsoid] at hx ⊢
    set u := x - cex
    set v := cex - c'
    have hxv : x - c' = u + v := by simp [u, v]
    have hv_bound : v ⬝ᵥ (Aex⁻¹ *ᵥ v) ≤ η ^ 2 := by
      have hv_eq : v = -(c' - cex) := by simp [v]
      rw [hv_eq, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
      simpa [η, T, mul_assoc] using hcerr
    have hinv_le : A'⁻¹ ≤ (((1 - η) * α)⁻¹) • Aex⁻¹ := by
      have h := inv_le_inv_of_le (hAex.smul (mul_pos h1mη_pos hα_pos)) hlo'
      have hsm : (((1 - η) * α) • Aex)⁻¹ = ((1 - η) * α)⁻¹ • Aex⁻¹ := by
        refine inv_eq_left_inv ?_
        rw [smul_mul_smul_comm, inv_mul_cancel₀ (mul_pos h1mη_pos hα_pos).ne', one_smul,
          nonsing_inv_mul _ ((isUnit_iff_isUnit_det Aex).mp hAex.isUnit)]
      rwa [hsm] at h
    have hcs := hAex.inv.star_dotProduct_mulVec_mul_le u v
    simp only [star_trivial] at hcs
    have huv_le : u ⬝ᵥ (Aex⁻¹ *ᵥ v) ≤ η := by
      have hsq : (u ⬝ᵥ (Aex⁻¹ *ᵥ v)) ^ 2 ≤ η ^ 2 := by
        have h1 : (u ⬝ᵥ (Aex⁻¹ *ᵥ u)) * (v ⬝ᵥ (Aex⁻¹ *ᵥ v)) ≤ 1 * η ^ 2 :=
          mul_le_mul hx hv_bound (by simpa using hAex.inv.posSemidef.dotProduct_mulVec_nonneg v)
            zero_le_one
        linarith [sq (u ⬝ᵥ (Aex⁻¹ *ᵥ v))]
      exact le_of_sq_le_sq hsq (by positivity)
    have hsym : v ⬝ᵥ (Aex⁻¹ *ᵥ u) = u ⬝ᵥ (Aex⁻¹ *ᵥ v) :=
      hAex.inv.isHermitian.isSymm.dotProduct_mulVec_comm
    have hquad_ex : (u + v) ⬝ᵥ (Aex⁻¹ *ᵥ (u + v)) ≤ (1 + η) ^ 2 := by
      have hexp : (u + v) ⬝ᵥ (Aex⁻¹ *ᵥ (u + v)) =
          u ⬝ᵥ (Aex⁻¹ *ᵥ u) + 2 * (u ⬝ᵥ (Aex⁻¹ *ᵥ v)) + v ⬝ᵥ (Aex⁻¹ *ᵥ v) := by
        simp only [mulVec_add, dotProduct_add, add_dotProduct, hsym]; ring
      rw [hexp]; nlinarith
    have hcoeff : (1 + η) ^ 2 ≤ (1 - η) * α := by
      have hdiff : (1 - η) * α - (1 + η) ^ 2 = (160 * T - 9) / (1024 * T ^ 2) := by
        simp only [α, η]; field_simp; ring
      have hpos : 0 ≤ (160 * T - 9) / (1024 * T ^ 2) := div_nonneg (by linarith) (by positivity)
      linarith
    rw [hxv]
    calc (u + v) ⬝ᵥ (A'⁻¹ *ᵥ (u + v))
        ≤ (u + v) ⬝ᵥ ((((1 - η) * α)⁻¹ • Aex⁻¹) *ᵥ (u + v)) := quad_le_of_le hinv_le (u + v)
      _ = ((1 - η) * α)⁻¹ * ((u + v) ⬝ᵥ (Aex⁻¹ *ᵥ (u + v))) := by
          simp [smul_mulVec, dotProduct_smul, smul_eq_mul]
      _ ≤ ((1 - η) * α)⁻¹ * (1 + η) ^ 2 :=
          mul_le_mul_of_nonneg_left hquad_ex (inv_nonneg.mpr (mul_pos h1mη_pos hα_pos).le)
      _ ≤ ((1 - η) * α)⁻¹ * ((1 - η) * α) :=
          mul_le_mul_of_nonneg_left hcoeff (inv_nonneg.mpr (mul_pos h1mη_pos hα_pos).le)
      _ = 1 := inv_mul_cancel₀ (mul_pos h1mη_pos hα_pos).ne'
  -- Determinant bound
  have hdet : A'.det < Real.exp (-1 / (2 * (n + 1))) * A.det := by
    have h1 : A'.det ≤ (((1 + η) * α) • Aex).det := det_le_det_of_le hA'pd hhi'
    rw [det_smul] at h1
    have hfac : (1 + η) * α ≤ 1 + 1 / (2 * T) := by
      have hdiff : (1 + 1 / (2 * T)) - (1 + η) * α = (28 * T - 1) / (128 * T ^ 2) := by
        simp only [α, η]; field_simp; ring
      have hpos : 0 ≤ (28 * T - 1) / (128 * T ^ 2) := div_nonneg (by linarith) (by positivity)
      linarith
    have hpow : ((1 + η) * α) ^ Fintype.card ι ≤ Real.exp (1 / (2 * (n + 1))) := by
      have hexp1 : (1 + η) * α ≤ Real.exp (1 / (2 * T)) :=
        hfac.trans (by simpa [add_comm] using Real.add_one_le_exp (1 / (2 * T)))
      calc ((1 + η) * α) ^ Fintype.card ι
          ≤ (Real.exp (1 / (2 * T))) ^ Fintype.card ι :=
            pow_le_pow_left₀ (by positivity) hexp1 _
        _ = Real.exp ((Fintype.card ι : ℝ) * (1 / (2 * T))) := (Real.exp_natCast_mul _ _).symm
        _ = Real.exp (1 / (2 * (n + 1))) := by
            congr 1; simp only [T, n]; field_simp
    have hex_lt := det_centralCutShape_lt hA ha
    calc A'.det ≤ ((1 + η) * α) ^ Fintype.card ι * Aex.det := h1
      _ ≤ Real.exp (1 / (2 * (n + 1))) * Aex.det :=
          mul_le_mul_of_nonneg_right hpow hAex.det_pos.le
      _ < Real.exp (1 / (2 * (n + 1))) * (Real.exp (-1 / (n + 1)) * A.det) :=
          mul_lt_mul_of_pos_left hex_lt (Real.exp_pos _)
      _ = Real.exp (-1 / (2 * (n + 1))) * A.det := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring
  -- Conditioning bounds `(1/4) A ≤ A' ≤ 4 A`
  obtain ⟨hcut_lo, hcut_hi⟩ := centralCutShape_loewner_bounds hA ha
  have h1_le_lo : (1 : ℝ) ≤ (1 - η) * α := by
    have hdiff : (1 - η) * α - 1 = (28 * T - 1) / (128 * T ^ 2) := by
      simp only [α, η]; field_simp; ring
    have hpos : 0 ≤ (28 * T - 1) / (128 * T ^ 2) := div_nonneg (by linarith) (by positivity)
    linarith
  have hhi_le_2 : (1 + η) * α ≤ 2 := by
    have hα_le : α ≤ 9 / 8 := by
      have h1 : 1 / (4 * T) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      simp only [α]; linarith
    nlinarith
  have hAex_le_lo : Aex ≤ ((1 - η) * α) • Aex := by
    simpa using smul_le_smul_of_le_of_posSemidef hAex.posSemidef h1_le_lo
  have hA'_lo : ((1 : ℝ) / 4) • A ≤ A' := hcut_lo.trans (hAex_le_lo.trans hlo')
  have hA'_hi : A' ≤ (4 : ℝ) • A := by
    calc A' ≤ ((1 + η) * α) • Aex := hhi'
      _ ≤ (2 : ℝ) • Aex := smul_le_smul_of_le_of_posSemidef hAex.posSemidef hhi_le_2
      _ ≤ (2 : ℝ) • ((2 : ℝ) • A) := smul_le_smul_of_nonneg (by norm_num) hcut_hi
      _ = (4 : ℝ) • A := by rw [smul_smul]; norm_num
  exact ⟨hA'pd, hsub, hdet, hA'_lo, hA'_hi⟩

end Loewner

/-! ### Part 2: Perturbation equivalence and ball sandwich for rational linear systems -/

section Perturbation

/-- The integer parameter `E = (3 L + 3) * (6 L)` bounding basic-solution numerators,
denominators, and Farkas multipliers for systems of encoded length `L`. -/
@[expose] def paramE (L : ℕ) : ℕ := (3 * L + 3) * (6 * L)

/-- Perturbation exponent `K_D = E + L + 1` (`ε = 2 ^ (-K_D)`). -/
@[expose] def paramKD (L : ℕ) : ℕ := paramE L + L + 1

/-- Outer ball radius exponent `K_R = E + L + 1` (`R = 2 ^ K_R`). -/
@[expose] def paramKR (L : ℕ) : ℕ := paramE L + L + 1

/-- Inner ball radius exponent `K_r = K_D + 2 L + 2` (`r = 2 ^ (-K_r)`). -/
@[expose] def paramKr (L : ℕ) : ℕ := paramKD L + 2 * L + 2

/-- Ellipsoid iteration count `N = 4 L (L + 1) (K_R + K_r) + 1`. -/
@[expose] def paramN (L : ℕ) : ℕ := 4 * L * (L + 1) * (paramKR L + paramKr L) + 1

/-- Fixed-point binary precision `p = 4 N + 2 K_R + 4 L + 30`. -/
@[expose] def paramP (L : ℕ) : ℕ := 4 * paramN L + 2 * paramKR L + 4 * L + 30

theorem paramKD_le_paramP (L : ℕ) : paramKD L ≤ paramP L := by
  simp only [paramP, paramKR, paramKD]; omega

theorem two_mul_add_one_le_paramP {L k : ℕ} (hk : k < paramN L) : 2 * k + 1 ≤ paramP L := by
  simp only [paramP]; omega

theorem le_paramP_add_paramKR {L k : ℕ} (hk : k < paramN L) : k ≤ paramP L + paramKR L := by
  simp only [paramP]; omega

theorem computableInPolyTime_paramE :
    ComputableInPolyTime paramE encUnary encUnary := by unfold paramE; fun_prop

theorem computableInPolyTime_paramKD :
    ComputableInPolyTime paramKD encUnary encUnary := by unfold paramKD paramE; fun_prop

theorem computableInPolyTime_paramKR :
    ComputableInPolyTime paramKR encUnary encUnary := by unfold paramKR paramE; fun_prop

theorem computableInPolyTime_paramKr :
    ComputableInPolyTime paramKr encUnary encUnary := by unfold paramKr paramKD paramE; fun_prop

theorem computableInPolyTime_paramN :
    ComputableInPolyTime paramN encUnary encUnary := by
  unfold paramN paramKR paramKr paramKD paramE; fun_prop

theorem computableInPolyTime_paramP :
    ComputableInPolyTime paramP encUnary encUnary := by
  unfold paramP paramN paramKR paramKr paramKD paramE; fun_prop

/-- The bounded `2 ^ (-K_D)`-perturbed polytope `P_ε(C, L)` in `ℝ^L`. -/
def perturbedPolytope (C : List LinearInequality) (L : ℕ) : Set (Fin L → ℝ) :=
  {x | (∀ i : Fin C.length,
        ((LPFeasibility.matrix C L).map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤
          (LPFeasibility.rhs C i : ℝ) + ((2 : ℝ) ^ (paramKD L))⁻¹) ∧
      ∀ j : Fin L, |x j| ≤ ((2 : ℕ) ^ paramE L : ℝ) + 1}

theorem mem_perturbedPolytope_iff {C : List LinearInequality} {L : ℕ} {x : Fin L → ℝ} :
    x ∈ perturbedPolytope C L ↔
      (∀ i : Fin C.length,
        ((LPFeasibility.matrix C L).map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤
          (LPFeasibility.rhs C i : ℝ) + ((2 : ℝ) ^ (paramKD L))⁻¹) ∧
      ∀ j : Fin L, |x j| ≤ ((2 : ℕ) ^ paramE L : ℝ) + 1 := by rfl

private lemma factorial_mul_pow_le_paramE {k l L B : ℕ} (hk : k ≤ 3 * L) (hl : l ≤ L + 1)
    (hB : B + 1 ≤ 2 ^ (L + 1)) :
    k ! * (l * (B + 1) ^ 2 + 1) ^ k ≤ 2 ^ paramE L := by
  set T := 2 ^ (3 * L + 3) with hT
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have hkT : k ≤ T := (by omega : k ≤ 3 * L + 3).trans Nat.lt_two_pow_self.le
  have hbase : l * (B + 1) ^ 2 + 1 ≤ T := by
    have h1 : l * (B + 1) ^ 2 + 1 ≤ (l + 1) * (B + 1) ^ 2 := by
      have : 1 ≤ (B + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    have h2 : l + 1 ≤ 2 ^ (L + 1) := (by omega : l + 1 ≤ L + 2).trans Nat.lt_two_pow_self
    have h3 : (B + 1) ^ 2 ≤ 2 ^ (2 * L + 2) :=
      (Nat.pow_le_pow_left hB 2).trans_eq (by rw [← pow_mul]; ring_nf)
    calc l * (B + 1) ^ 2 + 1 ≤ (l + 1) * (B + 1) ^ 2 := h1
      _ ≤ 2 ^ (L + 1) * 2 ^ (2 * L + 2) := Nat.mul_le_mul h2 h3
      _ = T := by rw [hT, ← pow_add]; ring_nf
  calc k ! * (l * (B + 1) ^ 2 + 1) ^ k ≤ T ^ k * T ^ k :=
        Nat.mul_le_mul ((Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hkT k))
          (Nat.pow_le_pow_left hbase k)
    _ = T ^ (2 * k) := by rw [← pow_add]; ring_nf
    _ ≤ T ^ (6 * L) := Nat.pow_le_pow_right hT1 (by omega)
    _ = 2 ^ paramE L := by rw [paramE, hT, ← pow_mul]

/-- Every coefficient or bound in a system `C` has absolute value at most `2 ^ L`. -/
theorem abs_entry_le_two_pow_len {C : List LinearInequality} {c : LinearInequality}
    (hc : c ∈ C) {z : ℤ} (hz : z ∈ c.coeffs ∨ z = c.bound) :
    |z| ≤ ((2 ^ (LPFeasibility.encSystem C).length : ℕ) : ℤ) := by
  have hlen : (encIntBin z).length ≤ (LPFeasibility.encSystem C).length := by
    refine le_trans ?_ (length_le_encList_of_mem _ hc)
    rcases hz with hz | rfl
    · exact (length_le_encList_of_mem _ hz).trans (encLinearInequality_coeffs_length_le c)
    · exact encLinearInequality_bound_length_le c
  rw [length_encIntBin] at hlen
  rw [Int.abs_eq_natAbs]
  have h1 : z.natAbs < 2 ^ z.natAbs.size := Nat.lt_size_self _
  have h2 : 2 ^ z.natAbs.size ≤ 2 ^ (LPFeasibility.encSystem C).length :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast (h1.trans_le h2).le

/-- Every row of `C` has length at most `(LPFeasibility.encSystem C).length`. -/
theorem coeffs_length_le_encSystem {C : List LinearInequality} {c : LinearInequality}
    (hc : c ∈ C) : c.coeffs.length ≤ (LPFeasibility.encSystem C).length :=
  (length_le_length_encList _ _).trans
    ((encLinearInequality_coeffs_length_le c).trans (length_le_encList_of_mem _ hc))

/-- The perturbed polytope lies inside the Euclidean ball of radius `2 ^ paramKR L` about `0`. -/
theorem perturbedPolytope_subset_ball (C : List LinearInequality) (L : ℕ) :
    perturbedPolytope C L ⊆
      {x : Fin L → ℝ | (x - 0) ⬝ᵥ (x - 0) ≤ ((2 : ℝ) ^ paramKR L) ^ 2} := by
  intro x hx
  rw [mem_perturbedPolytope_iff] at hx
  simp only [Set.mem_ofPred_eq, sub_zero, dotProduct]
  have hcoord : ∀ j : Fin L, x j * x j ≤ ((2 : ℝ) ^ (paramE L + 1)) ^ 2 := fun j ↦ by
    have h1 : |x j| ≤ (2 : ℝ) ^ (paramE L + 1) := by
      have h2 := hx.2 j
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ paramE L := one_le_pow₀ (by norm_num)
      rw [pow_succ]; push_cast at h2; linarith
    have hsq : |x j| ^ 2 ≤ ((2 : ℝ) ^ (paramE L + 1)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    simpa [sq_abs, sq] using hsq
  calc ∑ j : Fin L, x j * x j
      ≤ ∑ _j : Fin L, ((2 : ℝ) ^ (paramE L + 1)) ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = (L : ℝ) * ((2 : ℝ) ^ (paramE L + 1)) ^ 2 := by simp
    _ ≤ (2 : ℝ) ^ L * ((2 : ℝ) ^ (paramE L + 1)) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
    _ ≤ ((2 : ℝ) ^ paramKR L) ^ 2 := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        refine pow_le_pow_right₀ (by norm_num) ?_
        simp only [paramKR]; omega

/-- If `C` is feasible, then `perturbedPolytope C L` contains a Euclidean ball of radius
`2 ^ (-paramKr L)`. -/
theorem exists_ball_subset_perturbedPolytope {C : List LinearInequality} {L : ℕ}
    (hm : C.length ≤ L) (hrow : ∀ c ∈ C, c.coeffs.length ≤ L)
    (hA : ∀ i j, |LPFeasibility.matrix C L i j| ≤ ((2 ^ L : ℕ) : ℤ))
    (hb : ∀ i, |LPFeasibility.rhs C i| ≤ ((2 ^ L : ℕ) : ℤ))
    (hfeas : C ∈ LPFeasibility) :
    ∃ z : Fin L → ℝ,
      {x : Fin L → ℝ | (x - z) ⬝ᵥ (x - z) ≤ (((2 : ℝ) ^ paramKr L)⁻¹) ^ 2} ⊆
        perturbedPolytope C L := by
  obtain ⟨xQ, hxQ⟩ := (LPFeasibility.mem_iff_exists_mulVec_le hrow).mp hfeas
  obtain ⟨d, p, hd, hAp, hdN, hpN⟩ := exists_int_mulVec_le hA hb hxQ
  simp only [Fintype.card_fin] at hdN hpN
  have h2L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hNE : (((2 * L + C.length)! * (C.length * (2 ^ L + 1) ^ 2 + 1) ^ (2 * L + C.length) : ℕ) :
      ℤ) ≤ ((2 ^ paramE L : ℕ) : ℤ) := by
    exact_mod_cast factorial_mul_pow_le_paramE (by omega) (by omega) (by rw [pow_succ]; omega)
  let z : Fin L → ℝ := fun j ↦ (p j : ℝ) / (d : ℝ)
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hz_ineq : ∀ i : Fin C.length,
      ((LPFeasibility.matrix C L).map (Int.cast : ℤ → ℝ) *ᵥ z) i ≤
        (LPFeasibility.rhs C i : ℝ) := fun i ↦ by
    have hmul : ((LPFeasibility.matrix C L).map (Int.cast : ℤ → ℝ) *ᵥ z) i * (d : ℝ) =
        (((LPFeasibility.matrix C L *ᵥ p) i : ℤ) : ℝ) := by
      simp only [mulVec, dotProduct, map_apply, z, Finset.sum_mul]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_assoc, div_mul_cancel₀ _ hdR.ne']
    have hle : (((LPFeasibility.matrix C L *ᵥ p) i : ℤ) : ℝ) ≤
        (LPFeasibility.rhs C i : ℝ) * (d : ℝ) := by
      have h := hAp i
      simp only [Pi.smul_apply, smul_eq_mul] at h
      rw [mul_comm]; exact_mod_cast h
    exact le_of_mul_le_mul_right (hmul ▸ hle) hdR
  have hz_box : ∀ j : Fin L, |z j| ≤ ((2 : ℕ) ^ paramE L : ℝ) := fun j ↦ by
    rw [abs_div, abs_of_pos hdR, div_le_iff₀ hdR]
    have hpj : |(p j : ℝ)| ≤ ((2 : ℕ) ^ paramE L : ℝ) := by
      exact_mod_cast (hpN j).trans hNE
    calc |(p j : ℝ)| ≤ ((2 : ℕ) ^ paramE L : ℝ) := hpj
      _ = ((2 : ℕ) ^ paramE L : ℝ) * 1 := (mul_one _).symm
      _ ≤ ((2 : ℕ) ^ paramE L : ℝ) * (d : ℝ) :=
          mul_le_mul_of_nonneg_left hd1 (by positivity)
  refine ⟨z, fun x hx ↦ ?_⟩
  rw [mem_perturbedPolytope_iff]
  simp only [Set.mem_ofPred_eq] at hx
  set r : ℝ := ((2 : ℝ) ^ paramKr L)⁻¹
  have hr_pos : 0 < r := by positivity
  have hdiff : ∀ j : Fin L, |x j - z j| ≤ r := fun j ↦ by
    have hterm : (x j - z j) ^ 2 ≤ (x - z) ⬝ᵥ (x - z) := by
      have h1 := Finset.single_le_sum (f := fun k : Fin L ↦ (x k - z k) * (x k - z k))
        (fun k _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
      simpa [dotProduct, Pi.sub_apply, sq] using h1
    exact le_of_sq_le_sq (by simpa [sq_abs] using hterm.trans hx) hr_pos.le
  have hr_le_one : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hsplit : ((LPFeasibility.matrix C L).map (Int.cast : ℤ → ℝ) *ᵥ x) i =
        ((LPFeasibility.matrix C L).map (Int.cast : ℤ → ℝ) *ᵥ z) i +
          ∑ j : Fin L, (LPFeasibility.matrix C L i j : ℝ) * (x j - z j) := by
      simp only [mulVec, dotProduct, map_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit]
    have herr : ∑ j : Fin L, (LPFeasibility.matrix C L i j : ℝ) * (x j - z j) ≤
        ((2 : ℝ) ^ paramKD L)⁻¹ := by
      calc ∑ j : Fin L, (LPFeasibility.matrix C L i j : ℝ) * (x j - z j)
          ≤ ∑ j : Fin L, |(LPFeasibility.matrix C L i j : ℝ) * (x j - z j)| :=
            Finset.sum_le_sum fun j _ ↦ le_abs_self _
        _ ≤ ∑ _j : Fin L, (2 : ℝ) ^ L * r := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            have hAij : |(LPFeasibility.matrix C L i j : ℝ)| ≤ (2 : ℝ) ^ L := by
              exact_mod_cast hA i j
            exact mul_le_mul hAij (hdiff j) (abs_nonneg _) (by positivity)
        _ = (L : ℝ) * (2 : ℝ) ^ L * r := by simp [mul_assoc]
        _ ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ L * r := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ (by positivity)) hr_pos.le
            exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
        _ ≤ ((2 : ℝ) ^ paramKD L)⁻¹ := by
            simp only [r, paramKr]
            rw [← pow_add, mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity),
              ← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [hz_ineq i]
  · calc |x j| = |(x j - z j) + z j| := by ring_nf
      _ ≤ |x j - z j| + |z j| := abs_add_le _ _
      _ ≤ r + ((2 : ℕ) ^ paramE L : ℝ) := add_le_add (hdiff j) (hz_box j)
      _ ≤ ((2 : ℕ) ^ paramE L : ℝ) + 1 := by linarith

/-- If `C` is infeasible, then the perturbed polytope `perturbedPolytope C L` is empty. -/
theorem perturbedPolytope_empty_of_notMem {C : List LinearInequality} {L : ℕ}
    (hm : C.length ≤ L) (hrow : ∀ c ∈ C, c.coeffs.length ≤ L)
    (hA : ∀ i j, |LPFeasibility.matrix C L i j| ≤ ((2 ^ L : ℕ) : ℤ))
    (hb : ∀ i, |LPFeasibility.rhs C i| ≤ ((2 ^ L : ℕ) : ℤ))
    (hinfeas : C ∉ LPFeasibility) :
    perturbedPolytope C L = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  rw [mem_perturbedPolytope_iff] at hx
  have hno : ¬∃ xQ : Fin L → ℚ,
      (LPFeasibility.matrix C L).map (Int.cast : ℤ → ℚ) *ᵥ xQ ≤
        fun i ↦ (LPFeasibility.rhs C i : ℚ) :=
    fun h ↦ hinfeas ((LPFeasibility.mem_iff_exists_mulVec_le hrow).mpr h)
  obtain ⟨y, hy, hyA, hyb, hyN⟩ := exists_int_farkas_certificate hA hb hno
  simp only [Fintype.card_fin] at hyN
  have h2L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hNE : ((C.length ! * ((L + 1) * (2 ^ L + 1) ^ 2 + 1) ^ C.length : ℕ) : ℤ) ≤
      ((2 ^ paramE L : ℕ) : ℤ) := by
    exact_mod_cast factorial_mul_pow_le_paramE (by omega) le_rfl (by rw [pow_succ]; omega)
  let yR : Fin C.length → ℝ := fun i ↦ (y i : ℝ)
  have hyR : ∀ i, 0 ≤ yR i := fun i ↦ by
    dsimp only [yR]
    have hi : (0 : ℤ) ≤ y i := hy i
    exact_mod_cast hi
  have hsum_lhs : yR ⬝ᵥ ((LPFeasibility.matrix C L).map (Int.cast : ℤ → ℝ) *ᵥ x) = 0 := by
    rw [dotProduct_mulVec]
    have h0 : yR ᵥ* (LPFeasibility.matrix C L).map (Int.cast : ℤ → ℝ) = 0 := by
      funext j
      have h := congrFun hyA j
      simp only [vecMul, dotProduct, map_apply, Pi.zero_apply, yR] at h ⊢
      exact_mod_cast h
    rw [h0, zero_dotProduct]
  have hsum_le : yR ⬝ᵥ ((LPFeasibility.matrix C L).map (Int.cast : ℤ → ℝ) *ᵥ x) ≤
      yR ⬝ᵥ (fun i ↦ (LPFeasibility.rhs C i : ℝ)) +
        ((2 : ℝ) ^ paramKD L)⁻¹ * ∑ i : Fin C.length, yR i := by
    have h1 : yR ⬝ᵥ ((LPFeasibility.matrix C L).map (Int.cast : ℤ → ℝ) *ᵥ x) ≤
        ∑ i : Fin C.length, yR i * ((LPFeasibility.rhs C i : ℝ) + ((2 : ℝ) ^ paramKD L)⁻¹) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx.1 i) (hyR i)
    have h2 : ∑ i : Fin C.length, yR i * ((LPFeasibility.rhs C i : ℝ) + ((2 : ℝ) ^ paramKD L)⁻¹) =
        yR ⬝ᵥ (fun i ↦ (LPFeasibility.rhs C i : ℝ)) +
          ((2 : ℝ) ^ paramKD L)⁻¹ * ∑ i : Fin C.length, yR i := by
      simp only [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm]
    linarith
  have hyb_le : yR ⬝ᵥ (fun i ↦ (LPFeasibility.rhs C i : ℝ)) ≤ -1 := by
    have h1 : y ⬝ᵥ LPFeasibility.rhs C ≤ -1 := by omega
    simp only [dotProduct, yR] at h1 ⊢
    exact_mod_cast h1
  have hy_sum_le : ((2 : ℝ) ^ paramKD L)⁻¹ * ∑ i : Fin C.length, yR i ≤ 1 / 2 := by
    have hsum : ∑ i : Fin C.length, yR i ≤ (L : ℝ) * (2 : ℝ) ^ paramE L := by
      calc ∑ i : Fin C.length, yR i
          ≤ ∑ _i : Fin C.length, (2 : ℝ) ^ paramE L := Finset.sum_le_sum fun i _ ↦ by
            dsimp only [yR]
            exact_mod_cast (hyN i).trans hNE
        _ = (C.length : ℝ) * (2 : ℝ) ^ paramE L := by simp
        _ ≤ (L : ℝ) * (2 : ℝ) ^ paramE L :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
    calc ((2 : ℝ) ^ paramKD L)⁻¹ * ∑ i : Fin C.length, yR i
        ≤ ((2 : ℝ) ^ paramKD L)⁻¹ * ((L : ℝ) * (2 : ℝ) ^ paramE L) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ ((2 : ℝ) ^ paramKD L)⁻¹ * ((2 : ℝ) ^ L * (2 : ℝ) ^ paramE L) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
          exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
      _ = 1 / 2 := by
          simp only [paramKD, pow_add, pow_one]
          field_simp
  linarith

/-! ### Part 3: Arithmetic precision bounds and volume-contradiction lemma -/

/-- Truncating integer division by `b > 0` approximates real division within error `1`. -/
theorem abs_intDiv_sub_div_le_one (a : ℤ) {b : ℤ} (hb : 0 < b) :
    |((a / b : ℤ) : ℝ) - (a : ℝ) / (b : ℝ)| ≤ 1 := by
  have hmod_nn : (0 : ℤ) ≤ a % b := Int.emod_nonneg a hb.ne'
  have hmod_lt : a % b < b := Int.emod_lt_of_pos a hb
  have hdiv : (a : ℝ) = (b : ℝ) * ((a / b : ℤ) : ℝ) + ((a % b : ℤ) : ℝ) := by
    exact_mod_cast (Int.mul_ediv_add_emod a b).symm
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hdiff : ((a / b : ℤ) : ℝ) - (a : ℝ) / (b : ℝ) = -(((a % b : ℤ) : ℝ) / (b : ℝ)) := by
    field_simp; linarith
  rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (by exact_mod_cast hmod_nn) hbR.le),
    div_le_one hbR]
  exact_mod_cast hmod_lt.le

/-- `2 ^ (p - k) / 2 ^ p = (2 ^ k)⁻¹` for `k ≤ p`. -/
theorem twoPow_sub_div_eq_inv {p k : ℕ} (hk : k ≤ p) :
    ((2 ^ (p - k) : ℕ) : ℝ) / (2 : ℝ) ^ p = ((2 : ℝ) ^ k)⁻¹ := by
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_eq_iff h2p.ne', eq_inv_mul_iff_mul_eq₀ h2k.ne']
  push_cast
  rw [← pow_add, Nat.add_sub_of_le hk]

/-- `(4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k)`. -/
theorem four_pow_eq_two_pow (k : ℕ) : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
  rw [pow_mul]; norm_num

/-- Matrix entrywise rounding tolerance bound for precision `paramP L`. -/
theorem paramP_matrix_err_le {L k : ℕ} (hLpos : 1 ≤ L) (hk : k < paramN L) :
    (L : ℝ) * ((2 : ℝ) ^ paramP L)⁻¹ ≤
      (1 / (32 * (L : ℝ) * ((L : ℝ) + 1))) *
        ((1 + 1 / (4 * (L : ℝ) * ((L : ℝ) + 1))) *
          (((2 : ℝ) ^ paramKR L) ^ 2 * ((4 : ℝ) ^ k)⁻¹ / 4)) := by
  set p := paramP L
  set N := paramN L
  set R : ℝ := (2 : ℝ) ^ paramKR L
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have h1leα : (1 : ℝ) ≤ 1 + 1 / (4 * (L : ℝ) * ((L : ℝ) + 1)) := by
    have : 0 ≤ 1 / (4 * (L : ℝ) * ((L : ℝ) + 1)) := by positivity
    linarith
  have h1leR2 : (1 : ℝ) ≤ R ^ 2 := by
    have hR1 : (1 : ℝ) ≤ R := one_le_pow₀ (by norm_num)
    nlinarith only [hR1]
  have h4k_le : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hk.le
  have hpoly : 128 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) * (4 : ℝ) ^ N ≤ (2 : ℝ) ^ p := by
    have hL2 : (L : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
    have hL1 : (L : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := L + 1)).le
    calc 128 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) * (4 : ℝ) ^ N
        ≤ (2 : ℝ) ^ 7 * ((2 : ℝ) ^ L) ^ 2 * (2 : ℝ) ^ (L + 1) * (2 : ℝ) ^ (2 * N) := by
          rw [four_pow_eq_two_pow N]
          have hsq : (L : ℝ) ^ 2 ≤ ((2 : ℝ) ^ L) ^ 2 := pow_le_pow_left₀ (by positivity) hL2 2
          have h1 : 128 * (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ 7 * ((2 : ℝ) ^ L) ^ 2 := by
            norm_num; linarith only [hsq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h1 hL1 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ (7 + 2 * L + (L + 1) + 2 * N) := by
          rw [← pow_mul, mul_comm L 2, ← pow_add, ← pow_add, ← pow_add]
      _ ≤ (2 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) (by simp only [p, paramP, N]; omega)
  have hstep1 : (L : ℝ) * ((2 : ℝ) ^ p)⁻¹ ≤
      1 / (32 * (L : ℝ) * ((L : ℝ) + 1)) * (1 * ((1 * ((4 : ℝ) ^ N)⁻¹) / 4)) := by
    rw [mul_inv_le_iff₀ h2p]
    have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
    have : (L : ℝ) ≤ 1 / (32 * (L : ℝ) * ((L : ℝ) + 1)) *
        (1 * (1 * ((4 : ℝ) ^ N)⁻¹ / 4)) * (2 : ℝ) ^ p ↔
        128 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) * (4 : ℝ) ^ N ≤ (2 : ℝ) ^ p := by
      field_simp; constructor <;> intro h <;> linarith only [h]
    exact this.mpr hpoly
  have hstep2 : 1 / (32 * (L : ℝ) * ((L : ℝ) + 1)) * (1 * ((1 * ((4 : ℝ) ^ N)⁻¹) / 4)) ≤
      (1 / (32 * (L : ℝ) * ((L : ℝ) + 1))) *
        ((1 + 1 / (4 * (L : ℝ) * ((L : ℝ) + 1))) * (R ^ 2 * ((4 : ℝ) ^ k)⁻¹ / 4)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine mul_le_mul h1leα ?_ (by positivity) (by positivity)
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact mul_le_mul h1leR2 (inv_anti₀ (by positivity) h4k_le) (by positivity) (by positivity)
  exact hstep1.trans hstep2

/-- Center rounding tolerance bound for precision `paramP L`. -/
theorem paramP_center_err_le {L k : ℕ} (hLpos : 1 ≤ L) (hk : k < paramN L) :
    (4 * (4 : ℝ) ^ k / ((2 : ℝ) ^ paramKR L) ^ 2) *
      ((L : ℝ) * ((2 : ℝ) ^ (2 * k + 1) / (2 : ℝ) ^ paramP L) ^ 2) ≤
      (1 / (32 * (L : ℝ) * ((L : ℝ) + 1))) ^ 2 := by
  set p := paramP L
  set N := paramN L
  set R : ℝ := (2 : ℝ) ^ paramKR L
  have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have h1leR2 : (1 : ℝ) ≤ R ^ 2 := by
    have hR1 : (1 : ℝ) ≤ R := one_le_pow₀ (by norm_num)
    nlinarith only [hR1]
  have hpow : 16384 * (L : ℝ) ^ 3 * ((L : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (6 * k) ≤
      ((2 : ℝ) ^ p) ^ 2 := by
    have hL2 : (L : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
    have hL1 : (L : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := L + 1)).le
    calc 16384 * (L : ℝ) ^ 3 * ((L : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (6 * k)
        ≤ (2 : ℝ) ^ 14 * ((2 : ℝ) ^ L) ^ 3 * ((2 : ℝ) ^ (L + 1)) ^ 2 * (2 : ℝ) ^ (6 * N) := by
          have h1 : 16384 * (L : ℝ) ^ 3 ≤ (2 : ℝ) ^ 14 * ((2 : ℝ) ^ L) ^ 3 := by
            have h3 := pow_le_pow_left₀ (by positivity) hL2 3
            norm_num; linarith only [h3]
          have h2 : ((L : ℝ) + 1) ^ 2 ≤ ((2 : ℝ) ^ (L + 1)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hL1 2
          have h3 : (2 : ℝ) ^ (6 * k) ≤ (2 : ℝ) ^ (6 * N) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
            (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (14 + 3 * L + 2 * (L + 1) + 6 * N) := by
          rw [← pow_mul, ← pow_mul, mul_comm L 3, mul_comm (L + 1) 2,
            ← pow_add, ← pow_add, ← pow_add]
      _ ≤ ((2 : ℝ) ^ p) ^ 2 := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) (by simp only [p, paramP, N]; omega)
  have hdiv1 : 4 * (4 : ℝ) ^ k / R ^ 2 ≤ 4 * (2 : ℝ) ^ (2 * k) := by
    rw [four_pow_eq_two_pow k]; exact div_le_self (by positivity) h1leR2
  calc (4 * (4 : ℝ) ^ k / R ^ 2) * ((L : ℝ) * ((2 : ℝ) ^ (2 * k + 1) / (2 : ℝ) ^ p) ^ 2)
      ≤ (4 * (2 : ℝ) ^ (2 * k)) * ((L : ℝ) * ((2 : ℝ) ^ (2 * k + 1) / (2 : ℝ) ^ p) ^ 2) :=
        mul_le_mul_of_nonneg_right hdiv1 (by positivity)
    _ ≤ (1 / (32 * (L : ℝ) * ((L : ℝ) + 1))) ^ 2 := by
        rw [div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have h26k : (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k + 1)) ^ 2 = 4 * (2 : ℝ) ^ (6 * k) := by
          rw [← pow_mul, ← pow_add, show 2 * k + (2 * k + 1) * 2 = 6 * k + 2 by omega, pow_add]
          norm_num; ring
        have hlhs : 4 * (2 : ℝ) ^ (2 * k) * ((L : ℝ) * ((2 : ℝ) ^ (2 * k + 1)) ^ 2) *
            (32 * (L : ℝ) * ((L : ℝ) + 1)) ^ 2 =
            16384 * (L : ℝ) ^ 3 * ((L : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (6 * k) := by
          calc 4 * (2 : ℝ) ^ (2 * k) * ((L : ℝ) * ((2 : ℝ) ^ (2 * k + 1)) ^ 2) *
                (32 * (L : ℝ) * ((L : ℝ) + 1)) ^ 2
              = 4 * (L : ℝ) * (32 * (L : ℝ) * ((L : ℝ) + 1)) ^ 2 *
                  ((2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k + 1)) ^ 2) := by ring
            _ = 4 * (L : ℝ) * (32 * (L : ℝ) * ((L : ℝ) + 1)) ^ 2 *
                  (4 * (2 : ℝ) ^ (6 * k)) := by rw [h26k]
            _ = 16384 * (L : ℝ) ^ 3 * ((L : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (6 * k) := by ring
        linarith only [hlhs, hpow]

/-- Volume contradiction after `paramN L` iterations when an ellipsoid contains a ball of radius
`2 ^ (-paramKr L)` yet has determinant at most
`exp (-paramN L / (2 (L + 1))) * (2 ^ paramKR L)^(2L)`. -/
theorem ellipsoid_volume_contradiction {L : ℕ} (hLpos : 1 ≤ L)
    {A : Matrix (Fin L) (Fin L) ℝ} {c z : Fin L → ℝ} (hApd : A.PosDef)
    (hball : {x : Fin L → ℝ | (x - z) ⬝ᵥ (x - z) ≤ (((2 : ℝ) ^ paramKr L)⁻¹) ^ 2} ⊆
      ellipsoid A c)
    (hdet : A.det ≤ Real.exp (-(paramN L : ℝ) / (2 * ((L : ℝ) + 1))) *
      (((2 : ℝ) ^ paramKR L) ^ 2) ^ L) : False := by
  set r : ℝ := ((2 : ℝ) ^ paramKr L)⁻¹
  set R : ℝ := (2 : ℝ) ^ paramKR L
  set N : ℕ := paramN L
  have hballE : ellipsoid ((r ^ 2) • (1 : Matrix (Fin L) (Fin L) ℝ)) z ⊆ ellipsoid A c := by
    rw [ellipsoid_sq_smul_one (by positivity : r ≠ 0)]
    exact hball
  have hvol : volume (ellipsoid ((r ^ 2) • (1 : Matrix (Fin L) (Fin L) ℝ)) z) ≤
      volume (ellipsoid A c) := measure_mono hballE
  rw [volume_ellipsoid_sq_smul_one (by positivity : 0 < r),
    volume_ellipsoid hApd, Fintype.card_fin] at hvol
  have hr_le_det : r ^ L ≤ √A.det :=
    (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp <|
      (ENNReal.mul_le_mul_iff_left volume_ellipsoid_one_zero_pos.ne'
        volume_ellipsoid_one_zero_lt_top.ne).mp hvol
  have hsq : r ^ (2 * L) ≤ A.det := by
    have h := pow_le_pow_left₀ (by positivity) hr_le_det 2
    rwa [← pow_mul, mul_comm L 2, Real.sq_sqrt hApd.det_pos.le] at h
  have hchain : r ^ (2 * L) ≤ Real.exp (-(N : ℝ) / (2 * ((L : ℝ) + 1))) * (R ^ 2) ^ L :=
    hsq.trans hdet
  have hratio : Real.exp ((N : ℝ) / (2 * ((L : ℝ) + 1))) ≤ (R / r) ^ (2 * L) := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hchain
      (Real.exp_pos ((N : ℝ) / (2 * ((L : ℝ) + 1)))).le
    rw [← mul_assoc, ← Real.exp_add, show (N : ℝ) / (2 * ((L : ℝ) + 1)) +
        -(N : ℝ) / (2 * ((L : ℝ) + 1)) = 0 by ring, Real.exp_zero, one_mul] at h1
    have hR2 : (R ^ 2) ^ L = R ^ (2 * L) := by rw [← pow_mul]
    linarith only [h1, hR2]
  have hlog := Real.log_le_log (Real.exp_pos _) hratio
  rw [Real.log_pow, Real.log_exp] at hlog
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hlogRr : Real.log (R / r) = ((paramKR L + paramKr L : ℕ) : ℝ) * Real.log 2 := by
    have hRr : R / r = (2 : ℝ) ^ (paramKR L + paramKr L) := by
      simp only [R, r, div_inv_eq_mul, pow_add]
    rw [hRr, Real.log_pow]
  rw [hlogRr] at hlog
  have hN_gt : 4 * (L : ℝ) * ((L : ℝ) + 1) * ((paramKR L + paramKr L : ℕ) : ℝ) < (N : ℝ) := by
    simp only [N, paramN]; push_cast; linarith
  have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hlog_ge : (2 * L : ℕ) * (((paramKR L + paramKr L : ℕ) : ℝ) * Real.log 2) <
      (N : ℝ) / (2 * ((L : ℝ) + 1)) := by
    rw [lt_div_iff₀ (by positivity)]
    have hpos_sum : (0 : ℝ) < (paramKR L + paramKr L : ℕ) := by
      simp only [paramKR, paramKr]; positivity
    have h1 : ((2 * L : ℕ) : ℝ) * (((paramKR L + paramKr L : ℕ) : ℝ) * Real.log 2) *
        (2 * ((L : ℝ) + 1)) =
        4 * (L : ℝ) * ((L : ℝ) + 1) * ((paramKR L + paramKr L : ℕ) : ℝ) * Real.log 2 := by
      push_cast; ring
    rw [h1]
    have h2 : 4 * (L : ℝ) * ((L : ℝ) + 1) * ((paramKR L + paramKr L : ℕ) : ℝ) * Real.log 2 <
        4 * (L : ℝ) * ((L : ℝ) + 1) * ((paramKR L + paramKr L : ℕ) : ℝ) * 1 :=
      mul_lt_mul_of_pos_left hlog2 (by positivity)
    linarith only [h2, hN_gt]
  linarith only [hlog, hlog_ge]

end Perturbation

end Cslib.Analysis.Convex
