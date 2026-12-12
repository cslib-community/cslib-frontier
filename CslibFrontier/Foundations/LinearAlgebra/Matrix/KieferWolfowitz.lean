/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
public import CslibFrontier.Foundations.Analysis.Convex.JohnEllipsoid
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyBinet
import CslibFrontier.Foundations.LinearAlgebra.Matrix.IsotropicPosition
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.List.TFAE
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Kiefer–Wolfowitz Equivalence Theorem and Polar John Ellipsoid Duality

This module extends the weighted Gram-matrix, leverage-score, and inscribed John-ellipsoid
foundations in `CslibFrontier.Foundations.Analysis.Convex.JohnEllipsoid` (`Matrix.gramMatrix`,
`Matrix.leverageScore`, `Matrix.exists_johnProb_leverageScore_le`) to arbitrary finite coordinate
types `ι` with:

* full `log det` matrix-calculus and Cauchy–Binet `log det` convexity (`Matrix.PosDef.log_det_*`,
  `Matrix.hasDerivAt_log_det_of_entries`, `Matrix.convexOn_log_det_gramMatrix_exp`);
* the 4-way Kiefer–Wolfowitz equivalence theorem (Kiefer and Wolfowitz, 1960, Theorem 1)
  (`Matrix.kieferWolfowitz_tfae`), derived from `Matrix.exists_johnProb_leverageScore_le`;
* exact Frank–Wolfe rank-one determinant-gain steps (`Matrix.kieferWolfowitz_frankWolfe_det_gain`),
  complementary slackness, optimal Gram-matrix uniqueness, and sharp Carathéodory support reduction
  `≤ d(d+1)/2` (`Matrix.exists_kieferWolfowitz_card_support_le`);
* weak, strong, and quantitative `(1 + ε)` approximate duality & `ℓ₁` complementary slackness, plus
  the polar minimum-volume enclosing Löwner–John ellipsoid with Carathéodory sparse contact support
  (`Matrix.exists_john_ellipsoid`, dual to `Matrix.exists_johnEllipsoid_symm`);
* weight-free `L²(w)` correlation and constructive Gordan dual certificates for strict sign
  representation (`Matrix.exists_unit_bounded_corr_of_strictSignRep`,
  `Matrix.gordanDualWeight_cert`).

## Main definitions

* `Matrix.designSimplex`: the probability simplex `{w : X → ℝ | (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1}`.
* `Matrix.weightedLeverage`: weighted leverage score `w x * Matrix.leverageScore v w x`.
* `Matrix.gordanDualWeight`: constructive Gordan dual weight
  `w x * (1 - f x * (v x ⬝ᵥ projCoeff))` induced by a leverage-bounded measure.

## Main results

* `Matrix.sum_weightedLeverage_eq_card`, `Matrix.weightedLeverage_le_one`,
  `Matrix.gramMatrix_mulVec`, `Matrix.weightedLeverage_mulVec`: Foster's trace identity,
  `τ_x ≤ 1`, and `GL(ι, ℝ)` invariance on top of `Matrix.gramMatrix` / `Matrix.leverageScore`.
* `Matrix.PosDef.log_det_le_trace_sub_card`, `Matrix.PosDef.log_det_eq_trace_sub_card_iff`,
  `Matrix.PosDef.log_det_sub_log_det_le_trace`, `Matrix.PosDef.log_det_sub_log_det_eq_trace_iff`,
  `Matrix.PosDef.log_det_concave`, `Matrix.PosDef.log_det_strictConcave`,
  `Matrix.PosDef.eventually_posDef_add_smul`, `Matrix.PosDef.hasDerivAt_log_det_add_smul`,
  `Matrix.hasDerivAt_log_det_of_entries`, `Matrix.convexOn_log_det_gramMatrix_exp`.
* `Matrix.kieferWolfowitz_frankWolfe_det_gain`, `Matrix.exists_kieferWolfowitz`,
  `Matrix.kieferWolfowitz_tfae`, `Matrix.kieferWolfowitz_compl_slackness`,
  `Matrix.kieferWolfowitz_cov_unique`, `Matrix.exists_kieferWolfowitz_card_support_le`.
* `Matrix.kieferWolfowitz_weak_duality`, `Matrix.kieferWolfowitz_strong_duality`,
  `Matrix.exists_john_ellipsoid`, `Matrix.kieferWolfowitz_approx_duality`,
  `Matrix.kieferWolfowitz_approx_compl_slackness`.
* `Matrix.exists_unit_bounded_corr_of_strictSignRep`, `Matrix.gordanDualWeight_cert`.
-/

open Finset Filter Topology
open scoped BigOperators

public section

namespace Matrix

/-- Probability simplex of finite experimental design weights on `X`. -/
@[expose] def designSimplex (X : Type*) [Fintype X] : Set (X → ℝ) :=
  {w | (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1}

theorem convex_designSimplex (X : Type*) [Fintype X] : Convex ℝ (designSimplex X) := by
  intro w₁ ⟨h1, s1⟩ w₂ ⟨h2, s2⟩ a b ha hb hab
  refine ⟨fun x => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [h1 x, h2 x],
    ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    s1, s2]
  linarith

section BasicHelpers

variable {ι : Type*} [Fintype ι]

/-- Trace of `M * (u uᵀ)` equals the quadratic form `u ⬝ᵥ M *ᵥ u`. -/
theorem trace_mul_vecMulVec_self (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    (M * vecMulVec u u).trace = u ⬝ᵥ (M *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply,
    dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype ι] in
/-- Off-diagonal entry bound for a real positive semidefinite matrix: `(M i j)² ≤ M i i * M j j`. -/
theorem PosSemidef.sq_le_diag_mul_diag [Finite ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (i j : ι) : (M i j) ^ 2 ≤ M i i * M j j := by
  classical
  have := Fintype.ofFinite ι
  by_cases hij : i = j
  · subst hij; exact le_of_eq (sq _)
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    set B : ℝ := M i i + M j j + 1
    have hB : 0 < B := by linarith [hM.diag_nonneg (i := i), hM.diag_nonneg (i := j)]
    set ε : ℝ := min 1 (δ / B)
    have hε_pos : 0 < ε := lt_min one_pos (div_pos hδ hB)
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_le : ε * B ≤ δ := (le_div_iff₀ hB).mp (min_le_right _ _)
    have hpd : (M + ε • (1 : Matrix ι ι ℝ)).PosDef := by
      rw [add_comm]; exact (PosDef.one.smul hε_pos).add_posSemidef hM
    have hcs := hpd.star_dotProduct_mulVec_mul_le (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
    have heval : ∀ a b : ι, (Pi.single a (1 : ℝ)) ⬝ᵥ
        ((M + ε • (1 : Matrix ι ι ℝ)) *ᵥ Pi.single b 1) = (M + ε • (1 : Matrix ι ι ℝ)) a b :=
      fun a b => by
        simp only [dotProduct, mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', mem_univ, ite_true, mul_ite, mul_one, mul_zero]
    simp only [star_trivial, heval, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne hij, smul_eq_mul, mul_one, mul_zero, add_zero, ← sq] at hcs
    nlinarith [sq_nonneg ε]

/-- A real positive semidefinite matrix with positive determinant is positive definite. -/
theorem PosSemidef.posDef_of_det_pos [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (hdet : 0 < M.det) : M.PosDef := by
  rw [hM.isHermitian.posDef_iff_eigenvalues_pos]
  intro i
  have hp : (∏ j, hM.isHermitian.eigenvalues j) ≠ 0 := by
    have hd := hM.isHermitian.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hd
    rw [← hd]; exact hdet.ne'
  exact lt_of_le_of_ne (hM.eigenvalues_nonneg i)
    ((Finset.prod_ne_zero_iff.mp hp) i (mem_univ i)).symm

/-- Existence of a symmetric positive definite square root for a real positive definite matrix. -/
theorem PosDef.exists_symm_sqrt {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ C : Matrix ι ι ℝ, C.PosDef ∧ Cᵀ = C ∧ C * C = M := by
  classical
  let U := hM.isHermitian.eigenvectorUnitary
  let s : ι → ℝ := fun i => Real.sqrt (hM.isHermitian.eigenvalues i)
  let C : Matrix ι ι ℝ := Unitary.conjStarAlgAut ℝ _ U (diagonal s)
  have hspos : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (hM.eigenvalues_pos i)
  have hCpd : C.PosDef := by
    rw [show C = (U : Matrix ι ι ℝ) * diagonal s * star (U : Matrix ι ι ℝ) from
      Unitary.conjStarAlgAut_apply U (diagonal s)]
    exact (IsUnit.posDef_star_right_conjugate_iff (Unitary.isUnit_coe (U := U))).mpr
      (posDef_diagonal_iff.mpr hspos)
  have hCsym : Cᵀ = C := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hCpd.isHermitian.eq
  have hCsq : C * C = M := by
    rw [show C * C = Unitary.conjStarAlgAut ℝ _ U (diagonal s * diagonal s) from
      (map_mul _ _ _).symm, diagonal_mul_diagonal]
    have hdiag : (fun i => s i * s i) = RCLike.ofReal ∘ hM.isHermitian.eigenvalues :=
      funext fun i => Real.mul_self_sqrt (hM.eigenvalues_pos i).le
    rw [hdiag]
    exact hM.isHermitian.spectral_theorem.symm
  exact ⟨C, hCpd, hCsym, hCsq⟩

omit [Fintype ι] in
/-- Positive definiteness of a convex combination of positive definite matrices. -/
theorem PosDef.convex_combo {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (s • A + t • B).PosDef := by
  rcases hs.eq_or_lt with rfl | hspos
  · have : t = 1 := by linarith
    simpa only [zero_smul, zero_add, this, one_smul] using hB
  · exact (hA.smul hspos).add_posSemidef (hB.posSemidef.smul ht)

end BasicHelpers

section LogDetCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Helper whitening `S = C * B * C` with `C * C = A⁻¹` for `A, B ≻ 0`. -/
private theorem exists_whitened_posDef {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    ∃ C : Matrix ι ι ℝ, C.PosDef ∧ C * C = A⁻¹ ∧ (C * B * C).PosDef ∧
      (C * B * C).det = B.det / A.det ∧ (C * B * C).trace = (A⁻¹ * B).trace := by
  obtain ⟨C, hCpd, hCsym, hCsq⟩ := hA.inv.exists_symm_sqrt
  have hstar : star C = C := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hCsym
  have hSpd : (C * B * C).PosDef := by
    have h := (IsUnit.posDef_star_right_conjugate_iff hCpd.isUnit).mpr hB
    simpa only [hstar] using h
  have hSdet : (C * B * C).det = B.det / A.det := by
    have hCdet : C.det * C.det = A.det⁻¹ := by
      rw [← det_mul, hCsq, det_nonsing_inv, Ring.inverse_eq_inv']
    rw [det_mul, det_mul, show C.det * B.det * C.det = B.det * (C.det * C.det) by ring, hCdet,
      div_eq_mul_inv]
  have hStr : (C * B * C).trace = (A⁻¹ * B).trace := by
    rw [Matrix.trace_mul_cycle C B C, hCsq]
  exact ⟨C, hCpd, hCsq, hSpd, hSdet, hStr⟩

/-- Fundamental eigenvalue `log det` inequality: `log (det A) ≤ tr A - |ι|` for `A ≻ 0`. -/
theorem PosDef.log_det_le_trace_sub_card {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    Real.log A.det ≤ A.trace - Fintype.card ι := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues, hA.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod fun i _ => (hA.eigenvalues_pos i).ne']
  have h := Finset.sum_le_sum fun i (_ : i ∈ univ) =>
    Real.log_le_sub_one_of_pos (hA.eigenvalues_pos i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at h
  exact h

/-- Equality in `log (det A) ≤ tr A - |ι|` holds if and only if `A = 1`. -/
theorem PosDef.log_det_eq_trace_sub_card_iff {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    Real.log A.det = A.trace - Fintype.card ι ↔ A = 1 := by
  constructor
  · intro heq
    rw [hA.isHermitian.det_eq_prod_eigenvalues, hA.isHermitian.trace_eq_sum_eigenvalues] at heq
    simp only [RCLike.ofReal_real_eq_id, id_eq] at heq
    rw [Real.log_prod fun i _ => (hA.eigenvalues_pos i).ne'] at heq
    have hdiff : ∑ i : ι, (hA.isHermitian.eigenvalues i - 1 -
        Real.log (hA.isHermitian.eigenvalues i)) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      linarith
    have heig : ∀ i, hA.isHermitian.eigenvalues i = 1 := fun i => by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hA.eigenvalues_pos j))).mp hdiff i (mem_univ i)
      by_contra hne
      linarith [Real.log_lt_sub_one_of_pos (hA.eigenvalues_pos i) hne]
    rw [hA.isHermitian.spectral_theorem]
    have hd : diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) = (1 : Matrix ι ι ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp only [diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_real_eq_id,
          id_eq, heig, Matrix.one_apply_eq]
      · simp only [diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hd, map_one]
  · rintro rfl
    simp only [Matrix.det_one, Matrix.trace_one, Real.log_one, sub_self]

/-- Relative `log det` inequality: `log (det B) - log (det A) ≤ tr (A⁻¹ B) - |ι|`
for `A, B ≻ 0`. -/
theorem PosDef.log_det_sub_log_det_le_trace {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    Real.log B.det - Real.log A.det ≤ (A⁻¹ * B).trace - Fintype.card ι := by
  obtain ⟨_, _, _, hSpd, hSdet, hStr⟩ := exists_whitened_posDef hA hB
  have h := hSpd.log_det_le_trace_sub_card
  rwa [hSdet, hStr, Real.log_div hB.det_pos.ne' hA.det_pos.ne'] at h

/-- Equality in `log (det B) - log (det A) ≤ tr (A⁻¹ B) - |ι|` holds iff `A = B`. -/
theorem PosDef.log_det_sub_log_det_eq_trace_iff {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    Real.log B.det - Real.log A.det = (A⁻¹ * B).trace - Fintype.card ι ↔ A = B := by
  constructor
  · intro heq
    obtain ⟨C, hCpd, hCsq, hSpd, hSdet, hStr⟩ := exists_whitened_posDef hA hB
    have hS1 : C * B * C = 1 := hSpd.log_det_eq_trace_sub_card_iff.mp (by
      rw [hSdet, hStr, Real.log_div hB.det_pos.ne' hA.det_pos.ne']; exact heq)
    have hCinv : C * C⁻¹ = 1 := mul_nonsing_inv C hCpd.det_pos.ne'.isUnit
    have hAB : A⁻¹ * B = 1 := by
      calc A⁻¹ * B = C * (C * B * C) * C⁻¹ := by
            rw [← hCsq]; simp only [Matrix.mul_assoc, hCinv, Matrix.mul_one]
        _ = C * 1 * C⁻¹ := by rw [hS1]
        _ = 1 := by rw [Matrix.mul_one, hCinv]
    calc A = A * 1 := (Matrix.mul_one A).symm
      _ = A * (A⁻¹ * B) := by rw [hAB]
      _ = B := by rw [← Matrix.mul_assoc, mul_nonsing_inv A hA.det_pos.ne'.isUnit, Matrix.one_mul]
  · rintro rfl
    rw [nonsing_inv_mul _ hA.det_pos.ne'.isUnit, Matrix.trace_one, sub_self, sub_self]

/-- Trace identity `s tr (M⁻¹ A) + t tr (M⁻¹ B) = |ι|` for `M = s • A + t • B ≻ 0`. -/
private theorem trace_inv_convex_combo {A B : Matrix ι ι ℝ} {s t : ℝ}
    (hM : (s • A + t • B).PosDef) :
    s * ((s • A + t • B)⁻¹ * A).trace + t * ((s • A + t • B)⁻¹ * B).trace = Fintype.card ι := by
  calc s * ((s • A + t • B)⁻¹ * A).trace + t * ((s • A + t • B)⁻¹ * B).trace
      = (s • ((s • A + t • B)⁻¹ * A) + t • ((s • A + t • B)⁻¹ * B)).trace := by
        simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    _ = ((s • A + t • B)⁻¹ * (s • A + t • B)).trace := by
        simp only [Matrix.mul_add, Matrix.mul_smul]
    _ = Fintype.card ι := by rw [nonsing_inv_mul _ hM.det_pos.ne'.isUnit, Matrix.trace_one]

/-- Concavity of `log det` on positive definite matrices. -/
theorem PosDef.log_det_concave {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s * Real.log A.det + t * Real.log B.det ≤ Real.log (s • A + t • B).det := by
  set M := s • A + t • B
  have hM : M.PosDef := hA.convex_combo hB hs ht hst
  have h1 := mul_le_mul_of_nonneg_left (hM.log_det_sub_log_det_le_trace hA) hs
  have h2 := mul_le_mul_of_nonneg_left (hM.log_det_sub_log_det_le_trace hB) ht
  have htr : s * (M⁻¹ * A).trace + t * (M⁻¹ * B).trace = Fintype.card ι :=
    trace_inv_convex_combo hM
  linear_combination h1 + h2 + htr + (Real.log M.det - Fintype.card ι) * hst

/-- Strict concavity of `log det` on positive definite matrices: for `s, t > 0` with `s + t = 1`,
equality holds iff `A = B`. -/
theorem PosDef.log_det_strictConcave {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (heq : s * Real.log A.det + t * Real.log B.det = Real.log (s • A + t • B).det) :
    A = B := by
  set M := s • A + t • B
  have hM : M.PosDef := hA.convex_combo hB hs.le ht.le hst
  have h1 := hM.log_det_sub_log_det_le_trace hA
  have h2 := hM.log_det_sub_log_det_le_trace hB
  have htr : s * (M⁻¹ * A).trace + t * (M⁻¹ * B).trace = Fintype.card ι :=
    trace_inv_convex_combo hM
  have hcomb : s * ((M⁻¹ * A).trace - Fintype.card ι - (Real.log A.det - Real.log M.det)) +
      t * ((M⁻¹ * B).trace - Fintype.card ι - (Real.log B.det - Real.log M.det)) = 0 := by
    linear_combination htr - heq + (Real.log M.det - Fintype.card ι) * hst
  have h1eq : Real.log A.det - Real.log M.det = (M⁻¹ * A).trace - Fintype.card ι := by
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr h1), mul_nonneg ht.le (sub_nonneg.mpr h2)]
  have h2eq : Real.log B.det - Real.log M.det = (M⁻¹ * B).trace - Fintype.card ι := by
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr h1), mul_nonneg ht.le (sub_nonneg.mpr h2)]
  exact ((hM.log_det_sub_log_det_eq_trace_iff hA).mp h1eq).symm.trans
    ((hM.log_det_sub_log_det_eq_trace_iff hB).mp h2eq)

/-- Simultaneous diagonalization of `M + t • H` for `M ≻ 0` and symmetric `H`. -/
private theorem PosDef.exists_eigs_add_smul {M H : Matrix ι ι ℝ} (hM : M.PosDef) (hH : Hᵀ = H) :
    ∃ μ : ι → ℝ,
      (∑ i, μ i = (M⁻¹ * H).trace) ∧
      (∀ t : ℝ, (M + t • H).det = M.det * ∏ i, (1 + t * μ i)) ∧
      (∀ t : ℝ, (∀ i, 0 < 1 + t * μ i) → (M + t • H).PosDef) := by
  obtain ⟨C, hCpd, hCsym, hCsq⟩ := hM.inv.exists_symm_sqrt
  set K : Matrix ι ι ℝ := C * H * C
  have hKherm : K.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [K, Matrix.transpose_mul, hCsym, hH, Matrix.mul_assoc]
  let U := hKherm.eigenvectorUnitary
  let μ := hKherm.eigenvalues
  have hCinv : C⁻¹ * C = 1 := nonsing_inv_mul C hCpd.det_pos.ne'.isUnit
  have hCinv' : C * C⁻¹ = 1 := mul_nonsing_inv C hCpd.det_pos.ne'.isUnit
  have hMinv : M = C⁻¹ * C⁻¹ := by
    have h1 : C⁻¹ * C⁻¹ * M⁻¹ = 1 := by
      calc C⁻¹ * C⁻¹ * M⁻¹ = C⁻¹ * (C⁻¹ * C) * C := by simp only [← hCsq, Matrix.mul_assoc]
        _ = 1 := by rw [hCinv, Matrix.mul_one, hCinv]
    calc M = 1 * M := (Matrix.one_mul M).symm
      _ = C⁻¹ * C⁻¹ * (M⁻¹ * M) := by rw [← h1, Matrix.mul_assoc]
      _ = C⁻¹ * C⁻¹ := by rw [nonsing_inv_mul _ hM.det_pos.ne'.isUnit, Matrix.mul_one]
  have hCinvSym : star C⁻¹ = C⁻¹ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, hCsym]
  have hfac : ∀ t : ℝ, M + t • H =
      (C⁻¹ * (U : Matrix ι ι ℝ)) * diagonal (fun i => 1 + t * μ i) *
        star (C⁻¹ * (U : Matrix ι ι ℝ)) := fun t => by
    have hUdiag : (U : Matrix ι ι ℝ) * diagonal (fun i => 1 + t * μ i) *
        star (U : Matrix ι ι ℝ) = 1 + t • K := by
      have hd : diagonal (fun i => 1 + t * μ i) = (1 : Matrix ι ι ℝ) + t • diagonal μ := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      have hU1 : (U : Matrix ι ι ℝ) * star (U : Matrix ι ι ℝ) = 1 := by
        rw [← Unitary.coe_star]; exact Unitary.coe_mul_star_self U
      have hspec : (U : Matrix ι ι ℝ) * diagonal μ * star (U : Matrix ι ι ℝ) = K := by
        have h := hKherm.spectral_theorem.symm
        rw [Unitary.conjStarAlgAut_apply] at h
        have hmu : μ = RCLike.ofReal ∘ hKherm.eigenvalues := rfl
        rw [hmu]; exact h
      rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU1, Matrix.mul_smul,
        Matrix.smul_mul, hspec]
    calc M + t • H = C⁻¹ * (1 + t • K) * C⁻¹ := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, ← hMinv, Matrix.mul_smul,
            Matrix.smul_mul]
          congr 2
          symm
          calc C⁻¹ * K * C⁻¹ = (C⁻¹ * C) * H * (C * C⁻¹) := by
                simp only [K, Matrix.mul_assoc]
            _ = H := by rw [hCinv, hCinv', Matrix.one_mul, Matrix.mul_one]
      _ = C⁻¹ * ((U : Matrix ι ι ℝ) * diagonal (fun i => 1 + t * μ i) *
            star (U : Matrix ι ι ℝ)) * C⁻¹ := by rw [hUdiag]
      _ = (C⁻¹ * (U : Matrix ι ι ℝ)) * diagonal (fun i => 1 + t * μ i) *
            star (C⁻¹ * (U : Matrix ι ι ℝ)) := by
          simp only [star_mul, hCinvSym, Matrix.mul_assoc]
  have htr : ∑ i, μ i = (M⁻¹ * H).trace := by
    have ht := hKherm.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at ht
    rw [show ∑ i, μ i = K.trace from ht.symm, Matrix.trace_mul_cycle C H C, hCsq]
  have hQunit : IsUnit (C⁻¹ * (U : Matrix ι ι ℝ)) :=
    hCpd.inv.isUnit.mul (Unitary.isUnit_coe (U := U))
  have hdet : ∀ t : ℝ, (M + t • H).det = M.det * ∏ i, (1 + t * μ i) := fun t => by
    have h0 := hfac 0
    simp only [zero_smul, add_zero, zero_mul, diagonal_one, Matrix.mul_one] at h0
    rw [hfac t, det_mul, det_mul, det_diagonal]
    have hMdet : M.det = (C⁻¹ * (U : Matrix ι ι ℝ)).det *
        (star (C⁻¹ * (U : Matrix ι ι ℝ))).det := by
      conv_lhs => rw [h0]
      exact det_mul _ _
    rw [hMdet]; ring
  refine ⟨μ, htr, hdet, fun t ht => ?_⟩
  rw [hfac t]
  exact (IsUnit.posDef_star_right_conjugate_iff hQunit).mpr (posDef_diagonal_iff.mpr ht)

omit [Fintype ι] [DecidableEq ι] in
private lemma eventually_one_add_mul_pos [Finite ι] (μ : ι → ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < 1 + t * μ i := by
  let _ := Fintype.ofFinite ι
  set B : ℝ := ∑ i, |μ i| + 1
  have hB : 0 < B := by positivity
  refine Metric.eventually_nhds_iff.mpr ⟨B⁻¹, inv_pos.mpr hB, fun t ht i => ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  have hle : |μ i| ≤ B := by
    have := Finset.single_le_sum (fun j _ => abs_nonneg (μ j)) (mem_univ i)
    linarith
  have hprod : |t * μ i| < 1 := by
    rw [abs_mul]
    calc |t| * |μ i| ≤ |t| * B := mul_le_mul_of_nonneg_left hle (abs_nonneg t)
      _ < B⁻¹ * B := mul_lt_mul_of_pos_right ht hB
      _ = 1 := inv_mul_cancel₀ hB.ne'
  linarith [(abs_lt.mp hprod).1]

omit [Fintype ι] [DecidableEq ι] in
/-- Positive definiteness is open along every symmetric line `t ↦ M + t • H`. -/
theorem PosDef.eventually_posDef_add_smul [Finite ι] {M H : Matrix ι ι ℝ}
    (hM : M.PosDef) (hH : Hᵀ = H) :
    ∀ᶠ t : ℝ in 𝓝 0, (M + t • H).PosDef := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨μ, _, _, hpd⟩ := hM.exists_eigs_add_smul hH
  filter_upwards [eventually_one_add_mul_pos μ] with t ht
  exact hpd t ht

/-- 1D Jacobi formula along a symmetric line: `d/dt|_{t=0} log det (M + t • H) = tr (M⁻¹ H)`. -/
theorem PosDef.hasDerivAt_log_det_add_smul {M H : Matrix ι ι ℝ} (hM : M.PosDef) (hH : Hᵀ = H) :
    HasDerivAt (fun t : ℝ => Real.log (M + t • H).det) (M⁻¹ * H).trace 0 := by
  obtain ⟨μ, htr, hdet, _⟩ := hM.exists_eigs_add_smul hH
  have hev : (fun t : ℝ => Real.log (M + t • H).det) =ᶠ[𝓝 0]
      (fun t : ℝ => Real.log M.det + ∑ i, Real.log (1 + t * μ i)) := by
    filter_upwards [eventually_one_add_mul_pos μ] with t hpos
    rw [hdet t, Real.log_mul hM.det_pos.ne' (Finset.prod_pos fun i _ => hpos i).ne',
      Real.log_prod fun i _ => (hpos i).ne']
  have hsum : HasDerivAt (fun t : ℝ => ∑ i : ι, Real.log (1 + t * μ i)) (∑ i, μ i) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hlin : HasDerivAt (fun t : ℝ => 1 + t * μ i) (μ i) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).mul_const (μ i)
      have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add h1
      simpa only [id_eq, zero_add, one_mul] using h2
    simpa only [zero_mul, add_zero, div_one] using hlin.log (by norm_num)
  have hfull : HasDerivAt (fun t : ℝ => Real.log M.det + ∑ i, Real.log (1 + t * μ i))
      (M⁻¹ * H).trace 0 := by
    rw [← htr]
    simpa only [zero_add] using (hasDerivAt_const (0 : ℝ) (Real.log M.det)).fun_add hsum
  exact hfull.congr_of_eventuallyEq hev

/-- General 1D Jacobi formula for any entrywise differentiable matrix curve `A : ℝ → Matrix ι ι ℝ`
with `A 0` positive definite and `A'(0) = B` symmetric:
`d/dt|_{t=0} log det (A t) = tr ((A 0)⁻¹ B)`. -/
theorem hasDerivAt_log_det_of_entries {A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ}
    (hA0 : (A 0).PosDef) (hB : Bᵀ = B)
    (hdiff : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) 0) :
    HasDerivAt (fun t => Real.log (A t).det) ((A 0)⁻¹ * B).trace 0 := by
  let raw (M H : Matrix ι ι ℝ) : ℝ :=
    ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∑ i : ι, (∏ j ∈ univ.erase i, M (σ j) j) * H (σ i) i
  have hraw : ∀ (F : ℝ → Matrix ι ι ℝ) (H : Matrix ι ι ℝ),
      (∀ i j, HasDerivAt (fun t => F t i j) (H i j) 0) →
      HasDerivAt (fun t => (F t).det) (raw (F 0) H) 0 := fun F H hF => by
    have heq : (fun t => (F t).det) = fun t =>
        ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, F t (σ i) i :=
      funext fun t => by simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine HasDerivAt.fun_sum fun σ _ => ?_
    have hprod := (HasDerivAt.fun_finsetProd (u := (univ : Finset ι))
      (f := fun i t => F t (σ i) i) (f' := fun i => H (σ i) i)
      fun i _ => hF (σ i) i).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
    convert hprod using 1
  have hlin_det : HasDerivAt (fun t : ℝ => (A 0 + t • B).det)
      ((A 0).det * ((A 0)⁻¹ * B).trace) 0 := by
    have hexp := (hA0.hasDerivAt_log_det_add_smul hB).exp
    have hev : (fun t : ℝ => (A 0 + t • B).det) =ᶠ[𝓝 0]
        fun t : ℝ => Real.exp (Real.log (A 0 + t • B).det) := by
      filter_upwards [hA0.eventually_posDef_add_smul hB] with t ht
      exact (Real.exp_log ht.det_pos).symm
    have h0 : Real.exp (Real.log (A 0 + (0 : ℝ) • B).det) = (A 0).det := by
      simp only [zero_smul, add_zero, Real.exp_log hA0.det_pos]
    rw [h0] at hexp
    exact hexp.congr_of_eventuallyEq hev
  have hlin_raw : HasDerivAt (fun t : ℝ => (A 0 + t • B).det) (raw (A 0) B) 0 := by
    have h := hraw (fun t : ℝ => A 0 + t • B) B fun i j => by
      have h1 := (hasDerivAt_const (0 : ℝ) (A 0 i j)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (B i j))
      simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, id_eq, zero_add, one_mul]
        using h1
    simpa only [zero_smul, add_zero] using h
  have hAdet := hraw A B hdiff
  rw [hlin_raw.unique hlin_det] at hAdet
  have hlog := hAdet.log hA0.det_pos.ne'
  rw [mul_div_cancel_left₀ _ hA0.det_pos.ne'] at hlog
  exact hlog

end LogDetCalculus

section GramMatrix

variable {X ι : Type*} [Fintype X]

/-- Weighted leverage score `w x * leverageScore v w x` built on `Matrix.leverageScore`. -/
@[expose] noncomputable def weightedLeverage [Fintype ι] [DecidableEq ι]
    (v : X → ι → ℝ) (w : X → ℝ) (x : X) : ℝ :=
  w x * leverageScore v w x

theorem gramMatrix_add (v : X → ι → ℝ) (w₁ w₂ : X → ℝ) :
    gramMatrix v (w₁ + w₂) = gramMatrix v w₁ + gramMatrix v w₂ := by
  simp only [gramMatrix, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem gramMatrix_smul (v : X → ι → ℝ) (c : ℝ) (w : X → ℝ) :
    gramMatrix v (c • w) = c • gramMatrix v w := by
  simp only [gramMatrix, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem gramMatrix_single [DecidableEq X] (v : X → ι → ℝ) (x : X) (c : ℝ) :
    gramMatrix v (Pi.single x c) = c • vecMulVec (v x) (v x) := by
  simp only [gramMatrix]
  rw [Finset.sum_eq_single x]
  · simp only [Pi.single_eq_same]
  · intro y _ hy; simp only [Pi.single_eq_of_ne hy, zero_smul]
  · intro hx; exact (hx (mem_univ x)).elim

theorem trace_mul_gramMatrix [Fintype ι] (M : Matrix ι ι ℝ) (v : X → ι → ℝ) (w : X → ℝ) :
    (M * gramMatrix v w).trace = ∑ x, w x * (v x ⬝ᵥ (M *ᵥ v x)) := by
  simp only [gramMatrix, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, trace_mul_vecMulVec_self]

theorem continuous_gramMatrix (v : X → ι → ℝ) : Continuous (gramMatrix v) := by
  unfold gramMatrix; fun_prop

/-- **Foster's leverage trace identity** (Foster, 1949): weighted leverage scores sum to `|ι|`,
reusing `Matrix.sum_mul_leverageScore_eq_card`. -/
theorem sum_weightedLeverage_eq_card [Fintype ι] [DecidableEq ι] (v : X → ι → ℝ) {w : X → ℝ}
    (hG : (gramMatrix v w).PosDef) :
    ∑ x, weightedLeverage v w x = Fintype.card ι :=
  sum_mul_leverageScore_eq_card hG.det_pos.ne'.isUnit

/-- Every nonnegative-weight leverage score is nonnegative. -/
theorem weightedLeverage_nonneg [Fintype ι] [DecidableEq ι] (v : X → ι → ℝ) {w : X → ℝ}
    (hG : (gramMatrix v w).PosDef) {x : X} (hwx : 0 ≤ w x) :
    0 ≤ weightedLeverage v w x :=
  mul_nonneg hwx (leverageScore_nonneg hG x)

/-- Every nonnegative-weight leverage score is at most `1`. -/
theorem weightedLeverage_le_one [Fintype ι] [DecidableEq ι] (v : X → ι → ℝ) {w : X → ℝ}
    (hw : ∀ y, 0 ≤ w y) (hG : (gramMatrix v w).PosDef) (x : X) :
    weightedLeverage v w x ≤ 1 := by
  set G := gramMatrix v w
  set u := G⁻¹ *ᵥ v x
  set q := v x ⬝ᵥ u
  have hq : 0 ≤ q := leverageScore_nonneg hG x
  have hGinv : G *ᵥ u = v x := by
    rw [show u = G⁻¹ *ᵥ v x from rfl, mulVec_mulVec,
      mul_nonsing_inv _ hG.det_pos.ne'.isUnit, one_mulVec]
  have hterm : w x * q ^ 2 ≤ q := by
    calc w x * q ^ 2 = w x * (u ⬝ᵥ v x) ^ 2 := by rw [dotProduct_comm]
      _ ≤ ∑ y, w y * (u ⬝ᵥ v y) ^ 2 := Finset.single_le_sum
            (f := fun y => w y * (u ⬝ᵥ v y) ^ 2)
            (fun y _ => mul_nonneg (hw y) (sq_nonneg _)) (mem_univ x)
      _ = u ⬝ᵥ (G *ᵥ u) := (dotProduct_gramMatrix_mulVec v w u).symm
      _ = q := by rw [hGinv, dotProduct_comm]
  rcases hq.eq_or_lt with hqz | hqpos
  · rw [weightedLeverage, leverageScore, ← show q = v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) from rfl,
      ← hqz, mul_zero]
    exact zero_le_one
  · rw [weightedLeverage, leverageScore]; nlinarith

/-- `GL(ι, ℝ)` transformation law for `gramMatrix`. -/
theorem gramMatrix_mulVec [Fintype ι] (T : Matrix ι ι ℝ) (v : X → ι → ℝ) (w : X → ℝ) :
    gramMatrix (fun x => T *ᵥ v x) w = T * gramMatrix v w * Tᵀ := by
  simp only [gramMatrix, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun x _ => congrArg (w x • ·) ?_
  ext i j
  simp only [vecMulVec_apply, Matrix.mul_apply, mulVec, dotProduct, transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- `GL(ι, ℝ)` invariance of `weightedLeverage`. -/
theorem weightedLeverage_mulVec [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ}
    (hT : IsUnit T.det) (v : X → ι → ℝ) {w : X → ℝ} (hG : (gramMatrix v w).PosDef) (x : X) :
    weightedLeverage (fun y => T *ᵥ v y) w x = weightedLeverage v w x := by
  set G := gramMatrix v w
  have hTinv : T⁻¹ * T = 1 := nonsing_inv_mul T hT
  have hTinv' : T * T⁻¹ = 1 := mul_nonsing_inv T hT
  have hGinv : (T * G * Tᵀ)⁻¹ = T⁻¹ᵀ * G⁻¹ * T⁻¹ := by
    refine inv_eq_right_inv ?_
    calc (T * G * Tᵀ) * (T⁻¹ᵀ * G⁻¹ * T⁻¹)
        = T * (G * ((Tᵀ * T⁻¹ᵀ) * G⁻¹)) * T⁻¹ := by simp only [Matrix.mul_assoc]
      _ = T * T⁻¹ := by
          rw [← transpose_mul, hTinv, transpose_one, Matrix.one_mul,
            mul_nonsing_inv G hG.det_pos.ne'.isUnit, Matrix.mul_one]
      _ = 1 := hTinv'
  simp only [weightedLeverage, leverageScore, gramMatrix_mulVec]
  rw [show (T * gramMatrix v w * Tᵀ)⁻¹ = T⁻¹ᵀ * G⁻¹ * T⁻¹ from hGinv]
  congr 1
  calc (T *ᵥ v x) ⬝ᵥ ((T⁻¹ᵀ * G⁻¹ * T⁻¹) *ᵥ (T *ᵥ v x))
      = (T *ᵥ v x) ⬝ᵥ (((T⁻¹ᵀ * G⁻¹ * T⁻¹) * T) *ᵥ v x) := by
        rw [mulVec_mulVec]
    _ = (T *ᵥ v x) ⬝ᵥ (T⁻¹ᵀ *ᵥ (G⁻¹ *ᵥ v x)) := by
        rw [Matrix.mul_assoc (T⁻¹ᵀ * G⁻¹), hTinv, Matrix.mul_one, ← mulVec_mulVec]
    _ = (T⁻¹ *ᵥ (T *ᵥ v x)) ⬝ᵥ (G⁻¹ *ᵥ v x) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    _ = v x ⬝ᵥ (G⁻¹ *ᵥ v x) := by
        rw [mulVec_mulVec, hTinv, one_mulVec]

/-- Weighted AM–GM step showing `log (∑ c_s exp (a ℓ₁ + b ℓ₂)) ≤ a log S₁ + b log S₂`. -/
private theorem log_sum_exp_convex_step {S : Type*} [Fintype S] (c l₁ l₂ : S → ℝ)
    (hc : ∀ s, 0 ≤ c s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h1 : 0 < ∑ s, c s * Real.exp (l₁ s)) (h2 : 0 < ∑ s, c s * Real.exp (l₂ s))
    (h12 : 0 < ∑ s, c s * Real.exp (a * l₁ s + b * l₂ s)) :
    Real.log (∑ s, c s * Real.exp (a * l₁ s + b * l₂ s)) ≤
      a * Real.log (∑ s, c s * Real.exp (l₁ s)) + b * Real.log (∑ s, c s * Real.exp (l₂ s)) := by
  set S₁ := ∑ s, c s * Real.exp (l₁ s)
  set S₂ := ∑ s, c s * Real.exp (l₂ s)
  have hS : 0 < S₁ ^ a * S₂ ^ b := by positivity
  have hkey : ∑ s, c s * Real.exp (a * l₁ s + b * l₂ s) ≤ S₁ ^ a * S₂ ^ b := by
    rw [← div_le_one hS, Finset.sum_div]
    calc ∑ s, c s * Real.exp (a * l₁ s + b * l₂ s) / (S₁ ^ a * S₂ ^ b)
        ≤ ∑ s, (a * (c s * Real.exp (l₁ s) / S₁) + b * (c s * Real.exp (l₂ s) / S₂)) := by
          refine Finset.sum_le_sum fun s _ => ?_
          have hcs := hc s
          have hp1 : 0 ≤ c s * Real.exp (l₁ s) / S₁ :=
            div_nonneg (mul_nonneg hcs (Real.exp_pos (l₁ s)).le) h1.le
          have hp2 : 0 ≤ c s * Real.exp (l₂ s) / S₂ :=
            div_nonneg (mul_nonneg hcs (Real.exp_pos (l₂ s)).le) h2.le
          have hgm := Real.geom_mean_le_arith_mean2_weighted ha hb hp1 hp2 hab
          refine le_trans ?_ hgm
          rw [Real.div_rpow (mul_nonneg hcs (Real.exp_pos (l₁ s)).le) h1.le,
            Real.div_rpow (mul_nonneg hcs (Real.exp_pos (l₂ s)).le) h2.le,
            Real.mul_rpow hcs (Real.exp_pos (l₁ s)).le, Real.mul_rpow hcs (Real.exp_pos (l₂ s)).le,
            div_mul_div_comm, ← Real.exp_mul, ← Real.exp_mul]
          apply le_of_eq; congr 1
          have hcpow : c s = c s ^ a * c s ^ b := by
            rcases hcs.eq_or_lt with hcz | hcpos
            · rw [← hcz]
              by_cases ha0 : a = 0
              · have hb1 : b = 1 := by linarith
                simp [ha0, hb1]
              · by_cases hb0 : b = 0
                · have ha1 : a = 1 := by linarith
                  simp [ha1, hb0]
                · simp [Real.zero_rpow ha0, Real.zero_rpow hb0]
            · rw [← Real.rpow_add hcpos, hab, Real.rpow_one]
          calc c s * Real.exp (a * l₁ s + b * l₂ s)
              = (c s ^ a * c s ^ b) * (Real.exp (l₁ s * a) * Real.exp (l₂ s * b)) := by
                rw [← hcpow, Real.exp_add, mul_comm a, mul_comm b]
            _ = _ := by ring
      _ = a * (S₁ / S₁) + b * (S₂ / S₂) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.sum_div, ← Finset.sum_div]
      _ = 1 := by rw [div_self h1.ne', div_self h2.ne', mul_one, mul_one, hab]
  calc Real.log (∑ s, c s * Real.exp (a * l₁ s + b * l₂ s))
      ≤ Real.log (S₁ ^ a * S₂ ^ b) := Real.log_le_log h12 hkey
    _ = a * Real.log S₁ + b * Real.log S₂ := by
        rw [Real.log_mul (Real.rpow_pos_of_pos h1 a).ne' (Real.rpow_pos_of_pos h2 b).ne',
          Real.log_rpow h1, Real.log_rpow h2]

/-- Convexity of `u ↦ log det (gramMatrix v (fun x => exp (u x)))` via Cauchy–Binet
(`Matrix.det_mul_eq_sum_powersetCard_of_equiv`) and weighted AM–GM. -/
theorem convexOn_log_det_gramMatrix_exp [Fintype ι] [DecidableEq ι] (v : X → ι → ℝ)
    (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0) :
    ConvexOn ℝ Set.univ (fun u : X → ℝ =>
      Real.log (gramMatrix v (fun x => Real.exp (u x))).det) := by
  classical
  set d := Fintype.card ι
  let eι : ι ≃ Fin d := Fintype.equivFin ι
  let eX : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let v' : Fin (Fintype.card X) → ι → ℝ := v ∘ eX.symm
  let c : Set.powersetCard (Fin (Fintype.card X)) d → ℝ := fun s =>
    (Matrix.of fun (i j : ι) =>
      v' (Set.powersetCard.ofFinEmbEquiv.symm s (eι i)) j).det ^ 2
  let ℓ : Set.powersetCard (Fin (Fintype.card X)) d → (X → ℝ) → ℝ := fun s u =>
    ∑ i : ι, u (eX.symm (Set.powersetCard.ofFinEmbEquiv.symm s (eι i)))
  have hcb : ∀ u : X → ℝ, (gramMatrix v (fun x => Real.exp (u x))).det =
      ∑ s, c s * Real.exp (ℓ s u) := fun u => by
    let A : Matrix ι (Fin (Fintype.card X)) ℝ :=
      of fun i k => Real.exp (u (eX.symm k) / 2) * v' k i
    have hAAt : gramMatrix v (fun x => Real.exp (u x)) = A * Aᵀ := by
      ext i j
      simp only [gramMatrix, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
        Matrix.mul_apply, transpose_apply, A, of_apply, v', Function.comp_apply]
      rw [← Fintype.sum_equiv eX.symm _ _ fun _ => rfl]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hexp : Real.exp (u (eX.symm k) / 2) * Real.exp (u (eX.symm k) / 2) =
          Real.exp (u (eX.symm k)) := by rw [← Real.exp_add, add_halves]
      rw [← hexp]; ring
    rw [hAAt, det_mul_eq_sum_powersetCard_of_equiv eι A Aᵀ]
    refine Finset.sum_congr rfl fun s _ => ?_
    set f : ι → Fin (Fintype.card X) := Set.powersetCard.ofFinEmbEquiv.symm s ∘ eι
    have htr : (A.submatrix id f).det = (Aᵀ.submatrix f id).det := by
      rw [← det_transpose]; congr 1
    rw [htr, ← sq]
    let W : Matrix ι ι ℝ := of fun i j => v' (f i) j
    have hdiag : Aᵀ.submatrix f id =
        diagonal (fun i => Real.exp (u (eX.symm (f i)) / 2)) * W := by
      ext i j; simp only [submatrix_apply, transpose_apply, A, of_apply, diagonal_mul, W, id_eq]
    rw [hdiag, det_mul, det_diagonal, mul_pow, ← Finset.prod_pow]
    have hprod : ∏ i : ι, Real.exp (u (eX.symm (f i)) / 2) ^ 2 = Real.exp (ℓ s u) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => by rw [sq, ← Real.exp_add, add_halves]; rfl
    rw [hprod]
    have hWdet : W.det ^ 2 = c s := rfl
    rw [hWdet, mul_comm]
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab => ?_⟩
  have h1 : 0 < ∑ s, c s * Real.exp (ℓ s u₁) :=
    hcb u₁ ▸ (gramMatrix_posDef_of_spanning v (fun _ => Real.exp_pos _) hv).det_pos
  have h2 : 0 < ∑ s, c s * Real.exp (ℓ s u₂) :=
    hcb u₂ ▸ (gramMatrix_posDef_of_spanning v (fun _ => Real.exp_pos _) hv).det_pos
  have hlin : ∀ s, ℓ s (a • u₁ + b • u₂) = a * ℓ s u₁ + b * ℓ s u₂ := fun s => by
    simp only [ℓ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have h12 : 0 < ∑ s, c s * Real.exp (a * ℓ s u₁ + b * ℓ s u₂) := by
    simp_rw [← hlin]
    exact hcb (a • u₁ + b • u₂) ▸
      (gramMatrix_posDef_of_spanning v (fun _ => Real.exp_pos _) hv).det_pos
  simp only [hcb, hlin, smul_eq_mul]
  exact log_sum_exp_convex_step c (fun s => ℓ s u₁) (fun s => ℓ s u₂)
    (fun _ => sq_nonneg _) ha hb hab h1 h2 h12

end GramMatrix

section KieferWolfowitz

variable {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]

/-- Simplex membership for a convex step `(1 - α) • w + α • Pi.single k 1`. -/
private theorem simplex_step_mem [DecidableEq X] {w : X → ℝ} (hw : w ∈ designSimplex X) (k : X)
    {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ((1 - α) • w + α • Pi.single k (1 : ℝ)) ∈ designSimplex X := by
  refine ⟨fun x => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hs : 0 ≤ (Pi.single k (1 : ℝ) : X → ℝ) x := by
      by_cases h : x = k <;> simp [h]
    nlinarith [hw.1 x]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw.2]
    have hs1 : ∑ i : X, (Pi.single k (1 : ℝ) : X → ℝ) i = 1 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro y _ hy; simp [hy]
      · intro hk; exact (hk (mem_univ k)).elim
    rw [hs1]; ring

/-- **Exact Frank–Wolfe rank-one determinant update** (Kiefer–Wolfowitz / Atwood step):
for `d = |ι| ≥ 2` and `q = v k ⬝ᵥ G⁻¹ v k > d`, stepping with `α = (q - d) / (d * (q - 1))`
gives `(gramMatrix v w').det = G.det * (q / d) * ((d - 1) * q / (d * (q - 1))) ^ (d - 1) > G.det`.
-/
theorem kieferWolfowitz_frankWolfe_det_gain [DecidableEq X] (v : X → ι → ℝ) {w : X → ℝ}
    (hw : w ∈ designSimplex X) (hG : (gramMatrix v w).PosDef) (k : X)
    (hd : 2 ≤ Fintype.card ι)
    (hq : (Fintype.card ι : ℝ) < v k ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v k)) :
    let d : ℝ := Fintype.card ι
    let q : ℝ := v k ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v k)
    let α : ℝ := (q - d) / (d * (q - 1))
    let w' : X → ℝ := (1 - α) • w + α • Pi.single k 1
    w' ∈ designSimplex X ∧ (gramMatrix v w').PosDef ∧
      (gramMatrix v w').det =
        (gramMatrix v w).det * (q / d) * (((d - 1) * q) / (d * (q - 1))) ^ (Fintype.card ι - 1) ∧
      (gramMatrix v w).det < (gramMatrix v w').det := by
  set d_nat := Fintype.card ι
  set d : ℝ := (d_nat : ℝ)
  set G := gramMatrix v w
  set q : ℝ := v k ⬝ᵥ (G⁻¹ *ᵥ v k)
  set α : ℝ := (q - d) / (d * (q - 1))
  set w' : X → ℝ := (1 - α) • w + α • Pi.single k 1
  have hd2 : (2 : ℝ) ≤ d := by
    rw [show d = (d_nat : ℝ) from rfl]; exact_mod_cast hd
  have hd_pos : 0 < d := by linarith
  have hdm1 : 0 < d - 1 := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hqpos : 0 < q := by linarith
  have hα0 : 0 < α := div_pos (by linarith) (by positivity)
  have h1mα_eq : 1 - α = (d - 1) * q / (d * (q - 1)) := by simp only [α]; field_simp; ring
  have h1mα : 0 < 1 - α := by rw [h1mα_eq]; positivity
  have hmem : w' ∈ designSimplex X := simplex_step_mem hw k hα0.le (by linarith)
  have hcov : gramMatrix v w' = (1 - α) • G + α • vecMulVec (v k) (v k) := by
    rw [gramMatrix_add, gramMatrix_smul, gramMatrix_smul, gramMatrix_single, smul_smul, mul_one]
  have hG'pd : (gramMatrix v w').PosDef := by
    rw [hcov]
    exact (hG.smul h1mα).add_posSemidef (by
      simpa only [star_trivial] using (posSemidef_vecMulVec_self_star (v k)).smul hα0.le)
  have hdet_eq : (gramMatrix v w').det =
      G.det * (q / d) * (((d - 1) * q) / (d * (q - 1))) ^ (d_nat - 1) := by
    have hsmul_inv : ((1 - α) • G)⁻¹ = (1 - α)⁻¹ • G⁻¹ :=
      inv_eq_right_inv <| by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ h1mα.ne', one_smul,
          mul_nonsing_inv _ hG.det_pos.ne'.isUnit]
    rw [hcov, Cslib.ForMathlib.Matrix.det_add_smul_vecMulVec (hG.smul h1mα).det_pos.ne'.isUnit,
      det_smul, hsmul_inv, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hlin : 1 + α * ((1 - α)⁻¹ * q) = (q - 1) / (d - 1) := by
      rw [h1mα_eq]; simp only [α]; field_simp; ring
    rw [hlin, h1mα_eq]
    have hpow : (((d - 1) * q) / (d * (q - 1))) ^ d_nat =
        (((d - 1) * q) / (d * (q - 1))) * (((d - 1) * q) / (d * (q - 1))) ^ (d_nat - 1) := by
      conv_lhs => rw [show d_nat = (d_nat - 1) + 1 by omega, pow_succ']
    rw [hpow]
    have hfac : ((d - 1) * q / (d * (q - 1))) * ((q - 1) / (d - 1)) = q / d := by field_simp
    linear_combination G.det * (((d - 1) * q) / (d * (q - 1))) ^ (d_nat - 1) * hfac
  have hgain : 1 < (q / d) * (((d - 1) * q) / (d * (q - 1))) ^ (d_nat - 1) := by
    set a := d / q
    set b := d * (q - 1) / ((d - 1) * q)
    have ha_pos : 0 < a := by positivity
    have hb_pos : 0 < b := by positivity
    have ha_ne : a ≠ 1 := by simp only [a, ne_eq, div_eq_one_iff_eq hqpos.ne']; linarith
    have hlog_lt : Real.log (a * b ^ (d_nat - 1)) < 0 := by
      rw [Real.log_mul ha_pos.ne' (pow_pos hb_pos _).ne', Real.log_pow,
        show ((d_nat - 1 : ℕ) : ℝ) = d - 1 by rw [Nat.cast_sub (by omega)]; simp [d]]
      have h1 := Real.log_lt_sub_one_of_pos ha_pos ha_ne
      have h2 := Real.log_le_sub_one_of_pos hb_pos
      have hsum0 : (a - 1) + (d - 1) * (b - 1) = 0 := by simp only [a, b]; field_simp; ring
      nlinarith
    have hlt1 : a * b ^ (d_nat - 1) < 1 := by
      rw [← Real.exp_zero, ← Real.exp_log (mul_pos ha_pos (pow_pos hb_pos _))]
      exact Real.exp_lt_exp.mpr hlog_lt
    have hinv_eq : (a * b ^ (d_nat - 1))⁻¹ =
        (q / d) * (((d - 1) * q) / (d * (q - 1))) ^ (d_nat - 1) := by
      rw [mul_inv, ← inv_pow]; simp only [a, b, inv_div]
    rw [← hinv_eq]
    exact (one_lt_inv₀ (mul_pos ha_pos (pow_pos hb_pos _))).mpr hlt1
  refine ⟨hmem, hG'pd, hdet_eq, ?_⟩
  rw [hdet_eq, mul_assoc]
  exact lt_mul_of_one_lt_right hG.det_pos hgain

/-- Uniform leverage bound `≤ |ι|` implies D-optimality (`det` maximality on `designSimplex X`). -/
private theorem det_le_of_leverageScore_le_card (v : X → ι → ℝ) {w : X → ℝ}
    (hG : (gramMatrix v w).PosDef) (hkw : ∀ x : X, leverageScore v w x ≤ Fintype.card ι)
    {w' : X → ℝ} (hw' : w' ∈ designSimplex X) :
    (gramMatrix v w').det ≤ (gramMatrix v w).det := by
  by_cases hG' : (gramMatrix v w').PosDef
  · have hle := hG.log_det_sub_log_det_le_trace hG'
    rw [trace_mul_gramMatrix] at hle
    have hsum : ∑ x, w' x * (v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x)) ≤ Fintype.card ι := by
      calc ∑ x, w' x * (v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x))
          ≤ ∑ x, w' x * (Fintype.card ι : ℝ) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hkw x) (hw'.1 x)
        _ = Fintype.card ι := by rw [← Finset.sum_mul, hw'.2, one_mul]
    exact (Real.log_le_log_iff hG'.det_pos hG.det_pos).mp (by linarith)
  · have hle0 : (gramMatrix v w').det ≤ 0 := by
      by_contra! hpos
      exact hG' ((gramMatrix_posSemidef v hw'.1).posDef_of_det_pos hpos)
    linarith [hG.det_pos]

/-- Existence of a D-optimal probability weight on `designSimplex X` for spanning vectors `v`,
lifted from `Matrix.exists_johnProb_leverageScore_le` (`JohnEllipsoid.lean`) to `[Fintype ι]`. -/
theorem exists_kieferWolfowitz [Nonempty X] (v : X → ι → ℝ)
    (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0) :
    ∃ w ∈ designSimplex X, (gramMatrix v w).PosDef ∧
      ∀ w' ∈ designSimplex X, (gramMatrix v w').det ≤ (gramMatrix v w).det := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · let m : ℝ := Fintype.card X
    have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
    let w₀ : X → ℝ := fun _ => m⁻¹
    have hw₀ : w₀ ∈ designSimplex X :=
      ⟨fun _ => inv_nonneg.mpr hm.le, by
        simp only [w₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ hm.ne'⟩
    exact ⟨w₀, hw₀, gramMatrix_posDef_of_spanning v (fun _ => inv_pos.mpr hm) hv,
      fun _ _ => by simp only [Matrix.det_isEmpty, le_refl]⟩
  · set d := Fintype.card ι
    let e : ι ≃ Fin d := Fintype.equivFin ι
    let v' : X → Fin d → ℝ := fun x => v x ∘ e.symm
    have hv' : ∀ u' : Fin d → ℝ, (∀ x, v' x ⬝ᵥ u' = 0) → u' = 0 := fun u' hu' => by
      have hu : ∀ x, v x ⬝ᵥ (u' ∘ e) = 0 := fun x => by
        rw [← hu' x]; simp only [dotProduct, v', Function.comp_apply]
        exact Fintype.sum_equiv e _ _ fun i => by simp only [e.symm_apply_apply]
      funext a
      simpa only [Function.comp_apply, e.apply_symm_apply, Pi.zero_apply] using
        congrFun (hv (u' ∘ e) hu) (e.symm a)
    obtain ⟨w, hw0, hw1, hG', hlev', _⟩ :=
      exists_johnProb_leverageScore_le Fintype.card_pos v' hv'
    have hsub : gramMatrix v' w = (gramMatrix v w).submatrix e.symm e.symm := by
      ext a b; simp only [gramMatrix_apply, submatrix_apply, v', Function.comp_apply]
    have hG : (gramMatrix v w).PosDef := by
      have hsub2 : gramMatrix v w = (gramMatrix v' w).submatrix e e := by
        ext i j
        simp only [gramMatrix_apply, submatrix_apply, v', Function.comp_apply, e.symm_apply_apply]
      rw [hsub2]; exact hG'.submatrix e.injective
    have hlev : ∀ x : X, leverageScore v w x ≤ Fintype.card ι := fun x => by
      have hinv : (gramMatrix v' w)⁻¹ = (gramMatrix v w)⁻¹.submatrix e.symm e.symm := by
        rw [hsub, inv_submatrix_equiv]
      have heq : leverageScore v w x = leverageScore v' w x := by
        simp only [leverageScore, hinv, dotProduct, mulVec, submatrix_apply, v',
          Function.comp_apply]
        refine Fintype.sum_equiv e _ _ fun i => ?_
        simp only [e.symm_apply_apply]
        exact congrArg (v x i * ·)
          (Fintype.sum_equiv e _ _ fun j => by simp only [e.symm_apply_apply])
      rw [heq]; exact hlev' x
    exact ⟨w, ⟨hw0, hw1⟩, hG, fun w' hw' => det_le_of_leverageScore_le_card v hG hlev hw'⟩

/-- Every positive definite simplex Gram matrix has some point with dispersion at least `|ι|`. -/
theorem exists_card_le_quadForm_inv (v : X → ι → ℝ) {w : X → ℝ}
    (hw : w ∈ designSimplex X) (hG : (gramMatrix v w).PosDef) :
    ∃ x : X, (Fintype.card ι : ℝ) ≤ v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) := by
  by_contra! h
  have hpos_ex : ∃ x₀ : X, 0 < w x₀ := by
    by_contra! hle
    linarith [Finset.sum_nonpos (s := univ) fun x _ => hle x, hw.2]
  obtain ⟨x₀, hx₀⟩ := hpos_ex
  have hlt : ∑ x, weightedLeverage v w x < Fintype.card ι := by
    calc ∑ x, w x * (v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x))
        < ∑ x, w x * (Fintype.card ι : ℝ) :=
          Finset.sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (h x).le (hw.1 x))
            ⟨x₀, mem_univ x₀, mul_lt_mul_of_pos_left (h x₀) hx₀⟩
      _ = Fintype.card ι := by rw [← Finset.sum_mul, hw.2, one_mul]
  linarith [sum_weightedLeverage_eq_card v hG]

/-- Helper: D-optimality in `log det` implies the uniform dispersion bound `v x ⬝ᵥ G⁻¹ v x ≤ |ι|`.
-/
private theorem quadForm_le_card_of_log_det_max (v : X → ι → ℝ) {w : X → ℝ}
    (hw : w ∈ designSimplex X) (hG : (gramMatrix v w).PosDef)
    (hopt : ∀ w' ∈ designSimplex X, (gramMatrix v w').PosDef →
      Real.log (gramMatrix v w').det ≤ Real.log (gramMatrix v w).det) (x : X) :
    v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) ≤ Fintype.card ι := by
  classical
  by_contra! hq
  rcases Nat.lt_trichotomy (Fintype.card ι) 1 with h0 | h1 | h2
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    have hq0 : v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) = 0 := by simp [dotProduct]
    have hc0 : (Fintype.card ι : ℝ) = 0 := by rw [Nat.lt_one_iff.mp h0, Nat.cast_zero]
    linarith
  · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
    let _ : Unique ι := ⟨⟨i₀⟩, fun j => Subsingleton.elim j i₀⟩
    have hdet1 : ∀ M : Matrix ι ι ℝ, M.det = M i₀ i₀ := fun M => by
      rw [Matrix.det_unique]; rfl
    set G := gramMatrix v w
    have hG0 : 0 < G i₀ i₀ := by rw [← hdet1 G]; exact hG.det_pos
    have hinv0 : G⁻¹ i₀ i₀ = (G i₀ i₀)⁻¹ := by
      have hm := congrFun (congrFun (mul_nonsing_inv G hG.det_pos.ne'.isUnit) i₀) i₀
      simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq] at hm
      exact eq_inv_of_mul_eq_one_right (by simpa only [show default = i₀ from rfl] using hm)
    have hqx : v x ⬝ᵥ (G⁻¹ *ᵥ v x) = (v x i₀) ^ 2 / G i₀ i₀ := by
      simp only [dotProduct, mulVec, Fintype.sum_unique, show default = i₀ from rfl, hinv0]
      ring
    have hvgt : G i₀ i₀ < (v x i₀) ^ 2 := by
      rw [h1, Nat.cast_one, hqx, one_lt_div hG0] at hq; exact hq
    let w' : X → ℝ := Pi.single x 1
    have hw' : w' ∈ designSimplex X :=
      ⟨fun y => by by_cases h : y = x <;> simp [w', h], by simp [w']⟩
    have hdet' : (gramMatrix v w').det = (v x i₀) ^ 2 := by
      rw [gramMatrix_single, one_smul, hdet1, vecMulVec_apply, sq]
    have hG'pd : (gramMatrix v w').PosDef :=
      (gramMatrix_posSemidef v hw'.1).posDef_of_det_pos (by rw [hdet']; linarith)
    have hle := (Real.log_le_log_iff hG'pd.det_pos hG.det_pos).mp (hopt w' hw' hG'pd)
    rw [hdet', hdet1 G] at hle; linarith
  · obtain ⟨hw', hG'pd, _, hgt⟩ :=
      kieferWolfowitz_frankWolfe_det_gain v hw hG x (by omega) hq
    linarith [Real.log_lt_log hG.det_pos hgt, hopt _ hw' hG'pd]

/-- **Kiefer–Wolfowitz Equivalence Theorem** (Kiefer and Wolfowitz, 1960, Theorem 1):
for a spanning finite family `v : X → ι → ℝ` and a probability weight `w ∈ designSimplex X`
with positive definite Gram matrix `G = gramMatrix v w`, the following are equivalent:
1. **D-optimality (`det`):** `G.det` maximizes `(gramMatrix v w').det` over `w' ∈ designSimplex X`.
2. **D-optimality (`log det`):** `log G.det` maximizes `log (gramMatrix v w').det` over all
   `w' ∈ designSimplex X` with `(gramMatrix v w').PosDef`.
3. **Uniform dispersion bound:** `v x ⬝ᵥ G⁻¹ v x ≤ |ι|` for all `x : X`.
4. **G-optimality (minimax dispersion):** `max_x v x ⬝ᵥ G⁻¹ v x` minimizes
   `max_x v x ⬝ᵥ (gramMatrix v w')⁻¹ v x` over all `w' ∈ designSimplex X` with positive definite
   Gram matrix. -/
theorem kieferWolfowitz_tfae [Nonempty X] (v : X → ι → ℝ)
    (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0)
    {w : X → ℝ} (hw : w ∈ designSimplex X) (hG : (gramMatrix v w).PosDef) :
    List.TFAE [
      ∀ w' ∈ designSimplex X, (gramMatrix v w').det ≤ (gramMatrix v w).det,
      ∀ w' ∈ designSimplex X, (gramMatrix v w').PosDef →
        Real.log (gramMatrix v w').det ≤ Real.log (gramMatrix v w).det,
      ∀ x : X, v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) ≤ Fintype.card ι,
      ∀ w' ∈ designSimplex X, (gramMatrix v w').PosDef →
        univ.sup' univ_nonempty (fun x => v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x)) ≤
          univ.sup' univ_nonempty (fun x => v x ⬝ᵥ ((gramMatrix v w')⁻¹ *ᵥ v x))
    ] := by
  tfae_have 1 → 2 := fun h w' hw' hG' => Real.log_le_log hG'.det_pos (h w' hw')
  tfae_have 2 → 3 := fun h x => quadForm_le_card_of_log_det_max v hw hG h x
  tfae_have 3 → 1 := fun h _ hw' => det_le_of_leverageScore_le_card v hG h hw'
  tfae_have 3 → 4 := fun h w' hw' hG' => by
    obtain ⟨x', hx'⟩ := exists_card_le_quadForm_inv v hw' hG'
    exact le_trans (Finset.sup'_le _ _ fun x _ => h x)
      (le_trans hx' (Finset.le_sup' (fun x => v x ⬝ᵥ ((gramMatrix v w')⁻¹ *ᵥ v x)) (mem_univ x')))
  tfae_have 4 → 3 := fun h x => by
    obtain ⟨wopt, hwopt, hGopt, hmax⟩ := exists_kieferWolfowitz v hv
    have h3 : ∀ y : X, v y ⬝ᵥ ((gramMatrix v wopt)⁻¹ *ᵥ v y) ≤ Fintype.card ι :=
      quadForm_le_card_of_log_det_max v hwopt hGopt fun w' hw' hG' =>
        Real.log_le_log hG'.det_pos (hmax w' hw')
    calc v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x)
        ≤ univ.sup' univ_nonempty (fun y => v y ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v y)) :=
          Finset.le_sup' (f := fun y => v y ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v y)) (mem_univ x)
      _ ≤ univ.sup' univ_nonempty (fun y => v y ⬝ᵥ ((gramMatrix v wopt)⁻¹ *ᵥ v y)) :=
          h wopt hwopt hGopt
      _ ≤ Fintype.card ι := Finset.sup'_le _ _ fun y _ => h3 y
  tfae_finish

/-- **Complementary slackness** for Kiefer–Wolfowitz optimal weights: every support point `x`
with `w x > 0` attains exact dispersion `v x ⬝ᵥ G⁻¹ v x = |ι|`. -/
theorem kieferWolfowitz_compl_slackness (v : X → ι → ℝ) {w : X → ℝ}
    (hw : w ∈ designSimplex X) (hG : (gramMatrix v w).PosDef)
    (hkw : ∀ x : X, v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) ≤ Fintype.card ι)
    {x : X} (hx : 0 < w x) :
    v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) = Fintype.card ι := by
  have hsum : ∑ y, w y * ((Fintype.card ι : ℝ) - v y ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v y)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2, one_mul]
    have hfost : ∑ y, w y * (v y ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v y)) = Fintype.card ι :=
      sum_weightedLeverage_eq_card v hG
    linarith
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
    mul_nonneg (hw.1 y) (sub_nonneg.mpr (hkw y))).mp hsum x (mem_univ x)
  rcases mul_eq_zero.mp hterm with h0 | h1 <;> linarith

/-- **Uniqueness of the optimal Gram matrix**: any two D-optimal probability weights induce
the exact same weighted Gram matrix `gramMatrix v w₁ = gramMatrix v w₂`. -/
theorem kieferWolfowitz_cov_unique (v : X → ι → ℝ) {w₁ w₂ : X → ℝ}
    (hw₁ : w₁ ∈ designSimplex X) (hw₂ : w₂ ∈ designSimplex X)
    (hG₁ : (gramMatrix v w₁).PosDef) (hG₂ : (gramMatrix v w₂).PosDef)
    (hopt₁ : ∀ w' ∈ designSimplex X, (gramMatrix v w').det ≤ (gramMatrix v w₁).det)
    (hopt₂ : ∀ w' ∈ designSimplex X, (gramMatrix v w').det ≤ (gramMatrix v w₂).det) :
    gramMatrix v w₁ = gramMatrix v w₂ := by
  have hdet_eq : (gramMatrix v w₁).det = (gramMatrix v w₂).det :=
    le_antisymm (hopt₂ w₁ hw₁) (hopt₁ w₂ hw₂)
  set wm : X → ℝ := (2⁻¹ : ℝ) • w₁ + (2⁻¹ : ℝ) • w₂
  have hwm : wm ∈ designSimplex X :=
    convex_designSimplex X hw₁ hw₂ (by norm_num) (by norm_num) (by norm_num)
  have hcovm : gramMatrix v wm =
      (2⁻¹ : ℝ) • gramMatrix v w₁ + (2⁻¹ : ℝ) • gramMatrix v w₂ := by
    rw [gramMatrix_add, gramMatrix_smul, gramMatrix_smul]
  have hGm : (gramMatrix v wm).PosDef := by
    rw [hcovm]; exact hG₁.convex_combo hG₂ (by norm_num) (by norm_num) (by norm_num)
  have hle : Real.log (gramMatrix v wm).det ≤ Real.log (gramMatrix v w₁).det :=
    Real.log_le_log hGm.det_pos (hopt₁ wm hwm)
  have hge := hG₁.log_det_concave hG₂ (s := 2⁻¹) (t := 2⁻¹)
    (by norm_num) (by norm_num) (by norm_num)
  have heq : (2⁻¹ : ℝ) * Real.log (gramMatrix v w₁).det +
      (2⁻¹ : ℝ) * Real.log (gramMatrix v w₂).det =
      Real.log ((2⁻¹ : ℝ) • gramMatrix v w₁ + (2⁻¹ : ℝ) • gramMatrix v w₂).det := by
    rw [hcovm] at hle; rw [hdet_eq] at hle hge ⊢; linarith
  exact hG₁.log_det_strictConcave hG₂ (by norm_num) (by norm_num) (by norm_num) heq

/-- Cardinality of `{(i, j) : Fin d × Fin d | i ≤ j}` equals `d * (d + 1) / 2`. -/
private theorem card_upperTri (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} = d * (d + 1) / 2 := by
  have hsum : ∀ n : ℕ, (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2).card =
      ∑ j : Fin n, (j.val + 1) := fun n => by
    have hbij : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2).card =
        (Finset.univ.sigma fun j : Fin n => Finset.Iic j).card :=
      Finset.card_nbij (fun p => ⟨p.2, p.1⟩)
        (fun p hp => Finset.mem_sigma.mpr ⟨mem_univ p.2,
          Finset.mem_Iic.mpr (Finset.mem_filter.mp hp).2⟩)
        (fun a _ b _ h => by
          cases a; cases b
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          exact Prod.ext h.2 h.1)
        (fun ⟨j, i⟩ h => ⟨(i, j), Finset.mem_filter.mpr ⟨mem_univ _,
          Finset.mem_Iic.mp (Finset.mem_sigma.mp h).2⟩, rfl⟩)
    rw [hbij, Finset.card_sigma]
    exact Finset.sum_congr rfl fun j _ => Fin.card_Iic j
  rw [Fintype.card_subtype, hsum d]
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc, ih]
    have h2 : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
    obtain ⟨q, hq⟩ := h2
    have hq2 : (n + 1) * (n + 1 + 1) = 2 * (q + (n + 1)) := by linarith
    rw [hq, hq2]; omega

omit [Fintype X] [DecidableEq ι] in
/-- Rank-nullity symmetric-matrix kernel witness: whenever `#s > d * (d + 1) / 2`, there exists
`α : s → ℝ` with some positive coordinate and `∑ x : s, α x • v x (v x)ᵀ = 0`. -/
private theorem exists_pos_kernel_vecMulVec (v : X → ι → ℝ) (s : Finset X)
    (hgt : Fintype.card ι * (Fintype.card ι + 1) / 2 < s.card) :
    ∃ α : s → ℝ, (∃ x : s, 0 < α x) ∧ ∑ x : s, α x • vecMulVec (v x.val) (v x.val) = 0 := by
  classical
  set d := Fintype.card ι
  let eι : ι ≃ Fin d := Fintype.equivFin ι
  let P := {p : Fin d × Fin d // p.1 ≤ p.2}
  let L : (s → ℝ) →ₗ[ℝ] (P → ℝ) :=
    { toFun := fun α p =>
        (∑ x : s, α x • vecMulVec (v x.val) (v x.val)) (eι.symm p.val.fst) (eι.symm p.val.snd)
      map_add' := fun α β => by
        ext p; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Matrix.add_apply]
      map_smul' := fun r α => by
        ext p; simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
          Matrix.smul_apply, RingHom.id_apply] }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hrle : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (P → ℝ) :=
      Submodule.finrank_le _
    rw [Module.finrank_pi, Fintype.card_coe] at hrn
    rw [Module.finrank_pi, card_upperTri] at hrle
    omega
  obtain ⟨⟨α₀, hα₀_mem⟩, hα₀_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  have hα₀_ne' : α₀ ≠ 0 := fun h => hα₀_ne (Subtype.ext h)
  obtain ⟨x₁, hx₁⟩ : ∃ x : s, α₀ x ≠ 0 := by by_contra! h; exact hα₀_ne' (funext h)
  let α : s → ℝ := if 0 < α₀ x₁ then α₀ else -α₀
  have hα_ker : L α = 0 := by
    dsimp only [α]; split_ifs
    · exact LinearMap.mem_ker.mp hα₀_mem
    · rw [map_neg, LinearMap.mem_ker.mp hα₀_mem, neg_zero]
  refine ⟨α, ⟨x₁, by
    dsimp only [α]; split_ifs with h
    · exact h
    · simp only [Pi.neg_apply, Left.neg_pos_iff]; exact lt_of_le_of_ne (not_lt.mp h) hx₁⟩, ?_⟩
  ext i j
  rw [Matrix.zero_apply]
  have hsymm : (∑ x : s, α x • vecMulVec (v x.val) (v x.val)) i j =
      (∑ x : s, α x • vecMulVec (v x.val) (v x.val)) j i := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rcases le_total (eι i) (eι j) with hij | hji
  · simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, Pi.zero_apply]
      using congrFun hα_ker ⟨(eι i, eι j), hij⟩
  · rw [hsymm]
    simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, Pi.zero_apply]
      using congrFun hα_ker ⟨(eι j, eι i), hji⟩

/-- Single Carathéodory support-reduction step preserving a Kiefer–Wolfowitz optimal Gram
matrix whenever `#{x | w x ≠ 0} > d * (d + 1) / 2`. -/
private theorem caratheodory_kw_step [Nonempty ι] (v : X → ι → ℝ) {w : X → ℝ}
    (hw : w ∈ designSimplex X) (hG : (gramMatrix v w).PosDef)
    (hkw : ∀ x : X, v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) ≤ Fintype.card ι)
    (hgt : Fintype.card ι * (Fintype.card ι + 1) / 2 <
      (open Classical in (univ.filter fun x => w x ≠ 0).card)) :
    ∃ w' ∈ designSimplex X, gramMatrix v w' = gramMatrix v w ∧
      (open Classical in (univ.filter fun x => w' x ≠ 0).card) <
        (open Classical in (univ.filter fun x => w x ≠ 0).card) := by
  classical
  set d := Fintype.card ι
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Fintype.card_pos
  set s := univ.filter fun x => w x ≠ 0
  obtain ⟨α, hα_pos, hmat0⟩ := exists_pos_kernel_vecMulVec v s hgt
  have hsumα : ∑ x : s, α x = 0 := by
    have htr0 : ((gramMatrix v w)⁻¹ * ∑ x : s, α x • vecMulVec (v x.val) (v x.val)).trace =
        0 := by rw [hmat0, Matrix.mul_zero, Matrix.trace_zero]
    simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, trace_mul_vecMulVec_self] at htr0
    have heach : ∀ x : s, v x.val ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x.val) = d := fun x =>
      kieferWolfowitz_compl_slackness v hw hG hkw
        (lt_of_le_of_ne (hw.1 x.val) (Finset.mem_filter.mp x.property).2.symm)
    simp only [heach, ← Finset.sum_mul] at htr0
    exact (mul_eq_zero.mp htr0).resolve_right hd_pos.ne'
  set posS : Finset s := univ.filter fun x => 0 < α x
  have hposS : posS.Nonempty := by
    obtain ⟨x, hx⟩ := hα_pos; exact ⟨x, Finset.mem_filter.mpr ⟨mem_univ x, hx⟩⟩
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := posS.exists_min_image (fun x : s => w x.val / α x) hposS
  have hαx₀ : 0 < α x₀ := (Finset.mem_filter.mp hx₀_mem).2
  set t : ℝ := w x₀.val / α x₀
  have ht_pos : 0 < t := div_pos (lt_of_le_of_ne (hw.1 x₀.val)
    (Finset.mem_filter.mp x₀.property).2.symm) hαx₀
  let αext : X → ℝ := fun x => if hx : x ∈ s then α ⟨x, hx⟩ else 0
  let w' : X → ℝ := fun x => w x - t * αext x
  have hα_pos_val : ∀ x : s, αext x.val = α x := fun x => by simp [αext, x.property]
  have hα_neg_val : ∀ x, x ∉ s → αext x = 0 := fun x hx => by simp [αext, hx]
  refine ⟨w', ⟨fun x => ?_, ?_⟩, ?_, ?_⟩
  · dsimp only [w', αext]; split_ifs with hx
    · by_cases hax : 0 < α ⟨x, hx⟩
      · have hmin := (div_le_div_iff₀ hαx₀ hax).mp
          (hx₀_min ⟨x, hx⟩ (Finset.mem_filter.mpr ⟨mem_univ _, hax⟩))
        have hmul : t * α ⟨x, hx⟩ ≤ w x := by
          rw [show t = w x₀.val / α x₀ from rfl, div_mul_eq_mul_div, div_le_iff₀ hαx₀]
          linarith
        linarith
      · nlinarith [hw.1 x, not_lt.mp hax]
    · simp only [mul_zero, sub_zero]; exact hw.1 x
  · have hsum_ext : ∑ x : X, αext x = 0 := by
      calc ∑ x : X, αext x = ∑ x ∈ s, αext x :=
            (Finset.sum_subset (subset_univ s) fun x _ hx => hα_neg_val x hx).symm
        _ = ∑ x : s, α x := by
            rw [← Finset.sum_coe_sort s]
            exact Finset.sum_congr rfl fun x _ => hα_pos_val x
        _ = 0 := hsumα
    simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hw.2, hsum_ext, mul_zero, sub_zero]
  · have hmat_ext : gramMatrix v αext = 0 := by
      calc gramMatrix v αext = ∑ x ∈ s, αext x • vecMulVec (v x) (v x) :=
            (Finset.sum_subset (subset_univ s) fun x _ hx => by
              rw [hα_neg_val x hx, zero_smul]).symm
        _ = ∑ x : s, α x • vecMulVec (v x.val) (v x.val) := by
            rw [← Finset.sum_coe_sort s]
            exact Finset.sum_congr rfl fun x _ => by rw [hα_pos_val x]
        _ = 0 := hmat0
    calc gramMatrix v w' = gramMatrix v w - t • gramMatrix v αext := by
          simp only [gramMatrix, w', sub_smul, Finset.sum_sub_distrib, mul_smul,
            ← Finset.smul_sum]
      _ = gramMatrix v w := by rw [hmat_ext, smul_zero, sub_zero]
  · have hsub : (univ.filter fun x => w' x ≠ 0) ⊆ s.erase x₀.val := by
      intro x hx
      have hne : w' x ≠ 0 := (Finset.mem_filter.mp hx).2
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · rintro rfl; apply hne
        simp only [w', hα_pos_val x₀, t, div_mul_cancel₀ _ hαx₀.ne', sub_self]
      · by_contra hxs; apply hne
        have hwx0 : w x = 0 := by
          by_contra h; exact hxs (Finset.mem_filter.mpr ⟨mem_univ x, h⟩)
        simp only [w', hα_neg_val x hxs, hwx0, mul_zero, sub_zero]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem x₀.property] at hcard
    have hspos : 0 < s.card := Finset.card_pos.mpr ⟨x₀.val, x₀.property⟩
    convert (show (univ.filter fun x => w' x ≠ 0).card < s.card by omega)

/-- **Carathéodory support reduction** preserving a Kiefer–Wolfowitz optimal Gram matrix:
for `d = |ι| ≥ 1`, any spanning `v` admits a D-optimal probability weight supported on at most
`d * (d + 1) / 2` points (sharp — one less than naive `d(d+1)/2 + 1` thanks to complementary
slackness on the affine hyperplane `{Y : Sym_d | tr (G⁻¹ Y) = d}`). -/
theorem exists_kieferWolfowitz_card_support_le [Nonempty ι] (v : X → ι → ℝ)
    (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0) :
    ∃ w ∈ designSimplex X, (gramMatrix v w).PosDef ∧
      (∀ x : X, v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) ≤ Fintype.card ι) ∧
      (open Classical in (univ.filter fun x => w x ≠ 0).card) ≤
        Fintype.card ι * (Fintype.card ι + 1) / 2 := by
  classical
  have : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h0 := hv (Pi.single i₀ (1 : ℝ)) fun x => isEmptyElim x
    have h1 : (1 : ℝ) = 0 := by
      simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun h0 i₀
    exact one_ne_zero h1
  obtain ⟨w₀, hw₀, hG₀, hmax₀⟩ := exists_kieferWolfowitz v hv
  have hkw₀ : ∀ x, v x ⬝ᵥ ((gramMatrix v w₀)⁻¹ *ᵥ v x) ≤ Fintype.card ι :=
    ((kieferWolfowitz_tfae v hv hw₀ hG₀).out 1 3).mp hmax₀
  suffices hred : ∀ k : ℕ, ∀ w ∈ designSimplex X,
      gramMatrix v w = gramMatrix v w₀ →
      (univ.filter fun x => w x ≠ 0).card ≤ k →
      ∃ w' ∈ designSimplex X, gramMatrix v w' = gramMatrix v w₀ ∧
        (univ.filter fun x => w' x ≠ 0).card ≤ Fintype.card ι * (Fintype.card ι + 1) / 2 by
    obtain ⟨w', hw', hcov, hcard⟩ := hred _ w₀ hw₀ rfl le_rfl
    exact ⟨w', hw', hcov ▸ hG₀, fun x => hcov ▸ hkw₀ x, by convert hcard⟩
  intro k
  induction k with
  | zero => intro w hw hcov hc; exact ⟨w, hw, hcov, le_trans hc (Nat.zero_le _)⟩
  | succ k ih =>
    intro w hw hcov hc
    by_cases hle : (univ.filter fun x => w x ≠ 0).card ≤
        Fintype.card ι * (Fintype.card ι + 1) / 2
    · exact ⟨w, hw, hcov, hle⟩
    · obtain ⟨w', hw', hcov', hlt⟩ := caratheodory_kw_step v hw (hcov ▸ hG₀)
        (fun x => hcov ▸ hkw₀ x) (lt_of_not_ge hle)
      exact ih w' hw' (hcov'.trans hcov) (by omega)

/-- **Weak duality** between D-optimal experimental design and the minimum-volume enclosing
ellipsoid problem: for any `w ∈ designSimplex X` with `G = gramMatrix v w ≻ 0` and any `M ≻ 0`
with `∀ x, v x ⬝ᵥ M v x ≤ |ι|`, `log det G ≤ - log det M`. -/
theorem kieferWolfowitz_weak_duality (v : X → ι → ℝ) {w : X → ℝ} (hw : w ∈ designSimplex X)
    (hG : (gramMatrix v w).PosDef) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hfeas : ∀ x : X, v x ⬝ᵥ (M *ᵥ v x) ≤ Fintype.card ι) :
    Real.log (gramMatrix v w).det ≤ -Real.log M.det := by
  have h := hM.inv.log_det_sub_log_det_le_trace hG
  rw [nonsing_inv_nonsing_inv _ hM.det_pos.ne'.isUnit, trace_mul_gramMatrix,
    det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv, sub_neg_eq_add] at h
  have hsum : ∑ x, w x * (v x ⬝ᵥ (M *ᵥ v x)) ≤ Fintype.card ι := by
    calc ∑ x, w x * (v x ⬝ᵥ (M *ᵥ v x))
        ≤ ∑ x, w x * (Fintype.card ι : ℝ) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfeas x) (hw.1 x)
      _ = Fintype.card ι := by rw [← Finset.sum_mul, hw.2, one_mul]
  linarith

/-- **Strong duality** for Kiefer–Wolfowitz / John ellipsoid: for any spanning `v`, there exist
`w* ∈ designSimplex X` and `M* ≻ 0` attaining zero duality gap `log det G* = - log det M*`
with `M* = (G*)⁻¹` and `∀ x, v x ⬝ᵥ M* v x ≤ |ι|`. -/
theorem kieferWolfowitz_strong_duality [Nonempty X] (v : X → ι → ℝ)
    (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0) :
    ∃ (w : X → ℝ) (M : Matrix ι ι ℝ),
      w ∈ designSimplex X ∧ (gramMatrix v w).PosDef ∧ M.PosDef ∧
      M = (gramMatrix v w)⁻¹ ∧
      (∀ x : X, v x ⬝ᵥ (M *ᵥ v x) ≤ Fintype.card ι) ∧
      Real.log (gramMatrix v w).det = -Real.log M.det := by
  obtain ⟨w, hw, hG, hmax⟩ := exists_kieferWolfowitz v hv
  refine ⟨w, (gramMatrix v w)⁻¹, hw, hG, hG.inv, rfl,
    ((kieferWolfowitz_tfae v hv hw hG).out 1 3).mp hmax, ?_⟩
  rw [det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv, neg_neg]

/-- **Polar symmetric Löwner–John minimum-volume enclosing ellipsoid** (John, 1948), dual to the
inscribed maximum-volume ellipsoid `Matrix.exists_johnEllipsoid_symm` (`JohnEllipsoid.lean`):
for a spanning finite family `v : X → ι → ℝ` in dimension `d = |ι| ≥ 1`, there exist a unique
positive definite shape matrix `E = d • gramMatrix v w` and Carathéodory-sparse contact weights
`w ∈ designSimplex X` (with `#{x | w x ≠ 0} ≤ d * (d + 1) / 2`) such that:
1. every `v x` lies in `Matrix.ellipsoid E 0`;
2. every `A ≻ 0` enclosing all `v x` satisfies `E.det ≤ A.det` (with equality iff `A = E`),
   and hence `MeasureTheory.volume (ellipsoid E 0) ≤ MeasureTheory.volume (ellipsoid A 0)`;
3. (John `√d` rounding of the polar norm) for every `u : ι → ℝ`,
   `d⁻¹ * (u ⬝ᵥ E *ᵥ u) = ∑ x, w x * (v x ⬝ᵥ u)²` and `∀ x, (v x ⬝ᵥ u)² ≤ u ⬝ᵥ E *ᵥ u`. -/
theorem exists_john_ellipsoid [Nonempty ι] (v : X → ι → ℝ)
    (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0) :
    ∃ (E : Matrix ι ι ℝ) (w : X → ℝ),
      E.PosDef ∧ w ∈ designSimplex X ∧ E = (Fintype.card ι : ℝ) • gramMatrix v w ∧
      (open Classical in (univ.filter fun x => w x ≠ 0).card) ≤
        Fintype.card ι * (Fintype.card ι + 1) / 2 ∧
      (∀ x : X, v x ∈ ellipsoid E 0) ∧
      (∀ A : Matrix ι ι ℝ, A.PosDef → (∀ x : X, v x ∈ ellipsoid A 0) →
        E.det ≤ A.det ∧ (E.det = A.det → A = E) ∧
        MeasureTheory.volume (ellipsoid E 0) ≤ MeasureTheory.volume (ellipsoid A 0)) ∧
      (∀ u : ι → ℝ, (Fintype.card ι : ℝ)⁻¹ * (u ⬝ᵥ (E *ᵥ u)) =
          ∑ x, w x * (v x ⬝ᵥ u) ^ 2 ∧
        ∀ x : X, (v x ⬝ᵥ u) ^ 2 ≤ u ⬝ᵥ (E *ᵥ u)) := by
  obtain ⟨w, hw, hG, hkw, hsupp⟩ := exists_kieferWolfowitz_card_support_le v hv
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  set E : Matrix ι ι ℝ := d • gramMatrix v w
  have hE : E.PosDef := hG.smul hd
  have hEinv : E⁻¹ = d⁻¹ • (gramMatrix v w)⁻¹ :=
    inv_eq_right_inv <| by
      rw [show E = d • gramMatrix v w from rfl, smul_mul_smul_comm, mul_inv_cancel₀ hd.ne',
        one_smul, mul_nonsing_inv _ hG.det_pos.ne'.isUnit]
  have hmem : ∀ x, v x ∈ ellipsoid E 0 := fun x => by
    rw [mem_ellipsoid, sub_zero, hEinv, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact (inv_mul_le_iff₀ hd).mpr (by simpa only [mul_one] using hkw x)
  refine ⟨E, w, hE, hw, rfl, hsupp, hmem, fun A hA hAmem => ?_, fun u => ?_⟩
  · have htr : (A⁻¹ * E).trace ≤ d := by
      rw [show E = d • gramMatrix v w from rfl, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        trace_mul_gramMatrix]
      calc d * ∑ x, w x * (v x ⬝ᵥ (A⁻¹ *ᵥ v x))
          ≤ d * ∑ x, w x * 1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (by simpa only [mem_ellipsoid, sub_zero] using hAmem x)
                (hw.1 x)) hd.le
        _ = d := by simp only [mul_one, hw.2]
    have hlog := hA.log_det_sub_log_det_le_trace hE
    have hdet_le : E.det ≤ A.det :=
      (Real.log_le_log_iff hE.det_pos hA.det_pos).mp (by linarith)
    refine ⟨hdet_le, fun heq => ?_, ?_⟩
    · have hlog0 : 0 ≤ (A⁻¹ * E).trace - d := by rw [heq, sub_self] at hlog; exact hlog
      exact (hA.log_det_sub_log_det_eq_trace_iff hE).mp (by rw [heq, sub_self]; linarith)
    · rw [volume_ellipsoid hE, volume_ellipsoid hA]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hdet_le)) _
  · refine ⟨?_, fun x => ?_⟩
    · rw [show E = d • gramMatrix v w from rfl, smul_mulVec, dotProduct_smul, smul_eq_mul,
        inv_mul_cancel_left₀ hd.ne', dotProduct_gramMatrix_mulVec]
      exact Finset.sum_congr rfl fun _ _ => by rw [dotProduct_comm]
    · have hcs := sq_dotProduct_le_leverageScore_mul hG u x
      have hu : 0 ≤ u ⬝ᵥ (gramMatrix v w *ᵥ u) := by
        simpa only [star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg u
      have hEu : u ⬝ᵥ (E *ᵥ u) = d * (u ⬝ᵥ (gramMatrix v w *ᵥ u)) := by
        rw [show E = d • gramMatrix v w from rfl, smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm (v x) u, hEu]
      exact hcs.trans (mul_le_mul_of_nonneg_right (hkw x) hu)

/-- **Approximate Kiefer–Wolfowitz duality certificate**: if `∀ x, v x ⬝ᵥ G⁻¹ v x ≤ (1 + ε) |ι|`
for `ε ≥ 0`, then every `w' ∈ designSimplex X` satisfies
`(gramMatrix v w').det ≤ (1 + ε) ^ |ι| * G.det`. -/
theorem kieferWolfowitz_approx_duality (v : X → ι → ℝ) {w : X → ℝ}
    (hG : (gramMatrix v w).PosDef) {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ x : X, v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) ≤ (1 + ε) * Fintype.card ι)
    {w' : X → ℝ} (hw' : w' ∈ designSimplex X) :
    (gramMatrix v w').det ≤ (1 + ε) ^ Fintype.card ι * (gramMatrix v w).det := by
  have h1ε : 0 < 1 + ε := by linarith
  by_cases hG' : (gramMatrix v w').PosDef
  · have hM : ((1 + ε) • gramMatrix v w).PosDef := hG.smul h1ε
    have hMinv : ((1 + ε) • gramMatrix v w)⁻¹ = (1 + ε)⁻¹ • (gramMatrix v w)⁻¹ :=
      inv_eq_right_inv <| by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ h1ε.ne', one_smul,
          mul_nonsing_inv _ hG.det_pos.ne'.isUnit]
    have hlog := hM.log_det_sub_log_det_le_trace hG'
    rw [hMinv, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_mul_gramMatrix] at hlog
    have hsum : (1 + ε)⁻¹ * ∑ x, w' x * (v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x)) ≤
        Fintype.card ι := by
      rw [inv_mul_le_iff₀ h1ε]
      calc ∑ x, w' x * (v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x))
          ≤ ∑ x, w' x * ((1 + ε) * Fintype.card ι) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (happrox x) (hw'.1 x)
        _ = (1 + ε) * Fintype.card ι := by rw [← Finset.sum_mul, hw'.2, one_mul]
    have hle := (Real.log_le_log_iff hG'.det_pos hM.det_pos).mp (by linarith)
    rwa [det_smul] at hle
  · have hle0 : (gramMatrix v w').det ≤ 0 := by
      by_contra! hpos
      exact hG' ((gramMatrix_posSemidef v hw'.1).posDef_of_det_pos hpos)
    exact le_trans hle0 (by positivity [hG.det_pos])

/-- **Approximate complementary slackness** in `ℓ₁`: if `∀ x, v x ⬝ᵥ G⁻¹ v x ≤ (1 + ε) |ι|`
for `ε ≥ 0`, then `∑ x, |weightedLeverage v w x - |ι| * w x| ≤ 2 * |ι| * ε`. -/
theorem kieferWolfowitz_approx_compl_slackness (v : X → ι → ℝ) {w : X → ℝ}
    (hw : w ∈ designSimplex X) (hG : (gramMatrix v w).PosDef) {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ x : X, v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) ≤ (1 + ε) * Fintype.card ι) :
    ∑ x, |weightedLeverage v w x - (Fintype.card ι : ℝ) * w x| ≤ 2 * (Fintype.card ι : ℝ) * ε := by
  set d : ℝ := (Fintype.card ι : ℝ)
  have hzero : ∑ x, (weightedLeverage v w x - d * w x) = 0 := by
    rw [Finset.sum_sub_distrib, sum_weightedLeverage_eq_card v hG, ← Finset.mul_sum, hw.2,
      mul_one, sub_self]
  have hpoint : ∀ x, |weightedLeverage v w x - d * w x| ≤
      2 * (d * ε * w x) - (weightedLeverage v w x - d * w x) := fun x => by
    have htop : weightedLeverage v w x - d * w x ≤ d * ε * w x := by
      rw [weightedLeverage, leverageScore]; nlinarith [happrox x, hw.1 x]
    have hnn : 0 ≤ d * ε * w x := by positivity [hw.1 x]
    rcases le_total 0 (weightedLeverage v w x - d * w x) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  calc ∑ x, |weightedLeverage v w x - d * w x|
      ≤ ∑ x, (2 * (d * ε * w x) - (weightedLeverage v w x - d * w x)) :=
        Finset.sum_le_sum fun x _ => hpoint x
    _ = 2 * (d * ε * ∑ x, w x) - ∑ x, (weightedLeverage v w x - d * w x) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 2 * d * ε := by rw [hw.2, mul_one, hzero, sub_zero]; ring

/-- **Weight-free `L²(w)` correlation lower bound for arbitrary-real-weight strict sign
representation** (attaching Kiefer–Wolfowitz leverage bounds to `THR` circuit lower bounds):
if `w ≥ 0`, `G = gramMatrix v w ≻ 0`, every dispersion satisfies `v x ⬝ᵥ G⁻¹ v x ≤ L` (`L > 0`),
`f : X → ℝ` is `±1`-valued (`f x ^ 2 = 1`), and `c : ι → ℝ` strictly sign-represents `f`
(`∀ x, 0 < f x * (v x ⬝ᵥ c)`), then normalizing `c` gives `c' : ι → ℝ` with unit `L²(w)` norm,
uniform bound `|v x ⬝ᵥ c'| ≤ √L`, and correlation `1 / √L ≤ ∑ x, w x * f x * (v x ⬝ᵥ c')`. -/
theorem exists_unit_bounded_corr_of_strictSignRep [Nonempty X] (v : X → ι → ℝ) {w : X → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hG : (gramMatrix v w).PosDef) {L : ℝ} (hL : 0 < L)
    (hlev : ∀ x : X, v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) ≤ L)
    {f : X → ℝ} (hf : ∀ x, f x ^ 2 = 1) {c : ι → ℝ} (hrep : ∀ x, 0 < f x * (v x ⬝ᵥ c)) :
    ∃ c' : ι → ℝ,
      (∑ x, w x * (v x ⬝ᵥ c') ^ 2 = 1) ∧
      (∀ x, |v x ⬝ᵥ c'| ≤ Real.sqrt L) ∧
      (Real.sqrt L)⁻¹ ≤ ∑ x, w x * f x * (v x ⬝ᵥ c') := by
  have hc_ne : c ≠ 0 := by
    rintro rfl
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have := hrep x₀; simp [dotProduct] at this
  set nsq := c ⬝ᵥ (gramMatrix v w *ᵥ c)
  have hnsq_pos : 0 < nsq := by
    simpa only [star_trivial] using hG.dotProduct_mulVec_pos hc_ne
  set r := Real.sqrt nsq
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hnsq_pos
  have hunit : (r⁻¹ • c) ⬝ᵥ (gramMatrix v w *ᵥ (r⁻¹ • c)) = 1 := by
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hrsq : r * r = nsq := Real.mul_self_sqrt hnsq_pos.le
    field_simp; linarith
  have hnorm : ∑ x, w x * (v x ⬝ᵥ (r⁻¹ • c)) ^ 2 = 1 := by
    simpa only [dotProduct_comm (r⁻¹ • c)] using
      (dotProduct_gramMatrix_mulVec v w (r⁻¹ • c)).symm.trans hunit
  have hbound : ∀ x, |v x ⬝ᵥ (r⁻¹ • c)| ≤ Real.sqrt L := fun x => by
    have hcs := sq_dotProduct_le_leverageScore_mul hG (r⁻¹ • c) x
    rw [hunit, mul_one, dotProduct_comm] at hcs
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hcs.trans (hlev x))
  refine ⟨r⁻¹ • c, hnorm, hbound, ?_⟩
  have hsqrtL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  rw [inv_le_iff_one_le_mul₀' hsqrtL, Finset.mul_sum, ← hnorm]
  refine Finset.sum_le_sum fun x _ => ?_
  have hpos : 0 < f x * (v x ⬝ᵥ (r⁻¹ • c)) := by
    rw [dotProduct_smul, smul_eq_mul]; nlinarith [inv_pos.mpr hr_pos, hrep x]
  have habs : f x * (v x ⬝ᵥ (r⁻¹ • c)) = |v x ⬝ᵥ (r⁻¹ • c)| := by
    have hsq : (f x * (v x ⬝ᵥ (r⁻¹ • c))) ^ 2 = |v x ⬝ᵥ (r⁻¹ • c)| ^ 2 := by
      rw [mul_pow, hf x, one_mul, sq_abs]
    nlinarith [abs_nonneg (v x ⬝ᵥ (r⁻¹ • c))]
  calc w x * (v x ⬝ᵥ (r⁻¹ • c)) ^ 2
      = w x * (|v x ⬝ᵥ (r⁻¹ • c)| * |v x ⬝ᵥ (r⁻¹ • c)|) := by rw [← sq, sq_abs]
    _ ≤ w x * (Real.sqrt L * |v x ⬝ᵥ (r⁻¹ • c)|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hbound x) (abs_nonneg _)) (hw x)
    _ = Real.sqrt L * (w x * f x * (v x ⬝ᵥ (r⁻¹ • c))) := by rw [← habs]; ring

/-- Constructive Gordan dual weight `ν x = w x * (1 - f x * (v x ⬝ᵥ G⁻¹ (∑ y, w y f y v y)))`
for a leverage-bounded probability weight `w`. -/
@[expose] noncomputable def gordanDualWeight (v : X → ι → ℝ) (w f : X → ℝ) (x : X) : ℝ :=
  let b : ι → ℝ := ∑ y, (w y * f y) • v y
  let a : ι → ℝ := (gramMatrix v w)⁻¹ *ᵥ b
  w x * (1 - f x * (v x ⬝ᵥ a))

/-- **Constructive Gordan dual certificate** from bounded leverage and small `L²(w)` projection:
if `w ∈ designSimplex X`, `G = gramMatrix v w ≻ 0`, `∀ x, v x ⬝ᵥ G⁻¹ v x ≤ L`, `f x ^ 2 = 1`,
and `L * (b ⬝ᵥ G⁻¹ b) < 1` (for `b = ∑ y, (w y * f y) • v y`), then `ν = gordanDualWeight v w f`
satisfies `ν ≥ 0`, `∑ ν > 0`, `∑ x, (ν x * f x) • v x = 0`, and consequently NO real weight
vector `c : ι → ℝ` strictly sign-represents `f`. -/
theorem gordanDualWeight_cert (v : X → ι → ℝ) {w : X → ℝ} (hw : w ∈ designSimplex X)
    (hG : (gramMatrix v w).PosDef) {L : ℝ}
    (hlev : ∀ x : X, v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) ≤ L)
    {f : X → ℝ} (hf : ∀ x, f x ^ 2 = 1)
    (hproj : L * ((∑ y, (w y * f y) • v y) ⬝ᵥ
      ((gramMatrix v w)⁻¹ *ᵥ ∑ y, (w y * f y) • v y)) < 1) :
    let ν := gordanDualWeight v w f
    (∀ x, 0 ≤ ν x) ∧ (0 < ∑ x, ν x) ∧ (∑ x, (ν x * f x) • v x = 0) ∧
      ¬ ∃ c : ι → ℝ, ∀ x, 0 < f x * (v x ⬝ᵥ c) := by
  set b : ι → ℝ := ∑ y, (w y * f y) • v y
  set a : ι → ℝ := (gramMatrix v w)⁻¹ *ᵥ b
  set p := b ⬝ᵥ a
  have hp_nn : 0 ≤ p := by
    simpa only [star_trivial, p, a] using hG.inv.posSemidef.dotProduct_mulVec_nonneg b
  have hGa : gramMatrix v w *ᵥ a = b := by
    rw [show a = (gramMatrix v w)⁻¹ *ᵥ b from rfl, mulVec_mulVec,
      mul_nonsing_inv _ hG.det_pos.ne'.isUnit, one_mulVec]
  have hpos_fac : ∀ x, 0 < 1 - f x * (v x ⬝ᵥ a) := fun x => by
    have hcs := sq_dotProduct_le_leverageScore_mul hG a x
    have haGa : a ⬝ᵥ (gramMatrix v w *ᵥ a) = p := by rw [hGa, dotProduct_comm]
    rw [haGa, dotProduct_comm] at hcs
    have hsq : (f x * (v x ⬝ᵥ a)) ^ 2 < 1 := by
      rw [mul_pow, hf x, one_mul]
      exact lt_of_le_of_lt hcs (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hlev x) hp_nn) hproj)
    nlinarith [sq_nonneg (1 - f x * (v x ⬝ᵥ a))]
  have hν_nn : ∀ x, 0 ≤ gordanDualWeight v w f x := fun x =>
    mul_nonneg (hw.1 x) (hpos_fac x).le
  have hν_sum : 0 < ∑ x, gordanDualWeight v w f x := by
    have hex : ∃ x₀, 0 < w x₀ := by
      by_contra! h; linarith [Finset.sum_nonpos (s := univ) fun x _ => h x, hw.2]
    obtain ⟨x₀, hx₀⟩ := hex
    exact Finset.sum_pos' (fun x _ => hν_nn x) ⟨x₀, mem_univ x₀, mul_pos hx₀ (hpos_fac x₀)⟩
  have hν_orth : ∑ x, (gordanDualWeight v w f x * f x) • v x = 0 := by
    have hterm : ∀ x, (gordanDualWeight v w f x * f x) • v x =
        (w x * f x) • v x - (w x * (v x ⬝ᵥ a)) • v x := fun x => by
      dsimp only [gordanDualWeight]
      rw [← sub_smul]; congr 1
      have := hf x; linear_combination -w x * (v x ⬝ᵥ a) * this
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hsecond : ∑ x, (w x * (v x ⬝ᵥ a)) • v x = gramMatrix v w *ᵥ a := by
      rw [gramMatrix, sum_mulVec]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
    rw [hsecond, hGa, sub_self]
  refine ⟨hν_nn, hν_sum, hν_orth, fun ⟨c, hc⟩ => ?_⟩
  have h0 : ∑ x, gordanDualWeight v w f x * (f x * (v x ⬝ᵥ c)) = 0 := by
    have := congrArg (· ⬝ᵥ c) hν_orth
    rw [zero_dotProduct, sum_dotProduct] at this
    rw [← this]
    refine Finset.sum_congr rfl fun x _ => by rw [smul_dotProduct, smul_eq_mul, mul_assoc]
  have hpos_ex : ∃ x₀, 0 < gordanDualWeight v w f x₀ := by
    by_contra! h; linarith [Finset.sum_nonpos (s := univ) fun x _ => h x]
  obtain ⟨x₀, hx₀⟩ := hpos_ex
  have hpos : 0 < ∑ x, gordanDualWeight v w f x * (f x * (v x ⬝ᵥ c)) :=
    Finset.sum_pos' (fun x _ => mul_nonneg (hν_nn x) (hc x).le)
      ⟨x₀, mem_univ x₀, mul_pos hx₀ (hc x₀)⟩
  linarith

end KieferWolfowitz

end Matrix
