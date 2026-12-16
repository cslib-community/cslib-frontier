/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Matrix/Takagi.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Polar
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Autonne–Takagi factorization of complex symmetric matrices

A complex symmetric matrix `A : Matrix n n ℂ` (`A.IsSymm`, i.e., `Aᵀ = A`) admits a unitary
congruence diagonalization `A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᵀ` with
`U ∈ Matrix.unitaryGroup n ℂ` and nonnegative real Takagi values `d : n → ℝ`
(`Matrix.IsSymm.exists_takagi`, [Autonne1915; Takagi1924; Takagi1925; HornJohnson2013]).

## Main results

* `Matrix.IsSymm.exists_takagi`: every complex symmetric matrix factors as `U * diagonal d * Uᵀ`
  with `U ∈ unitaryGroup n ℂ` and `∀ i, 0 ≤ d i`.
* `Matrix.IsSymm.takagi_conjTranspose_mul_self`, `Matrix.IsSymm.takagi_mul_conjTranspose_self`,
  `Matrix.IsSymm.takagi_charpoly_conjTranspose_mul_self`,
  `Matrix.IsSymm.takagi_singularValues_eq`: `Aᴴ * A` and `A * Aᴴ` are unitarily diagonalized
  with diagonal `d ^ 2`, and the singular values of `A` agree as a multiset with `d`.
* `Matrix.IsSymm.takagi_sum_sq_eq_frobenius`,
  `Matrix.IsSymm.takagi_re_trace_conjTranspose_mul_self`,
  `Matrix.IsSymm.takagi_traceNorm_eq_sum`: the Frobenius norm squared and `re (Aᴴ * A).trace`
  equal `∑ i, d i ^ 2`, and `A.traceNorm` equals `∑ i, d i`.
* `Matrix.IsSymm.takagi_det`, `Matrix.IsSymm.takagi_norm_det`,
  `Matrix.IsSymm.takagi_norm_det_sq_le_frobenius`, `Matrix.IsSymm.takagi_rank`:
  `A.det = U.det ^ 2 * ∏ i, (d i : ℂ)`, `‖A.det‖ = ∏ i, d i`, the Hadamard–Frobenius determinant
  bound, and `A.rank = (Finset.univ.filter fun i => 0 < d i).card`.
* `Matrix.IsSymm.takagi_dotProduct_mulVec_eq`, `Matrix.IsSymm.takagi_norm_dotProduct_mulVec_le`,
  `Matrix.IsSymm.takagi_norm_trace_le`, `Matrix.IsSymm.takagi_traceNorm_mul_conjTranspose_mul`,
  `Matrix.IsSymm.takagi_sum_cube_sq_le_frobenius`: canonical diagonal quadratic form reduction,
  quadratic-form and trace bounds, Schatten-3 trace-norm identity
  `(A * Aᴴ * A).traceNorm = ∑ i, d i ^ 3`, and Frobenius bound
  `(∑ i, d i ^ 3) ^ 2 ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) ^ 3`.

## References

* [L. Autonne, *Sur les matrices hypohermitiennes et sur les matrices unitaires*][Autonne1915]
* [T. Takagi, *On an Algebraic Problem Related to an Analytic Theorem of Carathéodory and Fejér
  and on an Allied Theorem of Landau*][Takagi1924]
* [T. Takagi, *Remarks on an Algebraic Problem*][Takagi1925]
* [R. A. Horn and C. R. Johnson, *Matrix Analysis*][HornJohnson2013]
-/

public section

open Finset
open scoped MatrixOrder ComplexOrder

namespace Matrix

section Helpers

private theorem transpose_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) : Uᵀ ∈ unitaryGroup n ℂ :=
  Matrix.transpose_mem_unitaryGroup_iff.mpr hU

private theorem map_star_eq_star_transpose {n : Type*} (U : Matrix n n ℂ) :
    U.map star = star (Uᵀ) := by
  ext i j
  rfl

private theorem map_star_mul_transpose_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    U.map star * Uᵀ = 1 := by
  rw [map_star_eq_star_transpose]
  exact (mem_unitaryGroup_iff').mp (transpose_mem_unitaryGroup hU)

private theorem transpose_mul_map_star_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    Uᵀ * U.map star = 1 := by
  rw [map_star_eq_star_transpose]
  exact (mem_unitaryGroup_iff).mp (transpose_mem_unitaryGroup hU)

private theorem unitaryGroup_norm_det {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) : ‖U.det‖ = 1 := by
  have h : star U.det * U.det = 1 := by
    have hU' : Uᴴ * U = 1 := by
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hU', Matrix.det_one]
  have hsq : ‖U.det‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hc : ((Complex.normSq U.det : ℝ) : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self]
      simpa [Complex.star_def] using h
    exact_mod_cast hc
  nlinarith [norm_nonneg U.det]

private theorem exists_takagi_vector {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hA : A.IsSymm) :
    ∃ (u : Fin (m + 1) → ℂ) (d₀ : ℝ),
      0 ≤ d₀ ∧ (∑ i, star (u i) * u i = 1) ∧ A *ᵥ star u = (d₀ : ℂ) • u := by
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := A.map Complex.re
  let C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := A.map Complex.im
  let M : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℝ :=
    fromBlocks B C C (-B)
  have hM : M.IsHermitian := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [M, B, C, conjTranspose_apply, hA.apply]
  let k₀ : Fin (m + 1) ⊕ Fin (m + 1) := Sum.inl 0
  let μ : ℝ := hM.eigenvalues k₀
  let w : Fin (m + 1) ⊕ Fin (m + 1) → ℝ := ⇑(hM.eigenvectorBasis k₀)
  have hwMul : M *ᵥ w = μ • w := hM.mulVec_eigenvectorBasis k₀
  have hwNorm : ∑ a, w a * w a = 1 := by
    have h1 := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal k₀ k₀
    simp only [↓reduceIte, PiLp.inner_apply, RCLike.inner_apply] at h1
    simpa [w, pow_two] using h1
  let x : Fin (m + 1) → ℝ := fun i => w (Sum.inl i)
  let y : Fin (m + 1) → ℝ := fun i => w (Sum.inr i)
  have hxyNorm : ∑ i, (x i * x i + y i * y i) = 1 := by
    simpa [Finset.sum_add_distrib, Fintype.sum_sum_type, x, y] using hwNorm
  have hInl : ∀ i, ∑ j, (B i j * x j + C i j * y j) = μ * x i := fun i => by
    have hi := congrFun hwMul (Sum.inl i)
    simpa [M, mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_add_distrib, x, y] using hi
  have hInr : ∀ i, ∑ j, (C i j * x j - B i j * y j) = μ * y i := fun i => by
    have hi := congrFun hwMul (Sum.inr i)
    simpa [M, mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_add_distrib, sub_eq_add_neg,
      neg_mul, x, y] using hi
  let u₀ : Fin (m + 1) → ℂ := fun i => ⟨x i, y i⟩
  have hu₀ : ∑ i, star (u₀ i) * u₀ i = 1 := by
    have hterm : ∀ i, star (u₀ i) * u₀ i = ((x i * x i + y i * y i : ℝ) : ℂ) := fun i => by
      apply Complex.ext <;> simp [u₀]
      ring
    simp_rw [hterm, ← Complex.ofReal_sum, hxyNorm, Complex.ofReal_one]
  have hAu₀ : A *ᵥ star u₀ = (μ : ℂ) • u₀ := by
    ext i
    apply Complex.ext
    · simp only [mulVec, dotProduct, Pi.star_apply, Pi.smul_apply, Complex.re_sum,
        Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, smul_eq_mul, zero_mul, sub_zero, u₀]
      simpa [B, C, sub_neg_eq_add] using hInl i
    · simp only [mulVec, dotProduct, Pi.star_apply, Pi.smul_apply, Complex.im_sum,
        Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, smul_eq_mul, zero_mul, add_zero, u₀]
      simpa [B, C, sub_eq_add_neg, add_comm, mul_neg] using hInr i
  rcases le_or_gt 0 μ with hμ | hμ
  · exact ⟨u₀, μ, hμ, hu₀, hAu₀⟩
  · refine ⟨Complex.I • u₀, -μ, neg_nonneg.mpr hμ.le, ?_, ?_⟩
    · have h1 : ∀ z : ℂ, star (Complex.I * z) * (Complex.I * z) = star z * z := fun z => by
        rw [star_mul', Complex.star_def, Complex.conj_I]
        calc
          -Complex.I * star z * (Complex.I * z) = -(Complex.I * Complex.I) * (star z * z) := by
            ring
          _ = star z * z := by rw [Complex.I_mul_I]; ring
      simp_rw [Pi.smul_apply, smul_eq_mul, h1, hu₀]
    · have hstar : star (Complex.I • u₀) = (-Complex.I) • star u₀ := by
        ext i; simp
      rw [hstar, mulVec_smul, hAu₀, smul_smul, smul_smul, Complex.ofReal_neg]
      congr 1; ring

private theorem exists_unitary_with_first_col {m : ℕ} (u : Fin (m + 1) → ℂ)
    (hu : ∑ i, star (u i) * u i = 1) :
    ∃ V ∈ unitaryGroup (Fin (m + 1)) ℂ, ∀ k, V k 0 = u k := by
  classical
  let v₀ : Matrix (Fin (m + 1)) (Fin 1) ℂ := Matrix.of fun i _ => u i
  have hv₀ : v₀ᴴ * v₀ = 1 := by
    ext a b
    fin_cases a
    fin_cases b
    simpa [Matrix.mul_apply, v₀] using hu
  obtain ⟨V, hV, hVcol⟩ := Matrix.exists_unitary_extension v₀ hv₀
    (j := fun _ : Fin 1 => (0 : Fin (m + 1))) (fun a b _ => Subsingleton.elim a b)
  exact ⟨V, hV, fun k => hVcol k 0⟩

private def blockDiag1 {m : ℕ} (a : ℂ) (M : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun i j =>
    Fin.cases (if j = 0 then a else 0) (fun i' => Fin.cases 0 (fun j' => M i' j') j) i

@[simp]
private theorem blockDiag1_one_one {m : ℕ} :
    blockDiag1 (m := m) 1 1 = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j' => ?_) j) i
  · refine Fin.cases ?_ (fun j' => ?_) j <;>
      simp [blockDiag1, Matrix.one_apply, (Fin.succ_ne_zero _).symm]
  · simp [blockDiag1, Matrix.one_apply]
  · simp [blockDiag1, Matrix.one_apply, Fin.succ_inj]

private theorem blockDiag1_conjTranspose {m : ℕ} (a : ℂ) (M : Matrix (Fin m) (Fin m) ℂ) :
    (blockDiag1 a M)ᴴ = blockDiag1 (star a) Mᴴ := by
  ext i j
  refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j' => ?_) j) i
  · refine Fin.cases ?_ (fun j' => ?_) j <;> simp [blockDiag1, Matrix.conjTranspose_apply]
  · simp [blockDiag1, Matrix.conjTranspose_apply]
  · simp [blockDiag1, Matrix.conjTranspose_apply]

private theorem blockDiag1_transpose {m : ℕ} (a : ℂ) (M : Matrix (Fin m) (Fin m) ℂ) :
    (blockDiag1 a M)ᵀ = blockDiag1 a Mᵀ := by
  ext i j
  refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j' => ?_) j) i
  · refine Fin.cases ?_ (fun j' => ?_) j <;> simp [blockDiag1]
  · simp [blockDiag1]
  · simp [blockDiag1]

private theorem blockDiag1_mul {m : ℕ} (a b : ℂ) (M N : Matrix (Fin m) (Fin m) ℂ) :
    blockDiag1 a M * blockDiag1 b N = blockDiag1 (a * b) (M * N) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j' => ?_) j) i
  · refine Fin.cases ?_ (fun j' => ?_) j <;> simp [blockDiag1]
  · simp [blockDiag1]
  · simp [blockDiag1, Matrix.mul_apply]

private theorem blockDiag1_diagonal {m : ℕ} (a : ℂ) (d : Fin m → ℂ) :
    blockDiag1 a (diagonal d) = diagonal (Fin.cons a d) := by
  ext i j
  refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j' => ?_) j) i
  · refine Fin.cases ?_ (fun j' => ?_) j <;>
      simp [blockDiag1, diagonal_apply, (Fin.succ_ne_zero _).symm]
  · simp [blockDiag1, diagonal_apply]
  · simp [blockDiag1, diagonal_apply, Fin.succ_inj]

private theorem blockDiag1_mem_unitaryGroup {m : ℕ} {W : Matrix (Fin m) (Fin m) ℂ}
    (hW : W ∈ unitaryGroup (Fin m) ℂ) :
    blockDiag1 1 W ∈ unitaryGroup (Fin (m + 1)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, blockDiag1_conjTranspose, blockDiag1_mul,
    star_one, one_mul, show W * Wᴴ = 1 from (mem_unitaryGroup_iff).mp hW, blockDiag1_one_one]

private theorem takagi_fin_step {m : ℕ}
    (ih : ∀ (A : Matrix (Fin m) (Fin m) ℂ), A.IsSymm →
      ∃ (U : Matrix (Fin m) (Fin m) ℂ) (d : Fin m → ℝ),
        U ∈ unitaryGroup (Fin m) ℂ ∧ (∀ i, 0 ≤ d i) ∧
        A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hA : A.IsSymm) :
    ∃ (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (d : Fin (m + 1) → ℝ),
      U ∈ unitaryGroup (Fin (m + 1)) ℂ ∧ (∀ i, 0 ≤ d i) ∧
      A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ := by
  obtain ⟨u, d₀, hd₀, hu, hAu⟩ := exists_takagi_vector A hA
  obtain ⟨V, hV, hVcol⟩ := exists_unitary_with_first_col u hu
  let A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Vᴴ * A * V.map star
  have hA'symm : A'.IsSymm := by
    have h1 : (V.map star)ᵀ = Vᴴ := by ext i j; rfl
    have h2 : (Vᴴ)ᵀ = V.map star := by ext i j; rfl
    rw [IsSymm, transpose_mul, transpose_mul, hA.eq, h1, h2]
    exact (Matrix.mul_assoc _ _ _).symm
  have hA'col0 : ∀ i, A' i 0 = if i = 0 then (d₀ : ℂ) else 0 := by
    have hVHu : Vᴴ *ᵥ u = Pi.single 0 1 := by
      have hVu : u = V *ᵥ Pi.single 0 1 := by
        ext k
        simp [hVcol k]
      have hV' : Vᴴ * V = 1 := by
        simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hV
      rw [hVu, mulVec_mulVec, hV', one_mulVec]
    have hcol : A' *ᵥ Pi.single 0 1 = (d₀ : ℂ) • Pi.single 0 1 := by
      have hmap : V.map star *ᵥ Pi.single 0 1 = star u := by
        ext k
        simp [hVcol k]
      dsimp only [A']
      rw [← mulVec_mulVec, ← mulVec_mulVec, hmap, hAu, mulVec_smul, hVHu]
    intro i
    have hi := congrFun hcol i
    simpa [Pi.single_apply, eq_comm] using hi
  let A₁ : Matrix (Fin m) (Fin m) ℂ := fun i j => A' i.succ j.succ
  have hA₁symm : A₁.IsSymm := by
    ext i j
    exact hA'symm.apply i.succ j.succ
  obtain ⟨U₁, d₁, hU₁, hd₁, hA₁eq⟩ := ih A₁ hA₁symm
  have hA'eq : A' = blockDiag1 (d₀ : ℂ) A₁ := by
    ext i j
    refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j' => ?_) j) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simpa [blockDiag1] using hA'col0 0
      · rw [hA'symm.apply j'.succ 0, hA'col0 j'.succ]
        simp [blockDiag1]
    · simpa [blockDiag1] using hA'col0 i'.succ
    · rfl
  let d' : Fin (m + 1) → ℝ := Fin.cons d₀ d₁
  refine ⟨V * blockDiag1 1 U₁, d',
    (unitaryGroup (Fin (m + 1)) ℂ).mul_mem hV (blockDiag1_mem_unitaryGroup hU₁),
    Fin.cases hd₀ hd₁, ?_⟩
  have hcons : (fun i => (d' i : ℂ)) = Fin.cons (d₀ : ℂ) (fun i => (d₁ i : ℂ)) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [hcons, ← blockDiag1_diagonal, transpose_mul, blockDiag1_transpose]
  have hVV : V * Vᴴ = 1 := by simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hV
  calc
    A = (V * Vᴴ) * A * (V.map star * Vᵀ) := by
      rw [hVV, map_star_mul_transpose_of_unitary hV, Matrix.one_mul, Matrix.mul_one]
    _ = V * A' * Vᵀ := by simp only [A', Matrix.mul_assoc]
    _ = V * (blockDiag1 1 U₁ * blockDiag1 (d₀ : ℂ) (diagonal fun i => (d₁ i : ℂ)) *
          blockDiag1 1 U₁ᵀ) * Vᵀ := by
      rw [hA'eq, blockDiag1_mul, blockDiag1_mul, mul_one, one_mul, ← hA₁eq]
    _ = V * blockDiag1 1 U₁ * blockDiag1 (d₀ : ℂ) (diagonal fun i => (d₁ i : ℂ)) *
          (blockDiag1 1 U₁ᵀ * Vᵀ) := by simp only [Matrix.mul_assoc]

private theorem exists_takagi_fin :
    ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℂ), A.IsSymm →
      ∃ (U : Matrix (Fin m) (Fin m) ℂ) (d : Fin m → ℝ),
        U ∈ unitaryGroup (Fin m) ℂ ∧ (∀ i, 0 ≤ d i) ∧
        A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ
  | 0, _, _ => ⟨1, 0, (unitaryGroup (Fin 0) ℂ).one_mem, fun i => Fin.elim0 i,
      by ext i; exact Fin.elim0 i⟩
  | m + 1, A, hA => takagi_fin_step (exists_takagi_fin m) A hA

end Helpers

section MainTheorems

/-- **Autonne–Takagi factorization**: every complex symmetric matrix `A : Matrix n n ℂ`
(`Aᵀ = A`) factors as `U * diagonal (fun i => (d i : ℂ)) * Uᵀ` for some unitary matrix `U`
and nonnegative real vector `d` ([Autonne1915; Takagi1924; Takagi1925; HornJohnson2013]). -/
theorem IsSymm.exists_takagi {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsSymm) :
    ∃ (U : Matrix n n ℂ) (d : n → ℝ),
      U ∈ unitaryGroup n ℂ ∧ (∀ i, 0 ≤ d i) ∧
      A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let A₀ : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := A.reindex e e
  have hA₀ : A₀.IsSymm := by
    rw [IsSymm]
    ext i j
    dsimp [A₀]
    exact hA.apply (e.symm i) (e.symm j)
  obtain ⟨U₀, d₀, hU₀, hd₀, hEq₀⟩ := exists_takagi_fin (Fintype.card n) A₀ hA₀
  let U : Matrix n n ℂ := U₀.reindex e.symm e.symm
  let d : n → ℝ := fun i => d₀ (e i)
  refine ⟨U, d, ?_, fun i => hd₀ (e i), ?_⟩
  · rw [mem_unitaryGroup_iff]
    ext i j
    have hij := congrFun (congrFun ((mem_unitaryGroup_iff).mp hU₀) (e i)) (e j)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hij
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, U, reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm]
    rw [Fintype.sum_equiv e (fun x => U₀ (e i) (e x) * star (U₀ (e j) (e x)))
      (fun k => U₀ (e i) k * star (U₀ (e j) k)) (fun _ => rfl)]
    simpa [Equiv.apply_eq_iff_eq] using hij
  · ext i j
    have hij := congrFun (congrFun hEq₀ (e i)) (e j)
    simp only [Matrix.mul_apply, diagonal_apply, A₀, reindex_apply, Matrix.submatrix_apply] at hij
    simp only [Matrix.mul_apply, diagonal_apply, U, d, reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm]
    rw [Fintype.sum_equiv e _ (fun k => (∑ x, U₀ (e i) x * if x = k then (d₀ x : ℂ) else 0) *
      U₀ (e j) k) fun x => by
      congr 1
      exact Fintype.sum_equiv e _ (fun k' => U₀ (e i) k' * if k' = e x then (d₀ k' : ℂ) else 0)
        fun k' => by simp]
    simpa [Matrix.transpose_apply] using hij

end MainTheorems

section Corollaries

variable {n : Type*} [Fintype n] [DecidableEq n] {A U : Matrix n n ℂ} {d : n → ℝ}

private theorem diagonal_real_conjTranspose {n : Type*} [DecidableEq n] (d : n → ℝ) :
    (diagonal fun i => (d i : ℂ))ᴴ = diagonal fun i => (d i : ℂ) := by
  ext i j
  by_cases hij : j = i <;> simp [hij, Ne.symm]

private theorem diagonal_real_sq {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    diagonal (fun i => (d i : ℂ)) * diagonal (fun i => (d i : ℂ)) =
      diagonal fun i => ((d i ^ 2 : ℝ) : ℂ) := by
  ext i j
  by_cases hij : i = j <;> simp [hij, pow_two]

/-- Gram matrix `Aᴴ * A` under an Autonne–Takagi factorization:
`Aᴴ * A = (U.map star) * diagonal (d ^ 2) * Uᵀ`. -/
theorem IsSymm.takagi_conjTranspose_mul_self (hU : U ∈ unitaryGroup n ℂ)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    Aᴴ * A = (U.map star) * diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Uᵀ := by
  set D : Matrix n n ℂ := diagonal fun i => (d i : ℂ)
  have hUT : (Uᵀ)ᴴ = U.map star := rfl
  have hU' : Uᴴ * U = 1 := by simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU
  rw [hEq, conjTranspose_mul, conjTranspose_mul, diagonal_real_conjTranspose d, hUT]
  calc
    U.map star * (D * Uᴴ) * (U * D * Uᵀ)
      = U.map star * D * (Uᴴ * U) * D * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U.map star * (D * D) * Uᵀ := by
      rw [hU', Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = U.map star * diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Uᵀ := by rw [diagonal_real_sq d]

/-- Left Gram matrix `A * Aᴴ` under an Autonne–Takagi factorization:
`A * Aᴴ = U * diagonal (d ^ 2) * Uᴴ`. -/
theorem IsSymm.takagi_mul_conjTranspose_self (hU : U ∈ unitaryGroup n ℂ)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    A * Aᴴ = U * diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
  set D : Matrix n n ℂ := diagonal fun i => (d i : ℂ)
  have hUT : (Uᵀ)ᴴ = U.map star := rfl
  rw [hEq, conjTranspose_mul, conjTranspose_mul, diagonal_real_conjTranspose d, hUT]
  calc
    U * D * Uᵀ * (U.map star * (D * Uᴴ))
      = U * D * (Uᵀ * U.map star) * D * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (D * D) * Uᴴ := by
      rw [transpose_mul_map_star_of_unitary hU, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Uᴴ := by rw [diagonal_real_sq d]

/-- Characteristic polynomial of `Aᴴ * A` in terms of the Takagi values `d`. -/
theorem IsSymm.takagi_charpoly_conjTranspose_mul_self (hU : U ∈ unitaryGroup n ℂ)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    (Aᴴ * A).charpoly = ∏ i : n, (Polynomial.X - Polynomial.C ((d i ^ 2 : ℝ) : ℂ)) := by
  rw [IsSymm.takagi_conjTranspose_mul_self hU hEq, Matrix.mul_assoc (U.map star),
    Matrix.charpoly_mul_comm, Matrix.mul_assoc, transpose_mul_map_star_of_unitary hU,
    Matrix.mul_one, Matrix.charpoly_diagonal]

/-- **Singular values equal Takagi values**: the square roots of the eigenvalues of `Aᴴ * A`
agree as a multiset with the nonnegative Takagi values `d` ([HornJohnson2013]). -/
theorem IsSymm.takagi_singularValues_eq (hU : U ∈ unitaryGroup n ℂ) (hd : ∀ i, 0 ≤ d i)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    Multiset.map (fun i => Real.sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues i))
        Finset.univ.val =
      Multiset.map d Finset.univ.val := by
  let hAA := isHermitian_conjTranspose_mul_self A
  have hroots :
      Multiset.map (fun i => ((hAA.eigenvalues i : ℝ) : ℂ)) Finset.univ.val =
        Multiset.map (fun i => ((d i ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    have h1 := hAA.roots_charpoly_eq_eigenvalues
    have h2 : (Aᴴ * A).charpoly.roots =
        Multiset.map (fun i => ((d i ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
      rw [IsSymm.takagi_charpoly_conjTranspose_mul_self hU hEq, Polynomial.roots_prod]
      · simp only [Polynomial.roots_X_sub_C]
        ext x
        simp [Multiset.bind_singleton]
      · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
    simpa [hAA, Function.comp_def] using h1.symm.trans h2
  have hsq :
      Multiset.map (fun i => hAA.eigenvalues i) Finset.univ.val =
        Multiset.map (fun i => d i ^ 2) Finset.univ.val := by
    have := congrArg (Multiset.map Complex.re) hroots
    simpa only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] using this
  have hsqrt := congrArg (Multiset.map Real.sqrt) hsq
  simp only [Multiset.map_map, Function.comp_def] at hsqrt
  refine hsqrt.trans (Multiset.map_congr rfl fun i _ => ?_)
  exact Real.sqrt_sq (hd i)

/-- Sum of squared Takagi values equals `re (Aᴴ * A).trace`. -/
theorem IsSymm.takagi_re_trace_conjTranspose_mul_self (hU : U ∈ unitaryGroup n ℂ)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    (Aᴴ * A).trace.re = ∑ i, d i ^ 2 := by
  have htr : (Aᴴ * A).trace = (diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ))).trace := by
    rw [IsSymm.takagi_conjTranspose_mul_self hU hEq, Matrix.mul_assoc (U.map star),
      Matrix.trace_mul_comm, Matrix.mul_assoc, transpose_mul_map_star_of_unitary hU,
      Matrix.mul_one]
  rw [htr, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]

/-- Frobenius norm squared of a complex symmetric matrix equals `∑ i, d i ^ 2`. -/
theorem IsSymm.takagi_sum_sq_eq_frobenius (hU : U ∈ unitaryGroup n ℂ)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    ∑ i, d i ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [← IsSymm.takagi_re_trace_conjTranspose_mul_self hU hEq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Trace norm (nuclear norm) of a complex symmetric matrix equals `∑ i, d i`. -/
theorem IsSymm.takagi_traceNorm_eq_sum (hU : U ∈ unitaryGroup n ℂ) (hd : ∀ i, 0 ≤ d i)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    A.traceNorm = ∑ i, d i := by
  let D : Matrix n n ℂ := diagonal (fun i => (d i : ℂ))
  let H : Matrix n n ℂ := (U.map star) * D * Uᵀ
  have hH : H.PosSemidef := by
    have hD : D.PosSemidef := posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr (hd i)
    have hHconj : (U.map star)ᴴ = Uᵀ := by ext i j; simp
    have hH' : H = U.map star * D * (U.map star)ᴴ := by simp only [H, hHconj]
    rw [hH']
    exact hD.mul_mul_conjTranspose_same (U.map star)
  have hHH : H * H = Aᴴ * A := by
    rw [IsSymm.takagi_conjTranspose_mul_self hU hEq]
    calc
      ((U.map star) * D * Uᵀ) * ((U.map star) * D * Uᵀ)
        = (U.map star) * D * (Uᵀ * U.map star) * D * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = (U.map star) * (D * D) * Uᵀ := by
        rw [transpose_mul_map_star_of_unitary hU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = (U.map star) * diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Uᵀ := by
        rw [diagonal_real_sq d]
  rw [traceNorm, ← hHH, CFC.sqrt_mul_self _ hH.nonneg]
  have htr : H.trace = D.trace := by
    have hHassoc : H = U.map star * (D * Uᵀ) := Matrix.mul_assoc _ _ _
    rw [hHassoc, Matrix.trace_mul_comm, Matrix.mul_assoc, transpose_mul_map_star_of_unitary hU,
      Matrix.mul_one]
  rw [htr, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]

/-- Complex determinant under Autonne–Takagi factorization: `A.det = U.det ^ 2 * ∏ i, (d i : ℂ)`. -/
theorem IsSymm.takagi_det (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    A.det = U.det ^ 2 * ∏ i, (d i : ℂ) := by
  rw [hEq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
  ring

/-- Determinant modulus equals the product of Takagi values: `‖A.det‖ = ∏ i, d i`. -/
theorem IsSymm.takagi_norm_det (hU : U ∈ unitaryGroup n ℂ) (hd : ∀ i, 0 ≤ d i)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    ‖A.det‖ = ∏ i, d i := by
  rw [IsSymm.takagi_det hEq, norm_mul, norm_pow, unitaryGroup_norm_det hU, one_pow, one_mul,
    Complex.norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (hd i)]

/-- Hadamard–AM–GM determinant bound from Frobenius norm for nonempty `n`:
`‖A.det‖ ^ 2 ≤ ((∑ i, ∑ j, ‖A i j‖ ^ 2) / Fintype.card n) ^ Fintype.card n`. -/
theorem IsSymm.takagi_norm_det_sq_le_frobenius [Nonempty n] (hA : A.IsSymm) :
    ‖A.det‖ ^ 2 ≤ ((∑ i, ∑ j, ‖A i j‖ ^ 2) / Fintype.card n) ^ Fintype.card n := by
  obtain ⟨U, d, hU, hd, hEq⟩ := hA.exists_takagi
  let N : ℕ := Fintype.card n
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have hAMGM := Real.geom_mean_le_arith_mean Finset.univ (fun _ => (1 : ℝ)) (fun i => d i ^ 2)
    (fun _ _ => zero_le_one) (by simpa using hNpos) (fun _ _ => sq_nonneg _)
  have hGM : ∏ i : n, (d i ^ 2) ^ (1 : ℝ) = ‖A.det‖ ^ 2 := by
    simp only [Real.rpow_one, Finset.prod_pow]
    rw [IsSymm.takagi_norm_det hU hd hEq]
  have hAM : ∑ i : n, 1 * d i ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    simp_rw [one_mul, IsSymm.takagi_sum_sq_eq_frobenius hU hEq]
  rw [hGM, hAM] at hAMGM
  have hpow := pow_le_pow_left₀ (by positivity) hAMGM N
  have hcard : (∑ _i : n, (1 : ℝ)) = N := by simp [N]
  rw [hcard] at hpow
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hNpos.ne',
    Real.rpow_one] at hpow

/-- Rank of a complex symmetric matrix equals the number of positive Takagi values. -/
theorem IsSymm.takagi_rank (hU : U ∈ unitaryGroup n ℂ) (hd : ∀ i, 0 ≤ d i)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    A.rank = (Finset.univ.filter fun i => 0 < d i).card := by
  have hdetU : IsUnit U.det := isUnit_iff_ne_zero.mpr (by
    intro h
    have := unitaryGroup_norm_det hU
    simp [h] at this)
  have hdetUT : IsUnit (Uᵀ).det := by rwa [Matrix.det_transpose]
  rw [hEq, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdetUT,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdetU, Matrix.rank_diagonal, Fintype.card_subtype]
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  rw [ne_eq, Complex.ofReal_eq_zero, ← ne_eq]
  exact ⟨fun hne => lt_of_le_of_ne' (hd i) hne, fun hpos => hpos.ne'⟩

/-- Canonical diagonalization of the complex symmetric quadratic form `x ⬝ᵥ (A *ᵥ x)`. -/
theorem IsSymm.takagi_dotProduct_mulVec_eq
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) (x : n → ℂ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ i, (d i : ℂ) * ((Uᵀ *ᵥ x) i) ^ 2 := by
  rw [hEq, Matrix.mul_assoc U, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    ← mulVec_mulVec, dotProduct]
  simp only [mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Operator bound on the complex symmetric quadratic form in terms of Takagi values. -/
theorem IsSymm.takagi_norm_dotProduct_mulVec_le (hU : U ∈ unitaryGroup n ℂ) (hd : ∀ i, 0 ≤ d i)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) {C : ℝ} (hC : ∀ i, d i ≤ C)
    (x : n → ℂ) :
    ‖x ⬝ᵥ (A *ᵥ x)‖ ≤ C * ∑ i, ‖x i‖ ^ 2 := by
  rw [IsSymm.takagi_dotProduct_mulVec_eq hEq]
  have htri : ‖∑ i, (d i : ℂ) * ((Uᵀ *ᵥ x) i) ^ 2‖ ≤
      ∑ i, ‖(d i : ℂ) * ((Uᵀ *ᵥ x) i) ^ 2‖ := norm_sum_le _ _
  have hsum : ∑ i, ‖(d i : ℂ) * ((Uᵀ *ᵥ x) i) ^ 2‖ ≤ C * ∑ i, ‖(Uᵀ *ᵥ x) i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hd i)]
    exact mul_le_mul_of_nonneg_right (hC i) (sq_nonneg _)
  have hUT : (Uᵀ)ᴴ * Uᵀ = 1 := by
    have : (Uᵀ)ᴴ = U.map star := rfl
    rw [this]
    exact map_star_mul_transpose_of_unitary hU
  have hisom : ∑ i, ‖(Uᵀ *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
    have := Matrix.sum_norm_sq_isometry_mulVec hUT x
    simpa [Matrix.re_star_dotProduct_self] using this
  exact htri.trans (hsum.trans_eq (by rw [hisom]))

/-- Trace modulus is bounded by the sum of Takagi values (`A.traceNorm`). -/
theorem IsSymm.takagi_norm_trace_le (hU : U ∈ unitaryGroup n ℂ) (hd : ∀ i, 0 ≤ d i)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    ‖A.trace‖ ≤ ∑ i, d i := by
  have hcol : ∀ i, ‖(Uᵀ * U) i i‖ ≤ 1 := fun i => by
    have hentry : (Uᵀ * U) i i = ∑ k, U k i * U k i := by
      simp [Matrix.mul_apply]
    have hnorm : ∑ k, ‖U k i‖ ^ 2 = 1 := by
      have hi := congrFun (congrFun ((mem_unitaryGroup_iff').mp hU) i) i
      have hre := congrArg Complex.re hi
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Complex.conj_mul', pow_two] using hre
    rw [hentry]
    calc
      ‖∑ k, U k i * U k i‖ ≤ ∑ k, ‖U k i * U k i‖ := norm_sum_le _ _
      _ = ∑ k, ‖U k i‖ ^ 2 := by simp [pow_two]
      _ = 1 := hnorm
  have htr : A.trace = ∑ i, (d i : ℂ) * (Uᵀ * U) i i := by
    rw [hEq, Matrix.mul_assoc U, Matrix.trace_mul_comm, Matrix.mul_assoc]
    simp [Matrix.trace, Matrix.mul_apply, diagonal_apply]
  rw [htr]
  calc
    ‖∑ i, (d i : ℂ) * (Uᵀ * U) i i‖ ≤ ∑ i, ‖(d i : ℂ) * (Uᵀ * U) i i‖ := norm_sum_le _ _
    _ ≤ ∑ i, d i * 1 := Finset.sum_le_sum fun i _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd i)]
      exact mul_le_mul_of_nonneg_left (hcol i) (hd i)
    _ = ∑ i, d i := by simp

/-- Schatten-3 trace-norm identity: `A * Aᴴ * A` inherits the same Takagi unitary with singular
values `d ^ 3`, so `(A * Aᴴ * A).traceNorm = ∑ i, d i ^ 3`. -/
theorem IsSymm.takagi_traceNorm_mul_conjTranspose_mul (hU : U ∈ unitaryGroup n ℂ)
    (hd : ∀ i, 0 ≤ d i) (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    (A * Aᴴ * A).traceNorm = ∑ i, d i ^ 3 := by
  have hU' : Uᴴ * U = 1 := by simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU
  have hcube : A * Aᴴ * A = U * diagonal (fun i => ((d i ^ 3 : ℝ) : ℂ)) * Uᵀ := by
    rw [IsSymm.takagi_mul_conjTranspose_self hU hEq]
    conv_lhs => rhs; rw [hEq]
    calc
      U * diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Uᴴ *
          (U * diagonal (fun i => (d i : ℂ)) * Uᵀ)
        = U * diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * (Uᴴ * U) *
            diagonal (fun i => (d i : ℂ)) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) *
            diagonal (fun i => (d i : ℂ))) * Uᵀ := by
        rw [hU', Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i => ((d i ^ 3 : ℝ) : ℂ)) * Uᵀ := by
        congr 1; ext i j
        by_cases hij : i = j <;> simp [hij, pow_succ]
  exact IsSymm.takagi_traceNorm_eq_sum hU (fun i => pow_nonneg (hd i) 3) hcube

/-- Frobenius domination of the cubic singular-value sum (`ℓ³` vs `ℓ²`):
`(∑ i, d i ^ 3) ^ 2 ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) ^ 3`. -/
theorem IsSymm.takagi_sum_cube_sq_le_frobenius (hU : U ∈ unitaryGroup n ℂ) (hd : ∀ i, 0 ≤ d i)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    (∑ i, d i ^ 3) ^ 2 ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) ^ 3 := by
  let S : ℝ := ∑ i, d i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hstep : ∑ i, d i ^ 3 ≤ Real.sqrt S * S := by
    rw [mul_comm (Real.sqrt S) S, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdi : d i ≤ Real.sqrt S := by
      have hsq : d i ^ 2 ≤ S :=
        Finset.single_le_sum (fun j _ => sq_nonneg (d j)) (Finset.mem_univ i)
      simpa [Real.sqrt_sq (hd i)] using Real.sqrt_le_sqrt hsq
    calc
      d i ^ 3 = d i * d i ^ 2 := by ring
      _ ≤ Real.sqrt S * d i ^ 2 := mul_le_mul_of_nonneg_right hdi (sq_nonneg _)
      _ = d i ^ 2 * Real.sqrt S := mul_comm _ _
  have hsq : (∑ i, d i ^ 3) ^ 2 ≤ (Real.sqrt S * S) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => pow_nonneg (hd i) 3) hstep 2
  have hpow : (Real.sqrt S * S) ^ 2 = S ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hS]
    ring
  rw [hpow] at hsq
  simpa [S, IsSymm.takagi_sum_sq_eq_frobenius hU hEq] using hsq

/-- Basis-free Schatten-3 Frobenius bound for any complex symmetric matrix:
`((A * Aᴴ * A).traceNorm) ^ 2 ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) ^ 3`. -/
theorem IsSymm.traceNorm_mul_conjTranspose_mul_sq_le_frobenius (hA : A.IsSymm) :
    ((A * Aᴴ * A).traceNorm) ^ 2 ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) ^ 3 := by
  obtain ⟨U, d, hU, hd, hEq⟩ := hA.exists_takagi
  rw [IsSymm.takagi_traceNorm_mul_conjTranspose_mul hU hd hEq]
  exact IsSymm.takagi_sum_cube_sq_le_frobenius hU hd hEq

end Corollaries

end Matrix

end
