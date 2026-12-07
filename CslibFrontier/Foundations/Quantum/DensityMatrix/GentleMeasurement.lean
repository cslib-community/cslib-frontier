/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Normalize
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Gentle Measurement Lemma and Quantum Union Bound

This module establishes the finite-dimensional trace-distance disturbance bounds for gentle
quantum measurements and sequential quantum hypothesis testing:

1. **Exact rank-2 trace-norm identity (`traceNorm_pureState_sub_pureState`):** for any two
   vectors `u, v : EuclideanSpace ℂ ι` (not necessarily unit),
   `‖|u⟩⟨u| - |v⟩⟨v|‖₁ = √((‖u‖² + ‖v‖²)² - 4 |⟨u, v⟩|²)`.
2. **Gentle Measurement Lemma (`traceNorm_sub_sqrt_mul_sqrt_le`,
   `traceDistance_postMeasurement_le`):** sharpening Winter's original `√(8ε)` (`2√(2ε)`) bound
   [Winter1999], the unnormalized bound `‖ρ - S ρ S‖₁ ≤ 2 √ε` (`S = √Λ`, [OgawaNagaoka2007]) holds
   for any density matrix `ρ` and POVM effect `0 ≤ Λ ≤ 1` with `Re Tr(Λ ρ) ≥ 1 - ε`, and whenever
   `Re Tr(Λ ρ) > 0`, the normalized post-measurement density matrix
   `ρ' = normalizeDensity (S ρ S)` satisfies `traceDistance ρ ρ' ≤ √ε` (`‖ρ - ρ'‖₁ ≤ 2 √ε`),
   refining both [Winter1999] and [OgawaNagaoka2007]. The normalized bound `√ε` is attained with
   exact equality on a single qubit (`ρ = |0⟩⟨0|`, `Λ = |+⟩⟨+|`, `ε = 1 / 2`), whereas the
   unnormalized constant `2 √ε` is asymptotically sharp as `ε → 0⁺` (for a pure qubit state and
   rank-1 projector of overlap `1 - ε`, `‖ρ - Λ ρ Λ‖₁ = √(4ε - 3ε²) < 2 √ε` for all `ε > 0`, with
   ratio `→ 1`).
3. **Quadratically sharp general-POVM and projective Quantum Union Bounds
   (`quantumUnionBound_sqrt_le`, `quantumUnionBound_le`, `quantumUnionBound_projector_le`):**
   strengthening [Aaronson2006] (where the naive iterative gentle-measurement union bound scales
   linearly in `√εᵢ`) and generalizing Gao's projective bound [Gao2015] to arbitrary POVM effects
   `0 ≤ Λ ≤ 1` via `CFC.sqrt`, for any density matrix `ρ` and any list `Λs` of POVM effects (not
   necessarily commuting or projective), setting `M = (Λs.map CFC.sqrt).prod` (right-to-left
   `List.prod` composition: the last element acts first and the head acts last, while the failure
   sum on the right-hand side is permutation-invariant),
   `1 - Re Tr(M ρ Mᴴ) ≤ 4 ∑_{Λ ∈ Λs} Re Tr((1 - √Λ) ρ) ≤ 4 ∑_{Λ ∈ Λs} Re Tr((1 - Λ) ρ)`.
   For orthogonal projectors `P` (`Pᴴ = P`, `P * P = P`), `√P = P`, recovering [Gao2015]:
   `1 - Re Tr(Ps.prod * ρ * Ps.prodᴴ) ≤ 4 ∑_{P ∈ Ps} Re Tr((1 - P) ρ)`. The proof proceeds via
   a pure-vector telescoping identity that simultaneously controls post-measurement vector drift
   (`norm_sub_prod_sqrt_mulVec_sq_add_half_le`).

## Scope

This module covers finite-dimensional gentle measurement disturbance bounds and sequential
quantum union bounds for general POVM effects and orthogonal projectors. Infinite-dimensional
von Neumann algebras, adaptive threshold search algorithms, and shadow tomography protocols are
outside scope.

## Main results

* `Cslib.Quantum.traceNorm_pureState_sub_pureState`: exact trace norm of `|u⟩⟨u| - |v⟩⟨v|`.
* `Cslib.Quantum.traceNorm_sub_sqrt_mul_sqrt_le`: unnormalized Gentle Measurement Lemma
  (`≤ 2 √ε`, asymptotically sharp as `ε → 0⁺`).
* `Cslib.Quantum.isDensityMatrix_postMeasurement`: normalized post-measurement state is a
  density matrix whenever `0 < Re Tr(Λ ρ)`.
* `Cslib.Quantum.traceDistance_postMeasurement_le`: normalized sharp Gentle Measurement Lemma
  (`traceDistance ≤ √ε`, attained on a single qubit).
* `Cslib.Quantum.norm_sub_prod_sqrt_mulVec_sq_add_half_le`: simultaneous pure-vector drift and
  failure-probability telescoping bound.
* `Cslib.Quantum.quantumUnionBound_sqrt_le`, `Cslib.Quantum.quantumUnionBound_le`,
  `Cslib.Quantum.quantumUnionBound_projector_le`: Gao's quadratically sharp Quantum Union Bound
  for general POVMs and orthogonal projectors.

## References

* [S. Aaronson, *QMA/qpoly Is Contained in PSPACE/poly: De-Merlinizing Quantum
  Protocols*][Aaronson2006].
* [J. Gao, *Quantum Union Bounds for Sequential Projective Measurements*][Gao2015].
* [T. Ogawa, H. Nagaoka, *Making Good Codes for Classical--Quantum Channel Coding via Quantum
  Hypothesis Testing*][OgawaNagaoka2007].
* [A. Winter, *Coding Theorem and Strong Converse for Quantum Channels*][Winter1999].
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped MatrixOrder ComplexOrder

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Helper lemmas for Hermitian spectral calculus and `CFC.sqrt` -/

private theorem trace_eq_sum_eigenvalues_re {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    H.trace.re = ∑ i : ι, hH.eigenvalues i := by
  simpa [Complex.re_sum] using congrArg Complex.re hH.trace_eq_sum_eigenvalues

private theorem trace_mul_self_eq_sum_eigenvalues_sq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (H * H).trace.re = ∑ i : ι, (hH.eigenvalues i) ^ 2 := by
  let U := star hH.eigenvectorUnitary
  let D : Matrix ι ι ℂ := diagonal fun i => (hH.eigenvalues i : ℂ)
  have hUD : Unitary.conjStarAlgAut ℂ _ U H = D := hH.conjStarAlgAut_star_eigenvectorUnitary
  have htr : (H * H).trace = (D * D).trace := by
    rw [← hUD, ← map_mul]
    exact (trace_conjStarAlgAut U (H * H)).symm
  rw [htr, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  norm_cast
  ring

private theorem traceNorm_of_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A.traceNorm = A.trace.re := by
  rw [hA.isHermitian.traceNorm_eq_sum_abs_eigenvalues, trace_eq_sum_eigenvalues_re hA.isHermitian]
  refine Finset.sum_congr rfl fun i _ => abs_of_nonneg (hA.eigenvalues_nonneg i)

private theorem traceNorm_pureState (u : EuclideanSpace ℂ ι) :
    (pureState u).traceNorm = ‖u‖ ^ 2 := by
  rw [traceNorm_of_posSemidef (posSemidef_pureState u), trace_pureState]
  norm_cast

private theorem spectral_diag_sub (U : Matrix ι ι ℂ) (d₁ d₂ : ι → ℝ) :
    U * diagonal (fun i => (d₁ i : ℂ)) * Uᴴ - U * diagonal (fun i => (d₂ i : ℂ)) * Uᴴ =
      U * diagonal (fun i => ((d₁ i - d₂ i : ℝ) : ℂ)) * Uᴴ := by
  rw [← sub_mul, ← mul_sub]
  congr 2
  ext a b
  by_cases hab : a = b <;> simp [hab]

private theorem cfc_sqrt_spectral {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    let U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
    CFC.sqrt A = U * diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) * Uᴴ := by
  intro U
  let D : Matrix ι ι ℂ := diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ))
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hD_pos : D.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    exact_mod_cast Real.sqrt_nonneg (hA.isHermitian.eigenvalues i)
  have hsq : (U * D * Uᴴ) * (U * D * Uᴴ) = A := by
    have hDD : D * D = diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
      rw [diagonal_mul_diagonal]
      congr 1; ext i
      exact_mod_cast Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
    calc (U * D * Uᴴ) * (U * D * Uᴴ)
        = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by rw [hDD]
      _ = A := hA.isHermitian.spectral_theorem.symm
  exact CFC.sqrt_unique hsq (hD_pos.mul_mul_conjTranspose_same U).nonneg

private theorem eigenvalues_le_one_of_sub_posSemidef {Λ : Matrix ι ι ℂ}
    (hΛ : Λ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef) (i : ι) :
    hΛ.isHermitian.eigenvalues i ≤ 1 := by
  let U : Matrix ι ι ℂ := (hΛ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hΛ.isHermitian.eigenvectorUnitary
  have hconj : (Uᴴ * (1 - Λ) * U).PosSemidef := hΛ1.conjTranspose_mul_mul_same U
  have hUD : Uᴴ * Λ * U = diagonal (fun j => (hΛ.isHermitian.eigenvalues j : ℂ)) := by
    conv_lhs => rw [hΛ.isHermitian.spectral_theorem]
    calc Uᴴ * (U * diagonal (fun j => (hΛ.isHermitian.eigenvalues j : ℂ)) * Uᴴ) * U
        = (Uᴴ * U) * diagonal (fun j => (hΛ.isHermitian.eigenvalues j : ℂ)) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal (fun j => (hΛ.isHermitian.eigenvalues j : ℂ)) := by
          rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have hdiag : Uᴴ * (1 - Λ) * U =
      diagonal (fun j => ((1 - hΛ.isHermitian.eigenvalues j : ℝ) : ℂ)) := by
    rw [mul_sub, sub_mul, Matrix.mul_one, hUU, hUD]
    ext a b; by_cases hab : a = b <;> simp [hab]
  rw [hdiag, posSemidef_diagonal_iff] at hconj
  exact sub_nonneg.mp (by exact_mod_cast hconj i)

private theorem posSemidef_one_sub_sqrt {Λ : Matrix ι ι ℂ}
    (hΛ : Λ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef) :
    (1 - CFC.sqrt Λ).PosSemidef := by
  let U : Matrix ι ι ℂ := (hΛ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have h1 : (1 : Matrix ι ι ℂ) = U * diagonal (fun _ => ((1 : ℝ) : ℂ)) * Uᴴ := by
    rw [show (diagonal fun _ : ι => ((1 : ℝ) : ℂ)) = 1 by
      ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h], Matrix.mul_one]
    exact (Unitary.coe_mul_star_self hΛ.isHermitian.eigenvectorUnitary).symm
  rw [h1, cfc_sqrt_spectral hΛ, spectral_diag_sub]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ U
  rw [posSemidef_diagonal_iff]
  intro i
  have hle : Real.sqrt (hΛ.isHermitian.eigenvalues i) ≤ 1 :=
    (Real.sqrt_le_sqrt (eigenvalues_le_one_of_sub_posSemidef hΛ hΛ1 i)).trans_eq Real.sqrt_one
  exact_mod_cast sub_nonneg.mpr hle

private theorem posSemidef_sqrt_sub_self {Λ : Matrix ι ι ℂ}
    (hΛ : Λ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef) :
    (CFC.sqrt Λ - Λ).PosSemidef := by
  let U : Matrix ι ι ℂ := (hΛ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hspec : Λ = U * diagonal (fun i => (hΛ.isHermitian.eigenvalues i : ℂ)) * Uᴴ :=
    hΛ.isHermitian.spectral_theorem
  have heq : CFC.sqrt Λ - Λ = U * diagonal (fun i =>
      ((Real.sqrt (hΛ.isHermitian.eigenvalues i) -
        hΛ.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    rw [← spectral_diag_sub, ← cfc_sqrt_spectral hΛ, ← hspec]
  rw [heq]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ U
  rw [posSemidef_diagonal_iff]
  intro i
  have hnn := hΛ.eigenvalues_nonneg i
  have hle := eigenvalues_le_one_of_sub_posSemidef hΛ hΛ1 i
  have hsq : hΛ.isHermitian.eigenvalues i ≤ Real.sqrt (hΛ.isHermitian.eigenvalues i) := by
    conv_lhs => rw [← Real.sqrt_mul_self hnn]
    exact Real.sqrt_le_sqrt (by nlinarith)
  exact_mod_cast sub_nonneg.mpr hsq

omit [DecidableEq ι] in
private theorem trace_mul_re_nonneg {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re :=
  (Complex.nonneg_iff.mp (hA.trace_mul_nonneg hB)).1

private theorem sqrt_four_mul (x : ℝ) : Real.sqrt (4 * x) = 2 * Real.sqrt x := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-! ### Section 1: Exact rank-2 trace-norm identity -/

private theorem traceNorm_two_by_two_rank2 (r w : ℝ) (α : ℂ) :
    let a00 : ℂ := ((r ^ 2 - ‖α‖ ^ 2 : ℝ) : ℂ)
    let a01 : ℂ := -(α * (w : ℂ))
    let a10 : ℂ := -(star α * (w : ℂ))
    let a11 : ℂ := -((w ^ 2 : ℝ) : ℂ)
    (!![a00, a01; a10, a11] : Matrix (Fin 2) (Fin 2) ℂ).traceNorm =
      Real.sqrt ((r ^ 2 + (‖α‖ ^ 2 + w ^ 2)) ^ 2 - 4 * (r ^ 2 * ‖α‖ ^ 2)) := by
  intro a00 a01 a10 a11
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![a00, a01; a10, a11]
  have hA_herm : A.IsHermitian := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [A, a00, a01, a10, a11]
  rw [hA_herm.traceNorm_eq_sum_abs_eigenvalues, Fin.sum_univ_two]
  set l0 : ℝ := hA_herm.eigenvalues 0
  set l1 : ℝ := hA_herm.eigenvalues 1
  have hsum : l0 + l1 = r ^ 2 - (‖α‖ ^ 2 + w ^ 2) := by
    have htr := trace_eq_sum_eigenvalues_re hA_herm
    rw [Fin.sum_univ_two] at htr
    rw [← htr, show A.trace = a00 + a11 by simp [A, Matrix.trace, Fin.sum_univ_two]]
    simp only [a00, a11, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    ring
  have hsq : l0 ^ 2 + l1 ^ 2 = (r ^ 2 - ‖α‖ ^ 2) ^ 2 + 2 * ‖α‖ ^ 2 * w ^ 2 + w ^ 4 := by
    have htr2 := trace_mul_self_eq_sum_eigenvalues_sq hA_herm
    rw [Fin.sum_univ_two] at htr2
    rw [← htr2, show (A * A).trace = a00 * a00 + a01 * a10 + (a10 * a01 + a11 * a11) by
      simp [A, Matrix.trace, Fin.sum_univ_two]]
    have hα_re : (α * star α).re = ‖α‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have h01 : (a01 * a10).re = ‖α‖ ^ 2 * w ^ 2 := by
      have : a01 * a10 = (α * star α) * ((w ^ 2 : ℝ) : ℂ) := by
        simp only [a01, a10]; push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hα_re]
    have h00 : (a00 * a00).re = (r ^ 2 - ‖α‖ ^ 2) ^ 2 := by
      simp only [a00, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    have h11 : (a11 * a11).re = w ^ 4 := by
      simp only [a11, neg_mul_neg, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    simp only [Complex.add_re, h00, h01, mul_comm a10 a01, h11]
    ring
  have hprod_le : l0 * l1 ≤ 0 := by nlinarith [hsum, hsq, sq_nonneg r, sq_nonneg w]
  have habs_sq : (|l0| + |l1|) ^ 2 = (r ^ 2 + (‖α‖ ^ 2 + w ^ 2)) ^ 2 - 4 * (r ^ 2 * ‖α‖ ^ 2) := by
    have hprod_abs : |l0| * |l1| = -(l0 * l1) := by rw [← abs_mul, abs_of_nonpos hprod_le]
    calc (|l0| + |l1|) ^ 2 = l0 ^ 2 + l1 ^ 2 - 2 * (l0 * l1) := by
          rw [add_sq, sq_abs, sq_abs, mul_assoc, hprod_abs]; ring
      _ = 2 * (l0 ^ 2 + l1 ^ 2) - (l0 + l1) ^ 2 := by ring
      _ = (r ^ 2 + (‖α‖ ^ 2 + w ^ 2)) ^ 2 - 4 * (r ^ 2 * ‖α‖ ^ 2) := by rw [hsq, hsum]; ring
  rw [← habs_sq, Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))]

omit [DecidableEq ι] in
private theorem isometry_orthonormal_pair {e₀ e₁ : EuclideanSpace ℂ ι}
    (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (h01 : inner ℂ e₀ e₁ = 0) :
    let V : Matrix ι (Fin 2) ℂ := Matrix.of fun i j => if j = 0 then e₀.ofLp i else e₁.ofLp i
    Vᴴ * V = 1 := by
  intro V
  have hdot : ∀ x y : EuclideanSpace ℂ ι,
      ∑ i : ι, starRingEnd ℂ (x.ofLp i) * y.ofLp i = inner ℂ x y := fun x y => by
    have h := EuclideanSpace.inner_eq_star_dotProduct x y
    simpa [dotProduct, mul_comm] using h.symm
  ext a b
  rw [Matrix.mul_apply]
  fin_cases a <;> fin_cases b
  · simp [V, conjTranspose_apply, hdot, inner_self_eq_norm_sq_to_K, h0]
  · simpa [V, conjTranspose_apply, hdot] using h01
  · have h10 : inner ℂ e₁ e₀ = 0 := by rw [← inner_conj_symm, h01, map_zero]
    simpa [V, conjTranspose_apply, hdot] using h10
  · simp [V, conjTranspose_apply, hdot, inner_self_eq_norm_sq_to_K, h1]

omit [Fintype ι] [DecidableEq ι] in
private theorem pureState_sub_eq_isometry_conj {u v e₀ e₁ : EuclideanSpace ℂ ι} {r w : ℝ} {α : ℂ}
    (hu : u = (r : ℂ) • e₀) (hv : v = α • e₀ + (w : ℂ) • e₁) :
    let V : Matrix ι (Fin 2) ℂ := Matrix.of fun i j => if j = 0 then e₀.ofLp i else e₁.ofLp i
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      !![((r ^ 2 - ‖α‖ ^ 2 : ℝ) : ℂ), -(α * (w : ℂ));
         -(star α * (w : ℂ)), -((w ^ 2 : ℝ) : ℂ)]
    pureState u - pureState v = V * A * Vᴴ := by
  intro V A
  ext i j
  rw [Matrix.sub_apply, pureState_apply, pureState_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, V, A, Matrix.of_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hui : u.ofLp i = (r : ℂ) * e₀.ofLp i := by simpa using congrArg (·.ofLp i) hu
  have huj : u.ofLp j = (r : ℂ) * e₀.ofLp j := by simpa using congrArg (·.ofLp j) hu
  have hvi : v.ofLp i = α * e₀.ofLp i + (w : ℂ) * e₁.ofLp i := by
    simpa using congrArg (·.ofLp i) hv
  have hvj : v.ofLp j = α * e₀.ofLp j + (w : ℂ) * e₁.ofLp j := by
    simpa using congrArg (·.ofLp j) hv
  have hαmul : α * starRingEnd ℂ α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hui, huj, hvi, hvj]
  simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
  push_cast at hαmul ⊢
  linear_combination -(e₀.ofLp i * starRingEnd ℂ (e₀.ofLp j)) * hαmul

private theorem traceNorm_pureState_sub_collinear {u v e₀ : EuclideanSpace ℂ ι} {α : ℂ}
    (he₀ : ‖e₀‖ = 1) (hu : u = ((‖u‖ : ℝ) : ℂ) • e₀) (hv : v = α • e₀)
    (hα_norm : ‖u‖ * ‖α‖ = ‖inner ℂ u v‖) (hnorm_v : ‖v‖ ^ 2 = ‖α‖ ^ 2) :
    (pureState u - pureState v).traceNorm =
      Real.sqrt ((‖u‖ ^ 2 + ‖v‖ ^ 2) ^ 2 - 4 * ‖inner ℂ u v‖ ^ 2) := by
  have hpu : pureState u = ((‖u‖ ^ 2 : ℝ) : ℂ) • pureState e₀ := by
    conv_lhs => rw [hu]
    rw [pureState_smul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [Complex.norm_real]
  have hpv : pureState v = ((‖v‖ ^ 2 : ℝ) : ℂ) • pureState e₀ := by
    conv_lhs => rw [hv]
    rw [pureState_smul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_v]
  have hdiff : pureState u - pureState v = ((‖u‖ ^ 2 - ‖v‖ ^ 2 : ℝ) : ℂ) • pureState e₀ := by
    rw [hpu, hpv, ← sub_smul]; push_cast; rfl
  rw [hdiff, traceNorm_smul, traceNorm_pureState e₀, he₀, one_pow, mul_one,
    Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  congr 1
  have h4 : ‖inner ℂ u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by rw [← hα_norm, mul_pow, hnorm_v]
  rw [h4]; ring

/-- Exact trace norm of the difference of two (not necessarily normalized) rank-1 operators
`|u⟩⟨u| - |v⟩⟨v|`:
`‖|u⟩⟨u| - |v⟩⟨v|‖₁ = √((‖u‖² + ‖v‖²)² - 4 |⟨u, v⟩|²)`. -/
theorem traceNorm_pureState_sub_pureState (u v : EuclideanSpace ℂ ι) :
    (pureState u - pureState v).traceNorm =
      Real.sqrt ((‖u‖ ^ 2 + ‖v‖ ^ 2) ^ 2 - 4 * ‖inner ℂ u v‖ ^ 2) := by
  by_cases hu : u = 0
  · subst hu
    have h0 : pureState (0 : EuclideanSpace ℂ ι) = 0 := by ext i j; simp [pureState_apply]
    rw [h0, zero_sub, traceNorm_neg, traceNorm_pureState v]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      inner_zero_left, mul_zero, sub_zero, Real.sqrt_sq (sq_nonneg _)]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let e₀ : EuclideanSpace ℂ ι := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, norm_smul, inv_mul_cancel₀ (ne_of_gt hu_pos)]
  have hu_eq : u = ((‖u‖ : ℝ) : ℂ) • e₀ := by
    simp only [e₀, smul_smul]
    rw [show ((‖u‖ : ℝ) : ℂ) * ((‖u‖⁻¹ : ℝ) : ℂ) = 1 from by
      exact_mod_cast mul_inv_cancel₀ (ne_of_gt hu_pos), one_smul]
  let α : ℂ := inner ℂ e₀ v
  have hα_norm : ‖u‖ * ‖α‖ = ‖inner ℂ u v‖ := by
    have hinner : inner ℂ u v = ((‖u‖ : ℝ) : ℂ) * α := by
      conv_lhs => rw [hu_eq]; rw [inner_smul_left]; simp [α]
    rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u)]
  let w : EuclideanSpace ℂ ι := v - α • e₀
  have hw_perp : inner ℂ e₀ w = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he₀_norm]; simp [α]
  have hpyth : ‖v‖ ^ 2 = ‖α‖ ^ 2 + ‖w‖ ^ 2 := by
    have h := norm_add_sq (𝕜 := ℂ) (α • e₀) w
    rw [show α • e₀ + w = v by simp [w], inner_smul_left, hw_perp, mul_zero, RCLike.zero_re,
      norm_smul, he₀_norm, mul_one] at h
    linarith
  by_cases hw : w = 0
  · exact traceNorm_pureState_sub_collinear he₀_norm hu_eq (sub_eq_zero.mp hw) hα_norm
      (by rw [hpyth, hw, norm_zero]; ring)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let e₁ : EuclideanSpace ℂ ι := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, norm_smul, inv_mul_cancel₀ (ne_of_gt hw_pos)]
  have he01 : inner ℂ e₀ e₁ = 0 := by dsimp only [e₁]; rw [inner_smul_right, hw_perp, mul_zero]
  have hv_eq : v = α • e₀ + ((‖w‖ : ℝ) : ℂ) • e₁ := by
    have hw_eq : w = ((‖w‖ : ℝ) : ℂ) • e₁ := by
      simp only [e₁, smul_smul]
      rw [show ((‖w‖ : ℝ) : ℂ) * ((‖w‖⁻¹ : ℝ) : ℂ) = 1 from by
        exact_mod_cast mul_inv_cancel₀ (ne_of_gt hw_pos), one_smul]
    simp [w, ← hw_eq]
  rw [pureState_sub_eq_isometry_conj hu_eq hv_eq,
    traceNorm_isometry_conj (isometry_orthonormal_pair he₀_norm he₁_norm he01),
    traceNorm_two_by_two_rank2 ‖u‖ ‖w‖ α, ← hpyth, ← mul_pow, hα_norm]

/-! ### Section 2: Winter / Ogawa–Nagaoka Gentle Measurement Lemma -/

private noncomputable def canonicalPurification (A : Matrix ι ι ℂ) :
    EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 (fun p : ι × ι => A p.1 p.2)

omit [DecidableEq ι] in
private theorem partialTraceRight_canonicalPurification (A : Matrix ι ι ℂ) :
    partialTraceRight (pureState (canonicalPurification A)) = A * Aᴴ :=
  partialTraceRight_pureState_eq_coefficients (canonicalPurification A)

omit [DecidableEq ι] in
private theorem inner_canonicalPurification (A B : Matrix ι ι ℂ) :
    inner ℂ (canonicalPurification A) (canonicalPurification B) = (Aᴴ * B).trace :=
  inner_eq_trace_coefficients (canonicalPurification A) (canonicalPurification B)

omit [DecidableEq ι] in
private theorem norm_sq_canonicalPurification (A : Matrix ι ι ℂ) :
    ‖canonicalPurification A‖ ^ 2 = (Aᴴ * A).trace.re := by
  have h := norm_sq_eq_re_inner (𝕜 := ℂ) (canonicalPurification A)
  simpa only [RCLike.re_to_complex, inner_canonicalPurification] using h

private theorem gentle_purification_identities {ρ Λ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hΛ : Λ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef) :
    let Φ := canonicalPurification (CFC.sqrt ρ)
    let Ψ := canonicalPurification (CFC.sqrt Λ * CFC.sqrt ρ)
    partialTraceRight (pureState Φ) = ρ ∧
      partialTraceRight (pureState Ψ) = CFC.sqrt Λ * ρ * CFC.sqrt Λ ∧
      ‖Φ‖ ^ 2 = 1 ∧
      ‖Ψ‖ ^ 2 = (Λ * ρ).trace.re ∧
      inner ℂ Φ Ψ = (CFC.sqrt Λ * ρ).trace ∧
      (Λ * ρ).trace.re ≤ (CFC.sqrt Λ * ρ).trace.re := by
  let R := CFC.sqrt ρ
  have hRR : R * R = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  have hR_herm : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  let S := CFC.sqrt Λ
  have hSS : S * S = Λ := CFC.sqrt_mul_sqrt_self Λ hΛ.nonneg
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Λ)).isHermitian.eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [partialTraceRight_canonicalPurification, hR_herm, hRR]
  · rw [partialTraceRight_canonicalPurification, conjTranspose_mul, hR_herm, hS_herm,
      Matrix.mul_assoc, ← Matrix.mul_assoc R R S, hRR, ← Matrix.mul_assoc]
  · rw [norm_sq_canonicalPurification, hR_herm, hRR, hρ.trace_eq_one, Complex.one_re]
  · rw [norm_sq_canonicalPurification, conjTranspose_mul, hR_herm, hS_herm]
    have htr : (R * S * (S * R)).trace = (Λ * ρ).trace := by
      calc (R * S * (S * R)).trace = (R * (S * S * R)).trace := by simp only [Matrix.mul_assoc]
        _ = (S * S * R * R).trace := by rw [trace_mul_comm, Matrix.mul_assoc]
        _ = (Λ * ρ).trace := by rw [hSS, Matrix.mul_assoc, hRR]
    rw [htr]
  · rw [inner_canonicalPurification, hR_herm]
    calc (R * (S * R)).trace = (S * R * R).trace := by rw [trace_mul_comm]
      _ = (S * ρ).trace := by rw [Matrix.mul_assoc, hRR]
  · have h1 := trace_mul_re_nonneg (posSemidef_sqrt_sub_self hΛ hΛ1) hρ.posSemidef
    rw [sub_mul, trace_sub, Complex.sub_re] at h1
    linarith

/-- **Unnormalized Gentle Measurement Lemma** [OgawaNagaoka2007]: sharpening [Winter1999]
(`√(8ε)`), for any density matrix `ρ` and any POVM effect `0 ≤ Λ ≤ 1` with
`1 - ε ≤ Re Tr(Λ ρ)`, the unnormalized post-measurement operator `√Λ · ρ · √Λ` satisfies
`‖ρ - √Λ · ρ · √Λ‖₁ ≤ 2 √ε`. -/
theorem traceNorm_sub_sqrt_mul_sqrt_le {ρ Λ : Matrix ι ι ℂ} {ε : ℝ}
    (hρ : IsDensityMatrix ρ) (hΛ : Λ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef)
    (hε : 1 - ε ≤ (Λ * ρ).trace.re) :
    (ρ - CFC.sqrt Λ * ρ * CFC.sqrt Λ).traceNorm ≤ 2 * Real.sqrt ε := by
  let Φ := canonicalPurification (CFC.sqrt ρ)
  let Ψ := canonicalPurification (CFC.sqrt Λ * CFC.sqrt ρ)
  obtain ⟨hptΦ, hptΨ, hnormΦ, hnormΨ, hinner, ht_le_S⟩ :=
    gentle_purification_identities hρ hΛ hΛ1
  set t : ℝ := (Λ * ρ).trace.re
  have ht_nonneg : 0 ≤ t := trace_mul_re_nonneg hΛ hρ.posSemidef
  have ht_le_one : t ≤ 1 := by
    have h1 := trace_mul_re_nonneg hΛ1 hρ.posSemidef
    rw [sub_mul, Matrix.one_mul, trace_sub, hρ.trace_eq_one, Complex.sub_re, Complex.one_re] at h1
    linarith
  have ht_le_norm : t ≤ ‖inner ℂ Φ Ψ‖ := by
    rw [hinner]
    exact ht_le_S.trans (Complex.re_le_norm _)
  have hsub_pt : partialTraceRight (pureState Φ - pureState Ψ) =
      ρ - CFC.sqrt Λ * ρ * CFC.sqrt Λ := by
    ext i j
    rw [Matrix.sub_apply, partialTraceRight_apply]
    simp only [Matrix.sub_apply]
    rw [Finset.sum_sub_distrib, ← partialTraceRight_apply, ← partialTraceRight_apply, hptΦ, hptΨ]
  have hstep1 : (ρ - CFC.sqrt Λ * ρ * CFC.sqrt Λ).traceNorm ≤
      (pureState Φ - pureState Ψ).traceNorm := by
    rw [← hsub_pt]
    exact traceNorm_partialTraceRight_le (pureState Φ - pureState Ψ)
  rw [traceNorm_pureState_sub_pureState, hnormΦ, hnormΨ] at hstep1
  have hsq_le : (1 + t) ^ 2 - 4 * ‖inner ℂ Φ Ψ‖ ^ 2 ≤ 4 * ε := by
    have h4 : t ^ 2 ≤ ‖inner ℂ Φ Ψ‖ ^ 2 := by nlinarith
    have hpoly : (1 + t) ^ 2 - 4 * t ^ 2 ≤ 4 * (1 - t) := by nlinarith
    linarith
  exact hstep1.trans ((Real.sqrt_le_sqrt hsq_le).trans_eq (sqrt_four_mul ε))

-- Keep `[DecidableEq ι]` uniformly with `traceDistance_postMeasurement_le` so `CFC.sqrt Λ`
-- synthesizes the same instance without `open scoped Classical in`.
set_option linter.unusedDecidableInType false in
/-- Whenever `0 < Re Tr(Λ ρ)`, the normalized post-measurement state
`normalizeDensity (√Λ · ρ · √Λ)` is a density matrix. -/
theorem isDensityMatrix_postMeasurement {ρ Λ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hΛ : Λ.PosSemidef) (ht : 0 < (Λ * ρ).trace.re) :
    IsDensityMatrix (normalizeDensity (CFC.sqrt Λ * ρ * CFC.sqrt Λ)) := by
  let S := CFC.sqrt Λ
  have hS_pos : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Λ)
  have hS_herm : Sᴴ = S := hS_pos.isHermitian.eq
  have hSS : S * S = Λ := CFC.sqrt_mul_sqrt_self Λ hΛ.nonneg
  have hpos : (S * ρ * S).PosSemidef := by
    simpa only [hS_herm] using hρ.posSemidef.mul_mul_conjTranspose_same S
  have htr : (S * ρ * S).trace = (Λ * ρ).trace := by
    calc (S * ρ * S).trace = (S * (S * ρ)).trace := trace_mul_comm (S * ρ) S
      _ = (Λ * ρ).trace := by rw [← Matrix.mul_assoc, hSS]
  exact isDensityMatrix_normalizeDensity hpos (by rwa [htr])

/-- **Normalized Gentle Measurement Lemma**: refining [Winter1999] and [OgawaNagaoka2007] via
canonical purification, for any density matrix `ρ` and any POVM effect `0 ≤ Λ ≤ 1` with
`0 < Re Tr(Λ ρ)` and `1 - ε ≤ Re Tr(Λ ρ)`, the normalized post-measurement state
`ρ' = normalizeDensity (√Λ · ρ · √Λ)` satisfies `traceDistance ρ ρ' ≤ √ε`. -/
theorem traceDistance_postMeasurement_le {ρ Λ : Matrix ι ι ℂ} {ε : ℝ}
    (hρ : IsDensityMatrix ρ) (hΛ : Λ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef)
    (ht : 0 < (Λ * ρ).trace.re) (hε : 1 - ε ≤ (Λ * ρ).trace.re) :
    traceDistance ρ (normalizeDensity (CFC.sqrt Λ * ρ * CFC.sqrt Λ)) ≤ Real.sqrt ε := by
  let Φ := canonicalPurification (CFC.sqrt ρ)
  let Ψ := canonicalPurification (CFC.sqrt Λ * CFC.sqrt ρ)
  obtain ⟨hptΦ, hptΨ, hnormΦ, hnormΨ, hinnerΨ, ht_le_S⟩ :=
    gentle_purification_identities hρ hΛ hΛ1
  set t : ℝ := (Λ * ρ).trace.re
  have htr_S : (CFC.sqrt Λ * ρ * CFC.sqrt Λ).trace.re = t := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self Λ hΛ.nonneg]
  let r : ℝ := (Real.sqrt t)⁻¹
  let Ψ' : EuclideanSpace ℂ (ι × ι) := r • Ψ
  have hptΨ' : partialTraceRight (pureState Ψ') =
      normalizeDensity (CFC.sqrt Λ * ρ * CFC.sqrt Λ) := by
    have hsmul : pureState Ψ' = t⁻¹ • pureState Ψ := by
      rw [pureState_real_smul, show r ^ 2 = t⁻¹ by rw [inv_pow, Real.sq_sqrt ht.le]]
    rw [hsmul, normalizeDensity_apply, htr_S, ← hptΨ]
    ext i j
    simp only [Ψ, partialTraceRight_apply, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
  have hnormΨ' : ‖Ψ'‖ ^ 2 = 1 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt ht.le, hnormΨ]
    exact inv_mul_cancel₀ (ne_of_gt ht)
  have hsqrt_le_norm : Real.sqrt t ≤ ‖inner ℂ Φ Ψ'‖ := by
    have hinner : inner ℂ Φ Ψ' = (r : ℂ) * (CFC.sqrt Λ * ρ).trace := by
      rw [show Ψ' = (r : ℂ) • Ψ from (Complex.coe_smul r Ψ).symm, inner_smul_right, hinnerΨ]
    rw [hinner, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg t))]
    have hre : t ≤ ‖(CFC.sqrt Λ * ρ).trace‖ := ht_le_S.trans (Complex.re_le_norm _)
    calc Real.sqrt t = r * (Real.sqrt t * Real.sqrt t) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr ht)), one_mul]
      _ = r * t := by rw [Real.mul_self_sqrt ht.le]
      _ ≤ r * ‖(CFC.sqrt Λ * ρ).trace‖ :=
          mul_le_mul_of_nonneg_left hre (inv_nonneg.mpr (Real.sqrt_nonneg t))
  have hstep : traceDistance ρ (normalizeDensity (CFC.sqrt Λ * ρ * CFC.sqrt Λ)) ≤
      traceDistance (pureState Φ) (pureState Ψ') := by
    have h := traceDistance_partialTraceRight_le (pureState Φ) (pureState Ψ')
    rwa [hptΦ, hptΨ'] at h
  refine hstep.trans ?_
  unfold traceDistance
  rw [traceNorm_pureState_sub_pureState, hnormΦ, hnormΨ']
  have ht_le_sq : t ≤ ‖inner ℂ Φ Ψ'‖ ^ 2 := by
    have h := mul_self_le_mul_self (Real.sqrt_nonneg t) hsqrt_le_norm
    rwa [Real.mul_self_sqrt ht.le, ← sq] at h
  have hsq_le : (1 + 1) ^ 2 - 4 * ‖inner ℂ Φ Ψ'‖ ^ 2 ≤ 4 * ε := by linarith
  calc Real.sqrt ((1 + 1) ^ 2 - 4 * ‖inner ℂ Φ Ψ'‖ ^ 2) / 2
      ≤ Real.sqrt (4 * ε) / 2 :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hsq_le) (by norm_num)
    _ = Real.sqrt ε := by rw [sqrt_four_mul]; ring

/-! ### Section 3: Gao's Quadratically Sharp General-POVM & Projective Quantum Union Bound -/

omit [DecidableEq ι] in
private theorem inner_mulVec_of_hermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℂ ι) :
    inner ℂ (WithLp.toLp 2 (A.mulVec u.ofLp)) v =
      inner ℂ u (WithLp.toLp 2 (A.mulVec v.ofLp)) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mulVec, Pi.star_apply]
  have hleft : ∑ i : ι, v.ofLp i * star (∑ j : ι, A i j * u.ofLp j) =
      ∑ i : ι, ∑ j : ι, v.ofLp i * (star (A i j) * star (u.ofLp j)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul, mul_comm (star (u.ofLp j))]
  have hright : ∑ j : ι, (∑ i : ι, A j i * v.ofLp i) * star (u.ofLp j) =
      ∑ j : ι, ∑ i : ι, A j i * v.ofLp i * star (u.ofLp j) := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
  rw [hleft, hright, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : star (A i j) = A j i := by
    simpa [conjTranspose_apply] using congrFun (congrFun hA.eq j) i
  rw [hij]; ring

omit [DecidableEq ι] in
private theorem trace_mul_pureState_eq_inner (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (A * pureState ψ).trace = inner ℂ ψ (WithLp.toLp 2 (A.mulVec ψ.ofLp)) := by
  rw [trace_mul_pureState, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

omit [DecidableEq ι] in
private theorem re_inner_mulVec_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (u : EuclideanSpace ℂ ι) :
    0 ≤ (inner ℂ u (WithLp.toLp 2 (A.mulVec u.ofLp))).re := by
  rw [← trace_mul_pureState_eq_inner A u]
  exact trace_mul_re_nonneg hA (posSemidef_pureState u)

omit [DecidableEq ι] in
private theorem norm_sq_mulVec_of_hermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℂ ι) :
    ‖WithLp.toLp 2 (A.mulVec x.ofLp)‖ ^ 2 =
      (inner ℂ x (WithLp.toLp 2 ((A * A).mulVec x.ofLp))).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, inner_mulVec_of_hermitian hA x]
  congr 2
  ext i
  simp [mulVec_mulVec]

private theorem gao_one_step_ident {Λ : Matrix ι ι ℂ} (hΛ : Λ.PosSemidef)
    (ψ φ : EuclideanSpace ℂ ι) :
    let S := CFC.sqrt Λ
    let R := 1 - S
    let Q := 1 - Λ
    let φ' : EuclideanSpace ℂ ι := WithLp.toLp 2 (S.mulVec φ.ofLp)
    ‖ψ - φ'‖ ^ 2 - ‖ψ - φ‖ ^ 2 =
        2 * (inner ℂ ψ (WithLp.toLp 2 (R.mulVec φ.ofLp))).re -
          (inner ℂ φ (WithLp.toLp 2 (Q.mulVec φ.ofLp))).re ∧
      ‖φ‖ ^ 2 - ‖φ'‖ ^ 2 = (inner ℂ φ (WithLp.toLp 2 (Q.mulVec φ.ofLp))).re := by
  intro S R Q φ'
  have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Λ)).isHermitian
  have hR_herm : R.IsHermitian := isHermitian_one.sub hS_herm
  have hSS : S * S = Λ := CFC.sqrt_mul_sqrt_self Λ hΛ.nonneg
  have h2R : (2 : ℂ) • R - R * R = Q := by
    simp only [R, Q, mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, hSS, two_smul]
    abel
  let Rφ : EuclideanSpace ℂ ι := WithLp.toLp 2 (R.mulVec φ.ofLp)
  have hdiff : ψ - φ' = (ψ - φ) + Rφ := by
    ext i
    change ψ.ofLp i - (S.mulVec φ.ofLp) i = (ψ.ofLp i - φ.ofLp i) + (R.mulVec φ.ofLp) i
    simp only [R, sub_mulVec, one_mulVec, Pi.sub_apply]
    ring
  have hstep_norm : ‖ψ - φ'‖ ^ 2 - ‖ψ - φ‖ ^ 2 = 2 * (inner ℂ (ψ - φ) Rφ).re + ‖Rφ‖ ^ 2 := by
    have h := norm_add_sq (𝕜 := ℂ) (ψ - φ) Rφ
    rw [← hdiff, RCLike.re_to_complex] at h
    linarith
  have hdrop : ‖φ‖ ^ 2 - ‖φ'‖ ^ 2 = (inner ℂ φ (WithLp.toLp 2 (Q.mulVec φ.ofLp))).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) φ, RCLike.re_to_complex,
      norm_sq_mulVec_of_hermitian hS_herm φ, hSS, ← Complex.sub_re, ← inner_sub_right]
    congr 2
    ext i
    simp [Q, sub_mulVec, one_mulVec]
  refine ⟨?_, hdrop⟩
  rw [hstep_norm, inner_sub_left, Complex.sub_re, norm_sq_mulVec_of_hermitian hR_herm φ]
  have h2R_re : 2 * (inner ℂ φ Rφ).re -
      (inner ℂ φ (WithLp.toLp 2 ((R * R).mulVec φ.ofLp))).re =
      (inner ℂ φ (WithLp.toLp 2 (Q.mulVec φ.ofLp))).re := by
    have hvec : (2 : ℂ) • Rφ - WithLp.toLp 2 ((R * R).mulVec φ.ofLp) =
        WithLp.toLp 2 (Q.mulVec φ.ofLp) := by
      ext i
      rw [← h2R]
      simp [Rφ, sub_mulVec, smul_mulVec]
    rw [← hvec, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re]
    norm_num
  linarith

omit [DecidableEq ι] in
private theorem gao_one_step_young {R : Matrix ι ι ℂ} (hR : R.PosSemidef)
    (ψ φ : EuclideanSpace ℂ ι) :
    2 * (inner ℂ ψ (WithLp.toLp 2 (R.mulVec φ.ofLp))).re ≤
      2 * (inner ℂ ψ (WithLp.toLp 2 (R.mulVec ψ.ofLp))).re +
        (1 / 2 : ℝ) * (inner ℂ φ (WithLp.toLp 2 (R.mulVec φ.ofLp))).re := by
  classical
  let SR := CFC.sqrt R
  have hSR_herm : SR.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
  have hSR_sq : SR * SR = R := CFC.sqrt_mul_sqrt_self R hR.nonneg
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 (SR.mulVec ψ.ofLp)
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (SR.mulVec φ.ofLp)
  have huv : inner ℂ u v = inner ℂ ψ (WithLp.toLp 2 (R.mulVec φ.ofLp)) := by
    rw [inner_mulVec_of_hermitian hSR_herm ψ v]
    congr 1
    ext i
    simp [v, mulVec_mulVec, hSR_sq]
  have hu_sq : ‖u‖ ^ 2 = (inner ℂ ψ (WithLp.toLp 2 (R.mulVec ψ.ofLp))).re := by
    rw [norm_sq_mulVec_of_hermitian hSR_herm ψ, hSR_sq]
  have hv_sq : ‖v‖ ^ 2 = (inner ℂ φ (WithLp.toLp 2 (R.mulVec φ.ofLp))).re := by
    rw [norm_sq_mulVec_of_hermitian hSR_herm φ, hSR_sq]
  have hnn : (0 : ℝ) ≤ ‖((Real.sqrt 2 : ℝ) : ℂ) • u - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • v‖ ^ 2 :=
    sq_nonneg _
  rw [norm_sub_sq (𝕜 := ℂ), norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
    mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    inner_smul_left, inner_smul_right, RCLike.re_to_complex] at hnn
  have hcoeff : starRingEnd ℂ ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [Complex.conj_ofReal]
    exact_mod_cast mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  rw [← mul_assoc, hcoeff, one_mul, huv, hu_sq, hv_sq] at hnn
  linarith

private theorem gao_one_step {Λ : Matrix ι ι ℂ} (hΛ : Λ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef)
    (ψ φ : EuclideanSpace ℂ ι) :
    let φ' : EuclideanSpace ℂ ι := WithLp.toLp 2 ((CFC.sqrt Λ).mulVec φ.ofLp)
    ‖ψ - φ'‖ ^ 2 - ‖ψ - φ‖ ^ 2 + (1 / 2 : ℝ) * (‖φ‖ ^ 2 - ‖φ'‖ ^ 2) ≤
      2 * (inner ℂ ψ (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec ψ.ofLp))).re := by
  intro φ'
  obtain ⟨hident, hdrop⟩ := gao_one_step_ident hΛ ψ φ
  have hcs := gao_one_step_young (posSemidef_one_sub_sqrt hΛ hΛ1) ψ φ
  have hR_le_Q : (inner ℂ φ (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec φ.ofLp))).re ≤
      (inner ℂ φ (WithLp.toLp 2 ((1 - Λ).mulVec φ.ofLp))).re := by
    have hQR_pos : ((1 - Λ) - (1 - CFC.sqrt Λ)).PosSemidef := by
      have : (1 - Λ) - (1 - CFC.sqrt Λ) = CFC.sqrt Λ - Λ := by abel
      rw [this]; exact posSemidef_sqrt_sub_self hΛ hΛ1
    have hnn := re_inner_mulVec_nonneg hQR_pos φ
    have hvec : WithLp.toLp 2 (((1 - Λ) - (1 - CFC.sqrt Λ)).mulVec φ.ofLp) =
        WithLp.toLp 2 ((1 - Λ).mulVec φ.ofLp) -
          WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec φ.ofLp) := by
      apply PiLp.ext; intro i; simp [sub_mulVec]
    rw [hvec, inner_sub_right, Complex.sub_re] at hnn
    linarith
  linarith

/-- **Pure-vector telescoping bound for sequential POVM measurements**: generalizing the
projective telescoping step of [Gao2015] to arbitrary POVM effects `0 ≤ Λ ≤ 1` via `CFC.sqrt`, for
any list `Λs` of POVM effects and any vector `ψ`, setting `ψ_out = (Λs.map CFC.sqrt).prod *ᵥ ψ`
(with right-to-left `List.prod` order: the last effect acts first and the head acts last, while
the right-hand sum is permutation-invariant),
`‖ψ - ψ_out‖² + (1/2)(‖ψ‖² - ‖ψ_out‖²) ≤ 2 ∑_{Λ ∈ Λs} Re ⟨ψ, (1 - √Λ) ψ⟩`. -/
theorem norm_sub_prod_sqrt_mulVec_sq_add_half_le (Λs : List (Matrix ι ι ℂ))
    (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef) (ψ : EuclideanSpace ℂ ι) :
    let ψ_out : EuclideanSpace ℂ ι :=
      WithLp.toLp 2 (((Λs.map CFC.sqrt).prod).mulVec ψ.ofLp)
    ‖ψ - ψ_out‖ ^ 2 + (1 / 2 : ℝ) * (‖ψ‖ ^ 2 - ‖ψ_out‖ ^ 2) ≤
      2 * (Λs.map fun Λ =>
        (inner ℂ ψ (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec ψ.ofLp))).re).sum := by
  induction Λs with
  | nil => simp [one_mulVec]
  | cons Λ rest ih =>
    dsimp only
    have hΛ := hΛs Λ (List.mem_cons_self ..)
    have hrest := ih fun M hM => hΛs M (List.mem_cons_of_mem Λ hM)
    dsimp only at hrest
    let φ : EuclideanSpace ℂ ι := WithLp.toLp 2 (((rest.map CFC.sqrt).prod).mulVec ψ.ofLp)
    let φ' : EuclideanSpace ℂ ι := WithLp.toLp 2 ((CFC.sqrt Λ).mulVec φ.ofLp)
    have hφ'_eq : WithLp.toLp 2 ((((Λ :: rest).map CFC.sqrt).prod).mulVec ψ.ofLp) = φ' := by
      apply PiLp.ext; intro i
      simp [φ', φ, List.map_cons, List.prod_cons, mulVec_mulVec]
    have hstep := gao_one_step hΛ.1 hΛ.2 ψ φ
    dsimp only at hstep
    rw [hφ'_eq]
    simp only [List.map_cons, List.sum_cons]
    linarith

private theorem hermitian_eq_sum_pureState {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    H = ∑ i : ι, ((hH.eigenvalues i : ℝ) : ℂ) • pureState (hH.eigenvectorBasis i) := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hspec : H = U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := hH.spectral_theorem
  ext a b
  have hab := congrFun (congrFun hspec a) b
  rw [hab]
  simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, pureState_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hva : U a i = (hH.eigenvectorBasis i).ofLp a := hH.eigenvectorUnitary_apply a i
  have hvb : U b i = (hH.eigenvectorBasis i).ofLp b := hH.eigenvectorUnitary_apply b i
  rw [hva, hvb]
  ring

omit [DecidableEq ι] in
private theorem mul_pureState_mul_conjTranspose (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    M * pureState ψ * Mᴴ = pureState (WithLp.toLp 2 (M.mulVec ψ.ofLp)) := by
  ext a b
  simp only [Matrix.mul_apply, pureState_apply, conjTranspose_apply, mulVec, dotProduct]
  rw [Finset.sum_mul]
  conv_lhs => arg 2; ext j; rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul]; ring

/-- **Quadratically sharp General-POVM Quantum Union Bound (square-root form)**: generalizing the
projective bound [Gao2015] to arbitrary POVM effects `0 ≤ Λ ≤ 1` via `CFC.sqrt`, for any density
matrix `ρ` and any list `Λs` of POVM effects, setting `M = (Λs.map CFC.sqrt).prod` (right-to-left
`List.prod` order; the failure sum on the right-hand side is permutation-invariant),
`1 - Re Tr(M ρ Mᴴ) ≤ 4 ∑_{Λ ∈ Λs} Re Tr((1 - √Λ) ρ)`. -/
theorem quantumUnionBound_sqrt_le {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef) :
    let M := (Λs.map CFC.sqrt).prod
    1 - (M * ρ * Mᴴ).trace.re ≤
      4 * (Λs.map fun Λ => ((1 - CFC.sqrt Λ) * ρ).trace.re).sum := by
  intro M
  let hH := hρ.posSemidef.isHermitian
  let v : ι → EuclideanSpace ℂ ι := fun i => hH.eigenvectorBasis i
  have hρ_decomp := hermitian_eq_sum_pureState hH
  have hsum_e : ∑ i : ι, hH.eigenvalues i = 1 := by
    rw [← trace_eq_sum_eigenvalues_re hH, hρ.trace_eq_one, Complex.one_re]
  have hLHS : 1 - (M * ρ * Mᴴ).trace.re =
      ∑ i : ι, hH.eigenvalues i * (‖v i‖ ^ 2 - ‖WithLp.toLp 2 (M.mulVec (v i).ofLp)‖ ^ 2) := by
    have hMρ : (M * ρ * Mᴴ).trace.re =
        ∑ i : ι, hH.eigenvalues i * ‖WithLp.toLp 2 (M.mulVec (v i).ofLp)‖ ^ 2 := by
      conv_lhs => rw [hρ_decomp]
      rw [Finset.mul_sum, Finset.sum_mul, trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        mul_pureState_mul_conjTranspose, trace_pureState]
      norm_cast
    rw [hMρ, ← hsum_e, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [hH.eigenvectorBasis.orthonormal.1 i]; ring
  have hRHS : (Λs.map fun Λ => ((1 - CFC.sqrt Λ) * ρ).trace.re).sum =
      ∑ i : ι, hH.eigenvalues i * (Λs.map fun Λ =>
        (inner ℂ (v i) (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec (v i).ofLp))).re).sum := by
    have hterm : ∀ Λ : Matrix ι ι ℂ, ((1 - CFC.sqrt Λ) * ρ).trace.re =
        ∑ i : ι, hH.eigenvalues i *
          (inner ℂ (v i) (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec (v i).ofLp))).re := fun Λ => by
      conv_lhs => rw [hρ_decomp]
      rw [Finset.mul_sum, trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, trace_mul_pureState_eq_inner]
    clear M hLHS hΛs
    induction Λs with
    | nil => simp
    | cons Λ rest ih =>
      simp only [List.map_cons, List.sum_cons, hterm Λ]
      rw [ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
  rw [hLHS, hRHS, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hpure := norm_sub_prod_sqrt_mulVec_sq_add_half_le Λs hΛs (v i)
  have hbound : ‖v i‖ ^ 2 - ‖WithLp.toLp 2 (M.mulVec (v i).ofLp)‖ ^ 2 ≤
      4 * (Λs.map fun Λ =>
        (inner ℂ (v i) (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec (v i).ofLp))).re).sum := by
    nlinarith [sq_nonneg ‖v i - WithLp.toLp 2 (M.mulVec (v i).ofLp)‖]
  linarith [mul_le_mul_of_nonneg_left hbound (hρ.posSemidef.eigenvalues_nonneg i)]

/-- **Quadratically sharp General-POVM Quantum Union Bound**: strengthening [Aaronson2006] and
generalizing [Gao2015] from orthogonal projectors to arbitrary POVM effects `0 ≤ Λ ≤ 1` via
`CFC.sqrt`, for any density matrix `ρ` and any list `Λs` of POVM effects, setting
`M = (Λs.map CFC.sqrt).prod` (right-to-left `List.prod` order: the last element acts first and the
head acts last, while the right-hand sum is permutation-invariant),
`1 - Re Tr(M ρ Mᴴ) ≤ 4 ∑_{Λ ∈ Λs} Re Tr((1 - Λ) ρ)`. -/
theorem quantumUnionBound_le {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef) :
    let M := (Λs.map CFC.sqrt).prod
    1 - (M * ρ * Mᴴ).trace.re ≤
      4 * (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum := by
  have h1 := quantumUnionBound_sqrt_le hρ Λs hΛs
  have h2 : (Λs.map fun Λ => ((1 - CFC.sqrt Λ) * ρ).trace.re).sum ≤
      (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum := by
    clear h1
    induction Λs with
    | nil => simp
    | cons Λ rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hΛ := hΛs Λ (List.mem_cons_self ..)
      have hle : ((1 - CFC.sqrt Λ) * ρ).trace.re ≤ ((1 - Λ) * ρ).trace.re := by
        have hnn := trace_mul_re_nonneg (posSemidef_sqrt_sub_self hΛ.1 hΛ.2) hρ.posSemidef
        have hsub : (1 - Λ) * ρ - (1 - CFC.sqrt Λ) * ρ = (CFC.sqrt Λ - Λ) * ρ := by
          rw [← sub_mul]; congr 1; abel
        rw [← hsub, trace_sub, Complex.sub_re] at hnn
        linarith
      exact add_le_add hle (ih fun M hM => hΛs M (List.mem_cons_of_mem Λ hM))
  linarith

/-- **Projective Quantum Union Bound** [Gao2015]: for any density matrix `ρ` and any list `Ps` of
orthogonal projectors (`Pᴴ = P`, `P * P = P`), where `Ps.prod` composes operators right-to-left
(the last projector acts first and the head acts last, while the failure sum is
permutation-invariant), `1 - Re Tr(Ps.prod * ρ * Ps.prodᴴ) ≤ 4 ∑_{P ∈ Ps} Re Tr((1 - P) ρ)`. -/
theorem quantumUnionBound_projector_le {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Ps : List (Matrix ι ι ℂ)) (hPs : ∀ P ∈ Ps, P.IsHermitian ∧ P * P = P) :
    1 - (Ps.prod * ρ * Ps.prodᴴ).trace.re ≤
      4 * (Ps.map fun P => ((1 - P) * ρ).trace.re).sum := by
  have hpos : ∀ P ∈ Ps, P.PosSemidef ∧ (1 - P).PosSemidef := fun P hP => by
    obtain ⟨hH, hidem⟩ := hPs P hP
    refine ⟨?_, ?_⟩
    · have : P = Pᴴ * P := by rw [hH.eq, hidem]
      rw [this]; exact posSemidef_conjTranspose_mul_self P
    · have h1H : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hH.eq]
      have : 1 - P = (1 - P)ᴴ * (1 - P) := by
        rw [h1H, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hidem]
        abel
      rw [this]; exact posSemidef_conjTranspose_mul_self (1 - P)
  have hmap : Ps.map CFC.sqrt = Ps := by
    induction Ps with
    | nil => rfl
    | cons P rest ih =>
      simp only [List.map_cons]
      have hP := hPs P (List.mem_cons_self ..)
      have hP_pos := (hpos P (List.mem_cons_self ..)).1
      rw [CFC.sqrt_unique hP.2 hP_pos.nonneg,
        ih (fun Q hQ => hPs Q (List.mem_cons_of_mem P hQ))
          (fun Q hQ => hpos Q (List.mem_cons_of_mem P hQ))]
  have h := quantumUnionBound_le hρ Ps hpos
  simpa only [hmap] using h

end

end Cslib.Quantum
