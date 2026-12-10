/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PsdRank
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.LinearAlgebra.UnitarySpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Completely positive semidefinite rank, realification, and 2-adic orthogonality

This module introduces the complex and real completely positive semidefinite (cpsd) cones
`CSPlusC`, `CSPlusR`, the corresponding cpsd-ranks `cpsdRankC`, `cpsdRankR`, the completely
positive cone `CPCone`, and the real asymmetric PSD rank `psdRankR` (bridged to `Matrix.psdRank`
and `Matrix.nonnegRank`).

## Main definitions

* `Cslib.LinearAlgebra.CpsdRank.HasCpsdFactorizationC`,
  `Cslib.LinearAlgebra.CpsdRank.HasCpsdFactorizationR`: complex and real cpsd factorizations.
* `Cslib.LinearAlgebra.CpsdRank.CSPlusC`, `Cslib.LinearAlgebra.CpsdRank.CSPlusR`: the complex and
  real completely positive semidefinite cones on `n × n` real matrices.
* `Cslib.LinearAlgebra.CpsdRank.cpsdRankC`, `Cslib.LinearAlgebra.CpsdRank.cpsdRankR`: complex and
  real cpsd-ranks valued in `ℕ∞`.
* `Cslib.LinearAlgebra.CpsdRank.CPCone`: the completely positive cone `{B * Bᵀ | B ≥ 0}`.
* `Cslib.LinearAlgebra.CpsdRank.HasRealPsdFactorization`,
  `Cslib.LinearAlgebra.CpsdRank.psdRankR`: real asymmetric PSD factorizations and rank.

## Main results

* `Cslib.LinearAlgebra.CpsdRank.cpsdRankC_le_cpsdRankR`,
  `Cslib.LinearAlgebra.CpsdRank.cpsdRankR_le_two_mul_cpsdRankC`,
  `Cslib.LinearAlgebra.CpsdRank.CSPlusR_eq_CSPlusC`: realification inequalities and cone equality.
* `Cslib.LinearAlgebra.CpsdRank.sum_smul_eq_zero_of_quad_eq_zero`,
  `Cslib.LinearAlgebra.CpsdRank.exists_isometry_of_hermitian_idempotent`,
  `Cslib.LinearAlgebra.CpsdRank.trace_eq_natCast_of_hermitian_idempotent`: Gram-enforced linear
  identities and Hermitian projection extraction over `RCLike`.
* `Cslib.LinearAlgebra.CpsdRank.three_pow_two_pow_mod`,
  `Cslib.LinearAlgebra.CpsdRank.two_pow_dvd_three_pow_sub_one_iff`,
  `Cslib.LinearAlgebra.CpsdRank.two_adic_cos_avg`: 2-adic lifting the exponent for base `3` and
  exact 2-adic cosine orthogonality.
* `Cslib.LinearAlgebra.CpsdRank.finrank_ge_of_unitary_cube_conj_C`,
  `Cslib.LinearAlgebra.CpsdRank.finrank_ge_of_unitary_cube_conj_R`: shared unitary/orthogonal
  dimension lower bounds from the conjugation relation `S U = U^3 S`.
-/

public section

namespace Cslib.LinearAlgebra.CpsdRank

open Matrix Finset
open scoped MatrixOrder ComplexOrder

/-! ### 1. CPSD factorizations, cones, ranks, and comparison notions -/

/-- A real matrix `M` has a **complex cpsd factorization** of size `d` if `M i j = Tr(P i * P j)`
for a family `P i` of `d × d` complex Hermitian positive semidefinite matrices. -/
@[expose] def HasCpsdFactorizationC {ι : Type*} (M : Matrix ι ι ℝ) (d : ℕ) : Prop :=
  ∃ P : ι → Matrix (Fin d) (Fin d) ℂ,
    (∀ i, (P i).PosSemidef) ∧ ∀ i j, (P i * P j).trace = (M i j : ℂ)

/-- A real matrix `M` has a **real cpsd factorization** of size `d` if `M i j = Tr(P i * P j)`
for a family `P i` of `d × d` real symmetric positive semidefinite matrices. -/
@[expose] def HasCpsdFactorizationR {ι : Type*} (M : Matrix ι ι ℝ) (d : ℕ) : Prop :=
  ∃ P : ι → Matrix (Fin d) (Fin d) ℝ,
    (∀ i, (P i).PosSemidef) ∧ ∀ i j, (P i * P j).trace = M i j

/-- The **complex completely positive semidefinite cone** `CS_{+,ℂ}^n`. -/
@[expose] def CSPlusC (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M | ∃ d : ℕ, HasCpsdFactorizationC M d}

/-- The **real completely positive semidefinite cone** `CS_{+,ℝ}^n`. -/
@[expose] def CSPlusR (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M | ∃ d : ℕ, HasCpsdFactorizationR M d}

/-- The **complex cpsd-rank** of `M`: the least `d : ℕ` admitting a complex cpsd factorization of
size `d`, or `⊤` if none exists. -/
noncomputable def cpsdRankC {ι : Type*} (M : Matrix ι ι ℝ) : ℕ∞ :=
  ⨅ d : {d : ℕ // HasCpsdFactorizationC M d}, (d.val : ℕ∞)

/-- The **real cpsd-rank** of `M`: the least `d : ℕ` admitting a real cpsd factorization of size
`d`, or `⊤` if none exists. -/
noncomputable def cpsdRankR {ι : Type*} (M : Matrix ι ι ℝ) : ℕ∞ :=
  ⨅ d : {d : ℕ // HasCpsdFactorizationR M d}, (d.val : ℕ∞)

/-- The **completely positive cone** `CP^n`: symmetric matrices of the form `B * Bᵀ` with `B ≥ 0`
entrywise. -/
@[expose] def CPCone (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M | ∃ (c : ℕ) (B : Matrix (Fin n) (Fin c) ℝ), (∀ i r, 0 ≤ B i r) ∧ M = B * Bᵀ}

/-- A real matrix `M` has a **real asymmetric PSD factorization** of size `d` if
`M i j = Tr(A i * B j)` for `d × d` real symmetric PSD matrices `A i`, `B j`. -/
@[expose] def HasRealPsdFactorization {m n : Type*} (M : Matrix m n ℝ) (d : ℕ) : Prop :=
  ∃ (A : m → Matrix (Fin d) (Fin d) ℝ) (B : n → Matrix (Fin d) (Fin d) ℝ),
    (∀ i, (A i).PosSemidef) ∧ (∀ j, (B j).PosSemidef) ∧ ∀ i j, (A i * B j).trace = M i j

/-- The **real asymmetric PSD rank** of `M`, valued in `ℕ∞`. -/
noncomputable def psdRankR {m n : Type*} (M : Matrix m n ℝ) : ℕ∞ :=
  ⨅ d : {d : ℕ // HasRealPsdFactorization M d}, (d.val : ℕ∞)

/-! ### 2. Padding, rank characterizations, and realification -/

private theorem posSemidef_pad {𝕜 : Type*} [RCLike 𝕜] {d d' : ℕ} (h : d ≤ d')
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.PosSemidef) :
    ((Matrix.fromBlocks A (0 : Matrix (Fin d) (Fin (d' - d)) 𝕜) 0 0).submatrix
      ((finCongr (Nat.add_sub_of_le h).symm).trans finSumFinEquiv.symm)
      ((finCongr (Nat.add_sub_of_le h).symm).trans finSumFinEquiv.symm)).PosSemidef := by
  refine PosSemidef.submatrix (Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩) _
  · ext a b
    cases a <;> cases b <;> simp only [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, star_zero]
    exact congrFun (congrFun hA.isHermitian.eq _) _
  · convert (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (x ∘ Sum.inl) using 1
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      mul_zero, Function.comp_apply]

private theorem trace_pad_mul {d d' : ℕ} {𝕜 : Type*} [CommRing 𝕜] (h : d ≤ d')
    (X Y : Matrix (Fin d) (Fin d) 𝕜) :
    let e : Fin d' ≃ Fin d ⊕ Fin (d' - d) :=
      (finCongr (Nat.add_sub_of_le h).symm).trans finSumFinEquiv.symm
    ((Matrix.fromBlocks X 0 0 0).submatrix e e *
      (Matrix.fromBlocks Y 0 0 0).submatrix e e).trace = (X * Y).trace := by
  intro e
  rw [Matrix.submatrix_mul_equiv,
    show ∀ Z : Matrix (Fin d ⊕ Fin (d' - d)) (Fin d ⊕ Fin (d' - d)) 𝕜,
      (Z.submatrix e e).trace = Z.trace from fun _ => Fintype.sum_equiv e _ _ fun _ => rfl,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.trace_fromBlocks,
    Matrix.trace_zero]

private theorem hasCpsd_pad {ι 𝕜 : Type*} [RCLike 𝕜] {M : Matrix ι ι ℝ} {d d' : ℕ} (h : d ≤ d')
    {P : ι → Matrix (Fin d) (Fin d) 𝕜} (hP : ∀ i, (P i).PosSemidef)
    (htr : ∀ i j, (P i * P j).trace = (M i j : 𝕜)) :
    ∃ Q : ι → Matrix (Fin d') (Fin d') 𝕜,
      (∀ i, (Q i).PosSemidef) ∧ ∀ i j, (Q i * Q j).trace = (M i j : 𝕜) :=
  let e : Fin d' ≃ Fin d ⊕ Fin (d' - d) :=
    (finCongr (Nat.add_sub_of_le h).symm).trans finSumFinEquiv.symm
  ⟨fun i => (Matrix.fromBlocks (P i) 0 0 0).submatrix e e,
    fun i => posSemidef_pad h (hP i), fun i j => (trace_pad_mul h (P i) (P j)).trans (htr i j)⟩

/-- Zero-padding enlarges a complex cpsd factorization to any `d' ≥ d`. -/
theorem HasCpsdFactorizationC.mono {ι : Type*} {M : Matrix ι ι ℝ} {d d' : ℕ} (h : d ≤ d')
    (hM : HasCpsdFactorizationC M d) : HasCpsdFactorizationC M d' :=
  let ⟨_, hP, htr⟩ := hM; hasCpsd_pad h hP htr

/-- Zero-padding enlarges a real cpsd factorization to any `d' ≥ d`. -/
theorem HasCpsdFactorizationR.mono {ι : Type*} {M : Matrix ι ι ℝ} {d d' : ℕ} (h : d ≤ d')
    (hM : HasCpsdFactorizationR M d) : HasCpsdFactorizationR M d' :=
  let ⟨_, hP, htr⟩ := hM; hasCpsd_pad h hP htr

theorem HasCpsdFactorizationC.cpsdRankC_le {ι : Type*} {M : Matrix ι ι ℝ} {d : ℕ}
    (h : HasCpsdFactorizationC M d) : cpsdRankC M ≤ d :=
  iInf_le (fun r : {r : ℕ // HasCpsdFactorizationC M r} => (r.val : ℕ∞)) ⟨d, h⟩

theorem le_cpsdRankC_iff {ι : Type*} {M : Matrix ι ι ℝ} {c : ℕ∞} :
    c ≤ cpsdRankC M ↔ ∀ d, HasCpsdFactorizationC M d → c ≤ d := by
  simp only [cpsdRankC, le_iInf_iff, Subtype.forall]

theorem cpsdRankC_le_iff {ι : Type*} {M : Matrix ι ι ℝ} {d : ℕ} :
    cpsdRankC M ≤ d ↔ HasCpsdFactorizationC M d :=
  ⟨fun h => let ⟨⟨_, hr⟩, hrd⟩ := ENat.iInf_natCast_le_natCast_iff.mp h; hr.mono hrd,
    fun h => h.cpsdRankC_le⟩

theorem HasCpsdFactorizationR.cpsdRankR_le {ι : Type*} {M : Matrix ι ι ℝ} {d : ℕ}
    (h : HasCpsdFactorizationR M d) : cpsdRankR M ≤ d :=
  iInf_le (fun r : {r : ℕ // HasCpsdFactorizationR M r} => (r.val : ℕ∞)) ⟨d, h⟩

theorem le_cpsdRankR_iff {ι : Type*} {M : Matrix ι ι ℝ} {c : ℕ∞} :
    c ≤ cpsdRankR M ↔ ∀ d, HasCpsdFactorizationR M d → c ≤ d := by
  simp only [cpsdRankR, le_iInf_iff, Subtype.forall]

theorem cpsdRankR_le_iff {ι : Type*} {M : Matrix ι ι ℝ} {d : ℕ} :
    cpsdRankR M ≤ d ↔ HasCpsdFactorizationR M d :=
  ⟨fun h => let ⟨⟨_, hr⟩, hrd⟩ := ENat.iInf_natCast_le_natCast_iff.mp h; hr.mono hrd,
    fun h => h.cpsdRankR_le⟩

theorem HasCpsdFactorizationC.isSymm {ι : Type*} {M : Matrix ι ι ℝ} {d : ℕ}
    (h : HasCpsdFactorizationC M d) : M.IsSymm := by
  obtain ⟨P, -, htr⟩ := h
  ext i j
  apply Complex.ofReal_injective
  rw [Matrix.transpose_apply, ← htr j i, ← htr i j, Matrix.trace_mul_comm]

theorem HasCpsdFactorizationR.isSymm {ι : Type*} {M : Matrix ι ι ℝ} {d : ℕ}
    (h : HasCpsdFactorizationR M d) : M.IsSymm := by
  obtain ⟨P, -, htr⟩ := h
  ext i j
  rw [Matrix.transpose_apply, ← htr j i, ← htr i j, Matrix.trace_mul_comm]

theorem HasCpsdFactorizationC.nonneg {ι : Type*} {M : Matrix ι ι ℝ} {d : ℕ}
    (h : HasCpsdFactorizationC M d) (i j : ι) : 0 ≤ M i j := by
  obtain ⟨P, hP, htr⟩ := h
  have hnn := (hP i).trace_mul_nonneg (hP j)
  rw [htr i j] at hnn
  exact (Complex.nonneg_iff.mp hnn).1

theorem HasCpsdFactorizationR.nonneg {ι : Type*} {M : Matrix ι ι ℝ} {d : ℕ}
    (h : HasCpsdFactorizationR M d) (i j : ι) : 0 ≤ M i j := by
  obtain ⟨P, hP, htr⟩ := h
  rw [← htr i j]
  exact (hP i).trace_mul_nonneg (hP j)

theorem HasCpsdFactorizationC.submatrix {ι ι' : Type*} {M : Matrix ι ι ℝ} {d : ℕ}
    (h : HasCpsdFactorizationC M d) (f : ι' → ι) :
    HasCpsdFactorizationC (M.submatrix f f) d := by
  obtain ⟨P, hP, htr⟩ := h
  exact ⟨fun i => P (f i), fun i => hP (f i), fun i j => htr (f i) (f j)⟩

theorem HasCpsdFactorizationR.submatrix {ι ι' : Type*} {M : Matrix ι ι ℝ} {d : ℕ}
    (h : HasCpsdFactorizationR M d) (f : ι' → ι) :
    HasCpsdFactorizationR (M.submatrix f f) d := by
  obtain ⟨P, hP, htr⟩ := h
  exact ⟨fun i => P (f i), fun i => hP (f i), fun i j => htr (f i) (f j)⟩

theorem cpsdRankC_submatrix_equiv {ι ι' : Type*} (M : Matrix ι ι ℝ) (e : ι' ≃ ι) :
    cpsdRankC (M.submatrix e e) = cpsdRankC M := by
  refine le_antisymm (le_cpsdRankC_iff.mpr fun d h => (h.submatrix e).cpsdRankC_le)
    (le_cpsdRankC_iff.mpr fun d h => ?_)
  have h' := h.submatrix e.symm
  simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using
    h'.cpsdRankC_le

theorem cpsdRankR_submatrix_equiv {ι ι' : Type*} (M : Matrix ι ι ℝ) (e : ι' ≃ ι) :
    cpsdRankR (M.submatrix e e) = cpsdRankR M := by
  refine le_antisymm (le_cpsdRankR_iff.mpr fun d h => (h.submatrix e).cpsdRankR_le)
    (le_cpsdRankR_iff.mpr fun d h => ?_)
  have h' := h.submatrix e.symm
  simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using
    h'.cpsdRankR_le

/-- Real symmetric PSD matrices embed into complex Hermitian PSD matrices via `Complex.ofReal`. -/
theorem posSemidef_map_ofReal {α : Type*} [Finite α] {A : Matrix α α ℝ} (hA : A.PosSemidef) :
    (A.map Complex.ofReal).PosSemidef := by
  have := Fintype.ofFinite α
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    have h := congrFun (congrFun hA.isHermitian.eq i) j
    simp only [Matrix.conjTranspose_apply, star_trivial] at h
    exact congrArg Complex.ofReal h
  · have hre : ∀ x : α → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x) := fun x =>
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x
    have hsym : ∀ i j, A i j = A j i := fun i j => by
      have h := congrFun (congrFun hA.isHermitian.eq j) i
      simpa only [Matrix.conjTranspose_apply, star_trivial] using h
    have hexp : star z ⬝ᵥ (A.map Complex.ofReal *ᵥ z) =
        (((fun i => (z i).re) ⬝ᵥ (A *ᵥ fun i => (z i).re) +
          (fun i => (z i).im) ⬝ᵥ (A *ᵥ fun i => (z i).im) : ℝ) : ℂ) := by
      have hcancel :
          (∑ i : α, ∑ j : α, A i j * ((z i).re * (z j).im - (z i).im * (z j).re)) = 0 := by
        have hswap :
            (∑ i : α, ∑ j : α, A i j * ((z i).re * (z j).im)) =
              ∑ i : α, ∑ j : α, A i j * ((z i).im * (z j).re) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hsym j i]; ring
        simp only [mul_sub, Finset.sum_sub_distrib, hswap, sub_self]
      apply Complex.ext
      · simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
          Complex.re_sum, Finset.mul_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
          neg_mul, sub_neg_eq_add, ← Finset.sum_add_distrib]
      · simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
          Complex.im_sum, Finset.mul_sum, Complex.mul_im, Complex.mul_re, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
          neg_mul]
        simpa only [← hcancel] using Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
    rw [hexp]
    exact Complex.nonneg_iff.mpr ⟨add_nonneg (hre _) (hre _), rfl⟩

/-- Every real cpsd factorization is a complex cpsd factorization of the same size. -/
theorem HasCpsdFactorizationR.hasCpsdFactorizationC {ι : Type*} {M : Matrix ι ι ℝ} {d : ℕ}
    (h : HasCpsdFactorizationR M d) : HasCpsdFactorizationC M d := by
  obtain ⟨P, hP, htr⟩ := h
  refine ⟨fun i => (P i).map Complex.ofReal, fun i => posSemidef_map_ofReal (hP i), fun i j => ?_⟩
  have hmul : (P i).map Complex.ofReal * (P j).map Complex.ofReal =
      (P i * P j).map Complex.ofReal := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hmul, ← htr i j]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Complex.ofReal_sum]

theorem cpsdRankC_le_cpsdRankR {ι : Type*} (M : Matrix ι ι ℝ) :
    cpsdRankC M ≤ cpsdRankR M :=
  le_cpsdRankR_iff.mpr fun _ h => h.hasCpsdFactorizationC.cpsdRankC_le

/-- Realification `Φ(A + iB) = (1 / √2) * [[A, -B], [B, A]]` of a complex matrix. -/
@[expose] noncomputable def realify {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  let e : Fin (2 * d) ≃ Fin d ⊕ Fin d :=
    (finCongr (two_mul d)).trans finSumFinEquiv.symm
  (Real.sqrt 2)⁻¹ •
    (Matrix.fromBlocks (X.map Complex.re) (-(X.map Complex.im))
      (X.map Complex.im) (X.map Complex.re)).submatrix e e

private theorem realify_posSemidef {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosSemidef) :
    (realify X).PosSemidef := by
  have hXh : ∀ a b, (X a b).re = (X b a).re ∧ (X a b).im = -(X b a).im := fun a b => by
    have h := congrFun (congrFun hX.isHermitian.eq a) b
    rw [Matrix.conjTranspose_apply, Complex.star_def] at h
    exact ⟨by simpa only [Complex.conj_re] using congrArg Complex.re h.symm,
      by simpa only [Complex.conj_im] using congrArg Complex.im h.symm⟩
  let B : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.fromBlocks (X.map Complex.re) (-(X.map Complex.im))
      (X.map Complex.im) (X.map Complex.re)
  have hB : B.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun y => ?_⟩
    · ext a b
      cases a <;> cases b <;> simp only [B, Matrix.conjTranspose_apply, star_trivial,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.map_apply]
      · exact (hXh _ _).1.symm
      · exact (hXh _ _).2
      · rw [(hXh _ _).2, neg_neg]
      · exact (hXh _ _).1.symm
    · let z : Fin d → ℂ := fun i => ⟨y (Sum.inl i), y (Sum.inr i)⟩
      have hquad : y ⬝ᵥ (B *ᵥ y) = (star z ⬝ᵥ (X *ᵥ z)).re := by
        simp only [B, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply,
          Complex.star_def, Complex.re_sum, Finset.mul_sum, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
          Matrix.map_apply, z]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hstar_y : star y = y := rfl
      rw [hstar_y, hquad]
      exact (Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg z)).1
  exact (hB.submatrix _).smul (inv_nonneg.mpr (Real.sqrt_nonneg 2))

private theorem trace_realify_mul {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (realify X * realify Y).trace = (X * Y).trace.re := by
  let e : Fin (2 * d) ≃ Fin d ⊕ Fin d :=
    (finCongr (two_mul d)).trans finSumFinEquiv.symm
  let BX : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.fromBlocks (X.map Complex.re) (-(X.map Complex.im))
      (X.map Complex.im) (X.map Complex.re)
  let BY : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.fromBlocks (Y.map Complex.re) (-(Y.map Complex.im))
      (Y.map Complex.im) (Y.map Complex.re)
  change ((Real.sqrt 2)⁻¹ • BX.submatrix e e * ((Real.sqrt 2)⁻¹ • BY.submatrix e e)).trace = _
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
    ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Matrix.submatrix_mul_equiv,
    show ((BX * BY).submatrix e e).trace = (BX * BY).trace from
      Fintype.sum_equiv e _ _ fun _ => rfl]
  simp only [BX, BY, Matrix.fromBlocks_multiply, Matrix.trace_fromBlocks, Matrix.trace_add,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg]
  have htr : ((X.map Complex.re * Y.map Complex.re).trace -
      (X.map Complex.im * Y.map Complex.im).trace) = (X * Y).trace.re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply,
      Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]
  have _ := hX; have _ := hY
  linarith [htr]

/-- Realification turns any `d × d` complex cpsd factorization into a `2d × 2d` real cpsd
factorization. -/
theorem HasCpsdFactorizationC.hasCpsdFactorizationR_two_mul {ι : Type*} {M : Matrix ι ι ℝ}
    {d : ℕ} (h : HasCpsdFactorizationC M d) : HasCpsdFactorizationR M (2 * d) := by
  obtain ⟨P, hP, htr⟩ := h
  refine ⟨fun i => realify (P i), fun i => realify_posSemidef (hP i), fun i j => ?_⟩
  rw [trace_realify_mul (hP i).isHermitian (hP j).isHermitian, htr i j, Complex.ofReal_re]

/-- Universal realification ceiling: `cpsdRankR M ≤ 2 * cpsdRankC M`. -/
theorem cpsdRankR_le_two_mul_cpsdRankC {ι : Type*} (M : Matrix ι ι ℝ) :
    cpsdRankR M ≤ 2 * cpsdRankC M := by
  by_cases htop : cpsdRankC M = ⊤
  · rw [htop, ENat.mul_top (by norm_num)]; exact le_top
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp htop
    have hfac : HasCpsdFactorizationC M d := cpsdRankC_le_iff.mp hd.symm.le
    rw [← hd]
    exact_mod_cast hfac.hasCpsdFactorizationR_two_mul.cpsdRankR_le

/-- As subsets of `S^n(ℝ)`, the real and complex cpsd cones coincide. -/
theorem CSPlusR_eq_CSPlusC (n : ℕ) : CSPlusR n = CSPlusC n := by
  ext M
  exact ⟨fun ⟨d, h⟩ => ⟨d, h.hasCpsdFactorizationC⟩,
    fun ⟨d, h⟩ => ⟨2 * d, h.hasCpsdFactorizationR_two_mul⟩⟩

/-- Complex PSD rank is at most real PSD rank. -/
theorem psdRank_le_psdRankR {m n : Type*} (M : Matrix m n ℝ) :
    M.psdRank ≤ psdRankR M := by
  refine le_iInf fun ⟨d, A, B, hA, hB, htr⟩ => ?_
  refine (Matrix.psdRank_le_iff).mpr ⟨fun i => (A i).map Complex.ofReal,
    fun j => (B j).map Complex.ofReal,
    fun i => posSemidef_map_ofReal (hA i), fun j => posSemidef_map_ofReal (hB j), fun i j => ?_⟩
  have hmul : (A i).map Complex.ofReal * (B j).map Complex.ofReal =
      (A i * B j).map Complex.ofReal := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hmul, ← htr i j]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Complex.ofReal_sum]

/-- Real asymmetric PSD rank is at most nonnegative rank. -/
theorem psdRankR_le_nonnegRank {m n : Type*} (M : Matrix m n ℝ) :
    psdRankR M ≤ M.nonnegRank := by
  refine Matrix.le_nonnegRank_iff.mpr fun r ⟨T, U, hT, hU, hTU⟩ => ?_
  have hfac : HasRealPsdFactorization M r := by
    refine ⟨fun i => Matrix.diagonal (fun k => T i k),
      fun j => Matrix.diagonal (fun k => U k j),
      fun i => Matrix.PosSemidef.diagonal (fun k => hT i k),
      fun j => Matrix.PosSemidef.diagonal (fun k => hU k j), fun i j => ?_⟩
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, ← hTU, Matrix.mul_apply]
  exact iInf_le (fun d : {d : ℕ // HasRealPsdFactorization M d} => (d.val : ℕ∞)) ⟨r, hfac⟩

/-- For any entrywise nonnegative matrix, real asymmetric PSD rank is at most the row count. -/
theorem psdRankR_le_card_height {m n : Type*} [Fintype m] {M : Matrix m n ℝ}
    (hM : ∀ i j, 0 ≤ M i j) : psdRankR M ≤ Fintype.card m :=
  (psdRankR_le_nonnegRank M).trans (Matrix.nonnegRank_le_card_height hM)

/-! ### 3. Lemma 1: Gram-enforced linear identities and spectral projection extraction -/

private theorem trace_sum_smul_mul_self {ι α 𝕜 : Type*} [Fintype ι] [Fintype α] [RCLike 𝕜]
    {P : ι → Matrix α α 𝕜} {M : Matrix ι ι ℝ}
    (hGram : ∀ i j, (P i * P j).trace = (M i j : 𝕜)) (β : ι → ℝ) :
    ((∑ i, (β i : 𝕜) • P i) * (∑ j, (β j : 𝕜) • P j)).trace =
      ((β ⬝ᵥ (M *ᵥ β) : ℝ) : 𝕜) := by
  rw [Finset.sum_mul, Matrix.trace_sum]
  have hterm : ∑ i, ((β i : 𝕜) • P i * ∑ j, (β j : 𝕜) • P j).trace =
      ∑ i, ∑ j, ((β i * (M i j * β j) : ℝ) : 𝕜) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hGram i j,
      smul_eq_mul, smul_eq_mul]
    push_cast; ring
  rw [hterm]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, map_sum]

/-- Lemma 1(2): For Hermitian matrices `P i` whose Hilbert-Schmidt Gram matrix is `M`, any real
null vector `β` of `M` yields the exact matrix linear relation `∑ i, β i • P i = 0`. -/
theorem sum_smul_eq_zero_of_quad_eq_zero {ι α 𝕜 : Type*} [Fintype ι] [Fintype α] [RCLike 𝕜]
    {P : ι → Matrix α α 𝕜} {M : Matrix ι ι ℝ}
    (hHerm : ∀ i, (P i).IsHermitian)
    (hGram : ∀ i j, (P i * P j).trace = (M i j : 𝕜))
    {β : ι → ℝ} (hquad : β ⬝ᵥ (M *ᵥ β) = 0) :
    ∑ i, (β i : 𝕜) • P i = 0 := by
  set X : Matrix α α 𝕜 := ∑ i, (β i : 𝕜) • P i
  have hXh : X.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal, (hHerm i).eq]
  have htr : (Xᴴ * X).trace = 0 := by
    rw [hXh.eq, trace_sum_smul_mul_self hGram β, hquad, RCLike.ofReal_zero]
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr

/-- A real linear relation among matrices `Y i` whose Hilbert-Schmidt Gram matrix is `M`
forces the quadratic form `β ⬝ᵥ (M *ᵥ β)` to vanish. -/
theorem quad_eq_zero_of_sum_smul_eq_zero {ι α 𝕜 : Type*} [Fintype ι] [Fintype α] [RCLike 𝕜]
    {Y : ι → Matrix α α 𝕜} {M : Matrix ι ι ℝ}
    (hGram : ∀ i j, (Y i * Y j).trace = (M i j : 𝕜))
    {β : ι → ℝ} (hcan : ∑ i, (β i : 𝕜) • Y i = 0) :
    β ⬝ᵥ (M *ᵥ β) = 0 := by
  have htr := trace_sum_smul_mul_self hGram β
  rw [hcan, Matrix.zero_mul, Matrix.trace_zero] at htr
  exact RCLike.ofReal_injective (htr.symm.trans (RCLike.ofReal_zero).symm)

/-- Transfer any real linear relation from a reference matrix family `Y` to any Hermitian family
`X` with the same Hilbert-Schmidt Gram matrix `M`. -/
theorem sum_smul_eq_zero_of_gram_eq {ι α β 𝕜₁ 𝕜₂ : Type*} [Fintype ι] [Fintype α] [Fintype β]
    [RCLike 𝕜₁] [RCLike 𝕜₂]
    {Y : ι → Matrix α α 𝕜₁} {X : ι → Matrix β β 𝕜₂} {M : Matrix ι ι ℝ}
    (hY : ∀ i j, (Y i * Y j).trace = (M i j : 𝕜₁))
    (hHerm : ∀ i, (X i).IsHermitian)
    (hX : ∀ i j, (X i * X j).trace = (M i j : 𝕜₂))
    {c : ι → ℝ} (hcan : ∑ i, (c i : 𝕜₁) • Y i = 0) :
    ∑ i, (c i : 𝕜₂) • X i = 0 :=
  sum_smul_eq_zero_of_quad_eq_zero hHerm hX (quad_eq_zero_of_sum_smul_eq_zero hY hcan)

/-- If a PSD matrix has zero `i`-th diagonal entry, then its `i`-th row and column vanish. -/
theorem posSemidef_zero_row_col_of_diag_eq_zero {α 𝕜 : Type*} [Finite α]
    [RCLike 𝕜] {A : Matrix α α 𝕜} (hA : A.PosSemidef) {i : α} (hi : A i i = 0) :
    (∀ j, A i j = 0) ∧ (∀ j, A j i = 0) := by
  have := Fintype.ofFinite α
  classical
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.star_eq_conjTranspose] at hC
  have hcol0 : ∀ k, C k i = 0 := by
    have hdiag : ∑ k, star (C k i) * C k i = 0 := by
      have := congrFun (congrFun hC i) i
      rw [hi, Matrix.mul_apply] at this
      simpa only [Matrix.conjTranspose_apply] using this.symm
    have hre : ∑ k, ‖C k i‖ ^ 2 = 0 := by
      have h1 := congrArg RCLike.re hdiag
      rw [map_zero, map_sum] at h1
      refine (Finset.sum_congr rfl fun k _ => ?_).symm.trans h1
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖C k i‖).mp hre
    intro k
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hsq k (Finset.mem_univ k)))
  have hcolA : ∀ j, A j i = 0 := fun j => by
    rw [hC, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [hcol0 k, mul_zero]
  have hrowA : ∀ j, A i j = 0 := fun j => by
    have h := congrFun (congrFun hA.isHermitian.eq i) j
    rw [Matrix.conjTranspose_apply, hcolA j, star_zero] at h
    exact h.symm
  exact ⟨hrowA, hcolA⟩

/-- A vector `v` over `𝕜` with `star v ⬝ᵥ v = 0` vanishes identically. -/
theorem vec_eq_zero_of_star_dotProduct_eq_zero {α 𝕜 : Type*} [Fintype α] [RCLike 𝕜]
    {v : α → 𝕜} (hv : star v ⬝ᵥ v = 0) : v = 0 := by
  have hre : ∑ k, ‖v k‖ ^ 2 = 0 := by
    have h1 := congrArg RCLike.re hv
    rw [map_zero, dotProduct, map_sum] at h1
    refine (Finset.sum_congr rfl fun k _ => ?_).symm.trans h1
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖v k‖).mp hre
  exact funext fun k => norm_eq_zero.mp (sq_eq_zero_iff.mp (hsq k (Finset.mem_univ k)))

/-- If `A` is PSD and `star x ⬝ᵥ (A *ᵥ x) = 0`, then `A *ᵥ x = 0`. -/
theorem posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero {α 𝕜 : Type*} [Fintype α] [RCLike 𝕜]
    {A : Matrix α α 𝕜} (hA : A.PosSemidef) {x : α → 𝕜} (hx : star x ⬝ᵥ (A *ᵥ x) = 0) :
    A *ᵥ x = 0 := by
  classical
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.star_eq_conjTranspose] at hC
  have hCx : C *ᵥ x = 0 := vec_eq_zero_of_star_dotProduct_eq_zero (by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← hC,
      ← Matrix.dotProduct_mulVec]
    exact hx)
  rw [hC, ← Matrix.mulVec_mulVec, hCx, Matrix.mulVec_zero]

/-- Any matrix commuting with a real diagonal matrix commutes with every diagonal function of its
diagonal entries. -/
theorem commute_diagonal_comp_of_commute_diagonal {α 𝕜 : Type*} [Fintype α] [DecidableEq α]
    [RCLike 𝕜] {A : Matrix α α 𝕜} {μ : α → ℝ}
    (hcomm : A * Matrix.diagonal (fun i => (μ i : 𝕜)) =
      Matrix.diagonal (fun i => (μ i : 𝕜)) * A) (f : ℝ → 𝕜) :
    A * Matrix.diagonal (fun i => f (μ i)) = Matrix.diagonal (fun i => f (μ i)) * A := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : μ i = μ j
  · rw [hij, mul_comm]
  · have hEntry := congrFun (congrFun hcomm i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hEntry
    have hdiff : ((μ j : 𝕜) - (μ i : 𝕜)) * A i j = 0 := by
      linear_combination (mul_comm (A i j) (μ j : 𝕜)).symm.trans hEntry
    have hne : ((μ j : 𝕜) - (μ i : 𝕜)) ≠ 0 := by
      intro h0
      exact hij (RCLike.ofReal_injective (sub_eq_zero.mp h0)).symm
    have hAij : A i j = 0 := (mul_eq_zero.mp hdiff).resolve_left hne
    rw [hAij, zero_mul, mul_zero]

/-- A Hermitian idempotent matrix `P` over `RCLike 𝕜` factors as `B * Bᴴ` for a rectangular
isometry `B : Matrix α (Fin r) 𝕜` with `Bᴴ * B = 1` and `P.trace = r`. -/
theorem exists_isometry_of_hermitian_idempotent {α 𝕜 : Type*} [Fintype α]
    [RCLike 𝕜] {P : Matrix α α 𝕜} (hH : P.IsHermitian) (hIdem : P * P = P) :
    ∃ (r : ℕ) (B : Matrix α (Fin r) 𝕜),
      Bᴴ * B = 1 ∧ B * Bᴴ = P ∧ P.trace = (r : 𝕜) := by
  classical
  let U : Matrix α α 𝕜 := hH.eigenvectorUnitary
  let μ : α → ℝ := hH.eigenvalues
  have hU1 : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hU2 : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  have hspec : P = U * Matrix.diagonal (fun i => (μ i : 𝕜)) * Uᴴ := by
    conv_lhs => rw [hH.spectral_theorem]
    simp only [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
  have hμ01 : ∀ i, μ i = 0 ∨ μ i = 1 := by
    intro i
    have hdiag : Matrix.diagonal (fun j => ((μ j * μ j : ℝ) : 𝕜)) =
        Matrix.diagonal (fun j => (μ j : 𝕜)) := by
      have h1 : Uᴴ * (P * P) * U = Uᴴ * P * U := by rw [hIdem]
      have h2 : Uᴴ * P * U = Matrix.diagonal (fun j => (μ j : 𝕜)) := by
        rw [hspec]
        calc
          Uᴴ * (U * Matrix.diagonal (fun j => (μ j : 𝕜)) * Uᴴ) * U
              = (Uᴴ * U) * Matrix.diagonal (fun j => (μ j : 𝕜)) * (Uᴴ * U) := by
                  simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun j => (μ j : 𝕜)) := by
                  rw [hU1, Matrix.one_mul, Matrix.mul_one]
      have h3 : Uᴴ * (P * P) * U = (Uᴴ * P * U) * (Uᴴ * P * U) := by
        calc
          Uᴴ * (P * P) * U = Uᴴ * P * 1 * P * U := by simp only [Matrix.mul_assoc, Matrix.mul_one]
          _ = Uᴴ * P * (U * Uᴴ) * P * U := by rw [hU2]
          _ = (Uᴴ * P * U) * (Uᴴ * P * U) := by simp only [Matrix.mul_assoc]
      rw [h3, h2, Matrix.diagonal_mul_diagonal] at h1
      simpa only [map_mul] using h1
    have hi := congrFun (congrFun hdiag i) i
    simp only [Matrix.diagonal_apply_eq] at hi
    have hreal : μ i * μ i = μ i := RCLike.ofReal_injective hi
    have hfac : μ i * (μ i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  let T := {i : α // μ i = 1}
  let r : ℕ := Fintype.card T
  let e : T ≃ Fin r := Fintype.equivFin T
  let B : Matrix α (Fin r) 𝕜 := Matrix.of fun a k => U a (e.symm k).val
  have hBB1 : Bᴴ * B = 1 := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B, Matrix.of_apply, Matrix.one_apply]
    have hUkl := congrFun (congrFun hU1 (e.symm k).val) (e.symm l).val
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hUkl
    rw [hUkl]
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte]
    · have hne : (e.symm k).val ≠ (e.symm l).val := fun h => hkl (e.symm.injective (Subtype.ext h))
      simp only [hkl, hne, ↓reduceIte]
  have hBB2 : B * Bᴴ = P := by
    rw [hspec]
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, B, Matrix.of_apply]
    rw [← Fintype.sum_equiv e (fun x : T => U a x.val * star (U b x.val))
      (fun k : Fin r => U a (e.symm k).val * star (U b (e.symm k).val))
      (fun x => by simp only [Equiv.symm_apply_apply])]
    have hsub : (∑ x : T, U a x.val * star (U b x.val)) =
        ∑ i ∈ Finset.univ.filter (fun i : α => μ i = 1), U a i * star (U b i) := by
      exact (Finset.sum_subtype (Finset.univ.filter fun i : α => μ i = 1)
        (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (fun i => U a i * star (U b i))).symm
    rw [hsub]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : α => μ i = 1)
      (fun i => U a i * (μ i : 𝕜) * star (U b i))]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : α => ¬ μ i = 1),
        U a i * (μ i : 𝕜) * star (U b i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : μ i ≠ 1 := (Finset.mem_filter.mp hi).2
      have h0 : μ i = 0 := (hμ01 i).resolve_right hne
      rw [h0, RCLike.ofReal_zero, mul_zero, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : μ i = 1 := (Finset.mem_filter.mp hi).2
    rw [h1, RCLike.ofReal_one, mul_one]
  refine ⟨r, B, hBB1, hBB2, ?_⟩
  rw [← hBB2, Matrix.trace_mul_comm, hBB1, Matrix.trace_one, Fintype.card_fin]

/-- The trace of any Hermitian projection is a nonnegative integer (cast to `𝕜`). -/
theorem trace_eq_natCast_of_hermitian_idempotent {α 𝕜 : Type*} [Fintype α]
    [RCLike 𝕜] {P : Matrix α α 𝕜} (hH : P.IsHermitian) (hIdem : P * P = P) :
    ∃ r : ℕ, P.trace = (r : 𝕜) := by
  obtain ⟨r, -, -, -, htr⟩ := exists_isometry_of_hermitian_idempotent hH hIdem
  exact ⟨r, htr⟩

/-- Spectral compression context for a PSD matrix `E : Matrix (Fin d) (Fin d) 𝕜`: diagonalizes `E`
via its unitary eigenbasis, restricts to its strictly positive eigenspace `S`, and whitens by
`D = E_S^{-1/2}`. -/
structure SpectralSupport {d : ℕ} {𝕜 : Type*} [RCLike 𝕜] (E : Matrix (Fin d) (Fin d) 𝕜) where
  /-- Index type of nonzero eigenvalues of `E`. -/
  S : Type
  [fintypeS : Fintype S]
  [decEqS : DecidableEq S]
  /-- Unitary matrix diagonalizing `E`. -/
  U : Matrix (Fin d) (Fin d) 𝕜
  /-- Strictly positive eigenvalues of `E` on `S`. -/
  μ : S → ℝ
  /-- Embedding of `S` into `Fin d`. -/
  emb : S ↪ Fin d
  hU1 : Uᴴ * U = 1
  hU2 : U * Uᴴ = 1
  hμ_pos : ∀ i : S, 0 < μ i
  hE_diag : ∀ a b : Fin d, (Uᴴ * E * U) a b =
    if h : ∃ i : S, emb i = a then if a = b then (μ h.choose : 𝕜) else 0 else 0
  hcard : Fintype.card S ≤ d

attribute [instance] SpectralSupport.fintypeS SpectralSupport.decEqS

/-- Construct the spectral support of any PSD matrix `E`. -/
@[expose] noncomputable def SpectralSupport.ofPosSemidef {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {E : Matrix (Fin d) (Fin d) 𝕜} (hE : E.PosSemidef) : SpectralSupport E := by
  classical
  let U : Matrix (Fin d) (Fin d) 𝕜 := hE.isHermitian.eigenvectorUnitary
  let ev : Fin d → ℝ := hE.isHermitian.eigenvalues
  have hU1 : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hU2 : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  have hdiag : Uᴴ * E * U = Matrix.diagonal (fun a => (ev a : 𝕜)) := by
    have hs := hE.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simpa only [U, ev, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, Matrix.mul_assoc] using hs
  refine
    { S := {a : Fin d // ev a ≠ 0}
      U := U
      μ := fun i => ev i.val
      emb := Function.Embedding.subtype _
      hU1 := hU1
      hU2 := hU2
      hμ_pos := fun i => lt_of_le_of_ne (hE.eigenvalues_nonneg i.val) i.property.symm
      hE_diag := fun a b => ?_
      hcard := by
        simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun a : Fin d => ev a ≠ 0) }
  rw [hdiag]
  by_cases ha : ∃ i : {x : Fin d // ev x ≠ 0}, i.val = a
  · simp only [Function.Embedding.subtype_apply, ha, ↓reduceDIte]
    have hc : ha.choose.val = a := ha.choose_spec
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, Matrix.diagonal_apply_eq, hc]
    · rw [ite_eq_right hab, Matrix.diagonal_apply_ne _ hab]
  · simp only [Function.Embedding.subtype_apply, ha, ↓reduceDIte]
    have h0 : ev a = 0 := by
      by_contra hne
      exact ha ⟨⟨a, hne⟩, rfl⟩
    by_cases hab : a = b
    · subst hab; rw [Matrix.diagonal_apply_eq, h0, RCLike.ofReal_zero]
    · rw [Matrix.diagonal_apply_ne _ hab]

namespace SpectralSupport

variable {d : ℕ} {𝕜 : Type*} [RCLike 𝕜] {E : Matrix (Fin d) (Fin d) 𝕜}

/-- Positive diagonal restriction `E_S` of `E` to its support `S`. -/
noncomputable def ES (sp : SpectralSupport E) : Matrix sp.S sp.S 𝕜 :=
  Matrix.diagonal (fun i => (sp.μ i : 𝕜))

/-- Whitening diagonal matrix `D = E_S^{-1/2}`. -/
noncomputable def invSqrt (sp : SpectralSupport E) : Matrix sp.S sp.S 𝕜 :=
  Matrix.diagonal (fun i => (((Real.sqrt (sp.μ i))⁻¹ : ℝ) : 𝕜))

/-- Restriction of a `d × d` matrix to the support coordinates `S` in the eigenbasis `U`. -/
noncomputable def restrict (sp : SpectralSupport E) (X : Matrix (Fin d) (Fin d) 𝕜) :
    Matrix sp.S sp.S 𝕜 :=
  (sp.Uᴴ * X * sp.U).submatrix sp.emb sp.emb

/-- Whitened operator `E_S^{-1/2} (X|_S) E_S^{-1/2}`. -/
noncomputable def whiten (sp : SpectralSupport E) (X : Matrix (Fin d) (Fin d) 𝕜) :
    Matrix sp.S sp.S 𝕜 :=
  sp.invSqrt * sp.restrict X * sp.invSqrt

/-- Predicate stating that `Uᴴ * X * U` is supported strictly on `S × S`. -/
def SupportedOn (sp : SpectralSupport E) (X : Matrix (Fin d) (Fin d) 𝕜) : Prop :=
  ∀ a b : Fin d, (¬ ∃ i : sp.S, sp.emb i = a) ∨ (¬ ∃ j : sp.S, sp.emb j = b) →
    (sp.Uᴴ * X * sp.U) a b = 0

theorem invSqrt_isHermitian (sp : SpectralSupport E) : sp.invSqrt.IsHermitian := by
  ext i j
  simp only [invSqrt, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : j = i
  · subst h; rw [ite_eq_left rfl, RCLike.star_def, RCLike.conj_ofReal]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

theorem invSqrt_mul_ES_mul_invSqrt (sp : SpectralSupport E) :
    sp.invSqrt * sp.ES * sp.invSqrt = 1 := by
  ext i j
  simp only [invSqrt, ES, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hpos := sp.hμ_pos i
    have hreal : (Real.sqrt (sp.μ i))⁻¹ * sp.μ i * (Real.sqrt (sp.μ i))⁻¹ = 1 := by
      have h1 : (Real.sqrt (sp.μ i))⁻¹ * (Real.sqrt (sp.μ i))⁻¹ = (sp.μ i)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hpos.le]
      calc
        (Real.sqrt (sp.μ i))⁻¹ * sp.μ i * (Real.sqrt (sp.μ i))⁻¹
            = sp.μ i * ((Real.sqrt (sp.μ i))⁻¹ * (Real.sqrt (sp.μ i))⁻¹) := by ring
        _ = sp.μ i * (sp.μ i)⁻¹ := by rw [h1]
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    have hc := congrArg (RCLike.ofReal (K := 𝕜)) hreal
    simpa only [RCLike.ofReal_mul, RCLike.ofReal_one] using hc
  · rw [ite_eq_right h, ite_eq_right h]

theorem restrict_E (sp : SpectralSupport E) : sp.restrict E = sp.ES := by
  ext i j
  simp only [restrict, Matrix.submatrix_apply, ES, Matrix.diagonal_apply, sp.hE_diag]
  have hi : ∃ k : sp.S, sp.emb k = sp.emb i := ⟨i, rfl⟩
  have hch : hi.choose = i := sp.emb.injective hi.choose_spec
  simp only [hi, ↓reduceDIte, hch]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
  · have hne : sp.emb i ≠ sp.emb j := fun h => hij (sp.emb.injective h)
    simp only [hij, hne, ↓reduceIte]

theorem whiten_E (sp : SpectralSupport E) : sp.whiten E = 1 := by
  rw [whiten, sp.restrict_E, sp.invSqrt_mul_ES_mul_invSqrt]

theorem supportedOn_E (sp : SpectralSupport E) : sp.SupportedOn E := by
  intro a b h
  rw [sp.hE_diag a b]
  rcases h with ha | hb
  · simp only [ha, ↓reduceDIte]
  · by_cases ha : ∃ i : sp.S, sp.emb i = a
    · have hab : a ≠ b := fun hEq => hb (hEq ▸ ha)
      simp only [ha, hab, ↓reduceDIte, ↓reduceIte]
    · simp only [ha, ↓reduceDIte]

theorem supportedOn_of_add_eq_smul (sp : SpectralSupport E) {A B : Matrix (Fin d) (Fin d) 𝕜}
    {c : ℝ} (hc : 0 < c) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hsum : A + B = (c : 𝕜) • E) :
    sp.SupportedOn A ∧ sp.SupportedOn B := by
  have hA' : (sp.Uᴴ * A * sp.U).PosSemidef := hA.conjTranspose_mul_mul_same sp.U
  have hB' : (sp.Uᴴ * B * sp.U).PosSemidef := hB.conjTranspose_mul_mul_same sp.U
  have hsum' : sp.Uᴴ * A * sp.U + sp.Uᴴ * B * sp.U = (c : 𝕜) • (sp.Uᴴ * E * sp.U) := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, hsum, Matrix.mul_smul, Matrix.smul_mul]
  have hdiag0 : ∀ a : Fin d, (¬ ∃ i : sp.S, sp.emb i = a) →
      (sp.Uᴴ * A * sp.U) a a = 0 ∧ (sp.Uᴴ * B * sp.U) a a = 0 := by
    intro a ha
    have hE0 : (sp.Uᴴ * E * sp.U) a a = 0 := sp.supportedOn_E a a (Or.inl ha)
    have hadd0 : (sp.Uᴴ * A * sp.U) a a + (sp.Uᴴ * B * sp.U) a a = 0 := by
      have h := congrFun (congrFun hsum' a) a
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hE0, mul_zero] at h
      exact h
    have hA0 : 0 ≤ (sp.Uᴴ * A * sp.U) a a := hA'.diag_nonneg
    have hB0 : 0 ≤ (sp.Uᴴ * B * sp.U) a a := hB'.diag_nonneg
    have hA_re := RCLike.nonneg_iff.mp hA0
    have hB_re := RCLike.nonneg_iff.mp hB0
    have hsum_re :
        RCLike.re ((sp.Uᴴ * A * sp.U) a a) + RCLike.re ((sp.Uᴴ * B * sp.U) a a) = 0 := by
      simpa only [map_add, map_zero] using congrArg RCLike.re hadd0
    have hreA : RCLike.re ((sp.Uᴴ * A * sp.U) a a) = 0 := by linarith
    have hreB : RCLike.re ((sp.Uᴴ * B * sp.U) a a) = 0 := by linarith
    constructor
    · exact RCLike.ext (by rw [hreA, map_zero]) (by rw [hA_re.2, map_zero])
    · exact RCLike.ext (by rw [hreB, map_zero]) (by rw [hB_re.2, map_zero])
  have _ := hc
  constructor
  · intro a b hab
    rcases hab with ha | hb
    · exact (posSemidef_zero_row_col_of_diag_eq_zero hA' (hdiag0 a ha).1).1 b
    · exact (posSemidef_zero_row_col_of_diag_eq_zero hA' (hdiag0 b hb).1).2 a
  · intro a b hab
    rcases hab with ha | hb
    · exact (posSemidef_zero_row_col_of_diag_eq_zero hB' (hdiag0 a ha).2).1 b
    · exact (posSemidef_zero_row_col_of_diag_eq_zero hB' (hdiag0 b hb).2).2 a

theorem restrict_add (sp : SpectralSupport E) (X Y : Matrix (Fin d) (Fin d) 𝕜) :
    sp.restrict (X + Y) = sp.restrict X + sp.restrict Y := by
  ext i j
  simp only [restrict, Matrix.submatrix_apply, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]

theorem restrict_sub (sp : SpectralSupport E) (X Y : Matrix (Fin d) (Fin d) 𝕜) :
    sp.restrict (X - Y) = sp.restrict X - sp.restrict Y := by
  ext i j
  simp only [restrict, Matrix.submatrix_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]

theorem restrict_smul (sp : SpectralSupport E) (c : 𝕜) (X : Matrix (Fin d) (Fin d) 𝕜) :
    sp.restrict (c • X) = c • sp.restrict X := by
  ext i j
  simp only [restrict, Matrix.submatrix_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]

theorem restrict_zero (sp : SpectralSupport E) : sp.restrict 0 = 0 := by
  ext i j
  simp only [restrict, Matrix.submatrix_apply, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]

theorem restrict_posSemidef (sp : SpectralSupport E) {X : Matrix (Fin d) (Fin d) 𝕜}
    (hX : X.PosSemidef) : (sp.restrict X).PosSemidef :=
  (hX.conjTranspose_mul_mul_same sp.U).submatrix sp.emb

theorem restrict_isHermitian (sp : SpectralSupport E) {X : Matrix (Fin d) (Fin d) 𝕜}
    (hX : X.IsHermitian) : (sp.restrict X).IsHermitian := by
  ext i j
  simp only [restrict, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  have h1 : (sp.Uᴴ * X * sp.U)ᴴ = sp.Uᴴ * X * sp.U := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX.eq,
      Matrix.mul_assoc]
  exact congrFun (congrFun h1 (sp.emb i)) (sp.emb j)

theorem whiten_add (sp : SpectralSupport E) (X Y : Matrix (Fin d) (Fin d) 𝕜) :
    sp.whiten (X + Y) = sp.whiten X + sp.whiten Y := by
  simp only [whiten, restrict_add, Matrix.mul_add, Matrix.add_mul]

theorem whiten_sub (sp : SpectralSupport E) (X Y : Matrix (Fin d) (Fin d) 𝕜) :
    sp.whiten (X - Y) = sp.whiten X - sp.whiten Y := by
  simp only [whiten, restrict_sub, Matrix.mul_sub, Matrix.sub_mul]

theorem whiten_zero (sp : SpectralSupport E) : sp.whiten 0 = 0 := by
  rw [whiten, sp.restrict_zero, Matrix.mul_zero, Matrix.zero_mul]

theorem supportedOn_sub (sp : SpectralSupport E) {X Y : Matrix (Fin d) (Fin d) 𝕜}
    (hX : sp.SupportedOn X) (hY : sp.SupportedOn Y) : sp.SupportedOn (X - Y) := by
  intro a b hab
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hX a b hab, hY a b hab, sub_self]

theorem whiten_smul (sp : SpectralSupport E) (c : 𝕜) (X : Matrix (Fin d) (Fin d) 𝕜) :
    sp.whiten (c • X) = c • sp.whiten X := by
  simp only [whiten, restrict_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem whiten_posSemidef (sp : SpectralSupport E) {X : Matrix (Fin d) (Fin d) 𝕜}
    (hX : X.PosSemidef) : (sp.whiten X).PosSemidef := by
  simpa only [whiten, sp.invSqrt_isHermitian.eq] using
    (sp.restrict_posSemidef hX).conjTranspose_mul_mul_same sp.invSqrt

theorem whiten_isHermitian (sp : SpectralSupport E) {X : Matrix (Fin d) (Fin d) 𝕜}
    (hX : X.IsHermitian) : (sp.whiten X).IsHermitian := by
  rw [Matrix.IsHermitian, whiten, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    sp.invSqrt_isHermitian.eq, (sp.restrict_isHermitian hX).eq, Matrix.mul_assoc]

private theorem conj_mul_eq (sp : SpectralSupport E) (X Y : Matrix (Fin d) (Fin d) 𝕜) :
    sp.Uᴴ * (X * Y) * sp.U = (sp.Uᴴ * X * sp.U) * (sp.Uᴴ * Y * sp.U) := by
  calc
    sp.Uᴴ * (X * Y) * sp.U = sp.Uᴴ * X * 1 * Y * sp.U := by
        simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = sp.Uᴴ * X * (sp.U * sp.Uᴴ) * Y * sp.U := by rw [sp.hU2]
    _ = (sp.Uᴴ * X * sp.U) * (sp.Uᴴ * Y * sp.U) := by simp only [Matrix.mul_assoc]

theorem restrict_mul_of_supportedOn_left (sp : SpectralSupport E)
    {X Y : Matrix (Fin d) (Fin d) 𝕜} (hX : sp.SupportedOn X) :
    sp.restrict (X * Y) = sp.restrict X * sp.restrict Y := by
  ext i j
  simp only [restrict, Matrix.submatrix_apply]
  rw [sp.conj_mul_eq X Y, Matrix.mul_apply, Matrix.mul_apply]
  exact (Fintype.sum_of_injective sp.emb sp.emb.injective _ _
    (fun a ha => by
      rw [hX (sp.emb i) a (Or.inr (by simpa only [Set.mem_range] using ha)), zero_mul])
    (fun _ => rfl)).symm

theorem restrict_mul_of_supportedOn_right (sp : SpectralSupport E)
    {X Y : Matrix (Fin d) (Fin d) 𝕜} (hY : sp.SupportedOn Y) :
    sp.restrict (X * Y) = sp.restrict X * sp.restrict Y := by
  ext i j
  simp only [restrict, Matrix.submatrix_apply]
  rw [sp.conj_mul_eq X Y, Matrix.mul_apply, Matrix.mul_apply]
  exact (Fintype.sum_of_injective sp.emb sp.emb.injective _ _
    (fun a ha => by
      rw [hY a (sp.emb j) (Or.inl (by simpa only [Set.mem_range] using ha)), mul_zero])
    (fun _ => rfl)).symm

theorem supportedOn_eq_zero_iff_whiten (sp : SpectralSupport E)
    {X : Matrix (Fin d) (Fin d) 𝕜} (hX : sp.SupportedOn X) :
    X = 0 ↔ sp.whiten X = 0 := by
  constructor
  · intro h; subst h; rw [whiten, sp.restrict_zero, Matrix.mul_zero, Matrix.zero_mul]
  · intro h
    have hres : sp.restrict X = 0 := by
      have h1 : sp.ES * (sp.invSqrt * sp.whiten X * sp.invSqrt) * sp.ES = 0 := by
        rw [h, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]
      have h2 : sp.ES * sp.invSqrt * sp.invSqrt = 1 := by
        rw [Matrix.mul_assoc, ← sp.invSqrt_mul_ES_mul_invSqrt]
        ext i j; simp only [ES, invSqrt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; ring
        · simp only [hij, ↓reduceIte]
      have h3 : sp.invSqrt * sp.invSqrt * sp.ES = 1 := by
        rw [← sp.invSqrt_mul_ES_mul_invSqrt]
        ext i j; simp only [ES, invSqrt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; ring
        · simp only [hij, ↓reduceIte]
      have h4 : sp.ES * (sp.invSqrt * sp.whiten X * sp.invSqrt) * sp.ES = sp.restrict X := by
        simp only [whiten]
        calc
          sp.ES * (sp.invSqrt * (sp.invSqrt * sp.restrict X * sp.invSqrt) * sp.invSqrt) * sp.ES
              = (sp.ES * sp.invSqrt * sp.invSqrt) * sp.restrict X *
                  (sp.invSqrt * sp.invSqrt * sp.ES) := by simp only [Matrix.mul_assoc]
          _ = sp.restrict X := by rw [h2, h3, Matrix.one_mul, Matrix.mul_one]
      rw [← h4, h1]
    have hU : sp.Uᴴ * X * sp.U = 0 := by
      ext a b
      by_cases ha : ∃ i : sp.S, sp.emb i = a
      · by_cases hb : ∃ j : sp.S, sp.emb j = b
        · obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
          exact congrFun (congrFun hres i) j
        · exact hX a b (Or.inr hb)
      · exact hX a b (Or.inl ha)
    calc
      X = 1 * X * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (sp.U * sp.Uᴴ) * X * (sp.U * sp.Uᴴ) := by rw [sp.hU2]
      _ = sp.U * (sp.Uᴴ * X * sp.U) * sp.Uᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hU, Matrix.mul_zero, Matrix.zero_mul]

/-- If `X` is supported on `S` and commutes with `E`, then `whiten X` commutes with `ES`. -/
theorem whiten_commute_ES (sp : SpectralSupport E) {X : Matrix (Fin d) (Fin d) 𝕜}
    (hX : sp.SupportedOn X) (hcomm : X * E = E * X) :
    sp.whiten X * sp.ES = sp.ES * sp.whiten X := by
  have hr : sp.restrict X * sp.ES = sp.ES * sp.restrict X := by
    rw [← sp.restrict_E, ← sp.restrict_mul_of_supportedOn_left hX,
      ← sp.restrict_mul_of_supportedOn_right hX, hcomm]
  have hDE : sp.invSqrt * sp.ES = sp.ES * sp.invSqrt := by
    ext i j; simp only [invSqrt, ES, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]; ring
    · simp only [h, ↓reduceIte]
  simp only [whiten]
  calc
    sp.invSqrt * sp.restrict X * sp.invSqrt * sp.ES
        = sp.invSqrt * sp.restrict X * (sp.invSqrt * sp.ES) := by simp only [Matrix.mul_assoc]
    _ = sp.invSqrt * (sp.restrict X * sp.ES) * sp.invSqrt := by
        rw [hDE]; simp only [Matrix.mul_assoc]
    _ = sp.invSqrt * (sp.ES * sp.restrict X) * sp.invSqrt := by rw [hr]
    _ = (sp.invSqrt * sp.ES) * sp.restrict X * sp.invSqrt := by simp only [Matrix.mul_assoc]
    _ = sp.ES * (sp.invSqrt * sp.restrict X * sp.invSqrt) := by
        rw [hDE]; simp only [Matrix.mul_assoc]

private theorem restrict_comm_invSqrt (sp : SpectralSupport E) {X : Matrix (Fin d) (Fin d) 𝕜}
    (hX : sp.SupportedOn X) (hcomm : X * E = E * X) :
    sp.restrict X * sp.invSqrt = sp.invSqrt * sp.restrict X := by
  have hr : sp.restrict X * sp.ES = sp.ES * sp.restrict X := by
    rw [← sp.restrict_E, ← sp.restrict_mul_of_supportedOn_left hX,
      ← sp.restrict_mul_of_supportedOn_right hX, hcomm]
  exact commute_diagonal_comp_of_commute_diagonal hr (fun t => (((Real.sqrt t)⁻¹ : ℝ) : 𝕜))

theorem whiten_mul_eq_zero_of_mul_eq_zero (sp : SpectralSupport E) {X Y : Matrix (Fin d) (Fin d) 𝕜}
    (hX : sp.SupportedOn X) (hY : sp.SupportedOn Y)
    (hcommX : X * E = E * X) (hcommY : Y * E = E * Y) (hmul : X * Y = 0) :
    sp.whiten X * sp.whiten Y = 0 := by
  have hDX := sp.restrict_comm_invSqrt hX hcommX
  have hDY := sp.restrict_comm_invSqrt hY hcommY
  have hrXY : sp.restrict X * sp.restrict Y = 0 := by
    rw [← sp.restrict_mul_of_supportedOn_left hX, hmul, sp.restrict_zero]
  simp only [whiten]
  calc
    sp.invSqrt * sp.restrict X * sp.invSqrt * (sp.invSqrt * sp.restrict Y * sp.invSqrt)
        = sp.invSqrt * (sp.restrict X * sp.invSqrt) *
            (sp.invSqrt * sp.restrict Y) * sp.invSqrt := by simp only [Matrix.mul_assoc]
    _ = sp.invSqrt * (sp.invSqrt * sp.restrict X) *
            (sp.restrict Y * sp.invSqrt) * sp.invSqrt := by rw [hDX, ← hDY]
    _ = sp.invSqrt * sp.invSqrt * (sp.restrict X * sp.restrict Y) *
            sp.invSqrt * sp.invSqrt := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hrXY, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]

/-- Lemma 1(3) in spectral support coordinates: if `A + B = c • E` (`c > 0`) with `A, B` PSD and
`Tr(A * B) = 0`, then `A` and `B` are supported on `S`, commute with `E`, and `(1/c) • whiten A`,
`(1/c) • whiten B` are complementary Hermitian projections summing to `1`. -/
theorem complementary_projections (sp : SpectralSupport E) {A B : Matrix (Fin d) (Fin d) 𝕜}
    {c : ℝ} (hc : 0 < c) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hsum : A + B = (c : 𝕜) • E) (horth : (A * B).trace = 0) :
    sp.SupportedOn A ∧ sp.SupportedOn B ∧
      A * E = E * A ∧ B * E = E * B ∧
      let PA := ((c : 𝕜)⁻¹) • sp.whiten A
      let PB := ((c : 𝕜)⁻¹) • sp.whiten B
      PA.IsHermitian ∧ PB.IsHermitian ∧
      PA + PB = 1 ∧ PA * PB = 0 ∧ PA * PA = PA ∧ PB * PB = PB := by
  have hAB0 : A * B = 0 := (hA.trace_mul_eq_zero_iff hB).mp horth
  have hBA0 : B * A = 0 := by
    have h := congrArg Matrix.conjTranspose hAB0
    rwa [Matrix.conjTranspose_mul, hA.isHermitian.eq, hB.isHermitian.eq,
      Matrix.conjTranspose_zero] at h
  have hc_ne : (c : 𝕜) ≠ 0 := by
    intro h0; exact hc.ne' (RCLike.ofReal_injective (h0.trans (map_zero _).symm))
  have hAE : A * E = E * A := by
    apply smul_right_injective (Matrix (Fin d) (Fin d) 𝕜) hc_ne
    dsimp only
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, ← hsum, Matrix.mul_add, Matrix.add_mul,
      hAB0, hBA0, add_zero]
  have hBE : B * E = E * B := by
    have hB_eq : B = (c : 𝕜) • E - A := eq_sub_of_add_eq' hsum
    rw [hB_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hAE]
  obtain ⟨hsupA, hsupB⟩ := sp.supportedOn_of_add_eq_smul hc hA hB hsum
  have hmul0 : sp.whiten A * sp.whiten B = 0 :=
    sp.whiten_mul_eq_zero_of_mul_eq_zero hsupA hsupB hAE hBE hAB0
  have hPsum : ((c : 𝕜)⁻¹) • sp.whiten A + ((c : 𝕜)⁻¹) • sp.whiten B = 1 := by
    rw [← smul_add, ← sp.whiten_add, hsum, sp.whiten_smul, sp.whiten_E, smul_smul,
      inv_mul_cancel₀ hc_ne, one_smul]
  have hPAB : (((c : 𝕜)⁻¹) • sp.whiten A) * (((c : 𝕜)⁻¹) • sp.whiten B) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hmul0, smul_zero, smul_zero]
  have hHermA : (((c : 𝕜)⁻¹) • sp.whiten A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, map_inv₀,
      RCLike.conj_ofReal, (sp.whiten_isHermitian hA.isHermitian).eq]
  have hHermB : (((c : 𝕜)⁻¹) • sp.whiten B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, map_inv₀,
      RCLike.conj_ofReal, (sp.whiten_isHermitian hB.isHermitian).eq]
  have hPBA : (((c : 𝕜)⁻¹) • sp.whiten B) * (((c : 𝕜)⁻¹) • sp.whiten A) = 0 := by
    have h := congrArg Matrix.conjTranspose hPAB
    rwa [Matrix.conjTranspose_mul, hHermA.eq, hHermB.eq, Matrix.conjTranspose_zero] at h
  have hPA2 : (((c : 𝕜)⁻¹) • sp.whiten A) * (((c : 𝕜)⁻¹) • sp.whiten A) =
      ((c : 𝕜)⁻¹) • sp.whiten A := by
    simpa only [Matrix.mul_add, hPAB, add_zero, Matrix.mul_one] using
      congrArg ((((c : 𝕜)⁻¹) • sp.whiten A) * ·) hPsum
  have hPB2 : (((c : 𝕜)⁻¹) • sp.whiten B) * (((c : 𝕜)⁻¹) • sp.whiten B) =
      ((c : 𝕜)⁻¹) • sp.whiten B := by
    simpa only [Matrix.mul_add, hPBA, zero_add, Matrix.mul_one] using
      congrArg ((((c : 𝕜)⁻¹) • sp.whiten B) * ·) hPsum
  exact ⟨hsupA, hsupB, hAE, hBE, hHermA, hHermB, hPsum, hPAB, hPA2, hPB2⟩

end SpectralSupport

/-! ### 4. Lemma 3: 2-adic lifting the exponent and exact cosine orthogonality -/

/-- Lemma 3(1), LTE step: for every `s ≥ 1`, `3^(2^s) ≡ 1 + 2^(s+2) [MOD 2^(s+3)]`. -/
theorem three_pow_two_pow_mod : ∀ s : ℕ, 1 ≤ s →
    3 ^ (2 ^ s) % 2 ^ (s + 3) = 1 + 2 ^ (s + 2) := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    obtain ⟨q, hq⟩ : ∃ q : ℕ, 3 ^ (2 ^ s) = 1 + 2 ^ (s + 2) * (2 * q + 1) := by
      set q := 3 ^ (2 ^ s) / 2 ^ (s + 3)
      refine ⟨q, ?_⟩
      have hdm : 2 ^ (s + 3) * q + 3 ^ (2 ^ s) % 2 ^ (s + 3) = 3 ^ (2 ^ s) :=
        Nat.div_add_mod (3 ^ (2 ^ s)) (2 ^ (s + 3))
      rw [ih] at hdm
      have hpow : 2 ^ (s + 3) = 2 ^ (s + 2) * 2 := by rw [pow_succ]
      rw [hpow] at hdm
      linarith
    have hsq : 3 ^ (2 ^ (s + 1)) =
        (1 + 2 ^ (s + 3)) + 2 ^ (s + 4) * (q + 2 ^ s * (2 * q + 1) ^ 2) := by
      have hp1 : 3 ^ (2 ^ (s + 1)) = (3 ^ (2 ^ s)) ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [hp1, hq]
      have h21 : 2 ^ (s + 3) = 2 * 2 ^ (s + 2) := by rw [pow_succ]; ring
      have h22 : 2 ^ (s + 4) = 2 * 2 ^ (s + 3) := by rw [pow_succ]; ring
      have h23 : (2 ^ (s + 2)) ^ 2 = 2 ^ (s + 4) * 2 ^ s := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      calc
        (1 + 2 ^ (s + 2) * (2 * q + 1)) ^ 2
            = 1 + 2 * 2 ^ (s + 2) * (2 * q + 1) + (2 ^ (s + 2)) ^ 2 * (2 * q + 1) ^ 2 := by ring
        _ = 1 + 2 ^ (s + 3) * (2 * q + 1) + 2 ^ (s + 4) * 2 ^ s * (2 * q + 1) ^ 2 := by
            rw [← h21, h23]
        _ = (1 + 2 ^ (s + 3)) + (2 * 2 ^ (s + 3)) * q + 2 ^ (s + 4) * 2 ^ s * (2 * q + 1) ^ 2 := by
            ring
        _ = (1 + 2 ^ (s + 3)) + 2 ^ (s + 4) * (q + 2 ^ s * (2 * q + 1) ^ 2) := by
            rw [← h22]; ring
    rw [show s + 1 + 3 = s + 4 by omega, show s + 1 + 2 = s + 3 by omega, hsq,
      Nat.add_mul_mod_self_left]
    refine Nat.mod_eq_of_lt ?_
    have hge : 2 ≤ 2 ^ (s + 3) := by
      have : 2 ^ 1 ≤ 2 ^ (s + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa only [pow_one] using this
    rw [show 2 ^ (s + 4) = 2 * 2 ^ (s + 3) by rw [pow_succ]; ring]
    omega

/-- For `h ≥ 3`, `3^(2^(h-2)) ≡ 1 [MOD 2^h]`. -/
theorem three_pow_two_pow_sub_two_mod {h : ℕ} (hh : 3 ≤ h) :
    3 ^ (2 ^ (h - 2)) % 2 ^ h = 1 := by
  by_cases h3 : h = 3
  · subst h3; decide
  · have hmod := three_pow_two_pow_mod (h - 2) (by omega)
    have heq1 : h - 2 + 3 = h + 1 := by omega
    have heq2 : h - 2 + 2 = h := by omega
    rw [heq1, heq2] at hmod
    have hdvd : 2 ^ h ∣ 2 ^ (h + 1) := ⟨2, by rw [pow_succ]⟩
    have h1 := Nat.mod_mod_of_dvd (3 ^ (2 ^ (h - 2))) hdvd
    rw [hmod] at h1
    rw [← h1, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by
      have : 2 ^ 1 ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)

/-- For `h ≥ 3`, `3^(2^(h-3)) % 2^h ≠ 1`. -/
theorem three_pow_two_pow_sub_three_mod_ne_one {h : ℕ} (hh : 3 ≤ h) :
    3 ^ (2 ^ (h - 3)) % 2 ^ h ≠ 1 := by
  by_cases h3 : h = 3
  · subst h3; decide
  · have hmod := three_pow_two_pow_mod (h - 3) (by omega)
    have heq1 : h - 3 + 3 = h := by omega
    rw [heq1] at hmod
    rw [hmod]
    have hpos : 0 < 2 ^ (h - 3 + 2) := Nat.pos_of_ne_zero (by positivity)
    omega

/-- For `h ≥ 3`, `2^h ∣ (3^t - 1)` iff `2^(h-2) ∣ t`. -/
theorem two_pow_dvd_three_pow_sub_one_iff {h t : ℕ} (hh : 3 ≤ h) :
    2 ^ h ∣ 3 ^ t - 1 ↔ 2 ^ (h - 2) ∣ t := by
  have hmod_iff (m : ℕ) : 2 ^ h ∣ 3 ^ m - 1 ↔ 3 ^ m % 2 ^ h = 1 := by
    have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1 < 2 ^ h := by
      have : 2 ^ 1 ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    constructor
    · intro ⟨k, hk⟩
      have heq : 3 ^ m = 1 + 2 ^ h * k := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    · intro hm
      refine ⟨3 ^ m / 2 ^ h, ?_⟩
      have hdm := Nat.div_add_mod (3 ^ m) (2 ^ h)
      omega
  rw [hmod_iff]
  let u : (ZMod (2 ^ h))ˣ := ZMod.unitOfCoprime 3
    ((Nat.coprime_pow_right_iff (by omega : 0 < h) 3 2).mpr (by decide))
  have hu_val (m : ℕ) : ((u ^ m : (ZMod (2 ^ h))ˣ) : ZMod (2 ^ h)) =
      ((3 ^ m : ℕ) : ZMod (2 ^ h)) := by
    simp only [Units.val_pow_eq_pow_val, u, ZMod.coe_unitOfCoprime, Nat.cast_pow, Nat.cast_ofNat]
  have hu_one_iff (m : ℕ) : u ^ m = 1 ↔ 3 ^ m % 2 ^ h = 1 := by
    rw [Units.ext_iff, hu_val, Units.val_one]
    have : NeZero (2 ^ h) := ⟨by positivity⟩
    have h1lt : 1 < 2 ^ h := by
      have : 2 ^ 1 ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [show (1 : ZMod (2 ^ h)) = ((1 : ℕ) : ZMod (2 ^ h)) by simp only [Nat.cast_one],
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h1lt]
  rw [← hu_one_iff, orderOf_dvd_iff_pow_eq_one.symm]
  have hord : orderOf u = 2 ^ (h - 2) := by
    have hdvd : orderOf u ∣ 2 ^ (h - 2) :=
      orderOf_dvd_iff_pow_eq_one.mpr ((hu_one_iff _).mpr (three_pow_two_pow_sub_two_mod hh))
    obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    by_cases hlt : j < h - 2
    · exfalso
      have hdiv_half : 2 ^ j ∣ 2 ^ (h - 3) := Nat.pow_dvd_pow 2 (by omega)
      have h1 : u ^ (2 ^ (h - 3)) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (hjeq ▸ hdiv_half)
      exact three_pow_two_pow_sub_three_mod_ne_one hh ((hu_one_iff _).mp h1)
    · have : j = h - 2 := by omega
      rw [hjeq, this]
  rw [hord]

/-- For every `t`, `3^t % 8 ∈ {1, 3}`, so `8 ∤ (3^t + 3^t')` for all `t, t'`. -/
theorem three_pow_mod_eight (t : ℕ) : 3 ^ t % 8 = 1 ∨ 3 ^ t % 8 = 3 := by
  induction t with
  | zero => left; decide
  | succ t ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> [right; left] <;> decide

theorem not_eight_dvd_three_pow_add (t t' : ℕ) : ¬ (8 ∣ 3 ^ t + 3 ^ t') := by
  intro ⟨k, hk⟩
  have h1 := three_pow_mod_eight t
  have h2 := three_pow_mod_eight t'
  have hsum : (3 ^ t + 3 ^ t') % 8 = 0 := by omega
  rw [Nat.add_mod] at hsum
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

private theorem not_two_dvd_mul_of_odd {a b : ℤ} (ha : ¬ (2 : ℤ) ∣ a) (hb : ¬ (2 : ℤ) ∣ b) :
    ¬ (2 : ℤ) ∣ a * b := by
  intro ⟨k, hk⟩
  have h1 : a % 2 = 1 := by omega
  have h2 : b % 2 = 1 := by omega
  have h3 : (a * b) % 2 = 0 := by omega
  rw [Int.mul_emod, h1, h2] at h3
  omega

private theorem exists_two_pow_mul_odd (r : ℤ) (hr : r ≠ 0) :
    ∃ (a : ℕ) (u : ℤ), ¬ (2 : ℤ) ∣ u ∧ r = ((2 ^ a : ℕ) : ℤ) * u := by
  suffices ∀ (n : ℕ) (r : ℤ), r.natAbs = n → r ≠ 0 →
      ∃ (a : ℕ) (u : ℤ), ¬ (2 : ℤ) ∣ u ∧ r = ((2 ^ a : ℕ) : ℤ) * u from
    this r.natAbs r rfl hr
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro r hna hr
    by_cases h2 : (2 : ℤ) ∣ r
    · obtain ⟨q, hq⟩ := h2
      have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hr hq
      have hq_lt : q.natAbs < n := by
        have hmul : r.natAbs = 2 * q.natAbs := by
          rw [hq, Int.natAbs_mul]; rfl
        have hpos : 0 < q.natAbs := Int.natAbs_pos.mpr hq_ne
        omega
      obtain ⟨a, u, hu, hqu⟩ := ih q.natAbs hq_lt q rfl hq_ne
      refine ⟨a + 1, u, hu, ?_⟩
      rw [hq, hqu, pow_succ]
      push_cast; ring
    · exact ⟨0, r, h2, by simp only [pow_zero, Nat.cast_one, one_mul]⟩

private theorem cos_two_pi_mul_int_div_two_pow_congr {h : ℕ} {a b : ℤ}
    (hdiv : ((2 ^ h : ℕ) : ℤ) ∣ a - b) :
    Real.cos (2 * Real.pi * (a : ℝ) / (2 : ℝ) ^ h) =
      Real.cos (2 * Real.pi * (b : ℝ) / (2 : ℝ) ^ h) := by
  obtain ⟨k, hk⟩ := hdiv
  have h2 : ((2 : ℝ) ^ h) ≠ 0 := by positivity
  have harg : 2 * Real.pi * (a : ℝ) / (2 : ℝ) ^ h =
      2 * Real.pi * (b : ℝ) / (2 : ℝ) ^ h + (k : ℝ) * (2 * Real.pi) := by
    have ha : (a : ℝ) = (b : ℝ) + (2 : ℝ) ^ h * (k : ℝ) := by
      have := congrArg (Int.cast : ℤ → ℝ) hk
      push_cast at this
      linarith
    rw [ha]; field_simp [h2]
  rw [harg, Real.cos_add_int_mul_two_pi]

private theorem cos_two_pi_odd_div_four (u : ℤ) (hu : ¬ (2 : ℤ) ∣ u) :
    Real.cos (2 * Real.pi * (u : ℝ) / (2 : ℝ) ^ 2) = 0 := by
  have hodd : ∃ k : ℤ, u = 2 * k + 1 := by
    refine ⟨u / 2, ?_⟩; omega
  obtain ⟨k, rfl⟩ := hodd
  have harg : 2 * Real.pi * ((2 * k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ 2 =
      Real.pi / 2 + (k : ℝ) * Real.pi := by
    push_cast; ring
  rw [harg, Real.cos_add_int_mul_pi, Real.cos_pi_div_two]
  ring

private theorem not_two_dvd_three_pow (t : ℕ) : ¬ ((2 : ℤ) ∣ (3 : ℤ) ^ t) := by
  intro hd
  have h2 : 2 ∣ 3 ^ t := by exact_mod_cast hd
  have hcop : Nat.Coprime 2 (3 ^ t) := Nat.Coprime.pow_right t (by decide)
  exact (by decide : ¬ 2 ∣ 1) (hcop.dvd_of_dvd_mul_left (by simpa only [mul_one] using h2))

private theorem two_pi_mul_two_pow_pred_div {h : ℕ} (hh : 1 ≤ h) :
    2 * Real.pi * (((2 ^ (h - 1) : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ h = Real.pi := by
  have hpow : (2 : ℝ) ^ h = (2 : ℝ) ^ (h - 1) * 2 := by
    conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ]
  have hpos : (2 : ℝ) ^ (h - 1) ≠ 0 := by positivity
  push_cast; rw [hpow]; field_simp [hpos]

private theorem two_adic_cos_shift_neg {h' : ℕ} (hh' : 3 ≤ h') {u : ℤ} (hu_odd : ¬ (2 : ℤ) ∣ u)
    (t : ℕ) :
    Real.cos (2 * Real.pi * ((u * (3 : ℤ) ^ (t + 2 ^ (h' - 3)) : ℤ) : ℝ) / (2 : ℝ) ^ h') =
      -Real.cos (2 * Real.pi * ((u * (3 : ℤ) ^ t : ℤ) : ℝ) / (2 : ℝ) ^ h') := by
  by_cases h3case : h' = 3
  · rw [h3case]
    have hadd : Real.cos (2 * Real.pi * ((u * (3 : ℤ) ^ (t + 1) : ℤ) : ℝ) / (2 : ℝ) ^ 3) +
        Real.cos (2 * Real.pi * ((u * (3 : ℤ) ^ t : ℤ) : ℝ) / (2 : ℝ) ^ 3) = 0 := by
      have hsum_arg :
          (2 * Real.pi * ((u * (3 : ℤ) ^ (t + 1) : ℤ) : ℝ) / (2 : ℝ) ^ 3 +
            2 * Real.pi * ((u * (3 : ℤ) ^ t : ℤ) : ℝ) / (2 : ℝ) ^ 3) / 2 =
            2 * Real.pi * ((u * (3 : ℤ) ^ t : ℤ) : ℝ) / (2 : ℝ) ^ 2 := by
        rw [pow_succ]; push_cast; ring
      rw [Real.cos_add_cos, hsum_arg,
        cos_two_pi_odd_div_four _ (not_two_dvd_mul_of_odd hu_odd (not_two_dvd_three_pow t)),
        mul_zero, zero_mul]
    simpa only [Nat.sub_self, pow_zero] using eq_neg_of_add_eq_zero_left hadd
  · let τ : ℕ := 2 ^ (h' - 3)
    have hmod := three_pow_two_pow_mod (h' - 3) (by omega)
    rw [show h' - 3 + 3 = h' by omega, show h' - 3 + 2 = h' - 1 by omega] at hmod
    have h3τ : ((2 ^ h' : ℕ) : ℤ) ∣ ((3 : ℤ) ^ τ - (1 + ((2 ^ (h' - 1) : ℕ) : ℤ))) := by
      set qτ := 3 ^ τ / 2 ^ h'
      refine ⟨(qτ : ℤ), ?_⟩
      have hdm : 2 ^ h' * qτ + 3 ^ τ % 2 ^ h' = 3 ^ τ := Nat.div_add_mod (3 ^ τ) (2 ^ h')
      rw [show 3 ^ τ % 2 ^ h' = 1 + 2 ^ (h' - 1) from hmod] at hdm
      have hc := congrArg (Nat.cast : ℕ → ℤ) hdm
      push_cast at hc ⊢; linarith
    obtain ⟨k, hk⟩ := h3τ
    have hodd_ut : ¬ (2 : ℤ) ∣ u * (3 : ℤ) ^ t :=
      not_two_dvd_mul_of_odd hu_odd (not_two_dvd_three_pow t)
    obtain ⟨m, hm⟩ : ∃ m : ℤ, u * (3 : ℤ) ^ t = 2 * m + 1 := ⟨u * (3 : ℤ) ^ t / 2, by omega⟩
    have hdiv : ((2 ^ h' : ℕ) : ℤ) ∣
        u * (3 : ℤ) ^ (t + τ) - (u * (3 : ℤ) ^ t + ((2 ^ (h' - 1) : ℕ) : ℤ)) := by
      refine ⟨u * (3 : ℤ) ^ t * k + m, ?_⟩
      have hpow : ((2 ^ h' : ℕ) : ℤ) = ((2 ^ (h' - 1) : ℕ) : ℤ) * 2 := by
        norm_cast; conv_lhs => rw [show h' = (h' - 1) + 1 by omega, pow_succ]
      have h3eq : (3 : ℤ) ^ τ = 1 + ((2 ^ (h' - 1) : ℕ) : ℤ) + ((2 ^ h' : ℕ) : ℤ) * k := by
        linarith
      calc
        u * (3 : ℤ) ^ (t + τ) - (u * (3 : ℤ) ^ t + ((2 ^ (h' - 1) : ℕ) : ℤ))
            = u * (3 : ℤ) ^ t * (3 : ℤ) ^ τ - u * (3 : ℤ) ^ t -
                ((2 ^ (h' - 1) : ℕ) : ℤ) := by rw [pow_add]; ring
        _ = (u * (3 : ℤ) ^ t - 1) * ((2 ^ (h' - 1) : ℕ) : ℤ) +
              ((2 ^ h' : ℕ) : ℤ) * (u * (3 : ℤ) ^ t * k) := by rw [h3eq]; ring
        _ = (2 * m) * ((2 ^ (h' - 1) : ℕ) : ℤ) +
              ((2 ^ h' : ℕ) : ℤ) * (u * (3 : ℤ) ^ t * k) := by rw [hm]; ring
        _ = ((2 ^ h' : ℕ) : ℤ) * (u * (3 : ℤ) ^ t * k + m) := by rw [hpow]; ring
    rw [cos_two_pi_mul_int_div_two_pow_congr hdiv]
    have harg :
        2 * Real.pi * ((u * (3 : ℤ) ^ t + ((2 ^ (h' - 1) : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ h' =
          2 * Real.pi * ((u * (3 : ℤ) ^ t : ℤ) : ℝ) / (2 : ℝ) ^ h' + Real.pi := by
      rw [show 2 * Real.pi * ((u * (3 : ℤ) ^ t + ((2 ^ (h' - 1) : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ h' =
          2 * Real.pi * ((u * (3 : ℤ) ^ t : ℤ) : ℝ) / (2 : ℝ) ^ h' +
          2 * Real.pi * (((2 ^ (h' - 1) : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ h' by push_cast; ring,
        two_pi_mul_two_pow_pred_div (by omega)]
    rw [harg, Real.cos_add_pi]

private theorem two_adic_cos_sum_eq_zero {h : ℕ} (hh : 2 ≤ h) {r : ℤ}
    (hd_half : ¬ ((2 ^ (h - 1) : ℕ) : ℤ) ∣ r) {M : ℕ} (hM_dvd : 2 ^ (h - 2) ∣ M) :
    ∑ t ∈ Finset.range M,
      Real.cos (2 * Real.pi * (r : ℝ) * (3 : ℝ) ^ t / (2 : ℝ) ^ h) = 0 := by
  have hr_ne : r ≠ 0 := fun h0 => hd_half (h0 ▸ dvd_zero _)
  obtain ⟨a, u, hu_odd, hu_eq⟩ := exists_two_pow_mul_odd r hr_ne
  have ha_le : a ≤ h - 2 := by
    by_contra hgt
    apply hd_half
    have hd1 : ((2 ^ (h - 1) : ℕ) : ℤ) ∣ ((2 ^ a : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (by omega))
    exact hu_eq ▸ dvd_mul_of_dvd_left hd1 u
  let h' : ℕ := h - a
  have hreduce : ∀ t : ℕ,
      Real.cos (2 * Real.pi * (r : ℝ) * (3 : ℝ) ^ t / (2 : ℝ) ^ h) =
        Real.cos (2 * Real.pi * ((u * (3 : ℤ) ^ t : ℤ) : ℝ) / (2 : ℝ) ^ h') := fun t => by
    congr 1
    have hr' : (r : ℝ) = (2 : ℝ) ^ a * (u : ℝ) := by
      have hc := congrArg (Int.cast : ℤ → ℝ) hu_eq; push_cast at hc; exact hc
    have hpow : (2 : ℝ) ^ h = (2 : ℝ) ^ a * (2 : ℝ) ^ h' := by
      rw [← pow_add, show a + h' = h by omega]
    have hpos : (2 : ℝ) ^ a ≠ 0 := by positivity
    rw [hr', hpow]; push_cast; field_simp [hpos]
  simp_rw [hreduce]
  by_cases hh'2 : h' = 2
  · rw [hh'2]
    exact Finset.sum_eq_zero fun t _ =>
      cos_two_pi_odd_div_four _ (not_two_dvd_mul_of_odd hu_odd (not_two_dvd_three_pow t))
  · have hh'3 : 3 ≤ h' := by omega
    obtain ⟨qM, hqM⟩ := (Nat.pow_dvd_pow 2 (by omega : h' - 2 ≤ h - 2)).trans hM_dvd
    let P : ℕ := 2 ^ (h' - 2)
    let τ : ℕ := 2 ^ (h' - 3)
    have hP_eq : P = 2 * τ := by
      dsimp only [P, τ]; rw [show h' - 2 = (h' - 3) + 1 by omega, pow_succ]; ring
    have hblock : ∀ start : ℕ,
        ∑ t ∈ Finset.range P,
          Real.cos (2 * Real.pi * ((u * (3 : ℤ) ^ (start + t) : ℤ) : ℝ) / (2 : ℝ) ^ h') = 0 := by
      intro start
      rw [hP_eq, two_mul, Finset.sum_range_add]
      have h2 : ∑ t ∈ Finset.range τ,
          Real.cos (2 * Real.pi * ((u * (3 : ℤ) ^ (start + (τ + t)) : ℤ) : ℝ) / (2 : ℝ) ^ h') =
          -(∑ t ∈ Finset.range τ,
            Real.cos (2 * Real.pi * ((u * (3 : ℤ) ^ (start + t) : ℤ) : ℝ) / (2 : ℝ) ^ h')) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show start + (τ + t) = (start + t) + τ by omega]
        exact two_adic_cos_shift_neg hh'3 hu_odd (start + t)
      rw [h2, add_neg_cancel]
    have htotal : ∀ q : ℕ,
        ∑ t ∈ Finset.range (P * q),
          Real.cos (2 * Real.pi * ((u * (3 : ℤ) ^ t : ℤ) : ℝ) / (2 : ℝ) ^ h') = 0 := by
      intro q
      induction q with
      | zero => simp only [mul_zero, Finset.range_zero, Finset.sum_empty]
      | succ q ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add, hblock (P * q)]
    rw [hqM]; exact htotal qM

/-- Lemma 3(2): Exact 2-adic cosine orthogonality average. -/
theorem two_adic_cos_avg {h : ℕ} (hh : 2 ≤ h) (r : ℤ) {M : ℕ} (hM_pos : 0 < M)
    (hM_dvd : 2 ^ (h - 2) ∣ M) :
    (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M,
        Real.cos (2 * Real.pi * (r : ℝ) * (3 : ℝ) ^ t / (2 : ℝ) ^ h) =
      if ((2 ^ h : ℕ) : ℤ) ∣ r then 1
      else if ((2 ^ (h - 1) : ℕ) : ℤ) ∣ r then -1
      else 0 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hterm_eq : ∀ t : ℕ,
      2 * Real.pi * (r : ℝ) * (3 : ℝ) ^ t / (2 : ℝ) ^ h =
        2 * Real.pi * ((r * (3 : ℤ) ^ t : ℤ) : ℝ) / (2 : ℝ) ^ h := fun t => by
    push_cast; ring
  split_ifs with hd_full hd_half
  · have hall : ∀ t ∈ Finset.range M,
        Real.cos (2 * Real.pi * (r : ℝ) * (3 : ℝ) ^ t / (2 : ℝ) ^ h) = 1 := fun t _ => by
      rw [hterm_eq t, cos_two_pi_mul_int_div_two_pow_congr (b := 0) (by
        rw [sub_zero]; exact dvd_mul_of_dvd_left hd_full _)]
      simp only [Int.cast_zero, mul_zero, zero_div, Real.cos_zero]
    rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hM_ne]
  · have hall : ∀ t ∈ Finset.range M,
        Real.cos (2 * Real.pi * (r : ℝ) * (3 : ℝ) ^ t / (2 : ℝ) ^ h) = -1 := fun t _ => by
      obtain ⟨q, hq⟩ := hd_half
      have hpow : ((2 ^ h : ℕ) : ℤ) = ((2 ^ (h - 1) : ℕ) : ℤ) * 2 := by
        norm_cast; conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ]
      have hq_odd : ¬ (2 : ℤ) ∣ q := fun ⟨q', hq'⟩ =>
        hd_full ⟨q', by rw [hq, hq', hpow]; ring⟩
      have hprod_odd : ¬ (2 : ℤ) ∣ q * (3 : ℤ) ^ t :=
        not_two_dvd_mul_of_odd hq_odd (not_two_dvd_three_pow t)
      obtain ⟨k, hk⟩ : ∃ k : ℤ, q * (3 : ℤ) ^ t = 2 * k + 1 := ⟨q * (3 : ℤ) ^ t / 2, by omega⟩
      have hdiv : ((2 ^ h : ℕ) : ℤ) ∣ r * (3 : ℤ) ^ t - ((2 ^ (h - 1) : ℕ) : ℤ) :=
        ⟨k, by rw [hq, mul_assoc, hk, hpow]; ring⟩
      rw [hterm_eq t, cos_two_pi_mul_int_div_two_pow_congr hdiv,
        two_pi_mul_two_pow_pred_div (by omega), Real.cos_pi]
    rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_neg_one,
      mul_neg, inv_mul_cancel₀ hM_ne]
  · rw [two_adic_cos_sum_eq_zero hh hd_half hM_dvd, mul_zero]

/-! ### 5. Shared unitary/orthogonal dimension lower bounds from `S U = U^3 S` -/

private theorem eigenvectors_linearIndependent_of_unitary {r : ℕ} {U : Matrix (Fin r) (Fin r) ℂ}
    (hU : Uᴴ * U = 1) {ι : Type*} (lam : ι → ℂ) (v : ι → Fin r → ℂ)
    (hlam_inj : Function.Injective lam) (hlam_norm : ∀ i, star (lam i) * lam i = 1)
    (hv_ne : ∀ i, v i ≠ 0) (hv_eig : ∀ i, U *ᵥ v i = lam i • v i) :
    LinearIndependent ℂ v := by
  have horth : ∀ i j, i ≠ j → star (v i) ⬝ᵥ v j = 0 := by
    intro i j hij
    have hdot : star (v i) ⬝ᵥ v j = (star (lam i) * lam j) * (star (v i) ⬝ᵥ v j) := by
      calc
        star (v i) ⬝ᵥ v j = star (v i) ⬝ᵥ ((Uᴴ * U) *ᵥ v j) := by rw [hU, Matrix.one_mulVec]
        _ = star (U *ᵥ v i) ⬝ᵥ (U *ᵥ v j) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
        _ = star (lam i • v i) ⬝ᵥ (lam j • v j) := by rw [hv_eig i, hv_eig j]
        _ = (star (lam i) * lam j) * (star (v i) ⬝ᵥ v j) := by
            rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    by_contra hne
    have h1 : star (lam i) * lam j = 1 := by
      have : (star (lam i) * lam j - 1) * (star (v i) ⬝ᵥ v j) = 0 := by linear_combination -hdot
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)
    have hEq : lam j = lam i := by
      calc
        lam j = (lam i * star (lam i)) * lam j := by
            rw [mul_comm (lam i), hlam_norm i, one_mul]
        _ = lam i * (star (lam i) * lam j) := by ring
        _ = lam i := by rw [h1, mul_one]
    exact hij (hlam_inj hEq.symm)
  rw [linearIndependent_iff']
  intro s c hc i hi
  have hdot : star (v i) ⬝ᵥ (∑ j ∈ s, c j • v j) = 0 := by
    rw [hc, dotProduct_zero]
  rw [dotProduct_sum] at hdot
  rw [Finset.sum_eq_single i] at hdot
  · rw [dotProduct_smul, smul_eq_mul] at hdot
    have hvn : star (v i) ⬝ᵥ v i ≠ 0 := by
      intro h0
      have hre : ∑ k, ‖v i k‖ ^ 2 = 0 := by
        have h1 := congrArg Complex.re h0
        rw [Complex.zero_re, dotProduct, Complex.re_sum] at h1
        refine (Finset.sum_congr rfl fun k _ => ?_).symm.trans h1
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖v i k‖).mp hre
      exact hv_ne i (funext fun k =>
        norm_eq_zero.mp (sq_eq_zero_iff.mp (hsq k (Finset.mem_univ k))))
    exact (mul_eq_zero.mp hdot).resolve_right hvn
  · intro j _ hji
    rw [dotProduct_smul, smul_eq_mul, horth i j hji.symm, mul_zero]
  · intro hni; exact (hni hi).elim

private theorem orderOf_unit_eq_two_pow {h : ℕ} (hh : 1 ≤ h) {lam : ℂ}
    (hneg : lam ^ (2 ^ (h - 1)) = -1) :
    ∃ u : ℂˣ, (u : ℂ) = lam ∧ orderOf u = 2 ^ h ∧ star lam * lam = 1 := by
  have hne : lam ≠ 0 := by
    intro h0; rw [h0, zero_pow (by positivity : 2 ^ (h - 1) ≠ 0)] at hneg
    exact zero_ne_one (neg_eq_zero.mp hneg.symm).symm
  let u : ℂˣ := Units.mk0 lam hne
  have hpow : u ^ (2 ^ h) = 1 := by
    apply Units.ext
    change lam ^ (2 ^ h) = 1
    rw [show h = (h - 1) + 1 by omega, pow_succ, pow_mul, hneg]
    norm_num
  have hord : orderOf u = 2 ^ h := by
    have hdvd : orderOf u ∣ 2 ^ h := orderOf_dvd_iff_pow_eq_one.mpr hpow
    obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    by_cases hlt : j < h
    · exfalso
      have h1 : u ^ (2 ^ (h - 1)) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (hjeq ▸ Nat.pow_dvd_pow 2 (by omega))
      have h1' : lam ^ (2 ^ (h - 1)) = 1 := congrArg Units.val h1
      rw [hneg] at h1'
      norm_num at h1'
    · rw [hjeq, show j = h by omega]
  have hnorm1 : ‖lam‖ = 1 := by
    have h1 : ‖lam‖ ^ (2 ^ h) = 1 := by
      rw [← norm_pow, show lam ^ (2 ^ h) = 1 from congrArg Units.val hpow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg lam) (by positivity)).mp h1
  have hstar : star lam * lam = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hnorm1, Complex.ofReal_one, one_pow]
  exact ⟨u, rfl, hord, hstar⟩

private theorem exists_eigenvector_of_unitary_pow_neg_one {r : ℕ}
    {U : Matrix (Fin r) (Fin r) ℂ} (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    {N : ℕ} {v : Fin r → ℂ} (hv : v ≠ 0) (hpow : (U ^ N) *ᵥ v = -v) :
    ∃ (lam : ℂ) (w : Fin r → ℂ), w ≠ 0 ∧ U *ᵥ w = lam • w ∧ lam ^ N = -1 := by
  let eU : EuclideanSpace ℂ (Fin r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin r) :=
    { toLinearEquiv :=
        LinearEquiv.ofLinearMap
          (Matrix.toEuclideanLin U)
          (Matrix.toEuclideanLin Uᴴ)
          (by
            ext x i
            change (U *ᵥ (Uᴴ *ᵥ x.ofLp)) i = x.ofLp i
            rw [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec])
          (by
            ext x i
            change (Uᴴ *ᵥ (U *ᵥ x.ofLp)) i = x.ofLp i
            rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec])
      norm_map' := fun x => by
        have hsq : ‖Matrix.toEuclideanLin U x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          have h1 : (star (U *ᵥ x.ofLp) ⬝ᵥ (U *ᵥ x.ofLp)).re = (star x.ofLp ⬝ᵥ x.ofLp).re := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU1,
              Matrix.vecMul_one]
          have hnorm (y : Fin r → ℂ) : (star y ⬝ᵥ y).re = ∑ i, ‖y i‖ ^ 2 := by
            rw [dotProduct, Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
              Complex.ofReal_re]
          rw [← hnorm, ← hnorm]
          exact h1
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  obtain ⟨b, μ, ν, -, heig⟩ := LinearIsometryEquiv.exists_orthonormalBasis_eigenvectors eU
  let lam (k : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin r)))) : ℂ :=
    (μ k : ℂ) + Complex.I * (ν k : ℂ)
  have heig_vec : ∀ k, U *ᵥ (b k).ofLp = lam k • (b k).ofLp := fun k => by
    have hk := congrArg WithLp.ofLp (heig k)
    exact hk
  have heig_pow : ∀ k n, (U ^ n) *ᵥ (b k).ofLp = (lam k) ^ n • (b k).ofLp := by
    intro k n
    induction n with
    | zero => simp only [pow_zero, Matrix.one_mulVec, one_smul]
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig_vec k, smul_smul,
        pow_succ', mul_comm]
  let x : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h => hv (congrArg WithLp.ofLp h)
  have hex : ∃ k, inner ℂ (b k) x ≠ 0 := by
    by_contra h
    push Not at h
    apply hx_ne
    rw [← b.sum_repr x]
    exact Finset.sum_eq_zero fun k _ => by rw [b.repr_apply_apply, h k, zero_smul]
  obtain ⟨k, hk⟩ := hex
  have hUnx : (U ^ N) *ᵥ x.ofLp = -x.ofLp := hpow
  have h1 : inner ℂ (b k) (WithLp.toLp 2 ((U ^ N) *ᵥ x.ofLp)) = -(inner ℂ (b k) x) := by
    rw [hUnx]; change inner ℂ (b k) (-x) = _; rw [inner_neg_right]
  have h2 : inner ℂ (b k) (WithLp.toLp 2 ((U ^ N) *ᵥ x.ofLp)) =
      (lam k) ^ N * inner ℂ (b k) x := by
    have hdecomp : x.ofLp = ∑ j, inner ℂ (b j) x • (b j).ofLp := by
      have := congrArg WithLp.ofLp (b.sum_repr x).symm
      simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, b.repr_apply_apply] using this
    have hUx : (U ^ N) *ᵥ x.ofLp = ∑ j, ((lam j) ^ N * inner ℂ (b j) x) • (b j).ofLp := by
      conv_lhs => rw [hdecomp]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul, heig_pow j N, smul_smul, mul_comm]
    have hUx' : WithLp.toLp 2 ((U ^ N) *ᵥ x.ofLp) =
        ∑ j, ((lam j) ^ N * inner ℂ (b j) x) • b j := by
      apply WithLp.ofLp_injective 2
      simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul] using hUx
    rw [hUx', inner_sum]
    rw [Finset.sum_eq_single k]
    · have hbb : inner ℂ (b k) (b k) = 1 := by
        simpa only [↓reduceIte] using (orthonormal_iff_ite.mp b.orthonormal) k k
      rw [inner_smul_right, hbb, mul_one]
    · intro j _ hjk
      rw [inner_smul_right, b.orthonormal.2 hjk.symm, mul_zero]
    · intro hnk; exact (hnk (Finset.mem_univ k)).elim
  have hlamN : (lam k) ^ N = -1 := by
    have : ((lam k) ^ N + 1) * inner ℂ (b k) x = 0 := by linear_combination h2.symm.trans h1
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_right hk)
  refine ⟨lam k, (b k).ofLp, ?_, heig_vec k, hlamN⟩
  intro h0
  have hb0 : b k = 0 := WithLp.ofLp_injective 2 h0
  have h1 := b.orthonormal.1 k
  rw [hb0, norm_zero] at h1
  norm_num at h1

private theorem mulVec_conj_pow {r : ℕ} {U S : Matrix (Fin r) (Fin r) ℂ}
    (hS1 : Sᴴ * S = 1) (hS2 : S * Sᴴ = 1) (hconj : S * U = U ^ 3 * S)
    {lam : ℂ} {w : Fin r → ℂ} (hw : U *ᵥ w = lam • w) :
    ∀ t : ℕ, U *ᵥ ((Sᴴ ^ t) *ᵥ w) = lam ^ (3 ^ t) • ((Sᴴ ^ t) *ᵥ w) := by
  have hUS : U * Sᴴ = Sᴴ * U ^ 3 := by
    calc
      U * Sᴴ = (Sᴴ * S) * U * Sᴴ := by rw [hS1, Matrix.one_mul]
      _ = Sᴴ * (S * U) * Sᴴ := by simp only [Matrix.mul_assoc]
      _ = Sᴴ * (U ^ 3 * S) * Sᴴ := by rw [hconj]
      _ = Sᴴ * U ^ 3 * (S * Sᴴ) := by simp only [Matrix.mul_assoc]
      _ = Sᴴ * U ^ 3 := by rw [hS2, Matrix.mul_one]
  have hU_pow : ∀ m : ℕ, U ^ m *ᵥ w = lam ^ m • w := by
    intro m
    induction m with
    | zero => simp only [pow_zero, Matrix.one_mulVec, one_smul]
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hw, smul_smul, pow_succ',
        mul_comm]
  have hUS_pow : ∀ t : ℕ, U * Sᴴ ^ t = Sᴴ ^ t * U ^ (3 ^ t) := by
    intro t
    induction t with
    | zero => simp only [pow_zero, pow_one, Matrix.mul_one, Matrix.one_mul]
    | succ t ih =>
      have hcomm_pow : ∀ a : ℕ, (U ^ a) * Sᴴ = Sᴴ * U ^ (3 * a) := by
        intro a
        induction a with
        | zero => simp only [pow_zero, mul_zero, Matrix.one_mul, Matrix.mul_one]
        | succ a iha =>
          calc
            U ^ (a + 1) * Sᴴ = U ^ a * (U * Sᴴ) := by rw [pow_succ, Matrix.mul_assoc]
            _ = U ^ a * Sᴴ * U ^ 3 := by rw [hUS, Matrix.mul_assoc]
            _ = Sᴴ * U ^ (3 * a) * U ^ 3 := by rw [iha]
            _ = Sᴴ * U ^ (3 * (a + 1)) := by
                rw [Matrix.mul_assoc, ← pow_add, show 3 * a + 3 = 3 * (a + 1) by omega]
      calc
        U * Sᴴ ^ (t + 1) = (U * Sᴴ ^ t) * Sᴴ := by rw [pow_succ, Matrix.mul_assoc]
        _ = Sᴴ ^ t * (U ^ (3 ^ t) * Sᴴ) := by rw [ih, Matrix.mul_assoc]
        _ = Sᴴ ^ t * (Sᴴ * U ^ (3 * 3 ^ t)) := by rw [hcomm_pow (3 ^ t)]
        _ = Sᴴ ^ (t + 1) * U ^ (3 ^ (t + 1)) := by
            rw [← Matrix.mul_assoc, ← pow_succ, show 3 * 3 ^ t = 3 ^ (t + 1) by rw [pow_succ']]
  intro t
  rw [Matrix.mulVec_mulVec, hUS_pow t, ← Matrix.mulVec_mulVec, hU_pow (3 ^ t), Matrix.mulVec_smul]

private theorem three_pow_eig_injective {h : ℕ} (hh : 3 ≤ h) {lam : ℂ} {u : ℂˣ}
    (hu_val : (u : ℂ) = lam) (hord : orderOf u = 2 ^ h) :
    Function.Injective (fun t : Fin (2 ^ (h - 2)) => lam ^ (3 ^ (t : ℕ))) := by
  intro t₁ t₂ heq
  wlog hle : (t₁ : ℕ) ≤ (t₂ : ℕ) generalizing t₁ t₂
  · exact (this heq.symm (le_of_not_ge hle)).symm
  by_contra hne
  have hlt : (t₁ : ℕ) < (t₂ : ℕ) := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
  have hu_eq : u ^ (3 ^ (t₁ : ℕ)) = u ^ (3 ^ (t₂ : ℕ)) :=
    Units.ext (by simpa only [Units.val_pow_eq_pow_val, hu_val] using heq)
  have hpow1 : u ^ (3 ^ (t₂ : ℕ) - 3 ^ (t₁ : ℕ)) = 1 := by
    have hmul :
        u ^ (3 ^ (t₁ : ℕ)) * u ^ (3 ^ (t₂ : ℕ) - 3 ^ (t₁ : ℕ)) = u ^ (3 ^ (t₁ : ℕ)) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.pow_le_pow_right (by norm_num) hle), hu_eq]
    exact mul_left_cancel (hmul.trans (mul_one _).symm)
  have hdvd : 2 ^ h ∣ 3 ^ (t₂ : ℕ) - 3 ^ (t₁ : ℕ) :=
    hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hpow1
  have hfac :
      3 ^ (t₂ : ℕ) - 3 ^ (t₁ : ℕ) = 3 ^ (t₁ : ℕ) * (3 ^ ((t₂ : ℕ) - (t₁ : ℕ)) - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hle]
  rw [hfac] at hdvd
  have hdvd' : 2 ^ h ∣ 3 ^ ((t₂ : ℕ) - (t₁ : ℕ)) - 1 :=
    (Nat.Coprime.pow h (t₁ : ℕ) (by decide)).dvd_of_dvd_mul_left hdvd
  have hm_dvd : 2 ^ (h - 2) ∣ (t₂ : ℕ) - (t₁ : ℕ) :=
    (two_pow_dvd_three_pow_sub_one_iff hh).mp hdvd'
  have hle_m := Nat.le_of_dvd (by omega) hm_dvd
  omega

private theorem unitary_pow_mul_conjTranspose_pow {r : ℕ} {S : Matrix (Fin r) (Fin r) ℂ}
    (hS2 : S * Sᴴ = 1) (n : ℕ) : S ^ n * Sᴴ ^ n = 1 := by
  induction n with
  | zero => simp only [pow_zero, Matrix.mul_one]
  | succ n ih =>
    calc
      S ^ (n + 1) * Sᴴ ^ (n + 1) = S ^ n * (S * Sᴴ) * Sᴴ ^ n := by
          rw [pow_succ, pow_succ', Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc S]
      _ = S ^ n * Sᴴ ^ n := by rw [hS2, Matrix.mul_one]
      _ = 1 := ih

private theorem unitary_pow_mulVec_ne_zero {r : ℕ} {S : Matrix (Fin r) (Fin r) ℂ}
    (hS2 : S * Sᴴ = 1) {w : Fin r → ℂ} (hw : w ≠ 0) (n : ℕ) :
    (Sᴴ ^ n) *ᵥ w ≠ 0 := by
  intro h0
  have h1 := congrArg ((S ^ n) *ᵥ ·) h0
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, unitary_pow_mul_conjTranspose_pow hS2 n,
    Matrix.one_mulVec] at h1
  exact hw h1

private theorem map_ofReal_unitary_cube_conj {h r : ℕ} {U S : Matrix (Fin r) (Fin r) ℝ}
    (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1) (hS1 : Sᵀ * S = 1) (hS2 : S * Sᵀ = 1)
    (hconj : S * U = U ^ 3 * S) {v : Fin r → ℝ} (hv : v ≠ 0)
    (hpow : (U ^ (2 ^ (h - 1))) *ᵥ v = -v) :
    let UC := U.map Complex.ofReal
    let SC := S.map Complex.ofReal
    let vC : Fin r → ℂ := fun i => (v i : ℂ)
    UCᴴ * UC = 1 ∧ UC * UCᴴ = 1 ∧ SCᴴ * SC = 1 ∧ SC * SCᴴ = 1 ∧
      SC * UC = UC ^ 3 * SC ∧ vC ≠ 0 ∧ (UC ^ (2 ^ (h - 1))) *ᵥ vC = -vC := by
  have hmap_mul (A B : Matrix (Fin r) (Fin r) ℝ) :
      A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := by
    ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have hmap_one : (1 : Matrix (Fin r) (Fin r) ℝ).map Complex.ofReal = 1 := by
    ext i j; simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp only [Complex.ofReal_one, Complex.ofReal_zero]
  have hmap_pow (A : Matrix (Fin r) (Fin r) ℝ) (n : ℕ) :
      (A.map Complex.ofReal) ^ n = (A ^ n).map Complex.ofReal := by
    induction n with
    | zero => simp only [pow_zero, hmap_one]
    | succ n ih => rw [pow_succ, pow_succ, ih, hmap_mul]
  have hmap_ct (A : Matrix (Fin r) (Fin r) ℝ) :
      (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.transpose_apply,
      Complex.star_def, Complex.conj_ofReal]
  refine ⟨by rw [hmap_ct, hmap_mul, hU1, hmap_one], by rw [hmap_ct, hmap_mul, hU2, hmap_one],
    by rw [hmap_ct, hmap_mul, hS1, hmap_one], by rw [hmap_ct, hmap_mul, hS2, hmap_one],
    by rw [hmap_mul, hmap_pow, hmap_mul, hconj], ?_, ?_⟩
  · intro h0
    exact hv (funext fun i => Complex.ofReal_injective
      (by simpa only [Pi.zero_apply, Complex.ofReal_zero] using congrFun h0 i))
  · rw [hmap_pow]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.neg_apply,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_neg]
    exact congrArg Complex.ofReal (congrFun hpow i)

/-- Complex unitary dimension lower bound from `S U = U^3 S` and `U^(2^(h-1)) v = -v` (`h ≥ 3`). -/
theorem finrank_ge_of_unitary_cube_conj_C {h r : ℕ} (hh : 3 ≤ h)
    {U S : Matrix (Fin r) (Fin r) ℂ}
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hS1 : Sᴴ * S = 1) (hS2 : S * Sᴴ = 1)
    (hconj : S * U = U ^ 3 * S)
    {v : Fin r → ℂ} (hv : v ≠ 0) (hpow : (U ^ (2 ^ (h - 1))) *ᵥ v = -v) :
    2 ^ (h - 2) ≤ r := by
  obtain ⟨lam, w, hw_ne, hw_eig, hlam_neg⟩ :=
    exists_eigenvector_of_unitary_pow_neg_one hU1 hU2 hv hpow
  obtain ⟨u, hu_val, hord, hstar⟩ := orderOf_unit_eq_two_pow (by omega) hlam_neg
  let m : ℕ := 2 ^ (h - 2)
  let eigs : Fin m → ℂ := fun t => lam ^ (3 ^ (t : ℕ))
  let vecs : Fin m → Fin r → ℂ := fun t => (Sᴴ ^ (t : ℕ)) *ᵥ w
  have hli : LinearIndependent ℂ vecs :=
    eigenvectors_linearIndependent_of_unitary hU1 eigs vecs
      (three_pow_eig_injective hh hu_val hord)
      (fun t => by simp only [eigs, star_pow, ← mul_pow, hstar, one_pow])
      (fun t => unitary_pow_mulVec_ne_zero hS2 hw_ne (t : ℕ))
      (fun t => mulVec_conj_pow hS1 hS2 hconj hw_eig (t : ℕ))
  simpa only [Fintype.card_fin, Module.finrank_fin_fun] using hli.fintype_card_le_finrank

/-- Real orthogonal dimension lower bound from `S U = U^3 S` and `U^(2^(h-1)) v = -v` (`h ≥ 3`):
complex conjugation doubles the spectrum, giving the exact factor-2 lower bound `2^(h-1) ≤ r`. -/
theorem finrank_ge_of_unitary_cube_conj_R {h r : ℕ} (hh : 3 ≤ h)
    {U S : Matrix (Fin r) (Fin r) ℝ}
    (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (hS1 : Sᵀ * S = 1) (hS2 : S * Sᵀ = 1)
    (hconj : S * U = U ^ 3 * S)
    {v : Fin r → ℝ} (hv : v ≠ 0) (hpow : (U ^ (2 ^ (h - 1))) *ᵥ v = -v) :
    2 ^ (h - 1) ≤ r := by
  let UC : Matrix (Fin r) (Fin r) ℂ := U.map Complex.ofReal
  let SC : Matrix (Fin r) (Fin r) ℂ := S.map Complex.ofReal
  obtain ⟨hUC1, hUC2, hSC1, hSC2, hconjC, hvC_ne, hpowC⟩ :=
    map_ofReal_unitary_cube_conj hU1 hU2 hS1 hS2 hconj hv hpow
  obtain ⟨lam, w, hw_ne, hw_eig, hlam_neg⟩ :=
    exists_eigenvector_of_unitary_pow_neg_one hUC1 hUC2 hvC_ne hpowC
  obtain ⟨u, hu_val, hord, hstar⟩ := orderOf_unit_eq_two_pow (by omega) hlam_neg
  have hstar_w_eig : UC *ᵥ star w = star lam • star w := by
    ext i
    have hi := congrArg star (congrFun hw_eig i)
    simpa only [Matrix.mulVec, dotProduct, UC, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Pi.star_apply, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal] using hi
  have hstar_w_ne : star w ≠ 0 := fun h0 =>
    hw_ne (by simpa only [star_zero, star_star] using congrArg star h0)
  let m : ℕ := 2 ^ (h - 2)
  let eigs : Bool × Fin m → ℂ := fun p =>
    if p.1 then lam ^ (3 ^ (p.2 : ℕ)) else (star lam) ^ (3 ^ (p.2 : ℕ))
  let vecs : Bool × Fin m → Fin r → ℂ := fun p =>
    if p.1 then (SCᴴ ^ (p.2 : ℕ)) *ᵥ w else (SCᴴ ^ (p.2 : ℕ)) *ᵥ star w
  have heigs_inj_same := three_pow_eig_injective hh hu_val hord
  have heigs_disj : ∀ (t₁ t₂ : Fin m), lam ^ (3 ^ (t₁ : ℕ)) ≠ (star lam) ^ (3 ^ (t₂ : ℕ)) := by
    intro t₁ t₂ heq
    have h1 : lam ^ (3 ^ (t₁ : ℕ) + 3 ^ (t₂ : ℕ)) = 1 := by
      rw [pow_add, heq, ← mul_pow, hstar, one_pow]
    have hu1 : u ^ (3 ^ (t₁ : ℕ) + 3 ^ (t₂ : ℕ)) = 1 :=
      Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_one, hu_val] using h1)
    have hdvd : 2 ^ h ∣ 3 ^ (t₁ : ℕ) + 3 ^ (t₂ : ℕ) :=
      hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hu1
    have h8_pow : 8 ∣ 2 ^ h := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 hh
    exact not_eight_dvd_three_pow_add (t₁ : ℕ) (t₂ : ℕ) (h8_pow.trans hdvd)
  have heigs_inj : Function.Injective eigs := by
    rintro ⟨b₁, t₁⟩ ⟨b₂, t₂⟩ heq
    cases b₁ <;> cases b₂ <;> simp only [eigs, Bool.false_eq_true, ↓reduceIte] at heq
    · have hst := congrArg star heq
      simp only [star_pow, star_star] at hst
      exact congrArg (Prod.mk false) (heigs_inj_same hst)
    · exact (heigs_disj t₂ t₁ heq.symm).elim
    · exact (heigs_disj t₁ t₂ heq).elim
    · exact congrArg (Prod.mk true) (heigs_inj_same heq)
  have hli : LinearIndependent ℂ vecs :=
    eigenvectors_linearIndependent_of_unitary hUC1 eigs vecs heigs_inj
      (fun ⟨b, t⟩ => by
        cases b <;> simp only [eigs, Bool.false_eq_true, ↓reduceIte, star_pow, star_star, ← mul_pow]
        · rw [mul_comm, hstar, one_pow]
        · rw [hstar, one_pow])
      (fun ⟨b, t⟩ => by
        cases b <;> simp only [vecs, Bool.false_eq_true, ↓reduceIte]
        · exact unitary_pow_mulVec_ne_zero hSC2 hstar_w_ne (t : ℕ)
        · exact unitary_pow_mulVec_ne_zero hSC2 hw_ne (t : ℕ))
      (fun ⟨b, t⟩ => by
        cases b <;> simp only [eigs, vecs, Bool.false_eq_true, ↓reduceIte]
        · exact mulVec_conj_pow hSC1 hSC2 hconjC hstar_w_eig (t : ℕ)
        · exact mulVec_conj_pow hSC1 hSC2 hconjC hw_eig (t : ℕ))
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Module.finrank_fin_fun] at hcard
  have hpow2 : 2 ^ (h - 1) = 2 * m := by
    dsimp only [m]; rw [show h - 1 = (h - 2) + 1 by omega, pow_succ]; ring
  omega

end Cslib.LinearAlgebra.CpsdRank
