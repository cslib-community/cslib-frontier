/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyBinet
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Exterior Compound Matrices

For a square matrix `M : Matrix ι ι R` over a commutative ring and a linearly ordered index type
`ι`, the `k`-th exterior compound matrix `Matrix.compoundMatrix k M` is indexed by
`Set.powersetCard ι k` and has `(S, T)`-entry equal to the `k × k` minor of `M` on the increasing
enumerations of `S` and `T`. Cauchy–Binet gives multiplicativity, and for a positive semidefinite
complex matrix on `Fin d` with `k ≤ d` the `L²` operator norm of `compoundMatrix k M` equals the
product of the `k` largest eigenvalues of `M`.

## Main definitions

* `Matrix.compoundMatrix`: the `k`-th exterior compound matrix on `Set.powersetCard ι k`.

## Main results

* `Matrix.compoundMatrix_diagonal`, `Matrix.compoundMatrix_one`, `Matrix.compoundMatrix_mul`,
  `Matrix.compoundMatrix_conjTranspose`, `Matrix.continuous_compoundMatrix`: algebraic and
  topological compatibility of `compoundMatrix`.
* `Matrix.PosSemidef.compoundMatrix`, `Matrix.compoundMatrix_mem_unitaryGroup`: preservation of
  positive semidefiniteness and unitarity over `ℂ`.
* `Matrix.PosSemidef.l2_opNorm_compoundMatrix_eq_prod_sortDesc`: the `L2Operator` norm of
  `compoundMatrix k M` for positive semidefinite `M : Matrix (Fin d) (Fin d) ℂ` (`k ≤ d`) is the
  product of the `k` largest eigenvalues of `M`.
-/

public section

namespace Matrix

open Finset Set.powersetCard

section CommRing

variable {ι R : Type*} [LinearOrder ι] [CommRing R]

/-- The `k`-th exterior compound matrix of `M : Matrix ι ι R`, whose `(S, T)`-entry is the `k × k`
minor of `M` on the strictly increasing enumerations of `S, T : Set.powersetCard ι k`. -/
@[expose] def compoundMatrix (k : ℕ) (M : Matrix ι ι R) :
    Matrix (Set.powersetCard ι k) (Set.powersetCard ι k) R :=
  fun S T => (M.submatrix (ofFinEmbEquiv.symm S) (ofFinEmbEquiv.symm T)).det

private theorem eq_of_forall_ofFinEmbEquiv_symm_mem_range {k : ℕ}
    {S T : Set.powersetCard ι k}
    (h : ∀ i : Fin k, ofFinEmbEquiv.symm S i ∈ Set.range (ofFinEmbEquiv.symm T)) :
    S = T := by
  refine Subtype.ext (eq_of_subset_of_card_le (fun x hx => ?_) (by rw [S.prop, T.prop]))
  obtain ⟨i, rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem S x).mpr hx
  exact (mem_range_ofFinEmbEquiv_symm_iff_mem T _).mp (h i)

/-- The `k`-th compound matrix of a diagonal matrix is diagonal with `k`-fold products along each
`k`-subset `S`. -/
theorem compoundMatrix_diagonal [DecidableEq ι] (k : ℕ) (v : ι → R) :
    compoundMatrix k (diagonal v) =
      diagonal fun S : Set.powersetCard ι k => ∏ j : Fin k, v (ofFinEmbEquiv.symm S j) := by
  ext S T
  by_cases hST : S = T
  · subst hST
    have hsub : (diagonal v).submatrix (ofFinEmbEquiv.symm S) (ofFinEmbEquiv.symm S) =
        diagonal fun j : Fin k => v (ofFinEmbEquiv.symm S j) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [diagonal_apply_ne _ hij,
          diagonal_apply_ne _ ((ofFinEmbEquiv.symm S).injective.ne hij)]
    rw [compoundMatrix, hsub, det_diagonal, diagonal_apply_eq]
  · have hex : ∃ i₀ : Fin k, ofFinEmbEquiv.symm S i₀ ∉ Set.range (ofFinEmbEquiv.symm T) := by
      by_contra hall
      push Not at hall
      exact hST (eq_of_forall_ofFinEmbEquiv_symm_mem_range hall)
    obtain ⟨i₀, hi₀⟩ := hex
    rw [compoundMatrix, det_eq_zero_of_row_eq_zero i₀ fun j => by
      rw [submatrix_apply, diagonal_apply_ne _ fun h => hi₀ ⟨j, h.symm⟩], diagonal_apply_ne _ hST]

/-- The `k`-th compound matrix of the identity is the identity. -/
@[simp] theorem compoundMatrix_one [DecidableEq ι] (k : ℕ) :
    compoundMatrix k (1 : Matrix ι ι R) = 1 := by
  simpa [← diagonal_one] using compoundMatrix_diagonal k (1 : ι → R)

/-- **Multiplicativity of compound matrices** (via Cauchy–Binet):
`compoundMatrix k (A * B) = compoundMatrix k A * compoundMatrix k B`. -/
theorem compoundMatrix_mul [Fintype ι] (k : ℕ) (A B : Matrix ι ι R) :
    compoundMatrix k (A * B) = compoundMatrix k A * compoundMatrix k B := by
  ext S T
  have hsub := (submatrix_mul A B (ofFinEmbEquiv.symm S) id (ofFinEmbEquiv.symm T)
    Function.bijective_id).symm
  rw [Matrix.mul_apply, compoundMatrix, ← hsub, det_mul_eq_sum_powersetCard]
  rfl

/-- Conjugate transpose commutes with `compoundMatrix k`. -/
theorem compoundMatrix_conjTranspose [StarRing R] (k : ℕ) (M : Matrix ι ι R) :
    compoundMatrix k Mᴴ = (compoundMatrix k M)ᴴ := by
  ext S T
  simp only [compoundMatrix, conjTranspose_apply, ← det_conjTranspose]
  rfl

/-- `compoundMatrix k` is continuous in the product topology on matrices over a topological
commutative ring. -/
@[fun_prop]
theorem continuous_compoundMatrix [TopologicalSpace R] [IsTopologicalRing R] (k : ℕ) :
    Continuous (compoundMatrix k : Matrix ι ι R →
      Matrix (Set.powersetCard ι k) (Set.powersetCard ι k) R) :=
  continuous_matrix fun S T => Continuous.matrix_det <|
    continuous_matrix fun i j =>
      (continuous_apply (ofFinEmbEquiv.symm T j)).comp (continuous_apply (ofFinEmbEquiv.symm S i))

end CommRing

section Complex

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [LinearOrder ι]

/-- `compoundMatrix k` preserves positive semidefiniteness of complex matrices. -/
theorem PosSemidef.compoundMatrix [Finite ι] (k : ℕ) {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    (Matrix.compoundMatrix k M).PosSemidef := by
  cases nonempty_fintype ι
  let C := CFC.sqrt M
  have hC : C.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hCC : Cᴴ * C = M := by rw [hC.isHermitian.eq]; exact CFC.sqrt_mul_sqrt_self M hM.nonneg
  rw [← hCC, compoundMatrix_mul, compoundMatrix_conjTranspose]
  exact posSemidef_conjTranspose_mul_self _

/-- `compoundMatrix k` maps unitary complex matrices to unitary complex matrices. -/
theorem compoundMatrix_mem_unitaryGroup [Fintype ι] (k : ℕ) {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) :
    compoundMatrix k U ∈ unitaryGroup (Set.powersetCard ι k) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← compoundMatrix_conjTranspose,
    ← compoundMatrix_mul, show U * Uᴴ = 1 by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU, compoundMatrix_one]

private theorem norm_prod_ofFinEmbEquiv_eq {d k : ℕ} {e : Fin d → ℝ} (he : ∀ i, 0 ≤ e i)
    (S : Set.powersetCard (Fin d) k) :
    ‖∏ j : Fin k, (e (ofFinEmbEquiv.symm S j) : ℂ)‖ = ∏ x ∈ S.val, e x := by
  rw [← Complex.ofReal_prod, Complex.norm_real,
    Real.norm_of_nonneg (prod_nonneg fun j _ => he _)]
  refine prod_bij (fun j _ => ofFinEmbEquiv.symm S j)
    (fun j _ => (mem_range_ofFinEmbEquiv_symm_iff_mem S _).mp (Set.mem_range_self j))
    (fun _ _ _ _ h => (ofFinEmbEquiv.symm S).injective h)
    (fun x hx => ?_) (fun _ _ => rfl)
  obtain ⟨j, rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem S x).mpr hx
  exact ⟨j, mem_univ j, rfl⟩

private theorem prod_le_prod_initial_of_antitone {d k : ℕ} (hk : k ≤ d) {g : Fin d → ℝ}
    (hg_anti : Antitone g) (hg_nn : ∀ i, 0 ≤ g i) {T : Finset (Fin d)} (hT : #T = k) :
    ∏ t ∈ T, g t ≤ ∏ j : Fin k, g ⟨j.val, j.isLt.trans_le hk⟩ := by
  let f : Fin k ↪o Fin d := T.orderEmbOfFin hT
  have himg : univ.image f = T :=
    eq_of_subset_of_card_le
      (fun _ hx => by obtain ⟨j, _, rfl⟩ := mem_image.mp hx; exact orderEmbOfFin_mem T hT j)
      (by rw [card_image_of_injective _ f.injective, card_fin, hT])
  have hle : ∀ j : Fin k, (⟨j.val, j.isLt.trans_le hk⟩ : Fin d) ≤ f j := fun ⟨j, hj⟩ => by
    change j ≤ (f ⟨j, hj⟩).val
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      exact Nat.succ_le_of_lt ((ih (Nat.lt_of_succ_lt hj)).trans_lt
        (Fin.lt_def.mp (f.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self j)))))
  rw [← himg, prod_image fun _ _ _ _ h => f.injective h]
  exact Finset.prod_le_prod₀ (fun j _ => hg_nn (f j)) fun j _ => hg_anti (hle j)

/-- For a positive semidefinite matrix `M : Matrix (Fin d) (Fin d) ℂ` and `k ≤ d`, the
`L2Operator` norm of `compoundMatrix k M` equals the product of the `k` largest eigenvalues of
`M`. -/
theorem PosSemidef.l2_opNorm_compoundMatrix_eq_prod_sortDesc {d k : ℕ} (hk : k ≤ d)
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) :
    ‖Matrix.compoundMatrix k M‖ =
      ∏ j : Fin k, hM.isHermitian.eigenvalues
        (Tuple.sortDesc hM.isHermitian.eigenvalues ⟨j.val, j.isLt.trans_le hk⟩) := by
  let e := hM.isHermitian.eigenvalues
  let σ := Tuple.sortDesc e
  let U := hM.isHermitian.eigenvectorUnitary
  have hspec : M = (U : Matrix (Fin d) (Fin d) ℂ) * diagonal (fun i => (e i : ℂ)) *
      (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    simpa [U, e, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_real_eq_id] using hM.isHermitian.spectral_theorem
  let Uk : unitaryGroup (Set.powersetCard (Fin d) k) ℂ :=
    ⟨Matrix.compoundMatrix k (U : Matrix (Fin d) (Fin d) ℂ),
      compoundMatrix_mem_unitaryGroup k U.prop⟩
  let diagVec : Set.powersetCard (Fin d) k → ℂ :=
    fun S => ∏ j : Fin k, (e (ofFinEmbEquiv.symm S j) : ℂ)
  have hnorm : ‖Matrix.compoundMatrix k M‖ = ‖diagVec‖ := by
    conv_lhs => rw [hspec, compoundMatrix_mul, compoundMatrix_mul, compoundMatrix_conjTranspose]
    rw [show (Matrix.compoundMatrix k (U : Matrix (Fin d) (Fin d) ℂ))ᴴ =
        ((star Uk : unitaryGroup (Set.powersetCard (Fin d) k) ℂ) : Matrix _ _ ℂ) from rfl,
      show Matrix.compoundMatrix k (U : Matrix (Fin d) (Fin d) ℂ) = (Uk : Matrix _ _ ℂ) from rfl,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      compoundMatrix_diagonal, l2_opNorm_diagonal]
  let top : ℝ := ∏ j : Fin k, e (σ ⟨j.val, j.isLt.trans_le hk⟩)
  have htop_nn : 0 ≤ top := prod_nonneg fun j _ => hM.eigenvalues_nonneg _
  have hinj : Function.Injective fun j : Fin k => σ ⟨j.val, j.isLt.trans_le hk⟩ :=
    fun _ _ h => Fin.ext (Fin.mk.inj (σ.injective h))
  let Stop : Set.powersetCard (Fin d) k :=
    ⟨univ.image fun j : Fin k => σ ⟨j.val, j.isLt.trans_le hk⟩,
      show #(univ.image fun j : Fin k => σ ⟨j.val, j.isLt.trans_le hk⟩) = k by
        rw [card_image_of_injective _ hinj, card_fin]⟩
  rw [hnorm]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg htop_nn).mpr fun S => ?_) ?_
  · rw [norm_prod_ofFinEmbEquiv_eq hM.eigenvalues_nonneg S]
    have hT : #(S.val.image σ.symm) = k := by
      rw [card_image_of_injective _ σ.symm.injective, S.prop]
    have hrew : ∏ x ∈ S.val, e x = ∏ t ∈ S.val.image σ.symm, (e ∘ σ) t := by
      rw [prod_image fun _ _ _ _ h => σ.symm.injective h]
      exact prod_congr rfl fun x _ => by simp
    rw [hrew]
    exact prod_le_prod_initial_of_antitone hk (Tuple.antitone_sortDesc e)
      (fun i => hM.eigenvalues_nonneg (σ i)) hT
  · have hStop : top = ‖diagVec Stop‖ :=
      ((norm_prod_ofFinEmbEquiv_eq hM.eigenvalues_nonneg Stop).trans
        (prod_image fun _ _ _ _ h => hinj h)).symm
    exact hStop.trans_le (norm_le_pi_norm diagVec Stop)

end Complex

end Matrix
