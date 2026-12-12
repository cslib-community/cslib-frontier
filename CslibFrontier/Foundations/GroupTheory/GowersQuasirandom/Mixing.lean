/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.GowersQuasirandom.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef

/-!
# Rational Gowers Mixing, Nikolov–Pyber Triple Products, and Cayley Bicliques

This module derives quantitative mixing, product-free, triple-product coverage, and bipartite
Cayley graph bounds for `d`-quasirandom finite groups in pure `ℚ` and `ℤ` (after W. T. Gowers 2008,
L. Babai, N. Nikolov, and L. Pyber 2008, and N. Nikolov and L. Pyber 2011).

## Main definitions

* `Cslib.GroupTheory.groupMean`: empirical average `(∑ x : G, f x) / |G|` of a rational function
  on a finite group.

## Main results

* `Cslib.GroupTheory.rayleigh_mul_le_trace_mul_of_eigenspace_finrank_ge`: Rayleigh–trace
  multiplicity bound `d * ⟨v, T v⟩ ≤ tr(T) * ⟨v, v⟩` for symmetric positive semidefinite rational
  matrices whose nonzero complex eigenspaces have dimension at least `d`.
* `Cslib.GroupTheory.gowers_conv_l2_sq_le`: convolution `ℓ₂` bound for mean-zero functions.
* `Cslib.GroupTheory.gowers_bilinear_mixing_sq_le` and
  `Cslib.GroupTheory.gowers_triple_mixing_sq_le`: centered rational bilinear mixing and exact
  division-free integer set-triple mixing.
* `Cslib.GroupTheory.gowers_card_mul_le_of_disjoint`,
  `Cslib.GroupTheory.gowers_productFree_card_le`, and `Cslib.GroupTheory.gowers_card_mul_ge`:
  disjoint product-avoidance, product-free subset bound, and two-set product expansion.
* `Cslib.GroupTheory.nikolov_pyber_mul_triple_eq_univ_centered` and
  `Cslib.GroupTheory.nikolov_pyber_mul_triple_eq_univ`: triple-product coverage `A * B * C = univ`.
* `Cslib.GroupTheory.gowers_cayley_biclique_free`: bipartite Cayley Zarankiewicz and
  bipartite-Ramsey bounds.

## Implementation notes

Public declarations avoid `Real` and `Complex` completely. Internally,
`rayleigh_mul_le_trace_mul_of_eigenspace_finrank_ge` lifts the rational Gram matrix to `ℝ` and `ℂ`
to invoke Mathlib's real Hermitian spectral theorem and positive semidefinite nonnegativity, then
casts the resulting inequality back down to `ℚ`. `groupMean` is defined as an `@[expose] abbrev`
so that `gowers_bilinear_mixing_sq_le` stays free of `let`-bindings in its statement while
remaining definitionally transparent to callers.
-/

public section

namespace Cslib.GroupTheory

open Finset
open scoped BigOperators Matrix Pointwise

universe u

/-- Empirical mean `(∑ x : G, f x) / |G|` of a rational-valued function on a finite type. -/
abbrev groupMean {G : Type u} [Fintype G] (f : G → ℚ) : ℚ :=
  (∑ x : G, f x) / (Fintype.card G : ℚ)

/-! ### Rational Rayleigh–Trace Multiplicity Bound -/

/-- Lifting a symmetric positive semidefinite rational matrix to `ℝ` preserves positive
semidefiniteness by density of `ℚ` in `ℝ`. -/
private theorem posSemidef_map_real_of_rat {ι : Type u} [Fintype ι] {T : Matrix ι ι ℚ}
    (hTsym : Tᵀ = T) (hTpsd : ∀ u : ι → ℚ, 0 ≤ dotProduct u (T.mulVec u)) :
    (T.map (algebraMap ℚ ℝ)).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.IsSymm.map hTsym (algebraMap ℚ ℝ), fun x => ?_⟩
  have hcont : Continuous (fun y : ι → ℝ => dotProduct y ((T.map (algebraMap ℚ ℝ)).mulVec y)) := by
    unfold dotProduct Matrix.mulVec
    fun_prop
  refine (DenseRange.piMap fun _ : ι => Rat.denseRange_cast (𝕜 := ℝ)).induction_on x
    (isClosed_le continuous_const hcont) fun u => ?_
  simpa [dotProduct, Matrix.mulVec, Pi.map] using (Rat.cast_nonneg (K := ℝ)).mpr (hTpsd u)

/-- Shifted `ℂ`-diagonalization of a real Hermitian rational matrix via its real eigenvector
unitary. -/
private theorem map_complex_sub_smul_eq {ι : Type u} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℚ} (hTR : (T.map (algebraMap ℚ ℝ)).IsHermitian) (r : ℝ) :
    T.map (algebraMap ℚ ℂ) - (r : ℂ) • 1 =
      Complex.ofRealHom.mapMatrix (hTR.eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun i => (hTR.eigenvalues i : ℂ) - (r : ℂ)) *
        Complex.ofRealHom.mapMatrix (star (hTR.eigenvectorUnitary : Matrix ι ι ℝ)) := by
  let φ := Complex.ofRealHom.mapMatrix (m := ι)
  let U : Matrix ι ι ℝ := hTR.eigenvectorUnitary
  have hU : U * star U = 1 := hTR.eigenvectorUnitary.property.right
  have hspec : T.map (algebraMap ℚ ℝ) = U * Matrix.diagonal hTR.eigenvalues * star U := by
    simpa only [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hTR.spectral_theorem
  have hmapC : T.map (algebraMap ℚ ℂ) = φ (T.map (algebraMap ℚ ℝ)) :=
    Matrix.ext fun i k => by simp [φ]
  have hdiag : φ (Matrix.diagonal hTR.eigenvalues) =
      Matrix.diagonal (fun i => (hTR.eigenvalues i : ℂ)) :=
    Matrix.diagonal_map (map_zero _)
  rw [hmapC, congrArg φ hspec, map_mul, map_mul, hdiag, ← Matrix.diagonal_sub, Matrix.mul_sub,
    Matrix.sub_mul, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, ← map_mul, hU, map_one]

/-- **Rational Rayleigh–Trace Multiplicity Bound:** if `T : Matrix ι ι ℚ` is symmetric and positive
semidefinite, and every nonzero eigenspace `ker (T_K - μ I)` over an algebraically closed field `K`
of characteristic zero has dimension at least `d`, then
`d * ⟨v, T v⟩ ≤ tr(T) * ⟨v, v⟩` for all `v : ι → ℚ`. -/
theorem rayleigh_mul_le_trace_mul_of_eigenspace_finrank_ge {d : ℕ} {ι : Type u} [Fintype ι]
    {T : Matrix ι ι ℚ} (hTsym : Tᵀ = T)
    (hTpsd : ∀ u : ι → ℚ, 0 ≤ dotProduct u (T.mulVec u))
    (hmult : ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (μ : K), μ ≠ 0 →
      LinearMap.ker ((T.map (algebraMap ℚ K)).mulVecLin - μ • LinearMap.id) ≠ ⊥ →
      d ≤ Module.finrank K
        (LinearMap.ker ((T.map (algebraMap ℚ K)).mulVecLin - μ • LinearMap.id)))
    (v : ι → ℚ) :
    (d : ℚ) * dotProduct v (T.mulVec v) ≤ T.trace * dotProduct v v := by
  classical
  let TR : Matrix ι ι ℝ := T.map (algebraMap ℚ ℝ)
  let TC : Matrix ι ι ℂ := T.map (algebraMap ℚ ℂ)
  have hTR_psd : TR.PosSemidef := posSemidef_map_real_of_rat hTsym hTpsd
  let hTR := hTR_psd.isHermitian
  let μ := hTR.eigenvalues
  let U : Matrix ι ι ℝ := hTR.eigenvectorUnitary
  have hU_mul : U * star U = 1 := hTR.eigenvectorUnitary.property.right
  have hTR_spec : TR = U * Matrix.diagonal μ * star U := by
    simpa only [U, μ, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hTR.spectral_theorem
  -- Every eigenvalue `μ j` has complex multiplicity `≥ d`, giving `d * μ j ≤ tr(T)`
  have hμ_le (j : ι) : (d : ℝ) * μ j ≤ TR.trace := by
    by_cases hμj : μ j = 0
    · rw [hμj, mul_zero, hTR.trace_eq_sum_eigenvalues]
      exact Finset.sum_nonneg fun i _ => hTR_psd.eigenvalues_nonneg i
    let φ := Complex.ofRealHom.mapMatrix (m := ι)
    have hrank : (TC - (μ j : ℂ) • 1).rank = Fintype.card {i : ι // μ i ≠ μ j} := by
      have hU_unit : IsUnit U := Unitary.isUnit_coe (U := hTR.eigenvectorUnitary)
      rw [map_complex_sub_smul_eq hTR (μ j), Matrix.rank_mul_eq_left_of_isUnit_det _ _
          ((Matrix.isUnit_iff_isUnit_det _).mp (hU_unit.star.map φ)),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _
          ((Matrix.isUnit_iff_isUnit_det _).mp (hU_unit.map φ)),
        Matrix.rank_diagonal]
      exact Fintype.card_congr <| Equiv.subtypeEquivRight fun i => by
        rw [ne_eq, sub_eq_zero, Complex.ofReal_inj]
    have hlin_sub : (TC - (μ j : ℂ) • 1).mulVecLin = TC.mulVecLin - (μ j : ℂ) • LinearMap.id :=
      LinearMap.ext fun u => by simp
    have hdim : Module.finrank ℂ (LinearMap.ker (TC.mulVecLin - (μ j : ℂ) • LinearMap.id)) =
        Fintype.card {i : ι // μ i = μ j} := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (TC - (μ j : ℂ) • 1).mulVecLin
      rw [Matrix.finrank_range_mulVecLin, hrank, Fintype.card_subtype_compl, Module.finrank_pi,
        hlin_sub] at hrn
      exact Nat.add_left_cancel (hrn.trans (Nat.sub_add_cancel (Fintype.card_subtype_le _)).symm)
    have hcard_ge : d ≤ #(Finset.univ.filter (fun i : ι => μ i = μ j)) :=
      Fintype.card_subtype (fun i : ι => μ i = μ j) ▸ hdim ▸
        hmult ℂ (μ j : ℂ) (Complex.ofReal_ne_zero.mpr hμj) fun hbot =>
          ((Fintype.card_pos_iff (α := {i : ι // μ i = μ j})).mpr ⟨⟨j, rfl⟩⟩).ne
            (by rwa [hbot, finrank_bot] at hdim)
    calc
      (d : ℝ) * μ j ≤ (#(Finset.univ.filter (fun i : ι => μ i = μ j)) : ℝ) * μ j :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_ge) (hTR_psd.eigenvalues_nonneg j)
      _ = ∑ i ∈ Finset.univ.filter (fun i : ι => μ i = μ j), μ i := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).right.symm
      _ ≤ TR.trace := hTR.trace_eq_sum_eigenvalues ▸
        Finset.sum_le_univ_sum_of_nonneg hTR_psd.eigenvalues_nonneg
  -- Diagonalize the quadratic form in the eigenbasis `w = Uᵀ v`
  let vR : ι → ℝ := fun k => (v k : ℝ)
  let w : ι → ℝ := (star U) *ᵥ vR
  have hquad : ∀ f : ι → ℝ,
      vR ⬝ᵥ ((U * Matrix.diagonal f * star U) *ᵥ vR) = ∑ i, w i ^ 2 * f i := fun f => by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial U,
      ← Matrix.star_eq_conjTranspose]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w, Matrix.mulVec_diagonal]
    ring
  have hquad_TR : vR ⬝ᵥ (TR *ᵥ vR) = ∑ i, w i ^ 2 * μ i := hTR_spec.symm ▸ hquad μ
  have hquad_norm : vR ⬝ᵥ vR = ∑ i, w i ^ 2 := by
    simpa only [Matrix.diagonal_one, Matrix.mul_one, hU_mul, Matrix.one_mulVec, mul_one]
      using hquad (fun _ => 1)
  have hreal : (d : ℝ) * (vR ⬝ᵥ (TR *ᵥ vR)) ≤ TR.trace * (vR ⬝ᵥ vR) := by
    rw [hquad_TR, hquad_norm, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [hμ_le i, sq_nonneg (w i)]
  exact (Rat.cast_le (K := ℝ)).mp <| by
    simpa [TR, vR, dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag] using hreal

/-! ### Gowers Convolution, Bilinear Mixing, and Set-Triple Mixing -/

section Mixing

variable {d : ℕ} {G : Type u} [Group G] [Fintype G]

/-- Every nonzero eigenvector of the Gram matrix `Mᵀ * M` of a mean-zero convolution kernel `f`
sums to zero. -/
private theorem convGram_eigenspace_sum_zero {K : Type} [Field K] [CharZero K]
    {f : G → ℚ} (hf : ∑ g : G, f g = 0) {μ : K} (hμ : μ ≠ 0) {u : G → K}
    (hu : (((Matrix.of (fun x y : G => f (x * y⁻¹)))ᵀ *
      Matrix.of (fun x y : G => f (x * y⁻¹))).map (algebraMap ℚ K)).mulVec u = μ • u) :
    ∑ x : G, u x = 0 := by
  let ιK := algebraMap ℚ K
  have hreassoc : ∀ x : G, ∑ z : G, (∑ y : G, ιK (f (y * x⁻¹)) * ιK (f (y * z⁻¹))) * u z =
      ∑ y : G, ∑ z : G, ιK (f (y * x⁻¹)) * (ιK (f (y * z⁻¹)) * u z) := fun x => by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  have hμ_sum : μ * ∑ x : G, u x = 0 := by
    calc
      μ * ∑ x : G, u x = ∑ x : G, (μ • u) x := by
        rw [Finset.mul_sum]
        rfl
      _ = ∑ x : G, ∑ z : G, (∑ y : G, ιK (f (y * x⁻¹)) * ιK (f (y * z⁻¹))) * u z := by
        rw [← hu]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, ιK]
      _ = ∑ y : G, (∑ x : G, ιK (f (y * x⁻¹))) * (∑ z : G, ιK (f (y * z⁻¹)) * u z) := by
        simp_rw [hreassoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun y _ => by
        have hfy : ∑ x : G, ιK (f (y * x⁻¹)) = 0 := by
          rw [← map_sum, Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft y))
            (fun x => f (y * x⁻¹)) f fun _ => rfl, hf, map_zero]
        rw [hfy, zero_mul]
  exact (mul_eq_zero.mp hμ_sum).resolve_left hμ

/-- **Gowers's Convolution `ℓ₂` Operator Inequality (2008)** in pure `ℚ`: for every mean-zero
`f : G → ℚ` and every `v : G → ℚ`,
`d * ∑ x, (∑ y, f (x * y⁻¹) * v y)² ≤ |G| * (∑ g, f g²) * (∑ y, v y²)`. -/
theorem gowers_conv_l2_sq_le (hG : IsQuasirandomGroup d G)
    {f : G → ℚ} (hf : ∑ g : G, f g = 0) (v : G → ℚ) :
    (d : ℚ) * ∑ x : G, (∑ y : G, f (x * y⁻¹) * v y) ^ 2 ≤
      (Fintype.card G : ℚ) * (∑ g : G, f g ^ 2) * (∑ y : G, v y ^ 2) := by
  classical
  let M : Matrix G G ℚ := Matrix.of fun x y => f (x * y⁻¹)
  let T : Matrix G G ℚ := Mᵀ * M
  have hTsym : Tᵀ = T := by
    simp only [T, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hTform : ∀ u : G → ℚ,
      dotProduct u (T.mulVec u) = ∑ x : G, (∑ y : G, f (x * y⁻¹) * u y) ^ 2 := fun u => by
    have hmul : T.mulVec u = Mᵀ.mulVec (M.mulVec u) := (Matrix.mulVec_mulVec u Mᵀ M).symm
    rw [hmul, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, sq, Matrix.mulVec, M, Matrix.of_apply]
  have hTtrace : T.trace = (Fintype.card G : ℚ) * ∑ g : G, f g ^ 2 := by
    dsimp only [Matrix.trace, Matrix.diag, T, M]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ← sq]
    rw [Finset.sum_congr rfl fun y _ => Fintype.sum_equiv (Equiv.mulRight y⁻¹)
      (fun x => f (x * y⁻¹) ^ 2) (fun g => f g ^ 2) fun _ => rfl]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hvdot : ∑ y : G, v y ^ 2 = dotProduct v v := by
    simp only [dotProduct, sq]
  rw [← hTform v, ← hTtrace, hvdot]
  refine rayleigh_mul_le_trace_mul_of_eigenspace_finrank_ge hTsym
    (fun u => hTform u ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun K _ _ _ μ hμ hEμ => ?_) v
  -- Invert coordinates `u ↦ (x ↦ u x⁻¹)` to convert right-shift invariance into left-invariance
  let ιK := algebraMap ℚ K
  let invMap : (G → K) →ₗ[K] (G → K) :=
    { toFun := fun u x => u x⁻¹
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinv_inj : Function.Injective invMap := fun u₁ u₂ h =>
    funext fun x => by simpa [invMap] using congrFun h x⁻¹
  let Eμ := LinearMap.ker ((T.map ιK).mulVecLin - μ • LinearMap.id)
  have hW_ne : Eμ.map invMap ≠ ⊥ := by
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEμ
    intro hbot
    exact hu0 (hinv_inj ((Submodule.mem_bot K).mp (hbot ▸ Submodule.mem_map_of_mem hu)))
  have hW_aug : Eμ.map invMap ≤ groupAugSpace K G := by
    rintro _ ⟨u, hu, rfl⟩
    change ∑ x : G, u x⁻¹ = 0
    have hsum_eq : ∑ x : G, u x⁻¹ = ∑ x : G, u x :=
      Fintype.sum_equiv (Equiv.inv G) _ _ fun _ => rfl
    rw [hsum_eq]
    exact convGram_eigenspace_sum_zero hf hμ (sub_eq_zero.mp (LinearMap.mem_ker.mp hu))
  have hTK_shift : ∀ g x z : G, (T.map ιK) (x * g) (z * g) = (T.map ιK) x z := fun g x z => by
    dsimp only [T, M]
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      map_sum, map_mul]
    refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun y => ?_
    simp only [Equiv.coe_mulRight, mul_inv_rev, ← mul_assoc]
  have hW_inv : ∀ g f', f' ∈ Eμ.map invMap → (fun x => f' (g⁻¹ * x)) ∈ Eμ.map invMap := by
    rintro g _ ⟨u, hu, rfl⟩
    have heig : (T.map ιK).mulVec u = μ • u := sub_eq_zero.mp (LinearMap.mem_ker.mp hu)
    refine ⟨fun x => u (x * g), LinearMap.mem_ker.mpr (sub_eq_zero.mpr (funext fun x => ?_)),
      funext fun x => ?_⟩
    · calc
        ∑ z : G, (T.map ιK) x z * u (z * g)
          = ∑ z : G, (T.map ιK) (x * g) (z * g) * u (z * g) :=
            Finset.sum_congr rfl fun z _ => by rw [hTK_shift]
        _ = (T.map ιK).mulVec u (x * g) := Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => rfl
        _ = μ * u (x * g) := congrFun heig (x * g)
    · change u (x⁻¹ * g) = u (g⁻¹ * x)⁻¹
      rw [mul_inv_rev, inv_inv]
  have hdim : Module.finrank K (Eμ.map invMap) = Module.finrank K Eμ := by
    have heq : LinearMap.range (invMap.comp Eμ.subtype) = Eμ.map invMap := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [← heq]
    exact LinearMap.finrank_range_of_inj (hinv_inj.comp Subtype.val_injective)
  exact hdim ▸ hG K (Eμ.map invMap) hW_ne hW_aug hW_inv

/-- Centering a function on a finite group produces a mean-zero function. -/
private theorem sum_sub_groupMean_eq_zero (f : G → ℚ) :
    ∑ x : G, (f x - groupMean f) = 0 := by
  have hN : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [groupMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hN, sub_self]

/-- Subtracting the empirical means cancels all cross terms in the trilinear sum
`∑ x, ∑ y, f x * g y * h (x * y)`. -/
private theorem trilinear_centered_eq (f g h : G → ℚ) :
    (∑ x : G, ∑ y : G, f x * g y * h (x * y)) -
        (Fintype.card G : ℚ) ^ 2 * groupMean f * groupMean g * groupMean h =
      ∑ x : G, ∑ y : G, (f x - groupMean f) * (g y - groupMean g) * (h (x * y) - groupMean h) := by
  let f₀ : G → ℚ := fun x => f x - groupMean f
  let g₀ : G → ℚ := fun y => g y - groupMean g
  have hN : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hf₀ : ∑ x : G, f₀ x = 0 := sum_sub_groupMean_eq_zero f
  have hg₀ : ∑ y : G, g₀ y = 0 := sum_sub_groupMean_eq_zero g
  -- Step 1: drop `- groupMean h` (cross term vanishes since `∑ g₀ = 0`)
  have step1 : ∑ x : G, ∑ y : G, f₀ x * g₀ y * (h (x * y) - groupMean h) =
      ∑ x : G, ∑ y : G, f₀ x * g₀ y * h (x * y) := by
    have hzero (x : G) : ∑ y : G, f₀ x * g₀ y * groupMean h = 0 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hg₀, mul_zero, zero_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hzero, Finset.sum_const_zero, sub_zero]
  -- Step 2: drop `- groupMean g` (cross term vanishes since `∑_y h (x * y) = ∑ h`)
  have step2 : ∑ x : G, ∑ y : G, f₀ x * g₀ y * h (x * y) =
      ∑ x : G, ∑ y : G, f₀ x * g y * h (x * y) := by
    have hshift (x : G) : ∑ y : G, f₀ x * groupMean g * h (x * y) =
        f₀ x * (groupMean g * ∑ z : G, h z) := by
      rw [← Finset.mul_sum,
        Fintype.sum_equiv (Equiv.mulLeft x) (fun y => h (x * y)) h fun _ => rfl, mul_assoc]
    have hzero : ∑ x : G, ∑ y : G, f₀ x * groupMean g * h (x * y) = 0 := by
      simp_rw [hshift]
      rw [← Finset.sum_mul, hf₀, zero_mul]
    dsimp only [g₀]
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, hzero, sub_zero]
  -- Step 3: drop `- groupMean f` (cross term equals `|G|² * μ_f * μ_g * μ_h`)
  have step3 : ∑ x : G, ∑ y : G, f₀ x * g y * h (x * y) =
      (∑ x : G, ∑ y : G, f x * g y * h (x * y)) -
        (Fintype.card G : ℚ) ^ 2 * groupMean f * groupMean g * groupMean h := by
    have hcross : ∑ x : G, ∑ y : G, groupMean f * g y * h (x * y) =
        (Fintype.card G : ℚ) ^ 2 * groupMean f * groupMean g * groupMean h := by
      rw [Finset.sum_comm]
      have hinner (y : G) : ∑ x : G, groupMean f * g y * h (x * y) =
          (groupMean f * ∑ z : G, h z) * g y := by
        rw [← Finset.mul_sum,
          Fintype.sum_equiv (Equiv.mulRight y) (fun x => h (x * y)) h fun _ => rfl]
        ring
      simp_rw [hinner, ← Finset.mul_sum, groupMean]
      field_simp [hN]
    dsimp only [f₀]
    simp_rw [sub_mul, Finset.sum_sub_distrib, hcross]
  exact (step1.trans (step2.trans step3)).symm

/-- Reindexing the trilinear sum as the inner product of `h` with the convolution of `f` and `g`. -/
private theorem trilinear_eq_sum_conv (f g h : G → ℚ) :
    ∑ x : G, ∑ y : G, f x * g y * h (x * y) =
      ∑ z : G, h z * ∑ y : G, f (z * y⁻¹) * g y := by
  rw [Finset.sum_comm]
  calc
    ∑ y : G, ∑ x : G, f x * g y * h (x * y)
      = ∑ y : G, ∑ z : G, f (z * y⁻¹) * g y * h z :=
        Finset.sum_congr rfl fun y _ =>
          Fintype.sum_equiv (Equiv.mulRight y) _ _ fun x => by
            change f x * g y * h (x * y) = f (x * y * y⁻¹) * g y * h (x * y)
            rw [mul_inv_cancel_right]
    _ = ∑ z : G, ∑ y : G, h z * (f (z * y⁻¹) * g y) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ z : G, h z * ∑ y : G, f (z * y⁻¹) * g y :=
        Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

/-- **Gowers's Centered Bilinear Mixing Inequality (2008)** in pure `ℚ`. -/
theorem gowers_bilinear_mixing_sq_le (hG : IsQuasirandomGroup d G) (f g h : G → ℚ) :
    (d : ℚ) * ((∑ x : G, ∑ y : G, f x * g y * h (x * y)) -
        (Fintype.card G : ℚ) ^ 2 * groupMean f * groupMean g * groupMean h) ^ 2 ≤
      (Fintype.card G : ℚ) * (∑ x : G, (f x - groupMean f) ^ 2) *
        (∑ y : G, (g y - groupMean g) ^ 2) * (∑ z : G, (h z - groupMean h) ^ 2) := by
  let f₀ : G → ℚ := fun x => f x - groupMean f
  let g₀ : G → ℚ := fun y => g y - groupMean g
  let h₀ : G → ℚ := fun z => h z - groupMean h
  rw [trilinear_centered_eq, trilinear_eq_sum_conv f₀ g₀ h₀]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ h₀
    (fun z => ∑ y : G, f₀ (z * y⁻¹) * g₀ y)
  have hconv := gowers_conv_l2_sq_le hG (sum_sub_groupMean_eq_zero f) g₀
  have hh_nonneg : 0 ≤ ∑ z : G, h₀ z ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    (d : ℚ) * (∑ z : G, h₀ z * ∑ y : G, f₀ (z * y⁻¹) * g₀ y) ^ 2
      ≤ (d : ℚ) * ((∑ z : G, h₀ z ^ 2) *
          (∑ z : G, (∑ y : G, f₀ (z * y⁻¹) * g₀ y) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg d)
    _ = (∑ z : G, h₀ z ^ 2) *
          ((d : ℚ) * ∑ z : G, (∑ y : G, f₀ (z * y⁻¹) * g₀ y) ^ 2) := by ring
    _ ≤ (∑ z : G, h₀ z ^ 2) *
          ((Fintype.card G : ℚ) * (∑ x : G, f₀ x ^ 2) * (∑ y : G, g₀ y ^ 2)) :=
        mul_le_mul_of_nonneg_left hconv hh_nonneg
    _ = (Fintype.card G : ℚ) * (∑ x : G, (f x - groupMean f) ^ 2) *
          (∑ y : G, (g y - groupMean g) ^ 2) * (∑ z : G, (h z - groupMean h) ^ 2) := by ring

/-- Centered `ℓ₂` variance of the `0`/`1` indicator of a subset `S ⊆ G`. -/
private theorem indicator_centered_sq_sum [DecidableEq G] (S : Finset G) :
    ∑ x : G, ((if x ∈ S then (1 : ℚ) else 0) -
        groupMean (fun y : G => if y ∈ S then (1 : ℚ) else 0)) ^ 2 =
      (#S : ℚ) * ((Fintype.card G - #S : ℕ) : ℚ) / (Fintype.card G : ℚ) := by
  let N : ℚ := (Fintype.card G : ℚ)
  let ind : G → ℚ := fun x => if x ∈ S then 1 else 0
  have hN_ne : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hind_sum : ∑ x : G, ind x = (#S : ℚ) := by
    simp [ind]
  have hmean : groupMean ind = (#S : ℚ) / N := by
    simp only [groupMean, hind_sum, N]
  have hsub : ((Fintype.card G - #S : ℕ) : ℚ) = N - (#S : ℚ) :=
    Nat.cast_sub (Finset.card_le_univ S)
  have hsq : ∀ x : G, (ind x - (#S : ℚ) / N) ^ 2 =
      ind x - 2 * ((#S : ℚ) / N) * ind x + ((#S : ℚ) / N) ^ 2 := fun x => by
    by_cases hx : x ∈ S <;> simp only [ind, hx, ite_true, ite_false] <;> ring
  change ∑ x : G, (ind x - groupMean ind) ^ 2 = _
  rw [hmean]
  simp_rw [hsq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hind_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsub]
  field_simp [hN_ne]
  ring

/-- **Gowers's Set-Triple Mixing Inequality (2008)** in exact division-free `ℤ`. -/
theorem gowers_triple_mixing_sq_le [DecidableEq G]
    (hG : IsQuasirandomGroup d G) (A B C : Finset G) :
    (d : ℤ) * (((Fintype.card G * #{ab ∈ A ×ˢ B | ab.fst * ab.snd ∈ C} : ℕ) : ℤ) -
        (#A * #B * #C : ℤ)) ^ 2 ≤
      ((#A * (Fintype.card G - #A) * #B * (Fintype.card G - #B) *
        #C * (Fintype.card G - #C) : ℕ) : ℤ) := by
  let N : ℚ := (Fintype.card G : ℚ)
  have hN_ne : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let ind : Finset G → G → ℚ := fun S x => if x ∈ S then 1 else 0
  have hind_mean : ∀ S : Finset G, groupMean (ind S) = (#S : ℚ) / N := fun S => by
    simp [groupMean, ind, N]
  have htriple : ∑ x : G, ∑ y : G, ind A x * ind B y * ind C (x * y) =
      (#{ab ∈ A ×ˢ B | ab.fst * ab.snd ∈ C} : ℚ) := by
    have hprod : ∑ ab : G × G, ind A ab.fst * ind B ab.snd * ind C (ab.fst * ab.snd) =
        ∑ x : G, ∑ y : G, ind A x * ind B y * ind C (x * y) := Fintype.sum_prod_type _
    rw [← hprod]
    have hfilt : #{ab ∈ A ×ˢ B | ab.fst * ab.snd ∈ C} =
        #{ab : G × G | ab.fst ∈ A ∧ ab.snd ∈ B ∧ ab.fst * ab.snd ∈ C} := by
      congr 1
      ext ⟨x, y⟩
      simp [and_assoc]
    rw [hfilt, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> by_cases hxy : x * y ∈ C <;>
      simp [ind, hx, hy, hxy]
  -- Specialize bilinear mixing to indicator functions and clear the denominator `N ^ 2`
  have hbm := gowers_bilinear_mixing_sq_le hG (ind A) (ind B) (ind C)
  rw [htriple, indicator_centered_sq_sum A, indicator_centered_sq_sum B,
    indicator_centered_sq_sum C, hind_mean A, hind_mean B, hind_mean C] at hbm
  have hmul := mul_le_mul_of_nonneg_left hbm (sq_nonneg N)
  have hL : N ^ 2 * ((d : ℚ) * ((#{ab ∈ A ×ˢ B | ab.fst * ab.snd ∈ C} : ℚ) -
      N ^ 2 * ((#A : ℚ) / N) * ((#B : ℚ) / N) * ((#C : ℚ) / N)) ^ 2) =
      (d : ℚ) * (N * (#{ab ∈ A ×ˢ B | ab.fst * ab.snd ∈ C} : ℚ) -
        (#A : ℚ) * (#B : ℚ) * (#C : ℚ)) ^ 2 := by
    field_simp [hN_ne]
  have hR : N ^ 2 * (N * ((#A : ℚ) * ((Fintype.card G - #A : ℕ) : ℚ) / N) *
      ((#B : ℚ) * ((Fintype.card G - #B : ℕ) : ℚ) / N) *
      ((#C : ℚ) * ((Fintype.card G - #C : ℕ) : ℚ) / N)) =
      (#A : ℚ) * ((Fintype.card G - #A : ℕ) : ℚ) * (#B : ℚ) * ((Fintype.card G - #B : ℕ) : ℚ) *
      (#C : ℚ) * ((Fintype.card G - #C : ℕ) : ℚ) := by
    field_simp [hN_ne]
  rw [hL, hR] at hmul
  have hqZ : ((((d : ℤ) * (((Fintype.card G * #{ab ∈ A ×ˢ B | ab.fst * ab.snd ∈ C} : ℕ) : ℤ) -
        (#A * #B * #C : ℤ)) ^ 2) : ℤ) : ℚ) ≤
      ((((#A * (Fintype.card G - #A) * #B * (Fintype.card G - #B) *
        #C * (Fintype.card G - #C) : ℕ) : ℤ)) : ℚ) := by
    push_cast
    exact hmul
  exact Int.cast_le.mp hqZ

/-! ### Product-Free Subsets, Nikolov–Pyber Coverage, and Cayley Bicliques -/

/-- **Gowers's Disjoint Product-Avoidance Bound (2008):** if `a * b ∉ C` for all `a ∈ A` and
`b ∈ B`, then `d * #A * #B * #C ≤ (|G| - #A) * (|G| - #B) * (|G| - #C)`. -/
theorem gowers_card_mul_le_of_disjoint (hG : IsQuasirandomGroup d G) {A B C : Finset G}
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, a * b ∉ C) :
    d * #A * #B * #C ≤ (Fintype.card G - #A) * (Fintype.card G - #B) * (Fintype.card G - #C) := by
  classical
  have hmix := gowers_triple_mixing_sq_le hG A B C
  have hzero : #{ab ∈ A ×ˢ B | ab.fst * ab.snd ∈ C} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_product] at hab
    exact hdisj a hab.left b hab.right
  rw [hzero, mul_zero, Nat.cast_zero, zero_sub, neg_sq] at hmix
  have hnat : d * (#A * #B * #C) ^ 2 ≤
      #A * (Fintype.card G - #A) * #B * (Fintype.card G - #B) * #C * (Fintype.card G - #C) := by
    exact_mod_cast hmix
  by_cases hp : #A * #B * #C = 0
  · have hlhs : d * #A * #B * #C = 0 := by
      calc
        d * #A * #B * #C = d * (#A * #B * #C) := by ring
        _ = 0 := by rw [hp, mul_zero]
    rw [hlhs]
    exact Nat.zero_le _
  · have hpos : 0 < #A * #B * #C := Nat.pos_of_ne_zero hp
    have hrew : (d * #A * #B * #C) * (#A * #B * #C) ≤
        ((Fintype.card G - #A) * (Fintype.card G - #B) * (Fintype.card G - #C)) *
          (#A * #B * #C) := by
      calc
        (d * #A * #B * #C) * (#A * #B * #C) = d * (#A * #B * #C) ^ 2 := by ring
        _ ≤ #A * (Fintype.card G - #A) * #B * (Fintype.card G - #B) * #C *
              (Fintype.card G - #C) := hnat
        _ = ((Fintype.card G - #A) * (Fintype.card G - #B) * (Fintype.card G - #C)) *
              (#A * #B * #C) := by ring
    exact Nat.le_of_mul_le_mul_right hrew hpos

/-- **Gowers's Product-Free Subset Bound (2008):** `d * #A ^ 3 ≤ (|G| - #A) ^ 3`. -/
theorem gowers_productFree_card_le (hG : IsQuasirandomGroup d G)
    {A : Finset G} (hpf : ∀ a ∈ A, ∀ b ∈ A, a * b ∉ A) :
    d * #A ^ 3 ≤ (Fintype.card G - #A) ^ 3 := by
  have h := gowers_card_mul_le_of_disjoint hG hpf
  calc
    d * #A ^ 3 = d * #A * #A * #A := by ring
    _ ≤ (Fintype.card G - #A) * (Fintype.card G - #A) * (Fintype.card G - #A) := h
    _ = (Fintype.card G - #A) ^ 3 := by ring

/-- **Two-set product expansion:**
`d * #A * #B * |G| ≤ (d * #A * #B + (|G| - #A) * (|G| - #B)) * #(A * B)`. -/
theorem gowers_card_mul_ge [DecidableEq G] (hG : IsQuasirandomGroup d G) (A B : Finset G) :
    d * #A * #B * Fintype.card G ≤
      (d * #A * #B + (Fintype.card G - #A) * (Fintype.card G - #B)) * #(A * B) := by
  let C : Finset G := Finset.univ \ (A * B)
  have hdisj : ∀ a ∈ A, ∀ b ∈ B, a * b ∉ C := fun a ha b hb hc =>
    (Finset.mem_sdiff.mp hc).right (Finset.mul_mem_mul ha hb)
  have hcardC : #C = Fintype.card G - #(A * B) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hleAB : #(A * B) ≤ Fintype.card G := Finset.card_le_univ (A * B)
  have hsubC : Fintype.card G - (Fintype.card G - #(A * B)) = #(A * B) :=
    Nat.sub_sub_self hleAB
  have h := gowers_card_mul_le_of_disjoint hG hdisj
  rw [hcardC, hsubC] at h
  have hZ : ((d * #A * #B : ℕ) : ℤ) * ((Fintype.card G : ℤ) - (#(A * B) : ℤ)) ≤
      (((Fintype.card G - #A) * (Fintype.card G - #B) : ℕ) : ℤ) * (#(A * B) : ℤ) := by
    rw [← Nat.cast_sub hleAB]
    exact_mod_cast h
  have hZ' : ((d * #A * #B * Fintype.card G : ℕ) : ℤ) ≤
      (((d * #A * #B + (Fintype.card G - #A) * (Fintype.card G - #B)) * #(A * B) : ℕ) : ℤ) := by
    push_cast at hZ ⊢
    linarith
  exact_mod_cast hZ'

/-- **Babai–Nikolov–Pyber / Nikolov–Pyber Centered Triple-Product Theorem (2008/2011):** whenever
`(|G| - #A)(|G| - #B)(|G| - #C) < d * #A * #B * #C`, we have `A * B * C = univ`. -/
theorem nikolov_pyber_mul_triple_eq_univ_centered [DecidableEq G]
    (hG : IsQuasirandomGroup d G) {A B C : Finset G}
    (hcard : (Fintype.card G - #A) * (Fintype.card G - #B) * (Fintype.card G - #C) <
      d * #A * #B * #C) :
    A * B * C = univ := by
  ext z
  simp only [Finset.mem_univ, iff_true]
  by_contra hz
  let C' : Finset G := C.image (fun c => z * c⁻¹)
  have hC'_card : #C' = #C :=
    Finset.card_image_of_injective C fun _ _ hEq => inv_injective (mul_left_cancel hEq)
  have hdisj : ∀ a ∈ A, ∀ b ∈ B, a * b ∉ C' := by
    intro a ha b hb hc'
    obtain ⟨c, hc, hEq⟩ := Finset.mem_image.mp hc'
    apply hz
    have hz_eq : a * b * c = z := by
      rw [← hEq, mul_assoc, inv_mul_cancel, mul_one]
    rw [← hz_eq]
    exact Finset.mul_mem_mul (Finset.mul_mem_mul ha hb) hc
  have h := gowers_card_mul_le_of_disjoint hG hdisj
  rw [hC'_card] at h
  omega

/-- **Nikolov–Pyber Triple-Product Theorem (2011):** whenever
`|G| ^ 3 ≤ d * #A * #B * #C`, we have `A * B * C = univ`. -/
theorem nikolov_pyber_mul_triple_eq_univ [DecidableEq G]
    (hG : IsQuasirandomGroup d G) {A B C : Finset G}
    (hcard : Fintype.card G ^ 3 ≤ d * #A * #B * #C) :
    A * B * C = univ := by
  have hG_pos : 0 < Fintype.card G := Fintype.card_pos
  have hprod_pos : 0 < d * #A * #B * #C := lt_of_lt_of_le (pow_pos hG_pos 3) hcard
  have hA_pos : 0 < #A := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero, zero_mul, zero_mul] at hprod_pos
    exact Nat.lt_irrefl 0 hprod_pos
  have hB_pos : 0 < #B := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero, zero_mul] at hprod_pos
    exact Nat.lt_irrefl 0 hprod_pos
  have hC_pos : 0 < #C := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hprod_pos
    exact Nat.lt_irrefl 0 hprod_pos
  have hltA : Fintype.card G - #A < Fintype.card G := Nat.sub_lt hG_pos hA_pos
  have hltB : Fintype.card G - #B < Fintype.card G := Nat.sub_lt hG_pos hB_pos
  have hltC : Fintype.card G - #C < Fintype.card G := Nat.sub_lt hG_pos hC_pos
  have hstrict : (Fintype.card G - #A) * (Fintype.card G - #B) * (Fintype.card G - #C) <
      Fintype.card G ^ 3 := by
    calc
      (Fintype.card G - #A) * (Fintype.card G - #B) * (Fintype.card G - #C)
        ≤ (Fintype.card G - #A) * Fintype.card G * Fintype.card G :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_of_lt hltB)) (le_of_lt hltC)
      _ < Fintype.card G * Fintype.card G * Fintype.card G := by
          have hsq : 0 < Fintype.card G * Fintype.card G := mul_pos hG_pos hG_pos
          have h1 : (Fintype.card G - #A) * (Fintype.card G * Fintype.card G) <
              Fintype.card G * (Fintype.card G * Fintype.card G) :=
            Nat.mul_lt_mul_of_pos_right hltA hsq
          linarith
      _ = Fintype.card G ^ 3 := by ring
  exact nikolov_pyber_mul_triple_eq_univ_centered hG (lt_of_lt_of_le hstrict hcard)

/-- **Bipartite Cayley Zarankiewicz & Bipartite-Ramsey Bound:** in the bipartite Cayley graph
`(x, z) ↦ x⁻¹ * z ∈ S`, no `A ×ˢ C` is completely empty if `(|G|-#A)(|G|-#S)(|G|-#C) < d #A #S #C`,
and none is completely full if `(|G|-#A) #S (|G|-#C) < d #A (|G|-#S) #C`. -/
theorem gowers_cayley_biclique_free (hG : IsQuasirandomGroup d G) (S A C : Finset G) :
    ((Fintype.card G - #A) * (Fintype.card G - #S) * (Fintype.card G - #C) < d * #A * #S * #C →
      ∃ a ∈ A, ∃ c ∈ C, a⁻¹ * c ∈ S) ∧
    ((Fintype.card G - #A) * #S * (Fintype.card G - #C) < d * #A * (Fintype.card G - #S) * #C →
      ∃ a ∈ A, ∃ c ∈ C, a⁻¹ * c ∉ S) := by
  classical
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have hdisj : ∀ a ∈ A, ∀ s ∈ S, a * s ∉ C := fun a ha s hs hmem => by
      apply hno a ha (a * s) hmem
      rwa [inv_mul_cancel_left]
    have h := gowers_card_mul_le_of_disjoint hG hdisj
    omega
  · intro hlt
    by_contra hno
    push Not at hno
    let Sc : Finset G := Finset.univ \ S
    have hcardSc : #Sc = Fintype.card G - #S := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hsubSc : Fintype.card G - (Fintype.card G - #S) = #S :=
      Nat.sub_sub_self (Finset.card_le_univ S)
    have hdisj : ∀ a ∈ A, ∀ s ∈ Sc, a * s ∉ C := by
      intro a ha s hs hmem
      have hs_not : s ∉ S := (Finset.mem_sdiff.mp hs).right
      have hs_in : a⁻¹ * (a * s) ∈ S := hno a ha (a * s) hmem
      rw [inv_mul_cancel_left] at hs_in
      exact hs_not hs_in
    have h := gowers_card_mul_le_of_disjoint hG hdisj
    rw [hcardSc, hsubSc] at h
    omega

end Mixing

end Cslib.GroupTheory
