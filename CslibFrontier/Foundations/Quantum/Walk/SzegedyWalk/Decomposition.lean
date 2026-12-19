/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.Walk.SzegedyWalk.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Szegedy Quantum Walk: Orthogonal Invariant-Block Decomposition

Constructs the orthogonal direct-sum decomposition `EuclideanSpace ℂ (V × V) = busyOrth P ⊕
⨁ j, invBlock P j`, proves completeness (`starProjection_decomp`), invariance under
`szegedyStep P` and `szegedyWalk P`, eigenvector splitting, and inert swap-symmetry projections.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Matrix ComplexOrder Cslib.Quantum
open Cslib.Probability

public section

namespace Cslib.Quantum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Inert swap-symmetry projections on `ker Aᴴ ∩ ker Bᴴ` -/

/-- `szegedyInertPos V ψ` stays in `ker Aᴴ ∩ ker Bᴴ`. -/
theorem szegedyInertPos_mem_inert (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyIsometryA P)ᴴ.mulVec (szegedyInertPos V ψ) = 0 ∧
      (szegedyIsometryB P)ᴴ.mulVec (szegedyInertPos V ψ) = 0 := by
  simp [szegedyInertPos, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    szegedy_simps, hA, hB]

/-- `szegedyInertNeg V ψ` stays in `ker Aᴴ ∩ ker Bᴴ`. -/
theorem szegedyInertNeg_mem_inert (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyIsometryA P)ᴴ.mulVec (szegedyInertNeg V ψ) = 0 ∧
      (szegedyIsometryB P)ᴴ.mulVec (szegedyInertNeg V ψ) = 0 := by
  simp [szegedyInertNeg, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    szegedy_simps, hA, hB]

/-- On `ker Aᴴ ∩ ker Bᴴ`, `szegedyInertPos V ψ` is a `(+1)`-eigenvector of `szegedyStep P`. -/
theorem szegedyStep_mulVec_inertPos (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyStep P).mulVec (szegedyInertPos V ψ) = szegedyInertPos V ψ := by
  rw [szegedyStep_mulVec_of_kerA P (szegedyInertPos_mem_inert P hA hB).1, szegedyInertPos,
    Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, szegedySwap_mul_self,
    Matrix.one_mulVec, ← smul_neg, neg_sub]

/-- On `ker Aᴴ ∩ ker Bᴴ`, `szegedyInertNeg V ψ` is a `(-1)`-eigenvector of `szegedyStep P`. -/
theorem szegedyStep_mulVec_inertNeg (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyStep P).mulVec (szegedyInertNeg V ψ) = -(szegedyInertNeg V ψ) := by
  rw [szegedyStep_mulVec_of_kerA P (szegedyInertNeg_mem_inert P hA hB).1, szegedyInertNeg,
    Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, szegedySwap_mul_self,
    Matrix.one_mulVec, add_comm]

/-- On `ker Aᴴ ∩ ker Bᴴ`, `szegedyInertPos V ψ` is fixed by `szegedyWalk P`. -/
theorem szegedyWalk_mulVec_inertPos (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyWalk P).mulVec (szegedyInertPos V ψ) = szegedyInertPos V ψ :=
  have := szegedyInertPos_mem_inert P hA hB
  by grind

/-- On `ker Aᴴ ∩ ker Bᴴ`, `szegedyInertNeg V ψ` is fixed by `szegedyWalk P`. -/
theorem szegedyWalk_mulVec_inertNeg (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyWalk P).mulVec (szegedyInertNeg V ψ) = szegedyInertNeg V ψ :=
  have := szegedyInertNeg_mem_inert P hA hB
  by grind

/-! ### Orthogonal invariant-block decomposition -/

@[local simp]
private theorem toEuclideanLin_eq_toLp {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin M x = WithLp.toLp 2 (M.mulVec x.ofLp) :=
  WithLp.ofLp_injective 2 rfl

private theorem toEuclideanLin_mul_aux {l m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix l m ℂ) (N : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin (M * N) x = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N x) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec x.ofLp M N).symm

private theorem toEuclideanLin_inner_adjoint_aux {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (x : EuclideanSpace ℂ n) (y : EuclideanSpace ℂ m) :
    inner ℂ (Matrix.toEuclideanLin M x) y = inner ℂ x (Matrix.toEuclideanLin Mᴴ y) := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- Canonical orthonormal eigenbasis of `discriminantC P`. -/
@[expose] noncomputable def szegedyEigenbasis (P : MarkovChain V) :
    OrthonormalBasis V ℂ (EuclideanSpace ℂ V) :=
  (discriminantC_isHermitian P).eigenvectorBasis

/-- Real eigenvalues of `discriminantC P`, indexed by `V`. -/
@[expose] noncomputable def szegedyEigenvalue (P : MarkovChain V) (j : V) : ℝ :=
  (discriminantC_isHermitian P).eigenvalues j

/-- Invariant block `span {A (b j), B (b j)}` for the `j`-th eigenpair of `discriminantC P`. -/
@[expose] noncomputable def invBlock (P : MarkovChain V) (j : V) :
    Submodule ℂ (EuclideanSpace ℂ (V × V)) :=
  Submodule.span ℂ
    {WithLp.toLp 2 ((szegedyIsometryA P).mulVec (szegedyEigenbasis P j).ofLp),
     WithLp.toLp 2 ((szegedyIsometryB P).mulVec (szegedyEigenbasis P j).ofLp)}

/-- Common orthogonal complement `ker Aᴴ ⊓ ker Bᴴ` of the ranges of `A` and `B`. -/
@[expose] noncomputable def busyOrth (P : MarkovChain V) :
    Submodule ℂ (EuclideanSpace ℂ (V × V)) :=
  LinearMap.ker (Matrix.toEuclideanLin (szegedyIsometryA P)ᴴ) ⊓
    LinearMap.ker (Matrix.toEuclideanLin (szegedyIsometryB P)ᴴ)

/-- Indexed orthogonal block family over `Option V`: `none ↦ busyOrth P`,
`some j ↦ invBlock P j`. -/
@[expose] noncomputable def decompBlock (P : MarkovChain V) :
    Option V → Submodule ℂ (EuclideanSpace ℂ (V × V))
  | none => busyOrth P
  | some j => invBlock P j

/-- Proof-irrelevance bridge `szegedyEigenbasis P = hDc.eigenvectorBasis`. -/
theorem szegedyEigenbasis_eq_eigenvectorBasis (P : MarkovChain V)
    (hDc : (discriminantC P).IsHermitian) : szegedyEigenbasis P = hDc.eigenvectorBasis := rfl

/-- Proof-irrelevance bridge `szegedyEigenvalue P j = hDc.eigenvalues j`. -/
theorem szegedyEigenvalue_eq_eigenvalues (P : MarkovChain V)
    (hDc : (discriminantC P).IsHermitian) (j : V) : szegedyEigenvalue P j = hDc.eigenvalues j := rfl

/-- Eigenvector equation `(discriminantC P).mulVec (b j) = μ_j • (b j)`. -/
theorem szegedyEigenbasis_mulVec (P : MarkovChain V) (j : V) :
    (discriminantC P).mulVec (szegedyEigenbasis P j).ofLp =
      (szegedyEigenvalue P j : ℂ) • (szegedyEigenbasis P j).ofLp := funext fun x => by
  simpa only [szegedyEigenbasis, szegedyEigenvalue, Pi.smul_apply, Complex.real_smul,
    smul_eq_mul] using congrFun ((discriminantC_isHermitian P).mulVec_eigenvectorBasis j) x

/-- Euclidean linear-map form of the eigenvector equation for `szegedyEigenbasis P`. -/
theorem szegedyEigenbasis_toEuclideanLin (P : MarkovChain V) (j : V) :
    Matrix.toEuclideanLin (discriminantC P) (szegedyEigenbasis P j) =
      (szegedyEigenvalue P j : ℂ) • szegedyEigenbasis P j :=
  WithLp.ofLp_injective 2 (szegedyEigenbasis_mulVec P j)

/-- Every basis vector in `szegedyEigenbasis P` is nonzero. -/
theorem szegedyEigenbasis_ne_zero (P : MarkovChain V) (j : V) : szegedyEigenbasis P j ≠ 0 :=
  (szegedyEigenbasis P).orthonormal.ne_zero j

/-- `szegedyIsometryA P` preserves inner products (`Aᴴ A = I`). -/
@[szegedy_simps]
theorem inner_toEuclideanLin_szegedyIsometryA (P : MarkovChain V) (u v : EuclideanSpace ℂ V) :
    inner ℂ (Matrix.toEuclideanLin (szegedyIsometryA P) u)
      (Matrix.toEuclideanLin (szegedyIsometryA P) v) = inner ℂ u v := by simp [szegedy_simps]

/-- `szegedyIsometryB P` preserves inner products (`Bᴴ B = I`). -/
@[szegedy_simps]
theorem inner_toEuclideanLin_szegedyIsometryB (P : MarkovChain V) (u v : EuclideanSpace ℂ V) :
    inner ℂ (Matrix.toEuclideanLin (szegedyIsometryB P) u)
      (Matrix.toEuclideanLin (szegedyIsometryB P) v) = inner ℂ u v := by simp [szegedy_simps]

/-- Cross inner product `⟪A u, B v⟫ = ⟪u, D v⟫`. -/
@[szegedy_simps]
theorem inner_toEuclideanLin_szegedyIsometryA_B (P : MarkovChain V) (u v : EuclideanSpace ℂ V) :
    inner ℂ (Matrix.toEuclideanLin (szegedyIsometryA P) u)
      (Matrix.toEuclideanLin (szegedyIsometryB P) v) =
      inner ℂ u (Matrix.toEuclideanLin (discriminantC P) v) := by simp [szegedy_simps]

/-- Cross inner product `⟪B u, A v⟫ = ⟪u, D v⟫`. -/
@[szegedy_simps]
theorem inner_toEuclideanLin_szegedyIsometryB_A (P : MarkovChain V) (u v : EuclideanSpace ℂ V) :
    inner ℂ (Matrix.toEuclideanLin (szegedyIsometryB P) u)
      (Matrix.toEuclideanLin (szegedyIsometryA P) v) =
      inner ℂ u (Matrix.toEuclideanLin (discriminantC P) v) := by simp [szegedy_simps]

/-- Equivalent `Matrix.toEuclideanLin` span presentation of `invBlock P j`. -/
theorem invBlock_eq_span_toEuclideanLin (P : MarkovChain V) (j : V) :
    invBlock P j = Submodule.span ℂ
      {Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j),
       Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j)} := rfl

/-- Explicit linear-combination characterization of membership in `invBlock P j`. -/
theorem mem_invBlock_iff (P : MarkovChain V) (j : V) (φ : EuclideanSpace ℂ (V × V)) :
    φ ∈ invBlock P j ↔
      ∃ α β : ℂ,
        α • Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j) +
          β • Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j) = φ :=
  Submodule.mem_span_pair

/-- Explicit `WithLp.toLp` characterization of membership in `invBlock P j`. -/
theorem mem_invBlock_iff_toLp (P : MarkovChain V) (j : V) (φ : EuclideanSpace ℂ (V × V)) :
    φ ∈ invBlock P j ↔
      ∃ α β : ℂ,
        α • WithLp.toLp 2 ((szegedyIsometryA P).mulVec (szegedyEigenbasis P j).ofLp) +
          β • WithLp.toLp 2 ((szegedyIsometryB P).mulVec (szegedyEigenbasis P j).ofLp) = φ :=
  Submodule.mem_span_pair

/-- Coordinatewise `mulVec` characterization of membership in `busyOrth P`. -/
theorem mem_busyOrth_iff (P : MarkovChain V) (φ : EuclideanSpace ℂ (V × V)) :
    φ ∈ busyOrth P ↔
      (szegedyIsometryA P)ᴴ.mulVec φ.ofLp = 0 ∧ (szegedyIsometryB P)ᴴ.mulVec φ.ofLp = 0 := by
  have hker (M : Matrix V (V × V) ℂ) : Matrix.toEuclideanLin M φ = 0 ↔ M.mulVec φ.ofLp = 0 :=
    ⟨congrArg WithLp.ofLp, fun h => WithLp.ofLp_injective 2 h⟩
  simp only [busyOrth, Submodule.mem_inf, LinearMap.mem_ker, hker]

/-- Distinct invariant blocks `invBlock P j` and `invBlock P k` (`j ≠ k`) are orthogonal. -/
theorem invBlock_isOrtho (P : MarkovChain V) {j k : V} (hjk : j ≠ k) :
    invBlock P j ⟂ invBlock P k := Submodule.isOrtho_iff_inner_eq.mpr fun x hx y hy => by
  rcases (mem_invBlock_iff P j x).mp hx with ⟨α₁, β₁, rfl⟩
  rcases (mem_invBlock_iff P k y).mp hy with ⟨α₂, β₂, rfl⟩
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, szegedy_simps,
    szegedyEigenbasis_toEuclideanLin, (szegedyEigenbasis P).orthonormal.inner_eq_zero hjk,
    mul_zero, add_zero]

/-- Elementwise orthogonality between distinct invariant blocks. -/
theorem inner_eq_zero_of_mem_invBlock (P : MarkovChain V) {j k : V} (hjk : j ≠ k)
    {x y : EuclideanSpace ℂ (V × V)} (hx : x ∈ invBlock P j) (hy : y ∈ invBlock P k) :
    inner ℂ x y = 0 :=
  (invBlock_isOrtho P hjk).inner_eq hx hy

/-- Every invariant block `invBlock P j` is orthogonal to `busyOrth P`. -/
theorem invBlock_isOrtho_busyOrth (P : MarkovChain V) (j : V) :
    invBlock P j ⟂ busyOrth P := Submodule.isOrtho_iff_inner_eq.mpr fun x hx y hy => by
  rcases (mem_invBlock_iff P j x).mp hx with ⟨α, β, rfl⟩
  simp only [busyOrth, Submodule.mem_inf, LinearMap.mem_ker] at hy
  simp only [inner_add_left, inner_smul_left, toEuclideanLin_inner_adjoint_aux,
    hy.1, hy.2, inner_zero_right, mul_zero, add_zero]

/-- `busyOrth P` is orthogonal to every invariant block `invBlock P j`. -/
theorem busyOrth_isOrtho_invBlock (P : MarkovChain V) (j : V) : busyOrth P ⟂ invBlock P j :=
  (invBlock_isOrtho_busyOrth P j).symm

/-- Elementwise orthogonality between `invBlock P j` and `busyOrth P`. -/
theorem inner_eq_zero_of_mem_invBlock_busyOrth (P : MarkovChain V) (j : V)
    {x y : EuclideanSpace ℂ (V × V)} (hx : x ∈ invBlock P j) (hy : y ∈ busyOrth P) :
    inner ℂ x y = 0 :=
  (invBlock_isOrtho_busyOrth P j).inner_eq hx hy

/-- The family `j ↦ invBlock P j` forms an `OrthogonalFamily`. -/
theorem invBlock_orthogonalFamily (P : MarkovChain V) :
    OrthogonalFamily ℂ (fun j : V => ↥(invBlock P j)) (fun j => (invBlock P j).subtypeₗᵢ) :=
  fun _ _ hjk x y => (invBlock_isOrtho P hjk).inner_eq x.property y.property

/-- The combined `Option V` family `decompBlock P` forms an `OrthogonalFamily`. -/
theorem decompBlock_orthogonalFamily (P : MarkovChain V) :
    OrthogonalFamily ℂ (fun o : Option V => ↥(decompBlock P o))
      (fun o => (decompBlock P o).subtypeₗᵢ) := by
  rintro (_ | j) (_ | k) hne x y
  · exact absurd rfl hne
  · exact (busyOrth_isOrtho_invBlock P k).inner_eq x.property y.property
  · exact (invBlock_isOrtho_busyOrth P j).inner_eq x.property y.property
  · exact (invBlock_isOrtho P fun h => hne (congrArg some h)).inner_eq x.property y.property

/-- The orthogonal complement of `⨆ j, invBlock P j` is `busyOrth P`. -/
theorem orthogonal_iSup_invBlock (P : MarkovChain V) : (⨆ j : V, invBlock P j)ᗮ = busyOrth P := by
  refine le_antisymm (fun ψ hψ => ?_)
    (Submodule.isOrtho_iff_le.mp (Submodule.isOrtho_iSup_right.mpr (busyOrth_isOrtho_invBlock P)))
  have hker (M : Matrix (V × V) V ℂ)
      (hM : ∀ j, Matrix.toEuclideanLin M (szegedyEigenbasis P j) ∈ invBlock P j) :
      Matrix.toEuclideanLin Mᴴ ψ = 0 := (szegedyEigenbasis P).repr.injective <| by
    ext j
    rw [map_zero, WithLp.ofLp_zero, Pi.zero_apply, OrthonormalBasis.repr_apply_apply,
      ← toEuclideanLin_inner_adjoint_aux]
    exact (Submodule.mem_orthogonal _ _).mp
      (Submodule.orthogonal_le (le_iSup (invBlock P) j) hψ) _ (hM j)
  exact ⟨hker _ fun j => Submodule.subset_span (Set.mem_insert _ _),
    hker _ fun j => Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

/-- The orthogonal complement of `busyOrth P` is `⨆ j, invBlock P j`. -/
theorem orthogonal_busyOrth (P : MarkovChain V) : (busyOrth P)ᗮ = ⨆ j : V, invBlock P j := by
  rw [← orthogonal_iSup_invBlock P, Submodule.orthogonal_orthogonal]

/-- Completeness of the orthogonal direct sum: `busyOrth P ⊔ ⨆ j, invBlock P j = ⊤`. -/
theorem busyOrth_sup_iSup_invBlock_eq_top (P : MarkovChain V) :
    busyOrth P ⊔ ⨆ j : V, invBlock P j = ⊤ := by
  rw [← orthogonal_iSup_invBlock P, sup_comm]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- Completeness of the `Option V`-indexed family `decompBlock P`. -/
theorem iSup_decompBlock_eq_top (P : MarkovChain V) : ⨆ o : Option V, decompBlock P o = ⊤ :=
  (iSup_option _).trans (busyOrth_sup_iSup_invBlock_eq_top P)

/-- Explicit `starProjection` decomposition of every `ψ : EuclideanSpace ℂ (V × V)`. -/
theorem starProjection_decomp (P : MarkovChain V) (ψ : EuclideanSpace ℂ (V × V)) :
    (busyOrth P).starProjection ψ + ∑ j : V, (invBlock P j).starProjection ψ = ψ := by
  simpa only [Fintype.sum_option, decompBlock] using
    (decompBlock_orthogonalFamily P).sum_projection_of_mem_iSup ψ
      (iSup_decompBlock_eq_top P ▸ Submodule.mem_top)

/-- Existence of an orthogonal decomposition `ψ = ψ₀ + ∑ j, ψb j`. -/
theorem exists_orthogonal_decomp (P : MarkovChain V) (ψ : EuclideanSpace ℂ (V × V)) :
    ∃ (ψ₀ : EuclideanSpace ℂ (V × V)) (ψb : V → EuclideanSpace ℂ (V × V)),
      ψ₀ ∈ busyOrth P ∧ (∀ j, ψb j ∈ invBlock P j) ∧ ψ = ψ₀ + ∑ j, ψb j :=
  ⟨(busyOrth P).starProjection ψ, fun j => (invBlock P j).starProjection ψ,
    Submodule.starProjection_apply_mem _ ψ, fun _ => Submodule.starProjection_apply_mem _ ψ,
    (starProjection_decomp P ψ).symm⟩

/-- A zero sum of orthogonal components in `busyOrth P` and `invBlock P j` vanishes term-by-term. -/
theorem orthogonal_decomp_eq_zero (P : MarkovChain V)
    {ψ₀ : EuclideanSpace ℂ (V × V)} {ψb : V → EuclideanSpace ℂ (V × V)}
    (h₀ : ψ₀ ∈ busyOrth P) (hb : ∀ j, ψb j ∈ invBlock P j) (hsum : ψ₀ + ∑ j, ψb j = 0) :
    ψ₀ = 0 ∧ ∀ j, ψb j = 0 := by
  let f : ∀ o : Option V, ↥(decompBlock P o) := Option.rec ⟨ψ₀, h₀⟩ fun j => ⟨ψb j, hb j⟩
  have hopt : ∑ o : Option V, (decompBlock P o).subtypeₗᵢ (f o) = 0 := by
    simpa only [Fintype.sum_option, Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, f] using hsum
  have hall (o : Option V) : (f o).val = 0 := by
    have h := (decompBlock_orthogonalFamily P).inner_right_fintype f o (f o)
    rw [hopt, inner_zero_right] at h
    exact congrArg Subtype.val (inner_self_eq_zero.mp h.symm)
  exact ⟨hall none, fun j => hall (some j)⟩

/-- Uniqueness of the orthogonal decomposition into `busyOrth P` and `invBlock P j`. -/
theorem orthogonal_decomp_unique (P : MarkovChain V)
    {ψ₀ φ₀ : EuclideanSpace ℂ (V × V)} {ψb φb : V → EuclideanSpace ℂ (V × V)}
    (hψ₀ : ψ₀ ∈ busyOrth P) (hφ₀ : φ₀ ∈ busyOrth P)
    (hψb : ∀ j, ψb j ∈ invBlock P j) (hφb : ∀ j, φb j ∈ invBlock P j)
    (heq : ψ₀ + ∑ j, ψb j = φ₀ + ∑ j, φb j) : ψ₀ = φ₀ ∧ ∀ j, ψb j = φb j := by
  have hz := orthogonal_decomp_eq_zero P (Submodule.sub_mem _ hψ₀ hφ₀)
    (fun j => Submodule.sub_mem _ (hψb j) (hφb j))
    (by rw [Finset.sum_sub_distrib, sub_add_sub_comm, sub_eq_zero.mpr heq])
  exact ⟨sub_eq_zero.mp hz.1, fun j => sub_eq_zero.mp (hz.2 j)⟩

/-- Any orthogonal decomposition `ψ = ψ₀ + ∑ j, ψb j` equals the `starProjection` components. -/
theorem orthogonal_decomp_eq_starProjection (P : MarkovChain V)
    {ψ ψ₀ : EuclideanSpace ℂ (V × V)} {ψb : V → EuclideanSpace ℂ (V × V)}
    (h₀ : ψ₀ ∈ busyOrth P) (hb : ∀ j, ψb j ∈ invBlock P j) (hsum : ψ = ψ₀ + ∑ j, ψb j) :
    ψ₀ = (busyOrth P).starProjection ψ ∧ ∀ j, ψb j = (invBlock P j).starProjection ψ :=
  orthogonal_decomp_unique P h₀ (Submodule.starProjection_apply_mem _ ψ)
    hb (fun _ => Submodule.starProjection_apply_mem _ ψ)
    (hsum.symm.trans (starProjection_decomp P ψ).symm)

/-! ### Action, invariance, and eigenvector splitting -/

/-- Single-step action on `A (b j)`: `U (A (b j)) = B (b j)`. -/
@[scoped grind =]
theorem szegedyStep_apply_liftA_eigenbasis (P : MarkovChain V) (j : V) :
    Matrix.toEuclideanLin (szegedyStep P)
      (Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j)) =
      Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j) := by
  rw [← toEuclideanLin_mul_aux, szegedyStep_mul_isometryA]

/-- Single-step action on `B (b j)`: `U (B (b j)) = (2 μ_j) • B (b j) - A (b j)`. -/
@[scoped grind =]
theorem szegedyStep_apply_liftB_eigenbasis (P : MarkovChain V) (j : V) :
    Matrix.toEuclideanLin (szegedyStep P)
      (Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j)) =
      ((2 : ℂ) * (szegedyEigenvalue P j : ℂ)) •
        Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j) -
        Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j) :=
  WithLp.ofLp_injective 2 <| by
    change (szegedyStep P).mulVec ((szegedyIsometryB P).mulVec (szegedyEigenbasis P j).ofLp) = _
    rw [szegedyStep_mulVec_liftB, szegedyEigenbasis_mulVec, Matrix.mulVec_smul, smul_smul]
    rfl

/-- Two-step walk action on `A (b j)`: `W (A (b j)) = (2 μ_j) • B (b j) - A (b j)`. -/
theorem szegedyWalk_apply_liftA_eigenbasis (P : MarkovChain V) (j : V) :
    Matrix.toEuclideanLin (szegedyWalk P)
      (Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j)) =
      ((2 : ℂ) * (szegedyEigenvalue P j : ℂ)) •
        Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j) -
        Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j) := by
  rw [szegedyWalk_eq_step_mul_step, toEuclideanLin_mul_aux]
  grind

/-- Two-step walk action on `B (b j)`:
`W (B (b j)) = (4 μ_j^2 - 1) • B (b j) - (2 μ_j) • A (b j)`. -/
theorem szegedyWalk_apply_liftB_eigenbasis (P : MarkovChain V) (j : V) :
    Matrix.toEuclideanLin (szegedyWalk P)
      (Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j)) =
      ((4 : ℂ) * (szegedyEigenvalue P j : ℂ) ^ 2 - 1) •
        Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j) -
        ((2 : ℂ) * (szegedyEigenvalue P j : ℂ)) •
          Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j) := by
  rw [szegedyWalk_eq_step_mul_step, toEuclideanLin_mul_aux, szegedyStep_apply_liftB_eigenbasis,
    map_sub, map_smul, szegedyStep_apply_liftB_eigenbasis, szegedyStep_apply_liftA_eigenbasis]
  module

/-- The swap operator preserves `busyOrth P`. -/
theorem szegedySwap_mem_busyOrth (P : MarkovChain V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ busyOrth P) : Matrix.toEuclideanLin (szegedySwap V) φ ∈ busyOrth P := by
  simp only [busyOrth, Submodule.mem_inf, LinearMap.mem_ker] at hφ ⊢
  exact ⟨by rw [← toEuclideanLin_mul_aux, isometryA_conjTranspose_mul_swap, hφ.2],
    by rw [← toEuclideanLin_mul_aux, isometryB_conjTranspose_mul_swap, hφ.1]⟩

/-- On `busyOrth P`, `szegedyStep P` acts as `-szegedySwap V`. -/
theorem szegedyStep_apply_of_mem_busyOrth (P : MarkovChain V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ busyOrth P) :
    Matrix.toEuclideanLin (szegedyStep P) φ = -(Matrix.toEuclideanLin (szegedySwap V) φ) :=
  WithLp.ofLp_injective 2 (szegedyStep_mulVec_of_kerA P ((mem_busyOrth_iff P φ).mp hφ).1)

/-- On `busyOrth P`, `szegedyWalk P` acts as the identity. -/
theorem szegedyWalk_apply_of_mem_busyOrth (P : MarkovChain V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ busyOrth P) : Matrix.toEuclideanLin (szegedyWalk P) φ = φ :=
  let ⟨hA, hB⟩ := (mem_busyOrth_iff P φ).mp hφ
  WithLp.ofLp_injective 2 (szegedyWalk_mulVec_of_inert P hA hB)

/-- `busyOrth P` is invariant under `szegedyStep P`. -/
theorem szegedyStep_mem_busyOrth (P : MarkovChain V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ busyOrth P) : Matrix.toEuclideanLin (szegedyStep P) φ ∈ busyOrth P := by
  rw [szegedyStep_apply_of_mem_busyOrth P hφ]
  exact Submodule.neg_mem _ (szegedySwap_mem_busyOrth P hφ)

/-- `busyOrth P` is invariant under `szegedyWalk P`. -/
theorem szegedyWalk_mem_busyOrth (P : MarkovChain V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ busyOrth P) : Matrix.toEuclideanLin (szegedyWalk P) φ ∈ busyOrth P := by
  rwa [szegedyWalk_apply_of_mem_busyOrth P hφ]

/-- Every invariant block `invBlock P j` is invariant under `szegedyStep P`. -/
theorem szegedyStep_mem_invBlock (P : MarkovChain V) (j : V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ invBlock P j) : Matrix.toEuclideanLin (szegedyStep P) φ ∈ invBlock P j := by
  rcases (mem_invBlock_iff P j φ).mp hφ with ⟨α, β, rfl⟩
  refine (mem_invBlock_iff P j _).mpr ⟨-β, α + (2 : ℂ) * (szegedyEigenvalue P j : ℂ) * β, ?_⟩
  rw [map_add, map_smul, map_smul, szegedyStep_apply_liftA_eigenbasis,
    szegedyStep_apply_liftB_eigenbasis]
  module

/-- Every invariant block `invBlock P j` is invariant under `szegedyWalk P`. -/
theorem szegedyWalk_mem_invBlock (P : MarkovChain V) (j : V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ invBlock P j) : Matrix.toEuclideanLin (szegedyWalk P) φ ∈ invBlock P j := by
  rw [szegedyWalk_eq_step_mul_step, toEuclideanLin_mul_aux]
  exact szegedyStep_mem_invBlock P j (szegedyStep_mem_invBlock P j hφ)

/-- Submodule-map invariance of `busyOrth P` under `szegedyStep P`. -/
theorem map_szegedyStep_busyOrth_le (P : MarkovChain V) :
    Submodule.map (Matrix.toEuclideanLin (szegedyStep P)) (busyOrth P) ≤ busyOrth P :=
  fun _ ⟨_, hφ, h⟩ => h ▸ szegedyStep_mem_busyOrth P hφ

/-- Submodule-map invariance of `busyOrth P` under `szegedyWalk P`. -/
theorem map_szegedyWalk_busyOrth_le (P : MarkovChain V) :
    Submodule.map (Matrix.toEuclideanLin (szegedyWalk P)) (busyOrth P) ≤ busyOrth P :=
  fun _ ⟨_, hφ, h⟩ => h ▸ szegedyWalk_mem_busyOrth P hφ

/-- Submodule-map invariance of `invBlock P j` under `szegedyStep P`. -/
theorem map_szegedyStep_invBlock_le (P : MarkovChain V) (j : V) :
    Submodule.map (Matrix.toEuclideanLin (szegedyStep P)) (invBlock P j) ≤ invBlock P j :=
  fun _ ⟨_, hφ, h⟩ => h ▸ szegedyStep_mem_invBlock P j hφ

/-- Submodule-map invariance of `invBlock P j` under `szegedyWalk P`. -/
theorem map_szegedyWalk_invBlock_le (P : MarkovChain V) (j : V) :
    Submodule.map (Matrix.toEuclideanLin (szegedyWalk P)) (invBlock P j) ≤ invBlock P j :=
  fun _ ⟨_, hφ, h⟩ => h ▸ szegedyWalk_mem_invBlock P j hφ

/-- Any eigenvalue of `szegedyStep P` attained in `busyOrth P` is `±1`. -/
theorem szegedyStep_eigenvalue_of_mem_busyOrth (P : MarkovChain V) {lam : ℂ}
    {φ : EuclideanSpace ℂ (V × V)} (hφ : φ ∈ busyOrth P) (hne : φ ≠ 0)
    (heig : Matrix.toEuclideanLin (szegedyStep P) φ = lam • φ) : lam = 1 ∨ lam = -1 := by
  have hsq : (lam ^ 2 - 1) • φ = 0 := by
    rw [sub_smul, one_smul, sq, mul_smul, ← heig, ← map_smul, ← heig, ← toEuclideanLin_mul_aux,
      ← szegedyWalk_eq_step_mul_step, szegedyWalk_apply_of_mem_busyOrth P hφ, sub_self]
  exact sq_eq_one_iff.mp (sub_eq_zero.mp ((smul_eq_zero.mp hsq).resolve_right hne))

/-- Any eigenvalue of `szegedyWalk P` attained in `busyOrth P` is `1`. -/
theorem szegedyWalk_eigenvalue_of_mem_busyOrth (P : MarkovChain V) {lam : ℂ}
    {φ : EuclideanSpace ℂ (V × V)} (hφ : φ ∈ busyOrth P) (hne : φ ≠ 0)
    (heig : Matrix.toEuclideanLin (szegedyWalk P) φ = lam • φ) : lam = 1 := by
  have h0 : (lam - 1) • φ = 0 := by
    rw [sub_smul, one_smul, ← heig, szegedyWalk_apply_of_mem_busyOrth P hφ, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hne)

/-- General orthogonal-component eigenvector splitting for any operator preserving `busyOrth P`
and every `invBlock P j`. -/
theorem orthogonal_decomp_eigenvector_split (P : MarkovChain V)
    (T : EuclideanSpace ℂ (V × V) →ₗ[ℂ] EuclideanSpace ℂ (V × V))
    (hT₀ : ∀ x ∈ busyOrth P, T x ∈ busyOrth P) (hTb : ∀ j, ∀ x ∈ invBlock P j, T x ∈ invBlock P j)
    {lam : ℂ} {ψ₀ : EuclideanSpace ℂ (V × V)} {ψb : V → EuclideanSpace ℂ (V × V)}
    (h₀ : ψ₀ ∈ busyOrth P) (hb : ∀ j, ψb j ∈ invBlock P j)
    (heig : T (ψ₀ + ∑ j, ψb j) = lam • (ψ₀ + ∑ j, ψb j)) :
    T ψ₀ = lam • ψ₀ ∧ ∀ j, T (ψb j) = lam • ψb j := by
  have hz := orthogonal_decomp_eq_zero P
    (Submodule.sub_mem _ (hT₀ ψ₀ h₀) (Submodule.smul_mem _ lam h₀))
    (fun j => Submodule.sub_mem _ (hTb j (ψb j) (hb j)) (Submodule.smul_mem _ lam (hb j)))
    (by rw [Finset.sum_sub_distrib, sub_add_sub_comm, ← map_sum, ← map_add, ← Finset.smul_sum,
          ← smul_add, sub_eq_zero.mpr heig])
  exact ⟨sub_eq_zero.mp hz.1, fun j => sub_eq_zero.mp (hz.2 j)⟩

/-- `starProjection` form of general orthogonal-component eigenvector splitting. -/
theorem orthogonal_decomp_starProjection_eigenvector_split (P : MarkovChain V)
    (T : EuclideanSpace ℂ (V × V) →ₗ[ℂ] EuclideanSpace ℂ (V × V))
    (hT₀ : ∀ x ∈ busyOrth P, T x ∈ busyOrth P) (hTb : ∀ j, ∀ x ∈ invBlock P j, T x ∈ invBlock P j)
    {lam : ℂ} {ψ : EuclideanSpace ℂ (V × V)} (heig : T ψ = lam • ψ) :
    T ((busyOrth P).starProjection ψ) = lam • (busyOrth P).starProjection ψ ∧
      ∀ j, T ((invBlock P j).starProjection ψ) = lam • (invBlock P j).starProjection ψ :=
  orthogonal_decomp_eigenvector_split P T hT₀ hTb (Submodule.starProjection_apply_mem _ ψ)
    (fun _ => Submodule.starProjection_apply_mem _ ψ) (by rwa [starProjection_decomp P ψ])

/-- Orthogonal-component eigenvector splitting for `szegedyStep P`. -/
theorem szegedyStep_eigenvector_split (P : MarkovChain V) {lam : ℂ}
    {ψ₀ : EuclideanSpace ℂ (V × V)} {ψb : V → EuclideanSpace ℂ (V × V)}
    (h₀ : ψ₀ ∈ busyOrth P) (hb : ∀ j, ψb j ∈ invBlock P j)
    (heig : Matrix.toEuclideanLin (szegedyStep P) (ψ₀ + ∑ j, ψb j) = lam • (ψ₀ + ∑ j, ψb j)) :
    Matrix.toEuclideanLin (szegedyStep P) ψ₀ = lam • ψ₀ ∧
      ∀ j, Matrix.toEuclideanLin (szegedyStep P) (ψb j) = lam • ψb j :=
  orthogonal_decomp_eigenvector_split P _ (fun _ => szegedyStep_mem_busyOrth P)
    (fun j _ => szegedyStep_mem_invBlock P j) h₀ hb heig

/-- `starProjection` eigenvector splitting for `szegedyStep P`. -/
theorem szegedyStep_starProjection_eigenvector_split (P : MarkovChain V) {lam : ℂ}
    {ψ : EuclideanSpace ℂ (V × V)} (heig : Matrix.toEuclideanLin (szegedyStep P) ψ = lam • ψ) :
    Matrix.toEuclideanLin (szegedyStep P) ((busyOrth P).starProjection ψ) =
        lam • (busyOrth P).starProjection ψ ∧
      ∀ j, Matrix.toEuclideanLin (szegedyStep P) ((invBlock P j).starProjection ψ) =
        lam • (invBlock P j).starProjection ψ :=
  orthogonal_decomp_starProjection_eigenvector_split P _ (fun _ => szegedyStep_mem_busyOrth P)
    (fun j _ => szegedyStep_mem_invBlock P j) heig

/-- Orthogonal-component eigenvector splitting for `szegedyWalk P`. -/
theorem szegedyWalk_eigenvector_split (P : MarkovChain V) {lam : ℂ}
    {ψ₀ : EuclideanSpace ℂ (V × V)} {ψb : V → EuclideanSpace ℂ (V × V)}
    (h₀ : ψ₀ ∈ busyOrth P) (hb : ∀ j, ψb j ∈ invBlock P j)
    (heig : Matrix.toEuclideanLin (szegedyWalk P) (ψ₀ + ∑ j, ψb j) = lam • (ψ₀ + ∑ j, ψb j)) :
    Matrix.toEuclideanLin (szegedyWalk P) ψ₀ = lam • ψ₀ ∧
      ∀ j, Matrix.toEuclideanLin (szegedyWalk P) (ψb j) = lam • ψb j :=
  orthogonal_decomp_eigenvector_split P _ (fun _ => szegedyWalk_mem_busyOrth P)
    (fun j _ => szegedyWalk_mem_invBlock P j) h₀ hb heig

/-- `starProjection` eigenvector splitting for `szegedyWalk P`. -/
theorem szegedyWalk_starProjection_eigenvector_split (P : MarkovChain V) {lam : ℂ}
    {ψ : EuclideanSpace ℂ (V × V)} (heig : Matrix.toEuclideanLin (szegedyWalk P) ψ = lam • ψ) :
    Matrix.toEuclideanLin (szegedyWalk P) ((busyOrth P).starProjection ψ) =
        lam • (busyOrth P).starProjection ψ ∧
      ∀ j, Matrix.toEuclideanLin (szegedyWalk P) ((invBlock P j).starProjection ψ) =
        lam • (invBlock P j).starProjection ψ :=
  orthogonal_decomp_starProjection_eigenvector_split P _ (fun _ => szegedyWalk_mem_busyOrth P)
    (fun j _ => szegedyWalk_mem_invBlock P j) heig

private theorem exists_nonzero_decomp_eigenvector (P : MarkovChain V)
    (M : Matrix (V × V) (V × V) ℂ)
    (hM₀ : ∀ x ∈ busyOrth P, Matrix.toEuclideanLin M x ∈ busyOrth P)
    (hMb : ∀ j, ∀ x ∈ invBlock P j, Matrix.toEuclideanLin M x ∈ invBlock P j)
    {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0) (heig : M.mulVec ψ = lam • ψ) :
    (∃ φ ∈ busyOrth P, φ ≠ 0 ∧ Matrix.toEuclideanLin M φ = lam • φ) ∨
      ∃ (j : V) (φ : EuclideanSpace ℂ (V × V)),
        φ ∈ invBlock P j ∧ φ ≠ 0 ∧ Matrix.toEuclideanLin M φ = lam • φ := by
  let ψE : EuclideanSpace ℂ (V × V) := WithLp.toLp 2 ψ
  have hψE : ψE ≠ 0 := fun h0 => hψ (congrArg WithLp.ofLp h0)
  obtain ⟨ψ₀, ψb, h0_mem, hb_mem, hdecomp⟩ := exists_orthogonal_decomp P ψE
  have heigE : Matrix.toEuclideanLin M ψE = lam • ψE := WithLp.ofLp_injective 2 heig
  have hsplit := orthogonal_decomp_eigenvector_split P _ hM₀ hMb h0_mem hb_mem (hdecomp ▸ heigE)
  by_cases h0 : ψ₀ = 0
  · refine Or.inr (by_contra fun hall => hψE ?_)
    rw [hdecomp, h0, zero_add,
      Finset.sum_eq_zero fun j _ => by_contra fun hne => hall ⟨j, ψb j, hb_mem j, hne, hsplit.2 j⟩]
  · exact Or.inl ⟨ψ₀, h0_mem, h0, hsplit.1⟩

/-- Every nonzero `lam`-eigenvector of `szegedyStep P` either forces `lam = ±1` or projects to a
nonzero `lam`-eigenvector in some `invBlock P j`. -/
theorem szegedyStep_exists_nonzero_block_eigenvector (P : MarkovChain V) {lam : ℂ}
    {ψ : V × V → ℂ} (hψ : ψ ≠ 0) (heig : (szegedyStep P).mulVec ψ = lam • ψ) :
    lam = 1 ∨ lam = -1 ∨
      ∃ (j : V) (φ : EuclideanSpace ℂ (V × V)),
        φ ∈ invBlock P j ∧ φ ≠ 0 ∧ Matrix.toEuclideanLin (szegedyStep P) φ = lam • φ :=
  (exists_nonzero_decomp_eigenvector P (szegedyStep P) (fun _ => szegedyStep_mem_busyOrth P)
    (fun j _ => szegedyStep_mem_invBlock P j) hψ heig).elim
    (fun ⟨_, hφ, hne, hφeig⟩ =>
      (szegedyStep_eigenvalue_of_mem_busyOrth P hφ hne hφeig).imp_right Or.inl)
    (Or.inr ∘ Or.inr)

/-- Every nonzero `lam`-eigenvector of `szegedyWalk P` either forces `lam = 1` or projects to a
nonzero `lam`-eigenvector in some `invBlock P j`. -/
theorem szegedyWalk_exists_nonzero_block_eigenvector (P : MarkovChain V) {lam : ℂ}
    {ψ : V × V → ℂ} (hψ : ψ ≠ 0) (heig : (szegedyWalk P).mulVec ψ = lam • ψ) :
    lam = 1 ∨
      ∃ (j : V) (φ : EuclideanSpace ℂ (V × V)),
        φ ∈ invBlock P j ∧ φ ≠ 0 ∧ Matrix.toEuclideanLin (szegedyWalk P) φ = lam • φ :=
  (exists_nonzero_decomp_eigenvector P (szegedyWalk P) (fun _ => szegedyWalk_mem_busyOrth P)
    (fun j _ => szegedyWalk_mem_invBlock P j) hψ heig).imp_left
    fun ⟨_, hφ, hne, hφeig⟩ => szegedyWalk_eigenvalue_of_mem_busyOrth P hφ hne hφeig

end Cslib.Quantum
