/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.CentralSimpleAlgebras.Wedderburn
public import Mathlib.Algebra.BrauerGroup.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# Abelian Group Structure and Triviality of the Brauer Group

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
construction of R. Brauer's (1929) abelian group structure on Mathlib's `BrauerGroup.{u, u} K`,
together with triviality over algebraically closed and finite fields:

1. **Abelian group structure (`brauerClass`, `instCommGroupBrauerGroup`):** equips
   `BrauerGroup.{u, u} K` with `CommGroup` where `1 = [K]`, `[A] * [B] = [A ⊗_K B]`, and
   `[A]⁻¹ = [Aᵐᵒᵖ]`, using the field Azumaya equivalence `A ⊗_K Aᵐᵒᵖ ≃ₐ[K] End_K(A) ≃ₐ[K] M_d(K)`
   for inverses.
2. **Matrix-algebra triviality criterion (`brauerGroup_ops_and_eq_one_iff`):** `[A] = 1` in
   `BrauerGroup.{u, u} K` if and only if `A ≃ₐ[K] Matrix (Fin n) (Fin n) K` for some `n ≥ 1`.
3. **Trivial Brauer groups (`instSubsingletonBrauerGroupOfIsAlgClosed`,
   `instSubsingletonBrauerGroupOfFinite`):** `BrauerGroup.{u, u} K` is a `Subsingleton` when `K`
   is algebraically closed or finite (via Mathlib's Wedderburn little theorem).

## Main definitions

* `Cslib.Algebra.BrauerAndCentralSimple.brauerClass`: Brauer equivalence class `[A]` of a
  finite-dimensional central simple `K`-algebra `A`.
* `Cslib.Algebra.BrauerAndCentralSimple.instCommGroupBrauerGroup`: `CommGroup` instance on
  `BrauerGroup.{u, u} K`.

## Main results

* `Cslib.Algebra.BrauerAndCentralSimple.brauerGroup_ops_and_eq_one_iff`.
* `Cslib.Algebra.BrauerAndCentralSimple.instSubsingletonBrauerGroupOfIsAlgClosed`,
  `Cslib.Algebra.BrauerAndCentralSimple.instSubsingletonBrauerGroupOfFinite`.

## Implementation notes

* `tensorMatrixEquivMatrix` (`R ⊗_K M_m(K) ≃ₐ[K] M_m(R)`), `matrixOneEquiv` (`M_1(R) ≃ₐ[K] R`),
  and `isBrauerEquivalent_of_algEquiv` are `protected` so `QuaternionAlbert.lean` and
  `Frobenius.lean` reuse them for Hilbert-symbol bilinearity and real-closed Brauer classes, with
  `@[simp]` equational lemmas `tensorMatrixEquivMatrix_tmul`, `matrixOneEquiv_apply`, and
  `matrixOneEquiv_symm_apply` pinning down both equivalences for external `module` clients.
* `instCommGroupBrauerGroup` is marked `@[no_expose]` while `brauerGroup_ops_and_eq_one_iff`
  exposes its operational laws on `brauerClass`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.BrauerAndCentralSimple

open scoped TensorProduct BigOperators

universe u v

/-! ### Canonical matrix and tensor-product algebra equivalences -/

section MatrixTensorEquivs

variable {K : Type u} [Field K]

/-- Canonical `K`-algebra homomorphism `R ⊗_K M_m(K) →ₐ[K] M_m(R)` sending `r ⊗ₜ M` to
`r • M.map (algebraMap K R)`. -/
private noncomputable def tensorMatrixHom {R : Type v} [Ring R] [Algebra K R] (m : ℕ) :
    TensorProduct K R (Matrix (Fin m) (Fin m) K) →ₐ[K] Matrix (Fin m) (Fin m) R :=
  Algebra.TensorProduct.lift
    { toFun := Matrix.scalar (Fin m)
      map_one' := Matrix.ext fun _ _ => by
        simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
      map_mul' := fun _ _ => Matrix.ext fun _ _ => by
        simp [Matrix.scalar_apply, Matrix.diagonal_apply]
      map_zero' := Matrix.ext fun _ _ => by simp [Matrix.scalar_apply]
      map_add' := fun _ _ => Matrix.ext fun _ _ => by
        simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.add_apply]
        split_ifs <;> simp
      commutes' := fun _ => Matrix.ext fun _ _ => by
        simp [Matrix.scalar_apply, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply] }
    { toFun := fun M => M.map (algebraMap K R)
      map_one' := Matrix.ext fun _ _ => by simp [Matrix.one_apply]
      map_mul' := fun _ _ => Matrix.ext fun _ _ => by simp [Matrix.mul_apply]
      map_zero' := Matrix.ext fun _ _ => by simp
      map_add' := fun _ _ => Matrix.ext fun _ _ => by simp
      commutes' := fun _ => Matrix.ext fun _ _ => by
        simp only [Matrix.algebraMap_eq_diagonal, Matrix.map_apply, Matrix.diagonal_apply]
        split_ifs <;> simp }
    fun r M => Matrix.ext fun i j => by
      change (Matrix.scalar (Fin m) r * M.map (algebraMap K R)) i j =
        (M.map (algebraMap K R) * Matrix.scalar (Fin m) r) i j
      rw [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply]
      exact (Algebra.commutes (M i j) r).symm

/-- Bijectivity of `tensorMatrixHom : R ⊗_K M_m(K) →ₐ[K] M_m(R)`. -/
private theorem tensorMatrixHom_bijective {R : Type v} [Ring R] [Algebra K R] (m : ℕ) :
    Function.Bijective (tensorMatrixHom (K := K) (R := R) m) := by
  let φ := tensorMatrixHom (K := K) (R := R) m
  have hφ_tmul : ∀ (r : R) (M : Matrix (Fin m) (Fin m) K) (i j : Fin m),
      φ (r ⊗ₜ[K] M) i j = r * algebraMap K R (M i j) := fun r M i j => by
    change (Matrix.scalar (Fin m) r * M.map (algebraMap K R)) i j = _
    rw [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.map_apply]
  let ψ : Matrix (Fin m) (Fin m) R →ₗ[K] TensorProduct K R (Matrix (Fin m) (Fin m) K) :=
    { toFun := fun M => ∑ i : Fin m, ∑ j : Fin m, M i j ⊗ₜ[K] Matrix.single i j (1 : K)
      map_add' := fun M N => by
        simp only [Matrix.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        simp only [RingHom.id_apply, Matrix.smul_apply, TensorProduct.smul_tmul', Finset.smul_sum] }
  have hφψ : ∀ M : Matrix (Fin m) (Fin m) R, φ (ψ M) = M := fun M => by
    ext a b
    change (φ (∑ i : Fin m, ∑ j : Fin m, M i j ⊗ₜ[K] Matrix.single i j (1 : K))) a b = M a b
    simp [map_sum, Matrix.sum_apply, hφ_tmul, Matrix.single_apply, ite_and, apply_ite]
  have hψφ : ∀ x : TensorProduct K R (Matrix (Fin m) (Fin m) K), ψ (φ x) = x := fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul r M =>
      change (∑ i : Fin m, ∑ j : Fin m, φ (r ⊗ₜ[K] M) i j ⊗ₜ[K] Matrix.single i j (1 : K)) =
        r ⊗ₜ[K] M
      have hM : M = ∑ i : Fin m, ∑ j : Fin m, M i j • Matrix.single i j (1 : K) := by
        ext a b
        simp [Matrix.single_apply, ite_and]
      conv_rhs => rw [hM, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hφ_tmul, ← Algebra.commutes, ← Algebra.smul_def, TensorProduct.smul_tmul]
    | add u v hu hv =>
      rw [map_add, map_add, hu, hv]
  exact ⟨Function.LeftInverse.injective hψφ, Function.RightInverse.surjective hφψ⟩

/-- Canonical `K`-algebra isomorphism `R ⊗_K M_m(K) ≃ₐ[K] M_m(R)`. -/
protected noncomputable def tensorMatrixEquivMatrix {R : Type v}
    [Ring R] [Algebra K R] (m : ℕ) :
    TensorProduct K R (Matrix (Fin m) (Fin m) K) ≃ₐ[K] Matrix (Fin m) (Fin m) R :=
  AlgEquiv.ofBijective (tensorMatrixHom m) (tensorMatrixHom_bijective m)

/-- Equational specification of `tensorMatrixEquivMatrix` on pure tensors `r ⊗ₜ M`. -/
@[simp]
protected theorem tensorMatrixEquivMatrix_tmul {R : Type v} [Ring R] [Algebra K R] (m : ℕ)
    (r : R) (M : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    BrauerAndCentralSimple.tensorMatrixEquivMatrix (K := K) m (r ⊗ₜ[K] M) i j =
      r * algebraMap K R (M i j) := by
  change (Matrix.scalar (Fin m) r * M.map (algebraMap K R)) i j = _
  rw [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.map_apply]

/-- Canonical `K`-algebra isomorphism `M_m(M_p(R)) ≃ₐ[K] M_{m * p}(R)`. -/
private noncomputable def matrixMatrixEquivMatrixMul {R : Type v}
    [Ring R] [Algebra K R] (m p : ℕ) :
    Matrix (Fin m) (Fin m) (Matrix (Fin p) (Fin p) R) ≃ₐ[K]
      Matrix (Fin (m * p)) (Fin (m * p)) R :=
  let e : Fin m × Fin p ≃ Fin (m * p) := finProdFinEquiv
  { toFun := fun M => Matrix.of fun a b =>
      M (e.symm a).fst (e.symm b).fst (e.symm a).snd (e.symm b).snd
    invFun := fun N => Matrix.of fun i j => Matrix.of fun r s => N (e (i, r)) (e (j, s))
    left_inv := fun _ => Matrix.ext fun _ _ => Matrix.ext fun _ _ => by simp
    right_inv := fun _ => Matrix.ext fun _ _ => by simp
    map_mul' := fun _ _ => Matrix.ext fun _ _ => by
      simp only [Matrix.of_apply, Matrix.mul_apply]
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply, Matrix.sum_apply, Matrix.mul_apply]
    map_add' := fun _ _ => Matrix.ext fun _ _ => by simp
    map_smul' := fun _ _ => rfl }

/-- Canonical `K`-algebra isomorphism `M_m(K) ⊗_K M_p(K) ≃ₐ[K] M_{m * p}(K)`. -/
private noncomputable def matrixTensorMatrixEquiv (m p : ℕ) :
    TensorProduct K (Matrix (Fin m) (Fin m) K) (Matrix (Fin p) (Fin p) K) ≃ₐ[K]
      Matrix (Fin (m * p)) (Fin (m * p)) K :=
  (BrauerAndCentralSimple.tensorMatrixEquivMatrix p).trans
    ((matrixMatrixEquivMatrixMul p m).trans
      (Matrix.reindexAlgEquiv K K (finCongr (Nat.mul_comm p m))))

/-- Canonical `K`-algebra isomorphism `Matrix (Fin 1) (Fin 1) R ≃ₐ[K] R`. -/
protected def matrixOneEquiv (K : Type u) (R : Type v) [Field K] [Ring R]
    [Algebra K R] : Matrix (Fin 1) (Fin 1) R ≃ₐ[K] R where
  toFun M := M 0 0
  invFun r := Matrix.of fun _ _ => r
  left_inv M := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  right_inv _ := rfl
  map_mul' M N := by simp [Matrix.mul_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Equational specification of `matrixOneEquiv` in the forward direction. -/
@[simp]
protected theorem matrixOneEquiv_apply (K : Type u) (R : Type v) [Field K] [Ring R]
    [Algebra K R] (M : Matrix (Fin 1) (Fin 1) R) :
    BrauerAndCentralSimple.matrixOneEquiv K R M = M 0 0 := by rfl

/-- Equational specification of `matrixOneEquiv` in the inverse direction. -/
@[simp]
protected theorem matrixOneEquiv_symm_apply (K : Type u) (R : Type v) [Field K] [Ring R]
    [Algebra K R] (r : R) (i j : Fin 1) :
    (BrauerAndCentralSimple.matrixOneEquiv K R).symm r i j = r := by rfl

end MatrixTensorEquivs

/-! ### R. Brauer's (1929) abelian group structure on Mathlib's `BrauerGroup K` -/

section BrauerGroupStructure

variable {K : Type u} [Field K]

/-- Brauer equivalence class `[A] ∈ BrauerGroup K` of a universe-`u` finite-dimensional central
simple `K`-algebra in Mathlib's `BrauerGroup.{u, u} K`. -/
@[expose] def brauerClass (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A]
    [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A] :
    _root_.BrauerGroup.{u, u} K :=
  Quotient.mk (Brauer.CSA_Setoid K) ⟨AlgCat.of K A⟩

/-- Isomorphic central simple `K`-algebras are Brauer equivalent. -/
protected theorem isBrauerEquivalent_of_algEquiv {A B : CSA.{u, u} K}
    (e : A ≃ₐ[K] B) : IsBrauerEquivalent A B :=
  ⟨1, 1, one_ne_zero, one_ne_zero, ⟨e.mapMatrix⟩⟩

private noncomputable def csaOne (K : Type u) [Field K] : CSA.{u, u} K :=
  ⟨AlgCat.of K K⟩

private noncomputable def csaMul (A B : CSA.{u, u} K) : CSA.{u, u} K :=
  let _ : IsSimpleRing (TensorProduct K A B) := isSimpleRing_tensorProduct
  let _ : Algebra.IsCentral K (TensorProduct K A B) := isCentral_tensorProduct
  ⟨AlgCat.of K (TensorProduct K A B)⟩

private noncomputable def csaInv (A : CSA.{u, u} K) : CSA.{u, u} K :=
  let _ : FiniteDimensional K Aᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv K : A ≃ₗ[K] Aᵐᵒᵖ)
  ⟨AlgCat.of K Aᵐᵒᵖ⟩

private theorem isBrauerEquivalent_mul_congr {A₁ A₂ B₁ B₂ : CSA.{u, u} K}
    (hA : IsBrauerEquivalent A₁ A₂) (hB : IsBrauerEquivalent B₁ B₂) :
    IsBrauerEquivalent (csaMul A₁ B₁) (csaMul A₂ B₂) := by
  rcases hA with ⟨m₁, m₂, hm₁, hm₂, ⟨eA⟩⟩
  rcases hB with ⟨n₁, n₂, hn₁, hn₂, ⟨eB⟩⟩
  -- Rearrange `M_{m*n}(X ⊗ Y) ≃ₐ[K] M_m(X) ⊗ M_n(Y)` via matrix-tensor associativity.
  have hrearr : ∀ (X Y : CSA.{u, u} K) (m n : ℕ),
      Matrix (Fin (m * n)) (Fin (m * n)) (TensorProduct K X Y) ≃ₐ[K]
        TensorProduct K (Matrix (Fin m) (Fin m) X) (Matrix (Fin n) (Fin n) Y) := fun X Y m n => by
    let M_m := Matrix (Fin m) (Fin m) K
    let M_n := Matrix (Fin n) (Fin n) K
    let e0 : Matrix (Fin (m * n)) (Fin (m * n)) (TensorProduct K X Y) ≃ₐ[K]
        TensorProduct K (TensorProduct K X Y) (Matrix (Fin (m * n)) (Fin (m * n)) K) :=
      (BrauerAndCentralSimple.tensorMatrixEquivMatrix (m * n)).symm
    let e1 := Algebra.TensorProduct.congr
      (AlgEquiv.refl : TensorProduct K X Y ≃ₐ[K] _)
      (matrixTensorMatrixEquiv (K := K) m n).symm
    let e2 :=
      (Algebra.TensorProduct.assoc K K K X Y (TensorProduct K M_m M_n)).trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : X ≃ₐ[K] X)
        ((Algebra.TensorProduct.assoc K K K Y M_m M_n).symm.trans
          ((Algebra.TensorProduct.congr (Algebra.TensorProduct.comm K Y M_m)
            (AlgEquiv.refl : M_n ≃ₐ[K] M_n)).trans
            (Algebra.TensorProduct.assoc K K K M_m Y M_n))))
    let e3 := (e0.trans (e1.trans e2)).trans
      (Algebra.TensorProduct.assoc K K K X M_m (TensorProduct K Y M_n)).symm
    exact e3.trans (Algebra.TensorProduct.congr
      (BrauerAndCentralSimple.tensorMatrixEquivMatrix m)
      (BrauerAndCentralSimple.tensorMatrixEquivMatrix n))
  exact ⟨m₁ * n₁, m₂ * n₂, mul_ne_zero hm₁ hn₁, mul_ne_zero hm₂ hn₂,
    ⟨((hrearr A₁ B₁ m₁ n₁).trans (Algebra.TensorProduct.congr eA eB)).trans
      (hrearr A₂ B₂ m₂ n₂).symm⟩⟩

private theorem isBrauerEquivalent_inv_congr {A B : CSA.{u, u} K}
    (hAB : IsBrauerEquivalent A B) : IsBrauerEquivalent (csaInv A) (csaInv B) := by
  rcases hAB with ⟨m, n, hm, hn, ⟨e⟩⟩
  exact ⟨m, n, hm, hn, ⟨(AlgEquiv.mopMatrix.trans e.op).trans AlgEquiv.mopMatrix.symm⟩⟩

/-- Verified abelian group structure on Mathlib's `BrauerGroup.{u, u} K`: `1 = [K]`,
`[A] * [B] = [A ⊗_K B]`, `[A]⁻¹ = [Aᵐᵒᵖ]`. -/
@[no_expose]
noncomputable instance instCommGroupBrauerGroup (K : Type u) [Field K] :
    CommGroup (_root_.BrauerGroup.{u, u} K) where
  one := Quotient.mk (Brauer.CSA_Setoid K) (csaOne K)
  mul := Quotient.lift₂
    (fun A B => Quotient.mk (Brauer.CSA_Setoid K) (csaMul A B))
    (fun _ _ _ _ hA hB => Quotient.sound (isBrauerEquivalent_mul_congr hA hB))
  inv := Quotient.lift
    (fun A => Quotient.mk (Brauer.CSA_Setoid K) (csaInv A))
    (fun _ _ hAB => Quotient.sound (isBrauerEquivalent_inv_congr hAB))
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun A B C =>
    Quotient.sound (BrauerAndCentralSimple.isBrauerEquivalent_of_algEquiv
      (Algebra.TensorProduct.assoc K K K A B C))
  one_mul x := Quotient.inductionOn x fun A =>
    Quotient.sound (BrauerAndCentralSimple.isBrauerEquivalent_of_algEquiv
      (Algebra.TensorProduct.lid K A))
  mul_one x := Quotient.inductionOn x fun A =>
    Quotient.sound (BrauerAndCentralSimple.isBrauerEquivalent_of_algEquiv
      (Algebra.TensorProduct.rid K K A))
  mul_comm x y := Quotient.inductionOn₂ x y fun A B =>
    Quotient.sound (BrauerAndCentralSimple.isBrauerEquivalent_of_algEquiv
      (Algebra.TensorProduct.comm K A B))
  inv_mul_cancel x := Quotient.inductionOn x fun A => by
    apply Quotient.sound
    let d := Module.finrank K A
    have hd : d ≠ 0 := (Module.finrank_pos (R := K) (M := A)).ne'
    have hAz : IsAzumaya K A :=
      isAzumaya_iff_isCentralSimple.mpr ⟨A.isSimple, A.isCentral, A.fin_dim⟩
    let eEnd : TensorProduct K Aᵐᵒᵖ A ≃ₐ[K] Matrix (Fin d) (Fin d) K :=
      ((Algebra.TensorProduct.comm K Aᵐᵒᵖ A).trans
        (AlgEquiv.ofBijective (AlgHom.mulLeftRight K A) hAz.bij)).trans
        (LinearMap.toMatrixAlgEquiv (Module.finBasis K A))
    exact ⟨1, d, one_ne_zero, hd, ⟨(BrauerAndCentralSimple.matrixOneEquiv K _).trans eEnd⟩⟩

/-- Explicit Brauer group laws on Mathlib's `BrauerGroup.{u, u} K` and matrix-algebra triviality
criterion `[A] = 1 ↔ ∃ n ≥ 1, A ≃ₐ[K] M_n(K)`. -/
theorem brauerGroup_ops_and_eq_one_iff
    (A B : Type u) [Ring A] [Algebra K A] [IsSimpleRing A] [Algebra.IsCentral K A]
    [FiniteDimensional K A]
    [Ring B] [Algebra K B] [IsSimpleRing B] [Algebra.IsCentral K B] [FiniteDimensional K B] :
    brauerClass K K = 1 ∧
      (let _ : IsSimpleRing (TensorProduct K A B) := isSimpleRing_tensorProduct
       let _ : Algebra.IsCentral K (TensorProduct K A B) := isCentral_tensorProduct
       let _ : FiniteDimensional K (TensorProduct K A B) := Module.Finite.tensorProduct K A B
       brauerClass K A * brauerClass K B = brauerClass K (TensorProduct K A B)) ∧
      (let _ : FiniteDimensional K Aᵐᵒᵖ :=
         Module.Finite.equiv (MulOpposite.opLinearEquiv K : A ≃ₗ[K] Aᵐᵒᵖ)
       (brauerClass K A)⁻¹ = brauerClass K Aᵐᵒᵖ) ∧
      (brauerClass K A = 1 ↔
        ∃ n : ℕ, 1 ≤ n ∧ Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) K)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  constructor
  · intro heq
    have hbr : IsBrauerEquivalent (⟨AlgCat.of K A⟩ : CSA.{u, u} K) (csaOne K) :=
      Quotient.exact heq
    rcases hbr with ⟨m, p, hm, hp, ⟨e1⟩⟩
    obtain ⟨D, instD, instAlg, n, hn, _, hDfd, ⟨eA⟩⟩ := wedderburn_csa_structure (K := K) (A := A)
    let _ : DivisionRing D := instD
    let _ : Algebra K D := instAlg
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
    have eL : Matrix (Fin m) (Fin m) A ≃ₐ[K] Matrix (Fin (m * n)) (Fin (m * n)) D :=
      eA.mapMatrix.trans (matrixMatrixEquivMatrixMul m n)
    have hiso : Nonempty (Matrix (Fin (m * n)) (Fin (m * n)) D ≃ₐ[K] Matrix (Fin p) (Fin p) K) :=
      ⟨eL.symm.trans e1⟩
    obtain ⟨_, ⟨eDK⟩⟩ := wedderburn_matrix_divAlg_unique (Nat.mul_pos hm1 hn) hp1 hiso
    exact ⟨n, hn, ⟨eA.trans eDK.mapMatrix⟩⟩
  · rintro ⟨n, hn, ⟨e⟩⟩
    apply Quotient.sound
    exact ⟨1, n, one_ne_zero, Nat.pos_iff_ne_zero.mp hn,
      ⟨(BrauerAndCentralSimple.matrixOneEquiv K A).trans e⟩⟩

end BrauerGroupStructure

/-! ### Trivial Brauer groups: algebraically closed and finite fields -/

section TrivialBrauerGroups

/-- Every algebraically closed field has trivial Brauer group. -/
instance instSubsingletonBrauerGroupOfIsAlgClosed (K : Type u) [Field K] [IsAlgClosed K] :
    Subsingleton (_root_.BrauerGroup.{u, u} K) := by
  refine ⟨fun x y => ?_⟩
  have h1 : ∀ z : _root_.BrauerGroup.{u, u} K, z = 1 := fun z =>
    Quotient.inductionOn z fun A => by
      obtain ⟨n, hn, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed K A
      exact (brauerGroup_ops_and_eq_one_iff (K := K) A K).right.right.right.mpr
        ⟨n, Nat.pos_of_ne_zero hn.out, ⟨e⟩⟩
  rw [h1 x, h1 y]

/-- Every finite field has trivial Brauer group (via Wedderburn's little theorem). -/
instance instSubsingletonBrauerGroupOfFinite (K : Type u) [Field K] [Finite K] :
    Subsingleton (_root_.BrauerGroup.{u, u} K) := by
  refine ⟨fun x y => ?_⟩
  have h1 : ∀ z : _root_.BrauerGroup.{u, u} K, z = 1 := fun z =>
    Quotient.inductionOn z fun A => by
      obtain ⟨D, instD, instAlg, n, hn, hDcent, hDfd, ⟨e⟩⟩ :=
        wedderburn_csa_structure (K := K) (A := A)
      let _ : DivisionRing D := instD
      let _ : Algebra K D := instAlg
      have : Finite D := Finite.of_equiv (Fin (Module.finrank K D) → K)
        (Module.finBasis K D).equivFun.toEquiv.symm
      have hsurj : Function.Surjective (algebraMap K D) := fun d =>
        (BrauerAndCentralSimple.isCentral_iff_forall_comm.mp hDcent d).mp
          fun a => (littleWedderburn D).mul_comm d a
      let eDK : K ≃ₐ[K] D :=
        AlgEquiv.ofBijective (Algebra.ofId K D) ⟨(algebraMap K D).injective, hsurj⟩
      exact (brauerGroup_ops_and_eq_one_iff (K := K) A K).right.right.right.mpr
        ⟨n, hn, ⟨e.trans eDK.symm.mapMatrix⟩⟩
  rw [h1 x, h1 y]

end TrivialBrauerGroups

end Cslib.Algebra.BrauerAndCentralSimple
