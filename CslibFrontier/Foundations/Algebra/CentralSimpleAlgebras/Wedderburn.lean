/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.Algebra.Central.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.RingTheory.TensorProduct.Finite

import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Congr

/-!
# Wedderburn Structure, Tensor Products, and Azumaya Equivalence for Central Simple Algebras

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
foundations for finite-dimensional central simple algebras over an arbitrary field `K`:

1. **Wedderburn's (1907) structure and uniqueness theorems:** every finite-dimensional central
   simple `K`-algebra `A` is `K`-algebra isomorphic to `Matrix (Fin n) (Fin n) D` for a unique
   size `n ≥ 1` and a finite-dimensional central division `K`-algebra `D` (in the base universe of
   `K`), unique up to `K`-algebra isomorphism (`wedderburn_csa_structure`,
   `wedderburn_matrix_divAlg_unique`).
2. **Azumaya–Bourbaki tensor product theorems (all characteristics):** tensoring a
   finite-dimensional central simple `K`-algebra `A` with any finite-dimensional simple `K`-algebra
   `B` yields a simple ring (`isSimpleRing_tensorProduct`), and tensoring central algebras preserves
   centrality (`isCentral_tensorProduct`).
3. **Field Azumaya equivalence:** over a field `K`, Mathlib's `IsAzumaya K A` is equivalent to
   `IsSimpleRing A ∧ Algebra.IsCentral K A ∧ FiniteDimensional K A`
   (`isAzumaya_iff_isCentralSimple`).

## Main definitions

* `Cslib.Algebra.BrauerAndCentralSimple.IsDivisionRingProp`: `Prop`-valued structure certifying
  that a ring is nontrivial and every nonzero element is a two-sided unit.

## Main results

* `Cslib.Algebra.BrauerAndCentralSimple.wedderburn_csa_structure`,
  `Cslib.Algebra.BrauerAndCentralSimple.wedderburn_matrix_divAlg_unique`.
* `Cslib.Algebra.BrauerAndCentralSimple.isSimpleRing_tensorProduct`,
  `Cslib.Algebra.BrauerAndCentralSimple.isCentral_tensorProduct`.
* `Cslib.Algebra.BrauerAndCentralSimple.isAzumaya_iff_isCentralSimple`.

## Implementation notes

* `IsDivisionRingProp` is defined as a `Prop`-valued `structure` rather than a raw conjunction so
  callers access `.nontrivial` and `.isUnit_of_ne_zero` directly.
* `transportDivAlg` lowers a finite-dimensional division `K`-algebra from an arbitrary universe `v`
  into the universe `u` of `K` through an instance-free coordinate wrapper `SmallCarrier K d`,
  avoiding typeclass diamonds with `Fin d → K`.
* Matrix column-space simplicity, endomorphism algebra `End_{M_m(D)}(D^m) ≃ₐ[K] Dᵐᵒᵖ`, and
  uniqueness of simple left `M_m(D)`-modules are factored into separate `protected` theorems so
  `DoubleCentralizer.lean` reuses them without duplicating module plumbing.
* `isSimpleRing_tensorProduct` works uniformly in all characteristics by minimizing the tensor
  rank of a nonzero ideal element and reducing its left coefficients into the center of `A`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.BrauerAndCentralSimple

open scoped TensorProduct BigOperators

universe u v w

/-- Pure-`Prop` characterization that a ring `A` is a division ring (nontrivial and every nonzero
element has a two-sided multiplicative inverse). -/
structure IsDivisionRingProp (A : Type v) [Ring A] : Prop where
  /-- The ring has at least two distinct elements. -/
  nontrivial : Nontrivial A
  /-- Every nonzero element is a two-sided unit. -/
  isUnit_of_ne_zero : ∀ a : A, a ≠ 0 → IsUnit a

/-! ### Shared helpers for centrality, matrix dimensions, and universe lowering -/

section SharedHelpers

variable {K : Type u} [Field K]

/-- Elementwise characterization of `Algebra.IsCentral K A`. -/
protected theorem isCentral_iff_forall_comm {A : Type v} [Ring A] [Algebra K A] :
    Algebra.IsCentral K A ↔
      ∀ z : A, (∀ a : A, z * a = a * z) ↔ z ∈ Set.range (algebraMap K A) := by
  constructor
  · intro h z
    constructor
    · intro hz
      have hmem : z ∈ Subalgebra.center K A := Subalgebra.mem_center_iff.mpr fun a => (hz a).symm
      obtain ⟨c, hc⟩ := (Algebra.IsCentral.mem_center_iff K).mp hmem
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, rfl⟩ a
      exact Algebra.commutes c a
  · intro h
    refine ⟨fun z hz => ?_⟩
    have hcomm : ∀ a : A, z * a = a * z := fun a => (Subalgebra.mem_center_iff.mp hz a).symm
    obtain ⟨c, hc⟩ := (h z).mp hcomm
    exact Algebra.mem_bot.mpr ⟨c, hc⟩

/-- Universe-polymorphic transfer of `Algebra.IsCentral` across `AlgEquiv`. -/
private theorem isCentral_of_algEquiv_poly {A : Type v} {B : Type w}
    [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    [Algebra.IsCentral K A] (e : A ≃ₐ[K] B) : Algebra.IsCentral K B := by
  refine BrauerAndCentralSimple.isCentral_iff_forall_comm.mpr fun z =>
    ⟨fun hz => ?_, fun ⟨c, hc⟩ a => hc ▸ Algebra.commutes c a⟩
  have hcomm : ∀ a : A, e.symm z * a = a * e.symm z := fun a => by
    apply e.injective
    simp only [map_mul, AlgEquiv.apply_symm_apply]
    exact hz (e a)
  obtain ⟨c, hc⟩ :=
    (BrauerAndCentralSimple.isCentral_iff_forall_comm.mp ‹Algebra.IsCentral K A› (e.symm z)).mp
      hcomm
  refine ⟨c, ?_⟩
  have he := congrArg e hc
  simpa [AlgEquiv.commutes] using he

/-- Dimension of a matrix space `Matrix (Fin m) (Fin n) A` over a field `K`. -/
protected theorem finrank_matrix_eq {A : Type v} [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (m n : ℕ) :
    Module.finrank K (Matrix (Fin m) (Fin n) A) = m * n * Module.finrank K A := by
  let e : Matrix (Fin m) (Fin n) A ≃ₗ[K] (Fin m → Fin n → A) :=
    { toFun := fun M i j => M i j
      invFun := Matrix.of
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

/-- Every nonzero vector in a finite-dimensional `K`-vector space admits a dual functional taking
value `1` at it. -/
private theorem exists_dual_functional {A : Type v} [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (x : A) (hx : x ≠ 0) :
    ∃ α : A →ₗ[K] K, α x = 1 := by
  set bas := Module.finBasis K A
  have hex : ∃ i, bas.repr x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (bas.repr.injective (Finsupp.ext fun i => by simpa using hall i))
  obtain ⟨i, hi⟩ := hex
  exact ⟨(bas.repr x i)⁻¹ • bas.coord i, by
    simp [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul, inv_mul_cancel₀ hi]⟩

/-- Any nonzero element of a simple ring generates `1` as a finite two-sided sum. -/
private theorem exists_twoSided_sum_eq_one {R : Type v} [Ring R] [IsSimpleRing R]
    {x : R} (hx : x ≠ 0) :
    ∃ (m : ℕ) (u v : Fin m → R), ∑ i : Fin m, u i * x * v i = 1 := by
  let I : Ideal R :=
    { carrier := {y : R | ∃ (m : ℕ) (u v : Fin m → R), ∑ i : Fin m, u i * x * v i = y}
      add_mem' := by
        rintro y₁ y₂ ⟨m₁, u₁, v₁, rfl⟩ ⟨m₂, u₂, v₂, rfl⟩
        refine ⟨m₁ + m₂, Fin.append u₁ u₂, Fin.append v₁ v₂, ?_⟩
        rw [Fin.sum_univ_add]
        congr 1 <;>
          refine Finset.sum_congr rfl fun i _ => ?_ <;>
          simp [Fin.append_left, Fin.append_right]
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, by simp⟩
      smul_mem' := fun a y ⟨m, u, v, hy⟩ => ⟨m, fun i => a * u i, v, by
        change ∑ i : Fin m, a * u i * x * v i = a * y
        rw [← hy, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [mul_assoc]⟩ }
  have hI : I.IsTwoSided :=
    ⟨fun {y} a ⟨m, u, v, hy⟩ => ⟨m, u, fun i => v i * a, by
      rw [← hy, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by simp only [mul_assoc]⟩⟩
  have hxI : x ∈ I := ⟨1, fun _ => 1, fun _ => 1, by simp⟩
  rcases (isSimpleRing_iff_isTwoSided_imp.mp ‹IsSimpleRing R›).right I hI with hbot | htop
  · exfalso
    rw [hbot, Submodule.mem_bot] at hxI
    exact hx hxI
  · have h1I : (1 : R) ∈ I := htop ▸ Submodule.mem_top
    exact h1I

/-- Reindexing helper: sum over `Fin (k' + 1)` with index `0` erased equals sum over `Fin k'`
shifted by `1`. -/
private theorem sum_fin_erase_zero {M : Type v} [AddCommMonoid M] {k k' : ℕ} (hk : k = k' + 1)
    (g : Fin k → M) :
    ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), g i =
      ∑ j : Fin k', g ⟨j.val + 1, by omega⟩ := by
  symm
  let f : Fin k' → Fin k := fun j => ⟨j.val + 1, by omega⟩
  refine Finset.sum_nbij f
    (fun j _ => Finset.mem_erase.mpr
      ⟨fun h => Nat.succ_ne_zero j.val (congrArg Fin.val h), Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    (fun i hi => by
      have hi0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).left (Fin.ext h)
      refine ⟨⟨i.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only [f]
      omega)
    (fun _ _ => rfl)

/-- Instance-free universe-`u` carrier isomorphic to `Fin d → K`, used to transport algebraic
structures into `Type u` without typeclass diamonds. -/
private structure SmallCarrier (K : Type u) (d : ℕ) : Type u where
  coords : Fin d → K

/-- Transfer a finite-dimensional division `K`-algebra across a `K`-linear equivalence into the
universe of `K`. -/
protected theorem transportDivAlg {D₀ : Type v}
    [DivisionRing D₀] [Algebra K D₀] [FiniteDimensional K D₀] :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra K D), Nonempty (D₀ ≃ₐ[K] D) := by
  let d := Module.finrank K D₀
  let e : D₀ ≃ₗ[K] (Fin d → K) := (Module.finBasis K D₀).equivFun
  let D : Type u := SmallCarrier K d
  let eEq : D ≃ D₀ :=
    { toFun := fun x => e.symm x.coords
      invFun := fun y => ⟨e y⟩
      left_inv := fun x => by
        cases x
        simp
      right_inv := fun y => by simp }
  let instDiv : DivisionRing D := eEq.divisionRing
  let instAlg : Algebra K D :=
    { smul := fun c x => eEq.symm (c • eEq x)
      algebraMap :=
        { toFun := fun c => eEq.symm (algebraMap K D₀ c)
          map_one' := by
            change eEq.symm (algebraMap K D₀ 1) = eEq.symm 1
            rw [map_one]
          map_mul' := fun c₁ c₂ => by
            change eEq.symm (algebraMap K D₀ (c₁ * c₂)) =
              eEq.symm (eEq (eEq.symm (algebraMap K D₀ c₁)) *
                eEq (eEq.symm (algebraMap K D₀ c₂)))
            simp
          map_zero' := by
            change eEq.symm (algebraMap K D₀ 0) = eEq.symm 0
            rw [map_zero]
          map_add' := fun c₁ c₂ => by
            change eEq.symm (algebraMap K D₀ (c₁ + c₂)) =
              eEq.symm (eEq (eEq.symm (algebraMap K D₀ c₁)) +
                eEq (eEq.symm (algebraMap K D₀ c₂)))
            simp }
      commutes' := fun c x => by
        change eEq.symm (eEq (eEq.symm (algebraMap K D₀ c)) * eEq x) =
          eEq.symm (eEq x * eEq (eEq.symm (algebraMap K D₀ c)))
        simp [Algebra.commutes]
      smul_def' := fun c x => by
        change eEq.symm (c • eEq x) =
          eEq.symm (eEq (eEq.symm (algebraMap K D₀ c)) * eEq x)
        simp [Algebra.smul_def] }
  let φ : D₀ ≃ₐ[K] D :=
    { toFun := eEq.symm
      invFun := eEq
      left_inv := eEq.apply_symm_apply
      right_inv := eEq.symm_apply_apply
      map_mul' := fun x y => by
        change eEq.symm (x * y) = eEq.symm (eEq (eEq.symm x) * eEq (eEq.symm y))
        simp
      map_add' := fun x y => by
        change eEq.symm (x + y) = eEq.symm (eEq (eEq.symm x) + eEq (eEq.symm y))
        simp
      map_smul' := fun c x => by
        change eEq.symm (c • x) = eEq.symm (c • eEq (eEq.symm x))
        rw [eEq.apply_symm_apply] }
  exact ⟨D, instDiv, instAlg, ⟨φ⟩⟩

end SharedHelpers

/-! ### Wedderburn structure and uniqueness for central simple algebras -/

section Wedderburn

variable {K : Type u} [Field K]

/-- **Wedderburn's structure theorem for central simple algebras (1907):** every finite-dimensional
central simple `K`-algebra `A` is `K`-algebra isomorphic to `Matrix (Fin n) (Fin n) D` for some
`n ≥ 1` and some universe-`u` finite-dimensional central division `K`-algebra `D`. -/
theorem wedderburn_csa_structure {A : Type v} [Ring A] [Algebra K A]
    [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A] :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra K D) (n : ℕ),
      1 ≤ n ∧ Algebra.IsCentral K D ∧ FiniteDimensional K D ∧
        Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) D) := by
  -- Apply Artin–Wedderburn and lower the resulting division ring into universe `u`.
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨n, hn, D₀, instD₀, instAlg₀, hD₀fd, ⟨e₀⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A
  let _ : DivisionRing D₀ := instD₀
  let _ : Algebra K D₀ := instAlg₀
  have : FiniteDimensional K D₀ := hD₀fd
  obtain ⟨D, instD, instAlg, ⟨eD⟩⟩ := BrauerAndCentralSimple.transportDivAlg (K := K) (D₀ := D₀)
  let _ : DivisionRing D := instD
  let _ : Algebra K D := instAlg
  have hDfd : FiniteDimensional K D := Module.Finite.equiv eD.toLinearEquiv
  let e : A ≃ₐ[K] Matrix (Fin n) (Fin n) D := e₀.trans eD.mapMatrix
  have hMcent : Algebra.IsCentral K (Matrix (Fin n) (Fin n) D) :=
    isCentral_of_algEquiv_poly e
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn.out
  -- Centrality of `M_n(D)` descends to `D` via scalar matrices.
  have hDcent : Algebra.IsCentral K D := by
    let i0 : Fin n := ⟨0, hn1⟩
    refine ⟨fun z hz => ?_⟩
    have hsc : Matrix.scalar (Fin n) z ∈ Subalgebra.center K (Matrix (Fin n) (Fin n) D) := by
      rw [Matrix.subalgebraCenter_eq_scalarAlgHom_map]
      exact ⟨z, hz, rfl⟩
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hMcent.out hsc)
    refine Algebra.mem_bot.mpr ⟨c, ?_⟩
    have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) D => M i0 i0) hc
    simpa [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply] using h0
  exact ⟨D, instD, instAlg, n, hn1, hDcent, hDfd, ⟨e⟩⟩

section MatrixColumnAction

attribute [local instance] Matrix.Module.matrixModule

/-- Scalar multiplication by `K` on column vectors agrees with the diagonal `M_m(D)`-action. -/
protected theorem matrixCol_algebraMap_smul {D : Type v} [Ring D] [Algebra K D] {m : ℕ}
    (c : K) (v : Fin m → D) :
    (algebraMap K (Matrix (Fin m) (Fin m) D) c) • v = c • v := by
  ext r
  change (∑ k : Fin m, (algebraMap K (Matrix (Fin m) (Fin m) D) c) r k * v k) = c • v r
  rw [Matrix.algebraMap_eq_diagonal, Finset.sum_eq_single r]
  · simp [Algebra.smul_def]
  · intro k _ hk
    simp [hk.symm]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

/-- Left multiplication by `M ∈ M_m(D)` on `Fin m → D` commutes with `K`-scalar multiplication. -/
private theorem matrixCol_smul_comm {D : Type v} [Ring D] [Algebra K D] {m : ℕ}
    (c : K) (M : Matrix (Fin m) (Fin m) D) (v : Fin m → D) :
    c • (M • v) = M • (c • v) := by
  ext r
  change c • (∑ k : Fin m, M r k * v k) = ∑ k : Fin m, M r k * (c • v k)
  simp only [Algebra.smul_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc (algebraMap K D c), Algebra.commutes c (M r k), mul_assoc]

/-- Canonical `K`-algebra structure on the `M_m(D)`-endomorphism ring of the column space
`Fin m → D`. -/
@[expose, implicit_reducible]
protected def matrixColEndAlgebra (K : Type u) (D : Type v) (m : ℕ) [Field K] [Ring D]
    [Algebra K D] :
    Algebra K (Module.End (Matrix (Fin m) (Fin m) D) (Fin m → D)) where
  smul c f :=
    { toFun := fun v => c • f v
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun M x => by
        simpa only [RingHom.id_apply, map_smul] using matrixCol_smul_comm c M (f x) }
  algebraMap :=
    { toFun := fun c =>
        { toFun := fun v => c • v
          map_add' := fun x y => smul_add c x y
          map_smul' := fun M x => by
            simpa only [RingHom.id_apply] using matrixCol_smul_comm c M x }
      map_one' := LinearMap.ext fun v => one_smul K v
      map_mul' := fun c₁ c₂ => LinearMap.ext fun v => mul_smul c₁ c₂ v
      map_zero' := LinearMap.ext fun v => zero_smul K v
      map_add' := fun c₁ c₂ => LinearMap.ext fun v => add_smul c₁ c₂ v }
  commutes' c f := LinearMap.ext fun v => by
    change c • f v = f (c • v)
    rw [← BrauerAndCentralSimple.matrixCol_algebraMap_smul c v, map_smul,
      BrauerAndCentralSimple.matrixCol_algebraMap_smul c (f v)]
  smul_def' _ _ := LinearMap.ext fun _ => rfl

end MatrixColumnAction

section MatrixColumnModule

variable {D : Type v} [DivisionRing D] {m : ℕ}

attribute [local instance] Matrix.Module.matrixModule

/-- The column space `Fin m → D` is a simple left `Matrix (Fin m) (Fin m) D`-module. -/
protected theorem matrixCol_isSimple (L : Submodule (Matrix (Fin m) (Fin m) D) (Fin m → D)) :
    L = ⊥ ∨ L = ⊤ := by
  by_cases h0 : ∀ v ∈ L, v = 0
  · left
    ext v
    exact ⟨h0 v, fun h => h ▸ L.zero_mem⟩
  · right
    push Not at h0
    obtain ⟨v, hvL, hv0⟩ := h0
    have hex : ∃ j : Fin m, v j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (funext hall)
    obtain ⟨j, hvj⟩ := hex
    ext w
    refine ⟨fun _ => Submodule.mem_top, fun _ => ?_⟩
    let M : Matrix (Fin m) (Fin m) D := Matrix.of fun r c => if c = j then w r * (v j)⁻¹ else 0
    have hMv : M • v = w := by
      ext r
      change (∑ c : Fin m, M r c * v c) = w r
      simp only [M, Matrix.of_apply]
      rw [Finset.sum_eq_single j]
      · simp [mul_assoc, inv_mul_cancel₀ hvj]
      · intro c _ hc
        simp [hc]
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'
    exact hMv ▸ L.smul_mem M hvL

/-- The `M_m(D)`-endomorphism algebra of the column space `Fin m → D` is isomorphic to `Dᵐᵒᵖ`. -/
protected theorem matrixCol_end_algEquiv_mop [Algebra K D] (hm : 1 ≤ m) :
    haveI : Algebra K (Module.End (Matrix (Fin m) (Fin m) D) (Fin m → D)) :=
      BrauerAndCentralSimple.matrixColEndAlgebra K D m
    Nonempty (Module.End (Matrix (Fin m) (Fin m) D) (Fin m → D) ≃ₐ[K] Dᵐᵒᵖ) := by
  let : Algebra K (Module.End (Matrix (Fin m) (Fin m) D) (Fin m → D)) :=
    BrauerAndCentralSimple.matrixColEndAlgebra K D m
  let i0 : Fin m := ⟨0, by omega⟩
  -- Every `M_m(D)`-endomorphism acts as right multiplication by `f (e_0)_0`.
  have hf_form : ∀ (f : Module.End (Matrix (Fin m) (Fin m) D) (Fin m → D))
      (v : Fin m → D) (r : Fin m), f v r = v r * f (Pi.single i0 1) i0 := fun f v r => by
    let M : Matrix (Fin m) (Fin m) D := Matrix.of fun a b => if b = i0 then v a else 0
    have hM : M • (Pi.single i0 (1 : D) : Fin m → D) = v := by
      ext a
      change (∑ b : Fin m, M a b * (Pi.single i0 (1 : D) : Fin m → D) b) = v a
      simp [M, Pi.single_apply]
    have hfM := congrFun (map_smul f M (Pi.single i0 (1 : D) : Fin m → D)) r
    rw [hM] at hfM
    rw [hfM]
    change (∑ b : Fin m, M r b * f (Pi.single i0 1) b) = _
    simp [M]
  let toOp : Module.End (Matrix (Fin m) (Fin m) D) (Fin m → D) →ₐ[K] Dᵐᵒᵖ :=
    { toFun := fun f => MulOpposite.op (f (Pi.single i0 1) i0)
      map_one' := by simp
      map_mul' := fun f g => by
        change MulOpposite.op (f (g (Pi.single i0 1)) i0) =
          MulOpposite.op (f (Pi.single i0 1) i0) * MulOpposite.op (g (Pi.single i0 1) i0)
        rw [← MulOpposite.op_mul]
        congr 1
        exact hf_form f (g (Pi.single i0 1)) i0
      map_zero' := by
        change MulOpposite.op (0 : D) = 0
        rfl
      map_add' := fun f g => by
        change MulOpposite.op (f (Pi.single i0 1) i0 + g (Pi.single i0 1) i0) = _
        exact MulOpposite.op_add _ _
      commutes' := fun c => by
        change MulOpposite.op (c • (Pi.single i0 (1 : D) : Fin m → D) i0) =
          MulOpposite.op (algebraMap K D c)
        simp [Algebra.smul_def] }
  have hbij : Function.Bijective toOp := by
    constructor
    · intro f g h
      have h0 : f (Pi.single i0 1) i0 = g (Pi.single i0 1) i0 := MulOpposite.op_injective h
      ext v r
      rw [hf_form f v r, hf_form g v r, h0]
    · intro d
      let f : Module.End (Matrix (Fin m) (Fin m) D) (Fin m → D) :=
        { toFun := fun v r => v r * MulOpposite.unop d
          map_add' := fun x y => funext fun r => add_mul (x r) (y r) (MulOpposite.unop d)
          map_smul' := fun M x => by
            ext r
            change (∑ k : Fin m, M r k * x k) * MulOpposite.unop d =
              ∑ k : Fin m, M r k * (x k * MulOpposite.unop d)
            simp only [Finset.sum_mul, mul_assoc] }
      exact ⟨f, by simp [toOp, f]⟩
  exact ⟨AlgEquiv.ofBijective toOp hbij⟩

/-- Every nontrivial simple left `Matrix (Fin m) (Fin m) D`-module is isomorphic to the column
space `Fin m → D`. -/
protected theorem matrixCol_linearEquiv_of_simple {M : Type w} [AddCommGroup M]
    [Module (Matrix (Fin m) (Fin m) D) M] (hMnt : Nontrivial M)
    (hMsimp : ∀ L : Submodule (Matrix (Fin m) (Fin m) D) M, L = ⊥ ∨ L = ⊤) :
    Nonempty ((Fin m → D) ≃ₗ[Matrix (Fin m) (Fin m) D] M) := by
  obtain ⟨x, hx0⟩ := exists_ne (0 : M)
  have hex_j : ∃ j : Fin m, (Matrix.single j j (1 : D) : Matrix (Fin m) (Fin m) D) • x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx0
    have h1 : (1 : Matrix (Fin m) (Fin m) D) = ∑ j : Fin m, Matrix.single j j (1 : D) := by
      ext a b
      rw [Matrix.one_apply, Matrix.sum_apply, Finset.sum_eq_single a]
      · simp [Matrix.single_apply]
      · intro j _ hj
        simp [hj]
      · intro ha'
        exact absurd (Finset.mem_univ a) ha'
    have hx1 : x = (1 : Matrix (Fin m) (Fin m) D) • x := (one_smul _ x).symm
    rw [hx1, h1, Finset.sum_smul]
    exact Finset.sum_eq_zero fun j _ => hall j
  obtain ⟨j, hj⟩ := hex_j
  let ψ : (Fin m → D) →ₗ[Matrix (Fin m) (Fin m) D] M :=
    { toFun := fun v =>
        (Matrix.of fun r c => if c = j then v r else 0 : Matrix (Fin m) (Fin m) D) • x
      map_add' := fun v w => by
        rw [← add_smul]
        congr 1
        ext r c
        change (if c = j then v r + w r else 0) =
          (if c = j then v r else 0) + (if c = j then w r else 0)
        split_ifs <;> simp
      map_smul' := fun A v => by
        simp only [RingHom.id_apply, ← mul_smul]
        congr 1
        ext r c
        change (if c = j then ∑ k : Fin m, A r k * v k else 0) =
          ∑ k : Fin m, A r k * (if c = j then v k else 0)
        by_cases hcj : c = j
        · simp only [hcj, ↓reduceIte]
        · simp only [hcj, ↓reduceIte, mul_zero, Finset.sum_const_zero] }
  have hψ_ne : ψ ≠ 0 := fun h0 => hj (by
    have hψj := congrArg (fun φ : (Fin m → D) →ₗ[Matrix (Fin m) (Fin m) D] M =>
      φ (Pi.single j 1)) h0
    simp only [LinearMap.zero_apply, ψ, LinearMap.coe_mk, AddHom.coe_mk] at hψj
    have heq : (Matrix.of fun r c => if c = j then (Pi.single j (1 : D) : Fin m → D) r else 0) =
        Matrix.single j j (1 : D) := by
      ext r c
      simp only [Matrix.of_apply, Matrix.single_apply, Pi.single_apply]
      by_cases hr : r = j <;> by_cases hc : c = j <;> simp [hr, hc, Ne.symm]
    rwa [heq] at hψj)
  have hker : LinearMap.ker ψ = ⊥ := by
    rcases BrauerAndCentralSimple.matrixCol_isSimple (LinearMap.ker ψ) with hbot | htop
    · exact hbot
    · exfalso
      apply hψ_ne
      ext v
      exact (htop ▸ Submodule.mem_top : v ∈ LinearMap.ker ψ)
  have hran : LinearMap.range ψ = ⊤ := by
    rcases hMsimp (LinearMap.range ψ) with hbot | htop
    · exfalso
      apply hψ_ne
      ext v
      have hv : ψ v ∈ LinearMap.range ψ := ⟨v, rfl⟩
      rw [hbot, Submodule.mem_bot] at hv
      exact hv
    · exact htop
  exact ⟨LinearEquiv.ofBijective ψ ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hran⟩⟩

end MatrixColumnModule

/-- **Wedderburn uniqueness:** if `M_m(D₁) ≃ₐ[K] M_n(D₂)` for finite-dimensional division
`K`-algebras `D₁, D₂` and `m, n ≥ 1`, then `m = n` and `D₁ ≃ₐ[K] D₂`. -/
theorem wedderburn_matrix_divAlg_unique {D₁ : Type v} {D₂ : Type w}
    [DivisionRing D₁] [Algebra K D₁] [FiniteDimensional K D₁]
    [DivisionRing D₂] [Algebra K D₂] [FiniteDimensional K D₂]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hiso : Nonempty (Matrix (Fin m) (Fin m) D₁ ≃ₐ[K] Matrix (Fin n) (Fin n) D₂)) :
    m = n ∧ Nonempty (D₁ ≃ₐ[K] D₂) := by
  obtain ⟨φ⟩ := hiso
  let R₁ := Matrix (Fin m) (Fin m) D₁
  let R₂ := Matrix (Fin n) (Fin n) D₂
  let V₁ := Fin m → D₁
  let V₂ := Fin n → D₂
  let : Module R₁ V₁ := Matrix.Module.matrixModule
  let : Module R₂ V₂ := Matrix.Module.matrixModule
  let : Algebra K (Module.End R₁ V₁) := BrauerAndCentralSimple.matrixColEndAlgebra K D₁ m
  let : Algebra K (Module.End R₂ V₂) := BrauerAndCentralSimple.matrixColEndAlgebra K D₂ n
  obtain ⟨eEnd1⟩ := BrauerAndCentralSimple.matrixCol_end_algEquiv_mop (K := K) (D := D₁) hm
  obtain ⟨eEnd2⟩ := BrauerAndCentralSimple.matrixCol_end_algEquiv_mop (K := K) (D := D₂) hn
  -- Pull back `V₂` along `φ : R₁ ≃ₐ[K] R₂` to a simple left `R₁`-module.
  let : Module R₁ V₂ := Module.compHom V₂ φ.toRingHom
  have hV2_nt : Nontrivial V₂ :=
    ⟨⟨0, Pi.single ⟨0, by omega⟩ 1, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩).symm⟩⟩
  have hV2_pull_simp : ∀ L : Submodule R₁ V₂, L = ⊥ ∨ L = ⊤ := by
    intro L
    let L₂ : Submodule R₂ V₂ :=
      { carrier := L.carrier
        add_mem' := L.add_mem'
        zero_mem' := L.zero_mem'
        smul_mem' := fun r x hx => by
          have hr : φ.symm r • x ∈ L := L.smul_mem (φ.symm r) hx
          change φ (φ.symm r) • x ∈ L at hr
          simpa using hr }
    rcases BrauerAndCentralSimple.matrixCol_isSimple L₂ with hbot | htop
    · left
      ext x
      exact SetLike.ext_iff.mp hbot x
    · right
      ext x
      exact SetLike.ext_iff.mp htop x
  obtain ⟨eV⟩ := BrauerAndCentralSimple.matrixCol_linearEquiv_of_simple hV2_nt hV2_pull_simp
  -- Transport `K`-linearly: `eV` is automatically `K`-linear since `c • v = algebraMap K R₁ c • v`.
  have hsmulK1 : ∀ (c : K) (v : V₁), c • v = (algebraMap K R₁ c) • v := fun c v =>
    (BrauerAndCentralSimple.matrixCol_algebraMap_smul c v).symm
  have hsmulK2 : ∀ (c : K) (v : V₂), c • v = (algebraMap K R₁ c) • v := fun c v => by
    change c • v = (φ (algebraMap K R₁ c)) • v
    rw [AlgEquiv.commutes]
    exact (BrauerAndCentralSimple.matrixCol_algebraMap_smul c v).symm
  let eVK : V₁ ≃ₗ[K] V₂ :=
    { toFun := eV
      invFun := eV.symm
      left_inv := eV.left_inv
      right_inv := eV.right_inv
      map_add' := fun x y => map_add eV x y
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, hsmulK1, hsmulK2, map_smul] }
  -- Induce `D₁ᵐᵒᵖ ≃ₐ[K] D₂ᵐᵒᵖ`, hence `D₁ ≃ₐ[K] D₂`, and compare `finrank K`.
  let eEnd12 : Module.End R₁ V₁ ≃ₐ[K] Module.End R₂ V₂ :=
    { toFun := fun f =>
        { toFun := fun y => eV (f (eV.symm y))
          map_add' := fun x y => by simp
          map_smul' := fun r x => by
            simp only [RingHom.id_apply]
            have h1 : r • x = (φ.symm r) • x := by
              change r • x = (φ (φ.symm r)) • x
              simp
            rw [h1, map_smul, map_smul, map_smul]
            change (φ (φ.symm r)) • eV (f (eV.symm x)) = r • eV (f (eV.symm x))
            simp }
      invFun := fun g =>
        { toFun := fun x => eV.symm (g (eV x))
          map_add' := fun x y => by simp
          map_smul' := fun r x => by
            simp only [RingHom.id_apply]
            have h1 : eV (r • x) = (φ r) • eV x := map_smul eV r x
            rw [h1, map_smul]
            have h2 : (φ r) • g (eV x) = r • g (eV x) := rfl
            rw [h2, map_smul] }
      left_inv := fun f => LinearMap.ext fun x => by simp
      right_inv := fun g => LinearMap.ext fun y => by simp
      map_mul' := fun f g => LinearMap.ext fun y => by simp
      map_add' := fun f g => LinearMap.ext fun y => by simp
      map_smul' := fun c f => LinearMap.ext fun y => map_smul eVK c (f (eVK.symm y)) }
  let eOp : D₁ᵐᵒᵖ ≃ₐ[K] D₂ᵐᵒᵖ := (eEnd1.symm.trans eEnd12).trans eEnd2
  let eD : D₁ ≃ₐ[K] D₂ :=
    { toFun := fun x => MulOpposite.unop (eOp (MulOpposite.op x))
      invFun := fun y => MulOpposite.unop (eOp.symm (MulOpposite.op y))
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      map_mul' := fun x y => by simp [MulOpposite.op_mul, MulOpposite.unop_mul]
      map_add' := fun x y => by simp
      map_smul' := fun c x => by
        rw [MulOpposite.op_smul, map_smul, MulOpposite.unop_smul] }
  have hfinD : Module.finrank K D₁ = Module.finrank K D₂ := eD.toLinearEquiv.finrank_eq
  have hfinV : Module.finrank K V₁ = Module.finrank K V₂ := eVK.finrank_eq
  have h1 : Module.finrank K V₁ = m * Module.finrank K D₁ := by
    simp [V₁, Module.finrank_pi_fintype, Fintype.card_fin]
  have h2 : Module.finrank K V₂ = n * Module.finrank K D₂ := by
    simp [V₂, Module.finrank_pi_fintype, Fintype.card_fin]
  rw [h1, h2, hfinD] at hfinV
  exact ⟨Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := K) (M := D₂)) hfinV, ⟨eD⟩⟩

end Wedderburn

/-! ### Azumaya–Bourbaki tensor products and field Azumaya equivalence -/

section TensorAndAzumaya

variable {K : Type u} [Field K]

/-- Linear-independence extraction in a tensor product: if `b : ι → B` is `K`-linearly independent
and `∑ i, a i ⊗ₜ b i = 0`, then every left coefficient `a i` vanishes. -/
private theorem tensorProduct_coeff_eq_zero_of_sum_eq_zero {A : Type v} {B : Type w} {ι : Type*}
    [Fintype ι] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B]
    {a : ι → A} {b : ι → B} (hb : LinearIndependent K b)
    (hsum : ∑ i : ι, a i ⊗ₜ[K] b i = 0) (i : ι) : a i = 0 := by
  by_contra hne
  obtain ⟨α, hα⟩ := exists_dual_functional (K := K) (a i) hne
  let ψ : TensorProduct K A B →ₗ[K] B :=
    TensorProduct.lift (LinearMap.lsmul K B |>.comp α)
  have hψ0 : ψ (∑ j : ι, a j ⊗ₜ[K] b j) = 0 := by rw [hsum, map_zero]
  rw [map_sum] at hψ0
  have hlin : ∑ j : ι, α (a j) • b j = 0 := by
    simpa only [ψ, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.lsmul_apply] using hψ0
  have h0 := Fintype.linearIndependent_iff.mp hb (fun j => α (a j)) hlin i
  rw [hα] at h0
  exact one_ne_zero h0

/-- The tensor product of two finite-dimensional nontrivial `K`-algebras is nontrivial. -/
private theorem tensorProduct_nontrivial {A : Type v} {B : Type w}
    [Ring A] [Algebra K A] [Nontrivial A] [FiniteDimensional K A]
    [Ring B] [Algebra K B] [Nontrivial B] [FiniteDimensional K B] :
    Nontrivial (TensorProduct K A B) := by
  obtain ⟨α, hα⟩ := exists_dual_functional (K := K) (1 : A) one_ne_zero
  obtain ⟨β, hβ⟩ := exists_dual_functional (K := K) (1 : B) one_ne_zero
  let φ : TensorProduct K A B →ₗ[K] K :=
    TensorProduct.lift ((LinearMap.mul K K).compl₂ β |>.comp α)
  refine ⟨⟨0, 1, fun h => one_ne_zero (α := K) ?_⟩⟩
  have h1 : φ 0 = φ 1 := congrArg φ h
  rw [map_zero, Algebra.TensorProduct.one_def] at h1
  have hφ1 : φ ((1 : A) ⊗ₜ[K] (1 : B)) = 1 := by
    simp [φ, hα, hβ]
  rw [hφ1] at h1
  exact h1.symm

/-- **Azumaya–Bourbaki tensor simplicity theorem:** tensoring a finite-dimensional central simple
`K`-algebra `A` with any finite-dimensional simple `K`-algebra `B` yields a simple ring (valid in
all characteristics, proved by minimal-length central-commutator reduction). -/
theorem isSimpleRing_tensorProduct {A : Type v} {B : Type w}
    [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A]
    [IsSimpleRing B] [FiniteDimensional K B] :
    IsSimpleRing (TensorProduct K A B) := by
  have : Nontrivial (TensorProduct K A B) := tensorProduct_nontrivial
  refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨inferInstance, fun I hI => ?_⟩
  by_cases hI0 : ∀ x ∈ I, x = 0
  · left
    ext x
    exact ⟨hI0 x, fun h => h ▸ I.zero_mem⟩
  · right
    push Not at hI0
    -- Choose a nonzero element of `I` of minimal tensor length `k ≥ 1`.
    let _ := Classical.decPred fun k : ℕ =>
      1 ≤ k ∧ ∃ (a : Fin k → A) (b : Fin k → B),
        LinearIndependent K b ∧ (∑ i : Fin k, a i ⊗ₜ[K] b i) ≠ 0 ∧
        (∑ i : Fin k, a i ⊗ₜ[K] b i) ∈ I
    have hex_len : ∃ k : ℕ, 1 ≤ k ∧ ∃ (a : Fin k → A) (b : Fin k → B),
        LinearIndependent K b ∧ (∑ i : Fin k, a i ⊗ₜ[K] b i) ≠ 0 ∧
        (∑ i : Fin k, a i ⊗ₜ[K] b i) ∈ I := by
      obtain ⟨x, hxI, hx0⟩ := hI0
      let bas := Module.finBasis K B
      let d := Module.finrank K B
      obtain ⟨a, ha⟩ := TensorProduct.eq_repr_basis_right bas x
      rw [Finsupp.sum_fintype a (fun i m => m ⊗ₜ[K] bas i)
        (fun _ => TensorProduct.zero_tmul _ _)] at ha
      refine ⟨d, Module.finrank_pos (R := K) (M := B), a, bas, bas.linearIndependent, ?_, ?_⟩
      · rwa [ha]
      · rwa [ha]
    let k := Nat.find hex_len
    obtain ⟨hk1, a, b, hb_ind, hsum_ne, hsum_mem⟩ := Nat.find_spec hex_len
    let i0 : Fin k := ⟨0, by omega⟩
    -- Any ideal element `∑ i, c i ⊗ₜ b i` with `c i0 = 0` must vanish by minimality of `k`.
    have hdrop_zero : ∀ c : Fin k → A, c i0 = 0 →
        (∑ i : Fin k, c i ⊗ₜ[K] b i) ∈ I → (∑ i : Fin k, c i ⊗ₜ[K] b i) = 0 := by
      intro c hc0 hcmem
      obtain ⟨k', hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      let f : Fin k' → Fin k := fun j => ⟨j.val + 1, by omega⟩
      have hf_inj : Function.Injective f := fun _ _ h =>
        Fin.ext (Nat.succ.inj (congrArg Fin.val h))
      have hshort : (∑ i : Fin k, c i ⊗ₜ[K] b i) = ∑ j : Fin k', c (f j) ⊗ₜ[K] b (f j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hc0, TensorProduct.zero_tmul,
          zero_add]
        exact sum_fin_erase_zero hk_eq (fun i => c i ⊗ₜ[K] b i)
      by_cases hk'0 : k' = 0
      · subst hk'0
        simp [hshort]
      · by_contra hcne
        exact Nat.find_min hex_len (by omega : k' < k)
          ⟨by omega, fun j => c (f j), fun j => b (f j), hb_ind.comp f hf_inj,
            hshort ▸ hcne, hshort ▸ hcmem⟩
    have ha0_ne : a i0 ≠ 0 := fun ha0 => hsum_ne (hdrop_zero a ha0 hsum_mem)
    -- Normalize the leading `A`-coefficient to `1` via simplicity of `A`.
    obtain ⟨m, u, v, huv⟩ := exists_twoSided_sum_eq_one ha0_ne
    let a' : Fin k → A := fun i => ∑ r : Fin m, u r * a i * v r
    have ha'0 : a' i0 = 1 := huv
    let y : TensorProduct K A B := ∑ i : Fin k, a' i ⊗ₜ[K] b i
    have hy_mem : y ∈ I := by
      have hy_eq : y = ∑ r : Fin m,
          ((u r ⊗ₜ[K] (1 : B)) * (∑ i : Fin k, a i ⊗ₜ[K] b i) * (v r ⊗ₜ[K] (1 : B))) := by
        simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by simp only [a', TensorProduct.sum_tmul]
      rw [hy_eq]
      exact I.sum_mem fun r _ => hI.mul_mem_of_left _ (I.mul_mem_left _ hsum_mem)
    -- Commutators with `x ⊗ 1` drop the leading term, so minimality forces every `a' i` central.
    have ha'_cent : ∀ i : Fin k, ∃ c : K, algebraMap K A c = a' i := by
      have hcomm : ∀ (x : A) (i : Fin k), x * a' i - a' i * x = 0 := by
        intro x
        let z : TensorProduct K A B := (x ⊗ₜ[K] (1 : B)) * y - y * (x ⊗ₜ[K] (1 : B))
        have hz_mem : z ∈ I := I.sub_mem (I.mul_mem_left _ hy_mem) (hI.mul_mem_of_left _ hy_mem)
        have hz_eq : z = ∑ i : Fin k, (x * a' i - a' i * x) ⊗ₜ[K] b i := by
          dsimp only [z, y]
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, one_mul, TensorProduct.sub_tmul]
        have hz0 : ∑ i : Fin k, (x * a' i - a' i * x) ⊗ₜ[K] b i = 0 :=
          hdrop_zero (fun i => x * a' i - a' i * x) (by rw [ha'0, mul_one, one_mul, sub_self])
            (hz_eq ▸ hz_mem)
        exact tensorProduct_coeff_eq_zero_of_sum_eq_zero hb_ind hz0
      intro i
      exact (BrauerAndCentralSimple.isCentral_iff_forall_comm.mp ‹Algebra.IsCentral K A› (a' i)).mp
        fun x => (sub_eq_zero.mp (hcomm x i)).symm
    -- Collapse `y` to a nonzero pure tensor `1 ⊗ b'` and generate `1` via simplicity of `B`.
    choose c hc using ha'_cent
    let b' : B := ∑ i : Fin k, c i • b i
    have hy_pure : y = (1 : A) ⊗ₜ[K] b' := by
      dsimp only [y, b']
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hc i, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    have hc0 : c i0 = 1 := by
      have h1 : algebraMap K A (c i0) = algebraMap K A 1 := by rw [hc i0, ha'0, map_one]
      exact (algebraMap K A).injective h1
    have hb'_ne : b' ≠ 0 := by
      intro hb0
      have h0 := Fintype.linearIndependent_iff.mp hb_ind c hb0 i0
      rw [hc0] at h0
      exact one_ne_zero h0
    obtain ⟨p, uB, vB, huvB⟩ := exists_twoSided_sum_eq_one hb'_ne
    have h1_mem : (1 : TensorProduct K A B) ∈ I := by
      have h1_eq : (1 : TensorProduct K A B) =
          ∑ r : Fin p, ((1 : A) ⊗ₜ[K] uB r) * y * ((1 : A) ⊗ₜ[K] vB r) := by
        rw [hy_pure]
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [← TensorProduct.tmul_sum, huvB, Algebra.TensorProduct.one_def]
      rw [h1_eq]
      exact I.sum_mem fun r _ => hI.mul_mem_of_left _ (I.mul_mem_left _ hy_mem)
    exact Ideal.eq_top_of_isUnit_mem I h1_mem isUnit_one

/-- **Closure of central algebras under `⊗_K`:** the tensor product of a finite-dimensional
nontrivial central `K`-algebra with any finite-dimensional central `K`-algebra is central over
`K`. -/
theorem isCentral_tensorProduct {A : Type v} {B : Type w}
    [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    [Nontrivial A] [Algebra.IsCentral K A] [FiniteDimensional K A]
    [Algebra.IsCentral K B] [FiniteDimensional K B] :
    Algebra.IsCentral K (TensorProduct K A B) := by
  refine BrauerAndCentralSimple.isCentral_iff_forall_comm.mpr fun z =>
    ⟨fun hz => ?_, fun ⟨c, hc⟩ x => hc ▸ Algebra.commutes c x⟩
  set basB := Module.finBasis K B
  obtain ⟨a, hz_eq⟩ := TensorProduct.eq_repr_basis_right basB z
  rw [Finsupp.sum_fintype a (fun i m => m ⊗ₜ[K] basB i)
    (fun _ => TensorProduct.zero_tmul _ _)] at hz_eq
  -- Commutation with `x ⊗ 1` forces every coefficient `a j` into the center `K` of `A`.
  have ha_cent : ∀ j, ∃ c : K, algebraMap K A c = a j := by
    intro j
    apply (BrauerAndCentralSimple.isCentral_iff_forall_comm.mp ‹Algebra.IsCentral K A› (a j)).mp
    intro x
    have hsub : ∑ i, (a i * x - x * a i) ⊗ₜ[K] basB i = 0 := by
      have h0 : z * (x ⊗ₜ[K] (1 : B)) - (x ⊗ₜ[K] (1 : B)) * z = 0 :=
        sub_eq_zero.mpr (hz (x ⊗ₜ[K] (1 : B)))
      rw [← hz_eq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib] at h0
      refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans h0
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, TensorProduct.sub_tmul]
    exact sub_eq_zero.mp
      (tensorProduct_coeff_eq_zero_of_sum_eq_zero basB.linearIndependent hsub j)
  choose c hc using ha_cent
  let b₀ : B := ∑ j, c j • basB j
  have hz_pure : z = (1 : A) ⊗ₜ[K] b₀ := by
    rw [← hz_eq, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hc j, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  -- Commutation with `1 ⊗ y` then forces `b₀` into the center `K` of `B`.
  have hb₀_cent : ∀ y : B, b₀ * y = y * b₀ := by
    intro y
    have hcomm := hz ((1 : A) ⊗ₜ[K] y)
    rw [hz_pure, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul] at hcomm
    obtain ⟨α, hα⟩ := exists_dual_functional (K := K) (1 : A) one_ne_zero
    let ψ : TensorProduct K A B →ₗ[K] B :=
      TensorProduct.lift (LinearMap.lsmul K B |>.comp α)
    have hψ := congrArg ψ hcomm
    simpa [ψ, hα] using hψ
  obtain ⟨k, hk⟩ :=
    (BrauerAndCentralSimple.isCentral_iff_forall_comm.mp ‹Algebra.IsCentral K B› b₀).mp hb₀_cent
  refine ⟨k, ?_⟩
  rw [hz_pure, ← hk, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    Algebra.TensorProduct.one_def, TensorProduct.tmul_smul]

/-- **Azumaya–CSA Equivalence over a Field:** a `K`-algebra `A` over a field `K` is an Azumaya
algebra (`IsAzumaya K A`, i.e. finitely generated faithful with canonical enveloping isomorphism
`AlgHom.mulLeftRight K A : A ⊗_K Aᵐᵒᵖ ≃ₐ[K] Module.End K A`) if and only if `A` is a
finite-dimensional central simple `K`-algebra. -/
theorem isAzumaya_iff_isCentralSimple {A : Type v} [Ring A] [Algebra K A] :
    IsAzumaya K A ↔ IsSimpleRing A ∧ Algebra.IsCentral K A ∧ FiniteDimensional K A := by
  constructor
  · intro hAz
    have hfd : FiniteDimensional K A := hAz.toFinite
    have hcent : Algebra.IsCentral K A := Algebra.IsCentral.instIsAzumaya
    have hnt : Nontrivial A := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact zero_ne_one (FaithfulSMul.algebraMap_injective K A (Subsingleton.elim _ _))
    -- Surjectivity of `mulLeftRight` yields a two-sided combination sending any `x ≠ 0` to `1`.
    have hsimp : IsSimpleRing A := by
      refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨hnt, fun I hI => ?_⟩
      by_cases hI0 : ∀ x ∈ I, x = 0
      · left
        ext x
        exact ⟨hI0 x, fun h => h ▸ I.zero_mem⟩
      · right
        push Not at hI0
        obtain ⟨x, hxI, hx0⟩ := hI0
        obtain ⟨α, hα⟩ := exists_dual_functional (K := K) x hx0
        let f : Module.End K A := α.smulRight (1 : A)
        obtain ⟨t, ht⟩ := hAz.bij.right f
        have hmem_act : ∀ s : TensorProduct K A Aᵐᵒᵖ,
            AlgHom.mulLeftRight K A s x ∈ I := fun s => by
          induction s using TensorProduct.inductionOn with
          | tmul a b =>
            rw [AlgHom.mulLeftRight_apply]
            exact hI.mul_mem_of_left _ (I.mul_mem_left _ hxI)
          | add s₁ s₂ h₁ h₂ =>
            rw [map_add, LinearMap.add_apply]
            exact I.add_mem h₁ h₂
        have h1I : (1 : A) ∈ I := by
          have h := hmem_act t
          rw [ht] at h
          simpa [f, hα] using h
        exact Ideal.eq_top_of_isUnit_mem I h1I isUnit_one
    exact ⟨hsimp, hcent, hfd⟩
  · rintro ⟨hsimp, hcent, hfd⟩
    have : IsSimpleRing (TensorProduct K A Aᵐᵒᵖ) := isSimpleRing_tensorProduct
    have : Nontrivial (Module.End K A) :=
      ⟨⟨0, 1, fun h => zero_ne_one (α := A) (by
        simpa using congrArg (fun f : Module.End K A => f (1 : A)) h)⟩⟩
    have hinj : Function.Injective (AlgHom.mulLeftRight K A) :=
      (AlgHom.mulLeftRight K A).toRingHom.injective
    have hdim : Module.finrank K (TensorProduct K A Aᵐᵒᵖ) = Module.finrank K (Module.End K A) := by
      have hop : Module.finrank K Aᵐᵒᵖ = Module.finrank K A :=
        (MulOpposite.opLinearEquiv K : A ≃ₗ[K] Aᵐᵒᵖ).finrank_eq.symm
      rw [Module.finrank_tensorProduct, hop, Module.finrank_linearMap]
    exact
      { bij := ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (AlgHom.mulLeftRight K A).toLinearMap) hdim).mp hinj⟩ }

end TensorAndAzumaya

end Cslib.Algebra.BrauerAndCentralSimple
