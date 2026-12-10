/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.Algebra.BrauerGroup.Defs
public import Mathlib.Algebra.Central.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.TensorProduct.Finite

import CslibFrontier.Foundations.FieldTheory.HilbertNullstellensatzAxGrothendieckAndArtinSchreier
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Order.Ring.Cone
import Mathlib.Algebra.Order.Ring.Ordering.Basic
import Mathlib.Algebra.QuaternionBasis
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# Central Simple Algebras, the Brauer Group, Albert Biquaternions, and Frobenius Classification

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
theory of finite-dimensional central simple algebras over an arbitrary field `K`, building directly
on Mathlib's `IsSimpleRing`, `Algebra.IsCentral`, `IsAzumaya`, `BrauerGroup`, `QuaternionAlgebra`,
`QuadraticAlgebra`, and `IsRealClosed`:

1. **Central simple algebras, Azumaya equivalence, and the Double Centralizer Theorem:**
   Wedderburn's (1907) central-division structure and uniqueness `M_m(D₁) ≃ₐ[K] M_n(D₂)`,
   Azumaya–Bourbaki all-characteristic tensor simplicity and centrality, the field equivalence
   `IsAzumaya K A ↔ IsSimpleRing A ∧ Algebra.IsCentral K A ∧ FiniteDimensional K A`, the
   Noether–Brauer–Artin Double Centralizer Theorem (`finrank K B * finrank K C_A(B) = finrank K A`
   and `C_A(C_A(B)) = B`), exact square dimension `finrank K A = (csaDegree K A) ^ 2`, maximal
   subfield degree `csaDegree K D`, and all-characteristic splitting `L ⊗_K D ≃ₐ[L] M_d(L)`.
2. **R. Brauer's (1929) abelian group structure on Mathlib's `BrauerGroup K`:** `CommGroup`
   instance on `BrauerGroup.{u, u} K` with `1 = [K]`, `[A] * [B] = [A ⊗_K B]`, `[A]⁻¹ = [Aᵐᵒᵖ]`,
   and the matrix-algebra triviality criterion `[A] = 1 ↔ ∃ n ≥ 1, A ≃ₐ[K] M_n(K)`.
3. **Generalized quaternion algebras `ℍ[K, a, b]` and A. A. Albert's (1932) biquaternion
   criterion:** central simplicity and norm multiplicativity for `QuaternionAlgebra K a 0 b`,
   characteristic-`2` counterexample over `ZMod 2`, four-way division/split dichotomy, `2`-torsion
   and Hilbert-symbol bilinearity in `BrauerGroup K`, non-triviality of Hamilton's rational
   quaternions `ℍ[ℚ]` in `BrauerGroup ℚ`, and Albert's exact 6-variable quadratic-form criterion
   `albertBiquatForm a b c d` for `ℍ[K, a, b] ⊗_K ℍ[K, c, d]` to be a division algebra.
4. **Trivial Brauer groups and F. G. Frobenius's (1878) real-closed classification:** triviality
   of `BrauerGroup K` for algebraically closed fields and (via Mathlib's
   `Mathlib.RingTheory.LittleWedderburn`) for finite fields, Frobenius's complete classification of
   finite-dimensional associative division algebras over every `[Field R] [IsRealClosed R]` into
   `R`, `QuadraticAlgebra R (-1) 0`, and `ℍ[R]` (reusing the unique ordering and algebraic closure
   of `QuadraticAlgebra R (-1) 0` from
   `CslibFrontier.Foundations.FieldTheory.HilbertNullstellensatzAxGrothendieckAndArtinSchreier`),
   and `BrauerGroup R ≃* Multiplicative (ZMod 2)`.

## Main definitions

* `Cslib.Algebra.BrauerAndCentralSimple.IsDivisionRingProp`, `csaDegree`.
* `Cslib.Algebra.BrauerAndCentralSimple.brauerClass`, `instCommGroupBrauerGroup`.
* `Cslib.Algebra.BrauerAndCentralSimple.albertBiquatForm`.
* `Cslib.Algebra.BrauerAndCentralSimple.instFactNotSqNegOne`, `brauerGroupRealClosedMulEquiv`.

## Main results

* `Cslib.Algebra.BrauerAndCentralSimple.wedderburn_csa_structure`,
  `wedderburn_matrix_divAlg_unique`, `isSimpleRing_tensorProduct`, `isCentral_tensorProduct`,
  `isAzumaya_iff_isCentralSimple`, `csa_double_centralizer`, `csa_finrank_eq_sq`,
  `csa_exists_maximal_subfield_eq_degree`, `csa_divAlg_split_of_subfield`.
* `Cslib.Algebra.BrauerAndCentralSimple.brauerGroup_ops_and_eq_one_iff`.
* `Cslib.Algebra.BrauerAndCentralSimple.quaternionAlgebra_csa_and_norm_mul`,
  `quaternionAlgebra_char_two_comm`, `quaternionAlgebra_four_way_dichotomy`,
  `quaternionAlgebra_brauer_two_torsion_and_bilinear`, `hamiltonRatQuat_brauer_ne_one`,
  `albert_biquaternion_division_iff`.
* `Cslib.Algebra.BrauerAndCentralSimple.instSubsingletonBrauerGroupOfIsAlgClosed`,
  `instSubsingletonBrauerGroupOfFinite`, `frobenius_real_closed_div_alg_classification`,
  `brauerGroupRealClosedMulEquiv_apply`.

## References

* F. G. Frobenius, *Über lineare Substitutionen und bilineare Formen*, *J. Reine Angew. Math.* 84
  (1878) (locator not verified offline)
* J. H. M. Wedderburn, *A theorem on finite algebras*, *Trans. AMS* 6 (1905); *On hypercomplex
  numbers*, *Proc. LMS* 6 (1907) (locators not verified offline)
* R. Brauer, *Über Systeme hyperkomplexer Zahlen*, *Math. Z.* 30 (1929) (locator not verified
  offline)
* A. A. Albert, *Normal division algebras of degree four over an algebraic field*, *Trans. AMS* 34
  / *Bull. AMS* 38 (1932) (locators not verified offline)
* E. Noether, *Nichtkommutative Algebra*, *Math. Z.* 37 (1933) (locator not verified offline)
* G. Azumaya, *On maximally central algebras*, *Nagoya Math. J.* 2 (1951); N. Bourbaki, *Algèbre*,
  Ch. VIII (locators not verified offline)
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.BrauerAndCentralSimple

open scoped TensorProduct BigOperators Quaternion

universe u v w

/-! ### 1. Central simple algebras, Azumaya–Bourbaki tensor products, and double centralizer -/

/-- Pure-`Prop` characterization that a ring `A` is a division ring (nontrivial and every nonzero
element has a two-sided multiplicative inverse). -/
@[expose] def IsDivisionRingProp (A : Type v) [Ring A] : Prop :=
  Nontrivial A ∧ ∀ a : A, a ≠ 0 → IsUnit a

/-! #### Internal helpers for simple rings, central algebras, and matrix rings -/

/-- Construct `IsSimpleRing A` from two-sided ideal simplicity. -/
private theorem isSimpleRing_of_addSubgroup {A : Type v} [Ring A] [Nontrivial A]
    (h : ∀ I : Ideal A, I.IsTwoSided → I = ⊥ ∨ I = ⊤) : IsSimpleRing A :=
  isSimpleRing_iff_isTwoSided_imp.mpr ⟨inferInstance, h⟩

/-- Elementwise characterization of `Algebra.IsCentral K A`. -/
private theorem isCentral_iff_forall_comm {K : Type u} {A : Type v} [Field K] [Ring A]
    [Algebra K A] :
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
private theorem isCentral_of_algEquiv_poly {K : Type u} {A : Type v} {B : Type w}
    [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    [Algebra.IsCentral K A] (e : A ≃ₐ[K] B) : Algebra.IsCentral K B := by
  refine isCentral_iff_forall_comm.mpr fun z => ⟨fun hz => ?_, fun ⟨c, hc⟩ a =>
    hc ▸ Algebra.commutes c a⟩
  have hcomm : ∀ a : A, e.symm z * a = a * e.symm z := fun a => by
    apply e.injective
    simp only [map_mul, AlgEquiv.apply_symm_apply]
    exact hz (e a)
  obtain ⟨c, hc⟩ := (isCentral_iff_forall_comm.mp ‹Algebra.IsCentral K A› (e.symm z)).mp hcomm
  refine ⟨c, ?_⟩
  have := congrArg e hc
  simpa [AlgEquiv.commutes] using this

/-- Dimension of a matrix space `Matrix (Fin m) (Fin n) A` over a field `K`. -/
private theorem finrank_matrix_eq {K : Type u} {A : Type v} [Field K] [AddCommGroup A] [Module K A]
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
private theorem exists_dual_functional {K : Type u} {A : Type v} [Field K] [AddCommGroup A]
    [Module K A] [FiniteDimensional K A] (x : A) (hx : x ≠ 0) :
    ∃ α : A →ₗ[K] K, α x = 1 := by
  let bas := Module.finBasis K A
  have hex : ∃ i, bas.repr x i ≠ 0 := by
    by_contra hall; push Not at hall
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
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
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
  · exfalso; rw [hbot, Submodule.mem_bot] at hxI; exact hx hxI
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
      exact ⟨⟨i.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [f]; omega)⟩)
    (fun _ _ => rfl)

/-- Instance-free universe-`u` carrier isomorphic to `Fin d → K`, used to transport algebraic
structures into `Type u` without typeclass diamonds. -/
private structure SmallCarrier (K : Type u) (d : ℕ) : Type u where
  coords : Fin d → K

/-- Transferring a `DivisionRing` and `Algebra K` structure across a `K`-linear equivalence into
universe `u`. -/
private theorem transportDivAlg {K : Type u} {D₀ : Type v}
    [Field K] [DivisionRing D₀] [Algebra K D₀] [FiniteDimensional K D₀] :
    ∃ (D : Type u) (instD : DivisionRing D) (instAlg : Algebra K D),
      let _ : DivisionRing D := instD
      let _ : Algebra K D := instAlg
      Nonempty (D₀ ≃ₐ[K] D) := by
  let d := Module.finrank K D₀
  let b : Module.Basis (Fin d) K D₀ := Module.finBasis K D₀
  let e : D₀ ≃ₗ[K] (Fin d → K) := b.equivFun
  let D : Type u := SmallCarrier K d
  let eEq : D ≃ D₀ :=
    { toFun := fun x => e.symm x.coords
      invFun := fun y => ⟨e y⟩
      left_inv := fun x => by cases x; simp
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


/-- Every `A`-submodule of a finite direct sum `Fin m → S` of copies of a simple finite-dimensional
left `A`-module `S` admits an `A`-submodule complement. -/
private theorem submodule_complement_of_sum_simple {K : Type u} {A : Type v} {M : Type w}
    [Field K] [Ring A] [Algebra K A] [AddCommGroup M] [Module A M] [Module K M]
    [IsScalarTower K A M] [FiniteDimensional K M]
    (hgen : ∀ U : Submodule A M, U ≠ ⊤ →
      ∃ S : Submodule A M, S ≠ ⊥ ∧ (∀ L : Submodule A M, L ≤ S → L = ⊥ ∨ L = S) ∧ ¬ S ≤ U)
    (W : Submodule A M) : ∃ W' : Submodule A M, W ⊓ W' = ⊥ ∧ W ⊔ W' = ⊤ := by
  let _ := Classical.decPred fun k : ℕ =>
    ∃ U : Submodule A M, W ⊓ U = ⊥ ∧ Module.finrank K (U.restrictScalars K) = k
  have hbdd : ∀ k, (∃ U : Submodule A M, W ⊓ U = ⊥ ∧
      Module.finrank K (U.restrictScalars K) = k) → k ≤ Module.finrank K M := by
    rintro k ⟨U, _, rfl⟩; exact Submodule.finrank_le (U.restrictScalars K)
  -- Pick `U` disjoint from `W` maximizing `finrank K U`.
  have hex : ∃ U : Submodule A M, W ⊓ U = ⊥ ∧
      ∀ U' : Submodule A M, W ⊓ U' = ⊥ →
        Module.finrank K (U'.restrictScalars K) ≤ Module.finrank K (U.restrictScalars K) := by
    have hne : (Finset.filter (fun k => ∃ U : Submodule A M, W ⊓ U = ⊥ ∧
        Module.finrank K (U.restrictScalars K) = k)
        (Finset.range (Module.finrank K M + 1))).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
        ⟨⊥, inf_bot_eq W, by rw [Submodule.restrictScalars_bot, finrank_bot]⟩⟩⟩
    let kmax := (Finset.filter (fun k => ∃ U : Submodule A M, W ⊓ U = ⊥ ∧
        Module.finrank K (U.restrictScalars K) = k)
        (Finset.range (Module.finrank K M + 1))).max' hne
    have hmem := Finset.max'_mem _ hne
    obtain ⟨U, hWU, hUfin⟩ := (Finset.mem_filter.mp hmem).right
    refine ⟨U, hWU, fun U' hWU' => ?_⟩
    have hle : Module.finrank K (U'.restrictScalars K) ≤ kmax :=
      Finset.le_max' _ _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le _)), ⟨U', hWU', rfl⟩⟩)
    omega
  obtain ⟨U, hWU, hUmax⟩ := hex
  refine ⟨U, hWU, ?_⟩
  by_contra hne_top
  obtain ⟨S, hSne, hSsimp, hSnot⟩ := hgen (W ⊔ U) hne_top
  have hSdisj : (W ⊔ U) ⊓ S = ⊥ := by
    rcases hSsimp ((W ⊔ U) ⊓ S) inf_le_right with hbot | heq
    · exact hbot
    · exfalso; exact hSnot (heq ▸ inf_le_left)
  have hWU' : W ⊓ (U ⊔ S) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rcases hx with ⟨hxW, hxUS⟩
    rcases Submodule.mem_sup.mp hxUS with ⟨u, hu, s, hs, rfl⟩
    have hsWU : s ∈ W ⊔ U := by
      have : u + s - u ∈ W ⊔ U :=
        Submodule.sub_mem _ (Submodule.mem_sup_left hxW) (Submodule.mem_sup_right hu)
      simpa using this
    have hs0 : s = 0 := by
      have : s ∈ (W ⊔ U) ⊓ S := ⟨hsWU, hs⟩
      rwa [hSdisj, Submodule.mem_bot] at this
    subst hs0
    rw [add_zero] at hxW ⊢
    have : u ∈ W ⊓ U := ⟨hxW, hu⟩
    rwa [hWU, Submodule.mem_bot] at this
  have hU_lt : U < U ⊔ S := lt_of_le_of_ne le_sup_left fun heq => by
    apply hSnot
    exact le_trans (le_sup_right.trans heq.symm.le) le_sup_right
  have hfin_lt : Module.finrank K (U.restrictScalars K) <
      Module.finrank K ((U ⊔ S).restrictScalars K) :=
    Submodule.finrank_lt_finrank_of_lt hU_lt
  have hle := hUmax (U ⊔ S) hWU'
  omega

/-- **Wedderburn's structure theorem for central simple algebras (1907):** every finite-dimensional
central simple `K`-algebra `A` is `K`-algebra isomorphic to `Matrix (Fin n) (Fin n) D` for some
`n ≥ 1` and some universe-`u` finite-dimensional central division `K`-algebra `D`. -/
theorem wedderburn_csa_structure {K : Type u} {A : Type v} [Field K] [Ring A] [Algebra K A]
    [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A] :
    ∃ (D : Type u) (instD : DivisionRing D) (instAlg : Algebra K D) (n : ℕ),
      let _ : DivisionRing D := instD
      let _ : Algebra K D := instAlg
      1 ≤ n ∧ Algebra.IsCentral K D ∧ FiniteDimensional K D ∧
        Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) D) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨n, hn, D₀, instD₀, instAlg₀, hD₀fd, ⟨e₀⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A
  let _ : DivisionRing D₀ := instD₀
  let _ : Algebra K D₀ := instAlg₀
  have : FiniteDimensional K D₀ := hD₀fd
  obtain ⟨D, instD, instAlg, ⟨eD⟩⟩ := transportDivAlg (K := K) (D₀ := D₀)
  let _ : DivisionRing D := instD
  let _ : Algebra K D := instAlg
  have hDfd : FiniteDimensional K D := Module.Finite.equiv eD.toLinearEquiv
  let e : A ≃ₐ[K] Matrix (Fin n) (Fin n) D := e₀.trans eD.mapMatrix
  have hMcent : Algebra.IsCentral K (Matrix (Fin n) (Fin n) D) :=
    isCentral_of_algEquiv_poly e
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn.out
  have hDcent : Algebra.IsCentral K D := by
    let i0 : Fin n := ⟨0, hn1⟩
    refine ⟨fun z hz => ?_⟩
    have hsc : Matrix.scalar (Fin n) z ∈ Subalgebra.center K (Matrix (Fin n) (Fin n) D) := by
      rw [Matrix.subalgebraCenter_eq_scalarAlgHom_map]
      exact ⟨z, hz, rfl⟩
    have hbot : Matrix.scalar (Fin n) z ∈ (⊥ : Subalgebra K (Matrix (Fin n) (Fin n) D)) :=
      hMcent.out hsc
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hbot
    refine Algebra.mem_bot.mpr ⟨c, ?_⟩
    have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) D => M i0 i0) hc
    simpa [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply] using h0
  exact ⟨D, instD, instAlg, n, hn1, hDcent, hDfd, ⟨e⟩⟩

/-- Canonical `K`-algebra structure on the `M_m(D)`-endomorphism ring of the column space
`Fin m → D`. -/
@[implicit_reducible]
private def matrixColEndAlgebra (K : Type u) (D : Type v) (m : ℕ) [Field K] [Ring D]
    [Algebra K D] :
    let _ : Module (Matrix (Fin m) (Fin m) D) (Fin m → D) := Matrix.Module.matrixModule
    Algebra K (Module.End (Matrix (Fin m) (Fin m) D) (Fin m → D)) := by
  letI : Module (Matrix (Fin m) (Fin m) D) (Fin m → D) := Matrix.Module.matrixModule
  refine
    { smul := fun c f =>
        { toFun := fun v => c • f v
          map_add' := fun x y => by rw [map_add, smul_add]
          map_smul' := fun M x => by
            simp only [RingHom.id_apply, map_smul]
            ext r
            change c • (∑ k : Fin m, M r k * f x k) = ∑ k : Fin m, M r k * (c • f x k)
            simp only [Algebra.smul_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← mul_assoc (algebraMap K D c), Algebra.commutes c (M r k), mul_assoc] }
      algebraMap :=
        { toFun := fun c =>
            { toFun := fun v => c • v
              map_add' := fun x y => smul_add c x y
              map_smul' := fun M x => by
                simp only [RingHom.id_apply]
                ext r
                change c • (∑ k : Fin m, M r k * x k) = ∑ k : Fin m, M r k * (c • x k)
                simp only [Algebra.smul_def, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [← mul_assoc (algebraMap K D c), Algebra.commutes c (M r k), mul_assoc] }
          map_one' := LinearMap.ext fun v => one_smul K v
          map_mul' := fun c₁ c₂ => LinearMap.ext fun v => mul_smul c₁ c₂ v
          map_zero' := LinearMap.ext fun v => zero_smul K v
          map_add' := fun c₁ c₂ => LinearMap.ext fun v => add_smul c₁ c₂ v }
      commutes' := fun c f => by
        ext v r
        change c • f v r = f (c • v) r
        have hc : c • v = (algebraMap K (Matrix (Fin m) (Fin m) D) c) • v := by
          ext k
          change c • v k = ∑ j : Fin m, (algebraMap K (Matrix (Fin m) (Fin m) D) c) k j * v j
          rw [Matrix.algebraMap_eq_diagonal, Finset.sum_eq_single k]
          · simp [Algebra.smul_def]
          · intro j _ hj; simp [hj.symm]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hc, map_smul]
        change c • f v r = ∑ j : Fin m, (algebraMap K (Matrix (Fin m) (Fin m) D) c) r j * f v j
        rw [Matrix.algebraMap_eq_diagonal, Finset.sum_eq_single r]
        · simp [Algebra.smul_def]
        · intro j _ hj; simp [hj.symm]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      smul_def' := fun _ _ => by ext v; rfl }

/-- The column space `Fin m → D` is a simple left `Matrix (Fin m) (Fin m) D`-module, any simple
left module is isomorphic to it, and its endomorphism algebra is `Dᵐᵒᵖ`. -/
private theorem matrix_divAlg_col_module_props {K : Type u} {D : Type v}
    [Field K] [DivisionRing D] [Algebra K D]
    {m : ℕ} (hm : 1 ≤ m) :
    let R := Matrix (Fin m) (Fin m) D
    let V := Fin m → D
    let _ : Module R V := Matrix.Module.matrixModule
    let _ : Algebra K (Module.End R V) := matrixColEndAlgebra K D m
    (∀ L : Submodule R V, L = ⊥ ∨ L = ⊤) ∧
      Nonempty (Module.End R V ≃ₐ[K] Dᵐᵒᵖ) ∧
      ∀ (M : Type w) [AddCommGroup M] [Module R M],
        Nontrivial M → (∀ L : Submodule R M, L = ⊥ ∨ L = ⊤) → Nonempty (V ≃ₗ[R] M) := by
  let R := Matrix (Fin m) (Fin m) D
  let V := Fin m → D
  let : Module R V := Matrix.Module.matrixModule
  let : Algebra K (Module.End R V) := matrixColEndAlgebra K D m
  let i0 : Fin m := ⟨0, by omega⟩
  have hV_simp : ∀ L : Submodule R V, L = ⊥ ∨ L = ⊤ := by
    intro L
    by_cases h0 : ∀ v ∈ L, v = 0
    · left; ext v; exact ⟨h0 v, fun h => h ▸ L.zero_mem⟩
    · right
      push Not at h0
      obtain ⟨v, hvL, hv0⟩ := h0
      have hex : ∃ j : Fin m, v j ≠ 0 := by
        by_contra hall; push Not at hall; exact hv0 (funext hall)
      obtain ⟨j, hvj⟩ := hex
      ext w
      refine ⟨fun _ => Submodule.mem_top, fun _ => ?_⟩
      let M : R := Matrix.of fun r c => if c = j then w r * (v j)⁻¹ else 0
      have hMv : M • v = w := by
        ext r
        change (∑ c : Fin m, M r c * v c) = w r
        simp only [M, Matrix.of_apply]
        rw [Finset.sum_eq_single j]
        · simp [mul_assoc, inv_mul_cancel₀ hvj]
        · intro c _ hc; simp [hc]
        · intro hj'; exact absurd (Finset.mem_univ j) hj'
      exact hMv ▸ L.smul_mem M hvL
  have hEnd : Nonempty (Module.End R V ≃ₐ[K] Dᵐᵒᵖ) := by
    have hf_form : ∀ (f : Module.End R V) (v : V) (r : Fin m),
        f v r = v r * f (Pi.single i0 1) i0 := fun f v r => by
      let M : R := Matrix.of fun a b => if b = i0 then v a else 0
      have hM : M • (Pi.single i0 (1 : D) : V) = v := by
        ext a
        change (∑ b : Fin m, M a b * (Pi.single i0 (1 : D) : V) b) = v a
        simp only [M, Matrix.of_apply, Pi.single_apply]
        rw [Finset.sum_eq_single i0]
        · simp
        · intro b _ hb; simp [hb]
        · intro hi0'; exact absurd (Finset.mem_univ i0) hi0'
      have hfM := congrFun (map_smul f M (Pi.single i0 (1 : D) : V)) r
      rw [hM] at hfM
      rw [hfM]
      change (∑ b : Fin m, M r b * f (Pi.single i0 1) b) = _
      simp only [M, Matrix.of_apply]
      rw [Finset.sum_eq_single i0]
      · simp
      · intro b _ hb; simp [hb]
      · intro hi0'; exact absurd (Finset.mem_univ i0) hi0'
    let toOp : Module.End R V →ₐ[K] Dᵐᵒᵖ :=
      { toFun := fun f => MulOpposite.op (f (Pi.single i0 1) i0)
        map_one' := by simp
        map_mul' := fun f g => by
          change MulOpposite.op (f (g (Pi.single i0 1)) i0) =
            MulOpposite.op (f (Pi.single i0 1) i0) * MulOpposite.op (g (Pi.single i0 1) i0)
          rw [← MulOpposite.op_mul]
          congr 1
          exact hf_form f (g (Pi.single i0 1)) i0
        map_zero' := by change MulOpposite.op (0 : D) = 0; rfl
        map_add' := fun f g => by
          change MulOpposite.op (f (Pi.single i0 1) i0 + g (Pi.single i0 1) i0) = _
          exact MulOpposite.op_add _ _
        commutes' := fun c => by
          change MulOpposite.op (c • (Pi.single i0 (1 : D) : V) i0) =
            MulOpposite.op (algebraMap K D c)
          simp [Algebra.smul_def] }
    have hbij : Function.Bijective toOp := by
      constructor
      · intro f g h
        have h0 : f (Pi.single i0 1) i0 = g (Pi.single i0 1) i0 := MulOpposite.op_injective h
        ext v r; rw [hf_form f v r, hf_form g v r, h0]
      · intro d
        let f : Module.End R V :=
          { toFun := fun v r => v r * MulOpposite.unop d
            map_add' := fun x y => funext fun r => add_mul (x r) (y r) (MulOpposite.unop d)
            map_smul' := fun M x => by
              ext r
              change (∑ k : Fin m, M r k * x k) * MulOpposite.unop d =
                ∑ k : Fin m, M r k * (x k * MulOpposite.unop d)
              simp only [Finset.sum_mul, mul_assoc] }
        exact ⟨f, by simp [toOp, f]⟩
    exact ⟨AlgEquiv.ofBijective toOp hbij⟩
  refine ⟨hV_simp, hEnd, fun M _ _ hMnt hMsimp => ?_⟩
  obtain ⟨x, hx0⟩ := exists_ne (0 : M)
  have hex_j : ∃ j : Fin m, (Matrix.single j j (1 : D) : R) • x ≠ 0 := by
    by_contra hall; push Not at hall
    apply hx0
    have h1 : (1 : R) = ∑ j : Fin m, Matrix.single j j (1 : D) := by
      ext a b
      change (1 : Matrix (Fin m) (Fin m) D) a b = (∑ j : Fin m, Matrix.single j j (1 : D)) a b
      simp only [Matrix.one_apply, Matrix.sum_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single a]
      · by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      · intro j _ hj; simp [hj]
      · intro ha'; exact absurd (Finset.mem_univ a) ha'
    have hx1 : x = (1 : R) • x := (one_smul R x).symm
    rw [hx1, h1, Finset.sum_smul]
    exact Finset.sum_eq_zero fun j _ => hall j
  obtain ⟨j, hj⟩ := hex_j
  let ψ : V →ₗ[R] M :=
    { toFun := fun v => (Matrix.of fun r c => if c = j then v r else 0 : R) • x
      map_add' := fun v w => by
        rw [← add_smul]; congr 1; ext r c
        change (if c = j then v r + w r else 0) =
          (if c = j then v r else 0) + (if c = j then w r else 0)
        split_ifs <;> simp
      map_smul' := fun A v => by
        simp only [RingHom.id_apply, ← mul_smul]; congr 1
        ext r c
        change (if c = j then ∑ k : Fin m, A r k * v k else 0) =
          ∑ k : Fin m, A r k * (if c = j then v k else 0)
        by_cases hcj : c = j
        · simp only [hcj, ↓reduceIte]
        · simp only [hcj, ↓reduceIte, mul_zero, Finset.sum_const_zero] }
  have hψ_ne : ψ ≠ 0 := fun h0 => hj (by
    have := congrArg (fun φ : V →ₗ[R] M => φ (Pi.single j 1)) h0
    simp only [LinearMap.zero_apply, ψ, LinearMap.coe_mk, AddHom.coe_mk] at this
    have heq : (Matrix.of fun r c => if c = j then (Pi.single j (1 : D) : V) r else 0) =
        Matrix.single j j (1 : D) := by
      ext r c; simp only [Matrix.of_apply, Matrix.single_apply, Pi.single_apply]
      by_cases hr : r = j <;> by_cases hc : c = j <;> simp [hr, hc, Ne.symm]
    rwa [heq] at this)
  have hker : LinearMap.ker ψ = ⊥ := by
    rcases hV_simp (LinearMap.ker ψ) with hbot | htop
    · exact hbot
    · exfalso; apply hψ_ne; ext v
      have hv : v ∈ LinearMap.ker ψ := htop ▸ Submodule.mem_top
      exact hv
  have hran : LinearMap.range ψ = ⊤ := by
    rcases hMsimp (LinearMap.range ψ) with hbot | htop
    · exfalso; apply hψ_ne; ext v
      have hv : ψ v ∈ LinearMap.range ψ := ⟨v, rfl⟩
      rw [hbot, Submodule.mem_bot] at hv; exact hv
    · exact htop
  exact ⟨LinearEquiv.ofBijective ψ ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hran⟩⟩

/-- **Wedderburn uniqueness:** if `M_m(D₁) ≃ₐ[K] M_n(D₂)` for finite-dimensional division
`K`-algebras `D₁, D₂` and `m, n ≥ 1`, then `m = n` and `D₁ ≃ₐ[K] D₂`. -/
theorem wedderburn_matrix_divAlg_unique {K : Type u} {D₁ : Type v} {D₂ : Type w} [Field K]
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
  let : Algebra K (Module.End R₁ V₁) := matrixColEndAlgebra K D₁ m
  let : Algebra K (Module.End R₂ V₂) := matrixColEndAlgebra K D₂ n
  obtain ⟨hV1_simp, ⟨eEnd1⟩, hV1_uniq⟩ :=
    matrix_divAlg_col_module_props.{u, v, w} (K := K) (D := D₁) hm
  obtain ⟨hV2_simp, ⟨eEnd2⟩, _⟩ :=
    matrix_divAlg_col_module_props.{u, w, w} (K := K) (D := D₂) hn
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
          have : φ.symm r • x ∈ L := L.smul_mem (φ.symm r) hx
          change φ (φ.symm r) • x ∈ L at this
          simpa using this }
    rcases hV2_simp L₂ with hbot | htop
    · left; ext x; exact SetLike.ext_iff.mp hbot x
    · right; ext x; exact SetLike.ext_iff.mp htop x
  obtain ⟨eV⟩ := hV1_uniq V₂ hV2_nt hV2_pull_simp
  -- Transport `K`-linearly: `eV` is automatically `K`-linear since `c • v = algebraMap K R₁ c • v`.
  have hsmulK1 : ∀ (c : K) (v : V₁), c • v = (algebraMap K R₁ c) • v := fun c v => by
    ext i
    change c • v i = ∑ j : Fin m, (algebraMap K R₁ c) i j * v j
    rw [Matrix.algebraMap_eq_diagonal, Finset.sum_eq_single i]
    · simp [Algebra.smul_def]
    · intro j _ hj; simp [hj.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsmulK2 : ∀ (c : K) (v : V₂), c • v = (algebraMap K R₁ c) • v := fun c v => by
    ext i
    change c • v i = ∑ j : Fin n, (φ (algebraMap K R₁ c)) i j * v j
    rw [AlgEquiv.commutes, Matrix.algebraMap_eq_diagonal, Finset.sum_eq_single i]
    · simp [Algebra.smul_def]
    · intro j _ hj; simp [hj.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let eVK : V₁ ≃ₗ[K] V₂ :=
    { toFun := eV
      invFun := eV.symm
      left_inv := eV.left_inv
      right_inv := eV.right_inv
      map_add' := fun x y => map_add eV x y
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, hsmulK1, hsmulK2, map_smul] }
  -- Induce `D₁ᵐᵒᵖ ≃ₐ[K] D₂ᵐᵒᵖ`, hence `D₁ ≃ₐ[K] D₂`.
  let eEnd12 : Module.End R₁ V₁ ≃ₐ[K] Module.End R₂ V₂ :=
    { toFun := fun f =>
        { toFun := fun y => eV (f (eV.symm y))
          map_add' := fun x y => by simp
          map_smul' := fun r x => by
            simp only [RingHom.id_apply]
            have h1 : r • x = (φ.symm r) • x := by
              change r • x = (φ (φ.symm r)) • x; simp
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
      left_inv := fun f => by ext x; simp
      right_inv := fun g => by ext y; simp
      map_mul' := fun f g => by ext y; simp
      map_add' := fun f g => by ext y; simp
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


/-- **Azumaya–Bourbaki tensor simplicity theorem:** tensoring a finite-dimensional central simple
`K`-algebra `A` with any finite-dimensional simple `K`-algebra `B` yields a simple ring (valid in
all characteristics, proved by minimal-length central-commutator reduction). -/
theorem isSimpleRing_tensorProduct {K : Type u} {A : Type v} {B : Type w} [Field K]
    [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A]
    [IsSimpleRing B] [FiniteDimensional K B] :
    IsSimpleRing (TensorProduct K A B) := by
  have hnt : Nontrivial (TensorProduct K A B) := by
    obtain ⟨α, hα⟩ := exists_dual_functional (K := K) (1 : A) one_ne_zero
    obtain ⟨β, hβ⟩ := exists_dual_functional (K := K) (1 : B) one_ne_zero
    let φ : TensorProduct K A B →ₗ[K] K :=
      TensorProduct.lift ((LinearMap.mul K K).compl₂ β |>.comp α)
    refine ⟨⟨0, 1, fun h => (one_ne_zero (α := K)) ?_⟩⟩
    have h1 : φ 0 = φ 1 := congrArg φ h
    simp only [map_zero, Algebra.TensorProduct.one_def, φ, TensorProduct.lift.tmul,
      LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.mul_apply', hα, hβ, mul_one] at h1
    exact h1.symm
  refine isSimpleRing_of_addSubgroup fun I hI => ?_
  by_cases hI0 : ∀ x ∈ I, x = 0
  · left; ext x; exact ⟨hI0 x, fun h => h ▸ I.zero_mem⟩
  · right
    push Not at hI0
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
      have hd : 1 ≤ d := Module.finrank_pos (R := K) (M := B)
      refine ⟨d, hd, a, bas, bas.linearIndependent, ?_, ?_⟩
      · rwa [ha]
      · rwa [ha]
    let k := Nat.find hex_len
    obtain ⟨hk1, a, b, hb_ind, hsum_ne, hsum_mem⟩ := Nat.find_spec hex_len
    let i0 : Fin k := ⟨0, by omega⟩
    have ha0_ne : a i0 ≠ 0 := by
      intro ha0
      obtain ⟨k', hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hk'_pos : 1 ≤ k' := by
        by_contra h0
        have hk'0 : k' = 0 := by omega
        have hk1_eq : k = 1 := by omega
        apply hsum_ne
        rw [Finset.sum_eq_single i0]
        · rw [ha0, TensorProduct.zero_tmul]
        · intro j _ hj; exfalso; apply hj; ext; omega
        · intro hi0'; exact absurd (Finset.mem_univ i0) hi0'
      let f : Fin k' → Fin k := fun j => ⟨j.val + 1, by omega⟩
      have hf_inj : Function.Injective f := fun j₁ j₂ h =>
        Fin.ext (Nat.succ.inj (congrArg Fin.val h))
      have hsum_eq : (∑ j : Fin k', a (f j) ⊗ₜ[K] b (f j)) = ∑ i : Fin k, a i ⊗ₜ[K] b i := by
        have hstep : (∑ i : Fin k, a i ⊗ₜ[K] b i) =
            a i0 ⊗ₜ[K] b i0 + ∑ i ∈ Finset.univ.erase i0, a i ⊗ₜ[K] b i :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
        rw [hstep, ha0, TensorProduct.zero_tmul, zero_add]
        exact (sum_fin_erase_zero hk_eq (fun i => a i ⊗ₜ[K] b i)).symm
      have hlt := Nat.find_min hex_len (by omega : k' < k)
      exact hlt ⟨hk'_pos, fun j => a (f j), fun j => b (f j), hb_ind.comp f hf_inj,
        hsum_eq.symm ▸ hsum_ne, hsum_eq.symm ▸ hsum_mem⟩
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
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [a', TensorProduct.sum_tmul]
      rw [hy_eq]
      exact I.sum_mem fun r _ => hI.mul_mem_of_left _ (I.mul_mem_left _ hsum_mem)
    have ha'_cent : ∀ i : Fin k, ∃ c : K, algebraMap K A c = a' i := by
      have hcomm : ∀ (x : A) (i : Fin k), x * a' i - a' i * x = 0 := by
        intro x
        let z : TensorProduct K A B := (x ⊗ₜ[K] (1 : B)) * y - y * (x ⊗ₜ[K] (1 : B))
        have hz_mem : z ∈ I := I.sub_mem (I.mul_mem_left _ hy_mem) (hI.mul_mem_of_left _ hy_mem)
        have hz_eq : z = ∑ i : Fin k, (x * a' i - a' i * x) ⊗ₜ[K] b i := by
          dsimp only [z, y]
          simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, one_mul, ← Finset.sum_sub_distrib, ← TensorProduct.sub_tmul]
        have hz0 : z = 0 := by
          obtain ⟨k', hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have hi0_term : x * a' i0 - a' i0 * x = 0 := by rw [ha'0, mul_one, one_mul, sub_self]
          let f : Fin k' → Fin k := fun j => ⟨j.val + 1, by omega⟩
          have hf_inj : Function.Injective f := fun j₁ j₂ h =>
            Fin.ext (Nat.succ.inj (congrArg Fin.val h))
          have hz_short : z = ∑ j : Fin k',
              (x * a' (f j) - a' (f j) * x) ⊗ₜ[K] b (f j) := by
            have hstep : z = (x * a' i0 - a' i0 * x) ⊗ₜ[K] b i0 +
                ∑ i ∈ Finset.univ.erase i0, (x * a' i - a' i * x) ⊗ₜ[K] b i := by
              rw [hz_eq]; exact (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
            rw [hstep, hi0_term, TensorProduct.zero_tmul, zero_add]
            exact sum_fin_erase_zero hk_eq (fun i => (x * a' i - a' i * x) ⊗ₜ[K] b i)
          by_cases hk'0 : k' = 0
          · subst hk'0; rw [hz_short]; simp
          · by_contra hzne
            have hlt := Nat.find_min hex_len (by omega : k' < k)
            exact hlt ⟨by omega, fun j => x * a' (f j) - a' (f j) * x,
              fun j => b (f j), hb_ind.comp f hf_inj,
              hz_short ▸ hzne, hz_short ▸ hz_mem⟩
        intro i
        by_contra hne
        obtain ⟨α, hα⟩ := exists_dual_functional (K := K) (x * a' i - a' i * x) hne
        let ψ : TensorProduct K A B →ₗ[K] B :=
          TensorProduct.lift (LinearMap.lsmul K B |>.comp α)
        have hψ0 : ψ z = 0 := by rw [hz0, map_zero]
        rw [hz_eq, map_sum] at hψ0
        have hlin : (∑ j : Fin k, α (x * a' j - a' j * x) • b j) = 0 := by
          simp only [ψ, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.lsmul_apply] at hψ0
          exact hψ0
        have hcoeff0 := Fintype.linearIndependent_iff.mp hb_ind
          (fun j => α (x * a' j - a' j * x)) hlin i
        rw [hα] at hcoeff0
        exact one_ne_zero hcoeff0
      intro i
      exact (isCentral_iff_forall_comm.mp ‹Algebra.IsCentral K A› (a' i)).mp
        fun x => (sub_eq_zero.mp (hcomm x i)).symm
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
      have := Fintype.linearIndependent_iff.mp hb_ind c hb0 i0
      rw [hc0] at this
      exact one_ne_zero this
    obtain ⟨p, uB, vB, huvB⟩ := exists_twoSided_sum_eq_one hb'_ne
    have h1_mem : (1 : TensorProduct K A B) ∈ I := by
      have h1_eq : (1 : TensorProduct K A B) =
          ∑ r : Fin p, ((1 : A) ⊗ₜ[K] uB r) * y * ((1 : A) ⊗ₜ[K] vB r) := by
        simp only [hy_pure, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          ← TensorProduct.tmul_sum, huvB, Algebra.TensorProduct.one_def]
      rw [h1_eq]
      exact I.sum_mem fun r _ => hI.mul_mem_of_left _ (I.mul_mem_left _ hy_mem)
    exact Ideal.eq_top_of_isUnit_mem I h1_mem isUnit_one

/-- **Closure of central algebras under `⊗_K`:** the tensor product of a finite-dimensional
nontrivial central `K`-algebra with any finite-dimensional central `K`-algebra is central over
`K`. -/
theorem isCentral_tensorProduct {K : Type u} {A : Type v} {B : Type w} [Field K]
    [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    [Nontrivial A] [Algebra.IsCentral K A] [FiniteDimensional K A]
    [Algebra.IsCentral K B] [FiniteDimensional K B] :
    Algebra.IsCentral K (TensorProduct K A B) := by
  refine isCentral_iff_forall_comm.mpr fun z => ⟨fun hz => ?_, fun ⟨c, hc⟩ x =>
    hc ▸ Algebra.commutes c x⟩
  let basB := Module.finBasis K B
  obtain ⟨a, hz_eq⟩ := TensorProduct.eq_repr_basis_right basB z
  rw [Finsupp.sum_fintype a (fun i m => m ⊗ₜ[K] basB i)
    (fun _ => TensorProduct.zero_tmul _ _)] at hz_eq
  have ha_cent : ∀ j, ∃ c : K, algebraMap K A c = a j := by
    intro j
    apply (isCentral_iff_forall_comm.mp ‹Algebra.IsCentral K A› (a j)).mp
    intro x
    have hcomm := hz (x ⊗ₜ[K] (1 : B))
    have hsub : z * (x ⊗ₜ[K] (1 : B)) - (x ⊗ₜ[K] (1 : B)) * z = 0 := sub_eq_zero.mpr hcomm
    rw [← hz_eq] at hsub
    simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, ← Finset.sum_sub_distrib, ← TensorProduct.sub_tmul] at hsub
    by_contra hne
    obtain ⟨α, hα⟩ := exists_dual_functional (K := K) (a j * x - x * a j) (sub_ne_zero.mpr hne)
    let ψ : TensorProduct K A B →ₗ[K] B :=
      TensorProduct.lift (LinearMap.lsmul K B |>.comp α)
    have hψ0 := congrArg ψ hsub
    simp only [map_sum, map_zero, ψ, TensorProduct.lift.tmul, LinearMap.comp_apply,
      LinearMap.lsmul_apply] at hψ0
    have h0 := Fintype.linearIndependent_iff.mp basB.linearIndependent
      (fun i => α (a i * x - x * a i)) hψ0 j
    rw [hα] at h0
    exact one_ne_zero h0
  choose c hc using ha_cent
  let b₀ : B := ∑ j, c j • basB j
  have hz_pure : z = (1 : A) ⊗ₜ[K] b₀ := by
    rw [← hz_eq, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hc j, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hb₀_cent : ∀ y : B, b₀ * y = y * b₀ := by
    intro y
    have hcomm := hz ((1 : A) ⊗ₜ[K] y)
    rw [hz_pure, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul] at hcomm
    obtain ⟨α, hα⟩ := exists_dual_functional (K := K) (1 : A) one_ne_zero
    let ψ : TensorProduct K A B →ₗ[K] B :=
      TensorProduct.lift (LinearMap.lsmul K B |>.comp α)
    have := congrArg ψ hcomm
    simpa [ψ, hα] using this
  obtain ⟨k, hk⟩ := (isCentral_iff_forall_comm.mp ‹Algebra.IsCentral K B› b₀).mp hb₀_cent
  refine ⟨k, ?_⟩
  rw [hz_pure, ← hk, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    Algebra.TensorProduct.one_def, TensorProduct.tmul_smul]

/-- **Azumaya–CSA Equivalence over a Field:** a `K`-algebra `A` over a field `K` is an Azumaya
algebra (`IsAzumaya K A`, i.e. finitely generated faithful with canonical enveloping isomorphism
`AlgHom.mulLeftRight K A : A ⊗_K Aᵐᵒᵖ ≃ₐ[K] Module.End K A`) if and only if `A` is a
finite-dimensional central simple `K`-algebra. -/
theorem isAzumaya_iff_isCentralSimple {K : Type u} {A : Type v} [Field K] [Ring A] [Algebra K A] :
    IsAzumaya K A ↔ IsSimpleRing A ∧ Algebra.IsCentral K A ∧ FiniteDimensional K A := by
  constructor
  · intro hAz
    have hfd : FiniteDimensional K A := hAz.toFinite
    have hcent : Algebra.IsCentral K A := Algebra.IsCentral.instIsAzumaya
    have hnt : Nontrivial A := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have h01 : (0 : K) = 1 :=
        FaithfulSMul.algebraMap_injective K A (Subsingleton.elim _ _)
      exact zero_ne_one h01
    have hsimp : IsSimpleRing A := by
      refine isSimpleRing_of_addSubgroup fun I hI => ?_
      by_cases hI0 : ∀ x ∈ I, x = 0
      · left; ext x; exact ⟨hI0 x, fun h => h ▸ I.zero_mem⟩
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
      ⟨⟨0, 1, fun h => (zero_ne_one (α := A)) (by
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

/-- Every finite-dimensional left module over a matrix ring `M_r(Δ)` (`r ≥ 1`, `Δ` f.d. division
`K`-algebra) decomposes as a finite direct sum `Fin s → (Fin r → Δ)` of copies of the unique
simple column module `V = Fin r → Δ`. -/
private theorem finDim_module_equiv_pi_simple {K : Type u} {Δ : Type v} {M : Type w}
    [Field K] [DivisionRing Δ] [Algebra K Δ]
    {r : ℕ} (hr : 1 ≤ r)
    [AddCommGroup M] [Module (Matrix (Fin r) (Fin r) Δ) M] [Module K M]
    [IsScalarTower K (Matrix (Fin r) (Fin r) Δ) M] [FiniteDimensional K M] :
    let R := Matrix (Fin r) (Fin r) Δ
    let V := Fin r → Δ
    let _ : Module R V := Matrix.Module.matrixModule
    ∃ s : ℕ, Nonempty (M ≃ₗ[R] (Fin s → V)) := by
  let R := Matrix (Fin r) (Fin r) Δ
  let V := Fin r → Δ
  let : Module R V := Matrix.Module.matrixModule
  let : Algebra K (Module.End R V) := matrixColEndAlgebra K Δ r
  obtain ⟨hV_simp, _, hV_uniq⟩ := matrix_divAlg_col_module_props (K := K) (D := Δ) hr
  -- First show every proper `R`-submodule `U < ⊤` admits a simple submodule not in `U`.
  have hgen_any : ∀ {N : Type w} [AddCommGroup N] [Module R N] [Module K N] [IsScalarTower K R N]
      [FiniteDimensional K N] (U : Submodule R N), U ≠ ⊤ →
      ∃ S : Submodule R N, S ≠ ⊥ ∧ (∀ L : Submodule R N, L ≤ S → L = ⊥ ∨ L = S) ∧ ¬ S ≤ U := by
    intro N _ _ _ _ _ U hU
    let e_col (j : Fin r) : V →ₗ[R] R :=
      { toFun := fun v => Matrix.of fun a b => if b = j then v a else 0
        map_add' := fun v w => by
          ext a b
          change (if b = j then v a + w a else 0) =
            (if b = j then v a else 0) + (if b = j then w a else 0)
          split_ifs <;> simp
        map_smul' := fun A v => by
          ext a b
          change (if b = j then ∑ k : Fin r, A a k * v k else 0) =
            ∑ k : Fin r, A a k * (if b = j then v k else 0)
          by_cases hbj : b = j
          · simp only [hbj, ↓reduceIte]
          · simp only [hbj, ↓reduceIte, mul_zero, Finset.sum_const_zero] }
    have hex_not : ∃ x : N, x ∉ U := by
      by_contra hall; push Not at hall; exact hU (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨x, hxU⟩ := hex_not
    have hex_j : ∃ j : Fin r, ∃ v : V, (e_col j v) • x ∉ U := by
      by_contra hall; push Not at hall
      apply hxU
      have h1 : (1 : R) = ∑ j : Fin r, e_col j (Pi.single j 1) := by
        ext a b
        change (1 : Matrix (Fin r) (Fin r) Δ) a b =
          (∑ j : Fin r, (e_col j (Pi.single j 1) : Matrix (Fin r) (Fin r) Δ)) a b
        rw [Matrix.one_apply, Matrix.sum_apply, Finset.sum_eq_single b]
        · change (if a = b then 1 else 0) = (if b = b then (Pi.single b (1 : Δ) : V) a else 0)
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab]
        · intro j _ hj
          change (if b = j then (Pi.single j (1 : Δ) : V) a else 0) = 0
          simp [hj.symm]
        · intro hb'; exact absurd (Finset.mem_univ b) hb'
      have hx1 : x = (1 : R) • x := (one_smul R x).symm
      rw [hx1, h1, Finset.sum_smul]
      exact U.sum_mem fun j _ => hall j (Pi.single j 1)
    obtain ⟨j, v₀, hv₀⟩ := hex_j
    let φ : V →ₗ[R] N :=
      { toFun := fun v => (e_col j v) • x
        map_add' := fun v w => by rw [map_add, add_smul]
        map_smul' := fun A v => by
          change (e_col j (A • v)) • x = A • ((e_col j v) • x)
          rw [map_smul, smul_eq_mul, mul_smul] }
    let S : Submodule R N := LinearMap.range φ
    have hSne : S ≠ ⊥ := fun hbot => by
      have hmem : φ v₀ ∈ S := ⟨v₀, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      change (e_col j v₀) • x = 0 at hmem
      exact hv₀ (hmem.symm ▸ U.zero_mem)
    have hSsimp : ∀ L : Submodule R N, L ≤ S → L = ⊥ ∨ L = S := by
      intro L hLS
      rcases hV_simp (L.comap φ) with hbot | htop
      · left; ext y; simp only [Submodule.mem_bot]
        refine ⟨fun hy => ?_, fun h => h ▸ L.zero_mem⟩
        obtain ⟨v, rfl⟩ := hLS hy
        have hv : v ∈ L.comap φ := hy
        rw [hbot, Submodule.mem_bot] at hv
        simp [hv]
      · right; apply le_antisymm hLS
        rintro _ ⟨v, rfl⟩
        have hv : v ∈ L.comap φ := htop ▸ Submodule.mem_top
        exact hv
    exact ⟨S, hSne, hSsimp, fun hSU => hv₀ (hSU ⟨v₀, rfl⟩)⟩
  -- Strong induction on `Module.finrank K M`.
  suffices hind : ∀ d : ℕ, ∀ (N : Type w) [AddCommGroup N] [Module R N] [Module K N]
      [IsScalarTower K R N] [FiniteDimensional K N],
      Module.finrank K N = d → ∃ s : ℕ, Nonempty (N ≃ₗ[R] (Fin s → V)) from
    hind (Module.finrank K M) M rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro N _ _ _ _ _ hfin
    by_cases hN0 : d = 0
    · subst hN0
      have : Subsingleton N := by
        by_contra hns
        rw [not_subsingleton_iff_nontrivial] at hns
        have := Module.finrank_pos (R := K) (M := N)
        omega
      exact ⟨0, ⟨{ toFun := fun _ => Fin.elim0
                   invFun := fun _ => 0
                   left_inv := fun _ => Subsingleton.elim _ _
                   right_inv := fun f => funext fun i => i.elim0
                   map_add' := fun _ _ => funext fun i => i.elim0
                   map_smul' := fun _ _ => funext fun i => i.elim0 }⟩⟩
    · have htop_ne : (⊥ : Submodule R N) ≠ ⊤ := fun hbot => by
        have h0 : Module.finrank K N = 0 := by
          have htop : (⊤ : Submodule R N).restrictScalars K = (⊤ : Submodule K N) := rfl
          have hbotK : (⊥ : Submodule R N).restrictScalars K = (⊥ : Submodule K N) := rfl
          rw [← finrank_top (R := K) (M := N), ← htop, ← hbot, hbotK, finrank_bot]
        omega
      obtain ⟨S, hSne, hSsimp, _⟩ := hgen_any (N := N) ⊥ htop_ne
      obtain ⟨W, hSW, hSsup⟩ := submodule_complement_of_sum_simple (K := K) (A := R) hgen_any S
      have hSnt : Nontrivial S := by
        by_contra hsub
        rw [not_nontrivial_iff_subsingleton] at hsub
        apply hSne; ext x; simp only [Submodule.mem_bot]
        exact ⟨fun hx => congrArg Subtype.val (@Subsingleton.elim S hsub ⟨x, hx⟩ 0),
          fun h => h ▸ S.zero_mem⟩
      have hS_sub_simp : ∀ L : Submodule R S, L = ⊥ ∨ L = ⊤ := fun L => by
        rcases hSsimp (L.map S.subtype) (by rintro _ ⟨x, _, rfl⟩; exact x.property) with hbot | htop
        · left; ext x; simp only [Submodule.mem_bot]
          refine ⟨fun hx => ?_, fun h => h ▸ L.zero_mem⟩
          have : (x : N) ∈ L.map S.subtype := ⟨x, hx, rfl⟩
          rw [hbot, Submodule.mem_bot] at this; exact Subtype.ext this
        · right; ext x; simp only [Submodule.mem_top, iff_true]
          have hx : (x : N) ∈ L.map S.subtype := by rw [htop]; exact x.property
          rcases hx with ⟨y, hy, hyx⟩
          have hy' : y = x := Subtype.ext hyx
          exact hy' ▸ hy
      obtain ⟨eS⟩ := hV_uniq S hSnt hS_sub_simp
      have hSW_equiv : N ≃ₗ[R] (S × W) :=
        (LinearEquiv.ofBijective (S.subtype.coprod W.subtype)
          ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h => by
            simp only [LinearMap.coprod_apply, Submodule.subtype_apply] at h
            have hdiff : x₁.val - x₂.val = y₂.val - y₁.val :=
              sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm y₂.val]; exact h)
            have hmem : x₁.val - x₂.val ∈ S ⊓ W :=
              ⟨S.sub_mem x₁.property x₂.property, hdiff ▸ W.sub_mem y₂.property y₁.property⟩
            rw [hSW, Submodule.mem_bot] at hmem
            exact Prod.ext (Subtype.ext (sub_eq_zero.mp hmem))
              (Subtype.ext (sub_eq_zero.mp (hdiff ▸ hmem)).symm),
           fun z => by
            rcases Submodule.mem_sup.mp (hSsup ▸ Submodule.mem_top : z ∈ S ⊔ W) with
              ⟨x, hx, y, hy, rfl⟩
            exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩⟩).symm
      have hSntK : Nontrivial (S.restrictScalars K) := hSnt
      have hSpos : 1 ≤ Module.finrank K (S.restrictScalars K) :=
        Module.finrank_pos (R := K) (M := S.restrictScalars K)
      have hfin_add : Module.finrank K (S.restrictScalars K) +
          Module.finrank K (W.restrictScalars K) = d := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq
          (S.restrictScalars K) (W.restrictScalars K)
        have hsupK : S.restrictScalars K ⊔ W.restrictScalars K = ⊤ := by
          ext x; simp only [Submodule.mem_top, iff_true]
          rcases Submodule.mem_sup.mp (hSsup ▸ Submodule.mem_top : x ∈ S ⊔ W) with
            ⟨a, ha, b, hb, rfl⟩
          exact Submodule.mem_sup.mpr ⟨a, ha, b, hb, rfl⟩
        have hinfK : S.restrictScalars K ⊓ W.restrictScalars K = ⊥ := by
          ext x; simp only [Submodule.mem_bot]
          exact ⟨fun ⟨ha, hb⟩ => by
            have : x ∈ S ⊓ W := ⟨ha, hb⟩; rwa [hSW, Submodule.mem_bot] at this,
            fun h => h ▸ ⟨S.zero_mem, W.zero_mem⟩⟩
        rw [hsupK, hinfK, finrank_top, finrank_bot, add_zero, hfin] at h1
        exact h1.symm
      let instWK : Module K W := (W.restrictScalars K).module
      have : IsScalarTower K R W :=
        { smul_assoc := fun c r x => Subtype.ext (smul_assoc c r x.val) }
      have hWfd : @FiniteDimensional K W _ _ instWK :=
        inferInstanceAs (FiniteDimensional K (W.restrictScalars K))
      obtain ⟨s, ⟨eW⟩⟩ := @ih (Module.finrank K (W.restrictScalars K)) (by omega) W _ _ instWK
        ‹IsScalarTower K R W› hWfd rfl
      -- Assemble `N ≃ₗ[R] S × W ≃ₗ[R] V × (Fin s → V) ≃ₗ[R] (Fin (s + 1) → V)`.
      let eCons : (V × (Fin s → V)) ≃ₗ[R] (Fin (s + 1) → V) :=
        { toFun := fun p => Fin.cons p.fst p.snd
          invFun := fun f => (f 0, fun i => f i.succ)
          left_inv := fun ⟨v, f⟩ => by ext <;> simp
          right_inv := fun f => by ext i; refine Fin.cases ?_ ?_ i <;> simp
          map_add' := fun p q => by ext i; refine Fin.cases ?_ ?_ i <;> simp
          map_smul' := fun a p => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
      refine ⟨s + 1, ⟨(hSW_equiv.trans (eS.symm.prodCongr eW)).trans eCons⟩⟩

/-- **Noether–Brauer–Artin Double Centralizer Theorem (1927–1933):** for every simple
`K`-subalgebra `B` of a central simple `K`-algebra `A`, its centralizer `C_A(B)` is simple,
`finrank K B * finrank K C_A(B) = finrank K A`, and `C_A(C_A(B)) = B`. -/
theorem csa_double_centralizer {K : Type u} {A : Type v} [Field K] [Ring A] [Algebra K A]
    [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A]
    (B : Subalgebra K A) [IsSimpleRing B] :
    IsSimpleRing (Subalgebra.centralizer K (B : Set A)) ∧
      Module.finrank K B * Module.finrank K (Subalgebra.centralizer K (B : Set A)) =
        Module.finrank K A ∧
      Subalgebra.centralizer K ((Subalgebra.centralizer K (B : Set A) : Subalgebra K A) : Set A) =
        B := by
  -- First prove the simplicity and dimension formula for any simple subalgebra `B'`.
  have hhalf : ∀ (B' : Subalgebra K A), IsSimpleRing B' →
      IsSimpleRing (Subalgebra.centralizer K (B' : Set A)) ∧
        Module.finrank K B' * Module.finrank K (Subalgebra.centralizer K (B' : Set A)) =
          Module.finrank K A := by
    intro B' hB'
    let C := Subalgebra.centralizer K (B' : Set A)
    let R := TensorProduct K B' Aᵐᵒᵖ
    have : IsSimpleRing (TensorProduct K Aᵐᵒᵖ B') := isSimpleRing_tensorProduct
    have hR_simp : IsSimpleRing R :=
      IsSimpleRing.of_ringEquiv (Algebra.TensorProduct.comm K Aᵐᵒᵖ B').toRingEquiv inferInstance
    -- Action of `R = B' ⊗_K Aᵐᵒᵖ` on `A` via `(b ⊗ₜ op a) • x = b * x * a`.
    let actHom : R →ₐ[K] Module.End K A :=
      (AlgHom.mulLeftRight K A).comp
        (Algebra.TensorProduct.map B'.val (AlgHom.id K Aᵐᵒᵖ))
    let instModRA : Module R A := Module.compHom A actHom.toRingHom
    have instTowerKRA : IsScalarTower K R A :=
      { smul_assoc := fun c r x => by
          change (actHom (c • r)) x = c • (actHom r x)
          rw [map_smul]; rfl }
    -- `C ≃ₐ[K] Module.End R A` via `c ↦ (x ↦ c * x)`.
    let : Algebra K (Module.End R A) :=
      { smul := fun c f =>
          { toFun := fun x => c • f x
            map_add' := fun x y => by rw [map_add, smul_add]
            map_smul' := fun r x => by
              simp only [RingHom.id_apply, map_smul]; rw [smul_algebra_smul_comm] }
        algebraMap :=
          { toFun := fun c =>
              { toFun := fun x => c • x
                map_add' := fun x y => smul_add c x y
                map_smul' := fun r x => by
                  simp only [RingHom.id_apply]; rw [smul_algebra_smul_comm] }
            map_one' := LinearMap.ext fun x => one_smul K x
            map_mul' := fun c₁ c₂ => LinearMap.ext fun x => mul_smul c₁ c₂ x
            map_zero' := LinearMap.ext fun x => zero_smul K x
            map_add' := fun c₁ c₂ => LinearMap.ext fun x => add_smul c₁ c₂ x }
        commutes' := fun c f => by
          ext x; change c • f x = f (c • x)
          rw [← algebraMap_smul R c x, map_smul, algebraMap_smul]
        smul_def' := fun _ _ => by ext x; rfl }
    let toEnd : C →ₐ[K] Module.End R A :=
      { toFun := fun c =>
          { toFun := fun x => c.val * x
            map_add' := fun x y => mul_add c.val x y
            map_smul' := fun r x => by
              simp only [RingHom.id_apply]
              induction r using TensorProduct.inductionOn with
              | tmul b a' =>
                change c.val * ((actHom (b ⊗ₜ[K] a')) x) = (actHom (b ⊗ₜ[K] a')) (c.val * x)
                have hact : ∀ y : A, actHom (b ⊗ₜ[K] a') y = b.val * y * MulOpposite.unop a' :=
                  fun y => by
                    change AlgHom.mulLeftRight K A (b.val ⊗ₜ[K] a') y =
                      b.val * y * MulOpposite.unop a'
                    exact AlgHom.mulLeftRight_apply K A b.val a' y
                rw [hact, hact]
                have hc : b.val * c.val = c.val * b.val := c.property b.val b.property
                rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hc]
              | add r₁ r₂ h₁ h₂ =>
                change c.val * ((r₁ + r₂) • x) = (r₁ + r₂) • (c.val * x)
                rw [add_smul, add_smul, mul_add, h₁, h₂] }
        map_one' := by ext x; simp
        map_mul' := fun c₁ c₂ => by ext x; simp [mul_assoc]
        map_zero' := by ext x; simp
        map_add' := fun c₁ c₂ => by ext x; simp [add_mul]
        commutes' := fun k => by ext x; exact (Algebra.smul_def k x).symm }
    have htoEnd_bij : Function.Bijective toEnd := by
      constructor
      · intro c₁ c₂ h
        apply Subtype.ext
        have := congrArg (fun f : Module.End R A => f 1) h
        simpa [toEnd] using this
      · intro f
        have hright : ∀ a : A, f a = f 1 * a := fun a => by
          have h1 := map_smul f ((1 : B') ⊗ₜ[K] MulOpposite.op a) (1 : A)
          have hact : ∀ y : A, ((1 : B') ⊗ₜ[K] MulOpposite.op a) • y = y * a := fun y => by
            change AlgHom.mulLeftRight K A ((1 : A) ⊗ₜ[K] MulOpposite.op a) y = y * a
            rw [AlgHom.mulLeftRight_apply, MulOpposite.unop_op, one_mul]
          rw [hact, hact, one_mul] at h1
          exact h1
        have hf1_mem : f 1 ∈ C := by
          rw [Subalgebra.mem_centralizer_iff]
          intro b hb
          have h1 := map_smul f ((⟨b, hb⟩ : B') ⊗ₜ[K] (1 : Aᵐᵒᵖ)) (1 : A)
          have hact : ∀ y : A, ((⟨b, hb⟩ : B') ⊗ₜ[K] (1 : Aᵐᵒᵖ)) • y = b * y := fun y => by
            change AlgHom.mulLeftRight K A (b ⊗ₜ[K] (1 : Aᵐᵒᵖ)) y = b * y
            rw [AlgHom.mulLeftRight_apply, MulOpposite.unop_one, mul_one]
          rw [hact, hact, mul_one, hright b] at h1
          exact h1.symm
        exact ⟨⟨f 1, hf1_mem⟩, LinearMap.ext fun a => (hright a).symm⟩
    let eC : C ≃ₐ[K] Module.End R A := AlgEquiv.ofBijective toEnd htoEnd_bij
    -- Apply Wedderburn to `R ≃ₐ[K] M_r(Δ)`, decompose `A ≃ₗ[R] (Fin s → V)`, compute `End_R(A)`.
    have : IsArtinianRing R := IsArtinianRing.of_finite K R
    obtain ⟨r, hr0, Δ₀, instΔ₀, instAlgΔ₀, hΔ₀fd, ⟨eR₀⟩⟩ :=
      IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K R
    let _ : DivisionRing Δ₀ := instΔ₀
    let _ : Algebra K Δ₀ := instAlgΔ₀
    have : FiniteDimensional K Δ₀ := hΔ₀fd
    obtain ⟨Δ, instΔ, instAlgΔ, ⟨eΔ⟩⟩ := transportDivAlg (K := K) (D₀ := Δ₀)
    let _ : DivisionRing Δ := instΔ
    let _ : Algebra K Δ := instAlgΔ
    have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0.out
    have hΔfd : FiniteDimensional K Δ := Module.Finite.equiv eΔ.toLinearEquiv
    let eR : R ≃ₐ[K] Matrix (Fin r) (Fin r) Δ := eR₀.trans eΔ.mapMatrix
    let : DivisionRing Δ := instΔ
    let : Algebra K Δ := instAlgΔ
    let MΔ := Matrix (Fin r) (Fin r) Δ
    let V := Fin r → Δ
    let instModMΔA : Module MΔ A := Module.compHom A eR.symm.toRingHom
    have : IsScalarTower K MΔ A :=
      { smul_assoc := fun c M x => by
          change (eR.symm (c • M)) • x = c • (eR.symm M • x)
          rw [map_smul, smul_assoc] }
    let : Module MΔ V := Matrix.Module.matrixModule
    let : Algebra K (Module.End MΔ V) := matrixColEndAlgebra K Δ r
    obtain ⟨s, ⟨eA⟩⟩ := finDim_module_equiv_pi_simple (K := K) (Δ := Δ) (M := A) hr
    have hs_pos : 1 ≤ s := by
      by_contra hs0
      have hs' : s = 0 := by omega
      subst hs'
      have h01 : (0 : A) = 1 := eA.injective (funext fun i => i.elim0)
      exact zero_ne_one h01
    obtain ⟨_, ⟨eEndV⟩, _⟩ := matrix_divAlg_col_module_props.{u, u, u} (K := K) (D := Δ) hr
    -- `Module.End R A ≃ₐ[K] Matrix (Fin s) (Fin s) Δᵐᵒᵖ`.
    let eEndRA_M : Module.End R A ≃ₐ[K] Matrix (Fin s) (Fin s) Δᵐᵒᵖ :=
      { toFun := fun f => Matrix.of fun i j =>
          eEndV
            { toFun := fun v => eA (f (eA.symm (Pi.single j v))) i
              map_add' := fun v w => by simp [Pi.single_add]
              map_smul' := fun M v => by
                simp only [RingHom.id_apply]
                have h1 : (Pi.single j (M • v) : Fin s → V) = M • (Pi.single j v : Fin s → V) := by
                  ext k t
                  by_cases hk : k = j
                  · subst hk; simp only [Pi.single_eq_same, Pi.smul_apply]
                  · simp [Pi.single_eq_of_ne hk]
                rw [h1]
                have h2 : eA.symm (M • (Pi.single j v : Fin s → V)) =
                    eR.symm M • eA.symm (Pi.single j v : Fin s → V) :=
                  map_smul eA.symm M _
                rw [h2, map_smul]
                have h4 : eA (eR.symm M • f (eA.symm (Pi.single j v : Fin s → V))) =
                    M • eA (f (eA.symm (Pi.single j v : Fin s → V))) := map_smul eA M _
                rw [h4]; rfl }
        invFun := fun N =>
          { toFun := fun x => eA.symm fun i =>
              ∑ j : Fin s, (eEndV.symm (N i j)) (eA x j)
            map_add' := fun x y => by
              rw [← map_add]; congr 1; ext i t
              simp only [map_add, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_apply]
            map_smul' := fun r₀ x => by
              simp only [RingHom.id_apply]
              have hr₀ : r₀ • x = (eR r₀) • x := by
                change r₀ • x = eR.symm (eR r₀) • x; simp
              rw [hr₀]
              have hx : eA (eR r₀ • x) = eR r₀ • eA x := map_smul eA (eR r₀) x
              rw [hx]
              have hsum : (fun i => ∑ j : Fin s, (eEndV.symm (N i j)) ((eR r₀ • eA x) j)) =
                  eR r₀ • (fun i => ∑ j : Fin s, (eEndV.symm (N i j)) (eA x j)) := by
                ext i; simp only [Pi.smul_apply, map_smul, Finset.smul_sum]
              rw [hsum, map_smul]
              change (eR.symm (eR r₀)) •
                (eA.symm fun i => ∑ j : Fin s, (eEndV.symm (N i j)) (eA x j)) =
                r₀ • (eA.symm fun i => ∑ j : Fin s, (eEndV.symm (N i j)) (eA x j))
              rw [AlgEquiv.symm_apply_apply] }
        left_inv := fun f => by
          ext x
          apply eA.injective
          dsimp only
          ext i
          have hx : eA x = ∑ j : Fin s, (Pi.single j (eA x j) : Fin s → V) := by
            ext k t
            simp only [Finset.sum_apply, Pi.single_apply]
            rw [Finset.sum_eq_single k]
            · simp
            · intro j _ hj; simp [hj.symm]
            · intro hk; exact absurd (Finset.mem_univ k) hk
          have hx' : x = ∑ j : Fin s, eA.symm (Pi.single j (eA x j) : Fin s → V) := by
            apply eA.injective; rw [map_sum]; simpa using hx
          conv_rhs => rw [hx', map_sum, map_sum]
          simp only [LinearEquiv.apply_symm_apply, Matrix.of_apply, Finset.sum_apply,
            AlgEquiv.symm_apply_apply, LinearMap.coe_mk, AddHom.coe_mk]
        right_inv := fun N => by
          ext i j
          apply eEndV.symm.injective
          simp only [Matrix.of_apply, AlgEquiv.symm_apply_apply]
          refine LinearMap.ext fun v => ?_
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
          · intro hj'; exact absurd (Finset.mem_univ j) hj'
        map_mul' := fun f g => by
          ext i k
          simp only [Matrix.of_apply, Matrix.mul_apply, ← map_sum, ← map_mul]
          congr 1
          refine LinearMap.ext fun v => ?_
          simp only [LinearMap.coe_sum, Finset.sum_apply]
          change eA (f (g (eA.symm (Pi.single k v : Fin s → V)))) i =
            ∑ j : Fin s, eA (f (eA.symm (Pi.single j
              (eA (g (eA.symm (Pi.single k v : Fin s → V))) j) : Fin s → V))) i
          have hg : eA (g (eA.symm (Pi.single k v : Fin s → V))) =
              ∑ j : Fin s, (Pi.single j
                (eA (g (eA.symm (Pi.single k v : Fin s → V))) j) : Fin s → V) := by
            ext l t
            simp only [Finset.sum_apply, Pi.single_apply]
            rw [Finset.sum_eq_single l]
            · simp
            · intro j _ hj; simp [hj.symm]
            · intro hl; exact absurd (Finset.mem_univ l) hl
          have hg' : g (eA.symm (Pi.single k v : Fin s → V)) =
              ∑ j : Fin s, eA.symm (Pi.single j
                (eA (g (eA.symm (Pi.single k v : Fin s → V))) j) : Fin s → V) := by
            apply eA.injective; rw [map_sum]; simpa using hg
          conv_lhs => rw [hg', map_sum, map_sum, Finset.sum_apply]
        map_add' := fun f g => by
          ext i j; simp only [Matrix.of_apply, Matrix.add_apply, ← map_add]
          congr 1; refine LinearMap.ext fun v => by simp
        map_smul' := fun c f => by
          ext i j
          simp only [Matrix.of_apply, Matrix.smul_apply, ← map_smul eEndV]
          congr 1; refine LinearMap.ext fun v => ?_
          change eA (c • f (eA.symm (Pi.single j v : Fin s → V))) i =
            c • eA (f (eA.symm (Pi.single j v : Fin s → V))) i
          have hc : c • f (eA.symm (Pi.single j v : Fin s → V)) =
              (algebraMap K MΔ c) • f (eA.symm (Pi.single j v : Fin s → V)) :=
            (algebraMap_smul MΔ c _).symm
          rw [hc, map_smul]
          ext t
          change (∑ k : Fin r, (algebraMap K MΔ c) t k *
              (eA (f (eA.symm (Pi.single j v : Fin s → V))) i k)) =
            c • (eA (f (eA.symm (Pi.single j v : Fin s → V))) i t)
          rw [Matrix.algebraMap_eq_diagonal, Finset.sum_eq_single t]
          · simp [Algebra.smul_def]
          · intro k _ hk; simp [hk.symm]
          · intro ht; exact absurd (Finset.mem_univ t) ht }
    have : FiniteDimensional K Δᵐᵒᵖ :=
      Module.Finite.equiv (MulOpposite.opLinearEquiv K : Δ ≃ₗ[K] Δᵐᵒᵖ)
    have : Nonempty (Fin s) := ⟨⟨0, hs_pos⟩⟩
    have hC_simp : IsSimpleRing C :=
      IsSimpleRing.of_ringEquiv (eC.trans eEndRA_M).symm.toRingEquiv inferInstance
    -- Dimension accounting:
    -- `finrank K A = s * r * finrank K Δ`, `finrank K C = s^2 * finrank K Δ`,
    -- `finrank K B' * finrank K A = finrank K R = r^2 * finrank K Δ`.
    have hdimA : Module.finrank K A = s * (r * Module.finrank K Δ) := by
      have eAK : A ≃ₗ[K] (Fin s → V) :=
        { toFun := eA
          invFun := eA.symm
          left_inv := eA.left_inv
          right_inv := eA.right_inv
          map_add' := fun x y => map_add eA x y
          map_smul' := fun c x => by
            simp only [RingHom.id_apply]
            have h1 : c • x = (algebraMap K MΔ c) • x := (algebraMap_smul MΔ c x).symm
            rw [h1, map_smul]
            ext i t
            change (∑ k : Fin r, (algebraMap K MΔ c) t k * (eA x i k)) = c • (eA x i t)
            rw [Matrix.algebraMap_eq_diagonal, Finset.sum_eq_single t]
            · simp [Algebra.smul_def]
            · intro k _ hk; simp [hk.symm]
            · intro ht; exact absurd (Finset.mem_univ t) ht }
      rw [eAK.finrank_eq]
      simp [V, Module.finrank_pi_fintype, Fintype.card_fin]
    have hdimC : Module.finrank K C = s * s * Module.finrank K Δ := by
      rw [(eC.trans eEndRA_M).toLinearEquiv.finrank_eq]
      have hop : Module.finrank K Δᵐᵒᵖ = Module.finrank K Δ :=
        (MulOpposite.opLinearEquiv K : Δ ≃ₗ[K] Δᵐᵒᵖ).finrank_eq.symm
      rw [finrank_matrix_eq, hop]
    have hdimR : Module.finrank K B' * Module.finrank K A = r * r * Module.finrank K Δ := by
      have h1 : Module.finrank K R = Module.finrank K B' * Module.finrank K A := by
        have hop : Module.finrank K Aᵐᵒᵖ = Module.finrank K A :=
          (MulOpposite.opLinearEquiv K : A ≃ₗ[K] Aᵐᵒᵖ).finrank_eq.symm
        rw [Module.finrank_tensorProduct, hop]
      rw [← h1, eR.toLinearEquiv.finrank_eq, finrank_matrix_eq]
    have hA_pos : 0 < Module.finrank K A := Module.finrank_pos
    have hmul : (Module.finrank K B' * Module.finrank K C) * Module.finrank K A =
        Module.finrank K A * Module.finrank K A := by
      calc (Module.finrank K B' * Module.finrank K C) * Module.finrank K A
          = (Module.finrank K B' * Module.finrank K A) * Module.finrank K C := by ring
        _ = (r * r * Module.finrank K Δ) * (s * s * Module.finrank K Δ) := by rw [hdimR, hdimC]
        _ = (s * (r * Module.finrank K Δ)) * (s * (r * Module.finrank K Δ)) := by ring
        _ = Module.finrank K A * Module.finrank K A := by rw [hdimA]
    exact ⟨hC_simp, Nat.eq_of_mul_eq_mul_right hA_pos hmul⟩
  obtain ⟨hC_simp, hdim_BC⟩ := hhalf B inferInstance
  obtain ⟨_, hdim_CC⟩ := hhalf (Subalgebra.centralizer K (B : Set A)) hC_simp
  have hle : B ≤ Subalgebra.centralizer K
      ((Subalgebra.centralizer K (B : Set A) : Subalgebra K A) : Set A) := fun b hb => by
    rw [Subalgebra.mem_centralizer_iff]
    intro c hc; exact (hc b hb).symm
  have hC_pos : 0 < Module.finrank K (Subalgebra.centralizer K (B : Set A)) := by
    have : Nontrivial (Subalgebra.centralizer K (B : Set A)) := inferInstance
    exact Module.finrank_pos
  have hfin_eq : Module.finrank K B =
      Module.finrank K (Subalgebra.centralizer K
        ((Subalgebra.centralizer K (B : Set A) : Subalgebra K A) : Set A)) := by
    apply Nat.eq_of_mul_eq_mul_right hC_pos
    rw [hdim_BC, mul_comm, hdim_CC]
  have heq : Subalgebra.centralizer K
      ((Subalgebra.centralizer K (B : Set A) : Subalgebra K A) : Set A) = B := by
    have hsub : B.toSubmodule = (Subalgebra.centralizer K
        ((Subalgebra.centralizer K (B : Set A) : Subalgebra K A) : Set A)).toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hle hfin_eq
    ext x; exact (SetLike.ext_iff.mp hsub x).symm
  exact ⟨hC_simp, hdim_BC, heq⟩


/-- Degree `√(dim_K A)` of a central simple `K`-algebra `A`. -/
@[expose] noncomputable def csaDegree (K : Type u) (A : Type v) [Field K] [Ring A]
    [Algebra K A] : ℕ :=
  Nat.sqrt (Module.finrank K A)

/-- Every finite-dimensional division `K`-algebra admits a maximal commutative `K`-subalgebra. -/
private theorem exists_max_comm_subalgebra {K : Type u} {D : Type v} [Field K] [DivisionRing D]
    [Algebra K D] [FiniteDimensional K D] :
    ∃ B : Subalgebra K D, (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) ∧
      (∀ M : Subalgebra K D, (∀ x ∈ M, ∀ y ∈ M, x * y = y * x) → B ≤ M → M = B) := by
  let _ := Classical.decPred fun k : ℕ =>
    ∃ B : Subalgebra K D, (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) ∧ Module.finrank K B = k
  have hne_fin : (Finset.filter (fun k => ∃ B : Subalgebra K D,
      (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) ∧ Module.finrank K B = k)
      (Finset.range (Module.finrank K D + 1))).Nonempty := by
    refine ⟨Module.finrank K (⊥ : Subalgebra K D), Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Submodule.finrank_le (⊥ : Subalgebra K D).toSubmodule)), ⊥, ?_, rfl⟩⟩
    intro x hx y hy
    rcases Algebra.mem_bot.mp hx with ⟨a, rfl⟩
    rcases Algebra.mem_bot.mp hy with ⟨b, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  let kmax := (Finset.filter (fun k => ∃ B : Subalgebra K D,
      (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) ∧ Module.finrank K B = k)
      (Finset.range (Module.finrank K D + 1))).max' hne_fin
  obtain ⟨B, hBcomm, hBfin⟩ := (Finset.mem_filter.mp (Finset.max'_mem _ hne_fin)).right
  refine ⟨B, hBcomm, fun M hMcomm hBM => ?_⟩
  have hle : Module.finrank K M ≤ kmax :=
    Finset.le_max' _ _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le M.toSubmodule)),
        M, hMcomm, rfl⟩)
  have hge : kmax ≤ Module.finrank K M := by
    dsimp only [kmax]; rw [← hBfin]
    exact Submodule.finrank_mono (show B.toSubmodule ≤ M.toSubmodule from hBM)
  have hsub : B.toSubmodule = M.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq (show B.toSubmodule ≤ M.toSubmodule from hBM)
      (show Module.finrank K B.toSubmodule = Module.finrank K M.toSubmodule by
        change Module.finrank K B = Module.finrank K M; omega)
  ext x; exact (SetLike.ext_iff.mp hsub x).symm

/-- Every nonzero element of a `K`-subalgebra of a finite-dimensional division `K`-algebra has a
right inverse inside the subalgebra. -/
private theorem exists_right_inv_of_subalgebra_div {K : Type u} {D : Type v} [Field K]
    [DivisionRing D] [Algebra K D] [FiniteDimensional K D] (B : Subalgebra K D)
    {x : B} (hx : x ≠ 0) : ∃ y : B, x * y = 1 := by
  let mulX : B →ₗ[K] B :=
    { toFun := fun b => x * b
      map_add' := fun a b => mul_add x a b
      map_smul' := fun c a => by simp [Algebra.smul_def, mul_assoc, Algebra.commutes] }
  have hinj : Function.Injective mulX := fun a b h =>
    Subtype.ext (mul_left_cancel₀ (fun h0 => hx (Subtype.ext h0)) (congrArg Subtype.val h))
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj 1

/-- Every `K`-subalgebra of a finite-dimensional division `K`-algebra is a simple ring. -/
private theorem isSimpleRing_subalgebra_div {K : Type u} {D : Type v} [Field K]
    [DivisionRing D] [Algebra K D] [FiniteDimensional K D] (B : Subalgebra K D) :
    IsSimpleRing B := by
  have : Nontrivial B := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  refine isSimpleRing_of_addSubgroup fun I hI => ?_
  by_cases h0 : ∀ x ∈ I, x = 0
  · left; ext x; exact ⟨h0 x, fun h => h ▸ I.zero_mem⟩
  · right
    push Not at h0
    obtain ⟨x, hxI, hx0⟩ := h0
    obtain ⟨y, hy⟩ := exists_right_inv_of_subalgebra_div B hx0
    have h1I : (1 : B) ∈ I := hy ▸ hI.mul_mem_of_left y hxI
    exact Ideal.eq_top_of_isUnit_mem I h1I isUnit_one

/-- **Maximal subfield degree theorem:** in any finite-dimensional central division `K`-algebra
`D`, every maximal commutative `K`-subalgebra `B` satisfies `C_D(B) = B` and
`finrank K B = csaDegree K D`, and such a maximal subfield `L : Type u` of degree `csaDegree K D`
always embeds into `D`. -/
theorem csa_exists_maximal_subfield_eq_degree {K : Type u} {D : Type v} [Field K]
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] :
    (∀ B : Subalgebra K D, (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) →
      (∀ M : Subalgebra K D, (∀ x ∈ M, ∀ y ∈ M, x * y = y * x) → B ≤ M → M = B) →
      Subalgebra.centralizer K (B : Set D) = B ∧ Module.finrank K B = csaDegree K D) ∧
    ∃ (L : Type u) (instF : Field L) (instAlg : Algebra K L),
      let _ : Field L := instF
      let _ : Algebra K L := instAlg
      Nonempty (L →ₐ[K] D) ∧ Module.finrank K L = csaDegree K D := by
  have hmax_spec : ∀ B : Subalgebra K D, (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) →
      (∀ M : Subalgebra K D, (∀ x ∈ M, ∀ y ∈ M, x * y = y * x) → B ≤ M → M = B) →
      Subalgebra.centralizer K (B : Set D) = B ∧ Module.finrank K B = csaDegree K D := by
    intro B hBcomm hBmax
    have hCB : Subalgebra.centralizer K (B : Set D) = B := by
      apply le_antisymm
      · intro c hc
        let M : Subalgebra K D := Algebra.adjoin K ((B : Set D) ∪ {c})
        have hBM : B ≤ M := fun b hb => Algebra.subset_adjoin (Or.inl hb)
        have hMcomm : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x := by
          intro x hx
          refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
          · rintro s (hsB | rfl) y hy
            · refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
              · rintro t (htB | rfl)
                · exact hBcomm s hsB t htB
                · exact hc s hsB
              · intro r; exact (Algebra.commutes r s).symm
              · intro u v _ _ hu hv; rw [mul_add, add_mul, hu, hv]
              · intro u v _ _ hu hv; rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
            · refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
              · rintro t (htB | rfl)
                · exact (hc t htB).symm
                · rfl
              · intro r; exact (Algebra.commutes r s).symm
              · intro u v _ _ hu hv; rw [mul_add, add_mul, hu, hv]
              · intro u v _ _ hu hv; rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
          · intro r y _; exact Algebra.commutes r y
          · intro u v _ _ hu hv y hy; rw [add_mul, mul_add, hu y hy, hv y hy]
          · intro u v _ _ hu hv y hy; rw [mul_assoc, hv y hy, ← mul_assoc, hu y hy, mul_assoc]
        have hMeq : M = B := hBmax M hMcomm hBM
        exact hMeq ▸ Algebra.subset_adjoin (Or.inr rfl)
      · intro b hb; rw [Subalgebra.mem_centralizer_iff]; intro x hx; exact hBcomm x hx b hb
    have : IsSimpleRing B := isSimpleRing_subalgebra_div B
    obtain ⟨_, hdim, _⟩ := csa_double_centralizer (K := K) (A := D) B
    rw [hCB] at hdim
    refine ⟨hCB, ?_⟩
    unfold csaDegree
    rw [← hdim, Nat.sqrt_eq]
  obtain ⟨B, hBcomm, hBmax⟩ := exists_max_comm_subalgebra (K := K) (D := D)
  have hBdeg : Module.finrank K B = csaDegree K D := (hmax_spec B hBcomm hBmax).right
  let _ := Classical.decEq B
  let instFieldB : Field B :=
    { (inferInstance : Ring B) with
      mul_comm := fun x y => Subtype.ext (hBcomm x.val x.property y.val y.property)
      inv := fun x =>
        if h : x = 0 then 0 else Classical.choose (exists_right_inv_of_subalgebra_div B h)
      exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
      mul_inv_cancel := fun x hx => by
        change x * (if h : x = 0 then 0 else
          Classical.choose (exists_right_inv_of_subalgebra_div B h)) = 1
        simp only [hx, ↓reduceDIte]
        exact Classical.choose_spec (exists_right_inv_of_subalgebra_div B hx)
      inv_zero := by
        change (if h : (0 : B) = 0 then 0 else
          Classical.choose (exists_right_inv_of_subalgebra_div B h)) = 0
        simp only [↓reduceDIte]
      nnqsmul := _
      qsmul := _ }
  obtain ⟨L, instDivL, instAlgL, ⟨eL⟩⟩ := transportDivAlg (K := K) (D₀ := B)
  let : DivisionRing L := instDivL
  let : Algebra K L := instAlgL
  let instFieldL : Field L :=
    { instDivL with
      mul_comm := fun x y => eL.symm.injective (by simp [mul_comm]) }
  let : Field L := instFieldL
  refine ⟨hmax_spec, L, instFieldL, instAlgL, ⟨B.val.comp eL.symm.toAlgHom⟩, ?_⟩
  rw [← eL.toLinearEquiv.finrank_eq, hBdeg]

/-- **Square-dimension theorem:** every finite-dimensional central simple `K`-algebra has positive
exact-square dimension `finrank K A = (csaDegree K A) ^ 2` with `1 ≤ csaDegree K A`. -/
theorem csa_finrank_eq_sq {K : Type u} {A : Type v} [Field K] [Ring A] [Algebra K A]
    [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A] :
    1 ≤ csaDegree K A ∧ Module.finrank K A = csaDegree K A ^ 2 := by
  obtain ⟨D, instD, instAlg, n, hn, hDcent, hDfd, ⟨e⟩⟩ := wedderburn_csa_structure (K := K) (A := A)
  let : DivisionRing D := instD
  let : Algebra K D := instAlg
  have hD_sq : Module.finrank K D = csaDegree K D ^ 2 := by
    obtain ⟨B, hBcomm, hBmax⟩ := exists_max_comm_subalgebra (K := K) (D := D)
    obtain ⟨hCB, hBdeg⟩ := (csa_exists_maximal_subfield_eq_degree (K := K) (D := D)).left
      B hBcomm hBmax
    have : IsSimpleRing B := isSimpleRing_subalgebra_div B
    obtain ⟨_, hdim, _⟩ := csa_double_centralizer (K := K) (A := D) B
    rw [hCB, hBdeg, ← sq] at hdim
    exact hdim.symm
  have hA_fin : Module.finrank K A = (n * csaDegree K D) ^ 2 := by
    rw [e.toLinearEquiv.finrank_eq, finrank_matrix_eq, hD_sq]
    ring
  have hD_pos : 1 ≤ csaDegree K D := by
    have hpos : 1 ≤ Module.finrank K D := Module.finrank_pos
    rw [hD_sq] at hpos
    by_contra h0
    have hz : csaDegree K D = 0 := by omega
    rw [hz] at hpos
    omega
  have hdegA : csaDegree K A = n * csaDegree K D := by
    change Nat.sqrt (Module.finrank K A) = n * csaDegree K D
    rw [hA_fin, sq, Nat.sqrt_eq]
  rw [hdegA]
  exact ⟨Nat.mul_pos hn hD_pos, hA_fin⟩

/-- **Maximal subfield splitting theorem:** any field extension `L / K` of degree
`[L : K] = csaDegree K D` embedding into a finite-dimensional central division `K`-algebra `D`
splits `D` over `L`: `TensorProduct K L D ≃ₐ[L] Matrix (Fin d) (Fin d) L` (valid in every
characteristic). -/
theorem csa_divAlg_split_of_subfield {K : Type u} {L : Type v} {D : Type w} [Field K]
    [Field L] [Algebra K L] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] (ι : L →ₐ[K] D)
    (hdeg : Module.finrank K L = csaDegree K D) :
    Nonempty (TensorProduct K L D ≃ₐ[L] Matrix (Fin (csaDegree K D)) (Fin (csaDegree K D)) L) := by
  have hι_inj : Function.Injective ι := ι.toRingHom.injective
  have : FiniteDimensional K L := Module.Finite.of_injective ι.toLinearMap hι_inj
  set d := csaDegree K D
  obtain ⟨hd_pos, hD_sq⟩ := csa_finrank_eq_sq (K := K) (A := D)
  let D_r := D
  let instModLD : Module L D_r :=
    { smul := fun l x => x * ι l
      one_smul := fun x => by change x * ι 1 = x; rw [map_one, mul_one]
      mul_smul := fun l₁ l₂ x => by
        change x * ι (l₁ * l₂) = (x * ι l₂) * ι l₁
        rw [mul_comm l₁ l₂, map_mul, mul_assoc]
      smul_zero := fun l => zero_mul (ι l)
      smul_add := fun l x y => add_mul x y (ι l)
      add_smul := fun l₁ l₂ x => by
        change x * ι (l₁ + l₂) = x * ι l₁ + x * ι l₂
        rw [map_add, mul_add]
      zero_smul := fun x => by change x * ι 0 = 0; rw [map_zero, mul_zero] }
  have : IsScalarTower K L D_r :=
    { smul_assoc := fun c l x => by
        change x * ι (c • l) = c • (x * ι l)
        rw [Algebra.smul_def, map_mul, AlgHom.commutes, ← mul_assoc, ← Algebra.commutes c x,
          mul_assoc, ← Algebra.smul_def] }
  have : FiniteDimensional L D_r := Module.Finite.of_restrictScalars_finite K L D_r
  have hfinLD : Module.finrank L D_r = d := by
    have hmul := Module.finrank_mul_finrank K L D_r
    rw [hdeg, hD_sq, sq] at hmul
    exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
  let Ψ : TensorProduct K L D →ₐ[L] Module.End L D_r :=
    Algebra.TensorProduct.lift
      { toFun := fun l =>
          { toFun := fun x => x * ι l
            map_add' := fun x y => add_mul x y (ι l)
            map_smul' := fun l' x => by
              change (x * ι l') * ι l = (x * ι l) * ι l'
              rw [mul_assoc, ← map_mul, mul_comm l' l, map_mul, ← mul_assoc] }
        map_one' := by ext x; simp
        map_mul' := fun l₁ l₂ => by
          ext x; change x * ι (l₁ * l₂) = (x * ι l₂) * ι l₁
          rw [mul_comm l₁ l₂, map_mul, mul_assoc]
        map_zero' := by ext x; simp
        map_add' := fun l₁ l₂ => by ext x; simp [map_add, mul_add]
        commutes' := fun l => by ext x; rfl }
      { toFun := fun y =>
          { toFun := fun x => y * x
            map_add' := fun x₁ x₂ => mul_add y x₁ x₂
            map_smul' := fun l x => by change y * (x * ι l) = (y * x) * ι l; rw [mul_assoc] }
        map_one' := by ext x; simp
        map_mul' := fun y₁ y₂ => by ext x; simp [mul_assoc]
        map_zero' := by ext x; simp
        map_add' := fun y₁ y₂ => by ext x; simp [add_mul]
        commutes' := fun c => LinearMap.ext fun x => by
          rw [Module.algebraMap_end_apply]
          exact (Algebra.smul_def c x).symm }
      (fun l y => by ext x; change (y * x) * ι l = y * (x * ι l); rw [mul_assoc])
  have : IsSimpleRing (TensorProduct K D L) := isSimpleRing_tensorProduct
  have : IsSimpleRing (TensorProduct K L D) :=
    IsSimpleRing.of_ringEquiv (Algebra.TensorProduct.comm K D L).toRingEquiv inferInstance
  have : Nontrivial (Module.End L D_r) :=
    ⟨⟨0, 1, fun h => (zero_ne_one (α := D_r)) (by
      simpa using congrArg (fun f : Module.End L D_r => f (1 : D_r)) h)⟩⟩
  have hΨ_inj : Function.Injective Ψ := Ψ.toRingHom.injective
  have hdim_eq : Module.finrank K (TensorProduct K L D) = Module.finrank K (Module.End L D_r) := by
    rw [Module.finrank_tensorProduct, hdeg, hD_sq]
    have h1 := Module.finrank_mul_finrank K L (Module.End L D_r)
    rw [hdeg, Module.finrank_linearMap, hfinLD] at h1
    rw [← h1]; ring
  have hΨ_surj : Function.Surjective Ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (Ψ.restrictScalars K).toLinearMap) hdim_eq).mp hΨ_inj
  let eΨ : TensorProduct K L D ≃ₐ[L] Module.End L D_r := AlgEquiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩
  let bL : Module.Basis (Fin d) L D_r := (Module.finBasis L D_r).reindex (finCongr hfinLD)
  let eMat : Module.End L D_r ≃ₐ[L] Matrix (Fin d) (Fin d) L := LinearMap.toMatrixAlgEquiv bL
  exact ⟨eΨ.trans eMat⟩


/-! ### 2. R. Brauer's (1929) abelian group structure on Mathlib's `BrauerGroup K` -/


/-- Canonical `K`-algebra isomorphism `R ⊗_K M_m(K) ≃ₐ[K] M_m(R)`. -/
private noncomputable def tensorMatrixEquivMatrix {K : Type u} {R : Type v}
    [Field K] [Ring R] [Algebra K R] (m : ℕ) :
    TensorProduct K R (Matrix (Fin m) (Fin m) K) ≃ₐ[K] Matrix (Fin m) (Fin m) R := by
  let φ : TensorProduct K R (Matrix (Fin m) (Fin m) K) →ₐ[K] Matrix (Fin m) (Fin m) R :=
    Algebra.TensorProduct.lift
      { toFun := fun r => Matrix.scalar (Fin m) r
        map_one' := by ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
        map_mul' := fun r₁ r₂ => by
          ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply]
        map_zero' := by ext i j; simp [Matrix.scalar_apply]
        map_add' := fun r₁ r₂ => by
          ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply]; split_ifs <;> simp
        commutes' := fun c => by
          ext i j
          simp [Matrix.scalar_apply, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply] }
      { toFun := fun M => M.map (algebraMap K R)
        map_one' := by
          ext i j; simp [Matrix.one_apply]
        map_mul' := fun M N => by ext i j; simp [Matrix.mul_apply]
        map_zero' := by ext i j; simp
        map_add' := fun M N => by ext i j; simp
        commutes' := fun c => by
          ext i j; simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
          split_ifs <;> simp }
      (fun r M => by
        ext i j; simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply]
        exact (Algebra.commutes (M i j) r).symm)
  let ψ : Matrix (Fin m) (Fin m) R →ₗ[K] TensorProduct K R (Matrix (Fin m) (Fin m) K) :=
    { toFun := fun M => ∑ i : Fin m, ∑ j : Fin m, M i j ⊗ₜ[K] Matrix.single i j (1 : K)
      map_add' := fun M N => by
        simp only [Matrix.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        simp only [RingHom.id_apply, Matrix.smul_apply, TensorProduct.smul_tmul', Finset.smul_sum] }
  have hφψ : ∀ M : Matrix (Fin m) (Fin m) R, φ (ψ M) = M := fun M => by
    ext a b
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Matrix.sum_apply, φ,
      Algebra.TensorProduct.lift_tmul, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.map_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hj; simp [hj]
      · intro hb'; exact absurd (Finset.mem_univ b) hb'
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
    · intro ha'; exact absurd (Finset.mem_univ a) ha'
  have hψφ : ∀ x : TensorProduct K R (Matrix (Fin m) (Fin m) K), ψ (φ x) = x := fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul r M =>
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, φ, Algebra.TensorProduct.lift_tmul,
        AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.scalar_apply,
        Matrix.diagonal_mul, Matrix.map_apply]
      have hM : M = ∑ i : Fin m, ∑ j : Fin m, M i j • Matrix.single i j (1 : K) := by
        ext a b
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro j _ hj; simp [hj]
          · intro hb'; exact absurd (Finset.mem_univ b) hb'
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
        · intro ha'; exact absurd (Finset.mem_univ a) ha'
      conv_rhs => rw [hM, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Algebra.commutes, ← Algebra.smul_def, TensorProduct.smul_tmul]
    | add u v hu hv =>
      rw [map_add, map_add, hu, hv]
  exact AlgEquiv.ofBijective φ
    ⟨Function.LeftInverse.injective hψφ, Function.RightInverse.surjective hφψ⟩

/-- Canonical `K`-algebra isomorphism `M_m(M_p(R)) ≃ₐ[K] M_{m * p}(R)`. -/
private noncomputable def matrixMatrixEquivMatrixMul {K : Type u} {R : Type v}
    [Field K] [Ring R] [Algebra K R] (m p : ℕ) :
    Matrix (Fin m) (Fin m) (Matrix (Fin p) (Fin p) R) ≃ₐ[K]
      Matrix (Fin (m * p)) (Fin (m * p)) R := by
  let e : Fin m × Fin p ≃ Fin (m * p) := finProdFinEquiv
  refine
    { toFun := fun M => Matrix.of fun a b =>
        M (e.symm a).fst (e.symm b).fst (e.symm a).snd (e.symm b).snd
      invFun := fun N => Matrix.of fun i j => Matrix.of fun r s => N (e (i, r)) (e (j, s))
      left_inv := fun M => by ext i j r s; simp
      right_inv := fun N => by ext a b; simp
      map_mul' := fun M N => by
        ext a b
        simp only [Matrix.of_apply, Matrix.mul_apply]
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply, Matrix.sum_apply, Matrix.mul_apply]
      map_add' := fun M N => by ext a b; simp
      map_smul' := fun _ _ => rfl }

/-- Canonical `K`-algebra isomorphism `M_m(K) ⊗_K M_p(K) ≃ₐ[K] M_{m * p}(K)`. -/
private noncomputable def matrixTensorMatrixEquiv {K : Type u} [Field K] (m p : ℕ) :
    TensorProduct K (Matrix (Fin m) (Fin m) K) (Matrix (Fin p) (Fin p) K) ≃ₐ[K]
      Matrix (Fin (m * p)) (Fin (m * p)) K :=
  (tensorMatrixEquivMatrix p).trans (matrixMatrixEquivMatrixMul p m |>.trans
    (Matrix.reindexAlgEquiv K K (finCongr (Nat.mul_comm p m))))


/-- Brauer equivalence class `[A] ∈ BrauerGroup K` of a universe-`u` finite-dimensional central
simple `K`-algebra in Mathlib's `BrauerGroup.{u, u} K`. -/
@[expose] def brauerClass (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A]
    [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A] :
    _root_.BrauerGroup.{u, u} K :=
  Quotient.mk (Brauer.CSA_Setoid K) ⟨AlgCat.of K A⟩

private theorem isBrauerEquivalent_of_algEquiv {K : Type u} [Field K] {A B : CSA.{u, u} K}
    (e : A ≃ₐ[K] B) : IsBrauerEquivalent A B :=
  ⟨1, 1, one_ne_zero, one_ne_zero, ⟨e.mapMatrix⟩⟩

private noncomputable def csaOne (K : Type u) [Field K] : CSA.{u, u} K :=
  ⟨AlgCat.of K K⟩

private noncomputable def csaMul {K : Type u} [Field K] (A B : CSA.{u, u} K) : CSA.{u, u} K :=
  let _ : IsSimpleRing (TensorProduct K A B) := isSimpleRing_tensorProduct
  let _ : Algebra.IsCentral K (TensorProduct K A B) := isCentral_tensorProduct
  ⟨AlgCat.of K (TensorProduct K A B)⟩

private noncomputable def csaInv {K : Type u} [Field K] (A : CSA.{u, u} K) : CSA.{u, u} K :=
  let _ : FiniteDimensional K Aᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv K : A ≃ₗ[K] Aᵐᵒᵖ)
  ⟨AlgCat.of K Aᵐᵒᵖ⟩

private theorem isBrauerEquivalent_mul_congr {K : Type u} [Field K]
    {A₁ A₂ B₁ B₂ : CSA.{u, u} K} (hA : IsBrauerEquivalent A₁ A₂) (hB : IsBrauerEquivalent B₁ B₂) :
    IsBrauerEquivalent (csaMul A₁ B₁) (csaMul A₂ B₂) := by
  rcases hA with ⟨m₁, m₂, hm₁, hm₂, ⟨eA⟩⟩
  rcases hB with ⟨n₁, n₂, hn₁, hn₂, ⟨eB⟩⟩
  have hrearr : ∀ (X Y : CSA.{u, u} K) (m n : ℕ),
      Matrix (Fin (m * n)) (Fin (m * n)) (TensorProduct K X Y) ≃ₐ[K]
        TensorProduct K (Matrix (Fin m) (Fin m) X) (Matrix (Fin n) (Fin n) Y) := fun X Y m n => by
    let M_m := Matrix (Fin m) (Fin m) K
    let M_n := Matrix (Fin n) (Fin n) K
    let e0 : Matrix (Fin (m * n)) (Fin (m * n)) (TensorProduct K X Y) ≃ₐ[K]
        TensorProduct K (TensorProduct K X Y) (Matrix (Fin (m * n)) (Fin (m * n)) K) :=
      (tensorMatrixEquivMatrix (m * n)).symm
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
    exact e3.trans (Algebra.TensorProduct.congr (tensorMatrixEquivMatrix m)
      (tensorMatrixEquivMatrix n))
  exact ⟨m₁ * n₁, m₂ * n₂, mul_ne_zero hm₁ hn₁, mul_ne_zero hm₂ hn₂,
    ⟨((hrearr A₁ B₁ m₁ n₁).trans (Algebra.TensorProduct.congr eA eB)).trans
      (hrearr A₂ B₂ m₂ n₂).symm⟩⟩

private theorem isBrauerEquivalent_inv_congr {K : Type u} [Field K] {A B : CSA.{u, u} K}
    (hAB : IsBrauerEquivalent A B) : IsBrauerEquivalent (csaInv A) (csaInv B) := by
  rcases hAB with ⟨m, n, hm, hn, ⟨e⟩⟩
  exact ⟨m, n, hm, hn, ⟨(AlgEquiv.mopMatrix.trans e.op).trans AlgEquiv.mopMatrix.symm⟩⟩

private noncomputable def matrixOneEquiv (K : Type u) (R : Type v) [Field K] [Ring R]
    [Algebra K R] : Matrix (Fin 1) (Fin 1) R ≃ₐ[K] R where
  toFun M := M 0 0
  invFun r := Matrix.of fun _ _ => r
  left_inv M := by ext i j; fin_cases i; fin_cases j; rfl
  right_inv _ := rfl
  map_mul' M N := by simp [Matrix.mul_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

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
    Quotient.sound (isBrauerEquivalent_of_algEquiv
      (Algebra.TensorProduct.assoc K K K A B C))
  one_mul x := Quotient.inductionOn x fun A =>
    Quotient.sound (isBrauerEquivalent_of_algEquiv (Algebra.TensorProduct.lid K A))
  mul_one x := Quotient.inductionOn x fun A =>
    Quotient.sound (isBrauerEquivalent_of_algEquiv (Algebra.TensorProduct.rid K K A))
  mul_comm x y := Quotient.inductionOn₂ x y fun A B =>
    Quotient.sound (isBrauerEquivalent_of_algEquiv (Algebra.TensorProduct.comm K A B))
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
    exact ⟨1, d, one_ne_zero, hd, ⟨(matrixOneEquiv K _).trans eEnd⟩⟩

/-- Explicit Brauer group laws on Mathlib's `BrauerGroup.{u, u} K` and matrix-algebra triviality
criterion `[A] = 1 ↔ ∃ n ≥ 1, A ≃ₐ[K] M_n(K)`. -/
theorem brauerGroup_ops_and_eq_one_iff {K : Type u} [Field K]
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
    exact ⟨1, n, one_ne_zero, Nat.pos_iff_ne_zero.mp hn, ⟨(matrixOneEquiv K A).trans e⟩⟩


/-! ### 3. Generalized quaternion algebras `ℍ[K, a, b]` and Albert's (1932) biquaternion theorem -/

/-- Build a `K`-algebra homomorphism out of Mathlib's `ℍ[K, a, b]` from anticommuting generators
`I, J` with `I * I = a` and `J * J = b` via `QuaternionAlgebra.Basis.liftHom`. -/
private def quatLift {K : Type u} {R : Type v} [CommRing K] [Ring R] [Algebra K R]
    {a b : K} (I J : R) (hI : I * I = algebraMap K R a) (hJ : J * J = algebraMap K R b)
    (hIJ : J * I = -(I * J)) : ℍ[K, a, b] →ₐ[K] R :=
  QuaternionAlgebra.Basis.liftHom
    { i := I
      j := J
      k := I * J
      i_mul_i := by rw [hI, Algebra.algebraMap_eq_smul_one, zero_smul, add_zero]
      j_mul_j := by rw [hJ, Algebra.algebraMap_eq_smul_one]
      i_mul_j := rfl
      j_mul_i := by rw [hIJ, zero_smul, zero_sub] }

/-- Explicit coordinate formula for `(x * star x).re` in `ℍ[K, a, b]`. -/
private theorem quat_normSq_eq {K : Type u} [CommRing K] {a b : K} (x : ℍ[K,a,b]) :
    (x * star x).re = x.re ^ 2 - a * x.imI ^ 2 - b * x.imJ ^ 2 + a * b * x.imK ^ 2 := by
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  ring

/-- Over any linearly ordered field, `(x * star x).re = 0` forces `x = 0` in `ℍ[R]`. -/
private theorem quat_eq_zero_of_normSq_eq_zero {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {x : ℍ[R]} (hx : (x * star x).re = 0) : x = 0 := by
  have hsq : x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 0 := by
    rw [quat_normSq_eq] at hx; linarith
  have h0 : x.re = 0 := by
    nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h1 : x.imI = 0 := by
    nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h2 : x.imJ = 0 := by
    nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h3 : x.imK = 0 := by
    nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  ext <;> assumption

/-- Central simplicity and reduced-norm multiplicativity of Mathlib's `ℍ[K, a, b]` whenever
`(2 : K) ≠ 0`, `a ≠ 0`, and `b ≠ 0`. -/
theorem quaternionAlgebra_csa_and_norm_mul {K : Type u} [Field K] {a b : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSimpleRing ℍ[K, a, b] ∧
      Algebra.IsCentral K ℍ[K, a, b] ∧
      (∀ x y : ℍ[K, a, b], ((x * y) * star (x * y)).re = (x * star x).re * (y * star y).re) := by
  have hnorm_mul : ∀ x y : ℍ[K, a, b],
      ((x * y) * star (x * y)).re = (x * star x).re * (y * star y).re := fun x y => by
    rw [quat_normSq_eq, quat_normSq_eq, quat_normSq_eq]
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    ring
  let qI : ℍ[K, a, b] := ⟨0, 1, 0, 0⟩
  let qJ : ℍ[K, a, b] := ⟨0, 0, 1, 0⟩
  let qK : ℍ[K, a, b] := ⟨0, 0, 0, 1⟩
  have hcent : Algebra.IsCentral K ℍ[K, a, b] := by
    refine isCentral_iff_forall_comm.mpr fun z => ⟨fun hz => ?_, fun ⟨c, hc⟩ x =>
      hc ▸ Algebra.commutes c x⟩
    have hzi := hz qI
    have hzj := hz qJ
    have himJ0 : z.imJ = 0 := by
      have h := congrArg QuaternionAlgebra.imK hzi
      simp only [QuaternionAlgebra.imK_mul, qI] at h
      have h2j : (2 : K) * z.imJ = 0 := by linear_combination -h
      exact (mul_eq_zero.mp h2j).resolve_left h2
    have himK0 : z.imK = 0 := by
      have h := congrArg QuaternionAlgebra.imJ hzi
      simp only [QuaternionAlgebra.imJ_mul, qI] at h
      have h2ak : (2 : K) * a * z.imK = 0 := by linear_combination -h
      exact (mul_eq_zero.mp h2ak).resolve_left (mul_ne_zero h2 ha)
    have himI0 : z.imI = 0 := by
      have h := congrArg QuaternionAlgebra.imK hzj
      simp only [QuaternionAlgebra.imK_mul, qJ] at h
      have h2i : (2 : K) * z.imI = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2i).resolve_left h2
    exact ⟨z.re, by ext <;> simp [QuaternionAlgebra.algebraMap_eq, himI0, himJ0, himK0]⟩
  have hsimp : IsSimpleRing ℍ[K, a, b] := by
    refine isSimpleRing_of_addSubgroup fun I hI => ?_
    by_cases h0 : ∀ x ∈ I, x = 0
    · left; ext x; exact ⟨h0 x, fun h => h ▸ I.zero_mem⟩
    · right
      push Not at h0
      obtain ⟨x, hxI, hx0⟩ := h0
      have hex_re : ∃ y ∈ I, y.re ≠ 0 := by
        by_cases hre : x.re ≠ 0
        · exact ⟨x, hxI, hre⟩
        · by_cases hi : x.imI ≠ 0
          · refine ⟨x * qI, hI.mul_mem_of_left qI hxI, ?_⟩
            have : (x * qI).re = a * x.imI := by simp [qI]
            rw [this]; exact mul_ne_zero ha hi
          · by_cases hj : x.imJ ≠ 0
            · refine ⟨x * qJ, hI.mul_mem_of_left qJ hxI, ?_⟩
              have : (x * qJ).re = b * x.imJ := by simp [qJ]
              rw [this]; exact mul_ne_zero hb hj
            · have hk : x.imK ≠ 0 := fun hk0 => hx0 (by
                push Not at hre hi hj; ext <;> assumption)
              refine ⟨x * qK, hI.mul_mem_of_left qK hxI, ?_⟩
              have : (x * qK).re = -(a * b * x.imK) := by simp [qK]
              rw [this]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha hb) hk)
      obtain ⟨y, hyI, hy_re⟩ := hex_re
      have hsmul : ∀ (c : K) (z : ℍ[K, a, b]), z ∈ I → c • z ∈ I := fun c z hz => by
        rw [Algebra.smul_def]; exact I.mul_mem_left _ hz
      let y₁ := y + a⁻¹ • (qI * y * qI)
      have hy1_I : y₁ ∈ I :=
        I.add_mem hyI (hsmul a⁻¹ _ (hI.mul_mem_of_left qI (I.mul_mem_left qI hyI)))
      let y₂ := y₁ + b⁻¹ • (qJ * y₁ * qJ)
      have hy2_I : y₂ ∈ I :=
        I.add_mem hy1_I (hsmul b⁻¹ _ (hI.mul_mem_of_left qJ (I.mul_mem_left qJ hy1_I)))
      have hy1_eq : y₁ = ⟨2 * y.re, 2 * y.imI, 0, 0⟩ := by
        ext <;> simp only [y₁, qI, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
          QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.re_smul,
          QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
          QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
          QuaternionAlgebra.imK_mul, smul_eq_mul, zero_mul, mul_zero, one_mul, mul_one,
          add_zero, zero_add, sub_zero] <;> field_simp [ha] <;> ring
      have hy2_eq : y₂ = algebraMap K ℍ[K, a, b] (4 * y.re) := by
        dsimp only [y₂]
        rw [hy1_eq, QuaternionAlgebra.algebraMap_eq]
        ext <;> simp only [qJ, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
          QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.re_smul,
          QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
          QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
          QuaternionAlgebra.imK_mul, smul_eq_mul, zero_mul, mul_zero, one_mul, mul_one,
          add_zero, zero_add, sub_zero] <;> field_simp [hb] <;> ring
      have h4re : (4 : K) * y.re ≠ 0 := by
        have h4 : (4 : K) ≠ 0 := by
          have : (4 : K) = 2 * 2 := by ring
          rw [this]; exact mul_ne_zero h2 h2
        exact mul_ne_zero h4 hy_re
      have h1I : (1 : ℍ[K, a, b]) ∈ I := by
        have := hsmul (4 * y.re)⁻¹ y₂ hy2_I
        rw [hy2_eq, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ h4re, map_one] at this
        exact this
      exact Ideal.eq_top_of_isUnit_mem I h1I isUnit_one
  exact ⟨hsimp, hcent, hnorm_mul⟩

/-- Characteristic-`2` counterexample: `ℍ[ZMod 2, 1, 1]` is commutative and NOT central. -/
theorem quaternionAlgebra_char_two_comm :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (∀ x y : ℍ[ZMod 2, (1 : ZMod 2), (1 : ZMod 2)], x * y = y * x) ∧
      ¬ Algebra.IsCentral (ZMod 2) ℍ[ZMod 2, (1 : ZMod 2), (1 : ZMod 2)] := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hneg : ∀ c : ZMod 2, -c = c := by decide
  refine ⟨fun x y => ?_, fun hcent => ?_⟩
  · ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
      one_mul, zero_mul, add_zero, sub_eq_add_neg, hneg] <;> ring
  · have hcomm : ∀ a : ℍ[ZMod 2, (1 : ZMod 2), (1 : ZMod 2)],
        (⟨0, 1, 0, 0⟩ : ℍ[ZMod 2, (1 : ZMod 2), (1 : ZMod 2)]) * a = a * ⟨0, 1, 0, 0⟩ := fun a => by
      ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
        one_mul, zero_mul, mul_zero, add_zero, sub_eq_add_neg, hneg] <;> ring
    obtain ⟨c, hc⟩ := (isCentral_iff_forall_comm.mp hcent ⟨0, 1, 0, 0⟩).mp hcomm
    have h1 : (0 : ZMod 2) = 1 := by
      simpa [QuaternionAlgebra.algebraMap_eq] using congrArg QuaternionAlgebra.imI hc
    exact zero_ne_one h1

/-- Explicit `K`-algebra isomorphism `ℍ[K, a, b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K` whenever
`u ^ 2 - a * v ^ 2 = b`. -/
private noncomputable def quatSplitEquiv {K : Type u} [Field K] {a b u v : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (huv : u ^ 2 - a * v ^ 2 = b) :
    ℍ[K, a, b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K := by
  let mI : Matrix (Fin 2) (Fin 2) K := !![0, a; 1, 0]
  let mJ : Matrix (Fin 2) (Fin 2) K := !![u, -(a * v); v, -u]
  have hmI : mI * mI = algebraMap K (Matrix (Fin 2) (Fin 2) K) a := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [mI, Matrix.mul_apply, Matrix.algebraMap_eq_diagonal, Fin.sum_univ_two]
  have hmJ : mJ * mJ = algebraMap K (Matrix (Fin 2) (Fin 2) K) b := by
    ext r c; fin_cases r <;> fin_cases c
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_eq_diagonal,
        Matrix.diagonal_apply_eq]
      change u * u + -(a * v) * v = b
      linear_combination huv
    · simp [mJ, Matrix.mul_apply, Matrix.algebraMap_eq_diagonal, Fin.sum_univ_two]; ring
    · simp [mJ, Matrix.mul_apply, Matrix.algebraMap_eq_diagonal, Fin.sum_univ_two]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_eq_diagonal,
        Matrix.diagonal_apply_eq]
      change v * -(a * v) + -u * -u = b
      linear_combination huv
  have hmIJ : mJ * mI = -(mI * mJ) := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [mI, mJ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  let φ : ℍ[K, a, b] →ₐ[K] Matrix (Fin 2) (Fin 2) K := quatLift mI mJ hmI hmJ hmIJ
  have : IsSimpleRing ℍ[K, a, b] := (quaternionAlgebra_csa_and_norm_mul h2 ha hb).left
  have : Nontrivial (Matrix (Fin 2) (Fin 2) K) :=
    ⟨⟨0, 1, fun h => (zero_ne_one (α := K)) (by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) h)⟩⟩
  have hinj : Function.Injective φ := φ.toRingHom.injective
  have hdim : Module.finrank K ℍ[K, a, b] = Module.finrank K (Matrix (Fin 2) (Fin 2) K) := by
    rw [QuaternionAlgebra.finrank_eq_four, finrank_matrix_eq, Module.finrank_self]
  exact AlgEquiv.ofBijective φ
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := φ.toLinearMap) hdim).mp hinj⟩

/-- **Four-way quaternion division/split dichotomy:** for `(2 : K) ≠ 0`, `a ≠ 0`, `b ≠ 0`,
`ℍ[K, a, b]` is a division ring iff `(x * star x).re` is anisotropic iff `b` is not in the norm
image `{u² - a v²}` iff `ℍ[K, a, b]` is not `K`-algebra isomorphic to `M_2(K)`. -/
theorem quaternionAlgebra_four_way_dichotomy {K : Type u} [Field K] {a b : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    (IsDivisionRingProp ℍ[K, a, b] ↔
      ∀ x : ℍ[K, a, b], (x * star x).re = 0 → x = 0) ∧
    (IsDivisionRingProp ℍ[K, a, b] ↔
      ∀ u v : K, u ^ 2 - a * v ^ 2 ≠ b) ∧
    (IsDivisionRingProp ℍ[K, a, b] ↔
      ¬ Nonempty (ℍ[K, a, b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K)) := by
  have hmul_conj : ∀ x : ℍ[K, a, b], x * star x = algebraMap K ℍ[K, a, b] (x * star x).re :=
    fun x => by
      change x * star x = ((x * star x).re : ℍ[K, a, b])
      exact QuaternionAlgebra.mul_star_eq_coe x
  have h12 : IsDivisionRingProp ℍ[K, a, b] ↔
      ∀ x : ℍ[K, a, b], (x * star x).re = 0 → x = 0 := by
    constructor
    · intro hdiv x hx
      by_contra hxne
      obtain ⟨u, hu⟩ := hdiv.right x hxne
      have hmul : x * star x = 0 := by rw [hmul_conj, hx, map_zero]
      have hc0 : star x = 0 := by
        have := congrArg (fun z => (u⁻¹ : ℍ[K, a, b]ˣ).val * z) hmul
        simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul, mul_zero] at this
        rwa [hu] at this
      exact hxne (by have h := congrArg star hc0; simp only [star_star, star_zero] at h; exact h)
    · intro haniso
      refine ⟨inferInstance, fun x hx => ?_⟩
      set nx := (x * star x).re with hnx_def
      have hnx : nx ≠ 0 := fun h0 => hx (haniso x h0)
      let y : ℍ[K, a, b] := nx⁻¹ • star x
      have hxy : x * y = 1 := by
        calc x * y = nx⁻¹ • (x * star x) := by
              dsimp only [y]; exact Algebra.mul_smul_comm _ _ _
          _ = nx⁻¹ • algebraMap K ℍ[K, a, b] nx := by rw [hmul_conj, hnx_def]
          _ = algebraMap K ℍ[K, a, b] (nx⁻¹ * nx) := by rw [Algebra.smul_def, map_mul]
          _ = 1 := by rw [inv_mul_cancel₀ hnx, map_one]
      have hyx : y * x = 1 := by
        have hc : star x * x = algebraMap K ℍ[K, a, b] nx := by
          have h1 : star x * x = ((star x * x).re : ℍ[K, a, b]) :=
            QuaternionAlgebra.star_mul_eq_coe x
          have h2' : (star x * x).re = nx := by
            rw [hnx_def]
            simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
              QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star,
              QuaternionAlgebra.imK_star]
            ring
          rw [h1, h2']; rfl
        calc y * x = nx⁻¹ • (star x * x) := by
              dsimp only [y]; exact Algebra.smul_mul_assoc _ _ _
          _ = nx⁻¹ • algebraMap K ℍ[K, a, b] nx := by rw [hc]
          _ = algebraMap K ℍ[K, a, b] (nx⁻¹ * nx) := by rw [Algebra.smul_def, map_mul]
          _ = 1 := by rw [inv_mul_cancel₀ hnx, map_one]
      exact ⟨⟨x, y, hxy, hyx⟩, rfl⟩
  have h23 : (∀ x : ℍ[K, a, b], (x * star x).re = 0 → x = 0) ↔
      ∀ u v : K, u ^ 2 - a * v ^ 2 ≠ b := by
    constructor
    · intro haniso u v huv
      have h0 : ((⟨u, v, 1, 0⟩ : ℍ[K, a, b]) * star ⟨u, v, 1, 0⟩).re = 0 := by
        rw [quat_normSq_eq]; linear_combination huv
      have := congrArg QuaternionAlgebra.imJ (haniso ⟨u, v, 1, 0⟩ h0)
      exact one_ne_zero this
    · intro hno x hx
      by_contra hxne
      rw [quat_normSq_eq] at hx
      set c := x.imJ ^ 2 - a * x.imK ^ 2
      by_cases hc : c = 0
      · have h1 : x.re ^ 2 - a * x.imI ^ 2 = 0 := by linear_combination hx + b * hc
        have hex_r : ∃ r : K, r ≠ 0 ∧ r ^ 2 = a := by
          by_cases hk : x.imK ≠ 0
          · exact ⟨x.imJ / x.imK, fun h0 => ha (by
                have hj : x.imJ = 0 := (div_eq_zero_iff.mp h0).resolve_right hk
                have : a * x.imK ^ 2 = 0 := by linear_combination -hc + hj * x.imJ
                exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hk)),
              by field_simp [hk]; linear_combination hc⟩
          · push Not at hk
            have hj : x.imJ = 0 := by
              have : x.imJ ^ 2 = 0 := by linear_combination hc + a * hk * x.imK
              exact sq_eq_zero_iff.mp this
            have hi : x.imI ≠ 0 := fun hi0 => hxne (by
              have hre : x.re = 0 := by
                have : x.re ^ 2 = 0 := by linear_combination h1 + a * hi0 * x.imI
                exact sq_eq_zero_iff.mp this
              ext <;> assumption)
            exact ⟨x.re / x.imI, fun h0 => ha (by
                have hre : x.re = 0 := (div_eq_zero_iff.mp h0).resolve_right hi
                have : a * x.imI ^ 2 = 0 := by linear_combination -h1 + hre * x.re
                exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hi)),
              by field_simp [hi]; linear_combination h1⟩
        obtain ⟨r, hr0, hr2⟩ := hex_r
        apply hno ((b + 1) / 2) ((b - 1) / (2 * r))
        have h2r : 2 * r ≠ 0 := mul_ne_zero h2 hr0
        field_simp [h2, h2r]
        linear_combination (b - 1) ^ 2 * hr2
      · apply hno ((x.re * x.imJ - a * x.imI * x.imK) / c)
          ((x.re * x.imK - x.imI * x.imJ) / c)
        field_simp [hc]
        linear_combination c * hx
  have h34 : (∀ u v : K, u ^ 2 - a * v ^ 2 ≠ b) ↔
      ¬ Nonempty (ℍ[K, a, b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) := by
    constructor
    · intro hno ⟨e⟩
      have hdiv : IsDivisionRingProp ℍ[K, a, b] := h12.mpr (h23.mpr hno)
      let e00 : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, 0]
      let e11 : Matrix (Fin 2) (Fin 2) K := !![0, 0; 0, 1]
      have h00 : e.symm e00 ≠ 0 := fun h0 => by
        have := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) (by simpa using congrArg e h0)
        exact one_ne_zero this
      have h11 : e.symm e11 ≠ 0 := fun h0 => by
        have := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 1) (by simpa using congrArg e h0)
        exact one_ne_zero this
      have hmul0 : e.symm e00 * e.symm e11 = 0 := by
        rw [← map_mul]
        have : e00 * e11 = 0 := by
          ext r c; fin_cases r <;> fin_cases c <;>
            simp [e00, e11, Matrix.mul_apply, Fin.sum_univ_two]
        rw [this, map_zero]
      obtain ⟨u, hu⟩ := hdiv.right (e.symm e00) h00
      have := congrArg (fun z => (u⁻¹ : ℍ[K, a, b]ˣ).val * z) hmul0
      exact h11 (by simpa [← mul_assoc, ← hu] using this)
    · intro hnsplit u v huv
      exact hnsplit ⟨quatSplitEquiv h2 ha hb huv⟩
  exact ⟨h12, h12.trans h23, (h12.trans h23).trans h34⟩

/-- **2-torsion, symmetry, and Hilbert-symbol bilinearity in `BrauerGroup K`:**
`[ℍ[K, a, b₁]] ^ 2 = 1`, `[ℍ[K, a, b₁]] = [ℍ[K, b₁, a]]`, and
`[ℍ[K, a, b₁ * b₂]] = [ℍ[K, a, b₁]] * [ℍ[K, a, b₂]]`. -/
theorem quaternionAlgebra_brauer_two_torsion_and_bilinear {K : Type u} [Field K] {a b₁ b₂ : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    let _ : IsSimpleRing ℍ[K, a, b₁] := (quaternionAlgebra_csa_and_norm_mul h2 ha hb₁).left
    let _ : Algebra.IsCentral K ℍ[K, a, b₁] :=
      (quaternionAlgebra_csa_and_norm_mul h2 ha hb₁).right.left
    let _ : IsSimpleRing ℍ[K, a, b₂] := (quaternionAlgebra_csa_and_norm_mul h2 ha hb₂).left
    let _ : Algebra.IsCentral K ℍ[K, a, b₂] :=
      (quaternionAlgebra_csa_and_norm_mul h2 ha hb₂).right.left
    let _ : IsSimpleRing ℍ[K, b₁, a] := (quaternionAlgebra_csa_and_norm_mul h2 hb₁ ha).left
    let _ : Algebra.IsCentral K ℍ[K, b₁, a] :=
      (quaternionAlgebra_csa_and_norm_mul h2 hb₁ ha).right.left
    let _ : IsSimpleRing ℍ[K, a, b₁ * b₂] :=
      (quaternionAlgebra_csa_and_norm_mul h2 ha (mul_ne_zero hb₁ hb₂)).left
    let _ : Algebra.IsCentral K ℍ[K, a, b₁ * b₂] :=
      (quaternionAlgebra_csa_and_norm_mul h2 ha (mul_ne_zero hb₁ hb₂)).right.left
    brauerClass K ℍ[K, a, b₁] ^ 2 = 1 ∧
      brauerClass K ℍ[K, a, b₁] = brauerClass K ℍ[K, b₁, a] ∧
      brauerClass K ℍ[K, a, b₁ * b₂] = brauerClass K ℍ[K, a, b₁] * brauerClass K ℍ[K, a, b₂] := by
  let _ : IsSimpleRing ℍ[K, a, b₁] := (quaternionAlgebra_csa_and_norm_mul h2 ha hb₁).left
  let _ : Algebra.IsCentral K ℍ[K, a, b₁] :=
    (quaternionAlgebra_csa_and_norm_mul h2 ha hb₁).right.left
  let _ : IsSimpleRing ℍ[K, a, b₂] := (quaternionAlgebra_csa_and_norm_mul h2 ha hb₂).left
  let _ : Algebra.IsCentral K ℍ[K, a, b₂] :=
    (quaternionAlgebra_csa_and_norm_mul h2 ha hb₂).right.left
  let _ : IsSimpleRing ℍ[K, b₁, a] := (quaternionAlgebra_csa_and_norm_mul h2 hb₁ ha).left
  let _ : Algebra.IsCentral K ℍ[K, b₁, a] :=
    (quaternionAlgebra_csa_and_norm_mul h2 hb₁ ha).right.left
  let _ : IsSimpleRing ℍ[K, a, b₁ * b₂] :=
    (quaternionAlgebra_csa_and_norm_mul h2 ha (mul_ne_zero hb₁ hb₂)).left
  let _ : Algebra.IsCentral K ℍ[K, a, b₁ * b₂] :=
    (quaternionAlgebra_csa_and_norm_mul h2 ha (mul_ne_zero hb₁ hb₂)).right.left
  have htor : brauerClass K ℍ[K, a, b₁] ^ 2 = 1 := by
    have hinv : brauerClass K ℍ[K, a, b₁] = (brauerClass K ℍ[K, a, b₁])⁻¹ :=
      Quotient.sound (isBrauerEquivalent_of_algEquiv QuaternionAlgebra.starAe)
    rw [sq]
    conv_lhs => arg 2; rw [hinv]
    exact mul_inv_cancel _
  have hsym : brauerClass K ℍ[K, a, b₁] = brauerClass K ℍ[K, b₁, a] := by
    let eSwap : ℍ[K, a, b₁] ≃ₐ[K] ℍ[K, b₁, a] :=
      { toFun := fun x => ⟨x.re, x.imJ, x.imI, -x.imK⟩
        invFun := fun y => ⟨y.re, y.imJ, y.imI, -y.imK⟩
        left_inv := fun x => by ext <;> simp
        right_inv := fun y => by ext <;> simp
        map_mul' := fun x y => by
          ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
            QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring
        map_add' := fun _ _ => QuaternionAlgebra.ext rfl rfl rfl (neg_add _ _)
        map_smul' := fun c x => by ext <;> simp }
    exact Quotient.sound (isBrauerEquivalent_of_algEquiv eSwap)
  have hbil : brauerClass K ℍ[K, a, b₁ * b₂] =
      brauerClass K ℍ[K, a, b₁] * brauerClass K ℍ[K, a, b₂] := by
    let i₁ : ℍ[K, a, b₁] := ⟨0, 1, 0, 0⟩
    let j₁ : ℍ[K, a, b₁] := ⟨0, 0, 1, 0⟩
    let i₂ : ℍ[K, a, b₂] := ⟨0, 1, 0, 0⟩
    let j₂ : ℍ[K, a, b₂] := ⟨0, 0, 1, 0⟩
    let k₂ : ℍ[K, a, b₂] := ⟨0, 0, 0, 1⟩
    have hi1sq : i₁ * i₁ = algebraMap K _ a := by
      ext <;> simp [i₁, QuaternionAlgebra.algebraMap_eq]
    have hj1sq : j₁ * j₁ = algebraMap K _ b₁ := by
      ext <;> simp [j₁, QuaternionAlgebra.algebraMap_eq]
    have hj2sq : j₂ * j₂ = algebraMap K _ b₂ := by
      ext <;> simp [j₂, QuaternionAlgebra.algebraMap_eq]
    have hk2sq : k₂ * k₂ = algebraMap K _ (-(a * b₂)) := by
      ext <;> simp [k₂, QuaternionAlgebra.algebraMap_eq]
    have hji1 : j₁ * i₁ = -(i₁ * j₁) := by ext <;> simp [i₁, j₁]
    have hkj2 : k₂ * j₂ = -(j₂ * k₂) := by ext <;> simp [j₂, k₂]
    let I₁ : TensorProduct K ℍ[K, a, b₁] ℍ[K, a, b₂] := i₁ ⊗ₜ[K] (1 : ℍ[K, a, b₂])
    let J₁ : TensorProduct K ℍ[K, a, b₁] ℍ[K, a, b₂] := j₁ ⊗ₜ[K] j₂
    let I₂ : TensorProduct K ℍ[K, a, b₁] ℍ[K, a, b₂] := (1 : ℍ[K, a, b₁]) ⊗ₜ[K] j₂
    let J₂ : TensorProduct K ℍ[K, a, b₁] ℍ[K, a, b₂] := i₁ ⊗ₜ[K] k₂
    have hI1 : I₁ * I₁ = algebraMap K _ a := by
      dsimp only [I₁]
      rw [Algebra.TensorProduct.tmul_mul_tmul, hi1sq, one_mul, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
    have hJ1 : J₁ * J₁ = algebraMap K _ (b₁ * b₂) := by
      dsimp only [J₁]
      rw [Algebra.TensorProduct.tmul_mul_tmul, hj1sq, hj2sq, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        Algebra.TensorProduct.one_def, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
        smul_smul, mul_comm b₂ b₁]
    have hJI1 : J₁ * I₁ = -(I₁ * J₁) := by
      dsimp only [I₁, J₁]
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        hji1, mul_one, one_mul, TensorProduct.neg_tmul]
    have hI2 : I₂ * I₂ = algebraMap K _ b₂ := by
      dsimp only [I₂]
      rw [Algebra.TensorProduct.tmul_mul_tmul, hj2sq, one_mul, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, TensorProduct.tmul_smul]
    have hJ2 : J₂ * J₂ = algebraMap K _ (-(a ^ 2 * b₂)) := by
      have hscalar : -(a * b₂) * a = -(a ^ 2 * b₂) := by ring
      dsimp only [J₂]
      rw [Algebra.TensorProduct.tmul_mul_tmul, hi1sq, hk2sq, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        Algebra.TensorProduct.one_def, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
        smul_smul, hscalar]
    have hJI2 : J₂ * I₂ = -(I₂ * J₂) := by
      dsimp only [I₂, J₂]
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        hkj2, mul_one, one_mul, TensorProduct.tmul_neg]
    let φ₁ : ℍ[K, a, b₁ * b₂] →ₐ[K] TensorProduct K ℍ[K, a, b₁] ℍ[K, a, b₂] :=
      quatLift I₁ J₁ hI1 hJ1 hJI1
    let φ₂ : ℍ[K, b₂, -(a ^ 2 * b₂)] →ₐ[K] TensorProduct K ℍ[K, a, b₁] ℍ[K, a, b₂] :=
      quatLift I₂ J₂ hI2 hJ2 hJI2
    have hcomm_gens : I₁ * I₂ = I₂ * I₁ ∧ I₁ * J₂ = J₂ * I₁ ∧
        J₁ * I₂ = I₂ * J₁ ∧ J₁ * J₂ = J₂ * J₁ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [I₁, I₂]
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul, mul_one, one_mul]
      · dsimp only [I₁, J₂]
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_one]
      · dsimp only [J₁, I₂]
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul]
      · dsimp only [J₁, J₂]
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          hji1, hkj2, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    have hcomm_all : ∀ x y, Commute (φ₁ x) (φ₂ y) := by
      intro x y
      have h12 : Commute I₁ I₂ := hcomm_gens.left
      have h12' : Commute I₁ J₂ := hcomm_gens.right.left
      have h21 : Commute J₁ I₂ := hcomm_gens.right.right.left
      have h22 : Commute J₁ J₂ := hcomm_gens.right.right.right
      have hK1_I2 : Commute (I₁ * J₁) I₂ := h12.mul_left h21
      have hK1_J2 : Commute (I₁ * J₁) J₂ := h12'.mul_left h22
      have hI1_K2 : Commute I₁ (I₂ * J₂) := h12.mul_right h12'
      have hJ1_K2 : Commute J₁ (I₂ * J₂) := h21.mul_right h22
      have hK1_K2 : Commute (I₁ * J₁) (I₂ * J₂) := hK1_I2.mul_right hK1_J2
      change Commute (algebraMap K _ x.re + x.imI • I₁ + x.imJ • J₁ + x.imK • (I₁ * J₁))
        (algebraMap K _ y.re + y.imI • I₂ + y.imJ • J₂ + y.imK • (I₂ * J₂))
      have hsm : ∀ {u v : TensorProduct K ℍ[K, a, b₁] ℍ[K, a, b₂]} (c : K),
          Commute u v → Commute (c • u) v := fun c h => h.smul_left c
      have hsmr : ∀ {u v : TensorProduct K ℍ[K, a, b₁] ℍ[K, a, b₂]} (c : K),
          Commute u v → Commute u (c • v) := fun c h => h.smul_right c
      have halg : ∀ (c : K) (v : TensorProduct K ℍ[K, a, b₁] ℍ[K, a, b₂]),
          Commute (algebraMap K _ c) v := Algebra.commutes
      have halgr : ∀ (u : TensorProduct K ℍ[K, a, b₁] ℍ[K, a, b₂]) (c : K),
          Commute u (algebraMap K _ c) := fun u c => (halg c u).symm
      refine (((halg _ _).add_left (hsm _ ?_)).add_left (hsm _ ?_)).add_left (hsm _ ?_)
      · exact (((halgr _ _).add_right (hsmr _ h12)).add_right (hsmr _ h12')).add_right
          (hsmr _ hI1_K2)
      · exact (((halgr _ _).add_right (hsmr _ h21)).add_right (hsmr _ h22)).add_right
          (hsmr _ hJ1_K2)
      · exact (((halgr _ _).add_right (hsmr _ hK1_I2)).add_right (hsmr _ hK1_J2)).add_right
          (hsmr _ hK1_K2)
    let Φ : TensorProduct K ℍ[K, a, b₁ * b₂] ℍ[K, b₂, -(a ^ 2 * b₂)] →ₐ[K]
        TensorProduct K ℍ[K, a, b₁] ℍ[K, a, b₂] :=
      Algebra.TensorProduct.lift φ₁ φ₂ hcomm_all
    have hna2b2 : -(a ^ 2 * b₂) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 ha) hb₂)
    have : IsSimpleRing ℍ[K, b₂, -(a ^ 2 * b₂)] :=
      (quaternionAlgebra_csa_and_norm_mul h2 hb₂ hna2b2).left
    have : IsSimpleRing (TensorProduct K ℍ[K, a, b₁ * b₂] ℍ[K, b₂, -(a ^ 2 * b₂)]) :=
      isSimpleRing_tensorProduct
    have : IsSimpleRing (TensorProduct K ℍ[K, a, b₁] ℍ[K, a, b₂]) :=
      isSimpleRing_tensorProduct
    have hΦ_inj : Function.Injective Φ := Φ.toRingHom.injective
    have hdim : Module.finrank K
        (TensorProduct K ℍ[K, a, b₁ * b₂] ℍ[K, b₂, -(a ^ 2 * b₂)]) =
        Module.finrank K (TensorProduct K ℍ[K, a, b₁] ℍ[K, a, b₂]) := by
      rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct,
        QuaternionAlgebra.finrank_eq_four, QuaternionAlgebra.finrank_eq_four,
        QuaternionAlgebra.finrank_eq_four, QuaternionAlgebra.finrank_eq_four]
    let eΦ : TensorProduct K ℍ[K, a, b₁ * b₂] ℍ[K, b₂, -(a ^ 2 * b₂)] ≃ₐ[K]
        TensorProduct K ℍ[K, a, b₁] ℍ[K, a, b₂] :=
      AlgEquiv.ofBijective Φ
        ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hΦ_inj⟩
    let eSplit : ℍ[K, b₂, -(a ^ 2 * b₂)] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K :=
      quatSplitEquiv (u := 0) (v := a) h2 hb₂ hna2b2 (by ring)
    apply Quotient.sound
    refine ⟨2, 1, by decide, one_ne_zero, ⟨?_⟩⟩
    exact (((tensorMatrixEquivMatrix 2).symm.trans
      (Algebra.TensorProduct.congr AlgEquiv.refl eSplit.symm)).trans eΦ).trans
      (matrixOneEquiv K _).symm
  exact ⟨htor, hsym, hbil⟩

/-- **Hamilton's rational quaternions `ℍ[ℚ]`** form a central simple algebra over `ℚ` whose class
in Mathlib's `BrauerGroup ℚ` is nontrivial (`≠ 1`). -/
theorem hamiltonRatQuat_brauer_ne_one :
    IsSimpleRing ℍ[ℚ] ∧
      Algebra.IsCentral ℚ ℍ[ℚ] ∧
      ∀ (_ : IsSimpleRing ℍ[ℚ]) (_ : Algebra.IsCentral ℚ ℍ[ℚ]),
        brauerClass ℚ ℍ[ℚ] ≠ 1 := by
  have h2 : (2 : ℚ) ≠ 0 := by decide
  have hm1 : (-1 : ℚ) ≠ 0 := by decide
  obtain ⟨hsimp, hcent, _⟩ := quaternionAlgebra_csa_and_norm_mul h2 hm1 hm1
  refine ⟨hsimp, hcent, fun _ _ h1 => ?_⟩
  obtain ⟨n, hn, ⟨e⟩⟩ :=
    (brauerGroup_ops_and_eq_one_iff (K := ℚ) ℍ[ℚ] ℚ).right.right.right.mp h1
  have hdim : 4 = n * n := by
    have := e.toLinearEquiv.finrank_eq
    rw [QuaternionAlgebra.finrank_eq_four, finrank_matrix_eq, Module.finrank_self, mul_one] at this
    exact this
  have hn2 : n = 2 := by nlinarith
  subst hn2
  have hdiv : IsDivisionRingProp ℍ[ℚ] := ⟨inferInstance, fun x hx => isUnit_iff_ne_zero.mpr hx⟩
  exact ((quaternionAlgebra_four_way_dichotomy h2 hm1 hm1).right.right.mp hdiv) ⟨e⟩

/-- Helper for Albert's theorem: any split quaternion algebra `ℍ[K, r, s]` with `u² - r v² = s`
contains a nonzero pure square-zero element. -/
private theorem quat_exists_pure_nilp_of_split {K : Type u} [Field K] {r s u v : K}
    (h2 : (2 : K) ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (huv : u ^ 2 - r * v ^ 2 = s) :
    ∃ p : ℍ[K, r, s], p ≠ 0 ∧ p.re = 0 ∧ p * p = 0 := by
  let e := quatSplitEquiv h2 hr hs huv
  let p : ℍ[K, r, s] := e.symm !![0, 1; 0, 0]
  have hp_ne : p ≠ 0 := fun h0 => by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1)
      (by simpa [p] using congrArg e h0)
    exact one_ne_zero this
  have hp_sq0 : p * p = 0 := by
    apply e.injective; rw [map_mul, map_zero]
    simp only [p, AlgEquiv.apply_symm_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hp_re : p.re = 0 := by
    by_contra hre
    have hchar : p * p = (2 * p.re) • p - algebraMap K ℍ[K, r, s] (p * star p).re := by
      rw [QuaternionAlgebra.algebraMap_eq, quat_normSq_eq]
      ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_sub,
        QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
        QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
        QuaternionAlgebra.imK_smul, smul_eq_mul] <;> ring
    rw [hp_sq0] at hchar
    have h2re : 2 * p.re ≠ 0 := mul_ne_zero h2 hre
    have hi0 : p.imI = 0 := (mul_eq_zero.mp (by
      have h := congrArg QuaternionAlgebra.imI hchar
      simp only [QuaternionAlgebra.imI_zero, QuaternionAlgebra.imI_sub, QuaternionAlgebra.imI_smul,
        QuaternionAlgebra.algebraMap_eq, sub_zero, smul_eq_mul] at h
      exact h.symm)).resolve_left h2re
    have hj0 : p.imJ = 0 := (mul_eq_zero.mp (by
      have h := congrArg QuaternionAlgebra.imJ hchar
      simp only [QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imJ_smul,
        QuaternionAlgebra.algebraMap_eq, sub_zero, smul_eq_mul] at h
      exact h.symm)).resolve_left h2re
    have hk0 : p.imK = 0 := (mul_eq_zero.mp (by
      have h := congrArg QuaternionAlgebra.imK hchar
      simp only [QuaternionAlgebra.imK_zero, QuaternionAlgebra.imK_sub, QuaternionAlgebra.imK_smul,
        QuaternionAlgebra.algebraMap_eq, sub_zero, smul_eq_mul] at h
      exact h.symm)).resolve_left h2re
    have hsq0 : p.re ^ 2 = 0 := by
      have h := congrArg QuaternionAlgebra.re hp_sq0
      simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_zero, hi0, hj0, hk0] at h
      linear_combination h
    exact hre (sq_eq_zero_iff.mp hsq0)
  exact ⟨p, hp_ne, hp_re, hp_sq0⟩

/-- **A. A. Albert's (1932) 6-variable biquaternion quadratic form**
`(a u₀² + b u₁² - a b u₂²) - (c u₃² + d u₄² - c d u₅²)` comparing squares of pure quaternions in
`ℍ[K, a, b]` and `ℍ[K, c, d]`. -/
@[expose] def albertBiquatForm {K : Type u} [CommRing K] (a b c d : K) (u : Fin 6 → K) : K :=
  a * u 0 ^ 2 + b * u 1 ^ 2 - a * b * u 2 ^ 2 -
    c * u 3 ^ 2 - d * u 4 ^ 2 + c * d * u 5 ^ 2

/-- **Albert's Biquaternion Division Criterion (1932, `iff`):** for `(2 : K) ≠ 0` and
`a, b, c, d ≠ 0`, the central simple biquaternion algebra `ℍ[K, a, b] ⊗_K ℍ[K, c, d]` is a
division ring iff `albertBiquatForm a b c d` is anisotropic over `K`. -/
theorem albert_biquaternion_division_iff {K : Type u} [Field K] {a b c d : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    IsDivisionRingProp (TensorProduct K ℍ[K, a, b] ℍ[K, c, d]) ↔
      ∀ u : Fin 6 → K, albertBiquatForm a b c d u = 0 → u = 0 := by
  have : IsSimpleRing ℍ[K, a, b] := (quaternionAlgebra_csa_and_norm_mul h2 ha hb).left
  have : Algebra.IsCentral K ℍ[K, a, b] := (quaternionAlgebra_csa_and_norm_mul h2 ha hb).right.left
  have : IsSimpleRing ℍ[K, c, d] := (quaternionAlgebra_csa_and_norm_mul h2 hc hd).left
  have : Algebra.IsCentral K ℍ[K, c, d] := (quaternionAlgebra_csa_and_norm_mul h2 hc hd).right.left
  have hfin1 : Module.finrank K ℍ[K, a, b] = 4 := QuaternionAlgebra.finrank_eq_four a 0 b
  have hfin2 : Module.finrank K ℍ[K, c, d] = 4 := QuaternionAlgebra.finrank_eq_four c 0 d
  have hfinT : Module.finrank K (TensorProduct K ℍ[K, a, b] ℍ[K, c, d]) = 16 := by
    rw [Module.finrank_tensorProduct, hfin1, hfin2]
  have : IsSimpleRing (TensorProduct K ℍ[K, a, b] ℍ[K, c, d]) := isSimpleRing_tensorProduct
  have : Algebra.IsCentral K (TensorProduct K ℍ[K, a, b] ℍ[K, c, d]) := isCentral_tensorProduct
  constructor
  · -- `(→)`: An isotropic vector `u ≠ 0` gives pure quaternions `p, q` with `p² = q²`,
    -- yielding a zero divisor `(p ⊗ 1 - 1 ⊗ q)(p ⊗ 1 + 1 ⊗ q) = 0`.
    intro hdiv u hu
    by_contra hune
    let p : ℍ[K, a, b] := ⟨0, u 0, u 1, u 2⟩
    let q : ℍ[K, c, d] := ⟨0, u 3, u 4, u 5⟩
    have hp_sq : p * p = algebraMap K (ℍ[K, a, b])
        (a * u 0 ^ 2 + b * u 1 ^ 2 - a * b * u 2 ^ 2) := by
      rw [QuaternionAlgebra.algebraMap_eq]
      ext <;> simp only [p, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring
    have hq_sq : q * q = algebraMap K (ℍ[K, c, d])
        (c * u 3 ^ 2 + d * u 4 ^ 2 - c * d * u 5 ^ 2) := by
      rw [QuaternionAlgebra.algebraMap_eq]
      ext <;> simp only [q, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring
    have hs_eq : a * u 0 ^ 2 + b * u 1 ^ 2 - a * b * u 2 ^ 2 =
        c * u 3 ^ 2 + d * u 4 ^ 2 - c * d * u 5 ^ 2 := by
      dsimp only [albertBiquatForm] at hu; linear_combination hu
    -- Helper: in a division ring `T`, `x * y = 0 → x = 0 ∨ y = 0`.
    have hdom : ∀ x y : TensorProduct K (ℍ[K, a, b]) (ℍ[K, c, d]),
        x * y = 0 → x = 0 ∨ y = 0 := fun x y hxy => by
      by_cases hx : x = 0
      · exact Or.inl hx
      · right; obtain ⟨ux, hux⟩ := hdiv.right x hx
        have := congrArg (fun z =>
          (ux⁻¹ : (TensorProduct K (ℍ[K, a, b]) (ℍ[K, c, d]))ˣ).val * z) hxy
        simpa [← mul_assoc, ← hux] using this
    let x₁ : TensorProduct K (ℍ[K, a, b]) (ℍ[K, c, d]) :=
      p ⊗ₜ[K] (1 : ℍ[K, c, d]) - (1 : ℍ[K, a, b]) ⊗ₜ[K] q
    let x₂ : TensorProduct K (ℍ[K, a, b]) (ℍ[K, c, d]) :=
      p ⊗ₜ[K] (1 : ℍ[K, c, d]) + (1 : ℍ[K, a, b]) ⊗ₜ[K] q
    have hprod0 : x₁ * x₂ = 0 := by
      dsimp only [x₁, x₂]
      rw [sub_mul, mul_add, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, hp_sq, hq_sq, ← hs_eq]
      simp only [mul_one, one_mul]
      have heq : (algebraMap K (ℍ[K, a, b])
          (a * u 0 ^ 2 + b * u 1 ^ 2 - a * b * u 2 ^ 2)) ⊗ₜ[K]
            (1 : ℍ[K, c, d]) =
          (1 : ℍ[K, a, b]) ⊗ₜ[K]
            (algebraMap K (ℍ[K, c, d]) (a * u 0 ^ 2 + b * u 1 ^ 2 - a * b * u 2 ^ 2)) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul]
      rw [heq]
      abel
    have hlin_zero : ∀ (r : ℍ[K, a, b]) (s : ℍ[K, c, d]), r.re = 0 → s.re = 0 →
        r ⊗ₜ[K] (1 : ℍ[K, c, d]) + (1 : ℍ[K, a, b]) ⊗ₜ[K] s = 0 → r = 0 ∧ s = 0 := by
      intro r s hr hs h0
      let α₁ : ℍ[K, a, b] →ₗ[K] K :=
        { toFun := fun z => z.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let α₂ : ℍ[K, c, d] →ₗ[K] K :=
        { toFun := fun z => z.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let ψ₂ : TensorProduct K (ℍ[K, a, b]) (ℍ[K, c, d]) →ₗ[K] ℍ[K, c, d] :=
        TensorProduct.lift (LinearMap.lsmul K (ℍ[K, c, d]) |>.comp α₁)
      let ψ₁ : TensorProduct K (ℍ[K, a, b]) (ℍ[K, c, d]) →ₗ[K] ℍ[K, a, b] :=
        TensorProduct.lift
          { toFun := fun z₁ => α₂.smulRight z₁
            map_add' := fun x y => LinearMap.ext fun w => smul_add (α₂ w) x y
            map_smul' := fun k x => LinearMap.ext fun w => by
              simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, RingHom.id_apply]
              exact smul_comm (α₂ w) k x }
      have hs0 : s = 0 := by
        have h := congrArg ψ₂ h0
        simp only [map_add, map_zero, ψ₂, TensorProduct.lift.tmul, LinearMap.comp_apply,
          LinearMap.lsmul_apply, α₁, LinearMap.coe_mk, AddHom.coe_mk, hr, map_zero,
          LinearMap.zero_apply, zero_add, QuaternionAlgebra.re_one, one_smul] at h
        exact h
      have hr0 : r = 0 := by
        have h := congrArg ψ₁ h0
        simp only [map_add, map_zero, ψ₁, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smulRight_apply, α₂, hs, zero_smul, add_zero, QuaternionAlgebra.re_one,
          one_smul] at h
        exact h
      exact ⟨hr0, hs0⟩
    rcases hdom x₁ x₂ hprod0 with h1 | h2'
    · have hneg : p ⊗ₜ[K] (1 : ℍ[K, c, d]) + (1 : ℍ[K, a, b]) ⊗ₜ[K] (-q) = 0 := by
        simpa [x₁, TensorProduct.tmul_neg, sub_eq_add_neg] using h1
      obtain ⟨hp0, hq0⟩ := hlin_zero p (-q) rfl (by simp [q]) hneg
      have hq0' : q = 0 := neg_eq_zero.mp hq0
      apply hune; funext i; fin_cases i
      · exact congrArg QuaternionAlgebra.imI hp0
      · exact congrArg QuaternionAlgebra.imJ hp0
      · exact congrArg QuaternionAlgebra.imK hp0
      · exact congrArg QuaternionAlgebra.imI hq0'
      · exact congrArg QuaternionAlgebra.imJ hq0'
      · exact congrArg QuaternionAlgebra.imK hq0'
    · obtain ⟨hp0, hq0⟩ := hlin_zero p q rfl rfl h2'
      apply hune; funext i; fin_cases i
      · exact congrArg QuaternionAlgebra.imI hp0
      · exact congrArg QuaternionAlgebra.imJ hp0
      · exact congrArg QuaternionAlgebra.imK hp0
      · exact congrArg QuaternionAlgebra.imI hq0
      · exact congrArg QuaternionAlgebra.imJ hq0
      · exact congrArg QuaternionAlgebra.imK hq0
  · -- `(←)`: If `albertBiquatForm` is anisotropic, both quaternion factors are division rings, and
    -- if the biquaternion tensor product is not a division ring then Wedderburn yields an `8`-dim
    -- `K`-module `V` (`dim_{Q₁} V = 2`), producing an explicit nonzero zero of `albertBiquatForm`.
    intro haniso
    have hpure_sq : ∀ {r s : K} (p : ℍ[K, r, s]), p.re = 0 →
        p * p = algebraMap K (ℍ[K, r, s])
          (r * p.imI ^ 2 + s * p.imJ ^ 2 - r * s * p.imK ^ 2) := fun p hp => by
      rw [QuaternionAlgebra.algebraMap_eq]
      ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, hp] <;> ring
    have hQ1_div : IsDivisionRingProp ℍ[K, a, b] := by
      refine (quaternionAlgebra_four_way_dichotomy h2 ha hb).right.left.mpr fun u v huv => ?_
      obtain ⟨p, hp_ne, hp_re, hp_sq0⟩ := quat_exists_pure_nilp_of_split h2 ha hb huv
      have hal0 : albertBiquatForm a b c d ![p.imI, p.imJ, p.imK, 0, 0, 0] = 0 := by
        have h := congrArg QuaternionAlgebra.re (hp_sq0.symm.trans (hpure_sq p hp_re))
        simp only [QuaternionAlgebra.re_zero, QuaternionAlgebra.algebraMap_eq] at h
        simp only [albertBiquatForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -h
      have hu0 := haniso _ hal0
      exact hp_ne (by ext
                      · exact hp_re
                      · exact congrFun hu0 0
                      · exact congrFun hu0 1
                      · exact congrFun hu0 2)
    have hQ2_div : IsDivisionRingProp ℍ[K, c, d] := by
      refine (quaternionAlgebra_four_way_dichotomy h2 hc hd).right.left.mpr fun u v huv => ?_
      obtain ⟨q, hq_ne, hq_re, hq_sq0⟩ := quat_exists_pure_nilp_of_split h2 hc hd huv
      have hal0 : albertBiquatForm a b c d ![0, 0, 0, q.imI, q.imJ, q.imK] = 0 := by
        have h := congrArg QuaternionAlgebra.re (hq_sq0.symm.trans (hpure_sq q hq_re))
        simp only [QuaternionAlgebra.re_zero, QuaternionAlgebra.algebraMap_eq] at h
        simp only [albertBiquatForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination h
      have hu0 := haniso _ hal0
      exact hq_ne (by ext
                      · exact hq_re
                      · exact congrFun hu0 3
                      · exact congrFun hu0 4
                      · exact congrFun hu0 5)
    have hc_nsq : ∀ r : K, r ^ 2 ≠ c := fun r hr => by
      have hno := (quaternionAlgebra_four_way_dichotomy h2 hc hd).right.left.mp hQ2_div
      have hr0 : r ≠ 0 := fun h0 => hc (by rw [h0, zero_pow (by decide)] at hr; exact hr.symm)
      apply hno ((d + 1) / 2) ((d - 1) / (2 * r))
      have h2r : 2 * r ≠ 0 := mul_ne_zero h2 hr0
      field_simp [h2, h2r]
      linear_combination (d - 1) ^ 2 * hr
    -- Equip `ℍ[K, a, b`] with `DivisionRing` so `Module.finrank (ℍ[K, a, b]) V = 2`.
    let _ := Classical.decEq (ℍ[K, a, b])
    have hQ1_inv : ∀ x : ℍ[K, a, b], x ≠ 0 → ∃ y : ℍ[K, a, b], x * y = 1 :=
      fun x hx => by
        obtain ⟨u, hu⟩ := hQ1_div.right x hx
        exact ⟨u.inv, hu ▸ u.val_inv⟩
    let instDivQ1 : DivisionRing (ℍ[K, a, b]) :=
      { (inferInstance : Ring (ℍ[K, a, b])) with
        inv := fun x => if h : x = 0 then 0 else Classical.choose (hQ1_inv x h)
        exists_pair_ne := hQ1_div.left.exists_pair_ne
        mul_inv_cancel := fun x hx => by
          change x * (if h : x = 0 then 0 else Classical.choose (hQ1_inv x h)) = 1
          simp only [hx, ↓reduceDIte]
          exact Classical.choose_spec (hQ1_inv x hx)
        inv_zero := by
          change (if h : (0 : ℍ[K, a, b]) = 0 then 0 else Classical.choose (hQ1_inv 0 h)) = 0
          simp only [↓reduceDIte]
        nnqsmul := _
        qsmul := _ }
    -- Apply Wedderburn to `T`: `T ≃ₐ[K] M_n(Δ)` with `n ^ 2 * finrank K Δ = 16`.
    obtain ⟨Δ, instΔ, instAlgΔ, n, hn1, _, hΔfd, ⟨eT⟩⟩ :=
      wedderburn_csa_structure (K := K) (A := TensorProduct K ℍ[K, a, b] ℍ[K, c, d])
    let : DivisionRing Δ := instΔ
    let : Algebra K Δ := instAlgΔ
    
    by_cases hn_eq1 : n = 1
    · -- `n = 1`: `T ≃ₐ[K] M_1(Δ) ≃ₐ[K] Δ` IS a division ring!
      subst hn_eq1
      let e1 : TensorProduct K (ℍ[K, a, b]) (ℍ[K, c, d]) ≃ₐ[K] Δ := eT.trans
        { toFun := fun M => M 0 0
          invFun := fun x => Matrix.of fun _ _ => x
          left_inv := fun M => by ext i j; fin_cases i; fin_cases j; rfl
          right_inv := fun _ => rfl
          map_mul' := fun M N => by simp [Matrix.mul_apply]
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      refine ⟨inferInstance, fun x hx => ?_⟩
      have hx' : e1 x ≠ 0 := fun h0 => hx (e1.injective (by simpa using h0))
      refine ⟨⟨x, e1.symm (e1 x)⁻¹, ?_, ?_⟩, rfl⟩
      · apply e1.injective; simp [mul_inv_cancel₀ hx']
      · apply e1.injective; simp [inv_mul_cancel₀ hx']
    · -- `n ≥ 2`: construct an `8`-dimensional `K`-vector space `V` with left `T`-action.
      exfalso
      have hdim_eq : n * n * Module.finrank K Δ = 16 := by
        have h := eT.toLinearEquiv.finrank_eq
        rw [hfinT, finrank_matrix_eq] at h
        linarith
      have hΔpos : 1 ≤ Module.finrank K Δ := Module.finrank_pos
      have hn_cases : (n = 2 ∧ Module.finrank K Δ = 4) ∨ (n = 4 ∧ Module.finrank K Δ = 1) := by
        have hn_le4 : n ≤ 4 := by nlinarith
        have hn_ge2 : 2 ≤ n := by omega
        interval_cases n
        · left; exact ⟨rfl, by omega⟩
        · omega
        · right; exact ⟨rfl, by omega⟩
      let m : ℕ := if n = 2 then 1 else 2
      have hmn : m * n * Module.finrank K Δ = 8 := by
        rcases hn_cases with ⟨rfl, h4⟩ | ⟨rfl, h1⟩
        · simp [m, h4]
        · simp [m, h1]
      let V : Type u := Fin m → Fin n → Δ
      let instModTV : Module (TensorProduct K (ℍ[K, a, b]) (ℍ[K, c, d])) V :=
        { smul := fun t v k => (eT t).mulVec (v k)
          one_smul := fun v => funext fun k => by
            change (eT 1).mulVec (v k) = v k; rw [map_one, Matrix.one_mulVec]
          mul_smul := fun t₁ t₂ v => funext fun k => by
            change (eT (t₁ * t₂)).mulVec (v k) = (eT t₁).mulVec ((eT t₂).mulVec (v k))
            rw [map_mul, Matrix.mulVec_mulVec]
          smul_zero := fun t => funext fun k => by
            change (eT t).mulVec 0 = 0; exact Matrix.mulVec_zero _
          smul_add := fun t v w => funext fun k => by
            change (eT t).mulVec (v k + w k) = (eT t).mulVec (v k) + (eT t).mulVec (w k)
            exact Matrix.mulVec_add _ _ _
          add_smul := fun t₁ t₂ v => funext fun k => by
            change (eT (t₁ + t₂)).mulVec (v k) = (eT t₁).mulVec (v k) + (eT t₂).mulVec (v k)
            rw [map_add, Matrix.add_mulVec]
          zero_smul := fun v => funext fun k => by
            change (eT 0).mulVec (v k) = 0; rw [map_zero, Matrix.zero_mulVec] }
      have : IsScalarTower K (TensorProduct K (ℍ[K, a, b]) (ℍ[K, c, d])) V :=
        { smul_assoc := fun r t v => by
            ext k i
            change ((eT (r • t)).mulVec (v k)) i = r • ((eT t).mulVec (v k)) i
            rw [map_smul, Matrix.smul_mulVec]; rfl }
      let instModQ1V : Module (ℍ[K, a, b]) V :=
        Module.compHom V (Algebra.TensorProduct.includeLeft :
          ℍ[K, a, b] →ₐ[K] TensorProduct K (ℍ[K, a, b]) (ℍ[K, c, d])).toRingHom
      have : IsScalarTower K (ℍ[K, a, b]) V :=
        { smul_assoc := fun r q v => by
            change ((r • q) ⊗ₜ[K] (1 : ℍ[K, c, d])) • v =
              r • ((q ⊗ₜ[K] (1 : ℍ[K, c, d])) • v)
            rw [← TensorProduct.smul_tmul', smul_assoc] }
      have hfinKV : Module.finrank K V = 8 := by
        simp only [V, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
        linarith
      have : FiniteDimensional (ℍ[K, a, b]) V :=
        Module.Finite.of_restrictScalars_finite K (ℍ[K, a, b]) V
      have hfinQ1V : Module.finrank (ℍ[K, a, b]) V = 2 := by
        have h := Module.finrank_mul_finrank K (ℍ[K, a, b]) V
        rw [hfin1, hfinKV] at h; omega
      let i₂ : ℍ[K, c, d] := ⟨0, 1, 0, 0⟩
      let j₂ : ℍ[K, c, d] := ⟨0, 0, 1, 0⟩
      let act2 (q : ℍ[K, c, d]) (v : V) : V := ((1 : ℍ[K, a, b]) ⊗ₜ[K] q) • v
      have hact2_Q1 : ∀ (q₁ : ℍ[K, a, b]) (q₂ : ℍ[K, c, d]) (v : V),
          act2 q₂ (q₁ • v) = q₁ • act2 q₂ v := fun q₁ q₂ v => by
        change ((1 : ℍ[K, a, b]) ⊗ₜ[K] q₂) • ((q₁ ⊗ₜ[K] (1 : ℍ[K, c, d])) • v) =
          (q₁ ⊗ₜ[K] (1 : ℍ[K, c, d])) • (((1 : ℍ[K, a, b]) ⊗ₜ[K] q₂) • v)
        rw [← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul]
        simp only [one_mul, mul_one]
      have hact2_mul : ∀ (q₂ q₂' : ℍ[K, c, d]) (v : V),
          act2 (q₂ * q₂') v = act2 q₂ (act2 q₂' v) := fun q₂ q₂' v => by
        change ((1 : ℍ[K, a, b]) ⊗ₜ[K] (q₂ * q₂')) • v =
          ((1 : ℍ[K, a, b]) ⊗ₜ[K] q₂) • (((1 : ℍ[K, a, b]) ⊗ₜ[K] q₂') • v)
        rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      have hact2_add :
          ∀ (q₂ : ℍ[K, c, d]) (v w : V), act2 q₂ (v + w) = act2 q₂ v + act2 q₂ w :=
        fun q₂ v w => smul_add _ v w
      have hact2_scal : ∀ (r : K) (v : V),
          act2 (algebraMap K (ℍ[K, c, d]) r) v = (algebraMap K (ℍ[K, a, b]) r) • v :=
        fun r v => by
          change ((1 : ℍ[K, a, b]) ⊗ₜ[K] algebraMap K (ℍ[K, c, d]) r) • v =
            ((algebraMap K (ℍ[K, a, b]) r) ⊗ₜ[K] (1 : ℍ[K, c, d])) • v
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            TensorProduct.smul_tmul]
      have hi2_sq : i₂ * i₂ = algebraMap K (ℍ[K, c, d]) c := by ext <;> simp [i₂]
      have hj2_sq : j₂ * j₂ = algebraMap K (ℍ[K, c, d]) d := by ext <;> simp [j₂]
      have hji2 : j₂ * i₂ = -(i₂ * j₂) := by ext <;> simp [i₂, j₂]
      have hV_nt : Nontrivial V :=
        Module.nontrivial_of_finrank_pos (R := K) (by omega : 0 < Module.finrank K V)
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
      -- Case 1: `act2 i₂ v₀ = q • v₀` for some `q ∈ ℍ[K, a, b`.]
      by_cases hdep : ∃ q : ℍ[K, a, b], act2 i₂ v₀ = q • v₀
      · obtain ⟨q, hq⟩ := hdep
        have hq2_eq : q * q = algebraMap K (ℍ[K, a, b]) c := by
          have h1 : act2 (i₂ * i₂) v₀ = (q * q) • v₀ := by
            rw [hact2_mul, hq, hact2_Q1, hq, mul_smul]
          rw [hi2_sq, hact2_scal] at h1
          have hsub : (q * q - algebraMap K (ℍ[K, a, b]) c) • v₀ = 0 := by
            rw [sub_smul, sub_eq_zero]; exact h1.symm
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)
        have hq_re : q.re = 0 := by
          by_contra hre
          have him : (2 * q.re) * q.imI = 0 ∧ (2 * q.re) * q.imJ = 0 ∧ (2 * q.re) * q.imK = 0 := by
            refine ⟨?_, ?_, ?_⟩
            · have h := congrArg QuaternionAlgebra.imI hq2_eq
              simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.algebraMap_eq] at h
              linear_combination h
            · have h := congrArg QuaternionAlgebra.imJ hq2_eq
              simp only [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.algebraMap_eq] at h
              linear_combination h
            · have h := congrArg QuaternionAlgebra.imK hq2_eq
              simp only [QuaternionAlgebra.imK_mul, QuaternionAlgebra.algebraMap_eq] at h
              linear_combination h
          have h2re : 2 * q.re ≠ 0 := mul_ne_zero h2 hre
          have hi0 := (mul_eq_zero.mp him.left).resolve_left h2re
          have hj0 := (mul_eq_zero.mp him.right.left).resolve_left h2re
          have hk0 := (mul_eq_zero.mp him.right.right).resolve_left h2re
          have hsq : q.re ^ 2 = c := by
            have h := congrArg QuaternionAlgebra.re hq2_eq
            simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.algebraMap_eq,
              hi0, hj0, hk0] at h
            linear_combination h
          exact hc_nsq q.re hsq
        have hal0 : albertBiquatForm a b c d ![q.imI, q.imJ, q.imK, 1, 0, 0] = 0 := by
          have h := congrArg QuaternionAlgebra.re (hq2_eq.symm.trans (hpure_sq q hq_re))
          simp only [QuaternionAlgebra.algebraMap_eq] at h
          simp only [albertBiquatForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linear_combination -h
        have h10 := congrFun (haniso _ hal0) 3
        exact one_ne_zero h10
      · -- Case 2: `{v₀, act2 i₂ v₀}` is a `ℍ[K, a, b`-basis] of `V`.
        let w₀ : V := act2 i₂ v₀
        have hind : LinearIndependent (ℍ[K, a, b]) ![v₀, w₀] := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          rw [Fin.sum_univ_two] at hg
          by_cases hg1 : g 1 = 0
          · rw [hg1, zero_smul, add_zero] at hg
            have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hv₀
            intro i; fin_cases i <;> assumption
          · exfalso
            apply hdep
            refine ⟨-((g 1)⁻¹ * g 0), ?_⟩
            have h1 : g 1 • w₀ = (-g 0) • v₀ := by
              rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
            have h2' := congrArg ((g 1)⁻¹ • ·) h1
            rw [smul_smul, inv_mul_cancel₀ hg1, one_smul, smul_smul, mul_neg] at h2'
            exact h2'
        let basV : Module.Basis (Fin 2) (ℍ[K, a, b]) V :=
          basisOfLinearIndependentOfCardEqFinrank hind (by simp [hfinQ1V])
        let α : ℍ[K, a, b] := basV.repr (act2 j₂ v₀) 0
        let β : ℍ[K, a, b] := basV.repr (act2 j₂ v₀) 1
        have hj2v : act2 j₂ v₀ = α • v₀ + β • w₀ := by
          have h := (basV.sum_repr (act2 j₂ v₀)).symm
          rw [Fin.sum_univ_two] at h
          simpa [basV, α, β] using h
        have hj2w : act2 j₂ w₀ = (-(algebraMap K (ℍ[K, a, b]) c * β)) • v₀ + (-α) • w₀ := by
          have hneg : act2 j₂ w₀ = -act2 i₂ (act2 j₂ v₀) := by
            change act2 j₂ (act2 i₂ v₀) = -act2 i₂ (act2 j₂ v₀)
            rw [← hact2_mul, hji2]
            change ((1 : ℍ[K, a, b]) ⊗ₜ[K] (-(i₂ * j₂))) • v₀ =
              -(((1 : ℍ[K, a, b]) ⊗ₜ[K] i₂) • (((1 : ℍ[K, a, b]) ⊗ₜ[K] j₂) • v₀))
            rw [TensorProduct.tmul_neg, neg_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
              one_mul]
          rw [hneg, hj2v, hact2_add, hact2_Q1, hact2_Q1]
          have hi2w : act2 i₂ w₀ = (algebraMap K (ℍ[K, a, b]) c) • v₀ := by
            change act2 i₂ (act2 i₂ v₀) = _; rw [← hact2_mul, hi2_sq, hact2_scal]
          rw [hi2w, smul_smul, neg_add, ← neg_smul, ← neg_smul, add_comm]
          congr 2; rw [Algebra.commutes]
        have hdd : act2 j₂ (act2 j₂ v₀) = (algebraMap K (ℍ[K, a, b]) d) • v₀ := by
          rw [← hact2_mul, hj2_sq, hact2_scal]
        have hrel : (α * α - algebraMap K (ℍ[K, a, b]) c * (β * β) -
              algebraMap K (ℍ[K, a, b]) d) • v₀ +
            (α * β - β * α) • w₀ = 0 := by
          have hexp : act2 j₂ (act2 j₂ v₀) =
              (α * α - algebraMap K (ℍ[K, a, b]) c * (β * β)) • v₀ +
                (α * β - β * α) • w₀ := by
            conv_lhs => rw [hj2v]
            rw [hact2_add, hact2_Q1, hact2_Q1, hj2v, hj2w, smul_add, smul_add,
              smul_smul, smul_smul, smul_smul, smul_smul, mul_neg, mul_neg,
              ← mul_assoc, ← Algebra.commutes c β, mul_assoc]
            rw [sub_smul, sub_smul, neg_smul, neg_smul]
            abel
          rw [hdd] at hexp
          have hsub : (α * α - algebraMap K (ℍ[K, a, b]) c * (β * β)) • v₀ +
              (α * β - β * α) • w₀ - (algebraMap K (ℍ[K, a, b]) d) • v₀ = 0 :=
            sub_eq_zero.mpr hexp.symm
          rw [sub_smul]
          abel_nf at hsub ⊢
          exact hsub
        have hlin0 := Fintype.linearIndependent_iff.mp hind
          ![α * α - algebraMap K (ℍ[K, a, b]) c * (β * β) - algebraMap K (ℍ[K, a, b]) d,
            α * β - β * α]
          (by simpa [Fin.sum_univ_two] using hrel)
        have hαβ_eq : α * α - algebraMap K (ℍ[K, a, b]) c * (β * β) =
            algebraMap K (ℍ[K, a, b]) d :=
          sub_eq_zero.mp (hlin0 0)
        have hαβ_comm : α * β = β * α := sub_eq_zero.mp (hlin0 1)
        by_cases hβ_scal : β.imI = 0 ∧ β.imJ = 0 ∧ β.imK = 0
        · let y := β.re
          have hβ_eq : β = algebraMap K (ℍ[K, a, b]) y := by
            ext <;> simp [y, hβ_scal.left, hβ_scal.right.left, hβ_scal.right.right]
          have hα2 : α * α = algebraMap K (ℍ[K, a, b]) (c * y ^ 2 + d) := by
            have h1 : α * α = algebraMap K (ℍ[K, a, b]) d +
                algebraMap K (ℍ[K, a, b]) c * (β * β) := eq_add_of_sub_eq hαβ_eq
            rw [h1, hβ_eq, ← map_mul, ← map_mul, ← map_add, sq, add_comm]
          have hα_re : α.re = 0 := by
            by_contra hre
            have h2re : 2 * α.re ≠ 0 := mul_ne_zero h2 hre
            have hi0 : α.imI = 0 := (mul_eq_zero.mp (by
              have h := congrArg QuaternionAlgebra.imI hα2
              simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.algebraMap_eq] at h
              linear_combination h)).resolve_left h2re
            have hj0 : α.imJ = 0 := (mul_eq_zero.mp (by
              have h := congrArg QuaternionAlgebra.imJ hα2
              simp only [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.algebraMap_eq] at h
              linear_combination h)).resolve_left h2re
            have hk0 : α.imK = 0 := (mul_eq_zero.mp (by
              have h := congrArg QuaternionAlgebra.imK hα2
              simp only [QuaternionAlgebra.imK_mul, QuaternionAlgebra.algebraMap_eq] at h
              linear_combination h)).resolve_left h2re
            have hsq : α.re ^ 2 - c * y ^ 2 = d := by
              have h := congrArg QuaternionAlgebra.re hα2
              simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.algebraMap_eq,
              hi0, hj0, hk0] at h
              linear_combination h
            exact (quaternionAlgebra_four_way_dichotomy h2 hc hd).right.left.mp hQ2_div α.re y hsq
          have hal0 : albertBiquatForm a b c d ![α.imI, α.imJ, α.imK, y, 1, 0] = 0 := by
            have h := congrArg QuaternionAlgebra.re (hα2.symm.trans (hpure_sq α hα_re))
            simp only [QuaternionAlgebra.algebraMap_eq] at h
            simp only [albertBiquatForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            linear_combination -h
          exact one_ne_zero (congrFun (haniso _ hal0) 4)
        · let p : ℍ[K, a, b] := ⟨0, β.imI, β.imJ, β.imK⟩
          have hp_ne : p ≠ 0 := fun h0 => hβ_scal ⟨congrArg QuaternionAlgebra.imI h0,
            congrArg QuaternionAlgebra.imJ h0, congrArg QuaternionAlgebra.imK h0⟩
          have hαp_comm : α * p = p * α := by
            have hβ_dec : β = algebraMap K (ℍ[K, a, b]) β.re + p := by ext <;> simp [p]
            rw [hβ_dec, mul_add, add_mul, Algebra.commutes β.re α] at hαβ_comm
            exact add_left_cancel hαβ_comm
          have hcross : α.imJ * p.imK = α.imK * p.imJ ∧
              α.imI * p.imK = α.imK * p.imI ∧ α.imI * p.imJ = α.imJ * p.imI := by
            have h1 := congrArg QuaternionAlgebra.imI hαp_comm
            have h2' := congrArg QuaternionAlgebra.imJ hαp_comm
            have h3 := congrArg QuaternionAlgebra.imK hαp_comm
            simp only [p, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
              QuaternionAlgebra.imK_mul] at h1 h2' h3
            refine ⟨?_, ?_, ?_⟩
            · have : (2 * b) * (α.imJ * β.imK - α.imK * β.imJ) = 0 := by linear_combination -h1
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hb))
            · have : (2 * a) * (α.imI * β.imK - α.imK * β.imI) = 0 := by linear_combination h2'
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 ha))
            · have : (2 : K) * (α.imI * β.imJ - α.imJ * β.imI) = 0 := by linear_combination h3
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
          have hex_x1 : ∃ x₁ : K, α.imI = x₁ * p.imI ∧ α.imJ = x₁ * p.imJ ∧ α.imK = x₁ * p.imK := by
            by_cases hi : p.imI ≠ 0
            · refine ⟨α.imI / p.imI, by field_simp [hi], ?_, ?_⟩
              · field_simp [hi]; linear_combination -hcross.right.right
              · field_simp [hi]; linear_combination -hcross.right.left
            · push Not at hi
              by_cases hj : p.imJ ≠ 0
              · refine ⟨α.imJ / p.imJ, ?_, by field_simp [hj], ?_⟩
                · rw [hi, mul_zero]
                  have : α.imI * p.imJ = 0 := by rw [hcross.right.right, hi, mul_zero]
                  exact (mul_eq_zero.mp this).resolve_right hj
                · field_simp [hj]; linear_combination -hcross.left
              · push Not at hj
                have hk : p.imK ≠ 0 :=
                  fun hk0 => hp_ne (by ext <;> [rfl; exact hi; exact hj; exact hk0])
                refine ⟨α.imK / p.imK, ?_, ?_, by field_simp [hk]⟩
                · rw [hi, mul_zero]
                  have : α.imI * p.imK = 0 := by rw [hcross.right.left, hi, mul_zero]
                  exact (mul_eq_zero.mp this).resolve_right hk
                · rw [hj, mul_zero]
                  have : α.imJ * p.imK = 0 := by rw [hcross.left, hj, mul_zero]
                  exact (mul_eq_zero.mp this).resolve_right hk
          obtain ⟨x₁, hxI, hxJ, hxK⟩ := hex_x1
          let x₀ := α.re
          let y₀ := β.re
          let t : K := a * p.imI ^ 2 + b * p.imJ ^ 2 - a * b * p.imK ^ 2
          have hα_dec : α = algebraMap K (ℍ[K, a, b]) x₀ + x₁ • p := by
            ext <;> simp [x₀, p, hxI, hxJ, hxK]
          have hβ_dec : β = algebraMap K (ℍ[K, a, b]) y₀ + p := by ext <;> simp [y₀, p]
          have hre_eq : (x₀ ^ 2 + t * x₁ ^ 2) - c * (y₀ ^ 2 + t) = d := by
            have h := congrArg QuaternionAlgebra.re hαβ_eq
            rw [hα_dec, hβ_dec] at h
            simp only [QuaternionAlgebra.re_sub, QuaternionAlgebra.re_mul,
              QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, smul_eq_mul,
              QuaternionAlgebra.algebraMap_eq, QuaternionAlgebra.imI_add,
              QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.imI_smul,
              QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
              QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
              QuaternionAlgebra.imK_mul] at h
            dsimp only [t, p] at h ⊢
            linear_combination h
          have him_eq : x₀ * x₁ = c * y₀ := by
            have h_all : (2 * (x₀ * x₁ - c * y₀)) • p = 0 := by
              have h1 : α * α - algebraMap K (ℍ[K, a, b]) c * (β * β) =
                  algebraMap K (ℍ[K, a, b]) ((x₀ ^ 2 + t * x₁ ^ 2) - c * (y₀ ^ 2 + t)) +
                    (2 * (x₀ * x₁ - c * y₀)) • p := by
                rw [hα_dec, hβ_dec]
                ext <;> simp only [QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
                  QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub, QuaternionAlgebra.re_mul,
                  QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
                  QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
                  QuaternionAlgebra.imK_add, QuaternionAlgebra.re_smul, smul_eq_mul,
                  QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
                  QuaternionAlgebra.imK_smul, QuaternionAlgebra.algebraMap_eq, t, p] <;> ring
              rw [h1, hre_eq] at hαβ_eq
              exact add_left_cancel (by simpa using hαβ_eq :
                algebraMap K (ℍ[K, a, b]) d + _ = algebraMap K (ℍ[K, a, b]) d + 0)
            have hcoeff : 2 * (x₀ * x₁ - c * y₀) = 0 := (smul_eq_zero.mp h_all).resolve_right hp_ne
            exact sub_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_left h2)
          let s : K := x₁ ^ 2 - c
          let u : Fin 6 → K := ![s * p.imI, s * p.imJ, s * p.imK, y₀ * x₁ - x₀, x₁, 1]
          have hal0 : albertBiquatForm a b c d u = 0 := by
            have hal_id : albertBiquatForm a b c d u =
                (x₁ ^ 2 - c) * ((x₀ ^ 2 + t * x₁ ^ 2) - c * (y₀ ^ 2 + t) - d) -
                  (x₀ * x₁ - c * y₀) ^ 2 := by
              simp only [albertBiquatForm, u, s, t, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val]
              ring
            rw [hal_id, hre_eq, him_eq]; ring
          exact one_ne_zero (congrFun (haniso u hal0) 5)

/-! ### 4. Trivial Brauer groups (`IsAlgClosed`, finite fields) and Frobenius (1878) -/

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

/-- Every finite field has trivial Brauer group. -/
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
        (isCentral_iff_forall_comm.mp hDcent d).mp fun a => (littleWedderburn D).mul_comm d a
      let eDK : K ≃ₐ[K] D :=
        AlgEquiv.ofBijective (Algebra.ofId K D) ⟨(algebraMap K D).injective, hsurj⟩
      exact (brauerGroup_ops_and_eq_one_iff (K := K) A K).right.right.right.mpr
        ⟨n, hn, ⟨e.trans eDK.symm.mapMatrix⟩⟩
  rw [h1 x, h1 y]


/-! #### Real-closed fields (`IsRealClosed`), `QuadraticAlgebra R (-1) 0`, and Frobenius (1878) -/

/-- In any semireal field `R`, `-1` is not a square (`∀ r : R, r ^ 2 ≠ -1 + 0 * r`), unlocking
Mathlib's computable `Field (QuadraticAlgebra R (-1) 0)` instance automatically. -/
instance instFactNotSqNegOne (R : Type u) [Field R] [IsSemireal R] :
    Fact (∀ r : R, r ^ 2 ≠ (-1 : R) + 0 * r) :=
  ⟨fun r hr => IsSemireal.not_isSumSq_neg_one R (by
    have h : (-1 : R) = r * r := by rw [← sq]; linear_combination -hr
    exact h ▸ IsSumSq.mul_self r)⟩

/-- Every real-closed field `R` (`IsRealClosed R`) carries a canonical linear order making it a
strictly ordered ring (`0 ≤ x ↔ IsSquare x`). -/
private theorem exists_linearOrder_of_isRealClosed (R : Type u) [Field R] [IsRealClosed R] :
    ∃ (instLO : LinearOrder R),
      let _ : LinearOrder R := instLO
      IsStrictOrderedRing R ∧ ∀ x : R, 0 ≤ x ↔ IsSquare x := by
  have hord : (Subsemiring.sumSq R).IsOrdering :=
    (Cslib.FieldTheory.NullstellensatzAndArtinSchreier.isRealClosed_unique_isOrdering R).left
  let _ : DecidablePred (· ∈ (Subsemiring.sumSq R).toAddSubmonoid) := Classical.decPred _
  let instLO : LinearOrder R :=
    LinearOrder.ofAddSubmonoid hord.isPreordering.isPointed hord.isSpanning
  let _ : LinearOrder R := instLO
  have _ : IsOrderedRing R := IsOrderedRing.ofSubsemiring hord.isPreordering.isPointed
  have _ : IsStrictOrderedRing R := IsOrderedRing.toIsStrictOrderedRing R
  exact ⟨instLO, inferInstance, fun _ => IsRealClosed.nonneg_iff_isSquare⟩

/-- **F. G. Frobenius's (1878) Complete Division-Algebra Classification over Every Real-Closed
Field `R` (`0 Real`):** every finite-dimensional associative division `R`-algebra `D` is
`R`-algebra isomorphic to strictly one of `R`, `QuadraticAlgebra R (-1) 0`, or Hamilton's
quaternions `ℍ[R]`, which are pairwise non-isomorphic. -/
theorem frobenius_real_closed_div_alg_classification {R : Type u} [Field R] [IsRealClosed R]
    (D : Type v) [DivisionRing D] [Algebra R D] [FiniteDimensional R D] :
    (Nonempty (D ≃ₐ[R] R) ∨
      Nonempty (D ≃ₐ[R] QuadraticAlgebra R (-1) 0) ∨
      Nonempty (D ≃ₐ[R] ℍ[R])) ∧
    IsDivisionRingProp ℍ[R] ∧
    ¬ Nonempty (R ≃ₐ[R] QuadraticAlgebra R (-1) 0) ∧
    ¬ Nonempty (R ≃ₐ[R] ℍ[R]) ∧
    ¬ Nonempty (QuadraticAlgebra R (-1) 0 ≃ₐ[R] ℍ[R]) := by
  obtain ⟨instLO, instSOR, h0le⟩ := exists_linearOrder_of_isRealClosed R
  let _ : LinearOrder R := instLO
  let _ : IsStrictOrderedRing R := instSOR
  have hR_sqrt : ∀ x : R, 0 ≤ x → ∃ y : R, y ^ 2 = x := fun x hx => by
    obtain ⟨y, hy⟩ := (h0le x).mp hx
    exact ⟨y, by rw [sq, hy]⟩
  let C := QuadraticAlgebra R (-1) 0
  let H := ℍ[R]
  have h2R : (2 : R) ≠ 0 := by norm_num
  have hm1R : (-1 : R) ≠ 0 := by norm_num
  have hC_ac : IsAlgClosed C :=
    Cslib.FieldTheory.NullstellensatzAndArtinSchreier.isAlgClosed_quadraticAlgebra_neg_one R
  have hfinC : Module.finrank R C = 2 := QuadraticAlgebra.finrank_eq_two (-1) 0
  have hfinH : Module.finrank R H = 4 := QuaternionAlgebra.finrank_eq_four (-1) 0 (-1)
  have : IsSimpleRing H := (quaternionAlgebra_csa_and_norm_mul h2R hm1R hm1R).left
  have hH_div : IsDivisionRingProp H :=
    (quaternionAlgebra_four_way_dichotomy h2R hm1R hm1R).left.mpr fun x hx =>
      quat_eq_zero_of_normSq_eq_zero hx
  -- Pairwise non-isomorphisms by comparing `finrank R` (`1`, `2`, `4`).
  have h12 : ¬ Nonempty (R ≃ₐ[R] C) := fun ⟨e⟩ => by
    have := e.toLinearEquiv.finrank_eq; rw [Module.finrank_self, hfinC] at this; omega
  have h14 : ¬ Nonempty (R ≃ₐ[R] H) := fun ⟨e⟩ => by
    have := e.toLinearEquiv.finrank_eq; rw [Module.finrank_self, hfinH] at this; omega
  have h24 : ¬ Nonempty (C ≃ₐ[R] H) := fun ⟨e⟩ => by
    have := e.toLinearEquiv.finrank_eq; rw [hfinC, hfinH] at this; omega
  refine ⟨?_, hH_div, h12, h14, h24⟩
  -- Helper: any element `x ∈ D \ R` generates an element `i ∈ R[x]` with `i ^ 2 = -1`.
  have hex_i_of_not_mem : ∀ x : D, x ∉ Set.range (algebraMap R D) →
      ∃ i : D, i ^ 2 = -1 ∧ x ∈ Algebra.adjoin R ({i} : Set D) := by
    intro x hx
    have hint : IsIntegral R x := Algebra.IsIntegral.isIntegral x
    let f := minpoly R x
    have hf_monic : f.Monic := minpoly.monic hint
    have hf_irr : Irreducible f := minpoly.irreducible hint
    have hf_deg_ge2 : 2 ≤ f.natDegree := by
      have hpos : 1 ≤ f.natDegree := minpoly.natDegree_pos hint
      by_contra hlt2
      have hdeg1 : f.natDegree = 1 := by omega
      have hlin : f = Polynomial.X + Polynomial.C (f.coeff 0) := by
        ext j
        match j with
        | 0 => simp
        | 1 =>
          rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero,
            ← hdeg1, hf_monic.coeff_natDegree]
        | j + 2 =>
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < j + 2),
            Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega),
            Polynomial.coeff_C_of_ne_zero (by omega), add_zero]
      have h0 : Polynomial.aeval x f = 0 := minpoly.aeval R x
      rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h0
      exact hx ⟨-f.coeff 0, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h0).symm⟩
    have hfc_deg : (f.map (algebraMap R C)).degree ≠ 0 := by
      have : (f.map (algebraMap R C)).natDegree = f.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (algebraMap R C).injective f
      exact fun h0 => by
        rw [show (0 : WithBot ℕ) = ↑(0 : ℕ) from rfl] at h0
        have hnd0 : (f.map (algebraMap R C)).natDegree = 0 :=
          Polynomial.natDegree_eq_of_degree_eq_some h0
        omega
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (f.map (algebraMap R C)) hfc_deg
    have hzim_ne : z.im ≠ 0 := fun h0 => by
      have hzr : z = algebraMap R C z.re := by
        rw [QuadraticAlgebra.algebraMap_eq]; exact QuadraticAlgebra.ext rfl h0
      rw [Polynomial.IsRoot.def, hzr, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hz
      have hfr : f.eval z.re = 0 := (algebraMap R C).injective (by simpa using hz)
      have hdvd : Polynomial.X - Polynomial.C z.re ∣ f := Polynomial.dvd_iff_isRoot.mpr hfr
      rcases hf_irr.dvd_iff.mp hdvd with hu | hassoc
      · have := Polynomial.natDegree_eq_zero_of_isUnit hu; simp at this
      · obtain ⟨u, hu⟩ := hassoc
        have hdu : u.val.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
        have hdeg_eq : f.natDegree = 1 := by
          have hnd := congrArg Polynomial.natDegree hu
          rw [Polynomial.natDegree_mul hf_monic.ne_zero u.ne_zero,
            Polynomial.natDegree_X_sub_C, hdu] at hnd
          omega
        omega
    let q : Polynomial R := Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X +
      Polynomial.C (z.re ^ 2 + z.im ^ 2)
    have hq_monic : q.Monic := by
      have hdeg1 :
          (Polynomial.C (2 * z.re) * Polynomial.X - Polynomial.C (z.re ^ 2 + z.im ^ 2)).degree <
          (Polynomial.X ^ 2 : Polynomial R).degree := by
        refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _)
            (by rw [Polynomial.degree_X_pow]; norm_num)
        · exact lt_of_le_of_lt Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; norm_num)
      have hsub : q = Polynomial.X ^ 2 - (Polynomial.C (2 * z.re) * Polynomial.X -
          Polynomial.C (z.re ^ 2 + z.im ^ 2)) := by dsimp only [q]; ring
      rw [hsub]
      exact (Polynomial.monic_X_pow 2).sub_of_left hdeg1
    let conj : QuadraticAlgebra R (-1) 0 ≃ₐ[R] QuadraticAlgebra R (-1) 0 :=
      QuadraticAlgebra.starAlgEquiv
    have hq_map : q.map (algebraMap R C) = (Polynomial.X - Polynomial.C z) *
        (Polynomial.X - Polynomial.C (conj z)) := by
      let z' : QuadraticAlgebra R (-1) 0 := z
      have h1 : z' + conj z' =
          algebraMap R (QuadraticAlgebra R (-1) 0) (2 * z'.re) := by
        ext <;> simp only [conj, QuadraticAlgebra.starAlgEquiv_apply, QuadraticAlgebra.re_add,
          QuadraticAlgebra.im_add, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
          QuadraticAlgebra.algebraMap_eq, QuadraticAlgebra.re_C, QuadraticAlgebra.im_C] <;> ring
      have h2 : z' * conj z' =
          algebraMap R (QuadraticAlgebra R (-1) 0) (z'.re ^ 2 + z'.im ^ 2) := by
        ext <;> simp only [conj, QuadraticAlgebra.starAlgEquiv_apply, QuadraticAlgebra.re_mul,
          QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
          QuadraticAlgebra.algebraMap_eq, QuadraticAlgebra.re_C, QuadraticAlgebra.im_C] <;> ring
      dsimp only [q]
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C]
      change Polynomial.X ^ 2 -
        Polynomial.C (algebraMap R (QuadraticAlgebra R (-1) 0) (2 * z'.re)) * Polynomial.X +
        Polynomial.C (algebraMap R (QuadraticAlgebra R (-1) 0) (z'.re ^ 2 + z'.im ^ 2)) =
        (Polynomial.X - Polynomial.C z') * (Polynomial.X - Polynomial.C (conj z'))
      rw [← h1, ← h2, map_add, map_mul]
      ring
    have hz_bar : (f.map (algebraMap R C)).eval (conj z) = 0 := by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, ← AlgEquiv.coe_toAlgHom,
        Polynomial.aeval_algHom_apply conj.toAlgHom z f, Polynomial.aeval_def,
        ← Polynomial.eval_map, hz, map_zero]
    have hq_dvd_f : q ∣ f := by
      have hq_dvd_C : q.map (algebraMap R C) ∣ f.map (algebraMap R C) := by
        rw [hq_map]
        have hz_ne : z ≠ conj z := fun h => hzim_ne (by
          have := congrArg QuadraticAlgebra.im h
          change z.im = (star (z : QuadraticAlgebra R (-1) 0)).im at this
          rw [QuadraticAlgebra.im_star] at this
          linarith)
        have hd1 : Polynomial.X - Polynomial.C z ∣ f.map (algebraMap R C) :=
          Polynomial.dvd_iff_isRoot.mpr hz
        have hd2 : Polynomial.X - Polynomial.C (conj z) ∣ f.map (algebraMap R C) :=
          Polynomial.dvd_iff_isRoot.mpr hz_bar
        exact IsCoprime.mul_dvd (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hz_ne))) hd1 hd2
      have hrem : (f %ₘ q).map (algebraMap R C) = 0 := by
        rw [Polynomial.map_modByMonic (algebraMap R C) hq_monic]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd (hq_monic.map _)).mpr hq_dvd_C
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hq_monic).mp
        (Polynomial.map_injective _ (algebraMap R C).injective (by simpa using hrem))
    have hqx0 : Polynomial.aeval x q = 0 := by
      rcases hf_irr.dvd_iff.mp hq_dvd_f with hu | hassoc
      · exfalso
        have hqdeg : q.natDegree = 2 := by
          rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap R C).injective q, hq_map,
            Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero
              (Polynomial.monic_X_sub_C _).ne_zero,
            Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
        have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
      · obtain ⟨u, hu⟩ := hassoc
        have h := congrArg (Polynomial.aeval x) hu
        rw [map_mul, minpoly.aeval R x, zero_mul] at h
        exact h.symm
    let i : D := z.im⁻¹ • (x - algebraMap R D z.re)
    have hi2 : i ^ 2 = -1 := by
      have h1 : (x - algebraMap R D z.re) ^ 2 = -(algebraMap R D (z.im ^ 2)) := by
        have hq_exp :
            x ^ 2 - algebraMap R D (2 * z.re) * x + algebraMap R D (z.re ^ 2 + z.im ^ 2) = 0 := by
          simpa [q, map_add, map_sub, map_mul, map_pow] using hqx0
        have hcomm : x * algebraMap R D z.re = algebraMap R D z.re * x :=
          (Algebra.commutes z.re x).symm
        calc (x - algebraMap R D z.re) ^ 2
            = x ^ 2 - (x * algebraMap R D z.re + algebraMap R D z.re * x) +
                (algebraMap R D z.re) ^ 2 := by rw [sq, sq, sq, sub_mul, mul_sub, mul_sub]; abel
          _ = x ^ 2 - algebraMap R D (2 * z.re) * x + algebraMap R D (z.re ^ 2) := by
                rw [hcomm, ← two_mul, map_mul, map_ofNat, mul_assoc, ← map_pow]
          _ = -(algebraMap R D (z.im ^ 2)) := by
                rw [map_add] at hq_exp
                exact eq_neg_of_add_eq_zero_left (by rw [add_assoc]; exact hq_exp)
      dsimp only [i]
      rw [smul_pow, h1, smul_neg, Algebra.smul_def, ← map_mul, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 hzim_ne), map_one]
    have hx_mem : x ∈ Algebra.adjoin R ({i} : Set D) := by
      have hx_eq : x = algebraMap R D z.re + z.im • i := by
        dsimp only [i]
        rw [smul_smul, mul_inv_cancel₀ hzim_ne, one_smul, add_sub_cancel]
      rw [hx_eq]
      exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.smul_mem _ (Algebra.subset_adjoin rfl) _)
    exact ⟨i, hi2, hx_mem⟩
  have hcentral_C : ∀ {E : Type v} [DivisionRing E] [Algebra R E] [FiniteDimensional R E]
      (i : E), i ^ 2 = -1 → (∀ y : E, i * y = y * i) → Nonempty (E ≃ₐ[R] C) := by
    intro E _ _ _ i hi2 hicomm
    let φ : C →ₐ[R] E := QuadraticAlgebra.lift ⟨i, by
      rw [← sq, hi2, zero_smul, add_zero, neg_smul, one_smul]⟩
    let instAlgCE : Algebra C E := φ.toRingHom.toAlgebra' fun z y => by
      change (z.re • (1 : E) + z.im • i) * y = y * (z.re • (1 : E) + z.im • i)
      rw [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hicomm y]
    have : IsScalarTower R C E :=
      { smul_assoc := fun r z y => by
          change φ (r • z) * y = r • (φ z * y)
          rw [map_smul, Algebra.smul_mul_assoc] }
    have : FiniteDimensional C E := Module.Finite.of_restrictScalars_finite R C E
    have hbij : Function.Bijective φ :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral (k := C) (K := E)
    exact ⟨(AlgEquiv.ofBijective φ hbij).symm⟩
  -- Now classify `D`!
  by_cases hD_eq_R : ∀ x : D, x ∈ Set.range (algebraMap R D)
  · left
    let eRD : D ≃ₐ[R] R := (AlgEquiv.ofBijective (Algebra.ofId R D)
      ⟨(algebraMap R D).injective, hD_eq_R⟩).symm
    exact ⟨eRD⟩
  · push Not at hD_eq_R
    obtain ⟨x₀, hx₀⟩ := hD_eq_R
    obtain ⟨i, hi2, _⟩ := hex_i_of_not_mem x₀ hx₀
    by_cases hi_cent : ∀ y : D, i * y = y * i
    · right; left
      obtain ⟨eDC⟩ := hcentral_C i hi2 hi_cent
      exact ⟨eDC⟩
    · -- `i` is non-central: split `D = D⁺ ⊕ D⁻` under involution `y ↦ -i * y * i`!
      right; right
      push Not at hi_cent
      obtain ⟨y₀, hy₀⟩ := hi_cent
      let Dplus : Subalgebra R D := Subalgebra.centralizer R ({i} : Set D)
      let instDivDp : DivisionRing Dplus :=
        { (inferInstance : Ring Dplus) with
          inv := fun x => ⟨x.val⁻¹, by
            rw [Subalgebra.mem_centralizer_iff]
            intro a ha
            rw [Set.mem_singleton_iff] at ha; subst a
            by_cases hx : x.val = 0
            · simp [hx]
            · have hxi : i * x.val = x.val * i := x.property i rfl
              calc i * x.val⁻¹ = x.val⁻¹ * (x.val * i) * x.val⁻¹ := by
                    rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
                _ = x.val⁻¹ * (i * x.val) * x.val⁻¹ := by rw [hxi]
                _ = x.val⁻¹ * i := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hx, mul_one]⟩
          exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
          mul_inv_cancel := fun x hx => Subtype.ext (mul_inv_cancel₀ fun h0 => hx (Subtype.ext h0))
          inv_zero := Subtype.ext inv_zero
          nnqsmul := _
          qsmul := _ }
      have hi_mem : i ∈ Dplus := by rw [Subalgebra.mem_centralizer_iff]; rintro _ rfl; rfl
      have hDp_C : Nonempty (Dplus ≃ₐ[R] C) :=
        hcentral_C (⟨i, hi_mem⟩ : Dplus) (Subtype.ext hi2) fun y => Subtype.ext (y.property i rfl)
      obtain ⟨eDpC⟩ := hDp_C
      have hDp_eq : ∀ z : D, i * z = z * i → ∃ a b : R, z = algebraMap R D a + b • i :=
        fun z hz => by
        have hz_mem : z ∈ Dplus := by rw [Subalgebra.mem_centralizer_iff]; rintro _ rfl; exact hz
        let w : QuadraticAlgebra R (-1) 0 := eDpC ⟨z, hz_mem⟩
        have hCi : (eDpC ⟨i, hi_mem⟩ : QuadraticAlgebra R (-1) 0) = ⟨0, 1⟩ ∨
            (eDpC ⟨i, hi_mem⟩ : QuadraticAlgebra R (-1) 0) = ⟨0, -1⟩ := by
          have hsq : (eDpC ⟨i, hi_mem⟩ : QuadraticAlgebra R (-1) 0) *
              (eDpC ⟨i, hi_mem⟩ : QuadraticAlgebra R (-1) 0) =
              -(1 : QuadraticAlgebra R (-1) 0) := by
            change (eDpC ⟨i, hi_mem⟩) * (eDpC ⟨i, hi_mem⟩) = -1
            rw [← sq, ← map_pow]
            have : (⟨i, hi_mem⟩ : Dplus) ^ 2 = -1 := Subtype.ext hi2
            rw [this, map_neg, map_one]
          have hre := congrArg QuadraticAlgebra.re hsq
          have him := congrArg QuadraticAlgebra.im hsq
          let ci : QuadraticAlgebra R (-1) 0 := eDpC ⟨i, hi_mem⟩
          have hre' : ci.re * ci.re - ci.im * ci.im = -1 := by
            have h1 : (ci * ci).re = -1 := by
              simpa only [ci, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one] using hre
            simp only [QuadraticAlgebra.re_mul] at h1
            linear_combination h1
          have him' : ci.re * ci.im + ci.im * ci.re = 0 := by
            have h1 : (ci * ci).im = 0 := by
              simpa only [ci, QuadraticAlgebra.im_neg, QuadraticAlgebra.im_one, neg_zero] using him
            simp only [QuadraticAlgebra.im_mul] at h1
            linear_combination h1
          clear hre him
          rename' hre' => hre, him' => him
          have hre0 : (eDpC ⟨i, hi_mem⟩).re = 0 := by
            by_contra hne
            have him0 : (eDpC ⟨i, hi_mem⟩).im = 0 := by
              have hprod : (2 * (eDpC ⟨i, hi_mem⟩).re) * (eDpC ⟨i, hi_mem⟩).im = 0 := by
                linarith [him]
              exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero h2R hne)
            rw [him0] at hre; nlinarith [sq_nonneg (eDpC ⟨i, hi_mem⟩).re]
          rw [hre0] at hre
          have him1 : (eDpC ⟨i, hi_mem⟩).im = 1 ∨ (eDpC ⟨i, hi_mem⟩).im = -1 := by
            have : ((eDpC ⟨i, hi_mem⟩).im - 1) * ((eDpC ⟨i, hi_mem⟩).im + 1) = 0 := by nlinarith
            rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
          rcases him1 with h | h
          · left; exact QuadraticAlgebra.ext hre0 h
          · right; exact QuadraticAlgebra.ext hre0 h
        rcases hCi with hiC | hiC
        · refine ⟨w.re, w.im, ?_⟩
          have hw_eq : eDpC ⟨z, hz_mem⟩ = algebraMap R C w.re + w.im • eDpC ⟨i, hi_mem⟩ := by
            change w = algebraMap R (QuadraticAlgebra R (-1) 0) w.re +
              w.im • (eDpC ⟨i, hi_mem⟩ : QuadraticAlgebra R (-1) 0)
            rw [hiC, QuadraticAlgebra.algebraMap_eq]
            exact QuadraticAlgebra.ext
              (by change w.re = w.re + w.im * 0; ring)
              (by change w.im = 0 + w.im * 1; ring)
          have hback := congrArg (fun u => (eDpC.symm u).val) hw_eq
          simp only [AlgEquiv.symm_apply_apply, map_add, map_smul, AlgEquiv.commutes] at hback
          exact hback
        · refine ⟨w.re, -w.im, ?_⟩
          have hw_eq : eDpC ⟨z, hz_mem⟩ = algebraMap R C w.re + (-w.im) • eDpC ⟨i, hi_mem⟩ := by
            change w = algebraMap R (QuadraticAlgebra R (-1) 0) w.re +
              (-w.im) • (eDpC ⟨i, hi_mem⟩ : QuadraticAlgebra R (-1) 0)
            rw [hiC, QuadraticAlgebra.algebraMap_eq]
            exact QuadraticAlgebra.ext
              (by change w.re = w.re + (-w.im) * 0; ring)
              (by change w.im = 0 + (-w.im) * (-1); ring)
          have hback := congrArg (fun u => (eDpC.symm u).val) hw_eq
          simp only [AlgEquiv.symm_apply_apply, map_add, map_smul, AlgEquiv.commutes] at hback
          exact hback
      let j₀ : D := y₀ + i * y₀ * i
      have hi_mul_i : i * i = -1 := by rw [← sq, hi2]
      have hj0_ne : j₀ ≠ 0 := fun h0 => hy₀ (by
        have h1 : i * j₀ = 0 := by rw [h0, mul_zero]
        dsimp only [j₀] at h1
        rw [mul_add, ← mul_assoc, ← mul_assoc, hi_mul_i, neg_one_mul, neg_mul] at h1
        exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h1))
      have hij0 : i * j₀ = -(j₀ * i) := by
        dsimp only [j₀]
        rw [mul_add, add_mul, ← mul_assoc i (i * y₀), ← mul_assoc i i y₀, hi_mul_i, neg_one_mul,
          neg_mul, mul_assoc (i * y₀) i i, hi_mul_i, mul_neg_one, neg_add, neg_neg, add_comm]
      have hj0_sq_comm : i * (j₀ * j₀) = (j₀ * j₀) * i := by
        rw [← mul_assoc, hij0, neg_mul, mul_assoc, hij0, mul_neg, neg_neg, ← mul_assoc]
      obtain ⟨r, s, hr_eq⟩ := hDp_eq (j₀ * j₀) hj0_sq_comm
      have hs0 : s = 0 := by
        have hcomm_j : (j₀ * j₀) * j₀ = j₀ * (j₀ * j₀) := mul_assoc j₀ j₀ j₀
        rw [hr_eq, add_mul (algebraMap R D r), mul_add j₀, Algebra.commutes r j₀] at hcomm_j
        have h1 := add_left_cancel hcomm_j
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hij0, smul_neg] at h1
        have h2 : (2 * s) • (j₀ * i) = 0 := by
          have : s • (j₀ * i) + s • (j₀ * i) = 0 := eq_neg_iff_add_eq_zero.mp h1.symm
          rwa [← add_smul, ← two_mul] at this
        have hji_ne : j₀ * i ≠ 0 := mul_ne_zero hj0_ne (fun h => by
          have := congrArg (· ^ 2) h; rw [hi2, zero_pow (by decide)] at this
          exact neg_ne_zero.mpr one_ne_zero this)
        have h2s : 2 * s = 0 := (smul_eq_zero.mp h2).resolve_right hji_ne
        exact (mul_eq_zero.mp h2s).resolve_left h2R
      have hj0_sq : j₀ * j₀ = algebraMap R D r := by rw [hr_eq, hs0, zero_smul, add_zero]
      have hr_neg : r < 0 := by
        by_contra hge
        push Not at hge
        obtain ⟨t, ht⟩ := hR_sqrt r hge
        have hfac : (j₀ - algebraMap R D t) * (j₀ + algebraMap R D t) = 0 := by
          rw [sub_mul j₀, mul_add j₀, mul_add (algebraMap R D t), hj0_sq, ← Algebra.commutes t j₀,
            ← map_mul, ← sq, ht]
          abel
        have hnot_scalar : ∀ s : R, j₀ ≠ algebraMap R D s := fun s hjs => by
          have h := hij0
          rw [hjs, ← Algebra.commutes s i, ← Algebra.smul_def] at h
          have h2 : (2 * s) • i = 0 := by
            have : s • i + s • i = 0 := eq_neg_iff_add_eq_zero.mp h
            rwa [← add_smul, ← two_mul] at this
          have hi_ne : i ≠ 0 := fun h0 => by
            have := congrArg (· ^ 2) h0; rw [hi2, zero_pow (by decide)] at this
            exact neg_ne_zero.mpr one_ne_zero this
          have hs0 : s = 0 :=
            (mul_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hi_ne)).resolve_left h2R
          exact hj0_ne (by rw [hjs, hs0, map_zero])
        rcases mul_eq_zero.mp hfac with h1 | h1
        · exact hnot_scalar t (sub_eq_zero.mp h1)
        · exact hnot_scalar (-t) (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h1)
      obtain ⟨t, ht⟩ := hR_sqrt (-r) (by linarith)
      have ht_ne : t ≠ 0 := fun h0 => by rw [h0, zero_pow (by decide)] at ht; linarith
      let j : D := t⁻¹ • j₀
      have hj2 : j * j = algebraMap R D (-1) := by
        dsimp only [j]
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hj0_sq, Algebra.smul_def,
          ← map_mul, ← sq, inv_pow]
        have hr_eq' : r = -(t ^ 2) := by linarith
        rw [hr_eq', mul_neg, inv_mul_cancel₀ (pow_ne_zero 2 ht_ne)]
      have hji : j * i = -(i * j) := by
        dsimp only [j]
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_neg, ← neg_eq_iff_eq_neg.mpr hij0]
      let φ : H →ₐ[R] D := quatLift i j (by rw [← sq, hi2, map_neg, map_one]) hj2 hji
      have hφ_inj : Function.Injective φ := φ.toRingHom.injective
      have hφ_surj : Function.Surjective φ := by
        intro z
        let z_plus : D := (2 : R)⁻¹ • (z - i * z * i)
        let z_minus : D := (2 : R)⁻¹ • (z + i * z * i)
        have hz_split : z = z_plus + z_minus := by
          dsimp only [z_plus, z_minus]
          rw [← smul_add, sub_add_add_cancel, ← two_smul R z, smul_smul,
            inv_mul_cancel₀ h2R, one_smul]
        have hzp_comm : i * z_plus = z_plus * i := by
          dsimp only [z_plus]
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; congr 1
          rw [mul_sub, sub_mul, ← mul_assoc i (i * z), ← mul_assoc i i z, hi_mul_i, neg_one_mul,
            neg_mul, mul_assoc (i * z) i i, hi_mul_i, mul_neg_one, sub_neg_eq_add, sub_neg_eq_add,
            add_comm]
        have hzm_anti : i * z_minus = -(z_minus * i) := by
          dsimp only [z_minus]
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_neg]; congr 1
          rw [mul_add, add_mul, ← mul_assoc i (i * z), ← mul_assoc i i z, hi_mul_i, neg_one_mul,
            neg_mul, mul_assoc (i * z) i i, hi_mul_i, mul_neg_one, neg_add, neg_neg, add_comm]
        have hzmj_comm : i * (z_minus * j) = (z_minus * j) * i := by
          rw [← mul_assoc, hzm_anti, neg_mul, mul_assoc, ← neg_eq_iff_eq_neg.mpr hji, mul_neg,
            neg_neg, ← mul_assoc]
        obtain ⟨a₀, a₁, ha⟩ := hDp_eq z_plus hzp_comm
        obtain ⟨b₀, b₁, hb⟩ := hDp_eq (z_minus * j) hzmj_comm
        have hzm_eq : z_minus = -(algebraMap R D b₀ * j) - b₁ • (i * j) := by
          have h1 := congrArg (· * j) hb
          rw [mul_assoc, hj2, map_neg, map_one, mul_neg_one, add_mul, Algebra.smul_mul_assoc] at h1
          have := congrArg Neg.neg h1
          rw [neg_neg, neg_add, ← sub_eq_add_neg] at this
          exact this
        refine ⟨⟨a₀, a₁, -b₀, -b₁⟩, ?_⟩
        change algebraMap R D a₀ + a₁ • i + (-b₀) • j + (-b₁) • (i * j) = z
        rw [hz_split, ha, hzm_eq, neg_smul, neg_smul, Algebra.smul_def b₀ j]
        abel
      let eHD : H ≃ₐ[R] D := AlgEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
      exact ⟨eHD.symm⟩


/-- Helper: `[ℍ[R]] ≠ 1` in `BrauerGroup R` for every real-closed field `R`. -/
private theorem brauerClass_quat_ne_one_of_isRealClosed {R : Type u} [Field R] [IsRealClosed R]
    [IsSimpleRing ℍ[R]] [Algebra.IsCentral R ℍ[R]] :
    brauerClass R ℍ[R] ≠ 1 := by
  have h2R : (2 : R) ≠ 0 := by norm_num
  have hm1R : (-1 : R) ≠ 0 := by norm_num
  intro h1
  obtain ⟨n, hn, ⟨e⟩⟩ :=
    (brauerGroup_ops_and_eq_one_iff (K := R) ℍ[R] R).right.right.right.mp h1
  have hdim : 4 = n * n := by
    have := e.toLinearEquiv.finrank_eq
    rw [QuaternionAlgebra.finrank_eq_four, finrank_matrix_eq, Module.finrank_self, mul_one] at this
    exact this
  have hn2 : n = 2 := by nlinarith
  subst hn2
  have hH_div := (frobenius_real_closed_div_alg_classification (R := R) R).right.left
  exact ((quaternionAlgebra_four_way_dichotomy h2R hm1R hm1R).right.right.mp hH_div) ⟨e⟩

/-- **Exact Brauer group of every real-closed field `R`:**
`BrauerGroup.{u, u} R ≃* Multiplicative (ZMod 2)`, generated by `[ℍ[R]]`. -/
noncomputable def brauerGroupRealClosedMulEquiv {R : Type u} [Field R] [IsRealClosed R] :
    _root_.BrauerGroup.{u, u} R ≃* Multiplicative (ZMod 2) := by
  let _ := Classical.decEq (_root_.BrauerGroup.{u, u} R)
  have h2R : (2 : R) ≠ 0 := by norm_num
  have hm1R : (-1 : R) ≠ 0 := by norm_num
  let _ : IsSimpleRing ℍ[R] := (quaternionAlgebra_csa_and_norm_mul h2R hm1R hm1R).left
  let _ : Algebra.IsCentral R ℍ[R] := (quaternionAlgebra_csa_and_norm_mul h2R hm1R hm1R).right.left
  let hClass : _root_.BrauerGroup.{u, u} R := brauerClass R ℍ[R]
  have hH_ne1 : hClass ≠ 1 := brauerClass_quat_ne_one_of_isRealClosed
  have hH_sq : hClass * hClass = 1 := by
    have := (quaternionAlgebra_brauer_two_torsion_and_bilinear h2R hm1R hm1R hm1R).left
    rwa [sq] at this
  have htrich : ∀ x : _root_.BrauerGroup.{u, u} R, x = 1 ∨ x = hClass := fun x =>
    Quotient.inductionOn x fun A => by
      obtain ⟨D, instD, instAlg, n, hn, hDcent, hDfd, ⟨eA⟩⟩ :=
        wedderburn_csa_structure (K := R) (A := A)
      let _ : DivisionRing D := instD
      let _ : Algebra R D := instAlg
      rcases (frobenius_real_closed_div_alg_classification (R := R) D).left with
        hDR | hDC | hDH
      · obtain ⟨eDR⟩ := hDR
        left
        exact (brauerGroup_ops_and_eq_one_iff (K := R) A R).right.right.right.mpr
          ⟨n, hn, ⟨eA.trans eDR.mapMatrix⟩⟩
      · obtain ⟨eDC⟩ := hDC
        exfalso
        have hC_cent : Algebra.IsCentral R (QuadraticAlgebra R (-1) 0) :=
          Algebra.IsCentral.of_algEquiv R D (QuadraticAlgebra R (-1) 0) eDC
        obtain ⟨c, hc⟩ :=
          (isCentral_iff_forall_comm.mp hC_cent ⟨0, 1⟩).mp fun a => mul_comm _ a
        have h01 : (0 : R) = 1 := by
          have := congrArg QuadraticAlgebra.im hc
          simp only [QuadraticAlgebra.algebraMap_eq, QuadraticAlgebra.im_C] at this
          exact this
        exact zero_ne_one h01
      · obtain ⟨eDH⟩ := hDH
        right
        apply Quotient.sound
        exact ⟨1, n, one_ne_zero, Nat.pos_iff_ne_zero.mp hn,
          ⟨(matrixOneEquiv R A).trans (eA.trans eDH.mapMatrix)⟩⟩
  refine
    { toFun := fun x =>
        if x = 1 then Multiplicative.ofAdd (0 : ZMod 2) else Multiplicative.ofAdd (1 : ZMod 2)
      invFun := fun y => if Multiplicative.toAdd y = (0 : ZMod 2) then 1 else hClass
      left_inv := fun x => by
        rcases htrich x with rfl | rfl
        · simp
        · simp [hH_ne1]
      right_inv := fun y => by
        have h01 :
            Multiplicative.toAdd y = (0 : ZMod 2) ∨ Multiplicative.toAdd y = (1 : ZMod 2) := by
          have hall : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          exact hall (Multiplicative.toAdd y)
        rcases h01 with h | h
        · simp only [h, ↓reduceIte]; exact Multiplicative.toAdd.injective (by simpa using h.symm)
        · have hne0 : Multiplicative.toAdd y ≠ (0 : ZMod 2) := by rw [h]; decide
          simp only [hne0, hH_ne1, ↓reduceIte]
          exact Multiplicative.toAdd.injective (by simpa using h.symm)
      map_mul' := fun x y => by
        rcases htrich x with rfl | rfl <;> rcases htrich y with rfl | rfl
        · simp
        · simp [hH_ne1]
        · simp [hH_ne1]
        · simp only [hH_sq, ↓reduceIte, hH_ne1]
          exact Multiplicative.toAdd.injective (by decide) }

/-- Explicit evaluation of `brauerGroupRealClosedMulEquiv` on the identity `1` and the generator
`[ℍ[R]]`. -/
theorem brauerGroupRealClosedMulEquiv_apply {R : Type u} [Field R] [IsRealClosed R]
    [IsSimpleRing ℍ[R]] [Algebra.IsCentral R ℍ[R]] :
    brauerGroupRealClosedMulEquiv (R := R) 1 = Multiplicative.ofAdd (0 : ZMod 2) ∧
      brauerGroupRealClosedMulEquiv (R := R) (brauerClass R ℍ[R]) =
        Multiplicative.ofAdd (1 : ZMod 2) := by
  have hH_ne1 : brauerClass R ℍ[R] ≠ 1 := brauerClass_quat_ne_one_of_isRealClosed
  refine ⟨map_one _, ?_⟩
  dsimp only [brauerGroupRealClosedMulEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  simp only [hH_ne1, ↓reduceIte]

end Cslib.Algebra.BrauerAndCentralSimple
