/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Common Rings of Same-Characteristic Fields and Algebraically Closed Specialization

This module provides two ring-theoretic transfer primitives used to move finite algebraic witnesses
between fields of the same characteristic:

* `Cslib.RingTheory.Specialization.exists_common_nontrivial_ring`: any two fields `F : Type w` and
  `KK : Type` of the same characteristic `p` admit ring homomorphisms into a common nontrivial
  commutative ring `T : Type w` (constructed as the tensor product `F ⊗[k] KK` over the prime
  subfield `k`, namely `ℚ` when `p = 0` and `ZMod p` when `p` is prime).
* `Cslib.RingTheory.Specialization.exists_subring_hom_algClosed`: given a ring homomorphism
  `g : KK →+* T` from an algebraically closed field `KK` into a nontrivial commutative ring `T`
  and a finite subset `S : Finset T`, there exists a subring `A : Subring T` containing `S`
  together with a ring homomorphism `A →+* KK` (via the finitely generated `KK`-subalgebra
  adjoining `S`, a maximal ideal quotient, and Zariski's lemma).

## Main results

* `Cslib.RingTheory.Specialization.exists_common_nontrivial_ring`: existence of a common nontrivial
  commutative ring for two fields of matching characteristic.
* `Cslib.RingTheory.Specialization.exists_subring_hom_algClosed`: specialization of a finite subset
  of a nontrivial `KK`-algebra to an algebraically closed field `KK`.
-/

public section

namespace Cslib.RingTheory.Specialization

open scoped TensorProduct

/-- Two fields that are algebras over a common base field `k : Type` embed into the nontrivial
commutative ring `F ⊗[k] KK : Type w`. -/
private theorem exists_common_nontrivial_ring_of_algebra.{w} (k : Type) (F : Type w) (KK : Type)
    [Field k] [Field F] [Field KK] [Algebra k F] [Algebra k KK] :
    ∃ (T : Type w) (_ : CommRing T) (_ : Nontrivial T),
      Nonempty (F →+* T) ∧ Nonempty (KK →+* T) := by
  have ⟨f, hf⟩ := (Algebra.linearMap k F).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k F).injective)
  have ⟨g, hg⟩ := (Algebra.linearMap k KK).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k KK).injective)
  let ψ : F ⊗[k] KK →ₗ[k] k := (LinearMap.mul' k k).comp (TensorProduct.map f g)
  have h10 : (1 : F ⊗[k] KK) ≠ 0 := by
    intro h
    have hψ : ψ 1 = ψ 0 := congrArg ψ h
    have hf1 : f 1 = 1 := by
      simpa using LinearMap.congr_fun hf 1
    have hg1 : g 1 = 1 := by
      simpa using LinearMap.congr_fun hg 1
    simp [ψ, Algebra.TensorProduct.one_def, hf1, hg1] at hψ
  exact ⟨F ⊗[k] KK, inferInstance, nontrivial_of_ne 1 0 h10,
    ⟨(Algebra.TensorProduct.includeLeft : F →ₐ[k] F ⊗[k] KK).toRingHom⟩,
    ⟨(Algebra.TensorProduct.includeRight : KK →ₐ[k] F ⊗[k] KK).toRingHom⟩⟩

/-- Any two fields `F : Type w` and `KK : Type` of the same characteristic `p` map into a common
nontrivial commutative ring `T : Type w`. -/
theorem exists_common_nontrivial_ring.{w} (F : Type w) (KK : Type) [Field F] [Field KK]
    (p : ℕ) [CharP F p] [CharP KK p] :
    ∃ (T : Type w) (_ : CommRing T) (_ : Nontrivial T),
      Nonempty (F →+* T) ∧ Nonempty (KK →+* T) := by
  rcases CharP.char_is_prime_or_zero F p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    let : Algebra (ZMod p) F := ZMod.algebra F p
    let : Algebra (ZMod p) KK := ZMod.algebra KK p
    exact exists_common_nontrivial_ring_of_algebra.{w} (ZMod p) F KK
  · have : CharZero F := CharP.charP_to_charZero F
    have : CharZero KK := CharP.charP_to_charZero KK
    exact exists_common_nontrivial_ring_of_algebra.{w} ℚ F KK

/-- Given a ring homomorphism `g : KK →+* T` from an algebraically closed field `KK` into a
nontrivial commutative ring `T` and a finite subset `S : Finset T`, there exists a subring `A` of
`T` containing `S` that admits a ring homomorphism `A →+* KK`. -/
theorem exists_subring_hom_algClosed {KK T : Type*} [Field KK] [IsAlgClosed KK]
    [CommRing T] [Nontrivial T] (g : KK →+* T) (S : Finset T) :
    ∃ A : Subring T, (S : Set T) ⊆ A ∧ Nonempty (A →+* KK) := by
  let : Algebra KK T := g.toAlgebra
  let B : Subalgebra KK T := Algebra.adjoin KK (S : Set T)
  have : Algebra.FiniteType KK B := .adjoin_of_finite S.finite_toSet
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let : Field (B ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType KK (B ⧸ m) := Algebra.FiniteType.quotient KK m
  have : Module.Finite KK (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing KK (B ⧸ m)
  have : Algebra.IsIntegral KK (B ⧸ m) := Algebra.IsIntegral.of_finite KK (B ⧸ m)
  let e : KK ≃+* (B ⧸ m) :=
    RingEquiv.ofBijective (algebraMap KK (B ⧸ m)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let toB : B.toSubring →+* B :=
    { toFun := fun x => ⟨x.val, x.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨B.toSubring, fun x hx => Algebra.subset_adjoin hx,
    ⟨(e.symm.toRingHom.comp (Ideal.Quotient.mk m)).comp toB⟩⟩

end Cslib.RingTheory.Specialization
