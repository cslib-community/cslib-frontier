/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.RingTheory.FiniteType
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Finite fields from finitely generated `ℤ`-algebras

Finiteness of fields that are finitely generated as commutative rings (a form of Zariski's lemma
over `ℤ`), finite generation of subrings `ℤ[S]` for finite sets `S`, and finite-field
specialization separating any nonzero element of `ℤ[S]` inside an integral domain.

## Main results

* `Cslib.FieldTheory.FiniteType.finite_of_intCast_finiteType`: every field finitely generated as a
  ring over `ℤ` is finite.
* `Cslib.FieldTheory.FiniteType.finiteType_int_subring_closure_finset`: for any finite subset `S`
  of a commutative ring `R`, `Subring.closure (S : Set R)` is a finite-type `ℤ`-algebra.
* `Cslib.FieldTheory.FiniteType.exists_finiteField_ringHom_subring_closure`: in an integral domain
  `R`, any nonzero element of `Subring.closure (S : Set R)` remains nonzero under some ring
  homomorphism to a finite field in the same universe.
-/

public section

namespace Cslib.FieldTheory.FiniteType

universe u

private theorem isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases hbot : P = ⊥
  · subst hbot
    rw [eq_bot_iff]
    intro n hn
    by_contra hn0
    obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
    have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hirr
    have hmem : n ∈ Ideal.span {(p : ℤ)} :=
      (Ideal.mem_sInf.mp hn) ⟨bot_le, hmax⟩
    have hdvd : p ∣ n.natAbs := Int.natCast_dvd.mp (Ideal.mem_span_singleton.mp hmem)
    have hle : p ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn0) hdvd
    omega
  · have : P.IsPrime := hP
    have : P.IsMaximal := IsPrime.to_maximal_ideal hbot
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem ringChar_ne_zero_of_module_finite_int (E : Type*) [Field E]
    [Module.Finite ℤ E] : ringChar E ≠ 0 := by
  intro h0
  have hchar : CharP E 0 := h0 ▸ ringChar.charP E
  have : CharZero E := CharP.charP_to_charZero E
  have h2 : (2 : E) ≠ 0 := by norm_num
  have : Algebra.IsIntegral ℤ E := Algebra.IsIntegral.of_finite ℤ E
  obtain ⟨P, hM, hP⟩ := Algebra.IsIntegral.isIntegral (R := ℤ) ((2 : E)⁻¹)
  set d := P.natDegree
  have hmul : (2 : E) ^ d * ∑ i ∈ Finset.range (d + 1), (P.coeff i : E) * ((2 : E)⁻¹) ^ i = 0 := by
    have hsum : ∑ i ∈ Finset.range (d + 1), (P.coeff i : E) * ((2 : E)⁻¹) ^ i = 0 := by
      simpa [Polynomial.eval₂_eq_sum_range] using hP
    rw [hsum, mul_zero]
  rw [Finset.sum_range_succ, mul_add, Finset.mul_sum] at hmul
  have htop : (2 : E) ^ d * ((P.coeff d : E) * ((2 : E)⁻¹) ^ d) = 1 := by
    rw [hM.coeff_natDegree, Int.cast_one, one_mul, ← mul_pow, mul_inv_cancel₀ h2, one_pow]
  have hlow : ∑ i ∈ Finset.range d, (2 : E) ^ d * ((P.coeff i : E) * ((2 : E)⁻¹) ^ i) =
      ((2 * ∑ i ∈ Finset.range d, P.coeff i * 2 ^ (d - 1 - i) : ℤ) : E) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hilt : i < d := Finset.mem_range.mp hi
    have hsplit : (2 : E) ^ d = (2 : E) * (2 : E) ^ (d - 1 - i) * (2 : E) ^ i := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    calc (2 : E) ^ d * ((P.coeff i : E) * ((2 : E)⁻¹) ^ i)
        = (2 : E) * ((P.coeff i : E) * (2 : E) ^ (d - 1 - i)) * ((2 : E) * (2 : E)⁻¹) ^ i := by
          rw [hsplit, mul_pow]
          ring
      _ = (2 : E) * ((P.coeff i : E) * (2 : E) ^ (d - 1 - i)) := by
          rw [mul_inv_cancel₀ h2, one_pow, mul_one]
  rw [htop, hlow] at hmul
  have hcast : ((2 * ∑ i ∈ Finset.range d, P.coeff i * 2 ^ (d - 1 - i) + 1 : ℤ) : E) = 0 := by
    simpa [Int.cast_add, Int.cast_one] using hmul
  have hz : 2 * ∑ i ∈ Finset.range d, P.coeff i * 2 ^ (d - 1 - i) + 1 = 0 :=
    Int.cast_eq_zero.mp hcast
  omega

/-- Every field finitely generated as a commutative ring over `ℤ` is finite. -/
theorem finite_of_intCast_finiteType (E : Type*)
    [Field E] (h : (Int.castRingHom E).FiniteType) : Finite E := by
  have : IsJacobsonRing ℤ := isJacobsonRing_int
  have : Algebra.FiniteType ℤ E := RingHom.finiteType_algebraMap.mp <| by
    rwa [Subsingleton.elim (algebraMap ℤ E) (Int.castRingHom E)]
  have : Module.Finite ℤ E := finite_of_finite_type_of_isJacobsonRing ℤ E
  have hp : ringChar E ≠ 0 := ringChar_ne_zero_of_module_finite_int E
  have : NeZero (ringChar E) := ⟨hp⟩
  let _ : Algebra (ZMod (ringChar E)) E := (ZMod.castHom dvd_rfl E).toAlgebra
  have : IsScalarTower ℤ (ZMod (ringChar E)) E :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Module.Finite (ZMod (ringChar E)) E :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod (ringChar E)) E
  exact Module.finite_of_finite (ZMod (ringChar E))

/-- The subring generated by a finite subset of a commutative ring is a finite-type
`ℤ`-algebra. -/
theorem finiteType_int_subring_closure_finset {R : Type u} [CommRing R] (S : Finset R) :
    Algebra.FiniteType ℤ (Subring.closure (S : Set R)) :=
  (Algebra.FiniteType.adjoin_of_finite S.finite_toSet).equiv
    (Subring.closureEquivAdjoinInt (S : Set R)).symm

/-- In an integral domain `R`, every nonzero element of the subring `ℤ[S]` generated by a finite
set `S : Finset R` has a nonzero image under a ring homomorphism into some finite field in the
same universe. -/
theorem exists_finiteField_ringHom_subring_closure {R : Type u} [CommRing R] [IsDomain R]
    (S : Finset R) {α : Subring.closure (S : Set R)} (hα : α ≠ 0) :
    ∃ (F : Type u) (_ : Field F) (_ : Fintype F) (π : Subring.closure (S : Set R) →+* F),
      π α ≠ 0 := by
  let A := Subring.closure (S : Set R)
  have : Algebra.FiniteType ℤ A := finiteType_int_subring_closure_finset S
  have : IsJacobsonRing ℤ := isJacobsonRing_int
  have hJac : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℤ) (B := A)
  have hbot : (⊥ : Ideal A).jacobson = ⊥ := hJac.out Ideal.isPrime_bot.isRadical
  have hnot : α ∉ (⊥ : Ideal A).jacobson := by
    rw [hbot, Ideal.mem_bot]
    exact hα
  rw [Ideal.jacobson, Ideal.mem_sInf] at hnot
  push Not at hnot
  obtain ⟨M, ⟨_, hM⟩, hαM⟩ := hnot
  have : M.IsMaximal := hM
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  have : Algebra.FiniteType ℤ (A ⧸ M) := Algebra.FiniteType.quotient ℤ M
  have hft : (Int.castRingHom (A ⧸ M)).FiniteType := by
    rw [← Subsingleton.elim (algebraMap ℤ (A ⧸ M)) (Int.castRingHom (A ⧸ M))]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : Finite (A ⧸ M) := finite_of_intCast_finiteType (A ⧸ M) hft
  exact ⟨A ⧸ M, inferInstance, Fintype.ofFinite (A ⧸ M), Ideal.Quotient.mk M,
    fun h0 => hαM (Ideal.Quotient.eq_zero_iff_mem.mp h0)⟩

end Cslib.FieldTheory.FiniteType
