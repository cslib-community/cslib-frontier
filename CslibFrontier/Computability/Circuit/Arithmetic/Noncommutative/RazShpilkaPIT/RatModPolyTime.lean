/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.Layered
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.LayeredPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ComponentBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Rat.ClearDenom
import CslibFrontier.Foundations.NumberTheory.PrimeAvoidance
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Shared denominator clearing, modular arithmetic, and Raz–Shpilka engine for `ℚ`

This module provides the shared denominator-clearing, prime-avoidance, and runtime-modulus
`ℕ`-modular primitives backing deterministic polynomial-time rational non-commutative PIT and
equivalence over `ℚ`:

* **Rational modular reduction and denominator clearing**: `ratToZMod`, `cleared_rat_facts`,
  `natCast_cleared_eq_mul_ratToZMod`, `ratModNat`, `natCast_ratModNat`, `ratDenCoprimeMod_polyTime`,
  `ratModNat_polyTime`, `listDenProd`, `clearInt`, `clearInt_spec`, `intFreeAlgebraMap`,
  `coeff_intFreeAlgebraMap`, `rat_pit_iff_of_clearing_witness`, and `rat_all_primes_eq_true_iff`.
* **Runtime-`p` modular basis reduction and layered/general PIT helpers**: `razShpilkaNatIsZero`,
  `matMulNat`, `constClosureNat`, and `generalLayerWeightsNat`, operating on unary integers
  `< max p 1` with `ComputableInPolyTime` certificates and exact `ZMod p` correspondence
  (sharing `hornerMatrixClosure_entry` and `generalLayerWidthsNat` from
  `RazShpilkaPIT.LayeredPolyTime`).
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits FreeAlgebra Turing.MultiTapeTM

/-! ### Part 1: Modular reduction, denominator clearing, and prime-avoidance helpers -/

section ModularRat

/-- Canonical map `ℚ → ZMod p`, acting as a ring homomorphism on rationals whose denominator is
coprime to a prime `p`. -/
@[expose] def ratToZMod (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * (q.den : ZMod p)⁻¹

/-- For prime `p`, a rational denominator not divisible by `p` is nonzero in `ZMod p`. -/
private theorem den_ne_zero_zmod {p : ℕ} [Fact p.Prime] {q : ℚ} (h : ¬ p ∣ q.den) :
    (q.den : ZMod p) ≠ 0 := by
  rwa [Ne, ZMod.natCast_eq_zero_iff]

/-- If `(D : ℚ) * q = z` for a positive integer `D` and `z : ℤ`, then `q = 0 ↔ z = 0` and
`q.den ∣ D`. -/
theorem cleared_rat_facts {D : ℕ} (hD : 0 < D) {z : ℤ} {q : ℚ} (hq : (D : ℚ) * q = (z : ℚ)) :
    (q = 0 ↔ z = 0) ∧ q.den ∣ D := by
  have hiff : q = 0 ↔ z = 0 := by
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    constructor
    · intro h0
      rw [h0, mul_zero] at hq
      exact Int.cast_injective hq.symm
    · intro h0
      rw [h0, Int.cast_zero] at hq
      exact (mul_eq_zero.mp hq).resolve_left hD0
  have hqnum : (D : ℤ) * q.num = z * (q.den : ℤ) := by
    have hq' := hq
    rw [← Rat.num_div_den q, mul_div_assoc', div_eq_iff (Nat.cast_ne_zero.mpr q.den_nz)] at hq'
    exact_mod_cast hq'
  have hnat : D * q.num.natAbs = z.natAbs * q.den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hqnum
  exact ⟨hiff, q.reduced.symm.dvd_of_dvd_mul_right ⟨z.natAbs, by rw [hnat, mul_comm]⟩⟩

/-- Relating cleared integer `(S : ℤ)`-scaled rational `m` and `ratToZMod p q` when `¬ p ∣ S`. -/
theorem natCast_cleared_eq_mul_ratToZMod {p S : ℕ} [Fact p.Prime] {m : ℤ} {q : ℚ}
    (hpS : ¬ p ∣ S) (hm : (S : ℚ) * q = (m : ℚ)) :
    (m : ZMod p) = (S : ZMod p) * ratToZMod p q := by
  have hS : 0 < S := Nat.pos_of_ne_zero fun h => hpS (h ▸ dvd_zero p)
  have hden : q.den ∣ S := (cleared_rat_facts hS hm).2
  have hpden : (q.den : ZMod p) ≠ 0 := den_ne_zero_zmod fun h => hpS (h.trans hden)
  have hqeq : (S : ℤ) * q.num = m * (q.den : ℤ) := by
    rw [← Rat.num_div_den q, mul_div_assoc', div_eq_iff (Nat.cast_ne_zero.mpr q.den_nz)] at hm
    exact_mod_cast hm
  have hz := congrArg (Int.cast : ℤ → ZMod p) hqeq
  simp only [Int.cast_mul, Int.cast_natCast] at hz
  rw [ratToZMod, ← mul_assoc]
  exact (eq_mul_inv_iff_mul_eq₀ hpden).mpr hz.symm

/-- Modular inverse on unary `ℕ` by linear search in `List.range p`. -/
private def natModInv (p a : ℕ) : ℕ :=
  ((List.range p).find? fun x => a * x % p == 1 % p).getD 0

/-- Modular reduction of a rational `q : ℚ` to a canonical representative
in `{0, …, max p 1 - 1}`. -/
def ratModNat (p : ℕ) (q : ℚ) : ℕ :=
  let m := max p 1
  ((q.num % (m : ℤ)).toNat * natModInv m (q.den % m)) % m

/-- `ratModNat p 0 = 0`. -/
theorem ratModNat_zero (p : ℕ) : ratModNat p 0 = 0 := by
  simp [ratModNat]

/-- Every `natModInv (max p 1) a` is at most `p`. -/
private theorem natModInv_max_le (p a : ℕ) : natModInv (max p 1) a ≤ p := by
  dsimp only [natModInv]
  cases hf : (List.range (max p 1)).find? (fun x => a * x % max p 1 == 1 % max p 1) with
  | none => simp
  | some x =>
    have hx : x < max p 1 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    simp only [Option.getD_some]
    omega

/-- For prime `p` not dividing `a`, `natModInv p a` casts to `(a : ZMod p)⁻¹`. -/
private theorem natCast_natModInv {p : ℕ} [Fact p.Prime] {a : ℕ} (ha : a % p ≠ 0) :
    (natModInv p a : ZMod p) = (a : ZMod p)⁻¹ := by
  have haz : (a : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  let invVal := ((a : ZMod p)⁻¹).val
  have hinv_eq : a * invVal % p = 1 % p := by
    dsimp only [invVal]
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_one,
      ZMod.natCast_zmod_val, mul_inv_cancel₀ haz]
  have hsome : ∃ x, (List.range p).find? (fun y => a * y % p == 1 % p) = some x := by
    by_contra hnone
    cases hf : (List.range p).find? (fun y => a * y % p == 1 % p) with
    | some x => exact hnone ⟨x, hf⟩
    | none =>
      have hbad := List.find?_eq_none.mp hf invVal (List.mem_range.mpr (ZMod.val_lt _))
      simp [hinv_eq] at hbad
  obtain ⟨x, hx⟩ := hsome
  have heq_mod : a * x % p = 1 % p := by simpa only [beq_iff_eq] using List.find?_some hx
  have hmul : (a : ZMod p) * (x : ZMod p) = 1 := by
    have hz : ((a * x : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr heq_mod
    simpa only [Nat.cast_mul, Nat.cast_one] using hz
  rw [show natModInv p a = x by simp [natModInv, hx]]
  exact mul_left_cancel₀ haz (hmul.trans (mul_inv_cancel₀ haz).symm)

/-- For prime `p` not dividing `q.den`, `ratModNat p q` casts to `ratToZMod p q` in `ZMod p`. -/
theorem natCast_ratModNat {p : ℕ} [Fact p.Prime] {q : ℚ} (hden : q.den % p ≠ 0) :
    (ratModNat p q : ZMod p) = ratToZMod p q := by
  have hp1 : max p 1 = p := Nat.max_eq_left (Fact.out : p.Prime).one_lt.le
  dsimp only [ratModNat]
  rw [hp1, ZMod.natCast_mod, Nat.cast_mul,
    natCast_natModInv (a := q.den % p) (by simpa [Nat.mod_mod] using hden)]
  have hmod_nn : 0 ≤ q.num % (p : ℤ) :=
    Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hnum_cast : (((q.num % (p : ℤ)).toNat : ℕ) : ZMod p) = (q.num : ZMod p) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hmod_nn, ZMod.intCast_mod]
  rw [hnum_cast]
  simp [ratToZMod, ZMod.natCast_mod]

/-- Product of reduced denominators of a list of rationals. -/
@[expose] def listDenProd : List ℚ → ℕ
  | [] => 1
  | q :: qs => q.den * listDenProd qs

/-- `listDenProd qs` is always strictly positive. -/
theorem listDenProd_pos : ∀ qs : List ℚ, 0 < listDenProd qs
  | [] => Nat.one_pos
  | q :: qs => Nat.mul_pos q.pos (listDenProd_pos qs)

/-- Every entry's denominator divides `listDenProd qs`. -/
theorem den_dvd_listDenProd : ∀ {qs : List ℚ} {q : ℚ}, q ∈ qs → q.den ∣ listDenProd qs
  | _ :: qs, q, hq => by
    rcases List.mem_cons.mp hq with rfl | h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (den_dvd_listDenProd h) _

/-- A prime `p` avoids `listDenProd qs` iff it divides no entry's denominator. -/
theorem not_dvd_listDenProd_iff {p : ℕ} [Fact p.Prime] :
    ∀ qs : List ℚ, ¬ p ∣ listDenProd qs ↔ ∀ q ∈ qs, q.den % p ≠ 0
  | [] => by simp [listDenProd, (Fact.out : p.Prime).not_dvd_one]
  | q :: qs => by
    rw [listDenProd, (Fact.out : p.Prime).dvd_mul, not_or, not_dvd_listDenProd_iff qs,
      Nat.dvd_iff_mod_eq_zero]
    simp only [List.mem_cons, forall_eq_or_imp, ne_eq]

/-- Bit-length bound on `listDenProd qs` when every entry encodes within `B` bits. -/
theorem listDenProd_le_two_pow {B : ℕ} :
    ∀ {qs : List ℚ}, (∀ q ∈ qs, (encRat q).length ≤ B) → listDenProd qs ≤ 2 ^ (qs.length * B)
  | [], _ => by simp [listDenProd]
  | q :: qs, hB => by
    have hq : q.den ≤ 2 ^ B := (den_lt_two_pow_length_encRat q).le.trans
      (Nat.pow_le_pow_right (by omega) (hB q List.mem_cons_self))
    have ht := listDenProd_le_two_pow fun x hx => hB x (List.mem_cons_of_mem q hx)
    calc q.den * listDenProd qs ≤ 2 ^ B * 2 ^ (qs.length * B) := Nat.mul_le_mul hq ht
      _ = 2 ^ ((q :: qs).length * B) := by
          rw [← pow_add, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Integer obtained by clearing the denominator of `q` with a multiple `S`. -/
@[expose] def clearInt (S : ℕ) (q : ℚ) : ℤ :=
  q.num * ((S / q.den : ℕ) : ℤ)

/-- Exact clearing identity, magnitude bound, and modular reduction for `clearInt S q`,
reusing `Rat.clearDenom_entry`. -/
theorem clearInt_spec {S M : ℕ} {q : ℚ} (hq_dvd : q.den ∣ S) (hM : q.num.natAbs ≤ M) :
    (S : ℚ) * q = (clearInt S q : ℚ) ∧ (clearInt S q).natAbs ≤ S * M ∧
      (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ S →
        (clearInt S q : ZMod p) = (S : ZMod p) * ratToZMod p q) := by
  have hzq : (S : ℚ) * q = (clearInt S q : ℚ) := Rat.clearDenom_entry hq_dvd
  have hbnd : (clearInt S q).natAbs ≤ S * M := by
    rw [clearInt, Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul hM (Nat.div_le_self S q.den)).trans (Nat.mul_comm M S).le
  exact ⟨hzq, hbnd, fun p _ hpS => natCast_cleared_eq_mul_ratToZMod hpS hzq⟩

/-- Bundled denominator positivity, divisibility, and `2 ^ L` bounds for a rational entry list. -/
theorem entryList_clearing_setup {entries : List ℚ} {L : ℕ}
    (hq_len : ∀ q ∈ entries, (encRat q).length ≤ L) :
    0 < listDenProd entries ∧
      (∀ q ∈ entries, q.den ∣ listDenProd entries) ∧
      (∀ q ∈ entries, q.num.natAbs ≤ 2 ^ L ∧ q.den ≤ 2 ^ L) :=
  ⟨listDenProd_pos entries, fun _ hq => den_dvd_listDenProd hq,
    fun _ hq => num_den_le_of_length_encRat_le (hq_len _ hq)⟩

/-- Canonical ring homomorphism `FreeAlgebra ℤ X →+* FreeAlgebra R X` mapping `ι ℤ x ↦ ι R x`. -/
@[expose] noncomputable def intFreeAlgebraMap (R : Type*) [CommRing R] {X : Type*} :
    FreeAlgebra ℤ X →+* FreeAlgebra R X :=
  (FreeAlgebra.lift ℤ (ι R)).toRingHom

/-- `intFreeAlgebraMap R` maps integer scalars to `algebraMap R _ (z : R)`. -/
theorem intFreeAlgebraMap_algebraMap {R : Type*} [CommRing R] {X : Type*} (z : ℤ) :
    intFreeAlgebraMap R (algebraMap ℤ (FreeAlgebra ℤ X) z) =
      algebraMap R (FreeAlgebra R X) (z : R) := by
  rw [intFreeAlgebraMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
    eq_intCast, map_intCast]

/-- `intFreeAlgebraMap R` casts every word coefficient from `ℤ` to `R`. -/
theorem coeff_intFreeAlgebraMap {R : Type*} [CommRing R] {X : Type*}
    (w : FreeMonoid X) (a : FreeAlgebra ℤ X) :
    coeff w (intFreeAlgebraMap R a) = ((coeff w a : ℤ) : R) := by
  induction a using FreeAlgebra.induction generalizing w with
  | grade0 z =>
    rw [intFreeAlgebraMap_algebraMap, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, map_smul, map_smul, coeff_one, coeff_one]
    by_cases hw : (1 : FreeMonoid X) = w <;> simp [hw]
  | grade1 x =>
    rw [show intFreeAlgebraMap R (ι ℤ x) = ι R x from FreeAlgebra.lift_ι_apply _ _,
      coeff_ι, coeff_ι]
    by_cases hw : FreeMonoid.of x = w <;> simp [hw]
  | mul a b iha ihb =>
    rw [map_mul, FreeAlgebra.coeff_mul, FreeAlgebra.coeff_mul, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Int.cast_mul, iha, ihb]
  | add a b iha ihb =>
    rw [map_add, map_add, map_add, Int.cast_add, iha, ihb]

private theorem natCast_int_ne_zero {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : ¬ p ∣ z.natAbs) :
    (z : ZMod p) ≠ 0 := fun h =>
  hz (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h))

/-- Prime-avoidance PIT equivalence: if every word coefficient of `P : FreeAlgebra ℚ (Fin n)`
clears via `denProd ^ d` to an integer `z` with `denProd * |z| < 2 ^ exponent` matching `Pmod p`
modulo every prime not dividing `denProd`, then `P = 0` iff `testMod p = true` for all coprime
primes below `(6 * (exponent + 1)) ^ 2 + 1`. -/
theorem rat_pit_iff_of_clearing_witness {n d exponent : ℕ}
    (P : FreeAlgebra ℚ (Fin n)) (Pmod : ∀ p : ℕ, FreeAlgebra (ZMod p) (Fin n))
    (testMod : ℕ → Bool) (checkCop : ℕ → Bool) (denProd : ℕ) (hden_pos : 0 < denProd)
    (hcop_iff : ∀ p : ℕ, p.Prime → (checkCop p = true ↔ ¬ p ∣ denProd))
    (hmod : ∀ (p : ℕ) [Fact p.Prime], checkCop p = true → (testMod p = true ↔ Pmod p = 0))
    (hwit : ∀ w : FreeMonoid (Fin n), ∃ z : ℤ,
      (denProd ^ d : ℚ) * coeff w P = (z : ℚ) ∧
      (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ denProd →
        (z : ZMod p) = (denProd : ZMod p) ^ d * coeff w (Pmod p)) ∧
      denProd * z.natAbs < 2 ^ exponent) :
    (∀ p, p < (6 * (exponent + 1)) ^ 2 + 1 → p.Prime →
      checkCop p = true → testMod p = true) ↔ P = 0 := by
  have hpow_pos : 0 < denProd ^ d := pow_pos hden_pos _
  constructor
  · intro hall
    by_contra hne
    obtain ⟨w, hw_ne⟩ := FreeAlgebra.exists_coeff_ne_zero hne
    obtain ⟨z, hz_eq, hz_mod, hlt⟩ := hwit w
    have hz_eq' : ((denProd ^ d : ℕ) : ℚ) * coeff w P = (z : ℚ) := by
      simpa only [Nat.cast_pow] using hz_eq
    have hz_ne : z ≠ 0 := fun h => hw_ne ((cleared_rat_facts hpow_pos hz_eq').1.mpr h)
    have hD_pos : 0 < denProd * z.natAbs := Nat.mul_pos hden_pos (Int.natAbs_pos.mpr hz_ne)
    obtain ⟨p, hp_prime, hp_le, hp_ndvd⟩ := Nat.exists_prime_not_dvd_of_lt_two_pow hD_pos hlt
    have : Fact p.Prime := ⟨hp_prime⟩
    have hpS : ¬ p ∣ denProd := fun h => hp_ndvd (dvd_mul_of_dvd_left h _)
    have hpz : ¬ p ∣ z.natAbs := fun h => hp_ndvd (dvd_mul_of_dvd_right h _)
    have hcop : checkCop p = true := (hcop_iff p hp_prime).mpr hpS
    have hzero := (hmod p hcop).mp (hall p (Nat.lt_succ_of_le hp_le) hp_prime hcop)
    exact natCast_int_ne_zero hpz (by rw [hz_mod p hpS, hzero, map_zero, mul_zero])
  · intro h0 p _ hp_prime hcop
    have : Fact p.Prime := ⟨hp_prime⟩
    rw [hmod p hcop]
    refine FreeAlgebra.ext_coeff fun w => ?_
    obtain ⟨z, hz_eq, hz_mod, _⟩ := hwit w
    have hz_eq' : ((denProd ^ d : ℕ) : ℚ) * coeff w P = (z : ℚ) := by
      simpa only [Nat.cast_pow] using hz_eq
    have hz0 : z = 0 := (cleared_rat_facts hpow_pos hz_eq').1.mp (by rw [h0, map_zero])
    have hpS : ¬ p ∣ denProd := (hcop_iff p hp_prime).mp hcop
    have hSp_ne : (denProd : ZMod p) ^ d ≠ 0 :=
      pow_ne_zero _ fun h => hpS ((ZMod.natCast_eq_zero_iff denProd p).mp h)
    have hmul0 : (denProd : ZMod p) ^ d * coeff w (Pmod p) = 0 := by
      rw [← hz_mod p hpS, hz0, Int.cast_zero]
    rw [map_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left hSp_ne

/-- Boolean equivalence for checking `testMod p` across all coprime primes `p < bound`. -/
theorem rat_all_primes_eq_true_iff (bound : ℕ) (checkCop testMod : ℕ → Bool) :
    ((List.range bound).all fun p => !(decide (Nat.Prime p) && checkCop p) || testMod p) =
        true ↔
      ∀ p, p < bound → p.Prime → checkCop p = true → testMod p = true := by
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · intro h p hp hpr hcop
    rcases h p hp with (hnot | hbad) | hok
    · exact absurd hpr hnot
    · exact absurd hbad (by simp [hcop])
    · exact hok
  · intro h p hp
    by_cases hpr : p.Prime
    · by_cases hcop : checkCop p = true
      · exact Or.inr (h p hp hpr hcop)
      · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr hcop))
    · exact Or.inl (Or.inl hpr)

section ModularRatPolyTime

open ComputableInPolyTime

private theorem natModInv_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ => natModInv x.1 x.2)
      (encProd encUnary encUnary) encUnary := by
  unfold natModInv
  polytime

private theorem natModInv_polyTime' {α : Type} {encIn : α ↪ List Bool} {p a : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime (fun x => natModInv (p x) (a x)) encIn encUnary :=
  natModInv_polyTime.comp (hp.prod ha)

/-- Polynomial-time divisibility check `q.den % p != 0` with unary `p` and binary rational `q`. -/
theorem ratDenCoprimeMod_polyTime {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ}
    {q : α → ℚ} (hp : ComputableInPolyTime p encIn encUnary)
    (hq : ComputableInPolyTime q encIn encRat) :
    ComputableInPolyTime (fun x => (q x).den % p x != 0) encIn encBool := by
  have hp_bin : ComputableInPolyTime p encIn encNat := unary_to_binary.comp hp
  have hmod : ComputableInPolyTime (fun x => (q x).den % p x) encIn encNat :=
    binary_mod' (rat_den.comp hq) hp_bin
  exact ComputableInPolyTime.bne hmod (const 0)

/-- Polynomial-time row denominator-coprimality check against a runtime unary modulus `p`. -/
theorem rowDenCoprime_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {row : α → List ℚ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hrow : ComputableInPolyTime row encIn (encList encRat)) :
    ComputableInPolyTime (fun z => (row z).all fun q => q.den % p z != 0) encIn encBool :=
  allWithInput hrow (ratDenCoprimeMod_polyTime (hp.comp (fst encIn encRat)) (snd encIn encRat))

/-- Polynomial-time matrix denominator-coprimality check against a runtime unary modulus `p`. -/
theorem matDenCoprime_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {mat : α → List (List ℚ)}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hmat : ComputableInPolyTime mat encIn (encList (encList encRat))) :
    ComputableInPolyTime
      (fun z => (mat z).all fun row => row.all fun q => q.den % p z != 0) encIn encBool :=
  allWithInput hmat (rowDenCoprime_polyTime (hp.comp (fst _ _)) (snd _ _))

/-- Polynomial-time reduction `ratModNat p q` from unary `p` and binary rational `q` to unary. -/
theorem ratModNat_polyTime {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {q : α → ℚ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hq : ComputableInPolyTime q encIn encRat) :
    ComputableInPolyTime (fun x => ratModNat (p x) (q x)) encIn encUnary := by
  have hp_max : ComputableInPolyTime (fun x => max (p x) 1) encIn encUnary :=
    unary_max.comp (hp.prod (const 1))
  have hm_bin : ComputableInPolyTime (fun x => (max (p x) 1 : ℕ)) encIn encNat :=
    unary_to_binary.comp hp_max
  have hm_pos : ∀ x, (0 : ℕ) < max (p x) 1 := fun x => by omega
  have hnum_bin : ComputableInPolyTime
      (fun x => ((q x).num % ((max (p x) 1 : ℕ) : ℤ)).toNat) encIn encNat :=
    intBin_emodNat' (rat_num.comp hq) hm_bin
  have hnum_un : ComputableInPolyTime
      (fun x => ((q x).num % ((max (p x) 1 : ℕ) : ℤ)).toNat) encIn encUnary := by
    refine binary_to_unary_bounded hnum_bin hp_max fun x => ?_
    have hm_zpos : (0 : ℤ) < max (p x) 1 := Int.natCast_pos.mpr (hm_pos x)
    have hlt := Int.emod_lt_of_pos (q x).num hm_zpos
    omega
  have hden_bin : ComputableInPolyTime (fun x => (q x).den % max (p x) 1) encIn encNat :=
    binary_mod' (rat_den.comp hq) hm_bin
  have hden_un : ComputableInPolyTime (fun x => (q x).den % max (p x) 1) encIn encUnary :=
    binary_to_unary_bounded hden_bin hp_max fun x => (Nat.mod_lt _ (hm_pos x)).le
  have hmul : ComputableInPolyTime
      (fun x => ((q x).num % ((max (p x) 1 : ℕ) : ℤ)).toNat *
        natModInv (max (p x) 1) ((q x).den % max (p x) 1))
      encIn encUnary :=
    unary_mul' hnum_un (natModInv_polyTime' hp_max hden_un)
  exact unary_mod' hmul hp_max

end ModularRatPolyTime

end ModularRat

/-! ### Part 2: Runtime-prime `ℕ`-modular Raz–Shpilka layered engine -/

section NatModEngine

private def natModAdd (p a b : ℕ) : ℕ := (a + b) % max p 1

private def natModSub (p a b : ℕ) : ℕ := (a % max p 1 + (max p 1 - b % max p 1)) % max p 1

private def natModMul (p a b : ℕ) : ℕ := (a * b) % max p 1

private def natModNeg (p a : ℕ) : ℕ := (max p 1 - a % max p 1) % max p 1

private theorem mod_max_le (p a : ℕ) : a % max p 1 ≤ p := by
  have h := Nat.mod_lt a (by omega : 0 < max p 1)
  omega

private theorem natModSub_le (p a b : ℕ) : natModSub p a b ≤ p := mod_max_le p _
private theorem natModMul_le (p a b : ℕ) : natModMul p a b ≤ p := mod_max_le p _
private theorem natModAdd_le (p a b : ℕ) : natModAdd p a b ≤ p := mod_max_le p _
private theorem natModNeg_le (p a : ℕ) : natModNeg p a ≤ p := mod_max_le p _

private theorem natCast_natModAdd {p : ℕ} [NeZero p] (a b : ℕ) :
    (natModAdd p a b : ZMod p) = (a : ZMod p) + (b : ZMod p) := by
  simp [natModAdd, Nat.max_eq_left (NeZero.one_le (n := p)), ZMod.natCast_mod]

private theorem natCast_natModMul {p : ℕ} [NeZero p] (a b : ℕ) :
    (natModMul p a b : ZMod p) = (a : ZMod p) * (b : ZMod p) := by
  simp [natModMul, Nat.max_eq_left (NeZero.one_le (n := p)), ZMod.natCast_mod]

private theorem natCast_natModNeg {p : ℕ} [NeZero p] (a : ℕ) :
    (natModNeg p a : ZMod p) = -(a : ZMod p) := by
  have hle : a % p ≤ p := (Nat.mod_lt a (NeZero.pos p)).le
  dsimp only [natModNeg]
  rw [Nat.max_eq_left (NeZero.one_le (n := p)), ZMod.natCast_mod, Nat.cast_sub hle,
    ZMod.natCast_self, zero_sub, ZMod.natCast_mod]

private theorem natCast_natModSub {p : ℕ} [NeZero p] (a b : ℕ) :
    (natModSub p a b : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  have hle : b % p ≤ p := (Nat.mod_lt b (NeZero.pos p)).le
  dsimp only [natModSub]
  rw [Nat.max_eq_left (NeZero.one_le (n := p)), ZMod.natCast_mod, Nat.cast_add,
    ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod,
    sub_eq_add_neg]

private theorem natCast_foldl_natModAdd {p : ℕ} [NeZero p] {α : Type*} (l : List α)
    (f : α → ℕ) (a : ℕ) :
    ((l.foldl (fun acc x => natModAdd p acc (f x)) a : ℕ) : ZMod p) =
      l.foldl (fun acc x => acc + (f x : ZMod p)) (a : ZMod p) :=
  (List.foldl_hom (Nat.cast : ℕ → ZMod p)
    fun acc x => (natCast_natModAdd acc (f x)).symm).symm

/-- Encoding of a matrix `List (List ℕ)` with unary entries via `encUnary`. -/
abbrev encUnaryMat : List (List ℕ) ↪ List Bool := encList (encList encUnary)

/-- Right-nested unary encoding of `BasisVec ℕ` mirroring `encBasisVec p`. -/
private enc_structure encBasisVecNat : BasisVec ℕ where
  pivCol : encUnary,
  rowIdx : encUnary,
  normRow : (encList encUnary),
  invCoord : (encList encUnary)

/-- Right-nested unary encoding of `BasisState ℕ` mirroring `encBasisState p`. -/
private enc_structure encBasisStateNat : BasisState ℕ where
  basis : (encList encBasisVecNat),
  rowCoords : encUnaryMat

private example (b : BasisVec ℕ) (st : BasisState ℕ) :
    encBasisVecNat b =
      encProd encUnary (encProd encUnary (encProd (encList encUnary) (encList encUnary)))
        (b.pivCol, b.rowIdx, b.normRow, b.invCoord) ∧
    encBasisStateNat st =
      encProd (encList encBasisVecNat) encUnaryMat (st.basis, st.rowCoords) :=
  ⟨rfl, rfl⟩

attribute [local aesop safe apply (rule_sets := [PolyTime])]
  encBasisVecNat_mk_polyTime encBasisStateNat_mk_polyTime

private def vecSubScaleNat (p m : ℕ) (u : List ℕ) (α : ℕ) (w : List ℕ) : List ℕ :=
  (List.range m).map fun col => natModSub p (u.getD col 0) (natModMul p α (w.getD col 0))

private def vecAddScaleNat (p r : ℕ) (u : List ℕ) (α : ℕ) (w : List ℕ) : List ℕ :=
  (List.range r).map fun a => natModAdd p (u.getD a 0) (natModMul p α (w.getD a 0))

private def reduceOneRowNatStep (p m r : ℕ) (acc : List ℕ × List ℕ) (b : BasisVec ℕ) :
    List ℕ × List ℕ :=
  let α := acc.1.getD b.pivCol 0
  (vecSubScaleNat p m acc.1 α b.normRow, vecAddScaleNat p r acc.2 α b.invCoord)

private def reduceOneRowNat (p m : ℕ) (basis : List (BasisVec ℕ)) (v : List ℕ) :
    List ℕ × List ℕ :=
  basis.foldl (reduceOneRowNatStep p m basis.length)
    ((List.range m).map fun col => v.getD col 0 % max p 1, List.replicate basis.length 0)

private def basisReduceNatStep (p m : ℕ) (st : BasisState ℕ) (vp : List ℕ × ℕ) :
    BasisState ℕ :=
  let q := max p 1
  let r := st.basis.length
  let res := reduceOneRowNat p m st.basis vp.1
  let cur := res.1
  let coord := res.2
  ((List.range m).find? fun col => decide (cur.getD col 0 % q ≠ 0)).elim
    ⟨st.basis, st.rowCoords ++ [coord]⟩
    fun pcol =>
      let inv := natModInv q (cur.getD pcol 0 % q)
      let normRow := cur.map fun x => natModMul p inv x
      let invCoord := coord.map (fun x => natModNeg p (natModMul p inv x)) ++ [inv]
      let unitCoord := List.replicate r 0 ++ [1 % q]
      ⟨st.basis ++ [⟨pcol, vp.2, normRow, invCoord⟩], st.rowCoords ++ [unitCoord]⟩

private def basisReduceNat (p m : ℕ) (rows : List (List ℕ)) : List ℕ × List (List ℕ) :=
  let st := rows.zipIdx.foldl (basisReduceNatStep p m) ⟨[], []⟩
  (st.basis.map BasisVec.rowIdx, st.rowCoords)

private def transEntryNat (p : ℕ) (widths : List ℕ) (weights : List (List (List (List ℕ))))
    (k : ℕ) (C : List (List ℕ)) (j a x : ℕ) : ℕ :=
  (List.range (widths.getD k 0)).foldl
    (fun acc l =>
      natModAdd p acc
        (natModMul p ((C.getD l []).getD a 0)
          ((((weights.getD k []).getD x []).getD l []).getD j 0)))
    0

private def razShpilkaNatTransitionRows (p numVars : ℕ) (widths : List ℕ)
    (weights : List (List (List (List ℕ)))) (k r : ℕ) (C : List (List ℕ)) : List (List ℕ) :=
  (List.range (widths.getD (k + 1) 0)).map fun j =>
    (List.range r).flatMap fun a =>
      (List.range numVars).map fun x => transEntryNat p widths weights k C j a x

private def razShpilkaNatStep (p numVars : ℕ) (widths : List ℕ)
    (weights : List (List (List (List ℕ)))) (st : List ℕ × List (List ℕ)) (k : ℕ) :
    List ℕ × List (List ℕ) :=
  basisReduceNat p (st.1.length * numVars)
    (razShpilkaNatTransitionRows p numVars widths weights k st.1.length st.2)

/-- Runtime-`p` modular layered Raz–Shpilka zero checker on serialized `ℕ` weights modulo
`max p 1`. -/
def razShpilkaNatIsZero (p numVars degree : ℕ) (widths : List ℕ)
    (weights : List (List (List (List ℕ)))) : Bool :=
  let q := max p 1
  ((List.range degree).foldl (razShpilkaNatStep p numVars widths weights)
    ([0], [[1 % q]])).1.isEmpty

/-! #### Equivalence between `ℕ`-modular reduction and `ZMod p` `razShpilkaIsZero` -/

private def natRowToZMod (p : ℕ) (r : List ℕ) : List (ZMod p) :=
  r.map Nat.cast

private def basisVecNatToZMod (p : ℕ) (b : BasisVec ℕ) : BasisVec (ZMod p) :=
  ⟨b.pivCol, b.rowIdx, natRowToZMod p b.normRow, natRowToZMod p b.invCoord⟩

private def basisStateNatToZMod (p : ℕ) (st : BasisState ℕ) : BasisState (ZMod p) :=
  ⟨st.basis.map (basisVecNatToZMod p), st.rowCoords.map (natRowToZMod p)⟩

private theorem getD_natRowToZMod (p : ℕ) (r : List ℕ) (i : ℕ) :
    (natRowToZMod p r).getD i 0 = ((r.getD i 0 : ℕ) : ZMod p) := by
  dsimp only [natRowToZMod]
  by_cases hi : i < r.length
  · simp [List.getD_eq_getElem?_getD, hi]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

private theorem getD_map_natRowToZMod (p : ℕ) (rs : List (List ℕ)) (i j : ℕ) :
    ((rs.map (natRowToZMod p)).getD i []).getD j 0 = (((rs.getD i []).getD j 0 : ℕ) : ZMod p) := by
  by_cases hi : i < rs.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some]
    exact getD_natRowToZMod p rs[i] j
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

private theorem natRowToZMod_map {p : ℕ} (f : ℕ → ℕ) (g : ZMod p → ZMod p)
    (hfg : ∀ x, (f x : ZMod p) = g (x : ZMod p)) (l : List ℕ) :
    natRowToZMod p (l.map f) = (natRowToZMod p l).map g := by
  simp [natRowToZMod, List.map_map, Function.comp_def, hfg]

private theorem natRowToZMod_vecSubScale {p : ℕ} [Fact p.Prime] (m : ℕ) (u : List ℕ) (α : ℕ)
    (w : List ℕ) :
    natRowToZMod p (vecSubScaleNat p m u α w) =
      vecSubScale m (natRowToZMod p u) (α : ZMod p) (natRowToZMod p w) := by
  rw [natRowToZMod, vecSubScaleNat, vecSubScale, List.map_map]
  exact List.map_congr_left fun col _ => by
    simp only [Function.comp_apply, natCast_natModSub, natCast_natModMul, getD_natRowToZMod]

private theorem natRowToZMod_vecAddScale {p : ℕ} [Fact p.Prime] (r : ℕ) (u : List ℕ) (α : ℕ)
    (w : List ℕ) :
    natRowToZMod p (vecAddScaleNat p r u α w) =
      vecAddScale r (natRowToZMod p u) (α : ZMod p) (natRowToZMod p w) := by
  rw [natRowToZMod, vecAddScaleNat, vecAddScale, List.map_map]
  exact List.map_congr_left fun a _ => by
    simp only [Function.comp_apply, natCast_natModAdd, natCast_natModMul, getD_natRowToZMod]

private theorem reduceOneRowNat_eq {p : ℕ} [Fact p.Prime] (m : ℕ) (basis : List (BasisVec ℕ))
    (v : List ℕ) :
    let res := reduceOneRowNat p m basis v
    (natRowToZMod p res.1, natRowToZMod p res.2) =
      reduceOneRow (K := ZMod p) m (basis.map (basisVecNatToZMod p)) (natRowToZMod p v) := by
  dsimp only [reduceOneRowNat, reduceOneRow]
  rw [List.length_map, List.foldl_map]
  have hinit : (natRowToZMod p ((List.range m).map fun col => v.getD col 0 % max p 1),
      natRowToZMod p (List.replicate basis.length 0)) =
      ((List.range m).map fun col => (natRowToZMod p v).getD col 0,
        List.replicate basis.length (0 : ZMod p)) :=
    Prod.ext ((List.map_map ..).trans <| List.map_congr_left fun col _ => by
      simp only [Function.comp_apply, Nat.max_eq_left (Fact.out : p.Prime).one_lt.le,
        ZMod.natCast_mod, ← getD_natRowToZMod]) (by simp [natRowToZMod, List.map_replicate])
  rw [← hinit]
  exact (List.foldl_hom (fun acc : List ℕ × List ℕ => (natRowToZMod p acc.1, natRowToZMod p acc.2))
    fun acc b => by
      simp only [reduceOneRowNatStep, basisVecNatToZMod, getD_natRowToZMod,
        natRowToZMod_vecSubScale, natRowToZMod_vecAddScale]).symm

private theorem basisReduceNatStep_eq {p : ℕ} [Fact p.Prime] (m : ℕ) (st : BasisState ℕ)
    (vp : List ℕ × ℕ) :
    basisStateNatToZMod p (basisReduceNatStep p m st vp) =
      basisReduceStep (K := ZMod p) m (basisStateNatToZMod p st) (natRowToZMod p vp.1, vp.2) := by
  have hp1 : max p 1 = p := Nat.max_eq_left (Fact.out : p.Prime).one_lt.le
  dsimp only [basisReduceNatStep, basisReduceStep, basisStateNatToZMod]
  set res := reduceOneRowNat p m st.basis vp.1
  set zres := reduceOneRow m (st.basis.map (basisVecNatToZMod p)) (natRowToZMod p vp.1)
  obtain ⟨hres1, hres2⟩ : natRowToZMod p res.1 = zres.1 ∧ natRowToZMod p res.2 = zres.2 :=
    Prod.mk.inj (reduceOneRowNat_eq (p := p) m st.basis vp.1)
  have hfind : (List.range m).find? (fun col => decide (res.1.getD col 0 % max p 1 ≠ 0)) =
      (List.range m).find? (fun col => decide (zres.1.getD col 0 ≠ 0)) :=
    congrArg (fun f => (List.range m).find? f) (funext fun col => decide_eq_decide.mpr (by
      rw [hp1, ← hres1, getD_natRowToZMod, ne_eq, ne_eq, ZMod.natCast_eq_zero_iff,
        Nat.dvd_iff_mod_eq_zero]))
  rw [hfind]
  cases hf : (List.range m).find? (fun col => decide (zres.1.getD col 0 ≠ 0)) with
  | none => simp [Option.elim, hres2]
  | some pcol =>
    have hinv_z : (natModInv (max p 1) (res.1.getD pcol 0 % max p 1) : ZMod p) =
        (zres.1.getD pcol 0)⁻¹ := by
      have hp_nz : (res.1.getD pcol 0 % p) % p ≠ 0 := by
        simpa only [decide_eq_true_eq, ← hres1, getD_natRowToZMod, ne_eq,
          ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod] using List.find?_some hf
      rw [hp1, natCast_natModInv hp_nz, ← hres1, getD_natRowToZMod, ZMod.natCast_mod]
    simp only [Option.elim, List.map_append, List.map_singleton, List.length_map]
    refine congrArg₂ BasisState.mk (congrArg (st.basis.map (basisVecNatToZMod p) ++ [·]) ?_) ?_
    · refine congrArg₂ (BasisVec.mk pcol vp.2) ?_ ?_
      · rw [← hres1]
        exact natRowToZMod_map _ _ (fun x => by rw [natCast_natModMul, hinv_z, hres1]) res.1
      · rw [natRowToZMod, List.map_append, List.map_singleton, ← hres2]
        exact congrArg₂ List.append
          (natRowToZMod_map _ _ (fun x => by rw [natCast_natModNeg, natCast_natModMul, hinv_z])
            res.2) (congrArg List.singleton hinv_z)
    · exact congrArg (st.rowCoords.map (natRowToZMod p) ++ [·]) (by
        simp [natRowToZMod, List.map_replicate, hp1, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt])

private theorem basisReduceNat_eq {p : ℕ} [Fact p.Prime] (m : ℕ) (rows : List (List ℕ)) :
    let out := basisReduceNat p m rows
    let zout := basisReduce (K := ZMod p) m (rows.map (natRowToZMod p))
    out.1 = zout.1 ∧ out.2.map (natRowToZMod p) = zout.2 := by
  dsimp only [basisReduceNat, basisReduce]
  rw [show (rows.map (natRowToZMod p)).zipIdx =
      rows.zipIdx.map fun vp => (natRowToZMod p vp.1, vp.2) by
    induction rows using List.reverseRecOn <;> simp_all [List.zipIdx_append], List.foldl_map]
  have hres := (List.foldl_hom (basisStateNatToZMod p) (g₁ := basisReduceNatStep p m)
    (g₂ := fun zst vp => basisReduceStep m zst (natRowToZMod p vp.1, vp.2))
    (fun st vp => (basisReduceNatStep_eq m st vp).symm) (init := ⟨[], []⟩) (l := rows.zipIdx)).symm
  refine ⟨?_, congrArg BasisState.rowCoords hres⟩
  simpa [basisStateNatToZMod, basisVecNatToZMod, List.map_map, Function.comp_def] using
    congrArg (List.map BasisVec.rowIdx ∘ BasisState.basis) hres

/-- `razShpilkaNatIsZero` matches `razShpilkaIsZero A` for any `NoncommABP (ZMod p) (Fin numVars)
degree` whose widths and weights match `widths` and `weights` mod `p`. -/
theorem razShpilkaNatIsZero_eq {p numVars degree : ℕ} [Fact p.Prime] (widths : List ℕ)
    (weights : List (List (List (List ℕ)))) (A : NoncommABP (ZMod p) (Fin numVars) degree)
    (hw : ∀ k ≤ degree, A.width k = widths.getD k 0)
    (hwt : ∀ (k : ℕ) (_ : k < degree) (x : Fin numVars) (l : Fin (A.width k))
      (j : Fin (A.width (k + 1))),
      ((((weights.getD k []).getD x.val []).getD l.val []).getD j.val 0 : ZMod p) =
        A.weight k x l j) :
    razShpilkaNatIsZero p numVars degree widths weights = razShpilkaIsZero A := by
  let step := razShpilkaNatStep p numVars widths weights
  have hfold : ∀ t ≤ degree,
      let out := (List.range t).foldl step ([0], [[1 % max p 1]])
      let zout := (List.range t).foldl (razShpilkaStep A) ([0], [[1]])
      out.1 = zout.1 ∧ out.2.map (natRowToZMod p) = zout.2 := by
    intro t ht
    induction t with
    | zero =>
      simp [Nat.max_eq_left (Fact.out : p.Prime).one_lt.le, natRowToZMod,
        Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]
    | succ t ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_lt ht)
      set st := (List.range t).foldl step ([0], [[1 % max p 1]])
      set zst := (List.range t).foldl (razShpilkaStep A) ([0], [[1]])
      have hrows : (razShpilkaNatTransitionRows p numVars widths weights t st.1.length st.2).map
          (natRowToZMod p) = razShpilkaTransitionRows A t zst.1.length zst.2 := by
        simp only [razShpilkaNatTransitionRows, razShpilkaTransitionRows,
          List.map_map, h1, ← hw (t + 1) ht]
        refine List.map_congr_left fun j hj => (List.map_flatMap ..).trans <|
          List.flatMap_congr fun a _ => (List.map_map ..).trans <|
            List.map_congr_left fun x hx => ?_
        have hj_lt : j < A.width (t + 1) := List.mem_range.mp hj
        have hx_lt : x < numVars := List.mem_range.mp hx
        let g : (l : ℕ) → l < A.width t → ZMod p :=
          fun l hl => (zst.2.getD l []).getD a 0 * A.weight t ⟨x, hx_lt⟩ ⟨l, hl⟩ ⟨j, hj_lt⟩
        simp only [Function.comp_apply, transEntryNat, hj_lt, hx_lt, ↓reduceDIte,
          ← hw t (Nat.le_of_lt ht)]
        rw [natCast_foldl_natModAdd, Nat.cast_zero,
          show (fun z l => if hl : l < A.width t then z + g l hl else z) =
            (fun z l => z + if hl : l < A.width t then g l hl else 0) from
            funext fun _ => funext fun _ => by split_ifs <;> simp, sum_range_eq_foldl_zmod]
        simp_rw [natCast_natModMul]
        rw [sum_range_eq_foldl_zmod]
        exact Finset.sum_congr rfl fun l hl => by
          have hl_lt : l < A.width t := Finset.mem_range.mp hl
          simp only [g, hl_lt, ↓reduceDIte, ← h2, getD_map_natRowToZMod,
            hwt t ht ⟨x, hx_lt⟩ ⟨l, hl_lt⟩ ⟨j, hj_lt⟩]
      have hbr := basisReduceNat_eq (p := p) (st.1.length * numVars)
        (razShpilkaNatTransitionRows p numVars widths weights t st.1.length st.2)
      rw [hrows] at hbr
      simpa only [step, razShpilkaNatStep, razShpilkaStep, h1] using hbr
  exact congrArg List.isEmpty (hfold degree le_rfl).1

section NatModPolyTime

open ComputableInPolyTime

attribute [local fun_prop] polytime_getElem?_getD natModInv_polyTime'

@[local fun_prop]
private theorem natModAdd_polyTime {α : Type} {encIn : α ↪ List Bool} {p a b : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => natModAdd (p x) (a x) (b x)) encIn encUnary := by
  have hp_max := unary_max.comp (hp.prod (const 1))
  exact unary_mod' (unary_add' ha hb) hp_max

@[local fun_prop]
private theorem natModMul_polyTime {α : Type} {encIn : α ↪ List Bool} {p a b : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => natModMul (p x) (a x) (b x)) encIn encUnary := by
  have hp_max := unary_max.comp (hp.prod (const 1))
  exact unary_mod' (unary_mul' ha hb) hp_max

@[local fun_prop]
private theorem natModNeg_polyTime {α : Type} {encIn : α ↪ List Bool} {p a : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime (fun x => natModNeg (p x) (a x)) encIn encUnary := by
  have hp_max := unary_max.comp (hp.prod (const 1))
  exact unary_mod' (unary_sub' hp_max (unary_mod' ha hp_max)) hp_max

@[local fun_prop]
private theorem natModSub_polyTime {α : Type} {encIn : α ↪ List Bool} {p a b : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => natModSub (p x) (a x) (b x)) encIn encUnary := by
  have hp_max := unary_max.comp (hp.prod (const 1))
  exact unary_mod' (unary_add' (unary_mod' ha hp_max) (unary_sub' hp_max (unary_mod' hb hp_max)))
    hp_max

private theorem vecSubScaleNat_props (p m : ℕ) (u : List ℕ) (α : ℕ) (w : List ℕ) :
    (vecSubScaleNat p m u α w).length = m ∧ ∀ x ∈ vecSubScaleNat p m u α w, x ≤ p := by
  refine ⟨by simp [vecSubScaleNat], fun x hx => ?_⟩
  obtain ⟨col, _, rfl⟩ := List.mem_map.mp hx
  exact natModSub_le p _ _

private theorem vecAddScaleNat_props (p r : ℕ) (u : List ℕ) (α : ℕ) (w : List ℕ) :
    (vecAddScaleNat p r u α w).length = r ∧ ∀ x ∈ vecAddScaleNat p r u α w, x ≤ p := by
  refine ⟨by simp [vecAddScaleNat], fun x hx => ?_⟩
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact natModAdd_le p _ _

private theorem reduceOneRowNat_spec :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (BasisVec ℕ)) × List ℕ => reduceOneRowNat q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encUnary encUnary) (encList encBasisVecNat)) (encList encUnary))
      (encProd (encList encUnary) (encList encUnary)) ∧
    ∀ p m basis v,
      (reduceOneRowNat p m basis v).1.length = m ∧
      (reduceOneRowNat p m basis v).2.length = basis.length ∧
      (∀ x ∈ (reduceOneRowNat p m basis v).1, x ≤ p) ∧
      (∀ x ∈ (reduceOneRowNat p m basis v).2, x ≤ p) := by
  let encIn := encProd (encProd (encProd encUnary encUnary) (encList encBasisVecNat))
    (encList encUnary)
  let inv : ((ℕ × ℕ) × List (BasisVec ℕ)) × List ℕ → List (BasisVec ℕ) →
      List ℕ × List ℕ → Prop :=
    fun ⟨⟨⟨p, m⟩, basis⟩, _⟩ _ acc =>
      acc.1.length = m ∧ acc.2.length = basis.length ∧
      (∀ x ∈ acc.1, x ≤ p) ∧ (∀ x ∈ acc.2, x ≤ p)
  have hstep_pt : ComputableInPolyTime
      (fun x : ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ)) × BasisVec ℕ =>
        reduceOneRowNatStep x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2)
      (encProd (encProd (encProd encUnary (encProd encUnary encUnary))
        (encProd (encList encUnary) (encList encUnary))) encBasisVecNat)
      (encProd (encList encUnary) (encList encUnary)) := by
    polytime [reduceOneRowNatStep, vecSubScaleNat, vecAddScaleNat]
  have hres := ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encProd encUnary (encProd encUnary encUnary))
    (encA := encBasisVecNat) (encB := encProd (encList encUnary) (encList encUnary))
    (encL := encList encBasisVecNat)
    (par := fun q => (q.1.1.1, q.1.1.2, q.1.2.length))
    (list := fun q => q.1.2)
    (init := fun ⟨⟨⟨p, m⟩, basis⟩, v⟩ =>
      ((List.range m).map fun col => v.getD col 0 % max p 1, List.replicate basis.length 0))
    (step := fun ⟨p, m, r⟩ acc b => reduceOneRowNatStep p m r acc b)
    (by polytime) (by polytime) (by polytime) hstep_pt inv
    (fun ⟨⟨⟨p, m⟩, basis⟩, v⟩ => by
      refine ⟨by simp, by simp, fun x hx => ?_, fun x hx => ?_⟩
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
        exact mod_max_le p _
      · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
        exact Nat.zero_le p)
    (fun ⟨⟨⟨p, m⟩, basis⟩, _⟩ _ _ _ _ _ =>
      ⟨(vecSubScaleNat_props ..).1, (vecAddScaleNat_props ..).1,
        (vecSubScaleNat_props ..).2, (vecAddScaleNat_props ..).2⟩)
    (size := fun q => 16 * ((encIn q).length + 1) ^ 2) (by growth_poly)
    (fun ⟨⟨⟨p, m⟩, basis⟩, v⟩ _ acc _ ⟨h1, h2, h3, h4⟩ => by
      set L := (encIn (((p, m), basis), v)).length
      have hp_le : p ≤ L := by enc_len [L, encIn]
      have hm_le : m ≤ L := by enc_len [L, encIn]
      have hb_le : basis.length ≤ L := by
        have := length_le_length_encList encBasisVecNat basis
        enc_len [L, encIn]
      have ha1 := length_encList_unary_le (h1.le.trans hm_le) fun x hx => (h3 x hx).trans hp_le
      have ha2 := length_encList_unary_le (h2.le.trans hb_le) fun x hx => (h4 x hx).trans hp_le
      rw [length_encProd]
      nlinarith)
  exact ⟨hres.1, fun p m basis v => hres.2 (((p, m), basis), v)⟩

private theorem reduceOneRowNat_props (p m : ℕ) (basis : List (BasisVec ℕ)) (v : List ℕ) :
    (reduceOneRowNat p m basis v).1.length = m ∧
    (reduceOneRowNat p m basis v).2.length = basis.length ∧
    (∀ x ∈ (reduceOneRowNat p m basis v).1, x ≤ p) ∧
    (∀ x ∈ (reduceOneRowNat p m basis v).2, x ≤ p) :=
  reduceOneRowNat_spec.2 p m basis v

@[local fun_prop]
private theorem reduceOneRowNat_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p m : α → ℕ} {basis : α → List (BasisVec ℕ)} {v : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hb : ComputableInPolyTime basis encIn (encList encBasisVecNat))
    (hv : ComputableInPolyTime v encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => reduceOneRowNat (p x) (m x) (basis x) (v x))
      encIn (encProd (encList encUnary) (encList encUnary)) :=
  reduceOneRowNat_spec.1.comp (((hp.prod hm).prod hb).prod hv)

private structure BasisReduceNatInv (q : (ℕ × ℕ) × List (List ℕ))
    (consumed : List (List ℕ × ℕ)) (st : BasisState ℕ) : Prop where
  basis_len : st.basis.length ≤ consumed.length
  basis_props : ∀ b ∈ st.basis, b.pivCol ≤ q.1.2 ∧ b.rowIdx ≤ q.2.length ∧
    b.normRow.length = q.1.2 ∧ (∀ x ∈ b.normRow, x ≤ q.1.1) ∧
    b.invCoord.length ≤ consumed.length ∧ ∀ x ∈ b.invCoord, x ≤ q.1.1
  rc_len : st.rowCoords.length = consumed.length
  rc_props : ∀ c ∈ st.rowCoords, c.length ≤ consumed.length ∧ ∀ x ∈ c, x ≤ q.1.1

private theorem basisReduceNatStep_preserves (q : (ℕ × ℕ) × List (List ℕ))
    (consumed : List (List ℕ × ℕ)) (st : BasisState ℕ) (vp : List ℕ × ℕ)
    (hpref : consumed ++ [vp] <+: q.2.zipIdx) (hinv : BasisReduceNatInv q consumed st) :
    BasisReduceNatInv q (consumed ++ [vp]) (basisReduceNatStep q.1.1 q.1.2 st vp) := by
  have hj_lt : vp.2 < q.2.length := List.snd_lt_of_mem_zipIdx (hpref.subset (by simp))
  obtain ⟨hr1, hr2, _, hr4⟩ := reduceOneRowNat_props q.1.1 q.1.2 st.basis vp.1
  have hb_old : ∀ b ∈ st.basis, b.pivCol ≤ q.1.2 ∧ b.rowIdx ≤ q.2.length ∧
      b.normRow.length = q.1.2 ∧ (∀ x ∈ b.normRow, x ≤ q.1.1) ∧
      b.invCoord.length ≤ (consumed ++ [vp]).length ∧ ∀ x ∈ b.invCoord, x ≤ q.1.1 := fun b hb => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv.basis_props b hb
    exact ⟨h1, h2, h3, h4, h5.trans (by simp), h6⟩
  have hrc_old : ∀ c ∈ st.rowCoords, c.length ≤ (consumed ++ [vp]).length ∧ ∀ x ∈ c, x ≤ q.1.1 :=
    fun c hc => ⟨(hinv.rc_props c hc).1.trans (by simp), (hinv.rc_props c hc).2⟩
  have hlen := hinv.basis_len
  dsimp only [basisReduceNatStep]
  cases hf : (List.range q.1.2).find?
      (fun col => decide ((reduceOneRowNat q.1.1 q.1.2 st.basis vp.1).1.getD col 0 %
        max q.1.1 1 ≠ 0)) with
  | none =>
    refine ⟨hlen.trans (by simp), hb_old, by simp [hinv.rc_len], fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact hrc_old c hc
    · rcases List.mem_singleton.mp hc with rfl
      exact ⟨by simpa [hr2] using Nat.le_succ_of_le hlen, hr4⟩
  | some pcol =>
    have hpcol_lt : pcol < q.1.2 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    refine ⟨by simp [hlen], fun b hb => ?_, by simp [hinv.rc_len], fun c hc => ?_⟩
    · rcases List.mem_append.mp hb with hb | hb
      · exact hb_old b hb
      · rcases List.mem_singleton.mp hb with rfl
        refine ⟨hpcol_lt.le, hj_lt.le, by simpa using hr1, ?_, by simp [hr2, hlen], ?_⟩
        · simp only [List.mem_map]
          rintro _ ⟨_, _, rfl⟩
          exact natModMul_le q.1.1 _ _
        · simp only [List.mem_append, List.mem_map, List.mem_singleton]
          rintro _ (⟨_, _, rfl⟩ | rfl)
          · exact natModNeg_le q.1.1 _
          · exact natModInv_max_le q.1.1 _
    · rcases List.mem_append.mp hc with hc | hc
      · exact hrc_old c hc
      · rcases List.mem_singleton.mp hc with rfl
        refine ⟨by simp [hlen], ?_⟩
        simp only [List.mem_append, List.mem_replicate, List.mem_singleton]
        rintro _ (⟨_, rfl⟩ | rfl)
        · exact Nat.zero_le _
        · exact mod_max_le q.1.1 1

private theorem length_encBasisStateNat_of_inv (q : (ℕ × ℕ) × List (List ℕ))
    (consumed : List (List ℕ × ℕ)) (st : BasisState ℕ)
    (hpref : consumed <+: q.2.zipIdx) (hinv : BasisReduceNatInv q consumed st) :
    (encBasisStateNat st).length ≤ 64 *
      ((encProd (encProd encUnary encUnary) (encList (encList encUnary)) q).length + 1) ^ 3 := by
  set encIn := encProd (encProd encUnary encUnary) (encList (encList encUnary))
  set L := (encIn q).length
  have hp_le : q.1.1 ≤ L := by enc_len [L, encIn]
  have hm_le : q.1.2 ≤ L := by enc_len [L, encIn]
  have hrows_le : q.2.length ≤ L := by
    have := length_le_length_encList (encList encUnary) q.2
    enc_len [L, encIn]
  have hlen_le : consumed.length ≤ L :=
    (by simpa using hpref.length_le : consumed.length ≤ _).trans hrows_le
  have hB : (encList encBasisVecNat st.basis).length ≤
      L * (2 * (2 * L + 1 + (2 * L + 1 +
        (2 * (L * (2 * L + 1)) + 1 + L * (2 * L + 1)))) + 1) := by
    refine length_encList_le_mul encBasisVecNat (hinv.basis_len.trans hlen_le) fun b hb => ?_
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv.basis_props b hb
    rw [encBasisVecNat_apply, encBasisVecNatFields]
    simp only [length_encProd, encUnary_apply, List.length_replicate]
    have hnorm := length_encList_unary_le (h3.le.trans hm_le) fun x hx => (h4 x hx).trans hp_le
    have hinvC := length_encList_unary_le (h5.trans hlen_le) fun x hx => (h6 x hx).trans hp_le
    linarith [h1.trans hm_le, h2.trans hrows_le]
  have hR : (encList (encList encUnary) st.rowCoords).length ≤ L * (2 * (L * (2 * L + 1)) + 1) :=
    length_encList_le_mul (encList encUnary) (hinv.rc_len ▸ hlen_le) fun c hc =>
      length_encList_unary_le ((hinv.rc_props c hc).1.trans hlen_le)
        fun x hx => ((hinv.rc_props c hc).2 x hx).trans hp_le
  rw [encBasisStateNat_apply, encBasisStateNatFields, length_encProd, encUnaryMat]
  nlinarith

private theorem basisReduceNat_spec :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List (List ℕ) => basisReduceNat q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) (encList (encList encUnary)))
      (encProd (encList encUnary) (encList (encList encUnary))) ∧
    ∀ p m rows,
      (basisReduceNat p m rows).1.length ≤ rows.length ∧
      (∀ i ∈ (basisReduceNat p m rows).1, i ≤ rows.length) ∧
      (basisReduceNat p m rows).2.length = rows.length ∧
      (∀ c ∈ (basisReduceNat p m rows).2, c.length ≤ rows.length ∧ ∀ x ∈ c, x ≤ p) := by
  let encIn := encProd (encProd encUnary encUnary) (encList (encList encUnary))
  have hstep_pt : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × BasisState ℕ) × (List ℕ × ℕ) =>
        basisReduceNatStep x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd (encProd (encProd encUnary encUnary) encBasisStateNat)
        (encProd (encList encUnary) encUnary))
      encBasisStateNat := by
    unfold basisReduceNatStep
    exact ComputableInPolyTime.optionElimWithInput (encB := encUnary)
      (by polytime) (by polytime) (by polytime)
  have hres := ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encProd encUnary encUnary)
    (encA := encProd (encList encUnary) encUnary) (encB := encBasisStateNat)
    (encL := encList (encProd (encList encUnary) encUnary))
    (par := Prod.fst) (list := fun q => q.2.zipIdx)
    (init := fun _ => (⟨[], []⟩ : BasisState ℕ))
    (step := fun par st vp => basisReduceNatStep par.1 par.2 st vp)
    (by polytime) (by polytime) (by polytime) hstep_pt
    BasisReduceNatInv (fun _ => ⟨by simp, by simp, rfl, by simp⟩)
    basisReduceNatStep_preserves
    (PolyBounded.of_forall_le 64 3 fun _ => le_rfl)
    length_encBasisStateNat_of_inv
  refine ⟨ComputableInPolyTime.prod
      (ComputableInPolyTime.mapWithInput (encBasisStateNat_basis_polyTime hres.1) (by polytime))
      (encBasisStateNat_rowCoords_polyTime hres.1), fun p m rows => ?_⟩
  obtain ⟨hlen_b, hprops_b, hlen_r, hprops_r⟩ := hres.2 ((p, m), rows)
  simp only [List.length_zipIdx] at hlen_b hlen_r hprops_r
  refine ⟨by simpa [basisReduceNat] using hlen_b, ?_, by simpa [basisReduceNat] using hlen_r,
    hprops_r⟩
  simp only [basisReduceNat, List.mem_map]
  rintro _ ⟨b, hb, rfl⟩
  exact (hprops_b b hb).2.1

private theorem basisReduceNat_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p m : α → ℕ} {rows : α → List (List ℕ)}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hrows : ComputableInPolyTime rows encIn (encList (encList encUnary))) :
    ComputableInPolyTime (fun x => basisReduceNat (p x) (m x) (rows x))
      encIn (encProd (encList encUnary) (encList (encList encUnary))) := by
  have hc := basisReduceNat_spec.1.comp ((hp.prod hm).prod hrows)
  exact hc.of_enc_eq fun _ => rfl

private theorem foldl_natModAdd_polyTime {α β : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {p : α → ℕ} {par : α → β} {list : α → List ℕ}
    (term : ℕ → β → ℕ → ℕ) (hp : ComputableInPolyTime p encIn encUnary)
    (hpar : ComputableInPolyTime par encIn encB)
    (hlist : ComputableInPolyTime list encIn (encList encUnary))
    (hterm : ComputableInPolyTime (fun q : (ℕ × β) × ℕ => term q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encB) encUnary) encUnary) :
    ComputableInPolyTime (fun z =>
      (list z).foldl (fun acc l => natModAdd (p z) acc (term (p z) (par z) l)) 0)
      encIn encUnary := by
  let encP := encProd encUnary encB
  let encTop := encProd encP (encList encUnary)
  have hterm' : ComputableInPolyTime (fun q : ((ℕ × β) × ℕ) × ℕ => term q.1.1.1 q.1.1.2 q.2)
      (encProd (encProd encP encUnary) encUnary) encUnary :=
    hterm.comp ((ComputableInPolyTime.id'.fst'.fst').prod ComputableInPolyTime.id'.snd')
  have hfold : ComputableInPolyTime
      (fun q : (ℕ × β) × List ℕ =>
        q.2.foldl (fun acc l => natModAdd q.1.1 acc (term q.1.1 q.1.2 l)) 0)
      encTop encUnary := by
    refine ComputableInPolyTime.foldlWith_inv (encIn := encTop) (encP := encP)
      (encA := encUnary) (encB := encUnary) (encL := encList encUnary)
      (par := Prod.fst) (list := Prod.snd) (init := fun _ => 0)
      (step := fun q acc l => natModAdd q.1 acc (term q.1 q.2 l))
      (by polytime) (by polytime) (by polytime)
      (natModAdd_polyTime (by polytime) (by polytime) hterm')
      (fun q acc => acc ≤ q.1.1) (fun _ => Nat.zero_le _)
      (fun _ _ _ _ _ => natModAdd_le _ _ _)
      (PolyBounded.of_forall_le 4 1 fun _ => le_rfl) (fun q acc h => by
        set L := (encTop q).length
        have hp_le : q.1.1 ≤ L := by enc_len [L, encTop, encP]
        simp only [encUnary_apply, List.length_replicate]
        nlinarith [h.trans hp_le])
  exact (hfold.comp ((hp.prod hpar).prod hlist)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem transEntryNat_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {widths : α → List ℕ} {weights : α → List (List (List (List ℕ)))}
    {k : α → ℕ} {C : α → List (List ℕ)} {j a x : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hwidths : ComputableInPolyTime widths encIn (encList encUnary))
    (hweights : ComputableInPolyTime weights encIn (encList (encList encUnaryMat)))
    (hk : ComputableInPolyTime k encIn encUnary)
    (hC : ComputableInPolyTime C encIn encUnaryMat)
    (hj : ComputableInPolyTime j encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime (fun z =>
      transEntryNat (p z) (widths z) (weights z) (k z) (C z) (j z) (a z) (x z))
      encIn encUnary := by
  let encPar := encProd (encList (encList encUnaryMat))
    (encProd (encProd encUnary encUnaryMat) (encProd encUnary (encProd encUnary encUnary)))
  let term : ℕ →
      List (List (List (List ℕ))) × (ℕ × List (List ℕ)) × ℕ × ℕ × ℕ → ℕ → ℕ :=
    fun p par l => natModMul p ((par.2.1.2.getD l []).getD par.2.2.2.1 0)
      ((((par.1.getD par.2.1.1 []).getD par.2.2.2.2 []).getD l []).getD par.2.2.1 0)
  have hterm : ComputableInPolyTime (fun q => term q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encPar) encUnary) encUnary := by
    dsimp only [term]
    polytime
  dsimp only [transEntryNat]
  exact (foldl_natModAdd_polyTime term hp
    (hweights.prod ((hk.prod hC).prod (hj.prod (ha.prod hx))))
    (show ComputableInPolyTime (fun z => List.range ((widths z).getD (k z) 0))
      encIn (encList encUnary) by polytime)
    hterm).of_enc_eq fun _ => by dsimp only [term, Function.comp_apply]

@[local fun_prop]
private theorem razShpilkaNatTransitionRows_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p numVars : α → ℕ} {widths : α → List ℕ} {weights : α → List (List (List (List ℕ)))}
    {k r : α → ℕ} {C : α → List (List ℕ)}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hn : ComputableInPolyTime numVars encIn encUnary)
    (hwidths : ComputableInPolyTime widths encIn (encList encUnary))
    (hweights : ComputableInPolyTime weights encIn (encList (encList encUnaryMat)))
    (hk : ComputableInPolyTime k encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hC : ComputableInPolyTime C encIn encUnaryMat) :
    ComputableInPolyTime (fun z =>
      razShpilkaNatTransitionRows (p z) (numVars z) (widths z) (weights z) (k z) (r z) (C z))
      encIn encUnaryMat := by
  polytime [razShpilkaNatTransitionRows]

/-- Polynomial-time computability of the runtime-`p` modular layered Raz–Shpilka decider
`razShpilkaNatIsZero`. -/
theorem razShpilkaNatIsZero_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p numVars degree : α → ℕ} {widths : α → List ℕ}
    {weights : α → List (List (List (List ℕ)))}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hn : ComputableInPolyTime numVars encIn encUnary)
    (hd : ComputableInPolyTime degree encIn encUnary)
    (hwidths : ComputableInPolyTime widths encIn (encList encUnary))
    (hweights : ComputableInPolyTime weights encIn (encList (encList encUnaryMat))) :
    ComputableInPolyTime (fun x =>
      razShpilkaNatIsZero (p x) (numVars x) (degree x) (widths x) (weights x)) encIn encBool := by
  let encPar := encProd (encProd encUnary encUnary)
    (encProd (encList encUnary) (encList (encList encUnaryMat)))
  let encSt := encProd (encList encUnary) encUnaryMat
  let encTop := encProd encPar encUnary
  let inv : ((ℕ × ℕ) × (List ℕ × List (List (List (List ℕ))))) × ℕ →
      List ℕ × List (List ℕ) → Prop :=
    fun q st =>
      let L := (encTop q).length
      st.1.length ≤ L + 1 ∧ (∀ i ∈ st.1, i ≤ L) ∧
      st.2.length ≤ L + 1 ∧ ∀ c ∈ st.2, c.length ≤ L + 1 ∧ ∀ y ∈ c, y ≤ q.1.1.1
  have hbase : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List ℕ × List (List (List (List ℕ))))) × ℕ =>
        (List.range q.2).foldl (fun st k =>
          razShpilkaNatStep q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 st k)
          ([0], [[1 % max q.1.1.1 1]]))
      encTop encSt := by
    refine ComputableInPolyTime.foldlWith_inv (encIn := encTop) (encP := encPar)
      (encA := encUnary) (encB := encSt) (encL := encList encUnary)
      (par := Prod.fst) (list := fun q => List.range q.2)
      (init := fun q => ([0], [[1 % max q.1.1.1 1]]))
      (step := fun par st k => razShpilkaNatStep par.1.1 par.1.2 par.2.1 par.2.2 st k)
      (by polytime) (by polytime) (by polytime)
      (basisReduceNat_polyTime (by polytime) (by polytime) (by polytime)) inv ?_ ?_
      (PolyBounded.of_forall_le 24 3 fun _ => le_rfl) ?_
    · intro q
      refine ⟨by simp, by simp, by simp, fun c hc => ?_⟩
      rcases List.mem_singleton.mp hc with rfl
      refine ⟨by simp, fun y hy => ?_⟩
      rcases List.mem_singleton.mp hy with rfl
      exact mod_max_le _ _
    · intro q st k _ _
      set L := (encTop q).length
      set rows := razShpilkaNatTransitionRows q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 k st.1.length st.2
      have hrows_le : rows.length ≤ L := by
        have hlen : rows.length = q.1.2.1.getD (k + 1) 0 := by
          simp [rows, razShpilkaNatTransitionRows]
        rw [hlen]
        exact (getD_nat_le_length_encList_unary _ _).trans (by enc_len [L, encTop, encPar])
      obtain ⟨hb1, hb2, hb3, hb4⟩ := basisReduceNat_spec.2 q.1.1.1 (st.1.length * q.1.1.2) rows
      exact ⟨hb1.trans (hrows_le.trans (Nat.le_succ _)),
        fun i hi => (hb2 i hi).trans hrows_le,
        hb3.le.trans (hrows_le.trans (Nat.le_succ _)),
        fun c hc => ⟨(hb4 c hc).1.trans (hrows_le.trans (Nat.le_succ _)), (hb4 c hc).2⟩⟩
    · intro q st hinv
      set L := (encTop q).length
      obtain ⟨h1, h2, h3, h4⟩ := hinv
      have hp_le : q.1.1.1 ≤ L := by enc_len [L, encTop, encPar]
      have hst1 := length_encList_unary_le h1 fun i hi => h2 i hi
      have hst2 := length_encList_le_mul (encList encUnary) h3 fun c hc =>
        length_encList_unary_le (h4 c hc).1 fun y hy => ((h4 c hc).2 y hy).trans hp_le
      rw [length_encProd]
      nlinarith
  exact ((ComputableInPolyTime.listIsEmpty (encA := encUnary) (encL := encList encUnary)).comp
    (hbase.comp (((hp.prod hn).prod (hwidths.prod hweights)).prod hd)).fst').of_enc_eq
      fun _ => rfl

end NatModPolyTime

end NatModEngine

/-! ### Part 3: Runtime-modulus `ℕ`-modular matrix operations and general-ABP reduction helpers -/

section NatModMatrixOps

private def matZeroNat (m : ℕ) : List (List ℕ) :=
  List.replicate m (List.replicate m 0)

private def matIdNat (p m : ℕ) : List (List ℕ) :=
  (List.range m).map fun i => (List.range m).map fun j => if i == j then 1 % max p 1 else 0

private def matAddNat (p m : ℕ) (A B : List (List ℕ)) : List (List ℕ) :=
  (List.range m).map fun i => (List.range m).map fun j =>
    natModAdd p ((A.getD i []).getD j 0) ((B.getD i []).getD j 0)

private def matMulEntryNat (p m : ℕ) (A B : List (List ℕ)) (i j : ℕ) : ℕ :=
  (List.range m).foldl
    (fun acc k => natModAdd p acc (natModMul p ((A.getD i []).getD k 0) ((B.getD k []).getD j 0)))
    0

/-- Runtime-`p` modular matrix multiplication on `m × m` unary `ℕ` matrices. -/
def matMulNat (p m : ℕ) (A B : List (List ℕ)) : List (List ℕ) :=
  (List.range m).map fun i => (List.range m).map fun j => matMulEntryNat p m A B i j

private def constClosureStepNat (p m : ℕ) (C T : List (List ℕ)) (_ : ℕ) : List (List ℕ) :=
  matAddNat p m (matIdNat p m) (matMulNat p m C T)

/-- Runtime-`p` modular constant-path closure `I + C + … + C^(m - 1)` on an `m × m` matrix
(for `m = 0`, returns the empty `0 × 0` matrix `[]`). -/
def constClosureNat (p m : ℕ) (C : List (List ℕ)) : List (List ℕ) :=
  (List.range m).foldl (constClosureStepNat p m C) (matZeroNat m)

private def generalLayerMatNat (inner d k : ℕ) (stepM lastM : List (List ℕ)) :
    List (List ℕ) :=
  if d == 1 then [[(lastM.getD 0 []).getD (inner + 1) 0]]
  else if k == 0 then [(List.range inner).map fun j => (stepM.getD 0 []).getD (j + 1) 0]
  else if k + 1 == d then
    (List.range inner).map fun i => [(lastM.getD (i + 1) []).getD (inner + 1) 0]
  else
    (List.range inner).map fun i =>
      (List.range inner).map fun j => (stepM.getD (i + 1) []).getD (j + 1) 0

/-- Homogenized degree-`d` layer transition tables built from `stepMats` and `lastMats`. -/
def generalLayerWeightsNat (n inner d : ℕ)
    (stepMats lastMats : List (List (List ℕ))) : List (List (List (List ℕ))) :=
  (List.range d).map fun k =>
    (List.range n).map fun x =>
      generalLayerMatNat inner d k (stepMats.getD x []) (lastMats.getD x [])

private theorem matZeroNat_entry {m i j : ℕ} :
    ((matZeroNat m).getD i []).getD j 0 = 0 := by
  dsimp only [matZeroNat]
  by_cases hi : i < m <;> by_cases hj : j < m <;>
    simp [List.getD_eq_getElem?_getD, hi, hj]

private theorem matAddNat_entry {p m : ℕ} [NeZero p] (A B : List (List ℕ))
    {i j : ℕ} (hi : i < m) (hj : j < m) :
    (((matAddNat p m A B).getD i []).getD j 0 : ZMod p) =
      ((A.getD i []).getD j 0 : ZMod p) + ((B.getD i []).getD j 0 : ZMod p) := by
  dsimp only [matAddNat]
  rw [List.getD_map_range _ _ hi, List.getD_map_range _ _ hj, natCast_natModAdd]

private theorem matIdNat_entry {p m i j : ℕ} [NeZero p] (hi : i < m) (hj : j < m) :
    (((matIdNat p m).getD i []).getD j 0 : ZMod p) = if i = j then 1 else 0 := by
  dsimp only [matIdNat]
  rw [List.getD_map_range _ _ hi, List.getD_map_range _ _ hj]
  by_cases hij : i = j
  · simp [hij, Nat.max_eq_left (NeZero.one_le (n := p)), ZMod.natCast_mod]
  · simp [hij]

/-- Entrywise correspondence between `matMulNat` and matrix multiplication over `ZMod p` for any
nonzero modulus `[NeZero p]`. -/
theorem matMulNat_entry {p m : ℕ} [NeZero p] (A B : List (List ℕ))
    {i j : ℕ} (hi : i < m) (hj : j < m) :
    (((matMulNat p m A B).getD i []).getD j 0 : ZMod p) =
      ∑ k : Fin m, ((A.getD i []).getD k.val 0 : ZMod p) *
        ((B.getD k.val []).getD j 0 : ZMod p) := by
  dsimp only [matMulNat, matMulEntryNat]
  rw [List.getD_map_range _ _ hi, List.getD_map_range _ _ hj, natCast_foldl_natModAdd,
    Nat.cast_zero]
  simp_rw [natCast_natModMul]
  rw [sum_range_eq_foldl_zmod]
  exact (Fin.sum_univ_eq_sum_range _ m).symm

/-- Entrywise correspondence between `constClosureNat p m Cnat` and `∑ r ∈ range m, C ^ r` for any
nonzero modulus `[NeZero p]`. -/
theorem constClosureNat_entry {p m : ℕ} [NeZero p] {Cnat : List (List ℕ)}
    {C : Matrix (Fin m) (Fin m) (ZMod p)}
    (hC : ∀ u v : Fin m, ((Cnat.getD u.val []).getD v.val 0 : ZMod p) = C u v)
    (i j : Fin m) :
    (((constClosureNat p m Cnat).getD i.val []).getD j.val 0 : ZMod p) =
      (∑ r ∈ Finset.range m, C ^ r) i j :=
  hornerMatrixClosure_entry (fun T (u v : Fin m) => (((T.getD u.val []).getD v.val 0 : ℕ) : ZMod p))
    (matZeroNat m) (constClosureStepNat p m Cnat) C
    (fun _ _ => by rw [matZeroNat_entry, Nat.cast_zero])
    (fun T _ u v => by
      dsimp only [constClosureStepNat]
      rw [matAddNat_entry _ _ u.isLt v.isLt, matIdNat_entry u.isLt v.isLt,
        matMulNat_entry _ _ u.isLt v.isLt]
      simp only [Fin.val_eq_val]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [hC u k])
    m i j

/-- Every in-bounds entry of `constClosureNat p m Cnat` is strictly below any positive `p`. -/
theorem constClosureNat_entry_lt {p m : ℕ} (hp : 0 < p) (Cnat : List (List ℕ))
    {i j : ℕ} (hi : i < m) (hj : j < m) :
    ((constClosureNat p m Cnat).getD i []).getD j 0 < p := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  dsimp only [constClosureNat]
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    constClosureStepNat, matAddNat, List.getD_map_range _ _ hi, List.getD_map_range _ _ hj]
  exact (Nat.mod_lt _ (by omega : 0 < max p 1)).trans_eq (Nat.max_eq_left hp)

/-- Entry lookup for `generalLayerWeightsNat`. -/
theorem generalLayerWeightsNat_entry {n inner d k x l j : ℕ}
    (stepMats lastMats : List (List (List ℕ))) (hk : k < d) (hx : x < n)
    (hl : l < if k = 0 ∨ k = d then 1 else inner)
    (hj : j < if k + 1 = 0 ∨ k + 1 = d then 1 else inner) :
    ((((generalLayerWeightsNat n inner d stepMats lastMats).getD k []).getD x []).getD l []).getD j
        0 =
      if d = 1 then ((lastMats.getD x []).getD 0 []).getD (inner + 1) 0
      else if k = 0 then ((stepMats.getD x []).getD 0 []).getD (j + 1) 0
      else if k + 1 = d then ((lastMats.getD x []).getD (l + 1) []).getD (inner + 1) 0
      else ((stepMats.getD x []).getD (l + 1) []).getD (j + 1) 0 := by
  dsimp only [generalLayerWeightsNat]
  rw [List.getD_map_range _ _ hk, List.getD_map_range _ _ hx]
  dsimp only [generalLayerMatNat]
  by_cases hd1 : d = 1
  · subst hd1
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    have hl0 : l = 0 := Nat.lt_one_iff.mp (by simpa using hl)
    have hj0 : j = 0 := Nat.lt_one_iff.mp (by simpa using hj)
    simp [hl0, hj0]
  · have hbd1 : (d == 1) = false := beq_false_of_ne hd1
    by_cases hk0 : k = 0
    · subst hk0
      have hl0 : l = 0 := Nat.lt_one_iff.mp (by simpa using hl)
      have hj' : j < inner := by simpa [hd1, Ne.symm hd1] using hj
      simp only [hbd1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hl0,
        List.getD_cons_zero]
      rw [List.getD_map_range _ _ hj']
      simp [hd1]
    · have hbk0 : (k == 0) = false := beq_false_of_ne hk0
      by_cases hkd : k + 1 = d
      · have hk_ne_d : k ≠ d := by omega
        have hl' : l < inner := by simpa [hk0, hk_ne_d] using hl
        have hj0 : j = 0 := Nat.lt_one_iff.mp (by simpa [hkd] using hj)
        simp only [hbd1, hbk0, Bool.false_eq_true, ↓reduceIte, hkd, beq_self_eq_true]
        rw [List.getD_map_range _ _ hl', hj0, List.getD_cons_zero]
        simp [hd1, hk0]
      · have hbkd : (k + 1 == d) = false := beq_false_of_ne hkd
        have hk_ne_d : k ≠ d := by omega
        have hl' : l < inner := by simpa [hk0, hk_ne_d] using hl
        have hj' : j < inner := by simpa [hkd] using hj
        simp only [hbd1, hbk0, hbkd, Bool.false_eq_true, ↓reduceIte]
        rw [List.getD_map_range _ _ hl', List.getD_map_range _ _ hj']
        simp [hd1, hk0, hkd]

section NatModMatrixPolyTime

open ComputableInPolyTime

attribute [local fun_prop] polytime_getElem?_getD natModAdd_polyTime natModMul_polyTime

@[local fun_prop]
private theorem matIdNat_polyTime {α : Type} {encIn : α ↪ List Bool} {p m : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun z => matIdNat (p z) (m z)) encIn encUnaryMat := by
  polytime [matIdNat]

@[local fun_prop]
private theorem matMulEntryNat_polyTime {α : Type} {encIn : α ↪ List Bool} {p m : α → ℕ}
    {A B : α → List (List ℕ)} {i j : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hA : ComputableInPolyTime A encIn encUnaryMat)
    (hB : ComputableInPolyTime B encIn encUnaryMat)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun z => matMulEntryNat (p z) (m z) (A z) (B z) (i z) (j z))
      encIn encUnary := by
  let encPar := encProd (encProd encUnaryMat encUnaryMat) (encProd encUnary encUnary)
  let term : ℕ → (List (List ℕ) × List (List ℕ)) × ℕ × ℕ → ℕ → ℕ :=
    fun p par k => natModMul p ((par.1.1.getD par.2.1 []).getD k 0)
      ((par.1.2.getD k []).getD par.2.2 0)
  have hterm : ComputableInPolyTime (fun q => term q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encPar) encUnary) encUnary := by
    dsimp only [term]
    polytime
  dsimp only [matMulEntryNat]
  exact (foldl_natModAdd_polyTime term hp ((hA.prod hB).prod (hi.prod hj))
    (ComputableInPolyTime.range.comp hm) hterm).of_enc_eq
      fun _ => by dsimp only [term, Function.comp_apply]

/-- Polynomial-time computability of `matMulNat`. -/
@[local fun_prop]
theorem matMulNat_polyTime {α : Type} {encIn : α ↪ List Bool} {p m : α → ℕ}
    {A B : α → List (List ℕ)}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hA : ComputableInPolyTime A encIn encUnaryMat)
    (hB : ComputableInPolyTime B encIn encUnaryMat) :
    ComputableInPolyTime (fun z => matMulNat (p z) (m z) (A z) (B z)) encIn encUnaryMat := by
  polytime [matMulNat]

/-- Polynomial-time computability of `constClosureNat`. -/
@[local fun_prop]
theorem constClosureNat_polyTime {α : Type} {encIn : α ↪ List Bool} {p m : α → ℕ}
    {C : α → List (List ℕ)}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hC : ComputableInPolyTime C encIn encUnaryMat) :
    ComputableInPolyTime (fun z => constClosureNat (p z) (m z) (C z)) encIn encUnaryMat := by
  let encPar := encProd (encProd encUnary encUnary) encUnaryMat
  let encMat := encUnaryMat
  let encTop := encProd encPar encUnary
  let inv : ((ℕ × ℕ) × List (List ℕ)) × ℕ → List (List ℕ) → Prop := fun q T =>
    T.length ≤ q.1.1.2 ∧ ∀ r ∈ T, r.length ≤ q.1.1.2 ∧ ∀ y ∈ r, y ≤ q.1.1.1
  have hfold : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List ℕ)) × ℕ =>
        (List.range q.2).foldl (constClosureStepNat q.1.1.1 q.1.1.2 q.1.2)
          (matZeroNat q.1.1.2))
      encTop encMat := by
    refine ComputableInPolyTime.foldlWith_inv (encIn := encTop) (encP := encPar)
      (encA := encUnary) (encB := encMat) (encL := encList encUnary)
      (par := Prod.fst) (list := fun q => List.range q.2)
      (init := fun q => matZeroNat q.1.1.2)
      (step := fun par T k => constClosureStepNat par.1.1 par.1.2 par.2 T k)
      (by polytime) (by polytime) (by polytime [matZeroNat])
      (by polytime [constClosureStepNat, matAddNat]) inv ?_ ?_
      (PolyBounded.of_forall_le 8 3 fun _ => le_rfl) ?_
    · intro q
      refine ⟨by simp [matZeroNat], fun r hr => ?_⟩
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hr
      refine ⟨by simp, fun y hy => ?_⟩
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hy
      exact Nat.zero_le _
    · intro q T k _ _
      refine ⟨by simp [constClosureStepNat, matAddNat], fun r hr => ?_⟩
      dsimp only [constClosureStepNat, matAddNat] at hr
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
      refine ⟨by simp, fun y hy => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact natModAdd_le _ _ _
    · intro q T hinv
      set L := (encTop q).length
      have hp_le : q.1.1.1 ≤ L := by enc_len [L, encTop, encPar]
      have hm_le : q.1.1.2 ≤ L := by enc_len [L, encTop, encPar]
      have hlen := length_encList_le_mul (encList encUnary) (hinv.1.trans hm_le) fun r hr =>
        length_encList_unary_le ((hinv.2 r hr).1.trans hm_le)
          fun y hy => ((hinv.2 r hr).2 y hy).trans hp_le
      nlinarith
  exact (hfold.comp ((hp.prod hm).prod hC |>.prod hm)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem generalLayerMatNat_polyTime {α : Type} {encIn : α ↪ List Bool} {inner d k : α → ℕ}
    {stepM lastM : α → List (List ℕ)}
    (hi : ComputableInPolyTime inner encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hs : ComputableInPolyTime stepM encIn encUnaryMat)
    (hl : ComputableInPolyTime lastM encIn encUnaryMat) :
    ComputableInPolyTime (fun z => generalLayerMatNat (inner z) (d z) (k z) (stepM z) (lastM z))
      encIn encUnaryMat := by
  polytime [generalLayerMatNat]

/-- Polynomial-time computability of `generalLayerWeightsNat`. -/
@[local fun_prop]
theorem generalLayerWeightsNat_polyTime {α : Type} {encIn : α ↪ List Bool} {n inner d : α → ℕ}
    {stepMats lastMats : α → List (List (List ℕ))}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hi : ComputableInPolyTime inner encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hs : ComputableInPolyTime stepMats encIn (encList encUnaryMat))
    (hl : ComputableInPolyTime lastMats encIn (encList encUnaryMat)) :
    ComputableInPolyTime
      (fun z => generalLayerWeightsNat (n z) (inner z) (d z) (stepMats z) (lastMats z))
      encIn (encList (encList encUnaryMat)) := by
  polytime [generalLayerWeightsNat]

end NatModMatrixPolyTime

end NatModMatrixOps

end Cslib.Circuits.Arithmetic
