/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.GeneralABP
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.Layered
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.LayeredPolyTime
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.RatModPolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.NumberTheory.PrimeAvoidance
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Deterministic polynomial-time Raz–Shpilka PIT and equivalence over `ℚ`

This module certifies deterministic polynomial-time (`ComputableInPolyTime`) polynomial identity
testing and equivalence over the rational numbers `ℚ` for both layered and general non-commutative
arithmetic branching programs (ABPs), via modular prime-avoidance reductions using
`RazShpilkaPIT.RatModPolyTime`.

## Main definitions

* `Cslib.Circuits.Arithmetic.NoncommABPRatData`, `encNoncommABPRatData`,
  `NoncommABPRatPairData`, `encNoncommABPRatPairData`, `NoncommABPPITRat`,
  `NoncommABPEquivRat`, `razShpilkaRatDataIsZero`, `razShpilkaRatDataEquiv`.
* `Cslib.Circuits.Arithmetic.GeneralNoncommABPRatData`, `encGeneralNoncommABPRatData`,
  `GeneralNoncommABPRatPairData`, `encGeneralNoncommABPRatPairData`, `GeneralNoncommABPPITRat`,
  `GeneralNoncommABPEquivRat`, `razShpilkaGeneralRatDataIsZero`, `razShpilkaGeneralRatDataEquiv`.

## Main results

* `Cslib.Circuits.Arithmetic.razShpilkaRatDataIsZero_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaRatDataIsZero_polyTime`,
  `Cslib.Circuits.Arithmetic.razShpilkaRatDataEquiv_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaRatDataEquiv_polyTime`.
* `Cslib.Circuits.Arithmetic.razShpilkaGeneralRatDataIsZero_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaGeneralRatDataIsZero_polyTime`,
  `Cslib.Circuits.Arithmetic.razShpilkaGeneralRatDataEquiv_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaGeneralRatDataEquiv_polyTime`.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits FreeAlgebra Turing.MultiTapeTM ComputableInPolyTime

attribute [local fun_prop] matMulNat_polyTime constClosureNat_polyTime
  generalLayerWidthsNat_polyTime generalLayerWeightsNat_polyTime polytime_getElem?_getD
  ratDenCoprimeMod_polyTime ratModNat_polyTime razShpilkaNatIsZero_polyTime

/-! ### Part 1: Shared denominator-product, bit-bound, and word-coefficient helpers -/

section RatSharedHelpers

private def listDenProd : List ℚ → ℕ
  | [] => 1
  | q :: qs => q.den * listDenProd qs

private theorem listDenProd_pos : ∀ qs : List ℚ, 0 < listDenProd qs
  | [] => Nat.one_pos
  | q :: qs => Nat.mul_pos q.pos (listDenProd_pos qs)

private theorem den_dvd_listDenProd : ∀ {qs : List ℚ} {q : ℚ}, q ∈ qs → q.den ∣ listDenProd qs
  | _ :: qs, q, hq => by
    rcases List.mem_cons.mp hq with rfl | h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (den_dvd_listDenProd h) _

private theorem not_dvd_listDenProd_iff {p : ℕ} [Fact p.Prime] :
    ∀ qs : List ℚ, ¬ p ∣ listDenProd qs ↔ ∀ q ∈ qs, q.den % p ≠ 0
  | [] => by simp [listDenProd, (Fact.out : p.Prime).not_dvd_one]
  | q :: qs => by
    rw [listDenProd, (Fact.out : p.Prime).dvd_mul, not_or, not_dvd_listDenProd_iff qs,
      Nat.dvd_iff_mod_eq_zero]
    simp only [List.mem_cons, forall_eq_or_imp, ne_eq]

private theorem listDenProd_le_two_pow {B : ℕ} :
    ∀ {qs : List ℚ}, (∀ q ∈ qs, (encRat q).length ≤ B) → listDenProd qs ≤ 2 ^ (qs.length * B)
  | [], _ => by simp [listDenProd]
  | q :: qs, hB => by
    have hq : q.den ≤ 2 ^ B := (den_lt_two_pow_length_encRat q).le.trans
      (Nat.pow_le_pow_right (by omega) (hB q List.mem_cons_self))
    have ht := listDenProd_le_two_pow fun x hx => hB x (List.mem_cons_of_mem q hx)
    calc q.den * listDenProd qs ≤ 2 ^ B * 2 ^ (qs.length * B) := Nat.mul_le_mul hq ht
      _ = 2 ^ ((q :: qs).length * B) := by
          rw [← pow_add, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem flatten_length_le {α : Type*} {ll : List (List α)} {a b : ℕ}
    (ha : ll.length ≤ a) (hb : ∀ l ∈ ll, l.length ≤ b) :
    ll.flatten.length ≤ a * b := by
  induction ll generalizing a with
  | nil => simp
  | cons l ls ih =>
    cases a with
    | zero => simp at ha
    | succ a' =>
      have := hb l List.mem_cons_self
      have := ih (Nat.succ_le_succ_iff.mp ha) fun r hr => hb r (List.mem_cons_of_mem l hr)
      rw [List.flatten_cons, List.length_append, Nat.succ_mul]
      omega

private theorem bound_of_encRat_le {q : ℚ} {L : ℕ} (h : (encRat q).length ≤ L) :
    q.num.natAbs ≤ 2 ^ L ∧ q.den ≤ 2 ^ L :=
  ⟨(natAbs_num_lt_two_pow_length_encRat q).le.trans (Nat.pow_le_pow_right (by omega) h),
   (den_lt_two_pow_length_encRat q).le.trans (Nat.pow_le_pow_right (by omega) h)⟩

private theorem getD_mem_of_lt {α : Type*} {l : List α} {i : ℕ} (d : α) (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

private theorem getD_map_of_zero {α β : Type*} (f : α → β) (a₀ : α) (b₀ : β) (hf : f a₀ = b₀)
    (l : List α) (i : ℕ) : (l.map f).getD i b₀ = f (l.getD i a₀) := by
  by_cases h : i < l.length
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, Nat.not_lt.mp h, hf]

private theorem clear_rat_of_dvd {S M : ℕ} (hS : 0 < S) {q : ℚ}
    (hq_dvd : q.den ∣ S) (hM : q.num.natAbs ≤ M) :
    ∃ zq : ℤ, (S : ℚ) * q = (zq : ℚ) ∧ zq.natAbs ≤ S * M ∧
      (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ S → (zq : ZMod p) = (S : ZMod p) * ratToZMod p q) := by
  obtain ⟨c, hc⟩ := hq_dvd
  have hzq : (S : ℚ) * q = ((q.num * (c : ℤ) : ℤ) : ℚ) := by
    have hS_eq : (S : ℚ) = (c : ℚ) * (q.den : ℚ) := by
      exact_mod_cast hc.trans (mul_comm _ _)
    rw [hS_eq, mul_assoc, Rat.den_mul_eq_num]
    push_cast
    ring
  have hbnd : (q.num * (c : ℤ)).natAbs ≤ S * M := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hc_le : c ≤ S := by
      have := q.pos
      nlinarith
    exact (Nat.mul_le_mul hM hc_le).trans (Nat.mul_comm M S).le
  exact ⟨q.num * (c : ℤ), hzq, hbnd,
    fun p _ hpS => natCast_cleared_eq_mul_ratToZMod hS hpS hzq⟩

private theorem clear_mul_eq {S Sr a b : ℚ} {z1 z2 : ℤ}
    (h1 : S * a = (z1 : ℚ)) (h2 : Sr * b = (z2 : ℚ)) :
    (S * Sr) * (a * b) = ((z1 * z2 : ℤ) : ℚ) := by
  rw [show (S * Sr) * (a * b) = (S * a) * (Sr * b) by ring, h1, h2, Int.cast_mul]

private theorem natCast_int_ne_zero {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : ¬ p ∣ z.natAbs) :
    (z : ZMod p) ≠ 0 := by
  intro h
  exact hz (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h))

private theorem rat_pit_iff_of_clearing_witness {n d exponent : ℕ}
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
  constructor
  · intro hall
    by_contra hne
    obtain ⟨w, hw_ne⟩ := FreeAlgebra.exists_coeff_ne_zero hne
    obtain ⟨z, hz_eq, hz_mod, hlt⟩ := hwit w
    have hpow_pos : 0 < denProd ^ d := pow_pos hden_pos _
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
    have hpow_pos : 0 < denProd ^ d := pow_pos hden_pos _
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

private theorem rat_all_primes_eq_true_iff (bound : ℕ) (checkCop testMod : ℕ → Bool) :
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

private theorem lt_two_pow_self_add (n k : ℕ) : n < 2 ^ (n + k) :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))

private theorem coeff_ofList_cons {R : Type*} [CommSemiring R] {X : Type*}
    [Fintype X] (x : X) (xs : List X) (a : R) (w : X → R) (b : FreeAlgebra R X) :
    coeff (FreeMonoid.ofList (x :: xs))
      ((algebraMap R (FreeAlgebra R X) a + ∑ y : X, w y • ι R y) * b) =
      a * coeff (FreeMonoid.ofList (x :: xs)) b + w x * coeff (FreeMonoid.ofList xs) b := by
  classical
  rw [add_mul, ← Algebra.smul_def, Finset.sum_mul, map_add, map_smul, smul_eq_mul, map_sum]
  congr 1
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
  · rw [smul_mul_assoc, map_smul, FreeAlgebra.coeff_mul, FreeMonoid.toList_ofList,
      List.length_cons, Finset.sum_eq_single 1]
    · simp [coeff_ι]
    · intro i hi_mem hi
      have hi_lt : i < xs.length + 2 := Finset.mem_range.mp hi_mem
      rw [(isHomogeneous_ι x).coeff_eq_zero (by
        simp
        omega), zero_mul]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro y _ hy
    rw [smul_mul_assoc, map_smul, FreeAlgebra.coeff_mul, FreeMonoid.toList_ofList,
      List.length_cons, Finset.sum_eq_zero (fun i hi_mem => ?_), smul_zero]
    have hi_lt : i < xs.length + 2 := Finset.mem_range.mp hi_mem
    by_cases hi1 : i = 1
    · subst hi1
      simp only [List.take_succ_cons, List.take_zero, coeff_ι]
      change Finsupp.single (FreeMonoid.of y) (1 : R) (FreeMonoid.of x) * _ = 0
      rw [Finsupp.single_eq_of_ne (FreeMonoid.of_injective.ne hy.symm), zero_mul]
    · rw [(isHomogeneous_ι y).coeff_eq_zero (by
        simp
        omega), zero_mul]

private theorem coeff_one_const_var_mul {R : Type*} [CommSemiring R] {X : Type*} [Fintype X]
    (a : R) (w : X → R) (b : FreeAlgebra R X) :
    coeff (1 : FreeMonoid X) ((algebraMap R (FreeAlgebra R X) a + ∑ y : X, w y • ι R y) * b) =
      a * coeff (1 : FreeMonoid X) b := by
  rw [add_mul, ← Algebra.smul_def, Finset.sum_mul, map_add, map_smul, smul_eq_mul, map_sum]
  have h0 : ∑ y : X, coeff (1 : FreeMonoid X) ((w y • ι R y) * b) = 0 := by
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [smul_mul_assoc, map_smul, FreeAlgebra.coeff_mul, FreeMonoid.toList_one, List.length_nil,
      Finset.sum_range_one, List.take_nil, (isHomogeneous_ι y).coeff_eq_zero (by simp), zero_mul,
      smul_zero]
  rw [h0, add_zero]

end RatSharedHelpers

/-! ### Part 2: Layered non-commutative ABP PIT and equivalence over `ℚ` -/

section LayeredRat

/-- Encoding of a rational matrix `List (List ℚ)` with binary entries via `encRat`. -/
abbrev encRatMat : List (List ℚ) ↪ List Bool :=
  encList (encList encRat)

/-- Encoding of a list of rational matrices `List (List (List ℚ))` via `encRatMat`. -/
abbrev encRatMatList : List (List (List ℚ)) ↪ List Bool :=
  encList encRatMat

/-- Encoding of layered rational transition weights `List (List (List (List ℚ)))` via
`encRatMatList`. -/
abbrev encRatMatLayers : List (List (List (List ℚ))) ↪ List Bool :=
  encList encRatMatList

/-- Serializable representation of a layered non-commutative ABP over `ℚ`. -/
structure NoncommABPRatData where
  /-- Number of input variables `n`. -/
  numVars : ℕ
  /-- Homogeneous degree `d`. -/
  degree : ℕ
  /-- Layer widths `[w₀, …, w_d]`. -/
  widths : List ℕ
  /-- Layer-major rational transition matrices `weights[k][x][i][j]`. -/
  weights : List (List (List (List ℚ)))
  deriving Repr

/-- Encoding of `NoncommABPRatData`: structural `ℕ` fields (`numVars`, `degree`, `widths`) in
unary via `encUnary`, rational transition weights in binary via `encRat`. -/
enc_structure encNoncommABPRatData : NoncommABPRatData where
  numVars : encUnary,
  degree : encUnary,
  widths : (encList encUnary),
  weights : encRatMatLayers

/-- Serializable pair of layered non-commutative ABPs sharing `(numVars, degree)` over `ℚ`. -/
structure NoncommABPRatPairData where
  /-- Shared number of variables `n`. -/
  numVars : ℕ
  /-- Shared homogeneous degree `d`. -/
  degree : ℕ
  /-- Left ABP layer widths. -/
  lhsWidths : List ℕ
  /-- Left ABP rational transition matrices. -/
  lhsWeights : List (List (List (List ℚ)))
  /-- Right ABP layer widths. -/
  rhsWidths : List ℕ
  /-- Right ABP rational transition matrices. -/
  rhsWeights : List (List (List (List ℚ)))
  deriving Repr

/-- Encoding of `NoncommABPRatPairData`: structural `ℕ` fields in unary via `encUnary`, rational
transition weights in binary via `encRat`. -/
enc_structure encNoncommABPRatPairData : NoncommABPRatPairData where
  numVars : encUnary,
  degree : encUnary,
  lhsWidths : (encList encUnary),
  lhsWeights : encRatMatLayers,
  rhsWidths : (encList encUnary),
  rhsWeights : encRatMatLayers

attribute [local aesop safe apply (rule_sets := [PolyTime])] encNoncommABPRatData_mk_polyTime

/-- Interpret a serialized `NoncommABPRatData` as a formal `NoncommABP ℚ (Fin D.numVars)
D.degree`. -/
@[expose] def NoncommABPRatData.toNoncommABP (D : NoncommABPRatData) :
    NoncommABP ℚ (Fin D.numVars) D.degree where
  width k := if k = 0 ∨ k = D.degree then 1 else D.widths.getD k 0
  width_zero := by simp
  width_deg := by simp
  weight k x := Matrix.of fun i j =>
    (((D.weights.getD k []).getD x.val []).getD i.val []).getD j.val 0

/-- Dimension and boundary well-formedness predicate for `NoncommABPRatData`. -/
structure NoncommABPRatData.WellFormed (D : NoncommABPRatData) : Prop where
  /-- Width table has one entry for each layer `0, …, degree`. -/
  widths_length : D.widths.length = D.degree + 1
  /-- Source layer has width `1`. -/
  width_zero : D.widths.getD 0 0 = 1
  /-- Sink layer has width `1`. -/
  width_deg : D.widths.getD D.degree 0 = 1
  /-- Weight table has one transition layer per degree step. -/
  weights_length : D.weights.length = D.degree
  /-- Every layer `k < degree` has `numVars` matrices of shape `width k × width (k + 1)`. -/
  layer_shapes : ∀ k < D.degree,
    (D.weights.getD k []).length = D.numVars ∧
    ∀ x ∈ D.weights.getD k [],
      x.length = D.widths.getD k 0 ∧ ∀ r ∈ x, r.length = D.widths.getD (k + 1) 0

private def NoncommABPRatData.checkWellFormed (D : NoncommABPRatData) : Bool :=
  (D.widths.length == D.degree + 1) &&
  (D.widths.getD 0 0 == 1) &&
  (D.widths.getD D.degree 0 == 1) &&
  (D.weights.length == D.degree) &&
  (List.range D.degree).all fun k =>
    let wk := D.widths.getD k 0
    let wk1 := D.widths.getD (k + 1) 0
    let layer := D.weights.getD k []
    (layer.length == D.numVars) &&
    layer.all fun x => (x.length == wk) && x.all fun r => r.length == wk1

private theorem NoncommABPRatData.checkWellFormed_eq_true_iff (D : NoncommABPRatData) :
    D.checkWellFormed = true ↔ D.WellFormed := by
  dsimp only [NoncommABPRatData.checkWellFormed]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  exact ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
    fun h => ⟨⟨⟨⟨h.widths_length, h.width_zero⟩, h.width_deg⟩, h.weights_length⟩,
      h.layer_shapes⟩⟩

private theorem NoncommABPRatData.widthAt_eq {D : NoncommABPRatData} (hwf : D.WellFormed)
    (k : ℕ) : D.toNoncommABP.width k = D.widths.getD k 0 := by
  dsimp only [NoncommABPRatData.toNoncommABP]
  split_ifs with h
  · rcases h with rfl | rfl
    · exact hwf.width_zero.symm
    · exact hwf.width_deg.symm
  · rfl

/-- Language of well-formed rational layered ABPs computing the zero polynomial in
`FreeAlgebra ℚ (Fin D.numVars)`. -/
@[expose] def NoncommABPPITRat : Set NoncommABPRatData :=
  { D | D.WellFormed ∧ D.toNoncommABP.polynomial = 0 }

/-- Left rational layered ABP of a pair. -/
@[expose] def NoncommABPRatPairData.lhs (P : NoncommABPRatPairData) : NoncommABPRatData :=
  ⟨P.numVars, P.degree, P.lhsWidths, P.lhsWeights⟩

/-- Right rational layered ABP of a pair. -/
@[expose] def NoncommABPRatPairData.rhs (P : NoncommABPRatPairData) : NoncommABPRatData :=
  ⟨P.numVars, P.degree, P.rhsWidths, P.rhsWeights⟩

/-- Language of well-formed rational layered ABP pairs computing the same polynomial over `ℚ`. -/
@[expose] def NoncommABPEquivRat : Set NoncommABPRatPairData :=
  { P | P.lhs.WellFormed ∧ P.rhs.WellFormed ∧
    P.lhs.toNoncommABP.polynomial = P.rhs.toNoncommABP.polynomial }

private def NoncommABPRatData.toNoncommABPMod (p : ℕ) (D : NoncommABPRatData) :
    NoncommABP (ZMod p) (Fin D.numVars) D.degree where
  width := D.toNoncommABP.width
  width_zero := D.toNoncommABP.width_zero
  width_deg := D.toNoncommABP.width_deg
  weight k x := Matrix.of fun i j =>
    ratToZMod p ((((D.weights.getD k []).getD x.val []).getD i.val []).getD j.val 0)

private def NoncommABPRatData.checkDenCoprime (p : ℕ) (D : NoncommABPRatData) : Bool :=
  D.weights.all fun layer =>
    layer.all fun mat => mat.all fun row => row.all fun q => q.den % p != 0

private def NoncommABPRatData.reduceWeights (p : ℕ) (D : NoncommABPRatData) :
    List (List (List (List ℕ))) :=
  D.weights.map fun layer =>
    layer.map fun mat => mat.map fun row => row.map fun q => ratModNat p q

private def layeredCutoff (L : ℕ) : ℕ :=
  (6 * (3 * (L + 1) ^ 6 + 1)) ^ 2 + 1

private def razShpilkaRatModStep (D : NoncommABPRatData) (p : ℕ) : Bool :=
  !(decide (Nat.Prime p) && D.checkDenCoprime p) ||
    razShpilkaNatIsZero p D.numVars D.degree D.widths (D.reduceWeights p)

/-- Deterministic polynomial-time PIT decider for `NoncommABPRatData` over `ℚ`. -/
def razShpilkaRatDataIsZero (D : NoncommABPRatData) : Bool :=
  D.checkWellFormed &&
  (List.range (layeredCutoff (encNoncommABPRatData D).length)).all fun p =>
    razShpilkaRatModStep D p

private theorem reduceWeights_entry (p : ℕ) (D : NoncommABPRatData) (k x l j : ℕ) :
    ((((D.reduceWeights p).getD k []).getD x []).getD l []).getD j 0 =
      ratModNat p ((((D.weights.getD k []).getD x []).getD l []).getD j 0) := by
  dsimp only [NoncommABPRatData.reduceWeights]
  rw [getD_map_of_zero _ [] [] rfl, getD_map_of_zero _ [] [] rfl,
    getD_map_of_zero _ [] [] rfl, getD_map_of_zero _ 0 0 (ratModNat_zero p)]

private def NoncommABPRatData.entryList (D : NoncommABPRatData) : List ℚ :=
  D.weights.flatten.flatten.flatten

private theorem entryList_props (D : NoncommABPRatData) (hwf : D.WellFormed) :
    let L := (encNoncommABPRatData D).length
    D.entryList.length ≤ (L + 1) ^ 4 ∧ ∀ q ∈ D.entryList, (encRat q).length ≤ L := by
  set L := (encNoncommABPRatData D).length
  have hd_le : D.degree ≤ L := by
    enc_len [L, encNoncommABPRatData_apply, encNoncommABPRatDataFields]
  have hn_le : D.numVars ≤ L := by
    enc_len [L, encNoncommABPRatData_apply, encNoncommABPRatDataFields]
  have hw_le : ∀ w ∈ D.widths, w ≤ L := fun w hw => by
    have h1 := length_le_encList_of_mem encUnary hw
    simp only [encUnary_apply, List.length_replicate] at h1
    enc_len [L, encNoncommABPRatData_apply, encNoncommABPRatDataFields]
  have hwt_len : (encList (encList (encList (encList encRat))) D.weights).length ≤ L := by
    enc_len [L, encNoncommABPRatData_apply, encNoncommABPRatDataFields,
      encRatMatLayers, encRatMatList, encRatMat]
  have hq_len : ∀ q ∈ D.entryList, (encRat q).length ≤ L := fun q hq => by
    rcases List.mem_flatten.mp hq with ⟨row, hrow, hqr⟩
    rcases List.mem_flatten.mp hrow with ⟨mat, hmat, hrm⟩
    rcases List.mem_flatten.mp hmat with ⟨layer, hlayer, hml⟩
    have h1 := length_le_encList_of_mem encRat hqr
    have h2 := length_le_encList_of_mem (encList encRat) hrm
    have h3 := length_le_encList_of_mem (encList (encList encRat)) hml
    have h4 := length_le_encList_of_mem (encList (encList (encList encRat))) hlayer
    omega
  have hlayer_idx : ∀ layer ∈ D.weights, ∃ idx < D.degree, layer = D.weights.getD idx [] :=
    fun layer hl => by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hl
      exact ⟨idx, hwf.weights_length ▸ hidx, (List.getD_eq_getElem _ [] hidx).symm⟩
  have hlen1 : D.weights.flatten.length ≤ D.degree * D.numVars :=
    flatten_length_le hwf.weights_length.le fun layer hl => by
      obtain ⟨idx, hk, rfl⟩ := hlayer_idx layer hl
      exact (hwf.layer_shapes idx hk).1.le
  have hlen2 : D.weights.flatten.flatten.length ≤ (D.degree * D.numVars) * (L + 1) :=
    flatten_length_le hlen1 fun mat hm => by
      obtain ⟨layer, hl, hml⟩ := List.mem_flatten.mp hm
      obtain ⟨idx, hk, rfl⟩ := hlayer_idx layer hl
      have hk_w : idx < D.widths.length := hwf.widths_length.symm ▸ hk.trans (Nat.lt_succ_self _)
      exact ((hwf.layer_shapes idx hk).2 mat hml).1.le.trans
        ((hw_le _ (getD_mem_of_lt 0 hk_w)).trans (Nat.le_succ L))
  have hlen3 : D.entryList.length ≤ (D.degree * D.numVars * (L + 1)) * (L + 1) :=
    flatten_length_le hlen2 fun row hr => by
      obtain ⟨mat, hm, hrm⟩ := List.mem_flatten.mp hr
      obtain ⟨layer, hl, hml⟩ := List.mem_flatten.mp hm
      obtain ⟨idx, hk, rfl⟩ := hlayer_idx layer hl
      have hk1_w : idx + 1 < D.widths.length := hwf.widths_length.symm ▸ Nat.succ_lt_succ hk
      exact (((hwf.layer_shapes idx hk).2 mat hml).2 row hrm).le.trans
        ((hw_le _ (getD_mem_of_lt 0 hk1_w)).trans (Nat.le_succ L))
  refine ⟨hlen3.trans ?_, hq_len⟩
  calc (D.degree * D.numVars * (L + 1)) * (L + 1)
      ≤ ((L + 1) * (L + 1) * (L + 1)) * (L + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul (hd_le.trans (Nat.le_succ L)) (hn_le.trans (Nat.le_succ L))))
    _ = (L + 1) ^ 4 := by ring

private theorem checkDenCoprime_layered_iff (p : ℕ) (D : NoncommABPRatData) :
    D.checkDenCoprime p = true ↔ ∀ q ∈ D.entryList, q.den % p ≠ 0 := by
  simp only [NoncommABPRatData.checkDenCoprime, NoncommABPRatData.entryList,
    List.all_eq_true, bne_iff_ne, ne_eq, List.mem_flatten]
  constructor
  · rintro h q ⟨row, ⟨mat, ⟨layer, hl, hm⟩, hr⟩, hq⟩
    exact h layer hl mat hm row hr q hq
  · intro h layer hl mat hm row hr q hq
    exact h q ⟨row, ⟨mat, ⟨layer, hl, hm⟩, hr⟩, hq⟩

private theorem layered_entry_mem_entryList {D : NoncommABPRatData} (hwf : D.WellFormed)
    {k : ℕ} (hk : k < D.degree) (x : Fin D.numVars)
    (i : Fin (D.toNoncommABP.width k)) (j : Fin (D.toNoncommABP.width (k + 1))) :
    ((((D.weights.getD k []).getD x.val []).getD i.val []).getD j.val 0) ∈ D.entryList := by
  have hk_len : k < D.weights.length := hwf.weights_length.symm ▸ hk
  have hlayer := hwf.layer_shapes k hk
  have hx_len : x.val < (D.weights.getD k []).length := hlayer.1.symm ▸ x.isLt
  have hmat := hlayer.2 ((D.weights.getD k []).getD x.val []) (getD_mem_of_lt [] hx_len)
  have hi_eq : D.toNoncommABP.width k = D.widths.getD k 0 := D.widthAt_eq hwf k
  have hj_eq : D.toNoncommABP.width (k + 1) = D.widths.getD (k + 1) 0 := D.widthAt_eq hwf (k + 1)
  have hi_len : i.val < ((D.weights.getD k []).getD x.val []).length := by
    rw [hmat.1, ← hi_eq]
    exact i.isLt
  have hrow := hmat.2 (((D.weights.getD k []).getD x.val []).getD i.val [])
    (getD_mem_of_lt [] hi_len)
  have hj_len : j.val < (((D.weights.getD k []).getD x.val []).getD i.val []).length := by
    rw [hrow, ← hj_eq]
    exact j.isLt
  refine List.mem_flatten.mpr ⟨_, List.mem_flatten.mpr ⟨_, List.mem_flatten.mpr
    ⟨_, getD_mem_of_lt [] hk_len, getD_mem_of_lt [] hx_len⟩, getD_mem_of_lt [] hi_len⟩,
    getD_mem_of_lt 0 hj_len⟩

private theorem layered_clearing {D : NoncommABPRatData} (hwf : D.WellFormed)
    (S : ℕ) (hS_pos : 0 < S) (hS_dvd : ∀ q ∈ D.entryList, q.den ∣ S)
    {M : ℕ} (hM : ∀ q ∈ D.entryList, q.num.natAbs ≤ M ∧ q.den ≤ M)
    {W : ℕ} (hW : ∀ k ≤ D.degree, D.toNoncommABP.width k ≤ W) :
    ∀ k (_ : k ≤ D.degree) (w : FreeMonoid (Fin D.numVars)) (l : Fin (D.toNoncommABP.width k)),
      ∃ z : ℤ, (S ^ k : ℚ) * coeff w (D.toNoncommABP.pre k l) = (z : ℚ) ∧
        z.natAbs ≤ (W * S * M) ^ k ∧
        (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ S →
          (z : ZMod p) = (S : ZMod p) ^ k * coeff w ((D.toNoncommABPMod p).pre k l)) := by
  intro k
  induction k with
  | zero =>
    intro _ w l
    have hpre1 : D.toNoncommABP.pre 0 l = 1 := NoncommABP.pre_zero _ _
    have hpre2 : ∀ p : ℕ, (D.toNoncommABPMod p).pre 0 l = 1 := fun p => NoncommABP.pre_zero _ _
    rw [hpre1, coeff_one]
    by_cases hw : w = 1
    · subst hw
      refine ⟨1, by simp, by simp, fun p _ _ => by simp [hpre2 p, coeff_one]⟩
    · refine ⟨0, by simp [Ne.symm hw], by simp, fun p _ _ => by simp [hpre2 p, coeff_one, hw]⟩
  | succ k ih =>
    intro hkd w l
    by_cases hlen : w.toList.length = k + 1
    · have hk : k < D.degree := hkd
      obtain ⟨v, hv⟩ := FreeMonoid.exists_ofFn_eq w hlen
      have hv_snoc : v = Fin.snoc (Fin.init v) (v (Fin.last k)) := (Fin.snoc_init_self v).symm
      rw [← hv, hv_snoc, FreeMonoid.ofFn_snoc]
      set x := v (Fin.last k)
      set w' := FreeMonoid.ofFn (Fin.init v)
      rw [NoncommABP.coeff_pre_succ]
      have hterm : ∀ i : Fin (D.toNoncommABP.width k), ∃ z_i : ℤ,
          (S ^ (k + 1) : ℚ) *
            (coeff w' (D.toNoncommABP.pre k i) * D.toNoncommABP.weight k x i l) = (z_i : ℚ) ∧
          z_i.natAbs ≤ S * M * (W * S * M) ^ k ∧
          (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ S →
            (z_i : ZMod p) = (S : ZMod p) ^ (k + 1) *
              (coeff w' ((D.toNoncommABPMod p).pre k i) *
                (D.toNoncommABPMod p).weight k x i l)) := by
        intro i
        obtain ⟨z_pre, hz_pre, hb_pre, hmod_pre⟩ := ih hk.le w' i
        set q := (((D.weights.getD k []).getD x.val []).getD i.val []).getD l.val 0
        have hq_mem : q ∈ D.entryList := layered_entry_mem_entryList hwf hk x i l
        obtain ⟨zq, hz_q, hq_bound, hz_qm⟩ :=
          clear_rat_of_dvd hS_pos (hS_dvd q hq_mem) (hM q hq_mem).1
        refine ⟨zq * z_pre, ?_, ?_, fun p _ hpS => ?_⟩
        · rw [pow_succ', mul_comm (coeff w' _)]
          exact clear_mul_eq hz_q hz_pre
        · rw [Int.natAbs_mul]
          exact Nat.mul_le_mul hq_bound hb_pre
        · have hwm_eq : (D.toNoncommABPMod p).weight k x i l = ratToZMod p q := rfl
          rw [Int.cast_mul, hz_qm p hpS, hmod_pre p hpS, hwm_eq, pow_succ']
          ring
      choose z hz_eq hz_bnd hz_mod using hterm
      refine ⟨∑ i : Fin (D.toNoncommABP.width k), z i, ?_, ?_, fun p _ hpS => ?_⟩
      · rw [Finset.mul_sum, Int.cast_sum]
        exact Finset.sum_congr rfl fun i _ => hz_eq i
      · refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hz_bnd i).trans ?_)
        rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, pow_succ']
        calc D.toNoncommABP.width k * (S * M * (W * S * M) ^ k)
            ≤ W * (S * M * (W * S * M) ^ k) := Nat.mul_le_mul_right _ (hW k hk.le)
          _ = W * S * M * (W * S * M) ^ k := by ring
      · rw [Int.cast_sum]
        erw [NoncommABP.coeff_pre_succ]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => hz_mod i p hpS
    · refine ⟨0, by simp [(D.toNoncommABP.isHomogeneous_pre (k + 1) l).coeff_eq_zero hlen],
        by simp, fun p _ _ =>
          by simp [((D.toNoncommABPMod p).isHomogeneous_pre (k + 1) l).coeff_eq_zero hlen]⟩

private theorem entryList_clearing_setup {entries : List ℚ} {L : ℕ}
    (hq_len : ∀ q ∈ entries, (encRat q).length ≤ L) :
    0 < listDenProd entries ∧
      (∀ q ∈ entries, q.den ∣ listDenProd entries) ∧
      (∀ q ∈ entries, q.num.natAbs ≤ 2 ^ L ∧ q.den ≤ 2 ^ L) :=
  ⟨listDenProd_pos entries, fun _ hq => den_dvd_listDenProd hq,
    fun _ hq => bound_of_encRat_le (hq_len _ hq)⟩

private theorem layered_clearing_witness {D : NoncommABPRatData} (hwf : D.WellFormed)
    (w : FreeMonoid (Fin D.numVars)) :
    ∃ z : ℤ,
      ((listDenProd D.entryList) ^ D.degree : ℚ) * coeff w D.toNoncommABP.polynomial = (z : ℚ) ∧
      (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ listDenProd D.entryList →
        (z : ZMod p) =
          (listDenProd D.entryList : ZMod p) ^ D.degree *
            coeff w (D.toNoncommABPMod p).polynomial) ∧
      listDenProd D.entryList * z.natAbs < 2 ^ (3 * ((encNoncommABPRatData D).length + 1) ^ 6) := by
  set L := (encNoncommABPRatData D).length
  obtain ⟨hlen_e, hq_len⟩ := entryList_props D hwf
  set S := listDenProd D.entryList
  obtain ⟨hS_pos, hS_dvd, hM⟩ := entryList_clearing_setup hq_len
  have hW : ∀ k ≤ D.degree, D.toNoncommABP.width k ≤ L + 1 := fun k hk => by
    dsimp only [NoncommABPRatData.toNoncommABP]
    split_ifs
    · omega
    · have hk_w : k < D.widths.length :=
        hwf.widths_length.symm ▸ hk.trans_lt (Nat.lt_succ_self _)
      have h1 := length_le_encList_of_mem encUnary (getD_mem_of_lt (i := k) 0 hk_w)
      simp only [encUnary_apply, List.length_replicate] at h1
      enc_len [L, encNoncommABPRatData_apply, encNoncommABPRatDataFields]
  obtain ⟨z, hz_eq, hz_bnd, hz_mod⟩ :=
    layered_clearing hwf S hS_pos hS_dvd hM hW D.degree le_rfl w
      ⟨0, D.toNoncommABP.width_deg.symm ▸ Nat.zero_lt_one⟩
  have hS_pow : S ≤ 2 ^ ((L + 1) ^ 5) :=
    (listDenProd_le_two_pow hq_len).trans (Nat.pow_le_pow_right (by omega)
      ((Nat.mul_le_mul hlen_e (Nat.le_add_right L 1)).trans (le_of_eq (by ring))))
  have hW_pow : L + 1 ≤ 2 ^ (L + 1) := (lt_two_pow_self_add (L + 1) 0).le
  have hdeg_le : D.degree ≤ L := by
    enc_len [L, encNoncommABPRatData_apply, encNoncommABPRatDataFields]
  have h2L : 2 * L + 1 ≤ (L + 1) ^ 5 :=
    (by nlinarith : 2 * L + 1 ≤ (L + 1) ^ 2).trans
      (Nat.pow_le_pow_right (Nat.succ_pos L) (by decide : 2 ≤ 5))
  have hstep : (L + 1) * S * 2 ^ L ≤ 2 ^ (2 * (L + 1) ^ 5) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul hW_pow hS_pow) le_rfl).trans ?_
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hz_pow : z.natAbs ≤ 2 ^ (2 * L * (L + 1) ^ 5) := by
    refine hz_bnd.trans ((Nat.pow_le_pow_left hstep _).trans ?_)
    rw [← pow_mul, show (2 * (L + 1) ^ 5) * D.degree = 2 * D.degree * (L + 1) ^ 5 by ring]
    exact Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hdeg_le))
  have hlt_tot : S * z.natAbs < 2 ^ (3 * (L + 1) ^ 6) := by
    have hprod_le : S * z.natAbs ≤ 2 ^ ((2 * L + 1) * (L + 1) ^ 5) := by
      refine (Nat.mul_le_mul hS_pow hz_pow).trans (le_of_eq ?_)
      rw [← pow_add, show (L + 1) ^ 5 + 2 * L * (L + 1) ^ 5 = (2 * L + 1) * (L + 1) ^ 5 by ring]
    have hp5 : 1 ≤ (L + 1) ^ 5 := Nat.one_le_pow _ _ (Nat.succ_pos L)
    exact hprod_le.trans_lt (Nat.pow_lt_pow_right (by omega) (by nlinarith))
  refine ⟨z, ?_, fun p _ hpS => ?_, hlt_tot⟩
  · rw [NoncommABP.polynomial_eq_pre_deg]
    exact hz_eq
  · rw [NoncommABP.polynomial_eq_pre_deg]
    exact hz_mod p hpS

private theorem razShpilkaRatDataIsZero_correct (D : NoncommABPRatData) (hwf : D.WellFormed) :
    (∀ p, p < layeredCutoff (encNoncommABPRatData D).length → p.Prime →
      D.checkDenCoprime p = true →
      razShpilkaNatIsZero p D.numVars D.degree D.widths (D.reduceWeights p) = true) ↔
    D.toNoncommABP.polynomial = 0 := by
  refine rat_pit_iff_of_clearing_witness D.toNoncommABP.polynomial
    (fun p => (D.toNoncommABPMod p).polynomial)
    (fun p => razShpilkaNatIsZero p D.numVars D.degree D.widths (D.reduceWeights p))
    D.checkDenCoprime (listDenProd D.entryList) (listDenProd_pos D.entryList)
    (fun p hp => by
      have : Fact p.Prime := ⟨hp⟩
      exact (checkDenCoprime_layered_iff p D).trans (not_dvd_listDenProd_iff D.entryList).symm)
    (fun p _ hcop => by
      rw [razShpilkaNatIsZero_eq (A := D.toNoncommABPMod p) D.widths (D.reduceWeights p)
        (fun k _ => D.widthAt_eq hwf k) (fun k hk x l j => by
          rw [reduceWeights_entry]
          exact natCast_ratModNat
            ((checkDenCoprime_layered_iff p D).mp hcop _
              (layered_entry_mem_entryList hwf hk x l j)))]
      change (razShpilkaLayerAt (D.toNoncommABPMod p) D.degree).1.isEmpty = true ↔ _
      exact (razShpilka_inv _ _).pivots_isEmpty_iff_polynomial_eq_zero)
    (layered_clearing_witness hwf)

/-- Correctness of `razShpilkaRatDataIsZero`: returns `true` iff `D ∈ NoncommABPPITRat`. -/
theorem razShpilkaRatDataIsZero_eq_true_iff (D : NoncommABPRatData) :
    razShpilkaRatDataIsZero D = true ↔ D ∈ NoncommABPPITRat := by
  dsimp only [razShpilkaRatDataIsZero, razShpilkaRatModStep, NoncommABPPITRat, Set.mem_ofPred_eq]
  rw [Bool.and_eq_true, D.checkWellFormed_eq_true_iff, rat_all_primes_eq_true_iff]
  constructor
  · rintro ⟨hwf, hall⟩
    exact ⟨hwf, (razShpilkaRatDataIsZero_correct D hwf).mp hall⟩
  · rintro ⟨hwf, h0⟩
    exact ⟨hwf, (razShpilkaRatDataIsZero_correct D hwf).mpr h0⟩

@[local fun_prop]
private theorem rowDenCoprime_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {row : α → List ℚ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hrow : ComputableInPolyTime row encIn (encList encRat)) :
    ComputableInPolyTime (fun z => (row z).all fun q => q.den % p z != 0) encIn encBool :=
  allWithInput hrow (ratDenCoprimeMod_polyTime (hp.comp (fst encIn encRat)) (snd encIn encRat))

@[local fun_prop]
private theorem matDenCoprime_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {mat : α → List (List ℚ)}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hmat : ComputableInPolyTime mat encIn (encList (encList encRat))) :
    ComputableInPolyTime
      (fun z => (mat z).all fun row => row.all fun q => q.den % p z != 0) encIn encBool :=
  allWithInput hmat (rowDenCoprime_polyTime (hp.comp (fst _ _)) (snd _ _))

@[local fun_prop]
private theorem checkDenCoprime_layered_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {D : α → NoncommABPRatData}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hD : ComputableInPolyTime D encIn encNoncommABPRatData) :
    ComputableInPolyTime (fun z => (D z).checkDenCoprime (p z)) encIn encBool := by
  unfold NoncommABPRatData.checkDenCoprime
  polytime

@[local fun_prop]
private theorem razShpilkaRatModStep_polyTime :
    ComputableInPolyTime (fun q : NoncommABPRatData × ℕ => razShpilkaRatModStep q.1 q.2)
      (encProd encNoncommABPRatData encUnary) encBool :=
  bool_or.comp ((bool_not.comp (bool_and.comp
    ((unary_decide_prime.comp (snd encNoncommABPRatData encUnary)).prod (by polytime)))).prod
    (by polytime [NoncommABPRatData.reduceWeights]))

/-- Polynomial-time computability of `razShpilkaRatDataIsZero`. -/
theorem razShpilkaRatDataIsZero_polyTime :
    ComputableInPolyTime razShpilkaRatDataIsZero encNoncommABPRatData encBool := by
  have hlen := encoding_length encNoncommABPRatData
  have hcut : ComputableInPolyTime
      (fun D => layeredCutoff (encNoncommABPRatData D).length)
      encNoncommABPRatData encUnary := by
    polytime [layeredCutoff]
  polytime [razShpilkaRatDataIsZero, NoncommABPRatData.checkWellFormed]

private def NoncommABPRatPairData.subWidthAt (P : NoncommABPRatPairData) (k : ℕ) : ℕ :=
  if (k == 0) || (k == P.degree) then 1 else P.lhsWidths.getD k 0 + P.rhsWidths.getD k 0

private def NoncommABPRatPairData.subEntryZero (P : NoncommABPRatPairData) (x i j : ℕ) : ℚ :=
  let wA1 := P.lhsWidths.getD 1 0
  let valA := (((P.lhsWeights.getD 0 []).getD x []).getD i []).getD j 0
  if P.degree == 1 then
    valA - (((P.rhsWeights.getD 0 []).getD x []).getD 0 []).getD 0 0
  else if j < wA1 then valA
  else -(((P.rhsWeights.getD 0 []).getD x []).getD 0 []).getD (j - wA1) 0

private def NoncommABPRatPairData.subEntryPos (P : NoncommABPRatPairData) (k x i j : ℕ) : ℚ :=
  let wA := P.lhsWidths.getD k 0
  let wA1 := P.lhsWidths.getD (k + 1) 0
  let valA := (((P.lhsWeights.getD k []).getD x []).getD i []).getD j 0
  let valB := (((P.rhsWeights.getD k []).getD x []).getD (i - wA) []).getD
    (if k + 1 == P.degree then 0 else j - wA1) 0
  if k + 1 == P.degree then if i < wA then valA else valB
  else if i < wA then if j < wA1 then valA else 0
  else if j < wA1 then 0 else valB

private def NoncommABPRatPairData.subEntry (P : NoncommABPRatPairData) (k x i j : ℕ) : ℚ :=
  if k == 0 then P.subEntryZero x i j else P.subEntryPos k x i j

private def NoncommABPRatPairData.subData (P : NoncommABPRatPairData) : NoncommABPRatData where
  numVars := P.numVars
  degree := P.degree
  widths := (List.range (P.degree + 1)).map P.subWidthAt
  weights := (List.range P.degree).map fun k =>
    (List.range P.numVars).map fun x =>
      (List.range (P.subWidthAt k)).map fun i =>
        (List.range (P.subWidthAt (k + 1))).map fun j => P.subEntry k x i j

/-- Deterministic polynomial-time equivalence decider for `NoncommABPRatPairData` over `ℚ`. -/
def razShpilkaRatDataEquiv (P : NoncommABPRatPairData) : Bool :=
  P.lhs.checkWellFormed && P.rhs.checkWellFormed &&
    if P.degree == 0 then true else razShpilkaRatDataIsZero P.subData

private theorem subDataRat_wellFormed (P : NoncommABPRatPairData) : P.subData.WellFormed := by
  refine ⟨by simp [NoncommABPRatPairData.subData], ?_, ?_, by simp [NoncommABPRatPairData.subData],
    fun k hk => ?_⟩
  · simp [NoncommABPRatPairData.subData, NoncommABPRatPairData.subWidthAt]
  · simp [NoncommABPRatPairData.subData, NoncommABPRatPairData.subWidthAt]
  · have hk' : k < P.degree := hk
    dsimp only [NoncommABPRatPairData.subData]
    rw [getD_range_map_lt _ _ hk', getD_range_map_lt _ _ (Nat.lt_succ_of_le hk'.le),
      getD_range_map_lt _ _ (Nat.succ_lt_succ hk')]
    refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    refine ⟨by simp, fun r hr => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    simp

private theorem polynomial_subDataRat {P : NoncommABPRatPairData} (hd : 1 ≤ P.degree)
    (hL : P.lhs.WellFormed) (hR : P.rhs.WellFormed) :
    P.subData.toNoncommABP.polynomial = 0 ↔
      P.lhs.toNoncommABP.polynomial = P.rhs.toNoncommABP.polynomial := by
  let hd' : 1 ≤ P.subData.degree := hd
  let A : NoncommABP ℚ (Fin P.subData.numVars) P.subData.degree := P.lhs.toNoncommABP
  let B : NoncommABP ℚ (Fin P.subData.numVars) P.subData.degree := P.rhs.toNoncommABP
  suffices h : P.subData.toNoncommABP.polynomial = (A.sub B hd').polynomial by
    rw [h, polynomial_sub A B hd', sub_eq_zero]
    rfl
  have hsub_wf := subDataRat_wellFormed P
  have hw_dat : ∀ m ≤ P.subData.degree, P.subData.toNoncommABP.width m = P.subWidthAt m :=
    fun m hm => (P.subData.widthAt_eq hsub_wf m).trans
      (getD_range_map_lt _ _ (Nat.lt_succ_of_le hm))
  refine noncommABP_polynomial_eq_of_eq_on P.subData.toNoncommABP (A.sub B hd')
    (fun m hm => ?_) (fun k hk x l hlD _ j hjD _ => ?_)
  · rw [hw_dat m hm, NoncommABP.sub_width, P.lhs.widthAt_eq hL m, P.rhs.widthAt_eq hR m]
    dsimp only [NoncommABPRatPairData.subWidthAt, NoncommABPRatPairData.subData,
      NoncommABPRatPairData.lhs, NoncommABPRatPairData.rhs]
    by_cases hm0 : m = 0 <;> by_cases hmd : m = P.degree <;> simp [hm0, hmd]
  · change (((P.subData.weights.getD k []).getD x.val []).getD l []).getD j 0 = _
    dsimp only [NoncommABPRatPairData.subData]
    have hk' : k < P.degree := hk
    have hx' : x.val < P.numVars := x.isLt
    rw [getD_range_map_lt _ _ hk', getD_range_map_lt _ _ hx',
      getD_range_map_lt _ _ (hw_dat k hk.le ▸ hlD),
      getD_range_map_lt _ _ (hw_dat (k + 1) hk ▸ hjD)]
    by_cases hk0 : k = 0
    · subst hk0
      obtain rfl : l = 0 := Nat.lt_one_iff.mp
        (by simpa [NoncommABPRatPairData.subWidthAt, hw_dat 0 (Nat.zero_le _)] using hlD)
      by_cases hd1 : P.subData.degree = 1
      · rw [hw_dat 1 hk] at hjD
        obtain rfl : j = 0 := Nat.lt_one_iff.mp
          (by simpa [NoncommABPRatPairData.subWidthAt, show P.degree = 1 from hd1] using hjD)
        erw [NoncommABP.sub_weight_zero_of_deg_eq_one A B hd' hd1]
        simp [NoncommABPRatPairData.subEntry, NoncommABPRatPairData.subEntryZero,
          show P.degree = 1 from hd1, A, B, NoncommABPRatPairData.lhs,
          NoncommABPRatPairData.rhs, NoncommABPRatData.toNoncommABP, Fin.cast]
      · erw [NoncommABP.sub_weight_zero_of_deg_ne_one A B hd' hd1]
        simp [NoncommABPRatPairData.subEntry, NoncommABPRatPairData.subEntryZero,
          beq_false_of_ne (show P.degree ≠ 1 from hd1), Ne.symm (show P.degree ≠ 1 from hd1),
          A, B, NoncommABPRatPairData.lhs, NoncommABPRatPairData.rhs,
          NoncommABPRatData.toNoncommABP]
    · by_cases hkd : k + 1 = P.subData.degree
      · rw [hw_dat (k + 1) hk] at hjD
        obtain rfl : j = 0 := Nat.lt_one_iff.mp (by
          simpa [NoncommABPRatPairData.subWidthAt, show k + 1 = P.degree from hkd] using hjD)
        erw [NoncommABP.sub_weight_last A B hd' hk0 hkd]
        simp [NoncommABPRatPairData.subEntry, NoncommABPRatPairData.subEntryPos,
          beq_false_of_ne hk0, hk0, show k + 1 = P.degree from hkd, Nat.ne_of_lt hk', A, B,
          NoncommABPRatPairData.lhs, NoncommABPRatPairData.rhs, NoncommABPRatData.toNoncommABP,
          Fin.cast]
      · erw [NoncommABP.sub_weight_mid A B hd' hk0 (Nat.lt_of_le_of_ne hk hkd)]
        simp [NoncommABPRatPairData.subEntry, NoncommABPRatPairData.subEntryPos,
          beq_false_of_ne hk0, beq_false_of_ne (show k + 1 ≠ P.degree from hkd), hk0,
          show k + 1 ≠ P.degree from hkd, Nat.ne_of_lt hk', A, B, NoncommABPRatPairData.lhs,
          NoncommABPRatPairData.rhs, NoncommABPRatData.toNoncommABP]

/-- Correctness of `razShpilkaRatDataEquiv`: returns `true` iff `P ∈ NoncommABPEquivRat`. -/
theorem razShpilkaRatDataEquiv_eq_true_iff (P : NoncommABPRatPairData) :
    razShpilkaRatDataEquiv P = true ↔ P ∈ NoncommABPEquivRat := by
  dsimp only [razShpilkaRatDataEquiv, NoncommABPEquivRat, Set.mem_ofPred_eq]
  rw [Bool.and_eq_true, Bool.and_eq_true, P.lhs.checkWellFormed_eq_true_iff,
    P.rhs.checkWellFormed_eq_true_iff]
  by_cases hd0 : P.degree = 0
  · simp only [hd0, beq_self_eq_true, ↓reduceIte, and_true]
    have hpoly : ∀ C : NoncommABPRatData, C.degree = 0 → C.toNoncommABP.polynomial = 1 := by
      rintro ⟨n, d, ws, wts⟩ hC0
      dsimp only at hC0
      subst hC0
      rw [NoncommABP.polynomial_eq_pre_deg, NoncommABP.pre_zero]
    exact ⟨fun ⟨hL, hR⟩ => ⟨hL, hR, (hpoly P.lhs hd0).trans (hpoly P.rhs hd0).symm⟩,
      fun ⟨hL, hR, _⟩ => ⟨hL, hR⟩⟩
  · have hd1 : 1 ≤ P.degree := Nat.pos_of_ne_zero hd0
    simp only [beq_false_of_ne hd0, Bool.false_eq_true, ↓reduceIte,
      razShpilkaRatDataIsZero_eq_true_iff]
    constructor
    · rintro ⟨⟨hL, hR⟩, _, hzero⟩
      rw [polynomial_subDataRat hd1 hL hR] at hzero
      exact ⟨hL, hR, hzero⟩
    · rintro ⟨hL, hR, heq⟩
      refine ⟨⟨hL, hR⟩, subDataRat_wellFormed P, ?_⟩
      rw [polynomial_subDataRat hd1 hL hR]
      exact heq

@[local fun_prop]
private theorem subWidthAt_polyTime {α : Type} {encIn : α ↪ List Bool}
    {P : α → NoncommABPRatPairData} {k : α → ℕ}
    (hP : ComputableInPolyTime P encIn encNoncommABPRatPairData)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun z => (P z).subWidthAt (k z)) encIn encUnary := by
  polytime [NoncommABPRatPairData.subWidthAt]

@[local fun_prop]
private theorem subEntry_polyTime {α : Type} {encIn : α ↪ List Bool}
    {P : α → NoncommABPRatPairData} {k x i j : α → ℕ}
    (hP : ComputableInPolyTime P encIn encNoncommABPRatPairData)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hx : ComputableInPolyTime x encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun z => (P z).subEntry (k z) (x z) (i z) (j z)) encIn encRat := by
  polytime [NoncommABPRatPairData.subEntry, NoncommABPRatPairData.subEntryZero,
    NoncommABPRatPairData.subEntryPos]

/-- Polynomial-time computability of `razShpilkaRatDataEquiv`. -/
theorem razShpilkaRatDataEquiv_polyTime :
    ComputableInPolyTime razShpilkaRatDataEquiv encNoncommABPRatPairData encBool := by
  have h1 : ComputableInPolyTime (fun P : NoncommABPRatPairData => P.lhs.checkWellFormed)
      encNoncommABPRatPairData encBool := by
    polytime [NoncommABPRatPairData.lhs, NoncommABPRatData.checkWellFormed]
  have h2 : ComputableInPolyTime (fun P : NoncommABPRatPairData => P.rhs.checkWellFormed)
      encNoncommABPRatPairData encBool := by
    polytime [NoncommABPRatPairData.rhs, NoncommABPRatData.checkWellFormed]
  have his := razShpilkaRatDataIsZero_polyTime.comp (by
    polytime [NoncommABPRatPairData.subData] : ComputableInPolyTime
      NoncommABPRatPairData.subData encNoncommABPRatPairData encNoncommABPRatData)
  have hfun : (fun P : NoncommABPRatPairData =>
      if P.degree == 0 then true else razShpilkaRatDataIsZero P.subData) =
      fun P => (P.degree == 0) || razShpilkaRatDataIsZero P.subData :=
    funext fun P => by cases P.degree == 0 <;> simp
  exact bool_and.comp ((bool_and.comp (h1.prod h2)).prod (hfun ▸ bool_or.comp ((by
    polytime : ComputableInPolyTime (fun P : NoncommABPRatPairData => P.degree == 0)
      encNoncommABPRatPairData encBool).prod his)))

end LayeredRat

/-! ### Part 3: General non-commutative ABP PIT and equivalence over `ℚ` -/

section GeneralRat

/-- Serializable representation of a general (unlayered) non-commutative ABP over `ℚ`. -/
structure GeneralNoncommABPRatData where
  /-- Number of input variables `n`. -/
  numVars : ℕ
  /-- Number of internal vertices (`inner + 2` total vertices). -/
  inner : ℕ
  /-- Rational constant-weight transition matrix of shape `(inner + 2) × (inner + 2)`. -/
  constRows : List (List ℚ)
  /-- Per-variable rational transition matrices `varMats[x][i][j]`. -/
  varMats : List (List (List ℚ))
  deriving Repr

/-- Encoding of `GeneralNoncommABPRatData`: structural `ℕ` fields (`numVars`, `inner`) in unary
via `encUnary`, rational weights in binary via `encRat`. -/
enc_structure encGeneralNoncommABPRatData : GeneralNoncommABPRatData where
  numVars : encUnary,
  inner : encUnary,
  constRows : encRatMat,
  varMats : encRatMatList

/-- Serializable pair of general non-commutative ABPs sharing `numVars` over `ℚ`. -/
structure GeneralNoncommABPRatPairData where
  /-- Shared number of variables `n`. -/
  numVars : ℕ
  /-- Left ABP internal vertex count. -/
  lhsInner : ℕ
  /-- Left ABP constant-weight matrix. -/
  lhsConstRows : List (List ℚ)
  /-- Left ABP variable transition matrices. -/
  lhsVarMats : List (List (List ℚ))
  /-- Right ABP internal vertex count. -/
  rhsInner : ℕ
  /-- Right ABP constant-weight matrix. -/
  rhsConstRows : List (List ℚ)
  /-- Right ABP variable transition matrices. -/
  rhsVarMats : List (List (List ℚ))
  deriving Repr

/-- Encoding of `GeneralNoncommABPRatPairData`: structural `ℕ` fields (`numVars`, `lhsInner`,
`rhsInner`) in unary via `encUnary`, rational weights in binary via `encRat`. -/
enc_structure encGeneralNoncommABPRatPairData : GeneralNoncommABPRatPairData where
  numVars : encUnary,
  lhsInner : encUnary,
  lhsConstRows : encRatMat,
  lhsVarMats : encRatMatList,
  rhsInner : encUnary,
  rhsConstRows : encRatMat,
  rhsVarMats : encRatMatList

attribute [local aesop safe apply (rule_sets := [PolyTime])] encGeneralNoncommABPRatData_mk_polyTime

/-- Interpret `GeneralNoncommABPRatData` as `GeneralNoncommABP ℚ (Fin G.numVars)`. Off-diagonal
entries are zeroed out so strict upper-triangularity holds unconditionally. -/
@[expose] def GeneralNoncommABPRatData.toGeneralNoncommABP (G : GeneralNoncommABPRatData) :
    GeneralNoncommABP ℚ (Fin G.numVars) where
  inner := G.inner
  constWeight := Matrix.of fun i j =>
    if i.val < j.val then (G.constRows.getD i.val []).getD j.val 0 else 0
  varWeight x := Matrix.of fun i j =>
    if i.val < j.val then ((G.varMats.getD x.val []).getD i.val []).getD j.val 0 else 0
  constWeight_eq_zero i j hji := by simp [not_lt.mpr hji]
  varWeight_eq_zero x i j hji := by simp [not_lt.mpr hji]

/-- Dimension and strict upper triangularity predicate for an `m × m` matrix over `ℚ`. -/
structure RatUpperTriMat (m : ℕ) (M : List (List ℚ)) : Prop where
  /-- Matrix has `m` rows. -/
  length_eq : M.length = m
  /-- Every row has length `m`. -/
  row_length_eq : ∀ r ∈ M, r.length = m
  /-- Entries on and below the main diagonal vanish. -/
  strictUpperTri : ∀ i j, i < m → j ≤ i → (M.getD i []).getD j 0 = 0

/-- Dimension and strict upper triangularity well-formedness predicate for
`GeneralNoncommABPRatData`. -/
structure GeneralNoncommABPRatData.WellFormed (G : GeneralNoncommABPRatData) : Prop where
  /-- Constant-weight matrix is strictly upper triangular of shape `(inner + 2) × (inner + 2)`. -/
  constRows_upperTri : RatUpperTriMat (G.inner + 2) G.constRows
  /-- One variable-weight matrix is supplied per variable. -/
  varMats_length : G.varMats.length = G.numVars
  /-- Each variable-weight matrix is strictly upper triangular of shape
  `(inner + 2) × (inner + 2)`. -/
  varMats_upperTri : ∀ M ∈ G.varMats, RatUpperTriMat (G.inner + 2) M

private def checkUpperTriRatMat (m : ℕ) (M : List (List ℚ)) : Bool :=
  (M.length == m) &&
  (List.range m).all fun i =>
    let row := M.getD i []
    (row.length == m) &&
    (List.range (i + 1)).all fun j => row.getD j 0 == 0

private def GeneralNoncommABPRatData.checkWellFormed (G : GeneralNoncommABPRatData) : Bool :=
  checkUpperTriRatMat (G.inner + 2) G.constRows &&
  (G.varMats.length == G.numVars) &&
  G.varMats.all fun M => checkUpperTriRatMat (G.inner + 2) M

private theorem checkUpperTriRatMat_eq_true_iff (m : ℕ) (M : List (List ℚ)) :
    checkUpperTriRatMat m M = true ↔ RatUpperTriMat m M := by
  dsimp only [checkUpperTriRatMat]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun r hr => ?_, fun i j hi hji => (h2 i hi).2 j (Nat.lt_succ_of_le hji)⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hr
    rw [← hget, ← List.getD_eq_getElem _ [] hidx]
    exact (h2 idx (h1 ▸ hidx)).1
  · intro h
    refine ⟨h.length_eq, fun i hi => ⟨h.row_length_eq _ (getD_mem_of_lt [] (h.length_eq.symm ▸ hi)),
      fun j hj => h.strictUpperTri i j hi (Nat.lt_succ_iff.mp hj)⟩⟩

private theorem GeneralNoncommABPRatData.checkWellFormed_eq_true_iff
    (G : GeneralNoncommABPRatData) : G.checkWellFormed = true ↔ G.WellFormed := by
  dsimp only [GeneralNoncommABPRatData.checkWellFormed]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, checkUpperTriRatMat_eq_true_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩,
    fun h => ⟨⟨h.constRows_upperTri, h.varMats_length⟩, h.varMats_upperTri⟩⟩

/-- Language of well-formed general non-commutative ABPs computing the zero polynomial over `ℚ`. -/
@[expose] def GeneralNoncommABPPITRat : Set GeneralNoncommABPRatData :=
  { G | G.WellFormed ∧ G.toGeneralNoncommABP.polynomial = 0 }

/-- Left general rational ABP of a pair. -/
@[expose] def GeneralNoncommABPRatPairData.lhs (P : GeneralNoncommABPRatPairData) :
    GeneralNoncommABPRatData :=
  ⟨P.numVars, P.lhsInner, P.lhsConstRows, P.lhsVarMats⟩

/-- Right general rational ABP of a pair. -/
@[expose] def GeneralNoncommABPRatPairData.rhs (P : GeneralNoncommABPRatPairData) :
    GeneralNoncommABPRatData :=
  ⟨P.numVars, P.rhsInner, P.rhsConstRows, P.rhsVarMats⟩

/-- Language of well-formed general rational ABP pairs computing identical polynomials over `ℚ`. -/
@[expose] def GeneralNoncommABPEquivRat : Set GeneralNoncommABPRatPairData :=
  { P | P.lhs.WellFormed ∧ P.rhs.WellFormed ∧
    P.lhs.toGeneralNoncommABP.polynomial = P.rhs.toGeneralNoncommABP.polynomial }

private def GeneralNoncommABPRatData.toGeneralNoncommABPMod (p : ℕ)
    (G : GeneralNoncommABPRatData) : GeneralNoncommABP (ZMod p) (Fin G.numVars) where
  inner := G.inner
  constWeight := Matrix.of fun i j =>
    if i.val < j.val then ratToZMod p ((G.constRows.getD i.val []).getD j.val 0) else 0
  varWeight x := Matrix.of fun i j =>
    if i.val < j.val then ratToZMod p (((G.varMats.getD x.val []).getD i.val []).getD j.val 0)
    else 0
  constWeight_eq_zero i j hji := by simp [not_lt.mpr hji]
  varWeight_eq_zero x i j hji := by simp [not_lt.mpr hji]

private def GeneralNoncommABPRatData.checkDenCoprime (p : ℕ)
    (G : GeneralNoncommABPRatData) : Bool :=
  (G.constRows.all fun row => row.all fun q => q.den % p != 0) &&
  (G.varMats.all fun mat => mat.all fun row => row.all fun q => q.den % p != 0)

private def GeneralNoncommABPRatData.entryList (G : GeneralNoncommABPRatData) : List ℚ :=
  G.constRows.flatten ++ G.varMats.flatten.flatten

private theorem checkDenCoprime_general_iff (p : ℕ) (G : GeneralNoncommABPRatData) :
    G.checkDenCoprime p = true ↔ ∀ q ∈ G.entryList, q.den % p ≠ 0 := by
  simp only [GeneralNoncommABPRatData.checkDenCoprime, GeneralNoncommABPRatData.entryList,
    Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, List.mem_append, List.mem_flatten]
  constructor
  · rintro ⟨hc, hv⟩ q (⟨row, hr, hq⟩ | ⟨row, ⟨mat, hm, hr⟩, hq⟩)
    · exact hc row hr q hq
    · exact hv mat hm row hr q hq
  · intro h
    refine ⟨fun row hr q hq => h q (Or.inl ⟨row, hr, hq⟩),
      fun mat hm row hr q hq => h q (Or.inr ⟨row, ⟨mat, hm, hr⟩, hq⟩)⟩

private theorem general_entryList_props (G : GeneralNoncommABPRatData) (hwf : G.WellFormed) :
    let L := (encGeneralNoncommABPRatData G).length
    G.entryList.length ≤ (L + 2) ^ 3 ∧ ∀ q ∈ G.entryList, (encRat q).length ≤ L := by
  set L := (encGeneralNoncommABPRatData G).length
  have hn_le : G.numVars ≤ L := by
    enc_len [L, encGeneralNoncommABPRatData_apply, encGeneralNoncommABPRatDataFields]
  have hi_le : G.inner ≤ L := by
    enc_len [L, encGeneralNoncommABPRatData_apply, encGeneralNoncommABPRatDataFields]
  have hcr_len : (encList (encList encRat) G.constRows).length ≤ L := by
    enc_len [L, encGeneralNoncommABPRatData_apply, encGeneralNoncommABPRatDataFields, encRatMat]
  have hvm_len : (encList (encList (encList encRat)) G.varMats).length ≤ L := by
    enc_len [L, encGeneralNoncommABPRatData_apply, encGeneralNoncommABPRatDataFields,
      encRatMatList, encRatMat]
  have hq_len : ∀ q ∈ G.entryList, (encRat q).length ≤ L := fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_flatten.mp hq with ⟨row, hrow, hqr⟩
      exact (length_le_encList_of_mem encRat hqr).trans
        ((length_le_encList_of_mem (encList encRat) hrow).trans hcr_len)
    · rcases List.mem_flatten.mp hq with ⟨row, hrow, hqr⟩
      rcases List.mem_flatten.mp hrow with ⟨mat, hmat, hrm⟩
      exact (length_le_encList_of_mem encRat hqr).trans
        ((length_le_encList_of_mem (encList encRat) hrm).trans
          ((length_le_encList_of_mem (encList (encList encRat)) hmat).trans hvm_len))
  have hc_flat : G.constRows.flatten.length ≤ (G.inner + 2) * (G.inner + 2) :=
    flatten_length_le hwf.constRows_upperTri.length_eq.le
      fun r hr => (hwf.constRows_upperTri.row_length_eq r hr).le
  have hv_flat2 : G.varMats.flatten.flatten.length ≤ G.numVars * (G.inner + 2) * (G.inner + 2) :=
    flatten_length_le
      (flatten_length_le hwf.varMats_length.le fun M hM => (hwf.varMats_upperTri M hM).length_eq.le)
      fun r hr => by
        obtain ⟨M, hM, hrM⟩ := List.mem_flatten.mp hr
        exact (hwf.varMats_upperTri M hM).row_length_eq r hrM |>.le
  refine ⟨?_, hq_len⟩
  dsimp only [GeneralNoncommABPRatData.entryList]
  rw [List.length_append]
  have hsum := Nat.add_le_add
    (hc_flat.trans (Nat.mul_le_mul (show G.inner + 2 ≤ L + 2 by omega)
      (show G.inner + 2 ≤ L + 2 by omega)))
    (hv_flat2.trans (Nat.mul_le_mul (Nat.mul_le_mul hn_le (show G.inner + 2 ≤ L + 2 by omega))
      (show G.inner + 2 ≤ L + 2 by omega)))
  calc G.constRows.flatten.length + G.varMats.flatten.flatten.length
      ≤ (L + 2) * (L + 2) + L * (L + 2) * (L + 2) := hsum
    _ ≤ (L + 2) ^ 3 := by nlinarith

private theorem general_const_mem_entryList {G : GeneralNoncommABPRatData} (hwf : G.WellFormed)
    (i j : Fin (G.inner + 2)) :
    (G.constRows.getD i.val []).getD j.val 0 ∈ G.entryList := by
  have hi_len : i.val < G.constRows.length := hwf.constRows_upperTri.length_eq.symm ▸ i.isLt
  have hrow := hwf.constRows_upperTri.row_length_eq _ (getD_mem_of_lt [] hi_len)
  have hj_len : j.val < (G.constRows.getD i.val []).length := hrow.symm ▸ j.isLt
  exact List.mem_append_left _ (List.mem_flatten.mpr
    ⟨_, getD_mem_of_lt [] hi_len, getD_mem_of_lt 0 hj_len⟩)

private theorem general_var_mem_entryList {G : GeneralNoncommABPRatData} (hwf : G.WellFormed)
    (x : Fin G.numVars) (i j : Fin (G.inner + 2)) :
    ((G.varMats.getD x.val []).getD i.val []).getD j.val 0 ∈ G.entryList := by
  have hx_len : x.val < G.varMats.length := hwf.varMats_length.symm ▸ x.isLt
  have htri := hwf.varMats_upperTri _ (getD_mem_of_lt [] hx_len)
  have hi_len : i.val < (G.varMats.getD x.val []).length := htri.length_eq.symm ▸ i.isLt
  have hj_len : j.val < ((G.varMats.getD x.val []).getD i.val []).length :=
    (htri.row_length_eq _ (getD_mem_of_lt [] hi_len)).symm ▸ j.isLt
  exact List.mem_append_right _ (List.mem_flatten.mpr
    ⟨_, List.mem_flatten.mpr ⟨_, getD_mem_of_lt [] hx_len, getD_mem_of_lt [] hi_len⟩,
      getD_mem_of_lt 0 hj_len⟩)

private theorem general_entry_clear {G : GeneralNoncommABPRatData}
    {S M : ℕ} (hS_pos : 0 < S) (hS_dvd : ∀ q ∈ G.entryList, q.den ∣ S)
    (hM : ∀ q ∈ G.entryList, q.num.natAbs ≤ M ∧ q.den ≤ M)
    {mat : List (List ℚ)}
    (hmem : ∀ i k : Fin (G.inner + 2), (mat.getD i.val []).getD k.val 0 ∈ G.entryList)
    (i k : Fin (G.inner + 2)) :
    ∃ z : ℤ,
      (S : ℚ) * (if i.val < k.val then (mat.getD i.val []).getD k.val 0 else 0) = (z : ℚ) ∧
      z.natAbs ≤ S * M ∧
      (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ S →
        (z : ZMod p) = (S : ZMod p) *
          (if i.val < k.val then ratToZMod p ((mat.getD i.val []).getD k.val 0) else 0)) := by
  by_cases hik : i.val < k.val
  · have hm := hmem i k
    obtain ⟨z, hzq, hzb, hzm⟩ := clear_rat_of_dvd hS_pos (hS_dvd _ hm) (hM _ hm).1
    refine ⟨z, ?_, hzb, fun p _ hpS => ?_⟩
    · simp only [hik, ↓reduceIte, hzq]
    · simp only [hik, ↓reduceIte, hzm p hpS]
  · refine ⟨0, by simp [hik], Nat.zero_le _, fun p _ _ => by simp [hik]⟩

private theorem edgeMatrix_entry {R X : Type*} [CommRing R] [Fintype X]
    (A : GeneralNoncommABP R X) (i k : Fin (A.inner + 2)) :
    A.edgeMatrix i k =
      algebraMap R (FreeAlgebra R X) (A.constWeight i k) + ∑ x : X, A.varWeight x i k • ι R x :=
  rfl

private theorem general_clearing_pow_cons {G : GeneralNoncommABPRatData} (hwf : G.WellFormed)
    {S M r : ℕ} (hS_pos : 0 < S) (hS_dvd : ∀ q ∈ G.entryList, q.den ∣ S)
    (hM : ∀ q ∈ G.entryList, q.num.natAbs ≤ M ∧ q.den ≤ M)
    (ih : ∀ w : FreeMonoid (Fin G.numVars), ∀ i j : Fin (G.inner + 2),
      ∃ z : ℤ, (S ^ r : ℚ) * coeff w ((G.toGeneralNoncommABP.edgeMatrix ^ r) i j) = (z : ℚ) ∧
        z.natAbs ≤ (2 * (G.inner + 2) * S * M) ^ r ∧
        (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ S →
          (z : ZMod p) = (S : ZMod p) ^ r *
            coeff w (((G.toGeneralNoncommABPMod p).edgeMatrix ^ r) i j)))
    (x : Fin G.numVars) (xs : List (Fin G.numVars)) (i j k : Fin (G.inner + 2)) :
    ∃ z_k : ℤ,
      (S ^ (r + 1) : ℚ) * coeff (FreeMonoid.ofList (x :: xs))
        (G.toGeneralNoncommABP.edgeMatrix i k *
          (G.toGeneralNoncommABP.edgeMatrix ^ r) k j) = (z_k : ℚ) ∧
      z_k.natAbs ≤ 2 * S * M * (2 * (G.inner + 2) * S * M) ^ r ∧
      (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ S →
        (z_k : ZMod p) = (S : ZMod p) ^ (r + 1) *
          coeff (FreeMonoid.ofList (x :: xs)) ((G.toGeneralNoncommABPMod p).edgeMatrix i k *
            ((G.toGeneralNoncommABPMod p).edgeMatrix ^ r) k j)) := by
  obtain ⟨zc, hzc_eq, hzc_b, hzc_m⟩ :=
    general_entry_clear hS_pos hS_dvd hM (general_const_mem_entryList hwf) i k
  obtain ⟨zv, hzv_eq, hzv_b, hzv_m⟩ :=
    general_entry_clear hS_pos hS_dvd hM (general_var_mem_entryList hwf x) i k
  obtain ⟨zb1, hzb1_eq, hzb1_b, hzb1_m⟩ := ih (FreeMonoid.ofList (x :: xs)) k j
  obtain ⟨zb2, hzb2_eq, hzb2_b, hzb2_m⟩ := ih (FreeMonoid.ofList xs) k j
  refine ⟨zc * zb1 + zv * zb2, ?_, ?_, fun p _ hpS => ?_⟩
  · erw [edgeMatrix_entry G.toGeneralNoncommABP i k]
    rw [coeff_ofList_cons, mul_add, pow_succ']
    erw [clear_mul_eq hzc_eq hzb1_eq, clear_mul_eq hzv_eq hzb2_eq]
    rw [Int.cast_add]
  · refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_mul]
    have h1 := Nat.mul_le_mul hzc_b hzb1_b
    have h2 := Nat.mul_le_mul hzv_b hzb2_b
    nlinarith
  · erw [edgeMatrix_entry (G.toGeneralNoncommABPMod p) i k]
    rw [coeff_ofList_cons, Int.cast_add, Int.cast_mul, Int.cast_mul]
    erw [hzc_m p hpS, hzv_m p hpS, hzb1_m p hpS, hzb2_m p hpS]
    have hcw : (G.toGeneralNoncommABPMod p).constWeight i k =
        if i.val < k.val then ratToZMod p ((G.constRows.getD i.val []).getD k.val 0) else 0 := rfl
    have hvw : (G.toGeneralNoncommABPMod p).varWeight x i k =
        if i.val < k.val then
          ratToZMod p (((G.varMats.getD x.val []).getD i.val []).getD k.val 0)
        else 0 := rfl
    rw [pow_succ', hcw, hvw]
    ring

private theorem general_clearing_pow_sum {N S M r : ℕ} {P : Fin N → ℚ}
    {Pmod : ∀ p : ℕ, Fin N → ZMod p}
    (hterm : ∀ k : Fin N, ∃ zk : ℤ, (S ^ (r + 1) : ℚ) * P k = (zk : ℚ) ∧
      zk.natAbs ≤ 2 * S * M * (2 * N * S * M) ^ r ∧
      (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ S → (zk : ZMod p) = (S : ZMod p) ^ (r + 1) * Pmod p k)) :
    ∃ z : ℤ, (S ^ (r + 1) : ℚ) * (∑ k : Fin N, P k) = (z : ℚ) ∧
      z.natAbs ≤ (2 * N * S * M) ^ (r + 1) ∧
      (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ S →
        (z : ZMod p) = (S : ZMod p) ^ (r + 1) * (∑ k : Fin N, Pmod p k)) := by
  choose zk hzk_eq hzk_b hzk_m using hterm
  refine ⟨∑ k : Fin N, zk k, ?_, ?_, fun p _ hpS => ?_⟩
  · rw [Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun k _ => hzk_eq k
  · refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hzk_b k).trans ?_)
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, pow_succ']
    exact le_of_eq (by ring)
  · rw [Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hzk_m k p hpS

private theorem coeff_pow_succ_matrix {R X : Type*} [CommSemiring R]
    {N : ℕ} (M : Matrix (Fin N) (Fin N) (FreeAlgebra R X)) (r : ℕ)
    (w : FreeMonoid X) (i j : Fin N) :
    coeff w ((M ^ (r + 1)) i j) = ∑ k : Fin N, coeff w (M i k * (M ^ r) k j) := by
  rw [pow_succ']
  erw [Matrix.mul_apply]
  rw [map_sum]

private theorem general_clearing_pow {G : GeneralNoncommABPRatData} (hwf : G.WellFormed)
    (S : ℕ) (hS_pos : 0 < S) (hS_dvd : ∀ q ∈ G.entryList, q.den ∣ S)
    {M : ℕ} (hM : ∀ q ∈ G.entryList, q.num.natAbs ≤ M ∧ q.den ≤ M) :
    ∀ r : ℕ, ∀ w : FreeMonoid (Fin G.numVars), ∀ i j : Fin (G.inner + 2),
      ∃ z : ℤ, (S ^ r : ℚ) * coeff w ((G.toGeneralNoncommABP.edgeMatrix ^ r) i j) = (z : ℚ) ∧
        z.natAbs ≤ (2 * (G.inner + 2) * S * M) ^ r ∧
        (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ S →
          (z : ZMod p) = (S : ZMod p) ^ r *
            coeff w (((G.toGeneralNoncommABPMod p).edgeMatrix ^ r) i j)) := by
  intro r
  induction r with
  | zero =>
    intro w i j
    have hone : ∀ p : ℕ, ((G.toGeneralNoncommABPMod p).edgeMatrix ^ 0) i j =
        if i = j then 1 else 0 := fun p => by
      rw [pow_zero]
      erw [Matrix.one_apply]
      rfl
    rw [pow_zero, pow_zero]
    erw [Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, coeff_one]
      by_cases hw : w = 1
      · subst hw
        refine ⟨1, by simp, by simp, fun p _ _ => by
          rw [hone p]
          simp [coeff_one]⟩
      · refine ⟨0, by simp [Ne.symm hw], by simp, fun p _ _ => by
          rw [hone p]
          simp [coeff_one, hw]⟩
    · refine ⟨0, by simp [hij], by simp, fun p _ _ => by
        rw [hone p]
        simp [hij]⟩
  | succ r ih =>
    intro w i j
    have hlhs := coeff_pow_succ_matrix G.toGeneralNoncommABP.edgeMatrix r w i j
    have hrhs : ∀ p : ℕ,
        coeff w (((G.toGeneralNoncommABPMod p).edgeMatrix ^ (r + 1)) i j) =
          ∑ k : Fin (G.inner + 2), coeff w ((G.toGeneralNoncommABPMod p).edgeMatrix i k *
            ((G.toGeneralNoncommABPMod p).edgeMatrix ^ r) k j) :=
      fun p => coeff_pow_succ_matrix (G.toGeneralNoncommABPMod p).edgeMatrix r w i j
    simp_rw [hlhs, hrhs]
    rcases hlist : w.toList with _ | ⟨x, xs⟩
    · obtain rfl : w = 1 :=
        (FreeMonoid.ofList_toList w).symm.trans (congrArg FreeMonoid.ofList hlist)
      refine general_clearing_pow_sum fun k => ?_
      obtain ⟨zc, hzc_eq, hzc_b, hzc_m⟩ :=
        general_entry_clear hS_pos hS_dvd hM (general_const_mem_entryList hwf) i k
      obtain ⟨zb, hzb_eq, hzb_b, hzb_m⟩ := ih 1 k j
      refine ⟨zc * zb, ?_, ?_, fun p _ hpS => ?_⟩
      · erw [edgeMatrix_entry G.toGeneralNoncommABP i k]
        rw [coeff_one_const_var_mul, pow_succ']
        erw [clear_mul_eq hzc_eq hzb_eq]
      · rw [Int.natAbs_mul]
        exact (Nat.mul_le_mul hzc_b hzb_b).trans (Nat.mul_le_mul_right _ (by nlinarith))
      · erw [edgeMatrix_entry (G.toGeneralNoncommABPMod p) i k]
        rw [coeff_one_const_var_mul, Int.cast_mul]
        erw [hzc_m p hpS, hzb_m p hpS]
        have hcw : (G.toGeneralNoncommABPMod p).constWeight i k =
            if i.val < k.val then ratToZMod p ((G.constRows.getD i.val []).getD k.val 0) else 0 :=
          rfl
        rw [pow_succ', hcw]
        ring
    · rw [(FreeMonoid.ofList_toList w).symm.trans (congrArg FreeMonoid.ofList hlist)]
      exact general_clearing_pow_sum
        (general_clearing_pow_cons hwf hS_pos hS_dvd hM ih x xs i j)

private theorem general_clearing_arith_bound {L inner S : ℕ} (hS : S ≤ 2 ^ ((L + 2) ^ 4))
    (hi : inner ≤ L) :
    S * ((inner + 2) * (S ^ (inner + 1) * (2 * (inner + 2) * S * 2 ^ L) ^ (inner + 1))) <
      2 ^ (4 * (L + 2) ^ 5) := by
  have hN_pow : inner + 2 ≤ 2 ^ (L + 2) := (lt_two_pow_self_add (L + 2) 0).le.trans' (by omega)
  have h2N : 2 * (inner + 2) ≤ 2 ^ (L + 3) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 hN_pow
  have hbase_le : 2 * (inner + 2) * S * 2 ^ L ≤ 2 ^ (2 * (L + 2) ^ 4) := by
    have h4 : 2 * L + 3 ≤ (L + 2) ^ 4 :=
      (by nlinarith : 2 * L + 3 ≤ (L + 2) ^ 2).trans
        (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4))
    refine (Nat.mul_le_mul (Nat.mul_le_mul h2N hS) le_rfl).trans ?_
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hS_step : S ^ (inner + 1) ≤ 2 ^ ((L + 2) ^ 5) := by
    refine ((Nat.pow_le_pow_left hS (inner + 1)).trans
      (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega))
        (show inner + 1 ≤ L + 2 by omega))).trans (le_of_eq ?_)
    rw [← pow_mul, mul_comm, ← pow_succ']
  have hB_step : (2 * (inner + 2) * S * 2 ^ L) ^ (inner + 1) ≤ 2 ^ (2 * (L + 2) ^ 5) := by
    refine ((Nat.pow_le_pow_left hbase_le (inner + 1)).trans
      (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega))
        (show inner + 1 ≤ L + 2 by omega))).trans (le_of_eq ?_)
    rw [← pow_mul, show 2 * (L + 2) ^ 4 * (L + 2) = 2 * ((L + 2) ^ 4 * (L + 2)) by ring, ← pow_succ]
  have htot_le : S * ((inner + 2) *
      (S ^ (inner + 1) * (2 * (inner + 2) * S * 2 ^ L) ^ (inner + 1))) ≤
      2 ^ ((L + 2) ^ 4 + (L + 2) + 3 * (L + 2) ^ 5) := by
    refine (Nat.mul_le_mul hS (Nat.mul_le_mul hN_pow (Nat.mul_le_mul hS_step hB_step))).trans
      (le_of_eq ?_)
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    ring
  have h3 : 2 ≤ (L + 2) ^ 3 :=
    (by decide : 2 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left (by omega : 2 ≤ L + 2) 3)
  have hlt : L + 2 < (L + 2) ^ 4 :=
    (by omega : L + 2 < 2 * (L + 2)).trans_le (by nlinarith)
  have h2p : 2 * (L + 2) ^ 4 ≤ (L + 2) ^ 5 :=
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ L + 2)).trans (le_of_eq (pow_succ' (L + 2) 4).symm)
  exact htot_le.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))

private theorem general_clearing_witness {G : GeneralNoncommABPRatData} (hwf : G.WellFormed)
    (w : FreeMonoid (Fin G.numVars)) :
    ∃ z : ℤ,
      ((listDenProd G.entryList) ^ (G.inner + 1) : ℚ) *
        coeff w G.toGeneralNoncommABP.polynomial = (z : ℚ) ∧
      (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ listDenProd G.entryList →
        (z : ZMod p) =
          (listDenProd G.entryList : ZMod p) ^ (G.inner + 1) *
            coeff w (G.toGeneralNoncommABPMod p).polynomial) ∧
      listDenProd G.entryList * z.natAbs <
        2 ^ (4 * ((encGeneralNoncommABPRatData G).length + 2) ^ 5) := by
  set L := (encGeneralNoncommABPRatData G).length
  obtain ⟨hlen_e, hq_len⟩ := general_entryList_props G hwf
  set S := listDenProd G.entryList
  obtain ⟨hS_pos, hS_dvd, hM⟩ := entryList_clearing_setup hq_len
  have hS_pow : S ≤ 2 ^ ((L + 2) ^ 4) :=
    (listDenProd_le_two_pow hq_len).trans (Nat.pow_le_pow_right (by omega)
      ((Nat.mul_le_mul hlen_e (by omega : L ≤ L + 2)).trans (le_of_eq (by ring))))
  have hi_le : G.inner ≤ L := by
    enc_len [L, encGeneralNoncommABPRatData_apply, encGeneralNoncommABPRatDataFields]
  have hterm : ∀ r : Fin (G.inner + 2), ∃ zr : ℤ,
      (S ^ (G.inner + 1) : ℚ) *
        coeff w ((G.toGeneralNoncommABP.edgeMatrix ^ r.val) 0 (Fin.last (G.inner + 1))) =
          (zr : ℚ) ∧
      zr.natAbs ≤ S ^ (G.inner + 1) * (2 * (G.inner + 2) * S * 2 ^ L) ^ (G.inner + 1) ∧
      (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ S →
        (zr : ZMod p) = (S : ZMod p) ^ (G.inner + 1) *
          coeff w (((G.toGeneralNoncommABPMod p).edgeMatrix ^ r.val) 0
            (Fin.last (G.inner + 1)))) := by
    intro r
    have hr_le : r.val ≤ G.inner + 1 := Nat.lt_succ_iff.mp r.isLt
    obtain ⟨zr, hzr_eq, hzr_b, hzr_m⟩ :=
      general_clearing_pow hwf S hS_pos hS_dvd hM r.val w 0 (Fin.last (G.inner + 1))
    refine ⟨((S ^ (G.inner + 1 - r.val) : ℕ) : ℤ) * zr, ?_, ?_, fun p _ hpS => ?_⟩
    · rw [show (S ^ (G.inner + 1) : ℚ) = ((S ^ (G.inner + 1 - r.val) : ℕ) : ℚ) * (S ^ r.val : ℚ)
        by rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← pow_add,
          Nat.sub_add_cancel hr_le], mul_assoc]
      erw [hzr_eq]
      push_cast
      ring
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hS_pos (Nat.sub_le _ _))
        (hzr_b.trans (Nat.pow_le_pow_right (by positivity) hr_le))
    · rw [show (S ^ (G.inner + 1) : ZMod p) =
          ((S ^ (G.inner + 1 - r.val) : ℕ) : ZMod p) * (S ^ r.val : ZMod p) by
        rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hr_le],
        mul_assoc]
      erw [← hzr_m p hpS]
      push_cast
      ring
  choose z_r hz_req hz_rb hz_rm using hterm
  refine ⟨∑ r : Fin (G.inner + 2), z_r r, ?_, fun p _ hpS => ?_, ?_⟩
  · rw [GeneralNoncommABP.polynomial, GeneralNoncommABP.pathSum, Matrix.sum_apply,
      Finset.sum_range, map_sum, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun r _ => hz_req r
  · rw [GeneralNoncommABP.polynomial, GeneralNoncommABP.pathSum, Matrix.sum_apply,
      Finset.sum_range, map_sum, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun r _ => hz_rm r p hpS
  · have hz_b1 : (∑ r : Fin (G.inner + 2), z_r r).natAbs ≤ (G.inner + 2) *
        (S ^ (G.inner + 1) * (2 * (G.inner + 2) * S * 2 ^ L) ^ (G.inner + 1)) := by
      refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_sum fun r _ => hz_rb r).trans ?_)
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.mul_le_mul_left S hz_b1).trans_lt (general_clearing_arith_bound hS_pow hi_le)

private def generalConstNat (p : ℕ) (G : GeneralNoncommABPRatData) : List (List ℕ) :=
  G.constRows.map fun row => row.map fun q => ratModNat p q

private def generalVarNat (p : ℕ) (G : GeneralNoncommABPRatData) : List (List (List ℕ)) :=
  G.varMats.map fun mat => mat.map fun row => row.map fun q => ratModNat p q

private def generalStepMatsNat (p : ℕ) (G : GeneralNoncommABPRatData) :
    List (List (List ℕ)) :=
  let N := G.inner + 2
  let T := constClosureNat p N (generalConstNat p G)
  let Vnat := generalVarNat p G
  (List.range G.numVars).map fun x => matMulNat p N T (Vnat.getD x [])

private def generalLastMatsNat (p : ℕ) (G : GeneralNoncommABPRatData) :
    List (List (List ℕ)) :=
  let N := G.inner + 2
  let T := constClosureNat p N (generalConstNat p G)
  let stepMats := generalStepMatsNat p G
  (List.range G.numVars).map fun x => matMulNat p N (stepMats.getD x []) T

private def razShpilkaGeneralNatMod (p : ℕ) (G : GeneralNoncommABPRatData) : Bool :=
  let T := constClosureNat p (G.inner + 2) (generalConstNat p G)
  let stepMats := generalStepMatsNat p G
  let lastMats := generalLastMatsNat p G
  ((T.getD 0 []).getD (G.inner + 1) 0 == 0) &&
  (List.range (G.inner + 1)).all fun m =>
    razShpilkaNatIsZero p G.numVars (m + 1) (generalLayerWidthsNat G.inner (m + 1))
      (generalLayerWeightsNat G.numVars G.inner (m + 1) stepMats lastMats)

private def generalCutoff (L : ℕ) : ℕ :=
  (6 * (4 * (L + 2) ^ 5 + 1)) ^ 2 + 1

private def razShpilkaGeneralRatModStep (G : GeneralNoncommABPRatData) (p : ℕ) : Bool :=
  !(decide (Nat.Prime p) && G.checkDenCoprime p) || razShpilkaGeneralNatMod p G

/-- Deterministic polynomial-time PIT decider for `GeneralNoncommABPRatData` over `ℚ`. -/
def razShpilkaGeneralRatDataIsZero (G : GeneralNoncommABPRatData) : Bool :=
  G.checkWellFormed &&
  (List.range (generalCutoff (encGeneralNoncommABPRatData G).length)).all fun p =>
    razShpilkaGeneralRatModStep G p

private theorem constClosureNat_apply {G : GeneralNoncommABPRatData} (hwf : G.WellFormed)
    {p : ℕ} [Fact p.Prime] (hcop : G.checkDenCoprime p = true)
    (i j : Fin (G.inner + 2)) :
    (((constClosureNat p (G.inner + 2) (generalConstNat p G)).getD i.val []).getD j.val 0 :
        ZMod p) =
      (G.toGeneralNoncommABPMod p).constClosure i j := by
  refine constClosureNat_entry (m := G.inner + 2) (fun u v => ?_) i j
  have hget : ((generalConstNat p G).getD u.val []).getD v.val 0 =
      ratModNat p ((G.constRows.getD u.val []).getD v.val 0) := by
    dsimp only [generalConstNat]
    rw [getD_map_of_zero _ [] [] rfl, getD_map_of_zero _ 0 0 (ratModNat_zero p)]
  rw [hget]
  dsimp only [GeneralNoncommABPRatData.toGeneralNoncommABPMod, Matrix.of_apply]
  by_cases huv : u.val < v.val
  · simp only [huv, ↓reduceIte]
    exact natCast_ratModNat
      ((checkDenCoprime_general_iff p G).mp hcop _ (general_const_mem_entryList hwf u v))
  · have h0 : (G.constRows.getD u.val []).getD v.val 0 = 0 :=
      hwf.constRows_upperTri.strictUpperTri u.val v.val u.isLt (Nat.not_lt.mp huv)
    simp only [huv, ↓reduceIte, h0, ratModNat_zero, Nat.cast_zero]

private theorem razShpilkaGeneralNatMod_layer_eq {G : GeneralNoncommABPRatData}
    {p : ℕ} [Fact p.Prime] {stepMats lastMats : List (List (List ℕ))}
    (hstepM : ∀ (x : Fin G.numVars) (u v : Fin (G.inner + 2)),
      (((stepMats.getD x.val []).getD u.val []).getD v.val 0 : ZMod p) =
        ((G.toGeneralNoncommABPMod p).constClosure *
          (G.toGeneralNoncommABPMod p).varWeight x) u v)
    (hlastM : ∀ (x : Fin G.numVars) (u v : Fin (G.inner + 2)),
      (((lastMats.getD x.val []).getD u.val []).getD v.val 0 : ZMod p) =
        ((G.toGeneralNoncommABPMod p).constClosure *
          (G.toGeneralNoncommABPMod p).varWeight x *
          (G.toGeneralNoncommABPMod p).constClosure) u v)
    (m : ℕ) :
    razShpilkaNatIsZero p G.numVars (m + 1) (generalLayerWidthsNat G.inner (m + 1))
      (generalLayerWeightsNat G.numVars G.inner (m + 1) stepMats lastMats) = true ↔
      ((G.toGeneralNoncommABPMod p).toNoncommABP (m + 1) (Nat.succ_pos m)).polynomial = 0 := by
  set A := G.toGeneralNoncommABPMod p
  cases m with
  | zero =>
    rw [razShpilkaNatIsZero_eq (A := A.toNoncommABP 1 (Nat.succ_pos 0))
      (generalLayerWidthsNat G.inner 1)
      (generalLayerWeightsNat G.numVars G.inner 1 stepMats lastMats)
      (fun k hk => by
        rw [generalLayerWidthsNat_getD _ _ _ hk]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> rfl)
      (fun k hk x l j => by
        have hk0 : k = 0 := Nat.lt_one_iff.mp hk
        subst hk0
        have hl0 : l.val = 0 := Nat.lt_one_iff.mp l.isLt
        have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
        rw [generalLayerWeightsNat_entry stepMats lastMats hk x.isLt
          (by simp [hl0]) (by simp [hj0]), hl0, hj0]
        simp only [↓reduceIte]
        exact (hlastM x 0 (Fin.last (G.inner + 1))).trans (by congr 1)) ]
    change (razShpilkaLayerAt (A.toNoncommABP 1 (Nat.succ_pos 0)) 1).1.isEmpty = true ↔ _
    exact (razShpilka_inv _ _).pivots_isEmpty_iff_polynomial_eq_zero
  | succ m =>
    rw [razShpilkaNatIsZero_eq (A := A.toNoncommABP (m + 2) (Nat.succ_pos _))
      (generalLayerWidthsNat G.inner (m + 2))
      (generalLayerWeightsNat G.numVars G.inner (m + 2) stepMats lastMats)
      (fun k hk => by
        rw [generalLayerWidthsNat_getD _ _ _ hk]
        rfl)
      (fun k hk x l j => by
        have hl' : l.val < if k = 0 ∨ k = m + 2 then 1 else G.inner := l.isLt
        have hj' : j.val < if k + 1 = 0 ∨ k + 1 = m + 2 then 1 else G.inner := j.isLt
        rw [generalLayerWeightsNat_entry stepMats lastMats hk x.isLt hl' hj']
        dsimp only [GeneralNoncommABP.toNoncommABP]
        have hm_ne : m + 2 ≠ 1 := by omega
        by_cases hk0 : k = 0
        · subst hk0
          have hl0 : l.val = 0 := Nat.lt_one_iff.mp (by simpa using hl')
          have hj_lt : j.val < G.inner := by simpa [hm_ne] using hj'
          simp only [hm_ne, ↓reduceIte, ↓reduceDIte]
          erw [Matrix.of_apply, hstepM x 0 ⟨j.val + 1, by omega⟩]
          rfl
        · by_cases hkl : k + 1 = m + 2
          · have hkm : k = m + 1 := by omega
            have hne : m + 1 ≠ 0 := by omega
            have hl_lt : l.val < G.inner := by
              simpa [hk0, show k ≠ m + 2 by omega] using hl'
            simp only [hm_ne, hkm, hne, ↓reduceIte, ↓reduceDIte]
            erw [Matrix.of_apply, hlastM x ⟨l.val + 1, by omega⟩ (Fin.last (G.inner + 1))]
            rfl
          · have hk_lt : k < m + 1 := by omega
            have hkm_ne : k ≠ m + 1 := by omega
            have hl_lt : l.val < G.inner := by
              simpa [hk0, show k ≠ m + 2 by omega] using hl'
            have hj_lt : j.val < G.inner := by simpa [hkm_ne] using hj'
            simp only [hm_ne, hk0, hkl, hkm_ne, hk_lt, ↓reduceIte, ↓reduceDIte]
            erw [Matrix.of_apply, hstepM x ⟨l.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩]
            rfl) ]
    change (razShpilkaLayerAt (A.toNoncommABP (m + 2) (Nat.succ_pos _)) (m + 2)).1.isEmpty =
      true ↔ _
    exact (razShpilka_inv _ _).pivots_isEmpty_iff_polynomial_eq_zero

private theorem razShpilkaGeneralNatMod_eq {G : GeneralNoncommABPRatData} (hwf : G.WellFormed)
    {p : ℕ} [Fact p.Prime] (hcop : G.checkDenCoprime p = true) :
    razShpilkaGeneralNatMod p G = true ↔ (G.toGeneralNoncommABPMod p).polynomial = 0 := by
  set A := G.toGeneralNoncommABPMod p
  set T := constClosureNat p (G.inner + 2) (generalConstNat p G)
  have hV : ∀ (x : Fin G.numVars) (u v : Fin (G.inner + 2)),
      ((((generalVarNat p G).getD x.val []).getD u.val []).getD v.val 0 : ZMod p) =
        A.varWeight x u v := fun x u v => by
    have hget : (((generalVarNat p G).getD x.val []).getD u.val []).getD v.val 0 =
        ratModNat p (((G.varMats.getD x.val []).getD u.val []).getD v.val 0) := by
      dsimp only [generalVarNat]
      rw [getD_map_of_zero _ [] [] rfl, getD_map_of_zero _ [] [] rfl,
        getD_map_of_zero _ 0 0 (ratModNat_zero p)]
    rw [hget]
    dsimp only [A, GeneralNoncommABPRatData.toGeneralNoncommABPMod, Matrix.of_apply]
    by_cases huv : u.val < v.val
    · simp only [huv, ↓reduceIte]
      exact natCast_ratModNat
        ((checkDenCoprime_general_iff p G).mp hcop _ (general_var_mem_entryList hwf x u v))
    · have htri := hwf.varMats_upperTri _
        (getD_mem_of_lt [] (Nat.lt_of_lt_of_eq x.isLt hwf.varMats_length.symm))
      simp only [huv, ↓reduceIte,
        htri.strictUpperTri u.val v.val u.isLt (Nat.not_lt.mp huv), ratModNat_zero, Nat.cast_zero]
  have hstepM : ∀ (x : Fin G.numVars) (u v : Fin (G.inner + 2)),
      ((((generalStepMatsNat p G).getD x.val []).getD u.val []).getD v.val 0 : ZMod p) =
        (A.constClosure * A.varWeight x) u v := fun x u v => by
    dsimp only [generalStepMatsNat]
    rw [getD_range_map_lt _ _ x.isLt, matMulNat_entry _ _ u.isLt v.isLt]
    erw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [constClosureNat_apply hwf hcop u k, hV x k v]
  have hlastM : ∀ (x : Fin G.numVars) (u v : Fin (G.inner + 2)),
      ((((generalLastMatsNat p G).getD x.val []).getD u.val []).getD v.val 0 : ZMod p) =
        (A.constClosure * A.varWeight x * A.constClosure) u v := fun x u v => by
    dsimp only [generalLastMatsNat]
    rw [getD_range_map_lt _ _ x.isLt, matMulNat_entry _ _ u.isLt v.isLt]
    erw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hstepM x u k, constClosureNat_apply hwf hcop k v]
  have hT0 : (((T.getD 0 []).getD (G.inner + 1) 0 == 0) = true) ↔
      A.constClosure 0 (Fin.last (G.inner + 1)) = 0 := by
    have hz := constClosureNat_apply hwf hcop 0 (Fin.last (G.inner + 1))
    simp only [Fin.val_zero, Fin.val_last] at hz
    rw [beq_iff_eq, ← (ZMod.val_natCast_of_lt (constClosureNat_entry_lt _
      (by omega : 0 < G.inner + 2) (by omega : G.inner + 1 < G.inner + 2))),
      hz, ZMod.val_eq_zero]
    rfl
  dsimp only [razShpilkaGeneralNatMod]
  rw [Bool.and_eq_true, List.all_eq_true, hT0, A.polynomial_eq_zero_iff]
  simp only [List.mem_range, razShpilkaGeneralNatMod_layer_eq hstepM hlastM]
  rfl

private theorem razShpilkaGeneralRatDataIsZero_correct (G : GeneralNoncommABPRatData)
    (hwf : G.WellFormed) :
    (∀ p, p < generalCutoff (encGeneralNoncommABPRatData G).length → p.Prime →
      G.checkDenCoprime p = true → razShpilkaGeneralNatMod p G = true) ↔
    G.toGeneralNoncommABP.polynomial = 0 :=
  rat_pit_iff_of_clearing_witness G.toGeneralNoncommABP.polynomial
    (fun p => (G.toGeneralNoncommABPMod p).polynomial)
    (fun p => razShpilkaGeneralNatMod p G) G.checkDenCoprime
    (listDenProd G.entryList) (listDenProd_pos G.entryList)
    (fun p hp => by
      have : Fact p.Prime := ⟨hp⟩
      exact (checkDenCoprime_general_iff p G).trans (not_dvd_listDenProd_iff G.entryList).symm)
    (fun p _ hcop => razShpilkaGeneralNatMod_eq hwf hcop)
    (general_clearing_witness hwf)

/-- Correctness of `razShpilkaGeneralRatDataIsZero`: returns `true` iff
`G ∈ GeneralNoncommABPPITRat`. -/
theorem razShpilkaGeneralRatDataIsZero_eq_true_iff (G : GeneralNoncommABPRatData) :
    razShpilkaGeneralRatDataIsZero G = true ↔ G ∈ GeneralNoncommABPPITRat := by
  dsimp only [razShpilkaGeneralRatDataIsZero, razShpilkaGeneralRatModStep,
    GeneralNoncommABPPITRat, Set.mem_ofPred_eq]
  rw [Bool.and_eq_true, G.checkWellFormed_eq_true_iff, rat_all_primes_eq_true_iff]
  constructor
  · rintro ⟨hwf, hall⟩
    exact ⟨hwf, (razShpilkaGeneralRatDataIsZero_correct G hwf).mp hall⟩
  · rintro ⟨hwf, h0⟩
    exact ⟨hwf, (razShpilkaGeneralRatDataIsZero_correct G hwf).mpr h0⟩

@[local fun_prop]
private theorem generalConstNat_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {G : α → GeneralNoncommABPRatData}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hG : ComputableInPolyTime G encIn encGeneralNoncommABPRatData) :
    ComputableInPolyTime (fun z => generalConstNat (p z) (G z)) encIn encUnaryMat := by
  polytime [generalConstNat]

@[local fun_prop]
private theorem generalVarNat_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {G : α → GeneralNoncommABPRatData}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hG : ComputableInPolyTime G encIn encGeneralNoncommABPRatData) :
    ComputableInPolyTime (fun z => generalVarNat (p z) (G z))
      encIn (encList encUnaryMat) := by
  polytime [generalVarNat]

@[local fun_prop]
private theorem generalStepMatsNat_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {G : α → GeneralNoncommABPRatData}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hG : ComputableInPolyTime G encIn encGeneralNoncommABPRatData) :
    ComputableInPolyTime (fun z => generalStepMatsNat (p z) (G z))
      encIn (encList encUnaryMat) := by
  polytime [generalStepMatsNat]

@[local fun_prop]
private theorem generalLastMatsNat_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {G : α → GeneralNoncommABPRatData}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hG : ComputableInPolyTime G encIn encGeneralNoncommABPRatData) :
    ComputableInPolyTime (fun z => generalLastMatsNat (p z) (G z))
      encIn (encList encUnaryMat) := by
  polytime [generalLastMatsNat]

@[local fun_prop]
private theorem checkDenCoprime_general_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {G : α → GeneralNoncommABPRatData}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hG : ComputableInPolyTime G encIn encGeneralNoncommABPRatData) :
    ComputableInPolyTime (fun z => (G z).checkDenCoprime (p z)) encIn encBool := by
  unfold GeneralNoncommABPRatData.checkDenCoprime
  polytime

@[local fun_prop]
private theorem razShpilkaGeneralRatModStep_polyTime :
    ComputableInPolyTime (fun q : GeneralNoncommABPRatData × ℕ =>
        razShpilkaGeneralRatModStep q.1 q.2)
      (encProd encGeneralNoncommABPRatData encUnary) encBool :=
  bool_or.comp ((bool_not.comp (bool_and.comp
    ((unary_decide_prime.comp (snd encGeneralNoncommABPRatData encUnary)).prod (by polytime)))).prod
    (bool_and.comp ((by polytime : ComputableInPolyTime (fun q : GeneralNoncommABPRatData × ℕ =>
        ((constClosureNat q.2 (q.1.inner + 2)
          (generalConstNat q.2 q.1)).getD 0 []).getD (q.1.inner + 1) 0 == 0)
        (encProd encGeneralNoncommABPRatData encUnary) encBool).prod
      (by polytime : ComputableInPolyTime (fun q : GeneralNoncommABPRatData × ℕ =>
        (List.range (q.1.inner + 1)).all fun m =>
          razShpilkaNatIsZero q.2 q.1.numVars (m + 1)
            (generalLayerWidthsNat q.1.inner (m + 1))
            (generalLayerWeightsNat q.1.numVars q.1.inner (m + 1)
              (generalStepMatsNat q.2 q.1) (generalLastMatsNat q.2 q.1)))
        (encProd encGeneralNoncommABPRatData encUnary) encBool))))

/-- Polynomial-time computability of `razShpilkaGeneralRatDataIsZero`. -/
theorem razShpilkaGeneralRatDataIsZero_polyTime :
    ComputableInPolyTime razShpilkaGeneralRatDataIsZero encGeneralNoncommABPRatData encBool := by
  have hlen := encoding_length encGeneralNoncommABPRatData
  have hcut : ComputableInPolyTime
      (fun G => generalCutoff (encGeneralNoncommABPRatData G).length)
      encGeneralNoncommABPRatData encUnary := by
    polytime [generalCutoff]
  polytime [razShpilkaGeneralRatDataIsZero, GeneralNoncommABPRatData.checkWellFormed,
    checkUpperTriRatMat]

private def subMatRatEntry (n1 n2 : ℕ) (W₁ W₂ : List (List ℚ)) (i j : ℕ) : ℚ :=
  if i < j then
    let rhsEntry := fun a b =>
      let q := (W₂.getD a []).getD b 0
      if a == 0 then -q else q
    if i == 0 then
      if j ≤ n1 then (W₁.getD 0 []).getD j 0
      else if j ≤ n1 + n2 then rhsEntry 0 (j - n1)
      else (W₁.getD 0 []).getD (n1 + 1) 0 + rhsEntry 0 (n2 + 1)
    else if i ≤ n1 then
      if j ≤ n1 then (W₁.getD i []).getD j 0
      else if j ≤ n1 + n2 then 0
      else (W₁.getD i []).getD (n1 + 1) 0
    else if i ≤ n1 + n2 then
      if j ≤ n1 then 0
      else if j ≤ n1 + n2 then rhsEntry (i - n1) (j - n1)
      else rhsEntry (i - n1) (n2 + 1)
    else 0
  else 0

private def subMatRat (n1 n2 : ℕ) (W₁ W₂ : List (List ℚ)) : List (List ℚ) :=
  (List.range (n1 + n2 + 2)).map fun i =>
    (List.range (n1 + n2 + 2)).map fun j => subMatRatEntry n1 n2 W₁ W₂ i j

private def GeneralNoncommABPRatPairData.subData (P : GeneralNoncommABPRatPairData) :
    GeneralNoncommABPRatData where
  numVars := P.numVars
  inner := P.lhsInner + P.rhsInner
  constRows := subMatRat P.lhsInner P.rhsInner P.lhsConstRows P.rhsConstRows
  varMats := (List.range P.numVars).map fun x =>
    subMatRat P.lhsInner P.rhsInner (P.lhsVarMats.getD x []) (P.rhsVarMats.getD x [])

/-- Deterministic polynomial-time equivalence decider for `GeneralNoncommABPRatPairData`
over `ℚ`. -/
def razShpilkaGeneralRatDataEquiv (P : GeneralNoncommABPRatPairData) : Bool :=
  P.lhs.checkWellFormed && P.rhs.checkWellFormed && razShpilkaGeneralRatDataIsZero P.subData

private theorem subMatRat_upperTri (n1 n2 : ℕ) (W₁ W₂ : List (List ℚ)) :
    RatUpperTriMat (n1 + n2 + 2) (subMatRat n1 n2 W₁ W₂) := by
  refine ⟨by simp [subMatRat], fun r hr => ?_, fun i j hi hji => ?_⟩
  · dsimp only [subMatRat] at hr
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    simp
  · dsimp only [subMatRat]
    rw [getD_range_map_lt _ _ hi, getD_range_map_lt _ _ (Nat.lt_of_le_of_lt hji hi)]
    simp [subMatRatEntry, Nat.not_lt.mpr hji]

private theorem subDataGeneralRat_wellFormed (P : GeneralNoncommABPRatPairData) :
    P.subData.WellFormed := by
  refine ⟨subMatRat_upperTri _ _ _ _, by simp [GeneralNoncommABPRatPairData.subData],
    fun M hM => ?_⟩
  dsimp only [GeneralNoncommABPRatPairData.subData] at hM
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hM
  exact subMatRat_upperTri _ _ _ _

private theorem subMatRatEntry_eq {n1 n2 : ℕ} {M₁ M₂ : List (List ℚ)}
    {W₁ : Matrix (Fin (n1 + 2)) (Fin (n1 + 2)) ℚ}
    {W₂ : Matrix (Fin (n2 + 2)) (Fin (n2 + 2)) ℚ}
    (h1 : ∀ i j : Fin (n1 + 2),
      W₁ i j = if i.val < j.val then (M₁.getD i.val []).getD j.val 0 else 0)
    (h2 : ∀ i j : Fin (n2 + 2),
      W₂ i j =
        if i = 0 then (-1 : ℚ) * (if i.val < j.val then (M₂.getD i.val []).getD j.val 0 else 0)
        else if i.val < j.val then (M₂.getD i.val []).getD j.val 0 else 0)
    (i j : Fin (n1 + n2 + 2)) :
    (if i.val < j.val then ((subMatRat n1 n2 M₁ M₂).getD i.val []).getD j.val 0 else 0) =
      GeneralNoncommABP.addEntry W₁ W₂ i j := by
  dsimp only [GeneralNoncommABP.addEntry]
  by_cases hij : i.val < j.val
  · simp only [hij, ↓reduceIte]
    dsimp only [subMatRat]
    rw [getD_range_map_lt _ _ i.isLt, getD_range_map_lt _ _ j.isLt]
    dsimp only [subMatRatEntry]
    simp only [hij, ↓reduceIte]
    by_cases hi0 : i.val = 0
    · simp only [hi0, beq_self_eq_true, ↓reduceIte]
      by_cases hj1 : j.val ≤ n1
      · simp [hj1, h1, show 0 < j.val by omega]
      · by_cases hj2 : j.val ≤ n1 + n2
        · simp [hj1, hj2, h2, show 0 < j.val - n1 by omega]
        · simp [hj1, hj2, h1, h2, Fin.val_last]
    · have hbi0 : (i.val == 0) = false := beq_false_of_ne hi0
      by_cases hi1 : i.val ≤ n1
      · simp only [hbi0, Bool.false_eq_true, ↓reduceIte, hi0, hi1]
        by_cases hj1 : j.val ≤ n1
        · simp [hj1, h1, hij]
        · by_cases hj2 : j.val ≤ n1 + n2
          · simp [hj1, hj2]
          · simp [hj1, hj2, h1, Fin.val_last, show i.val < n1 + 1 by omega]
      · by_cases hi2 : i.val ≤ n1 + n2
        · have hi_sub0 : i.val - n1 ≠ 0 := by omega
          have hfin0 : (⟨i.val - n1, by omega⟩ : Fin (n2 + 2)) ≠ 0 :=
            fun h => hi_sub0 (congrArg Fin.val h)
          simp only [hbi0, Bool.false_eq_true, ↓reduceIte, hi0, hi1, hi2,
            beq_false_of_ne hi_sub0]
          by_cases hj1 : j.val ≤ n1
          · omega
          · by_cases hj2 : j.val ≤ n1 + n2
            · simp [hj1, hj2, h2, hfin0, show i.val - n1 < j.val - n1 by omega]
            · simp [hj1, hj2, h2, hfin0, Fin.val_last, show i.val - n1 < n2 + 1 by omega]
        · have : j.val < n1 + n2 + 2 := j.isLt
          omega
  · simp only [hij, ↓reduceIte]

private theorem toGeneralNoncommABP_subData_poly (P : GeneralNoncommABPRatPairData) :
    P.subData.toGeneralNoncommABP.polynomial = 0 ↔
      P.lhs.toGeneralNoncommABP.polynomial = P.rhs.toGeneralNoncommABP.polynomial := by
  let A : GeneralNoncommABP ℚ (Fin P.numVars) := P.lhs.toGeneralNoncommABP
  let B : GeneralNoncommABP ℚ (Fin P.numVars) := P.rhs.toGeneralNoncommABP
  have hsub : P.subData.toGeneralNoncommABP = A.add (B.smul (-1)) := by
    refine GeneralNoncommABP.ext_fields (A.add_inner (B.smul (-1))).symm (fun i j => ?_)
        (fun x i j => ?_)
    · dsimp only [GeneralNoncommABPRatData.toGeneralNoncommABP, Matrix.of_apply,
        GeneralNoncommABPRatPairData.subData]
      exact (subMatRatEntry_eq (fun _ _ => rfl) (fun _ _ => rfl)
        ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩).trans
        (A.add_constWeight_apply (B.smul (-1)) ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩).symm
    · dsimp only [GeneralNoncommABPRatData.toGeneralNoncommABP, Matrix.of_apply,
        GeneralNoncommABPRatPairData.subData]
      have hx : x.val < P.numVars := x.isLt
      rw [getD_range_map_lt _ _ hx]
      exact (subMatRatEntry_eq (fun _ _ => rfl) (fun _ _ => rfl)
        ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩).trans
        (A.add_varWeight_apply (B.smul (-1)) ⟨x.val, hx⟩
          ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩).symm
  rw [hsub]
  erw [GeneralNoncommABP.polynomial_add, GeneralNoncommABP.polynomial_smul, neg_one_smul,
    ← sub_eq_add_neg, sub_eq_zero]
  rfl

/-- Correctness of `razShpilkaGeneralRatDataEquiv`: returns `true` iff
`P ∈ GeneralNoncommABPEquivRat`. -/
theorem razShpilkaGeneralRatDataEquiv_eq_true_iff (P : GeneralNoncommABPRatPairData) :
    razShpilkaGeneralRatDataEquiv P = true ↔ P ∈ GeneralNoncommABPEquivRat := by
  dsimp only [razShpilkaGeneralRatDataEquiv, GeneralNoncommABPEquivRat, Set.mem_ofPred_eq]
  rw [Bool.and_eq_true, Bool.and_eq_true, P.lhs.checkWellFormed_eq_true_iff,
    P.rhs.checkWellFormed_eq_true_iff, razShpilkaGeneralRatDataIsZero_eq_true_iff,
    GeneralNoncommABPPITRat, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hL, hR⟩, _, hzero⟩
    rw [toGeneralNoncommABP_subData_poly P] at hzero
    exact ⟨hL, hR, hzero⟩
  · rintro ⟨hL, hR, heq⟩
    refine ⟨⟨hL, hR⟩, subDataGeneralRat_wellFormed P, ?_⟩
    rw [toGeneralNoncommABP_subData_poly P]
    exact heq

@[local fun_prop]
private theorem subMatRat_polyTime {α : Type} {encIn : α ↪ List Bool}
    {n1 n2 : α → ℕ} {W₁ W₂ : α → List (List ℚ)}
    (hn1 : ComputableInPolyTime n1 encIn encUnary)
    (hn2 : ComputableInPolyTime n2 encIn encUnary)
    (hW1 : ComputableInPolyTime W₁ encIn (encList (encList encRat)))
    (hW2 : ComputableInPolyTime W₂ encIn (encList (encList encRat))) :
    ComputableInPolyTime (fun z => subMatRat (n1 z) (n2 z) (W₁ z) (W₂ z))
      encIn (encList (encList encRat)) := by
  polytime [subMatRat, subMatRatEntry]

/-- Polynomial-time computability of `razShpilkaGeneralRatDataEquiv`. -/
theorem razShpilkaGeneralRatDataEquiv_polyTime :
    ComputableInPolyTime razShpilkaGeneralRatDataEquiv encGeneralNoncommABPRatPairData encBool := by
  have hsub : ComputableInPolyTime GeneralNoncommABPRatPairData.subData
      encGeneralNoncommABPRatPairData encGeneralNoncommABPRatData := by
    polytime [GeneralNoncommABPRatPairData.subData]
  have his := razShpilkaGeneralRatDataIsZero_polyTime.comp hsub
  polytime [razShpilkaGeneralRatDataEquiv, GeneralNoncommABPRatPairData.lhs,
    GeneralNoncommABPRatPairData.rhs, GeneralNoncommABPRatData.checkWellFormed,
    checkUpperTriRatMat]

end GeneralRat

end Cslib.Circuits.Arithmetic
