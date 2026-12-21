/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Labrador.RingParams
public import Mathlib.RingTheory.AdjoinRoot
import CslibFrontier.Crypto.Computational.SIS.Polynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# 2-Layer Partial NTT Splitting of `R[X]/(X^64 + 1)` into 4 Degree-16 Factors

Constructs the explicit 2-layer radix-2 partial NTT over any commutative ring `R` containing an
8th root `g8` with `g8^4 = -1` and `4 * inv4 = 1`, splitting `R[X]/(X^64 + 1)` into four
independent degree-16 twisted cyclic slots `R[X]/(X^16 - ζ)` (`ζ ∈ {±g8, ±g8^3}`), together with
certified `g8 ^ 4 = -1` and `4 * inv4 = 1` constants modulo the example 31-bit primes `labQ1`,
`labQ2`, and `labQ3` (concrete modulus choices in [BeullensSeiler2023] were not verified against
the paper text locally).

## Main definitions

* `Cslib.Crypto.Protocols.Labrador.labG8Q1`, `labG8Q2`, `labG8Q3`, `labInv4Q1`, `labInv4Q2`,
  `labInv4Q3`: certified constants satisfying `g8 ^ 4 = -1` and `4 * inv4 = 1` modulo `labQ1..3`.
* `Cslib.Crypto.Protocols.Labrador.twistCyclicMul`, `partialNttRoot`, `partialNttFwd`,
  `partialNttInv`: explicit 2-layer partial NTT transforms and degree-16 twisted cyclic
  convolution.
* `Cslib.Crypto.Protocols.Labrador.slotPolyEquiv`, `partialNttSlotHom`,
  `negacyclic64RingEquivSlots`: slot algebra isomorphism
  `Negacyclic R 64 ≃+* ((k : Fin 4) → AdjoinRoot (X^16 - C (partialNttRoot g8 k)))`.

## Main results

* `Cslib.Crypto.Protocols.Labrador.X_pow_64_add_one_factor`: exact 4-factor splitting of
  `X^64 + 1`.
* `Cslib.Crypto.Protocols.Labrador.partialNttInv_partialNttFwd`, `partialNttFwd_partialNttInv`:
  two-sided inversion.
* `Cslib.Crypto.Protocols.Labrador.partialNttSlotHom_ofCoeffs`,
  `partialNttFwd_negacyclicMul`: slot homomorphism formula and 2-layer partial NTT convolution
  theorem (without `[Nontrivial R]`).
* `Cslib.Crypto.Protocols.Labrador.negacyclic64RingEquivSlots_ofCoeffs`,
  `negacyclic64RingEquivSlots_symm_apply`: equation lemmas for the slot ring isomorphism.

## References

* [W. Beullens and G. Seiler, *LaBRADOR: Compact Proofs for R1CS from
  Module-SIS*][BeullensSeiler2023], CRYPTO 2023 (locator not verified).
* [V. Lyubashevsky and G. Seiler, *Short, Invertible Elements in Partially Splitting Cyclotomic
  Rings and Applications to Lattice-Based Zero-Knowledge Proofs*][LyubashevskySeiler2018],
  EUROCRYPT 2018 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Labrador

open Cslib Cslib.Crypto Polynomial
open scoped BigOperators

section PartialNTT

/-- Certified 8th root `g8` satisfying `g8 ^ 4 = -1` modulo `labQ1` (characterizing a primitive 8th
root in `ZMod labQ1` since `labQ1` is an odd prime; `IsPrimitiveRoot` is not proved here). -/
@[expose] def labG8Q1 : ZMod labQ1 := 291288225

/-- Certified inverse `4⁻¹` modulo `labQ1`. -/
@[expose] def labInv4Q1 : ZMod labQ1 := 1610612623

/-- Certified 8th root `g8` satisfying `g8 ^ 4 = -1` modulo `labQ2` (characterizing a primitive 8th
root in `ZMod labQ2` since `labQ2` is an odd prime; `IsPrimitiveRoot` is not proved here). -/
@[expose] def labG8Q2 : ZMod labQ2 := 268892725

/-- Certified inverse `4⁻¹` modulo `labQ2`. -/
@[expose] def labInv4Q2 : ZMod labQ2 := 1610612515

/-- Certified 8th root `g8` satisfying `g8 ^ 4 = -1` modulo `labQ3` (characterizing a primitive 8th
root in `ZMod labQ3` since `labQ3` is an odd prime; `IsPrimitiveRoot` is not proved here). -/
@[expose] def labG8Q3 : ZMod labQ3 := 2135717435

/-- Certified inverse `4⁻¹` modulo `labQ3`. -/
@[expose] def labInv4Q3 : ZMod labQ3 := 1610612275

/-- Verified 8th-root and `4⁻¹` identities modulo `labQ1`. -/
theorem labNttParams_q1 : labG8Q1 ^ 4 = -1 ∧ 4 * labInv4Q1 = 1 := by
  decide

/-- Verified 8th-root and `4⁻¹` identities modulo `labQ2`. -/
theorem labNttParams_q2 : labG8Q2 ^ 4 = -1 ∧ 4 * labInv4Q2 = 1 := by
  decide

/-- Verified 8th-root and `4⁻¹` identities modulo `labQ3`. -/
theorem labNttParams_q3 : labG8Q3 ^ 4 = -1 ∧ 4 * labInv4Q3 = 1 := by
  decide

/-- Twisted cyclic convolution `u * v mod (X^n - ζ)` on degree-`< n` coefficient vectors. -/
@[expose] def twistCyclicMul {n : ℕ} {R : Type*} [Semiring R] (ζ : R) (u v : Fin n → R) :
    Fin n → R :=
  fun k =>
    ∑ i : Fin n, ∑ j : Fin n,
      if i.val + j.val = k.val then u i * v j
      else if i.val + j.val = n + k.val then ζ * (u i * v j)
      else 0

/-- At `ζ = -1`, `twistCyclicMul (-1)` coincides with `Cslib.negacyclicMul`. -/
theorem twistCyclicMul_neg_one {n : ℕ} {R : Type*} [Ring R] (u v : Fin n → R) :
    twistCyclicMul (-1 : R) u v = negacyclicMul u v := by
  funext k
  simp only [twistCyclicMul, negacyclicMul, Matrix.mulVec, dotProduct, rotMatrix, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val ≤ k.val
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k.val - j.val, by omega⟩]
    · simp only [show k.val - j.val + j.val = k.val by omega, ↓reduceIte]
    · intro i _ hne
      have h1 : i.val + j.val ≠ k.val := fun h =>
        hne (Fin.ext (show i.val = k.val - j.val by omega))
      have h2 : i.val + j.val ≠ n + k.val := by omega
      simp only [h1, h2, ↓reduceIte]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨n + k.val - j.val, by omega⟩]
    · have h1 : ¬ (n + k.val - j.val + j.val = k.val) := by omega
      have h2 : n + k.val - j.val + j.val = n + k.val := by omega
      simp only [ite_eq_right h1, ite_eq_left h2, neg_mul, one_mul]
    · intro i _ hne
      have h1 : i.val + j.val ≠ k.val := by omega
      have h2 : i.val + j.val ≠ n + k.val := fun h =>
        hne (Fin.ext (show i.val = n + k.val - j.val by omega))
      simp only [h1, h2, ↓reduceIte]
    · exact fun h => (h (Finset.mem_univ _)).elim

/-- The 4 roots `{g₈, -g₈, g₈³, -g₈³}` of `Y^4 + 1 = 0` indexing the 4 degree-16 slots. -/
@[expose] def partialNttRoot {R : Type*} [CommRing R] (g8 : R) : Fin 4 → R
  | ⟨0, _⟩ => g8
  | ⟨1, _⟩ => -g8
  | ⟨2, _⟩ => g8 ^ 3
  | ⟨3, _⟩ => -(g8 ^ 3)

/-- Every slot root `partialNttRoot g8 k` satisfies `ζ^4 = -1`. -/
theorem partialNttRoot_pow_four {R : Type*} [CommRing R] {g8 : R} (hg8 : g8 ^ 4 = -1)
    (k : Fin 4) : partialNttRoot g8 k ^ 4 = -1 := by
  fin_cases k <;> simp only [partialNttRoot]
  · exact hg8
  · calc (-g8) ^ 4 = g8 ^ 4 := by ring
      _ = -1 := hg8
  · calc (g8 ^ 3) ^ 4 = (g8 ^ 4) ^ 3 := by ring
      _ = (-1) ^ 3 := by rw [hg8]
      _ = -1 := by ring
  · calc (-(g8 ^ 3)) ^ 4 = (g8 ^ 4) ^ 3 := by ring
      _ = (-1) ^ 3 := by rw [hg8]
      _ = -1 := by ring

/-- Exact 4-factor splitting of `X^64 + 1` over any commutative ring with `g₈⁴ = -1`. -/
theorem X_pow_64_add_one_factor {R : Type*} [CommRing R] {g8 : R} (hg8 : g8 ^ 4 = -1) :
    (X : R[X]) ^ 64 + 1 =
      (X ^ 16 - C (partialNttRoot g8 0)) * (X ^ 16 - C (partialNttRoot g8 1)) *
      (X ^ 16 - C (partialNttRoot g8 2)) * (X ^ 16 - C (partialNttRoot g8 3)) := by
  simp only [partialNttRoot, map_neg, sub_neg_eq_add]
  have h1 : (C g8 : R[X]) ^ 2 = C (g8 ^ 2) := (map_pow C g8 2).symm
  have h2 : (C (g8 ^ 2) : R[X]) ^ 2 = -1 := by
    rw [← map_pow, show (g8 ^ 2) ^ 2 = g8 ^ 4 by ring, hg8, map_neg, map_one]
  have h3 : (C (g8 ^ 3) : R[X]) ^ 2 = -C (g8 ^ 2) := by
    rw [← map_pow, show (g8 ^ 3) ^ 2 = g8 ^ 4 * g8 ^ 2 by ring, hg8, neg_one_mul, map_neg]
  calc (X : R[X]) ^ 64 + 1
      = X ^ 64 - (C (g8 ^ 2)) ^ 2 := by
        rw [h2]
        ring
    _ = (X ^ 32 - C (g8 ^ 2)) * (X ^ 32 + C (g8 ^ 2)) := by ring
    _ = (X ^ 32 - (C g8) ^ 2) * (X ^ 32 - (C (g8 ^ 3)) ^ 2) := by
        rw [h1, h3]
        ring
    _ = (X ^ 16 - C g8) * (X ^ 16 + C g8) *
          (X ^ 16 - C (g8 ^ 3)) * (X ^ 16 + C (g8 ^ 3)) := by ring

/-- 2-layer radix-2 forward partial NTT splitting `Fin 64 → R` into 4 slots `Fin 4 → Fin 16 → R`:
layer 1 splits via `±g₈²`, layer 2 splits via `±g₈` and `±g₈³`. -/
@[expose] def partialNttFwd {R : Type*} [CommRing R] (g8 : R) (a : Fin 64 → R) :
    Fin 4 → Fin 16 → R :=
  fun k j =>
    let w4 := g8 ^ 2
    let u0 := a ⟨j.val, by omega⟩ + w4 * a ⟨j.val + 32, by omega⟩
    let u0_hi := a ⟨j.val + 16, by omega⟩ + w4 * a ⟨j.val + 48, by omega⟩
    let u1 := a ⟨j.val, by omega⟩ - w4 * a ⟨j.val + 32, by omega⟩
    let u1_hi := a ⟨j.val + 16, by omega⟩ - w4 * a ⟨j.val + 48, by omega⟩
    match k with
    | ⟨0, _⟩ => u0 + g8 * u0_hi
    | ⟨1, _⟩ => u0 - g8 * u0_hi
    | ⟨2, _⟩ => u1 + g8 ^ 3 * u1_hi
    | ⟨3, _⟩ => u1 - g8 ^ 3 * u1_hi

/-- 2-layer radix-2 inverse partial NTT (`inv4 = 4⁻¹`, using `g₈⁻¹ = -g₈³`, `(g₈²)⁻¹ = -g₈²`,
`(g₈³)⁻¹ = -g₈`). -/
@[expose] def partialNttInv {R : Type*} [CommRing R] (g8 inv4 : R)
    (s : Fin 4 → Fin 16 → R) : Fin 64 → R :=
  fun i =>
    let inv2 := 2 * inv4
    let j : Fin 16 := ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩
    let u0 := inv2 * (s 0 j + s 1 j)
    let u0_hi := inv2 * -(g8 ^ 3) * (s 0 j - s 1 j)
    let u1 := inv2 * (s 2 j + s 3 j)
    let u1_hi := inv2 * -g8 * (s 2 j - s 3 j)
    match i.val / 16 with
    | 0 => inv2 * (u0 + u1)
    | 1 => inv2 * (u0_hi + u1_hi)
    | 2 => inv2 * -(g8 ^ 2) * (u0 - u1)
    | _ => inv2 * -(g8 ^ 2) * (u0_hi - u1_hi)

/-- Explicit polynomial-evaluation form of `partialNttFwd`. -/
theorem partialNttFwd_eq_sum {R : Type*} [CommRing R] {g8 : R} (hg8 : g8 ^ 4 = -1)
    (a : Fin 64 → R) (k : Fin 4) (j : Fin 16) :
    partialNttFwd g8 a k j =
      ∑ m : Fin 4, partialNttRoot g8 k ^ m.val * a ⟨16 * m.val + j.val, by omega⟩ := by
  have ha0 : a ⟨16 * (0 : Fin 4).val + j.val, by omega⟩ = a ⟨j.val, by omega⟩ :=
    congrArg a (Fin.ext (show 16 * (0 : Fin 4).val + j.val = j.val by omega))
  have ha (m : Fin 4) (c : ℕ) (hc : 16 * m.val = c) (h : j.val + c < 64) :
      a ⟨16 * m.val + j.val, by omega⟩ = a ⟨j.val + c, h⟩ :=
    congrArg a (Fin.ext (show 16 * m.val + j.val = j.val + c by omega))
  rw [Fin.sum_univ_four, ha0, ha 1 16 rfl (by omega), ha 2 32 rfl (by omega),
    ha 3 48 rfl (by omega)]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, pow_zero, one_mul, pow_one]
  fin_cases k <;> simp only [partialNttFwd, partialNttRoot]
  · ring
  · ring
  · linear_combination -(a ⟨j.val + 32, by omega⟩ * g8 ^ 2 +
      a ⟨j.val + 48, by omega⟩ * g8 ^ 5) * hg8
  · linear_combination -(a ⟨j.val + 32, by omega⟩ * g8 ^ 2 -
      a ⟨j.val + 48, by omega⟩ * g8 ^ 5) * hg8

private theorem butterfly_inv_fwd_fst {R : Type*} [CommRing R] {inv2 : R}
    (h2i : 2 * inv2 = 1) (x y ω : R) :
    inv2 * ((x + ω * y) + (x - ω * y)) = x := by
  linear_combination x * h2i

private theorem butterfly_inv_fwd_snd {R : Type*} [CommRing R] {inv2 ω ωInv : R}
    (h2i : 2 * inv2 = 1) (hω : ωInv * ω = 1) (x y : R) :
    inv2 * ωInv * ((x + ω * y) - (x - ω * y)) = y := by
  linear_combination y * h2i + 2 * inv2 * y * hω

private theorem butterfly_fwd_inv_add {R : Type*} [CommRing R] {inv2 ω ωInv : R}
    (h2i : 2 * inv2 = 1) (hω : ω * ωInv = 1) (u v : R) :
    inv2 * (u + v) + ω * (inv2 * ωInv * (u - v)) = u := by
  linear_combination u * h2i + inv2 * (u - v) * hω

private theorem butterfly_fwd_inv_sub {R : Type*} [CommRing R] {inv2 ω ωInv : R}
    (h2i : 2 * inv2 = 1) (hω : ω * ωInv = 1) (u v : R) :
    inv2 * (u + v) - ω * (inv2 * ωInv * (u - v)) = v := by
  linear_combination v * h2i - inv2 * (u - v) * hω

/-- Left-inversion of the 2-layer partial NTT: `partialNttInv (partialNttFwd a) = a`. -/
theorem partialNttInv_partialNttFwd {R : Type*} [CommRing R] {g8 inv4 : R}
    (hg8 : g8 ^ 4 = -1) (hinv4 : 4 * inv4 = 1) (a : Fin 64 → R) (i : Fin 64) :
    partialNttInv g8 inv4 (partialNttFwd g8 a) i = a i := by
  dsimp only [partialNttInv, partialNttFwd]
  set j : Fin 16 := ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩
  have h2i : 2 * (2 * inv4) = 1 := by linear_combination hinv4
  have hw1 : -(g8 ^ 3) * g8 = 1 := by linear_combination -hg8
  have hw2 : -(g8 ^ 2) * g8 ^ 2 = 1 := by linear_combination -hg8
  have hw3 : -g8 * g8 ^ 3 = 1 := by linear_combination -hg8
  have hai (m : ℕ) (hm : i.val / 16 = m) (h : j.val + 16 * m < 64) :
      a ⟨j.val + 16 * m, h⟩ = a i :=
    congrArg a (Fin.ext (by
      change i.val % 16 + 16 * m = i.val
      omega))
  have hq : i.val / 16 = 0 ∨ i.val / 16 = 1 ∨ i.val / 16 = 2 ∨ i.val / 16 = 3 := by omega
  rcases hq with hq | hq | hq | hq <;> simp only [hq]
  · rw [butterfly_inv_fwd_fst h2i, butterfly_inv_fwd_fst h2i, butterfly_inv_fwd_fst h2i]
    exact hai 0 hq (by omega)
  · rw [butterfly_inv_fwd_snd h2i hw1, butterfly_inv_fwd_snd h2i hw3, butterfly_inv_fwd_fst h2i]
    exact hai 1 hq (by omega)
  · rw [butterfly_inv_fwd_fst h2i, butterfly_inv_fwd_fst h2i, butterfly_inv_fwd_snd h2i hw2]
    exact hai 2 hq (by omega)
  · rw [butterfly_inv_fwd_snd h2i hw1, butterfly_inv_fwd_snd h2i hw3, butterfly_inv_fwd_snd h2i hw2]
    exact hai 3 hq (by omega)

/-- Right-inversion of the 2-layer partial NTT: `partialNttFwd (partialNttInv s) = s`. -/
theorem partialNttFwd_partialNttInv {R : Type*} [CommRing R] {g8 inv4 : R}
    (hg8 : g8 ^ 4 = -1) (hinv4 : 4 * inv4 = 1) (s : Fin 4 → Fin 16 → R) (k : Fin 4)
    (j : Fin 16) :
    partialNttFwd g8 (partialNttInv g8 inv4 s) k j = s k j := by
  have hj0 : j.val / 16 = 0 := Nat.div_eq_of_lt j.isLt
  have hj (m : ℕ) (h : j.val + 16 * m < 64) : (⟨j.val + 16 * m, h⟩ : Fin 64).val / 16 = m := by
    change (j.val + 16 * m) / 16 = m
    omega
  have hm0 : (⟨j.val % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = j :=
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hm (m : ℕ) (h : j.val + 16 * m < 64) :
      (⟨(⟨j.val + 16 * m, h⟩ : Fin 64).val % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = j :=
    Fin.ext (by
      change (j.val + 16 * m) % 16 = j.val
      omega)
  have h2i : 2 * (2 * inv4) = 1 := by linear_combination hinv4
  have hw1 : g8 * -(g8 ^ 3) = 1 := by linear_combination -hg8
  have hw2 : g8 ^ 2 * -(g8 ^ 2) = 1 := by linear_combination -hg8
  have hw3 : g8 ^ 3 * -g8 = 1 := by linear_combination -hg8
  fin_cases k <;>
    simp only [partialNttFwd, partialNttInv, hj0, hm0,
      hj 1 (by omega), hj 2 (by omega), hj 3 (by omega),
      hm 1 (by omega), hm 2 (by omega), hm 3 (by omega)]
  · rw [butterfly_fwd_inv_add h2i hw2, butterfly_fwd_inv_add h2i hw2, butterfly_fwd_inv_add h2i hw1]
    rfl
  · rw [butterfly_fwd_inv_add h2i hw2, butterfly_fwd_inv_add h2i hw2, butterfly_fwd_inv_sub h2i hw1]
    rfl
  · rw [butterfly_fwd_inv_sub h2i hw2, butterfly_fwd_inv_sub h2i hw2, butterfly_fwd_inv_add h2i hw3]
    rfl
  · rw [butterfly_fwd_inv_sub h2i hw2, butterfly_fwd_inv_sub h2i hw2, butterfly_fwd_inv_sub h2i hw3]
    rfl

section SlotAlgebra

variable {R : Type*} [CommRing R]

private theorem adjoinRoot_slot_pow_sixteen (ζ : R) :
    AdjoinRoot.root ((X : R[X]) ^ 16 - C ζ) ^ 16 = algebraMap R _ ζ := by
  have h := AdjoinRoot.eval₂_root ((X : R[X]) ^ 16 - C ζ)
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
  exact h

private theorem adjoinRoot_slot_eval₂_64 {g8 : R} (hg8 : g8 ^ 4 = -1) (k : Fin 4) :
    eval₂ (algebraMap R _) (AdjoinRoot.root ((X : R[X]) ^ 16 - C (partialNttRoot g8 k)))
      ((X : R[X]) ^ 64 + 1) = 0 := by
  set ζ := partialNttRoot g8 k
  set y := AdjoinRoot.root ((X : R[X]) ^ 16 - C ζ)
  have hy16 : y ^ 16 = algebraMap R _ ζ := adjoinRoot_slot_pow_sixteen ζ
  have hpow : y ^ 64 = -1 := by
    calc y ^ 64 = (y ^ 16) ^ 4 := by ring
      _ = algebraMap R _ (ζ ^ 4) := by rw [hy16, map_pow]
      _ = -1 := by rw [partialNttRoot_pow_four hg8 k, map_neg, map_one]
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one, hpow, neg_add_cancel]

variable [Nontrivial R]

/-- Canonical `R`-linear equivalence between degree-`< 16` coefficient vectors and
`AdjoinRoot (X^16 - C ζ)`. -/
@[expose] noncomputable def slotPolyEquiv (ζ : R) :
    (Fin 16 → R) ≃ₗ[R] AdjoinRoot ((X : R[X]) ^ 16 - C ζ) :=
  let pb := AdjoinRoot.powerBasis' (monic_X_pow_sub_C ζ (by decide : 16 ≠ 0))
  have hdim : pb.dim = 16 :=
    (AdjoinRoot.powerBasis'_dim _).trans (natDegree_X_pow_sub_C (R := R) (n := 16) (a := ζ))
  (pb.basis.reindex (finCongr hdim)).equivFun.symm

/-- Explicit evaluation of `slotPolyEquiv ζ v` at `root (X^16 - C ζ)`. -/
theorem slotPolyEquiv_apply (ζ : R) (v : Fin 16 → R) :
    slotPolyEquiv ζ v =
      ∑ j : Fin 16, algebraMap R _ (v j) * AdjoinRoot.root ((X : R[X]) ^ 16 - C ζ) ^ j.val := by
  rw [slotPolyEquiv, Module.Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Module.Basis.reindex_apply]
  change v j • (AdjoinRoot.powerBasis' _).basis _ = _
  rw [PowerBasis.basis_eq_pow, Algebra.smul_def]
  rfl

/-- `slotPolyEquiv` turns `twistCyclicMul ζ` into multiplication in `AdjoinRoot (X^16 - C ζ)`. -/
theorem slotPolyEquiv_mul (ζ : R) (u v : Fin 16 → R) :
    slotPolyEquiv ζ (twistCyclicMul ζ u v) = slotPolyEquiv ζ u * slotPolyEquiv ζ v := by
  simp only [slotPolyEquiv_apply, Finset.sum_mul, Finset.mul_sum]
  set y : AdjoinRoot ((X : R[X]) ^ 16 - C ζ) := AdjoinRoot.root ((X : R[X]) ^ 16 - C ζ)
  have hy16 : y ^ 16 = algebraMap R _ ζ := adjoinRoot_slot_pow_sixteen ζ
  have hterm (i j : Fin 16) :
      (∑ k : Fin 16,
        algebraMap R _
          (if i.val + j.val = k.val then u i * v j
           else if i.val + j.val = 16 + k.val then ζ * (u i * v j)
           else 0) * y ^ k.val) =
      (algebraMap R _ (u i) * y ^ i.val) * (algebraMap R _ (v j) * y ^ j.val) := by
    by_cases hlt : i.val + j.val < 16
    · rw [Finset.sum_eq_single ⟨i.val + j.val, hlt⟩]
      · simp only [↓reduceIte, map_mul]
        rw [pow_add]
        ring
      · intro k _ hne
        have h1 : i.val + j.val ≠ k.val := fun h => hne (Fin.ext h.symm)
        have h2 : i.val + j.val ≠ 16 + k.val := by omega
        simp only [h1, h2, ↓reduceIte, map_zero, zero_mul]
      · exact fun h => (h (Finset.mem_univ _)).elim
    · have hge : 16 ≤ i.val + j.val := not_lt.mp hlt
      rw [Finset.sum_eq_single ⟨i.val + j.val - 16, by omega⟩]
      · have h1 : ¬ i.val + j.val = i.val + j.val - 16 := by omega
        have h2 : i.val + j.val = 16 + (i.val + j.val - 16) := by omega
        simp only [ite_eq_right h1, ite_eq_left h2, map_mul]
        calc algebraMap R _ ζ * (algebraMap R _ (u i) * algebraMap R _ (v j)) *
              y ^ (i.val + j.val - 16)
            = algebraMap R _ (u i) * algebraMap R _ (v j) *
                (y ^ 16 * y ^ (i.val + j.val - 16)) := by
                rw [hy16]
                ring
          _ = algebraMap R _ (u i) * algebraMap R _ (v j) * y ^ (i.val + j.val) := by
                rw [← pow_add, ← h2]
          _ = (algebraMap R _ (u i) * y ^ i.val) * (algebraMap R _ (v j) * y ^ j.val) := by
                rw [pow_add]
                ring
      · intro k _ hne
        have h1 : i.val + j.val ≠ k.val := by omega
        have h2 : i.val + j.val ≠ 16 + k.val := fun h => hne (Fin.ext (by
          dsimp only
          omega))
        simp only [h1, h2, ↓reduceIte, map_zero, zero_mul]
      · exact fun h => (h (Finset.mem_univ _)).elim
  simp_rw [twistCyclicMul, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  simp_rw [hterm]
  rw [Finset.sum_comm]

/-- Canonical ring homomorphism from `Negacyclic R 64` to slot `k` (`AdjoinRoot (X^16 - C ζ_k)`). -/
noncomputable def partialNttSlotHom {g8 : R} (hg8 : g8 ^ 4 = -1) (k : Fin 4) :
    Negacyclic R 64 →+* AdjoinRoot ((X : R[X]) ^ 16 - C (partialNttRoot g8 k)) :=
  (AdjoinRoot.lift (algebraMap R _)
      (AdjoinRoot.root ((X : R[X]) ^ 16 - C (partialNttRoot g8 k)))
      (adjoinRoot_slot_eval₂_64 hg8 k)).comp
    (negacyclicEquiv (R := R) (by decide : 64 ≠ 0)).toRingEquiv.toRingHom

/-- `partialNttSlotHom` computes `slotPolyEquiv (partialNttRoot g8 k) (partialNttFwd g8 a k)`. -/
theorem partialNttSlotHom_ofCoeffs {g8 : R} (hg8 : g8 ^ 4 = -1) (k : Fin 4) (a : Fin 64 → R) :
    partialNttSlotHom hg8 k (Negacyclic.ofCoeffs a) =
      slotPolyEquiv (partialNttRoot g8 k) (partialNttFwd g8 a k) := by
  set ζ := partialNttRoot g8 k
  set y := AdjoinRoot.root ((X : R[X]) ^ 16 - C ζ)
  have hy16 : y ^ 16 = algebraMap R _ ζ := adjoinRoot_slot_pow_sixteen ζ
  change AdjoinRoot.lift (algebraMap R _) y (adjoinRoot_slot_eval₂_64 hg8 k)
      (negacyclicEquiv (R := R) (by decide : 64 ≠ 0) (Negacyclic.ofCoeffs a)) =
    slotPolyEquiv ζ (partialNttFwd g8 a k)
  rw [negacyclicEquiv_apply]
  simp only [map_sum, map_mul, map_pow, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of,
    AdjoinRoot.lift_root]
  rw [← (finProdFinEquiv (m := 4) (n := 16)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [slotPolyEquiv_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partialNttFwd_eq_sum hg8 a k j, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hidx : finProdFinEquiv (m, j) = ⟨16 * m.val + j.val, by omega⟩ :=
    Fin.ext (by
      change j.val + 16 * m.val = 16 * m.val + j.val
      ring)
  rw [hidx]
  dsimp only
  rw [pow_add, pow_mul, hy16, ← map_pow, ← mul_assoc, ← AdjoinRoot.algebraMap_eq, ← map_mul,
    mul_comm (a _)]

/-- **2-Layer CRT / Partial NTT Ring Isomorphism**:
`Negacyclic R 64 ≃+* ((k : Fin 4) → AdjoinRoot (X^16 - C (partialNttRoot g8 k)))`. -/
@[expose] noncomputable def negacyclic64RingEquivSlots {g8 inv4 : R}
    (hg8 : g8 ^ 4 = -1) (hinv4 : 4 * inv4 = 1) :
    Negacyclic R 64 ≃+*
      ((k : Fin 4) → AdjoinRoot ((X : R[X]) ^ 16 - C (partialNttRoot g8 k))) :=
  { RingHom.pi (partialNttSlotHom hg8) with
    invFun := fun s => Negacyclic.ofCoeffs
      (partialNttInv g8 inv4 fun k => (slotPolyEquiv (partialNttRoot g8 k)).symm (s k))
    left_inv := fun x => by
      change Negacyclic.ofCoeffs (partialNttInv g8 inv4 fun k =>
        (slotPolyEquiv (partialNttRoot g8 k)).symm
          (partialNttSlotHom hg8 k (Negacyclic.ofCoeffs x.coeffs))) = x
      simp only [partialNttSlotHom_ofCoeffs, LinearEquiv.symm_apply_apply]
      ext i
      exact partialNttInv_partialNttFwd hg8 hinv4 x.coeffs i
    right_inv := fun s => by
      ext k
      change partialNttSlotHom hg8 k (Negacyclic.ofCoeffs
        (partialNttInv g8 inv4 fun k => (slotPolyEquiv (partialNttRoot g8 k)).symm (s k))) = s k
      rw [partialNttSlotHom_ofCoeffs]
      have hfun : partialNttFwd g8
          (partialNttInv g8 inv4 fun k => (slotPolyEquiv (partialNttRoot g8 k)).symm (s k)) k =
          (slotPolyEquiv (partialNttRoot g8 k)).symm (s k) := by
        funext j
        exact partialNttFwd_partialNttInv hg8 hinv4 _ k j
      rw [hfun]
      exact (slotPolyEquiv (partialNttRoot g8 k)).apply_symm_apply (s k) }

/-- Forward evaluation of `negacyclic64RingEquivSlots` on coefficient vectors. -/
@[simp] theorem negacyclic64RingEquivSlots_ofCoeffs {g8 inv4 : R}
    (hg8 : g8 ^ 4 = -1) (hinv4 : 4 * inv4 = 1) (a : Fin 64 → R) (k : Fin 4) :
    negacyclic64RingEquivSlots hg8 hinv4 (Negacyclic.ofCoeffs a) k =
      slotPolyEquiv (partialNttRoot g8 k) (partialNttFwd g8 a k) :=
  partialNttSlotHom_ofCoeffs hg8 k a

/-- Inverse evaluation of `negacyclic64RingEquivSlots`. -/
@[simp] theorem negacyclic64RingEquivSlots_symm_apply {g8 inv4 : R}
    (hg8 : g8 ^ 4 = -1) (hinv4 : 4 * inv4 = 1)
    (s : (k : Fin 4) → AdjoinRoot ((X : R[X]) ^ 16 - C (partialNttRoot g8 k))) :
    (negacyclic64RingEquivSlots hg8 hinv4).symm s =
      Negacyclic.ofCoeffs
        (partialNttInv g8 inv4 fun k => (slotPolyEquiv (partialNttRoot g8 k)).symm (s k)) :=
  rfl

-- Concrete non-vacuous instantiation of the 2-layer partial NTT ring isomorphism modulo `labQ1`.
private example (a : Fin 64 → ZMod labQ1) :
    (negacyclic64RingEquivSlots labNttParams_q1.1 labNttParams_q1.2).symm
      (negacyclic64RingEquivSlots labNttParams_q1.1 labNttParams_q1.2 (Negacyclic.ofCoeffs a)) =
      Negacyclic.ofCoeffs a :=
  (negacyclic64RingEquivSlots labNttParams_q1.1 labNttParams_q1.2).symm_apply_apply _

end SlotAlgebra

/-- **2-Layer Partial NTT Convolution Theorem**: `partialNttFwd` turns `Cslib.negacyclicMul`
into 4 independent degree-16 `twistCyclicMul` slot multiplications (without `[Nontrivial R]`). -/
theorem partialNttFwd_negacyclicMul {R : Type*} [CommRing R] {g8 : R} (hg8 : g8 ^ 4 = -1)
    (a b : Fin 64 → R) (k : Fin 4) :
    partialNttFwd g8 (negacyclicMul a b) k =
      twistCyclicMul (partialNttRoot g8 k) (partialNttFwd g8 a k) (partialNttFwd g8 b k) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · funext _
    exact Subsingleton.elim _ _
  · apply (slotPolyEquiv (partialNttRoot g8 k)).injective
    rw [slotPolyEquiv_mul, ← partialNttSlotHom_ofCoeffs hg8 k a,
      ← partialNttSlotHom_ofCoeffs hg8 k b, ← partialNttSlotHom_ofCoeffs hg8 k (negacyclicMul a b),
      Negacyclic.ofCoeffs_negacyclicMul, map_mul]

end PartialNTT

end Cslib.Crypto.Protocols.Labrador
