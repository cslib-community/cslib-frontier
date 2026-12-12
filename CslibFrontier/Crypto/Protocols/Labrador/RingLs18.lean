/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Labrador.RingNtt
public import CslibFrontier.Crypto.Protocols.Labrador.RingParams
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lyubashevsky–Seiler (LS18) Short-Element Invertibility in `Z_Q[X]/(X^64 + 1)`

Proves that every nonzero small-coefficient integer polynomial `f : Fin 64 → ℤ` with
`(4 * B^2)^2 < q` and `∀ i, |f i| ≤ B` is invertible in `Cslib.Negacyclic (ZMod q) 64` for any
prime `q` admitting a 2-layer partial NTT splitting (`g8^4 = -1`) with irreducible degree-16
factors `X^16 - ζ`, and lifts invertibility via `lab62NegacyclicCrtEquiv` and
`lab93NegacyclicCrtEquiv` to the example 2-prime (`lab62Q`) and 3-prime (`lab93Q`) CRT rings
from `RingParams`.

**Source note:** `labQ1..3`, `lab62Q`, and `lab93Q` are example 31-bit `q ≡ 9 (mod 16)` splitting
moduli matching the 2- and 3-prime CRT ring shape of LaBRADOR; exact concrete parameter choices
and theorem locators in [LyubashevskySeiler2018] and [BeullensSeiler2023] were not verified
against the paper texts locally.

## Main results

* `Cslib.Crypto.Protocols.Labrador.slotPoly_irreducible`: irreducibility of each degree-16 factor
  `X^16 - C (partialNttRoot g8 k)` over `ZMod q` when `ord_128(q) = 16`.
* `Cslib.Crypto.Protocols.Labrador.ls18_isUnit_prime`: LS18 short-element invertibility in
  `Cslib.Negacyclic (ZMod q) 64` for any prime `q` with `(4 * B^2)^2 < q`, `g8^4 = -1`, and
  irreducible degree-16 slot factors.
* `Cslib.Crypto.Protocols.Labrador.ls18_isUnit_labQ1`, `ls18_isUnit_labQ2`, `ls18_isUnit_labQ3`,
  `ls18_isUnit_lab62`, `ls18_isUnit_lab93`: LS18 invertibility certificates modulo `labQ1..3`,
  `lab62Q`, and `lab93Q`.

## References

* [V. Lyubashevsky and G. Seiler, *Short, Invertible Elements in Partially Splitting Cyclotomic
  Rings and Applications to Lattice-Based Zero-Knowledge Proofs*][LyubashevskySeiler2018],
  EUROCRYPT 2018 (locator not verified).
* [W. Beullens and G. Seiler, *LaBRADOR: Compact Proofs for R1CS from
  Module-SIS*][BeullensSeiler2023], CRYPTO 2023 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Labrador

open Cslib Polynomial
open scoped BigOperators

section LS18Invertibility

private theorem orderOf_unitOfCoprime_128_eq_16 {q : ℕ} (hq : Nat.Coprime q 128)
    (h16 : (q : ZMod 128) ^ 16 = 1) (h8 : (q : ZMod 128) ^ 8 ≠ 1) :
    orderOf (ZMod.unitOfCoprime q hq : (ZMod 128)ˣ) = 16 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow : (ZMod.unitOfCoprime q hq : (ZMod 128)ˣ) ^ 2 ^ 4 = 1 :=
    Units.ext (by simpa [Units.val_pow_eq_pow_val] using h16)
  have hne : (ZMod.unitOfCoprime q hq : (ZMod 128)ˣ) ^ 2 ^ 3 ≠ 1 := fun h =>
    h8 (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h)
  exact orderOf_eq_prime_pow hne hpow

/-- Over `ZMod q` with `q` prime, `¬ q ∣ 128`, `ord_128(q) = 16`, and `g8^4 = -1`, each degree-16
factor `X^16 - C (partialNttRoot g8 k)` is irreducible. -/
theorem slotPoly_irreducible {q : ℕ} [hq : Fact q.Prime] (hqn : ¬ q ∣ 128)
    (hord : orderOf (ZMod.unitOfCoprime q (hq.out.coprime_iff_not_dvd.mpr hqn) : (ZMod 128)ˣ) = 16)
    {g8 : ZMod q} (hg8 : g8 ^ 4 = -1) (k : Fin 4) :
    Irreducible ((X : (ZMod q)[X]) ^ 16 - C (partialNttRoot g8 k)) := by
  have hcyc : cyclotomic 128 (ZMod q) = (X : (ZMod q)[X]) ^ 64 + 1 := by
    have h := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ZMod q) Nat.prime_two (n := 6)
    rw [show (2 ^ (1 + 6) : ℕ) = 128 by decide, show (2 ^ 6 : ℕ) = 64 by decide,
      Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm] at h
    exact h
  have hdvd : ((X : (ZMod q)[X]) ^ 16 - C (partialNttRoot g8 k)) ∣ cyclotomic 128 (ZMod q) := by
    rw [hcyc, X_pow_64_add_one_factor hg8]
    fin_cases k
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_left _ _
  have hdeg : ((X : (ZMod q)[X]) ^ 16 - C (partialNttRoot g8 k)).natDegree =
      orderOf (ZMod.unitOfCoprime q (hq.out.coprime_iff_not_dvd.mpr hqn) : (ZMod 128)ˣ) := by
    rw [hord, natDegree_X_pow_sub_C]
  exact ZMod.irreducible_of_dvd_cyclotomic_of_natDegree hqn hdvd hdeg

private def normPhi8 (a b c d : ℤ) : ℤ :=
  (a ^ 2 - c ^ 2 + 2 * b * d) ^ 2 + (2 * a * c - b ^ 2 + d ^ 2) ^ 2

private theorem normPhi8_eq_mul {R : Type*} [CommRing R] {ζ : R} (hζ : ζ ^ 4 = -1)
    (a b c d : ℤ) :
    ((a : R) + (b : R) * ζ + (c : R) * ζ ^ 2 + (d : R) * ζ ^ 3) *
      (((a : R) - (b : R) * ζ + (c : R) * ζ ^ 2 - (d : R) * ζ ^ 3) *
        ((((a ^ 2 - c ^ 2 + 2 * b * d : ℤ) : R) -
          ((2 * a * c - b ^ 2 + d ^ 2 : ℤ) : R) * ζ ^ 2))) =
      ((normPhi8 a b c d : ℤ) : R) := by
  unfold normPhi8
  have h6 : ζ ^ 6 = -(ζ ^ 2) := by linear_combination ζ ^ 2 * hζ
  have step1 :
      ((a : R) + (b : R) * ζ + (c : R) * ζ ^ 2 + (d : R) * ζ ^ 3) *
        ((a : R) - (b : R) * ζ + (c : R) * ζ ^ 2 - (d : R) * ζ ^ 3) =
      (((a ^ 2 - c ^ 2 + 2 * b * d : ℤ) : R) +
        ((2 * a * c - b ^ 2 + d ^ 2 : ℤ) : R) * ζ ^ 2) := by
    push_cast
    linear_combination ((c : R) ^ 2 - 2 * (b : R) * (d : R)) * hζ - (d : R) ^ 2 * h6
  rw [← mul_assoc, step1]
  push_cast
  linear_combination -(2 * (a : R) * (c : R) - (b : R) ^ 2 + (d : R) ^ 2) ^ 2 * hζ

private theorem normPhi8_eq_norm_sq_sub (a b c d : ℤ) :
    normPhi8 a b c d =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 - 2 * (a * b + b * c + c * d - d * a) ^ 2 := by
  unfold normPhi8
  ring

private theorem normPhi8_le {a b c d : ℤ} {B : ℕ}
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) (hd : |d| ≤ B) :
    normPhi8 a b c d ≤ (4 * (B : ℤ) ^ 2) ^ 2 := by
  rw [normPhi8_eq_norm_sq_sub]
  have hsq : ∀ x : ℤ, |x| ≤ B → x ^ 2 ≤ (B : ℤ) ^ 2 := fun x hx => by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hsum : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ 4 * (B : ℤ) ^ 2 := by
    linarith [hsq a ha, hsq b hb, hsq c hc, hsq d hd]
  have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) hsum 2
  have h2 : 0 ≤ 2 * (a * b + b * c + c * d - d * a) ^ 2 := by positivity
  linarith

private theorem normPhi8_pos_of_ne_zero {a b c d : ℤ} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    0 < normPhi8 a b c d := by
  refine lt_of_le_of_ne (by unfold normPhi8; positivity) fun h0 => ?_
  set S : ℤ := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2
  set T : ℤ := a * b + b * c + c * d - d * a
  have heq : S ^ 2 = 2 * T ^ 2 := by linarith [normPhi8_eq_norm_sq_sub a b c d]
  by_cases hT : T = 0
  · have hS0 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 := by nlinarith
    rcases hne with h | h | h | h <;>
      exact h (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d])
  · have hsq : ((S : ℝ) / (T : ℝ)) ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num),
        show (S : ℝ) ^ 2 = 2 * (T : ℝ) ^ 2 by exact_mod_cast heq]
      field_simp [Int.cast_ne_zero.mpr hT]
    have hirr := (irrational_iff_ne_rational (Real.sqrt 2)).mp irrational_sqrt_two
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact hirr S T hT h.symm
    · exact hirr (-S) T hT (by push_cast; rw [neg_div, h, neg_neg])

private theorem exists_nonzero_quad_of_ne_zero {f : Fin 64 → ℤ} (hf_ne : f ≠ 0) :
    ∃ j : Fin 16,
      f ⟨j.val, by omega⟩ ≠ 0 ∨ f ⟨j.val + 16, by omega⟩ ≠ 0 ∨
      f ⟨j.val + 32, by omega⟩ ≠ 0 ∨ f ⟨j.val + 48, by omega⟩ ≠ 0 := by
  have ⟨i₀, hi₀⟩ : ∃ i : Fin 64, f i ≠ 0 := Function.ne_iff.mp hf_ne
  refine ⟨⟨i₀.val % 16, Nat.mod_lt _ (by decide)⟩, ?_⟩
  have hq4 : i₀.val / 16 = 0 ∨ i₀.val / 16 = 1 ∨ i₀.val / 16 = 2 ∨ i₀.val / 16 = 3 := by omega
  rcases hq4 with hq | hq | hq | hq
  · exact Or.inl (by convert hi₀ using 2; exact Fin.ext (by dsimp only; omega))
  · exact Or.inr (Or.inl (by convert hi₀ using 2; exact Fin.ext (by dsimp only; omega)))
  · exact Or.inr (Or.inr (Or.inl (by convert hi₀ using 2; exact Fin.ext (by dsimp only; omega))))
  · exact Or.inr (Or.inr (Or.inr (by convert hi₀ using 2; exact Fin.ext (by dsimp only; omega))))

private theorem partialNttFwd_int_apply_eq {q : ℕ} {g8 : ZMod q} (hg8 : g8 ^ 4 = -1)
    (f : Fin 64 → ℤ) (k : Fin 4) (j : Fin 16) :
    partialNttFwd g8 (Int.cast ∘ f) k j =
      (f ⟨j.val, by omega⟩ : ZMod q) +
        (f ⟨j.val + 16, by omega⟩ : ZMod q) * partialNttRoot g8 k +
        (f ⟨j.val + 32, by omega⟩ : ZMod q) * partialNttRoot g8 k ^ 2 +
        (f ⟨j.val + 48, by omega⟩ : ZMod q) * partialNttRoot g8 k ^ 3 := by
  rw [partialNttFwd_eq_sum hg8 (Int.cast ∘ f) k j, Fin.sum_univ_four]
  simp only [Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, pow_zero, one_mul, pow_one]
  have h0 : f ⟨16 * 0 + j.val, by omega⟩ = f ⟨j.val, by omega⟩ :=
    congrArg f (Fin.ext (by dsimp only; omega))
  have h1 : f ⟨16 * 1 + j.val, by omega⟩ = f ⟨j.val + 16, by omega⟩ :=
    congrArg f (Fin.ext (by dsimp only; omega))
  have h2 : f ⟨16 * 2 + j.val, by omega⟩ = f ⟨j.val + 32, by omega⟩ :=
    congrArg f (Fin.ext (by dsimp only; omega))
  have h3 : f ⟨16 * 3 + j.val, by omega⟩ = f ⟨j.val + 48, by omega⟩ :=
    congrArg f (Fin.ext (by dsimp only; omega))
  rw [h0, h1, h2, h3]
  ring

/-- **LS18 Invertibility Theorem (Prime Modulus)**: for any prime `q` admitting a 2-layer partial
NTT splitting (`g8^4 = -1`, irreducible degree-16 factors `X^16 - partialNttRoot g8 k`), every
nonzero integer polynomial `f : Fin 64 → ℤ` with `∀ i, |f i| ≤ B` and `(4 * B^2)^2 < q` is a unit
in `Cslib.Negacyclic (ZMod q) 64` (step toward #640 / [LyubashevskySeiler2018], locator not
verified). -/
theorem ls18_isUnit_prime {q : ℕ} [hq : Fact q.Prime] {g8 : ZMod q}
    (hg8 : g8 ^ 4 = -1)
    (hIrr : ∀ k : Fin 4, Irreducible ((X : (ZMod q)[X]) ^ 16 - C (partialNttRoot g8 k)))
    {B : ℕ} (hBq : (4 * B ^ 2) ^ 2 < q) {f : Fin 64 → ℤ} (hf_ne : f ≠ 0)
    (hf_bd : ∀ i, |f i| ≤ B) :
    IsUnit (Negacyclic.ofCoeffs (Int.cast ∘ f) : Negacyclic (ZMod q) 64) := by
  obtain ⟨j₀, hne4⟩ := exists_nonzero_quad_of_ne_zero hf_ne
  have hB1 : 1 ≤ B := by
    by_contra hB0
    refine hf_ne (funext fun i => abs_nonpos_iff.mp ?_)
    have := hf_bd i
    omega
  have hq4 : 4 < q :=
    lt_of_lt_of_le (by decide : 4 < (4 * 1 ^ 2) ^ 2)
      ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hB1 2)) 2).trans hBq.le)
  have hinv4 : (4 : ZMod q) * (4 : ZMod q)⁻¹ = 1 :=
    mul_inv_cancel₀ fun h4 =>
      absurd (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 4 q).mp h4)) (by omega)
  have : Nontrivial (ZMod q) := ZMod.nontrivial q
  rw [← MulEquiv.isUnit_map (negacyclic64RingEquivSlots hg8 hinv4), Pi.isUnit_iff]
  intro k
  have : Fact (Irreducible ((X : (ZMod q)[X]) ^ 16 - C (partialNttRoot g8 k))) := ⟨hIrr k⟩
  rw [isUnit_iff_ne_zero, negacyclic64RingEquivSlots_ofCoeffs]
  intro hzero
  have hfwd0 : partialNttFwd g8 (Int.cast ∘ f) k = 0 :=
    (slotPolyEquiv (partialNttRoot g8 k)).map_eq_zero_iff.mp hzero
  let a : ℤ := f ⟨j₀.val, by omega⟩
  let b : ℤ := f ⟨j₀.val + 16, by omega⟩
  let c : ℤ := f ⟨j₀.val + 32, by omega⟩
  let d : ℤ := f ⟨j₀.val + 48, by omega⟩
  have hpos : 0 < normPhi8 a b c d := normPhi8_pos_of_ne_zero hne4
  have hlt_q : normPhi8 a b c d < (q : ℤ) :=
    lt_of_le_of_lt (normPhi8_le (hf_bd _) (hf_bd _) (hf_bd _) (hf_bd _)) (by exact_mod_cast hBq)
  have hnorm0 : ((normPhi8 a b c d : ℤ) : ZMod q) = 0 := by
    have hsum0 := (partialNttFwd_int_apply_eq hg8 f k j₀).symm.trans (congrFun hfwd0 j₀)
    rw [← normPhi8_eq_mul (partialNttRoot_pow_four hg8 k) a b c d, hsum0, Pi.zero_apply, zero_mul]
  have hle_q := Int.le_of_dvd hpos ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hnorm0)
  omega

/-- LS18 invertibility for the example prime `labQ1`. -/
theorem ls18_isUnit_labQ1 {B : ℕ} (hBq : (4 * B ^ 2) ^ 2 < labQ1) {f : Fin 64 → ℤ}
    (hf_ne : f ≠ 0) (hf_bd : ∀ i, |f i| ≤ B) :
    IsUnit (Negacyclic.ofCoeffs (Int.cast ∘ f) : Negacyclic (ZMod labQ1) 64) :=
  ls18_isUnit_prime labNttParams_q1.1
    (slotPoly_irreducible (by unfold labQ1; decide)
      (orderOf_unitOfCoprime_128_eq_16 _ (by decide) (by decide)) labNttParams_q1.1)
    hBq hf_ne hf_bd

/-- LS18 invertibility for the example prime `labQ2`. -/
theorem ls18_isUnit_labQ2 {B : ℕ} (hBq : (4 * B ^ 2) ^ 2 < labQ2) {f : Fin 64 → ℤ}
    (hf_ne : f ≠ 0) (hf_bd : ∀ i, |f i| ≤ B) :
    IsUnit (Negacyclic.ofCoeffs (Int.cast ∘ f) : Negacyclic (ZMod labQ2) 64) :=
  ls18_isUnit_prime labNttParams_q2.1
    (slotPoly_irreducible (by unfold labQ2; decide)
      (orderOf_unitOfCoprime_128_eq_16 _ (by decide) (by decide)) labNttParams_q2.1)
    hBq hf_ne hf_bd

/-- LS18 invertibility for the example prime `labQ3`. -/
theorem ls18_isUnit_labQ3 {B : ℕ} (hBq : (4 * B ^ 2) ^ 2 < labQ3) {f : Fin 64 → ℤ}
    (hf_ne : f ≠ 0) (hf_bd : ∀ i, |f i| ≤ B) :
    IsUnit (Negacyclic.ofCoeffs (Int.cast ∘ f) : Negacyclic (ZMod labQ3) 64) :=
  ls18_isUnit_prime labNttParams_q3.1
    (slotPoly_irreducible (by unfold labQ3; decide)
      (orderOf_unitOfCoprime_128_eq_16 _ (by decide) (by decide)) labNttParams_q3.1)
    hBq hf_ne hf_bd

private theorem isUnit_negacyclic_of_scalar_crt {R A B : Type*}
    [CommRing R] [CommRing A] [CommRing B] (e : R ≃+* A × B) (f : Fin 64 → ℤ)
    (hA : IsUnit (Negacyclic.ofCoeffs (Int.cast ∘ f) : Negacyclic A 64))
    (hB : IsUnit (Negacyclic.ofCoeffs (Int.cast ∘ f) : Negacyclic B 64)) :
    IsUnit (Negacyclic.ofCoeffs (Int.cast ∘ f) : Negacyclic R 64) := by
  let E := (Negacyclic.mapPolyEquiv (d := 64) e).trans (Negacyclic.prodRingEquiv A B 64)
  have hE : E (Negacyclic.ofCoeffs (Int.cast ∘ f)) =
      (Negacyclic.ofCoeffs (Int.cast ∘ f), Negacyclic.ofCoeffs (Int.cast ∘ f)) := by
    have hmap (i : Fin 64) : e (f i : R) = ((f i : A), (f i : B)) := map_intCast e (f i)
    ext i
    · exact congrArg Prod.fst (hmap i)
    · exact congrArg Prod.snd (hmap i)
  have hab : IsUnit (E (Negacyclic.ofCoeffs (Int.cast ∘ f))) := by
    rw [hE, Prod.isUnit_iff]
    exact ⟨hA, hB⟩
  have h := hab.map E.symm.toRingHom
  change IsUnit (E.symm (E (Negacyclic.ofCoeffs (Int.cast ∘ f)))) at h
  rwa [RingEquiv.symm_apply_apply] at h

/-- **LS18 Invertibility in `lab62Q`** (`Cslib.Negacyclic (ZMod lab62Q) 64`):
every nonzero `f : Fin 64 → ℤ` with `∀ i, |f i| ≤ B` and `(4 * B^2)^2 < labQ2` is a unit. -/
theorem ls18_isUnit_lab62 {B : ℕ} (hBq : (4 * B ^ 2) ^ 2 < labQ2) {f : Fin 64 → ℤ}
    (hf_ne : f ≠ 0) (hf_bd : ∀ i, |f i| ≤ B) :
    IsUnit (Negacyclic.ofCoeffs (Int.cast ∘ f) : Negacyclic (ZMod lab62Q) 64) :=
  isUnit_negacyclic_of_scalar_crt lab62CrtEquiv f
    (ls18_isUnit_labQ1 (lt_trans hBq (by decide)) hf_ne hf_bd)
    (ls18_isUnit_labQ2 hBq hf_ne hf_bd)

/-- **LS18 Invertibility in `lab93Q`** (`Cslib.Negacyclic (ZMod lab93Q) 64`):
every nonzero `f : Fin 64 → ℤ` with `∀ i, |f i| ≤ B` and `(4 * B^2)^2 < labQ3` is a unit. -/
theorem ls18_isUnit_lab93 {B : ℕ} (hBq : (4 * B ^ 2) ^ 2 < labQ3) {f : Fin 64 → ℤ}
    (hf_ne : f ≠ 0) (hf_bd : ∀ i, |f i| ≤ B) :
    IsUnit (Negacyclic.ofCoeffs (Int.cast ∘ f) : Negacyclic (ZMod lab93Q) 64) :=
  isUnit_negacyclic_of_scalar_crt (ZMod.chineseRemainder lab62Q_coprime_labQ3) f
    (ls18_isUnit_lab62 (lt_trans hBq (by decide)) hf_ne hf_bd)
    (ls18_isUnit_labQ3 hBq hf_ne hf_bd)

-- Concrete `normPhi8` and threshold boundary checks (`B = 4` and `B = 107` below `labQ3`).
private example :
    normPhi8 1 0 0 0 = 1 ∧ normPhi8 1 1 0 0 = 2 ∧ normPhi8 1 (-1) 2 0 = 18 ∧
    (4 * 4 ^ 2) ^ 2 < labQ3 ∧ (4 * 107 ^ 2) ^ 2 < labQ3 ∧ labQ3 < (4 * 108 ^ 2) ^ 2 := by
  decide

end LS18Invertibility

end Cslib.Crypto.Protocols.Labrador
