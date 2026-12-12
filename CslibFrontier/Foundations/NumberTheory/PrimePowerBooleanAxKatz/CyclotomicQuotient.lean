/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Quotient Ring `ℤ[T] / (Φ_{p^e}(T))`

This internal module develops the elementary integral ring theory of the prime-power cyclotomic
quotient `CycPow p q := ℤ[X] / (cycPowPoly p q)` where `cycPowPoly p q = ∑ j < p, X ^ (j * q)`,
strictly without `Real` or complex roots of unity:

* Normal-form polynomial representatives `cycToPoly : CycPow p q →+ ℤ[X]` via `modByMonic`,
  showing `CycPow p q` is torsion-free over `ℤ` and injects `ℤ`.
* Non-zerodivisor properties for `1 - ζ ^ d` (`d ∣ q`) via congruence-class polynomial slicing
  (`polyModSlice`), and for differences `ζ ^ a - ζ ^ b` (`b < a < p ^ e`).
* Explicit factorization `Φ_{p^e}(X) = ∏_{a < p^e, p ∤ a} (X - ζ ^ a)` over
  `CycPow p (p ^ (e - 1))`, yielding the ramification identity `p = (1 - ζ) ^ φ(p ^ e) * u` with a
  unit `u`.
* Prime-power divisibility lifting from `(1 - ζ_p) ^ k ∣ m` in `ℤ[ζ_p]` to
  `p ^ ⌈k / (p - 1)⌉ ∣ m` in `ℤ`.

## Main definitions

* `Cslib.NumberTheory.BooleanAxKatz.cycPowPoly`: the polynomial `∑ j < p, X ^ (j * q)` over `ℤ`.
* `Cslib.NumberTheory.BooleanAxKatz.CycPow`: the quotient ring `ℤ[X] / (cycPowPoly p q)`.
* `Cslib.NumberTheory.BooleanAxKatz.cycZeta`: the distinguished root `X mod (cycPowPoly p q)`.
* `Cslib.NumberTheory.BooleanAxKatz.cycToPoly`: additive normal-form representative in `ℤ[X]`.

## Main results

* `Cslib.NumberTheory.BooleanAxKatz.prime_eq_one_sub_cycZeta_pow_mul_unit`: integral ramification
  `p = (1 - ζ) ^ ((p - 1) * p ^ (e - 1)) * u` with `IsUnit u`.
* `Cslib.NumberTheory.BooleanAxKatz.prime_pow_dvd_of_one_sub_cycZeta_pow_dvd_intCast`: lifts
  `(1 - ζ_p) ^ k ∣ (m : CycPow p 1)` to `(p : ℤ) ^ ((k + p - 2) / (p - 1)) ∣ m`.

## Implementation notes

Working directly in `ℤ[X] / (Φ_{p^e}(X))` via `Polynomial.modByMonic` keeps the entire cyclotomic
argument purely integral and avoids importing `Real`, `Complex`, or field embeddings. This module is
imported privately by `SignedAxKatz` and `FleckWeisman` and is not re-exported by the top-level
`PrimePowerBooleanAxKatz` umbrella module.
-/

assert_not_exists Real

public section

namespace Cslib.NumberTheory.BooleanAxKatz

open Finset

/-! ### Cyclotomic polynomial `Φ_{p * q}`, quotient ring `CycPow`, and normal forms -/

/-- The polynomial `∑ j ∈ range p, X ^ (j * q)` over `ℤ` (equal to `Φ_{p^e}` when `q = p^(e-1)`). -/
@[expose] noncomputable def cycPowPoly (p q : ℕ) : Polynomial ℤ :=
  ∑ j ∈ range p, Polynomial.X ^ (j * q)

/-- The integral cyclotomic quotient ring `ℤ[X] / (cycPowPoly p q)`. -/
abbrev CycPow (p q : ℕ) :=
  Polynomial ℤ ⧸ Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ))

/-- The canonical image of `Polynomial.X` in `CycPow p q`. -/
@[expose] noncomputable def cycZeta (p q : ℕ) : CycPow p q :=
  Ideal.Quotient.mk _ Polynomial.X

section BasicQuotient

variable (p q : ℕ)

private theorem coeff_cycPowPoly (m : ℕ) (hq : 1 ≤ q) :
    (cycPowPoly p q).coeff m = if m % q = 0 ∧ m / q < p then 1 else 0 := by
  simp only [cycPowPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  have hiff : ∀ j : ℕ, m = j * q ↔ m % q = 0 ∧ j = m / q := by
    intro j
    constructor
    · rintro rfl
      exact ⟨Nat.mul_mod_left j q, (Nat.mul_div_left j (by omega)).symm⟩
    · rintro ⟨hmod, rfl⟩
      exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
  by_cases hcond : m % q = 0 ∧ m / q < p
  · rw [ite_eq_left hcond, sum_eq_single (m / q)]
    · rw [ite_eq_left ((hiff (m / q)).mpr ⟨hcond.left, rfl⟩)]
    · intro j _ hne
      rw [ite_eq_right]
      intro hm
      exact hne ((hiff j).mp hm).right
    · intro hnot
      exact absurd (mem_range.mpr hcond.right) hnot
  · rw [ite_eq_right hcond]
    refine sum_eq_zero fun j hj => ?_
    rw [ite_eq_right]
    intro hm
    have ⟨hmod, hjeq⟩ := (hiff j).mp hm
    exact hcond ⟨hmod, hjeq ▸ mem_range.mp hj⟩

/-- Degree of `cycPowPoly p q` is `(p - 1) * q` for `2 ≤ p` and `1 ≤ q`. -/
theorem natDegree_cycPowPoly (hp : 2 ≤ p) (hq : 1 ≤ q) :
    (cycPowPoly p q).natDegree = (p - 1) * q := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [coeff_cycPowPoly p q m hq, ite_eq_right]
    rintro ⟨hmod, hlt⟩
    have hle : (p - 1) * q < m := hm
    have hmul : m / q * q = m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
    have hqle : m / q ≤ p - 1 := by omega
    nlinarith
  · rw [coeff_cycPowPoly p q ((p - 1) * q) hq, ite_eq_left]
    · norm_num
    · refine ⟨Nat.mul_mod_left (p - 1) q, ?_⟩
      rw [Nat.mul_div_left (p - 1) (by omega)]
      omega

/-- `cycPowPoly p q` is monic for `2 ≤ p` and `1 ≤ q`. -/
theorem monic_cycPowPoly (hp : 2 ≤ p) (hq : 1 ≤ q) :
    (cycPowPoly p q).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_cycPowPoly p q hp hq,
    coeff_cycPowPoly p q ((p - 1) * q) hq, ite_eq_left]
  refine ⟨Nat.mul_mod_left (p - 1) q, ?_⟩
  rw [Nat.mul_div_left (p - 1) (by omega)]
  omega

private theorem eval_one_cycPowPoly : (cycPowPoly p q).eval 1 = (p : ℤ) := by
  simp [cycPowPoly, Polynomial.eval_finsetSum]

/-- The defining cyclotomic relation `∑ j < p, (cycZeta p q) ^ (j * q) = 0`. -/
theorem cycZeta_sum_eq_zero : ∑ j ∈ range p, cycZeta p q ^ (j * q) = 0 := by
  have hmk : Ideal.Quotient.mk (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ)))
      (∑ j ∈ range p, Polynomial.X ^ (j * q)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sum] at hmk
  simpa only [map_pow, cycZeta] using hmk

/-- `(cycZeta p q) ^ (p * q) = 1`. -/
theorem cycZeta_pow_mul_eq_one : cycZeta p q ^ (p * q) = 1 := by
  have h1 : (cycZeta p q ^ q - 1) * ∑ j ∈ range p, (cycZeta p q ^ q) ^ j =
      (cycZeta p q ^ q) ^ p - 1 := by
    rw [mul_comm]
    exact geom_sum_mul (cycZeta p q ^ q) p
  have hsum : ∑ j ∈ range p, (cycZeta p q ^ q) ^ j = 0 := by
    simpa only [← pow_mul, mul_comm q] using cycZeta_sum_eq_zero p q
  rw [hsum, mul_zero, ← pow_mul, mul_comm q p] at h1
  exact sub_eq_zero.mp h1.symm

end BasicQuotient

/-- Canonical additive section `CycPow p q →+ ℤ[X]` taking each residue class to its remainder
modulo the monic polynomial `cycPowPoly p q`. -/
@[expose] noncomputable def cycToPoly (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q) :
    CycPow p q →+ Polynomial ℤ :=
  QuotientAddGroup.lift (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ))).toAddSubgroup
    { toFun := fun f => f %ₘ cycPowPoly p q
      map_zero' := Polynomial.zero_modByMonic _
      map_add' := fun f g => Polynomial.add_modByMonic f g }
    (fun _ hf =>
      (Polynomial.modByMonic_eq_zero_iff_dvd (monic_cycPowPoly p q hp hq)).mpr
        (Ideal.mem_span_singleton.mp hf))

section CycToPoly

variable (p q : ℕ)

/-- On a quotient coset `mk f`, `cycToPoly` computes `f %ₘ cycPowPoly p q`. -/
theorem cycToPoly_mk (hp : 2 ≤ p) (hq : 1 ≤ q) (f : Polynomial ℤ) :
    cycToPoly p q hp hq (Ideal.Quotient.mk _ f) = f %ₘ cycPowPoly p q := by
  rfl

private theorem cycToPoly_eq_zero_iff (hp : 2 ≤ p) (hq : 1 ≤ q) (x : CycPow p q) :
    cycToPoly p q hp hq x = 0 ↔ x = 0 := by
  refine Quotient.inductionOn x fun f => ?_
  change f %ₘ cycPowPoly p q = 0 ↔
    Ideal.Quotient.mk (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ))) f = 0
  rw [Polynomial.modByMonic_eq_zero_iff_dvd (monic_cycPowPoly p q hp hq),
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- Projecting `cycToPoly x` back to `CycPow p q` recovers `x`. -/
theorem cycToPoly_mk_self (hp : 2 ≤ p) (hq : 1 ≤ q) (x : CycPow p q) :
    Ideal.Quotient.mk _ (cycToPoly p q hp hq x) = x := by
  refine Quotient.inductionOn x fun f => ?_
  change Ideal.Quotient.mk (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ)))
      (f %ₘ cycPowPoly p q) = Ideal.Quotient.mk _ f
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact Polynomial.dvd_modByMonic_sub f (cycPowPoly p q)

private theorem cycToPoly_natDegree_lt (hp : 2 ≤ p) (hq : 1 ≤ q) (x : CycPow p q) :
    cycToPoly p q hp hq x = 0 ∨ (cycToPoly p q hp hq x).natDegree < (p - 1) * q := by
  refine Quotient.inductionOn x fun g => ?_
  change g %ₘ cycPowPoly p q = 0 ∨ (g %ₘ cycPowPoly p q).natDegree < (p - 1) * q
  by_cases hg0 : g %ₘ cycPowPoly p q = 0
  · exact Or.inl hg0
  · refine Or.inr ?_
    have hmon := monic_cycPowPoly p q hp hq
    have hphi := natDegree_cycPowPoly p q hp hq
    have hne1 : cycPowPoly p q ≠ 1 := by
      intro h1
      have hdeg := congr_arg Polynomial.natDegree h1
      rw [hphi, Polynomial.natDegree_one] at hdeg
      have hpos : 0 < (p - 1) * q := Nat.mul_pos (by omega) hq
      omega
    rw [← hphi]
    exact Polynomial.natDegree_modByMonic_lt g hmon hne1

/-- `CycPow p q` is `ℤ`-torsion-free. -/
theorem cycPow_intCast_mul_eq_zero (hp : 2 ≤ p) (hq : 1 ≤ q)
    {m : ℤ} (hm : m ≠ 0) {x : CycPow p q} (hx : (m : CycPow p q) * x = 0) :
    x = 0 := by
  have hsmul : m • x = 0 := by simpa only [zsmul_eq_mul] using hx
  have hpoly : m • cycToPoly p q hp hq x = 0 := by
    rw [← map_zsmul, hsmul, map_zero]
  have hz : cycToPoly p q hp hq x = 0 := by
    ext k
    have hk := congr_arg (fun g : Polynomial ℤ => g.coeff k) hpoly
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_zero] at hk
    exact (mul_eq_zero.mp hk).resolve_left hm
  exact (cycToPoly_eq_zero_iff p q hp hq x).mp hz

private theorem cycPow_intCast_inj (hp : 2 ≤ p) (hq : 1 ≤ q) {a b : ℤ}
    (h : (a : CycPow p q) = (b : CycPow p q)) : a = b := by
  have h0 : ((a - b : ℤ) : CycPow p q) = 0 := by rw [Int.cast_sub, h, sub_self]
  have hpoly : cycToPoly p q hp hq (Ideal.Quotient.mk _ (Polynomial.C (a - b))) = 0 := by
    change cycToPoly p q hp hq ((a - b : ℤ) : CycPow p q) = 0
    rw [h0, map_zero]
  rw [cycToPoly_mk] at hpoly
  have hlt : (Polynomial.C (a - b)).degree < (cycPowPoly p q).degree := by
    have hdeg : (cycPowPoly p q).natDegree = (p - 1) * q := natDegree_cycPowPoly p q hp hq
    have hpos : 0 < (cycPowPoly p q).natDegree := by
      rw [hdeg]
      exact Nat.mul_pos (by omega) hq
    have hne : cycPowPoly p q ≠ 0 := (monic_cycPowPoly p q hp hq).ne_zero
    rw [Polynomial.degree_eq_natDegree hne]
    exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hpos)
  rw [(Polynomial.modByMonic_eq_self_iff (monic_cycPowPoly p q hp hq)).mpr hlt] at hpoly
  exact sub_eq_zero.mp (Polynomial.C_eq_zero.mp hpoly)

end CycToPoly

/-! ### Congruence-class slicing and non-zerodivisor properties -/

/-- Extracts the `t`-th congruence slice modulo `d`: coefficients `F.coeff (k * d + t)`. -/
private noncomputable def polyModSlice (d t : ℕ) (F : Polynomial ℤ) : Polynomial ℤ :=
  ∑ k ∈ range (F.natDegree / d + 1), Polynomial.C (F.coeff (k * d + t)) * Polynomial.X ^ k

private theorem coeff_polyModSlice {d t : ℕ} (hd : 1 ≤ d) (F : Polynomial ℤ) (m : ℕ) :
    (polyModSlice d t F).coeff m = F.coeff (m * d + t) := by
  simp only [polyModSlice, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m < F.natDegree / d + 1
  · rw [sum_eq_single m]
    · simp
    · intro k _ hne
      rw [ite_eq_right (Ne.symm hne)]
    · intro hnot
      exact absurd (mem_range.mpr hm) hnot
  · rw [sum_eq_zero fun k hk => ite_eq_right (by
      have := mem_range.mp hk
      omega)]
    symm
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hdiv := Nat.div_add_mod F.natDegree d
    have hmod : F.natDegree % d < d := Nat.mod_lt F.natDegree (by omega)
    have hle : F.natDegree / d + 1 ≤ m := Nat.le_of_not_lt hm
    have hmul : (F.natDegree / d + 1) * d ≤ m * d := Nat.mul_le_mul_right d hle
    have hcomm : d * (F.natDegree / d) = F.natDegree / d * d := mul_comm _ _
    have hlt_md : F.natDegree < m * d := by nlinarith
    omega

private theorem mul_one_sub_X_eq_zero_of_natDegree_lt {p r : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r)
    {g k : Polynomial ℤ} (hg : g = 0 ∨ g.natDegree < (p - 1) * r)
    (heq : (1 - Polynomial.X) * g = cycPowPoly p r * k) : g = 0 := by
  rcases hg with rfl | hdeg
  · rfl
  · by_cases hk : k = 0
    · rw [hk, mul_zero] at heq
      have hne : (1 - Polynomial.X : Polynomial ℤ) ≠ 0 := by
        intro h0
        have := congr_arg (fun f : Polynomial ℤ => f.coeff 0) h0
        simp at this
      exact (mul_eq_zero.mp heq).resolve_left hne
    · by_cases hg0 : g = 0
      · exact hg0
      · have hmon : (cycPowPoly p r).Monic := monic_cycPowPoly p r hp hr
        have hdeg_phi : (cycPowPoly p r).natDegree = (p - 1) * r :=
          natDegree_cycPowPoly p r hp hr
        have hdeg_lhs : ((1 - Polynomial.X) * g).natDegree ≤ 1 + g.natDegree := by
          have h1x : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by
            refine (Polynomial.natDegree_sub_le_iff_left (by simp)).mpr ?_
            simp
          exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right h1x g.natDegree)
        have hdeg_rhs : (cycPowPoly p r * k).natDegree = (p - 1) * r + k.natDegree := by
          rw [hmon.natDegree_mul' hk, hdeg_phi]
        have heq_deg : ((1 - Polynomial.X) * g).natDegree = (p - 1) * r + k.natDegree := by
          rw [heq, hdeg_rhs]
        have hk0 : k.natDegree = 0 := by omega
        have hkC : k = Polynomial.C (k.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hk0
        have hev := congr_arg (Polynomial.eval 1) heq
        rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
          sub_self, zero_mul, Polynomial.eval_mul, eval_one_cycPowPoly, hkC, Polynomial.eval_C]
          at hev
        have hc0 : k.coeff 0 = 0 := by
          have hpne : (p : ℤ) ≠ 0 := by omega
          exact (mul_eq_zero.mp hev.symm).resolve_left hpne
        rw [hkC, hc0, map_zero] at hk
        exact absurd rfl hk

private theorem polyModSlice_mul_one_sub_X_pow {d t : ℕ} (hd : 1 ≤ d) (ht : t < d)
    (f : Polynomial ℤ) (m : ℕ) :
    ((1 - Polynomial.X) * polyModSlice d t f).coeff m =
      ((1 - Polynomial.X ^ d) * f).coeff (m * d + t) := by
  rw [sub_mul, one_mul, sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_sub,
    coeff_polyModSlice hd f m]
  cases m with
  | zero =>
    simp only [zero_mul, zero_add, Polynomial.coeff_X_mul_zero]
    rw [Polynomial.coeff_X_pow_mul', ite_eq_right (not_le.mpr ht)]
  | succ m =>
    rw [Polynomial.coeff_X_mul, coeff_polyModSlice hd f m, Polynomial.coeff_X_pow_mul']
    have hge : d ≤ (m + 1) * d + t := by nlinarith
    rw [ite_eq_left hge]
    congr 2
    have : (m + 1) * d = m * d + d := by ring
    omega

private theorem polyModSlice_mul_cycPowPoly {p d r t : ℕ} (hd : 1 ≤ d) (ht : t < d)
    (h : Polynomial ℤ) (m : ℕ) :
    (cycPowPoly p r * polyModSlice d t h).coeff m =
      (cycPowPoly p (d * r) * h).coeff (m * d + t) := by
  simp only [cycPowPoly, sum_mul, Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
  have hiff : j * r ≤ m ↔ j * (d * r) ≤ m * d + t := by
    constructor
    · intro hle
      have : j * (d * r) = (j * r) * d := by ring
      nlinarith
    · intro hle
      by_contra hlt
      push Not at hlt
      have : (m + 1) * d ≤ (j * r) * d := Nat.mul_le_mul_right d hlt
      have : j * (d * r) = (j * r) * d := by ring
      nlinarith
  by_cases hj : j * r ≤ m
  · rw [ite_eq_left hj, ite_eq_left (hiff.mp hj), coeff_polyModSlice hd h (m - j * r)]
    congr 1
    have hmul1 : j * (d * r) = j * r * d := by ring
    have hmul2 : j * r * d ≤ m * d := Nat.mul_le_mul_right d hj
    have hsub : (m - j * r) * d = m * d - j * r * d := Nat.sub_mul m (j * r) d
    omega
  · rw [ite_eq_right hj, ite_eq_right (mt hiff.mpr hj)]

private theorem mul_one_sub_X_pow_eq_zero_of_natDegree_lt {p d r : ℕ}
    (hp : 2 ≤ p) (hd : 1 ≤ d) (hr : 1 ≤ r)
    {f h : Polynomial ℤ} (hf : f = 0 ∨ f.natDegree < (p - 1) * (d * r))
    (heq : (1 - Polynomial.X ^ d) * f = cycPowPoly p (d * r) * h) : f = 0 := by
  rcases hf with rfl | hdeg
  · rfl
  · suffices hcoeff : ∀ N : ℕ, f.coeff N = 0 by
      ext N
      exact hcoeff N
    have hslice : ∀ t < d, ∀ m : ℕ, f.coeff (m * d + t) = 0 := by
      intro t ht
      have hrel :
          (1 - Polynomial.X) * polyModSlice d t f = cycPowPoly p r * polyModSlice d t h := by
        ext m
        rw [polyModSlice_mul_one_sub_X_pow hd ht f m, polyModSlice_mul_cycPowPoly hd ht h m, heq]
      have hsl_deg :
          polyModSlice d t f = 0 ∨ (polyModSlice d t f).natDegree < (p - 1) * r := by
        by_cases h0 : polyModSlice d t f = 0
        · exact Or.inl h0
        · refine Or.inr ?_
          by_contra hge
          push Not at hge
          have hnz : (polyModSlice d t f).coeff (polyModSlice d t f).natDegree ≠ 0 :=
            Polynomial.leadingCoeff_ne_zero.mpr h0
          rw [coeff_polyModSlice hd f (polyModSlice d t f).natDegree] at hnz
          have hgt : f.natDegree < (polyModSlice d t f).natDegree * d + t := by
            have : (p - 1) * (d * r) = ((p - 1) * r) * d := by ring
            nlinarith
          exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt hgt)
      have hzero := mul_one_sub_X_eq_zero_of_natDegree_lt hp hr hsl_deg hrel
      intro m
      rw [← coeff_polyModSlice hd f m, hzero, Polynomial.coeff_zero]
    intro N
    have hN : N / d * d + N % d = N := Nat.div_add_mod' N d
    rw [← hN]
    exact hslice (N % d) (Nat.mod_lt N (by omega)) (N / d)

private theorem one_sub_cycZeta_pow_mul_eq_zero {p d q : ℕ}
    (hp : 2 ≤ p) (hd : 1 ≤ d) (hq : 1 ≤ q) (hdq : d ∣ q) {x : CycPow p q}
    (hx : (1 - cycZeta p q ^ d) * x = 0) : x = 0 := by
  let r := q / d
  have hr : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hq hdq) hd
  have hqeq : q = d * r := (Nat.mul_div_cancel' hdq).symm
  let f := cycToPoly p q hp hq x
  have hmk : Ideal.Quotient.mk (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ))) f = x :=
    cycToPoly_mk_self p q hp hq x
  have hzero : Ideal.Quotient.mk (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ)))
      ((1 - Polynomial.X ^ d) * f) = 0 := by
    simpa only [map_mul, map_sub, map_one, map_pow, cycZeta, hmk] using hx
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  have hf_deg : f = 0 ∨ f.natDegree < (p - 1) * (d * r) := by
    rw [← hqeq]
    exact cycToPoly_natDegree_lt p q hp hq x
  have hh' : (1 - Polynomial.X ^ d) * f = cycPowPoly p (d * r) * h := by
    rwa [← hqeq]
  have hf0 := mul_one_sub_X_pow_eq_zero_of_natDegree_lt hp hd hr hf_deg hh'
  exact (cycToPoly_eq_zero_iff p q hp hq x).mp hf0

/-! ### Ramification `p = (1 - ζ)^φ * u` and divisibility lifting in `ℤ[ζ_p]` -/

section Ramification

variable {p e : ℕ} [hp : Fact p.Prime]

private theorem cycZeta_pow_sum_eq_zero {s : ℕ} (hs : s < e) :
    ∑ r ∈ range (p ^ (e - s)), cycZeta p (p ^ (e - 1)) ^ (p ^ s * r) = 0 := by
  have hexp : e - 1 - s + 1 = e - s := by omega
  have hsplit : p ^ (e - s) = p ^ (e - 1 - s) * p := by
    rw [← pow_succ, hexp]
  rw [hsplit]
  have hbij : ∑ r ∈ range (p ^ (e - 1 - s) * p), cycZeta p (p ^ (e - 1)) ^ (p ^ s * r) =
      (∑ r' ∈ range (p ^ (e - 1 - s)), cycZeta p (p ^ (e - 1)) ^ (p ^ s * r')) *
        ∑ j ∈ range p, cycZeta p (p ^ (e - 1)) ^ (j * p ^ (e - 1)) := by
    rw [sum_mul_sum, ← sum_product']
    symm
    refine sum_nbij' (fun x => x.fst + x.snd * p ^ (e - 1 - s))
      (fun r => (r % p ^ (e - 1 - s), r / p ^ (e - 1 - s))) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hx1 := mem_range.mp (mem_product.mp hx).left
      have hx2 := mem_range.mp (mem_product.mp hx).right
      rw [mem_range]
      have : (x.snd + 1) * p ^ (e - 1 - s) ≤ p * p ^ (e - 1 - s) :=
        Nat.mul_le_mul_right _ hx2
      nlinarith
    · intro r hr
      have hpos : 0 < p ^ (e - 1 - s) := pow_pos hp.out.pos _
      rw [mem_product, mem_range, mem_range]
      refine ⟨Nat.mod_lt r hpos, ?_⟩
      rw [Nat.div_lt_iff_lt_mul hpos, mul_comm]
      exact mem_range.mp hr
    · intro x hx
      have hx1 := mem_range.mp (mem_product.mp hx).left
      have hpos : 0 < p ^ (e - 1 - s) := pow_pos hp.out.pos _
      ext
      · simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx1]
      · simp [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hx1]
    · intro r _
      have := Nat.div_add_mod r (p ^ (e - 1 - s))
      linarith
    · intro x _
      rw [← pow_add]
      congr 1
      have hsum_exp : s + (e - 1 - s) = e - 1 := by omega
      have hpow : p ^ s * p ^ (e - 1 - s) = p ^ (e - 1) := by
        rw [← pow_add, hsum_exp]
      calc p ^ s * x.fst + x.snd * p ^ (e - 1)
          = p ^ s * x.fst + x.snd * (p ^ s * p ^ (e - 1 - s)) := by rw [hpow]
        _ = p ^ s * (x.fst + x.snd * p ^ (e - 1 - s)) := by ring
  rw [hbij, cycZeta_sum_eq_zero, mul_zero]

private theorem isUnit_geomSum_cycZeta {s c : ℕ} (hs : s < e) (hc : ¬ p ∣ c) :
    IsUnit (∑ t ∈ range c, cycZeta p (p ^ (e - 1)) ^ (p ^ s * t)) := by
  have hcpos : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · exact absurd (dvd_zero p) hc
    · exact h
  have hcop : Nat.Coprime c (p ^ (e - s)) :=
    (hp.out.coprime_iff_not_dvd.mpr hc).symm.pow_right (e - s)
  have hpe_gt : 1 < p ^ (e - s) := one_lt_pow₀ hp.out.one_lt (by omega)
  obtain ⟨b, -, hcb_mod⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hpe_gt
  let k := (c * b) / p ^ (e - s)
  have hcb_eq : c * b = k * p ^ (e - s) + 1 := by
    have hdiv := Nat.div_add_mod (c * b) (p ^ (e - s))
    dsimp only [k]
    rw [hcb_mod] at hdiv
    linarith [mul_comm ((c * b) / p ^ (e - s)) (p ^ (e - s))]
  refine isUnit_iff_exists_inv.mpr
    ⟨∑ u ∈ range b, cycZeta p (p ^ (e - 1)) ^ (p ^ s * (c * u)), ?_⟩
  rw [sum_mul_sum, ← sum_product']
  -- Combine the double sum into a single geometric progression of length `c * b`
  have hprod : ∑ x ∈ range c ×ˢ range b,
      cycZeta p (p ^ (e - 1)) ^ (p ^ s * x.fst) *
        cycZeta p (p ^ (e - 1)) ^ (p ^ s * (c * x.snd)) =
      ∑ m ∈ range (c * b), cycZeta p (p ^ (e - 1)) ^ (p ^ s * m) := by
    refine sum_nbij' (fun x => x.fst + c * x.snd) (fun m => (m % c, m / c)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hx1 := mem_range.mp (mem_product.mp hx).left
      have hx2 := mem_range.mp (mem_product.mp hx).right
      rw [mem_range]
      nlinarith
    · intro m hm
      rw [mem_product, mem_range, mem_range]
      refine ⟨Nat.mod_lt m (by omega), ?_⟩
      rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm]
      exact mem_range.mp hm
    · intro x hx
      have hx1 := mem_range.mp (mem_product.mp hx).left
      ext
      · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx1]
      · simp [Nat.add_mul_div_left _ _ (by omega : 0 < c), Nat.div_eq_of_lt hx1]
    · intro m _
      have := Nat.div_add_mod m c
      linarith
    · intro x _
      rw [← pow_add]
      congr 1
      ring
  rw [hprod, hcb_eq]
  have hsplit : ∑ m ∈ range (k * p ^ (e - s) + 1), cycZeta p (p ^ (e - 1)) ^ (p ^ s * m) =
      1 + ∑ m ∈ range (k * p ^ (e - s)), cycZeta p (p ^ (e - 1)) ^ (p ^ s * (m + 1)) := by
    rw [sum_range_succ']
    simp [add_comm]
  rw [hsplit]
  -- Group the remaining `k * p^(e-s)` terms into `k` full vanishing cyclotomic periods
  have hzero : ∑ m ∈ range (k * p ^ (e - s)),
      cycZeta p (p ^ (e - 1)) ^ (p ^ s * (m + 1)) = 0 := by
    have hfact : ∑ m ∈ range (k * p ^ (e - s)),
        cycZeta p (p ^ (e - 1)) ^ (p ^ s * (m + 1)) =
        (∑ q' ∈ range k, cycZeta p (p ^ (e - 1)) ^ (p ^ s * (1 + q' * p ^ (e - s)))) *
          ∑ r ∈ range (p ^ (e - s)), cycZeta p (p ^ (e - 1)) ^ (p ^ s * r) := by
      rw [sum_mul_sum, ← sum_product']
      symm
      refine sum_nbij' (fun x => x.fst * p ^ (e - s) + x.snd)
        (fun m => (m / p ^ (e - s), m % p ^ (e - s))) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        have hx1 := mem_range.mp (mem_product.mp hx).left
        have hx2 := mem_range.mp (mem_product.mp hx).right
        rw [mem_range]
        nlinarith
      · intro m hm
        have hpos : 0 < p ^ (e - s) := pow_pos hp.out.pos _
        rw [mem_product, mem_range, mem_range]
        refine ⟨?_, Nat.mod_lt m hpos⟩
        rw [Nat.div_lt_iff_lt_mul hpos]
        exact mem_range.mp hm
      · intro x hx
        have hx2 := mem_range.mp (mem_product.mp hx).right
        have hpos : 0 < p ^ (e - s) := pow_pos hp.out.pos _
        ext
        · rw [mul_comm x.fst (p ^ (e - s)), Nat.mul_add_div hpos, Nat.div_eq_of_lt hx2, add_zero]
        · rw [mul_comm x.fst (p ^ (e - s)), Nat.mul_add_mod, Nat.mod_eq_of_lt hx2]
      · intro m _
        have := Nat.div_add_mod m (p ^ (e - s))
        linarith
      · intro x _
        rw [← pow_add]
        congr 1
        ring
    rw [hfact, cycZeta_pow_sum_eq_zero hs, mul_zero]
  rw [hzero, add_zero]

private theorem cycZeta_pow_sub_mul_eq_zero {a b : ℕ}
    (he : 1 ≤ e) (hab : b < a) (ha : a < p ^ e) {x : CycPow p (p ^ (e - 1))}
    (hx : (cycZeta p (p ^ (e - 1)) ^ a - cycZeta p (p ^ (e - 1)) ^ b) * x = 0) :
    x = 0 := by
  let q := p ^ (e - 1)
  let ζ := cycZeta p q
  have hpe : p * q = p ^ e := mul_pow_sub_one (by omega) p
  have hpe_pos : 1 ≤ p ^ e := pow_pos hp.out.pos e
  have hζ_unit : IsUnit (ζ ^ b) := by
    have h1 : ζ ^ (p ^ e) = 1 := by
      rw [← hpe]
      exact cycZeta_pow_mul_eq_one p q
    exact (isUnit_iff_exists_inv.mpr ⟨ζ ^ (p ^ e - 1), by
      rw [← pow_succ', Nat.sub_add_cancel hpe_pos, h1]⟩).pow b
  have hdiff_pos : 0 < a - b := Nat.sub_pos_of_lt hab
  have hdiff_lt : a - b < p ^ e := by omega
  let s := multiplicity p (a - b)
  have hs_lt : s < e := by
    by_contra hge
    push Not at hge
    have hdvd : p ^ e ∣ a - b :=
      (pow_dvd_pow p hge).trans (pow_multiplicity_dvd p (a - b))
    exact absurd (Nat.le_of_dvd hdiff_pos hdvd) (not_le.mpr hdiff_lt)
  let c := (a - b) / p ^ s
  have hc_mul : p ^ s * c = a - b := Nat.mul_div_cancel' (pow_multiplicity_dvd p (a - b))
  have hc_ndvd : ¬ p ∣ c := by
    intro hdvd
    have hsucc : p ^ (s + 1) ∣ a - b := by
      rcases hdvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      calc a - b = p ^ s * c := hc_mul.symm
        _ = p ^ s * (p * t) := by rw [ht]
        _ = p ^ (s + 1) * t := by rw [pow_succ, mul_assoc]
    have hle := (Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one (by omega)).mp hsucc
    omega
  -- Factor `ζ ^ a - ζ ^ b = -(ζ ^ b * (1 - ζ ^ (p ^ s)) * ∑_{t < c} ζ ^ (p ^ s * t))`
  have hfact : ζ ^ a - ζ ^ b =
      -(ζ ^ b * ((1 - ζ ^ (p ^ s)) * ∑ t ∈ range c, ζ ^ (p ^ s * t))) := by
    have hgeom : (1 - ζ ^ (p ^ s)) * ∑ t ∈ range c, (ζ ^ (p ^ s)) ^ t =
        1 - (ζ ^ (p ^ s)) ^ c := by
      have h1 := mul_geom_sum (ζ ^ (p ^ s)) c
      calc (1 - ζ ^ (p ^ s)) * ∑ t ∈ range c, (ζ ^ (p ^ s)) ^ t
          = -((ζ ^ (p ^ s) - 1) * ∑ t ∈ range c, (ζ ^ (p ^ s)) ^ t) := by ring
        _ = -((ζ ^ (p ^ s)) ^ c - 1) := by rw [h1]
        _ = 1 - (ζ ^ (p ^ s)) ^ c := by ring
    have hgeom' : (1 - ζ ^ (p ^ s)) * ∑ t ∈ range c, ζ ^ (p ^ s * t) =
        1 - ζ ^ (a - b) := by
      simpa only [← pow_mul, hc_mul] using hgeom
    calc ζ ^ a - ζ ^ b
        = -(ζ ^ b * (1 - ζ ^ (a - b))) := by
            rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hab)]
            ring
      _ = -(ζ ^ b * ((1 - ζ ^ (p ^ s)) * ∑ t ∈ range c, ζ ^ (p ^ s * t))) := by rw [hgeom']
  have hx' : -(ζ ^ b * ((1 - ζ ^ (p ^ s)) * ∑ t ∈ range c, ζ ^ (p ^ s * t)) * x) = 0 := by
    rw [hfact] at hx
    calc -(ζ ^ b * ((1 - ζ ^ (p ^ s)) * ∑ t ∈ range c, ζ ^ (p ^ s * t)) * x)
        = (-(ζ ^ b * ((1 - ζ ^ (p ^ s)) * ∑ t ∈ range c, ζ ^ (p ^ s * t)))) * x := by ring
      _ = 0 := hx
  rw [neg_eq_zero, mul_assoc] at hx'
  have hx1 : ((1 - ζ ^ (p ^ s)) * ∑ t ∈ range c, ζ ^ (p ^ s * t)) * x = 0 :=
    hζ_unit.mul_right_eq_zero.mp hx'
  have hsum_unit : IsUnit (∑ t ∈ range c, ζ ^ (p ^ s * t)) :=
    isUnit_geomSum_cycZeta hs_lt hc_ndvd
  have hx2 : (1 - ζ ^ (p ^ s)) * ((∑ t ∈ range c, ζ ^ (p ^ s * t)) * x) = 0 := by
    rwa [← mul_assoc]
  have hq_dvd : p ^ s ∣ q := pow_dvd_pow p (by omega)
  have hx3 : (∑ t ∈ range c, ζ ^ (p ^ s * t)) * x = 0 :=
    one_sub_cycZeta_pow_mul_eq_zero hp.out.two_le (pow_pos hp.out.pos s)
      (pow_pos hp.out.pos (e - 1)) hq_dvd hx2
  exact hsum_unit.mul_right_eq_zero.mp hx3

private theorem cycPowPoly_isRoot_cycZeta_pow {a : ℕ} (handvd : ¬ p ∣ a) :
    Polynomial.IsRoot
      ((cycPowPoly p (p ^ (e - 1))).map (Int.castRingHom (CycPow p (p ^ (e - 1)))))
      (cycZeta p (p ^ (e - 1)) ^ a) := by
  let q := p ^ (e - 1)
  let ζ := cycZeta p q
  rw [Polynomial.IsRoot, Polynomial.eval_map]
  change Polynomial.eval₂RingHom (Int.castRingHom (CycPow p q)) (ζ ^ a)
    (∑ j ∈ range p, Polynomial.X ^ (j * q)) = 0
  rw [map_sum]
  have hpow : ∀ j ∈ range p,
      Polynomial.eval₂RingHom (Int.castRingHom (CycPow p q)) (ζ ^ a)
        (Polynomial.X ^ (j * q)) = ζ ^ ((a * j % p) * q) := by
    intro j _
    rw [map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, ← pow_mul]
    have hdiv := Nat.div_add_mod (a * j) p
    have hmul : a * (j * q) = (p * q) * (a * j / p) + (a * j % p) * q := by
      calc a * (j * q) = (a * j) * q := by ring
        _ = (p * (a * j / p) + a * j % p) * q := by rw [hdiv]
        _ = (p * q) * (a * j / p) + (a * j % p) * q := by ring
    rw [hmul, pow_add, pow_mul, cycZeta_pow_mul_eq_one, one_pow, one_mul]
  rw [sum_congr rfl hpow]
  have hcop : Nat.Coprime a p := (hp.out.coprime_iff_not_dvd.mpr handvd).symm
  obtain ⟨b, -, hab⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.out.one_lt
  have hbij : ∑ j ∈ range p, ζ ^ ((a * j % p) * q) = ∑ j ∈ range p, ζ ^ (j * q) := by
    refine sum_nbij' (fun j => a * j % p) (fun k => b * k % p) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j _
      exact mem_range.mpr (Nat.mod_lt _ hp.out.pos)
    · intro k _
      exact mem_range.mpr (Nat.mod_lt _ hp.out.pos)
    · intro j hj
      have h1 : b * (a * j % p) % p = (a * b % p) * j % p := by
        calc b * (a * j % p) % p = b * (a * j) % p := Nat.mul_mod_mod b (a * j) p
          _ = a * b * j % p := by ring_nf
          _ = (a * b % p) * j % p := (Nat.mod_mul_mod (a * b) j p).symm
      rw [h1, hab, one_mul, Nat.mod_eq_of_lt (mem_range.mp hj)]
    · intro k hk
      have h1 : a * (b * k % p) % p = (a * b % p) * k % p := by
        calc a * (b * k % p) % p = a * (b * k) % p := Nat.mul_mod_mod a (b * k) p
          _ = a * b * k % p := by ring_nf
          _ = (a * b % p) * k % p := (Nat.mod_mul_mod (a * b) k p).symm
      rw [h1, hab, one_mul, Nat.mod_eq_of_lt (mem_range.mp hk)]
  rw [hbij]
  exact cycZeta_sum_eq_zero p q

private theorem prod_X_sub_cycZeta_pow_dvd_cycPowPoly (he : 1 ≤ e)
    (T : Finset ℕ) (hT : T ⊆ (range (p ^ e)).filter (fun a => ¬ p ∣ a)) :
    (∏ a ∈ T, (Polynomial.X - Polynomial.C (cycZeta p (p ^ (e - 1)) ^ a))) ∣
      (cycPowPoly p (p ^ (e - 1))).map (Int.castRingHom (CycPow p (p ^ (e - 1)))) := by
  let q := p ^ (e - 1)
  let ζ := cycZeta p q
  let S := (range (p ^ e)).filter (fun a => ¬ p ∣ a)
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hTsub : T ⊆ S := (subset_insert a T).trans hT
    obtain ⟨Q, hQ⟩ := ih hTsub
    have haS : a ∈ S := hT (mem_insert_self a T)
    have h0 : Polynomial.eval (ζ ^ a)
        ((∏ b ∈ T, (Polynomial.X - Polynomial.C (ζ ^ b))) * Q) = 0 := by
      rw [← hQ]
      exact cycPowPoly_isRoot_cycZeta_pow (mem_filter.mp haS).right
    have hev_prod : Polynomial.eval (ζ ^ a) (∏ b ∈ T, (Polynomial.X - Polynomial.C (ζ ^ b))) =
        ∏ b ∈ T, Polynomial.eval (ζ ^ a) (Polynomial.X - Polynomial.C (ζ ^ b)) :=
      map_prod (Polynomial.evalRingHom (ζ ^ a)) _ T
    rw [Polynomial.eval_mul, hev_prod] at h0
    -- Cancel each nonzero difference `ζ ^ a - ζ ^ b` (`b ∈ T`) one factor at a time
    have hkill : ∀ U ⊆ T,
        (∏ b ∈ U, Polynomial.eval (ζ ^ a) (Polynomial.X - Polynomial.C (ζ ^ b))) *
          Polynomial.eval (ζ ^ a) Q = 0 → Polynomial.eval (ζ ^ a) Q = 0 := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        intro _ h
        simpa using h
      | insert b U hb ihU =>
        intro hUsub hmul
        rw [prod_insert hb, mul_assoc] at hmul
        have hba : b ≠ a := fun h => ha (h ▸ hUsub (mem_insert_self b U))
        have hbS : b ∈ S := hTsub (hUsub (mem_insert_self b U))
        have hlt_a : a < p ^ e := mem_range.mp (mem_filter.mp haS).left
        have hlt_b : b < p ^ e := mem_range.mp (mem_filter.mp hbS).left
        have hev_sub : Polynomial.eval (ζ ^ a) (Polynomial.X - Polynomial.C (ζ ^ b)) =
            ζ ^ a - ζ ^ b := by simp
        rw [hev_sub] at hmul
        have hrest : (∏ c ∈ U, Polynomial.eval (ζ ^ a) (Polynomial.X - Polynomial.C (ζ ^ c))) *
            Polynomial.eval (ζ ^ a) Q = 0 := by
          rcases lt_or_gt_of_ne hba with hlt | hgt
          · exact cycZeta_pow_sub_mul_eq_zero he hlt hlt_a hmul
          · let rest :=
              (∏ c ∈ U, Polynomial.eval (ζ ^ a) (Polynomial.X - Polynomial.C (ζ ^ c))) *
                Polynomial.eval (ζ ^ a) Q
            have hmul' : (ζ ^ b - ζ ^ a) * rest = 0 := by
              calc (ζ ^ b - ζ ^ a) * rest = -((ζ ^ a - ζ ^ b) * rest) := by ring
                _ = -0 := by rw [hmul]
                _ = 0 := neg_zero
            exact cycZeta_pow_sub_mul_eq_zero he hgt hlt_b hmul'
        exact ihU ((subset_insert b U).trans hUsub) hrest
    obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.mpr (hkill T Subset.rfl h0)
    refine ⟨Q', ?_⟩
    rw [hQ, hQ', prod_insert ha]
    ring

private theorem card_filter_not_dvd_prime_pow (he : 1 ≤ e) :
    ((range (p ^ e)).filter (fun a => ¬ p ∣ a)).card = (p - 1) * p ^ (e - 1) := by
  let q := p ^ (e - 1)
  have hpe : p * q = p ^ e := mul_pow_sub_one (by omega) p
  have hpart : (range (p ^ e)).filter (fun a => p ∣ a) = (range q).image (fun k => p * k) := by
    ext a
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hlt, ⟨k, rfl⟩⟩
      refine ⟨k, ?_, rfl⟩
      rw [← hpe] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, ⟨k, rfl⟩⟩
      rw [← hpe]
      exact Nat.mul_lt_mul_of_pos_left hk hp.out.pos
  have hcompl :
      ((range (p ^ e)).filter (fun a => p ∣ a)).card +
        ((range (p ^ e)).filter (fun a => ¬ p ∣ a)).card = p ^ e := by
    have := card_filter_add_card_filter_not (s := range (p ^ e)) (p := fun a => p ∣ a)
    rwa [card_range] at this
  have hdiv_card : ((range (p ^ e)).filter (fun a => p ∣ a)).card = q := by
    rw [hpart, card_image_of_injective _ (mul_right_injective₀ hp.out.ne_zero), card_range]
  have hmul : (p - 1) * q + q = p ^ e := by
    calc (p - 1) * q + q = (p - 1 + 1) * q := by ring
      _ = p * q := by rw [Nat.sub_add_cancel hp.out.one_le]
      _ = p ^ e := hpe
  dsimp only [q] at hdiv_card hmul
  omega

/-- **Ramification of `p` in `CycPow p (p ^ (e - 1))`:** `(p : CycPow p (p ^ (e - 1)))` factors as
`(1 - ζ) ^ ((p - 1) * p ^ (e - 1)) * u` for a unit `u`. -/
theorem prime_eq_one_sub_cycZeta_pow_mul_unit (he : 1 ≤ e) :
    ∃ u : CycPow p (p ^ (e - 1)), IsUnit u ∧
      (p : CycPow p (p ^ (e - 1))) =
        (1 - cycZeta p (p ^ (e - 1))) ^ ((p - 1) * p ^ (e - 1)) * u := by
  let q := p ^ (e - 1)
  let φ := (p - 1) * q
  let ζ := cycZeta p q
  let S := (range (p ^ e)).filter (fun a => ¬ p ∣ a)
  have hqpos : 1 ≤ q := pow_pos hp.out.pos _
  have : Nontrivial (CycPow p q) := ⟨⟨0, 1, fun h => by
    have h0 : ((0 : ℤ) : CycPow p q) = ((1 : ℤ) : CycPow p q) := by simpa using h
    have := cycPow_intCast_inj p q hp.out.two_le hqpos h0
    norm_num at this⟩⟩
  have hS_card : S.card = φ := card_filter_not_dvd_prime_pow he
  have hmon_lhs : (∏ a ∈ S, (Polynomial.X - Polynomial.C (ζ ^ a))).Monic :=
    Polynomial.monic_prod_of_monic S _ fun a _ => Polynomial.monic_X_sub_C (ζ ^ a)
  have hmon_rhs : ((cycPowPoly p q).map (Int.castRingHom (CycPow p q))).Monic :=
    (monic_cycPowPoly p q hp.out.two_le hqpos).map _
  have hdeg_prod : ∀ T : Finset ℕ,
      (∏ a ∈ T, (Polynomial.X - Polynomial.C (ζ ^ a))).natDegree = T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      have hmonT : (∏ b ∈ T, (Polynomial.X - Polynomial.C (ζ ^ b))).Monic :=
        Polynomial.monic_prod_of_monic T _ fun b _ => Polynomial.monic_X_sub_C (ζ ^ b)
      rw [prod_insert ha, (Polynomial.monic_X_sub_C (ζ ^ a)).natDegree_mul' hmonT.ne_zero,
        Polynomial.natDegree_X_sub_C, ih, card_insert_of_notMem ha]
      omega
  have hdeg_lhs : (∏ a ∈ S, (Polynomial.X - Polynomial.C (ζ ^ a))).natDegree = φ := by
    rw [hdeg_prod S, hS_card]
  have hdeg_rhs : ((cycPowPoly p q).map (Int.castRingHom (CycPow p q))).natDegree = φ := by
    rw [(monic_cycPowPoly p q hp.out.two_le hqpos).natDegree_map,
      natDegree_cycPowPoly p q hp.out.two_le hqpos]
  -- Equal monic polynomials of matching degree with divisibility agree identically
  have hpoly_eq : (cycPowPoly p q).map (Int.castRingHom (CycPow p q)) =
      ∏ a ∈ S, (Polynomial.X - Polynomial.C (ζ ^ a)) :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon_lhs hmon_rhs
      (prod_X_sub_cycZeta_pow_dvd_cycPowPoly he S Subset.rfl) (by rw [hdeg_lhs, hdeg_rhs])
  -- Evaluate both sides at `1`
  have hev := congr_arg (Polynomial.eval 1) hpoly_eq
  have hev_lhs : Polynomial.eval 1 ((cycPowPoly p q).map (Int.castRingHom (CycPow p q))) =
      (p : CycPow p q) := by
    change Polynomial.evalRingHom (1 : CycPow p q)
      ((∑ j ∈ range p, Polynomial.X ^ (j * q)).map (Int.castRingHom (CycPow p q))) = _
    rw [Polynomial.map_sum, map_sum]
    simp [Polynomial.map_pow]
  have hev_rhs : Polynomial.eval 1 (∏ a ∈ S, (Polynomial.X - Polynomial.C (ζ ^ a))) =
      ∏ a ∈ S, Polynomial.eval 1 (Polynomial.X - Polynomial.C (ζ ^ a)) :=
    map_prod (Polynomial.evalRingHom (1 : CycPow p q)) _ S
  rw [hev_lhs, hev_rhs] at hev
  have hprod_fact : ∏ a ∈ S, Polynomial.eval 1 (Polynomial.X - Polynomial.C (ζ ^ a)) =
      (1 - ζ) ^ φ * ∏ a ∈ S, ∑ t ∈ range a, ζ ^ t := by
    have hterm : ∀ a ∈ S,
        Polynomial.eval 1 (Polynomial.X - Polynomial.C (ζ ^ a)) =
          (1 - ζ) * ∑ t ∈ range a, ζ ^ t := by
      intro a _
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have h1 := mul_geom_sum ζ a
      calc 1 - ζ ^ a = -(ζ ^ a - 1) := by ring
        _ = -((ζ - 1) * ∑ t ∈ range a, ζ ^ t) := by rw [← h1]
        _ = (1 - ζ) * ∑ t ∈ range a, ζ ^ t := by ring
    rw [prod_congr rfl hterm, prod_mul_distrib, prod_const, hS_card]
  rw [hprod_fact] at hev
  refine ⟨∏ a ∈ S, ∑ t ∈ range a, ζ ^ t, ?_, hev⟩
  refine IsUnit.prod_iff.mpr fun a ha => ?_
  have handvd : ¬ p ∣ a := (mem_filter.mp ha).right
  simpa only [pow_zero, one_mul] using isUnit_geomSum_cycZeta (e := e) (s := 0) (by omega) handvd

end Ramification

private theorem prime_dvd_of_one_sub_cycZeta_dvd_intCast {p : ℕ} {m : ℤ}
    (hdvd : (1 - cycZeta p 1) ∣ (m : CycPow p 1)) : (p : ℤ) ∣ m := by
  rcases hdvd with ⟨y, hy⟩
  refine Quotient.inductionOn y (fun g hg => ?_) hy
  change Ideal.Quotient.mk (Ideal.span ({cycPowPoly p 1} : Set (Polynomial ℤ))) (Polynomial.C m) =
    Ideal.Quotient.mk _ ((1 - Polynomial.X) * g) at hg
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hg
  rcases hg with ⟨h, hh⟩
  have hev := congr_arg (Polynomial.eval 1) hh
  rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, sub_self, zero_mul, sub_zero, Polynomial.eval_mul,
    eval_one_cycPowPoly] at hev
  exact ⟨h.eval 1, hev⟩

section DivisibilityLift

variable {p : ℕ} [hp : Fact p.Prime]

/-- Specializes `prime_eq_one_sub_cycZeta_pow_mul_unit` to `e = 1`: `p = (1 - ζ_p) ^ (p - 1) * u`.
-/
theorem prime_eq_one_sub_cycZeta_one_mul_unit :
    ∃ u : CycPow p 1, IsUnit u ∧
      (p : CycPow p 1) = (1 - cycZeta p 1) ^ (p - 1) * u := by
  have h := prime_eq_one_sub_cycZeta_pow_mul_unit (p := p) (e := 1) le_rfl
  have hq1 : p ^ (1 - 1) = 1 := by simp
  rw [hq1, mul_one] at h
  exact h

/-- Cancels `(1 - cycZeta p 1) ^ t` from an equality in `CycPow p 1`. -/
theorem one_sub_cycZeta_pow_cancel (t : ℕ) {x y : CycPow p 1}
    (h : (1 - cycZeta p 1) ^ t * x = (1 - cycZeta p 1) ^ t * y) : x = y := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [pow_succ', mul_assoc, mul_assoc] at h
    have hsub : (1 - cycZeta p 1) *
        ((1 - cycZeta p 1) ^ t * x - (1 - cycZeta p 1) ^ t * y) = 0 := by
      rw [mul_sub, h, sub_self]
    have hstep := one_sub_cycZeta_pow_mul_eq_zero (p := p) (d := 1) (q := 1)
      hp.out.two_le le_rfl le_rfl dvd_rfl (by simpa only [pow_one] using hsub)
    exact ih (sub_eq_zero.mp hstep)

/-- **Divisibility lifting from `ℤ[ζ_p]` to `ℤ`:** if `(1 - ζ_p) ^ k` divides `m` in `CycPow p 1`,
then `(p : ℤ) ^ ⌈k / (p - 1)⌉` divides `m` in `ℤ`. -/
theorem prime_pow_dvd_of_one_sub_cycZeta_pow_dvd_intCast
    (k : ℕ) (m : ℤ) (hdvd : (1 - cycZeta p 1) ^ k ∣ (m : CycPow p 1)) :
    (p : ℤ) ^ ((k + p - 2) / (p - 1)) ∣ m := by
  induction k using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    have hp2 : 2 ≤ p := hp.out.two_le
    by_cases hk0 : k = 0
    · subst hk0
      have hexp : (0 + p - 2) / (p - 1) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hexp, pow_zero]
      exact one_dvd m
    · have hk1 : 1 ≤ k := by omega
      have h1 : (1 - cycZeta p 1) ∣ (m : CycPow p 1) := by
        simpa only [pow_one] using (pow_dvd_pow (1 - cycZeta p 1) hk1).trans hdvd
      obtain ⟨m', rfl⟩ := prime_dvd_of_one_sub_cycZeta_dvd_intCast h1
      by_cases hkp : k < p
      · have hexp : (k + p - 2) / (p - 1) = 1 := by
          have : k + p - 2 = (p - 1) * 1 + (k - 1) := by omega
          rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
        rw [hexp, pow_one]
        exact dvd_mul_right _ _
      · -- Peel off `(1 - ζ_p) ^ (p - 1)` against `p = (1 - ζ_p) ^ (p - 1) * u` and recurse
        obtain ⟨u, hu, hpu⟩ := prime_eq_one_sub_cycZeta_one_mul_unit (p := p)
        rcases hdvd with ⟨z, hz⟩
        have hcast : (((p : ℤ) * m' : ℤ) : CycPow p 1) =
            (1 - cycZeta p 1) ^ (p - 1) * (u * (m' : CycPow p 1)) := by
          rw [Int.cast_mul, Int.cast_natCast, hpu, mul_assoc]
        have hkpow : (1 - cycZeta p 1) ^ k =
            (1 - cycZeta p 1) ^ (p - 1) * (1 - cycZeta p 1) ^ (k - (p - 1)) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hcast, hkpow, mul_assoc] at hz
        have hcancel := one_sub_cycZeta_pow_cancel (p - 1) hz
        obtain ⟨uinv, huinv⟩ := hu.exists_left_inv
        have hdvd' : (1 - cycZeta p 1) ^ (k - (p - 1)) ∣ (m' : CycPow p 1) := by
          refine ⟨uinv * z, ?_⟩
          calc (m' : CycPow p 1) = uinv * (u * (m' : CycPow p 1)) := by
                rw [← mul_assoc, huinv, one_mul]
            _ = uinv * ((1 - cycZeta p 1) ^ (k - (p - 1)) * z) := by rw [hcancel]
            _ = (1 - cycZeta p 1) ^ (k - (p - 1)) * (uinv * z) := by ring
        have hih := ih (k - (p - 1)) (by omega) m' hdvd'
        have hexp : (k + p - 2) / (p - 1) = (k - (p - 1) + p - 2) / (p - 1) + 1 := by
          have : k + p - 2 = (k - (p - 1) + p - 2) + (p - 1) := by omega
          rw [this, Nat.add_div_right _ (by omega)]
        rw [hexp, pow_succ']
        exact mul_dvd_mul_left (p : ℤ) hih

end DivisibilityLift

end Cslib.NumberTheory.BooleanAxKatz
