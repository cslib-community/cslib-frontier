/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Ring

/-!
# Radial Bernstein–Fourier Polynomial Identities on the Boolean Cube

This module develops the radial Fourier-to-Bernstein conversion for permutation-invariant functions
`f : BitString n → ℝ`:

* `prefixBitString n k`: canonical weight-`k` representative (`true` on the first `k` coordinates);
* `card_bitString_hammingDist_zero`: weight-slice cardinality via
  `Cslib.BitString.card_filter_weight_eq`;
* `radialFourierCoeff f j := ∑_{|S| = j} f̂(S)` and its `ℓ₁` bound
  `sum_abs_radialFourierCoeff_le`;
* `eval_radialFourierPoly` and `sum_radialFourierCoeff_mul_pow_eq_bernstein`: exact identity
  `∑_j (∑_{|S| = j} f̂(S)) w^j = ∑_{k ≤ n} C(n, k) f(prefixBitString n k)`
  `((1 - w) / 2)^k ((1 + w) / 2)^{n - k}`;
* `dvd_bernstein_add_one`: `(X + 1)^m` divisibility of the shifted Bernstein polynomial whenever
  `f` takes value `-1` on weights `≥ t₂`.

## Main definitions

* `Cslib.Communication.prefixBitString`: indicator bitstring of weight `k`.
* `Cslib.Communication.radialFourierCoeff`: degree-`j` radial Fourier coefficient
  `∑_{|S| = j} f̂(S)`.

## Main results

* `Cslib.Communication.chi_real_cast`: real-to-complex cast of Fourier characters `chi`.
* `Cslib.Communication.hammingDist_prefixBitString_zero`: Hamming weight of `prefixBitString`.
* `Cslib.Communication.card_bitString_hammingDist_zero`: number of `n`-bit strings at Hamming
  distance `k` from `0`.
* `Cslib.Communication.sum_abs_radialFourierCoeff_le`: radial `ℓ₁` norm bounded by Fourier `ℓ₁`
  norm.
* `Cslib.Communication.eval_radialFourierPoly` and
  `Cslib.Communication.sum_radialFourierCoeff_mul_pow_eq_bernstein`: complex and real radial
  Bernstein–Fourier identities.
* `Cslib.Communication.dvd_bernstein_add_one`: `(X + 1)^m` divisibility of shifted Bernstein sums.

## References

* [K. Hosseini, *Complex-Analytic Lower Bounds for Completions of Gap
  Hamming*][Hosseini2026GapHamming], ECCC TR26-344 (Nov. 2026)
-/

public section

namespace Cslib.Communication

open Finset BitString
open scoped BigOperators

/-- Casting a real Fourier character `chi ℝ S x` to `ℂ` yields `chi ℂ S x`. -/
theorem chi_real_cast {n : ℕ} (S : Finset (Fin n)) (x : BitString n) :
    ((chi ℝ S x : ℝ) : ℂ) = chi ℂ S x := by
  simp only [chi, Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]

/-- Indicator bitstring of weight `k ≤ n`: `true` on the first `k` coordinates. -/
def prefixBitString (n k : ℕ) : BitString n :=
  fun i => decide (i.val < k)

/-- The Hamming distance from `prefixBitString n k` to `0` equals `k` for `k ≤ n`. -/
theorem hammingDist_prefixBitString_zero {n k : ℕ} (hk : k ≤ n) :
    hammingDist (prefixBitString n k) 0 = k := by
  simp only [hammingDist, prefixBitString, Pi.zero_apply, Bool.zero_eq_false, ne_eq,
    decide_eq_false_iff_not, not_not]
  have hbij : (univ.filter fun i : Fin n => i.val < k).card = (range k).card :=
    Finset.card_bij (fun i _ => i.val)
      (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun a ha => ⟨⟨a, (mem_range.mp ha).trans_le hk⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp ha⟩, rfl⟩)
  rw [hbij, card_range]

/-- Number of `n`-bit strings at Hamming distance `k` from `0`. -/
theorem card_bitString_hammingDist_zero {n k : ℕ} :
    (univ.filter fun x : BitString n => hammingDist x 0 = k).card = n.choose k := by
  simpa only [hammingDist_zero_right, ← weight_eq_hammingNorm, Fintype.card_fin] using
    card_filter_weight_eq (ι := Fin n) k

/-- Exact Bernstein–Fourier identity for a permutation-invariant function `f : BitString n → ℝ`:
`∑_S f̂(S) w^|S| = ∑_{k ≤ n} C(n, k) g(k) ((1 - w) / 2)^k ((1 + w) / 2)^{n - k}`. -/
private theorem sum_fourierCoeff_pow_eq_bernstein {n : ℕ} (f : BitString n → ℝ)
    (hf_sym : ∀ x y : BitString n, hammingDist x 0 = hammingDist y 0 → f x = f y)
    (w : ℂ) :
    ∑ S : Finset (Fin n), (fourierCoeff f S : ℂ) * w ^ S.card =
      ∑ k ∈ range (n + 1),
        ((n.choose k : ℂ) * (f (prefixBitString n k) : ℂ)) *
          ((1 - w) / 2) ^ k * ((1 + w) / 2) ^ (n - k) := by
  -- Expand `∑_S f̂(S) w^|S|` by swapping sums over `S` and `x`.
  have hstep1 :
      ∑ S : Finset (Fin n), (fourierCoeff f S : ℂ) * w ^ S.card =
      ∑ x : BitString n, (f x : ℂ) *
        ∏ i : Fin n, ((1 + (-1 : ℂ) ^ (x i).toNat * w) / 2) := by
    have hcoeff : ∀ S : Finset (Fin n),
        (fourierCoeff f S : ℂ) = (2 ^ n : ℂ)⁻¹ * ∑ x : BitString n, (f x : ℂ) * chi ℂ S x :=
      fun S => by
        rw [fourierCoeff_eq_sum, Fintype.card_fin, div_eq_inv_mul]
        push_cast
        simp_rw [chi_real_cast]
    simp_rw [hcoeff]
    have hprod_id : ∀ x : BitString n,
        ∏ i : Fin n, ((1 + (-1 : ℂ) ^ (x i).toNat * w) / 2) =
          (2 ^ n : ℂ)⁻¹ * ∑ S : Finset (Fin n), chi ℂ S x * w ^ S.card := fun x => by
      rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_eq_inv_mul]
      congr 1
      have hcomm : ∏ i : Fin n, (1 + (-1 : ℂ) ^ (x i).toNat * w) =
          ∏ i : Fin n, ((-1 : ℂ) ^ (x i).toNat * w + 1) :=
        prod_congr rfl fun i _ => add_comm _ _
      rw [hcomm, prod_add]
      refine sum_congr rfl fun S _ => ?_
      simp only [prod_const_one, mul_one, prod_mul_distrib, prod_const, chi]
    simp_rw [hprod_id]
    sum_ring
  rw [hstep1]
  -- Group `x : BitString n` by its Hamming weight `k = hammingDist x 0 ∈ range (n + 1)`.
  have hmaps : ∀ x ∈ (univ : Finset (BitString n)), hammingDist x 0 ∈ range (n + 1) := fun x _ =>
    mem_range.mpr (Nat.lt_succ_of_le (by
      have := hammingDist_le_card_fintype (x := x) (y := (0 : BitString n))
      simpa only [Fintype.card_fin] using this))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hterm : ∀ x ∈ univ.filter (fun x : BitString n => hammingDist x 0 = k),
      (f x : ℂ) * ∏ i : Fin n, ((1 + (-1 : ℂ) ^ (x i).toNat * w) / 2) =
        (f (prefixBitString n k) : ℂ) * ((1 - w) / 2) ^ k * ((1 + w) / 2) ^ (n - k) := by
    intro x hx
    have hkx : hammingDist x 0 = k := (mem_filter.mp hx).2
    have hfx : f x = f (prefixBitString n k) :=
      hf_sym x (prefixBitString n k) (hkx.trans (hammingDist_prefixBitString_zero hkn).symm)
    rw [hfx, mul_assoc]
    congr 1
    let T : Finset (Fin n) := univ.filter fun i => x i = true
    have hTcard : T.card = k := by
      simpa only [T, hammingDist, Pi.zero_apply, Bool.zero_eq_false, Bool.ne_false_iff] using hkx
    have hTCcard : Tᶜ.card = n - k := by
      have h := card_add_card_compl T
      rw [hTcard, Fintype.card_fin] at h
      omega
    rw [← prod_mul_prod_compl T]
    have h1 : ∏ i ∈ T, ((1 + (-1 : ℂ) ^ (x i).toNat * w) / 2) = ((1 - w) / 2) ^ k := by
      trans ∏ _i ∈ T, ((1 - w) / 2)
      · refine prod_congr rfl fun i hi => ?_
        have hxi : x i = true := (mem_filter.mp hi).2
        simp [hxi, sub_eq_add_neg]
      · rw [prod_const, hTcard]
    have h2 : ∏ i ∈ Tᶜ, ((1 + (-1 : ℂ) ^ (x i).toNat * w) / 2) = ((1 + w) / 2) ^ (n - k) := by
      trans ∏ _i ∈ Tᶜ, ((1 + w) / 2)
      · refine prod_congr rfl fun i hi => ?_
        have hxi : x i = false := by
          cases h : x i
          · rfl
          · exact absurd (mem_filter.mpr ⟨mem_univ i, h⟩) (mem_compl.mp hi)
        simp [hxi]
      · rw [prod_const, hTCcard]
    rw [h1, h2]
  rw [sum_congr rfl hterm, sum_const, card_bitString_hammingDist_zero, nsmul_eq_mul]
  ring

/-- Degree-`j` radial Fourier coefficient `∑_{|S| = j} f̂(S)`. -/
noncomputable def radialFourierCoeff {n : ℕ} (f : BitString n → ℝ) (j : ℕ) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard j, fourierCoeff f S

/-- The degree-`0` radial Fourier coefficient equals the empty-set Fourier coefficient. -/
theorem radialFourierCoeff_zero {n : ℕ} (f : BitString n → ℝ) :
    radialFourierCoeff f 0 = fourierCoeff f ∅ := by
  simp [radialFourierCoeff, powersetCard_zero]

/-- The `ℓ₁` norm of radial Fourier coefficients is bounded by the full Fourier `ℓ₁` norm. -/
theorem sum_abs_radialFourierCoeff_le {n : ℕ} (f : BitString n → ℝ) :
    ∑ j ∈ range (n + 1), |radialFourierCoeff f j| ≤ ∑ S : Finset (Fin n), |fourierCoeff f S| := by
  calc ∑ j ∈ range (n + 1), |radialFourierCoeff f j|
      ≤ ∑ j ∈ range (n + 1),
          ∑ S ∈ (univ : Finset (Fin n)).powersetCard j, |fourierCoeff f S| :=
        sum_le_sum fun j _ => abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ range (n + 1),
          ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = j), |fourierCoeff f S| := by
        simp_rw [powersetCard_eq_filter, powerset_univ]
    _ = ∑ S : Finset (Fin n), |fourierCoeff f S| :=
        Finset.sum_fiberwise_of_maps_to (fun S _ =>
          mem_range.mpr (Nat.lt_succ_of_le (by
            simpa only [card_univ, Fintype.card_fin] using card_le_univ S))) _

/-- Complex evaluation of the radial Fourier polynomial equals the Bernstein polynomial of `f`. -/
theorem eval_radialFourierPoly {n : ℕ} (f : BitString n → ℝ)
    (hf_sym : ∀ x y : BitString n, hammingDist x 0 = hammingDist y 0 → f x = f y) (w : ℂ) :
    (∑ j ∈ range (n + 1), Polynomial.C (radialFourierCoeff f j : ℂ) * Polynomial.X ^ j).eval w =
      ∑ k ∈ range (n + 1),
        ((n.choose k : ℂ) * (f (prefixBitString n k) : ℂ)) *
          ((1 - w) / 2) ^ k * ((1 + w) / 2) ^ (n - k) := by
  rw [← sum_fourierCoeff_pow_eq_bernstein f hf_sym w]
  simp only [radialFourierCoeff, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Complex.ofReal_sum, sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Finset (Fin n))))
    (g := fun S : Finset (Fin n) => S.card) (t := range (n + 1)) (fun S _ =>
      mem_range.mpr (Nat.lt_succ_of_le (by
        simpa only [card_univ, Fintype.card_fin] using card_le_univ S)))]
  refine sum_congr rfl fun j _ => ?_
  rw [powersetCard_eq_filter, powerset_univ]
  exact sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]

/-- Real evaluation of the radial Fourier polynomial equals the real Bernstein expectation of `f`.
-/
theorem sum_radialFourierCoeff_mul_pow_eq_bernstein {n : ℕ} (f : BitString n → ℝ)
    (hf_sym : ∀ x y : BitString n, hammingDist x 0 = hammingDist y 0 → f x = f y) (w : ℝ) :
    ∑ j ∈ range (n + 1), radialFourierCoeff f j * w ^ j =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * ((1 - w) / 2) ^ k * ((1 + w) / 2) ^ (n - k) *
          f (prefixBitString n k) := by
  have hre := congrArg Complex.re (eval_radialFourierPoly f hf_sym (w : ℂ))
  have hLHS :
      ((∑ j ∈ range (n + 1), Polynomial.C (radialFourierCoeff f j : ℂ) * Polynomial.X ^ j).eval
          (w : ℂ)).re =
        ∑ j ∈ range (n + 1), radialFourierCoeff f j * w ^ j := by
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Complex.re_sum]
    exact sum_congr rfl fun j _ => by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hRHS :
      (∑ k ∈ range (n + 1),
        ((n.choose k : ℂ) * (f (prefixBitString n k) : ℂ)) *
          ((1 - (w : ℂ)) / 2) ^ k * ((1 + (w : ℂ)) / 2) ^ (n - k)).re =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * ((1 - w) / 2) ^ k * ((1 + w) / 2) ^ (n - k) *
          f (prefixBitString n k) := by
    rw [Complex.re_sum]
    refine sum_congr rfl fun k _ => ?_
    have hcast : ((n.choose k : ℂ) * (f (prefixBitString n k) : ℂ)) *
        ((1 - (w : ℂ)) / 2) ^ k * ((1 + (w : ℂ)) / 2) ^ (n - k) =
        (((n.choose k : ℝ) * ((1 - w) / 2) ^ k * ((1 + w) / 2) ^ (n - k) *
          f (prefixBitString n k) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.ofReal_re]
  rwa [hLHS, hRHS] at hre

/-- If `f x = -1` on Hamming weights `≥ t₂`, then `(X + 1)^m` divides the shifted Bernstein
polynomial for all `m ≤ n - t₂ + 1`. -/
theorem dvd_bernstein_add_one {n t₂ m : ℕ} (ht₂ : t₂ ≤ n) (hm : m ≤ n - t₂ + 1)
    {f : BitString n → ℝ} (h2 : ∀ x : BitString n, t₂ ≤ hammingDist x 0 → f x = -1) :
    (Polynomial.X + 1) ^ m ∣ ∑ k ∈ range (n + 1),
      Polynomial.C ((n.choose k : ℂ) * ((f (prefixBitString n k) + 1 : ℝ) : ℂ)) *
        (Polynomial.C (2⁻¹ : ℂ) * (1 - Polynomial.X)) ^ k *
        (Polynomial.C (2⁻¹ : ℂ) * (1 + Polynomial.X)) ^ (n - k) := by
  refine Finset.dvd_sum fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  by_cases hkt : t₂ ≤ k
  · have hfk : f (prefixBitString n k) = -1 := by
      refine h2 _ ?_
      rw [hammingDist_prefixBitString_zero hkn]
      exact hkt
    rw [hfk]
    simp
  · have hmk : m ≤ n - k := by omega
    refine dvd_mul_of_dvd_right ⟨Polynomial.C (2⁻¹ : ℂ) ^ (n - k) *
      (Polynomial.X + 1) ^ (n - k - m), ?_⟩ _
    rw [mul_pow, add_comm (1 : Polynomial ℂ)]
    calc Polynomial.C (2⁻¹ : ℂ) ^ (n - k) * (Polynomial.X + 1) ^ (n - k)
        = Polynomial.C (2⁻¹ : ℂ) ^ (n - k) *
            ((Polynomial.X + 1) ^ m * (Polynomial.X + 1) ^ (n - k - m)) := by
          rw [← pow_add, Nat.add_sub_of_le hmk]
      _ = (Polynomial.X + 1) ^ m *
            (Polynomial.C (2⁻¹ : ℂ) ^ (n - k) * (Polynomial.X + 1) ^ (n - k - m)) := by ring

end Cslib.Communication
