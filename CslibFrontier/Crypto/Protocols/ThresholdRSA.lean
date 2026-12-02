/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Practical threshold RSA signatures via denominator clearing

This module formalizes Victor Shoup's `2Δ`-scaled threshold RSA signature combination (EUROCRYPT
2000) and the single-`Δ` denominator-clearing variant (following Rabin CRYPTO 1998 and Shoup
EUROCRYPT 2000; named `*DF` after Desmedt–Frankel threshold RSA) over any commutative group `G`
and concretely over `(ZMod N)ˣ`:

1. **Integer denominator clearing (`delta`, `lagrangeDenom`, `lagrangeInt`)**: for `n` parties
   indexed `i : Fin n` with interpolation nodes `i.val + 1 : ℤ` and `delta n = (n! : ℤ)`, the
   Lagrange denominator `∏ j ∈ S.erase i, ((j.val : ℤ) - (i.val : ℤ))` is nonzero and divides
   `delta n` (`lagrangeDenom_dvd_delta`) by splitting into `j < i` and `i < j` and bounding by
   `i! * (n - 1 - i)! ∣ (n - 1)! ∣ n!`. Hence `lagrangeInt n S i` is an exact integer satisfying
   `∑ i ∈ S, lagrangeInt n S i * f.eval (i.val + 1) = delta n * f.eval 0` for every integer
   polynomial `f : Polynomial ℤ` of degree `< S.card` (`sum_lagrangeInt_mul_eval`).
2. **Threshold RSA partial signatures & combination (`partialSigDF`, `combineDF`,
   `partialSigShoup`, `combineShoup`)**: combining a threshold-sized set `S` of honest partial
   signatures yields `x ^ (delta n * d)` (single-`Δ`) or `x ^ (4 * (delta n) ^ 2 * d)` (Shoup),
   so raising the combined value to `e` produces `x ^ (delta n)` or `x ^ (4 * (delta n) ^ 2)`
   whenever `x ^ m = 1` and `x ^ (e * d) = x` (`combineDF_pow_e`, `combineShoup_pow_e`).
3. **Bézout signature extraction (`extractSig`, `extractSig_pow_e`, `extractSig_eq_pow_secret`)**:
   when `Nat.Coprime e c` (for example, any prime `e > max 2 n` with `c = 4 * (n!) ^ 2`, proved in
   `coprime_four_mul_factorial_sq_of_prime`), Bézout coefficients `(a, b)` satisfying
   `c * a + e * b = 1` extract `y := w ^ a * x ^ b` with `y ^ e = x` and `y = x ^ d`, matching the
   exact single-party RSA signature independent of which `k`-subset `S` signed
   (`thresholdRSA_shoup_zmodUnits`, `thresholdRSA_df_zmodUnits`).

## Scope

* Covers the algebraic combination and Bézout extraction core of Shoup (EUROCRYPT 2000) and the
  single-`Δ` denominator-clearing variant (Rabin CRYPTO 1998; named `*DF` after Desmedt–Frankel
  CRYPTO 1989, whose original construction used cyclotomic extensions).
* The exponent-reduction lemmas take a pointwise condition `x ^ m = 1`, covering both full
  `(ZMod N)ˣ` (`m = N.totient`, via `ZMod.card_units_eq_totient`) and Shoup's quadratic-residue
  subgroup `Q_N` for safe-prime RSA `N = (2 * p' + 1) * (2 * q' + 1)` (where `m = p' * q'` and
  `x ^ m = 1` directly on `Q_N`; for general `x ∈ (ZMod N)ˣ` with `x ^ (2 * m) = 1`, one reduces
  via `combineShoup_eq_zpow` or squares into `Q_N`).
* Honest-dealer Shamir share verification (e.g., Shoup's Chaum–Pedersen DLEQ share proofs),
  interactive robustness, and computational RSA unforgeability are outside the scope of this
  module.

## Main definitions

* `Cslib.Crypto.Protocols.ThresholdRSA.delta`,
  `Cslib.Crypto.Protocols.ThresholdRSA.lagrangeNum`,
  `Cslib.Crypto.Protocols.ThresholdRSA.lagrangeDenom`,
  `Cslib.Crypto.Protocols.ThresholdRSA.lagrangeInt`: integer-cleared Lagrange interpolation
  coefficients with denominator clearing by `Δ = n!`.
* `Cslib.Crypto.Protocols.ThresholdRSA.partialSigDF`,
  `Cslib.Crypto.Protocols.ThresholdRSA.combineDF`,
  `Cslib.Crypto.Protocols.ThresholdRSA.partialSigShoup`,
  `Cslib.Crypto.Protocols.ThresholdRSA.combineShoup`: Desmedt–Frankel `Δ`-scaled and Shoup
  `2Δ`-scaled partial signing and combination.
* `Cslib.Crypto.Protocols.ThresholdRSA.extractSig`: Bézout `e`-th root extraction from `w ^ e =
  x ^ c`.

## Main results

* `Cslib.Crypto.Protocols.ThresholdRSA.lagrangeDenom_dvd_delta`: the integer Lagrange
  denominator divides `n!`.
* `Cslib.Crypto.Protocols.ThresholdRSA.sum_lagrangeInt_mul_eval`: exact integer polynomial
  interpolation at `0` scaled by `n!`.
* `Cslib.Crypto.Protocols.ThresholdRSA.combineDF_eq_pow_secret`,
  `Cslib.Crypto.Protocols.ThresholdRSA.combineShoup_eq_pow_secret`: combined threshold value
  equals `x ^ (Δ * d)` or `x ^ (4 * Δ ^ 2 * d)`.
* `Cslib.Crypto.Protocols.ThresholdRSA.extractSig_pow_e`,
  `Cslib.Crypto.Protocols.ThresholdRSA.extractSig_eq_pow_secret`: Bézout extraction recovers the
  exact standard RSA signature `x ^ d`.
* `Cslib.Crypto.Protocols.ThresholdRSA.coprime_four_mul_factorial_sq_of_prime`: `Nat.Prime e`,
  `2 < e`, `n < e` ensures `Nat.Coprime e (4 * (n!) ^ 2)`.
* `Cslib.Crypto.Protocols.ThresholdRSA.thresholdRSA_shoup_zmodUnits`,
  `Cslib.Crypto.Protocols.ThresholdRSA.thresholdRSA_df_zmodUnits`: end-to-end threshold RSA
  signing correctness over `(ZMod N)ˣ`.
-/

public section

namespace Cslib.Crypto.Protocols.ThresholdRSA

open Polynomial Finset

/-! ### 1. Integer denominator clearing (`Δ = n!`) and exact `ℤ`-interpolation -/

/-- The factorial denominator-clearing multiplier `Δ = n! : ℤ`. -/
@[expose] def delta (n : ℕ) : ℤ :=
  (Nat.factorial n : ℤ)

/-- Numerator product `∏ j ∈ S.erase i, (j.val + 1 : ℤ)` for Lagrange interpolation at `0`
on `1`-indexed nodes `j.val + 1`. -/
@[expose] def lagrangeNum (n : ℕ) (S : Finset (Fin n)) (i : Fin n) : ℤ :=
  ∏ j ∈ S.erase i, ((j.val : ℤ) + 1)

/-- Denominator product `∏ j ∈ S.erase i, ((j.val : ℤ) - (i.val : ℤ))` for `1`-indexed nodes
`j.val + 1` (equal to `∏ j ∈ S.erase i, ((j.val + 1 : ℤ) - (i.val + 1 : ℤ))`). -/
@[expose] def lagrangeDenom (n : ℕ) (S : Finset (Fin n)) (i : Fin n) : ℤ :=
  ∏ j ∈ S.erase i, ((j.val : ℤ) - (i.val : ℤ))

/-- Integer-cleared Lagrange weight at `0`: `(delta n / lagrangeDenom n S i) * lagrangeNum n S i`.
Because `lagrangeDenom n S i ∣ delta n`, the division is exact in `ℤ`. -/
@[expose] def lagrangeInt (n : ℕ) (S : Finset (Fin n)) (i : Fin n) : ℤ :=
  (delta n / lagrangeDenom n S i) * lagrangeNum n S i

/-- `delta n` is always positive. -/
theorem delta_pos (n : ℕ) : 0 < delta n := by
  rw [delta]
  exact Int.natCast_pos.mpr (Nat.factorial_pos n)

/-- `lagrangeDenom n S i` is always nonzero because distinct `Fin n` elements give nonzero
differences. -/
theorem lagrangeDenom_ne_zero (n : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    lagrangeDenom n S i ≠ 0 := by
  rw [lagrangeDenom, Finset.prod_ne_zero_iff]
  intro j hj
  rcases Finset.mem_erase.mp hj with ⟨hne, _⟩
  have hval : j.val ≠ i.val := fun h => hne (Fin.ext h)
  omega

private theorem prod_sub_natAbs_lt_dvd_factorial {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (∏ j ∈ (S.erase i).filter (· < i), (i.val - j.val)) ∣ Nat.factorial i.val := by
  have hinj : Set.InjOn (fun j : Fin n => i.val - j.val)
      ↑((S.erase i).filter (· < i)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase] at ha hb
    rcases ha with ⟨_, ha'⟩
    rcases hb with ⟨_, hb'⟩
    have haVal : (a : ℕ) < (i : ℕ) := ha'
    have hbVal : (b : ℕ) < (i : ℕ) := hb'
    dsimp only at hab
    exact Fin.ext (by omega)
  have hsub : ((S.erase i).filter (· < i)).image (fun j : Fin n => i.val - j.val) ⊆
      Finset.Icc 1 i.val := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at hj
    rcases hj with ⟨_, hj'⟩
    have hjVal : j.val < i.val := hj'
    rw [Finset.mem_Icc]
    exact ⟨by omega, Nat.sub_le _ _⟩
  have hprod : (∏ j ∈ (S.erase i).filter (· < i), (i.val - j.val)) =
      ∏ k ∈ ((S.erase i).filter (· < i)).image (fun j : Fin n => i.val - j.val), k :=
    (Finset.prod_image (f := id) fun a ha b hb hab => hinj ha hb hab).symm
  rw [hprod]
  have hdvd : (∏ k ∈ ((S.erase i).filter (· < i)).image (fun j : Fin n => i.val - j.val), k) ∣
      ∏ k ∈ Finset.Icc 1 i.val, k :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hfac : (∏ k ∈ Finset.Icc 1 i.val, k) = Nat.factorial i.val := by
    change (∏ k ∈ Finset.Ico 1 (i.val + 1), k) = Nat.factorial i.val
    exact Finset.prod_Ico_id_eq_factorial i.val
  rwa [hfac] at hdvd

private theorem prod_sub_natAbs_gt_dvd_factorial {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (∏ j ∈ (S.erase i).filter (fun j => ¬ j < i), (j.val - i.val)) ∣
      Nat.factorial (n - 1 - i.val) := by
  have hinj : Set.InjOn (fun j : Fin n => j.val - i.val)
      ↑((S.erase i).filter (fun j => ¬ j < i)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase] at ha hb
    rcases ha with ⟨⟨hna', _⟩, haNot⟩
    rcases hb with ⟨⟨hnb', _⟩, hbNot⟩
    have hna : a.val ≠ i.val := fun h => hna' (Fin.ext h)
    have hnb : b.val ≠ i.val := fun h => hnb' (Fin.ext h)
    have ha' : (i : ℕ) < (a : ℕ) := Nat.lt_of_le_of_ne (not_lt.mp haNot) hna.symm
    have hb' : (i : ℕ) < (b : ℕ) := Nat.lt_of_le_of_ne (not_lt.mp hbNot) hnb.symm
    dsimp only at hab
    exact Fin.ext (by omega)
  have hsub : ((S.erase i).filter (fun j => ¬ j < i)).image (fun j : Fin n => j.val - i.val) ⊆
      Finset.Icc 1 (n - 1 - i.val) := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter, Finset.mem_erase] at hj
    rcases hj with ⟨⟨hnj', _⟩, hjNot⟩
    have hnj : j.val ≠ i.val := fun h => hnj' (Fin.ext h)
    have hjlt : i.val < j.val := Nat.lt_of_le_of_ne (not_lt.mp hjNot) hnj.symm
    have hjub : j.val ≤ n - 1 := Nat.le_sub_one_of_lt j.isLt
    rw [Finset.mem_Icc]
    exact ⟨by omega, by omega⟩
  have hprod : (∏ j ∈ (S.erase i).filter (fun j => ¬ j < i), (j.val - i.val)) =
      ∏ k ∈ ((S.erase i).filter (fun j => ¬ j < i)).image
        (fun j : Fin n => j.val - i.val), k :=
    (Finset.prod_image (f := id) fun a ha b hb hab => hinj ha hb hab).symm
  rw [hprod]
  have hdvd : (∏ k ∈ ((S.erase i).filter (fun j => ¬ j < i)).image
      (fun j : Fin n => j.val - i.val), k) ∣ ∏ k ∈ Finset.Icc 1 (n - 1 - i.val), k :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hfac : (∏ k ∈ Finset.Icc 1 (n - 1 - i.val), k) = Nat.factorial (n - 1 - i.val) := by
    change (∏ k ∈ Finset.Ico 1 ((n - 1 - i.val) + 1), k) = Nat.factorial (n - 1 - i.val)
    exact Finset.prod_Ico_id_eq_factorial (n - 1 - i.val)
  rwa [hfac] at hdvd

/-- **Denominator clearing**: for any party `i : Fin n` and any subset `S : Finset (Fin n)`,
`lagrangeDenom n S i` divides `delta n = n!`. -/
theorem lagrangeDenom_dvd_delta (n : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    lagrangeDenom n S i ∣ delta n := by
  rw [← Int.natAbs_dvd_natAbs, delta, Int.natAbs_natCast, lagrangeDenom, Int.natAbs_prod]
  rw [← Finset.prod_filter_mul_prod_filter_not (S.erase i) (fun j => j < i)]
  have h1 : (∏ x ∈ (S.erase i).filter (· < i), ((x.val : ℤ) - (i.val : ℤ)).natAbs) =
      ∏ x ∈ (S.erase i).filter (· < i), (i.val - x.val) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rcases Finset.mem_filter.mp hj with ⟨_, hjlt⟩
    have hjVal : j.val < i.val := hjlt
    omega
  have h2 : (∏ x ∈ (S.erase i).filter (fun j => ¬ j < i),
        ((x.val : ℤ) - (i.val : ℤ)).natAbs) =
      ∏ x ∈ (S.erase i).filter (fun j => ¬ j < i), (x.val - i.val) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rcases Finset.mem_filter.mp hj with ⟨_, hjnot⟩
    have hge : i.val ≤ j.val := not_lt.mp hjnot
    omega
  rw [h1, h2]
  have hdvd1 := prod_sub_natAbs_lt_dvd_factorial S i
  have hdvd2 := prod_sub_natAbs_gt_dvd_factorial S i
  have hmul : (∏ x ∈ (S.erase i).filter (· < i), (i.val - x.val)) *
        (∏ x ∈ (S.erase i).filter (fun j => ¬ j < i), (x.val - i.val)) ∣
      Nat.factorial i.val * Nat.factorial (n - 1 - i.val) :=
    Nat.mul_dvd_mul hdvd1 hdvd2
  have hle : i.val ≤ n - 1 := Nat.le_sub_one_of_lt i.isLt
  have hfac1 : Nat.factorial i.val * Nat.factorial (n - 1 - i.val) ∣ Nat.factorial (n - 1) :=
    Nat.factorial_mul_factorial_dvd_factorial hle
  have hfac2 : Nat.factorial (n - 1) ∣ Nat.factorial n :=
    Nat.factorial_dvd_factorial (Nat.sub_le n 1)
  exact hmul.trans (hfac1.trans hfac2)

/-- Rational lift of `lagrangeInt n S i` equals `Δ` times the Lagrange basis polynomial at `0`. -/
theorem ratCast_lagrangeInt_eq (n : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    (lagrangeInt n S i : ℚ) =
      (delta n : ℚ) *
        (Lagrange.basis S (fun j : Fin n => ((j.val : ℤ) + 1 : ℚ)) i).eval 0 := by
  have hdiv : lagrangeDenom n S i ∣ delta n := lagrangeDenom_dvd_delta n S i
  have hden0 : (lagrangeDenom n S i : ℚ) ≠ 0 := by
    exact_mod_cast lagrangeDenom_ne_zero n S i
  have hquo : ((delta n / lagrangeDenom n S i : ℤ) : ℚ) =
      (delta n : ℚ) / (lagrangeDenom n S i : ℚ) := by
    rw [eq_div_iff hden0, ← Int.cast_mul, Int.ediv_mul_cancel hdiv]
  have hbasis : (Lagrange.basis S (fun j : Fin n => ((j.val : ℤ) + 1 : ℚ)) i).eval 0 =
      (lagrangeNum n S i : ℚ) / (lagrangeDenom n S i : ℚ) := by
    rw [Lagrange.eval_basis, lagrangeNum, lagrangeDenom, Int.cast_prod, Int.cast_prod,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_sub, zero_sub]
    have hsub : ((i.val : ℚ) + 1) - ((j.val : ℚ) + 1) = -((j.val : ℚ) - (i.val : ℚ)) := by
      ring
    rw [hsub, neg_div_neg_eq]
  rw [lagrangeInt, Int.cast_mul, hquo, hbasis]
  ring

/-- **Exact integer Lagrange interpolation at `0`**: for every integer polynomial
`f : Polynomial ℤ` with `f.degree < S.card`,
`∑ i ∈ S, lagrangeInt n S i * f.eval (i.val + 1 : ℤ) = delta n * f.eval 0`. -/
theorem sum_lagrangeInt_mul_eval {n : ℕ} {S : Finset (Fin n)} {f : Polynomial ℤ}
    (hf : f.degree < S.card) :
    ∑ i ∈ S, lagrangeInt n S i * f.eval ((i.val : ℤ) + 1) = delta n * f.eval 0 := by
  refine Int.cast_injective (α := ℚ) ?_
  let v : Fin n → ℚ := fun j => ((j.val : ℤ) + 1 : ℚ)
  have hv : Set.InjOn v S := by
    intro a _ b _ hab
    dsimp only [v] at hab
    simp only [Int.cast_natCast] at hab
    have hval : (a.val : ℚ) = (b.val : ℚ) := by linarith
    exact Fin.ext (Nat.cast_injective hval)
  let fq : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hdeg : fq.degree < S.card :=
    (Polynomial.degree_map_le).trans_lt hf
  have heval := Lagrange.eval_eq_sum_eval_basis_mul_eval hv hdeg 0
  have heval_int : ∀ z : ℤ, fq.eval (z : ℚ) = ((f.eval z : ℤ) : ℚ) := by
    intro z
    change (f.map (Int.castRingHom ℚ)).eval ((Int.castRingHom ℚ) z) =
      (Int.castRingHom ℚ) (f.eval z)
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  have heval0 : fq.eval 0 = ((f.eval 0 : ℤ) : ℚ) := by
    simpa using heval_int 0
  have heval_pt : ∀ i : Fin n, fq.eval (v i) = ((f.eval ((i.val : ℤ) + 1) : ℤ) : ℚ) := fun i => by
    simpa [v] using heval_int ((i.val : ℤ) + 1)
  simp only [Int.cast_sum, Int.cast_mul, ratCast_lagrangeInt_eq, mul_assoc]
  rw [← Finset.mul_sum, ← heval0, heval]
  refine congrArg ((delta n : ℚ) * ·) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [heval_pt i]

/-- Convenience form of `sum_lagrangeInt_mul_eval` with `f.natDegree < S.card`. -/
theorem sum_lagrangeInt_mul_eval_of_natDegree_lt {n : ℕ} {S : Finset (Fin n)}
    {f : Polynomial ℤ} (hf : f.natDegree < S.card) :
    ∑ i ∈ S, lagrangeInt n S i * f.eval ((i.val : ℤ) + 1) = delta n * f.eval 0 := by
  refine sum_lagrangeInt_mul_eval ?_
  by_cases hf0 : f = 0
  · subst hf0
    simp only [Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree hf0]
    exact_mod_cast hf

/-! ### 2. Threshold RSA partial signatures, combination, and Bézout extraction -/

section Protocol

variable {G : Type*} [CommGroup G]

/-- Desmedt–Frankel partial signature share `x ^ share` in `[CommGroup G]`. -/
@[expose] def partialSigDF (x : G) (share : ℤ) : G :=
  x ^ share

/-- Combine Desmedt–Frankel partial signatures over coalition `S` with `lagrangeInt` weights:
`∏ i ∈ S, sigs i ^ lagrangeInt n S i`. -/
@[expose] def combineDF (n : ℕ) (S : Finset (Fin n)) (sigs : Fin n → G) : G :=
  ∏ i ∈ S, sigs i ^ lagrangeInt n S i

/-- Shoup `2Δ`-scaled partial signature share `x ^ (2 * delta n * share)` in `[CommGroup G]`. -/
@[expose] def partialSigShoup (n : ℕ) (x : G) (share : ℤ) : G :=
  x ^ (2 * delta n * share)

/-- Shoup combination over coalition `S`: `∏ i ∈ S, sigs i ^ (2 * lagrangeInt n S i)`. -/
@[expose] def combineShoup (n : ℕ) (S : Finset (Fin n)) (sigs : Fin n → G) : G :=
  ∏ i ∈ S, sigs i ^ (2 * lagrangeInt n S i)

/-- Bézout extraction of the `e`-th root `y` satisfying `y ^ e = x` from `w ^ e = x ^ c` when
`Nat.Coprime e c`: `w ^ (Nat.gcdA c e) * x ^ (Nat.gcdB c e)`. -/
@[expose] def extractSig (e c : ℕ) (w x : G) : G :=
  w ^ Nat.gcdA c e * x ^ Nat.gcdB c e

/-- If `x ^ m = 1` in `G` and `a ≡ b [ZMOD m]`, then `x ^ a = x ^ b`. -/
theorem zpow_eq_zpow_of_modEq {m : ℕ} {x : G} (hx : x ^ m = 1) {a b : ℤ}
    (hab : a ≡ b [ZMOD m]) :
    x ^ a = x ^ b := by
  have hdvd : (m : ℤ) ∣ a - b := Int.modEq_iff_dvd.mp hab.symm
  rcases hdvd with ⟨k, hk⟩
  have ha : a = b + (m : ℤ) * k := by omega
  rw [ha, zpow_add, zpow_mul, zpow_natCast, hx, one_zpow, mul_one]

private theorem finset_prod_zpow {ι : Type*} (s : Finset ι) (x : G) (f : ι → ℤ) :
    (∏ i ∈ s, x ^ f i) = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => simp [Finset.prod_insert has, Finset.sum_insert has, ih, zpow_add]

/-- Combined Desmedt–Frankel value equals `x ^ (delta n * f.eval 0)`. -/
theorem combineDF_eq_zpow {n : ℕ} {S : Finset (Fin n)} (x : G) {f : Polynomial ℤ}
    (hf : f.degree < S.card) :
    combineDF n S (fun i => partialSigDF x (f.eval ((i.val : ℤ) + 1))) =
      x ^ (delta n * f.eval 0) := by
  simp only [combineDF, partialSigDF, ← zpow_mul]
  rw [finset_prod_zpow]
  refine congrArg (x ^ ·) ?_
  have hmul : ∑ i ∈ S, f.eval ((i.val : ℤ) + 1) * lagrangeInt n S i =
      ∑ i ∈ S, lagrangeInt n S i * f.eval ((i.val : ℤ) + 1) :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hmul]
  exact sum_lagrangeInt_mul_eval hf

/-- Combined Shoup value equals `x ^ (4 * (delta n) ^ 2 * f.eval 0)`. -/
theorem combineShoup_eq_zpow {n : ℕ} {S : Finset (Fin n)} (x : G) {f : Polynomial ℤ}
    (hf : f.degree < S.card) :
    combineShoup n S (fun i => partialSigShoup n x (f.eval ((i.val : ℤ) + 1))) =
      x ^ (4 * (delta n) ^ 2 * f.eval 0) := by
  simp only [combineShoup, partialSigShoup, ← zpow_mul]
  rw [finset_prod_zpow]
  refine congrArg (x ^ ·) ?_
  have hfactor : ∀ i : Fin n,
      2 * delta n * f.eval ((i.val : ℤ) + 1) * (2 * lagrangeInt n S i) =
        4 * delta n * (lagrangeInt n S i * f.eval ((i.val : ℤ) + 1)) := by
    intro i
    ring
  simp_rw [hfactor, ← Finset.mul_sum, sum_lagrangeInt_mul_eval hf]
  ring

/-- When `x ^ m = 1` and `f.eval 0 ≡ (d : ℤ) [ZMOD m]`, `combineDF` equals `x ^ (delta n * d)`. -/
theorem combineDF_eq_pow_secret {n m d : ℕ} {S : Finset (Fin n)} {x : G} (hx : x ^ m = 1)
    {f : Polynomial ℤ} (hf : f.degree < S.card) (hsec : f.eval 0 ≡ (d : ℤ) [ZMOD m]) :
    combineDF n S (fun i => partialSigDF x (f.eval ((i.val : ℤ) + 1))) =
      x ^ (Nat.factorial n * d) := by
  rw [combineDF_eq_zpow x hf]
  have hmod : delta n * f.eval 0 ≡ (delta n * (d : ℤ)) [ZMOD m] := hsec.mul_left _
  rw [zpow_eq_zpow_of_modEq hx hmod, delta]
  norm_cast

/-- When `x ^ m = 1` and `f.eval 0 ≡ (d : ℤ) [ZMOD m]`, `combineShoup` equals
`x ^ (4 * (n!) ^ 2 * d)`. -/
theorem combineShoup_eq_pow_secret {n m d : ℕ} {S : Finset (Fin n)} {x : G} (hx : x ^ m = 1)
    {f : Polynomial ℤ} (hf : f.degree < S.card) (hsec : f.eval 0 ≡ (d : ℤ) [ZMOD m]) :
    combineShoup n S (fun i => partialSigShoup n x (f.eval ((i.val : ℤ) + 1))) =
      x ^ (4 * (Nat.factorial n) ^ 2 * d) := by
  rw [combineShoup_eq_zpow x hf]
  have hmod : 4 * (delta n) ^ 2 * f.eval 0 ≡ 4 * (delta n) ^ 2 * (d : ℤ) [ZMOD m] :=
    hsec.mul_left _
  rw [zpow_eq_zpow_of_modEq hx hmod, delta]
  norm_cast

/-- Raising `combineDF` to `e` yields `x ^ (n!)` when `x ^ (e * d) = x`. -/
theorem combineDF_pow_e {n m e d : ℕ} {S : Finset (Fin n)} {x : G} (hx : x ^ m = 1)
    (hed : x ^ (e * d) = x) {f : Polynomial ℤ} (hf : f.degree < S.card)
    (hsec : f.eval 0 ≡ (d : ℤ) [ZMOD m]) :
    (combineDF n S (fun i => partialSigDF x (f.eval ((i.val : ℤ) + 1)))) ^ e =
      x ^ Nat.factorial n := by
  rw [combineDF_eq_pow_secret hx hf hsec, ← pow_mul,
    show Nat.factorial n * d * e = e * d * Nat.factorial n by ring, pow_mul, hed]

/-- Raising `combineShoup` to `e` yields `x ^ (4 * (n!) ^ 2)` when `x ^ (e * d) = x`. -/
theorem combineShoup_pow_e {n m e d : ℕ} {S : Finset (Fin n)} {x : G} (hx : x ^ m = 1)
    (hed : x ^ (e * d) = x) {f : Polynomial ℤ} (hf : f.degree < S.card)
    (hsec : f.eval 0 ≡ (d : ℤ) [ZMOD m]) :
    (combineShoup n S (fun i => partialSigShoup n x (f.eval ((i.val : ℤ) + 1)))) ^ e =
      x ^ (4 * (Nat.factorial n) ^ 2) := by
  rw [combineShoup_eq_pow_secret hx hf hsec, ← pow_mul,
    show 4 * (Nat.factorial n) ^ 2 * d * e = e * d * (4 * (Nat.factorial n) ^ 2) by ring,
    pow_mul, hed]

/-- **Bézout root extraction**: if `w ^ e = x ^ c` and `Nat.Coprime e c`, then
`(extractSig e c w x) ^ e = x`. -/
theorem extractSig_pow_e {e c : ℕ} {w x : G} (hw : w ^ e = x ^ c) (hc : Nat.Coprime e c) :
    (extractSig e c w x) ^ e = x := by
  have hbez : (c : ℤ) * Nat.gcdA c e + (e : ℤ) * Nat.gcdB c e = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hc.symm.gcd_eq_one, Nat.cast_one]
  rw [extractSig, ← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul,
    mul_comm (Nat.gcdA c e) (e : ℤ), zpow_mul, zpow_natCast, hw, ← zpow_natCast, ← zpow_mul,
    ← zpow_add, mul_comm (Nat.gcdB c e) (e : ℤ), hbez, zpow_one]

/-- **Uniqueness / standard-RSA equivalence**: when `w ^ e = x ^ c`, `Nat.Coprime e c`, and every
element `y : G` satisfies `y ^ (e * d) = y`, `extractSig e c w x` equals `x ^ d` (independent of
which signing subset `S` produced `w`). -/
theorem extractSig_eq_pow_secret {e c d : ℕ} {w x : G} (hw : w ^ e = x ^ c)
    (hc : Nat.Coprime e c) (hkey : ∀ y : G, y ^ (e * d) = y) :
    extractSig e c w x = x ^ d := by
  have h1 : extractSig e c w x = (extractSig e c w x) ^ (e * d) := (hkey _).symm
  rw [h1, pow_mul, extractSig_pow_e hw hc]

end Protocol

/-! ### 3. Coprimality with `4 * (n!) ^ 2` and `(ZMod N)ˣ` end-to-end theorems -/

/-- Any prime `e` with `2 < e` and `n < e` is coprime to `4 * (n!) ^ 2`. -/
theorem coprime_four_mul_factorial_sq_of_prime {e n : ℕ} (he : Nat.Prime e)
    (h2 : 2 < e) (hle : n < e) :
    Nat.Coprime e (4 * (Nat.factorial n) ^ 2) := by
  have h4 : Nat.Coprime e 4 := by
    refine he.coprime_iff_not_dvd.mpr ?_
    intro hdvd
    have hpow : e ∣ 2 ^ 2 := by simpa using hdvd
    have h2dvd := he.dvd_of_dvd_pow hpow
    have := Nat.le_of_dvd (by decide) h2dvd
    omega
  exact h4.mul_right ((he.coprime_factorial_of_lt hle).pow_right 2)

private theorem zmodUnits_pow_totient {N : ℕ} [NeZero N] (x : (ZMod N)ˣ) :
    x ^ N.totient = 1 := by
  rw [← ZMod.card_units_eq_totient]
  exact pow_card_eq_one

private theorem zmodUnits_pow_mul_eq_self {N e d : ℕ} [NeZero N]
    (hed : e * d ≡ 1 [MOD N.totient]) (y : (ZMod N)ˣ) :
    y ^ (e * d) = y := by
  by_cases htot : N.totient = 1
  · have hcard : Fintype.card (ZMod N)ˣ = 1 := by rwa [ZMod.card_units_eq_totient]
    have : Subsingleton (ZMod N)ˣ := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    exact Subsingleton.elim _ _
  · have hpos : 0 < N.totient := by
      rw [← ZMod.card_units_eq_totient]
      exact Fintype.card_pos
    have hgt : 1 < N.totient := by omega
    have hmod : (e * d) % N.totient = 1 := by
      have h : (e * d) % N.totient = 1 % N.totient := hed
      rwa [Nat.mod_eq_of_lt hgt] at h
    have hed_pos : 0 < e * d := by
      by_contra h0
      have hz : e * d = 0 := by omega
      simp [hz] at hmod
    have hdiv : N.totient ∣ e * d - 1 := (Nat.modEq_iff_dvd' hed_pos).mp hed.symm
    rcases hdiv with ⟨k, hk⟩
    have hpow : e * d = 1 + N.totient * k := by omega
    rw [hpow, pow_add, pow_one, pow_mul, zmodUnits_pow_totient, one_pow, mul_one]

/-- **End-to-end Shoup threshold RSA theorem over `(ZMod N)ˣ`**: for any threshold coalition
`S : Finset (Fin n)` with `f.degree < S.card` and `f.eval 0 ≡ d [ZMOD N.totient]`, combining the
Shoup partial signatures and applying `extractSig e (4 * (n!) ^ 2)` recovers the exact standard RSA
signature `x ^ d` satisfying `y ^ e = x`. -/
theorem thresholdRSA_shoup_zmodUnits {N n e d : ℕ} [NeZero N]
    (hed : e * d ≡ 1 [MOD N.totient]) (he : Nat.Coprime e (4 * (Nat.factorial n) ^ 2))
    {S : Finset (Fin n)} (x : (ZMod N)ˣ) {f : Polynomial ℤ} (hf : f.degree < S.card)
    (hsec : f.eval 0 ≡ (d : ℤ) [ZMOD N.totient]) :
    let w := combineShoup n S (fun i => partialSigShoup n x (f.eval ((i.val : ℤ) + 1)))
    let y := extractSig e (4 * (Nat.factorial n) ^ 2) w x
    y ^ e = x ∧ y = x ^ d := by
  have hw : (combineShoup n S
      (fun i => partialSigShoup n x (f.eval ((i.val : ℤ) + 1)))) ^ e =
      x ^ (4 * (Nat.factorial n) ^ 2) :=
    combineShoup_pow_e (zmodUnits_pow_totient x) (zmodUnits_pow_mul_eq_self hed x) hf hsec
  exact ⟨extractSig_pow_e hw he, extractSig_eq_pow_secret hw he (zmodUnits_pow_mul_eq_self hed)⟩

/-- **End-to-end Desmedt–Frankel threshold RSA theorem over `(ZMod N)ˣ`**. -/
theorem thresholdRSA_df_zmodUnits {N n e d : ℕ} [NeZero N]
    (hed : e * d ≡ 1 [MOD N.totient]) (he : Nat.Coprime e (Nat.factorial n))
    {S : Finset (Fin n)} (x : (ZMod N)ˣ) {f : Polynomial ℤ} (hf : f.degree < S.card)
    (hsec : f.eval 0 ≡ (d : ℤ) [ZMOD N.totient]) :
    let w := combineDF n S (fun i => partialSigDF x (f.eval ((i.val : ℤ) + 1)))
    let y := extractSig e (Nat.factorial n) w x
    y ^ e = x ∧ y = x ^ d := by
  have hw : (combineDF n S
      (fun i => partialSigDF x (f.eval ((i.val : ℤ) + 1)))) ^ e =
      x ^ Nat.factorial n :=
    combineDF_pow_e (zmodUnits_pow_totient x) (zmodUnits_pow_mul_eq_self hed x) hf hsec
  exact ⟨extractSig_pow_e hw he, extractSig_eq_pow_secret hw he (zmodUnits_pow_mul_eq_self hed)⟩

end Cslib.Crypto.Protocols.ThresholdRSA
