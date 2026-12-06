/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.Derivation.Wronskian
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Degree-bounded polynomial Wronskians and Newman–Slater power-sum impossibility

Establishes the positive-characteristic degree-bounded Wronskian criterion and the
Newman–Slater Wronskian impossibility theorem [NewmanSlater1979] for vanishing `d`-th power sums of
univariate polynomials over an arbitrary field `F`:

1. **Degree-bounded Wronskian nonvanishing (`wronskian_ne_zero_of_natDegree_le`):** if
   `f : Fin m → F[X]` is `F`-linearly independent with `∀ j, (f j).natDegree ≤ N` and
   `ringChar F = 0 ∨ N < ringChar F`, then the classical Wronskian of `f` is nonzero. Column
   echelonization reduces to distinct degrees without changing the determinant, where the top
   coefficient factors as `(∏ leadingCoeff) * det (vandermonde d)`.
2. **Power-sum Wronskian divisibility and degree bounds (`pow_sub_dvd_iterate_derivative_pow`,
   `wronskian_powerOmit_dvd_wronskian_powerOmit`, `prod_pow_dvd_wronskian_powerOmit`,
   `natDegree_wronskian_powerOmit_add_le`):** for a minimal vanishing sum
   `∑ j, C (c j) * (u j) ^ d = 0`, all omitted-index Wronskians divide one another, each is
   divisible by `(∏ i, u (b.succAbove i)) ^ (d - (m - 1))`, and its degree satisfies
   `(W a).natDegree + m * (m - 1) / 2 ≤ d * ∑ i, (u (a.succAbove i)).natDegree`.
3. **Newman–Slater impossibility (`newmanSlaterWronskian_impossible`):** following
   [NewmanSlater1979], global coprimality lifts per-omission divisibility via
   `UniqueFactorizationMonoid.normalizedFactors` multiplicity counts to
   `(∏ j, u j) ^ (d - (m - 1)) ∣ W a`, refuting `max 1 ((m + 1) * (m - 1)) ≤ d`.

## Main definitions

* `Cslib.Circuits.Arithmetic.powerOmit`: omitted-index family
  `i ↦ C (c (a.succAbove i)) * (u (a.succAbove i)) ^ d` in `F[X]`.

## Main results

* `Cslib.Circuits.Arithmetic.wronskian_ne_zero_of_natDegree_le`: Wronskian nonvanishing over
  characteristic `0` or characteristic exceeding the degree bound `N`.
* `Cslib.Circuits.Arithmetic.pow_sub_dvd_iterate_derivative_pow`: `p ^ (d - k) ∣ ∂^k (p ^ d)`.
* `Cslib.Circuits.Arithmetic.wronskian_powerOmit_dvd_wronskian_powerOmit`: omitted-index
  Wronskians of a vanishing power sum are associates.
* `Cslib.Circuits.Arithmetic.prod_pow_dvd_wronskian_powerOmit`: column-power divisibility of an
  omitted-index Wronskian.
* `Cslib.Circuits.Arithmetic.natDegree_wronskian_powerOmit_add_le`: Laplace row-degree upper bound
  on an omitted-index Wronskian.
* `Cslib.Circuits.Arithmetic.newmanSlaterWronskian_impossible`: no minimal globally coprime
  vanishing sum of `m + 1` non-all-constant `d`-th powers exists when
  `max 1 ((m + 1) * (m - 1)) ≤ d` and `ringChar F = 0 ∨ d * D < ringChar F` [NewmanSlater1979].

## References

* [D. J. Newman, M. Slater, *Waring's Problem for the Ring of Polynomials*][NewmanSlater1979]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset Matrix UniqueFactorizationMonoid
open scoped Polynomial

/-- Omitted-index family `i ↦ C (c (a.succAbove i)) * (u (a.succAbove i)) ^ d` in `F[X]`. -/
@[expose] noncomputable def powerOmit {F : Type*} [CommSemiring F] {m : ℕ} (d : ℕ)
    (c : Fin (m + 1) → F) (u : Fin (m + 1) → F[X]) (a : Fin (m + 1)) (i : Fin m) : F[X] :=
  Polynomial.C (c (a.succAbove i)) * (u (a.succAbove i)) ^ d

private lemma iterate_derivative'_eq {F : Type*} [Field F] (k : ℕ) (p : F[X]) :
    (Polynomial.derivative' (R := F))^[k] p = Polynomial.derivative^[k] p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

private noncomputable def descPoly {F : Type*} [Field F] : ℕ → F[X]
  | 0 => 1
  | k + 1 => descPoly k * (Polynomial.X - Polynomial.C (k : F))

private lemma descPoly_monic {F : Type*} [Field F] (k : ℕ) : (descPoly (F := F) k).Monic := by
  induction k with
  | zero => exact Polynomial.monic_one
  | succ k ih => exact ih.mul (Polynomial.monic_X_sub_C _)

private lemma descPoly_natDegree {F : Type*} [Field F] (k : ℕ) :
    (descPoly (F := F) k).natDegree = k := by
  induction k with
  | zero => simp [descPoly]
  | succ k ih =>
    rw [descPoly,
      (descPoly_monic (F := F) k).natDegree_mul' (Polynomial.monic_X_sub_C (k : F)).ne_zero,
      Polynomial.natDegree_X_sub_C, ih]

private lemma descPoly_eval_natCast {F : Type*} [Field F] (n k : ℕ) :
    (descPoly (F := F) k).eval (n : F) = (n.descFactorial k : F) := by
  induction k with
  | zero => simp [descPoly]
  | succ k ih =>
    rw [descPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ih, Nat.descFactorial_succ]
    by_cases hkn : k ≤ n
    · rw [Nat.cast_mul, Nat.cast_sub hkn]
      ring
    · have h0 : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
      simp [h0]

private lemma det_descFactorial_eq_det_vandermonde {F : Type*} [Field F] {m : ℕ}
    (d : Fin m → ℕ) :
    (Matrix.of fun i j : Fin m => ((d j).descFactorial (i : ℕ) : F)).det =
      (Matrix.vandermonde fun j : Fin m => (d j : F)).det := by
  let L : Matrix (Fin m) (Fin m) F := Matrix.of fun i k => (descPoly (F := F) (i : ℕ)).coeff k
  have hmul : Matrix.of (fun i j : Fin m => ((d j).descFactorial (i : ℕ) : F)) =
      L * (Matrix.vandermonde fun j : Fin m => (d j : F))ᵀ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, ← descPoly_eval_natCast, Polynomial.eval_eq_sum_range,
      descPoly_natDegree]
    symm
    rw [← sum_subset (s₁ := univ.filter fun k : Fin m => (k : ℕ) ≤ i) (subset_univ _)]
    · refine sum_nbij (fun k : Fin m => (k : ℕ)) ?_ ?_ ?_ ?_
      · intro k hk
        exact mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hk).2)
      · intro k₁ _ k₂ _ h
        exact Fin.ext h
      · intro k hk
        have hki : k ≤ i := Nat.lt_succ_iff.1 (mem_range.1 hk)
        exact ⟨⟨k, Nat.lt_of_le_of_lt hki i.isLt⟩, mem_filter.2 ⟨mem_univ _, hki⟩, rfl⟩
      · intro k _
        simp [L, Matrix.vandermonde_apply]
    · intro k _ hk
      have hgt : (i : ℕ) < k := by
        simp only [mem_filter, mem_univ, true_and, not_le] at hk
        exact hk
      have hc0 : (descPoly (F := F) (i : ℕ)).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((descPoly_natDegree (F := F) i).symm ▸ hgt)
      simp [L, hc0]
  have htri : L.IsLowerTriangular := fun i k hik =>
    Polynomial.coeff_eq_zero_of_natDegree_lt ((descPoly_natDegree (F := F) i).symm ▸ hik)
  have hLdet : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L htri]
    refine prod_eq_one fun i _ => ?_
    have hm := (descPoly_monic (F := F) i).leadingCoeff
    rwa [Polynomial.leadingCoeff, descPoly_natDegree] at hm
  rw [hmul, Matrix.det_mul, hLdet, one_mul, Matrix.det_transpose]

private lemma iterate_derivative_coeff_top {F : Type*} [Field F] (p : F[X]) (k : ℕ) :
    ∀ n : ℕ, p.natDegree ≤ n →
      (Polynomial.derivative^[k] p).coeff (n - k) =
        if k ≤ n then (n.descFactorial k : F) * p.coeff n else 0 := by
  induction k with
  | zero =>
    intro n _
    simp
  | succ k ih =>
    intro n hn
    by_cases hkn : k + 1 ≤ n
    · have hkn' : k ≤ n := by omega
      simp only [hkn, ↓reduceIte]
      rw [Function.iterate_succ_apply', Polynomial.coeff_derivative]
      have hsub : n - (k + 1) + 1 = n - k := by omega
      rw [hsub, ih n hn]
      simp only [hkn', ↓reduceIte]
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hkn']
      have hcast : ((n - (k + 1) : ℕ) : F) + 1 = (n : F) - (k : F) := by
        have h1 : (((n - (k + 1)) + 1 : ℕ) : F) = ((n - k : ℕ) : F) := by rw [hsub]
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hkn'] using h1
      rw [hcast]
      ring
    · simp only [hkn, ↓reduceIte]
      rw [Polynomial.iterate_derivative_eq_zero (by omega), Polynomial.coeff_zero]

private lemma coeff_mul_top {F : Type*} [Field F] {p q : F[X]} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul, sum_eq_single (a, b)]
  · intro x hx hne
    have hab : x.1 + x.2 = a + b := Finset.mem_antidiagonal.1 hx
    have hlt : a < x.1 ∨ b < x.2 := by
      by_contra h
      push Not at h
      exact hne (Prod.ext (by omega) (by omega))
    rcases hlt with h1 | h2
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt h1), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt h2), mul_zero]
  · intro h
    exact (h (Finset.mem_antidiagonal.2 rfl)).elim

private lemma coeff_prod_top {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    (f : ι → F[X]) (b : ι → ℕ) (hb : ∀ i ∈ s, (f i).natDegree ≤ b i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, b i) = ∏ i ∈ s, (f i).coeff (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [prod_insert has, sum_insert has, prod_insert has]
    have hdeg1 : (f a).natDegree ≤ b a := hb a (mem_insert_self a s)
    have hdeg2 : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, b i :=
      (Polynomial.natDegree_prod_le _ _).trans
        (sum_le_sum fun i hi => hb i (mem_insert_of_mem hi))
    rw [coeff_mul_top hdeg1 hdeg2, ih fun i hi => hb i (mem_insert_of_mem hi)]

private lemma wronskian_term_coeff_top {F : Type*} [Field F] {m : ℕ}
    (e : Fin m → F[X]) (σ : Equiv.Perm (Fin m)) :
    (((Equiv.Perm.sign σ : ℤ) : F[X]) *
      ∏ j : Fin m, ((Polynomial.derivative' (R := F)).wronskianMatrix e) (σ j) j).coeff
        ((∑ j : Fin m, (e j).natDegree) - m * (m - 1) / 2) =
      ((Equiv.Perm.sign σ : ℤ) : F) * ((∏ j : Fin m, (e j).leadingCoeff) *
        ∏ j : Fin m, (((e j).natDegree).descFactorial (σ j : ℕ) : F)) := by
  let d : Fin m → ℕ := fun j => (e j).natDegree
  have hsum_id : ∑ i : Fin m, (i : ℕ) = m * (m - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => x), Finset.sum_range_id]
  rw [Polynomial.coeff_intCast_mul]
  congr 1
  by_cases hall : ∀ j : Fin m, (σ j : ℕ) ≤ d j
  · have hM : (∑ j : Fin m, d j) - m * (m - 1) / 2 = ∑ j : Fin m, (d j - (σ j : ℕ)) := by
      have h1 : ∑ j : Fin m, (d j - (σ j : ℕ)) + ∑ j : Fin m, (σ j : ℕ) = ∑ j : Fin m, d j := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => Nat.sub_add_cancel (hall j)
      have h2 : ∑ j : Fin m, (σ j : ℕ) = m * (m - 1) / 2 := by
        rw [Equiv.sum_comp σ (fun i : Fin m => (i : ℕ)), hsum_id]
      omega
    rw [hM, coeff_prod_top univ _ (fun j => d j - (σ j : ℕ))]
    · rw [← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      simp only [Derivation.wronskianMatrix, Matrix.of_apply, iterate_derivative'_eq]
      rw [iterate_derivative_coeff_top (e j) (σ j) (d j) le_rfl]
      have hj := hall j
      simp only [hj, ↓reduceIte, mul_comm]
      rfl
    · intro j _
      simp only [Derivation.wronskianMatrix, Matrix.of_apply, iterate_derivative'_eq]
      exact Polynomial.natDegree_iterate_derivative (e j) (σ j)
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hprod0 : (∏ j : Fin m,
        ((Polynomial.derivative' (R := F)).wronskianMatrix e) (σ j) j) = 0 :=
      prod_eq_zero (mem_univ j₀) (by
        simp only [Derivation.wronskianMatrix, Matrix.of_apply, iterate_derivative'_eq]
        exact Polynomial.iterate_derivative_eq_zero hj₀)
    have hdesc0 : (∏ j : Fin m, ((d j).descFactorial (σ j : ℕ) : F)) = 0 :=
      prod_eq_zero (mem_univ j₀) (by
        rw [Nat.descFactorial_eq_zero_iff_lt.2 hj₀, Nat.cast_zero])
    rw [hprod0, Polynomial.coeff_zero, hdesc0, mul_zero]

private lemma wronskian_coeff_top_of_distinct_deg {F : Type*} [Field F] {m : ℕ}
    (e : Fin m → F[X]) :
    ((Polynomial.derivative' (R := F)).wronskian e).coeff
        ((∑ j : Fin m, (e j).natDegree) - m * (m - 1) / 2) =
      (∏ j : Fin m, (e j).leadingCoeff) *
        (Matrix.of fun i j : Fin m => (((e j).natDegree).descFactorial (i : ℕ) : F)).det := by
  classical
  let M : ℕ := (∑ j : Fin m, (e j).natDegree) - m * (m - 1) / 2
  rw [Derivation.wronskian, Matrix.det_apply',
    show ∀ (s : Finset (Equiv.Perm (Fin m))) (g : Equiv.Perm (Fin m) → F[X]),
      (∑ σ ∈ s, g σ).coeff M = ∑ σ ∈ s, (g σ).coeff M from
      fun s g => map_sum (Polynomial.lcoeff F M) g s]
  rw [sum_congr rfl fun σ _ => by
    simpa only [Units.smul_def, zsmul_eq_mul] using wronskian_term_coeff_top e σ]
  rw [Matrix.det_apply', mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply]
  ring

private lemma natCast_injective_of_le {F : Type*} [Field F] {m N : ℕ} {d : Fin m → ℕ}
    (hdegN : ∀ j, d j ≤ N) (hinj : Function.Injective d)
    (hchar : ringChar F = 0 ∨ N < ringChar F) :
    Function.Injective fun j : Fin m => (d j : F) := by
  intro j k hjk
  have hsub_zero : ∀ a b : Fin m, d a ≤ d b → (d a : F) = (d b : F) → d b - d a = 0 := by
    intro a b hle hab
    have h0 : ((d b - d a : ℕ) : F) = 0 := by rw [Nat.cast_sub hle, hab, sub_self]
    have hdvd : ringChar F ∣ d b - d a := (ringChar.spec F _).1 h0
    rcases hchar with hc0 | hlt
    · rw [hc0, zero_dvd_iff] at hdvd
      exact hdvd
    · exact Nat.eq_zero_of_dvd_of_lt hdvd (by have := hdegN b; omega)
  have hd_eq : d j = d k := by
    rcases le_total (d j) (d k) with hle | hle
    · have := hsub_zero j k hle hjk
      omega
    · have := hsub_zero k j hle hjk.symm
      omega
  exact hinj hd_eq

private lemma wronskian_ne_zero_of_distinct_deg {F : Type*} [Field F] {m N : ℕ}
    (e : Fin m → F[X]) (he0 : ∀ j, e j ≠ 0) (hdegN : ∀ j, (e j).natDegree ≤ N)
    (hinj : Function.Injective fun j => (e j).natDegree)
    (hchar : ringChar F = 0 ∨ N < ringChar F) :
    (Polynomial.derivative' (R := F)).wronskian e ≠ 0 := by
  have hdet_ne :
      (Matrix.of fun i j : Fin m => (((e j).natDegree).descFactorial (i : ℕ) : F)).det ≠ 0 := by
    rw [det_descFactorial_eq_det_vandermonde, Matrix.det_vandermonde_ne_zero_iff]
    exact natCast_injective_of_le hdegN hinj hchar
  have hlc_ne : (∏ j : Fin m, (e j).leadingCoeff) ≠ 0 :=
    prod_ne_zero_iff.2 fun j _ => Polynomial.leadingCoeff_ne_zero.2 (he0 j)
  intro hW0
  have hcoeff := wronskian_coeff_top_of_distinct_deg e
  rw [hW0, Polynomial.coeff_zero] at hcoeff
  exact mul_ne_zero hlc_ne hdet_ne hcoeff.symm

private lemma linearIndependent_update_sub_smul {F : Type*} [Field F] {m : ℕ}
    {f : Fin m → F[X]} (hli : LinearIndependent F f) {j k : Fin m} (hjk : j ≠ k) (c : F) :
    LinearIndependent F (Function.update f k (f k - Polynomial.C c * f j)) := by
  classical
  let f' : Fin m → F[X] := Function.update f k (f k - Polynomial.C c * f j)
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg
  have hg2 : ∑ i : Fin m, (if i = j then g j - g k * c else g i) • f i = 0 := by
    rw [← hg]
    have hsum1 := (add_sum_erase univ (fun i => g i • f' i) (mem_univ k)).symm
    have hsum2 := (add_sum_erase univ
      (fun i => (if i = j then g j - g k * c else g i) • f i) (mem_univ k)).symm
    have hjmem : j ∈ univ.erase k := mem_erase.2 ⟨hjk, mem_univ j⟩
    rw [← add_sum_erase (univ.erase k) _ hjmem] at hsum1 hsum2
    rw [hsum1, hsum2]
    have hrest : ∑ x ∈ (univ.erase k).erase j,
        (if x = j then g j - g k * c else g x) • f x =
        ∑ x ∈ (univ.erase k).erase j, g x • f' x :=
      sum_congr rfl fun x hx => by
        have hxj : x ≠ j := (mem_erase.1 hx).1
        have hxk : x ≠ k := (mem_erase.1 (mem_erase.1 hx).2).1
        simp [f', hxk, hxj]
    rw [hrest]
    simp only [f', Function.update_self, Function.update_of_ne hjk, ↓reduceIte,
      ite_eq_right_iff.2 (fun h => (hjk.symm h).elim), Algebra.smul_def,
      Polynomial.algebraMap_eq, map_sub, map_mul]
    ring
  have hzero := hli _ hg2
  intro i
  by_cases hij : i = j
  · subst hij
    have hk0 : g k = 0 := by simpa [hjk.symm] using hzero k
    have hj0 := hzero i
    simp only [↓reduceIte, hk0, zero_mul, sub_zero] at hj0
    exact hj0
  · simpa [hij] using hzero i

private lemma wronskian_update_sub_smul {F : Type*} [Field F] {m : ℕ}
    (f : Fin m → F[X]) {j k : Fin m} (hjk : j ≠ k) (c : F) :
    (Polynomial.derivative' (R := F)).wronskian
        (Function.update f k (f k - Polynomial.C c * f j)) =
      (Polynomial.derivative' (R := F)).wronskian f := by
  let f' : Fin m → F[X] := Function.update f k (f k - Polynomial.C c * f j)
  let M := (Polynomial.derivative' (R := F)).wronskianMatrix f
  have hcol : (Polynomial.derivative' (R := F)).wronskianMatrix f' =
      M.updateCol k (fun i => M i k + (-Polynomial.C c) • M i j) := by
    ext i l
    by_cases hlk : l = k
    · subst hlk
      simp only [M, Derivation.wronskianMatrix, Matrix.of_apply, Matrix.updateCol_self,
        f', Function.update_self, iterate_derivative'_eq]
      have hiter_sub : ∀ t : ℕ, Polynomial.derivative^[t] (f l - Polynomial.C c * f j) =
          Polynomial.derivative^[t] (f l) - Polynomial.C c * Polynomial.derivative^[t] (f j) := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', iht, Polynomial.derivative_sub,
            Polynomial.derivative_C_mul]
      rw [hiter_sub i, smul_eq_mul, neg_mul, sub_eq_add_neg]
    · simp [M, Derivation.wronskianMatrix, f', hlk]
  rw [Derivation.wronskian, Derivation.wronskian, hcol]
  exact Matrix.det_updateCol_add_smul_self M hjk.symm (-Polynomial.C c)

/-- Over any field `F`, an `F`-linearly independent family of polynomials of degree `≤ N` has
nonzero Wronskian whenever `ringChar F = 0 ∨ N < ringChar F`. -/
theorem wronskian_ne_zero_of_natDegree_le {F : Type*} [Field F] {m N : ℕ}
    (f : Fin m → F[X]) (hf : LinearIndependent F f) (hdeg : ∀ j, (f j).natDegree ≤ N)
    (hchar : ringChar F = 0 ∨ N < ringChar F) :
    (Polynomial.derivative' (R := F)).wronskian f ≠ 0 := by
  classical
  suffices h : ∀ S : ℕ, ∀ f : Fin m → F[X], (∑ j, ((f j).natDegree + 1)) = S →
      LinearIndependent F f → (∀ j, (f j).natDegree ≤ N) →
      (Polynomial.derivative' (R := F)).wronskian f ≠ 0 from h _ f rfl hf hdeg
  intro S
  induction S using Nat.strongRecOn with
  | ind S ih =>
    intro f hS hli hdegf
    have hf0 : ∀ j, f j ≠ 0 := fun j => hli.ne_zero j
    by_cases hinj : Function.Injective fun j => (f j).natDegree
    · exact wronskian_ne_zero_of_distinct_deg f hf0 hdegf hinj hchar
    · unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨j, k, hdeq, hjk⟩ := hinj
      let c : F := (f k).leadingCoeff / (f j).leadingCoeff
      let f' : Fin m → F[X] := Function.update f k (f k - Polynomial.C c * f j)
      have hli' : LinearIndependent F f' := linearIndependent_update_sub_smul hli hjk c
      have hfk'_lt : (f' k).natDegree < (f k).natDegree := by
        have hle : (f' k).natDegree ≤ (f k).natDegree := by
          simp only [f', Function.update_self]
          exact (Polynomial.natDegree_sub_le _ _).trans
            (max_le le_rfl ((Polynomial.natDegree_C_mul_le _ _).trans hdeq.le))
        have hne : (f' k).natDegree ≠ (f k).natDegree := fun hdeg_eq => by
          have hcoeff0 : (f' k).coeff (f k).natDegree = 0 := by
            simp only [f', Function.update_self, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
            rw [Polynomial.coeff_natDegree, ← hdeq, Polynomial.coeff_natDegree]
            have hlj : (f j).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 (hf0 j)
            simp [c, div_mul_cancel₀ _ hlj]
          have hlc : (f' k).coeff (f' k).natDegree ≠ 0 :=
            Polynomial.leadingCoeff_ne_zero.2 (hli'.ne_zero k)
          exact hlc (hdeg_eq.symm ▸ hcoeff0)
        omega
      have hS' : (∑ i, ((f' i).natDegree + 1)) < S := by
        rw [← hS, ← add_sum_erase univ (fun i => (f' i).natDegree + 1) (mem_univ k),
          ← add_sum_erase univ (fun i => (f i).natDegree + 1) (mem_univ k)]
        have hrest : ∑ i ∈ univ.erase k, ((f' i).natDegree + 1) =
            ∑ i ∈ univ.erase k, ((f i).natDegree + 1) :=
          sum_congr rfl fun i hi => by simp [f', (mem_erase.1 hi).1]
        rw [hrest]
        omega
      have hdeg' : ∀ i, (f' i).natDegree ≤ N := fun i => by
        by_cases hik : i = k
        · subst hik
          exact hfk'_lt.le.trans (hdegf i)
        · simp [f', hik, hdegf i]
      rw [← wronskian_update_sub_smul f hjk c]
      exact ih _ hS' f' rfl hli' hdeg'

/-- For every polynomial `p` and integers `k, d`, `p ^ (d - k)` divides the `k`-th derivative of
`p ^ d`. -/
theorem pow_sub_dvd_iterate_derivative_pow {F : Type*} [Field F] (p : F[X]) :
    ∀ k d : ℕ, p ^ (d - k) ∣ Polynomial.derivative^[k] (p ^ d)
  | 0, d => by simp
  | k + 1, d => by
    rw [Function.iterate_succ_apply']
    obtain ⟨q, hq⟩ := pow_sub_dvd_iterate_derivative_pow p k d
    rw [hq, Polynomial.derivative_mul]
    rcases eq_or_lt_of_le (Nat.zero_le (d - k)) with h0 | hpos
    · have : d - (k + 1) = 0 := by omega
      rw [this, pow_zero]
      exact one_dvd _
    · have hdk : d - k = (d - (k + 1)) + 1 := by omega
      rw [hdk, Polynomial.derivative_pow, Nat.add_sub_cancel, pow_succ]
      refine ⟨Polynomial.C (((d - (k + 1)) + 1 : ℕ) : F) * p.derivative * q + p * q.derivative, ?_⟩
      ring

private lemma wronskian_update_neg_sum {F : Type*} [Field F] {m d : ℕ}
    {c : Fin (m + 1) → F} {u : Fin (m + 1) → F[X]}
    (hsum : ∑ j, Polynomial.C (c j) * (u j) ^ d = 0) (a : Fin (m + 1)) (k : Fin m) :
    (Polynomial.derivative' (R := F)).wronskian
        (Function.update (powerOmit d c u a) k (Polynomial.C (c a) * (u a) ^ d)) =
      - (Polynomial.derivative' (R := F)).wronskian (powerOmit d c u a) := by
  let f : Fin (m + 1) → F[X] := fun j => Polynomial.C (c j) * (u j) ^ d
  have hfa : f a = - ∑ i : Fin m, f (a.succAbove i) := by
    have h1 : f a + ∑ i : Fin m, f (a.succAbove i) = 0 := by
      rw [← Fin.sum_univ_succAbove f a]
      exact hsum
    exact eq_neg_of_add_eq_zero_left h1
  let g : Fin m → F[X] := Function.update (powerOmit d c u a) k (f a)
  let Ma := (Polynomial.derivative' (R := F)).wronskianMatrix (powerOmit d c u a)
  have hmat : (Polynomial.derivative' (R := F)).wronskianMatrix g =
      Ma.updateCol k ((-1 : F[X]) • fun i => ∑ l : Fin m, (1 : F[X]) • Ma i l) := by
    apply Matrix.ext
    intro i l
    by_cases hlk : l = k
    · subst hlk
      simp only [Ma, Derivation.wronskianMatrix, Matrix.of_apply, Matrix.updateCol_self,
        g, Function.update_self, hfa, iterate_derivative'_eq, one_smul,
        neg_smul, smul_eq_mul, one_mul, Pi.neg_apply]
      have hlin : ∀ t : ℕ, Polynomial.derivative^[t] (- ∑ j : Fin m, f (a.succAbove j)) =
          - ∑ j : Fin m, Polynomial.derivative^[t] (f (a.succAbove j)) := fun t => by
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Function.iterate_succ_apply', iht, Polynomial.derivative_neg, map_sum]
          congr 1
          exact sum_congr rfl fun j _ => (Function.iterate_succ_apply' _ _ _).symm
      simpa only [powerOmit, f] using hlin i
    · simp [Ma, Derivation.wronskianMatrix, g, hlk]
  rw [Derivation.wronskian, hmat, Matrix.det_updateCol_smul, Matrix.det_updateCol_sum]
  simp only [one_mul, neg_one_mul, smul_eq_mul]
  rfl

private lemma exists_perm_powerOmit_update {F : Type*} [CommSemiring F] {m d : ℕ}
    {c : Fin (m + 1) → F} {u : Fin (m + 1) → F[X]} {a b : Fin (m + 1)} (hab : a ≠ b)
    {k : Fin m} (hk : a.succAbove k = b) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m,
      Function.update (powerOmit d c u a) k (Polynomial.C (c a) * (u a) ^ d) (σ i) =
        powerOmit d c u b i := by
  let idx : Fin m → Fin (m + 1) := Function.update a.succAbove k a
  have hidx_inj : Function.Injective idx := by
    intro i₁ i₂ h
    by_cases h1 : i₁ = k <;> by_cases h2 : i₂ = k
    · rw [h1, h2]
    · simp only [idx, h1, Function.update_self, Function.update_of_ne h2] at h
      exact (Fin.succAbove_ne a i₂ h.symm).elim
    · simp only [idx, h2, Function.update_self, Function.update_of_ne h1] at h
      exact (Fin.succAbove_ne a i₁ h).elim
    · simp only [idx, Function.update_of_ne h1, Function.update_of_ne h2] at h
      exact Fin.succAbove_right_injective h
  have hidx_ne_b : ∀ i : Fin m, idx i ≠ b := fun i => by
    by_cases hi : i = k
    · simp [idx, hi, hab]
    · simp only [idx, Function.update_of_ne hi]
      intro h
      exact hi (Fin.succAbove_right_injective (h.trans hk.symm))
  let τ : Fin m → Fin m := fun i => (Fin.exists_succAbove_eq (hidx_ne_b i)).choose
  have hτ : ∀ i, b.succAbove (τ i) = idx i := fun i =>
    (Fin.exists_succAbove_eq (hidx_ne_b i)).choose_spec
  have hτ_inj : Function.Injective τ := fun i₁ i₂ h => hidx_inj <| by
    rw [← hτ i₁, ← hτ i₂, h]
  let e : Equiv.Perm (Fin m) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ_inj)
  refine ⟨e.symm, fun i => ?_⟩
  have heq : idx (e.symm i) = b.succAbove i := by
    have h1 : τ (e.symm i) = i := e.apply_symm_apply i
    rw [← hτ (e.symm i), h1]
  by_cases hk' : e.symm i = k
  · simp only [hk', Function.update_self, powerOmit]
    have : b.succAbove i = a := by
      rw [← heq]
      simp [idx, hk']
    rw [this]
  · simp only [Function.update_of_ne hk', powerOmit]
    have : a.succAbove (e.symm i) = b.succAbove i := by
      rw [← heq]
      simp [idx, hk']
    rw [this]

/-- In any vanishing power sum `∑ j, C (c j) * (u j) ^ d = 0`, all omitted-index Wronskians
divide one another (they agree up to sign). -/
theorem wronskian_powerOmit_dvd_wronskian_powerOmit {F : Type*} [Field F] {m d : ℕ}
    {c : Fin (m + 1) → F} {u : Fin (m + 1) → F[X]}
    (hsum : ∑ j, Polynomial.C (c j) * (u j) ^ d = 0) (a b : Fin (m + 1)) :
    (Polynomial.derivative' (R := F)).wronskian (powerOmit d c u b) ∣
      (Polynomial.derivative' (R := F)).wronskian (powerOmit d c u a) := by
  by_cases hab : a = b
  · subst hab
    exact dvd_rfl
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hab)
    let g := Function.update (powerOmit d c u a) k (Polynomial.C (c a) * (u a) ^ d)
    have hWg := wronskian_update_neg_sum hsum a k
    obtain ⟨σ, hσ⟩ := exists_perm_powerOmit_update (c := c) (u := u) (d := d) hab hk
    have hWperm : (Polynomial.derivative' (R := F)).wronskian (powerOmit d c u b) =
        Equiv.Perm.sign σ • (Polynomial.derivative' (R := F)).wronskian g := by
      have hsub : (Polynomial.derivative' (R := F)).wronskianMatrix (powerOmit d c u b) =
          ((Polynomial.derivative' (R := F)).wronskianMatrix g).submatrix id σ := by
        ext i j
        simp [Derivation.wronskianMatrix, g, hσ]
      change ((Polynomial.derivative' (R := F)).wronskianMatrix (powerOmit d c u b)).det = _
      rw [hsub, Matrix.det_permute', Derivation.wronskian, Units.smul_def, zsmul_eq_mul]
    have hsign : ((Equiv.Perm.sign σ : ℤ) : F[X]) * ((Equiv.Perm.sign σ : ℤ) : F[X]) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    refine ⟨-((Equiv.Perm.sign σ : ℤ) : F[X]), ?_⟩
    rw [hWperm, hWg, Units.smul_def, zsmul_eq_mul]
    calc (Polynomial.derivative' (R := F)).wronskian (powerOmit d c u a)
        = 1 * (Polynomial.derivative' (R := F)).wronskian (powerOmit d c u a) := (one_mul _).symm
      _ = (((Equiv.Perm.sign σ : ℤ) : F[X]) * ((Equiv.Perm.sign σ : ℤ) : F[X])) *
          (Polynomial.derivative' (R := F)).wronskian (powerOmit d c u a) := by rw [hsign]
      _ = ((Equiv.Perm.sign σ : ℤ) : F[X]) *
          -(Polynomial.derivative' (R := F)).wronskian (powerOmit d c u a) *
          -((Equiv.Perm.sign σ : ℤ) : F[X]) := by ring

/-- Column-power divisibility: `(∏ i, u (b.succAbove i)) ^ (d - (m - 1))` divides the omitted-index
Wronskian `W b`. -/
theorem prod_pow_dvd_wronskian_powerOmit {F : Type*} [Field F] {m d : ℕ}
    (c : Fin (m + 1) → F) (u : Fin (m + 1) → F[X]) (b : Fin (m + 1)) :
    (∏ i : Fin m, u (b.succAbove i)) ^ (d - (m - 1)) ∣
      (Polynomial.derivative' (R := F)).wronskian (powerOmit d c u b) := by
  have hentry (i j : Fin m) : u (b.succAbove j) ^ (d - (m - 1)) ∣
      ((Polynomial.derivative' (R := F)).wronskianMatrix (powerOmit d c u b)) i j := by
    simp only [Derivation.wronskianMatrix, Matrix.of_apply, powerOmit, iterate_derivative'_eq,
      Polynomial.iterate_derivative_C_mul]
    have hpow : d - (m - 1) ≤ d - (i : ℕ) := by omega
    exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ hpow)
      (pow_sub_dvd_iterate_derivative_pow _ i d)) _
  choose Q hQ using hentry
  have hmat : (Polynomial.derivative' (R := F)).wronskianMatrix (powerOmit d c u b) =
      Matrix.of Q * Matrix.diagonal (fun j : Fin m => u (b.succAbove j) ^ (d - (m - 1))) := by
    ext i j
    simp [Matrix.mul_diagonal, hQ, mul_comm]
  refine ⟨(Matrix.of Q).det, ?_⟩
  change ((Polynomial.derivative' (R := F)).wronskianMatrix (powerOmit d c u b)).det = _
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow, mul_comm]

private lemma natDegree_wronskian_term_le {F : Type*} [Field F] {m d : ℕ}
    {c : Fin (m + 1) → F} {u : Fin (m + 1) → F[X]} (a : Fin (m + 1)) (σ : Equiv.Perm (Fin m))
    (hne : (((Equiv.Perm.sign σ : ℤ) : F[X]) *
      ∏ j : Fin m, ((Polynomial.derivative' (R := F)).wronskianMatrix
        (powerOmit d c u a)) (σ j) j) ≠ 0) :
    ((((Equiv.Perm.sign σ : ℤ) : F[X]) *
      ∏ j : Fin m, ((Polynomial.derivative' (R := F)).wronskianMatrix
        (powerOmit d c u a)) (σ j) j).natDegree) + m * (m - 1) / 2 ≤
      d * ∑ j : Fin m, (u (a.succAbove j)).natDegree := by
  let M := (Polynomial.derivative' (R := F)).wronskianMatrix (powerOmit d c u a)
  have hfac_ne (j : Fin m) : M (σ j) j ≠ 0 := fun hz =>
    hne (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) hz))
  have hle_j (j : Fin m) : (σ j : ℕ) ≤ d * (u (a.succAbove j)).natDegree := by
    by_contra hlt
    push Not at hlt
    have hdeg_f : (powerOmit d c u a j).natDegree < (σ j : ℕ) :=
      lt_of_le_of_lt ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_pow_le) hlt
    exact hfac_ne j (by
      simp only [M, Derivation.wronskianMatrix, Matrix.of_apply, iterate_derivative'_eq]
      exact Polynomial.iterate_derivative_eq_zero hdeg_f)
  have hdeg_j (j : Fin m) : (M (σ j) j).natDegree + (σ j : ℕ) ≤
      d * (u (a.succAbove j)).natDegree := by
    have h1 : (M (σ j) j).natDegree ≤ (powerOmit d c u a j).natDegree - (σ j : ℕ) := by
      simp only [M, Derivation.wronskianMatrix, Matrix.of_apply, iterate_derivative'_eq]
      exact Polynomial.natDegree_iterate_derivative _ _
    have h2 : (powerOmit d c u a j).natDegree ≤ d * (u (a.succAbove j)).natDegree :=
      (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_pow_le
    have h3 := hle_j j
    omega
  have hPdeg : ((((Equiv.Perm.sign σ : ℤ) : F[X]) * ∏ j : Fin m, M (σ j) j).natDegree) ≤
      ∑ j : Fin m, (M (σ j) j).natDegree :=
    Polynomial.natDegree_mul_le.trans <| by
      rw [Polynomial.natDegree_intCast, zero_add]
      exact Polynomial.natDegree_prod_le _ _
  have hsum_σ : ∑ j : Fin m, (σ j : ℕ) = m * (m - 1) / 2 := by
    rw [Equiv.sum_comp σ (fun i : Fin m => (i : ℕ)),
      Fin.sum_univ_eq_sum_range (fun x : ℕ => x), Finset.sum_range_id]
  calc ((((Equiv.Perm.sign σ : ℤ) : F[X]) * ∏ j : Fin m, M (σ j) j).natDegree) +
          m * (m - 1) / 2
      ≤ (∑ j : Fin m, (M (σ j) j).natDegree) + ∑ j : Fin m, (σ j : ℕ) := by
        rw [hsum_σ]
        exact Nat.add_le_add_right hPdeg _
    _ = ∑ j : Fin m, ((M (σ j) j).natDegree + (σ j : ℕ)) := sum_add_distrib.symm
    _ ≤ ∑ j : Fin m, d * (u (a.succAbove j)).natDegree := sum_le_sum fun j _ => hdeg_j j
    _ = d * ∑ j : Fin m, (u (a.succAbove j)).natDegree := (mul_sum _ _ _).symm

/-- Laplace row-degree upper bound on a nonzero omitted-index Wronskian. -/
theorem natDegree_wronskian_powerOmit_add_le {F : Type*} [Field F] {m d : ℕ}
    {c : Fin (m + 1) → F} {u : Fin (m + 1) → F[X]} (a : Fin (m + 1))
    (hWne : (Polynomial.derivative' (R := F)).wronskian (powerOmit d c u a) ≠ 0) :
    ((Polynomial.derivative' (R := F)).wronskian (powerOmit d c u a)).natDegree +
        m * (m - 1) / 2 ≤ d * ∑ j : Fin m, (u (a.succAbove j)).natDegree := by
  classical
  let M := (Polynomial.derivative' (R := F)).wronskianMatrix (powerOmit d c u a)
  let Pσ : Equiv.Perm (Fin m) → F[X] := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : F[X]) * ∏ j : Fin m, M (σ j) j
  let S : Finset (Equiv.Perm (Fin m)) := univ.filter fun σ => Pσ σ ≠ 0
  have hWeq : (Polynomial.derivative' (R := F)).wronskian (powerOmit d c u a) = ∑ σ ∈ S, Pσ σ := by
    change M.det = _
    rw [Matrix.det_apply', sum_filter]
    refine sum_congr rfl fun σ _ => ?_
    change Pσ σ = if Pσ σ ≠ 0 then Pσ σ else 0
    by_cases h : Pσ σ = 0 <;> simp [h]
  have hSnonempty : S.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rw [hempty, sum_empty] at hWeq
    exact hWne hWeq
  obtain ⟨σ₀, hσ₀⟩ := hSnonempty
  have hsum_le : ((Polynomial.derivative' (R := F)).wronskian (powerOmit d c u a)).natDegree ≤
      (d * ∑ j : Fin m, (u (a.succAbove j)).natDegree) - m * (m - 1) / 2 := by
    rw [hWeq]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ hσ => ?_
    have hle : (Pσ σ).natDegree + m * (m - 1) / 2 ≤
        d * ∑ j : Fin m, (u (a.succAbove j)).natDegree :=
      natDegree_wronskian_term_le a σ (mem_filter.1 hσ).2
    omega
  have htri_le : m * (m - 1) / 2 ≤ d * ∑ j : Fin m, (u (a.succAbove j)).natDegree := by
    have hle : (Pσ σ₀).natDegree + m * (m - 1) / 2 ≤
        d * ∑ j : Fin m, (u (a.succAbove j)).natDegree :=
      natDegree_wronskian_term_le a σ₀ (mem_filter.1 hσ₀).2
    omega
  omega

private lemma prod_pow_dvd_of_coprime {F : Type*} [Field F] {m k : ℕ}
    {u : Fin (m + 1) → F[X]} {W : F[X]} (hu0 : ∀ j, u j ≠ 0) (hW0 : W ≠ 0)
    (hcop : ∀ q : F[X], Irreducible q → ∃ b, ¬ q ∣ u b)
    (hdiv : ∀ b : Fin (m + 1), (∏ i : Fin m, u (b.succAbove i)) ^ k ∣ W) :
    (∏ j : Fin (m + 1), u j) ^ k ∣ W := by
  classical
  have hprod0 : (∏ j : Fin (m + 1), u j) ≠ 0 := prod_ne_zero_iff.2 fun j _ => hu0 j
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hprod0) hW0,
    Multiset.le_iff_count]
  intro q
  by_cases hq : q ∈ normalizedFactors ((∏ j : Fin (m + 1), u j) ^ k)
  · obtain ⟨b, hb⟩ := hcop q (irreducible_of_normalized_factor q hq)
    have hp0 : (∏ i : Fin m, u (b.succAbove i)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => hu0 _
    rw [Fin.prod_univ_succAbove u b, normalizedFactors_pow, normalizedFactors_mul (hu0 b) hp0,
      Multiset.count_nsmul, Multiset.count_add, Multiset.count_eq_zero.2 fun hm' =>
        hb (dvd_of_mem_normalizedFactors hm'), zero_add]
    simpa [normalizedFactors_pow, Multiset.count_nsmul] using Multiset.le_iff_count.1
      ((dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hp0) hW0).1 (hdiv b)) q
  · rw [Multiset.count_eq_zero.2 hq]
    exact Nat.zero_le _

/-- **Newman–Slater Wronskian impossibility** [NewmanSlater1979]: global coprimality lifts
per-omission Wronskian divisibility via `normalizedFactors` multiplicity counts to
`(∏ j, u j) ^ (d - (m - 1)) ∣ W a`, refuting any minimal vanishing sum of `m + 1` non-all-constant
`d`-th powers when `max 1 ((m + 1) * (m - 1)) ≤ d` and `ringChar F = 0 ∨ d * D < ringChar F`. -/
theorem newmanSlaterWronskian_impossible {F : Type*} [Field F] {m d D : ℕ}
    {c : Fin (m + 1) → F} {u : Fin (m + 1) → F[X]} (hm : 1 ≤ m)
    (hd : max 1 ((m + 1) * (m - 1)) ≤ d) (hu0 : ∀ j, u j ≠ 0)
    (hD : ∀ j, (u j).natDegree ≤ D) (hpos : ∃ a, 1 ≤ (u a).natDegree)
    (hcop : ∀ q : F[X], Irreducible q → ∃ b, ¬ q ∣ u b)
    (hchar : ringChar F = 0 ∨ d * D < ringChar F)
    (hsum : ∑ j, Polynomial.C (c j) * (u j) ^ d = 0)
    (hmin : ∀ a, LinearIndependent F (powerOmit d c u a)) : False := by
  classical
  have hmd : m - 1 ≤ d := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · exact Nat.zero_le d
    · have : m - 1 ≤ (m + 1) * (m - 1) := Nat.le_mul_of_pos_left _ (by omega)
      exact this.trans ((le_max_right _ _).trans hd)
  obtain ⟨a, -, ha_max⟩ := exists_max_image univ (fun j : Fin (m + 1) => (u j).natDegree)
    univ_nonempty
  set W : F[X] := (Polynomial.derivative' (R := F)).wronskian (powerOmit d c u a)
  have hW0 : W ≠ 0 := wronskian_ne_zero_of_natDegree_le (powerOmit d c u a) (hmin a)
    (fun i => (Polynomial.natDegree_C_mul_le _ _).trans <|
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left d (hD _))) hchar
  have hfull : (∏ j : Fin (m + 1), u j) ^ (d - (m - 1)) ∣ W :=
    prod_pow_dvd_of_coprime hu0 hW0 hcop fun b =>
      dvd_trans (prod_pow_dvd_wronskian_powerOmit c u b)
        (wronskian_powerOmit_dvd_wronskian_powerOmit hsum a b)
  have hlow := Polynomial.natDegree_le_of_dvd hfull hW0
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_prod _ _ fun j _ => hu0 j] at hlow
  have hsplit := (Fin.sum_univ_succAbove (fun j => (u j).natDegree) a).symm
  have hsum_le : ∑ j, (u j).natDegree ≤ (m + 1) * (u a).natDegree := (sum_le_sum fun j _ =>
    ha_max j (mem_univ j)).trans_eq (by rw [sum_const, card_fin, smul_eq_mul])
  obtain ⟨a₀, ha₀⟩ := hpos
  have ha_pos := ha₀.trans (ha_max a₀ (mem_univ a₀))
  have hup := natDegree_wronskian_powerOmit_add_le a hW0
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [Nat.sub_self, Nat.sub_zero, Nat.mul_zero, Nat.zero_div, add_zero] at hlow hup
    have := (le_max_left _ _).trans hd
    nlinarith
  · have h2 : 2 ≤ m * (m - 1) := Nat.mul_le_mul (show 2 ≤ m by omega) (show 1 ≤ m - 1 by omega)
    have htri : 1 ≤ m * (m - 1) / 2 := by omega
    have : (d - (m - 1)) * ∑ j, (u j).natDegree + (m - 1) * ∑ j, (u j).natDegree =
        d * ∑ j, (u j).natDegree := by rw [← add_mul, Nat.sub_add_cancel hmd]
    have := (le_max_right _ _).trans hd
    nlinarith

end Cslib.Circuits.Arithmetic
