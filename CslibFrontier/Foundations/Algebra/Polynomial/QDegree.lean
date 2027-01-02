/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.Digits.Defs
import CslibFrontier.Foundations.Data.Nat.DigitSum
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# The q-degree of a polynomial

The `q`-degree of a monomial `X ^ d` is the sum of the base-`q` digits of `d`, and the `q`-degree
of a polynomial is the largest `q`-degree of its monomials. Like the degree, it does not increase
under linear combinations and is subadditive under products. Since `X ^ q ^ m` and `X` have the same
`q`-degree, it also does not increase under reduction modulo `X ^ q ^ m - X`. A bound on the
`q`-degree of a reduced polynomial gives a bound on its degree.

## Main definitions

* `Cslib.ForMathlib.Polynomial.qDegree`: the `q`-degree.

## Main results

* `Cslib.ForMathlib.Polynomial.qDegree_add_le`, `qDegree_mul_le`: sums and products.
* `Cslib.ForMathlib.Polynomial.qDegree_modByMonic_le`: reduction modulo `X ^ q ^ m - X`.
* `Cslib.ForMathlib.Polynomial.natDegree_le_of_qDegree_le`: the degree of a reduced polynomial.

## References

* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2025],
  Section 13.3.2
-/

@[expose] public section

namespace Cslib.ForMathlib.Polynomial

open _root_.Polynomial Finset

section Semiring

variable {R : Type*} [Semiring R] {q n : ℕ} {p p' : R[X]}

/-- The *`q`-degree* of a polynomial: the largest sum of base-`q` digits of an exponent that occurs
in it [GuruswamiRudraSudan2025, Definition 13.3.9, p. 284]. It is `0` for the zero polynomial. -/
def qDegree (q : ℕ) (p : R[X]) : ℕ :=
  p.support.sup fun d => (Nat.digits q d).sum

/-- A bound on the `q`-degree bounds the digit sum of every exponent that occurs. -/
theorem qDegree_le_iff : qDegree q p ≤ n ↔ ∀ d, p.coeff d ≠ 0 → (Nat.digits q d).sum ≤ n := by
  simp only [qDegree, Finset.sup_le_iff, mem_support_iff]

/-- The digit sum of an exponent that occurs is at most the `q`-degree. -/
theorem sum_digits_le_qDegree {d : ℕ} (h : p.coeff d ≠ 0) :
    (Nat.digits q d).sum ≤ qDegree q p :=
  qDegree_le_iff.mp le_rfl d h

@[simp] theorem qDegree_zero : qDegree q (0 : R[X]) = 0 := by
  simp [qDegree]

theorem qDegree_monomial_le (q d : ℕ) (c : R) :
    qDegree q (monomial d c) ≤ (Nat.digits q d).sum :=
  qDegree_le_iff.mpr fun e he => by
    rw [coeff_monomial, Finsupp.single_apply] at he
    split_ifs at he with h
    · rw [h]
    · exact absurd rfl he

@[simp] theorem qDegree_X_pow [Nontrivial R] (q d : ℕ) :
    qDegree q (X ^ d : R[X]) = (Nat.digits q d).sum := by
  refine le_antisymm ?_ (sum_digits_le_qDegree (by simp))
  rw [X_pow_eq_monomial]
  exact qDegree_monomial_le q d 1

theorem qDegree_X_pow_le (q d : ℕ) : qDegree q (X ^ d : R[X]) ≤ (Nat.digits q d).sum := by
  rw [X_pow_eq_monomial]
  exact qDegree_monomial_le q d 1

theorem qDegree_add_le (q : ℕ) (p p' : R[X]) :
    qDegree q (p + p') ≤ max (qDegree q p) (qDegree q p') :=
  qDegree_le_iff.mpr fun d hd => by
    rw [coeff_add] at hd
    by_cases h : p.coeff d = 0
    · exact (sum_digits_le_qDegree (by simpa [h] using hd)).trans (le_max_right _ _)
    · exact (sum_digits_le_qDegree h).trans (le_max_left _ _)

theorem qDegree_C_mul_le (q : ℕ) (c : R) (p : R[X]) : qDegree q (C c * p) ≤ qDegree q p :=
  qDegree_le_iff.mpr fun d hd => by
    rw [coeff_C_mul] at hd
    exact sum_digits_le_qDegree (right_ne_zero_of_mul hd)

/-- The `q`-degree of a linear combination is at most the larger `q`-degree
[GuruswamiRudraSudan2025, Proposition 13.3.10(1), p. 285]. -/
theorem qDegree_C_mul_add_C_mul_le (q : ℕ) (a b : R) (p p' : R[X]) :
    qDegree q (C a * p + C b * p') ≤ max (qDegree q p) (qDegree q p') :=
  (qDegree_add_le _ _ _).trans (max_le_max (qDegree_C_mul_le _ _ _) (qDegree_C_mul_le _ _ _))

theorem qDegree_sum_le {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (h : ∀ i ∈ s, qDegree q (f i) ≤ n) : qDegree q (∑ i ∈ s, f i) ≤ n := by
  refine Finset.sum_induction f (fun p => qDegree q p ≤ n) (fun a b ha hb => ?_) (by simp) h
  exact (qDegree_add_le _ _ _).trans (max_le ha hb)

/-- The `q`-degree of a product is at most the sum of the `q`-degrees, since carries only
decrease the digit sum [GuruswamiRudraSudan2025, Proposition 13.3.10(2), p. 285]. -/
theorem qDegree_mul_le (q : ℕ) (p p' : R[X]) :
    qDegree q (p * p') ≤ qDegree q p + qDegree q p' :=
  qDegree_le_iff.mpr fun d hd => by
    rw [coeff_mul] at hd
    obtain ⟨⟨a, b⟩, hab, h⟩ := exists_ne_zero_of_sum_ne_zero hd
    obtain rfl := mem_antidiagonal.mp hab
    exact (Nat.sum_digits_add_le q a b).trans (add_le_add
      (sum_digits_le_qDegree (left_ne_zero_of_mul h))
      (sum_digits_le_qDegree (right_ne_zero_of_mul h)))

@[simp] theorem qDegree_one (q : ℕ) : qDegree q (1 : R[X]) = 0 := by
  simpa using qDegree_X_pow_le (R := R) q 0

theorem qDegree_pow_le (q : ℕ) (p : R[X]) (n : ℕ) : qDegree q (p ^ n) ≤ n * qDegree q p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (qDegree_mul_le _ _ _).trans (Nat.add_le_add_right ih _)

end Semiring

theorem qDegree_prod_le {R ι : Type*} [CommSemiring R] (q : ℕ) (s : Finset ι) (f : ι → R[X]) :
    qDegree q (∏ i ∈ s, f i) ≤ ∑ i ∈ s, qDegree q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (qDegree_mul_le _ _ _).trans (Nat.add_le_add_left ih _)

section Ring

variable {R : Type*} [CommRing R] {q m : ℕ}

/-- Replacing `q ^ m` by `1` in an exponent keeps the monomial modulo `X ^ q ^ m - X`. -/
theorem X_pow_sub_X_dvd (N a b : ℕ) :
    (X ^ N - X : R[X]) ∣ X ^ (a + N * b) - X ^ (a + b) := by
  rw [pow_add, pow_add, ← mul_sub, pow_mul]
  exact (sub_dvd_pow_sub_pow (X ^ N) X b).mul_left _

/-- Modulo `X ^ q ^ m - X`, every monomial equals one with exponent below `q ^ m` and no larger
digit sum. -/
theorem exists_lt_pow_dvd_X_pow_sub (hq : 1 < q) (hm : 0 < m) (d : ℕ) :
    ∃ e < q ^ m, (Nat.digits q e).sum ≤ (Nat.digits q d).sum ∧
      (X ^ q ^ m - X : R[X]) ∣ X ^ d - X ^ e := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    have hN : 1 < q ^ m := Nat.one_lt_pow hm.ne' hq
    rcases lt_or_ge d (q ^ m) with hd | hd
    · exact ⟨d, hd, le_rfl, by simp⟩
    have hdiv := Nat.mod_add_div d (q ^ m)
    have hpos : 0 < d / q ^ m := Nat.div_pos hd (by omega)
    have hlt : d % q ^ m + d / q ^ m < d := by
      have := Nat.mul_lt_mul_of_pos_right hN hpos
      omega
    obtain ⟨e, he, hsum, hdvd⟩ := ih _ hlt
    refine ⟨e, he, hsum.trans ((Nat.sum_digits_add_le q _ _).trans_eq ?_), ?_⟩
    · rw [← Nat.sum_digits_add_mul_pow q m _ _ (Nat.mod_lt d (by omega)), hdiv]
    · have h := X_pow_sub_X_dvd (R := R) (q ^ m) (d % q ^ m) (d / q ^ m)
      rw [hdiv] at h
      simpa using dvd_add h hdvd

/-- The divisor `X ^ q ^ m - X` is monic for positive `m`. -/
theorem monic_X_pow_pow_sub_X (hq : 1 < q) (hm : 0 < m) : (X ^ q ^ m - X : R[X]).Monic :=
  monic_X_pow_sub (degree_X_le.trans_lt (by exact_mod_cast Nat.one_lt_pow hm.ne' hq))

/-- Reduction modulo `X ^ q ^ m - X` does not increase the `q`-degree
[GuruswamiRudraSudan2025, Proposition 13.3.10(3), p. 285]. -/
theorem qDegree_modByMonic_le (hq : 1 < q) (hm : 0 < m) (p : R[X]) :
    qDegree q (p %ₘ (X ^ q ^ m - X)) ≤ qDegree q p := by
  cases subsingleton_or_nontrivial R
  · rw [Subsingleton.elim (p %ₘ (X ^ q ^ m - X)) p]
  have hmonic := monic_X_pow_pow_sub_X (R := R) hq hm
  have hN : 1 < q ^ m := Nat.one_lt_pow hm.ne' hq
  choose e he hsum hdvd using exists_lt_pow_dvd_X_pow_sub (R := R) hq hm
  have hred (d : ℕ) : (X ^ d : R[X]) %ₘ (X ^ q ^ m - X) = X ^ e d := by
    rw [modByMonic_eq_of_dvd_sub hmonic (hdvd d)]
    refine (modByMonic_eq_self_iff hmonic).mpr ?_
    rw [degree_X_pow, degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    · exact_mod_cast he d
    · rw [degree_X]; exact_mod_cast hN
  have hlin : p %ₘ (X ^ q ^ m - X) = ∑ d ∈ p.support, C (p.coeff d) * X ^ e d := by
    change modByMonicHom (X ^ q ^ m - X) p = _
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow, map_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [C_mul', map_smul, C_mul', ← hred]
    rfl
  rw [hlin]
  exact qDegree_sum_le _ _ fun d hd => (qDegree_C_mul_le _ _ _).trans ((qDegree_X_pow_le _ _).trans
    ((hsum d).trans (sum_digits_le_qDegree (mem_support_iff.mp hd))))

/-- Reducing the exponents of `q` modulo `m` gives the same monomial modulo `X ^ q ^ m - X`, so it
bounds the `q`-degree of the reduction [GuruswamiRudraSudan2025, Exercise 13.17, p. 288]. -/
theorem qDegree_X_pow_sum_modByMonic_le (hq : 1 < q) (hm : 0 < m) {ι : Type*} (s : Finset ι)
    (d i : ι → ℕ) :
    qDegree q ((X ^ (∑ k ∈ s, d k * q ^ i k) : R[X]) %ₘ (X ^ q ^ m - X)) ≤
      qDegree q (X ^ (∑ k ∈ s, d k * q ^ (i k % m)) : R[X]) := by
  have hmonic := monic_X_pow_pow_sub_X (R := R) hq hm
  have hone (b j : ℕ) : (X ^ q ^ m - X : R[X]) ∣ X ^ (b * q ^ (j + m)) - X ^ (b * q ^ j) := by
    have := X_pow_sub_X_dvd (R := R) (q ^ m) 0 (b * q ^ j)
    rwa [zero_add, zero_add, mul_left_comm, mul_comm (q ^ m), ← pow_add] at this
  have hred (b j : ℕ) : (X ^ q ^ m - X : R[X]) ∣ X ^ (b * q ^ j) - X ^ (b * q ^ (j % m)) := by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases lt_or_ge j m with hj | hj
      · simp [Nat.mod_eq_of_lt hj]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
        rw [Nat.add_mod_right]
        simpa using dvd_add (hone b k) (ih k (by omega))
  have hsum : (X ^ q ^ m - X : R[X]) ∣
      X ^ (∑ k ∈ s, d k * q ^ i k) - X ^ (∑ k ∈ s, d k * q ^ (i k % m)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [sum_insert hk, sum_insert hk, pow_add, pow_add]
      convert dvd_add (ih.mul_left (X ^ (d k * q ^ i k)))
        ((hred (d k) (i k)).mul_right (X ^ ∑ k ∈ s, d k * q ^ (i k % m))) using 1
      ring
  rw [modByMonic_eq_of_dvd_sub hmonic hsum]
  exact qDegree_modByMonic_le hq hm _

end Ring

/-- A polynomial of degree below `q ^ m` and `q`-degree at most `s * (q - 1) + t` has degree at
most `q ^ m - (q - t) * q ^ (m - s - 1)` [GuruswamiRudraSudan2025, Proposition 13.3.10(4), p. 285].
The hypothesis `s < m` is needed because `m - s - 1` is a truncated subtraction. The source has
equality in the bound on the `q`-degree, and its bound holds as printed. -/
theorem natDegree_le_of_qDegree_le {R : Type*} [Semiring R] {q m s t : ℕ} (hq : 1 < q)
    (hs : s < m) (ht : t < q) {p : R[X]} (hp : p.natDegree < q ^ m)
    (h : qDegree q p ≤ s * (q - 1) + t) :
    p.natDegree ≤ q ^ m - (q - t) * q ^ (m - s - 1) := by
  rcases eq_or_ne p 0 with rfl | h0
  · simp
  exact Nat.le_sub_of_add_le (Nat.add_mul_pow_le_of_sum_digits_le hq hs ht hp
    ((sum_digits_le_qDegree (by simpa using h0)).trans h))

end Cslib.ForMathlib.Polynomial
